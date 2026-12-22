import Mathlib
import CdsCongest

/-!
# Special walks and the deletion rule with tables

Every visit of a walk in `G` carries a state: `C` at a centre, `X` at another vertex reached from
its centre, `Y` at another vertex reached along a crossing edge. A special walk is a walk of the
allowed steps (`Step`). For a rank `ρ` on the vertices, `DelS` deletes a crossing edge `xy` when
there are a vertex `m`, compatible states `(t₁, t₂) ∈ {(C, C), (X, Y), (Y, X)}` and special
walks from the centres of `x` and `y` to `m`, in states `t₁` and `t₂`, with no vertex of smaller
rank than `m`, with `h₁ + h₂ ≤ L - 1` crossing edges in total, all of smaller key than `xy`.

* `delS_iff_delC`: `DelS` deletes exactly the crossing edges that `DelC` deletes.
* `length_le_of_sw`: a special walk with `h` crossing edges has at most `3 h + 2` steps.
-/

namespace CdsTables

open SimpleGraph Finset CdsConnect CdsLocal CdsCongest
open Classical

/-- The states of a visit. -/
inductive S3 | C | X | Y
  deriving DecidableEq

/-- Exchange `X` and `Y`. -/
def flip : S3 → S3
  | .C => .C
  | .X => .Y
  | .Y => .X

@[simp] theorem flip_flip (s : S3) : flip (flip s) = s := by cases s <;> rfl

variable {V : Type} [Fintype V] [DecidableEq V] [Nonempty V]
variable (G : SimpleGraph V) (T : Finset V) (ctr : V → V) (id : V → ℕ)

/-- The allowed steps. -/
def Step (p q : V × S3) : Prop :=
  G.Adj p.1 q.1 ∧
    ((p.2 = .C ∧ q.2 = .X ∧ ctr q.1 = p.1 ∧ q.1 ∉ T) ∨
     ((p.2 = .C ∨ p.2 = .X) ∧ ctr p.1 ≠ ctr q.1 ∧ q.2 = (if q.1 ∈ T then .C else .Y)) ∨
     (p.2 = .Y ∧ q.2 = .C ∧ q.1 = ctr p.1))

/-- A special walk from `p` to `q` visiting the list `l` after `p`. -/
def SW : V × S3 → V × S3 → List (V × S3) → Prop
  | p, q, [] => p = q
  | p, q, r :: l => Step G T ctr p r ∧ SW r q l

/-- The crossing edges of a walk, in order. -/
def cedges : V × S3 → List (V × S3) → List (V × V)
  | _, [] => []
  | p, r :: l => (if ctr p.1 ≠ ctr r.1 then [(p.1, r.1)] else []) ++ cedges r l

/-- A visit is valid when its state is `C` exactly at the vertices of `T`. -/
def Valid (p : V × S3) : Prop := (p.2 = .C ↔ p.1 ∈ T)

variable {G T ctr}

section Basic

variable (hfix : ∀ u ∈ T, ctr u = u) (hctr : ∀ v, ctr v ∈ T)
include hfix hctr

theorem valid_of_step {p q : V × S3} (h : Step G T ctr p q) : Valid T q := by
  obtain ⟨-, ⟨-, hq, -, hqT⟩ | ⟨-, -, hq⟩ | ⟨-, hq, hqc⟩⟩ := h
  · simp [Valid, hq, hqT]
  · unfold Valid; rw [hq]; split_ifs with h <;> simp [h]
  · simp [Valid, hq, hqc, hctr]

theorem step_crossing {p q : V × S3} (h : Step G T ctr p q) (hc : ctr p.1 ≠ ctr q.1) :
    Crossing G ctr (p.1, q.1) := ⟨h.1, hc⟩

theorem step_rev {p q : V × S3} (hp : Valid T p) (h : Step G T ctr p q) :
    Step G T ctr (q.1, flip q.2) (p.1, flip p.2) := by
  have hq := valid_of_step hfix hctr h
  obtain ⟨hadj, ⟨hpC, hqX, hcq, hqT⟩ | ⟨hpCX, hne, hq2⟩ | ⟨hpY, hqC, hqc⟩⟩ := h
  · refine ⟨hadj.symm, Or.inr (Or.inr ⟨by simp [hqX, flip], by simp [hpC, flip], hcq.symm⟩)⟩
  · refine ⟨hadj.symm, Or.inr (Or.inl ⟨?_, hne.symm, ?_⟩)⟩
    · rw [hq2]; split_ifs <;> simp [flip]
    · rcases hpCX with h1 | h1
      · have : p.1 ∈ T := hp.mp h1
        simp [h1, this, flip]
      · have : p.1 ∉ T := fun hT => by have := hp.mpr hT; rw [h1] at this; cases this
        simp [h1, this, flip]
  · have hpT : p.1 ∉ T := fun hT => by have := hp.mpr hT; rw [hpY] at this; cases this
    exact ⟨hadj.symm, Or.inl ⟨by simp [hqC, flip], by simp [hpY, flip], hqc.symm, hpT⟩⟩

end Basic

theorem sw_append : ∀ {p r q : V × S3} {l₁ l₂ : List (V × S3)},
    SW G T ctr p r l₁ → SW G T ctr r q l₂ → SW G T ctr p q (l₁ ++ l₂)
  | _, _, _, [], _, h₁, h₂ => by cases h₁; exact h₂
  | _, _, _, _ :: _, _, h₁, h₂ => ⟨h₁.1, sw_append h₁.2 h₂⟩

theorem cedges_append : ∀ {p r : V × S3} {l₁ : List (V × S3)} (l₂ : List (V × S3)),
    SW G T ctr p r l₁ → cedges ctr p (l₁ ++ l₂) = cedges ctr p l₁ ++ cedges ctr r l₂
  | _, _, [], _, h₁ => by cases h₁; rfl
  | _, _, _ :: _, l₂, h₁ => by
    simp only [List.cons_append, cedges, cedges_append l₂ h₁.2, List.append_assoc]

theorem sw_split : ∀ {p q r : V × S3} {l : List (V × S3)}, SW G T ctr p q l → r ∈ p :: l →
    ∃ l₁ l₂, l = l₁ ++ l₂ ∧ SW G T ctr p r l₁ ∧ SW G T ctr r q l₂
  | p, q, r, l, h, hr => by
    rcases List.mem_cons.mp hr with rfl | hr
    · exact ⟨[], l, rfl, rfl, h⟩
    · cases l with
      | nil => cases hr
      | cons r' l' =>
        obtain ⟨l₁, l₂, he, h₁, h₂⟩ := sw_split h.2 hr
        exact ⟨r' :: l₁, l₂, by rw [he]; rfl, ⟨h.1, h₁⟩, h₂⟩

theorem sw_last : ∀ {p q : V × S3} {l : List (V × S3)}, SW G T ctr p q l → q ∈ p :: l
  | _, _, [], h => by cases h; simp
  | _, _, _ :: _, h => List.mem_cons_of_mem _ (sw_last h.2)

theorem valid_of_sw (hfix : ∀ u ∈ T, ctr u = u) (hctr : ∀ v, ctr v ∈ T) :
    ∀ {p q : V × S3} {l : List (V × S3)}, SW G T ctr p q l → Valid T p → ∀ r ∈ p :: l, Valid T r
  | _, _, [], _, hp, r, hr => by simp at hr; rw [hr]; exact hp
  | _, _, _ :: _, h, hp, r, hr => by
    rcases List.mem_cons.mp hr with rfl | hr
    · exact hp
    · exact valid_of_sw hfix hctr h.2 (valid_of_step hfix hctr h.1) r hr

/-- The reverse of a valid special walk is special, with `X` and `Y` exchanged. -/
theorem sw_rev (hfix : ∀ u ∈ T, ctr u = u) (hctr : ∀ v, ctr v ∈ T) :
    ∀ {p q : V × S3} {l : List (V × S3)}, SW G T ctr p q l → Valid T p →
      SW G T ctr (q.1, flip q.2) (p.1, flip p.2)
        (((p :: l).reverse.tail).map (fun r => (r.1, flip r.2))) ∧
      cedges ctr (q.1, flip q.2) (((p :: l).reverse.tail).map (fun r => (r.1, flip r.2))) =
        ((cedges ctr p l).map Prod.swap).reverse
  | p, q, [], h, _ => by cases h; exact ⟨rfl, rfl⟩
  | p, q, r :: l, h, hp => by
    obtain ⟨ih1, ih2⟩ := sw_rev hfix hctr h.2 (valid_of_step hfix hctr h.1)
    have htail : ((p :: r :: l).reverse.tail) = (r :: l).reverse.tail ++ [p] := by
      rw [List.reverse_cons (a := p)]
      cases hrl : (r :: l).reverse with
      | nil => simp at hrl
      | cons a t => rfl
    have hstep : SW G T ctr (r.1, flip r.2) (p.1, flip p.2) [(p.1, flip p.2)] :=
      ⟨step_rev hfix hctr hp h.1, rfl⟩
    rw [htail, List.map_append]
    refine ⟨sw_append ih1 hstep, ?_⟩
    rw [cedges_append _ ih1, ih2]
    simp only [List.map_cons, List.map_nil, cedges, ne_eq]
    by_cases hc : ctr p.1 = ctr r.1
    · simp [hc]
    · simp [hc, Ne.symm hc]

/-- A special walk between valid visits projects to a walk of crossing edges between the cells. -/
theorem cwalk_of_sw (hfix : ∀ u ∈ T, ctr u = u) (hctr : ∀ v, ctr v ∈ T) :
    ∀ {p q : V × S3} {l : List (V × S3)}, SW G T ctr p q l →
      CWalk G ctr (ctr p.1) (ctr q.1) (cedges ctr p l)
  | _, _, [], h => by cases h; rfl
  | p, q, r :: l, h => by
    have ih := cwalk_of_sw hfix hctr h.2
    simp only [cedges]
    split_ifs with hc
    · exact ⟨step_crossing hfix hctr h.1 hc, rfl, ih⟩
    · rw [not_ne_iff] at hc; rw [hc]; exact ih

/-- A walk of crossing edges from the cell of a centre gives a special walk between centres. -/
theorem sw_of_cwalk (hfix : ∀ u ∈ T, ctr u = u) (hctr : ∀ v, ctr v ∈ T)
    (hadj : ∀ u ∉ T, G.Adj u (ctr u)) :
    ∀ {a b : V} {l : List (V × V)}, a ∈ T → CWalk G ctr a b l →
      ∃ l', SW G T ctr (a, .C) (ctr b, .C) l' ∧ cedges ctr (a, .C) l' = l
  | a, b, [], ha, h => by
    cases h; exact ⟨[], by simp [SW, hfix a ha], rfl⟩
  | a, b, e :: l, ha, h => by
    obtain ⟨he, h1, hl⟩ := h
    obtain ⟨l', hl', hce⟩ := sw_of_cwalk hfix hctr hadj (hctr e.2) hl
    have hc2 : ctr (ctr e.2) = ctr e.2 := hfix _ (hctr _)
    -- the part from `e.2` to its centre
    obtain ⟨l₂, hl₂, hce₂⟩ : ∃ l₂, SW G T ctr (e.2, if e.2 ∈ T then .C else .Y) (ctr b, .C) l₂ ∧
        cedges ctr (e.2, if e.2 ∈ T then .C else .Y) l₂ = l := by
      by_cases h2 : e.2 ∈ T
      · have : ctr e.2 = e.2 := hfix _ h2
        refine ⟨l', ?_, ?_⟩
        · rw [if_pos h2]; rw [this] at hl'; exact hl'
        · rw [if_pos h2]; rw [this] at hce; exact hce
      · refine ⟨(ctr e.2, .C) :: l', ⟨⟨(hadj _ h2), Or.inr (Or.inr ⟨by simp [h2], rfl, rfl⟩)⟩, hl'⟩, ?_⟩
        simp only [cedges, hc2, ne_eq, not_true_eq_false, if_false, List.nil_append, hce]
    have hcross : Step G T ctr (e.1, if e.1 ∈ T then .C else .X) (e.2, if e.2 ∈ T then .C else .Y) :=
      ⟨he.1, Or.inr (Or.inl ⟨by split_ifs <;> simp, he.2, rfl⟩)⟩
    have hce' : cedges ctr (e.1, if e.1 ∈ T then .C else .X)
        ((e.2, if e.2 ∈ T then .C else .Y) :: l₂) = e :: l := by
      simp only [cedges, he.2, ne_eq, not_false_eq_true, if_true, hce₂]; rfl
    by_cases h1' : e.1 ∈ T
    · have hea : e.1 = a := by rw [← hfix _ h1']; exact h1
      subst hea
      refine ⟨(e.2, if e.2 ∈ T then .C else .Y) :: l₂, ⟨?_, hl₂⟩, ?_⟩
      · simpa [h1'] using hcross
      · simpa [h1'] using hce'
    · refine ⟨(e.1, .X) :: (e.2, if e.2 ∈ T then .C else .Y) :: l₂,
        ⟨⟨?_, Or.inl ⟨rfl, rfl, h1, h1'⟩⟩, ?_, hl₂⟩, ?_⟩
      · rw [← h1]; exact (hadj _ h1').symm
      · simpa [h1'] using hcross
      · have : ctr a = ctr e.1 := by rw [hfix a ha, h1]
        have hce'' : cedges ctr (e.1, S3.X) ((e.2, if e.2 ∈ T then .C else .Y) :: l₂) = e :: l := by
          simpa [h1'] using hce'
        show (if ctr (a, S3.C).1 ≠ ctr (e.1, S3.X).1 then [((a, S3.C).1, (e.1, S3.X).1)] else []) ++
          cedges ctr (e.1, S3.X) ((e.2, if e.2 ∈ T then .C else .Y) :: l₂) = e :: l
        rw [if_neg (by simp [this]), List.nil_append]
        exact hce''

/-! ## The deletion rule with special walks -/

/-- Compatible pairs of states. -/
def Compat (t₁ t₂ : S3) : Prop := t₂ = flip t₁

variable (G T ctr) in
/-- The deletion rule of the broadcast CONGEST algorithm, for a rank `ρ`. -/
def DelS (ρ : V → ℕ) (L : ℕ) (x y : V) : Prop :=
  ∃ (m : V) (t₁ t₂ : S3) (l₁ l₂ : List (V × S3)), Compat t₁ t₂ ∧
    SW G T ctr (ctr x, .C) (m, t₁) l₁ ∧ SW G T ctr (ctr y, .C) (m, t₂) l₂ ∧
    (∀ r ∈ (ctr x, S3.C) :: l₁, ρ m ≤ ρ r.1) ∧ (∀ r ∈ (ctr y, S3.C) :: l₂, ρ m ≤ ρ r.1) ∧
    (cedges ctr (ctr x, .C) l₁).length + (cedges ctr (ctr y, .C) l₂).length + 1 ≤ L ∧
    (∀ e ∈ cedges ctr (ctr x, .C) l₁, key5 T ctr id e < key5 T ctr id (x, y)) ∧
    (∀ e ∈ cedges ctr (ctr y, .C) l₂, key5 T ctr id e < key5 T ctr id (x, y))

theorem delS_iff_delC (hfix : ∀ u ∈ T, ctr u = u) (hctr : ∀ v, ctr v ∈ T)
    (hadj : ∀ u ∉ T, G.Adj u (ctr u)) (ρ : V → ℕ) (L : ℕ) (x y : V) :
    DelS G T ctr id ρ L x y ↔ DelC G T ctr id L (x, y) := by
  have hvx : Valid T (ctr x, S3.C) := by simp [Valid, hctr]
  have hvy : Valid T (ctr y, S3.C) := by simp [Valid, hctr]
  constructor
  · rintro ⟨m, t₁, t₂, l₁, l₂, hct, h₁, h₂, -, -, hlen, hk₁, hk₂⟩
    obtain ⟨hr, hrc⟩ := sw_rev hfix hctr h₂ hvy
    set lr := (((ctr y, S3.C) :: l₂).reverse.tail).map (fun r => (r.1, flip r.2)) with hlr
    have hr' : SW G T ctr (m, t₁) (ctr y, .C) lr := by
      have : (m, flip t₂) = (m, t₁) := by rw [hct, flip_flip]
      rw [this] at hr; exact hr
    have hj := sw_append h₁ hr'
    have hcw := cwalk_of_sw hfix hctr hj
    rw [cedges_append _ h₁] at hcw
    have hrc' : cedges ctr (m, t₁) lr = ((cedges ctr (ctr y, .C) l₂).map Prod.swap).reverse := by
      have : (m, flip t₂) = (m, t₁) := by rw [hct, flip_flip]
      rw [this] at hrc; exact hrc
    rw [hrc'] at hcw
    have ex : ctr (ctr x) = ctr x := hfix _ (hctr _)
    have ey : ctr (ctr y) = ctr y := hfix _ (hctr _)
    rw [ex, ey] at hcw
    refine ⟨_, hcw, ?_, ?_⟩
    · simp only [List.length_append, List.length_reverse, List.length_map]; omega
    · intro e he
      simp only [List.mem_append, List.mem_reverse, List.mem_map] at he
      rcases he with he | ⟨e', he', rfl⟩
      · exact hk₁ e he
      · rw [key5_swap]; exact hk₂ e' he'
  · rintro ⟨l, hl, hlen, hk⟩
    obtain ⟨l', hl', hce⟩ := sw_of_cwalk hfix hctr hadj (hctr x) hl
    obtain ⟨r, hr, hmin⟩ := ((ctr x, S3.C) :: l').toFinset.exists_min_image (fun r => ρ r.1)
      ⟨_, List.mem_toFinset.mpr (List.mem_cons_self ..)⟩
    rw [List.mem_toFinset] at hr
    obtain ⟨l₁, l₂, he, h₁, h₂⟩ := sw_split hl' hr
    have hv := valid_of_sw hfix hctr hl' hvx r hr
    obtain ⟨hrv, hrc⟩ := sw_rev hfix hctr h₂ hv
    have hce2 := cedges_append l₂ h₁
    rw [← he, hce] at hce2
    have e : ctr (ctr y) = ctr y := hfix _ (hctr _)
    rw [e] at hrv hrc
    have hrv' : SW G T ctr (ctr y, S3.C) (r.1, flip r.2)
        (((r :: l₂).reverse.tail).map (fun z => (z.1, flip z.2))) := hrv
    have hrc' : cedges ctr (ctr y, S3.C) (((r :: l₂).reverse.tail).map (fun z => (z.1, flip z.2))) =
        ((cedges ctr r l₂).map Prod.swap).reverse := hrc
    refine ⟨r.1, r.2, flip r.2, l₁, ((r :: l₂).reverse.tail).map (fun z => (z.1, flip z.2)),
      rfl, h₁, hrv', ?_, ?_, ?_, ?_, ?_⟩
    · intro r' hr'
      apply hmin
      rw [List.mem_toFinset]
      rcases List.mem_cons.mp hr' with rfl | hr'
      · exact List.mem_cons_self ..
      · exact List.mem_cons_of_mem _ (he ▸ List.mem_append_left _ hr')
    · intro r' hr'
      have hsub : ∀ z ∈ ((r :: l₂).reverse.tail), z ∈ (ctr x, S3.C) :: l' := by
        intro z hz
        have hz' : z ∈ r :: l₂ := List.mem_reverse.mp (List.mem_of_mem_tail hz)
        rcases List.mem_cons.mp hz' with rfl | hz'
        · exact hr
        · exact List.mem_cons_of_mem _ (he ▸ List.mem_append_right _ hz')
      rcases List.mem_cons.mp hr' with rfl | hr'
      · have := sw_last hl'
        rw [e] at this
        exact hmin _ (List.mem_toFinset.mpr this)
      · obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hr'
        exact hmin z (List.mem_toFinset.mpr (hsub z hz))
    · rw [hrc']
      simp only [List.length_reverse, List.length_map]
      have := congrArg List.length hce2
      simp only [List.length_append] at this
      omega
    · intro e he'
      exact hk e (by rw [hce2]; exact List.mem_append_left _ he')
    · rw [hrc']
      intro e he'
      simp only [List.mem_reverse, List.mem_map] at he'
      obtain ⟨e', he', rfl⟩ := he'
      rw [key5_swap]
      exact hk e' (by rw [hce2]; exact List.mem_append_right _ he')

/-! ## Length of special walks -/

/-- A potential on the states: every step that is not a crossing raises it by one, and a
crossing lowers it by at most two. -/
def pot : S3 → ℕ
  | .C => 1
  | .X => 2
  | .Y => 0

theorem pot_le (s : S3) : pot s ≤ 2 := by cases s <;> decide

theorem length_le_aux (hfix : ∀ u ∈ T, ctr u = u) (hctr : ∀ v, ctr v ∈ T) :
    ∀ {p q : V × S3} {l : List (V × S3)}, SW G T ctr p q l →
      l.length + pot p.2 ≤ 3 * (cedges ctr p l).length + pot q.2
  | _, _, [], h => by cases h; simp
  | p, q, r :: l, h => by
    have ih := length_le_aux hfix hctr h.2
    obtain ⟨hadj, ⟨hpC, hrX, hcr, hrT⟩ | ⟨hpCX, hne, hr2⟩ | ⟨hpY, hrC, hrc⟩⟩ := h.1
    · have : ctr p.1 = ctr r.1 := by rw [hcr]; exact hfix _ (by rw [← hcr]; exact hctr _)
      simp only [cedges, this, ne_eq, not_true_eq_false, if_false, List.nil_append,
        List.length_cons]
      have e1 : pot p.2 = 1 := by rw [hpC]; rfl
      have e2 : pot r.2 = 2 := by rw [hrX]; rfl
      omega
    · simp only [cedges, ne_eq, hne, not_false_eq_true, if_true, List.singleton_append,
        List.length_cons]
      have := pot_le p.2
      omega
    · have : ctr p.1 = ctr r.1 := by rw [hrc, hfix _ (hctr _)]
      simp only [cedges, this, ne_eq, not_true_eq_false, if_false, List.nil_append,
        List.length_cons]
      have e1 : pot p.2 = 0 := by rw [hpY]; rfl
      have e2 : pot r.2 = 1 := by rw [hrC]; rfl
      omega

/-- A special walk with `h` crossing edges has at most `3 h + 2` steps. -/
theorem length_le_of_sw (hfix : ∀ u ∈ T, ctr u = u) (hctr : ∀ v, ctr v ∈ T)
    {p q : V × S3} {l : List (V × S3)} (h : SW G T ctr p q l) :
    l.length ≤ 3 * (cedges ctr p l).length + 2 := by
  have := length_le_aux hfix hctr h
  have := pot_le q.2
  omega

end CdsTables
