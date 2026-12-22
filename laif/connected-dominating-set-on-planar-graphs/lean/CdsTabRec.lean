import Mathlib
import CdsTables

/-!
# The tables and their recursion

Values are keys of crossing edges, extended by `⊥` (no crossing edge) and `⊤` (no walk).
`tab k p q h` is the table after `k` iterations of the recursion over the first step: for a
start `p`, a target `q` and `h` crossing edges it is `⊤` unless `q` has rank at most that of `p`,
and otherwise the minimum of `⊥` (when `p = q` and `h = 0`) and, over all allowed steps from `p`,
of the larger of the key of the step and the table entry of the next visit.

* `tab_lt_iff`: `tab k p q h` is smaller than a key `κ` exactly when there is a special walk from
  `p` to `q` with at most `k` steps and `h` crossing edges, no vertex of smaller rank than `q`,
  and all crossing keys smaller than `κ`.
* `delF_iff_delC`: the deletion rule with the tables after `3 L - 2` iterations deletes exactly
  the crossing edges that `DelC` deletes.
* `reach_of_tab_lt_top`: a finite entry `tab k (v, s) (m, t) h` gives a walk of `G` from `v` to
  `m` with at most `k` edges and no vertex of smaller rank than `m`, so `m` lies in the weak
  `k`-reachability set of `v`.
-/

namespace CdsTabRec

open SimpleGraph Finset CdsConnect CdsLocal CdsCongest CdsTables
open Classical

variable {V : Type} [Fintype V] [DecidableEq V] [Nonempty V]
variable (G : SimpleGraph V) (T : Finset V) (ctr : V → V) (id : V → ℕ) (ρ : V → ℕ)

/-- The type of keys. -/
abbrev Key := (ℕ ×ₗ (ℕ ×ₗ ℕ)) ×ₗ (ℕ ×ₗ ℕ)

/-- Table values. -/
abbrev Val := WithTop (WithBot Key)

instance : Fintype S3 :=
  ⟨{.C, .X, .Y}, fun s => by cases s <;> simp⟩

/-- The value of one step: the key of its crossing edge, or `⊥`. -/
noncomputable def stepVal (p r : V × S3) : Val :=
  if ctr p.1 ≠ ctr r.1 then ((key5 T ctr id (p.1, r.1) : WithBot Key) : Val) else ((⊥ : WithBot Key) : Val)

/-- The allowed steps from `p`. -/
noncomputable def steps (p : V × S3) : Finset (V × S3) :=
  Finset.univ.filter (fun r => Step G T ctr p r)

/-- The contribution of a step to an entry with `h` crossing edges. -/
noncomputable def contrib (f : V × S3 → ℕ → Val) (p r : V × S3) (h : ℕ) : Val :=
  if ctr p.1 ≠ ctr r.1 then (if h = 0 then ⊤ else max (stepVal T ctr id p r) (f r (h - 1)))
  else f r h

/-- The tables after `k` iterations. -/
noncomputable def tab : ℕ → V × S3 → V × S3 → ℕ → Val
  | 0, p, q, h => if p = q ∧ h = 0 ∧ ρ q.1 ≤ ρ p.1 then ((⊥ : WithBot Key) : Val) else ⊤
  | k + 1, p, q, h =>
    if ρ q.1 ≤ ρ p.1 then
      min (if p = q ∧ h = 0 then ((⊥ : WithBot Key) : Val) else ⊤)
        ((steps G T ctr p).inf (fun r => contrib T ctr id (fun r' h' => tab k r' q h') p r h))
    else ⊤

/-- The walks counted by an entry with bound `c`. -/
def Good (k : ℕ) (p q : V × S3) (h : ℕ) (c : Val) : Prop :=
  ∃ l : List (V × S3), l.length ≤ k ∧ SW G T ctr p q l ∧ (cedges ctr p l).length = h ∧
    (∀ r ∈ p :: l, ρ q.1 ≤ ρ r.1) ∧ ∀ e ∈ cedges ctr p l, ((key5 T ctr id e : WithBot Key) : Val) < c

theorem bot_lt_key (κ : Key) : ((⊥ : WithBot Key) : Val) < ((κ : WithBot Key) : Val) :=
  WithTop.coe_lt_coe.mpr (WithBot.bot_lt_coe κ)

theorem key_lt_key {a b : Key} : ((a : WithBot Key) : Val) < ((b : WithBot Key) : Val) ↔ a < b := by
  rw [WithTop.coe_lt_coe, WithBot.coe_lt_coe]

theorem bot_lt_top : ((⊥ : WithBot Key) : Val) < ⊤ := WithTop.coe_lt_top _

theorem tab_lt_iff (c : Val) (hc : ((⊥ : WithBot Key) : Val) < c) : ∀ (k : ℕ) (p q : V × S3) (h : ℕ),
    tab G T ctr id ρ k p q h < c ↔ Good G T ctr id ρ k p q h c
  | 0, p, q, h => by
    simp only [tab]
    constructor
    · intro hlt
      split_ifs at hlt with hc'
      · obtain ⟨rfl, rfl, hρ⟩ := hc'
        exact ⟨[], le_rfl, rfl, rfl, by simpa using hρ, by simp [cedges]⟩
      · exact absurd hlt (not_lt.mpr le_top)
    · rintro ⟨l, hl, hsw, hh, hρ, -⟩
      have hl0 : l = [] := List.eq_nil_of_length_eq_zero (Nat.le_zero.mp hl)
      subst hl0
      cases hsw
      rw [if_pos ⟨rfl, by simpa [cedges] using hh.symm, hρ p (List.mem_cons_self ..)⟩]
      exact hc
  | k + 1, p, q, h => by
    simp only [tab]
    constructor
    · intro hlt
      by_cases hρp : ρ q.1 ≤ ρ p.1
      · rw [if_pos hρp] at hlt
        rcases min_lt_iff.mp hlt with h0 | h0
        · by_cases hc' : p = q ∧ h = 0
          · obtain ⟨rfl, rfl⟩ := hc'
            exact ⟨[], by simp, rfl, rfl, by simp, by simp [cedges]⟩
          · rw [if_neg hc'] at h0
            exact absurd h0 (not_lt.mpr le_top)
        · obtain ⟨r, hr, hrlt⟩ := Finset.inf_lt_iff.mp h0
          have hstep : Step G T ctr p r := (Finset.mem_filter.mp hr).2
          unfold contrib at hrlt
          split_ifs at hrlt with hcr hh0
          · exact absurd hrlt (not_lt.mpr le_top)
          · obtain ⟨hk1, hk2⟩ := max_lt_iff.mp hrlt
            obtain ⟨l, hl, hsw, hcnt, hρl, hkl⟩ := (tab_lt_iff c hc k r q (h - 1)).mp hk2
            refine ⟨r :: l, by simp; omega, ⟨hstep, hsw⟩, ?_, ?_, ?_⟩
            · simp only [cedges, hcr, ne_eq, not_false_eq_true, if_true, List.singleton_append,
                List.length_cons, hcnt]
              omega
            · intro r' hr'
              rcases List.mem_cons.mp hr' with rfl | hr'
              · exact hρp
              · exact hρl r' hr'
            · intro e he
              simp only [cedges, hcr, ne_eq, not_false_eq_true, if_true, List.singleton_append,
                List.mem_cons] at he
              rcases he with rfl | he
              · simp only [stepVal, ne_eq, hcr, not_false_eq_true, if_true] at hk1
                exact hk1
              · exact hkl e he
          · obtain ⟨l, hl, hsw, hcnt, hρl, hkl⟩ := (tab_lt_iff c hc k r q h).mp hrlt
            rw [not_ne_iff] at hcr
            refine ⟨r :: l, by simp; omega, ⟨hstep, hsw⟩, ?_, ?_, ?_⟩
            · simp only [cedges, hcr, ne_eq, not_true_eq_false, if_false, List.nil_append, hcnt]
            · intro r' hr'
              rcases List.mem_cons.mp hr' with rfl | hr'
              · exact hρp
              · exact hρl r' hr'
            · intro e he
              simp only [cedges, hcr, ne_eq, not_true_eq_false, if_false, List.nil_append] at he
              exact hkl e he
      · rw [if_neg hρp] at hlt
        exact absurd hlt (not_lt.mpr le_top)
    · rintro ⟨l, hl, hsw, hh, hρ, hk⟩
      rw [if_pos (hρ p (List.mem_cons_self ..))]
      cases l with
      | nil =>
        cases hsw
        refine min_lt_iff.mpr (Or.inl ?_)
        rw [if_pos ⟨rfl, by simpa [cedges] using hh.symm⟩]
        exact hc
      | cons r l =>
        obtain ⟨hstep, hsw'⟩ := hsw
        refine min_lt_iff.mpr (Or.inr (Finset.inf_lt_iff.mpr ⟨r,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hstep⟩, ?_⟩))
        have hρ' : ∀ r' ∈ r :: l, ρ q.1 ≤ ρ r'.1 := fun r' hr' => hρ r' (List.mem_cons_of_mem _ hr')
        unfold contrib
        by_cases hcr : ctr p.1 ≠ ctr r.1
        · simp only [cedges, hcr, ne_eq, not_false_eq_true, if_true, List.singleton_append,
            List.length_cons, List.mem_cons] at hh hk
          rw [if_pos hcr, if_neg (by omega)]
          refine max_lt_iff.mpr ⟨?_, ?_⟩
          · simp only [stepVal, ne_eq, hcr, not_false_eq_true, if_true]
            exact hk _ (Or.inl rfl)
          · refine (tab_lt_iff c hc k r q (h - 1)).mpr ⟨l, by simp at hl; omega, hsw', by omega, hρ',
              fun e he => hk e (Or.inr he)⟩
        · rw [not_ne_iff] at hcr
          simp only [cedges, hcr, ne_eq, not_true_eq_false, if_false, List.nil_append] at hh hk
          rw [if_neg (by rw [hcr]; exact fun h => h rfl)]
          exact (tab_lt_iff c hc k r q h).mpr ⟨l, by simp at hl; omega, hsw', hh, hρ', hk⟩

/-- An entry is smaller than a key `κ` exactly when a special walk counted by it has all
crossing keys smaller than `κ`. -/
theorem tab_lt_key_iff (k : ℕ) (p q : V × S3) (h : ℕ) (κ : Key) :
    tab G T ctr id ρ k p q h < ((κ : WithBot Key) : Val) ↔
      ∃ l : List (V × S3), l.length ≤ k ∧ SW G T ctr p q l ∧ (cedges ctr p l).length = h ∧
        (∀ r ∈ p :: l, ρ q.1 ≤ ρ r.1) ∧ ∀ e ∈ cedges ctr p l, key5 T ctr id e < κ := by
  rw [tab_lt_iff G T ctr id ρ _ (bot_lt_key κ)]
  simp only [Good, key_lt_key]

/-- An entry is finite exactly when it counts a special walk. -/
theorem tab_lt_top_iff (k : ℕ) (p q : V × S3) (h : ℕ) :
    tab G T ctr id ρ k p q h < ⊤ ↔
      ∃ l : List (V × S3), l.length ≤ k ∧ SW G T ctr p q l ∧ (cedges ctr p l).length = h ∧
        (∀ r ∈ p :: l, ρ q.1 ≤ ρ r.1) := by
  rw [tab_lt_iff G T ctr id ρ _ bot_lt_top]
  simp only [Good, WithTop.coe_lt_top, implies_true, and_true]

/-! ## The deletion rule with tables -/

/-- The deletion rule with the tables after `k` iterations. -/
def DelF (k L : ℕ) (x y : V) : Prop :=
  ∃ (m : V) (t : S3) (h₁ h₂ : ℕ), h₁ + h₂ + 1 ≤ L ∧
    max (tab G T ctr id ρ k (ctr x, .C) (m, t) h₁) (tab G T ctr id ρ k (ctr y, .C) (m, flip t) h₂) <
      ((key5 T ctr id (x, y) : WithBot Key) : Val)

theorem length_le_of_sw_C (hfix : ∀ u ∈ T, ctr u = u) (hctr : ∀ v, ctr v ∈ T)
    {a : V} {q : V × S3} {l : List (V × S3)} (h : SW G T ctr (a, .C) q l) :
    l.length + 1 ≤ 3 * (cedges ctr (a, .C) l).length + 2 := by
  have := length_le_aux hfix hctr h
  have := pot_le q.2
  have e : pot (a, S3.C).2 = 1 := rfl
  omega

theorem delF_iff_delC (hfix : ∀ u ∈ T, ctr u = u) (hctr : ∀ v, ctr v ∈ T)
    (hadj : ∀ u ∉ T, G.Adj u (ctr u)) (L : ℕ) (x y : V) :
    DelF G T ctr id ρ (3 * L - 2) L x y ↔ DelC G T ctr id L (x, y) := by
  rw [← delS_iff_delC id hfix hctr hadj ρ L x y]
  constructor
  · rintro ⟨m, t, h₁, h₂, hL, hlt⟩
    obtain ⟨hl₁, hl₂⟩ := max_lt_iff.mp hlt
    obtain ⟨l₁, -, hs₁, hc₁, hρ₁, hk₁⟩ := (tab_lt_key_iff G T ctr id ρ _ _ _ _ _).mp hl₁
    obtain ⟨l₂, -, hs₂, hc₂, hρ₂, hk₂⟩ := (tab_lt_key_iff G T ctr id ρ _ _ _ _ _).mp hl₂
    exact ⟨m, t, flip t, l₁, l₂, rfl, hs₁, hs₂, hρ₁, hρ₂, by omega, hk₁, hk₂⟩
  · rintro ⟨m, t₁, t₂, l₁, l₂, hct, hs₁, hs₂, hρ₁, hρ₂, hL, hk₁, hk₂⟩
    have hb₁ := length_le_of_sw_C G T ctr hfix hctr hs₁
    have hb₂ := length_le_of_sw_C G T ctr hfix hctr hs₂
    refine ⟨m, t₁, _, _, hL, max_lt_iff.mpr ⟨?_, ?_⟩⟩
    · exact (tab_lt_key_iff G T ctr id ρ _ _ _ _ _).mpr ⟨l₁, by omega, hs₁, rfl, hρ₁, hk₁⟩
    · rw [hct] at hs₂
      exact (tab_lt_key_iff G T ctr id ρ _ _ _ _ _).mpr ⟨l₂, by omega, hs₂, rfl, hρ₂, hk₂⟩

/-! ## Finite entries lie in the weak reachability sets -/

/-- `m` is weakly `k`-reachable from `v`: a walk of `G` from `v` to `m` with at most `k` edges
has no vertex of smaller rank than `m`. -/
def WReach (k : ℕ) (v m : V) : Prop :=
  ∃ W : G.Walk v m, W.length ≤ k ∧ ∀ u ∈ W.support, ρ m ≤ ρ u

theorem walk_of_sw : ∀ {p q : V × S3} {l : List (V × S3)}, SW G T ctr p q l →
    ∃ W : G.Walk p.1 q.1, W.length = l.length ∧ ∀ u ∈ W.support, ∃ r ∈ p :: l, r.1 = u
  | _, _, [], h => by
    cases h
    exact ⟨Walk.nil, rfl, by simp⟩
  | p, q, r :: l, h => by
    obtain ⟨W, hW, hsup⟩ := walk_of_sw h.2
    refine ⟨Walk.cons h.1.1 W, by simp [hW], ?_⟩
    intro u hu
    rw [Walk.support_cons, List.mem_cons] at hu
    rcases hu with rfl | hu
    · exact ⟨p, List.mem_cons_self .., rfl⟩
    · obtain ⟨r', hr', hu'⟩ := hsup u hu
      exact ⟨r', List.mem_cons_of_mem _ hr', hu'⟩

/-- A finite entry `tab k (v, s) (m, t) h` puts `m` into the weak `k`-reachability set of `v`. -/
theorem reach_of_tab_lt_top {k : ℕ} {v m : V} {s t : S3} {h : ℕ}
    (hlt : tab G T ctr id ρ k (v, s) (m, t) h < ⊤) : WReach G ρ k v m := by
  obtain ⟨l, hl, hsw, -, hρ⟩ := (tab_lt_top_iff G T ctr id ρ k _ _ h).mp hlt
  obtain ⟨W, hW, hsup⟩ := walk_of_sw G T ctr hsw
  refine ⟨W, by simp only at hW; omega, fun u hu => ?_⟩
  obtain ⟨r, hr, rfl⟩ := hsup u hu
  exact hρ r hr

theorem cedges_length_le : ∀ (p : V × S3) (l : List (V × S3)), (cedges ctr p l).length ≤ l.length
  | _, [] => by simp [cedges]
  | p, r :: l => by
    have := cedges_length_le r l
    simp only [cedges, List.length_append, List.length_cons]
    split_ifs <;> simp only [List.length_singleton, List.length_nil] <;> omega

/-- Entries with more crossing edges than iterations are infinite. -/
theorem tab_eq_top_of_lt {k : ℕ} {p q : V × S3} {h : ℕ} (hk : k < h) :
    tab G T ctr id ρ k p q h = ⊤ := by
  by_contra hne
  obtain ⟨l, hl, hsw, hc, -⟩ := (tab_lt_top_iff G T ctr id ρ k p q h).mp (lt_top_iff_ne_top.mpr hne)
  have := cedges_length_le ctr p l
  omega

end CdsTabRec
