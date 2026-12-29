import MinCutArray.Sparse

/-!
# The five class graph

The four class graph together with a fifth class `E`, a clique of weight `τ`, joined to the class `A` by a fixed
set `Ed` of edges of weight `1`.
-/

open Finset

namespace MinCutArray

variable {t : ℕ} [NeZero t]

/-- The vertices: the four classes and the class `E`. -/
abbrev Vx5 (t : ℕ) := Vx t ⊕ ZMod t

/-- The weight between a vertex of the four classes and a vertex of `E`. -/
def link (Ed : Finset (ZMod t × ZMod t)) (u : Vx t) (j : ZMod t) : ℕ :=
  if u.1 = .A ∧ (u.2, j) ∈ Ed then 1 else 0

def fgraph (τ : ℕ) (Ed : Finset (ZMod t × ZMod t)) (x : Cell t → Bool) : WGraph (Vx5 t) where
  w u v := match u, v with
    | .inl u, .inl v => (graph τ x).w u v
    | .inl u, .inr j => link Ed u j
    | .inr j, .inl u => link Ed u j
    | .inr i, .inr j => if i = j then 0 else τ
  symm := by
    rintro (u | i) (v | j)
    · exact (graph τ x).symm u v
    · rfl
    · rfl
    · simp [eq_comm]
  loopless := by
    rintro (u | i)
    · exact (graph τ x).loopless u
    · simp

/-- The listing positions. -/
abbrev K5 (Ed : Finset (ZMod t × ZMod t)) : Vx5 t → Type
  | .inl u => Slot t ⊕ {j : ZMod t // u.1 = .A ∧ (u.2, j) ∈ Ed}
  | .inr j => {z : ZMod t // z ≠ 0} ⊕ {a : ZMod t // (a, j) ∈ Ed}

instance (Ed : Finset (ZMod t × ZMod t)) (v : Vx5 t) : Fintype (K5 Ed v) := by
  rcases v with u | j <;> dsimp only [K5] <;> infer_instance

def nb5 (τ : ℕ) (Ed : Finset (ZMod t × ZMod t)) (x : Cell t → Bool) : (v : Vx5 t) → K5 Ed v → Vx5 t × ℕ
  | .inl u, p => Sum.elim (fun s => (.inl (slot τ x u s).1, (slot τ x u s).2)) (fun j => (.inr j.1, 1)) p
  | .inr j, p => Sum.elim (fun z => (.inr (j + z.1), τ)) (fun a => (.inl (.A, a.1), 1)) p

def bit5 (Ed : Finset (ZMod t × ZMod t)) : (v : Vx5 t) → K5 Ed v → Option (Cell t)
  | .inl u, p => Sum.elim (Sum.elim (fun _ => none) (fun j => some (cellOf u j))) (fun _ => none) p
  | .inr _, _ => none

/-- The listing of the five class graph. -/
def flisting (τ : ℕ) (hτ : 1 ≤ τ) (Ed : Finset (ZMod t × ZMod t)) : Listing (V := Vx5 t) (fgraph τ Ed) where
  K := K5 Ed
  nb := nb5 τ Ed
  bit := bit5 Ed
  weight x v p := by
    rcases v with u | j
    · rcases p with s | ⟨j, hj⟩
      · exact slot_weight τ hτ x u s
      · exact ⟨if_pos hj, Nat.one_pos⟩
    · rcases p with z | ⟨a, ha⟩
      · refine ⟨if_neg fun h => z.2 ?_, hτ⟩
        simpa using h.symm
      · exact ⟨if_pos ⟨rfl, ha⟩, Nat.one_pos⟩
  inj x v p p' h := by
    rcases v with u | j
    · rcases p with s | ⟨j, hj⟩ <;> rcases p' with s' | ⟨j', hj'⟩ <;>
        simp only [nb5, Sum.elim_inl, Sum.elim_inr, Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq] at h
      · rw [slot_inj τ x u s s' h]
      · subst h; rfl
    · rcases p with z | ⟨a, ha⟩ <;> rcases p' with z' | ⟨a', ha'⟩ <;>
        simp only [nb5, Sum.elim_inl, Sum.elim_inr, Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq, Prod.mk.injEq,
          true_and] at h
      · have : z = z' := Subtype.ext (add_left_cancel h)
        rw [this]
      · subst h; rfl
  surj x v u h := by
    rcases v with v | j <;> rcases u with u | i
    · obtain ⟨s, hs⟩ := slot_surj τ x v u h
      exact ⟨.inl s, congrArg Sum.inl hs⟩
    · have h' : 0 < link Ed v i := h
      unfold link at h'
      split_ifs at h' with he
      · exact ⟨.inr ⟨i, he⟩, rfl⟩
      · exact absurd h' (lt_irrefl 0)
    · have h' : 0 < link Ed u j := h
      unfold link at h'
      split_ifs at h' with he
      · obtain ⟨c, a⟩ := u
        obtain ⟨hc, he⟩ := he
        dsimp only at hc he
        subst hc
        exact ⟨.inr ⟨a, he⟩, rfl⟩
      · exact absurd h' (lt_irrefl 0)
    · have hij : j ≠ i := by
        rintro rfl
        simp [fgraph] at h
      exact ⟨.inl ⟨i - j, sub_ne_zero.2 hij.symm⟩, by simp [nb5]⟩
  dep x y v p h := by
    rcases v with u | j
    · rcases p with (z | k) | q
      · simp only [nb5, Sum.elim_inl, slot_inl τ x y u z]
      · have hb := h (cellOf u k) rfl
        simp only [nb5, Sum.elim_inl, slot_congr τ x y u k hb]
      · rfl
    · rfl

theorem fgraph_ratio (τ : ℕ) (hτ : 1 ≤ τ) (Ed : Finset (ZMod t × ZMod t)) (x : Cell t → Bool) :
    (fgraph τ Ed x).RatioAtMost τ := by
  have hl : ∀ u j, link Ed u j = 0 ∨ (1 ≤ link Ed u j ∧ link Ed u j ≤ τ) := by
    intro u j
    unfold link
    split_ifs <;> omega
  rintro (u | i) (v | j)
  · exact graph_ratio τ hτ x u v
  · exact hl u j
  · exact hl v i
  · simp only [fgraph]
    split_ifs <;> omega

/-! ## Cuts -/

theorem fcut (τ : ℕ) (Ed : Finset (ZMod t × ZMod t)) (x : Cell t → Bool) (X : Finset (Vx5 t)) :
    (fgraph τ Ed x).cut X = (graph τ x).cut X.toLeft
      + (∑ a ∈ X.toRight, ∑ b ∈ X.toRightᶜ, τ)
      + (Ed.filter fun p => ¬ ((Cls.A, p.1) ∈ X.toLeft ↔ p.2 ∈ X.toRight)).card := by
  classical
  have hR : (∑ a ∈ X.toRight, ∑ b ∈ X.toRightᶜ, τ)
      = ∑ i, ∑ j, if (Sum.inr i : Vx5 t) ∈ X ∧ Sum.inr j ∉ X then (fgraph τ Ed x).w (.inr i) (.inr j) else 0 := by
    have h : ∀ i j : ZMod t, (if (Sum.inr i : Vx5 t) ∈ X ∧ Sum.inr j ∉ X
        then (fgraph τ Ed x).w (.inr i) (.inr j) else 0)
        = if i ∈ X.toRight then (if j ∈ X.toRightᶜ then τ else 0) else 0 := by
      intro i j
      simp only [mem_compl, mem_toRight, ite_and]
      split_ifs with h1 h2 <;> try rfl
      exact if_neg fun (e : i = j) => h2 (e ▸ h1)
    simp only [h, sum_ite_irrel, sum_const_zero, sum_ite_mem, univ_inter]
  have hC : (Ed.filter fun p => ¬ ((Cls.A, p.1) ∈ X.toLeft ↔ p.2 ∈ X.toRight)).card
      = (∑ u, ∑ j, if (Sum.inl u : Vx5 t) ∈ X ∧ Sum.inr j ∉ X then (fgraph τ Ed x).w (.inl u) (.inr j) else 0)
        + ∑ j, ∑ u, if (Sum.inr j : Vx5 t) ∈ X ∧ Sum.inl u ∉ X then (fgraph τ Ed x).w (.inr j) (.inl u) else 0 := by
    rw [sum_comm (γ := ZMod t) (α := Vx t), ← sum_add_distrib]
    simp only [← sum_add_distrib]
    have h : ∀ (u : Vx t) (j : ZMod t),
        ((if (Sum.inl u : Vx5 t) ∈ X ∧ Sum.inr j ∉ X then (fgraph τ Ed x).w (.inl u) (.inr j) else 0)
          + if (Sum.inr j : Vx5 t) ∈ X ∧ Sum.inl u ∉ X then (fgraph τ Ed x).w (.inr j) (.inl u) else 0)
        = if ¬ ((Sum.inl u : Vx5 t) ∈ X ↔ Sum.inr j ∈ X) then link Ed u j else 0 := by
      intro u j
      by_cases h1 : (Sum.inl u : Vx5 t) ∈ X <;> by_cases h2 : (Sum.inr j : Vx5 t) ∈ X <;> simp [h1, h2, fgraph]
    simp only [h]
    rw [Fintype.sum_prod_type, Cls.sum_univ]
    have h0 : ∀ c : Cls, c ≠ .A → ∑ a : ZMod t, ∑ j, (if ¬ ((Sum.inl (c, a) : Vx5 t) ∈ X ↔ Sum.inr j ∈ X)
        then link Ed (c, a) j else 0) = 0 := by
      intro c hc
      simp [link, hc]
    rw [h0 .B (by decide), h0 .D (by decide), h0 .C (by decide)]
    simp only [add_zero]
    rw [← Fintype.sum_prod_type' (f := fun a j => if ¬ ((Sum.inl (Cls.A, a) : Vx5 t) ∈ X ↔ Sum.inr j ∈ X)
        then link Ed (Cls.A, a) j else 0)]
    rw [card_eq_sum_ones, sum_filter]
    rw [← sum_subset (subset_univ Ed)]
    · refine sum_congr rfl fun p hp => ?_
      simp [link, hp]
    · intro p _ hp
      simp [link, hp]
  have hL : (graph τ x).cut X.toLeft
      = ∑ u, ∑ v, if (Sum.inl u : Vx5 t) ∈ X ∧ Sum.inl v ∉ X then (fgraph τ Ed x).w (.inl u) (.inl v) else 0 := by
    rw [cut_eq_ite]
    simp only [mem_toLeft]
    rfl
  rw [hL, hR, hC]
  have hsplit := cut_ite (fgraph τ Ed x) X
  rw [hsplit]
  simp only [Fintype.sum_sum_type, sum_add_distrib]
  ring

/-- The shore `E`. -/
def Eshore (t : ℕ) [NeZero t] : Finset (Vx5 t) := univ.filter fun v => v.isRight

omit [NeZero t] in
theorem sum_tau (τ : ℕ) (s u : Finset (ZMod t)) : ∑ _a ∈ s, ∑ _b ∈ u, τ = s.card * u.card * τ := by
  simp [mul_assoc]

theorem fcut_E (τ : ℕ) (Ed : Finset (ZMod t × ZMod t)) (x : Cell t → Bool) :
    (fgraph τ Ed x).cut (Eshore t) = Ed.card ∧ (fgraph τ Ed x).cut (Eshore t)ᶜ = Ed.card := by
  have hL : (Eshore t).toLeft = ∅ := by ext; simp [Eshore]
  have hR : (Eshore t).toRight = univ := by ext; simp [Eshore]
  have hL' : (Eshore t)ᶜ.toLeft = univ := by ext; simp [Eshore]
  have hR' : (Eshore t)ᶜ.toRight = ∅ := by ext; simp [Eshore]
  have h0 : (graph τ x).cut ∅ = 0 := by simp [WGraph.cut]
  have h1 : (graph τ x).cut univ = 0 := by simp [WGraph.cut]
  constructor
  · rw [fcut, hL, hR, h0]
    simp
  · rw [fcut, hL', hR', h1]
    simp

/-- A nontrivial cut other than `E` and its complement has weight at least `2|x|`, and more than `2k` when
`|x| = k + 1`. -/
theorem fcut_ge (τ k : ℕ) (Ed : Finset (ZMod t × ZMod t)) (x : Cell t → Bool) (hE : Ed.card = 2 * k)
    (hk : 2 * k + 2 ≤ τ * (t - 1)) (hk' : 2 * k + 2 ≤ t * t) (hx : wtX x ≤ k + 1) (X : Finset (Vx5 t))
    (hX : X.Nonempty) (hX' : Xᶜ.Nonempty) (h1 : X ≠ Eshore t) (h2 : X ≠ (Eshore t)ᶜ) :
    2 * wtX x ≤ (fgraph τ Ed x).cut X ∧ (wtX x = k + 1 → 2 * k < (fgraph τ Ed x).cut X) := by
  classical
  have big : τ * (t - 1) ≤ (fgraph τ Ed x).cut X →
      2 * wtX x ≤ (fgraph τ Ed x).cut X ∧ (wtX x = k + 1 → 2 * k < (fgraph τ Ed x).cut X) := by
    intro h
    exact ⟨by omega, fun _ => by omega⟩
  by_cases hsplit : ∃ c i j, (c, i) ∈ X.toLeft ∧ (c, j) ∉ X.toLeft
  · obtain ⟨c, i, j, hi, hj⟩ := hsplit
    refine big ((cut_ge_split τ x _ c i j hi hj).trans ?_)
    rw [fcut]
    omega
  by_cases hR : X.toRight.Nonempty ∧ X.toRightᶜ.Nonempty
  · refine big ?_
    have hs : 1 ≤ X.toRight.card := card_pos.2 hR.1
    have hs' : 1 ≤ X.toRightᶜ.card := card_pos.2 hR.2
    have hsum : X.toRight.card + X.toRightᶜ.card = t := by rw [card_add_card_compl, ZMod.card]
    have hnum : t - 1 ≤ X.toRight.card * X.toRightᶜ.card := by
      obtain ⟨p, hp⟩ := Nat.exists_eq_add_of_le hs
      obtain ⟨r, hr⟩ := Nat.exists_eq_add_of_le hs'
      rw [hp, hr] at hsum ⊢
      have : t - 1 = p + r + 1 := by omega
      rw [this]
      nlinarith [Nat.zero_le (p * r)]
    have := Nat.mul_le_mul_left τ hnum
    rw [fcut, sum_tau, mul_comm (_ * _) τ]
    omega
  push Not at hsplit
  obtain ⟨b, hb⟩ : ∃ b : Bool, ∀ j : ZMod t, j ∈ X.toRight ↔ b = true := by
    by_cases h : X.toRight.Nonempty
    · refine ⟨true, fun j => ⟨fun _ => rfl, fun _ => ?_⟩⟩
      by_contra hj
      have : X.toRightᶜ = ∅ := not_nonempty_iff_eq_empty.1 fun h' => hR ⟨h, h'⟩
      have hj' : j ∈ X.toRightᶜ := mem_compl.2 hj
      simp [this] at hj'
    · refine ⟨false, fun j => ⟨fun hj => absurd ⟨j, hj⟩ h, fun hj => by simp at hj⟩⟩
  by_cases hL : X.toLeft.Nonempty ∧ X.toLeftᶜ.Nonempty
  · have h := (isMinCut τ x (by omega) (by omega)).2 X.toLeft hL.1 hL.2
    have : 2 * wtX x ≤ (fgraph τ Ed x).cut X := by
      rw [fcut]
      omega
    exact ⟨this, fun _ => by omega⟩
  exfalso
  have hcases : X.toLeft = ∅ ∨ X.toLeft = univ := by
    by_cases h : X.toLeft.Nonempty
    · right
      have : X.toLeftᶜ = ∅ := not_nonempty_iff_eq_empty.1 fun h' => hL ⟨h, h'⟩
      simpa using congrArg compl this
    · exact Or.inl (not_nonempty_iff_eq_empty.1 h)
  have hinl : ∀ u : Vx t, (Sum.inl u : Vx5 t) ∈ X ↔ u ∈ X.toLeft := fun u => mem_toLeft.symm
  have hinr : ∀ j : ZMod t, (Sum.inr j : Vx5 t) ∈ X ↔ b = true := fun j => mem_toRight.symm.trans (hb j)
  rcases hcases with hc | hc <;> cases b
  · obtain ⟨u | j, hv⟩ := hX
    · rw [hinl, hc] at hv
      simp at hv
    · rw [hinr] at hv
      simp at hv
  · apply h1
    ext (u | j)
    · simp [Eshore, hinl, hc]
    · simp [Eshore, hinr]
  · apply h2
    ext (u | j)
    · simp [Eshore, hinl, hc]
    · simp [Eshore, hinr]
  · obtain ⟨u | j, hv⟩ := hX'
    · rw [mem_compl, hinl, hc] at hv
      exact hv (mem_univ _)
    · rw [mem_compl, hinr] at hv
      exact hv rfl

/-- The shore `A ∪ C ∪ E` has weight `2|x|`. -/
theorem fcut_ACE (τ : ℕ) (Ed : Finset (ZMod t × ZMod t)) (x : Cell t → Bool) :
    ∃ X : Finset (Vx5 t), X.Nonempty ∧ Xᶜ.Nonempty ∧ (fgraph τ Ed x).cut X = 2 * wtX x := by
  classical
  let Y : Finset (Vx t) := univ.filter fun v => v.1 = .A ∨ v.1 = .C
  have hY : (graph τ x).cut Y = 2 * wtX x := by
    rw [cut_union τ x _ (fun c => decide (c = .A ∨ c = .C)) (by intro c i; simp [Y])]
    simp [Cls.sum_univ, mass_ab, mass_ad, mass_cb, mass_cd]
    omega
  refine ⟨Y.disjSum univ, ⟨.inr 0, by simp⟩, ⟨.inl (.B, 0), by simp [Y]⟩, ?_⟩
  rw [fcut, toLeft_disjSum, toRight_disjSum, hY]
  have : (Ed.filter fun p => ¬ ((Cls.A, p.1) ∈ Y ↔ p.2 ∈ (univ : Finset (ZMod t)))) = ∅ := by
    refine filter_eq_empty_iff.2 fun p _ => ?_
    simp [Y]
  rw [this]
  simp

end MinCutArray
