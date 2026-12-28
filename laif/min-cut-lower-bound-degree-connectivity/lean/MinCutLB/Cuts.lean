import MinCutLB.Family

/-!
# Cuts, edge connectivity and degrees of the five class family
-/

open Finset

namespace MinCutLB

open MinCutArray

variable {t d p : ℕ} [NeZero t]

/-- The Hamming weight of an input. -/
def weight (x : Cell t d → Bool) : ℕ := ∑ c, ind (x c)

/-- The cut counts the list positions leading out of the shore. -/
theorem cut_eq_sum (hd : d + 1 ≤ t) (x : Cell t d → Bool) (X : Finset (Vx t)) :
    (graph p hd x).cut X = ∑ u ∈ X, ∑ s : Slot t d p u, if nbr x u s ∈ X then 0 else 1 := by
  refine sum_congr rfl fun u _ => ?_
  have h1 : ∀ v, (graph p hd x).w u v = ∑ s : Slot t d p u, if nbr x u s = v then 1 else 0 := by
    intro v
    change (if _ then 1 else 0) = _
    split_ifs with h
    · obtain ⟨s, hs⟩ := h
      rw [sum_eq_single s]
      · simp [hs]
      · intro s' _ hne
        rw [if_neg]
        intro h'
        exact hne (nbr_injective hd x u (h'.trans hs.symm))
      · simp
    · symm
      refine sum_eq_zero fun s _ => ?_
      rw [if_neg]
      exact fun h' => h ⟨s, h'⟩
  simp only [h1]
  rw [sum_comm]
  refine sum_congr rfl fun s _ => ?_
  rw [sum_ite_eq]
  by_cases h : nbr x u s ∈ X <;> simp [h]

/-! ## Cuts that split a class -/

/-- A cut that splits a class has at least `d / 2` edges. -/
theorem cut_ge_split (hd : d + 1 ≤ t) (x : Cell t d → Bool) (X : Finset (Vx t)) (k : Cls) (i j : ZMod t)
    (hi : (k, i) ∈ X) (hj : (k, j) ∉ X) : d / 2 ≤ (graph p hd x).cut X := by
  classical
  obtain ⟨a, ha, ha'⟩ : ∃ a : ZMod t, (k, a) ∈ X ∧ (k, a + 1) ∉ X := by
    by_contra h
    push Not at h
    have : ∀ n : ℕ, (k, i + (n : ZMod t)) ∈ X := by
      intro n
      induction n with
      | zero => simpa using hi
      | succ n ih =>
        rw [Nat.cast_succ, ← add_assoc]
        exact h _ ih
    have := this (j - i).val
    rw [ZMod.natCast_zmod_val, add_sub_cancel] at this
    exact hj this
  let e : Fin (d / 2 + 1) → Vx t := fun m => (k, a + (m.val : ZMod t))
  have einj : Function.Injective e := by
    intro m n h
    have h' := add_left_cancel (congrArg Prod.snd h)
    have hm := m.2
    have hn := n.2
    rw [ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at h'
    exact Fin.ext h'
  have adj : ∀ m n, m ≠ n → (graph p hd x).w (e m) (e n) = 1 := by
    have key : ∀ m n : Fin (d / 2 + 1), m.val < n.val → (graph p hd x).w (e m) (e n) = 1 := by
      intro m n h
      have hn := n.2
      have : nbr x (e m) (.inl (.inl ⟨n.val - m.val - 1, by omega⟩) : Slot t d p (e m)) = e n := by
        refine Prod.ext rfl ?_
        show a + (m.val : ZMod t) + ((n.val - m.val - 1 + 1 : ℕ) : ZMod t) = a + (n.val : ZMod t)
        rw [add_assoc, ← Nat.cast_add, show m.val + (n.val - m.val - 1 + 1) = n.val by omega]
      rw [← this]
      exact graph_w_nbr hd x _ _
    intro m n h
    rcases lt_or_gt_of_ne (fun h' => h (Fin.ext h')) with h' | h'
    · exact key m n h'
    · rw [(graph p hd x).symm]
      exact key n m h'
  let U : Finset (Fin (d / 2 + 1)) := univ.filter fun m => e m ∈ X
  have hU : 1 ≤ U.card := card_pos.2 ⟨0, mem_filter.2 ⟨mem_univ _, by simpa [e] using ha⟩⟩
  have hU' : d / 2 = 0 ∨ 1 ≤ Uᶜ.card := by
    by_cases h0 : d / 2 = 0
    · exact Or.inl h0
    · refine Or.inr (card_pos.2 ⟨⟨1, by omega⟩, mem_compl.2 fun h => ha' ?_⟩)
      simpa [e] using (mem_filter.1 h).2
  have hsum : U.card + Uᶜ.card = d / 2 + 1 := by rw [card_add_card_compl, Fintype.card_fin]
  have hnum : d / 2 ≤ U.card * Uᶜ.card := by
    rcases hU' with h0 | h1
    · omega
    · obtain ⟨q, hq⟩ := Nat.exists_eq_add_of_le hU
      obtain ⟨r, hr⟩ := Nat.exists_eq_add_of_le h1
      rw [hq, hr] at hsum ⊢
      have : d / 2 = q + r + 1 := by omega
      rw [this]
      nlinarith [Nat.zero_le (q * r)]
  have hsub : U.map ⟨e, einj⟩ ⊆ X := by
    intro u hu
    obtain ⟨m, hm, rfl⟩ := mem_map.1 hu
    exact (mem_filter.1 hm).2
  have hsub' : Uᶜ.map ⟨e, einj⟩ ⊆ Xᶜ := by
    intro u hu
    obtain ⟨m, hm, rfl⟩ := mem_map.1 hu
    rw [mem_compl] at hm ⊢
    exact fun h => hm (mem_filter.2 ⟨mem_univ _, h⟩)
  calc d / 2 ≤ U.card * Uᶜ.card := hnum
    _ = ∑ m ∈ U, ∑ n ∈ Uᶜ, (graph p hd x).w (e m) (e n) := by
      rw [sum_congr rfl fun m hm => sum_congr rfl fun n hn =>
        adj m n (fun h => (mem_compl.1 hn) (h ▸ hm))]
      simp
    _ = ∑ u ∈ U.map ⟨e, einj⟩, ∑ v ∈ Uᶜ.map ⟨e, einj⟩, (graph p hd x).w u v := by
      simp only [sum_map]; rfl
    _ ≤ ∑ u ∈ U.map ⟨e, einj⟩, ∑ v ∈ Xᶜ, (graph p hd x).w u v :=
      sum_le_sum fun u _ => sum_le_sum_of_subset hsub'
    _ ≤ (graph p hd x).cut X := sum_le_sum_of_subset hsub

/-! ## Unions of classes -/

theorem card_below (m : ℕ) (hm : m ≤ t) : (univ.filter fun i : ZMod t => i.val < m).card = m := by
  have h : (univ.filter fun i : ZMod t => i.val < m) = (range m).image (fun n : ℕ => (n : ZMod t)) := by
    ext i
    simp only [mem_filter, mem_univ, true_and, mem_image, mem_range]
    constructor
    · intro hi
      exact ⟨i.val, hi, ZMod.natCast_zmod_val i⟩
    · rintro ⟨n, hn, rfl⟩
      rwa [ZMod.val_natCast_of_lt (by omega)]
  rw [h, card_image_of_injOn, card_range]
  intro a ha b hb hab
  have ha' := mem_range.1 ha
  have hb' := mem_range.1 hb
  have := congrArg ZMod.val hab
  simpa only [ZMod.val_natCast_of_lt (show a < t by omega),
    ZMod.val_natCast_of_lt (show b < t by omega)] using this

/-- Summing over the vertices of a class other than `Z` and the cells through them is summing over the cells. -/
theorem sum_cells (k : Cls) (hk : k ≠ .Z) (f : Cell t d → ℕ) :
    ∑ i : ZMod t, ∑ c : {c : Cell t d // k ≠ .Z ∧ corner k c = i}, f c.1 = ∑ c, f c := by
  rw [← sum_fiberwise univ (corner k) f]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_subtype (p := fun c => k ≠ .Z ∧ corner k c = i) (univ.filter fun c => corner k c = i)]
  intro c
  simp [hk]

/-- The number of edges of one cell with bit `b` that leave the union of the classes marked by `S`. -/
def crossing (S : Cls → Bool) (b : Bool) : ℕ :=
  ∑ k : Cls, if k ≠ .Z ∧ S k = true ∧ S (mate b k) = false then 1 else 0

/-- The size of a cut that contains or avoids each class. -/
theorem cut_union (hd : d + 1 ≤ t) (hp : 2 * p ≤ t) (x : Cell t d → Bool) (X : Finset (Vx t)) (S : Cls → Bool)
    (hX : ∀ k i, (k, i) ∈ X ↔ S k = true) :
    (graph p hd x).cut X = (∑ c, crossing S (x c)) + if S .A = S .Z then 0 else 2 * p := by
  rw [cut_eq_sum]
  have hXsum : ∀ f : Vx t → ℕ, ∑ u ∈ X, f u = ∑ k, ∑ i, if S k = true then f (k, i) else 0 := by
    intro f
    rw [← Fintype.sum_prod_type' (fun k i => if S k = true then f (k, i) else 0), ← sum_filter]
    refine sum_congr ?_ fun _ _ => rfl
    ext ⟨k, i⟩
    simp [hX]
  rw [hXsum]
  have inner : ∀ (k : Cls) (i : ZMod t), S k = true →
      (∑ s : Slot t d p (k, i), if nbr x (k, i) s ∈ X then 0 else 1)
        = (∑ c : {c : Cell t d // k ≠ .Z ∧ corner k c = i}, if S (mate (x c.1) k) = false then 1 else 0)
          + ∑ _w : {w : Cls // (k = .A ∧ w = .Z ∨ k = .Z ∧ w = .A) ∧ i.val < 2 * p},
              if S k = S (if k = .A then .Z else .A) then 0 else 1 := by
    intro k i hS
    rw [Fintype.sum_sum_type]
    have h0 : (∑ z : Fin (d / 2) ⊕ Fin (d / 2), if nbr x (k, i) (.inl z : Slot t d p (k, i)) ∈ X then 0 else 1)
        = 0 := by
      refine sum_eq_zero fun z _ => ?_
      rw [if_pos]
      exact (hX _ _).2 hS
    rw [h0, zero_add, Fintype.sum_sum_type]
    congr 1
    · refine sum_congr rfl fun c _ => ?_
      simp only [nbr, hX]
      cases S (mate (x c.1) k) <;> simp
    · refine sum_congr rfl fun w _ => ?_
      have hw : w.1 = if k = .A then .Z else .A := by
        rcases w.2.1 with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · rw [if_pos h1, h2]
        · rw [if_neg (by have h1 : k = .Z := h1; rw [h1]; decide), h2]
      simp only [nbr, hX, hw, hS]
      cases S (if k = .A then .Z else .A) <;> simp
  have split : ∀ k : Cls, (∑ i : ZMod t, if S k = true then
        (∑ s : Slot t d p (k, i), if nbr x (k, i) s ∈ X then 0 else 1) else 0)
      = (∑ c, if k ≠ .Z ∧ S k = true ∧ S (mate (x c) k) = false then 1 else 0)
        + if (k = .A ∨ k = .Z) ∧ S k = true ∧ S (if k = .A then .Z else .A) = false then 2 * p else 0 := by
    intro k
    by_cases hS : S k = true
    swap
    · simp [hS]
    simp only [hS, if_true, true_and, and_true]
    rw [sum_congr rfl fun i _ => inner k i hS, sum_add_distrib]
    congr 1
    · by_cases hk : k = .Z
      · subst hk
        have : ∀ i : ZMod t, IsEmpty {c : Cell t d // Cls.Z ≠ Cls.Z ∧ corner .Z c = i} :=
          fun i => ⟨fun c => c.2.1 rfl⟩
        simp
      · simp only [ne_eq, hk, not_false_eq_true, true_and]
        exact sum_cells k hk fun c => if S (mate (x c) k) = false then 1 else 0
    · have e : ∀ i : ZMod t,
          (∑ _w : {w : Cls // (k = .A ∧ w = .Z ∨ k = .Z ∧ w = .A) ∧ i.val < 2 * p},
              if S k = S (if k = .A then .Z else .A) then 0 else 1)
            = Fintype.card {w : Cls // (k = .A ∧ w = .Z ∨ k = .Z ∧ w = .A) ∧ i.val < 2 * p}
              * (if S (if k = .A then .Z else .A) = false then 1 else 0) := by
        intro i
        rw [sum_const, card_univ, smul_eq_mul, hS]
        cases S (if k = .A then .Z else .A) <;> simp
      rw [sum_congr rfl fun i _ => e i, ← sum_mul]
      by_cases hk : k = .A ∨ k = .Z
      · have hcard : ∀ i : ZMod t,
            Fintype.card {w : Cls // (k = .A ∧ w = .Z ∨ k = .Z ∧ w = .A) ∧ i.val < 2 * p}
              = if i.val < 2 * p then 1 else 0 := by
          intro i
          split_ifs with hi
          · rw [Fintype.card_eq_one_iff]
            rcases hk with rfl | rfl
            · exact ⟨⟨.Z, Or.inl ⟨rfl, rfl⟩, hi⟩, fun w => Subtype.ext (by
                rcases w.2.1 with ⟨_, h⟩ | ⟨h, _⟩
                · exact h
                · cases h)⟩
            · exact ⟨⟨.A, Or.inr ⟨rfl, rfl⟩, hi⟩, fun w => Subtype.ext (by
                rcases w.2.1 with ⟨h, _⟩ | ⟨_, h⟩
                · cases h
                · exact h)⟩
          · rw [Fintype.card_eq_zero_iff]
            exact ⟨fun w => hi w.2.2⟩
        rw [sum_congr rfl fun i _ => hcard i, sum_boole, card_below _ hp]
        cases S (if k = .A then .Z else .A) <;> simp [hk]
      · have : ∀ i : ZMod t,
            Fintype.card {w : Cls // (k = .A ∧ w = .Z ∨ k = .Z ∧ w = .A) ∧ i.val < 2 * p} = 0 := by
          intro i
          rw [Fintype.card_eq_zero_iff]
          exact ⟨fun w => hk (w.2.1.imp And.left And.left)⟩
        simp [this, hk]
  simp only [split]
  rw [sum_add_distrib]
  congr 1
  · rw [sum_comm]
    rfl
  · simp only [Cls.sum_univ, reduceCtorEq, or_false, false_or, or_self, false_and, true_and, if_true,
      if_false, add_zero, zero_add]
    cases S .A <;> cases S .Z <;> simp

theorem sum_by_bit (x : Cell t d → Bool) (g : Bool → ℕ) :
    ∑ c, g (x c) = weight x * g true + (t * d - weight x) * g false := by
  have h : ∀ c, g (x c) = ind (x c) * g true + nind (x c) * g false := by
    intro c
    cases x c <;> simp [ind, nind]
  have h1 : weight x + ∑ c, nind (x c) = t * d := by
    unfold weight
    rw [← sum_add_distrib]
    have : ∀ c : Cell t d, ind (x c) + nind (x c) = 1 := by
      intro c
      cases x c <;> rfl
    simp [this, ZMod.card]
  rw [sum_congr rfl fun c _ => h c, sum_add_distrib, ← sum_mul, ← sum_mul,
    show t * d - weight x = ∑ c, nind (x c) by omega]
  rfl

/-! ## Edge connectivity -/

/-- The conditions on the parameters: `d ≥ 4` even, `t ≥ d + 1`, `1 ≤ p ≤ d / 4`. -/
structure Params (t d p : ℕ) : Prop where
  even : Even d
  four : 4 ≤ d
  lt : d + 1 ≤ t
  pos : 1 ≤ p
  le : 4 * p ≤ d

theorem Params.cells (h : Params t d p) : 20 * p ≤ t * d := by
  have h1 := h.le
  have h2 := h.lt
  have h3 := h.four
  calc 20 * p = 5 * (4 * p) := by ring
    _ ≤ t * d := Nat.mul_le_mul (by omega) h1

theorem Params.two_le (h : Params t d p) : 2 * p ≤ t := by
  have h1 := h.le
  have h2 := h.lt
  omega

/-- Every nontrivial cut has at least `min (2p) (2 |x|)` edges. -/
theorem le_cut (h : Params t d p) (x : Cell t d → Bool) (hw : weight x ≤ p + 1) (X : Finset (Vx t))
    (hX : X.Nonempty) (hX' : Xᶜ.Nonempty) : min (2 * p) (2 * weight x) ≤ (graph p h.lt x).cut X := by
  classical
  by_cases hsplit : ∃ k i j, (k, i) ∈ X ∧ (k, j) ∉ X
  · obtain ⟨k, i, j, hi, hj⟩ := hsplit
    have := cut_ge_split (p := p) h.lt x X k i j hi hj
    have := h.le
    omega
  push Not at hsplit
  obtain ⟨S, hS⟩ : ∃ S : Cls → Bool, ∀ k i, (k, i) ∈ X ↔ S k = true := by
    refine ⟨fun k => decide ((k, (0 : ZMod t)) ∈ X), fun k i => ?_⟩
    simp only [decide_eq_true_eq]
    exact ⟨fun h => hsplit k i 0 h, fun h => hsplit k 0 i h⟩
  obtain ⟨⟨k₁, i₁⟩, hu⟩ := hX
  obtain ⟨⟨k₂, i₂⟩, hv⟩ := hX'
  have hT : S k₁ = true := (hS k₁ i₁).1 hu
  have hF : S k₂ = false := by
    have : ¬ S k₂ = true := fun h => (mem_compl.1 hv) ((hS k₂ i₂).2 h)
    simpa using this
  rw [cut_union h.lt h.two_le x X S hS, sum_by_bit x (crossing S)]
  have hN := h.cells
  have hp1 := h.pos
  obtain ⟨M, hM⟩ : ∃ M, t * d - weight x = M := ⟨_, rfl⟩
  have hM' : p ≤ M := by omega
  rw [hM]
  have hTF : (S .A = true ∨ S .B = true ∨ S .C = true ∨ S .D = true ∨ S .Z = true) ∧
      (S .A = false ∨ S .B = false ∨ S .C = false ∨ S .D = false ∨ S .Z = false) := by
    constructor
    · cases k₁ <;> simp [hT]
    · cases k₂ <;> simp [hF]
  simp only [crossing, Cls.sum_univ, mate]
  rcases Bool.eq_false_or_eq_true (S .A) with ha | ha <;> rcases Bool.eq_false_or_eq_true (S .B) with hb | hb <;>
    rcases Bool.eq_false_or_eq_true (S .C) with hc | hc <;> rcases Bool.eq_false_or_eq_true (S .D) with hd | hd <;>
    rcases Bool.eq_false_or_eq_true (S .Z) with hz | hz <;>
    simp [ha, hb, hc, hd, hz] at hTF ⊢ <;> omega

/-- The cut around the class `Z` has `2p` edges. -/
theorem cut_Z (h : Params t d p) (x : Cell t d → Bool) :
    (graph p h.lt x).cut (univ.filter fun v => v.1 = .Z) = 2 * p := by
  rw [cut_union h.lt h.two_le x _ (fun k => decide (k = .Z)) (by intro k i; simp)]
  have : ∀ b, crossing (fun k => decide (k = .Z)) b = 0 := by
    intro b
    refine sum_eq_zero fun k _ => if_neg ?_
    rintro ⟨h1, h2, _⟩
    exact h1 (by simpa using h2)
  simp [this]

/-- The cut around `A`, `C`, `Z` has `2 |x|` edges. -/
theorem cut_ACZ (h : Params t d p) (x : Cell t d → Bool) :
    (graph p h.lt x).cut (univ.filter fun v => v.1 = .A ∨ v.1 = .C ∨ v.1 = .Z) = 2 * weight x := by
  rw [cut_union h.lt h.two_le x _ (fun k => decide (k = .A ∨ k = .C ∨ k = .Z)) (by intro k i; simp),
    sum_by_bit x (crossing _)]
  have h1 : crossing (fun k => decide (k = .A ∨ k = .C ∨ k = .Z)) true = 2 := by
    unfold crossing; rw [Cls.sum_univ]; simp [mate]
  have h0 : crossing (fun k => decide (k = .A ∨ k = .C ∨ k = .Z)) false = 0 := by
    unfold crossing; rw [Cls.sum_univ]; simp [mate]
  rw [h1, h0]
  simp [mul_comm]

/-- `m` is the size of a minimum cut separating `s` from `u`. -/
def IsMinSTCut {V : Type} [Fintype V] [DecidableEq V] (G : WGraph V) (s u : V) (m : ℕ) : Prop :=
  (∃ X : Finset V, s ∈ X ∧ u ∉ X ∧ G.cut X = m) ∧ ∀ X : Finset V, s ∈ X → u ∉ X → m ≤ G.cut X

/-- The source `Z_{t-1}`. -/
def src (t : ℕ) : Vx t := (.Z, -1)

/-- The target `B_0`. -/
def tgt (t : ℕ) : Vx t := (.B, 0)

/-- Both values: the minimum is attained by cuts separating `Z_{t-1}` from `B_0`. -/
theorem exists_st_cut (h : Params t d p) (x : Cell t d → Bool) :
    ∃ X : Finset (Vx t), src t ∈ X ∧ tgt t ∉ X ∧ (graph p h.lt x).cut X = min (2 * p) (2 * weight x) := by
  rcases le_total (2 * p) (2 * weight x) with hle | hle
  · exact ⟨univ.filter fun v : Vx t => v.1 = .Z, by simp [src], by simp [tgt], by rw [cut_Z h, min_eq_left hle]⟩
  · exact ⟨univ.filter fun v : Vx t => v.1 = .A ∨ v.1 = .C ∨ v.1 = .Z, by simp [src], by simp [tgt],
      by rw [cut_ACZ h, min_eq_right hle]⟩

/-- **Proposition C.** The edge connectivity is `min (2p) (2 |x|)`. -/
theorem isMinCut (h : Params t d p) (x : Cell t d → Bool) (hw : weight x ≤ p + 1) :
    (graph p h.lt x).IsMinCut (min (2 * p) (2 * weight x)) := by
  obtain ⟨X, hs, hu, hc⟩ := exists_st_cut h x
  exact ⟨⟨X, ⟨_, hs⟩, ⟨_, mem_compl.2 hu⟩, hc⟩, fun Y hY hY' => le_cut h x hw Y hY hY'⟩

/-- **Proposition C**, for the pair `Z_{t-1}`, `B_0`. -/
theorem isMinSTCut (h : Params t d p) (x : Cell t d → Bool) (hw : weight x ≤ p + 1) :
    IsMinSTCut (graph p h.lt x) (src t) (tgt t) (min (2 * p) (2 * weight x)) :=
  ⟨exists_st_cut h x, fun Y hs hu => le_cut h x hw Y ⟨_, hs⟩ ⟨_, mem_compl.2 hu⟩⟩

/-! ## Degrees and size -/

/-- The degree of a vertex: the number of its neighbours. -/
def deg {V : Type} [Fintype V] (G : WGraph V) (v : V) : ℕ := (univ.filter fun u => 0 < G.w v u).card

theorem deg_graph (hd : d + 1 ≤ t) (x : Cell t d → Bool) (v : Vx t) :
    deg (graph p hd x) v = degree t d p v := by
  have : (univ.filter fun u => 0 < (graph p hd x).w v u) = univ.image (nbr (p := p) x v) := by
    ext u
    simp [graph_w_pos]
  rw [deg, this, card_image_of_injective _ (nbr_injective hd x v), card_univ]
  rfl

theorem degree_eq (v : Vx t) : degree t d p v = 2 * (d / 2)
    + (Fintype.card {c : Cell t d // v.1 ≠ .Z ∧ corner v.1 c = v.2}
    + Fintype.card {w : Cls // (v.1 = .A ∧ w = .Z ∨ v.1 = .Z ∧ w = .A) ∧ v.2.val < 2 * p}) := by
  simp [degree, two_mul]

theorem card_att (v : Vx t) :
    Fintype.card {w : Cls // (v.1 = .A ∧ w = .Z ∨ v.1 = .Z ∧ w = .A) ∧ v.2.val < 2 * p}
      = if (v.1 = .A ∨ v.1 = .Z) ∧ v.2.val < 2 * p then 1 else 0 := by
  obtain ⟨k, i⟩ := v
  rw [Fintype.card_subtype]
  have : (univ.filter fun w : Cls => (k = .A ∧ w = .Z ∨ k = .Z ∧ w = .A) ∧ i.val < 2 * p)
      = if (k = .A ∨ k = .Z) ∧ i.val < 2 * p then {if k = .A then .Z else .A} else ∅ := by
    ext w
    by_cases hi : i.val < 2 * p <;> cases k <;> simp [hi]
  rw [this]
  split_ifs <;> simp

/-- The number of solutions of `2 i = m`. -/
def halves (m : ZMod t) : ℕ := ∑ i : ZMod t, if i + i = m then 1 else 0

theorem halves_pair (m : ZMod t) : halves m + halves (m - 1) = 2 := by
  have step : ∀ l : ZMod t, halves (l + 1 + 1) = halves l := by
    intro l
    unfold halves
    rw [← Equiv.sum_comp (Equiv.addRight (1 : ZMod t)) fun i => if i + i = l + 1 + 1 then 1 else 0]
    refine sum_congr rfl fun i _ => if_congr ?_ rfl rfl
    change i + 1 + (i + 1) = l + 1 + 1 ↔ i + i = l
    rw [show i + 1 + (i + 1) = i + i + 1 + 1 by ring]
    simp
  set g : ZMod t → ℕ := fun l => halves l + halves (l - 1) with hg
  have gstep : ∀ l, g (l + 1) = g l := by
    intro l
    simp only [hg, add_sub_cancel_right]
    have := step (l - 1)
    rw [sub_add_cancel] at this
    rw [this, add_comm]
  have gconst : ∀ l, g l = g 0 := by
    intro l
    have : ∀ n : ℕ, g (n : ZMod t) = g 0 := by
      intro n
      induction n with
      | zero => simp
      | succ n ih => rw [Nat.cast_succ, gstep, ih]
    have h := this l.val
    rwa [ZMod.natCast_zmod_val] at h
  have total : ∑ l : ZMod t, halves l = t := by
    unfold halves
    rw [sum_comm]
    simp [ZMod.card]
  have total' : ∑ l : ZMod t, halves (l - 1) = t :=
    ((Equiv.subRight (1 : ZMod t)).sum_comp halves).trans total
  have : ∑ l, g l = t * 2 := by
    simp only [hg, sum_add_distrib, total, total']
    ring
  rw [sum_congr rfl fun l _ => gconst l, sum_const, card_univ, ZMod.card, smul_eq_mul] at this
  show g m = 2
  rw [gconst]
  exact Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero (NeZero.ne t)) this

theorem sum_fin_pairs (h : ℕ) (f : ℕ → ℕ) (hf : ∀ q, f (2 * q) + f (2 * q + 1) = 2) :
    ∑ s ∈ range (2 * h), f s = 2 * h := by
  induction h with
  | zero => simp
  | succ h ih =>
    rw [Nat.mul_succ, sum_range_succ, sum_range_succ, ih, add_assoc, hf]

theorem halves_shift (m a : ZMod t) : halves (m - (a + a)) = halves m := by
  unfold halves
  rw [← (Equiv.subRight a).sum_comp]
  refine sum_congr rfl fun i _ => if_congr ?_ rfl rfl
  change i - a + (i - a) = m - (a + a) ↔ i + i = m
  rw [show i - a + (i - a) = i + i - (a + a) by ring]
  exact sub_left_inj

/-- Every vertex of a class other than `Z` lies on exactly `d` cells. -/
theorem card_cells (he : Even d) (k : Cls) (hk : k ≠ .Z) (j : ZMod t) :
    Fintype.card {c : Cell t d // k ≠ .Z ∧ corner k c = j} = d := by
  have hc : Fintype.card {c : Cell t d // k ≠ .Z ∧ corner k c = j}
      = ∑ s : Fin d, ∑ i : ZMod t, if corner k ((i, s) : Cell t d) = j then 1 else 0 := by
    rw [Fintype.card_subtype, card_filter, Fintype.sum_prod_type, sum_comm]
    simp [hk]
  rw [hc]
  cases k
  · have : ∀ s : Fin d, (∑ i : ZMod t, if corner .A ((i, s) : Cell t d) = j then 1 else 0) = 1 := by
      intro s
      rw [sum_eq_single j]
      · exact if_pos rfl
      · exact fun i _ h => if_neg h
      · simp
    rw [sum_congr rfl fun s _ => this s]
    simp
  · have : ∀ s : Fin d, (∑ i : ZMod t, if corner .B ((i, s) : Cell t d) = j then 1 else 0)
        = halves (j - (s.val : ZMod t)) := by
      intro s
      refine sum_congr rfl fun i _ => if_congr ?_ rfl rfl
      exact eq_sub_iff_add_eq.symm
    rw [sum_congr rfl fun s _ => this s, Fin.sum_univ_eq_sum_range fun s : ℕ => halves (j - (s : ZMod t))]
    obtain ⟨h, rfl⟩ := he
    rw [← two_mul]
    refine sum_fin_pairs h _ fun q => ?_
    have h1 : j - ((2 * q : ℕ) : ZMod t) = j - ((q : ZMod t) + q) := by push_cast; ring
    have h2 : j - ((2 * q + 1 : ℕ) : ZMod t) = j - 1 - ((q : ZMod t) + q) := by push_cast; ring
    rw [h1, h2, halves_shift, halves_shift]
    exact halves_pair j
  · have : ∀ s : Fin d, (∑ i : ZMod t, if corner .C ((i, s) : Cell t d) = j then 1 else 0) = 1 := by
      intro s
      have : ∀ i : ZMod t, corner .C ((i, s) : Cell t d) = j ↔ i = j - (s.val : ZMod t) :=
        fun i => eq_sub_iff_add_eq.symm
      simp [this]
    simp [this]
  · have : ∀ s : Fin d, (∑ i : ZMod t, if corner .D ((i, s) : Cell t d) = j then 1 else 0) = 1 := by
      intro s
      rw [sum_eq_single j]
      · exact if_pos rfl
      · exact fun i _ h => if_neg h
      · simp
    rw [sum_congr rfl fun s _ => this s]
    simp
  · exact absurd rfl hk

/-- The minimum degree is at least `d`. -/
theorem le_degree (h : Params t d p) (v : Vx t) : d ≤ degree t d p v := by
  have := Nat.two_mul_div_two_of_even h.even
  rw [degree_eq]
  omega

/-- The vertex `Z_{t-1}` has degree exactly `d`. -/
theorem degree_src (h : Params t d p) : degree t d p (src t) = d := by
  have := Nat.two_mul_div_two_of_even h.even
  have hv : ¬ (-1 : ZMod t).val < 2 * p := by
    have h1 := h.lt
    have h2 := h.le
    have h3 := h.four
    obtain ⟨n, rfl⟩ : ∃ n, t = n + 1 := ⟨t - 1, by omega⟩
    rw [ZMod.val_neg_one]
    omega
  have hc : Fintype.card {c : Cell t d // (src t).1 ≠ .Z ∧ corner (src t).1 c = (src t).2} = 0 := by
    rw [Fintype.card_eq_zero_iff]
    exact ⟨fun c => c.2.1 rfl⟩
  rw [degree_eq, card_att, hc, if_neg (fun h => hv h.2)]
  omega

/-- The maximum degree is at most `2d + 1`. -/
theorem degree_le (h : Params t d p) (v : Vx t) : degree t d p v ≤ 2 * d + 1 := by
  have := Nat.two_mul_div_two_of_even h.even
  have hc : Fintype.card {c : Cell t d // v.1 ≠ .Z ∧ corner v.1 c = v.2} ≤ d := by
    by_cases hk : v.1 = .Z
    · have : Fintype.card {c : Cell t d // v.1 ≠ .Z ∧ corner v.1 c = v.2} = 0 := by
        rw [Fintype.card_eq_zero_iff]
        exact ⟨fun c => c.2.1 hk⟩
      omega
    · exact (card_cells h.even _ hk _).le
  rw [degree_eq, card_att]
  split_ifs <;> omega

/-- The degrees add up to `2 m` with `m = (9/2) t d + 2 p`. -/
theorem sum_degree (h : Params t d p) : ∑ v : Vx t, degree t d p v = 9 * t * d + 4 * p := by
  have hd2 := Nat.two_mul_div_two_of_even h.even
  have hcells : ∀ k : Cls, (∑ i : ZMod t, Fintype.card {c : Cell t d // k ≠ .Z ∧ corner k c = i})
      = if k = .Z then 0 else t * d := by
    intro k
    split_ifs with hk
    · refine sum_eq_zero fun i _ => ?_
      rw [Fintype.card_eq_zero_iff]
      exact ⟨fun c => c.2.1 hk⟩
    · rw [sum_congr rfl fun i _ => card_cells h.even k hk i]
      simp [ZMod.card]
  have hatt : ∀ k : Cls, (∑ i : ZMod t, if (k = .A ∨ k = .Z) ∧ i.val < 2 * p then 1 else 0)
      = if k = .A ∨ k = .Z then 2 * p else 0 := by
    intro k
    by_cases hk : k = .A ∨ k = .Z
    · simp only [hk, true_and, if_true]
      rw [sum_boole, card_below _ h.two_le]
      rfl
    · simp [hk]
  simp only [degree_eq, card_att, hd2]
  rw [Fintype.sum_prod_type]
  simp only [sum_add_distrib, hcells, hatt, sum_const, card_univ, ZMod.card, smul_eq_mul]
  have e1 : (∑ k : Cls, if k = .Z then 0 else t * d) = t * d * 4 := by
    rw [Cls.sum_univ]
    simp only [reduceCtorEq, ite_true, ite_false]
    ring
  have e2 : (∑ k : Cls, if k = .A ∨ k = .Z then 2 * p else 0) = p * 4 := by
    rw [Cls.sum_univ]
    simp only [reduceCtorEq, or_false, false_or, or_self, ite_true, ite_false]
    ring
  rw [e1, e2, show Fintype.card Cls = 5 from rfl]
  ring

theorem card_vertices : Fintype.card (Vx t) = 5 * t := by
  rw [Fintype.card_prod, ZMod.card]
  rfl

end MinCutLB
