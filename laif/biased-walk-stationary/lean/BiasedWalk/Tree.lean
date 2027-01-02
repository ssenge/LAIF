import BiasedWalk.Main

/-! # Trees: the constant `2 ^ (-ε)` -/

open Finset

namespace BiasedWalk

variable {V : Type*} [Fintype V]

/-! ### Scalar inequalities -/

section Scalar

variable {e : ℝ}

lemma bernoulli (h0 : 0 < e) (h1 : e < 1) {z : ℝ} (hz : 0 ≤ z) : (1 + z) ^ e ≤ 1 + e * z :=
  _root_.rpow_one_add_le_one_add_mul_self (by linarith) h0.le h1.le

lemma rpow_compl (h1 : e < 1) {t : ℝ} (ht : 0 < t) : t ^ (1 - e) * t ^ e = t := by
  rw [← Real.rpow_add ht, sub_add_cancel, Real.rpow_one]

/-- The inequality behind one step of the recursion on a tree. -/
lemma step_ineq (h0 : 0 < e) (h1 : e < 1) {x o m : ℝ} (hx : 0 ≤ x) (ho : 0 ≤ o) (hm : 1 ≤ m) :
    1 + e * o + (1 + e) * x + (1 - e) * (o * m ^ (1 - e)) ≤
      (1 + e * o + 2 * (e * x)) * (1 + x + o * m) ^ (1 - e) := by
  have hs : 0 < 1 - e := sub_pos.2 h1
  have hm0 : 0 < m := lt_of_lt_of_le one_pos hm
  have hz : 0 ≤ x + o := add_nonneg hx ho
  have hex : 0 ≤ e * x := mul_nonneg h0.le hx
  have heo : 0 ≤ e * o := mul_nonneg h0.le ho
  set R := 1 + e * o + 2 * (e * x) with hR
  have hR0 : 0 < R := by linarith
  have hC : (1 + (x + o)) ^ e ≤ R := (bernoulli h0 h1 hz).trans (by rw [hR]; linarith)
  have hC0 : 0 < (1 + (x + o)) ^ e := Real.rpow_pos_of_pos (by linarith) _
  set B := 1 + x + o * m with hB
  have hom : o ≤ o * m := le_mul_of_one_le_right ho hm
  have hB0 : 0 < B := by linarith
  have hBe : 0 < B ^ e := Real.rpow_pos_of_pos hB0 _
  have hme : 1 ≤ m ^ e := Real.one_le_rpow hm h0.le
  have hme0 : 0 < m ^ e := lt_of_lt_of_le one_pos hme
  -- the value at `m = 1`
  have hone : 1 + e * o + (1 + e) * x + (1 - e) * o ≤ R * (1 + (x + o)) ^ (1 - e) := by
    have h2 := rpow_compl h1 (by linarith : 0 < 1 + (x + o))
    have h3 : 0 < (1 + (x + o)) ^ (1 - e) := Real.rpow_pos_of_pos (by linarith) _
    have hE : 0 < 1 + e * (x + o) := by nlinarith
    have h4 : 1 + (x + o) ≤ (1 + (x + o)) ^ (1 - e) * (1 + e * (x + o)) := by
      calc 1 + (x + o) = (1 + (x + o)) ^ (1 - e) * (1 + (x + o)) ^ e := h2.symm
        _ ≤ _ := mul_le_mul_of_nonneg_left (bernoulli h0 h1 hz) h3.le
    have h5 : (1 + (x + o) + e * x) * (1 + e * (x + o)) ≤ R * (1 + (x + o)) := by
      have : 0 ≤ (1 - e) * (e * x) * (x + o) := mul_nonneg (mul_nonneg hs.le hex) hz
      rw [hR]
      nlinarith
    have h6 := mul_le_mul_of_nonneg_left h4 hR0.le
    have h7 : (1 + (x + o) + e * x) * (1 + e * (x + o)) ≤
        (R * (1 + (x + o)) ^ (1 - e)) * (1 + e * (x + o)) := by
      calc _ ≤ R * (1 + (x + o)) := h5
        _ ≤ _ := h6
        _ = _ := by ring
    have h8 := le_of_mul_le_mul_right h7 hE
    linarith
  -- the growth in `m`
  have htan : (1 + (x + o)) ^ (1 - e) ≤ B ^ (1 - e) * ((1 - e) * ((1 + (x + o)) / B) + (1 - (1 - e))) :=
    rpow_le_tangent hs (by linarith) (by linarith) hB0
  have hBs : B ^ (1 - e) = B / B ^ e := by
    rw [eq_div_iff hBe.ne']
    exact rpow_compl h1 hB0
  have hms : m ^ (1 - e) = m / m ^ e := by
    rw [eq_div_iff hme0.ne']
    exact rpow_compl h1 hm0
  have hgrow : (1 + (x + o)) ^ (1 - e) + (1 - e) * o * (m - 1) / B ^ e ≤ B ^ (1 - e) := by
    have : B ^ (1 - e) * ((1 - e) * ((1 + (x + o)) / B) + (1 - (1 - e))) =
        B ^ (1 - e) - (1 - e) * o * (m - 1) / B ^ e := by
      rw [hBs]
      field_simp
      rw [hB]
      ring
    linarith
  have hBm : B ^ e ≤ m ^ e * R := by
    calc B ^ e ≤ (m * (1 + (x + o))) ^ e := by
          refine Real.rpow_le_rpow hB0.le ?_ h0.le
          rw [hB]
          nlinarith
      _ = m ^ e * (1 + (x + o)) ^ e := Real.mul_rpow hm0.le (by linarith)
      _ ≤ _ := mul_le_mul_of_nonneg_left hC hme0.le
  have hlast : m ^ (1 - e) - 1 ≤ R * ((m - 1) / B ^ e) := by
    have h2 : (m - 1) / m ^ e ≤ R * ((m - 1) / B ^ e) := by
      rw [← mul_div_assoc, div_le_div_iff₀ hme0 hBe]
      have := mul_le_mul_of_nonneg_left hBm (sub_nonneg.2 hm)
      linarith
    have h3 : m ^ (1 - e) - 1 ≤ (m - 1) / m ^ e := by
      rw [hms, sub_div]
      have : 1 / m ^ e ≤ 1 := by rw [div_le_one hme0]; exact hme
      linarith
    linarith
  have h9 := mul_le_mul_of_nonneg_left hlast (mul_nonneg hs.le ho)
  have h10 := mul_le_mul_of_nonneg_left hgrow hR0.le
  have h11 : R * ((1 + (x + o)) ^ (1 - e) + (1 - e) * o * (m - 1) / B ^ e) =
      R * (1 + (x + o)) ^ (1 - e) + (1 - e) * o * (R * ((m - 1) / B ^ e)) := by ring
  have h12 : (1 - e) * o * (m ^ (1 - e) - 1) = (1 - e) * (o * m ^ (1 - e)) - (1 - e) * o := by ring
  rw [h11] at h10
  rw [h12] at h9
  linarith

/-- Jensen's inequality for `t ↦ t ^ (1 - e)`, with an explicit mean. -/
lemma exists_mean (h0 : 0 < e) (h1 : e < 1) {ι : Type*} (c : Finset ι) (w a : ι → ℝ)
    (hw : ∀ y ∈ c, 0 ≤ w y) (ha : ∀ y ∈ c, 1 ≤ a y) :
    ∃ m, 1 ≤ m ∧ (∑ y ∈ c, w y) * m = ∑ y ∈ c, w y * a y ∧
      ∑ y ∈ c, w y * a y ^ (1 - e) ≤ (∑ y ∈ c, w y) * m ^ (1 - e) := by
  rcases (sum_nonneg hw).eq_or_lt with h | h
  · have hz := (sum_eq_zero_iff_of_nonneg hw).1 h.symm
    refine ⟨1, le_rfl, ?_, ?_⟩
    · rw [← h, zero_mul]
      exact (sum_eq_zero fun y hy => by rw [hz y hy, zero_mul]).symm
    · rw [← h, zero_mul]
      exact (sum_eq_zero fun y hy => by rw [hz y hy, zero_mul]).le
  · have hm : 1 ≤ (∑ y ∈ c, w y * a y) / ∑ y ∈ c, w y := by
      rw [le_div_iff₀ h, one_mul]
      exact sum_le_sum fun y hy => le_mul_of_one_le_right (hw y hy) (ha y hy)
    have hm0 := lt_of_lt_of_le one_pos hm
    have he : (∑ y ∈ c, w y) * ((∑ y ∈ c, w y * a y) / ∑ y ∈ c, w y) = ∑ y ∈ c, w y * a y :=
      mul_div_cancel₀ _ h.ne'
    refine ⟨_, hm, he, ?_⟩
    set m := (∑ y ∈ c, w y * a y) / ∑ y ∈ c, w y with hmd
    calc ∑ y ∈ c, w y * a y ^ (1 - e)
        ≤ ∑ y ∈ c, w y * (m ^ (1 - e) * ((1 - e) * (a y / m) + (1 - (1 - e)))) :=
          sum_le_sum fun y hy => mul_le_mul_of_nonneg_left
            (rpow_le_tangent (sub_pos.2 h1) (by linarith) (zero_le_one.trans (ha y hy)) hm0) (hw y hy)
      _ = m ^ (1 - e) * ((1 - e) / m * (∑ y ∈ c, w y * a y) + e * ∑ y ∈ c, w y) := by
          simp only [mul_sum, ← sum_add_distrib]
          exact sum_congr rfl fun y _ => by ring
      _ = _ := by
          rw [← he]
          field_simp
          ring

/-- One step of the recursion, with weights. -/
lemma node_ineq (h0 : 0 < e) (h1 : e < 1) {ι : Type*} (c : Finset ι) (w a : ι → ℝ)
    (hw : ∀ y ∈ c, 0 ≤ w y) (ha : ∀ y ∈ c, 1 ≤ a y) {W l A : ℝ} (hW : 0 < W) (hl : 0 ≤ l)
    (hA : W * A = W + l / 2 + ∑ y ∈ c, w y * a y) :
    W + (1 + e) * (l / 2) + e * (∑ y ∈ c, w y) + (1 - e) * ∑ y ∈ c, w y * a y ^ (1 - e) ≤
      (W + e * (l + ∑ y ∈ c, w y)) * A ^ (1 - e) := by
  obtain ⟨m, hm, hm1, hm2⟩ := exists_mean h0 h1 c w a hw ha
  have hO : 0 ≤ ∑ y ∈ c, w y := sum_nonneg hw
  have h := step_ineq h0 h1 (div_nonneg (div_nonneg hl zero_le_two) hW.le) (div_nonneg hO hW.le) hm
  have eA : 1 + l / 2 / W + (∑ y ∈ c, w y) / W * m = A := by
    have : (∑ y ∈ c, w y) / W * m = (∑ y ∈ c, w y * a y) / W := by rw [← hm1]; ring
    rw [this]
    field_simp
    linarith
  rw [eA] at h
  have h2 := mul_le_mul_of_nonneg_left h hW.le
  have e1 : W * (1 + e * ((∑ y ∈ c, w y) / W) + (1 + e) * (l / 2 / W) +
      (1 - e) * ((∑ y ∈ c, w y) / W * m ^ (1 - e))) =
      W + e * (∑ y ∈ c, w y) + (1 + e) * (l / 2) + (1 - e) * ((∑ y ∈ c, w y) * m ^ (1 - e)) := by
    field_simp
  have e2 : W * ((1 + e * ((∑ y ∈ c, w y) / W) + 2 * (e * (l / 2 / W))) * A ^ (1 - e)) =
      (W + e * (l + ∑ y ∈ c, w y)) * A ^ (1 - e) := by
    field_simp
    ring
  rw [e1, e2] at h2
  have h3 := mul_le_mul_of_nonneg_left hm2 (sub_pos.2 h1).le
  linarith

end Scalar

/-! ### Rooted trees -/

/-- The network is a tree with root `v`, possibly with loops: every other vertex `x` is joined to its parent
`par x`, which has smaller depth, and there are no further edges. -/
structure IsRooted (N : Network V) (v : V) (par : V → V) (depth : V → ℕ) : Prop where
  lt : ∀ x, x ≠ v → depth (par x) < depth x
  pos : ∀ x, x ≠ v → 0 < N.w x (par x)
  only : ∀ x y, x ≠ y → N.w x y ≠ 0 → (x ≠ v ∧ y = par x) ∨ (y ≠ v ∧ x = par y)

section Tree

variable [DecidableEq V] {N : Network V} {v : V} {par : V → V} {depth : V → ℕ}

/-- The children of `x`. -/
def children (v : V) (par : V → V) (x : V) : Finset V := univ.filter fun y => y ≠ v ∧ par y = x

lemma mem_children {x y : V} : y ∈ children v par x ↔ y ≠ v ∧ par y = x := by simp [children]

/-- Functions defined from the root upwards. -/
lemma exists_up (hr : IsRooted N v par depth) (g : V → ℝ → ℝ) (c : ℝ) (hc : 0 ≤ c)
    (hg : ∀ x r, 0 ≤ r → 0 ≤ g x r) :
    ∃ F : V → ℝ, F v = c ∧ (∀ x, 0 ≤ F x) ∧ ∀ x, x ≠ v → F x = g x (F (par x)) := by
  have key : ∀ n, ∃ F : V → ℝ, F v = c ∧ (∀ x, 0 ≤ F x) ∧
      ∀ x, x ≠ v → depth x < n → F x = g x (F (par x)) := by
    intro n
    induction n with
    | zero => exact ⟨fun _ => c, rfl, fun _ => hc, fun x _ h => absurd h (Nat.not_lt_zero _)⟩
    | succ n ih =>
      obtain ⟨F, h1, h2, h3⟩ := ih
      refine ⟨fun x => if x = v then c else g x (F (par x)), if_pos rfl, fun x => ?_, fun x hx hn => ?_⟩
      · dsimp only
        split_ifs
        · exact hc
        · exact hg _ _ (h2 _)
      · have : (if par x = v then c else g (par x) (F (par (par x)))) = F (par x) := by
          split_ifs with h
          · rw [h, h1]
          · exact (h3 _ h (by have := hr.lt x hx; omega)).symm
        simp only [if_neg hx, this]
  obtain ⟨F, h1, h2, h3⟩ := key (univ.sup depth + 1)
  exact ⟨F, h1, h2, fun x hx => h3 x hx (Nat.lt_succ_of_le (le_sup (f := depth) (mem_univ x)))⟩

/-- Total weight of the subtree at `x`. -/
lemma exists_subtree (hr : IsRooted N v par depth) :
    ∃ G : V → ℝ, ∀ x, G x = N.deg x + ∑ y ∈ children v par x, G y := by
  have key : ∀ n, ∃ G : V → ℝ, ∀ x, univ.sup depth < depth x + n →
      G x = N.deg x + ∑ y ∈ children v par x, G y := by
    intro n
    induction n with
    | zero => exact ⟨fun _ => 0, fun x h => absurd h (not_lt.2 (le_sup (f := depth) (mem_univ x)))⟩
    | succ n ih =>
      obtain ⟨G, h⟩ := ih
      refine ⟨fun x => N.deg x + ∑ y ∈ children v par x, G y, fun x hx => ?_⟩
      dsimp only
      congr 1
      refine sum_congr rfl fun y hy => h y ?_
      obtain ⟨hy1, hy2⟩ := mem_children.1 hy
      have := hr.lt y hy1
      rw [hy2] at this
      omega
  obtain ⟨G, h⟩ := key (univ.sup depth + 1)
  exact ⟨G, fun x => h x (by omega)⟩

/-- Induction from the leaves to the root. -/
lemma up_induction (hr : IsRooted N v par depth) {p : V → Prop}
    (h : ∀ x, (∀ y ∈ children v par x, p y) → p x) (x : V) : p x := by
  have key : ∀ n x, univ.sup depth < depth x + n → p x := by
    intro n
    induction n with
    | zero => exact fun x h => absurd h (not_lt.2 (le_sup (f := depth) (mem_univ x)))
    | succ n ih =>
      intro x hx
      refine h x fun y hy => ih y ?_
      obtain ⟨hy1, hy2⟩ := mem_children.1 hy
      have := hr.lt y hy1
      rw [hy2] at this
      omega
  exact key (univ.sup depth + 1) x (by omega)

/-- A sum over the neighbours of `x`: loop, parent, children. -/
lemma sum_nbr (hr : IsRooted N v par depth) (x : V) (f : V → ℝ) :
    ∑ y, N.w x y * f y = N.w x x * f x + (if x = v then 0 else N.w x (par x) * f (par x)) +
      ∑ y ∈ children v par x, N.w x y * f y := by
  have h : ∀ y, N.w x y * f y = (if y = x then N.w x y * f y else 0) +
      (if y = par x then (if x = v then 0 else N.w x y * f y) else 0) +
      (if y ≠ v ∧ par y = x then N.w x y * f y else 0) := by
    intro y
    by_cases h1 : y = x
    · subst h1
      by_cases hv : y = v
      · simp [hv]
      · have h2 : y ≠ par y := fun h => absurd (hr.lt y hv) (by rw [← h]; exact lt_irrefl _)
        simp [hv, h2, h2.symm]
    · by_cases hw : N.w x y = 0
      · simp [hw]
      · rcases hr.only x y (Ne.symm h1) hw with ⟨hx, hy⟩ | ⟨hy, hx⟩
        · have h3 : ¬ (y ≠ v ∧ par y = x) := by
            rintro ⟨h4, h5⟩
            have a := hr.lt x hx
            have b := hr.lt y h4
            rw [h5] at b
            rw [← hy] at a
            omega
          rw [if_neg h1, if_pos hy, if_neg hx, if_neg h3]
          ring
        · have h3 : ¬ (x ≠ v ∧ y = par x) := by
            rintro ⟨h4, h5⟩
            have a := hr.lt x h4
            have b := hr.lt y hy
            rw [← hx] at b
            rw [← h5] at a
            omega
          have h6 : (if y = par x then (if x = v then 0 else N.w x y * f y) else 0) = 0 := by
            by_cases h7 : y = par x
            · by_cases h8 : x = v
              · simp [h8]
              · exact absurd ⟨h8, h7⟩ h3
            · simp [h7]
          rw [if_neg h1, h6, if_pos ⟨hy, hx.symm⟩]
          ring
  rw [sum_congr rfl fun y _ => h y, sum_add_distrib, sum_add_distrib, sum_ite_eq' univ x,
    sum_ite_eq' univ (par x), children, sum_filter]
  simp

lemma deg_eq (hr : IsRooted N v par depth) (x : V) :
    N.deg x = N.w x x + (if x = v then 0 else N.w x (par x)) + ∑ y ∈ children v par x, N.w x y := by
  have := sum_nbr hr x (fun _ => 1)
  simpa [Network.deg] using this

lemma tree_deg_pos (hr : IsRooted N v par depth) {x : V} (hx : x ≠ v) : 0 < N.deg x :=
  lt_of_lt_of_le (hr.pos x hx)
    (single_le_sum (f := fun y => N.w x y) (fun y _ => N.nonneg x y) (mem_univ _))

/-- Summation over all vertices except the root, grouped by parents. -/
lemma sum_children (f : V → ℝ) :
    ∑ x, ∑ y ∈ children v par x, f y = ∑ y, if y = v then 0 else f y := by
  simp only [children, sum_filter]
  rw [sum_comm]
  refine sum_congr rfl fun y _ => ?_
  by_cases h : y = v <;> simp [h]

/-- The rule "always to the parent"; at the root one ordinary step. -/
noncomputable def toRoot (N : Network V) (v : V) (par : V → V) (x y : V) : ℝ :=
  if x = v then N.step v y else if y = par x then 1 else 0

lemma toRoot_isControl (hr : IsRooted N v par depth) (hv : 0 < N.deg v) :
    N.IsControl (toRoot N v par) := by
  have hd : ∀ x, 0 < N.deg x := fun x => by
    by_cases h : x = v
    · rw [h]; exact hv
    · exact tree_deg_pos hr h
  refine ⟨fun x y => ?_, fun x => ?_, fun x y h => ?_⟩
  · unfold toRoot
    split_ifs
    · exact step_nonneg v y
    · exact zero_le_one
    · exact le_rfl
  · by_cases h : x = v
    · simp only [toRoot, if_pos h]
      exact sum_step hd v
    · simp [toRoot, h]
  · unfold toRoot
    split_ifs with h1 h2
    · rw [← h1, Network.step, h, zero_div]
    · rw [h2] at h
      exact absurd h (hr.pos x h1).ne'
    · rfl

lemma toRoot_exists_stat (hr : IsRooted N v par depth) (hv : 0 < N.deg v) {e : ℝ} (h0 : 0 < e)
    (h1 : e < 1) : ∃ μ, IsStat (N.mix e (toRoot N v par)) μ := by
  have hd : ∀ x, 0 < N.deg x := fun x => by
    by_cases h : x = v
    · rw [h]; exact hv
    · exact tree_deg_pos hr h
  have hK := toRoot_isControl hr hv
  set Q := N.mix e (toRoot N v par) with hQ
  have hs : 0 < 1 - e := sub_pos.2 h1
  have hQ0 : ∀ x y, 0 ≤ Q x y := fun x y =>
    add_nonneg (mul_nonneg hs.le (step_nonneg x y)) (mul_nonneg h0.le (hK.nonneg x y))
  have hQ1 : ∀ x, ∑ y, Q x y = 1 := fun x => by
    simp only [hQ, Network.mix, sum_add_distrib, ← mul_sum, sum_step hd, hK.sum_one]
    ring
  have hQz : ∀ x y, N.w x y = 0 → Q x y = 0 := fun x y h => by
    simp [hQ, Network.mix, Network.step, h, hK.support x y h]
  have hQp : ∀ x, x ≠ v → 0 < Q x (par x) := fun x hx =>
    add_pos_of_pos_of_nonneg (mul_pos hs (div_pos (hr.pos x hx) (hd x)))
      (mul_nonneg h0.le (hK.nonneg _ _))
  obtain ⟨M, hMv, hM0, hM⟩ := exists_up hr (fun x r => r * Q (par x) x / Q x (par x)) 1 zero_le_one
    (fun x r h => div_nonneg (mul_nonneg h (hQ0 _ _)) (hQ0 _ _))
  have hb : ∀ x, x ≠ v → M x * Q x (par x) = M (par x) * Q (par x) x := fun x hx => by
    rw [hM x hx, div_mul_cancel₀ _ (hQp x hx).ne']
  have hdb : ∀ x y, M x * Q x y = M y * Q y x := by
    intro x y
    by_cases hxy : x = y
    · rw [hxy]
    by_cases hw : N.w x y = 0
    · rw [hQz x y hw, hQz y x (by rw [N.symm y x]; exact hw), mul_zero, mul_zero]
    rcases hr.only x y hxy hw with ⟨hx, hy⟩ | ⟨hy, hx⟩
    · rw [hy]; exact hb x hx
    · rw [hx]; exact (hb y hy).symm
  have hS : 0 < ∑ x, M x := lt_of_lt_of_le (by rw [hMv]; exact one_pos : 0 < M v)
    (single_le_sum (fun x _ => hM0 x) (mem_univ v))
  refine ⟨fun x => M x / ∑ x, M x, fun x => div_nonneg (hM0 x) hS.le, ?_, fun y => ?_⟩
  · rw [← sum_div, div_self hS.ne']
  · have : ∀ x, M x / (∑ x, M x) * Q x y = M y * Q y x / ∑ x, M x := fun x => by
      rw [← hdb x y]; ring
    rw [sum_congr rfl fun x _ => this x, ← sum_div, ← mul_sum, hQ1, mul_one]

/-- **Trees.** On a tree, possibly with loops, moving to the parent whenever the controller acts gives the
root `v` at least `2 ^ (-e) * p ^ (1 - e)`. -/
theorem tree_control (hr : IsRooted N v par depth) (hv : 0 < N.deg v) {e : ℝ} (h0 : 0 < e)
    (h1 : e < 1) :
    ∃ K, N.IsControl K ∧ (∃ μ, IsStat (N.mix e K) μ) ∧
      ∀ μ, IsStat (N.mix e K) μ → 2 ^ (-e) * N.prob v ^ (1 - e) ≤ μ v := by
  refine ⟨toRoot N v par, toRoot_isControl hr hv, toRoot_exists_stat hr hv h0 h1, fun μ hμ => ?_⟩
  have hs : 0 < 1 - e := sub_pos.2 h1
  have hd : ∀ x, 0 < N.deg x := fun x => by
    by_cases h : x = v
    · rw [h]; exact hv
    · exact tree_deg_pos hr h
  have hwc : ∀ {x y}, y ∈ children v par x → N.w x y = N.w y (par y) := fun {x y} hy => by
    rw [(mem_children.1 hy).2, N.symm x y]
  obtain ⟨G, hG⟩ := exists_subtree hr
  -- half the mean time to the parent and back, in units of the edge
  set a : V → ℝ := fun x => (G x + N.w x (par x)) / (2 * N.w x (par x)) with ha
  have haw : ∀ y, y ≠ v → 2 * (N.w y (par y) * a y) = G y + N.w y (par y) := fun y hy => by
    have := (hr.pos y hy).ne'
    simp only [ha]
    field_simp
  have hG0 : ∀ x, N.deg x ≤ G x := by
    refine up_induction hr fun x ih => ?_
    rw [hG x]
    exact le_add_of_nonneg_right (sum_nonneg fun y hy => (hd y).le.trans (ih y hy))
  have hWd : ∀ x, N.w x (par x) ≤ N.deg x := fun x =>
    single_le_sum (f := fun y => N.w x y) (fun y _ => N.nonneg x y) (mem_univ _)
  have ha1 : ∀ y, y ≠ v → 1 ≤ a y := fun y hy => by
    have h2 := haw y hy
    have h3 := hr.pos y hy
    have h4 := (hWd y).trans (hG0 y)
    have h5 : N.w y (par y) * 1 ≤ N.w y (par y) * a y := by linarith
    exact le_of_mul_le_mul_left h5 h3
  have hsumG : ∀ x, ∑ y ∈ children v par x, G y =
      2 * (∑ y ∈ children v par x, N.w x y * a y) - ∑ y ∈ children v par x, N.w x y := fun x => by
    rw [mul_sum, ← sum_sub_distrib]
    refine sum_congr rfl fun y hy => ?_
    rw [hwc hy, haw y (mem_children.1 hy).1]
    ring
  -- bound for the controlled time to the parent
  set τ : V → ℝ := fun x => 2 * a x ^ (1 - e) - 1 with hτ
  have hnode : ∀ x, x ≠ v →
      N.deg x + (1 - e) * ∑ y ∈ children v par x, N.w x y * τ y ≤
        ((1 - e) * N.w x (par x) + e * N.deg x) * τ x := by
    intro x hx
    have hA : N.w x (par x) * a x = N.w x (par x) + N.w x x / 2 +
        ∑ y ∈ children v par x, N.w x y * a y := by
      have h2 := haw x hx
      have h3 := hG x
      rw [hsumG x] at h3
      have h4 := deg_eq hr x
      rw [if_neg hx] at h4
      linarith
    have h5 := node_ineq h0 h1 (children v par x) (fun y => N.w x y) a (fun y _ => N.nonneg x y)
      (fun y hy => ha1 y (mem_children.1 hy).1) (hr.pos x hx) (N.nonneg x x) hA
    have h6 : ∑ y ∈ children v par x, N.w x y * τ y =
        2 * (∑ y ∈ children v par x, N.w x y * a y ^ (1 - e)) - ∑ y ∈ children v par x, N.w x y := by
      rw [mul_sum, ← sum_sub_distrib]
      exact sum_congr rfl fun y _ => by simp only [hτ]; ring
    have h4 := deg_eq hr x
    rw [if_neg hx] at h4
    rw [h6, h4]
    simp only [hτ]
    nlinarith [h5]
  have hτ0 : ∀ x, x ≠ v → 0 ≤ τ x := fun x hx => by
    have := Real.one_le_rpow (ha1 x hx) hs.le
    simp only [hτ]
    linarith
  obtain ⟨h, hhv, -, hh⟩ := exists_up hr (fun x r => r + max (τ x) 0) 0 le_rfl
    (fun x r hx => add_nonneg hx (le_max_right _ _))
  have hh' : ∀ x, x ≠ v → h x = h (par x) + τ x := fun x hx => by
    rw [hh x hx, max_eq_left (hτ0 x hx)]
  have hchild : ∀ x, ∑ y ∈ children v par x, N.w x y * h y =
      (∑ y ∈ children v par x, N.w x y) * h x + ∑ y ∈ children v par x, N.w x y * τ y := fun x => by
    rw [sum_mul, ← sum_add_distrib]
    refine sum_congr rfl fun y hy => ?_
    obtain ⟨hy1, hy2⟩ := mem_children.1 hy
    rw [hh' y hy1, hy2]
    ring
  have hstep : ∀ x, N.deg x * ∑ y, N.step x y * h y = ∑ y, N.w x y * h y := fun x => by
    rw [mul_sum]
    refine sum_congr rfl fun y _ => ?_
    have := (hd x).ne'
    simp only [Network.step]
    field_simp
  -- drift of `h`
  have hQ : ∀ x, ∑ y, N.mix e (toRoot N v par) x y * h y =
      (1 - e) * (∑ y, N.step x y * h y) + e * ∑ y, toRoot N v par x y * h y := fun x => by
    simp only [Network.mix, mul_sum, ← sum_add_distrib]
    exact sum_congr rfl fun y _ => by ring
  have hdrift : ∀ x, x ≠ v → ∑ y, N.mix e (toRoot N v par) x y * h y ≤ h x - 1 := by
    intro x hx
    have h2 : ∑ y, toRoot N v par x y * h y = h (par x) := by simp [toRoot, hx]
    have h3 := hstep x
    rw [sum_nbr hr x h, if_neg hx, hchild x] at h3
    have h4 := deg_eq hr x
    rw [if_neg hx] at h4
    have h5 := hnode x hx
    have h6 : h (par x) = h x - τ x := by rw [hh' x hx]; ring
    rw [hQ x, h2]
    refine le_of_mul_le_mul_left ?_ (hd x)
    have h7 : N.deg x * ((1 - e) * (∑ y, N.step x y * h y) + e * h (par x)) =
        (1 - e) * (N.deg x * ∑ y, N.step x y * h y) + e * (N.deg x * h (par x)) := by ring
    rw [h7, h3, h6]
    have h8 : N.w x x * h x + N.w x (par x) * (h x - τ x) +
        ((∑ y ∈ children v par x, N.w x y) * h x + ∑ y ∈ children v par x, N.w x y * τ y) =
        N.deg x * h x - N.w x (par x) * τ x + ∑ y ∈ children v par x, N.w x y * τ y := by
      rw [h4]; ring
    rw [h8]
    nlinarith [h5]
  set R := ∑ y, N.step v y * h y with hRdef
  have hroot : ∑ y, N.mix e (toRoot N v par) v y * h y = R := by
    have h2 : ∑ y, toRoot N v par v y * h y = R := by simp [toRoot, hRdef]
    rw [hQ v, h2]
    ring
  have hinv : ∑ x, μ x * ∑ y, N.mix e (toRoot N v par) x y * h y = ∑ x, μ x * h x := by
    simp only [mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun y _ => ?_
    rw [← hμ.inv y, sum_mul]
    exact sum_congr rfl fun x _ => by ring
  have hmain : 1 ≤ μ v * (1 + R) := by
    have h2 : ∀ x, μ x * ∑ y, N.mix e (toRoot N v par) x y * h y ≤
        μ x * h x - μ x + if x = v then μ v * (1 + R) else 0 := by
      intro x
      by_cases hx : x = v
      · rw [hx, hroot, hhv, if_pos rfl]
        linarith
      · rw [if_neg hx]
        have := mul_le_mul_of_nonneg_left (hdrift x hx) (hμ.nonneg x)
        linarith
    have h3 := sum_le_sum fun x (_ : x ∈ univ) => h2 x
    rw [hinv, sum_add_distrib, sum_sub_distrib, hμ.sum_one, sum_ite_eq' univ v] at h3
    simp only [mem_univ, if_true] at h3
    linarith
  -- the root
  have hD : ∑ x, N.deg x = N.w v v + 2 * ∑ y ∈ children v par v, N.w v y * a y := by
    have h2 : ∑ x, G x = ∑ x, N.deg x + ∑ y, if y = v then 0 else G y := by
      rw [← sum_children (v := v) (par := par) G, ← sum_add_distrib]
      exact sum_congr rfl fun x _ => hG x
    have h3 : ∑ x, G x = G v + ∑ y, if y = v then 0 else G y := by
      have : ∀ y, G y = (if y = v then G v else 0) + if y = v then 0 else G y := fun y => by
        by_cases hy : y = v <;> simp [hy]
      rw [sum_congr rfl fun y _ => this y, sum_add_distrib, sum_ite_eq' univ v]
      simp
    have h4 := hG v
    rw [hsumG v] at h4
    have h5 := deg_eq hr v
    rw [if_pos rfl] at h5
    linarith
  have hDpos : 0 < ∑ x, N.deg x :=
    lt_of_lt_of_le hv (single_le_sum (fun x _ => (hd x).le) (mem_univ v))
  have hp : 0 < N.prob v := div_pos hv hDpos
  have hR : N.deg v * (1 + R) = N.w v v + 2 * ∑ y ∈ children v par v, N.w v y * a y ^ (1 - e) := by
    have h2 := hstep v
    rw [sum_nbr hr v h, if_pos rfl, hchild v, hhv] at h2
    have h5 := deg_eq hr v
    rw [if_pos rfl] at h5
    have h6 : ∑ y ∈ children v par v, N.w v y * τ y =
        2 * (∑ y ∈ children v par v, N.w v y * a y ^ (1 - e)) - ∑ y ∈ children v par v, N.w v y := by
      rw [mul_sum, ← sum_sub_distrib]
      exact sum_congr rfl fun y _ => by simp only [hτ]; ring
    rw [h6] at h2
    rw [mul_add, hRdef, h2]
    linarith
  -- concavity at the root, around the mean `1 / (2 p)`
  set m := 1 / (2 * N.prob v) with hm
  have hm0 : 0 < m := by positivity
  have hpm : 2 * N.deg v * m = ∑ x, N.deg x := by
    have := hv.ne'
    have := hDpos.ne'
    simp only [hm, Network.prob]
    field_simp
  have hmp : 0 < m ^ (1 - e) := Real.rpow_pos_of_pos hm0 _
  have hhalf : (1 : ℝ) ≤ 2 * (1 / 2 : ℝ) ^ (1 - e) := by
    have := Real.rpow_le_rpow_of_exponent_ge (x := (1 / 2 : ℝ)) (by norm_num) (by norm_num)
      (by linarith : 1 - e ≤ 1)
    rw [Real.rpow_one] at this
    linarith
  have htan : ∀ t : ℝ, 0 ≤ t → t ^ (1 - e) ≤ m ^ (1 - e) * ((1 - e) * (t / m) + e) := fun t ht => by
    have := rpow_le_tangent hs (by linarith) ht hm0
    rwa [sub_sub_cancel] at this
  have hconc : N.deg v * (1 + R) ≤ 2 * N.deg v * m ^ (1 - e) := by
    have h2 : N.w v v ≤ 2 * (N.w v v * (m ^ (1 - e) * ((1 - e) * ((1 / 2) / m) + e))) := by
      have h3 := mul_le_mul_of_nonneg_left
        (hhalf.trans (mul_le_mul_of_nonneg_left (htan (1 / 2) (by norm_num)) zero_le_two))
        (N.nonneg v v)
      linarith
    have h4 : ∑ y ∈ children v par v, N.w v y * a y ^ (1 - e) ≤
        ∑ y ∈ children v par v, N.w v y * (m ^ (1 - e) * ((1 - e) * (a y / m) + e)) :=
      sum_le_sum fun y hy => mul_le_mul_of_nonneg_left
        (htan _ (zero_le_one.trans (ha1 y (mem_children.1 hy).1))) (N.nonneg v y)
    have h5 : ∑ y ∈ children v par v, N.w v y * (m ^ (1 - e) * ((1 - e) * (a y / m) + e)) =
        m ^ (1 - e) * ((1 - e) / m * (∑ y ∈ children v par v, N.w v y * a y) +
          e * ∑ y ∈ children v par v, N.w v y) := by
      simp only [mul_sum, ← sum_add_distrib]
      exact sum_congr rfl fun y _ => by ring
    have h6 := deg_eq hr v
    rw [if_pos rfl] at h6
    have h7 : N.w v v + 2 * ∑ y ∈ children v par v, N.w v y * a y = 2 * N.deg v * m := by
      rw [hpm, hD]
    have h8 : 2 * (N.w v v * (m ^ (1 - e) * ((1 - e) * ((1 / 2) / m) + e))) +
        2 * (m ^ (1 - e) * ((1 - e) / m * (∑ y ∈ children v par v, N.w v y * a y) +
          e * ∑ y ∈ children v par v, N.w v y)) =
        m ^ (1 - e) * ((1 - e) / m * (N.w v v + 2 * ∑ y ∈ children v par v, N.w v y * a y) +
          2 * e * (N.w v v + 0 + ∑ y ∈ children v par v, N.w v y)) := by ring
    have h9 : m ^ (1 - e) * ((1 - e) / m * (2 * N.deg v * m) + 2 * e * N.deg v) =
        2 * N.deg v * m ^ (1 - e) := by
      field_simp
      ring
    rw [h7, ← h6, h9] at h8
    rw [hR]
    rw [h5] at h4
    linarith
  have hR1 : 1 + R ≤ 2 * m ^ (1 - e) := by
    refine le_of_mul_le_mul_left ?_ hv
    linarith
  have hfin : 1 ≤ μ v * (2 * m ^ (1 - e)) :=
    hmain.trans (mul_le_mul_of_nonneg_left hR1 (hμ.nonneg v))
  have he : 2 ^ (-e) * N.prob v ^ (1 - e) * (2 * m ^ (1 - e)) = 1 := by
    have h2 : m ^ (1 - e) = ((2 : ℝ) ^ (1 - e) * N.prob v ^ (1 - e))⁻¹ := by
      rw [hm, one_div, Real.inv_rpow (by positivity), Real.mul_rpow zero_le_two hp.le]
    have h3 : (2 : ℝ) ^ (-e) * 2 = 2 ^ (1 - e) := by
      rw [show (1 : ℝ) - e = -e + 1 by ring, Real.rpow_add two_pos, Real.rpow_one]
    have h4 : (0 : ℝ) < 2 ^ (1 - e) := Real.rpow_pos_of_pos two_pos _
    have h5 : 0 < N.prob v ^ (1 - e) := Real.rpow_pos_of_pos hp _
    rw [h2]
    calc 2 ^ (-e) * N.prob v ^ (1 - e) * (2 * ((2 : ℝ) ^ (1 - e) * N.prob v ^ (1 - e))⁻¹)
        = (2 ^ (-e) * 2) * N.prob v ^ (1 - e) * ((2 : ℝ) ^ (1 - e) * N.prob v ^ (1 - e))⁻¹ := by ring
      _ = 1 := by rw [h3, mul_inv_cancel₀ (mul_pos h4 h5).ne']
  refine le_of_mul_le_mul_right ?_ (by positivity : 0 < 2 * m ^ (1 - e))
  rw [he]
  exact hfin

end Tree

/-- A tree in the sense of Mathlib can be rooted at every vertex. -/
theorem exists_isRooted {G : SimpleGraph V} (hG : G.IsTree) (N : Network V)
    (hN : ∀ x y, x ≠ y → (N.w x y ≠ 0 ↔ G.Adj x y)) (v : V) :
    ∃ par depth, IsRooted N v par depth := by
  classical
  choose f hf hu using fun x => hG.existsUnique_path x v
  have hcons : ∀ x, x ≠ v → ∃ y, ∃ h : G.Adj x y, f x = SimpleGraph.Walk.cons h (f y) := by
    intro x hx
    have hp := hf x
    cases hfx : f x with
    | nil => exact absurd rfl hx
    | @cons _ y _ h p =>
      rw [hfx] at hp
      refine ⟨y, h, ?_⟩
      have : p = f y := hu y p ((SimpleGraph.Walk.cons_isPath_iff h p).1 hp).1
      rw [this]
  choose! par hadj hpar using hcons
  have hpu : ∀ x y, x ≠ v → ∀ h : G.Adj x y, f x = SimpleGraph.Walk.cons h (f y) → par x = y := by
    intro x y hx h he
    have h2 := (hpar x hx).symm.trans he
    simpa using congrArg SimpleGraph.Walk.snd h2
  have hout : ∀ x y, G.Adj x y → x ∉ (f y).support → x ≠ v ∧ y = par x := by
    intro x y h hx
    have hxv : x ≠ v := fun hv => hx (by rw [hv]; exact (f y).end_mem_support)
    have hp : (SimpleGraph.Walk.cons h (f y)).IsPath :=
      (SimpleGraph.Walk.cons_isPath_iff h (f y)).2 ⟨hf y, hx⟩
    exact ⟨hxv, (hpu x y hxv h (hu x _ hp).symm).symm⟩
  have hlen : ∀ x y, x ≠ y → x ∈ (f y).support → (f x).length < (f y).length := by
    intro x y hxy hx
    have h1 : (f y).dropUntil x hx = f x := hu x _ ((hf y).dropUntil hx)
    have h2 := congrArg SimpleGraph.Walk.length ((f y).take_spec hx)
    rw [SimpleGraph.Walk.length_append, h1] at h2
    have h3 : ((f y).takeUntil x hx).length ≠ 0 := fun h0 =>
      hxy (SimpleGraph.Walk.eq_of_length_eq_zero h0).symm
    omega
  refine ⟨par, fun x => (f x).length, ⟨fun x hx => ?_, fun x hx => ?_, fun x y hxy hw => ?_⟩⟩
  · have := congrArg SimpleGraph.Walk.length (hpar x hx)
    rw [SimpleGraph.Walk.length_cons] at this
    omega
  · have h := hadj x hx
    exact lt_of_le_of_ne (N.nonneg _ _) ((hN x (par x) h.ne).2 h).symm
  · have h := (hN x y hxy).1 hw
    by_cases h1 : x ∈ (f y).support
    · by_cases h2 : y ∈ (f x).support
      · exact absurd (hlen x y hxy h1) (not_lt.2 (hlen y x hxy.symm h2).le)
      · exact Or.inr (hout y x h.symm h2)
    · exact Or.inl (hout x y h h1)

/-- **Main theorem for trees**: if the edges between different vertices form a tree, then every vertex `v` with
positive weight can be raised to `2 ^ (-e) * p ^ (1 - e)`. -/
theorem tree_control_of_isTree {G : SimpleGraph V} (hG : G.IsTree) (N : Network V)
    (hN : ∀ x y, x ≠ y → (N.w x y ≠ 0 ↔ G.Adj x y)) (v : V) (hv : 0 < N.deg v) {e : ℝ} (h0 : 0 < e)
    (h1 : e < 1) :
    ∃ K, N.IsControl K ∧ (∃ μ, IsStat (N.mix e K) μ) ∧
      ∀ μ, IsStat (N.mix e K) μ → 2 ^ (-e) * N.prob v ^ (1 - e) ≤ μ v := by
  classical
  obtain ⟨par, depth, hr⟩ := exists_isRooted hG N hN v
  exact tree_control hr hv h0 h1

/-- The graph with two vertices is such a tree. -/
theorem pair_isRooted : IsRooted pair true (fun _ => true) (fun x => if x then 0 else 1) := by
  refine ⟨fun x hx => ?_, fun x hx => ?_, fun x y hxy _ => ?_⟩
  · cases x <;> simp_all
  · cases x <;> simp_all [pair]
  · cases x <;> cases y <;> simp_all

/-- On two vertices the bound of `tree_control` is an equality for every rule. -/
theorem pair_sharp {e : ℝ} {K : Bool → Bool → ℝ} (hK : pair.IsControl K) {μ : Bool → ℝ}
    (hμ : IsStat (pair.mix e K) μ) (v : Bool) : μ v = 2 ^ (-e) * pair.prob v ^ (1 - e) := by
  rw [pair_stat hK hμ, pair_prob, one_div, Real.inv_rpow zero_le_two, ← Real.rpow_neg zero_le_two,
    ← Real.rpow_add two_pos, show -e + -(1 - e) = (-1 : ℝ) by ring, Real.rpow_neg_one]

end BiasedWalk
