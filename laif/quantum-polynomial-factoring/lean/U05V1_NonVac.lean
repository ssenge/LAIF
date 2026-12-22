import U05V1_Stage

/-!
# Non-vacuity and failing cases for the order-finding stage
-/

namespace U05V1
open U05C2 U05CM U05Z U05B U05D U05Q1 U05W1 Filter Topology Polynomial

open scoped Classical in
/-- Every irreducible factor of `X ^ n` over a field has degree one. -/
theorem natDegree_of_mem_factors_X_pow {F : Type*} [Field F] (n : ℕ)
    {g : F[X]} (hg : g ∈ UniqueFactorizationMonoid.normalizedFactors ((X : F[X]) ^ n)) :
    g.natDegree = 1 := by
  have hirr : Irreducible g := UniqueFactorizationMonoid.irreducible_of_normalized_factor g hg
  have hdvd : g ∣ (X : F[X]) ^ n := UniqueFactorizationMonoid.dvd_of_mem_normalizedFactors hg
  have hX : g ∣ (X : F[X]) := hirr.prime.dvd_of_dvd_pow hdvd
  have h1 : g.natDegree ≤ 1 := by
    simpa using Polynomial.natDegree_le_of_dvd hX Polynomial.X_ne_zero
  exact le_antisymm h1 (Irreducible.natDegree_pos hirr)

/-- The polynomial with all coefficients zero is `X ^ n`. -/
theorem polyOf_zero {F : Type*} [Field F] (n : ℕ) : polyOf n (fun _ : Fin n => (0 : F)) = X ^ n := by
  simp [polyOf]

open scoped Classical in
/-- For `q` a prime power there is an input of every degree whose order is one. -/
theorem exists_shapeOrder_one (n q : ℕ) (hq : IsPrimePow q) :
    ∃ x : Fin n → Fin q, shapeOrders n q x = 1 := by
  letI := (fieldOf q hq).fld
  refine ⟨fun _ => (idx (fieldOf q hq)).symm 0, ?_⟩
  rw [shapeOrders_of_pow hq]
  have : (fun i : Fin n => idx (fieldOf q hq) ((idx (fieldOf q hq)).symm (0 : (fieldOf q hq).F)))
      = fun _ => 0 := by funext i; simp
  rw [this, polyOf_zero]
  unfold lcmParts shapeMultiset
  apply Nat.dvd_one.mp
  apply Finset.lcm_dvd
  intro d hd
  rw [Multiset.mem_toFinset, Multiset.mem_map] at hd
  obtain ⟨g, hg, rfl⟩ := hd
  simp [natDegree_of_mem_factors_X_pow n hg]

/-- Non-vacuity: the zero-cost primitive with success probability one satisfies `OrderBound`. -/
theorem orderBound_P0 : OrderBound P0 := by
  refine ⟨⟨fun _ _ => 0, bnd_const 0 le_rfl, ?_⟩, ?_, ?_⟩
  · intro n m ℓ L _ _ _ _; simp [P0]
  · simp [P0]
  · simp [P0]

/-- Non-vacuity of (1), (2), (3) on a concrete primitive. -/
theorem nonvac_P0 :
    (∃ c0, 0 < c0 ∧ c0 < 1 ∧ ConstSuccess (stageOfPrims P0) (goodOfShape shapeOrders) c0) ∧
    SmallOrderCost (stageOfPrimsFix P0) :=
  ⟨constSuccess_of_prims P0 orderBound_P0, smallOrderCost_of_prims P0 orderBound_P0⟩

/-- For `q = 2 ^ j` with `j ≥ 1` the field length is `j + 2`. -/
theorem fieldLog_two_pow (j : ℕ) : fieldLog (2 ^ j) = (j : ℝ) + 2 := by
  unfold fieldLog
  rw [show (((2 ^ j : ℕ)) : ℝ) = (2 : ℝ) ^ j by push_cast; rfl, Real.logb_pow, Real.logb_self_eq_one (by norm_num)]
  simp

theorem isPrimePow_two_pow (j : ℕ) (hj : 1 ≤ j) : IsPrimePow (2 ^ j) :=
  (Nat.prime_two.isPrimePow).pow (by omega)

/-- A primitive whose cost at precision zero is exponential in the field length. -/
noncomputable def Pbad : Prims := { P0 with Cord := fun _ ℓ L => if ℓ = 0 then Real.exp L else 0 }

theorem orderBound_Pbad : OrderBound Pbad := by
  refine ⟨⟨fun _ _ => 0, bnd_const 0 le_rfl, ?_⟩, ?_, ?_⟩
  · intro n m ℓ L _ _ hℓ _
    have : ℓ ≠ 0 := by omega
    simp [Pbad, this]
  · simp [Pbad, P0]
  · simp [Pbad, P0]

/-- The exponential function exceeds every polynomial multiple eventually. -/
theorem exp_not_le_poly (K : ℝ) (C : ℕ) :
    ¬ ∀ j : ℕ, 1 ≤ j → Real.exp ((j : ℝ) + 2) ≤ K * ((j : ℝ) + 2) ^ C := by
  intro h
  obtain ⟨j, hj⟩ := exists_nat_gt (max K 0 * (C + 1).factorial + 1)
  have hj1 : 1 ≤ j := by
    have : (0 : ℝ) ≤ max K 0 * (C + 1).factorial := by positivity
    have : (0 : ℝ) < j := by linarith
    exact_mod_cast this
  have h1 := h j hj1
  have h2 := Real.pow_div_factorial_le_exp ((j : ℝ) + 2) (by positivity) (C + 1)
  have hx : (0 : ℝ) < (j : ℝ) + 2 := by positivity
  have hf : (0 : ℝ) < ((C + 1).factorial : ℝ) := by exact_mod_cast Nat.factorial_pos _
  have h3 : ((j : ℝ) + 2) ^ (C + 1) / ((C + 1).factorial : ℝ) ≤ max K 0 * ((j : ℝ) + 2) ^ C :=
    h2.trans (h1.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)))
  rw [div_le_iff₀ hf, pow_succ] at h3
  have h4 : ((j : ℝ) + 2) ≤ max K 0 * ((C + 1).factorial : ℝ) := by
    have hp : (0 : ℝ) < ((j : ℝ) + 2) ^ C := by positivity
    nlinarith [h3, hp]
  linarith

/-- The literal stage `stageOfPrims` fails `SmallOrderCost` for a primitive that satisfies
`OrderBound`: the clause `1 ≤ ℓ` does not constrain the cost at precision zero, which is the
precision at degree one. The corrected stage satisfies it (`smallOrderCost_of_prims`). -/
theorem not_smallOrderCost_literal : ¬ SmallOrderCost (stageOfPrims Pbad) := by
  rintro ⟨F, ⟨C, hC⟩, h⟩
  obtain ⟨K, hK, hb⟩ := hC 1 one_pos
  apply exp_not_le_poly K C
  intro j hj
  have hq := isPrimePow_two_pow j hj
  obtain ⟨x, hx⟩ := exists_shapeOrder_one 1 (2 ^ j) hq
  have hnl : x ∉ largeOrders (stageOfPrims Pbad).order 1 (2 ^ j) := by
    simp [largeOrders, stageOfPrims, hx, precision]
  have h' := h 1 (2 ^ j) le_rfl hq x hnl
  simp only [stageOfPrims] at h'
  obtain ⟨-, -, -, h5⟩ := h'
  rw [repeatCost_eq (by simp [Pbad, P0]) (by simp [Pbad, P0])] at h5
  have h6 := (hb 1 le_rfl (fieldLog (2 ^ j)) (by rw [fieldLog_two_pow]; have : (0:ℝ) ≤ j := Nat.cast_nonneg _; linarith)).2
  rw [fieldLog_two_pow] at h5 h6
  simp [Pbad, P0, precision] at h5
  simpa using h5.trans h6

/-- A primitive whose order-finding cost is exponential in the precision. -/
noncomputable def Pexp2 : Prims := { P0 with Cord := fun _ ℓ _ => (2 : ℝ) ^ ℓ }

theorem precision_two_pow (k : ℕ) : precision (2 ^ k) = k ^ 2 := by
  unfold precision
  rw [show (((2 ^ k : ℕ)) : ℝ) = (2 : ℝ) ^ k by push_cast; rfl, Real.logb_pow,
    Real.logb_self_eq_one (by norm_num)]
  rw [mul_one, show ((k : ℝ)) ^ 2 = ((k ^ 2 : ℕ) : ℝ) by push_cast; ring]
  exact Nat.ceil_natCast _

/-- A primitive with order-finding cost exponential in the precision does not satisfy the
small-order cost bound. -/
theorem not_smallOrderCost_exp : ¬ SmallOrderCost (stageOfPrimsFix Pexp2) := by
  rintro ⟨F, ⟨C, hC⟩, h⟩
  obtain ⟨K, hK, hb⟩ := hC 1 one_pos
  obtain ⟨m, hm⟩ := exists_nat_gt (K * 3 ^ C)
  set k := m + 3 with hk
  have hq : IsPrimePow 2 := Nat.prime_two.isPrimePow
  obtain ⟨x, hx⟩ := exists_shapeOrder_one (2 ^ k) 2 hq
  have hpre := precision_two_pow k
  have hnl : x ∉ largeOrders (stageOfPrimsFix Pexp2).order (2 ^ k) 2 := by
    intro hmem
    have h0 := (Finset.mem_filter.mp hmem).2
    simp only [stageOfPrimsFix] at h0
    rw [hx] at h0
    exact absurd h0 (not_lt.mpr Nat.one_le_two_pow)
  have h' := h (2 ^ k) 2 (Nat.one_le_two_pow) hq x hnl
  simp only [stageOfPrimsFix] at h'
  obtain ⟨-, -, -, h5⟩ := h'
  rw [repeatCost_eq (by simp [Pexp2, P0]) (by simp [Pexp2, P0])] at h5
  have hL : fieldLog 2 = 3 := by
    unfold fieldLog; rw [show ((2 : ℕ) : ℝ) = 2 by norm_num, Real.logb_self_eq_one (by norm_num)]; norm_num
  have h6 := (hb (2 ^ k) Nat.one_le_two_pow (fieldLog 2) (by rw [hL]; norm_num)).2
  rw [hL] at h5 h6
  simp only [Pexp2, P0, hpre, div_one] at h5
  have hmax : k ^ 2 ≤ max (k ^ 2) 1 := le_max_left _ _
  have h7 : (2 : ℝ) ^ (k ^ 2) ≤ K * (((2 ^ k : ℕ) : ℝ)) ^ ((1 : ℝ) + 1) * 3 ^ C := by
    refine le_trans ?_ (h5.trans h6)
    exact pow_le_pow_right₀ (by norm_num) hmax
  have h8 : (((2 ^ k : ℕ) : ℝ)) ^ ((1 : ℝ) + 1) = (2 : ℝ) ^ (2 * k) := by
    rw [show ((1 : ℝ) + 1) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    push_cast; rw [← pow_mul, mul_comm]
  rw [h8] at h7
  have h9 : (2 : ℝ) ^ (k ^ 2) = (2 : ℝ) ^ (2 * k) * (2 : ℝ) ^ (k ^ 2 - 2 * k) := by
    rw [← pow_add]; congr 1
    have : 2 * k ≤ k ^ 2 := by nlinarith [hk]
    omega
  have h10 : (m : ℝ) < (2 : ℝ) ^ (k ^ 2 - 2 * k) := by
    have : m < k ^ 2 - 2 * k := by
      rw [hk]; have : (m + 3) ^ 2 - 2 * (m + 3) = m ^ 2 + 4 * m + 3 := by
        have : 2 * (m + 3) ≤ (m + 3) ^ 2 := by nlinarith
        zify [this]; ring
      rw [this]; nlinarith
    calc (m : ℝ) < ((k ^ 2 - 2 * k : ℕ) : ℝ) := by exact_mod_cast this
      _ < (2 : ℝ) ^ (k ^ 2 - 2 * k) := by exact_mod_cast Nat.lt_two_pow_self
  have hpos : (0 : ℝ) < (2 : ℝ) ^ (2 * k) := by positivity
  have h11 : (K * 3 ^ C) * (2 : ℝ) ^ (2 * k) < (2 : ℝ) ^ (2 * k) * (2 : ℝ) ^ (k ^ 2 - 2 * k) := by
    nlinarith
  rw [h9] at h7
  nlinarith [h7, h11]

end U05V1
