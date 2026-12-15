import MultiFactorMain
namespace MultiFactor
open Finset

/-- Non-vacuity of `cost_arithmetic`: the hypotheses hold in an explicit instance with `m ≠ 0`
(`n = 4`, `d = 2`, `m = 62`), and the inequality fails when `m ≤ 31 d` is dropped. -/
theorem cost_arithmetic_content :
    (∃ n d m : ℕ, 4 ≤ n ∧ d = ⌈Real.sqrt n⌉₊ ∧ m ≤ 31 * d ∧ m ≠ 0 ∧
      ((m * d : ℕ) : ℝ) * Real.log d * Real.log (m * d) ≤ 2000 * n * (Real.log n) ^ 2) ∧
    (∃ n d m : ℕ, 4 ≤ n ∧ d = ⌈Real.sqrt n⌉₊ ∧ ¬ m ≤ 31 * d ∧
      ¬ (((m * d : ℕ) : ℝ) * Real.log d * Real.log (m * d) ≤ 2000 * n * (Real.log n) ^ 2)) := by
  have hd : ⌈Real.sqrt ((4 : ℕ) : ℝ)⌉₊ = 2 := by
    rw [show ((4 : ℕ) : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]; simp
  have hl2 : (0.6931 : ℝ) < Real.log 2 := by have := Real.log_two_gt_d9; linarith
  have hl2' : Real.log 2 < 0.6932 := by have := Real.log_two_lt_d9; linarith
  have hl4 : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
  constructor
  · refine ⟨4, 2, 62, by norm_num, hd.symm, by norm_num, by norm_num, ?_⟩
    have h124 : Real.log ((62 : ℝ) * 2) ≤ 7 * Real.log 2 := by
      have := Real.log_le_log (by norm_num : (0 : ℝ) < 62 * 2) (by norm_num : (62 : ℝ) * 2 ≤ 2 ^ 7)
      rw [Real.log_pow] at this
      simpa using this
    have h0 : (0 : ℝ) ≤ Real.log ((62 : ℝ) * 2) := Real.log_nonneg (by norm_num)
    have hl0 : (0 : ℝ) ≤ Real.log 2 := by linarith
    push_cast
    rw [hl4]
    have h3 : Real.log 2 * Real.log ((62 : ℝ) * 2) ≤ Real.log 2 * (7 * Real.log 2) :=
      mul_le_mul_of_nonneg_left h124 hl0
    nlinarith [sq_nonneg (Real.log 2)]
  · refine ⟨4, 2, 1000000, by norm_num, hd.symm, by norm_num, ?_⟩
    intro h
    have h1 : (1 : ℝ) ≤ Real.log ((1000000 : ℝ) * 2) := by
      rw [Real.le_log_iff_exp_le (by norm_num)]
      have := Real.exp_one_lt_d9
      linarith
    have hl0 : (0 : ℝ) ≤ Real.log 2 := by linarith
    push_cast at h
    rw [hl4] at h
    have h3 : Real.log 2 * 1 ≤ Real.log 2 * Real.log ((1000000 : ℝ) * 2) :=
      mul_le_mul_of_nonneg_left h1 hl0
    nlinarith [sq_nonneg (Real.log 2)]

/-- Non-vacuity of `char_bound_arith`: the conclusion is not true for all `d` (it fails at
`d = 1`, `A = 1`), so the threshold `d0` is needed. -/
theorem char_bound_arith_content :
    ¬ (2 * (1 : ℝ) * (((1 : ℕ) : ℝ) ^ 2 + 21 * ((1 : ℕ) : ℝ)) ^ 3 * Real.exp (-(10.5) * ((1 : ℕ) : ℝ)) ≤
      Real.exp (-10 * (((1 : ℕ) : ℝ)))) := by
  intro h
  have e : Real.exp (-10 * (((1 : ℕ) : ℝ))) = Real.exp (-(10.5) * ((1 : ℕ) : ℝ)) * Real.exp (0.5) := by
    rw [← Real.exp_add]; congr 1; norm_num
  rw [e] at h
  have hp : 0 < Real.exp (-(10.5) * ((1 : ℕ) : ℝ)) := Real.exp_pos _
  have h5 : Real.exp 0.5 ≤ 3 := by
    have h1 : Real.exp 0.5 ≤ Real.exp 1 := Real.exp_le_exp.mpr (by norm_num)
    have := Real.exp_one_lt_d9; linarith
  norm_num at h
  nlinarith

/-- Non-vacuity of `union_arith`: the hypothesis `2 ≤ d` holds with `d = 2`, and the exponent
`-5 d²` cannot be replaced by `-d²` (the inequality then fails at `d = 2`). -/
theorem union_arith_content :
    (2 ≤ 2 ∧ Real.exp (((2 : ℕ) : ℝ) ^ 2) * (30 : ℝ) ^ (((2 : ℕ) : ℝ) / 2) *
        Real.exp (-5 * ((2 : ℕ) : ℝ) ^ 2) ≤ ((2 : ℕ) : ℝ) ^ (-(2 * ((2 : ℕ) : ℝ)))) ∧
    ¬ (Real.exp (((2 : ℕ) : ℝ) ^ 2) * (30 : ℝ) ^ (((2 : ℕ) : ℝ) / 2) *
        Real.exp (-1 * ((2 : ℕ) : ℝ) ^ 2) ≤ ((2 : ℕ) : ℝ) ^ (-(2 * ((2 : ℕ) : ℝ)))) := by
  refine ⟨⟨le_rfl, union_arith 2 le_rfl⟩, ?_⟩
  intro h
  have e1 : Real.exp (((2 : ℕ) : ℝ) ^ 2) * (30 : ℝ) ^ (((2 : ℕ) : ℝ) / 2) *
        Real.exp (-1 * ((2 : ℕ) : ℝ) ^ 2) = 30 := by
    have : (30 : ℝ) ^ (((2 : ℕ) : ℝ) / 2) = 30 := by
      rw [show (((2 : ℕ) : ℝ) / 2) = 1 by norm_num, Real.rpow_one]
    rw [this, mul_assoc, mul_comm, mul_assoc, ← Real.exp_add]; norm_num
  have e2 : ((2 : ℕ) : ℝ) ^ (-(2 * ((2 : ℕ) : ℝ))) = 1 / 16 := by
    rw [show (-(2 * ((2 : ℕ) : ℝ))) = -((4 : ℕ) : ℝ) by norm_num, Real.rpow_neg (by norm_num),
      Real.rpow_natCast]; norm_num
  rw [e1, e2] at h
  norm_num at h

lemma dir1_eq_one (ψ : DirichletCharacter ℂ 1) : ψ = 1 := by
  ext a
  have : ((a : (ZMod 1)ˣ) : ZMod 1) = 1 := Subsingleton.elim _ _
  simp [this]

/-- Non-vacuity of `second_moment_bound`. (1) The hypotheses hold in an explicit instance
(`N = 1`, `d = 0`, `X = 2`, `H = 1`, `χ = 1`). (2) Without the order hypothesis the conclusion
fails: for `N = 1`, `d = 1`, `X = 2`, `H = 22027`, `χ = 1` all other hypotheses hold
(there is no non-principal character modulo `1`), but the second moment is `(2H+1)²`. -/
theorem second_moment_content :
    (∃ (X d H : ℕ) (χ : DirichletCharacter ℂ 1), (primesUpTo 1 X).Nonempty ∧
        Real.exp (10 * d) ≤ H ∧ Real.exp (10 * d) ≤ (orderOf χ : ℝ) ∧
        (∀ ψ : DirichletCharacter ℂ 1, ψ ≠ 1 →
          ‖avgC (primesUpTo 1 X) (fun p => ψ (p : ZMod 1))‖ ≤ Real.exp (-10 * d))) ∧
    (∃ (X d H : ℕ) (χ : DirichletCharacter ℂ 1), (primesUpTo 1 X).Nonempty ∧
        Real.exp (10 * d) ≤ H ∧
        (∀ ψ : DirichletCharacter ℂ 1, ψ ≠ 1 →
          ‖avgC (primesUpTo 1 X) (fun p => ψ (p : ZMod 1))‖ ≤ Real.exp (-10 * d)) ∧
        ¬ (avgR (Fintype.piFinset fun _ : Fin d => primesUpTo 1 X)
            (fun b => ‖Fchar χ H d b‖ ^ 2) ≤
          30 ^ d * Real.exp (-10 * (d : ℝ) ^ 2) * (H : ℝ) ^ (2 * d))) := by
  have hne : (primesUpTo 1 2).Nonempty := ⟨2, by simp [primesUpTo, Nat.prime_two]⟩
  constructor
  · refine ⟨2, 0, 1, 1, hne, by simp, by simp, fun ψ hψ => absurd (dir1_eq_one ψ) hψ⟩
  · refine ⟨2, 1, 22027, 1, hne, ?_, fun ψ hψ => absurd (dir1_eq_one ψ) hψ, ?_⟩
    · have h := Real.exp_one_lt_d9
      have : Real.exp (10 * ((1 : ℕ) : ℝ)) = (Real.exp 1) ^ 10 := by
        rw [← Real.exp_nat_mul]; norm_num
      rw [this]
      have h2 : Real.exp 1 ≤ 2.7182818286 := h.le
      calc (Real.exp 1) ^ 10 ≤ 2.7182818286 ^ 10 := pow_le_pow_left₀ (Real.exp_pos _).le h2 10
        _ ≤ 22027 := by norm_num
    · intro h
      have hone : ∀ x : ZMod 1, (1 : DirichletCharacter ℂ 1) x = 1 :=
        fun x => MulChar.one_apply (isUnit_of_subsingleton x)
      have hF : ∀ b : Fin 1 → ℕ, ‖Fchar (1 : DirichletCharacter ℂ 1) 22027 1 b‖ ^ 2 =
          (44055 : ℝ) ^ 2 := by
        intro b
        simp only [Fchar, hone, one_zpow, Finset.sum_const, Int.card_Icc]
        simp
      simp_rw [hF] at h
      have hne2 : (Fintype.piFinset fun _ : Fin 1 => primesUpTo 1 2).Nonempty :=
        Fintype.piFinset_nonempty.mpr fun _ => hne
      have hc : (0 : ℝ) < (Fintype.piFinset fun _ : Fin 1 => primesUpTo 1 2).card := by
        exact_mod_cast hne2.card_pos
      unfold avgR at h
      rw [Finset.sum_const, nsmul_eq_mul, ← mul_assoc, inv_mul_cancel₀ hc.ne', one_mul] at h
      have he : Real.exp (-10 * ((1 : ℕ) : ℝ) ^ 2) ≤ 1 / 11 := by
        have h1 : (11 : ℝ) ≤ Real.exp 10 := by
          have := Real.add_one_le_exp (10 : ℝ); linarith
        have : Real.exp (-10 * ((1 : ℕ) : ℝ) ^ 2) = (Real.exp 10)⁻¹ := by
          rw [← Real.exp_neg]; norm_num
        rw [this, one_div]
        exact inv_anti₀ (by norm_num) h1
      norm_num at h he ⊢
      nlinarith [Real.exp_pos (-10)]

/-- Non-vacuity of `lemma1`: for `N = 1`, `d = 0`, `H = 1` the sum over characters is a
nonempty sum equal to the bound `d^{-2d} H^d = 1`. -/
theorem lemma1_content :
    ∑ χ ∈ (Finset.univ.filter fun χ : DirichletCharacter ℂ 1 =>
        Real.exp (10 * ((0 : ℕ) : ℝ)) ≤ (orderOf χ : ℝ)),
      Real.sqrt (avgR (Fintype.piFinset fun _ : Fin 0 => primesUpTo 1 ⌊Real.exp (21 * ((0 : ℕ) : ℝ))⌋₊)
        (fun b => ‖Fchar χ 1 0 b‖ ^ 2)) = ((0 : ℕ) : ℝ) ^ (-(2 * ((0 : ℕ) : ℝ))) * ((1 : ℕ) : ℝ) ^ 0 := by
  have hfil : (Finset.univ.filter fun χ : DirichletCharacter ℂ 1 =>
      Real.exp (10 * ((0 : ℕ) : ℝ)) ≤ (orderOf χ : ℝ)) = {1} := by
    ext χ
    simp [dir1_eq_one χ]
    exact (dir1_eq_one default).symm
  rw [hfil, Finset.sum_singleton]
  simp [avgR, Fchar]

end MultiFactor
