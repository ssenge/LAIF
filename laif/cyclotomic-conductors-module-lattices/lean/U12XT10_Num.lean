import Mathlib

/-!
# Theorem 10 over `Z[ζ_c]`: the real-number steps

Constants of the proof of Theorem 10 (a) to (c): the choice of the radius, the Hoeffding exponent, the
small-ratio chain, the union-bound constant, the arithmetic and geometric mean step and the norm estimates for
the secret ideal.
-/

namespace U12XT10

open Real

/-- Step 0: an interval `[a, b]` with `0 < a < b` contains a number `ϱ` with `ϱ²` rational. -/
theorem exists_rho_sq_rat (a b : ℝ) (ha : 0 < a) (hab : a < b) :
    ∃ ρ : ℝ, a ≤ ρ ∧ ρ ≤ b ∧ ∃ r : ℚ, ρ ^ 2 = r := by
  obtain ⟨r, h1, h2⟩ := exists_rat_btwn (show a ^ 2 < b ^ 2 by nlinarith)
  have hr : (0:ℝ) ≤ r := by have : 0 < a ^ 2 := by positivity
                            linarith
  refine ⟨Real.sqrt r, ?_, ?_, r, Real.sq_sqrt hr⟩
  · exact Real.le_sqrt_of_sq_le h1.le
  · exact Real.sqrt_le_iff.2 ⟨by linarith, h2.le⟩

/-- The interval of Step 0 has positive length: `e^{-η/3} < e^{-η/4}` for `η > 0`. -/
theorem rho_interval_nonempty (η V : ℝ) (hη : 0 < η) (hV : 0 < V) :
    Real.exp (-η / 3) * V < Real.exp (-η / 4) * V :=
  mul_lt_mul_of_pos_right (Real.exp_lt_exp.2 (by linarith)) hV

/-- Step 0, complete: for `η > 0`, `γ0 > 0`, `V = ν_c λ_q > 0` there is `ϱ` with `ϱ²` rational and
`e^{-η/3} V ≤ γ0 ϱ ≤ e^{-η/4} V`. -/
theorem exists_rho (η γ0 V : ℝ) (hη : 0 < η) (hγ : 0 < γ0) (hV : 0 < V) :
    ∃ ρ : ℝ, ∃ r : ℚ, ρ ^ 2 = r ∧
      Real.exp (-η / 3) * V ≤ γ0 * ρ ∧ γ0 * ρ ≤ Real.exp (-η / 4) * V := by
  have hlt := rho_interval_nonempty η V hη hV
  have ha : 0 < Real.exp (-η / 3) * V / γ0 := by positivity
  obtain ⟨ρ, h1, h2, r, hr⟩ := exists_rho_sq_rat _ _ ha
    (div_lt_div_of_pos_right hlt hγ)
  refine ⟨ρ, r, hr, ?_, ?_⟩
  · rw [div_le_iff₀ hγ] at h1; linarith
  · rw [le_div_iff₀ hγ] at h2; linarith

/-- Step 4, constant: `(1 + η/√2)^{1/2} 2^{-η} < e^{-η/3}` for `0 < η ≤ 1`. -/
theorem step4_const (η : ℝ) (hη : 0 < η) :
    Real.sqrt (1 + η / Real.sqrt 2) * (2:ℝ) ^ (-η) < Real.exp (-η / 3) := by
  have hs2 : Real.sqrt 2 < 1.4143 := by
    rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have hs2p : 1.4141 < Real.sqrt 2 := by
    rw [Real.lt_sqrt (by norm_num)]; norm_num
  have hl2 : (0.6931:ℝ) < Real.log 2 := lt_trans (by norm_num) Real.log_two_gt_d9
  have hy : 0 ≤ η / Real.sqrt 2 := by positivity
  -- sqrt(1+y) ≤ exp(y/2)
  have h1 : Real.sqrt (1 + η / Real.sqrt 2) ≤ Real.exp (η / Real.sqrt 2 / 2) := by
    rw [Real.sqrt_le_left (by positivity)]
    have := Real.add_one_le_exp (η / Real.sqrt 2)
    calc 1 + η / Real.sqrt 2 ≤ Real.exp (η / Real.sqrt 2) := by linarith
      _ = Real.exp (η / Real.sqrt 2 / 2) ^ 2 := by rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
  have h2 : (2:ℝ) ^ (-η) = Real.exp (-η * Real.log 2) := by
    rw [Real.rpow_def_of_pos (by norm_num)]; ring_nf
  have key : η / Real.sqrt 2 / 2 + -η * Real.log 2 < -η / 3 := by
    have : 1 / Real.sqrt 2 < 0.7072 := by
      rw [div_lt_iff₀ (by positivity)]; nlinarith
    have h3 : η / Real.sqrt 2 / 2 < η * 0.3536 := by
      have : η / Real.sqrt 2 = η * (1 / Real.sqrt 2) := by ring
      rw [this]; nlinarith
    nlinarith
  calc Real.sqrt (1 + η / Real.sqrt 2) * (2:ℝ) ^ (-η)
      ≤ Real.exp (η / Real.sqrt 2 / 2) * Real.exp (-η * Real.log 2) := by
        rw [h2]; exact mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
    _ = Real.exp (η / Real.sqrt 2 / 2 + -η * Real.log 2) := (Real.exp_add _ _).symm
    _ < Real.exp (-η / 3) := Real.exp_lt_exp.2 key

/-- Step 4, the small-ratio chain. If the norm `N` of the sample satisfies
`N ≤ τ (1 + η/√2)^{1/2} (kn)^{1/2} σ`, and `σ ≤ ν Q / (2^η γ0 τ (kn)^{1/2})` with `Q ≤ λ`, then
`N < e^{-η/3} ν λ / γ0`. -/
theorem step4_chain (η γ0 τ ν Q lam σ N kn : ℝ) (hη : 0 < η) (hγ : 0 < γ0) (hτ : 0 < τ) (hν : 0 < ν)
    (hQ : 0 < Q) (hQl : Q ≤ lam) (hkn : 0 < kn)
    (hN : N ≤ τ * Real.sqrt (1 + η / Real.sqrt 2) * Real.sqrt kn * σ)
    (hσ : σ ≤ ν * Q / ((2:ℝ) ^ η * γ0 * τ * Real.sqrt kn)) :
    N < Real.exp (-η / 3) * ν * lam / γ0 := by
  have hsk : 0 < Real.sqrt kn := Real.sqrt_pos.2 hkn
  have h2η : 0 < (2:ℝ) ^ η := by positivity
  have hc := step4_const η hη
  have hneg : (2:ℝ) ^ (-η) = ((2:ℝ) ^ η)⁻¹ := Real.rpow_neg (by norm_num) η
  have hsig : τ * Real.sqrt kn * σ ≤ ν * Q / ((2:ℝ) ^ η * γ0) := by
    have := mul_le_mul_of_nonneg_left hσ (by positivity : 0 ≤ τ * Real.sqrt kn)
    refine this.trans (le_of_eq ?_)
    field_simp
  have hS : 0 ≤ Real.sqrt (1 + η / Real.sqrt 2) := Real.sqrt_nonneg _
  calc N ≤ Real.sqrt (1 + η / Real.sqrt 2) * (τ * Real.sqrt kn * σ) := by nlinarith [hN]
    _ ≤ Real.sqrt (1 + η / Real.sqrt 2) * (ν * Q / ((2:ℝ) ^ η * γ0)) :=
        mul_le_mul_of_nonneg_left hsig hS
    _ ≤ Real.sqrt (1 + η / Real.sqrt 2) * (ν * lam / ((2:ℝ) ^ η * γ0)) := by
        apply mul_le_mul_of_nonneg_left _ hS
        apply div_le_div_of_nonneg_right _ (by positivity)
        exact mul_le_mul_of_nonneg_left hQl hν.le
    _ = (Real.sqrt (1 + η / Real.sqrt 2) * (2:ℝ) ^ (-η)) * (ν * lam / γ0) := by
        rw [hneg]; field_simp
    _ < Real.exp (-η / 3) * (ν * lam / γ0) := by
        apply mul_lt_mul_of_pos_right hc
        have : 0 < ν * lam / γ0 := by
          have : 0 < lam := lt_of_lt_of_le hQ hQl
          positivity
        exact this
    _ = Real.exp (-η / 3) * ν * lam / γ0 := by ring

/-- Step 2: the constant `7`. With `S ≤ 3 e^{2w} ln(2q)` and `q ≥ 2`,
`(3/2)^k (2 S + 1) ≤ 7 e^{2w} (3/2)^k ln(2q)`. -/
theorem step2_const (k w : ℕ) (q S : ℝ) (hq : 2 ≤ q) (hS : S ≤ 3 * Real.exp (2 * w) * Real.log (2 * q)) :
    (3 / 2 : ℝ) ^ k * (2 * S + 1) ≤ 7 * Real.exp (2 * w) * (3 / 2) ^ k * Real.log (2 * q) := by
  have hl : (1:ℝ) < Real.log (2 * q) := by
    have h4 : Real.log 4 ≤ Real.log (2 * q) := Real.log_le_log (by norm_num) (by linarith)
    have : Real.log 4 = 2 * Real.log 2 := by
      rw [show (4:ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
    have := Real.log_two_gt_d9
    linarith
  have he : (1:ℝ) ≤ Real.exp (2 * w) := Real.one_le_exp (by positivity)
  have hx : 1 ≤ Real.exp (2 * w) * Real.log (2 * q) := by nlinarith
  have hk : (0:ℝ) < (3 / 2) ^ k := by positivity
  have : 2 * S + 1 ≤ 7 * (Real.exp (2 * w) * Real.log (2 * q)) := by nlinarith
  calc (3 / 2 : ℝ) ^ k * (2 * S + 1) ≤ (3 / 2) ^ k * (7 * (Real.exp (2 * w) * Real.log (2 * q))) :=
        mul_le_mul_of_nonneg_left this hk.le
    _ = 7 * Real.exp (2 * w) * (3 / 2) ^ k * Real.log (2 * q) := by ring

/-- Step 3: the Hoeffding exponent. With `t = 2^{-1/2} η (kn) σ²` and ranges `b_j = B² σ²` (`kn` of them),
`2 t² / (kn (B² σ²)²) = η² kn / B⁴`. -/
theorem hoeffding_exponent (η kn σ B : ℝ) (hkn : 0 < kn) (hσ : 0 < σ) (hB : 0 < B) :
    2 * (η / Real.sqrt 2 * kn * σ ^ 2) ^ 2 / (kn * (B ^ 2 * σ ^ 2) ^ 2) = η ^ 2 * kn / B ^ 4 := by
  have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have : Real.sqrt 2 ≠ 0 := by positivity
  field_simp
  rw [h2]; ring

/-- Step 3, the sum: on the complement of the tail event and the truncation event, the sum of squares is at most
`(1 + η/√2) kn σ²`. -/
theorem step3_sum (η kn σ ES SX : ℝ) (hES : ES ≤ kn * σ ^ 2)
    (hSX : SX - ES < η / Real.sqrt 2 * kn * σ ^ 2) :
    SX < (1 + η / Real.sqrt 2) * kn * σ ^ 2 := by nlinarith

lemma prod_rpow' {ι : Type*} (s : Finset ι) (f : ι → ℝ) (hf : ∀ i ∈ s, 0 ≤ f i) (r : ℝ) :
    (∏ i ∈ s, f i) ^ r = ∏ i ∈ s, f i ^ r := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha,
      Real.mul_rpow (hf a (by simp)) (Finset.prod_nonneg (fun i hi => hf i (by simp [hi]))),
      ih (fun i hi => hf i (by simp [hi]))]

/-- Mean inequality: for `y_1, ..., y_n ≥ 0`, `∏ y_i ≤ ((∑ y_i) / n)^n`. -/
theorem prod_le_mean_pow {ι : Type*} (s : Finset ι) (y : ι → ℝ) (hy : ∀ i ∈ s, 0 ≤ y i) :
    ∏ i ∈ s, y i ≤ ((∑ i ∈ s, y i) / s.card) ^ s.card := by
  rcases s.eq_empty_or_nonempty with rfl | hne
  · simp
  have hpos : (0:ℝ) < s.card := by exact_mod_cast hne.card_pos
  have := Real.geom_mean_le_arith_mean_weighted s (fun _ => 1 / (s.card : ℝ)) y
    (fun i _ => by positivity) (by simp [Finset.sum_const, nsmul_eq_mul]; field_simp) hy
  have hprod : ∏ i ∈ s, y i ^ (1 / (s.card : ℝ)) = (∏ i ∈ s, y i) ^ (1 / (s.card : ℝ)) :=
    (prod_rpow' s y hy _).symm
  rw [hprod] at this
  have hsum : ∑ i ∈ s, 1 / (s.card : ℝ) * y i = (∑ i ∈ s, y i) / s.card := by
    rw [← Finset.mul_sum]; ring
  rw [hsum] at this
  have h0 : 0 ≤ ∏ i ∈ s, y i := Finset.prod_nonneg hy
  calc ∏ i ∈ s, y i = ((∏ i ∈ s, y i) ^ (1 / (s.card : ℝ))) ^ s.card := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul h0]; field_simp; simp
    _ ≤ _ := pow_le_pow_left₀ (by positivity) this _

/-- Section 3, (R7)/(R6): `Nm ≤ ‖·‖^n`. If `N = ∏_σ |σ s|`, `n` factors, and `(1/n) ∑ |σ s|² = ‖s‖²`, then
`N² ≤ (‖s‖²)^n`, so `N ≤ ‖s‖^n`. -/
theorem norm_le_pow {ι : Type*} (s : Finset ι) (a : ι → ℝ) (nrm : ℝ) (hn : nrm ^ 2 = (∑ i ∈ s, a i ^ 2) / s.card)
    (hnrm : 0 ≤ nrm) : ∏ i ∈ s, |a i| ≤ nrm ^ s.card := by
  have h := prod_le_mean_pow s (fun i => a i ^ 2) (fun i _ => sq_nonneg _)
  rw [← hn] at h
  have hl : (∏ i ∈ s, |a i|) ^ 2 = ∏ i ∈ s, a i ^ 2 := by
    rw [← Finset.prod_pow]; simp [sq_abs]
  have h2 : (∏ i ∈ s, |a i|) ^ 2 ≤ (nrm ^ s.card) ^ 2 := by
    rw [hl, ← pow_mul, mul_comm, pow_mul]; exact h
  exact le_of_sq_le_sq h2 (by positivity) |>.trans_eq rfl

/-- Section 7 (ii): from `Nm ≤ x^n`, `x ≤ ν √q`, `ν ≤ 1`: `Nm ≤ q^{n/2}` and `ν Nm^{1/n} ≤ ν √q`. -/
theorem thm10c_norm_chain (n : ℕ) (hn : 0 < n) (N x ν q : ℝ) (hN : 0 ≤ N) (hx : 0 ≤ x) (hν : 0 ≤ ν) (hν1 : ν ≤ 1)
    (hq : 0 ≤ q) (hNx : N ≤ x ^ n) (hxq : x ≤ ν * Real.sqrt q) :
    N ≤ Real.sqrt q ^ n ∧ ν * N ^ (1 / (n:ℝ)) ≤ ν * Real.sqrt q := by
  have hs : 0 ≤ Real.sqrt q := Real.sqrt_nonneg _
  have hxs : x ≤ Real.sqrt q := hxq.trans (by nlinarith)
  have h1 : N ≤ Real.sqrt q ^ n := hNx.trans (pow_le_pow_left₀ hx hxs n)
  refine ⟨h1, mul_le_mul_of_nonneg_left ?_ hν⟩
  calc N ^ (1 / (n:ℝ)) ≤ (x ^ n) ^ (1 / (n:ℝ)) := Real.rpow_le_rpow hN hNx (by positivity)
    _ = x := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hx]; field_simp; simp
    _ ≤ Real.sqrt q := hxs

/-- Step 6: a nonzero difference `z` of two solutions in the list has `nd(Rz) ≤ 2ν ϱ ≤ 2ϱ < γ0 ϱ`
when `γ0 > 2`, `ν ≤ 1`. -/
theorem step6_arith (γ0 ρ ν nz : ℝ) (hρ : 0 < ρ) (hν : ν ≤ 1) (hν0 : 0 ≤ ν) (hγ : 2 < γ0)
    (hnz : nz ≤ ν * (2 * ρ)) : nz < γ0 * ρ := by nlinarith

end U12XT10
