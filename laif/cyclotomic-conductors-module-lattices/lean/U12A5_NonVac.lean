import Mathlib
import U12A5_Main

/-!
# Non-vacuity of the bound on the probability of a small minimum

A numeric instance at conductor `31` with `d = m = 1`, `ω = 1`, `η = 1` and a prime `q` near
`4 * 10^7`, two failing cases, and a structural instance of the argument hypotheses.
-/

open CycA U12A1 U12L13 NumberField RingOfIntegers Ideal MeasureTheory

namespace U12A5

section Numeric

instance cyc31 : IsCyclotomicExtension {31} ℚ (CyclotomicField 31 ℚ) :=
  CyclotomicField.instIsCyclotomicExtensionSingletonNatSetOfCharZero 31 ℚ

instance : Fact (Nat.Prime 31) := ⟨by norm_num⟩

/-- A prime near `4 * 10^7`. -/
def q0 : ℕ := 40000003

theorem q0_prime : Nat.Prime q0 := by unfold q0; norm_num

theorem totient_31 : Nat.totient 31 = 30 := by
  rw [Nat.totient_prime (by norm_num)]

lemma log30_lt : Real.log 30 < 3.47 := by
  have h1 : Real.log 30 ≤ Real.log 32 := Real.log_le_log (by norm_num) (by norm_num)
  have h2 : Real.log 32 = 5 * Real.log 2 := by
    rw [show (32 : ℝ) = 2 ^ 5 by norm_num, Real.log_pow]; norm_num
  have := Real.log_two_lt_d9
  linarith

/-- `hlarge` holds at conductor `31`, `d = m = 1`, `ω = 1`, `q = 40000003`. -/
theorem hlarge_numeric :
    ((q0 : ℝ) / 1) ^ (((1 : ℕ) : ℝ) * ((1 : ℕ) : ℝ) / ((2 : ℕ) : ℝ)) ≥
      thetaQ 31 (CyclotomicField 31 ℚ) q0 *
        (10 * (Real.log ((Nat.totient 31 : ℕ) : ℝ) + 2)) ^ 2 := by
  have hθ := thetaQ_le_two 31 (CyclotomicField 31 ℚ) q0 q0_prime
  have htot : ((Nat.totient 31 : ℕ) : ℝ) = 30 := by rw [totient_31]; norm_num
  rw [htot]
  have hl := log30_lt
  have hl0 : 0 ≤ Real.log 30 := Real.log_nonneg (by norm_num)
  have ht : (10 * (Real.log 30 + 2)) ^ 2 ≤ 3000 := by nlinarith
  have hθ0 : 0 ≤ thetaQ 31 (CyclotomicField 31 ℚ) q0 := by
    unfold thetaQ; positivity
  have hq : (6000 : ℝ) ≤ (q0 : ℝ) ^ (((1 : ℕ) : ℝ) * ((1 : ℕ) : ℝ) / ((2 : ℕ) : ℝ)) := by
    have : (((1 : ℕ) : ℝ) * ((1 : ℕ) : ℝ) / ((2 : ℕ) : ℝ)) = 1 / 2 := by norm_num
    rw [this, ← Real.sqrt_eq_rpow]
    apply Real.le_sqrt_of_sq_le
    unfold q0; norm_num
  rw [div_one]
  calc thetaQ 31 (CyclotomicField 31 ℚ) q0 * (10 * (Real.log 30 + 2)) ^ 2 ≤ 2 * 3000 := by
        gcongr
    _ ≤ 6000 := by norm_num
    _ ≤ _ := hq

lemma exp30 : (2 : ℝ) ^ 30 ≤ Real.exp 30 := by
  have h : (2 : ℝ) ≤ Real.exp 1 := by
    have := Real.add_one_le_exp (1 : ℝ); linarith
  calc (2 : ℝ) ^ 30 ≤ (Real.exp 1) ^ 30 := pow_le_pow_left₀ (by norm_num) h 30
    _ = Real.exp 30 := by rw [← Real.exp_nat_mul]; norm_num

lemma log_2q0_lt : Real.log (2 * q0) < 20 := by
  rw [Real.log_lt_iff_lt_exp (by unfold q0; positivity)]
  have h : (2.7 : ℝ) ≤ Real.exp 1 := by
    have := Real.exp_one_gt_d9; linarith
  calc (2 * (q0 : ℝ)) < 2.7 ^ 20 := by unfold q0; norm_num
    _ ≤ (Real.exp 1) ^ 20 := pow_le_pow_left₀ (by norm_num) h 20
    _ = Real.exp 20 := by rw [← Real.exp_nat_mul]; norm_num

/-- No prime of `q0` divides `lcm 2 31`, so `w = 0`. -/
theorem w_numeric : ((q0.primeFactors).filter (· ∣ Nat.lcm 2 31)).card = 0 := by
  rw [Nat.Prime.primeFactors q0_prime]
  have : ¬ q0 ∣ Nat.lcm 2 31 := by
    intro h
    have := Nat.le_of_dvd (by norm_num [Nat.lcm]) h
    unfold q0 at this; norm_num [Nat.lcm] at this
  simp [this]

/-- The bound at the numeric instance is below `1`, hence not vacuous. -/
theorem bound_numeric_lt_one (S : ℝ) (hS0 : 0 ≤ S)
    (hS : S ≤ 3 * Real.exp (2 * (((q0.primeFactors).filter (· ∣ Nat.lcm 2 31)).card : ℕ)) *
      Real.log (2 * q0)) :
    (3 / 2 : ℝ) ^ 2 * (2 * S + 1) * Real.exp (-1 * ((Nat.totient 31 : ℕ) : ℝ)) < 1 := by
  rw [w_numeric] at hS
  simp only [Nat.cast_zero, mul_zero, Real.exp_zero, mul_one] at hS
  have hl := log_2q0_lt
  have htot : ((Nat.totient 31 : ℕ) : ℝ) = 30 := by rw [totient_31]; norm_num
  rw [htot]
  have he := exp30
  have hpos : 0 < Real.exp 30 := Real.exp_pos _
  have : Real.exp (-1 * 30) = (Real.exp 30)⁻¹ := by rw [← Real.exp_neg]; norm_num
  rw [this, ← div_eq_mul_inv, div_lt_one hpos]
  have h2 : (2 : ℝ) ^ 30 = 1073741824 := by norm_num
  nlinarith

/-- Failing case: for `q = 2` the condition `hlarge` fails at conductor `31`, `d = m = 1`, `ω = 1`. -/
theorem hlarge_fails :
    ¬ (((2 : ℕ) : ℝ) / 1) ^ (((1 : ℕ) : ℝ) * ((1 : ℕ) : ℝ) / ((2 : ℕ) : ℝ)) ≥
      thetaQ 31 (CyclotomicField 31 ℚ) 2 *
        (10 * (Real.log ((Nat.totient 31 : ℕ) : ℝ) + 2)) ^ 2 := by
  intro h
  have hI := qI_ne_bot (CyclotomicField 31 ℚ) (q := 2) (by norm_num)
  have hcard : 1 ≤ (divs (qI (CyclotomicField 31 ℚ) 2)).card :=
    Finset.card_pos.2 ⟨⊤, (mem_divs_iff hI).2 (by simp)⟩
  have hθ : 1 ≤ thetaQ 31 (CyclotomicField 31 ℚ) 2 := by
    unfold thetaQ
    exact Real.one_le_rpow (by exact_mod_cast hcard) (by positivity)
  have htot : ((Nat.totient 31 : ℕ) : ℝ) = 30 := by rw [totient_31]; norm_num
  rw [htot] at h
  have hl0 : 0 ≤ Real.log 30 := Real.log_nonneg (by norm_num)
  have ht : 400 ≤ (10 * (Real.log 30 + 2)) ^ 2 := by nlinarith
  have hs : (((2 : ℕ) : ℝ) / 1) ^ (((1 : ℕ) : ℝ) * ((1 : ℕ) : ℝ) / ((2 : ℕ) : ℝ)) ≤ 2 := by
    have : (((1 : ℕ) : ℝ) * ((1 : ℕ) : ℝ) / ((2 : ℕ) : ℝ)) = 1 / 2 := by norm_num
    rw [this, ← Real.sqrt_eq_rpow]
    simp only [Nat.cast_ofNat, div_one]
    refine Real.sqrt_le_iff.2 ⟨by norm_num, by norm_num⟩
  nlinarith

/-- Failing case: for `n = 2`, `η = 1` the ring-transfer bound is at least `1`, so the theorem
carries no information there. -/
theorem bound_ge_one_n2 (S : ℝ) (hS : 0 ≤ S) :
    1 ≤ (3 / 2 : ℝ) ^ 2 * (2 * S + 1) * Real.exp (-(1 : ℝ) / 5 * ((2 : ℕ) : ℝ)) := by
  have h : (0.6 : ℝ) ≤ Real.exp (-(1 : ℝ) / 5 * ((2 : ℕ) : ℝ)) := by
    have := Real.add_one_le_exp (-(1 : ℝ) / 5 * ((2 : ℕ) : ℝ))
    norm_num at this ⊢; linarith
  nlinarith

end Numeric

section Structural

open U12L13 in
/-- The lattice `ℤ` with the form `(x, y) ↦ x y`. -/
abbrev ZL : EucLat where
  Λ := ℤ
  B := LinearMap.mk₂ ℤ (fun x y : ℤ => ((x * y : ℤ) : ℚ))
    (fun x1 x2 y => by push_cast; ring) (fun c x y => by simp only [smul_eq_mul, zsmul_eq_mul]; push_cast; ring)
    (fun x y1 y2 => by push_cast; ring) (fun c x y => by simp only [smul_eq_mul, zsmul_eq_mul]; push_cast; ring)
  symm := fun x y => by simp [mul_comm]
  pos := fun x hx => by
    have : 0 < x * x := mul_self_pos.2 hx
    show (0 : ℚ) < ((x * x : ℤ) : ℚ)
    exact_mod_cast this

lemma ZL_B (x y : ℤ) : ZL.B x y = ((x * y : ℤ) : ℚ) := rfl

lemma one_le_detSq_of_int (L : EucLat) (hint : ∀ x y : L.Λ, ∃ z : ℤ, L.B x y = z)
    (W : Submodule ℤ L.Λ) : 1 ≤ detSq L W := by
  classical
  choose z hz using hint
  let b := Module.finBasis ℤ W
  let M : Matrix (Fin (Module.finrank ℤ W)) (Fin (Module.finrank ℤ W)) ℤ :=
    Matrix.of fun i j => z (b i : L.Λ) (b j : L.Λ)
  have hM : (Matrix.of fun i j => ((L.B (b i : L.Λ) (b j : L.Λ) : ℚ) : ℝ)) =
      (Int.castRingHom ℝ).mapMatrix M := by
    ext i j; simp [M, hz]
  have hpos := detSq_pos L W
  unfold detSq at hpos ⊢
  change 0 < |(Matrix.of fun i j => ((L.B (b i : L.Λ) (b j : L.Λ) : ℚ) : ℝ)).det| at hpos
  change 1 ≤ |(Matrix.of fun i j => ((L.B (b i : L.Λ) (b j : L.Λ) : ℚ) : ℝ)).det|
  rw [hM, ← RingHom.map_det] at hpos ⊢
  have hne : M.det ≠ 0 := by
    intro h; simp [h] at hpos
  have := Int.one_le_abs hne
  simpa using (by exact_mod_cast this : (1 : ℝ) ≤ |(M.det : ℝ)|)

lemma one_le_ndmin_of_int (L : EucLat) (hint : ∀ x y : L.Λ, ∃ z : ℤ, L.B x y = z)
    (hnt : (⊤ : Submodule ℤ L.Λ) ≠ ⊥) : 1 ≤ ndmin L := by
  have : Nonempty {W : Submodule ℤ L.Λ // W ≠ ⊥} := ⟨⟨⊤, hnt⟩⟩
  refine le_ciInf fun W => ?_
  unfold nd
  exact Real.one_le_rpow (one_le_detSq_of_int L hint W.1) (by positivity)

lemma detSq_ZL : detSq ZL ⊤ = 1 := by
  let b : Module.Basis Unit ℤ ZL.Λ := Module.Basis.singleton Unit ℤ
  let bTop : Module.Basis Unit ℤ (⊤ : Submodule ℤ ZL.Λ) := b.map Submodule.topEquiv.symm
  rw [detSq_eq ZL ⊤ bTop]
  have : (Matrix.of fun i j : Unit => ((ZL.B (bTop i) (bTop j) : ℚ) : ℝ)) = 1 := by
    ext i j
    simp [bTop, b, ZL_B, Module.Basis.map_apply, Module.Basis.singleton_apply]
  rw [this]; simp

lemma rkL_ZL : rkL ZL ⊤ = 1 := by
  rw [rkL_top]; exact Module.finrank_self ℤ

lemma nd_ZL : nd ZL ⊤ = 1 := by
  unfold nd; rw [detSq_ZL]; simp

lemma ZL_int : ∀ x y : ZL.Λ, ∃ z : ℤ, ZL.B x y = z := fun x y => ⟨(x : ℤ) * (y : ℤ), rfl⟩

lemma ZL_top_ne : (⊤ : Submodule ℤ ZL.Λ) ≠ ⊥ := by
  intro h
  have : ((1 : ℤ) : ZL.Λ) ∈ (⊤ : Submodule ℤ ZL.Λ) := Submodule.mem_top
  rw [h] at this
  simp at this

lemma ndmin_ZL : ndmin ZL = 1 := by
  refine le_antisymm ?_ (one_le_ndmin_of_int ZL ZL_int ZL_top_ne)
  rw [← nd_ZL]
  exact ndmin_le_nd ZL ⊤ ZL_top_ne

lemma dual_ZL_int : ∀ f g : (dualLat ZL).Λ, ∃ z : ℤ, (dualLat ZL).B f g = z := by
  intro f g
  let b' : Module.Basis Unit ℤ ZL.Λ := Module.Basis.singleton Unit ℤ
  rw [dualLat_B_eq ZL b' f g]
  have hg : gramMat ZL b' = 1 := by
    ext i j
    simp [gramMat, b', Module.Basis.singleton_apply]
  rw [hg]
  let f2 : Module.Dual ℤ ℤ := f
  let g2 : Module.Dual ℤ ℤ := g
  refine ⟨(f2 (1 : ℤ) : ℤ) * (g2 (1 : ℤ) : ℤ), ?_⟩
  rw [inv_one, Matrix.one_mulVec]
  simp only [dotProduct, Finset.univ_unique, Finset.sum_singleton, b', Module.Basis.singleton_apply]
  push_cast
  rfl

lemma dual_ZL_top_ne : (⊤ : Submodule ℤ (dualLat ZL).Λ) ≠ ⊥ := by
  intro h
  let f1 : (dualLat ZL).Λ := (LinearMap.id : ℤ →ₗ[ℤ] ℤ)
  have hid : f1 ∈ (⊤ : Submodule ℤ (dualLat ZL).Λ) := Submodule.mem_top
  rw [h, Submodule.mem_bot] at hid
  have := LinearMap.congr_fun hid (1 : ℤ)
  exact one_ne_zero (this.trans rfl)

lemma nd_dual_ZL : nd (dualLat ZL) ⊤ = 1 := by rw [nd_dualLat, nd_ZL]; simp

lemma ndmin_dual_ZL : ndmin (dualLat ZL) = 1 := by
  refine le_antisymm ?_ (one_le_ndmin_of_int _ dual_ZL_int dual_ZL_top_ne)
  rw [← nd_dual_ZL]
  exact ndmin_le_nd _ ⊤ dual_ZL_top_ne

lemma one_le_rho_ZL (s : ℝ) : 1 ≤ rho ZL s ⊤ := by
  unfold rho
  have h0 : (⟨(0 : ZL.Λ), Set.mem_univ _⟩ : (⊤ : Set ZL.Λ)) = ⟨0, trivial⟩ := rfl
  refine le_trans ?_ (ENNReal.le_tsum (⟨(0 : ZL.Λ), Set.mem_univ _⟩ : (⊤ : Set ZL.Λ)))
  simp [ZL_B]

section Instance

abbrev K2 : Type := CyclotomicField 2 ℚ

lemma divs_one : divs (qI K2 1) = {⊤} := by
  have hI := qI_ne_bot K2 (q := 1) one_ne_zero
  have hq : qI K2 1 = ⊤ := by simp [qI]
  ext a
  rw [mem_divs_iff hI, hq, Finset.mem_singleton, Ideal.dvd_iff_le, top_le_iff]

/-- Structural instance: the ideal facts hold for the rank-one lattice `ℤ`, `q = 1`, `n = 1`. -/
theorem structural_ideal : IdealFacts K2 1 1 (fun _ => ZL) 1 := by
  intro a ha
  rw [divs_one, Finset.mem_singleton] at ha
  subst ha
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · refine nd_ZL.trans ?_; simp [Nm]
  · rw [ndmin_ZL, nd_ZL]
  · rw [nd_dual_ZL, nd_ZL]; simp
  · rw [ndmin_dual_ZL, nd_dual_ZL]
  · exact rkL_ZL

/-- Structural instance: the lattice facts for the constant family `ℤ` over a point. -/
theorem structural_lat : LatFacts 1 (fun _ : Unit => ZL) 1 := by
  refine ⟨fun _ => nd_ZL, fun _ => by rw [ndmin_ZL]; norm_num, fun _ => ?_⟩
  have e1 : nd ZL ⊤ = 1 := nd_ZL
  have e2 : ndmin ZL = 1 := ndmin_ZL
  show ENNReal.ofReal ((nd ZL ⊤ / ndmin ZL) ^ 1) ≤ rho ZL (nd ZL ⊤) ⊤
  rw [e1, e2]
  simpa using one_le_rho_ZL 1

/-- Structural instance: the expectation facts for `ω = 1`, `d = m = 1`, `q = 1`. -/
theorem structural_expect :
    ExpectFacts (Measure.dirac ()) K2 1 1 1 1 (fun _ => ZL) (fun _ : Unit => ZL)
      (fun a => ENNReal.ofReal ((Nm a / (1 : ℝ) ^ 1) ^ 1)) 1 1 := by
  refine ⟨(measurable_of_countable _).aemeasurable, ?_, fun _ _ => by simp⟩
  rw [lintegral_dirac, divs_one, Finset.sum_singleton]
  have h := one_le_rho_ZL 1
  have hw : ENNReal.ofReal ((Nm (⊤ : Ideal (𝓞 K2)) / (1 : ℝ) ^ 1) ^ 1) = 1 := by simp [Nm]
  show rho ZL 1 ⊤ ≤ ENNReal.ofReal ((Nm (⊤ : Ideal (𝓞 K2)) / (1 : ℝ) ^ 1) ^ 1) *
    rho ZL (1 / 1) ⊤ ^ 1 * rho ZL 1 ⊤ ^ 1
  rw [hw, one_mul, div_one, pow_one]
  exact le_mul_of_one_le_right (by positivity) h

end Instance

end Structural

end U12A5
