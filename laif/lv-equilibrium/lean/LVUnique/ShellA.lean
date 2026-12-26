import LVUnique.CondDetA

/-!
# Gaussian integrals over a thin shell of the positive orthant

The shell consists of the positive vectors whose length is `√S / K` up to a factor `exp (-1 / S)`. The integral of a shifted Gaussian
density over the shell is bounded by the `k`-th power of a tilted one-dimensional integral, and, near the directions almost orthogonal
to a vector `b`, by a much smaller quantity.
-/

namespace LVUnique

open Matrix MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal
open Cslib.Probability (gaussProd gaussProd_eq gaussProd_nonneg)
open private Phi_deriv Phi_pos Phi_mono from LVUnique.Exponent

noncomputable section

/-- The positive vectors with length between `exp (-1 / S) √S / K` and `√S / K`. -/
def shell (K : ℝ) (S k : ℕ) : Set (Fin k → ℝ) :=
  {y | (∀ i, 0 < y i) ∧ Real.exp (-(1 / S)) * (√S / K) ≤ √(y ⬝ᵥ y) ∧ √(y ⬝ᵥ y) ≤ √S / K}

/-- The density at `y` of independent Gaussians with mean `u` and variance `1`. -/
def shellDens {k : ℕ} (u : ℝ) (y : Fin k → ℝ) : ℝ≥0∞ := ENNReal.ofReal (gaussProd (fun _ => u) 1 y)

namespace CondProof

variable {k S : ℕ} {K u θ : ℝ}

lemma shell_meas : MeasurableSet (shell K S k) := by
  have hm : Measurable fun y : Fin k → ℝ => √(y ⬝ᵥ y) := (SplitProof.meas_dot measurable_id measurable_id).sqrt
  exact MomentProof.pos_meas.inter ((measurableSet_le measurable_const hm).inter (measurableSet_le hm measurable_const))

lemma cosim_meas (b : Fin k → ℝ) : Measurable fun y : Fin k → ℝ => cosim y b :=
  (SplitProof.meas_dot measurable_id measurable_const).div
    ((SplitProof.meas_dot measurable_id measurable_id).sqrt.mul_const _)

/-- The integrand of `L`. -/
def tiltFun (θ u t : ℝ) : ℝ := (√(2 * Real.pi))⁻¹ * Real.exp (-(t - u) ^ 2 / 2) * Real.exp (θ * t ^ 2)

lemma tiltFun_nonneg (θ u t : ℝ) : 0 ≤ tiltFun θ u t := by
  unfold tiltFun
  positivity

lemma tiltFun_meas (θ u : ℝ) : Measurable (tiltFun θ u) := by
  unfold tiltFun
  fun_prop

lemma L_pos (hθ : θ < 1 / 2) (u : ℝ) : 0 < L θ u := by
  rw [L_closed hθ]
  have : 0 < √(1 - 2 * θ) := Real.sqrt_pos.mpr (by linarith)
  exact mul_pos (mul_pos (inv_pos.mpr this) (Real.exp_pos _)) (Phi_pos _)

lemma tiltFun_int (hθ : θ < 1 / 2) (u : ℝ) : IntegrableOn (tiltFun θ u) (Ioi 0) := by
  by_contra h
  exact (L_pos hθ u).ne' (integral_undef h)

lemma gaussProd_one (u : ℝ) (y : Fin k → ℝ) :
    gaussProd (fun _ => u) 1 y = ∏ i, (√(2 * Real.pi))⁻¹ * Real.exp (-(y i - u) ^ 2 / 2) := by
  simp only [gaussProd, gaussianPDFReal, NNReal.coe_one, mul_one]

/-- A Gaussian integral over a part of the positive orthant is at most a product of one-dimensional integrals. -/
lemma orthant_bound {A : Set (Fin k → ℝ)} (hA : MeasurableSet A) {c : ℝ} (hc : 0 ≤ c) {h : ℝ → ℝ}
    (hh : ∀ t, 0 ≤ h t) (hm : Measurable h) (hi : IntegrableOn h (Ioi 0))
    (hle : ∀ y ∈ A, (∀ i, 0 < y i) ∧ gaussProd (fun _ => u) 1 y ≤ c * ∏ i, h (y i)) :
    ∫⁻ y in A, shellDens u y ≤ ENNReal.ofReal (c * (∫ t in Ioi 0, h t) ^ k) := by
  let g : ℝ → ℝ≥0∞ := (Ioi 0).indicator fun t => ENNReal.ofReal (h t)
  have hg : Measurable g := hm.ennreal_ofReal.indicator measurableSet_Ioi
  have hgi : ∫⁻ t, g t = ENNReal.ofReal (∫ t in Ioi 0, h t) := by
    rw [lintegral_indicator measurableSet_Ioi, ofReal_integral_eq_lintegral_ofReal hi (Filter.Eventually.of_forall hh)]
  have hgm : Measurable fun y : Fin k → ℝ => ∏ i, g (y i) :=
    Finset.measurable_fun_prod _ fun i _ => hg.comp (measurable_pi_apply i)
  calc
    _ ≤ ∫⁻ y in A, ENNReal.ofReal c * ∏ i, g (y i) := by
      refine setLIntegral_mono' hA fun y hy => ?_
      obtain ⟨hp, hq⟩ := hle y hy
      have he : ∏ i, g (y i) = ENNReal.ofReal (∏ i, h (y i)) := by
        rw [ENNReal.ofReal_prod_of_nonneg fun i _ => hh _]
        exact Finset.prod_congr rfl fun i _ => indicator_of_mem (mem_Ioi.mpr (hp i)) _
      rw [he, ← ENNReal.ofReal_mul hc]
      exact ENNReal.ofReal_le_ofReal hq
    _ ≤ ∫⁻ y : Fin k → ℝ, ENNReal.ofReal c * ∏ i, g (y i) := setLIntegral_le_lintegral _ _
    _ = _ := by
      rw [lintegral_const_mul _ hgm, volume_pi, lintegral_fintype_prod_eq_prod fun _ => hg]
      simp only [hgi, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      rw [← ENNReal.ofReal_pow (integral_nonneg hh), ← ENNReal.ofReal_mul hc]

lemma sqrt_dot_sq (y : Fin k → ℝ) : √(y ⬝ᵥ y) ^ 2 = y ⬝ᵥ y :=
  Real.sq_sqrt (Finset.sum_nonneg fun i _ => mul_self_nonneg (y i))

lemma dot_le_shell (hK : 0 < K) {y : Fin k → ℝ} (hy : y ∈ shell K S k) : y ⬝ᵥ y ≤ S / K ^ 2 := by
  have h := pow_le_pow_left₀ (Real.sqrt_nonneg _) hy.2.2 2
  rwa [sqrt_dot_sq, div_pow, Real.sq_sqrt (Nat.cast_nonneg S)] at h

lemma shell_le_dot (hS : 0 < S) (hK : 0 < K) {y : Fin k → ℝ} (hy : y ∈ shell K S k) :
    S / K ^ 2 - 2 / K ^ 2 ≤ y ⬝ᵥ y := by
  have hs : (0 : ℝ) < S := by exact_mod_cast hS
  have h := pow_le_pow_left₀ (by positivity) hy.2.1 2
  rw [sqrt_dot_sq, mul_pow, div_pow, Real.sq_sqrt hs.le, ← Real.exp_nat_mul] at h
  have h1 := mul_le_mul_of_nonneg_right (Real.one_sub_le_exp_neg (2 / (S : ℝ))) (by positivity : 0 ≤ S / K ^ 2)
  have e : ((2 : ℕ) : ℝ) * -(1 / S) = -(2 / S) := by push_cast; ring
  have e2 : (1 - 2 / (S : ℝ)) * (S / K ^ 2) = S / K ^ 2 - 2 / K ^ 2 := by field_simp
  rw [e] at h
  rw [e2] at h1
  exact h1.trans h

end CondProof

open CondProof

/-- The Gaussian integral over the shell, bounded by a tilt with the square of the length. -/
theorem shell_tilt {k S : ℕ} (hS : 0 < S) {K : ℝ} (hK : 0 < K) {θ : ℝ} (hθ : θ < 1 / 2) (u : ℝ) :
    ∫⁻ y in shell K S k, shellDens u y ≤
      ENNReal.ofReal (Real.exp (1 / K ^ 2) * Real.exp (-(θ * S / K ^ 2)) * L θ u ^ k) := by
  refine orthant_bound (h := tiltFun θ u) shell_meas (by positivity) (tiltFun_nonneg θ u) (tiltFun_meas θ u)
    (tiltFun_int hθ u) fun y hy => ⟨hy.1, ?_⟩
  have h1 := dot_le_shell hK hy
  have h2 := shell_le_dot hS hK hy
  have h3 : 0 ≤ 1 / K ^ 2 - θ * S / K ^ 2 + θ * (y ⬝ᵥ y) := by
    have e : 1 / K ^ 2 - θ * S / K ^ 2 + θ * (y ⬝ᵥ y) = 1 / K ^ 2 - θ * (S / K ^ 2 - y ⬝ᵥ y) := by ring
    rw [e]
    have hd : 0 ≤ S / K ^ 2 - y ⬝ᵥ y := sub_nonneg.mpr h1
    have h4 := mul_le_mul_of_nonneg_right hθ.le hd
    have h5 : S / K ^ 2 - y ⬝ᵥ y ≤ 2 * (1 / K ^ 2) := by
      rw [mul_one_div]
      linarith
    linarith
  have e : ∏ i, tiltFun θ u (y i) = gaussProd (fun _ => u) 1 y * Real.exp (θ * (y ⬝ᵥ y)) := by
    simp only [tiltFun, gaussProd_one, Finset.prod_mul_distrib, dotProduct, Finset.mul_sum, Real.exp_sum, sq]
  rw [e, mul_left_comm, ← Real.exp_add, ← Real.exp_add]
  refine le_mul_of_one_le_right (gaussProd_nonneg _ _ _) (Real.one_le_exp ?_)
  linarith

/-- The Gaussian integral over the part of the shell whose directions are almost orthogonal to `b`, for `b` close to the vector of
ones. -/
theorem shell_flat {k S : ℕ} {K : ℝ} (hK : 0 < K) {m0 u δ : ℝ} (hm0 : 0 ≤ m0) (hu : 0 ≤ u) (hδ : δ ≤ 1)
    {b : Fin k → ℝ} (hb : ∀ i, b i ∈ Icc 1 (1 + δ)) :
    ∫⁻ y in shell K S k ∩ {y | cosim y b < m0}, shellDens u y ≤
      ENNReal.ofReal (Real.exp (2 * u * m0 * (√S / K) * √k) * (Real.exp (-(k * u ^ 2 / 2)) * Phi u ^ k)) := by
  have hint : IntegrableOn (fun t => Real.exp (-(u ^ 2 / 2)) * tiltFun 0 0 t) (Ioi 0) :=
    (tiltFun_int (θ := 0) (by norm_num) 0).const_mul _
  refine (orthant_bound (u := u) (c := Real.exp (2 * u * m0 * (√S / K) * √k))
    (h := fun t => Real.exp (-(u ^ 2 / 2)) * tiltFun 0 0 t)
    (shell_meas.inter (measurableSet_lt (cosim_meas b) measurable_const)) (Real.exp_pos _).le
    (fun t => mul_nonneg (Real.exp_pos _).le (tiltFun_nonneg 0 0 t)) ((tiltFun_meas 0 0).const_mul _) hint
    fun y hy => ⟨hy.1.1, ?_⟩).trans (ENNReal.ofReal_le_ofReal ?_)
  · obtain ⟨⟨hp, -, hr⟩, hc⟩ := hy
    have hc : cosim y b < m0 := hc
    have hbb : √(b ⬝ᵥ b) ≤ 2 * √k := by
      refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
      rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg k)]
      calc b ⬝ᵥ b ≤ ∑ _i : Fin k, (4 : ℝ) := Finset.sum_le_sum fun i _ => by
            have h1 := (hb i).1
            have h2 : b i ≤ 2 := (hb i).2.trans (by linarith)
            nlinarith
        _ = 2 ^ 2 * (k : ℝ) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
            ring
    have hsum : ∑ i, y i ≤ 2 * m0 * (√S / K) * √k := by
      have h1 : ∑ i, y i ≤ y ⬝ᵥ b := Finset.sum_le_sum fun i _ => le_mul_of_one_le_right (hp i).le (hb i).1
      have h2 : y ⬝ᵥ b ≤ m0 * (√(y ⬝ᵥ y) * √(b ⬝ᵥ b)) := by
        rcases (mul_nonneg (Real.sqrt_nonneg (y ⬝ᵥ y)) (Real.sqrt_nonneg (b ⬝ᵥ b))).eq_or_lt with h0 | h0
        · have hsq : (y ⬝ᵥ b) ^ 2 ≤ (y ⬝ᵥ y) * (b ⬝ᵥ b) := by
            simpa only [dotProduct, sq] using Finset.sum_mul_sq_le_sq_mul_sq Finset.univ y b
          have hz : (y ⬝ᵥ y) * (b ⬝ᵥ b) = 0 := by
            rw [← sqrt_dot_sq y, ← sqrt_dot_sq b, ← mul_pow, ← h0]
            ring
          rw [hz] at hsq
          have : y ⬝ᵥ b = 0 := pow_eq_zero_iff two_ne_zero |>.mp (le_antisymm hsq (sq_nonneg _))
          rw [this, ← h0, mul_zero]
        · exact ((div_lt_iff₀ h0).mp hc).le
      have h3 : √(y ⬝ᵥ y) * √(b ⬝ᵥ b) ≤ √S / K * (2 * √k) :=
        mul_le_mul hr hbb (Real.sqrt_nonneg _) (by positivity)
      calc _ ≤ m0 * (√S / K * (2 * √k)) := h1.trans (h2.trans (mul_le_mul_of_nonneg_left h3 hm0))
        _ = _ := by ring
    have e (t : ℝ) : (√(2 * Real.pi))⁻¹ * Real.exp (-(t - u) ^ 2 / 2) =
        Real.exp (u * t) * (Real.exp (-(u ^ 2 / 2)) * tiltFun 0 0 t) := by
      unfold tiltFun
      rw [show -(t - u) ^ 2 / 2 = u * t + (-(u ^ 2 / 2) + -(t - 0) ^ 2 / 2) by ring, Real.exp_add, Real.exp_add,
        zero_mul, Real.exp_zero]
      ring
    simp only [gaussProd_one, e]
    rw [Finset.prod_mul_distrib, ← Real.exp_sum, ← Finset.mul_sum]
    refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_)
      (Finset.prod_nonneg fun i _ => mul_nonneg (Real.exp_pos _).le (tiltFun_nonneg 0 0 _))
    calc _ ≤ u * (2 * m0 * (√S / K) * √k) := mul_le_mul_of_nonneg_left hsum hu
      _ = _ := by ring
  · refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
    have h0 : ∫ t in Ioi (0 : ℝ), tiltFun 0 0 t = Phi 0 := by
      change L 0 0 = _
      rw [L_closed (θ := 0) (by norm_num)]
      simp
    have hI : ∫ t in Ioi (0 : ℝ), Real.exp (-(u ^ 2 / 2)) * tiltFun 0 0 t = Real.exp (-(u ^ 2 / 2)) * Phi 0 := by
      rw [integral_const_mul, h0]
    change (∫ t in Ioi (0 : ℝ), Real.exp (-(u ^ 2 / 2)) * tiltFun 0 0 t) ^ k ≤ _
    rw [hI, mul_pow, ← Real.exp_nat_mul,
      show (k : ℝ) * -(u ^ 2 / 2) = -(k * u ^ 2 / 2) by ring]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Phi_pos 0).le (Phi_mono.monotone hu) k) (Real.exp_pos _).le

/-- The shell is not empty for a positive number of species. -/
theorem shell_nonempty {k S : ℕ} (hk : 0 < k) (hS : 0 < S) {K : ℝ} (hK : 0 < K) : (shell K S k).Nonempty := by
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have hR : 0 < √S / K := div_pos (Real.sqrt_pos.mpr (by exact_mod_cast hS)) hK
  have h : √((fun _ : Fin k => √S / K / √k) ⬝ᵥ fun _ => √S / K / √k) = √S / K := by
    have e : (k : ℝ) * (√S / K / √k * (√S / K / √k)) = √S / K * (√S / K) := by
      rw [div_mul_div_comm (√S / K), Real.mul_self_sqrt hk'.le]
      field_simp
    rw [dotProduct, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, e,
      Real.sqrt_mul_self hR.le]
  refine ⟨fun _ => √S / K / √k, fun _ => div_pos hR (Real.sqrt_pos.mpr hk'), ?_, h.le⟩
  rw [h]
  exact mul_le_of_le_one_left hR.le (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity)))

end

end LVUnique
