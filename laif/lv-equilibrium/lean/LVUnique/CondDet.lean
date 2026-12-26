import LVUnique.CondDetA
import LVUnique.DetFull
import LVUnique.DetMoment

/-!
# Bounds for the mean negative part of a shifted determinant

The second moment of the determinant bounds the mean of its negative part by an exponential in `S`. If the size is below the critical
one, the probability of a nonpositive determinant is exponentially small, and so is the mean of the negative part.
-/

namespace LVUnique

open Matrix MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal

noncomputable section

namespace CondProof

/-- The mean of the negative part is at most the square root of the second moment times the probability of a nonpositive value. -/
lemma neg_mean {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {f : Ω → ℝ} (hf : Measurable f)
    (hi : Integrable (fun ω => f ω ^ 2) μ) {A p : ℝ} (hA : 0 < A) (hp : 0 < p) (h1 : ∫ ω, f ω ^ 2 ∂μ ≤ A)
    (h2 : μ.real {ω | f ω ≤ 0} ≤ p) : ∫⁻ ω, ENNReal.ofReal (-f ω) ∂μ ≤ ENNReal.ofReal √(A * p) := by
  let t := √(A / p)
  have ht : 0 < t := Real.sqrt_pos.mpr (div_pos hA hp)
  have hA' : A = t ^ 2 * p := by
    rw [Real.sq_sqrt (div_pos hA hp).le]
    field_simp
  have hs : MeasurableSet {ω | f ω ≤ 0} := measurableSet_le hf measurable_const
  have hpt (ω : Ω) : ENNReal.ofReal (-f ω) ≤ ENNReal.ofReal (f ω ^ 2 / (2 * t)) +
      {ω | f ω ≤ 0}.indicator (fun _ => ENNReal.ofReal (t / 2)) ω := by
    by_cases h : f ω ≤ 0
    · rw [indicator_of_mem (show ω ∈ {ω | f ω ≤ 0} from h), ← ENNReal.ofReal_add (by positivity) (by positivity)]
      refine ENNReal.ofReal_le_ofReal ?_
      have e : f ω ^ 2 / (2 * t) + t / 2 + f ω = (f ω + t) ^ 2 / (2 * t) := by
        field_simp
        ring
      have : 0 ≤ (f ω + t) ^ 2 / (2 * t) := by positivity
      linarith
    · rw [ENNReal.ofReal_of_nonpos (by linarith)]
      exact zero_le
  have hr : √(A * p) = t * p := by
    rw [hA', show t ^ 2 * p * p = (t * p) ^ 2 by ring, Real.sqrt_sq (by positivity)]
  calc
    _ ≤ ∫⁻ ω, (ENNReal.ofReal (f ω ^ 2 / (2 * t)) + {ω | f ω ≤ 0}.indicator (fun _ => ENNReal.ofReal (t / 2)) ω) ∂μ :=
      lintegral_mono hpt
    _ = ENNReal.ofReal ((∫ ω, f ω ^ 2 ∂μ) / (2 * t)) + ENNReal.ofReal (t / 2) * μ {ω | f ω ≤ 0} := by
      rw [lintegral_add_left ((hf.pow_const 2).div_const _).ennreal_ofReal, lintegral_indicator_const hs,
        ← integral_div, ofReal_integral_eq_lintegral_ofReal (hi.div_const _)
          (Filter.Eventually.of_forall fun ω => by positivity)]
    _ ≤ ENNReal.ofReal (A / (2 * t)) + ENNReal.ofReal (t / 2) * ENNReal.ofReal p := by
      refine add_le_add (ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right h1 (by positivity)))
        (mul_le_mul' le_rfl ?_)
      rw [← ofReal_measureReal (measure_ne_top μ _)]
      exact ENNReal.ofReal_le_ofReal h2
    _ = _ := by
      rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity), hr]
      congr 1
      nth_rewrite 1 [hA']
      field_simp
      ring

variable {n S : ℕ} {K m p : ℝ}

/-- The mean negative part from the second moment and the probability of a nonpositive determinant. -/
lemma negDet_prob (hS : 0 < S) (hK : 0 < K) (hm0 : 0 ≤ m) (hm1 : m ≤ 1) (hp : 0 < p)
    (h : (DetProof.law (n + 1) S).real
      {Γ | (diagonal (Function.update (1 : Fin (n + 1) → ℝ) 0 m) - K • Matrix.of Γ).det ≤ 0} ≤ p) :
    negDet n S K m ≤
      ENNReal.ofReal √((n + 2) * Real.exp (2 * S * D K (K ^ 2 * ((n + 2 : ℝ) / S))) * p) := by
  have hc (i : Fin (n + 1)) : |Function.update (1 : Fin (n + 1) → ℝ) 0 m i| ≤ 1 := by
    by_cases hi : i = 0
    · simpa [hi, abs_le] using And.intro (by linarith : -1 ≤ m) hm1
    · simp [hi]
  have h2 := det_sq_bound (n := n + 1) hS hK _ hc
  have e : ((n + 1 : ℕ) : ℝ) + 1 = n + 2 := by push_cast; ring
  rw [e] at h2
  exact neg_mean (shifted_meas _ K) (det_sq_integrable K _) (by positivity) hp h2 h

end CondProof

open CondProof

/-- The mean of the negative part of the shifted determinant grows at most with the exponent `D`. -/
theorem negDet_le {n S : ℕ} (hS : 0 < S) {K m : ℝ} (hK : 0 < K) (hm0 : 0 ≤ m) (hm1 : m ≤ 1) :
    negDet n S K m ≤
      ENNReal.ofReal (√(n + 2) * Real.exp (S * D K (K ^ 2 * ((n + 2 : ℝ) / S)))) := by
  refine (negDet_prob hS hK hm0 hm1 one_pos measureReal_le_one).trans (ENNReal.ofReal_le_ofReal (le_of_eq ?_))
  rw [mul_one, Real.sqrt_mul (by positivity), mul_assoc, two_mul, Real.exp_add, Real.sqrt_mul_self (Real.exp_pos _).le]

/-- Below the critical size the mean of the negative part of the shifted determinant is exponentially small. -/
theorem negDet_small {K m0 τ : ℝ} (hK : 0 < K) (hK2 : K ≤ √2) (hm0 : 0 < m0) (hm01 : m0 ≤ 1) (hτ : 0 ≤ τ)
    (hτ1 : τ < 1) :
    ∃ C > 0, ∃ c > 0, ∀ n S : ℕ, 0 < S → n + 2 ≤ S → K ^ 2 * (n + 2) ≤ τ ^ 2 * S → ∀ m : ℝ, m0 ≤ m → m ≤ 1 →
      negDet n S K m ≤ ENNReal.ofReal (√(n + 2) * (C * Real.exp (-c * S))) := by
  obtain ⟨C, hC, c, hc, h⟩ := det_prob_full hm0 hm01 hτ hτ1
  refine ⟨√C, Real.sqrt_pos.mpr hC, c / 2, by positivity, fun n S hS hn hk m hm hm1 => ?_⟩
  have hS' : (0 : ℝ) < S := by exact_mod_cast hS
  have hD : D K (K ^ 2 * ((n + 2 : ℝ) / S)) = 0 := by
    refine if_neg (not_lt.mpr ?_)
    rw [← mul_div_assoc, div_le_one hS']
    exact hk.trans (mul_le_of_le_one_left hS'.le (pow_le_one₀ hτ hτ1.le))
  have hk' : K ^ 2 * ((n + 1 : ℕ) : ℝ) ≤ τ ^ 2 * S := by
    refine le_trans (mul_le_mul_of_nonneg_left ?_ (sq_nonneg K)) hk
    push_cast
    linarith
  have hp := h (n + 1) S hS (by omega) m K hm hm1 hK.le hK2 hk' 0
  refine (negDet_prob (p := C * Real.exp (-c * S)) hS hK (hm0.le.trans hm) hm1 (by positivity)
    ((measureReal_mono ?_ (measure_ne_top _ _)).trans hp)).trans (ENNReal.ofReal_le_ofReal (le_of_eq ?_))
  · intro Γ hΓ
    exact ⟨K, ⟨hK.le, le_rfl⟩, hΓ⟩
  · rw [hD, mul_zero, Real.exp_zero, mul_one, Real.sqrt_mul (by positivity), Real.sqrt_mul hC.le,
      show -c * (S : ℝ) = -(c / 2) * S + -(c / 2) * S by ring, Real.exp_add,
      Real.sqrt_mul_self (Real.exp_pos _).le]

/-- The hypotheses of `negDet_small` hold for `K = 1`, two species in a community of four, and `τ = 3 / 4`. -/
theorem negDet_small_nonvacuous : (0 : ℝ) < 1 ∧ (1 : ℝ) ≤ √2 ∧ (3 / 4 : ℝ) < 1 ∧ 0 + 2 ≤ 4 ∧
    (1 : ℝ) ^ 2 * ((0 : ℕ) + 2) ≤ (3 / 4) ^ 2 * (4 : ℕ) := by
  refine ⟨one_pos, Real.one_le_sqrt.mpr one_le_two, by norm_num, by norm_num, by norm_num⟩

end

end LVUnique
