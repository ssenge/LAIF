import LVUnique.Defs
import LVUnique.Port.ChiSquared
import LVUnique.Port.Tail
import LVUnique.Port.WishartSpectral

namespace LVUnique

open MeasureTheory ProbabilityTheory

theorem chi_square_tails (n : ℕ) (x : ℝ) (hn : 0 < n) (hx : 0 ≤ x) :
    (MeasureTheory.Measure.pi fun _ : Fin n => ProbabilityTheory.gaussianReal 0 1).real {g | (n : ℝ) + 2 * √(n * x) + 2 * x ≤ ∑ i, g i ^ 2} ≤ Real.exp (-x) ∧
    (MeasureTheory.Measure.pi fun _ : Fin n => ProbabilityTheory.gaussianReal 0 1).real {g | ∑ i, g i ^ 2 ≤ (n : ℝ) - 2 * √(n * x)} ≤ Real.exp (-x) := by
  exact Port.chiSquared_tails_of_cgf (X := fun g : Fin n → ℝ => ∑ i, g i ^ 2)
    (k := (n : ℝ)) (by positivity) hx (fun {_} ht => Port.sum_sq_gaussian_cgf n ht)

private theorem standardize_entry (S : ℕ) (hS : 0 < S) :
    MeasurePreserving (fun x : ℝ => √(S : ℝ) * x)
      (gaussianReal 0 (1 / (S : NNReal))) (gaussianReal 0 1) := by
  refine ⟨by fun_prop, ?_⟩
  rw [gaussianReal_map_const_mul, mul_zero]
  have hs : (S : NNReal) ≠ 0 := by positivity
  have hsq : (NNReal.mk ((√(S : ℝ)) ^ 2) (sq_nonneg _)) = S := by
    apply NNReal.eq
    simpa using Real.sq_sqrt (Nat.cast_nonneg (α := ℝ) S)
  rw [hsq, one_div, mul_inv_cancel₀ hs]

theorem norm_bound (n S : ℕ) (hS : 0 < S) (r : ℝ) (hr : 0 ≤ r) :
    (MeasureTheory.Measure.pi fun _ : Fin n => MeasureTheory.Measure.pi fun _ : Fin n => ProbabilityTheory.gaussianReal 0 (1 / (S : NNReal))).real
      {G | 2 * √((n : ℝ) / S) + r < ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (Matrix.of G)‖} ≤ Real.exp (-(S : ℝ) * r ^ 2 / 2) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have hz (G : Fin 0 → Fin 0 → ℝ) : Matrix.of G = (0 : Matrix (Fin 0) (Fin 0) ℝ) :=
      Subsingleton.elim _ _
    simp [hz, hr.not_gt, (Real.exp_pos _).le]
  letI : NeZero n := ⟨hn.ne'⟩
  let ν := gaussianReal 0 (1 / (S : NNReal))
  let γ := gaussianReal 0 1
  have hrow := measurePreserving_pi (fun _ : Fin n => ν) (fun _ : Fin n => γ)
    (f := fun _ x => √(S : ℝ) * x) (fun _ => standardize_entry S hS)
  have hmat := measurePreserving_pi (fun _ : Fin n => Measure.pi fun _ : Fin n => ν)
    (fun _ : Fin n => Measure.pi fun _ : Fin n => γ)
    (f := fun _ x j => √(S : ℝ) * x j) (fun _ => hrow)
  have htail := gaussianMatrix_opNorm_tail hmat (t := √(S : ℝ) * r) (by positivity)
  rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg S), ← neg_mul] at htail
  refine le_trans (measureReal_mono ?_) htail
  intro G hG
  change 2 * √((n : ℝ) / S) + r < ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (Matrix.of G)‖ at hG
  change 2 * √(n : ℝ) + √(S : ℝ) * r <
    ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (√(S : ℝ) • Matrix.of G)‖
  have hs : 0 < √(S : ℝ) := by positivity
  rw [map_smul, norm_smul, Real.norm_eq_abs, abs_of_pos hs]
  have heq : 2 * √(n : ℝ) + √(S : ℝ) * r =
      √(S : ℝ) * (2 * √((n : ℝ) / S) + r) := by
    rw [Real.sqrt_div (Nat.cast_nonneg n)]
    field_simp
    <;> ring
  rw [heq]
  exact mul_lt_mul_of_pos_left hG hs

theorem chi_square_tails_nonvacuous : ∃ (n : ℕ) (x : ℝ), 0 < n ∧ 0 ≤ x :=
  ⟨1, 1, zero_lt_one, zero_le_one⟩

theorem norm_bound_nonvacuous : ∃ (n S : ℕ) (r : ℝ), 0 < n ∧ 0 < S ∧ 0 ≤ r :=
  ⟨1, 1, 1, zero_lt_one, zero_lt_one, zero_le_one⟩

end LVUnique
