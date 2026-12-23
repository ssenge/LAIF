import Mathlib

/-!
# Neurons that treat two nested patterns alike

A neuron with temperature `lam` and potential `x` fires with probability `Real.sigmoid (x / lam)`.
`W` and `W'` are the weights of two nested patterns at the neuron, and `c` is its bias minus the
weights of the other neurons that fired. If the index is good, both patterns give almost the same
firing probability. If it is bad, the pair hits one of few scales.
-/

namespace PatternClustering

open Real

/-- The logistic function has slope at most `1/4`. -/
theorem abs_sigmoid_sub_le (x y : ℝ) : |sigmoid y - sigmoid x| ≤ 1 / 4 * |y - x| := by
  have h := Convex.norm_image_sub_le_of_norm_deriv_le (𝕜 := ℝ) (f := sigmoid) (s := Set.univ)
    (C := 1 / 4) (x := x) (y := y) (fun z _ => differentiableAt_sigmoid) (fun z _ => by
      rw [deriv_sigmoid, norm_eq_abs, abs_le]
      constructor <;> nlinarith [sigmoid_pos z, sigmoid_lt_one z, sq_nonneg (sigmoid z - 1 / 2)])
    convex_univ (Set.mem_univ _) (Set.mem_univ _)
  simpa [norm_eq_abs] using h

theorem sigmoid_le_exp (x : ℝ) : sigmoid x ≤ exp x := by
  have h := sigmoid_mul_rexp_neg (-x)
  rw [neg_neg] at h
  rw [← h]
  exact mul_le_of_le_one_left (exp_pos _).le (sigmoid_le_one _)

/-- Two patterns with small weights: the firing probabilities differ by at most `θ / (4 lam)`. -/
theorem close_of_small {lam θ W W' : ℝ} (hlam : 0 < lam) (h0 : 0 ≤ W) (hW : W ≤ W')
    (hθ : W' ≤ θ) (c : ℝ) :
    |sigmoid ((W' - c) / lam) - sigmoid ((W - c) / lam)| ≤ θ / (4 * lam) := by
  refine (abs_sigmoid_sub_le _ _).trans ?_
  have e : (W' - c) / lam - (W - c) / lam = (W' - W) / lam := by ring
  rw [e, abs_of_nonneg (div_nonneg (by linarith) hlam.le)]
  have : (W' - W) / lam ≤ θ / lam := by gcongr; linarith
  calc 1 / 4 * ((W' - W) / lam) ≤ 1 / 4 * (θ / lam) := by gcongr
    _ = θ / (4 * lam) := by field_simp

/-- Both potentials are far from `0` on the same side: the probabilities differ by at most
`exp (-γ / lam)`. -/
theorem close_of_far {lam γ W W' c : ℝ} (hlam : 0 < lam) (hW : W ≤ W')
    (h : W' ≤ c - γ ∨ c + γ ≤ W) :
    |sigmoid ((W' - c) / lam) - sigmoid ((W - c) / lam)| ≤ exp (-γ / lam) := by
  have hm : sigmoid ((W - c) / lam) ≤ sigmoid ((W' - c) / lam) :=
    sigmoid_le (by gcongr)
  rw [abs_of_nonneg (by linarith)]
  rcases h with h | h
  · have h1 : sigmoid ((W' - c) / lam) ≤ exp (-γ / lam) :=
      (sigmoid_le_exp _).trans (exp_le_exp.2 (by gcongr; linarith))
    linarith [sigmoid_nonneg ((W - c) / lam)]
  · have h1 : sigmoid (-((W - c) / lam)) ≤ exp (-γ / lam) := by
      refine (sigmoid_le_exp _).trans (exp_le_exp.2 ?_)
      rw [← neg_div]
      gcongr
      linarith
    rw [sigmoid_neg] at h1
    linarith [sigmoid_le_one ((W' - c) / lam)]

/-- `i` is good for a neuron if the weights are small or far from all values `c` in `S`. -/
def Good (S : Set ℝ) (γ θ W W' : ℝ) : Prop :=
  W' ≤ θ ∨ ∀ c ∈ S, W' ≤ c - γ ∨ c + γ ≤ W

/-- With `γ = lam * log (1 / ε)` and `θ = 4 * lam * ε` a good index changes every firing
probability by at most `ε`. -/
theorem Good.close {S : Set ℝ} {lam ε W W' : ℝ} (hlam : 0 < lam) (hε : 0 < ε) (h0 : 0 ≤ W)
    (hW : W ≤ W') (h : Good S (lam * log (1 / ε)) (4 * lam * ε) W W') {c : ℝ} (hc : c ∈ S) :
    |sigmoid ((W' - c) / lam) - sigmoid ((W - c) / lam)| ≤ ε := by
  rcases h with h | h
  · refine (close_of_small hlam h0 hW h c).trans (le_of_eq ?_)
    field_simp
  · refine (close_of_far hlam hW (h c hc)).trans (le_of_eq ?_)
    have : -(lam * log (1 / ε)) / lam = log ε := by
      rw [one_div, log_inv]
      field_simp
    rw [this, exp_log hε]

/-- A bad index hits a scale between `θ` and `4 γ`, or the scale of a value `c + γ`. -/
theorem hits_of_not_good {S : Set ℝ} {γ θ W W' : ℝ} (h : ¬ Good S γ θ W W') :
    (W < 4 * γ ∧ θ < W') ∨ ∃ c ∈ S, 4 * γ < c + γ ∧ W < c + γ ∧ (c + γ) / 2 < W' := by
  simp only [Good, not_or, not_forall, not_le] at h
  obtain ⟨h1, c, hc, h2, h3⟩ := h
  by_cases h4 : c ≤ 3 * γ
  · exact Or.inl ⟨by linarith, h1⟩
  · exact Or.inr ⟨c, hc, by linarith, h3, by linarith⟩

/-- Both cases occur: a pair is good, and another one is bad. -/
theorem good_and_not_good : Good {1} (1 / 4) (1 / 8) 2 3 ∧ ¬ Good {1} (1 / 4) (1 / 8) (1 / 2) 2 := by
  constructor
  · right; intro c hc; right; rw [Set.mem_singleton_iff.1 hc]; norm_num
  · rintro (h | h)
    · norm_num at h
    · rcases h 1 rfl with h | h <;> norm_num at h

end PatternClustering
