import Mathlib

/-!
# Theorem 20, Step 5: the list size bound by a volume comparison

If `S` is a finite set of points of an affine subspace of dimension at most `d`, all within distance
`ϱ` of a point `t`, with pairwise distances greater than `v ϱ`, then `|S| ≤ (1 + 2/v)^d`.
-/

namespace U12XT20
open MeasureTheory Metric
open scoped ENNReal

/-- Packing in a finite dimensional normed space: separated points of a ball. -/
theorem packing_card {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [MeasurableSpace V] [BorelSpace V] {d : ℕ} (hd : Module.finrank ℝ V ≤ d)
    (S : Finset V) {R s : ℝ} (hR0 : 0 ≤ R) (hs : 0 < s) (hR : ∀ y ∈ S, ‖y‖ ≤ R)
    (hsep : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → 2 * s ≤ dist x y) :
    (S.card : ℝ) ≤ ((R + s) / s) ^ d := by
  classical
  rcases S.eq_empty_or_nonempty with rfl | ⟨y0, hy0⟩
  · simp; positivity
  set μ : Measure V := Measure.addHaar with hμ
  set r := Module.finrank ℝ V
  have hB : μ (ball (0 : V) 1) ≠ 0 := (measure_ball_pos μ _ one_pos).ne'
  have hB' : μ (ball (0 : V) 1) ≠ ⊤ := measure_ball_lt_top.ne
  have hdisj : (S : Set V).PairwiseDisjoint (fun y => ball y s) := by
    intro x hx y hy hxy
    refine Metric.ball_disjoint_ball ?_
    have := hsep x hx y hy hxy
    linarith
  have hsub : (⋃ y ∈ S, ball y s) ⊆ ball (0 : V) (R + s) := by
    intro z hz
    simp only [Set.mem_iUnion] at hz
    obtain ⟨y, hy, hz⟩ := hz
    rw [mem_ball, dist_zero_right]
    have := hR y hy
    rw [mem_ball, dist_eq_norm] at hz
    calc ‖z‖ = ‖(z - y) + y‖ := by simp
      _ ≤ ‖z - y‖ + ‖y‖ := norm_add_le _ _
      _ < R + s := by linarith
  have hmeas : μ (⋃ y ∈ S, ball y s) = ∑ y ∈ S, μ (ball y s) :=
    measure_biUnion_finset hdisj (fun y _ => measurableSet_ball)
  have h1 : (∑ y ∈ S, μ (ball y s)) ≤ μ (ball (0 : V) (R + s)) := by
    rw [← hmeas]; exact measure_mono hsub
  have e1 : ∀ y ∈ S, μ (ball y s) = ENNReal.ofReal (s ^ r) * μ (ball (0 : V) 1) :=
    fun y _ => Measure.addHaar_ball_of_pos μ y hs
  rw [Finset.sum_congr rfl e1, Measure.addHaar_ball_of_pos μ (0 : V) (r := R + s) (by linarith)] at h1
  simp only [Finset.sum_const, nsmul_eq_mul] at h1
  rw [← mul_assoc, ENNReal.mul_le_mul_iff_left hB hB'] at h1
  have h3 : (S.card : ℝ) * s ^ r ≤ (R + s) ^ r := by
    have e : ((S.card : ℝ≥0∞) * ENNReal.ofReal (s ^ r)) = ENNReal.ofReal ((S.card : ℝ) * s ^ r) := by
      rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_natCast]
    rw [e] at h1
    exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 h1
  have h4 : (S.card : ℝ) ≤ ((R + s) / s) ^ r := by
    rw [div_pow, le_div_iff₀ (by positivity)]; exact h3
  refine h4.trans (pow_le_pow_right₀ ?_ hd)
  rw [le_div_iff₀ hs]; linarith


/-- Step 5 of the decoder: a finite set of points of an affine subspace `x0 + W` of dimension at most
`d`, all within `ϱ` of `t`, with pairwise distances at least `v ϱ`, has at most `(1 + 2/v)^d` points. -/
theorem list_bound {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (W : Submodule ℝ E) [FiniteDimensional ℝ W] {d : ℕ} (hd : Module.finrank ℝ W ≤ d)
    (x0 t : E) (S : Finset E) {ϱ v : ℝ} (hϱ : 0 < ϱ) (hv : 0 < v)
    (hmem : ∀ x ∈ S, x - x0 ∈ W) (hnear : ∀ x ∈ S, ‖t - x‖ ≤ ϱ)
    (hsep : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → v * ϱ ≤ ‖x - y‖) :
    (S.card : ℝ) ≤ (1 + 2 / v) ^ d := by
  classical
  letI : MeasurableSpace W := borel W
  haveI : BorelSpace W := ⟨rfl⟩
  set q : E := W.starProjection (t - x0) with hq
  have hqW : q ∈ W := Submodule.starProjection_apply_mem W _
  have horth : ∀ w ∈ W, inner ℝ w (t - x0 - q) = 0 := by
    intro w hw
    have := Submodule.sub_starProjection_mem_orthogonal (K := W) (t - x0)
    rw [Submodule.mem_orthogonal] at this
    simpa [hq, real_inner_comm] using this w hw
  let f : E → W := fun x => if h : x ∈ S then ⟨x - x0 - q, W.sub_mem (hmem x h) hqW⟩ else 0
  have hf : ∀ x (h : x ∈ S), ((f x : W) : E) = x - x0 - q := by
    intro x h; simp [f, h]
  have hnorm : ∀ x ∈ S, ‖f x‖ ≤ ϱ := by
    intro x hx
    have hw : x - x0 - q ∈ W := W.sub_mem (hmem x hx) hqW
    have e : t - x = (t - x0 - q) - (x - x0 - q) := by abel
    have h1 : ‖t - x‖ ^ 2 = ‖t - x0 - q‖ ^ 2 + ‖x - x0 - q‖ ^ 2 := by
      rw [e, ← neg_sub (x - x0 - q) (t - x0 - q)]
      rw [show -( (x - x0 - q) - (t - x0 - q)) = (t - x0 - q) - (x - x0 - q) by abel]
      rw [norm_sub_sq_real, real_inner_comm, horth _ hw]; ring
    have h2 : ‖x - x0 - q‖ ≤ ϱ := by
      have := hnear x hx
      nlinarith [sq_nonneg ‖t - x0 - q‖, norm_nonneg (x - x0 - q), norm_nonneg (t - x)]
    have e : ‖f x‖ = ‖((f x : W) : E)‖ := rfl
    rw [e, hf x hx]; exact h2
  have hinj : Set.InjOn f S := by
    intro x hx y hy hxy
    have := congrArg (fun z : W => (z : E)) hxy
    simp only [hf x hx, hf y hy] at this
    simpa using this
  have hcard : (S.image f).card = S.card := Finset.card_image_of_injOn hinj
  have key := packing_card (V := W) hd (S.image f) (R := ϱ) (s := v * ϱ / 2) hϱ.le (by positivity)
    (by
      intro y hy
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hy
      exact hnorm x hx)
    (by
      intro a ha b hb hab
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 ha
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hb
      have hxy : x ≠ y := fun h => hab (by rw [h])
      have : dist (f x) (f y) = ‖x - y‖ := by
        rw [dist_eq_norm]
        have e : ‖f x - f y‖ = ‖((f x : W) : E) - ((f y : W) : E)‖ := rfl
        rw [e, hf x hx, hf y hy]
        congr 1; abel
      rw [this]; have := hsep x hx y hy hxy; linarith)
  rw [hcard] at key
  refine key.trans (le_of_eq ?_)
  congr 1
  field_simp
  ring

end U12XT20
