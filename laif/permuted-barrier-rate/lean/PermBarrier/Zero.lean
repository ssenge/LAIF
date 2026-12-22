import PermBarrier.Bounds

/-!
# The loss of the zero network
-/

open MeasureTheory

namespace PermBarrier

variable {d m M : ℕ}

lemma net_zero (x : EuclideanSpace ℝ (Fin d)) : net (fun _ : Fin m => (0 : EuclideanSpace ℝ (Fin d))) x = 0 := by
  simp [net, relu]

lemma loss_zero_eq (h : M ≤ d) :
    loss h (fun _ : Fin m => (0 : EuclideanSpace ℝ (Fin d))) =
      (1 / 2) * ∫ x, (net (teacher h) x) ^ 2 ∂(sphereLaw d) := by
  unfold loss
  congr 1
  refine integral_congr_ae (Filter.Eventually.of_forall (fun x => ?_))
  simp [net_zero]

lemma net_teacher_co (h : M ≤ d) (x : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1) :
    net (teacher h) x = ∑ j : Fin M, relu (co (Fin.castLE h j) x) := net_teacher h x

lemma continuous_net_teacher [NeZero d] (h : M ≤ d) :
    Continuous fun x : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 => net (teacher h) x := by
  simp_rw [net_teacher_co]
  have := relu_continuous
  exact continuous_finsetSum _ (fun j _ => this.comp (co_continuous _))

lemma relu_sq_le (t : ℝ) : relu t ^ 2 ≤ t ^ 2 := by
  unfold relu
  rcases le_total t 0 with h | h
  · rw [max_eq_right h]; nlinarith
  · rw [max_eq_left h]

lemma loss_zero_le [NeZero d] (h : M ≤ d) :
    loss h (fun _ : Fin m => (0 : EuclideanSpace ℝ (Fin d))) ≤ (M:ℝ) ^ 2 / (2 * d) := by
  have hd : (0:ℝ) < d := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne d)
  rw [loss_zero_eq]
  have hpt : ∀ x : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
      (net (teacher h) x) ^ 2 ≤ M * ∑ j : Fin M, (co (Fin.castLE h j) x) ^ 2 := by
    intro x
    rw [net_teacher_co]
    calc (∑ j : Fin M, relu (co (Fin.castLE h j) x)) ^ 2
        ≤ (Finset.univ : Finset (Fin M)).card * ∑ j : Fin M, (relu (co (Fin.castLE h j) x)) ^ 2 :=
          sq_sum_le_card_mul_sum_sq
      _ ≤ M * ∑ j : Fin M, (co (Fin.castLE h j) x) ^ 2 := by
          rw [Finset.card_univ, Fintype.card_fin]
          exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun j _ => relu_sq_le _)) (by positivity)
  have hint : ∫ x, (net (teacher h) x) ^ 2 ∂(sphereLaw d) ≤
      ∫ x, (M:ℝ) * ∑ j : Fin M, (co (Fin.castLE h j) x) ^ 2 ∂(sphereLaw d) :=
    integral_mono (integrable_of_continuous ((continuous_net_teacher h).pow 2))
      (integrable_of_continuous (continuous_const.mul (continuous_finsetSum _
        (fun j _ => (co_continuous _).pow 2)))) hpt
  rw [integral_const_mul, integral_sum' Finset.univ (fun j x => (co (Fin.castLE h j) x) ^ 2)
    (fun j => (co_continuous _).pow 2)] at hint
  simp_rw [integral_co_sq] at hint
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hint
  calc (1 / 2) * ∫ x, (net (teacher h) x) ^ 2 ∂(sphereLaw d) ≤ (1 / 2) * ((M:ℝ) * (M * (1 / d))) := by
        gcongr
    _ = (M:ℝ) ^ 2 / (2 * d) := by field_simp

lemma loss_zero_pos' [NeZero d] (hM : 2 ≤ M) (h : M ≤ d) :
    0 < loss h (fun _ : Fin m => (0 : EuclideanSpace ℝ (Fin d))) := by
  have hd : (0:ℝ) < d := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne d)
  rw [loss_zero_eq]
  have hd2 : 2 ≤ d := le_trans hM h
  set b : Fin d := ⟨0, by omega⟩ with hb
  set a : Fin d := ⟨1, by omega⟩ with ha
  have hab : a ≠ b := by simp [ha, hb, Fin.ext_iff]
  set j0 : Fin M := ⟨0, by omega⟩ with hj0
  have hcb : Fin.castLE h j0 = b := rfl
  have hpt : ∀ x : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
      (relu (co b x)) ^ 2 ≤ (net (teacher h) x) ^ 2 := by
    intro x
    rw [net_teacher_co]
    have h1 : relu (co b x) ≤ ∑ j : Fin M, relu (co (Fin.castLE h j) x) := by
      rw [← hcb]
      exact Finset.single_le_sum (f := fun j : Fin M => relu (co (Fin.castLE h j) x))
        (fun j _ => le_max_right _ _) (Finset.mem_univ j0)
    have h0 : 0 ≤ relu (co b x) := le_max_right _ _
    exact pow_le_pow_left₀ h0 h1 2
  have hint : ∫ x, (relu (co b x)) ^ 2 ∂(sphereLaw d) ≤ ∫ x, (net (teacher h) x) ^ 2 ∂(sphereLaw d) :=
    integral_mono (integrable_of_continuous ((relu_continuous.comp (co_continuous b)).pow 2))
      (integrable_of_continuous ((continuous_net_teacher h).pow 2)) hpt
  have hflip : ∫ x, (relu (co b x)) ^ 2 ∂(sphereLaw d) = ∫ x, (relu (- co b x)) ^ 2 ∂(sphereLaw d) :=
    integral_flip hab (fun _ v => (relu v) ^ 2)
  have hsum : ∫ x, (relu (co b x)) ^ 2 ∂(sphereLaw d) + ∫ x, (relu (- co b x)) ^ 2 ∂(sphereLaw d)
      = 1 / d := by
    have i1 : Integrable (fun x : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 => (relu (co b x)) ^ 2)
        (sphereLaw d) := integrable_of_continuous ((relu_continuous.comp (co_continuous b)).pow 2)
    have i2 : Integrable (fun x : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 => (relu (- co b x)) ^ 2)
        (sphereLaw d) := integrable_of_continuous ((relu_continuous.comp (co_continuous b).neg).pow 2)
    rw [← integral_add i1 i2, ← integral_co_sq b]
    refine integral_congr_ae (Filter.Eventually.of_forall (fun x => ?_))
    simp only [relu]
    rcases le_total (co b x) 0 with h0 | h0
    · rw [max_eq_right h0, max_eq_left (by linarith)]; ring
    · rw [max_eq_left h0, max_eq_right (by linarith)]; ring
  have : 0 < ∫ x, (relu (co b x)) ^ 2 ∂(sphereLaw d) := by
    have : 0 < 1 / (d:ℝ) := by positivity
    linarith
  linarith

end PermBarrier
