import PermBarrier.Main

/-!
# Continuity of the loss in the weights
-/

open MeasureTheory

namespace PermBarrier

variable {d m M : ℕ}

theorem relu_lipschitz (a b : ℝ) : |relu a - relu b| ≤ |a - b| := by
  unfold relu
  rcases le_total a 0 with ha | ha <;> rcases le_total b 0 with hb | hb <;>
    simp [max_eq_left, max_eq_right, ha, hb, abs_le] <;> constructor <;> linarith [abs_nonneg (a-b), le_abs_self (a-b), neg_abs_le (a-b)]

theorem abs_net_sub_le (W V : Fin m → EuclideanSpace ℝ (Fin d)) (x : EuclideanSpace ℝ (Fin d)) (hx : ‖x‖ = 1) :
    |net W x - net V x| ≤ ∑ i, ‖W i - V i‖ := by
  unfold net
  rw [← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  refine (relu_lipschitz _ _).trans ?_
  rw [← inner_sub_left]
  simpa [hx] using abs_real_inner_le_norm (W i - V i) x

theorem continuous_relu : Continuous relu := continuous_id.max continuous_const

theorem continuous_net_W (x : EuclideanSpace ℝ (Fin d)) :
    Continuous (fun W : Fin m → EuclideanSpace ℝ (Fin d) => net W x) := by
  unfold net
  refine continuous_finsetSum _ fun i _ => continuous_relu.comp ?_
  exact (continuous_apply i).inner continuous_const

theorem continuous_net_x (W : Fin m → EuclideanSpace ℝ (Fin d)) :
    Continuous (fun x : EuclideanSpace ℝ (Fin d) => net W x) := by
  unfold net
  exact continuous_finsetSum _ fun i _ => continuous_relu.comp (continuous_const.inner continuous_id)

theorem net_zero_weights (x : EuclideanSpace ℝ (Fin d)) : net (fun _ : Fin m => (0 : EuclideanSpace ℝ (Fin d))) x = 0 := by
  simp [net, relu]

theorem abs_net_le (W : Fin m → EuclideanSpace ℝ (Fin d)) (x : EuclideanSpace ℝ (Fin d)) (hx : ‖x‖ = 1) :
    |net W x| ≤ ∑ i, ‖W i‖ := by
  have := abs_net_sub_le W (fun _ => 0) x hx
  simpa [net_zero_weights] using this

theorem continuous_loss (h : M ≤ d) (hd : 1 ≤ d) : Continuous (fun W : Fin m → EuclideanSpace ℝ (Fin d) => loss h W) := by
  have := sphereLaw_isProbability hd
  unfold loss
  refine continuous_const.mul ?_
  rw [continuous_iff_continuousAt]
  intro W0
  refine continuousAt_of_dominated (bound := fun _ => (∑ i, (‖W0 i‖ + 1) + ∑ j, ‖teacher h j‖) ^ 2) ?_ ?_ ?_ ?_
  · refine Filter.Eventually.of_forall fun W => ?_
    refine Continuous.aestronglyMeasurable ?_
    exact (((continuous_net_x W).comp continuous_subtype_val).sub
      ((continuous_net_x (teacher h)).comp continuous_subtype_val)).pow 2
  · have hb : ∀ᶠ W in nhds W0, ∀ i, ‖W i - W0 i‖ < 1 := by
      refine (Filter.eventually_all).2 fun i => ?_
      have : ContinuousAt (fun W : Fin m → EuclideanSpace ℝ (Fin d) => ‖W i - W0 i‖) W0 :=
        ((continuous_apply i).sub continuous_const).norm.continuousAt
      exact this.eventually (gt_mem_nhds (by simp))
    filter_upwards [hb] with W hW
    refine Filter.Eventually.of_forall fun x => ?_
    have hx : ‖(x : EuclideanSpace ℝ (Fin d))‖ = 1 := by simp
    have h1 : |net W x| ≤ ∑ i, (‖W0 i‖ + 1) := (abs_net_le W x hx).trans
      (Finset.sum_le_sum fun i _ => by
        have := norm_le_norm_add_norm_sub' (W i) (W0 i) 
        linarith [hW i, norm_sub_rev (W i) (W0 i), norm_le_insert' (W i) (W0 i)])
    have h2 : |net (teacher h) x| ≤ ∑ j, ‖teacher h j‖ := abs_net_le (teacher h) (x : EuclideanSpace ℝ (Fin d)) hx
    rw [Real.norm_eq_abs, abs_pow]
    have key : |net W x - net (teacher h) x| ≤ ∑ i, (‖W0 i‖ + 1) + ∑ j, ‖teacher h j‖ :=
      (abs_sub _ _).trans (by linarith)
    exact pow_le_pow_left₀ (abs_nonneg _) key 2
  · exact integrable_const _
  · refine Filter.Eventually.of_forall fun x => ?_
    exact (((continuous_net_W (x : EuclideanSpace ℝ (Fin d))).sub continuous_const).pow 2).continuousAt


/-- The barrier as a function of the two weight matrices. -/
theorem measurable_barrier_fun (h : M ≤ d) (hd : 1 ≤ d) (σ : Equiv.Perm (Fin m)) :
    Measurable (fun q : (Fin m → EuclideanSpace ℝ (Fin d)) × (Fin m → EuclideanSpace ℝ (Fin d)) =>
      ⨆ t : Set.Icc (0 : ℝ) 1, loss h fun i => (t : ℝ) • q.1 i + (1 - (t : ℝ)) • q.2 (σ i)) := by
  obtain ⟨S, hSc, hSd⟩ := TopologicalSpace.exists_countable_dense (Set.Icc (0 : ℝ) 1)
  have hSc' : Countable S := hSc.to_subtype
  have key : ∀ q : (Fin m → EuclideanSpace ℝ (Fin d)) × (Fin m → EuclideanSpace ℝ (Fin d)),
      (⨆ t : Set.Icc (0 : ℝ) 1, loss h fun i => (t : ℝ) • q.1 i + (1 - (t : ℝ)) • q.2 (σ i)) =
      ⨆ s : S, loss h fun i => ((s : Set.Icc (0 : ℝ) 1) : ℝ) • q.1 i + (1 - ((s : Set.Icc (0 : ℝ) 1) : ℝ)) • q.2 (σ i) := by
    intro q
    refine (hSd.ciSup' ?_).symm
    refine (continuous_loss h hd).comp ?_
    refine continuous_pi fun i => ?_
    exact (continuous_subtype_val.smul continuous_const).add
      ((continuous_const.sub continuous_subtype_val).smul continuous_const)
  simp_rw [key]
  refine Measurable.iSup fun s => ?_
  refine (continuous_loss h hd).measurable.comp ?_
  refine measurable_pi_iff.2 fun i => ?_
  fun_prop

end PermBarrier
