import Mathlib
import DinoTemp.ThresholdMatrix

/-!
# Linearization of the head flow at the uniform state, and centering

Heads are `W : Fin K → Fin d → ℝ`. The student sees the view `z`, the teacher the view `y`
(`y = z'`, or the centred view), and the head field is
`W ↦ -(1/τ_s) E[(softmax(W z/τ_s) - softmax(W y/τ_t)) zᵀ]`.

* `softmax_deriv`, `softmax_deriv_zero`: the derivative of softmax.
* `grad_formula`: the gradient of the cross-entropy.
* `head_linearization`: the derivative of the head field at a uniform head is
  `U ↦ (1/(K τ_s)) P U (C/τ_t - Σ/τ_s)`, `C = E y zᵀ`, `Σ = E z zᵀ`.
* `uniform_unstable_iff`, `uniform_stable_iff`: the threshold.
* `moments_uncentred`, `mean_direction_unstable`, `centred_teacher_threshold`: centering.
* `pencil_le_of_nonneg`, `pencil_le_fails`: comparison of the two thresholds.
-/

namespace DinoTemp.Lin

open MeasureTheory Matrix Finset
open scoped Topology

variable {K d : ℕ}

/-- The softmax map. -/
noncomputable def softmax (x : Fin K → ℝ) (k : Fin K) : ℝ := Real.exp (x k) / ∑ j, Real.exp (x j)

theorem sum_exp_pos (x : Fin K → ℝ) (k : Fin K) : 0 < ∑ j, Real.exp (x j) :=
  Finset.sum_pos (fun _ _ => Real.exp_pos _) ⟨k, mem_univ k⟩

theorem softmax_pos (x : Fin K → ℝ) (k : Fin K) : 0 < softmax x k :=
  div_pos (Real.exp_pos _) (sum_exp_pos x k)

theorem softmax_le_one (x : Fin K → ℝ) (k : Fin K) : softmax x k ≤ 1 := by
  rw [softmax, div_le_one (sum_exp_pos x k)]
  exact Finset.single_le_sum (f := fun j => Real.exp (x j)) (fun _ _ => (Real.exp_pos _).le) (mem_univ k)

theorem abs_softmax_le (x : Fin K → ℝ) (k : Fin K) : |softmax x k| ≤ 1 := by
  rw [abs_of_pos (softmax_pos x k)]; exact softmax_le_one x k

theorem sum_softmax_le (x : Fin K → ℝ) : ∑ k, softmax x k ≤ 1 := by
  simp only [softmax]
  rw [← Finset.sum_div]
  exact div_self_le_one _

theorem continuous_softmax (k : Fin K) : Continuous fun x : Fin K → ℝ => softmax x k := by
  unfold softmax
  exact Continuous.div (by fun_prop) (by fun_prop) fun x => (sum_exp_pos x k).ne'

/-- `v ↦ v_k - ∑_j s_j v_j`, `s = softmax p`. -/
noncomputable def logD (p : Fin K → ℝ) (k : Fin K) : (Fin K → ℝ) →L[ℝ] ℝ :=
  ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin K => ℝ) k
    - ∑ j, softmax p j • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin K => ℝ) j

theorem logD_apply (p v : Fin K → ℝ) (k : Fin K) : logD p k v = v k - ∑ j, softmax p j * v j := by
  simp [logD]

/-- The derivative of softmax at `p`. -/
noncomputable def softmaxD (p : Fin K → ℝ) : (Fin K → ℝ) →L[ℝ] (Fin K → ℝ) :=
  ContinuousLinearMap.pi fun k => softmax p k • logD p k

theorem softmaxD_apply (p v : Fin K → ℝ) (k : Fin K) :
    softmaxD p v k = softmax p k * (v k - ∑ j, softmax p j * v j) := by
  simp [softmaxD, logD_apply]

theorem hasFDerivAt_softmax_apply (p : Fin K → ℝ) (k : Fin K) :
    HasFDerivAt (fun x => softmax x k) (softmax p k • logD p k) p := by
  have hS : HasFDerivAt (fun x : Fin K → ℝ => ∑ j, Real.exp (x j))
      (∑ j, Real.exp (p j) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin K => ℝ) j) p :=
    HasFDerivAt.fun_sum fun j _ => (hasFDerivAt_apply j p).exp
  have hne : (∑ j, Real.exp (p j)) ≠ 0 := (sum_exp_pos p k).ne'
  have h := (hasFDerivAt_apply (𝕜 := ℝ) k p).exp.mul ((hasDerivAt_inv hne).comp_hasFDerivAt p hS)
  have e : (fun x : Fin K → ℝ => softmax x k)
      = fun x => Real.exp (x k) * ((fun t => t⁻¹) ∘ fun x : Fin K → ℝ => ∑ j, Real.exp (x j)) x := by
    funext x; simp [softmax, div_eq_mul_inv]
  rw [e]
  refine h.congr_fderiv ?_
  ext v
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, logD_apply,
    ContinuousLinearMap.sum_apply, ContinuousLinearMap.proj_apply, smul_eq_mul, Function.comp,
    softmax, div_mul_eq_mul_div]
  rw [← Finset.sum_div]
  field_simp
  ring

theorem hasFDerivAt_softmax (p : Fin K → ℝ) : HasFDerivAt (softmax (K := K)) (softmaxD p) p :=
  hasFDerivAt_pi.mpr fun k => hasFDerivAt_softmax_apply p k

/-- The derivative of softmax at `p` in direction `x` is `(diag s - s sᵀ) x` with `s = softmax p`. -/
theorem softmax_deriv (p : Fin K → ℝ) :
    HasFDerivAt (softmax (K := K)) (softmaxD p) p ∧
      ∀ x, softmaxD p x = (diagonal (softmax p) - vecMulVec (softmax p) (softmax p)) *ᵥ x := by
  refine ⟨hasFDerivAt_softmax p, fun x => funext fun k => ?_⟩
  rw [softmaxD_apply, sub_mulVec, Pi.sub_apply, mulVec_diagonal, vecMulVec_mulVec]
  simp [dotProduct]
  ring

theorem softmax_const (c : ℝ) (k : Fin K) : softmax (fun _ => c) k = 1 / (K : ℝ) := by
  have : (K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt k.pos)
  simp only [softmax, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp

theorem softmaxD_const (c : ℝ) (v : Fin K → ℝ) (k : Fin K) :
    softmaxD (fun _ => c) v k = (1 / (K : ℝ)) * (v k - (1 / (K : ℝ)) * ∑ j, v j) := by
  rw [softmaxD_apply]; simp only [softmax_const]; rw [← Finset.mul_sum]

theorem centring_mulVec (x : Fin K → ℝ) (k : Fin K) :
    (centring K *ᵥ x) k = x k - (1 / (K : ℝ)) * ∑ j, x j := by
  rw [centring, sub_mulVec, one_mulVec, Pi.sub_apply, smul_mulVec, Pi.smul_apply, smul_eq_mul]
  simp [mulVec, dotProduct]

/-- At the logits `0` the derivative of softmax is `(1/K)(I - 11ᵀ/K)`. -/
theorem softmax_deriv_zero (x : Fin K → ℝ) :
    HasFDerivAt (softmax (K := K)) (softmaxD 0) 0 ∧ softmaxD 0 x = (1 / (K : ℝ)) • (centring K *ᵥ x) := by
  refine ⟨hasFDerivAt_softmax 0, funext fun k => ?_⟩
  rw [Pi.smul_apply, centring_mulVec, smul_eq_mul]
  exact softmaxD_const 0 x k

/-! ## Logits -/

/-- The logits `W z / τ`. -/
noncomputable def logits (τ : ℝ) (W : Fin K → Fin d → ℝ) (x : Fin d → ℝ) (k : Fin K) : ℝ :=
  (∑ j, W k j * x j) / τ

noncomputable def colCLM (j : Fin d) : (Fin K → Fin d → ℝ) →L[ℝ] (Fin K → ℝ) :=
  ContinuousLinearMap.pi fun k =>
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d => ℝ) j).comp
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin K => Fin d → ℝ) k)

/-- `W ↦ W x / τ` as a continuous linear map. -/
noncomputable def logitsCLM (τ : ℝ) (x : Fin d → ℝ) : (Fin K → Fin d → ℝ) →L[ℝ] (Fin K → ℝ) :=
  ∑ j, x j • (τ⁻¹ • colCLM j)

theorem logitsCLM_apply (τ : ℝ) (x : Fin d → ℝ) (W : Fin K → Fin d → ℝ) :
    logitsCLM τ x W = logits τ W x := by
  funext k
  simp only [logitsCLM, colCLM, ContinuousLinearMap.sum_apply, ContinuousLinearMap.smul_apply, Finset.sum_apply,
    Pi.smul_apply, ContinuousLinearMap.pi_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply,
    smul_eq_mul, logits, div_eq_mul_inv, Finset.sum_mul]
  exact Finset.sum_congr rfl fun j _ => by ring

theorem norm_logits_le (τ : ℝ) (W : Fin K → Fin d → ℝ) (x : Fin d → ℝ) :
    ‖logits τ W x‖ ≤ (‖W‖ / |τ|) * ∑ j, |x j| := by
  refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun k => ?_
  rw [Real.norm_eq_abs, logits, abs_div, div_mul_eq_mul_div, Finset.mul_sum]
  refine div_le_div_of_nonneg_right ((abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j _ => ?_)) (abs_nonneg _)
  rw [abs_mul]
  refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
  exact (norm_le_pi_norm (W k) j).trans (norm_le_pi_norm W k)

theorem abs_weighted_le (p v : Fin K → ℝ) : |∑ j, softmax p j * v j| ≤ ‖v‖ := by
  calc |∑ j, softmax p j * v j| ≤ ∑ j, softmax p j * ‖v‖ := by
        refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j _ => ?_)
        rw [abs_mul, abs_of_pos (softmax_pos p j)]
        exact mul_le_mul_of_nonneg_left (norm_le_pi_norm v j) (softmax_pos p j).le
    _ ≤ ‖v‖ := by
        rw [← Finset.sum_mul]
        exact mul_le_of_le_one_left (norm_nonneg _) (sum_softmax_le p)

theorem abs_softmaxD_le (p v : Fin K → ℝ) (k : Fin K) : |softmaxD p v k| ≤ 2 * ‖v‖ := by
  rw [softmaxD_apply, abs_mul]
  have h1 : |v k - ∑ j, softmax p j * v j| ≤ 2 * ‖v‖ := by
    have a := abs_weighted_le p v
    have b : |v k| ≤ ‖v‖ := norm_le_pi_norm v k
    have c := abs_sub (v k) (∑ j, softmax p j * v j)
    linarith
  calc _ ≤ 1 * (2 * ‖v‖) := mul_le_mul (abs_softmax_le p k) h1 (abs_nonneg _) zero_le_one
    _ = 2 * ‖v‖ := one_mul _

/-! ## The head field -/

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

/-- Second moment matrix `E[a bᵀ]`. -/
noncomputable def moment (μ : Measure Ω) (a b : Ω → Fin d → ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  Matrix.of fun i j => ∫ ω, a ω i * b ω j ∂μ

/-- The head field `-(1/τ_s) E[(softmax(W z/τ_s) - softmax(W y/τ_t)) zᵀ]`. -/
noncomputable def headField (μ : Measure Ω) (z y : Ω → Fin d → ℝ) (ts tt : ℝ) (W : Fin K → Fin d → ℝ) :
    Fin K → Fin d → ℝ :=
  fun k j => -(1 / ts) * ∫ ω, (softmax (logits ts W (z ω)) k - softmax (logits tt W (y ω)) k) * z ω j ∂μ

theorem aesm_vec {z : Ω → Fin d → ℝ} (hz : ∀ j, AEStronglyMeasurable (fun ω => z ω j) μ) :
    AEStronglyMeasurable z μ :=
  (aemeasurable_pi_lambda fun j => (hz j).aemeasurable).aestronglyMeasurable

theorem continuous_logits (τ : ℝ) (W : Fin K → Fin d → ℝ) : Continuous fun x : Fin d → ℝ => logits τ W x := by
  unfold logits; fun_prop

theorem hasFDerivAt_softmax_logits (τ : ℝ) (x : Fin d → ℝ) (k : Fin K) (W : Fin K → Fin d → ℝ) :
    HasFDerivAt (fun W => softmax (logits τ W x) k)
      ((softmax (logits τ W x) k • logD (logits τ W x) k).comp (logitsCLM τ x)) W := by
  have e : (fun W : Fin K → Fin d → ℝ => softmax (logits τ W x) k)
      = (fun v => softmax v k) ∘ (logitsCLM τ x) := by
    funext W; simp [logitsCLM_apply]
  rw [e, ← logitsCLM_apply τ x W]
  exact (hasFDerivAt_softmax_apply _ k).comp W (logitsCLM τ x).hasFDerivAt

/-- Derivative of the head field at any head, as an integral. -/
theorem hasFDerivAt_entry [IsFiniteMeasure μ] (z y : Ω → Fin d → ℝ)
    (hz : ∀ j, MemLp (fun ω => z ω j) 2 μ) (hy : ∀ j, MemLp (fun ω => y ω j) 2 μ)
    (ts tt : ℝ) (k : Fin K) (j : Fin d) (W0 : Fin K → Fin d → ℝ) :
    ∃ D : (Fin K → Fin d → ℝ) →L[ℝ] ℝ,
      HasFDerivAt (fun W => ∫ ω, (softmax (logits ts W (z ω)) k - softmax (logits tt W (y ω)) k) * z ω j ∂μ) D W0 ∧
      ∀ U, D U = ∫ ω, (softmaxD (logits ts W0 (z ω)) (logits ts U (z ω)) k
          - softmaxD (logits tt W0 (y ω)) (logits tt U (y ω)) k) * z ω j ∂μ := by
  let G : ℝ → (Fin K → Fin d → ℝ) → (Fin d → ℝ) → ((Fin K → Fin d → ℝ) →L[ℝ] ℝ) := fun τ W x =>
    (softmax (logits τ W x) k • logD (logits τ W x) k).comp (logitsCLM τ x)
  let F' : (Fin K → Fin d → ℝ) → Ω → ((Fin K → Fin d → ℝ) →L[ℝ] ℝ) := fun W ω =>
    z ω j • (G ts W (z ω) - G tt W (y ω))
  have hGcont : ∀ (τ : ℝ) W, Continuous (G τ W) := by
    intro τ W
    have h1 := fun i : Fin K => (continuous_softmax i).comp (continuous_logits (d := d) τ W)
    refine Continuous.clm_comp ?_ ?_
    · refine (h1 k).smul ?_
      unfold logD
      exact continuous_const.sub (continuous_finsetSum _ fun i _ => (h1 i).smul continuous_const)
    · unfold logitsCLM; fun_prop
  have hG : ∀ (τ : ℝ) W x U, G τ W x U = softmaxD (logits τ W x) (logits τ U x) k := by
    intro τ W x U
    simp only [G, ContinuousLinearMap.comp_apply, ContinuousLinearMap.smul_apply, logitsCLM_apply,
      softmaxD_apply, logD_apply, smul_eq_mul]
  have hGn : ∀ (τ : ℝ) W x, ‖G τ W x‖ ≤ (2 / |τ|) * ∑ i, |x i| := by
    intro τ W x
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun U => ?_
    rw [hG, Real.norm_eq_abs]
    refine (abs_softmaxD_le _ _ k).trans ?_
    refine (mul_le_mul_of_nonneg_left (norm_logits_le τ U x) zero_le_two).trans_eq ?_
    ring
  have hzm := aesm_vec fun i => (hz i).aestronglyMeasurable
  have hym := aesm_vec fun i => (hy i).aestronglyMeasurable
  have hFm : ∀ W, AEStronglyMeasurable
      (fun ω => (softmax (logits ts W (z ω)) k - softmax (logits tt W (y ω)) k) * z ω j) μ := by
    intro W
    refine AEStronglyMeasurable.mul (AEStronglyMeasurable.sub ?_ ?_) (hz j).aestronglyMeasurable
    · exact ((continuous_softmax (K := K) k).comp (continuous_logits (K := K) (d := d) ts W)).comp_aestronglyMeasurable hzm
    · exact ((continuous_softmax (K := K) k).comp (continuous_logits (K := K) (d := d) tt W)).comp_aestronglyMeasurable hym
  have hFi : Integrable
      (fun ω => (softmax (logits ts W0 (z ω)) k - softmax (logits tt W0 (y ω)) k) * z ω j) μ := by
    refine Integrable.mono' (((hz j).integrable one_le_two).norm.const_mul 2) (hFm W0) (ae_of_all _ fun ω => ?_)
    rw [norm_mul]
    refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
    refine (norm_sub_le _ _).trans ?_
    rw [Real.norm_eq_abs, Real.norm_eq_abs, ← one_add_one_eq_two]
    exact add_le_add (abs_softmax_le _ _) (abs_softmax_le _ _)
  have hF'm : AEStronglyMeasurable (F' W0) μ :=
    (hz j).aestronglyMeasurable.smul
      (((hGcont ts W0).comp_aestronglyMeasurable hzm).sub ((hGcont tt W0).comp_aestronglyMeasurable hym))
  let bound : Ω → ℝ := fun ω =>
    (2 / |ts|) * ∑ i, |z ω j * z ω i| + (2 / |tt|) * ∑ i, |z ω j * y ω i|
  have hbi : Integrable bound μ := by
    refine Integrable.add (Integrable.const_mul ?_ _) (Integrable.const_mul ?_ _)
    · exact integrable_finsetSum _ fun i _ => ((hz j).integrable_mul (hz i)).abs
    · exact integrable_finsetSum _ fun i _ => ((hz j).integrable_mul (hy i)).abs
  have hb : ∀ W ω, ‖F' W ω‖ ≤ bound ω := by
    intro W ω
    simp only [F', bound, abs_mul, ← Finset.mul_sum]
    rw [norm_smul, Real.norm_eq_abs]
    refine (mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans
      (add_le_add (hGn ts W (z ω)) (hGn tt W (y ω)))) (abs_nonneg _)).trans_eq ?_
    ring
  have hd : ∀ W ω, HasFDerivAt
      (fun W => (softmax (logits ts W (z ω)) k - softmax (logits tt W (y ω)) k) * z ω j) (F' W ω) W := by
    intro W ω
    exact ((hasFDerivAt_softmax_logits ts (z ω) k W).sub (hasFDerivAt_softmax_logits tt (y ω) k W)).mul_const _
  have main := hasFDerivAt_integral_of_dominated_of_fderiv_le (𝕜 := ℝ) (μ := μ) (x₀ := W0) (s := Set.univ)
    (F := fun W ω => (softmax (logits ts W (z ω)) k - softmax (logits tt W (y ω)) k) * z ω j) (F' := F')
    (bound := bound) Filter.univ_mem (Filter.Eventually.of_forall hFm) hFi hF'm
    (ae_of_all _ fun ω W _ => hb W ω) hbi (ae_of_all _ fun ω W _ => hd W ω)
  refine ⟨_, main, fun U => ?_⟩
  have hF'i : Integrable (F' W0) μ := hbi.mono' hF'm (ae_of_all _ fun ω => hb W0 ω)
  rw [ContinuousLinearMap.integral_apply hF'i]
  congr 1; funext ω
  simp only [F', ContinuousLinearMap.smul_apply, ContinuousLinearMap.sub_apply, hG, smul_eq_mul]
  ring

/-- A uniform head (`P W = 0`) has equal rows, so all its logits agree. -/
theorem logits_uniform (W : Fin K → Fin d → ℝ) (hW : centring K * Matrix.of W = 0) (τ : ℝ) (x : Fin d → ℝ) :
    logits τ W x = fun _ => (∑ j, ((1 / (K : ℝ)) * ∑ l, W l j) * x j) / τ := by
  funext k
  unfold logits
  congr 1
  refine sum_congr rfl fun j _ => ?_
  have h := congrFun (congrFun hW k) j
  rw [centring_mul_apply k.pos] at h
  simp only [Matrix.of_apply, Matrix.zero_apply] at h
  rw [sub_eq_zero.mp h]

/-- The linear map `U ↦ (1/(K τ_s)) P U A`. -/
noncomputable def linMap (K : ℕ) (ts : ℝ) (A : Matrix (Fin d) (Fin d) ℝ) (U : Fin K → Fin d → ℝ) :
    Fin K → Fin d → ℝ :=
  (1 / ((K : ℝ) * ts)) • Matrix.of.symm (centring K * Matrix.of U * A)

/-- `(P U M)_{kj}` expanded. -/
theorem PUM_apply (U : Fin K → Fin d → ℝ) (M : Matrix (Fin d) (Fin d) ℝ) (k : Fin K) (j : Fin d) :
    (centring K * Matrix.of U * M) k j = ∑ i, (U k i - (1 / (K : ℝ)) * ∑ l, U l i) * M i j := by
  rw [Matrix.mul_apply]
  refine sum_congr rfl fun i _ => ?_
  rw [centring_mul_apply k.pos]
  rfl

theorem integral_softmaxD_uniform (y z : Ω → Fin d → ℝ)
    (hy : ∀ j, MemLp (fun ω => y ω j) 2 μ) (hz : ∀ j, MemLp (fun ω => z ω j) 2 μ)
    (τ : ℝ) (W0 U : Fin K → Fin d → ℝ) (hW : centring K * Matrix.of W0 = 0) (k : Fin K) (j : Fin d) :
    Integrable (fun ω => softmaxD (logits τ W0 (y ω)) (logits τ U (y ω)) k * z ω j) μ ∧
    ∫ ω, softmaxD (logits τ W0 (y ω)) (logits τ U (y ω)) k * z ω j ∂μ
      = (1 / (K : ℝ)) / τ * (centring K * Matrix.of U * moment μ y z) k j := by
  have e : (fun ω => softmaxD (logits τ W0 (y ω)) (logits τ U (y ω)) k * z ω j)
      = fun ω => ∑ i, ((1 / (K : ℝ)) / τ * (U k i - (1 / (K : ℝ)) * ∑ l, U l i)) * (y ω i * z ω j) := by
    funext ω
    rw [logits_uniform W0 hW, softmaxD_const]
    have hs : logits τ U (y ω) k - (1 / (K : ℝ)) * ∑ l, logits τ U (y ω) l
        = (∑ i, (U k i - (1 / (K : ℝ)) * ∑ l, U l i) * y ω i) / τ := by
      simp only [logits]
      rw [← Finset.sum_div, Finset.sum_comm, mul_div_assoc', div_sub_div_same, Finset.mul_sum,
        ← Finset.sum_sub_distrib]
      congr 1
      refine sum_congr rfl fun i _ => ?_
      rw [← Finset.sum_mul]; ring
    rw [hs, Finset.sum_div, Finset.mul_sum, Finset.sum_mul]
    exact sum_congr rfl fun i _ => by ring
  have hi : ∀ i, Integrable
      (fun ω => ((1 / (K : ℝ)) / τ * (U k i - (1 / (K : ℝ)) * ∑ l, U l i)) * (y ω i * z ω j)) μ :=
    fun i => ((hy i).integrable_mul (hz j)).const_mul _
  rw [e]
  refine ⟨integrable_finsetSum _ fun i _ => hi i, ?_⟩
  rw [integral_finsetSum _ fun i _ => hi i, PUM_apply, Finset.mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [integral_const_mul]
  simp only [moment, Matrix.of_apply]
  ring

/-- At a uniform head the head field has derivative `U ↦ (1/(K τ_s)) P U (C/τ_t - Σ/τ_s)`,
`C = E y zᵀ`, `Σ = E z zᵀ`. -/
theorem head_linearization [IsFiniteMeasure μ] (z y : Ω → Fin d → ℝ)
    (hz : ∀ j, MemLp (fun ω => z ω j) 2 μ) (hy : ∀ j, MemLp (fun ω => y ω j) 2 μ)
    (ts tt : ℝ) (W0 : Fin K → Fin d → ℝ) (hW : centring K * Matrix.of W0 = 0) :
    ∃ D : (Fin K → Fin d → ℝ) →L[ℝ] (Fin K → Fin d → ℝ),
      HasFDerivAt (headField μ z y ts tt) D W0 ∧
      ∀ U, D U = linMap K ts ((1 / tt) • moment μ y z - (1 / ts) • moment μ z z) U := by
  choose D hD hDU using fun (k : Fin K) (j : Fin d) => hasFDerivAt_entry z y hz hy ts tt k j W0
  refine ⟨ContinuousLinearMap.pi fun k => ContinuousLinearMap.pi fun j => (-(1 / ts)) • D k j, ?_, fun U => ?_⟩
  · refine hasFDerivAt_pi.mpr fun k => hasFDerivAt_pi.mpr fun j => ?_
    exact (hD k j).const_mul _
  · funext k j
    simp only [ContinuousLinearMap.pi_apply, ContinuousLinearMap.smul_apply, smul_eq_mul, hDU]
    have h1 := integral_softmaxD_uniform z z hz hz ts W0 U hW k j
    have h2 := integral_softmaxD_uniform y z hy hz tt W0 U hW k j
    simp only [sub_mul]
    rw [integral_sub h1.1 h2.1, h1.2, h2.2]
    simp only [linMap, Pi.smul_apply, smul_eq_mul]
    change _ = _ * (centring K * Matrix.of U * ((1 / tt) • moment μ y z - (1 / ts) • moment μ z z)) k j
    rw [Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_smul, Matrix.sub_apply, Matrix.smul_apply,
      Matrix.smul_apply, smul_eq_mul, smul_eq_mul]
    ring

theorem fderiv_headField [IsFiniteMeasure μ] (z y : Ω → Fin d → ℝ)
    (hz : ∀ j, MemLp (fun ω => z ω j) 2 μ) (hy : ∀ j, MemLp (fun ω => y ω j) 2 μ)
    (ts tt : ℝ) (W0 : Fin K → Fin d → ℝ) (hW : centring K * Matrix.of W0 = 0) (U : Fin K → Fin d → ℝ) :
    fderiv ℝ (headField μ z y ts tt) W0 U
      = linMap K ts ((1 / tt) • moment μ y z - (1 / ts) • moment μ z z) U := by
  obtain ⟨D, h, hU⟩ := head_linearization z y hz hy ts tt W0 hW
  rw [h.fderiv]; exact hU U

/-! ## The threshold -/

/-- `ρ = sup_{v ≠ 0} vᵀCv / vᵀSv`. -/
noncomputable def rho (C S : Matrix (Fin d) (Fin d) ℝ) : ℝ :=
  sSup {r | ∃ v : Fin d → ℝ, v ≠ 0 ∧ r = (v ⬝ᵥ (C *ᵥ v)) / (v ⬝ᵥ (S *ᵥ v))}

theorem form_pos {S : Matrix (Fin d) (Fin d) ℝ} (hS : S.PosDef) {v : Fin d → ℝ} (hv : v ≠ 0) :
    0 < v ⬝ᵥ (S *ᵥ v) := by
  simpa using hS.dotProduct_mulVec_pos hv

/-- The supremum is attained for `d ≥ 1`. -/
theorem rho_attained (hd : 0 < d) (C S : Matrix (Fin d) (Fin d) ℝ) (hS : S.PosDef) :
    ∃ v0 : Fin d → ℝ, v0 ≠ 0 ∧
      IsGreatest {r | ∃ v : Fin d → ℝ, v ≠ 0 ∧ r = (v ⬝ᵥ (C *ᵥ v)) / (v ⬝ᵥ (S *ᵥ v))}
        ((v0 ⬝ᵥ (C *ᵥ v0)) / (v0 ⬝ᵥ (S *ᵥ v0))) := by
  have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  let f : (Fin d → ℝ) → ℝ := fun v => (v ⬝ᵥ (C *ᵥ v)) / (v ⬝ᵥ (S *ᵥ v))
  have hsph : ∀ v ∈ Metric.sphere (0 : Fin d → ℝ) 1, v ≠ 0 := by
    intro v hv h; simp [h] at hv
  have hcont : ContinuousOn f (Metric.sphere (0 : Fin d → ℝ) 1) := by
    refine ContinuousOn.div ?_ ?_ fun v hv => (form_pos hS (hsph v hv)).ne'
    · exact (by unfold dotProduct mulVec dotProduct; fun_prop : Continuous fun v : Fin d → ℝ => v ⬝ᵥ (C *ᵥ v)).continuousOn
    · exact (by unfold dotProduct mulVec dotProduct; fun_prop : Continuous fun v : Fin d → ℝ => v ⬝ᵥ (S *ᵥ v)).continuousOn
  have hhom : ∀ (c : ℝ) (v : Fin d → ℝ), c ≠ 0 → f (c • v) = f v := by
    intro c v hc
    simp only [f, mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul, ← mul_assoc]
    exact mul_div_mul_left _ _ (mul_ne_zero hc hc)
  obtain ⟨v0, hv0, hmax⟩ := (isCompact_sphere (0 : Fin d → ℝ) 1).exists_isMaxOn
    (NormedSpace.sphere_nonempty.mpr zero_le_one) hcont
  refine ⟨v0, hsph v0 hv0, ⟨v0, hsph v0 hv0, rfl⟩, ?_⟩
  rintro r ⟨v, hv, rfl⟩
  have hn : ‖v‖ ≠ 0 := norm_ne_zero_iff.mpr hv
  have hmem : ‖v‖⁻¹ • v ∈ Metric.sphere (0 : Fin d → ℝ) 1 := by
    simp [norm_smul, inv_mul_cancel₀ hn]
  have h : f (‖v‖⁻¹ • v) ≤ f v0 := hmax hmem
  rwa [hhom _ _ (inv_ne_zero hn)] at h

theorem rho_bdd (C S : Matrix (Fin d) (Fin d) ℝ) (hS : S.PosDef) :
    BddAbove {r | ∃ v : Fin d → ℝ, v ≠ 0 ∧ r = (v ⬝ᵥ (C *ᵥ v)) / (v ⬝ᵥ (S *ᵥ v))} := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · refine ⟨0, ?_⟩
    rintro r ⟨v, hv, -⟩
    exact absurd (Subsingleton.elim v 0) hv
  · obtain ⟨_, _, h⟩ := rho_attained hd C S hS
    exact h.bddAbove

theorem le_rho (C S : Matrix (Fin d) (Fin d) ℝ) (hS : S.PosDef) (v : Fin d → ℝ) (hv : v ≠ 0) :
    (v ⬝ᵥ (C *ᵥ v)) / (v ⬝ᵥ (S *ᵥ v)) ≤ rho C S :=
  le_csSup (rho_bdd C S hS) ⟨v, hv, rfl⟩

/-- The form of `C/τ_t - S/τ_s` is positive somewhere iff `τ_t < ρ τ_s`. -/
theorem exists_pos_form_iff (C S : Matrix (Fin d) (Fin d) ℝ) (hS : S.PosDef) (ts tt : ℝ)
    (hts : 0 < ts) (htt : 0 < tt) :
    (∃ v : Fin d → ℝ, 0 < v ⬝ᵥ (((1 / tt) • C - (1 / ts) • S) *ᵥ v)) ↔ tt < rho C S * ts := by
  rw [← div_lt_iff₀ hts]
  constructor
  · rintro ⟨v, hv⟩
    have hv0 : v ≠ 0 := by rintro rfl; simp at hv
    rw [threshold_form_iff C S tt ts htt hts] at hv
    exact lt_of_lt_of_le ((lt_div_iff₀ (form_pos hS hv0)).mpr hv) (le_rho C S hS v hv0)
  · intro h
    rcases Nat.eq_zero_or_pos d with rfl | hd
    · have : rho C S = 0 := by
        unfold rho
        have : {r | ∃ v : Fin 0 → ℝ, v ≠ 0 ∧ r = (v ⬝ᵥ (C *ᵥ v)) / (v ⬝ᵥ (S *ᵥ v))} = ∅ := by
          ext r; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
          rintro ⟨v, hv, -⟩; exact hv (Subsingleton.elim v 0)
        rw [this, Real.sSup_empty]
      rw [this] at h
      exact absurd h (not_lt.mpr (div_pos htt hts).le)
    · obtain ⟨v0, hv0, hg⟩ := rho_attained hd C S hS
      refine ⟨v0, ?_⟩
      rw [threshold_form_iff C S tt ts htt hts]
      unfold rho at h
      rw [hg.csSup_eq] at h
      exact (lt_div_iff₀ (form_pos hS hv0)).mp h

theorem centring_idem (hK : 0 < K) (W : Matrix (Fin K) (Fin d) ℝ) :
    centring K * (centring K * W) = centring K * W := by
  have hK' : (K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hK.ne'
  ext i j
  rw [centring_mul_apply hK]
  have : ∑ k, (centring K * W) k j = 0 := by
    simp only [centring_mul_apply hK]
    rw [sum_sub_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp
    ring
  rw [this, mul_zero, sub_zero]

/-- On centred heads an eigenvector of `linMap` solves `U A = (K τ_s l) U`. -/
theorem linMap_eig_iff (hK : 0 < K) (ts : ℝ) (hts : 0 < ts) (A : Matrix (Fin d) (Fin d) ℝ)
    (U : Fin K → Fin d → ℝ) (hU : centring K * Matrix.of U = Matrix.of U) (l : ℝ) :
    linMap K ts A U = l • U ↔ Matrix.of U * A = ((K : ℝ) * ts * l) • Matrix.of U := by
  have hc : (K : ℝ) * ts ≠ 0 := (mul_pos (Nat.cast_pos.mpr hK) hts).ne'
  unfold linMap
  rw [hU]
  change (1 / ((K : ℝ) * ts)) • (Matrix.of U * A) = l • Matrix.of U ↔ _
  constructor
  · intro h
    have := congrArg (fun M => ((K : ℝ) * ts) • M) h
    simpa only [smul_smul, mul_one_div_cancel hc, one_smul] using this
  · intro h
    rw [h, smul_smul]
    congr 1
    field_simp

theorem isHermitian_comb {C S : Matrix (Fin d) (Fin d) ℝ} (hC : C.IsSymm) (hS : S.IsHermitian) (a b : ℝ) :
    (a • C - b • S).IsHermitian := by
  have hC' : C.IsHermitian := by
    unfold Matrix.IsHermitian; rw [conjTranspose_eq_transpose_of_trivial]; exact hC
  exact (hC'.smul (IsSelfAdjoint.all a)).sub (hS.smul (IsSelfAdjoint.all b))

/-- The derivative has a positive eigenvalue on centred heads iff `τ_t < ρ τ_s`. -/
theorem linMap_unstable_iff (hK : 2 ≤ K) (C S : Matrix (Fin d) (Fin d) ℝ) (hC : C.IsSymm) (hS : S.PosDef)
    (ts tt : ℝ) (hts : 0 < ts) (htt : 0 < tt) :
    (∃ (l : ℝ) (U : Fin K → Fin d → ℝ), 0 < l ∧ U ≠ 0 ∧ centring K * Matrix.of U = Matrix.of U ∧
        linMap K ts ((1 / tt) • C - (1 / ts) • S) U = l • U) ↔ tt < rho C S * ts := by
  have hK0 : 0 < K := by omega
  have hc : (0 : ℝ) < (K : ℝ) * ts := mul_pos (Nat.cast_pos.mpr hK0) hts
  set A := (1 / tt) • C - (1 / ts) • S with hA
  rw [← exists_pos_form_iff C S hS ts tt hts htt, ← hA,
    ← DinoTemp.uniform_unstable_iff (K := K) hK A (isHermitian_comb hC hS.1 _ _)]
  constructor
  · rintro ⟨l, U, hl, hU0, hU, he⟩
    rw [linMap_eig_iff hK0 ts hts A U hU] at he
    refine ⟨Matrix.of U, (K : ℝ) * ts * l, ?_, mul_pos hc hl, by rw [hU, he]⟩
    exact fun h => hU0 (Matrix.of.injective h)
  · rintro ⟨W, l, hW0, hl, h⟩
    have hW : centring K * W = W := by
      have h2 := congrArg (fun M => centring K * M) h
      simp only [Matrix.mul_assoc, Matrix.mul_smul] at h2
      rw [centring_idem hK0, ← Matrix.mul_assoc, h] at h2
      have h3 := congrArg (fun M => l⁻¹ • M) h2
      simp only [smul_smul, inv_mul_cancel₀ hl.ne', one_smul] at h3
      exact h3.symm
    refine ⟨l / ((K : ℝ) * ts), Matrix.of.symm W, div_pos hl hc, ?_, ?_, ?_⟩
    · exact fun h => hW0 (Matrix.of.symm.injective h)
    · simpa using hW
    · rw [linMap_eig_iff hK0 ts hts A _ (by simpa using hW)]
      rw [mul_div_cancel₀ _ hc.ne']
      simp only [Equiv.apply_symm_apply]
      rw [← h, hW]

/-- All eigenvalues on centred heads are negative iff `ρ τ_s < τ_t`. -/
theorem linMap_stable_iff (hK : 2 ≤ K) (C S : Matrix (Fin d) (Fin d) ℝ) (hC : C.IsSymm) (hS : S.PosDef)
    (ts tt : ℝ) (hts : 0 < ts) (htt : 0 < tt) :
    (∀ (l : ℝ) (U : Fin K → Fin d → ℝ), U ≠ 0 → centring K * Matrix.of U = Matrix.of U →
        linMap K ts ((1 / tt) • C - (1 / ts) • S) U = l • U → l < 0) ↔ rho C S * ts < tt := by
  have hK0 : 0 < K := by omega
  have hc : (0 : ℝ) < (K : ℝ) * ts := mul_pos (Nat.cast_pos.mpr hK0) hts
  set A := (1 / tt) • C - (1 / ts) • S with hA
  have hAh : A.IsHermitian := isHermitian_comb hC hS.1 _ _
  constructor
  · intro h
    by_contra hcon
    rcases lt_or_eq_of_le (not_lt.mp hcon) with hlt | heq
    · obtain ⟨l, U, hl, hU0, hU, he⟩ := (linMap_unstable_iff hK C S hC hS ts tt hts htt).mpr hlt
      exact absurd (h l U hU0 hU he) (not_lt.mpr hl.le)
    · have hd : 0 < d := by
        rcases Nat.eq_zero_or_pos d with rfl | hd
        · have h0 : rho C S = 0 := by
            unfold rho
            have : {r | ∃ v : Fin 0 → ℝ, v ≠ 0 ∧ r = (v ⬝ᵥ (C *ᵥ v)) / (v ⬝ᵥ (S *ᵥ v))} = ∅ := by
              ext r; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
              rintro ⟨v, hv, -⟩; exact hv (Subsingleton.elim v 0)
            rw [this, Real.sSup_empty]
          rw [h0, zero_mul] at heq
          exact absurd heq htt.ne'
        · exact hd
      obtain ⟨v0, hv0, hg⟩ := rho_attained hd C S hS
      have hrho : rho C S = tt / ts := by
        rw [eq_div_iff hts.ne']; exact heq.symm
      have hr0 : (v0 ⬝ᵥ (C *ᵥ v0)) / (v0 ⬝ᵥ (S *ᵥ v0)) = tt / ts := by
        rw [← hrho]; exact hg.csSup_eq.symm
      have hnp : ∀ v : Fin d → ℝ, v ⬝ᵥ (A *ᵥ v) ≤ 0 := by
        intro v
        by_contra hv
        have := (exists_pos_form_iff C S hS ts tt hts htt).mp ⟨v, not_le.mp hv⟩
        exact absurd (not_le.mp (fun hle : rho C S * ts ≤ tt => absurd this (not_lt.mpr hle))) (not_lt.mpr heq.ge)
      have hpsd : (-A).PosSemidef := by
        refine PosSemidef.of_dotProduct_mulVec_nonneg hAh.neg fun v => ?_
        simpa [neg_mulVec] using hnp v
      have hz : v0 ⬝ᵥ (A *ᵥ v0) = 0 := by
        have hp := form_pos hS hv0
        rw [div_eq_iff hp.ne'] at hr0
        rw [hA, sub_mulVec, smul_mulVec, smul_mulVec, dotProduct_sub, dotProduct_smul, dotProduct_smul,
          smul_eq_mul, smul_eq_mul, hr0]
        field_simp
        ring
      have hker : A *ᵥ v0 = 0 := by
        have h1 : (-A) *ᵥ v0 = 0 := hpsd.dotProduct_mulVec_zero_iff.mp (by simpa [neg_mulVec] using hz)
        simpa [neg_mulVec] using h1
      let u : Fin K → ℝ := fun k => if k = ⟨0, by omega⟩ then 1 else if k = ⟨1, by omega⟩ then -1 else 0
      have hu : ∑ k, u k = 0 := by
        have : u = fun k => (if k = ⟨0, by omega⟩ then (1 : ℝ) else 0) - (if k = ⟨1, by omega⟩ then 1 else 0) := by
          funext k
          by_cases h0 : k = ⟨0, by omega⟩
          · subst h0; simp [u, Fin.ext_iff]
          · simp only [u, if_neg h0]; split <;> simp
        rw [this, sum_sub_distrib]; simp
      let U : Fin K → Fin d → ℝ := fun k j => u k * v0 j
      have hU0 : U ≠ 0 := by
        obtain ⟨j, hj⟩ := Function.ne_iff.mp hv0
        intro h0
        have := congrFun (congrFun h0 ⟨0, by omega⟩) j
        simp [U, u] at this
        exact hj this
      have hU : centring K * Matrix.of U = Matrix.of U := by
        ext k j
        rw [centring_mul_apply hK0]
        simp only [U, Matrix.of_apply]
        rw [← sum_mul, hu]; ring
      have he : linMap K ts A U = (0 : ℝ) • U := by
        rw [linMap_eig_iff hK0 ts hts A U hU, mul_zero, zero_smul]
        ext k j
        have h1 := congrFun (row_mul_symm (Matrix.of U) A hAh k) j
        rw [h1]
        have h2 : (Matrix.of U) k = u k • v0 := rfl
        rw [h2, mulVec_smul, hker, smul_zero]
        rfl
      exact lt_irrefl _ (h 0 U hU0 hU he)
  · intro h l U hU0 hU he
    rw [linMap_eig_iff hK0 ts hts A U hU] at he
    by_contra hl
    obtain ⟨k, hk⟩ := Function.ne_iff.mp hU0
    have h1 := congrFun (row_mul_symm (Matrix.of U) A hAh k)
    have h2 : A *ᵥ U k = ((K : ℝ) * ts * l) • U k := by
      funext j
      have := h1 j
      rw [he] at this
      exact this.symm
    have hp := form_pos hS hk
    have h3 : 0 ≤ U k ⬝ᵥ (A *ᵥ U k) := by
      rw [h2, dotProduct_smul, smul_eq_mul]
      refine mul_nonneg (mul_nonneg hc.le (not_lt.mp hl)) ?_
      exact sum_nonneg fun j _ => mul_self_nonneg _
    rw [hA, sub_mulVec, smul_mulVec, smul_mulVec, dotProduct_sub, dotProduct_smul, dotProduct_smul,
      smul_eq_mul, smul_eq_mul] at h3
    have h4 : tt / ts ≤ (U k ⬝ᵥ (C *ᵥ U k)) / (U k ⬝ᵥ (S *ᵥ U k)) := by
      rw [le_div_iff₀ hp]
      have := mul_nonneg htt.le h3
      have e : tt * (1 / tt * (U k ⬝ᵥ C *ᵥ U k) - 1 / ts * (U k ⬝ᵥ S *ᵥ U k))
          = U k ⬝ᵥ C *ᵥ U k - tt / ts * (U k ⬝ᵥ S *ᵥ U k) := by
        field_simp
      linarith
    have h5 := le_trans h4 (le_rho C S hS (U k) hk)
    rw [div_le_iff₀ hts] at h5
    exact absurd h (not_lt.mpr h5)

/-- The derivative is symmetric on centred heads, so its spectrum there is real. -/
theorem linMap_symm (ts : ℝ) (A : Matrix (Fin d) (Fin d) ℝ) (hA : A.IsSymm) (U V : Fin K → Fin d → ℝ)
    (hU : centring K * Matrix.of U = Matrix.of U) (hV : centring K * Matrix.of V = Matrix.of V) :
    ∑ k, linMap K ts A U k ⬝ᵥ V k = ∑ k, U k ⬝ᵥ linMap K ts A V k := by
  have key : ∀ X : Fin K → Fin d → ℝ, centring K * Matrix.of X = Matrix.of X →
      ∀ k, linMap K ts A X k = (1 / ((K : ℝ) * ts)) • (X k ᵥ* A) := by
    intro X hX k
    unfold linMap
    rw [hX]; rfl
  refine sum_congr rfl fun k _ => ?_
  rw [key U hU, key V hV, smul_dotProduct, dotProduct_smul]
  congr 1
  rw [← dotProduct_mulVec, ← mulVec_transpose, hA.eq]

/-- **Threshold, instability.** The derivative of the head field at a uniform head has a positive eigenvalue
on centred heads iff `τ_t < ρ τ_s`, `ρ = sup vᵀCv / vᵀΣv`. -/
theorem uniform_unstable_iff [IsFiniteMeasure μ] (hK : 2 ≤ K) (z y : Ω → Fin d → ℝ)
    (hz : ∀ j, MemLp (fun ω => z ω j) 2 μ) (hy : ∀ j, MemLp (fun ω => y ω j) 2 μ)
    (hS : (moment μ z z).PosDef) (hC : (moment μ y z).IsSymm)
    (ts tt : ℝ) (hts : 0 < ts) (htt : 0 < tt)
    (W0 : Fin K → Fin d → ℝ) (hW : centring K * Matrix.of W0 = 0) :
    (∃ (l : ℝ) (U : Fin K → Fin d → ℝ), 0 < l ∧ U ≠ 0 ∧ centring K * Matrix.of U = Matrix.of U ∧
        fderiv ℝ (headField μ z y ts tt) W0 U = l • U)
      ↔ tt < rho (moment μ y z) (moment μ z z) * ts := by
  simp only [fderiv_headField z y hz hy ts tt W0 hW]
  exact linMap_unstable_iff hK _ _ hC hS ts tt hts htt

/-- **Threshold, stability.** All eigenvalues on centred heads are negative iff `ρ τ_s < τ_t`. -/
theorem uniform_stable_iff [IsFiniteMeasure μ] (hK : 2 ≤ K) (z y : Ω → Fin d → ℝ)
    (hz : ∀ j, MemLp (fun ω => z ω j) 2 μ) (hy : ∀ j, MemLp (fun ω => y ω j) 2 μ)
    (hS : (moment μ z z).PosDef) (hC : (moment μ y z).IsSymm)
    (ts tt : ℝ) (hts : 0 < ts) (htt : 0 < tt)
    (W0 : Fin K → Fin d → ℝ) (hW : centring K * Matrix.of W0 = 0) :
    (∀ (l : ℝ) (U : Fin K → Fin d → ℝ), U ≠ 0 → centring K * Matrix.of U = Matrix.of U →
        fderiv ℝ (headField μ z y ts tt) W0 U = l • U → l < 0)
      ↔ rho (moment μ y z) (moment μ z z) * ts < tt := by
  simp only [fderiv_headField z y hz hy ts tt W0 hW]
  exact linMap_stable_iff hK _ _ hC hS ts tt hts htt

/-! ## The gradient of the cross-entropy -/

/-- The cross-entropy `E[-∑_k q_k(y) log softmax(W z/τ_s)_k]`. -/
noncomputable def loss (μ : Measure Ω) (z y : Ω → Fin d → ℝ) (q : (Fin d → ℝ) → Fin K → ℝ) (ts : ℝ)
    (W : Fin K → Fin d → ℝ) : ℝ :=
  ∫ ω, -∑ k, q (y ω) k * Real.log (softmax (logits ts W (z ω)) k) ∂μ

theorem abs_log_softmax_le (x : Fin K → ℝ) (k : Fin K) :
    |Real.log (softmax x k)| ≤ Real.log K + 2 * ‖x‖ := by
  have hK : (0 : ℝ) < K := Nat.cast_pos.mpr k.pos
  have hx : ∀ j, |x j| ≤ ‖x‖ := fun j => norm_le_pi_norm x j
  have hsum : ∑ j, Real.exp (x j) ≤ K * Real.exp ‖x‖ := by
    have := sum_le_card_nsmul univ (fun j => Real.exp (x j)) (Real.exp ‖x‖)
      fun j _ => Real.exp_le_exp.mpr ((le_abs_self _).trans (hx j))
    simpa using this
  have h1 : Real.log (softmax x k) ≤ 0 := Real.log_nonpos (softmax_pos x k).le (softmax_le_one x k)
  have h2 : Real.log (∑ j, Real.exp (x j)) ≤ Real.log K + ‖x‖ := by
    refine (Real.log_le_log (sum_exp_pos x k) hsum).trans_eq ?_
    rw [Real.log_mul hK.ne' (Real.exp_pos _).ne', Real.log_exp]
  rw [abs_of_nonpos h1, softmax, Real.log_div (Real.exp_pos _).ne' (sum_exp_pos x k).ne', Real.log_exp]
  have := neg_le_of_abs_le (hx k)
  linarith

/-- **Gradient formula.** The derivative of the loss is the Frobenius pairing with
`(1/τ_s) E[(softmax(W z/τ_s) - q(y)) zᵀ]`. -/
theorem grad_formula [IsFiniteMeasure μ] (z y : Ω → Fin d → ℝ)
    (hz : ∀ j, Integrable (fun ω => z ω j) μ) (hy : AEMeasurable y μ)
    (q : (Fin d → ℝ) → Fin K → ℝ) (hq : Measurable q) (B : ℝ) (hqb : ∀ x k, |q x k| ≤ B)
    (hq1 : ∀ x, ∑ k, q x k = 1) (ts : ℝ) (W0 : Fin K → Fin d → ℝ) :
    ∃ D : (Fin K → Fin d → ℝ) →L[ℝ] ℝ, HasFDerivAt (loss μ z y q ts) D W0 ∧
      ∀ U, D U = ∑ k, ∑ j,
        ((1 / ts) * ∫ ω, (softmax (logits ts W0 (z ω)) k - q (y ω) k) * z ω j ∂μ) * U k j := by
  let F : (Fin K → Fin d → ℝ) → Ω → ℝ := fun W ω =>
    -∑ k, q (y ω) k * Real.log (softmax (logits ts W (z ω)) k)
  let F' : (Fin K → Fin d → ℝ) → Ω → ((Fin K → Fin d → ℝ) →L[ℝ] ℝ) := fun W ω =>
    (∑ k, (softmax (logits ts W (z ω)) k - q (y ω) k) • ContinuousLinearMap.proj k).comp (logitsCLM ts (z ω))
  have hF' : ∀ W ω U, F' W ω U
      = ∑ k, (softmax (logits ts W (z ω)) k - q (y ω) k) * logits ts U (z ω) k := by
    intro W ω U
    simp only [F', ContinuousLinearMap.comp_apply, ContinuousLinearMap.sum_apply,
      ContinuousLinearMap.smul_apply, ContinuousLinearMap.proj_apply, logitsCLM_apply, smul_eq_mul]
  have hzm := aesm_vec fun i => (hz i).aestronglyMeasurable
  have hqm : ∀ k, AEStronglyMeasurable (fun ω => q (y ω) k) μ := fun k =>
    ((measurable_pi_apply k).comp hq |>.comp_aemeasurable hy).aestronglyMeasurable
  have hsm : ∀ W k, AEStronglyMeasurable (fun ω => softmax (logits ts W (z ω)) k) μ := fun W k =>
    ((continuous_softmax (K := K) k).comp (continuous_logits (K := K) (d := d) ts W)).comp_aestronglyMeasurable hzm
  have hFm : ∀ W, AEStronglyMeasurable (F W) μ := by
    intro W
    have h := Finset.aestronglyMeasurable_fun_sum (μ := μ) univ fun k (_ : k ∈ univ) =>
      (hqm k).mul ((Real.measurable_log.comp_aemeasurable (hsm W k).aemeasurable).aestronglyMeasurable)
    exact h.neg
  have habs : Integrable (fun ω => ∑ j, |z ω j|) μ := integrable_finsetSum _ fun j _ => (hz j).abs
  have hFi : Integrable (F W0) μ := by
    refine Integrable.mono' (g := fun ω => ∑ _k : Fin K, B * (Real.log K + 2 * ((‖W0‖ / |ts|) * ∑ j, |z ω j|)))
      (integrable_finsetSum _ fun _ _ => ((integrable_const _).add ((habs.const_mul _).const_mul 2)).const_mul B)
      (hFm W0) (ae_of_all _ fun ω => ?_)
    simp only [F, norm_neg]
    refine (norm_sum_le _ _).trans (sum_le_sum fun k _ => ?_)
    rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
    refine mul_le_mul (hqb _ _) ((abs_log_softmax_le _ k).trans ?_) (abs_nonneg _)
      ((abs_nonneg _).trans (hqb (y ω) k))
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (norm_logits_le _ _ _) zero_le_two)
  have hF'm : AEStronglyMeasurable (F' W0) μ := by
    have h1 : AEStronglyMeasurable
        (fun ω => ∑ k, (softmax (logits ts W0 (z ω)) k - q (y ω) k) •
          ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin K => ℝ) k) μ :=
      Finset.aestronglyMeasurable_fun_sum _ fun k _ => ((hsm W0 k).sub (hqm k)).smul_const _
    have h2 : AEStronglyMeasurable (fun ω => logitsCLM (K := K) ts (z ω)) μ :=
      (by unfold logitsCLM; fun_prop : Continuous fun x : Fin d → ℝ => logitsCLM (K := K) ts x).comp_aestronglyMeasurable
        hzm
    exact (ContinuousLinearMap.compL ℝ (Fin K → Fin d → ℝ) (Fin K → ℝ) ℝ).aestronglyMeasurable_comp₂ h1 h2
  let bound : Ω → ℝ := fun ω => (∑ _k : Fin K, (1 + B) / |ts|) * ∑ j, |z ω j|
  have hbi : Integrable bound μ := habs.const_mul _
  have hb : ∀ W ω, ‖F' W ω‖ ≤ bound ω := by
    intro W ω
    have hB : ∀ k : Fin K, 0 ≤ 1 + B := fun k => by
      have := (abs_nonneg _).trans (hqb (y ω) k); linarith
    refine ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg
      (sum_nonneg fun k _ => div_nonneg (hB k) (abs_nonneg _)) (sum_nonneg fun _ _ => abs_nonneg _))
      fun U => ?_
    rw [hF']
    simp only [bound]
    rw [sum_mul, sum_mul]
    refine (norm_sum_le _ _).trans (sum_le_sum fun k _ => ?_)
    rw [norm_mul]
    have h1 : ‖softmax (logits ts W (z ω)) k - q (y ω) k‖ ≤ 1 + B :=
      (norm_sub_le _ _).trans (add_le_add (abs_softmax_le _ _) (hqb _ _))
    have h2 := (norm_le_pi_norm (logits ts U (z ω)) k).trans (norm_logits_le ts U (z ω))
    refine (mul_le_mul h1 h2 (norm_nonneg _) (hB k)).trans_eq ?_
    ring
  have hd : ∀ W ω, HasFDerivAt (fun W => F W ω) (F' W ω) W := by
    intro W ω
    have h1 : ∀ k, HasFDerivAt (fun W => Real.log (softmax (logits ts W (z ω)) k))
        ((logD (logits ts W (z ω)) k).comp (logitsCLM ts (z ω))) W := by
      intro k
      have h := (hasFDerivAt_softmax_logits ts (z ω) k W).log (softmax_pos _ k).ne'
      refine h.congr_fderiv ?_
      rw [ContinuousLinearMap.smul_comp, smul_smul, inv_mul_cancel₀ (softmax_pos _ k).ne', one_smul]
    have h2 := (HasFDerivAt.fun_sum (u := univ) fun k _ => (h1 k).const_mul (q (y ω) k)).neg
    refine h2.congr_fderiv ?_
    ext U : 1
    rw [hF']
    simp only [ContinuousLinearMap.neg_apply, ContinuousLinearMap.sum_apply, ContinuousLinearMap.smul_apply,
      ContinuousLinearMap.comp_apply, logitsCLM_apply, logD_apply, smul_eq_mul, mul_sub, sub_mul]
    rw [sum_sub_distrib, sum_sub_distrib, ← sum_mul, hq1, one_mul]
    ring
  have main := hasFDerivAt_integral_of_dominated_of_fderiv_le (𝕜 := ℝ) (μ := μ) (x₀ := W0) (s := Set.univ)
    (F := F) (F' := F') (bound := bound) Filter.univ_mem (Filter.Eventually.of_forall hFm) hFi hF'm
    (ae_of_all _ fun ω W _ => hb W ω) hbi (ae_of_all _ fun ω W _ => hd W ω)
  refine ⟨_, main, fun U => ?_⟩
  have hF'i : Integrable (F' W0) μ := hbi.mono' hF'm (ae_of_all _ fun ω => hb W0 ω)
  rw [ContinuousLinearMap.integral_apply hF'i]
  have hi : ∀ k j, Integrable (fun ω => (softmax (logits ts W0 (z ω)) k - q (y ω) k) * z ω j) μ := by
    intro k j
    refine (hz j).bdd_mul (c := 1 + B) ((hsm W0 k).sub (hqm k)) (ae_of_all _ fun ω => ?_)
    exact (norm_sub_le _ _).trans (add_le_add (abs_softmax_le _ _) (hqb _ _))
  have e : (fun ω => F' W0 ω U) = fun ω => ∑ k, ∑ j,
      ((1 / ts) * U k j) * ((softmax (logits ts W0 (z ω)) k - q (y ω) k) * z ω j) := by
    funext ω
    rw [hF']
    refine sum_congr rfl fun k _ => ?_
    simp only [logits]
    rw [Finset.sum_div, Finset.mul_sum]
    exact sum_congr rfl fun j _ => by ring
  rw [e, integral_finsetSum _ fun k _ => integrable_finsetSum _ fun j _ => (hi k j).const_mul _]
  refine sum_congr rfl fun k _ => ?_
  rw [integral_finsetSum _ fun j _ => (hi k j).const_mul _]
  refine sum_congr rfl fun j _ => ?_
  rw [integral_const_mul]; ring

/-! ## Centering -/

theorem moment_shift [IsProbabilityMeasure μ] (a b : Ω → Fin d → ℝ) (m n : Fin d → ℝ)
    (ha : ∀ j, MemLp (fun ω => a ω j) 2 μ) (hb : ∀ j, MemLp (fun ω => b ω j) 2 μ)
    (ha0 : ∀ j, ∫ ω, a ω j ∂μ = 0) (hb0 : ∀ j, ∫ ω, b ω j ∂μ = 0) :
    moment μ (fun ω => m + a ω) (fun ω => n + b ω) = moment μ a b + vecMulVec m n := by
  ext i j
  simp only [moment, Matrix.of_apply, Matrix.add_apply, vecMulVec_apply, Pi.add_apply]
  have h1 : Integrable (fun ω => a ω i * b ω j) μ := (ha i).integrable_mul (hb j)
  have h2 : Integrable (fun ω => a ω i * n j) μ := ((ha i).integrable one_le_two).mul_const _
  have h3 : Integrable (fun ω => m i * b ω j) μ := ((hb j).integrable one_le_two).const_mul _
  have e : (fun ω => (m i + a ω i) * (n j + b ω j))
      = fun ω => a ω i * b ω j + a ω i * n j + m i * b ω j + m i * n j := by
    funext ω; ring
  rw [e, integral_add, integral_add, integral_add, integral_mul_const, integral_const_mul, ha0, hb0]
  · simp
  · exact h1
  · exact h2
  · exact h1.add h2
  · exact h3
  · exact (h1.add h2).add h3
  · exact integrable_const _

theorem memLp_shift [IsFiniteMeasure μ] (a : Ω → Fin d → ℝ) (m : Fin d → ℝ)
    (ha : ∀ j, MemLp (fun ω => a ω j) 2 μ) : ∀ j, MemLp (fun ω => (m + a ω) j) 2 μ :=
  fun j => (memLp_const (m j)).add (ha j)

/-- The data of the centering statement: `z = m + ξ`, `z' = m + ξ'`, `E ξ = E ξ' = 0`, `Cov ξ = I`,
`E ξ' ξᵀ = R`. -/
structure Views (μ : Measure Ω) (ξ ξ' : Ω → Fin d → ℝ) (R : Matrix (Fin d) (Fin d) ℝ) : Prop where
  memLp : ∀ j, MemLp (fun ω => ξ ω j) 2 μ
  memLp' : ∀ j, MemLp (fun ω => ξ' ω j) 2 μ
  mean : ∀ j, ∫ ω, ξ ω j ∂μ = 0
  mean' : ∀ j, ∫ ω, ξ' ω j ∂μ = 0
  cov : moment μ ξ ξ = 1
  cross : moment μ ξ' ξ = R

/-- Second moments without centering (`I + m mᵀ`, `R + m mᵀ`) and with the centred teacher (`R`). -/
theorem moments_uncentred [IsProbabilityMeasure μ] {ξ ξ' : Ω → Fin d → ℝ} {R : Matrix (Fin d) (Fin d) ℝ}
    (h : Views μ ξ ξ' R) (m : Fin d → ℝ) :
    moment μ (fun ω => m + ξ ω) (fun ω => m + ξ ω) = 1 + vecMulVec m m ∧
    moment μ (fun ω => m + ξ' ω) (fun ω => m + ξ ω) = R + vecMulVec m m ∧
    moment μ ξ' (fun ω => m + ξ ω) = R := by
  refine ⟨?_, ?_, ?_⟩
  · rw [moment_shift ξ ξ m m h.memLp h.memLp h.mean h.mean, h.cov]
  · rw [moment_shift ξ' ξ m m h.memLp' h.memLp h.mean' h.mean, h.cross]
  · have := moment_shift ξ' ξ 0 m h.memLp' h.memLp h.mean' h.mean
    simp only [zero_add] at this
    rw [this, h.cross]
    ext i j; simp [vecMulVec_apply]

theorem posDef_one_add (m : Fin d → ℝ) : (1 + vecMulVec m m : Matrix (Fin d) (Fin d) ℝ).PosDef := by
  have : (vecMulVec m m).PosSemidef := by simpa using posSemidef_vecMulVec_self_star m
  exact PosDef.one.add_posSemidef this

theorem form_vecMulVec (m v : Fin d → ℝ) : v ⬝ᵥ (vecMulVec m m *ᵥ v) = (m ⬝ᵥ v) ^ 2 := by
  rw [vecMulVec_mulVec, dotProduct_smul]
  simp [dotProduct_comm v m, sq]

theorem isSymm_add_vecMulVec {R : Matrix (Fin d) (Fin d) ℝ} (hR : R.IsSymm) (m : Fin d → ℝ) :
    (R + vecMulVec m m).IsSymm :=
  hR.add (by unfold Matrix.IsSymm; rw [transpose_vecMulVec])

/-- **Without centering** the mean direction is unstable as soon as
`(mᵀRm/|m|² + |m|²)/(1 + |m|²) > τ_t/τ_s`: the derivative is positive on every centred head `u ⊗ m`, and it
has a positive eigenvalue on centred heads. -/
theorem mean_direction_unstable [IsProbabilityMeasure μ] (hK : 2 ≤ K) {ξ ξ' : Ω → Fin d → ℝ}
    {R : Matrix (Fin d) (Fin d) ℝ} (h : Views μ ξ ξ' R) (hR : R.IsSymm) (m : Fin d → ℝ)
    (ts tt : ℝ) (hts : 0 < ts) (htt : 0 < tt)
    (hm : tt / ts < ((m ⬝ᵥ (R *ᵥ m)) / (m ⬝ᵥ m) + m ⬝ᵥ m) / (1 + m ⬝ᵥ m))
    (W0 : Fin K → Fin d → ℝ) (hW : centring K * Matrix.of W0 = 0) :
    (∀ u : Fin K → ℝ, u ≠ 0 → ∑ k, u k = 0 →
      0 < ∑ k, fderiv ℝ (headField μ (fun ω => m + ξ ω) (fun ω => m + ξ' ω) ts tt) W0
          (fun k j => u k * m j) k ⬝ᵥ (fun j => u k * m j)) ∧
    ∃ (l : ℝ) (U : Fin K → Fin d → ℝ), 0 < l ∧ U ≠ 0 ∧ centring K * Matrix.of U = Matrix.of U ∧
      fderiv ℝ (headField μ (fun ω => m + ξ ω) (fun ω => m + ξ' ω) ts tt) W0 U = l • U := by
  have hK0 : 0 < K := by omega
  obtain ⟨e1, e2, -⟩ := moments_uncentred h m
  have hm0 : m ≠ 0 := by
    rintro rfl
    simp at hm
    exact absurd hm (not_lt.mpr (div_pos htt hts).le)
  have hmm : 0 < m ⬝ᵥ m := by
    have := form_pos (PosDef.one (n := Fin d) (R := ℝ)) hm0
    simpa using this
  have hz := memLp_shift ξ m h.memLp
  have hy := memLp_shift ξ' m h.memLp'
  set A := (1 / tt) • (R + vecMulVec m m) - (1 / ts) • (1 + vecMulVec m m : Matrix (Fin d) (Fin d) ℝ) with hA
  have hpos : 0 < m ⬝ᵥ (A *ᵥ m) := by
    rw [hA, threshold_form_iff _ _ tt ts htt hts, add_mulVec, add_mulVec, one_mulVec, dotProduct_add,
      dotProduct_add, form_vecMulVec]
    have h1 : ((m ⬝ᵥ (R *ᵥ m)) / (m ⬝ᵥ m) + m ⬝ᵥ m) / (1 + m ⬝ᵥ m)
        = (m ⬝ᵥ (R *ᵥ m) + (m ⬝ᵥ m) ^ 2) / (m ⬝ᵥ m + (m ⬝ᵥ m) ^ 2) := by
      field_simp
    rw [h1, lt_div_iff₀ (by positivity)] at hm
    exact hm
  have hD : ∀ U, fderiv ℝ (headField μ (fun ω => m + ξ ω) (fun ω => m + ξ' ω) ts tt) W0 U
      = linMap K ts A U := by
    intro U
    rw [fderiv_headField _ _ hz hy ts tt W0 hW, e1, e2]
  refine ⟨fun u hu hu0 => ?_, ?_⟩
  · simp only [hD]
    have hU : centring K * Matrix.of (fun k j => u k * m j) = Matrix.of (fun k j => u k * m j) := by
      ext k j
      rw [centring_mul_apply hK0]
      simp only [Matrix.of_apply]
      rw [← sum_mul, hu0]; ring
    have hAs : A.IsHermitian := isHermitian_comb (isSymm_add_vecMulVec hR m) (posDef_one_add m).1 _ _
    have e : ∀ k, linMap K ts A (fun k j => u k * m j) k = (1 / ((K : ℝ) * ts)) • u k • (A *ᵥ m) := by
      intro k
      have h1 := row_mul_symm (Matrix.of fun k j => u k * m j) A hAs k
      unfold linMap
      rw [hU]
      change (1 / ((K : ℝ) * ts)) • ((Matrix.of fun k j => u k * m j) * A) k = _
      rw [h1]
      congr 1
      change A *ᵥ (u k • m) = _
      exact mulVec_smul _ _ _
    have e2' : ∀ k, (fun j => u k * m j) = u k • m := fun k => rfl
    have e3 : ∀ k, linMap K ts A (fun k j => u k * m j) k ⬝ᵥ (fun j => u k * m j)
        = (u k * u k) * ((1 / ((K : ℝ) * ts)) * (m ⬝ᵥ (A *ᵥ m))) := by
      intro k
      rw [e, e2', smul_dotProduct, smul_dotProduct, dotProduct_smul, dotProduct_comm (A *ᵥ m)]
      simp only [smul_eq_mul]
      ring
    simp only [e3]
    obtain ⟨k0, hk0⟩ := Function.ne_iff.mp hu
    have hc : 0 < (1 / ((K : ℝ) * ts)) * (m ⬝ᵥ (A *ᵥ m)) :=
      mul_pos (one_div_pos.mpr (mul_pos (Nat.cast_pos.mpr hK0) hts)) hpos
    exact sum_pos' (fun k _ => mul_nonneg (mul_self_nonneg _) hc.le)
      ⟨k0, mem_univ _, mul_pos (mul_self_pos.mpr hk0) hc⟩
  · simp only [hD]
    refine (linMap_unstable_iff hK _ _ (isSymm_add_vecMulVec hR m) (posDef_one_add m) ts tt hts htt).mpr ?_
    exact (exists_pos_form_iff _ _ (posDef_one_add m) ts tt hts htt).mp ⟨m, hpos⟩

/-- **Centred teacher** (teacher logits minus their mean `W m`): the threshold is
`ρ̃ = λ_max` of the pencil `(R, I + m mᵀ)`. -/
theorem centred_teacher_threshold [IsProbabilityMeasure μ] (hK : 2 ≤ K) {ξ ξ' : Ω → Fin d → ℝ}
    {R : Matrix (Fin d) (Fin d) ℝ} (h : Views μ ξ ξ' R) (hR : R.IsSymm) (m : Fin d → ℝ)
    (ts tt : ℝ) (hts : 0 < ts) (htt : 0 < tt)
    (W0 : Fin K → Fin d → ℝ) (hW : centring K * Matrix.of W0 = 0) :
    ((∃ (l : ℝ) (U : Fin K → Fin d → ℝ), 0 < l ∧ U ≠ 0 ∧ centring K * Matrix.of U = Matrix.of U ∧
        fderiv ℝ (headField μ (fun ω => m + ξ ω) ξ' ts tt) W0 U = l • U)
      ↔ tt < rho R (1 + vecMulVec m m) * ts) ∧
    ((∀ (l : ℝ) (U : Fin K → Fin d → ℝ), U ≠ 0 → centring K * Matrix.of U = Matrix.of U →
        fderiv ℝ (headField μ (fun ω => m + ξ ω) ξ' ts tt) W0 U = l • U → l < 0)
      ↔ rho R (1 + vecMulVec m m) * ts < tt) := by
  obtain ⟨e1, -, e3⟩ := moments_uncentred h m
  have hz := memLp_shift ξ m h.memLp
  have hS : (moment μ (fun ω => m + ξ ω) (fun ω => m + ξ ω)).PosDef := e1 ▸ posDef_one_add m
  have hC : (moment μ ξ' (fun ω => m + ξ ω)).IsSymm := e3.symm ▸ hR
  have a := uniform_unstable_iff hK _ _ hz h.memLp' hS hC ts tt hts htt W0 hW
  have b := uniform_stable_iff hK _ _ hz h.memLp' hS hC ts tt hts htt W0 hW
  rw [e1, e3] at a b
  exact ⟨a, b⟩

/-- Comparison of the two thresholds when `ρ₁ = sup vᵀRv/|v|²` is nonnegative: `ρ̃₁ ≤ ρ₁`. -/
theorem pencil_le_of_nonneg (R : Matrix (Fin d) (Fin d) ℝ) (m : Fin d → ℝ) (h0 : 0 ≤ rho R 1) :
    rho R (1 + vecMulVec m m) ≤ rho R 1 := by
  refine Real.sSup_le ?_ h0
  rintro r ⟨v, hv, rfl⟩
  have h1 := form_pos (posDef_one_add m) hv
  have h2 := form_pos (PosDef.one (n := Fin d) (R := ℝ)) hv
  have h3 := le_rho R 1 PosDef.one v hv
  rw [div_le_iff₀ h2] at h3
  rw [div_le_iff₀ h1]
  refine h3.trans (mul_le_mul_of_nonneg_left ?_ h0)
  rw [add_mulVec, dotProduct_add, form_vecMulVec]
  exact le_add_of_nonneg_right (sq_nonneg _)

theorem rho_one_dim (a s : ℝ) :
    rho (d := 1) (Matrix.of fun _ _ => a) (Matrix.of fun _ _ => s) = a / s := by
  have : {r | ∃ v : Fin 1 → ℝ, v ≠ 0 ∧
      r = (v ⬝ᵥ ((Matrix.of fun _ _ => a) *ᵥ v)) / (v ⬝ᵥ ((Matrix.of fun _ _ => s) *ᵥ v))} = {a / s} := by
    have key : ∀ v : Fin 1 → ℝ, v ≠ 0 →
        (v ⬝ᵥ ((Matrix.of fun _ _ => a) *ᵥ v)) / (v ⬝ᵥ ((Matrix.of fun _ _ => s) *ᵥ v)) = a / s := by
      intro v hv
      have h0 : v 0 ≠ 0 := fun h => hv (funext fun i => by rw [Subsingleton.elim i 0]; exact h)
      simp only [dotProduct, mulVec, Fin.sum_univ_one, Matrix.of_apply]
      rw [mul_left_comm, mul_left_comm (v 0) s, mul_div_mul_right _ _ (mul_ne_zero h0 h0)]
    ext r
    constructor
    · rintro ⟨v, hv, rfl⟩; exact key v hv
    · intro hr
      have h1 : (fun _ : Fin 1 => (1 : ℝ)) ≠ 0 := fun h => one_ne_zero (congrFun h 0)
      exact ⟨_, h1, hr.trans (key _ h1).symm⟩
  unfold rho
  rw [this, csSup_singleton]

theorem one_eq_of : (1 : Matrix (Fin 1) (Fin 1) ℝ) = Matrix.of fun _ _ => 1 := by
  ext i j; rw [Subsingleton.elim i j]; simp

/-- The inequality `ρ̃₁ ≤ ρ₁` fails without `0 ≤ ρ₁`: for `d = 1`, `R = -1/2`, `m = 1` one has
`ρ₁ = -1/2` and `ρ̃₁ = -1/4`. -/
theorem pencil_le_fails :
    ∃ (R : Matrix (Fin 1) (Fin 1) ℝ) (m : Fin 1 → ℝ),
      R.IsSymm ∧ rho R 1 = -1/2 ∧ rho R (1 + vecMulVec m m) = -1/4 ∧
      ¬ rho R (1 + vecMulVec m m) ≤ rho R 1 := by
  refine ⟨Matrix.of fun _ _ => -1/2, fun _ => 1, Matrix.IsSymm.ext fun _ _ => rfl, ?_⟩
  have h2 : (1 + vecMulVec (fun _ : Fin 1 => (1 : ℝ)) (fun _ => 1)) = Matrix.of fun _ _ : Fin 1 => (2 : ℝ) := by
    ext i j
    rw [Subsingleton.elim i 0, Subsingleton.elim j 0]
    norm_num [vecMulVec_apply]
  rw [h2, one_eq_of, rho_one_dim, rho_one_dim]
  norm_num

/-! ## Instances -/

/-- For `K = 1` there is no nonzero centred head, so the instability criterion needs `K ≥ 2`. -/
theorem no_centred_head_one (U : Fin 1 → Fin d → ℝ) (hU : centring 1 * Matrix.of U = Matrix.of U) : U = 0 := by
  funext k j
  have h := congrFun (congrFun hU k) j
  rw [centring_mul_apply one_pos] at h
  simp [Subsingleton.elim k 0] at h
  simpa [Subsingleton.elim k 0] using h.symm

/-- The uniform two-point space. -/
noncomputable def coin : Measure Bool := (2⁻¹ : ENNReal) • (Measure.dirac true + Measure.dirac false)

instance : IsProbabilityMeasure coin := by
  constructor
  simp only [coin, Measure.smul_apply, Measure.add_apply, measure_univ, smul_eq_mul]
  rw [one_add_one_eq_two, ENNReal.inv_mul_cancel two_ne_zero (by simp)]

theorem integral_coin (f : Bool → ℝ) : ∫ b, f b ∂coin = (f true + f false) / 2 := by
  rw [coin, integral_smul_measure, integral_add_measure Integrable.of_finite Integrable.of_finite,
    integral_dirac, integral_dirac]
  simp
  ring

/-- The view `±1`, scaled by `c`. -/
def sign1 (c : ℝ) : Bool → Fin 1 → ℝ := fun b _ => if b then c else -c

theorem views_coin (c : ℝ) : Views coin (sign1 1) (sign1 c) (Matrix.of fun _ _ => c) where
  memLp _ := MemLp.of_discrete
  memLp' _ := MemLp.of_discrete
  mean _ := by rw [integral_coin]; simp [sign1]
  mean' _ := by rw [integral_coin]; simp [sign1]
  cov := by
    ext i j
    rw [Subsingleton.elim i 0, Subsingleton.elim j 0]
    simp [moment, integral_coin, sign1]
  cross := by
    ext i j
    simp only [moment, Matrix.of_apply]
    rw [integral_coin]
    simp [sign1]

/-- Non-vacuity of the threshold: on the coin with `z = ±1`, `y = z/2`, `τ_s = 1`, `K = 2` (so `ρ = 1/2`)
the uniform head is unstable at `τ_t = 1/4` and not unstable at `τ_t = 1`. -/
theorem threshold_instance :
    (∃ (l : ℝ) (U : Fin 2 → Fin 1 → ℝ), 0 < l ∧ U ≠ 0 ∧ centring 2 * Matrix.of U = Matrix.of U ∧
        fderiv ℝ (headField coin (sign1 1) (sign1 (1/2)) 1 (1/4)) 0 U = l • U) ∧
    ¬ (∃ (l : ℝ) (U : Fin 2 → Fin 1 → ℝ), 0 < l ∧ U ≠ 0 ∧ centring 2 * Matrix.of U = Matrix.of U ∧
        fderiv ℝ (headField coin (sign1 1) (sign1 (1/2)) 1 1) 0 U = l • U) := by
  have h := views_coin (1/2)
  have hS : (moment coin (sign1 1) (sign1 1)).PosDef := by rw [h.cov]; exact PosDef.one
  have hC : (moment coin (sign1 (1/2)) (sign1 1)).IsSymm := by
    rw [h.cross]; exact Matrix.IsSymm.ext fun _ _ => rfl
  have hr : rho (moment coin (sign1 (1/2)) (sign1 1)) (moment coin (sign1 1) (sign1 1)) = 1/2 := by
    rw [h.cross, h.cov, one_eq_of, rho_one_dim, div_one]
  have h0 : centring 2 * Matrix.of (0 : Fin 2 → Fin 1 → ℝ) = 0 := Matrix.mul_zero _
  constructor
  · rw [uniform_unstable_iff le_rfl _ _ h.memLp h.memLp' hS hC 1 (1/4) one_pos (by norm_num) 0 h0, hr]
    norm_num
  · rw [uniform_unstable_iff le_rfl _ _ h.memLp h.memLp' hS hC 1 1 one_pos one_pos 0 h0, hr]
    norm_num

/-- Non-vacuity of the gradient formula: with `z = y = ±1` and the target `q = (1[y > 0], 1[y ≤ 0])`, which is
measurable, bounded by `1` and sums to `1`, the gradient entry `E[(softmax(0) - q(y))_0 z]` equals `-1/2`. -/
theorem grad_instance :
    let q : (Fin 1 → ℝ) → Fin 2 → ℝ := fun x => if 0 < x 0 then ![1, 0] else ![0, 1]
    Measurable q ∧ (∀ x k, |q x k| ≤ 1) ∧ (∀ x, ∑ k, q x k = 1) ∧
      (1 / (1 : ℝ)) * ∫ b, (softmax (logits 1 (0 : Fin 2 → Fin 1 → ℝ) (sign1 1 b)) 0 - q (sign1 1 b) 0)
        * sign1 1 b 0 ∂coin = -1/2 := by
  intro q
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact Measurable.ite (measurableSet_lt measurable_const (measurable_pi_apply 0))
      measurable_const measurable_const
  · intro x k; simp only [q]; split <;> fin_cases k <;> simp
  · intro x; simp only [q]; split <;> simp
  · have h : ∀ x : Fin 1 → ℝ, logits 1 (0 : Fin 2 → Fin 1 → ℝ) x = fun _ => 0 := by
      intro x; funext k; simp [logits]
    rw [integral_coin]
    simp only [h, softmax_const, q, sign1]
    norm_num

/-- Non-vacuity of the centering statements: `m = 1`, `R = 0`, `τ_s = 1`, `τ_t = 1/4` satisfies the
hypotheses of `mean_direction_unstable`, while the centred threshold `ρ̃ = 0` gives stability. -/
theorem centering_instance :
    Views coin (sign1 1) (sign1 0) (Matrix.of fun _ _ => (0 : ℝ)) ∧
    ((1/4 : ℝ) / 1 < (((fun _ : Fin 1 => (1 : ℝ)) ⬝ᵥ ((Matrix.of fun _ _ => (0 : ℝ) : Matrix (Fin 1) (Fin 1) ℝ) *ᵥ fun _ => 1))
        / ((fun _ : Fin 1 => (1 : ℝ)) ⬝ᵥ fun _ => 1) + ((fun _ : Fin 1 => (1 : ℝ)) ⬝ᵥ fun _ => 1))
        / (1 + ((fun _ : Fin 1 => (1 : ℝ)) ⬝ᵥ fun _ => 1))) ∧
    rho (d := 1) (Matrix.of fun _ _ => 0) (1 + vecMulVec (fun _ => 1) (fun _ => 1)) * 1 < 1/4 := by
  refine ⟨views_coin 0, ?_, ?_⟩
  · norm_num [dotProduct, mulVec]
  · have h2 : (1 + vecMulVec (fun _ : Fin 1 => (1 : ℝ)) (fun _ => 1)) = Matrix.of fun _ _ : Fin 1 => (2 : ℝ) := by
      ext i j
      rw [Subsingleton.elim i 0, Subsingleton.elim j 0]
      norm_num [vecMulVec_apply]
    rw [h2, rho_one_dim]
    norm_num

end DinoTemp.Lin
