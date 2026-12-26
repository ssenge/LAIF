import LVUnique.SplitValue

/-!
# Averages over the right side

The linear substitution `b = M x` for `M = 1 - K G`, averaged over right sides `b` in a small cube with corner at the vector of ones.
-/

namespace LVUnique

open Matrix MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology

noncomputable section

/-- The integral over positive `x` of a weight times the density of `(1 - K G) x` at `b` times the conditional mean of the negative part
of the determinant. -/
def psi {k : ℕ} (K : ℝ) (S : ℕ) (w : (Fin k → ℝ) → ℝ≥0∞) (b : Fin k → ℝ) : ℝ≥0∞ :=
  ∫⁻ x in {x | ∀ i, 0 < x i}, w x * (dens K S x b * condDet K S x b)

namespace MomentProof

open SplitProof

variable {k S : ℕ} {K ε δ : ℝ} {α : Type} [MeasurableSpace α] {w : (Fin k → ℝ) → ℝ≥0∞} {B : ℝ≥0∞}

lemma lin_cov {M : Matrix (Fin k) (Fin k) ℝ} (hM : M.det ≠ 0) (c : Fin k → ℝ)
    {f : (Fin k → ℝ) → ℝ≥0∞} (hf : Measurable f) :
    ENNReal.ofReal |M.det| * ∫⁻ x, f (M *ᵥ x + c) = ∫⁻ b, f b := by
  have hm : Measurable fun b => f (b + c) := hf.comp (measurable_id.add_const c)
  have hl : Measurable (toLin' M) := (LinearMap.continuous_of_finiteDimensional _).measurable
  have h := lintegral_map (μ := volume) hm hl
  rw [Real.map_matrix_volume_pi_eq_smul_volume_pi hM, lintegral_smul_measure,
    lintegral_add_right_eq_self f c] at h
  simp only [toLin'_apply] at h
  rw [← h, smul_eq_mul, ← mul_assoc, ← ENNReal.ofReal_mul (abs_nonneg _), ← abs_mul, mul_inv_cancel₀ hM,
    abs_one, ENNReal.ofReal_one, one_mul]

abbrev mat (K : ℝ) (G : Fin k → Fin k → ℝ) : Matrix (Fin k) (Fin k) ℝ := 1 - K • Matrix.of G

lemma inv_meas {f : α → Matrix (Fin k) (Fin k) ℝ} (hf : ∀ i j, Measurable fun a => f a i j)
    {b : α → Fin k → ℝ} (hb : Measurable b) : Measurable fun a => (f a)⁻¹ *ᵥ b a := by
  refine meas_mulVec (fun i j => ?_) hb
  simp only [Matrix.inv_def, Ring.inverse_eq_inv, Matrix.smul_apply, smul_eq_mul, adjugate_apply]
  refine (meas_det hf).inv.mul (meas_det fun l m => ?_)
  by_cases h : l = j
  · subst h
    simp only [updateRow_self]
    exact measurable_const
  · simp only [updateRow_ne h]
    exact hf l m

/-- The set of right sides `b` and matrices with negative determinant and positive solution. -/
def good (K : ℝ) : Set ((Fin k → Fin k → ℝ) × (Fin k → ℝ)) :=
  {p | (mat K p.1).det < 0 ∧ ∀ i, 0 < ((mat K p.1)⁻¹ *ᵥ p.2) i}

/-- The weight of the solution with right side `b`. -/
def H (K : ℝ) (w : (Fin k → ℝ) → ℝ≥0∞) : (Fin k → Fin k → ℝ) × (Fin k → ℝ) → ℝ≥0∞ :=
  (good K).indicator fun p => w ((mat K p.1)⁻¹ *ᵥ p.2)

lemma sol_meas (K : ℝ) : Measurable fun p : (Fin k → Fin k → ℝ) × (Fin k → ℝ) => (mat K p.1)⁻¹ *ᵥ p.2 :=
  inv_meas (fun i j => (mat_meas K i j).comp measurable_fst) measurable_snd

lemma good_meas (K : ℝ) : MeasurableSet (good (k := k) K) := by
  have h1 : Measurable fun p : (Fin k → Fin k → ℝ) × (Fin k → ℝ) => (mat K p.1).det :=
    meas_det fun i j => (mat_meas K i j).comp measurable_fst
  have h2 : good (k := k) K = {p | (mat K p.1).det < 0} ∩ ⋂ i, {p | 0 < ((mat K p.1)⁻¹ *ᵥ p.2) i} := by
    ext p
    simp [good]
  rw [h2]
  exact (measurableSet_lt h1 measurable_const).inter
    (MeasurableSet.iInter fun i => measurableSet_lt measurable_const ((measurable_pi_apply i).comp (sol_meas K)))

lemma H_meas (K : ℝ) (hw : Measurable w) : Measurable (H K w) :=
  (hw.comp (sol_meas K)).indicator (good_meas K)

/-- The unit cube. -/
def cube (k : ℕ) : Set (Fin k → ℝ) := Icc 0 1

lemma cube_meas : MeasurableSet (cube k) := measurableSet_Icc

lemma cube_vol : volume (cube k) = 1 := by
  rw [cube, Real.volume_Icc_pi]
  simp

/-- The uniform density on the cube with corner `1` and side `ε`. -/
def bump (k : ℕ) (ε : ℝ) (b : Fin k → ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal |(ε⁻¹ • (1 : Matrix (Fin k) (Fin k) ℝ)).det| *
    (cube k).indicator 1 ((ε⁻¹ • (1 : Matrix (Fin k) (Fin k) ℝ)) *ᵥ b + (-ε⁻¹) • 1)

lemma scale_det (hε : 0 < ε) : (ε⁻¹ • (1 : Matrix (Fin k) (Fin k) ℝ)).det ≠ 0 := by
  rw [det_smul, det_one, mul_one]
  positivity

lemma bump_meas : Measurable (bump k ε) := by
  refine Measurable.const_mul ?_ _
  have h : Continuous fun b : Fin k → ℝ => (ε⁻¹ • (1 : Matrix (Fin k) (Fin k) ℝ)) *ᵥ b + (-ε⁻¹) • 1 :=
    (Continuous.matrix_mulVec continuous_const continuous_id).add continuous_const
  exact (measurable_one.indicator cube_meas).comp h.measurable

lemma bump_mass (hε : 0 < ε) : ∫⁻ b, bump k ε b = 1 := by
  have hc : Measurable ((cube k).indicator (1 : (Fin k → ℝ) → ℝ≥0∞)) := measurable_one.indicator cube_meas
  have h : Continuous fun b : Fin k → ℝ => (ε⁻¹ • (1 : Matrix (Fin k) (Fin k) ℝ)) *ᵥ b + (-ε⁻¹) • 1 :=
    (Continuous.matrix_mulVec continuous_const continuous_id).add continuous_const
  have hh : Measurable fun b : Fin k → ℝ => (cube k).indicator (1 : (Fin k → ℝ) → ℝ≥0∞)
      ((ε⁻¹ • (1 : Matrix (Fin k) (Fin k) ℝ)) *ᵥ b + (-ε⁻¹) • 1) := hc.comp h.measurable
  unfold bump
  rw [lintegral_const_mul _ hh, lin_cov (scale_det hε) _ hc, lintegral_indicator_one cube_meas,
    cube_vol]

lemma bump_support (hε : 0 < ε) (hd : ε ≤ δ) {b : Fin k → ℝ} (hb : bump k ε b ≠ 0) (i : Fin k) :
    b i ∈ Icc 1 (1 + δ) := by
  have h : (ε⁻¹ • (1 : Matrix (Fin k) (Fin k) ℝ)) *ᵥ b + (-ε⁻¹) • 1 ∈ cube k := by
    by_contra hn
    exact hb (by rw [bump, indicator_of_notMem hn, mul_zero])
  have h0 := h.1 i
  have h1 := h.2 i
  simp only [smul_mulVec, one_mulVec, Pi.add_apply, Pi.smul_apply, Pi.one_apply, Pi.zero_apply, smul_eq_mul,
    mul_one] at h0 h1
  have he : ε⁻¹ * b i + -ε⁻¹ = (b i - 1) / ε := by ring
  rw [he] at h0 h1
  rw [le_div_iff₀ hε] at h0
  rw [div_le_iff₀ hε] at h1
  constructor <;> linarith

/-- The linear substitution `1 + ε z = M x` for one matrix. -/
lemma average_one (hε : 0 < ε) (hw : Measurable w) (G : Fin k → Fin k → ℝ) :
    ∫⁻ z in cube k, H K w (G, 1 + ε • z) =
      ∫⁻ x in {x | ∀ i, 0 < x i}, w x * (bump k ε (mat K G *ᵥ x) * ENNReal.ofReal (-(mat K G).det)) := by
  by_cases hd : (mat K G).det < 0
  · have hf : Measurable fun z : Fin k → ℝ => (cube k).indicator 1 z * H K w (G, 1 + ε • z) :=
      (measurable_one.indicator cube_meas).mul
        ((H_meas K hw).comp (measurable_const.prodMk (measurable_const.add (measurable_id.const_smul ε))))
    have hdet : (ε⁻¹ • mat K G).det = (ε⁻¹ • (1 : Matrix (Fin k) (Fin k) ℝ)).det * (mat K G).det := by
      rw [← det_mul, smul_mul_assoc, one_mul]
    have hne : (ε⁻¹ • mat K G).det ≠ 0 := by
      rw [hdet]
      exact mul_ne_zero (scale_det hε) hd.ne
    have hpos : MeasurableSet {x : Fin k → ℝ | ∀ i, 0 < x i} := by
      rw [show {x : Fin k → ℝ | ∀ i, 0 < x i} = ⋂ i, {x | 0 < x i} by ext; simp]
      exact MeasurableSet.iInter fun i => measurableSet_lt measurable_const (measurable_pi_apply i)
    have h := lin_cov hne ((-ε⁻¹) • 1) hf
    have hl : ∫⁻ z in cube k, H K w (G, 1 + ε • z) =
        ∫⁻ z, (cube k).indicator 1 z * H K w (G, 1 + ε • z) := by
      rw [← lintegral_indicator cube_meas]
      refine lintegral_congr fun z => ?_
      by_cases hz : z ∈ cube k <;> simp [hz]
    rw [hl, ← h, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ← lintegral_indicator hpos]
    refine lintegral_congr fun x => ?_
    have h1 : (ε⁻¹ • mat K G) *ᵥ x + (-ε⁻¹) • 1 =
        (ε⁻¹ • (1 : Matrix (Fin k) (Fin k) ℝ)) *ᵥ (mat K G *ᵥ x) + (-ε⁻¹) • 1 := by
      rw [smul_mulVec, smul_mulVec, one_mulVec]
    have h2 : 1 + ε • ((ε⁻¹ • mat K G) *ᵥ x + (-ε⁻¹) • 1) = mat K G *ᵥ x := by
      rw [smul_mulVec, smul_add, smul_smul, smul_smul, mul_inv_cancel₀ hε.ne', one_smul, mul_neg,
        mul_inv_cancel₀ hε.ne', neg_smul, one_smul]
      abel
    have h3 : (mat K G)⁻¹ *ᵥ (mat K G *ᵥ x) = x := by
      rw [mulVec_mulVec, nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hd.ne), one_mulVec]
    rw [h2, h1, hdet, abs_mul, ENNReal.ofReal_mul (abs_nonneg _), abs_of_neg hd]
    by_cases hx : ∀ i, 0 < x i
    · have hg : (G, mat K G *ᵥ x) ∈ good K := ⟨hd, by simpa only [h3] using hx⟩
      rw [indicator_of_mem (show x ∈ {x : Fin k → ℝ | ∀ i, 0 < x i} from hx), H, indicator_of_mem hg]
      simp only [h3, bump]
      ring
    · have hg : (G, mat K G *ᵥ x) ∉ good K := fun hn => hx (by simpa only [h3] using hn.2)
      rw [indicator_of_notMem (show x ∉ {x : Fin k → ℝ | ∀ i, 0 < x i} from hx), H, indicator_of_notMem hg]
      simp
  · have h1 (z : Fin k → ℝ) : H K w (G, 1 + ε • z) = 0 :=
      indicator_of_notMem (show (G, 1 + ε • z) ∉ good K from fun h => hd h.1) _
    have h2 : ENNReal.ofReal (-(mat K G).det) = 0 :=
      ENNReal.ofReal_of_nonpos (by linarith [not_lt.mp hd])
    simp [h1, h2]

lemma pos_meas : MeasurableSet {x : Fin k → ℝ | ∀ i, 0 < x i} := by
  rw [show {x : Fin k → ℝ | ∀ i, 0 < x i} = ⋂ i, {x | 0 < x i} by ext; simp]
  exact MeasurableSet.iInter fun i => measurableSet_lt measurable_const (measurable_pi_apply i)

/-- The integrand after the linear substitution. -/
def kern (K ε : ℝ) (w : (Fin k → ℝ) → ℝ≥0∞) (x : Fin k → ℝ) (G : Fin k → Fin k → ℝ) : ℝ≥0∞ :=
  w x * (bump k ε (mat K G *ᵥ x) * ENNReal.ofReal (-(mat K G).det))

/-- The integrand after averaging over the matrix. -/
def post (K : ℝ) (S : ℕ) (ε : ℝ) (w : (Fin k → ℝ) → ℝ≥0∞) (x b : Fin k → ℝ) : ℝ≥0∞ :=
  bump k ε b * (w x * (dens K S x b * condDet K S x b))

lemma kern_core_meas (K ε : ℝ) : Measurable fun p : (Fin k → Fin k → ℝ) × (Fin k → ℝ) =>
    bump k ε (mat K p.1 *ᵥ p.2) * ENNReal.ofReal (-(mat K p.1).det) :=
  (bump_meas.comp (meas_mulVec (fun i j => (mat_meas K i j).comp measurable_fst) measurable_snd)).mul
    (meas_det fun i j => (mat_meas K i j).comp measurable_fst).neg.ennreal_ofReal

lemma kern_meas (K ε : ℝ) (hw : Measurable w) :
    Measurable fun p : (Fin k → Fin k → ℝ) × (Fin k → ℝ) => kern K ε w p.2 p.1 :=
  (hw.comp measurable_snd).mul (kern_core_meas K ε)

lemma prod_meas (K : ℝ) (S : ℕ) :
    Measurable fun p : (Fin k → ℝ) × (Fin k → ℝ) => dens K S p.1 p.2 * condDet K S p.1 p.2 :=
  (dens_meas K S).mul (condDet_meas K S)

lemma post_meas (K : ℝ) (S : ℕ) (ε : ℝ) (hw : Measurable w) :
    Measurable fun p : (Fin k → ℝ) × (Fin k → ℝ) => post K S ε w p.1 p.2 :=
  (bump_meas.comp measurable_snd).mul ((hw.comp measurable_fst).mul (prod_meas K S))

lemma fixed_x (hS : 0 < S) (hK : 0 < K) {x : Fin k → ℝ} (hx : 0 < x ⬝ᵥ x) :
    ∫⁻ G, kern K ε w x G ∂DetProof.law k S = ∫⁻ b, post K S ε w x b := by
  have h1 : Measurable fun G : Fin k → Fin k → ℝ =>
      bump k ε (mat K G *ᵥ x) * ENNReal.ofReal (-(mat K G).det) := by
    have h := (kern_core_meas (k := k) K ε).comp (measurable_prodMk_right (y := x))
    simpa only [Function.comp_def] using h
  have h2 : Measurable fun b : Fin k → ℝ => bump k ε b * (dens K S x b * condDet K S x b) := by
    have h := (prod_meas (k := k) K S).comp (measurable_prodMk_left (x := x))
    simp only [Function.comp_def] at h
    exact bump_meas.mul h
  have h3 := split_value hS hK hx (bump_meas (k := k) (ε := ε))
  unfold kern post
  rw [lintegral_const_mul (w x) h1]
  refine (congrArg (fun t => w x * t) h3).trans ?_
  try dsimp only
  rw [← lintegral_const_mul (w x) h2]
  exact lintegral_congr fun b => mul_left_comm _ _ _

lemma swap_one (K ε : ℝ) (S : ℕ) (hw : Measurable w) :
    ∫⁻ G, (∫⁻ x in {x | ∀ i, 0 < x i}, kern K ε w x G) ∂DetProof.law k S =
      ∫⁻ x in {x | ∀ i, 0 < x i}, (∫⁻ G, kern K ε w x G ∂DetProof.law k S) :=
  lintegral_lintegral_swap (f := fun G x => kern K ε w x G) (kern_meas K ε hw).aemeasurable

lemma swap_two (K ε : ℝ) (S : ℕ) (hw : Measurable w) :
    ∫⁻ x in {x | ∀ i, 0 < x i}, (∫⁻ b, post K S ε w x b) =
      ∫⁻ b, (∫⁻ x in {x | ∀ i, 0 < x i}, post K S ε w x b) :=
  lintegral_lintegral_swap (f := fun x b => post K S ε w x b) (post_meas K S ε hw).aemeasurable

lemma post_int (K ε : ℝ) (S : ℕ) (hw : Measurable w) (b : Fin k → ℝ) :
    ∫⁻ x in {x | ∀ i, 0 < x i}, post K S ε w x b = bump k ε b * psi K S w b := by
  have h : Measurable fun x : Fin k → ℝ => w x * (dens K S x b * condDet K S x b) := by
    have h := (prod_meas (k := k) K S).comp (measurable_prodMk_right (y := b))
    simp only [Function.comp_def] at h
    exact hw.mul h
  unfold post psi
  exact lintegral_const_mul (bump k ε b) h

/-- The average over right sides in a small cube is an average of `psi`. -/
lemma average (hS : 0 < S) (hK : 0 < K) (hk : 0 < k) (hε : 0 < ε) (hd : ε ≤ δ) (hw : Measurable w)
    (h : ∀ b : Fin k → ℝ, (∀ i, b i ∈ Icc 1 (1 + δ)) → psi K S w b ≤ B) :
    ∫⁻ G, (∫⁻ z in cube k, H K w (G, 1 + ε • z)) ∂DetProof.law k S ≤ B := by
  have h1 : ∫⁻ G, (∫⁻ z in cube k, H K w (G, 1 + ε • z)) ∂DetProof.law k S =
      ∫⁻ G, (∫⁻ x in {x | ∀ i, 0 < x i}, kern K ε w x G) ∂DetProof.law k S :=
    lintegral_congr fun G => average_one hε hw G
  have h2 : ∫⁻ x in {x | ∀ i, 0 < x i}, (∫⁻ G, kern K ε w x G ∂DetProof.law k S) =
      ∫⁻ x in {x | ∀ i, 0 < x i}, (∫⁻ b, post K S ε w x b) :=
    setLIntegral_congr_fun pos_meas fun x hx => fixed_x hS hK (dot_pos hk hx)
  have h3 : ∫⁻ b, (∫⁻ x in {x | ∀ i, 0 < x i}, post K S ε w x b) ≤ ∫⁻ b, bump k ε b * B := by
    refine lintegral_mono fun b => ?_
    dsimp only
    rw [post_int K ε S hw b]
    by_cases h0 : bump k ε b = 0
    · simp [h0]
    · exact mul_le_mul_right (h b (bump_support hε hd h0)) _
  rw [h1, swap_one K ε S hw, h2, swap_two K ε S hw]
  refine h3.trans ?_
  rw [lintegral_mul_const _ bump_meas, bump_mass hε, one_mul]

/-- The weight of the solution is lower semicontinuous in the right side. -/
lemma lower (hwc : ContinuousOn w {x | ∀ i, 0 < x i}) (G : Fin k → Fin k → ℝ) {b : ℕ → Fin k → ℝ}
    {b0 : Fin k → ℝ} (hb : Tendsto b atTop (𝓝 b0)) :
    H K w (G, b0) ≤ liminf (fun n => H K w (G, b n)) atTop := by
  by_cases hg : (G, b0) ∈ good K
  · have hc : Continuous fun b : Fin k → ℝ => (mat K G)⁻¹ *ᵥ b :=
      Continuous.matrix_mulVec continuous_const continuous_id
    have ht : Tendsto (fun n => (mat K G)⁻¹ *ᵥ b n) atTop (𝓝 ((mat K G)⁻¹ *ᵥ b0)) :=
      (hc.tendsto b0).comp hb
    have ho : IsOpen {x : Fin k → ℝ | ∀ i, 0 < x i} := by
      rw [show {x : Fin k → ℝ | ∀ i, 0 < x i} = ⋂ i, {x | 0 < x i} by ext; simp]
      exact isOpen_iInter_of_finite fun i => isOpen_lt continuous_const (continuous_apply i)
    have hm : {x : Fin k → ℝ | ∀ i, 0 < x i} ∈ 𝓝 ((mat K G)⁻¹ *ᵥ b0) := ho.mem_nhds hg.2
    have hw : Tendsto (fun n => w ((mat K G)⁻¹ *ᵥ b n)) atTop (𝓝 (w ((mat K G)⁻¹ *ᵥ b0))) :=
      ((hwc.continuousAt hm).tendsto).comp ht
    have he : (fun n => w ((mat K G)⁻¹ *ᵥ b n)) =ᶠ[atTop] fun n => H K w (G, b n) := by
      filter_upwards [ht.eventually hm] with n hn
      rw [H, indicator_of_mem (show (G, b n) ∈ good K from ⟨hg.1, hn⟩)]
    rw [(hw.congr' he).liminf_eq, H, indicator_of_mem hg]
  · rw [H, indicator_of_notMem hg]
    exact bot_le

end MomentProof

end

end LVUnique
