import Mathlib
import MlweA
import MlweJ
import MlweK
/-!
# Lemmas 2, 3 and 8 in the lattice setting

**Setting.**  The coefficient space of `R = ℤ[x]/(x^N + 1)`, `N = 2M`, is `ℝ^N = EuclideanSpace ℝ (Fin N)`
and `R` is the lattice `ℤ^N` (`Zlat`).  Multiplication by `x` is the negacyclic shift `xmul`, a linear
isometry of order `2N` that maps `ℤ^N` onto itself (`xmul_mem_iff`), so it is a lattice automorphism.
The discrete Gaussian mass `dgm L s` of a lattice `L` is invariant under every lattice automorphism
that is an isometry (`dgm_map`).

**Slot noise.**  `Zs M` holds the standard Gaussian coordinates of the `M` slot planes.  The noise
`e = Σ_j (r_j/√(2π)) (z_{j,0} ψ_{j,0} + z_{j,1} ψ_{j,1})` of rates `r`, with `ψ_{j,b}` the slot vectors
of angle `θ_j = π(2j+1)/N` in the power basis, has the coordinate law `N(0, w²/(2π))`, `w² = (2/N) Σ_j r_j²`
(`ecoef_law`), independent over samples (`noise_indep`).

**Lemma 2.**  `lemma2a_lattice` (= `lemma2_lattice`), `lemma2b_lattice`, `lemma2b_uniform_lattice` are
Lemma 2(a), 2(b) and the uniform case, with the coordinate law derived from the slot noise instead of
assumed.  Non-vacuity: `lemma2a_lattice_content`, `lemma2b_lattice_content`; the conclusions fail
without the hypotheses on the rates: `lemma2a_needs_box`, `lemma2b_needs_far`.

**Lemma 3.**  `xmul_evec`: multiplication by `x` on the noise vector is the rotation of the slot
planes by `θ_j` on the Gaussian coordinates (`rotE`); hence the noise law is invariant under every
power of `x` (`nuE_xpow`, `sampleLaw_rot`).  `lemma3a_lattice` (= `lemma3_lattice`) and
`lemma3a_lattice_uniform` give Lemma 3(a) for the `2N` rotations, for the sample law and for uniform
samples of the torus `(ℝ/ℤ)^N` (`xtor`, the shift with the reflection `t ↦ 1 - t` of the wrapped
coordinate).  `rotE_complex`, `sin_theta_pos`, `theta_cos_injective`, `lemma3b_lattice` give Lemma 3(b):
on slot `j` the map `x ⊕ x` is multiplication by `e^{iθ_j}`, with `sin θ_j > 0` and distinct angles.
Non-vacuity and necessity: `lemma3a_lattice_content` (the rotated offset is needed),
`lemma3b_lattice_content`, `lemma3b_lattice_needs_commute`.

**Lemma 8.**  `latData8` replaces the output predicate of a world of Lemma 8 by the lattice
predicate `OutL` (`d` independent lattice vectors of norm at most `f · η_ε(L)`).  The smoothing
parameter is monotone and the input basis is an output (`latData8_outMono`, `latData8_initOut`), proved
from the definition.  `lemma8_lattice` is Lemma 8 in this world from the smoothing estimate `Smooth8`;
`theorem7_lattice` is Theorem 7 with only the world laws, Pinsker's inequality, the Gaussian divergence
formula, the one-round step and `Smooth8` remaining.  Non-vacuity: `lemma8_lattice_content`
(`c = 4`, `N = 2`, `q = 5`, `α = 1`, `δ = 1/1000`: the smoothing estimate, the numerical condition
and a `δ`-distinguisher hold, and a `3/4`-solver exists).

The finite torus and its noise law of Lemma 8 are those of the algebra `Alg8`; they are not built
from the ring of integers of a cyclotomic field here.
-/
open Real MeasureTheory ProbabilityTheory

namespace MlweM

abbrev Co (N : ℕ) := EuclideanSpace ℝ (Fin N)

/-- The sign of the wrap-around of the negacyclic shift. -/
def sg {N : ℕ} [NeZero N] (c : Fin N) : ℝ := if c = 0 then -1 else 1

lemma sg_sq {N : ℕ} [NeZero N] (c : Fin N) : sg c ^ 2 = 1 := by
  unfold sg; split_ifs <;> norm_num

/-- Multiplication by `x` on `R^N = ℝ[x]/(x^N + 1)` in the power basis: `(x v)_c = ± v_{c-1}`. -/
noncomputable def xfun {N : ℕ} [NeZero N] (v : Co N) : Co N :=
  WithLp.toLp 2 fun c => sg c * v (c - 1)

lemma xfun_apply {N : ℕ} [NeZero N] (v : Co N) (c : Fin N) : xfun v c = sg c * v (c - 1) := rfl

/-- The negacyclic shift as a linear map. -/
noncomputable def xlin (N : ℕ) [NeZero N] : Co N →ₗ[ℝ] Co N where
  toFun := xfun
  map_add' v w := by ext c; simp [xfun_apply, mul_add]
  map_smul' a v := by ext c; simp [xfun_apply]; ring

lemma xlin_norm {N : ℕ} [NeZero N] (v : Co N) : ‖xlin N v‖ = ‖v‖ := by
  have h : ∀ w : Co N, ‖w‖ ^ 2 = ∑ c, w c ^ 2 := fun w => by
    rw [EuclideanSpace.norm_sq_eq]; simp
  have h2 : ‖xlin N v‖ ^ 2 = ‖v‖ ^ 2 := by
    rw [h, h]
    show ∑ c, (xfun v c) ^ 2 = _
    simp only [xfun_apply, mul_pow, sg_sq, one_mul]
    exact Equiv.sum_comp (Equiv.subRight (1 : Fin N)) (fun c => v c ^ 2)
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 h2

/-- The inverse shift (multiplication by `x^{-1} = -x^{N-1}`). -/
noncomputable def xinv {N : ℕ} [NeZero N] (v : Co N) : Co N :=
  WithLp.toLp 2 fun c => sg (c + 1) * v (c + 1)

lemma xinv_xfun {N : ℕ} [NeZero N] (v : Co N) : xinv (xfun v) = v := by
  ext c
  show sg (c + 1) * (sg (c + 1) * v (c + 1 - 1)) = v c
  rw [← mul_assoc, ← sq, sg_sq, one_mul, add_sub_cancel_right]

lemma xfun_xinv {N : ℕ} [NeZero N] (v : Co N) : xfun (xinv v) = v := by
  ext c
  show sg c * (sg (c - 1 + 1) * v (c - 1 + 1)) = v c
  rw [sub_add_cancel]
  rw [← mul_assoc, ← sq, sg_sq, one_mul]

/-- Multiplication by `x` as a linear isometry equivalence of `ℝ^N`. -/
noncomputable def xmul (N : ℕ) [NeZero N] : Co N ≃ₗᵢ[ℝ] Co N :=
  { xlin N with
    invFun := xinv
    left_inv := xinv_xfun
    right_inv := xfun_xinv
    norm_map' := xlin_norm }

lemma xmul_apply {N : ℕ} [NeZero N] (v : Co N) (c : Fin N) : xmul N v c = sg c * v (c - 1) := rfl

/-- The power basis vector `x^c`. -/
noncomputable def pw (N : ℕ) (c : Fin N) : Co N := EuclideanSpace.single c 1

/-- The lattice `ℤ^N`: the ring `R` in its power basis. -/
noncomputable def Zlat (N : ℕ) : Submodule ℤ (Co N) := MlweJ.lat (pw N)

lemma xmul_pw {N : ℕ} [NeZero N] (c : Fin N) : xmul N (pw N c) = sg (c + 1) • pw N (c + 1) := by
  ext d
  rw [xmul_apply]
  simp only [pw, PiLp.single_apply, PiLp.smul_apply, smul_eq_mul]
  by_cases h : d = c + 1
  · subst h; simp
  · have : d - 1 ≠ c := fun h' => h (by rw [← h']; abel)
    simp [h, this]

/-- `x` maps the lattice `ℤ^N` into itself. -/
lemma xmul_mem {N : ℕ} [NeZero N] {v : Co N} (hv : v ∈ Zlat N) : xmul N v ∈ Zlat N := by
  unfold Zlat MlweJ.lat at hv ⊢
  induction hv using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨c, rfl⟩ := hx
    rw [xmul_pw]
    have hm : pw N (c + 1) ∈ Submodule.span ℤ (Set.range (pw N)) := Submodule.subset_span ⟨_, rfl⟩
    unfold sg; split_ifs
    · simpa using Submodule.neg_mem _ hm
    · simpa using hm
  | zero => simp
  | add x y _ _ hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy
  | smul k x _ hx => rw [map_zsmul]; exact Submodule.smul_mem _ k hx

/-- The inverse of `x` maps `ℤ^N` into itself. -/
lemma xmul_symm_mem {N : ℕ} [NeZero N] {v : Co N} (hv : v ∈ Zlat N) : (xmul N).symm v ∈ Zlat N := by
  unfold Zlat MlweJ.lat at hv ⊢
  induction hv using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨c, rfl⟩ := hx
    have : (xmul N).symm (pw N c) = sg c • pw N (c - 1) := by
      apply (xmul N).injective
      rw [LinearIsometryEquiv.apply_symm_apply, map_smul, xmul_pw, sub_add_cancel, smul_smul,
        ← sq, sg_sq, one_smul]
    rw [this]
    have hm : pw N (c - 1) ∈ Submodule.span ℤ (Set.range (pw N)) := Submodule.subset_span ⟨_, rfl⟩
    unfold sg; split_ifs
    · simpa using Submodule.neg_mem _ hm
    · simpa using hm
  | zero => simp
  | add x y _ _ hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy
  | smul k x _ hx => rw [map_zsmul]; exact Submodule.smul_mem _ k hx

lemma xmul_mem_iff {N : ℕ} [NeZero N] (v : Co N) : xmul N v ∈ Zlat N ↔ v ∈ Zlat N :=
  ⟨fun h => by simpa using xmul_symm_mem h, xmul_mem⟩


/-! ## The discrete Gaussian on a lattice -/

open MlweJ in
/-- The (unnormalized) discrete Gaussian on a lattice `L`: the point `v ∈ L` has mass
`exp(-π‖v‖²/s²)`. -/
noncomputable def dgm {n : ℕ} (L : Submodule ℤ (E n)) (s : ℝ) : Measure (E n) :=
  Measure.sum fun v : L => ENNReal.ofReal (Real.exp (-π * ‖(v : E n)‖ ^ 2 / s ^ 2)) •
    Measure.dirac (v : E n)

open MlweJ in
/-- The discrete Gaussian is invariant under every lattice automorphism that is an isometry. -/
theorem dgm_map {n : ℕ} (L : Submodule ℤ (E n)) (s : ℝ) (g : E n ≃ₗᵢ[ℝ] E n)
    (hg : ∀ v, g v ∈ L ↔ v ∈ L) : (dgm L s).map g = dgm L s := by
  ext A hA
  rw [Measure.map_apply g.continuous.measurable hA]
  unfold dgm
  rw [Measure.sum_apply _ (g.continuous.measurable hA), Measure.sum_apply _ hA]
  simp only [Measure.smul_apply, Measure.dirac_apply' _ (g.continuous.measurable hA),
    Measure.dirac_apply' _ hA, smul_eq_mul]
  let e : L ≃ L :=
    { toFun := fun v => ⟨g v, (hg v).2 v.2⟩
      invFun := fun v => ⟨g.symm v, by
        have := (hg (g.symm v)).1; rw [LinearIsometryEquiv.apply_symm_apply] at this
        exact this v.2⟩
      left_inv := fun v => by ext; simp
      right_inv := fun v => by ext; simp }
  conv_rhs => rw [← e.tsum_eq]
  refine tsum_congr fun v => ?_
  have : ‖(e v : E n)‖ = ‖(v : E n)‖ := g.norm_map _
  rw [this]
  rfl


/-! ## Slot noise: the coefficient law of `ν_r` (Lemma 2) -/

open MlweA

/-- Standard Gaussian coordinates of the slot planes: `Fin M` slots, two real coordinates each. -/
abbrev Zs (M : ℕ) := EuclideanSpace ℝ (Fin M × Fin 2)

/-- The slot angle `θ_j = π (2j+1) / N`, `N = 2M`. -/
noncomputable def theta (M : ℕ) (j : Fin M) : ℝ := π * (2 * (j : ℝ) + 1) / (2 * M)

/-- The slot vector `ψ_{j,b}` in the power basis: `√(2/N) cos(θ_j c)` for `b = 0`,
`√(2/N) sin(θ_j c)` for `b = 1`. -/
noncomputable def psi (M : ℕ) (j : Fin M) (b : Fin 2) (c : Fin (2 * M)) : ℝ :=
  Real.sqrt (2 / (2 * M)) * (if b = 0 then Real.cos (theta M j * c) else Real.sin (theta M j * c))

/-- The coefficient vector of the `c`-th power-basis coordinate of the noise of rates `r`. -/
noncomputable def wvec (M : ℕ) (r : Fin M → ℝ) (c : Fin (2 * M)) : Zs M :=
  WithLp.toLp 2 fun jb => r jb.1 / Real.sqrt (2 * π) * psi M jb.1 jb.2 c

/-- The `c`-th power-basis coordinate of the noise `e = Σ_j (r_j/√(2π)) (Z_{j,0} ψ_{j,0} + Z_{j,1} ψ_{j,1})`
whose slot components are independent Gaussians of density `∝ exp(-π x²/r_j²)`. -/
noncomputable def ecoef (M : ℕ) (r : Fin M → ℝ) (z : Zs M) (c : Fin (2 * M)) : ℝ :=
  inner ℝ (wvec M r c) z

lemma wvec_norm_sq (M : ℕ) (hM : 0 < M) (r : Fin M → ℝ) (c : Fin (2 * M)) :
    ‖wvec M r c‖ ^ 2 = slotWidth M r / (2 * π) := by
  rw [EuclideanSpace.norm_sq_eq]
  simp only [wvec, Real.norm_eq_abs, sq_abs, Fintype.sum_prod_type, Fin.sum_univ_two]
  unfold slotWidth
  rw [Finset.mul_sum, Finset.sum_div]
  refine Finset.sum_congr rfl fun j _ => ?_
  have h2 : (0 : ℝ) < 2 * M := by positivity
  have hs : Real.sqrt (2 / (2 * M)) ^ 2 = 2 / (2 * M) := Real.sq_sqrt (by positivity)
  have hp : Real.sqrt (2 * π) ^ 2 = 2 * π := Real.sq_sqrt (by positivity)
  simp only [psi, if_pos, one_ne_zero, if_neg, zero_ne_one, Fin.isValue]
  have hc := Real.cos_sq_add_sin_sq (theta M j * (c : ℝ))
  calc (r j / Real.sqrt (2 * π) * (Real.sqrt (2 / (2 * M)) * Real.cos (theta M j * c))) ^ 2 +
      (r j / Real.sqrt (2 * π) * (Real.sqrt (2 / (2 * M)) * Real.sin (theta M j * c))) ^ 2
      = r j ^ 2 / Real.sqrt (2 * π) ^ 2 * Real.sqrt (2 / (2 * M)) ^ 2 *
        (Real.cos (theta M j * c) ^ 2 + Real.sin (theta M j * c) ^ 2) := by ring
    _ = _ := by rw [hc, hs, hp]; field_simp

/-- **Coefficient law.** Each coordinate of the noise has the law `N(0, w²/(2π))` with
`w² = (2/N) Σ_j r_j²`, i.e. density `∝ exp(-π y²/w²)`. -/
theorem ecoef_law (M : ℕ) (hM : 0 < M) (r : Fin M → ℝ) (c : Fin (2 * M)) :
    HasLaw (fun z : Zs M => ecoef M r z c) (gaussianReal 0 (gv (slotWidth M r)))
      (stdGaussian (Zs M)) := by
  have hL : (fun z : Zs M => ecoef M r z c) =
      fun z => (InnerProductSpace.toDual ℝ (Zs M) (wvec M r c)) z := by
    funext z; rfl
  rw [hL]
  refine ⟨(InnerProductSpace.toDual ℝ (Zs M) (wvec M r c)).continuous.aemeasurable, ?_⟩
  have h := IsGaussian.map_eq_gaussianReal (μ := stdGaussian (Zs M))
    (InnerProductSpace.toDual ℝ (Zs M) (wvec M r c))
  rw [h, integral_strongDual_stdGaussian, variance_dual_stdGaussian]
  congr 1
  unfold gv
  rw [LinearIsometryEquiv.norm_map, wvec_norm_sq M hM r c]

/-- The model of `m''` independent noise vectors. -/
noncomputable def noiseModel (n M : ℕ) : Measure (Fin n → Zs M) :=
  Measure.pi fun _ => stdGaussian (Zs M)

instance (n M : ℕ) : IsProbabilityMeasure (noiseModel n M) := by unfold noiseModel; infer_instance

theorem noise_law (n M : ℕ) (hM : 0 < M) (r : Fin M → ℝ) (i : Fin n) (c : Fin (2 * M)) :
    HasLaw (fun y : Fin n → Zs M => ecoef M r (y i) c) (gaussianReal 0 (gv (slotWidth M r)))
      (noiseModel n M) := by
  have h1 : MeasurePreserving (fun y : Fin n → Zs M => y i) (noiseModel n M)
      (stdGaussian (Zs M)) := measurePreserving_eval _ i
  exact (ecoef_law M hM r c).comp h1.hasLaw

theorem noise_indep (n M : ℕ) (r : Fin M → ℝ) :
    iIndepFun (fun (i : Fin n) (y : Fin n → Zs M) => fun c => ecoef M r (y i) c)
      (noiseModel n M) := by
  have hm : Measurable fun (z : Zs M) (c : Fin (2 * M)) => ecoef M r z c :=
    measurable_pi_iff.2 fun c => (innerSL ℝ (wvec M r c)).continuous.measurable
  exact iIndepFun_pi (μ := fun _ : Fin n => stdGaussian (Zs M))
    (X := fun _ => fun z c => ecoef M r z c) (fun _ => hm.aemeasurable)

theorem ecoef_meas (M : ℕ) (r : Fin M → ℝ) (c : Fin (2 * M)) :
    Measurable fun z : Zs M => ecoef M r z c :=
  (innerSL ℝ (wvec M r c)).continuous.measurable


/-! ## Lemma 2 for the module lattice `R = ℤ[x]/(x^N+1)` -/

/-- A product-measure helper: independence transported along a measure preserving map. -/
lemma indepFun_comp_mp {Ω Ω' β γ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    [MeasurableSpace β] [MeasurableSpace γ] {μ : Measure Ω} {ν : Measure Ω'} {T : Ω → Ω'}
    (hT : MeasurePreserving T μ ν) {f : Ω' → β} {g : Ω' → γ} (hf : Measurable f)
    (hg : Measurable g) (h : IndepFun f g ν) : IndepFun (f ∘ T) (g ∘ T) μ := by
  rw [indepFun_iff_measure_inter_preimage_eq_mul]
  intro s t hs ht
  have h1 := h.measure_inter_preimage_eq_mul s t hs ht
  have e : (f ∘ T) ⁻¹' s ∩ (g ∘ T) ⁻¹' t = T ⁻¹' (f ⁻¹' s ∩ g ⁻¹' t) := by ext; simp
  rw [e, hT.measure_preimage (((hf hs).inter (hg ht)).nullMeasurableSet), h1]
  rw [Set.preimage_comp, Set.preimage_comp, hT.measure_preimage (hf hs).nullMeasurableSet,
    hT.measure_preimage (hg ht).nullMeasurableSet]

/-- **Lemma 2(b), lattice noise.** Each sample `i` consists of an `a`-part (any probability space
`Ωa`, from which the offset `⟨a_i, s - s'⟩/q` is computed) and of independent slot noise. If one
slot rate is at least `α (2N)^{1/2}`, the test accepts with probability at most `δ/10`. -/
theorem lemma2b_lattice {Ω₁ Ωa : Type*} [MeasurableSpace Ω₁] [MeasurableSpace Ωa]
    (μ₁ : Measure Ω₁) (νa : Measure Ωa) [IsProbabilityMeasure μ₁] [IsProbabilityMeasure νa]
    {M : ℕ} (hM : 0 < M) (r : Fin M → ℝ) {α δ : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) (j0 : Fin M) (hfar : α * Real.sqrt (2 * (2 * M)) ≤ r j0)
    (Aa : Ω₁ → Fin (mpp δ) → Fin (2 * M) → Ωa → ℝ)
    (hAm : ∀ i c, Measurable fun p : Ω₁ × Ωa => Aa p.1 i c p.2) :
    (μ₁.prod (Measure.pi fun _ : Fin (mpp δ) => νa.prod (stdGaussian (Zs M)))).real
      {p | kappa0 α / 2 ≤ (1 / (mpp δ : ℝ)) *
        ∑ i, cosAvg (lOf α) (fun c => Aa p.1 i c (p.2 i).1 + ecoef M r (p.2 i).2 c)} ≤ δ / 10 := by
  set μ₂ : Measure (Fin (mpp δ) → Ωa × Zs M) :=
    Measure.pi fun _ : Fin (mpp δ) => νa.prod (stdGaussian (Zs M)) with hμ₂
  have hev : ∀ i, MeasurePreserving (fun y : Fin (mpp δ) → Ωa × Zs M => y i) μ₂
      (νa.prod (stdGaussian (Zs M))) := fun i => measurePreserving_eval _ i
  have hAm' : ∀ i c ω, Measurable fun p : Ωa => Aa ω i c p := fun i c ω =>
    (hAm i c).comp (measurable_const.prodMk measurable_id)
  refine lemma2b μ₁ μ₂ hM r hα0 hα1 hδ0 hδ1 j0 hfar
    (fun ω i c y => Aa ω i c (y i).1) (fun i c y => ecoef M r (y i).2 c)
    (fun i c => (hAm i c).comp (measurable_fst.prodMk (((measurable_pi_apply i).comp
      measurable_snd).fst)))
    (fun i c => (ecoef_meas M r c).comp ((measurable_pi_apply i).snd)) ?_ ?_ ?_
  · intro i c
    have h1 := (hev i)
    have h2 : MeasurePreserving (fun p : Ωa × Zs M => ecoef M r p.2 c)
        (νa.prod (stdGaussian (Zs M))) (gaussianReal 0 (gv (slotWidth M r))) :=
      ⟨(ecoef_meas M r c).comp measurable_snd, by
        rw [← (ecoef_law M hM r c).map_eq]
        have : (fun p : Ωa × Zs M => ecoef M r p.2 c) =
            (fun z : Zs M => ecoef M r z c) ∘ Prod.snd := rfl
        rw [this, ← Measure.map_map (ecoef_meas M r c) measurable_snd, Measure.map_snd_prod]
        simp⟩
    exact (h2.comp h1).hasLaw
  · intro ω
    exact iIndepFun_pi (μ := fun _ : Fin (mpp δ) => νa.prod (stdGaussian (Zs M)))
      (X := fun _ (p : Ωa × Zs M) => ((fun c => Aa ω _ c p.1), (fun c => ecoef M r p.2 c)))
      (fun i => (measurable_pi_iff.2 fun c => hAm' _ c ω |>.comp measurable_fst).prodMk
        (measurable_pi_iff.2 fun c => (ecoef_meas M r c).comp measurable_snd) |>.aemeasurable)
  · intro ω i c
    have hi := indepFun_prod (μ := νa) (ν := stdGaussian (Zs M))
      (X := fun p : Ωa => Aa ω i c p) (Y := fun z : Zs M => ecoef M r z c) (hAm' i c ω)
      (ecoef_meas M r c)
    exact indepFun_comp_mp (hev i) ((hAm' i c ω).comp measurable_fst)
      ((ecoef_meas M r c).comp measurable_snd) hi


/-- The law of one coordinate of the noise of sample `i` in the product model. -/
theorem noiseA_law {Ωa : Type*} [MeasurableSpace Ωa] (νa : Measure Ωa) [IsProbabilityMeasure νa]
    (n M : ℕ) (hM : 0 < M) (r : Fin M → ℝ) (i : Fin n) (c : Fin (2 * M)) :
    HasLaw (fun y : Fin n → Ωa × Zs M => ecoef M r (y i).2 c) (gaussianReal 0 (gv (slotWidth M r)))
      (Measure.pi fun _ : Fin n => νa.prod (stdGaussian (Zs M))) := by
  have h1 : MeasurePreserving (fun y : Fin n → Ωa × Zs M => y i)
      (Measure.pi fun _ : Fin n => νa.prod (stdGaussian (Zs M)))
      (νa.prod (stdGaussian (Zs M))) := measurePreserving_eval _ i
  have h2 : MeasurePreserving (fun p : Ωa × Zs M => ecoef M r p.2 c)
      (νa.prod (stdGaussian (Zs M))) (gaussianReal 0 (gv (slotWidth M r))) :=
    ⟨(ecoef_meas M r c).comp measurable_snd, by
      rw [← (ecoef_law M hM r c).map_eq]
      have : (fun p : Ωa × Zs M => ecoef M r p.2 c) =
          (fun z : Zs M => ecoef M r z c) ∘ Prod.snd := rfl
      rw [this, ← Measure.map_map (ecoef_meas M r c) measurable_snd, Measure.map_snd_prod]
      simp⟩
  exact (h2.comp h1).hasLaw

/-- **Lemma 2(a), lattice noise.** Sample `i` consists of an `a`-part (a random element of `Ωa`)
and independent slot noise `ν_r` of `R^N`, `N = 2M`; for rates `r_j ∈ [α/√2, α]` the test accepts
with probability at least `0.9 δ` whenever the solver finds the secret with probability at least
`δ`. -/
theorem lemma2a_lattice {Ω₁ Ωa σ : Type*} [MeasurableSpace Ω₁] [MeasurableSpace Ωa]
    (μ₁ : Measure Ω₁) (νa : Measure Ωa) [IsProbabilityMeasure μ₁] [IsProbabilityMeasure νa]
    {M : ℕ} (hM : 0 < M) (r : Fin M → ℝ) {α δ : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) (hbox : ∀ j, α / Real.sqrt 2 ≤ r j ∧ r j ≤ α)
    (A : Ω₁ → Fin (mpp δ) → Fin (2 * M) → (Fin (mpp δ) → Ωa × Zs M) → ℝ)
    (hAm : ∀ i c, Measurable fun p : Ω₁ × (Fin (mpp δ) → Ωa × Zs M) => A p.1 i c p.2)
    (Sec Gs : Ω₁ → σ) (hGm : MeasurableSet {ω | Gs ω = Sec ω})
    (hsolver : δ ≤ μ₁.real {ω | Gs ω = Sec ω})
    (hA0 : ∀ ω, Gs ω = Sec ω → ∀ i c y, A ω i c y = 0) :
    0.9 * δ ≤ (μ₁.prod (Measure.pi fun _ : Fin (mpp δ) => νa.prod (stdGaussian (Zs M)))).real
      {p | kappa0 α / 2 ≤ (1 / (mpp δ : ℝ)) *
        ∑ i, cosAvg (lOf α) (fun c => A p.1 i c p.2 + ecoef M r (p.2 i).2 c)} := by
  refine lemma2a μ₁ (Measure.pi fun _ : Fin (mpp δ) => νa.prod (stdGaussian (Zs M))) hM r hα0
    hα1 hδ0 hδ1 hbox A (fun i c y => ecoef M r (y i).2 c) hAm
    (fun i c => (ecoef_meas M r c).comp ((measurable_pi_apply i).snd))
    (fun i c => noiseA_law νa _ M hM r i c) ?_ Sec Gs hGm hsolver hA0
  exact iIndepFun_pi (μ := fun _ : Fin (mpp δ) => νa.prod (stdGaussian (Zs M)))
    (X := fun _ (p : Ωa × Zs M) => (fun c => ecoef M r p.2 c))
    (fun _ => (measurable_pi_iff.2 fun c => (ecoef_meas M r c).comp measurable_snd).aemeasurable)

/-- **Lemma 2(b), uniform samples on the torus `(ℝ/ℤ)^N`.** -/
theorem lemma2b_uniform_lattice {N : ℕ} (hN : 0 < N) {α δ : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) :
    (unifModel δ N).real {y | kappa0 α / 2 ≤ (1 / (mpp δ : ℝ)) *
      ∑ i, cosAvg (lOf α) (fun c => y i c)} ≤ δ / 10 := by
  refine lemma2b_uniform (unifModel δ N) hN hα0 hα1 hδ0 hδ1 (fun i c y => y i c)
    (fun i c => (measurable_pi_apply c).comp (measurable_pi_apply i)) (fun i c => ?_) ?_
  · have h1 : MeasurePreserving (fun y : Fin (mpp δ) → Fin N → ℝ => y i) (unifModel δ N)
        (Measure.pi fun _ : Fin N => unifI) := measurePreserving_eval _ i
    have h2 : MeasurePreserving (fun z : Fin N → ℝ => z c) (Measure.pi fun _ : Fin N => unifI)
        unifI := measurePreserving_eval _ c
    exact ⟨(h2.comp h1).measurable.aemeasurable, (h2.comp h1).map_eq⟩
  · exact iIndepFun_pi (μ := fun _ : Fin (mpp δ) => Measure.pi fun _ : Fin N => unifI)
      (X := fun _ => (id : (Fin N → ℝ) → (Fin N → ℝ))) (fun _ => aemeasurable_id)


/-! ## Non-vacuity of Lemma 2 -/

/-- All hypotheses of `lemma2a_lattice` hold (`M = 1`, `α = r = 1/2`, `δ = 1`, a solver that always
succeeds), and the test accepts with probability at least `0.9`. -/
theorem lemma2a_lattice_content :
    0.9 * (1 : ℝ) ≤ ((Measure.dirac ()).prod (Measure.pi fun _ : Fin (mpp 1) =>
        (Measure.dirac ()).prod (stdGaussian (Zs 1)))).real
      {p | kappa0 (1 / 2) / 2 ≤ (1 / (mpp 1 : ℝ)) * ∑ i, cosAvg (lOf (1 / 2))
        (fun c => (0 : ℝ) + ecoef 1 (fun _ => (1 / 2 : ℝ)) (p.2 i).2 c)} := by
  have := lemma2a_lattice (Measure.dirac ()) (Measure.dirac ()) (σ := Unit) (M := 1) (by norm_num)
    (fun _ => (1 / 2 : ℝ)) (α := 1 / 2) (δ := 1) (by norm_num) (by norm_num) one_pos le_rfl
    (fun j => by
      constructor
      · have : (1 : ℝ) ≤ Real.sqrt 2 := by
          rw [show (1 : ℝ) = Real.sqrt 1 by simp]; exact Real.sqrt_le_sqrt (by norm_num)
        rw [div_le_iff₀ (by positivity)]; nlinarith
      · exact le_rfl)
    (fun _ _ _ _ => 0) (fun _ _ => measurable_const) (fun _ => ()) (fun _ => ()) (by simp)
    (by simp) (fun _ _ _ _ _ => rfl)
  exact this

/-- The acceptance bound of Lemma 2(b) holds for a rate at the threshold
(`M = 1`, `α = 1/4`, `r = 1/2 = α (2N)^{1/2}`, `δ = 1`). -/
theorem lemma2b_lattice_content :
    ((Measure.dirac ()).prod (Measure.pi fun _ : Fin (mpp 1) =>
        (Measure.dirac ()).prod (stdGaussian (Zs 1)))).real
      {p | kappa0 (1 / 4) / 2 ≤ (1 / (mpp 1 : ℝ)) * ∑ i, cosAvg (lOf (1 / 4))
        (fun c => (0 : ℝ) + ecoef 1 (fun _ => (1 / 2 : ℝ)) (p.2 i).2 c)} ≤ 1 / 10 := by
  have := lemma2b_lattice (Measure.dirac ()) (Measure.dirac ()) (M := 1) (by norm_num)
    (fun _ => (1 / 2 : ℝ)) (α := 1 / 4) (δ := 1) (by norm_num) (by norm_num) one_pos le_rfl
    (0 : Fin 1) (by
      show (1 / 4 : ℝ) * Real.sqrt (2 * (2 * (1 : ℕ))) ≤ 1 / 2
      have : Real.sqrt (2 * (2 * ((1 : ℕ) : ℝ))) = 2 := by
        rw [show (2 * (2 * ((1 : ℕ) : ℝ))) = 2 ^ 2 by norm_num]
        exact Real.sqrt_sq (by norm_num)
      rw [this]; norm_num)
    (fun _ _ _ _ => 0) (fun _ _ => measurable_const)
  simpa using this

/-- Without the box condition on the rates the conclusion of Lemma 2(a) fails: at the rates of
`lemma2b_lattice_content` the acceptance probability is at most `1/10 < 0.9`. -/
theorem lemma2a_needs_box :
    ¬ (0.9 * (1 : ℝ) ≤ ((Measure.dirac ()).prod (Measure.pi fun _ : Fin (mpp 1) =>
        (Measure.dirac ()).prod (stdGaussian (Zs 1)))).real
      {p | kappa0 (1 / 4) / 2 ≤ (1 / (mpp 1 : ℝ)) * ∑ i, cosAvg (lOf (1 / 4))
        (fun c => (0 : ℝ) + ecoef 1 (fun _ => (1 / 2 : ℝ)) (p.2 i).2 c)}) := by
  intro h
  have := lemma2b_lattice_content
  norm_num at h this ⊢
  linarith

/-- Without the far-rate condition the conclusion of Lemma 2(b) fails: at the rates of
`lemma2a_lattice_content` the acceptance probability is at least `0.9 > 1/10`. -/
theorem lemma2b_needs_far :
    ¬ (((Measure.dirac ()).prod (Measure.pi fun _ : Fin (mpp 1) =>
        (Measure.dirac ()).prod (stdGaussian (Zs 1)))).real
      {p | kappa0 (1 / 2) / 2 ≤ (1 / (mpp 1 : ℝ)) * ∑ i, cosAvg (lOf (1 / 2))
        (fun c => (0 : ℝ) + ecoef 1 (fun _ => (1 / 2 : ℝ)) (p.2 i).2 c)} ≤ 1 / 10) := by
  intro h
  have := lemma2a_lattice_content
  norm_num at h this ⊢
  linarith


/-! ## Lemma 3: rotations of the slot noise -/

/-- Rotation of every slot plane `j` by `σ θ_j` on the Gaussian coordinates of the slots. -/
noncomputable def rotBy (M : ℕ) (σ : ℝ) (z : Zs M) : Zs M :=
  WithLp.toLp 2 fun jb =>
    if jb.2 = 0 then Real.cos (σ * theta M jb.1) * z (jb.1, 0) - Real.sin (σ * theta M jb.1) * z (jb.1, 1)
    else Real.sin (σ * theta M jb.1) * z (jb.1, 0) + Real.cos (σ * theta M jb.1) * z (jb.1, 1)

lemma rotBy_zero_apply (M : ℕ) (σ : ℝ) (z : Zs M) (j : Fin M) :
    rotBy M σ z (j, 0) = Real.cos (σ * theta M j) * z (j, 0) - Real.sin (σ * theta M j) * z (j, 1) := by
  simp [rotBy]

lemma rotBy_one_apply (M : ℕ) (σ : ℝ) (z : Zs M) (j : Fin M) :
    rotBy M σ z (j, 1) = Real.sin (σ * theta M j) * z (j, 0) + Real.cos (σ * theta M j) * z (j, 1) := by
  simp [rotBy]

lemma rotBy_comp (M : ℕ) (σ : ℝ) (z : Zs M) : rotBy M σ (rotBy M (-σ) z) = z := by
  ext ⟨j, b⟩
  fin_cases b
  · simp only [Fin.zero_eta, Fin.isValue, rotBy_zero_apply, rotBy_one_apply, neg_mul, Real.cos_neg,
      Real.sin_neg]
    have := Real.cos_sq_add_sin_sq (σ * theta M j)
    linear_combination (z (j, 0)) * this
  · simp only [Fin.mk_one, Fin.isValue, rotBy_zero_apply, rotBy_one_apply, neg_mul, Real.cos_neg,
      Real.sin_neg]
    have := Real.cos_sq_add_sin_sq (σ * theta M j)
    linear_combination (z (j, 1)) * this

lemma rotBy_norm (M : ℕ) (σ : ℝ) (z : Zs M) : ‖rotBy M σ z‖ = ‖z‖ := by
  have h : ∀ w : Zs M, ‖w‖ ^ 2 = ∑ j : Fin M, (w (j, 0) ^ 2 + w (j, 1) ^ 2) := fun w => by
    rw [EuclideanSpace.norm_sq_eq]; simp [Fintype.sum_prod_type, Fin.sum_univ_two]
  have h2 : ‖rotBy M σ z‖ ^ 2 = ‖z‖ ^ 2 := by
    rw [h, h]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [rotBy_zero_apply, rotBy_one_apply]
    have := Real.cos_sq_add_sin_sq (σ * theta M j)
    linear_combination (z (j, 0) ^ 2 + z (j, 1) ^ 2) * this
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 h2

/-- The rotation of the slot planes as a linear isometry equivalence of `Zs M`. -/
noncomputable def rotE (M : ℕ) : Zs M ≃ₗᵢ[ℝ] Zs M :=
  { toFun := rotBy M 1
    map_add' := fun z w => by
      ext ⟨j, b⟩; fin_cases b <;> simp [rotBy_zero_apply, rotBy_one_apply] <;> ring
    map_smul' := fun a z => by
      ext ⟨j, b⟩; fin_cases b <;> simp [rotBy_zero_apply, rotBy_one_apply] <;> ring
    invFun := rotBy M (-1)
    left_inv := fun z => by simpa using rotBy_comp M (-1) z
    right_inv := fun z => rotBy_comp M 1 z
    norm_map' := rotBy_norm M 1 }


lemma val_sub_one {N : ℕ} [NeZero N] (hN : 2 ≤ N) (c : Fin N) :
    ((c - 1 : Fin N) : ℕ) = if c = 0 then N - 1 else (c : ℕ) - 1 := by
  rw [Fin.coe_sub]
  have h1 : ((1 : Fin N) : ℕ) = 1 := by
    obtain ⟨n, rfl⟩ : ∃ n, N = n + 2 := ⟨N - 2, by omega⟩
    rfl
  rw [h1]
  have hcN := c.2
  split_ifs with h
  · have : (c : ℕ) = 0 := by simp [h]
    rw [this, add_zero, Nat.mod_eq_of_lt (by omega)]
  · have hc : 0 < (c : ℕ) := Nat.pos_of_ne_zero (fun h0 => h (Fin.ext (by simpa using h0)))
    have : N - 1 + (c : ℕ) = (c - 1) + N := by omega
    rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]

/-- The antiperiodicity of the slot vectors: `θ_j N = π (2j+1)`. -/
lemma theta_mul {M : ℕ} (hM : 0 < M) (j : Fin M) : theta M j * (2 * M) = π * (2 * (j : ℝ) + 1) := by
  unfold theta
  have : (2 * (M : ℝ)) ≠ 0 := by positivity
  field_simp

lemma sg_cos {M : ℕ} [NeZero M] (j : Fin M) (c : Fin (2 * M)) :
    sg c * Real.cos (theta M j * (((c - 1 : Fin (2 * M)) : ℕ) : ℝ)) =
      Real.cos (theta M j) * Real.cos (theta M j * c) + Real.sin (theta M j) * Real.sin (theta M j * c) ∧
    sg c * Real.sin (theta M j * (((c - 1 : Fin (2 * M)) : ℕ) : ℝ)) =
      Real.cos (theta M j) * Real.sin (theta M j * c) - Real.sin (theta M j) * Real.cos (theta M j * c) := by
  have hM : 0 < M := Nat.pos_of_ne_zero (NeZero.ne M)
  rw [val_sub_one (by omega : 2 ≤ 2 * M)]
  have hT := theta_mul hM j
  have hcos : Real.cos (π * (2 * (j : ℝ) + 1)) = -1 := by
    have : π * (2 * (j : ℝ) + 1) = π + (j : ℕ) * (2 * π) := by ring
    rw [this, Real.cos_add_nat_mul_two_pi, Real.cos_pi]
  have hsin : Real.sin (π * (2 * (j : ℝ) + 1)) = 0 := by
    have : π * (2 * (j : ℝ) + 1) = π + (j : ℕ) * (2 * π) := by ring
    rw [this, Real.sin_add_nat_mul_two_pi, Real.sin_pi]
  by_cases h : c = 0
  · subst h
    have h1 : (((2 * M - 1 : ℕ)) : ℝ) = 2 * M - 1 := by
      rw [Nat.cast_sub (by omega)]; push_cast; ring
    simp only [ite_true, sg, h1]
    have e : theta M j * (2 * M - 1) = π * (2 * (j : ℝ) + 1) - theta M j := by rw [← hT]; ring
    rw [e, Real.cos_sub, Real.sin_sub, hcos, hsin]
    simp
  · have hc : 0 < (c : ℕ) := Nat.pos_of_ne_zero (fun h0 => h (Fin.ext (by simpa using h0)))
    have h1 : (((c : ℕ) - 1 : ℕ) : ℝ) = (c : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega)]; simp
    simp only [h, if_false, sg, h1]
    have e : theta M j * ((c : ℝ) - 1) = theta M j * c - theta M j := by ring
    rw [e, Real.cos_sub, Real.sin_sub]
    constructor <;> ring


/-- The noise vector `e(z) ∈ ℝ^N` of the slot coordinates `z`, in the power basis. -/
noncomputable def evec (M : ℕ) (r : Fin M → ℝ) (z : Zs M) : Co (2 * M) :=
  WithLp.toLp 2 fun c => ecoef M r z c

lemma ecoef_expand (M : ℕ) (r : Fin M → ℝ) (z : Zs M) (c : Fin (2 * M)) :
    ecoef M r z c = ∑ j : Fin M, r j / Real.sqrt (2 * π) * Real.sqrt (2 / (2 * M)) *
      (Real.cos (theta M j * c) * z (j, 0) + Real.sin (theta M j * c) * z (j, 1)) := by
  simp only [ecoef, wvec, psi, PiLp.inner_apply, Fintype.sum_prod_type, Fin.sum_univ_two,
    RCLike.inner_apply, conj_trivial, if_pos, one_ne_zero, if_neg, zero_ne_one, Fin.isValue,
    ite_true, ite_false]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp
  ring

/-- **Rotation covariance of the slot noise**: multiplication by `x` on the coefficient vector
is the rotation of the slot planes by the angles `θ_j` on the Gaussian coordinates. -/
theorem xmul_evec (M : ℕ) [NeZero M] (r : Fin M → ℝ) (z : Zs M) :
    xmul (2 * M) (evec M r z) = evec M r (rotE M z) := by
  ext c
  rw [xmul_apply]
  show sg c * ecoef M r z (c - 1) = ecoef M r (rotE M z) c
  rw [ecoef_expand, ecoef_expand, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  obtain ⟨h1, h2⟩ := sg_cos j c
  have e0 : rotE M z (j, 0) = Real.cos (theta M j) * z (j, 0) - Real.sin (theta M j) * z (j, 1) := by
    show rotBy M 1 z (j, 0) = _
    rw [rotBy_zero_apply]; simp
  have e1 : rotE M z (j, 1) = Real.sin (theta M j) * z (j, 0) + Real.cos (theta M j) * z (j, 1) := by
    show rotBy M 1 z (j, 1) = _
    rw [rotBy_one_apply]; simp
  rw [e0, e1]
  have : sg c * (r j / Real.sqrt (2 * π) * Real.sqrt (2 / (2 * M)) *
      (Real.cos (theta M j * (((c - 1 : Fin (2 * M)) : ℕ) : ℝ)) * z (j, 0) +
        Real.sin (theta M j * (((c - 1 : Fin (2 * M)) : ℕ) : ℝ)) * z (j, 1))) =
      r j / Real.sqrt (2 * π) * Real.sqrt (2 / (2 * M)) *
        ((sg c * Real.cos (theta M j * (((c - 1 : Fin (2 * M)) : ℕ) : ℝ))) * z (j, 0) +
          (sg c * Real.sin (theta M j * (((c - 1 : Fin (2 * M)) : ℕ) : ℝ))) * z (j, 1)) := by ring
  rw [this, h1, h2]
  ring


lemma evec_meas (M : ℕ) (r : Fin M → ℝ) : Measurable (evec M r) :=
  ((PiLp.continuous_toLp 2 _).comp (continuous_pi fun c =>
    (innerSL ℝ (wvec M r c)).continuous)).measurable

/-- The law `ν_r` of the noise `e ∈ ℝ^N` (`N = 2M`). -/
noncomputable def nuE (M : ℕ) (r : Fin M → ℝ) : Measure (Co (2 * M)) :=
  (stdGaussian (Zs M)).map (evec M r)

instance (M : ℕ) (r : Fin M → ℝ) : IsProbabilityMeasure (nuE M r) := by
  unfold nuE; infer_instance

/-- The noise law is invariant under multiplication by `x`, for every vector of rates. -/
theorem nuE_xmul (M : ℕ) [NeZero M] (r : Fin M → ℝ) : (nuE M r).map (xmul (2 * M)) = nuE M r := by
  unfold nuE
  rw [Measure.map_map (xmul (2 * M)).continuous.measurable (evec_meas M r)]
  have h : (xmul (2 * M) : Co (2 * M) → Co (2 * M)) ∘ evec M r = evec M r ∘ rotE M := by
    funext z; exact xmul_evec M r z
  rw [h, ← Measure.map_map (evec_meas M r) (rotE M).continuous.measurable, stdGaussian_map]

/-- The noise law is invariant under every power of `x`. -/
theorem nuE_xpow (M : ℕ) [NeZero M] (r : Fin M → ℝ) (J : ℕ) :
    (nuE M r).map ((⇑(xmul (2 * M)))^[J]) = nuE M r := by
  induction J with
  | zero => simp
  | succ J ih =>
    rw [Function.iterate_succ]
    rw [← Measure.map_map (f := ⇑(xmul (2 * M))) (g := (⇑(xmul (2 * M)))^[J])
      ((xmul (2 * M)).continuous.measurable.iterate J) (xmul (2 * M)).continuous.measurable,
      nuE_xmul, ih]

lemma xpow_add {M : ℕ} [NeZero M] (J : ℕ) (e s : Co (2 * M)) :
    (⇑(xmul (2 * M)))^[J] (e + s) = (⇑(xmul (2 * M)))^[J] e + (⇑(xmul (2 * M)))^[J] s := by
  induction J generalizing e s with
  | zero => rfl
  | succ J ih => rw [Function.iterate_succ_apply, Function.iterate_succ_apply,
      Function.iterate_succ_apply, map_add, ih]

/-- The law of `b = s + e`, the sample coordinates with the offset `s` (the value of
`⟨a, secret⟩/q` for the fixed `a`-part) and the noise `e ∼ ν_r`. -/
noncomputable def sampleLaw (M : ℕ) (r : Fin M → ℝ) (s : Co (2 * M)) : Measure (Co (2 * M)) :=
  (nuE M r).map (fun e => e + s)

instance (M : ℕ) (r : Fin M → ℝ) (s : Co (2 * M)) : IsProbabilityMeasure (sampleLaw M r s) := by
  unfold sampleLaw; infer_instance

/-- The rotation `x^J` maps the sample law with offset `s` to the sample law with offset `x^J s`. -/
theorem sampleLaw_rot (M : ℕ) [NeZero M] (r : Fin M → ℝ) (J : ℕ) (s : Co (2 * M)) :
    (sampleLaw M r s).map ((⇑(xmul (2 * M)))^[J]) =
      sampleLaw M r ((⇑(xmul (2 * M)))^[J] s) := by
  have hm : Measurable ((⇑(xmul (2 * M)))^[J]) := (xmul (2 * M)).continuous.measurable.iterate J
  unfold sampleLaw
  have hadd : ∀ t : Co (2 * M), Measurable fun e : Co (2 * M) => e + t := fun t =>
    measurable_id.add_const t
  rw [Measure.map_map hm (hadd s)]
  have : ((⇑(xmul (2 * M)))^[J]) ∘ (fun e : Co (2 * M) => e + s) =
      (fun e => e + (⇑(xmul (2 * M)))^[J] s) ∘ ((⇑(xmul (2 * M)))^[J]) := by
    funext e; simp [xpow_add]
  rw [this, ← Measure.map_map (hadd _) hm, nuE_xpow]


/-- **Lemma 3(a), lattice noise.** For every vector of rates `r` and every offset `s` (the value of
`⟨a, secret⟩/q` for the part `a` of the sample), the circuit that averages the acceptance function
`τ` over the `2N = 4M` rotations `x^J` accepts the samples with offset `s` with the probability
with which `τ` accepts the samples with the rotated offset `x^J s`, averaged over `J`. -/
theorem lemma3a_lattice (M : ℕ) [NeZero M] (r : Fin M → ℝ) (τ : Co (2 * M) → ℝ)
    (hτ : Measurable τ) (hτ1 : ∀ ω, |τ ω| ≤ 1) (s : Co (2 * M)) :
    ∫ ω, (1 / ((4 * M : ℕ) : ℝ)) * ∑ J : Fin (4 * M), τ ((⇑(xmul (2 * M)))^[J] ω) ∂(sampleLaw M r s) =
      (1 / ((4 * M : ℕ) : ℝ)) * ∑ J : Fin (4 * M),
        ∫ ω, τ ω ∂(sampleLaw M r ((⇑(xmul (2 * M)))^[J] s)) :=
  MlweA.lemma3a_secret (K := 4 * M) (by have := NeZero.pos M; omega) (sampleLaw M r)
    (fun J => (⇑(xmul (2 * M)))^[J]) (fun J => (xmul (2 * M)).continuous.measurable.iterate J)
    (fun J s => (⇑(xmul (2 * M)))^[J] s) (fun J s => sampleLaw_rot M r J s) τ hτ hτ1 s

/-- Reflection `t ↦ 1 - t` of the torus coordinate, for the sign of the wrap-around. -/
noncomputable def refl {N : ℕ} [NeZero N] (d : Fin N) (t : ℝ) : ℝ := if d + 1 = 0 then 1 - t else t

lemma refl_mp {N : ℕ} [NeZero N] (d : Fin N) : MeasurePreserving (refl d) MlweA.unifI MlweA.unifI := by
  unfold refl
  split_ifs
  · have h := (Measure.measurePreserving_sub_left (volume : Measure ℝ) (1 : ℝ))
    have h2 := h.restrict_preimage (measurableSet_Icc (a := (0 : ℝ)) (b := 1))
    have : (fun x : ℝ => 1 - x) ⁻¹' Set.Icc (0 : ℝ) 1 = Set.Icc 0 1 := by
      ext x; simp only [Set.mem_preimage, Set.mem_Icc]; constructor <;> intro h <;> constructor <;> linarith [h.1, h.2]
    rw [this] at h2
    exact h2
  · exact MeasurePreserving.id _

/-- Multiplication by `x` on the torus `(ℝ/ℤ)^N` with coordinates in `[0,1]`: the cyclic shift of
the coordinates with the reflection `t ↦ 1 - t` of the wrapped coordinate. -/
noncomputable def xtor (N : ℕ) [NeZero N] : (Fin N → ℝ) → (Fin N → ℝ) :=
  (MeasurableEquiv.piCongrLeft (fun _ : Fin N => ℝ) (Equiv.addRight (1 : Fin N))) ∘
    (fun a d => refl d (a d))

lemma xtor_mp (N : ℕ) [NeZero N] :
    MeasurePreserving (xtor N) (Measure.pi fun _ : Fin N => MlweA.unifI)
      (Measure.pi fun _ : Fin N => MlweA.unifI) := by
  have h1 := measurePreserving_pi (fun _ : Fin N => MlweA.unifI) (fun _ : Fin N => MlweA.unifI)
    (f := fun d => refl d) (fun d => refl_mp d)
  have h2 := measurePreserving_piCongrLeft (fun _ : Fin N => MlweA.unifI)
    (α := fun _ : Fin N => ℝ) (Equiv.addRight (1 : Fin N))
  exact h2.comp h1

/-- **Lemma 3(a), uniform samples on the torus**: the averaged rotated circuit has the same
acceptance probability as the circuit itself. -/
theorem lemma3a_lattice_uniform (N : ℕ) [NeZero N] (τ : (Fin N → ℝ) → ℝ) (hτ : Measurable τ)
    (hτ1 : ∀ ω, |τ ω| ≤ 1) :
    ∫ ω, (1 / ((2 * N : ℕ) : ℝ)) * ∑ J : Fin (2 * N), τ ((xtor N)^[J] ω)
        ∂(Measure.pi fun _ : Fin N => MlweA.unifI) =
      ∫ ω, τ ω ∂(Measure.pi fun _ : Fin N => MlweA.unifI) :=
  MlweA.lemma3a_uniform_samples (K := 2 * N) (by have := NeZero.pos N; omega)
    (Measure.pi fun _ : Fin N => MlweA.unifI)
    (fun J => (xtor N)^[J]) (fun J => (xtor_mp N).measurable.iterate J)
    (fun J => ((xtor_mp N).iterate J).map_eq) τ hτ hτ1


/-! ## Lemma 3(b): the rotation acts on slot `j` as multiplication by `e^{iθ_j}` -/

lemma theta_pos_lt (M : ℕ) (j : Fin M) : 0 < theta M j ∧ theta M j < π := by
  have h := MlweConstants.angles (N := 2 * M) (j := j) (by have := j.2; omega)
  unfold theta
  push_cast at h
  exact h

lemma sin_theta_pos (M : ℕ) (j : Fin M) : 0 < Real.sin (theta M j) :=
  Real.sin_pos_of_pos_of_lt_pi (theta_pos_lt M j).1 (theta_pos_lt M j).2

/-- The rotation `rotE` of the Gaussian coordinates of slot `j` is multiplication by `e^{iθ_j}` on
the complex coordinate `z_{j,0} + i z_{j,1}`. -/
theorem rotE_complex (M : ℕ) (z : Zs M) (j : Fin M) :
    (rotE M z (j, 0) : ℂ) + (rotE M z (j, 1) : ℂ) * Complex.I =
      Complex.exp (theta M j * Complex.I) * ((z (j, 0) : ℂ) + (z (j, 1) : ℂ) * Complex.I) := by
  have e0 : rotE M z (j, 0) = Real.cos (theta M j) * z (j, 0) - Real.sin (theta M j) * z (j, 1) := by
    show rotBy M 1 z (j, 0) = _
    rw [rotBy_zero_apply]; simp
  have e1 : rotE M z (j, 1) = Real.sin (theta M j) * z (j, 0) + Real.cos (theta M j) * z (j, 1) := by
    show rotBy M 1 z (j, 1) = _
    rw [rotBy_one_apply]; simp
  rw [e0, e1, Complex.exp_mul_I]
  rw [← Complex.ofReal_cos, ← Complex.ofReal_sin]
  push_cast
  ring_nf
  simp [Complex.I_sq]
  ring

/-- **Lemma 3(b), slot block `j`.** On the slot block `G × ℂ` (`G = P_j V` with its complex
structure, the plane `ℂ = P_j ℝ^N`), `R_1 = x ⊕ x` acts as multiplication by `e^{iθ_j}` with
`sin θ_j > 0`. A self-adjoint real-linear `Γ` commuting with `R_1` is `ℂ`-linear, and its
compression to the plane is a real scalar `g` with `2g` the trace. -/
theorem lemma3b_lattice (M : ℕ) (j : Fin M) {G : Type*} [AddCommGroup G] [Module ℂ G] [Module ℝ G]
    [IsScalarTower ℝ ℂ G] (BG : G → G → ℝ) (hBG : ∀ g, BG g 0 = 0 ∧ BG 0 g = 0)
    (Γ : (G × ℂ) →ₗ[ℝ] (G × ℂ))
    (hcomm : ∀ v, Γ (Complex.exp (theta M j * Complex.I) • v) =
      Complex.exp (theta M j * Complex.I) • Γ v)
    (hsa : ∀ x y : G × ℂ, BG (Γ x).1 y.1 + (starRingEnd ℂ (Γ x).2 * y.2).re =
      BG x.1 (Γ y).1 + (starRingEnd ℂ x.2 * (Γ y).2).re) :
    (∀ (c : ℂ) v, Γ (c • v) = c • Γ v) ∧
    ∃ g : ℝ, (∀ z : ℂ, (Γ (0, z)).2 = g * z) ∧
      2 * g = (starRingEnd ℂ (Γ (0, 1)).2 * 1).re + (starRingEnd ℂ (Γ (0, Complex.I)).2 * Complex.I).re :=
  MlweA.lemma3b_block BG hBG Γ (sin_theta_pos M j).ne' hcomm hsa

/-- The slot angles are pairwise distinct modulo `2π` (their cosines are distinct), so the blocks
are distinct isotypic components of `R_1`. -/
theorem theta_cos_injective (M : ℕ) (j j' : Fin M)
    (h : Real.cos (theta M j) = Real.cos (theta M j')) : j = j' := by
  have hN : 0 < 2 * M := by have := j.2; omega
  have := MlweA.slot_cos_injective (N := 2 * M) (j := j) (j' := j') hN (by have := j.2; omega)
    (by have := j'.2; omega) (by unfold theta at h; push_cast; exact h)
  exact Fin.ext this


/-! ## Non-vacuity of Lemma 3 -/

/-- Without noise (`r = 0`) the sample law with offset `s` is a point mass. -/
lemma sampleLaw_zero (M : ℕ) (s : Co (2 * M)) : sampleLaw M (fun _ => 0) s = Measure.dirac s := by
  have h : evec M (fun _ => 0) = fun _ => 0 := by
    funext z; ext c; simp [evec, ecoef, wvec]; exact (inner_zero_left z : inner ℝ (0 : Zs M) z = 0)
  have h2 : nuE M (fun _ => 0) = Measure.dirac 0 := by
    unfold nuE; rw [h]; simp [Measure.map_const]
  unfold sampleLaw; rw [h2]
  exact (Measure.map_dirac' (measurable_add_const s) 0).trans (by simp)

/-- The first-coordinate test of `ℝ^2`. -/
noncomputable def τ0 (ω : Co 2) : ℝ := if 1 / 2 < ω 0 then 1 else 0

lemma τ0_meas : Measurable τ0 :=
  Measurable.ite (measurableSet_lt measurable_const
    ((measurable_pi_apply (0 : Fin 2)).comp (PiLp.continuous_ofLp 2 _).measurable)) measurable_const
    measurable_const

lemma τ0_abs (ω : Co 2) : |τ0 ω| ≤ 1 := by unfold τ0; split_ifs <;> simp

/-- The point `1 = x^0` of `ℤ[x]/(x^2+1)` in `ℝ^2`. -/
noncomputable def s0 : Co 2 := pw 2 0

lemma s0_apply : s0 0 = 1 ∧ s0 1 = 0 := by simp [s0, pw]

lemma xmul2_apply (v : Co 2) : xmul 2 v 0 = -v 1 ∧ xmul 2 v 1 = v 0 := by
  constructor <;> simp [xmul_apply, sg]

/-- **Non-vacuity and necessity (Lemma 3(a)).** For `M = 1`, `r = 0`, the test `τ0` and the offset
`s0`, the rotated test accepts with probability `1/4`, in agreement with `lemma3a_lattice`
(the rotated offsets `x^J s0`, `J < 4`, are `±1, ±i`, and only `J = 0` passes), whereas the test
accepts the unrotated offset `s0` with probability `1`: the offset has to be rotated in the
statement. -/
theorem lemma3a_lattice_content :
    ∫ ω, (1 / ((4 * 1 : ℕ) : ℝ)) * ∑ J : Fin (4 * 1), τ0 ((⇑(xmul (2 * 1)))^[J] ω)
        ∂(sampleLaw 1 (fun _ => 0) s0) = 1 / 4 ∧
      ∫ ω, τ0 ω ∂(sampleLaw 1 (fun _ => 0) s0) = 1 := by
  rw [sampleLaw_zero]
  have a1 : xmul 2 s0 0 = 0 ∧ xmul 2 s0 1 = 1 := by
    rw [(xmul2_apply s0).1, (xmul2_apply s0).2, s0_apply.1, s0_apply.2]; simp
  have a2 : xmul 2 (xmul 2 s0) 0 = -1 ∧ xmul 2 (xmul 2 s0) 1 = 0 := by
    constructor
    · rw [(xmul2_apply _).1, a1.2]
    · rw [(xmul2_apply _).2, a1.1]
  have a3 : xmul 2 (xmul 2 (xmul 2 s0)) 0 = 0 := by
    rw [(xmul2_apply _).1, a2.2]; simp
  constructor
  · rw [integral_dirac]
    simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Function.iterate_succ_apply',
      Function.iterate_zero, id_eq, Fin.val_zero, Fin.val_succ, Fin.val_one, Fin.isValue,
      add_zero, Nat.reduceMul]
    simp [τ0, s0_apply.1, a1.1, a2.1, a3]
    norm_num
  · rw [integral_dirac]
    simp [τ0, s0_apply.1]
    norm_num


/-! ## Lemma 8 in the world with the lattice output predicate -/

open MlweI MlweH MlweC MlweE

/-- The world of Lemma 8 over the algebra of `X`, with the output predicate replaced by the
concrete one of the lattice data `D` (`d` independent lattice vectors of norm at most
`f · η_ε(L)`). -/
noncomputable def latData8 (X : Data8) (D : MlweJ.LatData) : Data8 := { X with OutW := D.OutW }

/-- Monotonicity of the smoothing parameter, for the world with lattice output. -/
theorem latData8_outMono (X : Data8) (D : MlweJ.LatData) : (latData8 X D).toW.OutMonoW := by
  intro c d ε₁ ε₂ f₁ f₂ hε hf h
  exact MlweJ.outL_mono _ d hε hf h

/-- The input basis is an output with some finite factor, for the world with lattice output. -/
theorem latData8_initOut (X : Data8) (D : MlweJ.LatData) : (latData8 X D).toW.InitOut := by
  intro c d ε
  exact MlweJ.initOut (D.b c d) (D.indep c d) ε

/-- The smoothing hypothesis involves only the algebra. -/
theorem smooth_latData8 (X : Data8) (D : MlweJ.LatData) (h : Smooth8 X) : Smooth8 (latData8 X D) := h

/-- **Lemma 8 (search from decision) in the lattice world.** For the algebra of any world `X`
satisfying the smoothing estimate `Smooth8`, and the lattice data `D`, a `δ`-distinguisher for
`MLWE^c_{k,m,q,α}` gives a `3/4`-solver for `MLWE^c_{k,M,q,α}`, `M = m N k q T`, in the world
whose output predicate is the concrete lattice predicate. -/
theorem lemma8_lattice (X : Data8) (D : MlweJ.LatData) (hS : Smooth8 X) :
    MlweD.Lemma8Stmt (latData8 X D).toW.iface :=
  lemma8Stmt_world (latData8 X D) (smooth_latData8 X D hS)

/-- **Theorem 7 in the lattice world**: the monotonicity and initial-output hypotheses are
discharged by the lattice definition; only the world laws, Pinsker's inequality, the divergence
formula, the one-round step `Prop22` and the smoothing estimate remain. -/
theorem theorem7_lattice (X : Data8) (D : MlweJ.LatData) {C1 Ce : ℝ} (hC1 : 0 < C1)
    (hCe : 0 < Ce) (hW : (latData8 X D).toW.WorldOK) (hP : (latData8 X D).toW.PinskerAll)
    (hK : (latData8 X D).toW.GaussKL) (h22 : (latData8 X D).toW.Prop22 Ce) (hS : Smooth8 X) :
    ∃ C₆ : ℝ, 1 ≤ C₆ ∧ ∀ C : ℝ, 2 * C₆ ≤ C →
      ∀ (c N d k m q : ℕ), 3 ≤ c → N = Nat.totient c → 1 ≤ d → d ≤ k → 1 ≤ m → q.Prime →
        Nat.ModEq c q 1 → ∀ (α δ ε κ ℓ : ℝ), 0 < α → α < 1 → 0 < δ → δ ≤ 1 → 1 ≤ ℓ →
        ε = ((N * d : ℕ) * (MlweD.M8 m N k q δ : ℕ) * Real.log (2 / α)) ^ (-C) →
        κ = Real.sqrt (Real.log (1 / ε) + Real.log ℓ) →
        C * Real.sqrt (N * d : ℕ) * κ * (((MlweD.M8 m N k q δ : ℕ) + 1) * N) ^ ((1 : ℝ) / 4) ≤ α * q →
        (latData8 X D).toW.Dist c k q α m δ →
        (latData8 X D).toW.OutW c d ε (C * (N * d : ℕ) * κ / α *
          (((MlweD.M8 m N k q δ : ℕ) + 1) * N) ^ ((1 : ℝ) / 4)) ∧
        (((MlweD.M8 m N k q δ : ℕ) + 1) * N) ^ ((1 : ℝ) / 4) ≤
          4 * N * (m * k * q * Real.log (16 * N * k * q)) ^ ((1 : ℝ) / 4) / Real.sqrt δ :=
  theorem7_model (latData8 X D) hC1 hCe hW hP hK (latData8_outMono X D) (latData8_initOut X D) h22
    (smooth_latData8 X D hS)


/-! ## Non-vacuity of Lemma 8 -/

/-- The smoothing estimate holds in the world `instK`: the law of the torus point is exactly
uniform there. -/
theorem instK_smooth : Smooth8 instK := by
  intro c N k m q α δ _ _ _ _ _ hm _ _ hδ0 _ _
  have hP := instK_Pnu c q α
  show tv (Pnu (algK c q).ι ((algK c q).ν α)) (fun _ => (Fintype.card (algK c q).T : ℝ)⁻¹) ≤ _
  rw [hP]
  have : tv (fun _ : (algK c q).T => (Fintype.card (algK c q).T : ℝ)⁻¹)
      (fun _ : (algK c q).T => (Fintype.card (algK c q).T : ℝ)⁻¹) = 0 := by simp [tv]
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  rw [this]
  positivity

lemma pr5 : pr 5 = 5 := by unfold pr; simp; decide

lemma card_T45 : Fintype.card (Ufam 4 → ZMod (pr 5)) = 25 := by
  rw [Fintype.card_fun, ZMod.card, card_Ufam, pr5]
  norm_num [Nat.totient]
  decide

lemma card_S45 : Fintype.card (Fin 1 → Ufam 4 → ZMod (pr 5)) = 25 := by
  rw [Fintype.card_fun, card_T45]; simp

/-- A `δ`-distinguisher for `δ = 1/1000` at `c = 4`, `k = m = 1`, `q = 5`, `α = 1`. -/
theorem dist_instK_45 : instK.toW.Dist 4 1 5 1 1 (1 / 1000) := by
  have hgap := instK_test_gap 4 1 5 0 1
  rw [card_T45, card_S45] at hgap
  have hnu : nuK 4 5 1 0 = 2 / 26 := by
    unfold nuK; rw [card_T45]; simp; norm_num
  rw [hnu] at hgap
  refine ⟨test0, ?_, trivial, ?_⟩
  · intro x
    unfold test0
    split_ifs <;> simp
  · rw [hgap]
    norm_num [abs_of_pos]

/-- The numerical condition of Lemma 8 holds for these parameters. -/
theorem cond8_45 : MlweD.Lemma8Cond 2 1 5 1 (1 / 1000) := by
  unfold MlweD.Lemma8Cond
  have h5 : Real.log 5 ≤ 4 := by
    have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 5); linarith
  have h20 : Real.log (20 * (1 : ℕ) / (1 / 1000)) ≤ 10 := by
    rw [Real.log_le_iff_le_exp (by norm_num)]
    have he : (2.7 : ℝ) ^ 10 ≤ Real.exp 10 := by
      have h1 : (2.7 : ℝ) ≤ Real.exp 1 := by
        have := Real.exp_one_gt_d9; linarith
      calc (2.7 : ℝ) ^ 10 ≤ Real.exp 1 ^ 10 := pow_le_pow_left₀ (by norm_num) h1 10
        _ = Real.exp 10 := by rw [← Real.exp_nat_mul]; norm_num
    refine le_trans ?_ he
    norm_num
  have hpi : (3 : ℝ) ≤ π := Real.pi_gt_three.le
  have h2pi : 2 / π ≤ 2 / 3 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) hpi
  have hin : ((2 : ℕ) : ℝ) * Real.log 5 + Real.log (20 * ((1 : ℕ) : ℝ) / (1 / 1000)) + 1 ≤ 19 := by
    push_cast at h20 ⊢; linarith
  have hpos : 0 ≤ ((2 : ℕ) : ℝ) * Real.log 5 + Real.log (20 * ((1 : ℕ) : ℝ) / (1 / 1000)) + 1 := by
    have : 0 ≤ Real.log 5 := Real.log_nonneg (by norm_num)
    have : 0 ≤ Real.log (20 * ((1 : ℕ) : ℝ) / (1 / 1000)) := Real.log_nonneg (by norm_num)
    positivity
  calc 2 / π * (((2 : ℕ) : ℝ) * Real.log 5 + Real.log (20 * ((1 : ℕ) : ℝ) / (1 / 1000)) + 1)
      ≤ 2 / 3 * 19 := mul_le_mul h2pi hin hpos (by norm_num)
    _ ≤ 1 ^ 2 * ((5 : ℕ) : ℝ) ^ 2 := by norm_num

/-- **Non-vacuity of Lemma 8 in the lattice world.** For `c = 4`, `N = 2`, `k = m = 1`, `q = 5`,
`α = 1`, `δ = 1/1000`, in the world with algebra `instK` and output predicate that of `ℤ^d`, all
hypotheses of `lemma8_lattice` hold (the smoothing estimate, `q` prime with `q ≡ 1 mod c`, the
numerical condition and a `δ`-distinguisher), and the conclusion gives a `3/4`-solver. -/
theorem lemma8_lattice_content :
    Smooth8 instK ∧ MlweD.Lemma8Cond 2 1 5 1 (1 / 1000) ∧
      (latData8 instK MlweJ.D0).toW.Dist 4 1 5 1 1 (1 / 1000) ∧
      (latData8 instK MlweJ.D0).toW.Solv 4 1 5 1 (MlweD.M8 1 2 1 5 (1 / 1000)) (3 / 4) := by
  refine ⟨instK_smooth, cond8_45, dist_instK_45, ?_⟩
  exact lemma8_lattice instK MlweJ.D0 instK_smooth 4 2 1 1 5 1 (1 / 1000) (by norm_num)
    (by decide) (by norm_num) (by decide) le_rfl le_rfl one_pos le_rfl (by norm_num) (by norm_num)
    cond8_45 dist_instK_45


/-! ## Lemma 3(b): non-vacuity and necessity of the commutation -/

/-- All hypotheses of `lemma3b_lattice` hold for `G = ℂ` and `Γ = id` (slot `j = 0` of `M = 1`),
and the conclusion holds. -/
theorem lemma3b_lattice_content :
    (∀ (c : ℂ) (v : ℂ × ℂ), (LinearMap.id : (ℂ × ℂ) →ₗ[ℝ] (ℂ × ℂ)) (c • v) =
      c • (LinearMap.id : (ℂ × ℂ) →ₗ[ℝ] (ℂ × ℂ)) v) ∧
    ∃ g : ℝ, (∀ z : ℂ, ((LinearMap.id : (ℂ × ℂ) →ₗ[ℝ] (ℂ × ℂ)) (0, z)).2 = g * z) := by
  obtain ⟨h1, g, hg, -⟩ := lemma3b_lattice 1 0 (G := ℂ) (fun a b => (starRingEnd ℂ a * b).re)
    (fun g => by simp) (LinearMap.id) (fun v => rfl) (fun x y => rfl)
  exact ⟨h1, g, hg⟩

/-- Without commutation with the rotation the conclusion fails: complex conjugation of the plane
is self-adjoint but not a real multiple of the identity. -/
theorem lemma3b_lattice_needs_commute : ¬ ∃ g : ℝ, ∀ z : ℂ, starRingEnd ℂ z = g * z :=
  MlweA.lemma3b_needs_commute

/-- **Lemma 2 (a test from a solver)** on the lattice `ℤ^N`: part (a), for the acceptance of the
test at the slot noise `ν_r` (parts (b) and the uniform case are `lemma2b_lattice` and
`lemma2b_uniform_lattice`). -/
alias lemma2_lattice := lemma2a_lattice

/-- **Lemma 3 (rotations and slots)** on the lattice `ℤ^N`: part (a) for the rotations `x^J`
(parts: `lemma3a_lattice_uniform` for uniform samples, `lemma3b_lattice` for the slots). -/
alias lemma3_lattice := lemma3a_lattice

end MlweM
