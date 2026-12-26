import LVUnique.DetLemma
import LVUnique.Port.PiDensity

/-!
# Splitting a Gaussian matrix along a vector

A Gaussian matrix `G` is the sum of its part `G P` orthogonal to a fixed vector `x` and an independent rank one part. This gives the
joint law of `(1 - K G) x` and `det (1 - K G)`: the first has an explicit density, and given its value `b` the matrix `1 - K G` has the
law of `P + b xᵀ / |x|² - K G P`.
-/

namespace LVUnique

open Matrix MeasureTheory ProbabilityTheory Set WithLp
open scoped NNReal ENNReal RealInnerProductSpace
open Cslib.Probability (gaussProd)

noncomputable section

/-- The projection onto the orthogonal complement of `x`. -/
def proj {k : ℕ} (x : Fin k → ℝ) : Matrix (Fin k) (Fin k) ℝ := 1 - (x ⬝ᵥ x)⁻¹ • vecMulVec x x

/-- The matrix `1 - K G` with its value at `x` replaced by `b`. -/
def condMat {k : ℕ} (K : ℝ) (x b : Fin k → ℝ) (G : Matrix (Fin k) (Fin k) ℝ) : Matrix (Fin k) (Fin k) ℝ :=
  proj x + (x ⬝ᵥ x)⁻¹ • vecMulVec b x - K • (G * proj x)

/-- The mean of the negative part of the determinant of `1 - K G`, given `(1 - K G) x = b`. -/
def condDet {k : ℕ} (K : ℝ) (S : ℕ) (x b : Fin k → ℝ) : ℝ≥0∞ :=
  ∫⁻ G, ENNReal.ofReal (-(condMat K x b (Matrix.of G)).det) ∂DetProof.law k S

/-- The variance of the coordinates of `(1 - K G) x`. -/
def rowVar {k : ℕ} (K : ℝ) (S : ℕ) (x : Fin k → ℝ) : ℝ≥0 := Real.toNNReal (K ^ 2 * (x ⬝ᵥ x) / S)

/-- The density of `(1 - K G) x` at `b`. -/
def dens {k : ℕ} (K : ℝ) (S : ℕ) (x b : Fin k → ℝ) : ℝ≥0∞ := ENNReal.ofReal (gaussProd x (rowVar K S x) b)

namespace SplitProof

abbrev entry (S : ℕ) := gaussianReal 0 (1 / (S : ℝ≥0))

variable {k S : ℕ} {K : ℝ} {ι β α : Type} [Fintype ι] [Fintype β] [MeasurableSpace α]

/-- A matrix `B` with `B Bᵀ = 1` maps independent centred Gaussians of equal variance to such a family. -/
lemma coisoLaw [DecidableEq β] (B : Matrix β ι ℝ) (hB : B * Bᵀ = 1) (s : ℝ≥0) :
    MeasurePreserving (fun r : ι → ℝ => B *ᵥ r) (Measure.pi fun _ => gaussianReal 0 s)
      (Measure.pi fun _ => gaussianReal 0 s) := by
  have hm : Measurable (fun r : ι → ℝ => B *ᵥ r) :=
    (Continuous.matrix_mulVec continuous_const continuous_id).measurable
  refine ⟨hm, ?_⟩
  apply (MeasurableEquiv.toLp 2 (β → ℝ)).map_measurableEquiv_injective
  change Measure.map (toLp 2) _ = Measure.map (toLp 2) _
  apply Measure.ext_of_charFun (E := EuclideanSpace ℝ β)
  funext u
  have hu : charFun (((Measure.pi fun _ : ι => gaussianReal 0 s).map fun r => B *ᵥ r).map (toLp 2)) u =
      charFun ((Measure.pi fun _ : ι => gaussianReal 0 s).map (toLp 2)) (toLp 2 (Bᵀ *ᵥ ofLp u)) := by
    rw [Measure.map_map (by fun_prop) hm, charFun_apply, charFun_apply,
      integral_map ((measurable_toLp 2 _).comp hm).aemeasurable (by fun_prop),
      integral_map (measurable_toLp 2 _).aemeasurable (by fun_prop)]
    congr 1
    funext r
    have he : ⟪(toLp 2 (B *ᵥ r) : EuclideanSpace ℝ β), u⟫ =
        ⟪(toLp 2 r : EuclideanSpace ℝ ι), toLp 2 (Bᵀ *ᵥ ofLp u)⟫ := by
      rw [DetProof.ip, DetProof.ip]
      change (B *ᵥ r) ⬝ᵥ ofLp u = r ⬝ᵥ (Bᵀ *ᵥ ofLp u)
      rw [Matrix.mulVec_transpose, dotProduct_comm r, ← dotProduct_mulVec, dotProduct_comm]
    simp only [Function.comp_apply, he]
  have hn : ∑ i, (Bᵀ *ᵥ ofLp u) i ^ 2 = ∑ i, u i ^ 2 := by
    have h : (Bᵀ *ᵥ ofLp u) ⬝ᵥ (Bᵀ *ᵥ ofLp u) = ofLp u ⬝ᵥ ofLp u := by
      rw [dotProduct_mulVec, vecMul_transpose, mulVec_mulVec, hB, one_mulVec]
    simpa only [dotProduct, ← sq] using h
  rw [hu]
  simp_rw [charFun_pi, charFun_gaussianReal, ← Complex.exp_sum]
  congr 1
  have hc : ∑ i, ((Bᵀ *ᵥ ofLp u) i : ℂ) ^ 2 = ∑ i, (u i : ℂ) ^ 2 := by exact_mod_cast hn
  simp only [Complex.ofReal_zero, mul_zero, zero_mul, zero_sub, Finset.sum_neg_distrib, ← Finset.sum_div,
    ← Finset.mul_sum, hc]

lemma dot_pos {x : Fin k → ℝ} (hk : 0 < k) (hx : ∀ i, 0 < x i) : 0 < x ⬝ᵥ x :=
  Finset.sum_pos (fun i _ => mul_pos (hx i) (hx i)) ⟨⟨0, hk⟩, Finset.mem_univ _⟩

lemma proj_transpose (x : Fin k → ℝ) : (proj x)ᵀ = proj x := by
  rw [proj, transpose_sub, transpose_smul, transpose_vecMulVec, transpose_one]

lemma proj_mulVec {x : Fin k → ℝ} (hx : 0 < x ⬝ᵥ x) : proj x *ᵥ x = 0 := by
  funext i
  simp [proj, sub_mulVec, smul_mulVec, vecMulVec_mulVec]
  field_simp
  simp

lemma proj_sq {x : Fin k → ℝ} (hx : 0 < x ⬝ᵥ x) :
    proj x * proj x + (x ⬝ᵥ x)⁻¹ • vecMulVec x x = 1 := by
  have h : proj x * vecMulVec x x = 0 := by
    rw [mul_vecMulVec, proj_mulVec hx, zero_vecMulVec]
  calc
    _ = proj x * (1 - (x ⬝ᵥ x)⁻¹ • vecMulVec x x) + (x ⬝ᵥ x)⁻¹ • vecMulVec x x := by rfl
    _ = 1 := by rw [Matrix.mul_sub, Matrix.mul_one, Matrix.mul_smul, h, smul_zero, sub_zero, proj]; abel

/-- The matrix with orthogonal part `G P` and component `g` along `x`. -/
def merge (x : Fin k → ℝ) (z : (Fin k → Fin k → ℝ) × (Fin k → ℝ)) : Fin k → Fin k → ℝ :=
  fun i j => (proj x *ᵥ z.1 i) j + z.2 i * ((√(x ⬝ᵥ x))⁻¹ * x j)

lemma rowLaw {x : Fin k → ℝ} (hx : 0 < x ⬝ᵥ x) (S : ℕ) :
    MeasurePreserving (fun p : (Fin k → ℝ) × ℝ => fun j => (proj x *ᵥ p.1) j + p.2 * ((√(x ⬝ᵥ x))⁻¹ * x j))
      ((Measure.pi fun _ => entry S).prod (entry S)) (Measure.pi fun _ => entry S) := by
  let c : Fin k → ℝ := (√(x ⬝ᵥ x))⁻¹ • x
  let B : Matrix (Fin k) (Fin k ⊕ Unit) ℝ := fromCols (proj x) (replicateCol Unit c)
  have hB : B * Bᵀ = 1 := by
    have hc : replicateCol Unit c * (replicateCol Unit c)ᵀ = (x ⬝ᵥ x)⁻¹ • vecMulVec x x := by
      ext i j
      have hs : √(x ⬝ᵥ x) * √(x ⬝ᵥ x) = x ⬝ᵥ x := Real.mul_self_sqrt hx.le
      simp only [Matrix.mul_apply, replicateCol_apply, transpose_apply, Finset.univ_unique, Finset.sum_singleton,
        c, Pi.smul_apply, smul_eq_mul, Matrix.smul_apply, vecMulVec_apply]
      rw [show (x ⬝ᵥ x)⁻¹ = (√(x ⬝ᵥ x))⁻¹ * (√(x ⬝ᵥ x))⁻¹ by rw [← mul_inv, hs]]
      ring
    rw [transpose_fromCols, fromCols_mul_fromRows, proj_transpose, hc, proj_sq hx]
  have h1 := coisoLaw B hB (1 / (S : ℝ≥0))
  have h2 : MeasurePreserving (fun p : (Fin k → ℝ) × ℝ => (Sum.elim p.1 fun _ : Unit => p.2))
      ((Measure.pi fun _ => entry S).prod (entry S)) (Measure.pi fun _ : Fin k ⊕ Unit => entry S) := by
    have a := measurePreserving_sumPiEquivProdPi_symm (fun _ : Fin k ⊕ Unit => entry S)
    have b := (MeasurePreserving.id (Measure.pi fun _ : Fin k => entry S)).prod
      (measurePreserving_funUnique (entry S) Unit).symm
    have he : (fun p : (Fin k → ℝ) × ℝ => (Sum.elim p.1 fun _ : Unit => p.2)) =
        (MeasurableEquiv.sumPiEquivProdPi fun _ : Fin k ⊕ Unit => ℝ).symm ∘
          Prod.map id (MeasurableEquiv.funUnique Unit ℝ).symm := by
      funext p i
      rcases i with i | i <;> rfl
    rw [he]
    exact a.comp b
  have he : (fun p : (Fin k → ℝ) × ℝ => fun j => (proj x *ᵥ p.1) j + p.2 * ((√(x ⬝ᵥ x))⁻¹ * x j)) =
      (fun r => B *ᵥ r) ∘ fun p => (Sum.elim p.1 fun _ : Unit => p.2) := by
    funext p j
    simp only [Function.comp_apply, B, fromCols_mulVec_sumElim, Pi.add_apply]
    congr 1
    simp [mulVec, dotProduct, c, mul_comm]
  rw [he]
  exact h1.comp h2

lemma splitLaw {x : Fin k → ℝ} (hx : 0 < x ⬝ᵥ x) (S : ℕ) :
    MeasurePreserving (merge x) ((DetProof.law k S).prod (Measure.pi fun _ => entry S)) (DetProof.law k S) :=
  (measurePreserving_pi (fun _ : Fin k => (Measure.pi fun _ : Fin k => entry S).prod (entry S))
    (fun _ => Measure.pi fun _ : Fin k => entry S)
    (f := fun _ p => fun j => (proj x *ᵥ p.1) j + p.2 * ((√(x ⬝ᵥ x))⁻¹ * x j)) (fun _ => rowLaw hx S)).comp
    (measurePreserving_arrowProdEquivProdArrow (Fin k → ℝ) ℝ (Fin k)
      (fun _ => Measure.pi fun _ : Fin k => entry S) (fun _ => entry S)).symm

lemma sqrt_inv {q : ℝ} (hq : 0 < q) : (√q)⁻¹ = q⁻¹ * √q := by
  have h := Real.mul_self_sqrt hq.le
  have : √q ≠ 0 := (Real.sqrt_pos.mpr hq).ne'
  field_simp
  rw [sq, h]

lemma merge_mulVec {x : Fin k → ℝ} (hx : 0 < x ⬝ᵥ x) (G : Fin k → Fin k → ℝ) (g : Fin k → ℝ) :
    (1 - K • Matrix.of (merge x (G, g))) *ᵥ x = x - (K * √(x ⬝ᵥ x)) • g := by
  have h0 (v : Fin k → ℝ) : (proj x *ᵥ v) ⬝ᵥ x = 0 := by
    rw [dotProduct_comm, dotProduct_mulVec, ← mulVec_transpose, proj_transpose, proj_mulVec hx, zero_dotProduct]
  have hs := Real.mul_self_sqrt hx.le
  have hs0 : √(x ⬝ᵥ x) ≠ 0 := (Real.sqrt_pos.mpr hx).ne'
  have h1 : Matrix.of (merge x (G, g)) *ᵥ x = √(x ⬝ᵥ x) • g := by
    funext i
    change ∑ j, ((proj x *ᵥ G i) j + g i * ((√(x ⬝ᵥ x))⁻¹ * x j)) * x j = √(x ⬝ᵥ x) * g i
    have h2 : ∑ j, ((proj x *ᵥ G i) j + g i * ((√(x ⬝ᵥ x))⁻¹ * x j)) * x j =
        (proj x *ᵥ G i) ⬝ᵥ x + g i * (√(x ⬝ᵥ x))⁻¹ * (x ⬝ᵥ x) := by
      simp only [dotProduct, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun j _ => by ring
    rw [h2, h0, zero_add]
    calc
      _ = g i * (√(x ⬝ᵥ x))⁻¹ * (√(x ⬝ᵥ x) * √(x ⬝ᵥ x)) := by rw [hs]
      _ = _ := by field_simp
  rw [sub_mulVec, one_mulVec, smul_mulVec, h1, smul_smul]

lemma merge_condMat {x : Fin k → ℝ} (hx : 0 < x ⬝ᵥ x) (G : Fin k → Fin k → ℝ) (g : Fin k → ℝ) :
    1 - K • Matrix.of (merge x (G, g)) = condMat K x (x - (K * √(x ⬝ᵥ x)) • g) (Matrix.of G) := by
  ext i j
  have h1 : (Matrix.of G * proj x) i j = (proj x *ᵥ G i) j := by
    rw [← proj_transpose x, mulVec_transpose, proj_transpose]
    rfl
  simp only [condMat, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, vecMulVec_apply, h1, Pi.sub_apply,
    Pi.smul_apply, smul_eq_mul]
  simp only [Matrix.of_apply, merge]
  rw [sqrt_inv hx]
  generalize (proj x *ᵥ G i) j = a
  simp only [proj, Matrix.sub_apply, Matrix.smul_apply, vecMulVec_apply, smul_eq_mul]
  ring

lemma rowVar_ne {x : Fin k → ℝ} (hS : 0 < S) (hK : 0 < K) (hx : 0 < x ⬝ᵥ x) : rowVar K S x ≠ 0 := by
  have : (0 : ℝ) < K ^ 2 * (x ⬝ᵥ x) / S := by positivity
  exact (Real.toNNReal_pos.mpr this).ne'

lemma valueLaw {x : Fin k → ℝ} (hS : 0 < S) (hK : 0 < K) (hx : 0 < x ⬝ᵥ x) :
    MeasurePreserving (fun g : Fin k → ℝ => x - (K * √(x ⬝ᵥ x)) • g) (Measure.pi fun _ => entry S)
      (volume.withDensity (dens K S x)) := by
  have h1 (i : Fin k) : MeasurePreserving (fun t : ℝ => x i - K * √(x ⬝ᵥ x) * t) (entry S)
      (gaussianReal (x i) (rowVar K S x)) := by
    have a : MeasurePreserving (fun t : ℝ => K * √(x ⬝ᵥ x) * t) (entry S) (gaussianReal 0 (rowVar K S x)) := by
      refine ⟨by fun_prop, ?_⟩
      rw [gaussianReal_map_const_mul, mul_zero]
      congr 1
      rw [← NNReal.coe_inj, rowVar, Real.coe_toNNReal _ (by positivity)]
      change (K * √(x ⬝ᵥ x)) ^ 2 * ((1 / (S : ℝ≥0) : ℝ≥0) : ℝ) = _
      rw [mul_pow, Real.sq_sqrt hx.le]
      push_cast
      ring
    have b : MeasurePreserving (fun t : ℝ => x i - t) (gaussianReal 0 (rowVar K S x))
        (gaussianReal (x i) (rowVar K S x)) := by
      refine ⟨by fun_prop, ?_⟩
      rw [gaussianReal_map_const_sub, sub_zero]
    exact b.comp a
  have h2 := measurePreserving_pi (fun _ : Fin k => entry S) (fun i => gaussianReal (x i) (rowVar K S x)) h1
  rw [Cslib.Probability.pi_gaussianReal_eq_withDensity x (rowVar_ne hS hK hx)] at h2
  exact h2

lemma meas_det {f : α → Matrix (Fin k) (Fin k) ℝ} (h : ∀ i j, Measurable fun a => f a i j) :
    Measurable fun a => (f a).det := by
  simp only [det_apply]
  exact Finset.measurable_fun_sum _ fun σ _ =>
    (Finset.measurable_fun_prod _ fun i _ => h (σ i) i).const_smul (Equiv.Perm.sign σ)

lemma meas_dot {f g : α → Fin k → ℝ} (hf : Measurable f) (hg : Measurable g) :
    Measurable fun a => f a ⬝ᵥ g a :=
  Finset.measurable_fun_sum _ fun i _ =>
    ((measurable_pi_apply i).comp hf).mul ((measurable_pi_apply i).comp hg)

lemma condMat_meas (K : ℝ) (i j : Fin k) :
    Measurable fun p : ((Fin k → ℝ) × (Fin k → ℝ)) × (Fin k → Fin k → ℝ) =>
      condMat K p.1.1 p.1.2 (Matrix.of p.2) i j := by
  have hx (l : Fin k) : Measurable fun p : ((Fin k → ℝ) × (Fin k → ℝ)) × (Fin k → Fin k → ℝ) => p.1.1 l := by
    fun_prop
  have hb (l : Fin k) : Measurable fun p : ((Fin k → ℝ) × (Fin k → ℝ)) × (Fin k → Fin k → ℝ) => p.1.2 l := by
    fun_prop
  have hG (l : Fin k) : Measurable fun p : ((Fin k → ℝ) × (Fin k → ℝ)) × (Fin k → Fin k → ℝ) => p.2 i l := by
    fun_prop
  have hq : Measurable fun p : ((Fin k → ℝ) × (Fin k → ℝ)) × (Fin k → Fin k → ℝ) => (p.1.1 ⬝ᵥ p.1.1)⁻¹ :=
    (meas_dot (by fun_prop) (by fun_prop)).inv
  have hp (l m : Fin k) : Measurable fun p : ((Fin k → ℝ) × (Fin k → ℝ)) × (Fin k → Fin k → ℝ) =>
      proj p.1.1 l m := by
    simp only [proj, Matrix.sub_apply, Matrix.smul_apply, vecMulVec_apply, smul_eq_mul]
    exact measurable_const.sub (hq.mul ((hx l).mul (hx m)))
  simp only [condMat, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, vecMulVec_apply, Matrix.mul_apply,
    Matrix.of_apply, smul_eq_mul]
  exact ((hp i j).add (hq.mul ((hb i).mul (hx j)))).sub
    ((Finset.measurable_fun_sum _ fun l _ => (hG l).mul (hp l j)).const_mul K)

lemma negDet_meas (K : ℝ) :
    Measurable fun p : ((Fin k → ℝ) × (Fin k → ℝ)) × (Fin k → Fin k → ℝ) =>
      ENNReal.ofReal (-(condMat K p.1.1 p.1.2 (Matrix.of p.2)).det) :=
  (meas_det (condMat_meas K)).neg.ennreal_ofReal

lemma condDet_meas (K : ℝ) (S : ℕ) :
    Measurable fun p : (Fin k → ℝ) × (Fin k → ℝ) => condDet K S p.1 p.2 :=
  (negDet_meas K).lintegral_prod_right'

lemma dens_meas (K : ℝ) (S : ℕ) : Measurable fun p : (Fin k → ℝ) × (Fin k → ℝ) => dens K S p.1 p.2 := by
  have hq : Measurable fun p : (Fin k → ℝ) × (Fin k → ℝ) => ((rowVar K S p.1 : ℝ≥0) : ℝ) :=
    (((meas_dot measurable_fst measurable_fst).const_mul _).div_const _).real_toNNReal.coe_nnreal_real
  simp only [dens, Cslib.Probability.gaussProd_eq]
  refine Measurable.ennreal_ofReal (((hq.const_mul _).sqrt.inv.pow_const _).mul (Measurable.exp ?_))
  exact (Finset.measurable_fun_sum _ fun i _ => by fun_prop).neg.div (hq.const_mul _)

end SplitProof

attribute [irreducible] condDet dens

end

end LVUnique
