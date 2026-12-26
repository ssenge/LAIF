import LVUnique.Support
import LVUnique.Port.PiDensity

/-!
# Regularity of the solutions for almost every matrix

A function of the matrix that is a polynomial along every line through the origin and does not vanish at the origin is nonzero almost
everywhere. Applied to a determinant and to its numerators, this shows that every solution has a nonzero determinant and no coordinate
exactly at the threshold of invasion.
-/

namespace LVUnique

open Matrix MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal
open private det_support_eq from LVUnique.Support

noncomputable section

namespace RegProof

variable {S : ℕ} {K : ℝ}

abbrev Arr (S : ℕ) := Fin S → Fin S → ℝ

/-- A function on the line that is given by a polynomial. -/
def IsPoly (g : ℝ → ℝ) : Prop := ∃ p : Polynomial ℝ, ∀ t, g t = p.eval t

lemma IsPoly.const (c : ℝ) : IsPoly fun _ => c := ⟨Polynomial.C c, fun t => by simp⟩

lemma IsPoly.id : IsPoly fun t => t := ⟨Polynomial.X, fun t => by simp⟩

lemma IsPoly.add {f g : ℝ → ℝ} (hf : IsPoly f) (hg : IsPoly g) : IsPoly fun t => f t + g t := by
  obtain ⟨p, hp⟩ := hf
  obtain ⟨q, hq⟩ := hg
  exact ⟨p + q, fun t => by simp only [hp, hq, Polynomial.eval_add]⟩

lemma IsPoly.mul {f g : ℝ → ℝ} (hf : IsPoly f) (hg : IsPoly g) : IsPoly fun t => f t * g t := by
  obtain ⟨p, hp⟩ := hf
  obtain ⟨q, hq⟩ := hg
  exact ⟨p * q, fun t => by simp only [hp, hq, Polynomial.eval_mul]⟩

lemma IsPoly.sum {ι : Type} (s : Finset ι) {f : ι → ℝ → ℝ} (hf : ∀ i, IsPoly (f i)) :
    IsPoly fun t => ∑ i ∈ s, f i t := by
  choose p hp using hf
  exact ⟨∑ i ∈ s, p i, fun t => by simp only [hp, Polynomial.eval_finsetSum]⟩

lemma IsPoly.det {ι : Type} [Fintype ι] [DecidableEq ι] {M : ℝ → Matrix ι ι ℝ} (h : ∀ i j, IsPoly fun t => M t i j) :
    IsPoly fun t => (M t).det := by
  choose p hp using h
  refine ⟨(Matrix.of p).det, fun t => ?_⟩
  have e : M t = (Polynomial.evalRingHom t).mapMatrix (Matrix.of p) := by
    ext i j
    exact hp i j t
  change (M t).det = _
  rw [e, ← RingHom.map_det]
  rfl

/-- A function that is a polynomial along every line through the origin and nonzero at the origin is nonzero almost everywhere. -/
lemma ae_ne_of_ray {f : Arr S → ℝ} (hf : Measurable f) (hp : ∀ G, IsPoly fun t => f (t • G)) (h0 : f 0 ≠ 0) :
    ∀ᵐ G ∂(volume : Measure (Arr S)), f G ≠ 0 := by
  have hm : MeasurableSet {z : ℝ × Arr S | f (z.1 • z.2) ≠ 0} :=
    (measurableSet_eq_fun (hf.comp (measurable_fst.smul measurable_snd)) measurable_const).compl
  have h1 : ∀ᵐ G ∂(volume : Measure (Arr S)), ∀ᵐ t ∂(volume : Measure ℝ), f (t • G) ≠ 0 := by
    refine Filter.Eventually.of_forall fun G => ?_
    obtain ⟨p, hp⟩ := hp G
    have hp0 : p ≠ 0 := by
      intro h
      have : f ((0 : ℝ) • G) = p.eval 0 := hp 0
      rw [zero_smul, h, Polynomial.eval_zero] at this
      exact h0 this
    have hfin : {t : ℝ | p.eval t = 0}.Finite := Polynomial.finite_setOf_isRoot hp0
    refine (measure_mono_null ?_ (hfin.measure_zero volume) : volume {t : ℝ | f (t • G) ≠ 0}ᶜ = 0)
    intro t ht
    have ht : ¬ f (t • G) ≠ 0 := ht
    exact (hp t).symm.trans (not_not.mp ht)
  have h2 := (Measure.ae_ae_comm (p := fun (t : ℝ) (G : Arr S) => f (t • G) ≠ 0) hm).mpr h1
  obtain ⟨t, ht, ht0⟩ := (h2.and (Measure.ae_ne volume (0 : ℝ))).exists
  have h3 : volume ((fun G : Arr S => t • G) ⁻¹' {G | f G ≠ 0}ᶜ) = 0 := ht
  rw [Measure.addHaar_preimage_smul volume ht0] at h3
  refine (mul_eq_zero.mp h3).resolve_left ?_
  rw [ENNReal.ofReal_eq_zero, not_le]
  exact abs_pos.mpr (inv_ne_zero (pow_ne_zero _ ht0))

lemma gaussMat_ac (hS : 0 < S) : gaussMat S ≪ (volume : Measure (Arr S)) := by
  have hv : (1 / (S : ℝ≥0)) ≠ 0 := by positivity
  have h := Cslib.Probability.pi_gaussianReal_eq_withDensity (fun _ : Fin S => (0 : ℝ)) hv
  let ν : Measure (Fin S → ℝ) :=
    volume.withDensity fun x => ENNReal.ofReal (Cslib.Probability.gaussProd (fun _ => 0) (1 / (S : ℝ≥0)) x)
  have h : (Measure.pi fun _ : Fin S => gaussianReal 0 (1 / (S : ℝ≥0))) = ν := h
  have : SigmaFinite ν := by
    rw [← h]
    infer_instance
  rw [gaussMat, h]
  change Measure.pi (fun _ : Fin S => ν) ≪ _
  rw [Measure.pi_withDensity fun _ => (Cslib.Probability.measurable_gaussProd _ _).ennreal_ofReal]
  exact withDensity_absolutelyContinuous _ _

lemma subM_cont (K : ℝ) (A : Finset (Fin S)) : Continuous (subM K A) := by
  apply continuous_matrix
  intro i j
  change Continuous fun G : Arr S => (1 : Matrix A A ℝ) i j - K * G i j
  fun_prop

lemma subM_poly (K : ℝ) (A : Finset (Fin S)) (G : Arr S) (i j : A) : IsPoly fun t => subM K A (t • G) i j := by
  change IsPoly fun t => (1 : Matrix A A ℝ) i j - K * (t * G i j)
  have h : (fun t => (1 : Matrix A A ℝ) i j - K * (t * G i j)) =
      fun t => (1 : Matrix A A ℝ) i j + t * (-(K * G i j)) := by
    funext t
    ring
  rw [h]
  exact (IsPoly.const _).add (IsPoly.id.mul (IsPoly.const _))

lemma subM_zero (K : ℝ) (A : Finset (Fin S)) : subM K A 0 = 1 := by
  ext i j
  change (1 : Matrix A A ℝ) i j - K * 0 = _
  rw [mul_zero, sub_zero]

/-- The growth rate of an absent species, times the determinant. -/
def rateNum (K : ℝ) (A : Finset (Fin S)) (i : Fin S) (G : Arr S) : ℝ :=
  (subM K A G).det + K * ∑ j : A, G i j * ((subM K A G).adjugate *ᵥ 1) j

lemma ae_det (hS : 0 < S) (K : ℝ) (A : Finset (Fin S)) : ∀ᵐ G ∂gaussMat S, (subM K A G).det ≠ 0 :=
  (gaussMat_ac hS).ae_le (ae_ne_of_ray (subM_cont K A).matrix_det.measurable
    (fun G => IsPoly.det (subM_poly K A G)) (by rw [subM_zero, det_one]; exact one_ne_zero))

lemma ae_rate (hS : 0 < S) (K : ℝ) (A : Finset (Fin S)) (i : Fin S) : ∀ᵐ G ∂gaussMat S, rateNum K A i G ≠ 0 := by
  refine (gaussMat_ac hS).ae_le (ae_ne_of_ray ?_ (fun G => ?_) ?_)
  · have hc : Continuous fun G => (subM K A G).adjugate *ᵥ (1 : A → ℝ) :=
      (subM_cont K A).matrix_adjugate.matrix_mulVec continuous_const
    unfold rateNum
    refine ((subM_cont K A).matrix_det.add (continuous_const.mul (continuous_finsetSum _ fun j _ => ?_))).measurable
    exact (show Continuous fun G : Arr S => G i j by fun_prop).mul ((continuous_apply j).comp hc)
  · unfold rateNum
    refine (IsPoly.det (subM_poly K A G)).add ((IsPoly.const K).mul (IsPoly.sum _ fun j => ?_))
    refine IsPoly.mul (f := fun t => (t • G) i j) (IsPoly.id.mul (IsPoly.const (G i j))) ?_
    simp only [mulVec, dotProduct, Pi.one_apply, mul_one, adjugate_apply]
    refine IsPoly.sum _ fun l => IsPoly.det fun a b => ?_
    by_cases ha : a = l
    · subst ha
      simp only [updateRow_self]
      exact IsPoly.const _
    · simp only [updateRow_ne ha]
      exact subM_poly K A G a b
  · have : rateNum K A i 0 = 1 := by
      simp [rateNum, subM_zero]
    rw [this]
    exact one_ne_zero

lemma rateNum_sol {G : Arr S} {x : Fin S → ℝ} (hx : IsSol K (Matrix.of G) x) {A : Finset (Fin S)}
    (ha : ∀ i, 0 < x i ↔ i ∈ A) (i : Fin S) :
    rateNum K A i G = (subM K A G).det * (1 + K * (Matrix.of G *ᵥ x) i) := by
  have hz (i) (hi : i ∉ A) : x i = 0 :=
    le_antisymm (le_of_not_gt (mt (ha i).mp hi)) ((le_max_left _ _).trans_eq (hx i).symm)
  have hs (i : Fin S) : (∑ j : A, G i j * x j) = (Matrix.of G *ᵥ x) i := by
    calc
      _ = ∑ j ∈ A, G i j * x j := Finset.sum_attach A (fun j => G i j * x j)
      _ = _ := Finset.sum_subset (Finset.subset_univ A) fun j _ hj => by rw [hz j hj, mul_zero]
  have hm : subM K A G *ᵥ (fun j : A => x j) = 1 := by
    rw [subM, Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec]
    funext i
    change x i - K * (∑ j : A, G i j * x j) = 1
    rw [hs]
    have hi := (ha i).mpr i.property
    rcases max_choice 0 (1 + K * (Matrix.of G *ᵥ x) i) with h | h
    · exact (hi.ne' ((hx i).trans h)).elim
    · exact sub_eq_iff_eq_add.mpr ((hx i).trans h)
  have hadj : (subM K A G).adjugate *ᵥ 1 = (subM K A G).det • fun j : A => x j := by
    rw [← hm, mulVec_mulVec, adjugate_mul, smul_mulVec, one_mulVec]
  rw [rateNum, hadj, ← hs, mul_add, mul_one, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Pi.smul_apply, smul_eq_mul]
  ring

end RegProof

open RegProof

/-- For almost every matrix every solution has a nonzero determinant on its support and no coordinate at the threshold of invasion. -/
theorem ae_regular {S : ℕ} (hS : 0 < S) (K : ℝ) :
    ∀ᵐ G ∂gaussMat S, ∀ x, IsSol K (Matrix.of G) x →
      detSupp K (Matrix.of G) x ≠ 0 ∧ ∀ i, 1 + K * (Matrix.of G *ᵥ x) i ≠ 0 := by
  have h1 : ∀ᵐ G ∂gaussMat S, ∀ A : Finset (Fin S), (subM K A G).det ≠ 0 := ae_all_iff.mpr (ae_det hS K)
  have h2 : ∀ᵐ G ∂gaussMat S, ∀ (A : Finset (Fin S)) (i : Fin S), rateNum K A i G ≠ 0 :=
    ae_all_iff.mpr fun A => ae_all_iff.mpr fun i => ae_rate hS K A i
  filter_upwards [h1, h2] with G hd hr x hx
  let A := Finset.univ.filter fun i => 0 < x i
  have ha (i) : 0 < x i ↔ i ∈ A := by simp [A]
  refine ⟨?_, fun i hi => hr A i ?_⟩
  · rw [det_support_eq K G x A ha]
    exact hd A
  · rw [rateNum_sol hx ha, hi, mul_zero]

end

end LVUnique
