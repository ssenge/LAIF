import Mathlib

/-!
# Compression of a rotation-commuting self-adjoint map to a plane

In a finite-dimensional real inner product space `E`, let `a, b` be orthonormal and let `Ei` be the
orthogonal projection onto their span. If an isometry `R` of `E` rotates this plane by an angle `θ`
with `sin θ ≠ 0`, and a self-adjoint map `Γ` commutes with `R`, then
`Ei Γ Ei = (1/2) tr(Ei Γ) Ei`.
-/

noncomputable section

namespace U11Y

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- The orthogonal projection onto the plane spanned by the orthonormal pair `a, b`. -/
def proj2 (a b : E) : E →L[ℝ] E :=
  (innerSL ℝ a).smulRight a + (innerSL ℝ b).smulRight b

@[simp] theorem proj2_apply (a b x : E) :
    proj2 a b x = inner ℝ a x • a + inner ℝ b x • b := by
  simp [proj2]

theorem proj2_symm (a b x y : E) : inner ℝ (proj2 a b x) y = inner ℝ x (proj2 a b y) := by
  simp only [proj2_apply, inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
    RCLike.conj_to_real]
  rw [real_inner_comm a x, real_inner_comm b x]
  rw [real_inner_comm x a, real_inner_comm x b]
  ring

theorem proj2_sa (a b : E) : IsSelfAdjoint (proj2 a b) :=
  (ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric).2 (fun x y => proj2_symm a b x y)

variable {a b : E}

theorem proj2_idem (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (hab : inner ℝ a b = 0) :
    proj2 a b ∘L proj2 a b = proj2 a b := by
  ext x
  have hba : inner ℝ b a = 0 := by rw [real_inner_comm]; exact hab
  have haa : inner ℝ a a = 1 := by rw [real_inner_self_eq_norm_sq, ha]; norm_num
  have hbb : inner ℝ b b = 1 := by rw [real_inner_self_eq_norm_sq, hb]; norm_num
  simp [proj2_apply, inner_add_right, inner_smul_right, hab, hba, ha, hb]

/-- The trace of `Ei ∘ T` for the plane projection is `⟨a, T a⟩ + ⟨b, T b⟩`. -/
theorem trace_proj2_comp (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (hab : inner ℝ a b = 0)
    (T : E →L[ℝ] E) :
    LinearMap.trace ℝ E (proj2 a b ∘L T).toLinearMap = inner ℝ a (T a) + inner ℝ b (T b) := by
  let o := stdOrthonormalBasis ℝ E
  rw [LinearMap.trace_eq_sum_inner _ o]
  simp only [ContinuousLinearMap.coe_coe, ContinuousLinearMap.coe_comp', Function.comp_apply,
    proj2_apply, inner_add_right, inner_smul_right]
  have h1 : ∀ c : E, ∑ i, inner ℝ (o i) c * inner ℝ c (T (o i)) = inner ℝ c (T c) := by
    intro c
    have h := o.sum_repr' c
    calc ∑ i, inner ℝ (o i) c * inner ℝ c (T (o i))
        = inner ℝ c (T (∑ i, inner ℝ (o i) c • o i)) := by
          simp only [map_sum, map_smul, inner_sum, inner_smul_right]
      _ = inner ℝ c (T c) := by rw [h]
  simp only [Finset.sum_add_distrib]
  rw [← h1 a, ← h1 b]
  congr 1 <;> exact Finset.sum_congr rfl (fun i _ => mul_comm _ _)

theorem inner_Gam_symm {Γ : E →L[ℝ] E} (hΓ : IsSelfAdjoint Γ) (x y : E) :
    inner ℝ x (Γ y) = inner ℝ y (Γ x) := by
  have := (ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.1 hΓ) x y
  simp only [ContinuousLinearMap.coe_coe] at this
  rw [← this, real_inner_comm]

/-- **Compression to the slot plane.** A self-adjoint map commuting with an isometry that rotates
the plane `span {a, b}` by an angle with nonzero sine satisfies `Ei Γ Ei = (1/2) tr(Ei Γ) Ei`. -/
theorem compress_scalar {c s : ℝ} {R Γ : E →L[ℝ] E} (ha : ‖a‖ = 1) (hb : ‖b‖ = 1)
    (hab : inner ℝ a b = 0) (hs : s ≠ 0) (hcs : c ^ 2 + s ^ 2 = 1)
    (hRa : R a = c • a + s • b) (hRb : R b = (-s) • a + c • b)
    (hRR : ContinuousLinearMap.adjoint R ∘L R = 1)
    (hΓ : IsSelfAdjoint Γ) (hcomm : Γ ∘L R = R ∘L Γ) :
    proj2 a b ∘L Γ ∘L proj2 a b =
      ((1 / 2 : ℝ) * LinearMap.trace ℝ E (proj2 a b ∘L Γ).toLinearMap) • proj2 a b := by
  have hba : inner ℝ b a = 0 := by rw [real_inner_comm]; exact hab
  have haa : inner ℝ a a = 1 := by rw [real_inner_self_eq_norm_sq, ha]; norm_num
  have hbb : inner ℝ b b = 1 := by rw [real_inner_self_eq_norm_sq, hb]; norm_num
  set Rt := ContinuousLinearMap.adjoint R with hRt
  have h1 : Rt (c • a + s • b) = a := by
    rw [← hRa]; exact congrArg (fun T => T a) hRR
  have h2 : Rt ((-s) • a + c • b) = b := by
    rw [← hRb]; exact congrArg (fun T => T b) hRR
  simp only [map_add, map_smul] at h1 h2
  have hcs' : (c ^ 2 + s ^ 2) • Rt a = Rt a := by rw [hcs, one_smul]
  have hcs'' : (c ^ 2 + s ^ 2) • Rt b = Rt b := by rw [hcs, one_smul]
  have hu : Rt a = c • a - s • b := by
    linear_combination (norm := module) c • h1 - s • h2 - hcs'
  have hv : Rt b = s • a + c • b := by
    linear_combination (norm := module) s • h1 + c • h2 - hcs''
  have hc1 : inner ℝ a (Γ (R a)) = inner ℝ (Rt a) (Γ a) := by
    rw [hRt, ContinuousLinearMap.adjoint_inner_left]
    have := congrArg (fun T => T a) hcomm
    simp only [ContinuousLinearMap.comp_apply] at this
    rw [this]
  have hc2 : inner ℝ b (Γ (R a)) = inner ℝ (Rt b) (Γ a) := by
    rw [hRt, ContinuousLinearMap.adjoint_inner_left]
    have := congrArg (fun T => T a) hcomm
    simp only [ContinuousLinearMap.comp_apply] at this
    rw [this]
  rw [hRa, hu] at hc1
  rw [hRa, hv] at hc2
  simp only [map_add, map_smul, inner_add_right, inner_smul_right, inner_sub_left,
    inner_add_left, inner_smul_left, RCLike.conj_to_real, map_sub] at hc1 hc2
  have sy := inner_Gam_symm hΓ a b
  have hgab : inner ℝ a (Γ b) = 0 := by
    have : s * (2 * inner ℝ a (Γ b)) = 0 := by rw [sy] at hc1 ⊢; linarith
    rcases mul_eq_zero.1 this with h | h
    · exact absurd h hs
    · linarith
  have hgba : inner ℝ b (Γ a) = 0 := by rw [← sy]; exact hgab
  have hgg : inner ℝ b (Γ b) = inner ℝ a (Γ a) := by
    have : s * (inner ℝ b (Γ b) - inner ℝ a (Γ a)) = 0 := by linarith
    rcases mul_eq_zero.1 this with h | h
    · exact absurd h hs
    · linarith
  rw [trace_proj2_comp ha hb hab, hgg]
  ext x
  simp only [ContinuousLinearMap.comp_apply, proj2_apply, map_add, map_smul,
    ContinuousLinearMap.smul_apply, inner_add_right, inner_smul_right, hgab, hgba, haa, hbb, hab, hba, hgg]
  module

/-- The quarter turn of the plane `span {a, b}` (`a ↦ b`, `b ↦ -a`), extended by the identity. -/
def quarter (a b : E) : E →L[ℝ] E :=
  ContinuousLinearMap.id ℝ E - proj2 a b +
    ((innerSL ℝ a).smulRight b - (innerSL ℝ b).smulRight a)

theorem quarter_apply (a b x : E) :
    quarter a b x = x - proj2 a b x + (inner ℝ a x • b - inner ℝ b x • a) := by
  simp [quarter]

theorem quarter_a (ha : ‖a‖ = 1) (hab : inner ℝ a b = 0) :
    quarter a b a = (0 : ℝ) • a + (1 : ℝ) • b := by
  have hba : inner ℝ b a = 0 := by rw [real_inner_comm]; exact hab
  have haa : inner ℝ a a = 1 := by rw [real_inner_self_eq_norm_sq, ha]; norm_num
  rw [quarter_apply, proj2_apply]
  simp [hba, ha]

theorem quarter_b (hb : ‖b‖ = 1) (hab : inner ℝ a b = 0) :
    quarter a b b = (-1 : ℝ) • a + (0 : ℝ) • b := by
  have hbb : inner ℝ b b = 1 := by rw [real_inner_self_eq_norm_sq, hb]; norm_num
  rw [quarter_apply, proj2_apply]
  simp [hab, hb]

theorem quarter_adjoint_mul (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (hab : inner ℝ a b = 0) :
    ContinuousLinearMap.adjoint (quarter a b) ∘L quarter a b = 1 := by
  have hba : inner ℝ b a = 0 := by rw [real_inner_comm]; exact hab
  have haa : inner ℝ a a = 1 := by rw [real_inner_self_eq_norm_sq, ha]; norm_num
  have hbb : inner ℝ b b = 1 := by rw [real_inner_self_eq_norm_sq, hb]; norm_num
  have hiso : ∀ x y : E, inner ℝ (quarter a b x) (quarter a b y) = inner ℝ x y := by
    intro x y
    simp only [quarter_apply, proj2_apply, inner_add_left, inner_add_right, inner_sub_left,
      inner_sub_right, inner_smul_left, inner_smul_right, RCLike.conj_to_real, haa, hbb, hab, hba]
    rw [real_inner_comm a x, real_inner_comm b x]
    ring
  ext x
  refine ext_inner_right ℝ (fun y => ?_)
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.one_apply]
  rw [ContinuousLinearMap.adjoint_inner_left, hiso]

end U11Y
