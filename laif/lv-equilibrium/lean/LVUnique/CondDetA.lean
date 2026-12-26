import LVUnique.FirstMoment

/-!
# The conditional determinant in adapted coordinates

Given `(1 - K G) x = b`, the determinant of `1 - K G` is, in suitable orthonormal frames on both sides, `|b| / |x|` times the determinant
of `diag (m, 1, ..., 1) - K Γ`, where `Γ` is a Gaussian matrix of one size less and `m` is the cosine of the angle between `x` and `b`.
-/

namespace LVUnique

open Matrix MeasureTheory ProbabilityTheory Set WithLp
open scoped NNReal ENNReal RealInnerProductSpace Kronecker

noncomputable section

/-- The mean of the negative part of the determinant of `diag (m, 1, ..., 1) - K Γ`, for a Gaussian matrix `Γ` of size `n + 1` with
entries of variance `1 / S`. -/
def negDet (n S : ℕ) (K m : ℝ) : ℝ≥0∞ :=
  ∫⁻ Γ, ENNReal.ofReal (-(diagonal (Function.update (1 : Fin (n + 1) → ℝ) 0 m) - K • Matrix.of Γ).det)
    ∂DetProof.law (n + 1) S

/-- The cosine of the angle between `x` and `b`. -/
def cosim {k : ℕ} (x b : Fin k → ℝ) : ℝ := (x ⬝ᵥ b) / (√(x ⬝ᵥ x) * √(b ⬝ᵥ b))

namespace CondProof

variable {n k S : ℕ} {K m s : ℝ}

lemma frame_of {e f : Fin (n + 2) → ℝ} (T : Set (Fin (n + 2)))
    (h : Orthonormal ℝ (T.domRestrict
      (fun i => (toLp 2 (if i = 0 then e else f) : EuclideanSpace ℝ (Fin (n + 2)))))) :
    ∃ U : Matrix (Fin (n + 2)) (Fin (n + 2)) ℝ, Uᵀ * U = 1 ∧
      ∀ i ∈ T, ∀ j, U j i = (if i = 0 then e else f) j := by
  obtain ⟨b, hb⟩ := h.exists_orthonormalBasis_extension_of_card_eq (by simp)
  refine ⟨Matrix.of fun j i => ofLp (b i) j, ?_, fun i hi j => ?_⟩
  · ext a c
    have h1 := orthonormal_iff_ite.mp b.orthonormal a c
    rw [DetProof.ip] at h1
    rw [Matrix.mul_apply, Matrix.one_apply]
    exact h1
  · rw [Matrix.of_apply, hb i hi]

/-- An orthogonal matrix with first column `e` such that `ω` is the combination `m f₀ + s f₁` of its first two columns. -/
lemma frame {e ω : Fin (n + 2) → ℝ} (he : e ⬝ᵥ e = 1) (hω : ω ⬝ᵥ ω = 1) (hm : ω ⬝ᵥ e = m) (hs0 : 0 ≤ s)
    (hs : m ^ 2 + s ^ 2 = 1) :
    ∃ U : Matrix (Fin (n + 2)) (Fin (n + 2)) ℝ, Uᵀ * U = 1 ∧ (∀ j, U j 0 = e j) ∧
      ∀ j, m * U j 0 + s * U j 1 = ω j := by
  have hd : (ω - m • e) ⬝ᵥ (ω - m • e) = s ^ 2 := by
    simp only [sub_dotProduct, dotProduct_sub, smul_dotProduct, dotProduct_smul, smul_eq_mul, he, hω, hm,
      dotProduct_comm e ω]
    linear_combination -hs
  have hed : e ⬝ᵥ (ω - m • e) = 0 := by
    simp only [dotProduct_sub, dotProduct_smul, smul_eq_mul, he, dotProduct_comm e ω, hm]
    ring
  rcases hs0.eq_or_lt with h0 | h0
  · subst h0
    have hz : ω - m • e = 0 := dotProduct_self_eq_zero.mp (by rw [hd]; ring)
    obtain ⟨U, hU, hc⟩ := frame_of (e := e) (f := e) ({0} : Set (Fin (n + 2))) (by
      refine orthonormal_iff_ite.mpr ?_
      rintro ⟨i, hi⟩ ⟨j, hj⟩
      obtain rfl : i = 0 := hi
      obtain rfl : j = 0 := hj
      rw [DetProof.ip]
      simpa [dotProduct] using he)
    have hc0 (j) : U j 0 = e j := by simpa using hc 0 rfl j
    refine ⟨U, hU, hc0, fun j => ?_⟩
    have := congrFun hz j
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at this
    rw [hc0]
    linarith
  · let f := s⁻¹ • (ω - m • e)
    have hff : f ⬝ᵥ f = 1 := by
      simp only [f, smul_dotProduct, dotProduct_smul, hd, smul_eq_mul]
      field_simp
    have hef : e ⬝ᵥ f = 0 := by simp only [f, dotProduct_smul, hed, smul_zero]
    have hfe : f ⬝ᵥ e = 0 := by rw [dotProduct_comm, hef]
    obtain ⟨U, hU, hc⟩ := frame_of (e := e) (f := f) ({0, 1} : Set (Fin (n + 2))) (by
      refine orthonormal_iff_ite.mpr ?_
      rintro ⟨i, hi⟩ ⟨j, hj⟩
      rw [DetProof.ip]
      simp only [dotProduct] at he hff hef hfe
      obtain rfl | rfl : i = 0 ∨ i = 1 := by simpa using hi
      all_goals obtain rfl | rfl : j = 0 ∨ j = 1 := by simpa using hj
      · simpa using he
      · simpa using hef
      · simpa using hfe
      · simpa using hff)
    have hc0 (j) : U j 0 = e j := by simpa using hc 0 (by simp) j
    have hc1 (j) : U j 1 = f j := by simpa using hc 1 (by simp) j
    refine ⟨U, hU, hc0, fun j => ?_⟩
    rw [hc0, hc1]
    simp only [f, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    field_simp
    ring

/-- The first two unit vectors as columns. -/
def two (n : ℕ) : Matrix (Fin (n + 2)) (Fin 2) ℝ :=
  Matrix.of fun i => ![if i = 0 then 1 else 0, if i = 1 then 1 else 0]

/-- The rotation with cosine `m` and sine `s` in the first two coordinates. -/
def rot (n : ℕ) (m s : ℝ) : Matrix (Fin (n + 2)) (Fin (n + 2)) ℝ :=
  1 + two n * (!![m - 1, -s; s, m - 1] * (two n)ᵀ)

lemma two_sq : (two n)ᵀ * two n = 1 := by
  ext a c
  rw [Matrix.mul_apply]
  fin_cases a <;> fin_cases c <;> simp [two]

lemma rot_sq (hs : m ^ 2 + s ^ 2 = 1) : rot n m s * (rot n m s)ᵀ = 1 := by
  let J : Matrix (Fin 2) (Fin 2) ℝ := !![m - 1, -s; s, m - 1]
  have hJ : J + Jᵀ + J * Jᵀ = 0 := by
    ext a c
    rw [Matrix.add_apply, Matrix.add_apply, Matrix.mul_apply, Fin.sum_univ_two]
    fin_cases a <;> fin_cases c <;> simp [J] <;> first | ring1 | linear_combination hs
  have h1 : rot n m s * (rot n m s)ᵀ = 1 + two n * ((J + Jᵀ + J * ((two n)ᵀ * two n) * Jᵀ) * (two n)ᵀ) := by
    change (1 + two n * (J * (two n)ᵀ)) * (1 + two n * (J * (two n)ᵀ))ᵀ = _
    simp only [transpose_add, transpose_one, transpose_mul, transpose_transpose, Matrix.add_mul, Matrix.mul_add,
      Matrix.one_mul, Matrix.mul_one, Matrix.mul_assoc]
    abel
  rw [h1, two_sq, Matrix.mul_one, hJ, Matrix.zero_mul, Matrix.mul_zero, add_zero]

lemma rot_det (hs : m ^ 2 + s ^ 2 = 1) : (rot n m s).det = 1 := by
  rw [rot, det_one_add_mul_comm, Matrix.mul_assoc, two_sq, Matrix.mul_one, det_fin_two]
  simp
  linear_combination hs

lemma rot_apply (i j : Fin (n + 2)) : rot n m s i j = (if i = j then 1 else 0) +
    ((if i = 0 then 1 else 0) * ((m - 1) * (if j = 0 then 1 else 0) - s * (if j = 1 then 1 else 0)) +
      (if i = 1 then 1 else 0) * (s * (if j = 0 then 1 else 0) + (m - 1) * (if j = 1 then 1 else 0))) := by
  rw [rot, Matrix.add_apply, Matrix.one_apply, Matrix.mul_apply, Fin.sum_univ_two, Matrix.mul_apply,
    Matrix.mul_apply, Fin.sum_univ_two, Fin.sum_univ_two]
  simp only [two, Matrix.of_apply, transpose_apply, cons_val_zero, cons_val_one, cons_val', cons_val_fin_one]
  ring

lemma one_eq_succ : (1 : Fin (n + 2)) = Fin.succ 0 := by
  ext
  simp

lemma rot_succ (i j : Fin (n + 1)) :
    rot n m s i.succ j.succ = diagonal (Function.update (1 : Fin (n + 1) → ℝ) 0 m) i j := by
  rw [rot_apply, diagonal_apply, one_eq_succ]
  simp only [Fin.succ_inj, Fin.succ_ne_zero, if_false]
  by_cases hi : i = 0
  · by_cases hj : j = 0
    · simp [hi, hj]
    · simp [hi, hj, Ne.symm hj]
  · by_cases hj : i = j
    · simp [← hj, hi]
    · simp [hi, hj]

lemma rot_zero (i : Fin (n + 2)) :
    rot n m s i 0 = m * (if i = 0 then 1 else 0) + s * (if i = 1 then 1 else 0) := by
  rw [rot_apply]
  by_cases hi : i = 0
  · simp [hi]
  · simp [hi]

lemma det_col {p : ℕ} {M : Matrix (Fin (p + 1)) (Fin (p + 1)) ℝ} (h : ∀ i : Fin p, M i.succ 0 = 0) :
    M.det = M 0 0 * (M.submatrix Fin.succ Fin.succ).det := by
  rw [det_succ_column_zero, Fin.sum_univ_succ, Finset.sum_eq_zero fun i _ => by rw [h]; ring]
  simp only [Fin.val_zero, pow_zero, one_mul, add_zero, Fin.succAbove_zero]

lemma mul_col {l : Type} (A : Matrix l (Fin k) ℝ) (B : Matrix (Fin k) (Fin k) ℝ) (i : l) (j : Fin k) :
    (A * B) i j = (A *ᵥ fun a => B a j) i := rfl

lemma condMat_self {x b : Fin k → ℝ} (hx : 0 < x ⬝ᵥ x) (G : Matrix (Fin k) (Fin k) ℝ) :
    condMat K x b G *ᵥ x = b := by
  have h : vecMulVec b x *ᵥ x = (x ⬝ᵥ x) • b := by
    funext i
    simp only [mulVec, vecMulVec_apply, dotProduct, Pi.smul_apply, smul_eq_mul, Finset.sum_mul]
    exact Finset.sum_congr rfl fun j _ => by ring
  rw [condMat, sub_mulVec, add_mulVec, smul_mulVec, smul_mulVec, ← mulVec_mulVec, SplitProof.proj_mulVec hx, h,
    mulVec_zero, smul_zero, sub_zero, zero_add, smul_smul, inv_mul_cancel₀ hx.ne', one_smul]

lemma condMat_orth {x b v : Fin k → ℝ} (hv : x ⬝ᵥ v = 0) (G : Matrix (Fin k) (Fin k) ℝ) :
    condMat K x b G *ᵥ v = v - K • (G *ᵥ v) := by
  have h (c : Fin k → ℝ) : vecMulVec c x *ᵥ v = 0 := by
    funext i
    have : (vecMulVec c x *ᵥ v) i = c i * (x ⬝ᵥ v) := by
      simp only [mulVec, vecMulVec_apply, dotProduct, Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by ring
    rw [this, hv, mul_zero, Pi.zero_apply]
  have hp : proj x *ᵥ v = v := by
    rw [proj, sub_mulVec, one_mulVec, smul_mulVec, h, smul_zero, sub_zero]
  rw [condMat, sub_mulVec, add_mulVec, smul_mulVec, smul_mulVec, ← mulVec_mulVec, hp, h, smul_zero, add_zero]

/-- The determinant of the conditional matrix in adapted frames `U` and `U * rot`. -/
lemma det_frame {x b : Fin (n + 2) → ℝ} (hx : 0 < x ⬝ᵥ x) (hs : m ^ 2 + s ^ 2 = 1) {β : ℝ}
    {U : Matrix (Fin (n + 2)) (Fin (n + 2)) ℝ} (hU : Uᵀ * U = 1) (hb : ∀ j, b j = β * U j 0)
    (hω : ∀ j, m * U j 0 + s * U j 1 = (√(x ⬝ᵥ x))⁻¹ * x j) (G : Matrix (Fin (n + 2)) (Fin (n + 2)) ℝ) :
    (condMat K x b G).det = β / √(x ⬝ᵥ x) *
      (diagonal (Function.update (1 : Fin (n + 1) → ℝ) 0 m) -
        K • (Uᵀ * G * (U * rot n m s)).submatrix Fin.succ Fin.succ).det := by
  have hr : 0 < √(x ⬝ᵥ x) := Real.sqrt_pos.mpr hx
  let V := U * rot n m s
  let N := condMat K x b G
  have hV0 (j) : V j 0 = (√(x ⬝ᵥ x))⁻¹ * x j := by
    rw [← hω]
    change (U * rot n m s) j 0 = _
    rw [Matrix.mul_apply]
    simp only [rot_zero, mul_add, Finset.sum_add_distrib, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
      Finset.mem_univ, if_true]
    ring
  have hRR : (rot n m s)ᵀ * rot n m s = 1 := mul_eq_one_comm.mp (rot_sq hs)
  have hVV : Vᵀ * V = 1 := by
    rw [transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Uᵀ, hU, Matrix.one_mul, hRR]
  have hUV : Uᵀ * V = rot n m s := by rw [← Matrix.mul_assoc, hU, Matrix.one_mul]
  have hxV (j : Fin (n + 1)) : (x ⬝ᵥ fun a => V a j.succ) = 0 := by
    have h1 : (Vᵀ * V) 0 j.succ = 0 := by rw [hVV, Matrix.one_apply_ne (Fin.succ_ne_zero j).symm]
    rw [Matrix.mul_apply] at h1
    simp only [transpose_apply, hV0, mul_assoc, ← Finset.mul_sum] at h1
    exact (mul_eq_zero.mp h1).resolve_left (inv_pos.mpr hr).ne'
  have hdet : N.det = (Uᵀ * (N * V)).det := by
    have hu : U.det * U.det = 1 := by
      have := congrArg det hU
      rwa [det_mul, det_transpose, det_one] at this
    rw [det_mul, det_mul, det_mul, rot_det hs, det_transpose]
    linear_combination -N.det * hu
  have hc0 (i) : (Uᵀ * (N * V)) i 0 = β / √(x ⬝ᵥ x) * (if i = 0 then 1 else 0) := by
    have h1 : (fun a => V a 0) = (√(x ⬝ᵥ x))⁻¹ • x := funext hV0
    have h2 : (fun a => (N * V) a 0) = (β / √(x ⬝ᵥ x)) • fun a => U a 0 := by
      funext a
      rw [mul_col, h1, mulVec_smul, condMat_self hx, Pi.smul_apply, Pi.smul_apply, hb, smul_eq_mul, smul_eq_mul]
      ring
    rw [mul_col, h2, mulVec_smul, Pi.smul_apply, ← mul_col, hU, Matrix.one_apply, smul_eq_mul]
  have hcs (i : Fin (n + 2)) (j : Fin (n + 1)) :
      (Uᵀ * (N * V)) i j.succ = rot n m s i j.succ - K * (Uᵀ * G * V) i j.succ := by
    have h1 : (fun a => (N * V) a j.succ) = (fun a => V a j.succ) - K • fun a => (G * V) a j.succ := by
      funext a
      rw [mul_col, condMat_orth (hxV j)]
      rfl
    rw [mul_col, h1, mulVec_sub, mulVec_smul, Pi.sub_apply, Pi.smul_apply, ← mul_col, ← mul_col, hUV,
      Matrix.mul_assoc, smul_eq_mul]
  change N.det = _
  rw [hdet, det_col (fun i => by rw [hc0, if_neg (Fin.succ_ne_zero i), mul_zero]), hc0, if_pos rfl, mul_one]
  congr 2
  ext i j
  rw [submatrix_apply, hcs, rot_succ, Matrix.sub_apply, Matrix.smul_apply, submatrix_apply, smul_eq_mul]

/-- The law of a Gaussian matrix is invariant under orthogonal frames on both sides. -/
lemma conjLaw {U V : Matrix (Fin k) (Fin k) ℝ} (hU : Uᵀ * U = 1) (hV : Vᵀ * V = 1) (S : ℕ) :
    MeasurePreserving (fun G : Fin k → Fin k → ℝ => fun i j => (Uᵀ * Matrix.of G * V) i j)
      (DetProof.law k S) (DetProof.law k S) := by
  let μ := gaussianReal 0 (1 / (S : ℝ≥0))
  let e := MeasurableEquiv.curry (Fin k) (Fin k) ℝ
  have hc : MeasurePreserving e (Measure.pi fun _ => μ) (DetProof.law k S) := by
    refine ⟨e.measurable, ?_⟩
    have hcurry := Measure.infinitePi_map_curry (fun (_ _ : Fin k) => μ)
    simp only [Measure.infinitePi_eq_pi] at hcurry
    exact hcurry
  have hB : (Uᵀ ⊗ₖ Vᵀ) * (Uᵀ ⊗ₖ Vᵀ)ᵀ = 1 := by
    rw [← kroneckerMap_transpose, transpose_transpose, transpose_transpose, ← mul_kronecker_mul, hU, hV,
      one_kronecker_one]
  have h := hc.comp ((SplitProof.coisoLaw (Uᵀ ⊗ₖ Vᵀ) hB (1 / (S : ℝ≥0))).comp (hc.symm e))
  convert h using 1
  funext G i j
  change (Uᵀ * Matrix.of G * V) i j = ∑ p : Fin k × Fin k, U p.1 i * V p.2 j * G p.1 p.2
  rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_comm]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [Matrix.mul_apply, Finset.sum_mul]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [transpose_apply, Matrix.of_apply]
  ring

/-- The block without the first row and column is again a Gaussian matrix. -/
lemma tailLaw (p S : ℕ) :
    MeasurePreserving (fun G : Fin (p + 1) → Fin (p + 1) → ℝ => fun i j : Fin p => G i.succ j.succ)
      (DetProof.law (p + 1) S) (DetProof.law p S) := by
  let μ := gaussianReal 0 (1 / (S : ℝ≥0))
  let ν := Measure.pi fun _ : Fin (p + 1) => μ
  exact (measurePreserving_pi (fun _ : Fin p => ν) (fun _ => Measure.pi fun _ : Fin p => μ)
    (f := fun _ x j => x (Fin.succ j)) (fun _ => DetProof.select μ (Fin.succ_injective p))).comp
      (DetProof.select ν (Fin.succ_injective p))

lemma shifted_meas {p : ℕ} (D : Matrix (Fin p) (Fin p) ℝ) (K : ℝ) :
    Measurable fun Γ : Fin p → Fin p → ℝ => (D - K • Matrix.of Γ).det := by
  refine SplitProof.meas_det fun i j => ?_
  simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul]
  fun_prop

/-- The inequality of Cauchy and Schwarz for the cosine. -/
lemma cosim_sq_le {x b : Fin k → ℝ} (hx : 0 < x ⬝ᵥ x) (hb : 0 < b ⬝ᵥ b) : cosim x b ^ 2 ≤ 1 := by
  have h : (x ⬝ᵥ b) ^ 2 ≤ (x ⬝ᵥ x) * (b ⬝ᵥ b) := by
    simpa only [dotProduct, sq] using Finset.sum_mul_sq_le_sq_mul_sq Finset.univ x b
  rw [cosim, div_pow, mul_pow, Real.sq_sqrt hx.le, Real.sq_sqrt hb.le]
  exact div_le_one_of_le₀ h (mul_pos hx hb).le

end CondProof

open CondProof in
/-- The conditional mean of the negative part of the determinant, given `(1 - K G) x = b`, depends on the lengths of `x` and `b` and the
angle between them only. -/
theorem condDet_eq {n S : ℕ} {K : ℝ} {x b : Fin (n + 2) → ℝ} (hx : 0 < x ⬝ᵥ x) (hb : 0 < b ⬝ᵥ b) :
    condDet K S x b = ENNReal.ofReal (√(b ⬝ᵥ b) / √(x ⬝ᵥ x)) * negDet n S K (cosim x b) := by
  have hrx : 0 < √(x ⬝ᵥ x) := Real.sqrt_pos.mpr hx
  have hrb : 0 < √(b ⬝ᵥ b) := Real.sqrt_pos.mpr hb
  have unit {v : Fin (n + 2) → ℝ} (hv : 0 < v ⬝ᵥ v) :
      ((√(v ⬝ᵥ v))⁻¹ • v) ⬝ᵥ ((√(v ⬝ᵥ v))⁻¹ • v) = 1 := by
    have := (Real.sqrt_pos.mpr hv).ne'
    rw [smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul]
    nth_rewrite 3 [← Real.mul_self_sqrt hv.le]
    field_simp
  have h0 : 0 ≤ 1 - cosim x b ^ 2 := sub_nonneg.mpr (cosim_sq_le hx hb)
  have hs : cosim x b ^ 2 + √(1 - cosim x b ^ 2) ^ 2 = 1 := by rw [Real.sq_sqrt h0]; ring
  have hm : ((√(x ⬝ᵥ x))⁻¹ • x) ⬝ᵥ ((√(b ⬝ᵥ b))⁻¹ • b) = cosim x b := by
    rw [smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, cosim]
    field_simp
  obtain ⟨U, hU, hU0, hω⟩ := frame (unit hb) (unit hx) hm (Real.sqrt_nonneg _) hs
  have hbU (j) : b j = √(b ⬝ᵥ b) * U j 0 := by
    rw [hU0, Pi.smul_apply, smul_eq_mul, mul_inv_cancel_left₀ hrb.ne']
  have hV : (U * rot n (cosim x b) √(1 - cosim x b ^ 2))ᵀ * (U * rot n (cosim x b) √(1 - cosim x b ^ 2)) = 1 := by
    rw [transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Uᵀ, hU, Matrix.one_mul]
    exact mul_eq_one_comm.mp (rot_sq hs)
  have hl := (tailLaw (n + 1) S).comp (conjLaw hU hV S)
  have hf : Measurable fun Γ : Fin (n + 1) → Fin (n + 1) → ℝ => ENNReal.ofReal
      (-(diagonal (Function.update (1 : Fin (n + 1) → ℝ) 0 (cosim x b)) - K • Matrix.of Γ).det) :=
    (shifted_meas _ K).neg.ennreal_ofReal
  unfold condDet negDet
  rw [← hl.lintegral_comp hf, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_congr fun G => ?_
  rw [← ENNReal.ofReal_mul (by positivity), det_frame hx hs hU hbU hω, ← mul_neg]
  rfl

end

end LVUnique
