import Mathlib
import Targets.Common
import Targets.Common2

/-!
# Gram determinant of an ideal lattice; `nd(R) = ν_c`

For a nonzero ideal `a` of `R = Z[ζ_c]` with `Z`-basis `b_0, ..., b_{n-1}` the Gram determinant for
`⟨x, y⟩ = (1/n) Σ_σ σ(x) conj(σ(y))` is `Nm(a)² |Δ_K| / n^n`.
-/

open scoped NumberField ComplexConjugate Matrix

namespace Targets

section Aux
variable (c : ℕ) [NeZero c]

lemma finrank_Kc : Module.finrank ℚ (Kc c) = c.totient :=
  IsCyclotomicExtension.Rat.finrank (K := Kc c) c

/-- The complex sum `Σ_σ σ(x) conj σ(y)`. -/
noncomputable def sCx (x y : Kc c) : ℂ := ∑ σ : Kc c →+* ℂ, σ x * (starRingEnd ℂ) (σ y)

lemma sCx_real (x y : Kc c) : sCx c x y = ((sCx c x y).re : ℂ) := by
  refine (Complex.conj_eq_iff_re.1 ?_).symm
  unfold sCx
  rw [map_sum]
  refine Fintype.sum_equiv (NumberField.ComplexEmbedding.involutive_conjugate (Kc c)).toPerm _ _ ?_
  intro σ
  simp [NumberField.ComplexEmbedding.conjugate_coe_eq]

lemma hip_eq (x y : Kc c) : (hip c x y : ℂ) = (1 / (c.totient : ℂ)) * sCx c x y := by
  unfold hip
  rw [Complex.ofReal_mul, ← sCx, ← sCx_real]
  simp


/-- Equivalence between `Fin n` and the complex embeddings. -/
noncomputable def eEmb : Fin c.totient ≃ (Kc c →+* ℂ) :=
  Fintype.equivOfCardEq (by simp [NumberField.Embeddings.card, finrank_Kc])

/-- Embedding matrix of a family. -/
noncomputable def embMat (v : Fin c.totient → Kc c) : Matrix (Fin c.totient) (Fin c.totient) ℂ :=
  Matrix.of fun i j => eEmb c j (v i)

lemma gram_map (v : Fin c.totient → Kc c) :
    (Matrix.of fun i j => hip c (v i) (v j)).map (fun r : ℝ => (r : ℂ)) =
      (1 / (c.totient : ℂ)) • (embMat c v * (embMat c v).conjTranspose) := by
  ext i j
  simp only [Matrix.map_apply, Matrix.of_apply, hip_eq, Matrix.smul_apply, Matrix.mul_apply,
    Matrix.conjTranspose_apply, embMat, smul_eq_mul]
  congr 1
  unfold sCx
  exact (Fintype.sum_equiv (eEmb c) _ _ (fun _ => rfl)).symm

lemma embMat_det_sq (v : Fin c.totient → Kc c) :
    (embMat c v).det ^ 2 = algebraMap ℚ ℂ (Algebra.discr ℚ v) := by
  have := Algebra.discr_eq_det_embeddingsMatrixReindex_pow_two ℚ ℂ v
    ((eEmb c).trans (RingHom.equivRatAlgHom (Kc c) ℂ))
  rw [this]
  congr 2

lemma gramDet_eq_discr (v : Fin c.totient → Kc c) :
    gramDet c v = |(Algebra.discr ℚ v : ℚ)| / (c.totient : ℝ) ^ c.totient := by
  have hn : (c.totient : ℂ) ≠ 0 := by
    exact_mod_cast (Nat.totient_pos.2 (Nat.pos_of_ne_zero (NeZero.ne c))).ne'
  apply Complex.ofReal_injective
  have h1 : ((gramDet c v : ℝ) : ℂ) = ((Matrix.of fun i j => hip c (v i) (v j)).map
      (fun r : ℝ => (r : ℂ))).det := by
    unfold gramDet
    exact (RingHom.map_det Complex.ofRealHom _)
  rw [h1, gram_map, Matrix.det_smul, Matrix.det_mul, Matrix.det_conjTranspose]
  simp only [Fintype.card_fin]
  have h2 : (embMat c v).det * star (embMat c v).det = ((Complex.normSq (embMat c v).det : ℝ) : ℂ) :=
    Complex.mul_conj _
  rw [h2]
  have h3 : Complex.normSq (embMat c v).det = |(Algebra.discr ℚ v : ℚ)| := by
    have := congrArg Complex.normSq (embMat_det_sq c v)
    rw [map_pow] at this
    have h4 : Complex.normSq (algebraMap ℚ ℂ (Algebra.discr ℚ v)) = ((Algebra.discr ℚ v : ℚ) : ℝ) ^ 2 := by
      rw [show algebraMap ℚ ℂ (Algebra.discr ℚ v) = (((Algebra.discr ℚ v : ℚ) : ℝ) : ℂ) by simp,
        Complex.normSq_ofReal]; ring
    rw [h4] at this
    have h5 : |((Algebra.discr ℚ v : ℚ) : ℝ)| = |((Algebra.discr ℚ v : ℚ) : ℝ)| := rfl
    have := (sq_eq_sq₀ (Complex.normSq_nonneg _) (abs_nonneg ((Algebra.discr ℚ v : ℚ) : ℝ))).1
      (by rw [this, sq_abs])
    rw [this]; push_cast; rfl
  rw [h3]
  push_cast
  have hn' : (c.totient : ℂ) ^ c.totient ≠ 0 := pow_ne_zero _ hn
  rw [div_pow, one_pow]
  field_simp


lemma discr_int {ι : Type*} [Fintype ι] [DecidableEq ι] (b0 : Module.Basis ι ℤ (Rc c)) :
    Algebra.discr ℚ (fun i => ((b0 i : Rc c) : Kc c)) = (NumberField.discr (Kc c) : ℚ) := by
  rw [← NumberField.discr_eq_discr (Kc c) b0]
  have := Algebra.discr_localizationLocalization (Rₘ := ℚ) ℤ (nonZeroDivisors ℤ) (Kc c) b0
  refine Eq.trans ?_ this
  congr 1
  ext i
  simp

lemma discr_ideal (a : Ideal (Rc c)) (b : Module.Basis (Fin c.totient) ℤ a) :
    Algebra.discr ℚ (fun i => ((b i : Rc c) : Kc c)) =
      ((Ideal.absNorm a : ℕ) : ℚ) ^ 2 * (NumberField.discr (Kc c) : ℚ) := by
  classical
  set pb := pbasis c with hpb
  let P : Matrix (Fin c.totient) (Fin c.totient) ℤ := Matrix.of fun i k => pb.repr (b i : Rc c) k
  have hdet : (P.det).natAbs = Ideal.absNorm a := by
    have := Ideal.natAbs_det_basis_change pb a b
    rw [← this, Module.Basis.det_apply]
    have hP : P = (pb.toMatrix (Subtype.val ∘ ⇑b)).transpose := by
      ext i k; simp [P, Module.Basis.toMatrix_apply]
    rw [hP, Matrix.det_transpose]
  have hfam : (fun i => ((b i : Rc c) : Kc c)) =
      (fun k => ((pb k : Rc c) : Kc c)) ᵥ* (P.transpose.map (Int.castRingHom ℚ)).map (algebraMap ℚ (Kc c)) := by
    ext i
    simp only [Matrix.vecMul, dotProduct, Matrix.map_apply, Matrix.transpose_apply, P, Matrix.of_apply]
    have h := pb.sum_repr (b i : Rc c)
    have h2 := congrArg (fun x : Rc c => (x : Kc c)) h
    simp only [map_sum, map_zsmul] at h2
    rw [← h2]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [zsmul_eq_mul, mul_comm]
    simp
  rw [hfam, Algebra.discr_of_matrix_vecMul, discr_int c pb]
  have hd' : (((P.transpose.map (Int.castRingHom ℚ))).det : ℚ) ^ 2 = ((Ideal.absNorm a : ℕ) : ℚ) ^ 2 := by
    have h := RingHom.map_det (Int.castRingHom ℚ) P.transpose
    rw [RingHom.mapMatrix_apply] at h
    rw [← h, Matrix.det_transpose, ← hdet]
    simp [Nat.cast_natAbs]
  rw [hd']


lemma gramDet_pbasis (c : ℕ) [NeZero c] :
    gramDet c (fun i => ((pbasis c i : Rc c) : Kc c)) =
      |(NumberField.discr (Kc c) : ℝ)| / (c.totient : ℝ) ^ c.totient := by
  rw [gramDet_eq_discr, discr_int]
  simp

lemma nu_pow (c : ℕ) [NeZero c] :
    CycC.nu c ^ (2 * c.totient) = |(NumberField.discr (Kc c) : ℝ)| / (c.totient : ℝ) ^ c.totient := by
  have hn : (0:ℝ) < c.totient := by exact_mod_cast Nat.totient_pos.2 (Nat.pos_of_ne_zero (NeZero.ne c))
  have hnu : CycC.nu c ^ 2 = CycC.rd c / c.totient := by
    unfold CycC.nu; rw [Real.sq_sqrt (div_nonneg (by unfold CycC.rd; positivity) hn.le)]
  have hrd : CycC.rd c ^ c.totient = |(NumberField.discr (Kc c) : ℝ)| := by
    unfold CycC.rd
    rw [← Real.rpow_natCast, ← Real.rpow_mul (abs_nonneg _), one_div, inv_mul_cancel₀ hn.ne', Real.rpow_one]
  rw [pow_mul, hnu, div_pow, hrd]

end Aux

/-- Gram determinant of a `Z`-basis of an ideal: `Nm(a)² |Δ_K| / n^n`. -/
theorem gramDet_ideal (c : ℕ) [NeZero c] (hc : 3 ≤ c) (a : Ideal (Rc c)) (ha : a ≠ ⊥)
    (b : Module.Basis (Fin c.totient) ℤ a) :
    gramDet c (fun i => ((b i : Rc c) : Kc c)) =
      ((Ideal.absNorm a : ℕ) : ℝ) ^ 2 * |(NumberField.discr (Kc c) : ℝ)| / (c.totient : ℝ) ^ c.totient := by
  rw [gramDet_eq_discr, discr_ideal c a b]
  push_cast
  rw [abs_mul, abs_of_nonneg (by positivity : (0:ℝ) ≤ ((Ideal.absNorm a : ℕ) : ℝ) ^ 2)]

/-- `nd(R) = ν_c`: `(Gram det of the power basis)^(1/(2n)) = ν_c`. -/
theorem nd_ring (c : ℕ) [NeZero c] (hc : 3 ≤ c) :
    (gramDet c (fun i => ((pbasis c i : Rc c) : Kc c))) ^ (1 / (2 * (c.totient : ℝ))) = CycC.nu c := by
  have hn : (0:ℝ) < c.totient := by exact_mod_cast Nat.totient_pos.2 (Nat.pos_of_ne_zero (NeZero.ne c))
  rw [gramDet_pbasis, ← nu_pow, ← Real.rpow_natCast, ← Real.rpow_mul (by unfold CycC.nu; positivity)]
  push_cast
  rw [mul_one_div_cancel (by positivity), Real.rpow_one]

/-- Non-vacuity: for `c = 3` the Gram matrix of `1, ζ` is `[[1, -1/2], [-1/2, 1]]` with determinant `3/4 = 3/2^2`
(`|Δ| = 3`, `n^n = 4`); and `3/4 ≠ 1`. -/
theorem gramDet_instance : gramDet 3 (fun i => ((pbasis 3 i : Rc 3) : Kc 3)) = 3 / 4 ∧ (3 / 4 : ℝ) ≠ 1 := by
  refine ⟨?_, by norm_num⟩
  have : Fact (Nat.Prime 3) := ⟨by norm_num⟩
  have hd : NumberField.discr (CyclotomicField 3 ℚ) = -3 := by
    have : IsCyclotomicExtension {3 ^ 1} ℚ (CyclotomicField 3 ℚ) := by
      rw [pow_one]
      have h0 := CyclotomicField.isCyclotomicExtension 3 ℚ
      convert h0 using 2 <;> first | rfl | exact Subsingleton.elim _ _
    have h := IsCyclotomicExtension.Rat.discr_prime_pow (p := 3) (k := 1) (K := CyclotomicField 3 ℚ)
    convert h using 1
    decide +kernel
  rw [gramDet_pbasis]
  have ht : Nat.totient 3 = 2 := by decide
  have hd' : NumberField.discr (Kc 3) = -3 := hd
  rw [hd', ht]
  norm_num

end Targets
