import Mathlib
import LegendreRecon.Quadric
/-! Dual Fourier formula for general symmetric A (even n)

-/
namespace LegA

open Finset Matrix

theorem ringChar_ne_two {F : Type*} [Field F] (h2 : (2 : F) ≠ 0) : ringChar F ≠ 2 := by
  intro h
  apply h2
  have := ringChar.Nat.cast_ringChar (R := F)
  rw [h] at this
  exact_mod_cast this

theorem chi_eq_legendre {F : Type*} [Field F] [Fintype F] [DecidableEq F] (χ : MulChar F ℂ) (hχ : χ ≠ 1)
    (hq : χ.IsQuadratic) (a : F) :
    χ a = (quadraticChar F).ringHomComp (Int.castRingHom ℂ) a := by
  have hsqr : ∀ b : F, b ≠ 0 → χ (b ^ 2) = 1 := by
    intro b hb
    have h1 : χ b * χ b = 1 := LegendreRecon.chi_mul_self χ hq hb
    rw [sq, map_mul, h1]
  have hq1 : ∀ b : F, b ≠ 0 → IsSquare b → χ b = 1 := by
    rintro b hb ⟨c, rfl⟩
    have hc : c ≠ 0 := by rintro rfl; simp at hb
    rw [← sq]; exact hsqr c hc
  obtain ⟨c, hc⟩ : ∃ c : F, c ≠ 0 ∧ χ c = -1 := by
    by_contra hcon
    apply hχ
    ext b
    have hb0 : (b : F) ≠ 0 := b.ne_zero
    rcases hq b with h | h | h
    · exact absurd h (MulChar.apply_ne_zero_iff.mpr b.isUnit)
    · simp [h]
    · exact absurd ⟨b, hb0, h⟩ hcon
  obtain ⟨hc0, hc⟩ := hc
  have hcns : ¬ IsSquare c := fun hs => by
    have := hq1 c hc0 hs
    rw [hc] at this; norm_num at this
  have hcl : quadraticChar F c = -1 := quadraticChar_neg_one_iff_not_isSquare.mpr hcns
  simp only [MulChar.ringHomComp_apply, Int.coe_castRingHom]
  by_cases ha : a = 0
  · subst ha; simp [MulChar.map_zero]
  by_cases hs : IsSquare a
  · rw [hq1 a ha hs, (quadraticChar_one_iff_isSquare ha).mpr hs]; simp
  · have hal : quadraticChar F a = -1 := quadraticChar_neg_one_iff_not_isSquare.mpr hs
    rw [hal]
    have hprod : quadraticChar F (a * c) = 1 := by rw [map_mul, hal, hcl]; norm_num
    have hsq' : IsSquare (a * c) := (quadraticChar_one_iff_isSquare (mul_ne_zero ha hc0)).mp hprod
    have := hq1 _ (mul_ne_zero ha hc0) hsq'
    rw [map_mul, hc] at this
    simp only [Int.cast_neg, Int.cast_one]
    linear_combination -this


theorem diag_exists {F : Type*} [Field F] (h2 : (2 : F) ≠ 0) {n : ℕ} (A : Matrix (Fin n) (Fin n) F)
    (hA : A.IsSymm) :
    ∃ V : Matrix (Fin n) (Fin n) F, IsUnit V.det ∧ ∃ d : Fin n → F, Vᵀ * A * V = diagonal d := by
  have : Invertible (2 : F) := invertibleOfNonzero h2
  have hB : LinearMap.IsSymm (Matrix.toBilin' A) := by
    refine ⟨fun x y => ?_⟩
    simp only [Matrix.toBilin'_apply']
    rw [dotProduct_mulVec, ← Matrix.mulVec_transpose, hA.eq, dotProduct_comm]
    rfl
  obtain ⟨b, hb⟩ := LinearMap.BilinForm.exists_orthogonal_basis hB
  let b' : Module.Basis (Fin n) F (Fin n → F) := b.reindex (finCongr (by simp))
  have hb' : ∀ i j, i ≠ j → (b' i) ⬝ᵥ (A *ᵥ b' j) = 0 := by
    intro i j hij
    have := LinearMap.isOrthoᵢ_def.mp hb (finCongr (by simp) |>.symm i) (finCongr (by simp) |>.symm j) 
      (by simpa using hij)
    simpa [b', Matrix.toBilin'_apply'] using this
  refine ⟨(Pi.basisFun F (Fin n)).toMatrix b', Module.Basis.isUnit_det _ _, fun i => (b' i) ⬝ᵥ (A *ᵥ b' i), ?_⟩
  ext i j
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Module.Basis.toMatrix_apply, Pi.basisFun_repr, diagonal_apply]
  have key : ∑ x, (∑ x_1, b' i x_1 * A x_1 x) * b' j x = (b' i) ⬝ᵥ (A *ᵥ b' j) := by
    simp only [dotProduct, Matrix.mulVec, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
  rw [key]
  split_ifs with h
  · subst h; rfl
  · exact hb' i j h


theorem fourier_formula_general {F : Type*} [Field F] [Fintype F] [DecidableEq F] (χ : MulChar F ℂ) (hχ : χ ≠ 1) (hq : χ.IsQuadratic)
    (ψ : AddChar F ℂ) (hψ : ψ.IsPrimitive) (h2 : (2 : F) ≠ 0) {n : ℕ} (hn : Even n) (A : Matrix (Fin n) (Fin n) F) (hA : A.IsSymm)
    (hdet : IsUnit A.det) {D : F} (hD : D ≠ 0) (s k : Fin n → F) :
    (Fintype.card F : ℂ) ^ (n + 1) *
        (∑ y ∈ univ.filter (fun y : F => y ^ 2 = D * (k ⬝ᵥ (A⁻¹ *ᵥ k))), ψ y) * ψ (-(k ⬝ᵥ s)) =
      gaussSum χ ψ ^ (n + 2) * χ (D * A.det) *
        ∑ x : Fin n → F, χ (((x + s) ⬝ᵥ (A *ᵥ (x + s))) - D) * ψ (k ⬝ᵥ x) := by
  have hsq : ∀ u : F, ((univ.filter fun y : F => y ^ 2 = u).card : ℂ) = χ u + 1 := by
    intro u
    rw [LegendreRecon.card_sqrts_quadraticChar (ringChar_ne_two h2) u, chi_eq_legendre χ hχ hq u]
  obtain ⟨V, hV, d, hVd⟩ := diag_exists h2 A hA
  have hdetV : V.det ≠ 0 := hV.ne_zero
  have hdd : ∏ i, d i = V.det ^ 2 * A.det := by
    have := congrArg Matrix.det hVd
    rw [det_mul, det_mul, det_transpose, det_diagonal] at this
    rw [← this]; ring
  have hd0 : ∀ i, d i ≠ 0 := by
    intro i
    have : ∏ i, d i ≠ 0 := by
      rw [hdd]; exact mul_ne_zero (pow_ne_zero 2 hdetV) hdet.ne_zero
    exact (Finset.prod_ne_zero_iff.mp this) i (mem_univ i)
  set s' : Fin n → F := V⁻¹ *ᵥ s with hs'
  set k' : Fin n → F := Vᵀ *ᵥ k with hk'
  have hVs : V *ᵥ s' = s := by
    rw [hs', mulVec_mulVec, mul_nonsing_inv _ hV, one_mulVec]
  have hdotV : ∀ (x u : Fin n → F), x ⬝ᵥ (V *ᵥ u) = (Vᵀ *ᵥ x) ⬝ᵥ u := by
    intro x u
    rw [dotProduct_mulVec, mulVec_transpose]
  have hquad : ∀ w : Fin n → F, (V *ᵥ w) ⬝ᵥ (A *ᵥ (V *ᵥ w)) = ∑ i, d i * w i ^ 2 := by
    intro w
    have h1 : (V *ᵥ w) ⬝ᵥ (A *ᵥ (V *ᵥ w)) = ((Vᵀ * A * V) *ᵥ w) ⬝ᵥ w := by
      rw [dotProduct_comm, hdotV, mulVec_mulVec, mulVec_mulVec, Matrix.mul_assoc]
    rw [h1, hVd]
    simp [dotProduct, mulVec_diagonal, sq, mul_assoc]
  have hlin : ∀ u : Fin n → F, k ⬝ᵥ (V *ᵥ u) = ∑ i, k' i * u i := by
    intro u
    rw [hdotV]
    rfl
  have hks : k ⬝ᵥ s = ∑ i, k' i * s' i := by
    rw [← hlin, hVs]
  have hinv : k ⬝ᵥ (A⁻¹ *ᵥ k) = ∑ i, k' i ^ 2 / d i := by
    have hVT : IsUnit Vᵀ := (isUnit_iff_isUnit_det _).mpr (by rw [det_transpose]; exact hV)
    have hW : diagonal d * diagonal (fun i => (d i)⁻¹) = 1 := by
      rw [diagonal_mul_diagonal, ← diagonal_one]
      congr 1; ext i; exact mul_inv_cancel₀ (hd0 i)
    have hAX : A * (V * diagonal (fun i => (d i)⁻¹) * Vᵀ) = 1 := by
      apply (hVT.mul_right_inj).mp
      calc Vᵀ * (A * (V * diagonal (fun i => (d i)⁻¹) * Vᵀ))
          = (Vᵀ * A * V) * diagonal (fun i => (d i)⁻¹) * Vᵀ := by simp only [Matrix.mul_assoc]
        _ = Vᵀ * 1 := by rw [hVd, hW, Matrix.one_mul, Matrix.mul_one]
    rw [Matrix.inv_eq_right_inv hAX, ← mulVec_mulVec, ← mulVec_mulVec, hdotV, ← hk']
    simp [dotProduct, mulVec_diagonal, sq, div_eq_inv_mul]
    exact sum_congr rfl fun i _ => by ring
  have hre : ∀ g : (Fin n → F) → ℂ, ∑ x, g x = ∑ u, g (V *ᵥ u) := by
    intro g
    symm
    refine Fintype.sum_bijective (fun u => V *ᵥ u) ?_ _ _ fun u => rfl
    exact (Finite.injective_iff_bijective).mp (Matrix.mulVec_injective_iff_isUnit.mpr ((isUnit_iff_isUnit_det V).mpr hV))
  have key := LegendreRecon.fourier_coeff χ hχ hq ψ hψ hsq hn h2 d hd0 hD s' k'
  have hchi : χ (D * ∏ i, d i) = χ (D * A.det) := by
    rw [hdd, show D * (V.det ^ 2 * A.det) = V.det * V.det * (D * A.det) by ring, map_mul, map_mul,
      LegendreRecon.chi_mul_self χ hq hdetV, one_mul]
  have hsum : ∑ x : Fin n → F, χ (((x + s) ⬝ᵥ (A *ᵥ (x + s))) - D) * ψ (k ⬝ᵥ x) =
      ∑ u : Fin n → F, χ (∑ i, d i * (u i + s' i) ^ 2 - D) * ψ (∑ i, k' i * u i) := by
    rw [hre]
    refine sum_congr rfl fun u _ => ?_
    have e : V *ᵥ u + s = V *ᵥ (u + s') := by rw [mulVec_add, hVs]
    rw [e, hquad, hlin]
    rfl
  have hR : (∑ y ∈ univ.filter (fun y : F => y ^ 2 = D * (k ⬝ᵥ (A⁻¹ *ᵥ k))), ψ y) * ψ (-(k ⬝ᵥ s)) =
      ∑ y ∈ univ.filter (fun y : F => y ^ 2 = D * ∑ i, k' i ^ 2 / d i), ψ (y - ∑ i, k' i * s' i) := by
    rw [sum_mul, hinv, hks]
    refine sum_congr rfl fun y _ => ?_
    rw [sub_eq_add_neg, AddChar.map_add_eq_mul]
  rw [mul_assoc, hR, hsum, ← hchi]
  exact key.symm

/-- Additive characters with values in `ℂ` have modulus one. -/
theorem normSq_psi {F : Type*} [Field F] [Fintype F] (ψ : AddChar F ℂ) (a : F) :
    Complex.normSq (ψ a) = 1 := by
  have h : ψ a * (starRingEnd ℂ) (ψ a) = 1 := by
    rw [← AddChar.map_neg_eq_conj, ← AddChar.map_add_eq_mul, add_neg_cancel, AddChar.map_zero_eq_one]
  have h2 : ((Complex.normSq (ψ a) : ℝ) : ℂ) = ((1 : ℝ) : ℂ) := by
    rw [Complex.normSq_eq_conj_mul_self, mul_comm]
    simpa using h
  exact_mod_cast h2

/-- `|F(k)|² = q^n |R(k)|²`: the squared modulus of the Fourier coefficient of `x ↦ χ(f(x))` at `k`
is `q^n` times the squared modulus of the sum of `ψ` over the square roots of `D · kᵀ A⁻¹ k`. -/
theorem fourier_normSq {F : Type*} [Field F] [Fintype F] [DecidableEq F] (χ : MulChar F ℂ) (hχ : χ ≠ 1) (hq : χ.IsQuadratic)
    (ψ : AddChar F ℂ) (hψ : ψ.IsPrimitive) (h2 : (2 : F) ≠ 0) {n : ℕ} (hn : Even n) (A : Matrix (Fin n) (Fin n) F) (hA : A.IsSymm)
    (hdet : IsUnit A.det) {D : F} (hD : D ≠ 0) (s k : Fin n → F) :
    Complex.normSq (∑ x : Fin n → F, χ (((x + s) ⬝ᵥ (A *ᵥ (x + s))) - D) * ψ (k ⬝ᵥ x)) =
      (Fintype.card F : ℝ) ^ n *
        Complex.normSq (∑ y ∈ univ.filter (fun y : F => y ^ 2 = D * (k ⬝ᵥ (A⁻¹ *ᵥ k))), ψ y) := by
  have h := congrArg Complex.normSq (fourier_formula_general χ hχ hq ψ hψ h2 hn A hA hdet hD s k)
  have hq0 : (Fintype.card F : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have hDA : D * A.det ≠ 0 := mul_ne_zero hD hdet.ne_zero
  simp only [map_mul, map_pow, Complex.normSq_natCast, LegendreRecon.normSq_gaussSum χ hχ ψ hψ,
    LegendreRecon.normSq_char χ hD, LegendreRecon.normSq_char χ hdet.ne_zero, normSq_psi, mul_one] at h
  have hpos : (Fintype.card F : ℝ) ^ (n + 2) ≠ 0 := pow_ne_zero _ hq0
  have h' : (Fintype.card F : ℝ) ^ (n + 2) * Complex.normSq (∑ x : Fin n → F, χ (((x + s) ⬝ᵥ (A *ᵥ (x + s))) - D) * ψ (k ⬝ᵥ x)) =
      (Fintype.card F : ℝ) ^ (n + 2) * ((Fintype.card F : ℝ) ^ n *
        Complex.normSq (∑ y ∈ univ.filter (fun y : F => y ^ 2 = D * (k ⬝ᵥ (A⁻¹ *ᵥ k))), ψ y)) := by
    linear_combination (-1 : ℝ) * h
  exact mul_left_cancel₀ hpos h'

/-- Non-vacuity: over `ZMod 3`, with `n = 2`, `A = 1`, `D = 1`, all hypotheses of
`fourier_formula_general` hold, and the left side at `s = k = 0` is nonzero, so the identity is not
the trivial `0 = 0`. -/
theorem fourier_formula_nonvacuous :
    ∃ (χ : MulChar (ZMod 3) ℂ) (ψ : AddChar (ZMod 3) ℂ),
      χ ≠ 1 ∧ χ.IsQuadratic ∧ ψ.IsPrimitive ∧ (2 : ZMod 3) ≠ 0 ∧ Even 2 ∧
      (1 : Matrix (Fin 2) (Fin 2) (ZMod 3)).IsSymm ∧ IsUnit (1 : Matrix (Fin 2) (Fin 2) (ZMod 3)).det ∧
      (1 : ZMod 3) ≠ 0 ∧
      (Fintype.card (ZMod 3) : ℂ) ^ (2 + 1) *
        (∑ y ∈ univ.filter (fun y : ZMod 3 => y ^ 2 = 1 * ((0 : Fin 2 → ZMod 3) ⬝ᵥ
          ((1 : Matrix (Fin 2) (Fin 2) (ZMod 3))⁻¹ *ᵥ 0))), ψ y) * ψ (-((0 : Fin 2 → ZMod 3) ⬝ᵥ 0)) ≠ 0 := by
  refine ⟨(quadraticChar (ZMod 3)).ringHomComp (Int.castRingHom ℂ), ZMod.stdAddChar (N := 3), ?_, ?_,
    ZMod.isPrimitive_stdAddChar 3, by decide, even_two, Matrix.isSymm_one, by simp, one_ne_zero, ?_⟩
  · exact (LegendreRecon.gauss_hypotheses (by rw [ZMod.ringChar_zmod_n]; norm_num)).1
  · exact (LegendreRecon.gauss_hypotheses (by rw [ZMod.ringChar_zmod_n]; norm_num)).2.1
  · have hf : (univ.filter (fun y : ZMod 3 => y ^ 2 = 1 * ((0 : Fin 2 → ZMod 3) ⬝ᵥ
          ((1 : Matrix (Fin 2) (Fin 2) (ZMod 3))⁻¹ *ᵥ 0)))) = {0} := by
      ext y; simp [inv_one]
    rw [hf]
    simp

end LegA

#print axioms LegA.fourier_formula_general
#print axioms LegA.fourier_normSq
#print axioms LegA.fourier_formula_nonvacuous
