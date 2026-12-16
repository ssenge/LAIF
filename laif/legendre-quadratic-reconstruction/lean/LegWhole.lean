import Mathlib
import LegendreRecon.Quadric
namespace LegendreRecon
open Finset Matrix Module
variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

theorem exists_diag (h2 : (2 : F) ≠ 0) {n : ℕ} (A : Matrix (Fin n) (Fin n) F) (hA : A.IsSymm) :
    ∃ P : Matrix (Fin n) (Fin n) F, IsUnit P.det ∧ ∃ a : Fin n → F, Pᵀ * A * P = Matrix.diagonal a := by
  have : Invertible (2 : F) := invertibleOfNonzero h2
  obtain ⟨v, hv⟩ := LinearMap.BilinForm.exists_orthogonal_basis (LinearMap.BilinForm.isSymm_iff.mp (Matrix.isSymm_toBilin'_iff_isSymm.mpr hA))
  let e : Fin n ≃ Fin (Module.finrank F (Fin n → F)) := finCongr (finrank_fin_fun F).symm
  let w := v.reindex e.symm
  have hw : ∀ i j, i ≠ j → (Matrix.toBilin' A) (w i) (w j) = 0 := by
    intro i j hij
    simp only [w, Basis.reindex_apply]
    exact hv (fun h => hij (e.injective h))
  refine ⟨(Pi.basisFun F (Fin n)).toMatrix w, ?_, fun i => (Matrix.toBilin' A) (w i) (w i), ?_⟩
  · have := (Pi.basisFun F (Fin n)).invertibleToMatrix w
    exact isUnit_det_of_invertible _
  · ext i j
    have : (((Pi.basisFun F (Fin n)).toMatrix w)ᵀ * A * ((Pi.basisFun F (Fin n)).toMatrix w)) i j =
        (Matrix.toBilin' A) (w i) (w j) := by
      simp [Matrix.toBilin'_apply', Matrix.mul_apply, dotProduct, Matrix.mulVec, Basis.toMatrix_apply,
        Matrix.transpose_apply, Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
    rw [this]
    by_cases hij : i = j
    · subst hij; simp
    · simp [hij, hw i j hij]

theorem hsq_of_quadratic (χ : MulChar F ℂ) (hχ : χ ≠ 1) (hq : χ.IsQuadratic) (h2 : (2 : F) ≠ 0) :
    ∀ u : F, ((univ.filter fun y : F => y ^ 2 = u).card : ℂ) = χ u + 1 := by
  have hF : ringChar F ≠ 2 := by
    intro h
    apply h2
    have := CharP.ringChar_ne_zero_of_finite F
    have hc : CharP F 2 := h ▸ ringChar.charP F
    exact CharP.cast_eq_zero F 2
  intro u
  rw [card_sqrts_quadraticChar hF u]
  congr 1
  by_cases hu : u = 0
  · subst hu; simp [MulChar.map_zero]
  have hε : ∀ v : F, v ≠ 0 → (quadraticChar F).ringHomComp (Int.castRingHom ℂ) v = if IsSquare v then 1 else -1 := by
    intro v hv
    by_cases hs : IsSquare v
    · rw [if_pos hs]; simp [quadraticChar_one_iff_isSquare hv |>.mpr hs]
    · rw [if_neg hs]; simp [quadraticChar_neg_one_iff_not_isSquare.mpr hs]
  have hsqχ : ∀ v : F, IsSquare v → v ≠ 0 → χ v = 1 := by
    rintro v ⟨y, rfl⟩ hv
    have hy : y ≠ 0 := left_ne_zero_of_mul hv
    rw [map_mul, chi_mul_self χ hq hy]
  rw [hε u hu]
  by_cases hs : IsSquare u
  · rw [if_pos hs]; exact (hsqχ u hs hu).symm
  · rw [if_neg hs]
    rcases hq u with h | h | h
    · have := chi_mul_self χ hq hu; rw [h] at this; simp at this
    · exfalso
      apply hχ
      refine MulChar.ext' fun v => ?_
      by_cases hv : v = 0
      · subst hv; rw [MulChar.map_zero, MulChar.map_zero]
      rw [MulChar.one_apply (isUnit_iff_ne_zero.mpr hv)]
      by_cases hvs : IsSquare v
      · exact hsqχ v hvs hv
      · have huv : IsSquare (u * v) := by
          have h1 := quadraticChar_neg_one_iff_not_isSquare.mpr hs
          have h2' := quadraticChar_neg_one_iff_not_isSquare.mpr hvs
          have : quadraticChar F (u * v) = 1 := by rw [map_mul, h1, h2']; norm_num
          exact (quadraticChar_one_iff_isSquare (mul_ne_zero hu hv)).mp this
        have := hsqχ _ huv (mul_ne_zero hu hv)
        rw [map_mul, h, one_mul] at this
        exact this
    · exact h.symm

/-- (1) Dual formula for general symmetric invertible A, n even. R k = Σ_{y, y² = D Q*(k)} ψ y, Q*(k) = k ⬝ A⁻¹ k.
q^(n+1) R(k) ψ(-k·s) = G^(n+2) χ(D det A) Σ_x χ(f x) ψ(k·x), f x = (x+s)ᵀ A (x+s) - D. -/
theorem fourier_formula_general (χ : MulChar F ℂ) (hχ : χ ≠ 1) (hq : χ.IsQuadratic) (ψ : AddChar F ℂ) (hψ : ψ.IsPrimitive)
    (h2 : (2 : F) ≠ 0) {n : ℕ} (hn : Even n) (A : Matrix (Fin n) (Fin n) F) (hA : A.IsSymm) (hdet : IsUnit A.det)
    {D : F} (hD : D ≠ 0) (s k : Fin n → F) :
    (Fintype.card F : ℂ) ^ (n + 1) *
        (∑ y ∈ univ.filter (fun y : F => y ^ 2 = D * (k ⬝ᵥ (A⁻¹ *ᵥ k))), ψ y) * ψ (-(k ⬝ᵥ s)) =
      gaussSum χ ψ ^ (n + 2) * χ (D * A.det) *
        ∑ x : Fin n → F, χ (((x + s) ⬝ᵥ (A *ᵥ (x + s))) - D) * ψ (k ⬝ᵥ x) := by
  have hsq := hsq_of_quadratic χ hχ hq h2
  obtain ⟨P, hP, a, hPA⟩ := exists_diag h2 A hA
  have hPT : IsUnit Pᵀ.det := by rwa [det_transpose]
  have hdetD : A.det * P.det * P.det = ∏ i, a i := by
    have := congrArg Matrix.det hPA
    rw [det_mul, det_mul, det_transpose, det_diagonal] at this
    rw [← this]; ring
  have ha : ∀ i, a i ≠ 0 := by
    intro i
    have : ∏ i, a i ≠ 0 := by
      rw [← hdetD]; exact (hdet.mul hP |>.mul hP).ne_zero
    exact (Finset.prod_ne_zero_iff.mp this) i (mem_univ i)
  -- A⁻¹ = P Δ⁻¹ Pᵀ
  have hAinv : A⁻¹ = P * diagonal (fun i => (a i)⁻¹) * Pᵀ := by
    apply Matrix.inv_eq_right_inv
    have h1 : A * P = (Pᵀ)⁻¹ * (Pᵀ * A * P) := by
      rw [Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hPT, Matrix.one_mul]
    calc A * (P * diagonal (fun i => (a i)⁻¹) * Pᵀ)
        = (A * P) * diagonal (fun i => (a i)⁻¹) * Pᵀ := by simp only [Matrix.mul_assoc]
      _ = (Pᵀ)⁻¹ * (diagonal a * diagonal (fun i => (a i)⁻¹)) * Pᵀ := by
          rw [h1, hPA]; simp only [Matrix.mul_assoc]
      _ = 1 := by
          rw [diagonal_mul_diagonal]
          have : (fun i => a i * (a i)⁻¹) = fun _ => (1 : F) := funext fun i => mul_inv_cancel₀ (ha i)
          rw [this, diagonal_one, Matrix.mul_one, Matrix.nonsing_inv_mul _ hPT]
  set k' : Fin n → F := Pᵀ *ᵥ k with hk'
  have hquad : k ⬝ᵥ (A⁻¹ *ᵥ k) = ∑ i, k' i ^ 2 / a i := by
    rw [hAinv, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, ← mulVec_transpose]
    simp only [dotProduct, mulVec_diagonal, hk']
    exact Finset.sum_congr rfl fun i _ => by ring
  have hdiag := fourier_coeff χ hχ hq ψ hψ hsq hn h2 a ha hD 0 k'
  simp only [Pi.zero_apply, add_zero, mul_zero, sum_const_zero, sub_zero] at hdiag
  have hQ : ∀ u : Fin n → F, ((P *ᵥ u) ⬝ᵥ (A *ᵥ (P *ᵥ u))) = ∑ i, a i * u i ^ 2 := by
    intro u
    have e : (P *ᵥ u) ⬝ᵥ (A *ᵥ (P *ᵥ u)) = u ⬝ᵥ ((Pᵀ * A * P) *ᵥ u) := by
      rw [← mulVec_mulVec, ← mulVec_mulVec]
      conv_rhs => rw [dotProduct_mulVec, vecMul_transpose]
    rw [e, hPA]
    simp only [dotProduct, mulVec_diagonal]
    exact Finset.sum_congr rfl fun i _ => by ring
  have hL : ∀ u : Fin n → F, k ⬝ᵥ (P *ᵥ u) = ∑ i, k' i * u i := by
    intro u
    rw [dotProduct_mulVec, ← mulVec_transpose]
    rfl
  have hg : Function.Bijective (fun u : Fin n → F => P *ᵥ u - s) := by
    rw [← Finite.injective_iff_bijective]
    intro u v huv
    have : P *ᵥ (u - v) = 0 := by
      rw [mulVec_sub]; simpa [sub_eq_zero] using huv
    exact sub_eq_zero.mp (Matrix.eq_zero_of_mulVec_eq_zero hP.ne_zero this)
  have hcv : ∑ x : Fin n → F, χ (((x + s) ⬝ᵥ (A *ᵥ (x + s))) - D) * ψ (k ⬝ᵥ x) =
      ψ (-(k ⬝ᵥ s)) * ∑ u : Fin n → F, χ (∑ i, a i * (u i + 0) ^ 2 - D) * ψ (∑ i, k' i * u i) := by
    rw [mul_sum]
    refine (Fintype.sum_bijective _ hg _ _ fun u => ?_).symm
    simp only [sub_add_cancel, Pi.zero_apply, add_zero, hQ]
    rw [dotProduct_sub, hL, sub_eq_add_neg (∑ i, k' i * u i), AddChar.map_add_eq_mul]
    ring
  have hχD : χ (D * A.det) = χ (D * ∏ i, a i) := by
    rw [← hdetD, show D * (A.det * P.det * P.det) = (D * A.det) * (P.det * P.det) by ring, map_mul χ (D * A.det), map_mul χ P.det P.det,
      chi_mul_self χ hq hP.ne_zero, mul_one]
  rw [hquad, hcv, hχD]
  simp only [add_zero]
  linear_combination (-ψ (-(k ⬝ᵥ s))) * hdiag


open MvPolynomial in
/-- Schwartz-Zippel over a finite field: a nonzero polynomial in `n ≥ 1` variables of total degree `d`
has at most `d q^(n-1)` zeros. -/
theorem sz_card (hn : 1 ≤ n) (p : MvPolynomial (Fin n) F) (hp : p ≠ 0) :
    (univ.filter fun k : Fin n → F => eval k p = 0).card ≤ p.totalDegree * Fintype.card F ^ (n - 1) := by
  have h := schwartz_zippel_totalDegree hp (univ : Finset F)
  have hq : (0 : ℚ≥0) < (Fintype.card F : ℚ≥0) := by exact_mod_cast Fintype.card_pos
  have e : (Fintype.piFinset fun _ : Fin n => (univ : Finset F)) = univ := by ext; simp
  rw [e] at h
  simp only [card_univ] at h
  rw [div_le_div_iff₀ (by positivity) hq] at h
  have hn' : (Fintype.card F : ℚ≥0) ^ n = Fintype.card F ^ (n - 1) * Fintype.card F := by
    rw [← pow_succ]; congr 1; omega
  rw [hn'] at h
  have : ((univ.filter fun k : Fin n → F => eval k p = 0).card : ℚ≥0) ≤
      (p.totalDegree * Fintype.card F ^ (n - 1) : ℕ) := by
    push_cast
    rw [← mul_assoc] at h
    exact le_of_mul_le_mul_right h hq
  exact_mod_cast this

open MvPolynomial in
/-- The quadratic polynomial `∑ M i j X i X j`. -/
noncomputable def quadPoly {n : ℕ} (M : Matrix (Fin n) (Fin n) F) : MvPolynomial (Fin n) F :=
  ∑ i, ∑ j, C (M i j) * (X i * X j)

open MvPolynomial in
theorem eval_quadPoly {n : ℕ} (M : Matrix (Fin n) (Fin n) F) (k : Fin n → F) :
    eval k (quadPoly M) = k ⬝ᵥ (M *ᵥ k) := by
  simp only [quadPoly, map_sum, map_mul, eval_C, eval_X, dotProduct, Matrix.mulVec, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

open MvPolynomial in
theorem totalDegree_quadPoly_le {n : ℕ} (M : Matrix (Fin n) (Fin n) F) : (quadPoly M).totalDegree ≤ 2 := by
  unfold quadPoly
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun i _ => ?_)
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun j _ => ?_)
  refine (totalDegree_mul _ _).trans ?_
  have h1 : (C (M i j) : MvPolynomial (Fin n) F).totalDegree = 0 := totalDegree_C _
  have h2 : (X i * X j : MvPolynomial (Fin n) F).totalDegree ≤ 2 :=
    (totalDegree_mul _ _).trans (by simp [totalDegree_X])
  omega

open MvPolynomial in
theorem coeff_quadPoly {n : ℕ} (M : Matrix (Fin n) (Fin n) F) (i j : Fin n) :
    (quadPoly M).coeff (Finsupp.single i 1 + Finsupp.single j 1) = if i = j then M i i else M i j + M j i := by
  have key : ∀ a b : Fin n, (C (M a b) * (X a * X b : MvPolynomial (Fin n) F)).coeff (Finsupp.single i 1 + Finsupp.single j 1)
      = if (a = i ∧ b = j) ∨ (a = j ∧ b = i) then M a b else 0 := by
    intro a b
    rw [coeff_C_mul, X, X, monomial_mul, coeff_monomial]
    by_cases h : (a = i ∧ b = j) ∨ (a = j ∧ b = i)
    · have : Finsupp.single a 1 + Finsupp.single b 1 = Finsupp.single i 1 + Finsupp.single j 1 := by
        rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · rfl
        · exact add_comm _ _
      simp [this, h]
    · have : ¬ (Finsupp.single a 1 + Finsupp.single b 1 = Finsupp.single i 1 + Finsupp.single j 1) := by
        rw [Finsupp.single_add_single_eq_single_add_single one_ne_zero one_ne_zero]
        intro h'
        rcases h' with h' | h' | h'
        · exact h (Or.inl h')
        · exact h (Or.inr ⟨h'.2.1, h'.2.2⟩)
        · omega
      simp [this, h]
  unfold quadPoly
  rw [coeff_sum]; simp_rw [coeff_sum, key]
  by_cases hij : i = j
  · subst hij
    simp [ite_and]
  · rw [if_neg hij]
    have : ∀ x y : Fin n, (if (x = i ∧ y = j) ∨ (x = j ∧ y = i) then M x y else 0) =
        (if x = i ∧ y = j then M x y else 0) + (if x = j ∧ y = i then M x y else 0) := by
      intro x y
      by_cases h1 : x = i ∧ y = j
      · have h2 : ¬ (x = j ∧ y = i) := fun h => hij (h1.1.symm.trans h.1)
        simp [h1, h2, hij]
      · by_cases h2 : x = j ∧ y = i
        · simp [h1, h2, Ne.symm hij, hij]
        · simp [h1, h2]
    simp_rw [this, Finset.sum_add_distrib, ite_and]
    simp

open MvPolynomial in
theorem quadPoly_ne_zero {n : ℕ} (h2 : (2 : F) ≠ 0) (M : Matrix (Fin n) (Fin n) F) (hsym : M.IsSymm)
    (hM : M ≠ 0) : quadPoly M ≠ 0 := by
  obtain ⟨i, j, hij⟩ : ∃ i j, M i j ≠ 0 := by
    by_contra hcon; push_neg at hcon; exact hM (by ext i j; exact hcon i j)
  intro h0
  have := coeff_quadPoly M i j
  rw [h0] at this
  simp only [MvPolynomial.coeff_zero] at this
  have hs : M j i = M i j := by
    have := congrFun (congrFun hsym i) j; simpa [Matrix.transpose_apply] using this
  split_ifs at this with hh
  · subst hh; exact hij this.symm
  · rw [hs, ← two_mul] at this
    exact mul_ne_zero h2 hij this.symm

open MvPolynomial in
/-- The linear polynomial `∑ s i X i`. -/
noncomputable def linPoly {n : ℕ} (s : Fin n → F) : MvPolynomial (Fin n) F := ∑ i, C (s i) * X i

open MvPolynomial in
theorem eval_linPoly {n : ℕ} (s k : Fin n → F) : eval k (linPoly s) = k ⬝ᵥ s := by
  simp only [linPoly, map_sum, map_mul, eval_C, eval_X, dotProduct]
  exact Finset.sum_congr rfl fun i _ => mul_comm _ _

open MvPolynomial in
theorem totalDegree_linPoly_le {n : ℕ} (s : Fin n → F) : (linPoly s).totalDegree ≤ 1 := by
  unfold linPoly
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun i _ => ?_)
  refine (totalDegree_mul _ _).trans ?_
  simp [totalDegree_X]

open MvPolynomial in
theorem linPoly_ne_zero {n : ℕ} (s : Fin n → F) (hs : s ≠ 0) : linPoly s ≠ 0 := by
  obtain ⟨i, hi⟩ : ∃ i, s i ≠ 0 := by
    by_contra hcon; push_neg at hcon; exact hs (funext hcon)
  intro h0
  have : (linPoly s).coeff (Finsupp.single i 1) = s i := by
    unfold linPoly
    rw [coeff_sum]
    simp_rw [coeff_C_mul, X, coeff_monomial]
    simp [Finsupp.single_left_inj]
  rw [h0] at this
  exact hi (by simpa using this.symm)

/-- (4) cone bound: for (s', M') ≠ 0 at most 2 q^{n-1} vectors k with k·s' = 0 and kᵀ M' k = 0. -/
theorem rank_cone_bound (h2 : (2 : F) ≠ 0) {n : ℕ} (hn : 1 ≤ n) (s' : Fin n → F) (M' : Matrix (Fin n) (Fin n) F)
    (hsym : M'.IsSymm) (hne : s' ≠ 0 ∨ M' ≠ 0) :
    (univ.filter fun k : Fin n → F => k ⬝ᵥ s' = 0 ∧ (k ⬝ᵥ (M' *ᵥ k)) = 0).card ≤ 2 * Fintype.card F ^ (n - 1) := by
  by_cases hs : s' = 0
  · have hM : M' ≠ 0 := hne.resolve_left (not_not.mpr hs)
    have hsub : (univ.filter fun k : Fin n → F => k ⬝ᵥ s' = 0 ∧ (k ⬝ᵥ (M' *ᵥ k)) = 0) ⊆
        univ.filter fun k : Fin n → F => MvPolynomial.eval k (quadPoly M') = 0 := by
      intro k hk
      simp only [mem_filter, mem_univ, true_and] at hk ⊢
      rw [eval_quadPoly]; exact hk.2
    refine (card_le_card hsub).trans ?_
    refine (sz_card hn _ (quadPoly_ne_zero h2 M' hsym hM)).trans ?_
    exact Nat.mul_le_mul_right _ (totalDegree_quadPoly_le M')
  · have hsub : (univ.filter fun k : Fin n → F => k ⬝ᵥ s' = 0 ∧ (k ⬝ᵥ (M' *ᵥ k)) = 0) ⊆
        univ.filter fun k : Fin n → F => MvPolynomial.eval k (linPoly s') = 0 := by
      intro k hk
      simp only [mem_filter, mem_univ, true_and] at hk ⊢
      rw [eval_linPoly]; exact hk.1
    refine (card_le_card hsub).trans ?_
    refine (sz_card hn _ (linPoly_ne_zero s' hs)).trans ?_
    exact Nat.mul_le_mul_right _ ((totalDegree_linPoly_le s').trans (by norm_num))
  -- symmetry and char != 2 are needed: an antisymmetric M' gives the zero form. Case s' ≠ 0: hyperplane, q^(n-1); case s' = 0: Schwartz-Zippel degree 2.

/-- (5) elementary Chernoff replacement: independent trials, each succeeding with conditional probability ≥ 1/4: Pr[fewer than d successes in M] ≤ 2^d (7/8)^M.
Model as: a Finset-average over {0,1}^M weighted... FILL (use PMF/Measure; or prove for the exact recursion f(M,d) = P(<d in M trials)). Numerical corollary: M ≥ 8d + 16 ln(1/δ) ⇒ 2^d (7/8)^M ≤ δ. -/
theorem markov_chernoff_numeric (d : ℕ) (δ : ℝ) (hδ : 0 < δ) (hδ1 : δ ≤ 1) (M : ℕ) (hM : (8 * d + 16 * Real.log (1 / δ) : ℝ) ≤ M) :
    (2 : ℝ) ^ d * (7 / 8 : ℝ) ^ M ≤ δ := by
  have hL : 0 ≤ Real.log (1 / δ) := Real.log_nonneg (by rw [le_div_iff₀ hδ]; linarith)
  have h1 : (2 : ℝ) ^ d ≤ Real.exp d := by
    calc (2 : ℝ) ^ d ≤ (Real.exp 1) ^ d := by
          apply pow_le_pow_left₀ (by norm_num); linarith [Real.add_one_le_exp (1 : ℝ)]
      _ = Real.exp d := by rw [← Real.exp_nat_mul]; simp
  have h2 : (7 / 8 : ℝ) ^ M ≤ Real.exp (-(M : ℝ) / 8) := by
    calc (7 / 8 : ℝ) ^ M ≤ (Real.exp (-1 / 8)) ^ M := by
          apply pow_le_pow_left₀ (by norm_num); linarith [Real.add_one_le_exp (-1 / 8 : ℝ)]
      _ = Real.exp (-(M : ℝ) / 8) := by rw [← Real.exp_nat_mul]; congr 1; ring
  have h3 : Real.exp ((d : ℝ)) * Real.exp (-(M : ℝ) / 8) ≤ δ := by
    rw [← Real.exp_add]
    have : Real.exp (-Real.log (1 / δ)) = δ := by
      rw [Real.exp_neg, Real.exp_log (by positivity)]; field_simp
    rw [← this]
    apply Real.exp_le_exp.mpr
    linarith
  calc (2 : ℝ) ^ d * (7 / 8 : ℝ) ^ M ≤ Real.exp d * Real.exp (-(M : ℝ) / 8) :=
        mul_le_mul h1 h2 (by positivity) (by positivity)
    _ ≤ δ := h3

/-- (6) output: with B = D A⁻¹ and c with χ c = χ D, f̂ x = c ((x+s)ᵀ B⁻¹ (x+s) - 1) satisfies χ (f̂ x) = χ (f x) for all x. -/
theorem output_equiv (χ : MulChar F ℂ) (hq : χ.IsQuadratic) {n : ℕ} (A : Matrix (Fin n) (Fin n) F) (hdet : IsUnit A.det)
    {D : F} (hD : D ≠ 0) (c : F) (hc : c ≠ 0) (hcD : χ c = χ D) (s x : Fin n → F) :
    χ (c * (((x + s) ⬝ᵥ ((D • A⁻¹)⁻¹ *ᵥ (x + s))) - 1)) = χ (((x + s) ⬝ᵥ (A *ᵥ (x + s))) - D) := by
  have hinv : (D • A⁻¹)⁻¹ = D⁻¹ • A := by
    apply Matrix.inv_eq_right_inv
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_inv_cancel₀ hD, one_smul,
      Matrix.nonsing_inv_mul _ hdet]
  rw [hinv, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
  have e : c * (D⁻¹ * ((x + s) ⬝ᵥ (A *ᵥ (x + s))) - 1) = (c * D⁻¹) * (((x + s) ⬝ᵥ (A *ᵥ (x + s))) - D) := by
    field_simp
  rw [e, map_mul (χ) (c * D⁻¹), map_mul, hcD, chi_inv_eq χ hq, chi_mul_self χ hq hD, one_mul]

/-! ### Non-vacuity -/

/-- The hypotheses of `fourier_formula_general` hold together over `ZMod 3` with `n = 2`, `A = 1`, `D = 1`,
and the theorem applies there. -/
theorem fourier_formula_general_content :
    ∃ (χ : MulChar (ZMod 3) ℂ) (ψ : AddChar (ZMod 3) ℂ), χ ≠ 1 ∧ χ.IsQuadratic ∧ ψ.IsPrimitive ∧
      (2 : ZMod 3) ≠ 0 ∧ Even 2 ∧ (1 : Matrix (Fin 2) (Fin 2) (ZMod 3)).IsSymm ∧
      IsUnit (1 : Matrix (Fin 2) (Fin 2) (ZMod 3)).det ∧ (1 : ZMod 3) ≠ 0 ∧
      ∀ s k : Fin 2 → ZMod 3,
        (Fintype.card (ZMod 3) : ℂ) ^ (2 + 1) *
            (∑ y ∈ univ.filter (fun y : ZMod 3 => y ^ 2 = 1 * (k ⬝ᵥ ((1 : Matrix (Fin 2) (Fin 2) (ZMod 3))⁻¹ *ᵥ k))), ψ y) *
              ψ (-(k ⬝ᵥ s)) =
          gaussSum χ ψ ^ (2 + 2) * χ (1 * (1 : Matrix (Fin 2) (Fin 2) (ZMod 3)).det) *
            ∑ x : Fin 2 → ZMod 3, χ (((x + s) ⬝ᵥ ((1 : Matrix (Fin 2) (Fin 2) (ZMod 3)) *ᵥ (x + s))) - 1) *
              ψ (k ⬝ᵥ x) := by
  have hF : ringChar (ZMod 3) ≠ 2 := by rw [ZMod.ringChar_zmod_n]; norm_num
  obtain ⟨h1, h2, -⟩ := gauss_hypotheses (F := ZMod 3) hF
  have hp := (gauss_hypotheses_zmod_three).2
  have h2' : (2 : ZMod 3) ≠ 0 := by decide
  exact ⟨_, ZMod.stdAddChar, h1, h2, hp, h2', ⟨1, rfl⟩, Matrix.isSymm_one, by simp, one_ne_zero,
    fun s k => fourier_formula_general _ h1 h2 _ hp h2' ⟨1, rfl⟩ 1 Matrix.isSymm_one (by simp) one_ne_zero s k⟩

/-- `rank_cone_bound` is sharp in its hypothesis: for `s' = 0`, `M' = 0` over `ZMod 3`, `n = 1` all `3`
vectors lie in the set, exceeding `2 * 3^0`; and the theorem applies for `s' = 1`. -/
theorem rank_cone_bound_content :
    (univ.filter fun k : Fin 1 → ZMod 3 => k ⬝ᵥ (0 : Fin 1 → ZMod 3) = 0 ∧
      (k ⬝ᵥ ((0 : Matrix (Fin 1) (Fin 1) (ZMod 3)) *ᵥ k)) = 0).card >
        2 * Fintype.card (ZMod 3) ^ (1 - 1) ∧
    (univ.filter fun k : Fin 1 → ZMod 3 => k ⬝ᵥ (1 : Fin 1 → ZMod 3) = 0 ∧
      (k ⬝ᵥ ((0 : Matrix (Fin 1) (Fin 1) (ZMod 3)) *ᵥ k)) = 0).card ≤
        2 * Fintype.card (ZMod 3) ^ (1 - 1) :=
  ⟨by
    rw [Finset.filter_true_of_mem (fun k _ => by simp)]
    simp [Fintype.card_fun, ZMod.card],
   rank_cone_bound (by decide) le_rfl _ _ Matrix.isSymm_zero (Or.inl (by decide))⟩

/-- `markov_chernoff_numeric` fails without its hypothesis on `M`, and holds at an instance. -/
theorem markov_chernoff_numeric_content :
    ¬ ((2 : ℝ) ^ 1 * (7 / 8 : ℝ) ^ 0 ≤ 1 / 2) ∧
    (2 : ℝ) ^ 1 * (7 / 8 : ℝ) ^ 100 ≤ 1 / 2 := by
  refine ⟨by norm_num, markov_chernoff_numeric 1 (1 / 2) (by norm_num) (by norm_num) 100 ?_⟩
  have : Real.log (1 / (1 / 2 : ℝ)) ≤ 2 := by
    rw [one_div_one_div]
    calc Real.log 2 ≤ 2 - 1 := Real.log_le_sub_one_of_pos (by norm_num)
      _ ≤ 2 := by norm_num
  push_cast
  linarith

/-- `output_equiv` has a concrete instance over `ZMod 3` (n = 1, A = 1). -/
theorem output_equiv_content :
    ∃ (χ : MulChar (ZMod 3) ℂ), χ.IsQuadratic ∧ χ ≠ 1 ∧
      ∀ x : Fin 1 → ZMod 3, χ (1 * (((x + 0) ⬝ᵥ (((1 : ZMod 3) • (1 : Matrix (Fin 1) (Fin 1) (ZMod 3))⁻¹)⁻¹ *ᵥ (x + 0))) - 1)) =
        χ (((x + 0) ⬝ᵥ ((1 : Matrix (Fin 1) (Fin 1) (ZMod 3)) *ᵥ (x + 0))) - 1) := by
  have hF : ringChar (ZMod 3) ≠ 2 := by rw [ZMod.ringChar_zmod_n]; norm_num
  obtain ⟨h1, h2, -⟩ := gauss_hypotheses (F := ZMod 3) hF
  refine ⟨_, h2, h1, fun x => ?_⟩
  have hu : IsUnit (1 : Matrix (Fin 1) (Fin 1) (ZMod 3)).det := by simp
  exact output_equiv (n := 1) _ h2 (1 : Matrix (Fin 1) (Fin 1) (ZMod 3)) hu (D := 1) one_ne_zero 1 one_ne_zero rfl 0 x

#print axioms fourier_formula_general
#print axioms rank_cone_bound
#print axioms markov_chernoff_numeric
#print axioms output_equiv
#print axioms fourier_formula_general_content
#print axioms rank_cone_bound_content
#print axioms markov_chernoff_numeric_content
#print axioms output_equiv_content

end LegendreRecon
