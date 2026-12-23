import StageStability.Basic

/-!
# Stability limit of communities whose species have life stages
-/

namespace StageStability

open Matrix Filter Topology

variable {ι n : Type*} [Fintype ι] [Nonempty ι] [Fintype n] [DecidableEq n] [Nonempty n]

/-! ## Largest roots of quadratics -/

/-- A real number at which the characteristic polynomial is nonpositive lies below the largest eigenvalue. -/
lemma le_topEig_of (a b c d x : ℝ) (h : (x - a) * (x - d) - b * c ≤ 0) :
    0 ≤ (a - d) ^ 2 + 4 * b * c ∧ x ≤ topEig a b c d := by
  have key : (2 * x - a - d) ^ 2 ≤ (a - d) ^ 2 + 4 * b * c := by nlinarith
  refine ⟨le_trans (sq_nonneg _) key, ?_⟩
  have := Real.abs_le_sqrt key
  unfold topEig
  linarith [le_abs_self (2 * x - a - d)]

lemma topEig_root (a b c d : ℝ) (h : 0 ≤ (a - d) ^ 2 + 4 * b * c) :
    (topEig a b c d - a) * (topEig a b c d - d) - b * c = 0 := by
  have := Real.sq_sqrt h
  unfold topEig
  linear_combination this / 4

lemma max_le_topEig (a b c d : ℝ) (hbc : 0 ≤ b * c) : a ≤ topEig a b c d ∧ d ≤ topEig a b c d :=
  ⟨(le_topEig_of a b c d a (by nlinarith)).2, (le_topEig_of a b c d d (by nlinarith)).2⟩

/-- Monotonicity of the largest eigenvalue of a nonnegative matrix. -/
lemma topEig_mono {a b c d a' b' c' d' : ℝ} (ha : 0 ≤ a) (hbc : 0 ≤ b * c) (haa : a ≤ a') (hdd : d ≤ d')
    (hbb : b * c ≤ b' * c') : topEig a b c d ≤ topEig a' b' c' d' := by
  have hbc' : 0 ≤ b' * c' := hbc.trans hbb
  have hm := max_le_topEig a b c d hbc
  have hm' := max_le_topEig a' b' c' d' hbc'
  have hr := topEig_root a b c d (by nlinarith [sq_nonneg (a - d)])
  set x := topEig a b c d with hx
  by_cases h1 : x ≤ a'
  · exact h1.trans hm'.1
  by_cases h2 : x ≤ d'
  · exact h2.trans hm'.2
  refine (le_topEig_of a' b' c' d' x ?_).2
  have : (x - a') * (x - d') ≤ (x - a) * (x - d) :=
    mul_le_mul (by linarith) (by linarith) (by linarith) (by linarith [hm.1])
  linarith

/-! ## The reduction to two by two matrices -/

/-- The two by two complex matrix with the given real entries. -/
noncomputable def mat2 (a b c d : ℝ) : Matrix (Fin 2) (Fin 2) ℂ := !![(a : ℂ), b; c, d]

lemma mem_spectrum_mat2 (a b c d : ℝ) (μ : ℂ) :
    μ ∈ spectrum ℂ (mat2 a b c d) ↔ (μ - a) * (μ - d) - b * c = 0 := by
  rw [spectrum.mem_iff, Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, not_not, Matrix.det_fin_two]
  simp [mat2, Matrix.algebraMap_matrix_apply]

lemma le_spectralRadius_mat2 (a b c d x : ℝ) (hx : 0 ≤ x) (h : (x - a) * (x - d) - b * c ≤ 0) :
    ENNReal.ofReal x ≤ spectralRadius ℂ (mat2 a b c d) := by
  obtain ⟨hdisc, hle⟩ := le_topEig_of a b c d x h
  have hmem : ((topEig a b c d : ℝ) : ℂ) ∈ spectrum ℂ (mat2 a b c d) := by
    rw [mem_spectrum_mat2]
    exact_mod_cast topEig_root a b c d hdisc
  rw [spectralRadius_eq_of_unital]
  refine le_trans ?_ (le_iSup₂ (f := fun (k : ℂ) (_ : k ∈ spectrum ℂ (mat2 a b c d)) => (‖k‖₊ : ENNReal)) _ hmem)
  rw [← enorm_eq_nnnorm, ← ofReal_norm_eq_enorm, Complex.norm_real, Real.norm_of_nonneg (hx.trans hle)]
  exact ENNReal.ofReal_le_ofReal hle

lemma spectralRadius_mat2_le (a b c d x : ℝ)
    (h : ∀ μ : ℂ, (μ - a) * (μ - d) - b * c = 0 → ‖μ‖ ≤ x) :
    spectralRadius ℂ (mat2 a b c d) ≤ ENNReal.ofReal x := by
  rw [spectralRadius_eq_of_unital]
  refine iSup₂_le fun μ hμ => ?_
  rw [← enorm_eq_nnnorm, ← ofReal_norm_eq_enorm]
  exact ENNReal.ofReal_le_ofReal (h μ ((mem_spectrum_mat2 a b c d μ).1 hμ))

lemma spectralRadius_mat2 (a b c d : ℝ) (had : 0 ≤ a + d) (hdisc : 0 ≤ (a - d) ^ 2 + 4 * b * c) :
    spectralRadius ℂ (mat2 a b c d) = ENNReal.ofReal (topEig a b c d) := by
  have hs := Real.sqrt_nonneg ((a - d) ^ 2 + 4 * b * c)
  have h0 : 0 ≤ topEig a b c d := by unfold topEig; linarith
  refine le_antisymm (spectralRadius_mat2_le _ _ _ _ _ fun μ hμ => ?_)
    (le_spectralRadius_mat2 _ _ _ _ _ h0 (topEig_root a b c d hdisc).le)
  set s := √((a - d) ^ 2 + 4 * b * c) with hsdef
  have hs2 : s ^ 2 = (a - d) ^ 2 + 4 * b * c := Real.sq_sqrt hdisc
  have hfac : (μ - (((a + d) + s) / 2 : ℝ)) * (μ - (((a + d) - s) / 2 : ℝ)) = 0 := by
    have hs2' : (s : ℂ) ^ 2 = ((a : ℂ) - d) ^ 2 + 4 * b * c := by exact_mod_cast hs2
    push_cast
    linear_combination hμ - hs2' / 4
  have htop : topEig a b c d = ((a + d) + s) / 2 := rfl
  rw [htop]
  rcases mul_eq_zero.1 hfac with h | h
  · rw [sub_eq_zero.1 h, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
  · rw [sub_eq_zero.1 h, Complex.norm_real, Real.norm_eq_abs, abs_le]
    constructor <;> linarith

/-- The sum of all entries, as a linear functional. -/
def total : Matrix n n ℂ →ₗ[ℂ] ℂ where
  toFun P := ∑ a, ∑ b, P a b
  map_add' P Q := by simp [Finset.sum_add_distrib]
  map_smul' t P := by simp [← Finset.mul_sum]

/-- A map of rank two, `P ↦ tr(P) A + (1ᵀP1) B`, has the spectral radius of its two by two matrix. -/
lemma spectralRadius_rank_two (T : Module.End ℂ (Matrix n n ℂ)) (A B : Matrix n n ℂ)
    (hT : ∀ P, T P = P.trace • A + total P • B) (M : Matrix (Fin 2) (Fin 2) ℂ)
    (h00 : M 0 0 = A.trace) (h01 : M 0 1 = B.trace) (h10 : M 1 0 = total A) (h11 : M 1 1 = total B) :
    spectralRadius ℂ T = spectralRadius ℂ M := by
  have key : ∀ μ : ℂ, μ ≠ 0 → (μ ∈ spectrum ℂ T ↔ μ ∈ spectrum ℂ M) := by
    intro μ hμ
    rw [← Module.End.hasEigenvalue_iff_mem_spectrum, ← Matrix.spectrum_toLin',
      ← Module.End.hasEigenvalue_iff_mem_spectrum]
    constructor
    · intro h
      obtain ⟨P, hP⟩ := h.exists_hasEigenvector
      have hPe : T P = μ • P := hP.apply_eq_smul
      refine Module.End.hasEigenvalue_of_hasEigenvector (x := ![P.trace, total P]) ⟨?_, ?_⟩
      · rw [Module.End.mem_eigenspace_iff, Matrix.toLin'_apply]
        have h1 := congrArg Matrix.trace hPe
        have h2 := congrArg total hPe
        rw [hT] at h1 h2
        simp only [Matrix.trace_add, Matrix.trace_smul, map_add, map_smul, smul_eq_mul] at h1 h2
        ext j
        fin_cases j
        · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, h00, h01]
          linear_combination h1
        · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, h10, h11]
          linear_combination h2
      · intro h0
        have e0 : P.trace = 0 := by simpa using congrFun h0 0
        have e1 : total P = 0 := by simpa using congrFun h0 1
        rw [hT, e0, e1] at hPe
        simp only [zero_smul, add_zero] at hPe
        exact hP.2 ((smul_eq_zero.1 hPe.symm).resolve_left hμ)
    · intro h
      obtain ⟨v, hv⟩ := h.exists_hasEigenvector
      have hve : M.mulVec v = μ • v := by
        rw [← Matrix.toLin'_apply]; exact hv.apply_eq_smul
      have e0 : (v 0 • A + v 1 • B).trace = μ * v 0 := by
        have := congrFun hve 0
        simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, h00, h01] at this
        simp only [Matrix.trace_add, Matrix.trace_smul, smul_eq_mul]
        linear_combination this
      have e1 : total (v 0 • A + v 1 • B) = μ * v 1 := by
        have := congrFun hve 1
        simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, h10, h11] at this
        simp only [map_add, map_smul, smul_eq_mul]
        linear_combination this
      refine Module.End.hasEigenvalue_of_hasEigenvector (x := v 0 • A + v 1 • B) ⟨?_, ?_⟩
      · rw [Module.End.mem_eigenspace_iff, hT, e0, e1, smul_add, smul_smul, smul_smul]
      · intro h0
        apply hv.2
        rw [h0] at e0 e1
        simp only [Matrix.trace_zero, map_zero] at e0 e1
        ext j
        fin_cases j
        · exact (mul_eq_zero.1 e0.symm).resolve_left hμ
        · exact (mul_eq_zero.1 e1.symm).resolve_left hμ
  have le : ∀ (s t : Set ℂ), (∀ μ : ℂ, μ ≠ 0 → μ ∈ s → μ ∈ t) →
      (⨆ k ∈ s, (‖k‖₊ : ENNReal)) ≤ ⨆ k ∈ t, (‖k‖₊ : ENNReal) := by
    intro s t h
    refine iSup₂_le fun k hk => ?_
    by_cases hk0 : k = 0
    · simp [hk0]
    · exact le_iSup₂ (f := fun (k : ℂ) (_ : k ∈ t) => (‖k‖₊ : ENNReal)) k (h k hk0 hk)
  rw [spectralRadius_eq_of_unital, spectralRadius_eq_of_unital]
  exact le_antisymm (le _ _ fun μ h => (key μ h).1) (le _ _ fun μ h => (key μ h).2)

/-! ## The transfer map -/

/-- Squared Frobenius norm. -/
noncomputable def frob (G : Matrix n n ℂ) : ℝ := ∑ a, ∑ b, Complex.normSq (G a b)

/-- Squared Euclidean norm of the vector of column sums. -/
noncomputable def colsq (G : Matrix n n ℂ) : ℝ := ∑ b, Complex.normSq (∑ a, G a b)

lemma trace_mul_conj (G : Matrix n n ℂ) : (G * Gᴴ).trace = (frob G : ℂ) := by
  simp [frob, Matrix.trace, Matrix.mul_apply, Complex.mul_conj]

lemma total_mul_conj (G : Matrix n n ℂ) : total (G * Gᴴ) = (colsq G : ℂ) := by
  have h : total (G * Gᴴ) = ∑ c, (∑ a, G a c) * (starRingEnd ℂ) (∑ b, G b c) := by
    show ∑ a, ∑ b, (G * Gᴴ) a b = _
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, map_sum, Finset.sum_mul_sum, starRingEnd_apply]
    rw [Finset.sum_congr rfl fun a _ => Finset.sum_comm, Finset.sum_comm]
  rw [h]
  simp [colsq, Complex.mul_conj, -map_sum]

lemma mul_ones_mul_conj (G : Matrix n n ℂ) (s : ℂ) (hG : ∀ a, ∑ b, G a b = s) :
    G * (Matrix.of fun _ _ => (1 : ℂ)) * Gᴴ = (Complex.normSq s : ℂ) • (Matrix.of fun _ _ => (1 : ℂ)) := by
  ext a b
  simp only [Matrix.mul_apply, Matrix.of_apply, mul_one, Matrix.conjTranspose_apply, Matrix.smul_apply,
    smul_eq_mul]
  rw [← Finset.mul_sum, ← star_sum, hG, hG, ← Complex.mul_conj]
  rfl

/-- The transfer map reduces to a two by two matrix when the resolvents have constant row sums. -/
lemma spectralRadius_transfer (D : ι → Matrix n n ℝ) (ρ : ℝ) (z s : ℂ)
    (hs : ∀ i a, ∑ b, res (D i) z a b = s) :
    spectralRadius ℂ (transfer D ρ z) = spectralRadius ℂ (mat2
      ((1 - ρ) * ((∑ i, frob (res (D i) z)) / Fintype.card ι))
      (ρ * Fintype.card n * Complex.normSq s)
      ((1 - ρ) * ((∑ i, colsq (res (D i) z)) / Fintype.card ι))
      (ρ * (Fintype.card n : ℝ) ^ 2 * Complex.normSq s)) := by
  set J : Matrix n n ℂ := Matrix.of fun _ _ => (1 : ℂ) with hJ
  set A : Matrix n n ℂ := ((Fintype.card ι : ℂ)⁻¹ * ((1 - ρ : ℝ) : ℂ)) •
    ∑ i, res (D i) z * (res (D i) z)ᴴ with hA
  set B : Matrix n n ℂ := ((ρ : ℂ) * (Complex.normSq s : ℂ)) • J with hB
  have hcard : (Fintype.card ι : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have trJ : J.trace = Fintype.card n := by simp [hJ, Matrix.trace]
  have toJ : total J = (Fintype.card n : ℂ) ^ 2 := by
    show ∑ a, ∑ b, J a b = _
    simp [hJ, sq]
  apply spectralRadius_rank_two _ A B
  · intro P
    have hterm : ∀ i, res (D i) z * cov ρ P * (res (D i) z)ᴴ
        = (((1 - ρ : ℝ) : ℂ) * P.trace) • (res (D i) z * (res (D i) z)ᴴ)
          + ((ρ : ℂ) * total P * (Complex.normSq s : ℂ)) • J := by
      intro i
      have hc : cov ρ P = (((1 - ρ : ℝ) : ℂ) * P.trace) • (1 : Matrix n n ℂ) + ((ρ : ℂ) * total P) • J := by
        rw [mul_smul, mul_smul]; rfl
      rw [hc, Matrix.mul_add, Matrix.add_mul]
      simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one]
      rw [hJ, mul_ones_mul_conj _ s (hs i), smul_smul]
    have hT : transfer D ρ z P = (Fintype.card ι : ℂ)⁻¹ • ∑ i, res (D i) z * cov ρ P * (res (D i) z)ᴴ := by
      simp [transfer, LinearMap.sum_apply]
    rw [hT]
    simp only [hterm, Finset.sum_add_distrib, ← Finset.smul_sum, Finset.sum_const, Finset.card_univ]
    rw [hA, hB, smul_add, ← Nat.cast_smul_eq_nsmul ℂ]
    simp only [smul_smul]
    congr 1
    · congr 1; ring
    · congr 1; field_simp
  · rw [hA]
    simp only [mat2, of_apply, cons_val', cons_val_zero, cons_val_fin_one, Matrix.trace_smul,
      Matrix.trace_sum, trace_mul_conj, smul_eq_mul]
    push_cast; ring
  · rw [hB, Matrix.trace_smul, trJ]
    simp [mat2]; ring
  · rw [hA]
    simp only [mat2, of_apply, cons_val', cons_val_zero, cons_val_one, cons_val_fin_one, map_smul,
      map_sum, total_mul_conj, smul_eq_mul]
    push_cast; ring
  · rw [hB, map_smul, toJ]
    simp [mat2]; ring

/-! ## Resolvents of matrices with constant row sums -/

lemma inv_row_sum {m : Type*} [Fintype m] [DecidableEq m] (A : Matrix m m ℂ) (t : ℂ) (hdet : A.det ≠ 0)
    (ht : t ≠ 0) (h : ∀ a, ∑ b, A a b = t) (a : m) : ∑ b, A⁻¹ a b = t⁻¹ := by
  have h1 : A.mulVec 1 = t • (1 : m → ℂ) := by
    ext i; simp [Matrix.mulVec, dotProduct, h]
  have h2 := congrArg (A⁻¹.mulVec) h1
  rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.2 hdet), Matrix.one_mulVec,
    Matrix.mulVec_smul] at h2
  have h3 := congrFun h2 a
  simp [Matrix.mulVec, dotProduct] at h3
  exact eq_inv_of_mul_eq_one_right h3.symm

lemma res_row_sum (D : Matrix n n ℝ) (q : ℝ) (z : ℂ) (hrow : D.mulVec 1 = fun _ => -q)
    (hdet : (z • (1 : Matrix n n ℂ) - D.map Complex.ofReal).det ≠ 0) (hz : z + q ≠ 0) (a : n) :
    ∑ b, res D z a b = (z + q)⁻¹ := by
  refine inv_row_sum _ _ hdet hz (fun i => ?_) a
  have h : ∑ b, D i b = -q := by
    simpa [Matrix.mulVec, dotProduct] using congrFun hrow i
  have h' : ∑ b, (D i b : ℂ) = -q := by exact_mod_cast h
  simp [Matrix.sub_apply, Matrix.one_apply, Finset.sum_sub_distrib, h']

lemma ne_add_of_re {z : ℂ} {q : ℝ} (hz : 0 ≤ z.re) (hq : 0 < q) : z + q ≠ 0 := by
  intro h
  have := congrArg Complex.re h
  simp at this
  linarith

lemma sq_le_normSq_add {z : ℂ} {q : ℝ} (hz : 0 ≤ z.re) (hq : 0 ≤ q) : q ^ 2 ≤ Complex.normSq (z + q) := by
  rw [Complex.normSq_apply]
  simp
  nlinarith [mul_self_nonneg z.im]

/-- Cauchy-Schwarz for a finite sum of complex numbers. -/
lemma normSq_sum_le {m : Type*} [Fintype m] (f : m → ℂ) :
    Complex.normSq (∑ i, f i) ≤ Fintype.card m * ∑ i, Complex.normSq (f i) := by
  simp only [Complex.normSq_eq_norm_sq]
  have h1 : ‖∑ i, f i‖ ^ 2 ≤ (∑ i, ‖f i‖) ^ 2 := by
    gcongr; exact norm_sum_le _ _
  have h2 := sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := fun i => ‖f i‖)
  exact h1.trans (by simpa using h2)

lemma colsq_le (G : Matrix n n ℂ) : colsq G ≤ Fintype.card n * frob G := by
  unfold colsq frob
  rw [Finset.sum_comm (f := fun a b => Complex.normSq (G a b)), Finset.mul_sum]
  exact Finset.sum_le_sum fun b _ => normSq_sum_le _

lemma le_colsq (G : Matrix n n ℂ) (s : ℂ) (h : ∀ a, ∑ b, G a b = s) :
    Fintype.card n * Complex.normSq s ≤ colsq G := by
  have hN : (0 : ℝ) < Fintype.card n := by exact_mod_cast Fintype.card_pos
  have htot : ∑ b, ∑ a, G a b = (Fintype.card n : ℂ) * s := by
    rw [Finset.sum_comm]; simp [h]
  have := normSq_sum_le (fun b => ∑ a, G a b)
  rw [htot, map_mul] at this
  simp only [Complex.normSq_natCast] at this
  unfold colsq
  nlinarith

/-- The lower bound, using only that the life cycles are invertible. -/
lemma critInvSq_ge_of_det (D : ι → Matrix n n ℝ) (ρ q : ℝ) (hq : 0 < q)
    (hdet : ∀ i, ((0 : ℂ) • (1 : Matrix n n ℂ) - (D i).map Complex.ofReal).det ≠ 0)
    (hrow : ∀ i, (D i).mulVec 1 = fun _ => -q) (hρ : 0 ≤ 1 + ((Fintype.card n : ℝ) ^ 2 - 1) * ρ) (hρ1 : ρ ≤ 1) :
    ENNReal.ofReal ((1 + ((Fintype.card n : ℝ) ^ 2 - 1) * ρ) / q ^ 2) ≤ critInvSq D ρ := by
  refine le_trans ?_ (le_iSup (fun z : {z : ℂ // 0 ≤ z.re} => spectralRadius ℂ (transfer D ρ z)) ⟨0, by simp⟩)
  have hs : ∀ i a, ∑ b, res (D i) 0 a b = ((0 : ℂ) + q)⁻¹ := fun i a =>
    res_row_sum (D i) q 0 (hrow i) (hdet i) (ne_add_of_re (by simp) hq) a
  rw [spectralRadius_transfer D ρ 0 _ hs]
  have hsq : Complex.normSq ((0 : ℂ) + q)⁻¹ = (q ^ 2)⁻¹ := by
    simp [Complex.normSq_ofReal, sq]
  rw [hsq]
  set N : ℝ := (Fintype.card n : ℝ) with hN
  set g := (∑ i, frob (res (D i) 0)) / (Fintype.card ι : ℝ) with hg
  set w := (∑ i, colsq (res (D i) 0)) / (Fintype.card ι : ℝ) with hw
  have hN0 : 0 < N := by rw [hN]; exact_mod_cast Fintype.card_pos
  have hS : (0 : ℝ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos
  have hwg : w ≤ N * g := by
    rw [hw, hg, mul_div_assoc', Finset.mul_sum]
    gcongr with i
    exact colsq_le _
  have hwN : N * (q ^ 2)⁻¹ ≤ w := by
    rw [hw, le_div_iff₀ hS]
    have := Finset.sum_le_sum (s := Finset.univ) fun i _ => le_colsq (res (D i) 0) _ (hs i)
    simp only [hsq, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at this
    rw [mul_comm]; exact this
  refine le_spectralRadius_mat2 _ _ _ _ _ (div_nonneg hρ (sq_nonneg q)) ?_
  obtain ⟨u, hu⟩ : ∃ u, u = (q ^ 2)⁻¹ := ⟨_, rfl⟩
  have hu0 : 0 < u := by rw [hu]; positivity
  rw [← hu] at hwN ⊢
  have hx : (1 + (N ^ 2 - 1) * ρ) / q ^ 2 = (1 + (N ^ 2 - 1) * ρ) * u := by rw [hu, div_eq_mul_inv]
  rw [hx]
  have key : 0 ≤ (1 - ρ) * (g - u) + ρ * N * (w - N * u) := by
    have hgu : u ≤ g := le_of_mul_le_mul_left (hwN.trans hwg) hN0
    rcases le_or_gt 0 ρ with h | h
    · exact add_nonneg (mul_nonneg (by linarith) (by linarith))
        (mul_nonneg (mul_nonneg h hN0.le) (by linarith))
    · have h1 : ρ * N * (N * (g - u)) ≤ ρ * N * (w - N * u) :=
        mul_le_mul_of_nonpos_left (by linarith) (mul_nonpos_of_nonpos_of_nonneg h.le hN0.le)
      have h2 : 0 ≤ (1 + (N ^ 2 - 1) * ρ) * (g - u) := mul_nonneg hρ (by linarith)
      nlinarith
  have : ((1 + (N ^ 2 - 1) * ρ) * u - (1 - ρ) * g) * ((1 + (N ^ 2 - 1) * ρ) * u - ρ * N ^ 2 * u)
      - ρ * N * u * ((1 - ρ) * w)
      = -((1 - ρ) * u * ((1 - ρ) * (g - u) + ρ * N * (w - N * u))) := by ring
  rw [this, neg_nonpos]
  exact mul_nonneg (mul_nonneg (by linarith) hu0.le) key

/-- Theorem 2 (i): upper bound on the critical complexity for every life cycle. -/
theorem critInvSq_ge (D : ι → Matrix n n ℝ) (ρ q : ℝ) (hq : 0 < q) (hstab : ∀ i, IsStable (D i))
    (hrow : ∀ i, (D i).mulVec 1 = fun _ => -q) (hρ : 0 ≤ 1 + ((Fintype.card n : ℝ) ^ 2 - 1) * ρ) (hρ1 : ρ ≤ 1) :
    ENNReal.ofReal ((1 + ((Fintype.card n : ℝ) ^ 2 - 1) * ρ) / q ^ 2) ≤ critInvSq D ρ := by
  refine critInvSq_ge_of_det D ρ q hq (fun i h => ?_) hrow hρ hρ1
  have hmem : (0 : ℂ) ∈ spectrum ℂ ((D i).map Complex.ofReal) := by
    rw [spectrum.mem_iff, Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, not_not, map_zero]
    rwa [zero_smul] at h
  exact lt_irrefl _ (hstab i 0 hmem)

/-! ## Nonnegative off-diagonal entries -/

section Metzler

variable (D : Matrix n n ℝ) (q : ℝ) (hq : 0 < q) (hrow : D.mulVec 1 = fun _ => -q)
  (hoff : ∀ a b, a ≠ b → 0 ≤ D a b)
include hq hrow hoff

omit [Nonempty n] in
lemma diag_eq (a : n) : -D a a = q + ∑ b ∈ Finset.univ.erase a, D a b := by
  have h : ∑ b, D a b = -q := by simpa [Matrix.mulVec, dotProduct] using congrFun hrow a
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a)] at h
  linarith

omit [Nonempty n] in
lemma diag_neg (a : n) : 0 < -D a a := by
  rw [diag_eq D q hq hrow hoff a]
  have : 0 ≤ ∑ b ∈ Finset.univ.erase a, D a b :=
    Finset.sum_nonneg fun b hb => hoff a b (Finset.ne_of_mem_erase hb).symm
  linarith

omit [Nonempty n] in
lemma neg_diag_le_norm (z : ℂ) (hz : 0 ≤ z.re) (a : n) : -D a a ≤ ‖z - (D a a : ℂ)‖ := by
  refine le_trans ?_ (Complex.re_le_norm _)
  simp
  linarith

omit [Nonempty n] in
lemma metzler_det (z : ℂ) (hz : 0 ≤ z.re) : (z • (1 : Matrix n n ℂ) - D.map Complex.ofReal).det ≠ 0 := by
  refine det_ne_zero_of_sum_row_lt_diag fun a => ?_
  have h1 : ∑ b ∈ Finset.univ.erase a, ‖(z • (1 : Matrix n n ℂ) - D.map Complex.ofReal) a b‖
      = ∑ b ∈ Finset.univ.erase a, D a b := by
    refine Finset.sum_congr rfl fun b hb => ?_
    have hab : a ≠ b := (Finset.ne_of_mem_erase hb).symm
    simp [Matrix.one_apply_ne hab, abs_of_nonneg (hoff a b hab)]
  have h2 : (z • (1 : Matrix n n ℂ) - D.map Complex.ofReal) a a = z - (D a a : ℂ) := by simp
  rw [h1, h2]
  have := neg_diag_le_norm D q hq hrow hoff z hz a
  rw [diag_eq D q hq hrow hoff a] at this
  linarith

omit [Nonempty n] in
/-- Maximum principle. -/
lemma max_principle (d : n → ℝ) (h : ∀ a, ∑ b, -D a b * d b ≤ 0) (a : n) : d a ≤ 0 := by
  obtain ⟨m, -, hm⟩ := Finset.exists_max_image Finset.univ d ⟨a, Finset.mem_univ a⟩
  refine (hm a (Finset.mem_univ a)).trans ?_
  by_contra hpos
  push Not at hpos
  have h1 := h m
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ m)] at h1
  have h2 : ∑ b ∈ Finset.univ.erase m, D m b * d b ≤ (∑ b ∈ Finset.univ.erase m, D m b) * d m := by
    rw [Finset.sum_mul]
    exact Finset.sum_le_sum fun b hb =>
      mul_le_mul_of_nonneg_left (hm b (Finset.mem_univ b)) (hoff m b (Finset.ne_of_mem_erase hb).symm)
  have h3 : (∑ b ∈ Finset.univ.erase m, D m b) = -D m m - q := by
    have := diag_eq D q hq hrow hoff m; linarith
  simp only [neg_mul, Finset.sum_neg_distrib] at h1
  rw [h3] at h2
  nlinarith [mul_pos hq hpos]

omit [Nonempty n] in
lemma real_det : (-D).det ≠ 0 := by
  have h := metzler_det D q hq hrow hoff 0 (by simp)
  intro h0
  apply h
  have : ((0 : ℂ) • (1 : Matrix n n ℂ) - D.map Complex.ofReal) = (Complex.ofRealHom.mapMatrix) (-D) := by
    ext a b; simp
  rw [this, ← RingHom.map_det, h0, map_zero]

omit [Nonempty n] in
lemma res_zero : res D 0 = (-D)⁻¹.map Complex.ofReal := by
  refine Matrix.inv_eq_right_inv ?_
  have h1 : ((0 : ℂ) • (1 : Matrix n n ℂ) - D.map Complex.ofReal) = (Complex.ofRealHom.mapMatrix) (-D) := by
    ext a b; simp
  have h2 : (-D)⁻¹.map Complex.ofReal = (Complex.ofRealHom.mapMatrix) (-D)⁻¹ := rfl
  rw [h1, h2, ← map_mul,
    Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.2 (real_det D q hq hrow hoff)), map_one]

omit [Nonempty n] in
/-- Entrywise domination of the resolvent by its value at zero. -/
lemma norm_res_le (z : ℂ) (hz : 0 ≤ z.re) (a b : n) : ‖res D z a b‖ ≤ (-D)⁻¹ a b := by
  set M := z • (1 : Matrix n n ℂ) - D.map Complex.ofReal with hM
  have hX : M * res D z = 1 :=
    Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.2 (metzler_det D q hq hrow hoff z hz))
  have hY : (-D) * (-D)⁻¹ = 1 :=
    Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.2 (real_det D q hq hrow hoff))
  have := max_principle D q hq hrow hoff (fun c => ‖res D z c b‖ - (-D)⁻¹ c b) (fun i => ?_) a
  · linarith
  have eY : ∑ c, -D i c * (-D)⁻¹ c b = (1 : Matrix n n ℝ) i b := by
    rw [← hY]; simp [Matrix.mul_apply]
  have eX : (M i i) * res D z i b
      = (1 : Matrix n n ℂ) i b + ∑ c ∈ Finset.univ.erase i, (D i c : ℂ) * res D z c b := by
    have h := congrFun (congrFun hX i) b
    rw [Matrix.mul_apply, ← Finset.add_sum_erase _ _ (Finset.mem_univ i)] at h
    have h' : ∑ c ∈ Finset.univ.erase i, M i c * res D z c b
        = - ∑ c ∈ Finset.univ.erase i, (D i c : ℂ) * res D z c b := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun c hc => ?_
      have hic : i ≠ c := (Finset.ne_of_mem_erase hc).symm
      simp [hM, Matrix.one_apply_ne hic]
    rw [h'] at h
    linear_combination h
  have bound : -D i i * ‖res D z i b‖
      ≤ (1 : Matrix n n ℝ) i b + ∑ c ∈ Finset.univ.erase i, D i c * ‖res D z c b‖ := by
    have hMii : M i i = z - (D i i : ℂ) := by simp [hM]
    calc -D i i * ‖res D z i b‖ ≤ ‖M i i‖ * ‖res D z i b‖ := by
            rw [hMii]
            exact mul_le_mul_of_nonneg_right (neg_diag_le_norm D q hq hrow hoff z hz i) (norm_nonneg _)
      _ = ‖M i i * res D z i b‖ := (norm_mul _ _).symm
      _ ≤ ‖(1 : Matrix n n ℂ) i b‖ + ‖∑ c ∈ Finset.univ.erase i, (D i c : ℂ) * res D z c b‖ := by
            rw [eX]; exact norm_add_le _ _
      _ ≤ _ := by
            refine add_le_add (le_of_eq ?_) ((norm_sum_le _ _).trans (le_of_eq ?_))
            · by_cases h : i = b <;> simp [Matrix.one_apply, h]
            · refine Finset.sum_congr rfl fun c hc => ?_
              rw [norm_mul, Complex.norm_real,
                Real.norm_of_nonneg (hoff i c (Finset.ne_of_mem_erase hc).symm)]
  simp only [mul_sub, Finset.sum_sub_distrib]
  rw [eY, ← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
  simp only [neg_mul, Finset.sum_neg_distrib]
  linarith

end Metzler

/-- Theorem 2 (ii): explicit critical complexity for nonnegative off-diagonal entries and `ρ ≥ 0`. -/
theorem critInvSq_eq (D : ι → Matrix n n ℝ) (ρ q : ℝ) (hq : 0 < q)
    (hrow : ∀ i, (D i).mulVec 1 = fun _ => -q) (hoff : ∀ i a b, a ≠ b → 0 ≤ D i a b)
    (hρ : 0 ≤ ρ) (hρ1 : ρ ≤ 1) :
    critInvSq D ρ = ENNReal.ofReal (topEig
      ((1 - ρ) * ((∑ i, ∑ a, ∑ b, ((D i)⁻¹ a b) ^ 2) / Fintype.card ι))
      ((1 - ρ) * Fintype.card n / q ^ 2)
      (ρ * ((∑ i, ∑ b, (∑ a, (D i)⁻¹ a b) ^ 2) / Fintype.card ι))
      (ρ * (Fintype.card n : ℝ) ^ 2 / q ^ 2)) := by
  set N : ℝ := (Fintype.card n : ℝ) with hN
  have hN0 : 0 ≤ N := by positivity
  have h1ρ : 0 ≤ 1 - ρ := by linarith
  -- the reduced matrix at every point of the half-plane
  set g : ℂ → ℝ := fun z => (∑ i, frob (res (D i) z)) / Fintype.card ι with hg
  set w : ℂ → ℝ := fun z => (∑ i, colsq (res (D i) z)) / Fintype.card ι with hw
  set h : ℂ → ℝ := fun z => Complex.normSq (z + q)⁻¹ with hh
  have red : ∀ z : ℂ, 0 ≤ z.re → spectralRadius ℂ (transfer D ρ z) = spectralRadius ℂ
      (mat2 ((1 - ρ) * g z) (ρ * N * h z) ((1 - ρ) * w z) (ρ * N ^ 2 * h z)) := fun z hz =>
    spectralRadius_transfer D ρ z _ fun i a =>
      res_row_sum (D i) q z (hrow i) (metzler_det (D i) q hq (hrow i) (hoff i) z hz) (ne_add_of_re hz hq) a
  have g0 : ∀ z, 0 ≤ g z := fun z => by
    simp only [hg, frob]
    exact div_nonneg (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
      Finset.sum_nonneg fun _ _ => Complex.normSq_nonneg _) (by positivity)
  have w0 : ∀ z, 0 ≤ w z := fun z => by
    simp only [hw, colsq]
    exact div_nonneg (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => Complex.normSq_nonneg _)
      (by positivity)
  have h0 : ∀ z, 0 ≤ h z := fun z => Complex.normSq_nonneg _
  have dom : ∀ z : ℂ, 0 ≤ z.re → ∀ i a b, ‖res (D i) z a b‖ ≤ ‖res (D i) 0 a b‖ := by
    intro z hz i a b
    have h1 := norm_res_le (D i) q hq (hrow i) (hoff i) z hz a b
    rw [res_zero (D i) q hq (hrow i) (hoff i), map_apply, Complex.norm_real, Real.norm_eq_abs]
    exact h1.trans (le_abs_self _)
  have gle : ∀ z : ℂ, 0 ≤ z.re → g z ≤ g 0 := by
    intro z hz
    simp only [hg, frob, Complex.normSq_eq_norm_sq]
    gcongr with i _ a _ b
    exact dom z hz i a b
  have wle : ∀ z : ℂ, 0 ≤ z.re → w z ≤ w 0 := by
    intro z hz
    simp only [hw, colsq, Complex.normSq_eq_norm_sq]
    gcongr with i _ b
    have h2 : ∀ a, res (D i) 0 a b = (((-(D i))⁻¹ a b : ℝ) : ℂ) := fun a => by
      rw [res_zero (D i) q hq (hrow i) (hoff i), map_apply]
    have hnn : ∀ a, 0 ≤ (-(D i))⁻¹ a b := fun a =>
      (norm_nonneg _).trans (norm_res_le (D i) q hq (hrow i) (hoff i) 0 (by simp) a b)
    simp only [h2]
    rw [← Complex.ofReal_sum, Complex.norm_real, Real.norm_of_nonneg (Finset.sum_nonneg fun a _ => hnn a)]
    exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun a _ =>
      norm_res_le (D i) q hq (hrow i) (hoff i) z hz a b)
  have hle : ∀ z : ℂ, 0 ≤ z.re → h z ≤ h 0 := by
    intro z hz
    simp only [hh, map_inv₀, zero_add, Complex.normSq_ofReal]
    refine inv_anti₀ (by positivity) ?_
    rw [← sq]
    exact sq_le_normSq_add hz hq.le
  have bc0 : ∀ z, 0 ≤ (ρ * N * h z) * ((1 - ρ) * w z) := fun z =>
    mul_nonneg (mul_nonneg (mul_nonneg hρ hN0) (h0 z)) (mul_nonneg h1ρ (w0 z))
  have rad : ∀ z : ℂ, 0 ≤ z.re → spectralRadius ℂ (transfer D ρ z) = ENNReal.ofReal (topEig
      ((1 - ρ) * g z) (ρ * N * h z) ((1 - ρ) * w z) (ρ * N ^ 2 * h z)) := by
    intro z hz
    rw [red z hz]
    refine spectralRadius_mat2 _ _ _ _ (add_nonneg (mul_nonneg h1ρ (g0 z))
      (mul_nonneg (mul_nonneg hρ (sq_nonneg N)) (h0 z))) ?_
    have := bc0 z
    nlinarith [sq_nonneg ((1 - ρ) * g z - ρ * N ^ 2 * h z)]
  have max0 : critInvSq D ρ = ENNReal.ofReal (topEig
      ((1 - ρ) * g 0) (ρ * N * h 0) ((1 - ρ) * w 0) (ρ * N ^ 2 * h 0)) := by
    refine le_antisymm (iSup_le fun ⟨z, hz⟩ => ?_) ?_
    · rw [rad z hz]
      refine ENNReal.ofReal_le_ofReal (topEig_mono (mul_nonneg h1ρ (g0 z)) (bc0 z) ?_ ?_ ?_)
      · exact mul_le_mul_of_nonneg_left (gle z hz) h1ρ
      · exact mul_le_mul_of_nonneg_left (hle z hz) (mul_nonneg hρ (sq_nonneg N))
      · exact mul_le_mul (mul_le_mul_of_nonneg_left (hle z hz) (mul_nonneg hρ hN0))
          (mul_le_mul_of_nonneg_left (wle z hz) h1ρ) (mul_nonneg h1ρ (w0 z))
          (mul_nonneg (mul_nonneg hρ hN0) (h0 0))
    · rw [← rad 0 (by simp)]
      exact le_iSup (fun z : {z : ℂ // 0 ≤ z.re} => spectralRadius ℂ (transfer D ρ z)) ⟨0, by simp⟩
  have entry : ∀ i a b, res (D i) 0 a b = ((-((D i)⁻¹ a b) : ℝ) : ℂ) := by
    intro i a b
    have hinv : (-(D i))⁻¹ = -(D i)⁻¹ := by
      refine Matrix.inv_eq_right_inv ?_
      have hd : IsUnit (D i).det := by
        have := real_det (D i) q hq (hrow i) (hoff i)
        rw [det_neg] at this
        exact isUnit_iff_ne_zero.2 (right_ne_zero_of_mul this)
      rw [neg_mul_neg, Matrix.mul_nonsing_inv _ hd]
    rw [res_zero (D i) q hq (hrow i) (hoff i), map_apply, hinv, Matrix.neg_apply]
  have eg : g 0 = (∑ i, ∑ a, ∑ b, ((D i)⁻¹ a b) ^ 2) / Fintype.card ι := by
    simp only [hg, frob, entry, Complex.normSq_ofReal, neg_mul_neg, ← sq, neg_sq]
  have ew : w 0 = (∑ i, ∑ b, (∑ a, (D i)⁻¹ a b) ^ 2) / Fintype.card ι := by
    simp only [hw, colsq, entry, ← Complex.ofReal_sum, Complex.normSq_ofReal, Finset.sum_neg_distrib,
      neg_mul_neg, ← sq, neg_sq]
  have eh : h 0 = (q ^ 2)⁻¹ := by
    simp [hh, Complex.normSq_ofReal, sq]
  rw [max0, eg, ew, eh]
  congr 1
  unfold topEig
  congr 4
  · ring

/-! ## Two stages -/

lemma twoStage_data (c φ γ : ℝ) (hc : 0 ≤ c) (hc1 : c ≤ 1) (hφ : 0 < φ) (hγ : 0 < γ) (z : ℂ) (hz : 0 ≤ z.re) :
    let u : ℂ := z + ((1 + c : ℝ) : ℂ)
    let v : ℂ := z + ((φ + γ + 1 - c : ℝ) : ℂ)
    (∀ a, ∑ b, res (twoStage c φ γ) z a b = u⁻¹) ∧
    frob (res (twoStage c φ γ) z)
      = (Complex.normSq v)⁻¹ + (Complex.normSq u)⁻¹ * (1 + (φ - γ) ^ 2 * (Complex.normSq v)⁻¹) ∧
    colsq (res (twoStage c φ γ) z) = 2 * ((Complex.normSq u)⁻¹ * (1 + (φ - γ) ^ 2 * (Complex.normSq v)⁻¹)) := by
  intro u v
  have hu : u ≠ 0 := ne_add_of_re hz (by linarith)
  have hv : v ≠ 0 := ne_add_of_re hz (by linarith)
  have hM : z • (1 : Matrix (Fin 2) (Fin 2) ℂ) - (twoStage c φ γ).map Complex.ofReal
      = !![z + 1 + φ, (c : ℂ) - φ; (c : ℂ) - γ, z + 1 + γ] := by
    ext a b
    fin_cases a <;> fin_cases b <;> simp [twoStage] <;> ring
  have hdet : (z • (1 : Matrix (Fin 2) (Fin 2) ℂ) - (twoStage c φ γ).map Complex.ofReal).det = u * v := by
    rw [hM, det_fin_two_of]
    simp only [u, v]; push_cast; ring
  have hres : res (twoStage c φ γ) z = (u * v)⁻¹ • !![z + 1 + γ, (φ : ℂ) - c; (γ : ℂ) - c, z + 1 + φ] := by
    unfold res
    rw [Matrix.inv_def, hdet, hM, adjugate_fin_two_of, Ring.inverse_eq_inv']
    simp
  have hrow : (twoStage c φ γ).mulVec 1 = fun _ => -(1 + c) := by
    ext a
    fin_cases a <;> simp [twoStage, Matrix.mulVec, dotProduct, Fin.sum_univ_two] <;> ring
  refine ⟨fun a => res_row_sum _ _ z hrow (hdet ▸ mul_ne_zero hu hv) hu a, ?_, ?_⟩
  all_goals
    have nu : Complex.normSq u ≠ 0 := by simpa using hu
    have nv : Complex.normSq v ≠ 0 := by simpa using hv
    have eu : Complex.normSq u = (z.re + (1 + c)) ^ 2 + z.im ^ 2 := by
      simp [u, Complex.normSq_apply]; ring
    have ev : Complex.normSq v = (z.re + (φ + γ + 1 - c)) ^ 2 + z.im ^ 2 := by
      simp [v, Complex.normSq_apply]; ring
  · have e : frob (res (twoStage c φ γ) z)
        = (Complex.normSq u * Complex.normSq v)⁻¹ *
          (((z.re + 1 + γ) ^ 2 + z.im ^ 2) + (φ - c) ^ 2 + (γ - c) ^ 2 + ((z.re + 1 + φ) ^ 2 + z.im ^ 2)) := by
      rw [hres]
      simp only [frob, Fin.sum_univ_two, Matrix.smul_apply, smul_eq_mul, map_mul, map_inv₀, of_apply, cons_val',
        cons_val_zero, cons_val_one, cons_val_fin_one]
      simp only [Complex.normSq_apply (z + 1 + γ), Complex.normSq_apply (z + 1 + φ),
        Complex.normSq_apply ((φ : ℂ) - c), Complex.normSq_apply ((γ : ℂ) - c)]
      simp
      ring
    rw [e]
    field_simp
    rw [eu, ev]
    ring
  · have e : colsq (res (twoStage c φ γ) z)
        = (Complex.normSq u * Complex.normSq v)⁻¹ *
          (((z.re + 1 - c + 2 * γ) ^ 2 + z.im ^ 2) + ((z.re + 1 - c + 2 * φ) ^ 2 + z.im ^ 2)) := by
      rw [hres]
      simp only [colsq, Fin.sum_univ_two, Matrix.smul_apply, smul_eq_mul, ← mul_add, map_mul, map_inv₀, of_apply,
        cons_val', cons_val_zero, cons_val_one, cons_val_fin_one]
      simp only [Complex.normSq_apply (z + 1 + γ + ((γ : ℂ) - c)), Complex.normSq_apply ((φ : ℂ) - c + (z + 1 + φ))]
      simp
      ring_nf
      exact Or.inl trivial
    rw [e]
    field_simp
    rw [ev]
    first
      | exact Or.inl trivial
      | ring

/-- Theorem 2 (iii): two stages, every correlation. -/
theorem critInvSq_twoStage (c ρ : ℝ) (φ γ : ι → ℝ) (hc : 0 ≤ c) (hc1 : c ≤ 1) (hφ : ∀ i, 0 < φ i) (hγ : ∀ i, 0 < γ i)
    (hρ : 0 ≤ 1 + 3 * ρ) (hρ1 : ρ ≤ 1) (m κ : ℝ)
    (hm : m = (∑ i, ((φ i - γ i) / (φ i + γ i + 1 - c)) ^ 2) / Fintype.card ι)
    (hκ : κ = (∑ i, 1 / (φ i + γ i + 1 - c) ^ 2) / Fintype.card ι) :
    critInvSq (fun i => twoStage c (φ i) (γ i)) ρ = ENNReal.ofReal (topEig
      ((1 - ρ) * ((1 + m) / (1 + c) ^ 2 + κ)) ((1 - ρ) * 2 / (1 + c) ^ 2)
      (ρ * (2 * (1 + m) / (1 + c) ^ 2)) (ρ * 4 / (1 + c) ^ 2)) := by
  have h1ρ : 0 ≤ 1 - ρ := by linarith
  have hS : (0 : ℝ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos
  set h : ℂ → ℝ := fun z => (Complex.normSq (z + ((1 + c : ℝ) : ℂ)))⁻¹ with hh
  set k : ι → ℂ → ℝ := fun i z => (Complex.normSq (z + ((φ i + γ i + 1 - c : ℝ) : ℂ)))⁻¹ with hk
  set K : ℂ → ℝ := fun z => (∑ i, k i z) / Fintype.card ι with hK
  set Mm : ℂ → ℝ := fun z => (∑ i, (φ i - γ i) ^ 2 * k i z) / Fintype.card ι with hMm
  have h0 : ∀ z, 0 ≤ h z := fun z => inv_nonneg.2 (Complex.normSq_nonneg _)
  have k0 : ∀ i z, 0 ≤ k i z := fun i z => inv_nonneg.2 (Complex.normSq_nonneg _)
  have K0 : ∀ z, 0 ≤ K z := fun z => div_nonneg (Finset.sum_nonneg fun i _ => k0 i z) hS.le
  have M0 : ∀ z, 0 ≤ Mm z := fun z =>
    div_nonneg (Finset.sum_nonneg fun i _ => mul_nonneg (sq_nonneg _) (k0 i z)) hS.le
  have inv_le : ∀ (z : ℂ) (r : ℝ), 0 ≤ z.re → 0 < r →
      (Complex.normSq (z + r))⁻¹ ≤ (Complex.normSq (0 + r))⁻¹ := by
    intro z r hz hr
    rw [zero_add, Complex.normSq_ofReal, ← sq]
    exact inv_anti₀ (by positivity) (sq_le_normSq_add hz hr.le)
  have hle : ∀ z : ℂ, 0 ≤ z.re → h z ≤ h 0 := fun z hz => inv_le z _ hz (by linarith)
  have kle : ∀ z : ℂ, 0 ≤ z.re → ∀ i, k i z ≤ k i 0 := fun z hz i =>
    inv_le z _ hz (by linarith [hφ i, hγ i])
  have Kle : ∀ z : ℂ, 0 ≤ z.re → K z ≤ K 0 := fun z hz =>
    div_le_div_of_nonneg_right (Finset.sum_le_sum fun i _ => kle z hz i) hS.le
  have Mle : ∀ z : ℂ, 0 ≤ z.re → Mm z ≤ Mm 0 := fun z hz =>
    div_le_div_of_nonneg_right (Finset.sum_le_sum fun i _ =>
      mul_le_mul_of_nonneg_left (kle z hz i) (sq_nonneg _)) hS.le
  -- the reduced matrix
  set a : ℂ → ℝ := fun z => (1 - ρ) * (K z + h z * (1 + Mm z)) with ha
  set b : ℂ → ℝ := fun z => ρ * 2 * h z with hb
  set e : ℂ → ℝ := fun z => (1 - ρ) * (2 * (h z * (1 + Mm z))) with he
  set d : ℂ → ℝ := fun z => ρ * 4 * h z with hd
  have red : ∀ z : ℂ, 0 ≤ z.re → spectralRadius ℂ (transfer (fun i => twoStage c (φ i) (γ i)) ρ z)
      = spectralRadius ℂ (mat2 (a z) (b z) (e z) (d z)) := by
    intro z hz
    have data := fun i => twoStage_data c (φ i) (γ i) hc hc1 (hφ i) (hγ i) z hz
    rw [spectralRadius_transfer _ ρ z _ fun i => (data i).1]
    have eh : Complex.normSq (z + ((1 + c : ℝ) : ℂ))⁻¹ = h z := by rw [map_inv₀]
    have eg : (∑ i, frob (res (twoStage c (φ i) (γ i)) z)) / (Fintype.card ι : ℝ) = K z + h z * (1 + Mm z) := by
      have : ∀ i, frob (res (twoStage c (φ i) (γ i)) z) = k i z + h z * (1 + (φ i - γ i) ^ 2 * k i z) :=
        fun i => (data i).2.1
      simp only [this, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
        nsmul_eq_mul, mul_one, hK, hMm]
      field_simp
    have ew : (∑ i, colsq (res (twoStage c (φ i) (γ i)) z)) / (Fintype.card ι : ℝ)
        = 2 * (h z * (1 + Mm z)) := by
      have : ∀ i, colsq (res (twoStage c (φ i) (γ i)) z) = 2 * (h z * (1 + (φ i - γ i) ^ 2 * k i z)) :=
        fun i => (data i).2.2
      simp only [this, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
        nsmul_eq_mul, mul_one, hMm]
      field_simp
    rw [eg, ew, eh]
    simp only [Fintype.card_fin, ha, hb, he, hd]
    norm_num
  -- the matrix with nonnegative entries having the same eigenvalues
  set A : ℂ → ℝ := fun z => h z * ((1 + 3 * ρ) + (1 - ρ) * Mm z) with hAd
  set E : ℂ → ℝ := fun z => (1 - ρ) * K z with hEd
  set P : ℂ → ℝ := fun z => (1 - ρ) ^ 2 * (h z * K z * (1 + Mm z)) with hPd
  have A0 : ∀ z, 0 ≤ A z := fun z =>
    mul_nonneg (h0 z) (add_nonneg hρ (mul_nonneg h1ρ (M0 z)))
  have E0 : ∀ z, 0 ≤ E z := fun z => mul_nonneg h1ρ (K0 z)
  have P0 : ∀ z, 0 ≤ P z := fun z => mul_nonneg (sq_nonneg _)
    (mul_nonneg (mul_nonneg (h0 z) (K0 z)) (by linarith [M0 z]))
  have htr : ∀ z, a z + d z = A z + E z := fun z => by simp only [ha, hd, hAd, hEd]; ring
  have hdi : ∀ z, (a z - d z) ^ 2 + 4 * b z * e z = (A z - E z) ^ 2 + 4 * P z * 1 := fun z => by
    simp only [ha, hb, he, hd, hAd, hEd, hPd]; ring
  have htop : ∀ z, topEig (a z) (b z) (e z) (d z) = topEig (A z) (P z) 1 (E z) := fun z => by
    unfold topEig; rw [htr, hdi]
  have rad : ∀ z : ℂ, 0 ≤ z.re → spectralRadius ℂ (transfer (fun i => twoStage c (φ i) (γ i)) ρ z)
      = ENNReal.ofReal (topEig (A z) (P z) 1 (E z)) := by
    intro z hz
    rw [red z hz, ← htop z]
    refine spectralRadius_mat2 _ _ _ _ (htr z ▸ add_nonneg (A0 z) (E0 z)) ?_
    rw [hdi z]
    exact add_nonneg (sq_nonneg _) (by linarith [P0 z])
  have max0 : critInvSq (fun i => twoStage c (φ i) (γ i)) ρ = ENNReal.ofReal (topEig (A 0) (P 0) 1 (E 0)) := by
    refine le_antisymm (iSup_le fun ⟨z, hz⟩ => ?_) ?_
    · rw [rad z hz]
      refine ENNReal.ofReal_le_ofReal (topEig_mono (A0 z) (by linarith [P0 z]) ?_ ?_ ?_)
      · exact mul_le_mul (hle z hz) (add_le_add le_rfl (mul_le_mul_of_nonneg_left (Mle z hz) h1ρ))
          (add_nonneg hρ (mul_nonneg h1ρ (M0 z))) (h0 0)
      · exact mul_le_mul_of_nonneg_left (Kle z hz) h1ρ
      · rw [mul_one, mul_one]
        refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
        exact mul_le_mul (mul_le_mul (hle z hz) (Kle z hz) (K0 z) (h0 0))
          (add_le_add le_rfl (Mle z hz)) (by linarith [M0 z]) (mul_nonneg (h0 0) (K0 0))
    · rw [← rad 0 (by simp)]
      exact le_iSup (fun z : {z : ℂ // 0 ≤ z.re} =>
        spectralRadius ℂ (transfer (fun i => twoStage c (φ i) (γ i)) ρ z)) ⟨0, by simp⟩
  have eh : h 0 = ((1 + c) ^ 2)⁻¹ := by
    simp only [hh, zero_add, Complex.normSq_ofReal, sq]
  have ek : ∀ i, k i 0 = ((φ i + γ i + 1 - c) ^ 2)⁻¹ := fun i => by
    simp only [hk, zero_add, Complex.normSq_ofReal, sq]
  have eK : K 0 = κ := by simp only [hK, ek, hκ, one_div]
  have eM : Mm 0 = m := by simp only [hMm, ek, hm, div_pow, div_eq_mul_inv (_ ^ 2)]
  rw [max0, ← htop 0]
  congr 1
  simp only [ha, hb, he, hd, eh, eK, eM]
  unfold topEig
  congr 4 <;> ring

/-- Theorem 2 (iv): two stages with full competition, no correlation, equal rates `Δ`. -/
theorem critInvSq_equal (Δ : ℝ) (hΔ : 0 < Δ) :
    critInvSq (fun _ : Unit => twoStage 1 Δ Δ) 0 = ENNReal.ofReal (1 / 4 + 1 / (4 * Δ ^ 2)) := by
  rw [critInvSq_twoStage (ι := Unit) 1 0 (fun _ => Δ) (fun _ => Δ) zero_le_one le_rfl (fun _ => hΔ) (fun _ => hΔ)
    (by norm_num) zero_le_one 0 (1 / (2 * Δ) ^ 2) (by simp) (by simp; ring)]
  congr 1
  have h1 : (1 - 0) * ((1 + 0) / (1 + 1) ^ 2 + 1 / (2 * Δ) ^ 2) = 1 / 4 + 1 / (4 * Δ ^ 2) := by ring
  have h2 : (0 : ℝ) * 4 / (1 + 1) ^ 2 = 0 := by ring
  have h3 : (0 : ℝ) * (2 * (1 + 0) / (1 + 1) ^ 2) = 0 := by ring
  rw [h1, h2, h3]
  unfold topEig
  have hx : 0 ≤ 1 / 4 + 1 / (4 * Δ ^ 2) := by positivity
  rw [mul_zero, add_zero, sub_zero, add_zero, Real.sqrt_sq hx]
  ring

/-- Theorem 2 (iv): the critical complexity is below the one-stage value 1 exactly for `Δ < 1/√3`. -/
theorem slow_cycles_destabilize (Δ : ℝ) (hΔ : 0 < Δ) :
    1 < critInvSq (fun _ : Unit => twoStage 1 Δ Δ) 0 ↔ Δ < 1 / √3 := by
  rw [critInvSq_equal Δ hΔ, ENNReal.one_lt_ofReal]
  have h3 : (0 : ℝ) < √3 := by positivity
  have hs : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have e1 : (1 < 1 / 4 + 1 / (4 * Δ ^ 2)) ↔ 3 * Δ ^ 2 < 1 := by
    have : 1 / 4 + 1 / (4 * Δ ^ 2) = (Δ ^ 2 + 1) / (4 * Δ ^ 2) := by field_simp
    rw [this, one_lt_div (by positivity)]
    constructor <;> intro h <;> linarith
  have e2 : Δ < 1 / √3 ↔ (Δ * √3) ^ 2 < 1 := by
    rw [lt_div_iff₀ h3, sq_lt_one_iff₀ (by positivity)]
  rw [e1, e2, mul_pow, hs, mul_comm]

/-! ## Cycles at large equal rates -/

/-- Poincaré inequality on the cycle. -/
lemma cycle_poincare (L : ℕ) [NeZero L] (x : Fin L → ℂ) (hx : ∑ a, x a = 0) :
    ∑ a, Complex.normSq (x a) ≤ (L : ℝ) ^ 2 * ∑ a, Complex.normSq (x (a + 1) - x a) := by
  have h1 : ∑ a, Complex.normSq (x a) ≤ ∑ a, Complex.normSq (x a - x 0) := by
    have e : ∑ a, Complex.normSq (x a - x 0)
        = ∑ a, Complex.normSq (x a) + L * Complex.normSq (x 0) := by
      simp only [Complex.normSq_sub, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      rw [← Finset.mul_sum, ← Complex.re_sum, ← Finset.sum_mul, hx]
      simp
    rw [e]
    have := mul_nonneg (Nat.cast_nonneg (α := ℝ) L) (Complex.normSq_nonneg (x 0))
    linarith
  set S := ∑ a, ‖x (a + 1) - x a‖ with hS
  have h2 : ∀ a : Fin L, ‖x a - x 0‖ ≤ S := by
    intro a
    let y : ℕ → ℂ := fun j => x (Fin.ofNat L j)
    have ha : y a.val = x a := by
      simp only [y]; congr 1; ext; simp [Nat.mod_eq_of_lt a.isLt]
    have h0 : y 0 = x 0 := by
      simp only [y]; congr 1
    have hstep : ∀ j, y (j + 1) = x (Fin.ofNat L j + 1) := fun j => by
      simp only [y]; congr 1; ext; simp [Fin.val_add, Nat.add_mod]
    rw [← ha, ← h0, ← Finset.sum_range_sub y]
    refine (norm_sum_le _ _).trans ?_
    refine (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono a.isLt.le)
      fun _ _ _ => norm_nonneg _).trans (le_of_eq ?_)
    rw [hS, ← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun j _ => ?_
    have : Fin.ofNat L j.val = j := by ext; simp [Nat.mod_eq_of_lt j.isLt]
    rw [hstep, this]
    simp only [y, this]
  have h3 : S ^ 2 ≤ L * ∑ a, ‖x (a + 1) - x a‖ ^ 2 := by
    simpa using sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := fun a : Fin L => ‖x (a + 1) - x a‖)
  refine h1.trans ?_
  simp only [Complex.normSq_eq_norm_sq]
  calc ∑ a, ‖x a - x 0‖ ^ 2 ≤ ∑ _a : Fin L, S ^ 2 :=
        Finset.sum_le_sum fun a _ => pow_le_pow_left₀ (norm_nonneg _) (h2 a) 2
    _ = L * S ^ 2 := by simp
    _ ≤ L * (L * ∑ a, ‖x (a + 1) - x a‖ ^ 2) := mul_le_mul_of_nonneg_left h3 (by positivity)
    _ = _ := by ring

lemma cycle_row (L : ℕ) [NeZero L] (c k : ℝ) :
    (cycle L c k).mulVec 1 = fun _ => -(1 + ((L : ℝ) - 1) * c) := by
  ext a
  simp [cycle, Matrix.mulVec, dotProduct, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
  ring

lemma cycle_col (L : ℕ) [NeZero L] (c k : ℝ) (b : Fin L) :
    ∑ a, cycle L c k a b = -(1 + ((L : ℝ) - 1) * c) := by
  have h : ∑ a : Fin L, (if b = a + 1 then (1 : ℝ) else 0) = 1 := by
    simp [← sub_eq_iff_eq_add]
  simp [cycle, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, h]
  ring

/-- The energy estimate on vectors with vanishing sum. -/
lemma cycle_energy (L : ℕ) [NeZero L] (c k : ℝ) (hk : 0 ≤ k) (z : ℂ) (hz : 0 ≤ z.re)
    (x v : Fin L → ℂ) (hx : ∑ a, x a = 0)
    (heq : (z • (1 : Matrix (Fin L) (Fin L) ℂ) - (cycle L c k).map Complex.ofReal).mulVec x = v) :
    (k / (2 * (L : ℝ) ^ 2) - c) ^ 2 * ∑ a, Complex.normSq (x a) ≤ ∑ a, Complex.normSq (v a) ∨
      k / (2 * (L : ℝ) ^ 2) - c ≤ 0 := by
  rcases le_or_gt (k / (2 * (L : ℝ) ^ 2) - c) 0 with h | hpos
  · exact Or.inr h
  left
  have hrow : ∀ a, v a = (z + 1 - c) * x a - k * (x (a + 1) - x a) := by
    intro a
    have e : ∀ b, (z • (1 : Matrix (Fin L) (Fin L) ℂ) - (cycle L c k).map Complex.ofReal) a b * x b
        = (if a = b then (z + 1 - c + k) * x b else 0) + (c : ℂ) * x b
          - (if b = a + 1 then (k : ℂ) * x b else 0) := by
      intro b
      simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, map_apply, cycle, of_apply]
      split_ifs <;> push_cast <;> ring
    rw [← heq]
    simp only [Matrix.mulVec, dotProduct, e, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, hx,
      Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, if_true]
    ring
  set X := ∑ a, Complex.normSq (x a) with hX
  set V := ∑ a, Complex.normSq (v a) with hV
  set Dx := ∑ a, Complex.normSq (x (a + 1) - x a) with hDx
  have hshift : ∑ a, Complex.normSq (x (a + 1)) = X :=
    Equiv.sum_comp (Equiv.addRight (1 : Fin L)) (fun a => Complex.normSq (x a))
  have pt : ∀ a, (v a * (starRingEnd ℂ) (x a)).re = (z.re + 1 - c) * Complex.normSq (x a)
      + k / 2 * (Complex.normSq (x (a + 1) - x a) + Complex.normSq (x a) - Complex.normSq (x (a + 1))) := by
    intro a
    rw [hrow a]
    simp [Complex.normSq_apply, Complex.mul_re, Complex.mul_im]
    ring
  have energy : ∑ a, (v a * (starRingEnd ℂ) (x a)).re = (z.re + 1 - c) * X + k / 2 * Dx := by
    simp only [pt, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib, hshift, ← hX, ← hDx]
    ring
  have hP := cycle_poincare L x hx
  have hL : (0 : ℝ) < (L : ℝ) ^ 2 := by
    have : (L : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne L)
    positivity
  have X0 : 0 ≤ X := Finset.sum_nonneg fun _ _ => Complex.normSq_nonneg _
  set t := k / (2 * (L : ℝ) ^ 2) - c with ht
  have low : t * X ≤ ∑ a, (v a * (starRingEnd ℂ) (x a)).re := by
    rw [energy]
    have h1 : k / (2 * (L : ℝ) ^ 2) * X ≤ k / 2 * Dx := by
      have := mul_le_mul_of_nonneg_left hP (show 0 ≤ k / (2 * (L : ℝ) ^ 2) by positivity)
      rw [← hX, ← hDx] at this
      refine this.trans (le_of_eq ?_)
      have : (L : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne L)
      field_simp
    have h2 : 0 ≤ (z.re + 1) * X := mul_nonneg (by linarith) X0
    rw [ht]
    nlinarith
  -- Cauchy-Schwarz through a square
  have sq : 0 ≤ ∑ a, Complex.normSq (v a - (t : ℂ) * x a) := Finset.sum_nonneg fun _ _ => Complex.normSq_nonneg _
  have ex : ∑ a, Complex.normSq (v a - (t : ℂ) * x a)
      = V + t ^ 2 * X - 2 * t * ∑ a, (v a * (starRingEnd ℂ) (x a)).re := by
    have : ∀ a, Complex.normSq (v a - (t : ℂ) * x a) = Complex.normSq (v a) + t ^ 2 * Complex.normSq (x a)
        - 2 * t * (v a * (starRingEnd ℂ) (x a)).re := by
      intro a
      simp [Complex.normSq_apply, Complex.mul_re, Complex.mul_im]
      ring
    simp only [this, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← hX, ← hV]
  have := mul_le_mul_of_nonneg_left low (show 0 ≤ 2 * t by linarith)
  nlinarith

/-- For fast cycles the resolvent exists on the closed right half-plane. -/
lemma cycle_det (L : ℕ) [NeZero L] (c k : ℝ) (hc : 0 ≤ c) (hk : 0 ≤ k) (ht : 0 < k / (2 * (L : ℝ) ^ 2) - c)
    (z : ℂ) (hz : 0 ≤ z.re) :
    (z • (1 : Matrix (Fin L) (Fin L) ℂ) - (cycle L c k).map Complex.ofReal).det ≠ 0 := by
  intro h
  obtain ⟨x, hx0, hx⟩ := Matrix.exists_mulVec_eq_zero_iff.2 h
  apply hx0
  have hq : 0 < 1 + ((L : ℝ) - 1) * c := by
    have : (1 : ℝ) ≤ L := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne L)
    nlinarith
  have hsum : ∑ a, x a = 0 := by
    have hcol : ∀ b, ∑ a, (z • (1 : Matrix (Fin L) (Fin L) ℂ) - (cycle L c k).map Complex.ofReal) a b
        = z + ((1 + ((L : ℝ) - 1) * c : ℝ) : ℂ) := by
      intro b
      simp only [Matrix.sub_apply, Matrix.smul_apply, map_apply, Finset.sum_sub_distrib, ← Finset.smul_sum,
        ← Complex.ofReal_sum, cycle_col]
      simp [Matrix.one_apply]
      ring
    have : ∑ a, (z • (1 : Matrix (Fin L) (Fin L) ℂ) - (cycle L c k).map Complex.ofReal).mulVec x a
        = (z + ((1 + ((L : ℝ) - 1) * c : ℝ) : ℂ)) * ∑ a, x a := by
      simp only [Matrix.mulVec, dotProduct]
      rw [Finset.sum_comm, Finset.mul_sum]
      exact Finset.sum_congr rfl fun b _ => by rw [← Finset.sum_mul, hcol]
    rw [hx] at this
    simp only [Pi.zero_apply, Finset.sum_const_zero] at this
    exact (mul_eq_zero.1 this.symm).resolve_left (ne_add_of_re hz hq)
  rcases cycle_energy L c k hk z hz x 0 hsum hx with h1 | h1
  · simp only [Pi.zero_apply, map_zero, Finset.sum_const_zero] at h1
    have X0 : 0 ≤ ∑ a, Complex.normSq (x a) := Finset.sum_nonneg fun _ _ => Complex.normSq_nonneg _
    have hX : ∑ a, Complex.normSq (x a) = 0 :=
      le_antisymm (nonpos_of_mul_nonpos_right h1 (pow_pos ht 2)) X0
    funext a
    exact Complex.normSq_eq_zero.1
      ((Finset.sum_eq_zero_iff_of_nonneg fun _ _ => Complex.normSq_nonneg _).1 hX a (Finset.mem_univ a))
  · exact absurd h1 (not_le.2 ht)

/-- Resolvent data of a fast cycle: row sums, column sums and the Frobenius norm. -/
lemma cycle_data (L : ℕ) [NeZero L] (c k : ℝ) (hc : 0 ≤ c) (hk : 0 ≤ k) (ht : 0 < k / (2 * (L : ℝ) ^ 2) - c)
    (z : ℂ) (hz : 0 ≤ z.re) :
    let h := Complex.normSq (z + ((1 + ((L : ℝ) - 1) * c : ℝ) : ℂ))⁻¹
    (∀ a, ∑ b, res (cycle L c k) z a b = (z + ((1 + ((L : ℝ) - 1) * c : ℝ) : ℂ))⁻¹) ∧
    colsq (res (cycle L c k) z) = L * h ∧
    h ≤ frob (res (cycle L c k) z) ∧
    frob (res (cycle L c k) z) ≤ h + L / (k / (2 * (L : ℝ) ^ 2) - c) ^ 2 := by
  intro h
  set q : ℝ := 1 + ((L : ℝ) - 1) * c with hqd
  have hL1 : (1 : ℝ) ≤ L := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne L)
  have hL : (L : ℝ) ≠ 0 := by linarith
  have hLC : (L : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne L)
  have hq : 0 < q := by rw [hqd]; nlinarith
  have hu : z + (q : ℂ) ≠ 0 := ne_add_of_re hz hq
  set M := z • (1 : Matrix (Fin L) (Fin L) ℂ) - (cycle L c k).map Complex.ofReal with hM
  have hdet : M.det ≠ 0 := cycle_det L c k hc hk ht z hz
  set G := res (cycle L c k) z with hG
  have hMG : M * G = 1 := Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.2 hdet)
  have hrs : ∀ a, ∑ b, G a b = (z + q)⁻¹ := fun a => res_row_sum _ q z (cycle_row L c k) hdet hu a
  have hcs : ∀ b, ∑ a, G a b = (z + q)⁻¹ := by
    intro b
    have hT : Gᵀ = (Mᵀ)⁻¹ := by
      rw [← Matrix.transpose_nonsing_inv]; rfl
    have := inv_row_sum Mᵀ (z + q) (by rwa [det_transpose]) hu (fun i => ?_) b
    · rw [← hT] at this; simpa using this
    simp only [hM, Matrix.transpose_apply, Matrix.sub_apply, Matrix.smul_apply, map_apply,
      Finset.sum_sub_distrib, ← Finset.smul_sum, ← Complex.ofReal_sum, cycle_col]
    simp [Matrix.one_apply, hqd]
    ring
  set s : ℂ := (z + q)⁻¹ with hs
  have hh : h = Complex.normSq s := rfl
  have hcol : colsq G = L * h := by
    simp only [colsq, hcs, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hh]
  set H : Fin L → Fin L → ℂ := fun a b => G a b - s / L with hH
  have Hsum : ∀ b, ∑ a, H a b = 0 := by
    intro b
    simp only [hH, Finset.sum_sub_distrib, hcs, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp
    ring
  have Hcol : ∀ b, M.mulVec (fun a => H a b) = fun a => (1 : Matrix (Fin L) (Fin L) ℂ) a b - 1 / L := by
    intro b
    funext a
    have h1 : ∑ d, M a d * G d b = (1 : Matrix (Fin L) (Fin L) ℂ) a b := by
      rw [← hMG]; simp [Matrix.mul_apply]
    have h2 : ∑ d, M a d = z + q := by
      have hr : ∑ d, cycle L c k a d = -q := by
        have := congrFun (cycle_row L c k) a
        simp only [Matrix.mulVec, dotProduct, Pi.one_apply, mul_one] at this
        exact this
      simp only [hM, Matrix.sub_apply, Matrix.smul_apply, map_apply, Finset.sum_sub_distrib, ← Finset.smul_sum,
        ← Complex.ofReal_sum, hr]
      simp [Matrix.one_apply]
    simp only [Matrix.mulVec, dotProduct, hH, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, h1, h2]
    rw [hs]; field_simp
  have vnorm : ∀ b : Fin L,
      ∑ a, Complex.normSq ((1 : Matrix (Fin L) (Fin L) ℂ) a b - 1 / L) ≤ 1 := by
    intro b
    have e : ∀ a, Complex.normSq ((1 : Matrix (Fin L) (Fin L) ℂ) a b - 1 / L)
        = (if a = b then 1 - 2 / (L : ℝ) else 0) + 1 / (L : ℝ) ^ 2 := by
      intro a
      have : (1 : ℂ) / L = ((1 / L : ℝ) : ℂ) := by push_cast; rfl
      rw [this, Matrix.one_apply]
      split_ifs
      · rw [← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.normSq_ofReal]; ring
      · rw [zero_sub, Complex.normSq_neg, Complex.normSq_ofReal]; ring
    simp only [e, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have : (L : ℝ) * (1 / (L : ℝ) ^ 2) = 1 / L := by field_simp
    rw [this]
    have h1 : 0 ≤ 1 / (L : ℝ) := by positivity
    have h2 : 2 / (L : ℝ) = 2 * (1 / L) := by ring
    linarith
  have Hb : ∀ b, ∑ a, Complex.normSq (H a b) ≤ 1 / (k / (2 * (L : ℝ) ^ 2) - c) ^ 2 := by
    intro b
    rcases cycle_energy L c k hk z hz _ _ (Hsum b) (Hcol b) with h1 | h1
    · rw [le_div_iff₀ (pow_pos ht 2), mul_comm]
      exact h1.trans (vnorm b)
    · exact absurd h1 (not_le.2 ht)
  have split : frob G = h + ∑ b, ∑ a, Complex.normSq (H a b) := by
    have e : ∀ b, ∑ a, Complex.normSq (G a b) = ∑ a, Complex.normSq (H a b) + Complex.normSq s / L := by
      intro b
      have e1 : ∀ a, G a b = H a b + s / L := fun a => by simp [hH]
      simp only [e1, Complex.normSq_add, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul]
      rw [← Finset.mul_sum, ← Complex.re_sum, ← Finset.sum_mul, Hsum]
      simp [Complex.normSq_natCast]
      field_simp
    unfold frob
    rw [Finset.sum_comm]
    simp only [e, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hh]
    field_simp
    ring
  refine ⟨hrs, hcol, ?_, ?_⟩
  · rw [split]
    have : 0 ≤ ∑ b, ∑ a, Complex.normSq (H a b) :=
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => Complex.normSq_nonneg _
    linarith
  · rw [split]
    have := Finset.sum_le_sum (s := Finset.univ) fun b _ => Hb b
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one_div] at this
    linarith

/-- Theorem 2 (i): the bound is approached by cycles at equal rates tending to infinity. -/
theorem critInvSq_cycle_tendsto (L : ℕ) [NeZero L] (hL : 2 ≤ L) (c ρ : ℝ) (hc : 0 ≤ c)
    (hρ : 0 ≤ 1 + ((L : ℝ) ^ 2 - 1) * ρ) (hρ1 : ρ ≤ 1) :
    Tendsto (fun k : ℝ => critInvSq (fun _ : Unit => cycle L c k) ρ) atTop
      (𝓝 (ENNReal.ofReal ((1 + ((L : ℝ) ^ 2 - 1) * ρ) / (1 + (L - 1) * c) ^ 2))) := by
  set q : ℝ := 1 + ((L : ℝ) - 1) * c with hqd
  set lam : ℝ := (1 + ((L : ℝ) ^ 2 - 1) * ρ) / q ^ 2 with hlam
  have hL1 : (1 : ℝ) ≤ L := by exact_mod_cast (by omega : 1 ≤ L)
  have hLpos : (0 : ℝ) < L := by linarith
  have hq : 0 < q := by rw [hqd]; nlinarith
  have h1ρ : 0 ≤ 1 - ρ := by linarith
  set ε : ℝ → ℝ := fun k => (1 - ρ) * (L / (k / (2 * (L : ℝ) ^ 2) - c) ^ 2) with hε
  set up : ℝ → ℝ := fun k => lam + ε k + √(ε k * (|ρ| * (L : ℝ) ^ 2 / q ^ 2)) with hup
  have htend : Tendsto (fun k : ℝ => k / (2 * (L : ℝ) ^ 2) - c) atTop atTop :=
    tendsto_atTop_add_const_right _ (-c) (tendsto_id.atTop_div_const (by positivity))
  have hε0 : Tendsto ε atTop (𝓝 0) := by
    have h1 : Tendsto (fun k : ℝ => (L : ℝ) / (k / (2 * (L : ℝ) ^ 2) - c) ^ 2) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop ((tendsto_pow_atTop two_ne_zero).comp htend)
    simpa using h1.const_mul (1 - ρ)
  have hupt : Tendsto up atTop (𝓝 lam) := by
    have h1 := (hε0.mul_const (|ρ| * (L : ℝ) ^ 2 / q ^ 2)).sqrt
    rw [zero_mul, Real.sqrt_zero] at h1
    simpa using (hε0.const_add lam).add h1
  have ev : ∀ᶠ k : ℝ in atTop, 0 ≤ k ∧ 0 < k / (2 * (L : ℝ) ^ 2) - c :=
    (eventually_ge_atTop 0).and (htend.eventually_gt_atTop 0)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (ENNReal.tendsto_ofReal hupt) ?_ ?_
  · filter_upwards [ev] with k hk
    have := critInvSq_ge_of_det (fun _ : Unit => cycle L c k) ρ q hq
      (fun _ => cycle_det L c k hc hk.1 hk.2 0 (by simp)) (fun _ => cycle_row L c k)
      (by simpa using hρ) hρ1
    simpa only [Fintype.card_fin] using this
  · filter_upwards [ev] with k hk
    refine iSup_le fun ⟨z, hz⟩ => ?_
    obtain ⟨hrs, hcol, hlo, hhi⟩ := cycle_data L c k hc hk.1 hk.2 z hz
    rw [spectralRadius_transfer (fun _ : Unit => cycle L c k) ρ z _ fun _ => hrs]
    simp only [Finset.univ_unique, Finset.sum_singleton, Fintype.card_unique, Nat.cast_one, div_one,
      Fintype.card_fin, ← hqd] at hcol hlo hhi ⊢
    set h := Complex.normSq (z + (q : ℂ))⁻¹ with hh
    set g := frob (res (cycle L c k) z) with hg
    rw [hcol]
    have h0 : 0 ≤ h := Complex.normSq_nonneg _
    have hhq : h ≤ (q ^ 2)⁻¹ := by
      rw [hh, map_inv₀]
      exact inv_anti₀ (by positivity) (sq_le_normSq_add hz hq.le)
    set e := (1 - ρ) * (g - h) with he
    have e0 : 0 ≤ e := mul_nonneg h1ρ (by linarith)
    have eε : e ≤ ε k := mul_le_mul_of_nonneg_left (by linarith) h1ρ
    set l0 := (1 + ((L : ℝ) ^ 2 - 1) * ρ) * h with hl0
    have l00 : 0 ≤ l0 := mul_nonneg hρ h0
    have l0le : l0 ≤ lam := by
      rw [hlam, div_eq_mul_inv]
      exact mul_le_mul_of_nonneg_left hhq hρ
    set d := ρ * (L : ℝ) ^ 2 * h with hd
    have dle : |d| ≤ |ρ| * (L : ℝ) ^ 2 / q ^ 2 := by
      rw [hd, abs_mul, abs_mul, abs_of_nonneg (sq_nonneg (L : ℝ)), abs_of_nonneg h0, div_eq_mul_inv]
      exact mul_le_mul_of_nonneg_left hhq (by positivity)
    refine spectralRadius_mat2_le _ _ _ _ _ fun μ hμ => ?_
    have hquad : μ ^ 2 = ((l0 + e : ℝ) : ℂ) * μ - ((e * d : ℝ) : ℂ) := by
      rw [hl0, he, hd]
      rw [hd] at hμ
      push_cast at hμ ⊢
      linear_combination hμ
    have hn : ‖μ‖ ^ 2 ≤ (l0 + e) * ‖μ‖ + e * |d| := by
      rw [← norm_pow, hquad]
      refine (norm_sub_le _ _).trans (le_of_eq ?_)
      rw [norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg (add_nonneg l00 e0),
        Real.norm_eq_abs, abs_mul, abs_of_nonneg e0]
    have hr : √(e * |d|) ^ 2 = e * |d| := Real.sq_sqrt (mul_nonneg e0 (abs_nonneg _))
    have hr0 := Real.sqrt_nonneg (e * |d|)
    have hb : ‖μ‖ ≤ l0 + e + √(e * |d|) := by
      by_contra hc'
      push Not at hc'
      have h1 : √(e * |d|) * √(e * |d|) ≤ ‖μ‖ * (‖μ‖ - (l0 + e)) :=
        mul_le_mul (by linarith) (by linarith) hr0 (norm_nonneg _)
      have h2 : ‖μ‖ * (‖μ‖ - (l0 + e)) ≤ e * |d| := by nlinarith
      have h3 : ‖μ‖ = 0 ∨ 0 < ‖μ‖ := (norm_nonneg μ).eq_or_lt.imp Eq.symm id
      rcases h3 with h3 | h3
      · rw [h3] at hc'; linarith
      · have h4 : √(e * |d|) * √(e * |d|) < ‖μ‖ * (‖μ‖ - (l0 + e)) := by
          rcases hr0.eq_or_lt with h5 | h5
          · rw [← h5, zero_mul]; exact mul_pos h3 (by linarith)
          · exact mul_lt_mul (by linarith) (by linarith) h5 (norm_nonneg _)
        nlinarith
    refine hb.trans ?_
    have hs : √(e * |d|) ≤ √(ε k * (|ρ| * (L : ℝ) ^ 2 / q ^ 2)) :=
      Real.sqrt_le_sqrt (mul_le_mul eε dle (abs_nonneg _) (e0.trans eε))
    simp only [hup]
    linarith

/-! ## Non-vacuity -/

/-- An explicit two-stage community with unequal rates satisfying the hypotheses of the bound, of the two-stage
formula and of the formula for nonnegative off-diagonal entries; its value of `critInvSq` is nonzero. -/
theorem twoStage_nonvacuous :
    let φ : Fin 2 → ℝ := ![2, 3]
    let γ : Fin 2 → ℝ := ![1, 5]
    let D : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ := fun i => twoStage (1 / 2) (φ i) (γ i)
    (∀ i, φ i ≠ γ i) ∧ (∀ i, 0 < φ i) ∧ (∀ i, 0 < γ i) ∧ (∀ i, IsStable (D i)) ∧
    (∀ i, (D i).mulVec 1 = fun _ => -(3 / 2)) ∧ (∀ i a b, a ≠ b → 0 ≤ D i a b) ∧
    critInvSq D 0 ≠ 0 := by
  intro φ γ D
  have hφ : ∀ i, 0 < φ i := fun i => by fin_cases i <;> norm_num [φ]
  have hγ : ∀ i, 0 < γ i := fun i => by fin_cases i <;> norm_num [γ]
  have hrow : ∀ i, (D i).mulVec 1 = fun _ => -(3 / 2) := by
    intro i
    ext a
    fin_cases a <;> simp [D, twoStage, Matrix.mulVec, dotProduct, Fin.sum_univ_two] <;> ring
  have hoff : ∀ i a b, a ≠ b → 0 ≤ D i a b := by
    intro i a b hab
    fin_cases i <;> fin_cases a <;> fin_cases b <;> first
      | exact absurd rfl hab
      | norm_num [D, φ, γ, twoStage]
  have hstab : ∀ i, IsStable (D i) := by
    intro i z hz
    by_contra h
    push Not at h
    rw [spectrum.mem_iff, Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, not_not,
      Algebra.algebraMap_eq_smul_one] at hz
    exact metzler_det (D i) (3 / 2) (by norm_num) (hrow i) (hoff i) z h hz
  refine ⟨fun i => by fin_cases i <;> norm_num [φ, γ], hφ, hγ, hstab, hrow, hoff, ?_⟩
  have h := critInvSq_ge D 0 (3 / 2) (by norm_num) hstab hrow (by norm_num) zero_le_one
  intro h0
  rw [h0, nonpos_iff_eq_zero, ENNReal.ofReal_eq_zero] at h
  norm_num at h

end StageStability
