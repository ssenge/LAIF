import LatentRotation.TwoLatents

/-!
# The contrast of independent mechanism analysis

`c(U) = E[1/2 Σ_i log (U'MU)_ii - 1/2 log det M]` with `M = D'D`. By Hadamard's inequality the integrand is nonnegative
(`contrastAt_nonneg`), so the mean is defined as a Lebesgue integral with values in `[0, ∞]`. A bad `U` whose integrand is
not integrable therefore has the value `∞`, and not 0 as for the Bochner integral.
-/

open MeasureTheory ProbabilityTheory Matrix Finset

namespace LatentRotation

/-! ## The equality case of Jensen's inequality for the logarithm -/

section Jensen

variable {K : Type*} [Fintype K]

theorem log_jens (u m : K → ℝ) (hm : ∀ k, 0 < m k) (hu : ∑ k, u k ^ 2 = 1) :
    ∑ k, u k ^ 2 * Real.log (m k) ≤ Real.log (∑ k, u k ^ 2 * m k) ∧
      (Real.log (∑ k, u k ^ 2 * m k) = ∑ k, u k ^ 2 * Real.log (m k) ↔ ∀ k l, u k ≠ 0 → u l ≠ 0 → m k = m l) := by
  obtain ⟨S, hS⟩ : ∃ S, S = ∑ k, u k ^ 2 * m k := ⟨_, rfl⟩
  rw [← hS]
  have hSpos : 0 < S := by
    obtain ⟨k, hk⟩ : ∃ k, u k ≠ 0 := by
      by_contra h
      push Not at h
      simp [h] at hu
    have h0 : 0 < u k ^ 2 * m k := mul_pos (by positivity) (hm k)
    rw [hS]
    exact h0.trans_le (single_le_sum (f := fun k => u k ^ 2 * m k)
      (fun j _ => mul_nonneg (sq_nonneg _) (hm j).le) (mem_univ k))
  have key : Real.log S - ∑ k, u k ^ 2 * Real.log (m k) = ∑ k, u k ^ 2 * (m k / S - 1 - Real.log (m k / S)) := by
    have e : ∀ k, u k ^ 2 * (m k / S - 1 - Real.log (m k / S))
        = u k ^ 2 * m k * S⁻¹ - u k ^ 2 - u k ^ 2 * Real.log (m k) + u k ^ 2 * Real.log S := fun k => by
      rw [Real.log_div (hm k).ne' hSpos.ne', div_eq_mul_inv]; ring
    have e2 : ∑ k, u k ^ 2 * (m k / S - 1 - Real.log (m k / S)) = (∑ k, u k ^ 2 * m k) * S⁻¹ - ∑ k, u k ^ 2
        - ∑ k, u k ^ 2 * Real.log (m k) + (∑ k, u k ^ 2) * Real.log S := by
      rw [sum_mul, sum_mul, ← sum_sub_distrib, ← sum_sub_distrib, ← sum_add_distrib]
      exact sum_congr rfl fun k _ => e k
    rw [e2, hu, ← hS, mul_inv_cancel₀ hSpos.ne']; ring
  have hn : ∀ k, 0 ≤ u k ^ 2 * (m k / S - 1 - Real.log (m k / S)) := fun k =>
    mul_nonneg (sq_nonneg _) (sub_nonneg.2 (Real.log_le_sub_one_of_pos (div_pos (hm k) hSpos)))
  have h0 : 0 ≤ Real.log S - ∑ k, u k ^ 2 * Real.log (m k) := by
    rw [key]; exact sum_nonneg fun k _ => hn k
  refine ⟨by linarith, ?_⟩
  rw [← sub_eq_zero, key, sum_eq_zero_iff_of_nonneg fun k _ => hn k]
  constructor
  · intro h k l hk hl
    have e : ∀ j, u j ≠ 0 → m j = S := fun j hj => by
      by_contra hne
      have h1 := Real.log_lt_sub_one_of_pos (div_pos (hm j) hSpos) fun h => hne ((div_eq_one_iff_eq hSpos.ne').1 h)
      have h2 := (mul_eq_zero.1 (h j (mem_univ j))).resolve_left (pow_ne_zero 2 hj)
      linarith
    rw [e k hk, e l hl]
  · intro h k _
    by_cases hk : u k = 0
    · simp [hk]
    · have h1 : S = m k := by
        have h2 : S = ∑ j, u j ^ 2 * m k := by
          rw [hS]
          refine sum_congr rfl fun j _ => ?_
          by_cases hj : u j = 0
          · simp [hj]
          · rw [h j k hj hk]
        rw [h2, ← sum_mul, hu, one_mul]
      rw [h1, div_self (hm k).ne', Real.log_one]; ring

variable [DecidableEq K] {U : Matrix K K ℝ}

theorem log_gap (hU : U ∈ orthogonalGroup K ℝ) (m : K → ℝ) (hm : ∀ k, 0 < m k) :
    0 ≤ ∑ i, Real.log (∑ k, U k i ^ 2 * m k) - ∑ k, Real.log (m k) ∧
      (∑ i, Real.log (∑ k, U k i ^ 2 * m k) - ∑ k, Real.log (m k) = 0 ↔
        ∀ i k l, U k i ≠ 0 → U l i ≠ 0 → m k = m l) := by
  have e : ∑ k, Real.log (m k) = ∑ i, ∑ k, U k i ^ 2 * Real.log (m k) := by
    rw [sum_comm]
    refine sum_congr rfl fun k _ => ?_
    rw [← sum_mul, row_sq hU, one_mul]
  have hn := fun i => log_jens (fun k => U k i) m hm (col_sq hU i)
  rw [e, ← sum_sub_distrib]
  refine ⟨sum_nonneg fun i _ => sub_nonneg.2 (hn i).1, ?_⟩
  rw [sum_eq_zero_iff_of_nonneg fun i _ => sub_nonneg.2 (hn i).1]
  constructor
  · intro h i
    exact (hn i).2.1 (sub_eq_zero.1 (h i (mem_univ i)))
  · intro h i _
    exact sub_eq_zero.2 ((hn i).2.2 (h i))

end Jensen

/-! ## Definition, and Hadamard's inequality -/

section Contrast

variable {Ω R K : Type*} [MeasurableSpace Ω] [Fintype R] [Fintype K] [DecidableEq K]

/-- `1/2 Σ_i log (U'MU)_ii - 1/2 log det M` with `M = A'A`. -/
noncomputable def contrastAt (A : Matrix R K ℝ) (U : Matrix K K ℝ) : ℝ :=
  1 / 2 * ∑ i, Real.log ((Uᵀ * (Aᵀ * A) * U) i i) - 1 / 2 * Real.log (Aᵀ * A).det

/-- The contrast `c(U)`, a mean in `[0, ∞]`. Where `det M = 0` the integrand is `∞`, as `- log 0 = ∞`. -/
noncomputable def contrast (μ : Measure Ω) (D : Ω → Matrix R K ℝ) (U : Matrix K K ℝ) : ENNReal :=
  ∫⁻ z, (if ((D z)ᵀ * D z).det = 0 then ⊤ else ENNReal.ofReal (contrastAt (D z) U)) ∂μ

/-- `U` minimizes the contrast over the orthogonal matrices. -/
def IsContrastMin (μ : Measure Ω) (D : Ω → Matrix R K ℝ) (U : Matrix K K ℝ) : Prop :=
  U ∈ orthogonalGroup K ℝ ∧ ∀ V ∈ orthogonalGroup K ℝ, contrast μ D U ≤ contrast μ D V

/-- The squared length of column `k`. -/
def colSq (A : Matrix R K ℝ) (k : K) : ℝ := ∑ r, A r k ^ 2

omit [DecidableEq K] in
theorem conj_diag (M U : Matrix K K ℝ) (i : K) : (Uᵀ * M * U) i i = quad M fun k => U k i := by
  simp only [Matrix.mul_apply, Matrix.transpose_apply, quad, sum_mul]
  rw [sum_comm]
  exact sum_congr rfl fun k _ => sum_congr rfl fun l _ => by ring

theorem det_of_diag {M V : Matrix K K ℝ} (hV : V ∈ orthogonalGroup K ℝ) {d : K → ℝ}
    (h : M = V * diagonal d * Vᵀ) : M.det = ∏ k, d k := by
  have h1 := congrArg Matrix.det ((mem_orthogonalGroup_iff _ _).1 hV)
  rw [det_mul, det_transpose, det_one] at h1
  rw [h, det_mul, det_mul, det_transpose, det_diagonal]
  linear_combination (∏ k, d k) * h1

theorem contrastAt_eq (A : Matrix R K ℝ) (U : Matrix K K ℝ) {V : Matrix K K ℝ} (hV : V ∈ orthogonalGroup K ℝ)
    {d : K → ℝ} (hd : ∀ k, 0 < d k) (h : Aᵀ * A = V * diagonal d * Vᵀ) :
    contrastAt A U = 1 / 2 * (∑ i, Real.log (∑ k, (Vᵀ * U) k i ^ 2 * d k) - ∑ k, Real.log (d k)) := by
  have h1 : ∀ i, (Uᵀ * (Aᵀ * A) * U) i i = ∑ k, (Vᵀ * U) k i ^ 2 * d k := fun i => by
    have e : Uᵀ * (Aᵀ * A) * U = (Vᵀ * U)ᵀ * diagonal d * (Vᵀ * U) := by
      rw [h, transpose_mul, transpose_transpose]
      simp only [Matrix.mul_assoc]
    rw [e, conj_diag, quad_diag fun k l hkl => diagonal_apply_ne _ hkl]
    simp only [diagonal_apply_eq]
  rw [contrastAt, det_of_diag hV h, Real.log_prod fun k _ => (hd k).ne']
  simp_rw [h1]
  ring

theorem exists_diag {M : Matrix K K ℝ} (hM : M.PosSemidef) :
    ∃ V ∈ orthogonalGroup K ℝ, ∃ d : K → ℝ, (∀ k, 0 ≤ d k) ∧ M = V * diagonal d * Vᵀ := by
  have h := hM.1.spectral_theorem
  rw [Unitary.conjStarAlgAut_apply] at h
  refine ⟨_, hM.1.eigenvectorUnitary.2, _, hM.eigenvalues_nonneg, ?_⟩
  rw [← conjTranspose_eq_transpose_of_trivial]
  exact h

/-- **Hadamard's inequality** `det M ≤ Π_i (U'MU)_ii` for `M = A'A`, in logarithms: the integrand is nonnegative. -/
theorem contrastAt_nonneg (A : Matrix R K ℝ) (h : (Aᵀ * A).det ≠ 0) {U : Matrix K K ℝ}
    (hU : U ∈ orthogonalGroup K ℝ) : 0 ≤ contrastAt A U := by
  have hp : (Aᵀ * A).PosSemidef := by
    have := posSemidef_conjTranspose_mul_self A
    rwa [conjTranspose_eq_transpose_of_trivial] at this
  obtain ⟨V, hV, d, hd, hM⟩ := exists_diag hp
  have hpos : ∀ k, 0 < d k := fun k => lt_of_le_of_ne (hd k) fun h0 =>
    h (by rw [det_of_diag hV hM]; exact prod_eq_zero (mem_univ k) h0.symm)
  have hW : Vᵀ * U ∈ orthogonalGroup K ℝ := by
    rw [mem_orthogonalGroup_iff', transpose_mul, transpose_transpose]
    calc Uᵀ * V * (Vᵀ * U) = Uᵀ * (V * Vᵀ) * U := by simp only [Matrix.mul_assoc]
      _ = 1 := by
        rw [(mem_orthogonalGroup_iff _ _).1 hV, Matrix.mul_one, (mem_orthogonalGroup_iff' _ _).1 hU]
  rw [contrastAt_eq A U hV hpos hM]
  exact mul_nonneg (by norm_num) (log_gap hW d hpos).1

variable {μ : Measure Ω} {D : Ω → Matrix R K ℝ} {U : Matrix K K ℝ}

theorem contrast_congr {D' : Ω → Matrix R K ℝ} (hD : ∀ᵐ z ∂μ, D z = D' z) : contrast μ D = contrast μ D' :=
  funext fun _ => lintegral_congr_ae (hD.mono fun z hz => by simp only [hz])

/-- If `det M ≠ 0` almost everywhere, the contrast is the usual mean, whenever it is finite. -/
theorem contrast_toReal (h : ∀ᵐ z ∂μ, ((D z)ᵀ * D z).det ≠ 0) (hU : U ∈ orthogonalGroup K ℝ)
    (hm : AEStronglyMeasurable (fun z => contrastAt (D z) U) μ) :
    (contrast μ D U).toReal = ∫ z, contrastAt (D z) U ∂μ := by
  rw [integral_eq_lintegral_of_nonneg_ae (h.mono fun z hz => contrastAt_nonneg _ hz hU) hm]
  exact congrArg ENNReal.toReal (lintegral_congr_ae (h.mono fun z hz => if_neg hz))

/-! ## Orthogonal columns -/

theorem gram_diag {A : Matrix R K ℝ} (h : ∀ k l, k ≠ l → ∑ r, A r k * A r l = 0) :
    Aᵀ * A = (1 : Matrix K K ℝ) * diagonal (colSq A) * (1 : Matrix K K ℝ)ᵀ := by
  rw [transpose_one, Matrix.one_mul, Matrix.mul_one]
  ext k l
  have e : (Aᵀ * A) k l = ∑ r, A r k * A r l := rfl
  rw [e]
  by_cases hkl : k = l
  · subst hkl
    rw [diagonal_apply_eq]
    exact sum_congr rfl fun r _ => (sq _).symm
  · rw [diagonal_apply_ne _ hkl, h k l hkl]

omit [Fintype K] [DecidableEq K] in
theorem colSq_pos {A : Matrix R K ℝ} {k : K} (h : ∃ r, A r k ≠ 0) : 0 < colSq A k := by
  obtain ⟨r, hr⟩ := h
  exact sum_pos' (fun _ _ => sq_nonneg _) ⟨r, mem_univ r, by positivity⟩

section Orthogonal

variable (hmeas : ∀ r k, AEMeasurable (fun z => D z r k) μ)
  (horth : ∀ᵐ z ∂μ, ∀ k l, k ≠ l → ∑ r, D z r k * D z r l = 0) (hne : ∀ᵐ z ∂μ, ∀ k, ∃ r, D z r k ≠ 0)
include hmeas horth hne

/-- For orthogonal nonzero columns the contrast of `U` is 0 if and only if each column of `U` is supported on latents
whose columns of `D` have the same length almost everywhere. -/
theorem contrast_eq_zero_iff (hU : U ∈ orthogonalGroup K ℝ) : contrast μ D U = 0 ↔
    ∀ i k l, U k i ≠ 0 → U l i ≠ 0 → ∀ᵐ z ∂μ, colSq (D z) k = colSq (D z) l := by
  have hpos : ∀ᵐ z ∂μ, ∀ k, 0 < colSq (D z) k := hne.mono fun z hz k => colSq_pos (hz k)
  have he : contrast μ D U = ∫⁻ z, ENNReal.ofReal
      (1 / 2 * (∑ i, Real.log (∑ k, U k i ^ 2 * colSq (D z) k) - ∑ k, Real.log (colSq (D z) k))) ∂μ := by
    refine lintegral_congr_ae ?_
    filter_upwards [horth, hpos] with z h1 h2
    have hg := gram_diag h1
    have hd : ((D z)ᵀ * D z).det ≠ 0 := by
      rw [det_of_diag one_orth hg]
      exact prod_ne_zero_iff.2 fun k _ => (h2 k).ne'
    rw [if_neg hd, contrastAt_eq (D z) U one_orth h2 hg, transpose_one, Matrix.one_mul]
  have hmk : ∀ k, AEMeasurable (fun z => colSq (D z) k) μ := fun k =>
    Finset.aemeasurable_fun_sum _ fun r _ => (hmeas r k).pow_const 2
  have hae : AEMeasurable (fun z => ENNReal.ofReal
      (1 / 2 * (∑ i, Real.log (∑ k, U k i ^ 2 * colSq (D z) k) - ∑ k, Real.log (colSq (D z) k)))) μ := by
    have m1 : AEMeasurable (fun z => ∑ i, Real.log (∑ k, U k i ^ 2 * colSq (D z) k)) μ :=
      Finset.aemeasurable_fun_sum _ fun i _ => Real.measurable_log.comp_aemeasurable
        (Finset.aemeasurable_fun_sum _ fun k _ => (hmk k).const_mul (U k i ^ 2))
    have m2 : AEMeasurable (fun z => ∑ k, Real.log (colSq (D z) k)) μ :=
      Finset.aemeasurable_fun_sum _ fun k _ => Real.measurable_log.comp_aemeasurable (hmk k)
    exact ((m1.sub m2).const_mul (1 / 2)).ennreal_ofReal
  rw [he, lintegral_eq_zero_iff' hae]
  have h3 : (∀ᵐ z ∂μ, ENNReal.ofReal
      (1 / 2 * (∑ i, Real.log (∑ k, U k i ^ 2 * colSq (D z) k) - ∑ k, Real.log (colSq (D z) k))) = 0) ↔
      ∀ᵐ z ∂μ, ∀ i k l, U k i ≠ 0 → U l i ≠ 0 → colSq (D z) k = colSq (D z) l := by
    constructor
    · intro h
      filter_upwards [h, hpos] with z h1 h2
      have h4 := log_gap hU (colSq (D z)) h2
      rw [ENNReal.ofReal_eq_zero] at h1
      exact h4.2.1 (le_antisymm (by linarith) h4.1)
    · intro h
      filter_upwards [h, hpos] with z h1 h2
      rw [(log_gap hU (colSq (D z)) h2).2.2 h1, mul_zero, ENNReal.ofReal_zero]
  refine Iff.trans h3 ?_
  simp only [ae_all_iff]

/-- For orthogonal nonzero columns the minimizers are the `U` with contrast 0. -/
theorem contrast_minimizer_iff (hU : U ∈ orthogonalGroup K ℝ) : IsContrastMin μ D U ↔
    ∀ i k l, U k i ≠ 0 → U l i ≠ 0 → ∀ᵐ z ∂μ, colSq (D z) k = colSq (D z) l := by
  have h1 : contrast μ D 1 = 0 := by
    refine (contrast_eq_zero_iff hmeas horth hne one_orth).2 fun i k l hk hl => ?_
    have e : ∀ j, (1 : Matrix K K ℝ) j i ≠ 0 → j = i := fun j hj => by
      by_contra hji
      exact hj (Matrix.one_apply_ne hji)
    rw [e k hk, e l hl]
    exact ae_of_all _ fun _ => rfl
  rw [← contrast_eq_zero_iff hmeas horth hne hU]
  constructor
  · intro h
    have h2 := h.2 1 one_orth
    rw [h1] at h2
    exact le_antisymm h2 zero_le
  · intro h
    exact ⟨hU, fun V _ => by rw [h]; exact zero_le⟩

/-- **Proposition 7 (b)**: if the columns of `D(z)` are orthogonal and nonzero for almost every `z`, the contrast alone is
correct if and only if no two columns have the same length almost everywhere. -/
theorem contrast_correct_iff :
    ((∀ U, IsContrastMin μ D U → IsSignedPerm U) ↔
        ∀ k l, (∀ᵐ z ∂μ, colSq (D z) k = colSq (D z) l) → k = l) ∧
      ((∀ U, IsContrastMin μ D U ↔ IsSignedPerm U) ↔
        ∀ k l, (∀ᵐ z ∂μ, colSq (D z) k = colSq (D z) l) → k = l) := by
  have hmin := fun (U : Matrix K K ℝ) (hU : U ∈ orthogonalGroup K ℝ) => contrast_minimizer_iff hmeas horth hne hU
  have a : (∀ k l, (∀ᵐ z ∂μ, colSq (D z) k = colSq (D z) l) → k = l) →
      ∀ U, IsContrastMin μ D U ↔ IsSignedPerm U := by
    intro hd U
    constructor
    · intro hU
      obtain ⟨σ, hσ⟩ := exists_perm hU.1
      refine signed_of hU.1 σ fun k i hk => ?_
      by_contra h
      exact hk (hd _ _ ((hmin U hU.1).1 hU i k (σ i) h (hσ i)))
    · intro hU
      refine (hmin U hU.orth).2 ?_
      obtain ⟨σ, s, -, hU'⟩ := hU
      intro i k l hk hl
      have e : ∀ j, U j i ≠ 0 → j = σ i := fun j hj => by
        by_contra hji
        exact hj (by rw [hU', if_neg hji])
      rw [e k hk, e l hl]
      exact ae_of_all _ fun _ => rfl
  have b : (∀ U, IsContrastMin μ D U → IsSignedPerm U) →
      ∀ k l, (∀ᵐ z ∂μ, colSq (D z) k = colSq (D z) l) → k = l := by
    intro hall k l hae
    by_contra hkl
    set g : K → ℝ := fun j => ((Fintype.equivFin K (if j = l then k else j) : ℕ) : ℝ) with hg
    have g0 : ∀ j, 0 ≤ g j := fun j => Nat.cast_nonneg _
    have hdiag : ∀ (_ : Unit) (i j : K), i ≠ j → diagonal g i j = 0 := fun _ i j hij => diagonal_apply_ne _ hij
    have hG : ∀ _ : Unit, IsGram (diagonal g) := fun _ =>
      { nonneg := fun u => by
          rw [quad_diag (hdiag ())]
          exact sum_nonneg fun j _ => mul_nonneg (sq_nonneg _) (by rw [diagonal_apply_eq]; exact g0 j)
        diag := fun j => by rw [diagonal_apply_eq]; exact g0 j
        symm := fun i j => by
          by_cases hij : i = j
          · rw [hij]
          · rw [diagonal_apply_ne _ hij, diagonal_apply_ne _ (Ne.symm hij)]
        zero := fun i j h0 => by
          by_cases hij : i = j
          · rw [← hij]; exact h0
          · exact diagonal_apply_ne _ hij }
    have hkl' : ∀ _ : Unit, diagonal g k k = diagonal g l l := fun _ => by
      rw [diagonal_apply_eq, diagonal_apply_eq]
      simp only [hg, if_true, if_neg hkl]
    refine crit_mixed (R := Unit) (G := fun _ => diagonal g) hG hdiag hkl hkl' fun U hU => hall U ?_
    refine (hmin U hU.1).2 fun i p q hp hq => ?_
    have h1 := (crit_minimizer_iff (R := Unit) (G := fun _ => diagonal g) hG hdiag hU.1).1 hU i p q hp hq ()
    rw [diagonal_apply_eq, diagonal_apply_eq] at h1
    have h2 : (if p = l then k else p) = if q = l then k else q :=
      (Fintype.equivFin K).injective (Fin.val_injective (Nat.cast_injective h1))
    by_cases h3 : p = l <;> by_cases h4 : q = l
    · rw [h3, h4]; exact ae_of_all _ fun _ => rfl
    · rw [if_pos h3, if_neg h4] at h2
      rw [h3, ← h2]; exact hae.mono fun z hz => hz.symm
    · rw [if_neg h3, if_pos h4] at h2
      rw [h4, h2]; exact hae
    · rw [if_neg h3, if_neg h4] at h2
      rw [h2]; exact ae_of_all _ fun _ => rfl
  exact ⟨⟨b, fun h U => (a h U).1⟩, ⟨fun h => b fun U => (h U).1, a⟩⟩

end Orthogonal

/-! ## Signed permutations do not change the criteria -/

theorem mul_signed (h : IsSignedPerm U) : ∃ (σ : Equiv.Perm K) (s : K → ℝ), (∀ i, |s i| = 1) ∧
    ∀ (A : Matrix R K ℝ) r i, (A * U) r i = s i * A r (σ i) := by
  obtain ⟨σ, s, hs, hU⟩ := h
  refine ⟨σ, s, fun i => ?_, fun A r i => ?_⟩
  · rcases hs i with h | h <;> rw [h] <;> simp
  · rw [Matrix.mul_apply, sum_eq_single (σ i) (fun k _ hk => by rw [hU, if_neg hk, mul_zero]) (by simp), hU,
      if_pos rfl, mul_comm]

/-- `ℓ1` has the same value at all signed permutations. -/
theorem l1_signed (h : IsSignedPerm U) : l1 μ D U = l1 μ D 1 := by
  obtain ⟨σ, s, hs, hU⟩ := mul_signed (R := R) h
  refine integral_congr_ae (ae_of_all _ fun z => ?_)
  refine sum_congr rfl fun r _ => ?_
  refine Eq.trans (sum_congr rfl fun i _ => ?_) (Equiv.sum_comp σ fun i => |(D z * (1 : Matrix K K ℝ)) r i|)
  have e1 : |(D z * U) r i| = |D z r (σ i)| := by rw [hU, abs_mul, hs, one_mul]
  have e2 : |(D z * (1 : Matrix K K ℝ)) r (σ i)| = |D z r (σ i)| := by rw [Matrix.mul_one]
  exact e1.trans e2.symm

/-- The standard deviation criterion has the same value at all signed permutations. -/
theorem sd_signed (h : IsSignedPerm U) : sd μ D U = sd μ D 1 := by
  obtain ⟨σ, s, hs, hU⟩ := mul_signed (R := R) h
  refine sum_congr rfl fun r _ => ?_
  refine Eq.trans (sum_congr rfl fun i _ => ?_)
    (Equiv.sum_comp σ fun i => √(Var[fun z => (D z * (1 : Matrix K K ℝ)) r i; μ]))
  have e1 : (fun z => (D z * U) r i) = fun z => s i * D z r (σ i) := funext fun z => hU (D z) r i
  have e2 : (fun z => (D z * (1 : Matrix K K ℝ)) r (σ i)) = fun z => D z r (σ i) :=
    funext fun z => by rw [Matrix.mul_one]
  have e3 : Var[fun z => (D z * U) r i; μ] = Var[fun z => (D z * (1 : Matrix K K ℝ)) r (σ i); μ] := by
    rw [e1, e2, variance_const_mul, ← sq_abs, hs, one_pow, one_mul]
  exact congrArg Real.sqrt e3

/-- The contrast has the same value at all signed permutations. -/
theorem contrast_signed (h : IsSignedPerm U) : contrast μ D U = contrast μ D 1 := by
  have h1 : ∀ A : Matrix R K ℝ, contrastAt A U = contrastAt A 1 := by
    intro A
    obtain ⟨σ, s, hs, hU⟩ := mul_signed (R := K) h
    obtain ⟨σ', s', hs', hU'⟩ := id h
    have h2 : ∀ i, (Uᵀ * (Aᵀ * A) * U) i i = (Aᵀ * A) (σ i) (σ i) := fun i => by
      have h3 : (Uᵀ * (Aᵀ * A)) i (σ i) = s i * (Aᵀ * A) (σ i) (σ i) := by
        have h4 : (Aᵀ * A)ᵀ = Aᵀ * A := by rw [transpose_mul, transpose_transpose]
        have h5 : Uᵀ * (Aᵀ * A) = ((Aᵀ * A) * U)ᵀ := by rw [transpose_mul, h4]
        rw [h5, transpose_apply, hU]
      rw [hU, h3, ← mul_assoc, ← sq, ← sq_abs, hs, one_pow, one_mul]
    rw [contrastAt, contrastAt, transpose_one, Matrix.one_mul, Matrix.mul_one]
    simp_rw [h2]
    rw [Equiv.sum_comp σ fun i => Real.log ((Aᵀ * A) i i)]
  exact lintegral_congr fun z => by rw [h1]

end Contrast

/-! ## The world in which the contrast is smaller at 45 degrees -/

section Harms

theorem contrastAt_two {R : Type*} [Fintype R] {A : Matrix R (Fin 2) ℝ} {p q t N c : ℝ} (h00 : (Aᵀ * A) 0 0 = p)
    (h11 : (Aᵀ * A) 1 1 = q) (h01 : (Aᵀ * A) 0 1 = t) (ht : t ^ 2 = N ^ 2) (hN : 0 ≤ N) (hb : N < (p + q) / 2)
    (hc : c ^ 2 = 1 / 2) : (Aᵀ * A).det = p * q - N ^ 2 ∧
      contrastAt A 1 = 1 / 2 * (Real.log p + Real.log q) - 1 / 2 * Real.log (p * q - N ^ 2) ∧
      contrastAt A (rot c c) = 1 / 2 * Real.log (((p + q) / 2) ^ 2 - N ^ 2) - 1 / 2 * Real.log (p * q - N ^ 2) := by
  have h10 : (Aᵀ * A) 1 0 = t := by
    rw [← h01, Matrix.mul_apply, Matrix.mul_apply]
    exact sum_congr rfl fun r _ => mul_comm _ _
  have hdet : (Aᵀ * A).det = p * q - N ^ 2 := by
    rw [det_fin_two, h00, h11, h01, h10]; linear_combination -ht
  have u00 : rot c c 0 0 = c := by simp [rot]
  have u10 : rot c c 1 0 = c := by simp [rot]
  have u01 : rot c c 0 1 = -c := by simp [rot]
  have u11 : rot c c 1 1 = c := by simp [rot]
  have e0 : ((rot c c)ᵀ * (Aᵀ * A) * rot c c) 0 0 = (p + q) / 2 + t := by
    rw [conj_diag]
    simp only [quad, Fin.sum_univ_two, h00, h11, h01, h10, u00, u10]
    linear_combination (p + q + 2 * t) * hc
  have e1 : ((rot c c)ᵀ * (Aᵀ * A) * rot c c) 1 1 = (p + q) / 2 - t := by
    rw [conj_diag]
    simp only [quad, Fin.sum_univ_two, h00, h11, h01, h10, u01, u11]
    linear_combination (p + q - 2 * t) * hc
  have hp : 0 < (p + q) / 2 + t ∧ 0 < (p + q) / 2 - t := by
    rcases sq_eq_sq_iff_eq_or_eq_neg.1 ht with h | h <;> constructor <;> linarith
  refine ⟨hdet, ?_, ?_⟩
  · rw [contrastAt, hdet, transpose_one, Matrix.one_mul, Matrix.mul_one, Fin.sum_univ_two, h00, h11]
  · rw [contrastAt, hdet, Fin.sum_univ_two, e0, e1, ← Real.log_mul hp.1.ne' hp.2.ne',
      show ((p + q) / 2 + t) * ((p + q) / 2 - t) = ((p + q) / 2) ^ 2 - N ^ 2 by linear_combination -ht]

variable {B C : Type*} [Fintype B] [Fintype C]

/-- The matrix `M = D'D` in the world with `n` variables `|z₁| + |z₂|`. -/
theorem sJ_gram (n : ℕ) (β : B → ℝ) (γ : C → ℝ) {e₁ e₂ : ℝ} (h1 : e₁ ^ 2 = 1) (h2 : e₂ ^ 2 = 1) :
    ((sJ (fun _ : Fin n => 1) 1 β γ e₁ e₂)ᵀ * sJ (fun _ : Fin n => 1) 1 β γ e₁ e₂) 0 0 = n + ∑ r, β r ^ 2 ∧
    ((sJ (fun _ : Fin n => 1) 1 β γ e₁ e₂)ᵀ * sJ (fun _ : Fin n => 1) 1 β γ e₁ e₂) 1 1 = n + ∑ r, γ r ^ 2 ∧
    ((sJ (fun _ : Fin n => 1) 1 β γ e₁ e₂)ᵀ * sJ (fun _ : Fin n => 1) 1 β γ e₁ e₂) 0 1 = n * (e₁ * e₂) := by
  refine ⟨?_, ?_, ?_⟩ <;> rw [Matrix.mul_apply, Fintype.sum_sum_type, Fintype.sum_sum_type]
  · simp [sJ, ← sq, h1]
  · simp [sJ, ← sq, h2]
  · simp [sJ]

variable [Nonempty B] [Nonempty C] {ν : Fin 2 → Measure ℝ} [∀ i, IsProbabilityMeasure (ν i)]
  [∀ i, NullSingletonClass (ν i)]

omit [Nonempty C] in
theorem sq_le_strength {β : B → ℝ} (hβ : ∀ r, β r ≠ 0) (hβ1 : ∀ r, |β r| ≤ 1) :
    0 < ∑ r, β r ^ 2 ∧ ∑ r, β r ^ 2 ≤ ∑ r, |β r| := by
  refine ⟨sum_pos (fun r _ => ?_) univ_nonempty, sum_le_sum fun r _ => ?_⟩
  · have := hβ r
    positivity
  · rw [← sq_abs]
    nlinarith [abs_nonneg (β r), hβ1 r]

/-- **Proposition 7 (a)**: `n` variables `|z₁| + |z₂|` and variables `β_r z₁`, `γ_r z₂` with nonzero strengths of absolute
value at most 1, `B = Σ |β_r| + Σ |γ_r|`, independent symmetric `z₁`, `z₂` without atoms. If `B/√2 < n`, the contrast is
finite at the truth and at 45 degrees and smaller at 45 degrees, `ℓ1 + λ c` is smaller at 45 degrees than at the truth for
every `λ ≥ 0`, and the root mean square alone is correct. -/
theorem contrast_harms (hs : ∀ i, (ν i).map (fun t => -t) = ν i) (n : ℕ) {β : B → ℝ} {γ : C → ℝ}
    (hβ : ∀ r, β r ≠ 0) (hγ : ∀ r, γ r ≠ 0) (hβ1 : ∀ r, |β r| ≤ 1) (hγ1 : ∀ r, |γ r| ≤ 1)
    (hn : (∑ r, |β r| + ∑ r, |γ r|) / √2 < n) :
    contrast (Measure.pi ν) (jac (world (fun t => |t|) (fun _ : Fin n => 1) 1 β γ)) 1 ≠ ⊤ ∧
      contrast (Measure.pi ν) (jac (world (fun t => |t|) (fun _ : Fin n => 1) 1 β γ)) (rot √(1 / 2) √(1 / 2)) ≠ ⊤ ∧
      contrast (Measure.pi ν) (jac (world (fun t => |t|) (fun _ : Fin n => 1) 1 β γ)) (rot √(1 / 2) √(1 / 2))
        < contrast (Measure.pi ν) (jac (world (fun t => |t|) (fun _ : Fin n => 1) 1 β γ)) 1 ∧
      (∀ lam : ℝ, 0 ≤ lam →
        l1 (Measure.pi ν) (jac (world (fun t => |t|) (fun _ : Fin n => 1) 1 β γ)) (rot √(1 / 2) √(1 / 2))
            + lam * (contrast (Measure.pi ν) (jac (world (fun t => |t|) (fun _ : Fin n => 1) 1 β γ))
              (rot √(1 / 2) √(1 / 2))).toReal
          < l1 (Measure.pi ν) (jac (world (fun t => |t|) (fun _ : Fin n => 1) 1 β γ)) 1
            + lam * (contrast (Measure.pi ν) (jac (world (fun t => |t|) (fun _ : Fin n => 1) 1 β γ)) 1).toReal) ∧
      Correct (rms (Measure.pi ν) (jac (world (fun t => |t|) (fun _ : Fin n => 1) 1 β γ))) := by
  have hJ := abs_jac (ν := ν) (fun _ : Fin n => 1) 1 β γ
  have hv : √(1 / 2 : ℝ) ^ 2 = 1 / 2 := Real.sq_sqrt (by norm_num)
  have hcs : √(1 / 2 : ℝ) ^ 2 + √(1 / 2 : ℝ) ^ 2 = 1 := by rw [hv]; norm_num
  have hO := rot_orth hcs
  have hsh := rot_shape hcs (Real.sqrt_nonneg _) le_rfl
  have hl : l1 (Measure.pi ν) (jac (world (fun t => |t|) (fun _ : Fin n => 1) 1 β γ)) (rot √(1 / 2) √(1 / 2))
      = f1 (∑ _r : Fin n, 1) 1 (∑ r, |β r| + ∑ r, |γ r|) √(1 / 2) √(1 / 2) :=
    abs_l1_value hs (fun _ => one_pos) one_pos le_rfl hO hsh
  have hl1 : l1 (Measure.pi ν) (jac (world (fun t => |t|) (fun _ : Fin n => 1) 1 β γ)) 1
      = f1 (∑ _r : Fin n, 1) 1 (∑ r, |β r| + ∑ r, |γ r|) 1 0 :=
    abs_l1_value hs (fun _ => one_pos) one_pos le_rfl one_orth one_shape
  have hcard : ∑ _r : Fin n, (1 : ℝ) = n := by simp
  rw [hcard] at hl hl1
  rw [f1_one one_pos] at hl1
  rw [f1, one_mul, max_self] at hl
  obtain ⟨b1, b2, -, -⟩ := sqrt_bounds
  have h2c : 2 * √(1 / 2 : ℝ) = √2 := sqrt_facts.2.2.2
  obtain ⟨p1, p2⟩ := sq_le_strength hβ hβ1
  obtain ⟨q1, q2⟩ := sq_le_strength hγ hγ1
  rw [div_lt_iff₀ (by linarith)] at hn
  obtain ⟨T, hT⟩ : ∃ T, T = ∑ r, |β r| + ∑ r, |γ r| := ⟨_, rfl⟩
  obtain ⟨x, hx⟩ : ∃ x, x = ∑ r, β r ^ 2 := ⟨_, rfl⟩
  obtain ⟨y, hy⟩ : ∃ y, y = ∑ r, γ r ^ 2 := ⟨_, rfl⟩
  obtain ⟨N, hN⟩ : ∃ N : ℝ, N = n := ⟨_, rfl⟩
  rw [← hT, ← hN] at hn hl hl1
  have hxT : x + y ≤ T := by linarith
  have hx0 : 0 < x := by linarith
  have hy0 : 0 < y := by linarith
  have hN0 : 0 < N := by
    by_contra h
    have : N * √2 ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (not_lt.1 h) (Real.sqrt_nonneg _)
    linarith
  have hN2 : x + y < 2 * N := by nlinarith
  have hlt : l1 (Measure.pi ν) (jac (world (fun t => |t|) (fun _ : Fin n => 1) 1 β γ)) (rot √(1 / 2) √(1 / 2))
      < l1 (Measure.pi ν) (jac (world (fun t => |t|) (fun _ : Fin n => 1) 1 β γ)) 1 := by
    rw [hl, hl1, ← two_mul, h2c]
    have h3 : 0 < (N * √2 - T) * (√2 - 1) := mul_pos (by linarith) (by linarith)
    have h4 : N * √2 * √2 = 2 * N := by rw [mul_assoc, Real.mul_self_sqrt (by norm_num)]; ring
    nlinarith
  obtain ⟨w, hw⟩ : ∃ w : ℝ, w = 1 / 2 * Real.log (((N + x + (N + y)) / 2) ^ 2 - N ^ 2)
      - 1 / 2 * Real.log ((N + x) * (N + y) - N ^ 2) := ⟨_, rfl⟩
  obtain ⟨w', hw'⟩ : ∃ w' : ℝ, w' = 1 / 2 * (Real.log (N + x) + Real.log (N + y))
      - 1 / 2 * Real.log ((N + x) * (N + y) - N ^ 2) := ⟨_, rfl⟩
  have hdet0 : (N + x) * (N + y) - N ^ 2 ≠ 0 := by
    have : 0 < (N + x) * (N + y) - N ^ 2 := by nlinarith [mul_pos hx0 hy0, mul_pos hN0 hx0, mul_pos hN0 hy0]
    exact this.ne'
  have hae : ∀ᵐ z ∂(Measure.pi ν), ((jac (world (fun t => |t|) (fun _ : Fin n => 1) 1 β γ) z)ᵀ
        * jac (world (fun t => |t|) (fun _ : Fin n => 1) 1 β γ) z).det ≠ 0 ∧
      contrastAt (jac (world (fun t => |t|) (fun _ : Fin n => 1) 1 β γ) z) 1 = w' ∧
      contrastAt (jac (world (fun t => |t|) (fun _ : Fin n => 1) 1 β γ) z) (rot √(1 / 2) √(1 / 2)) = w := by
    filter_upwards [hJ, ae_ne (ν := ν)] with z hz h0
    rw [hz.2]
    have hsq : ∀ i, deriv (fun t : ℝ => |t|) (z i) ^ 2 = 1 := fun i => by
      rcases abs_twoVal (z i) (h0 i) with ⟨h, _⟩ | ⟨h, _⟩ <;> rw [h] <;> norm_num
    obtain ⟨g0, g1, g2⟩ := sJ_gram n β γ (hsq 0) (hsq 1)
    rw [← hN, ← hx] at g0
    rw [← hN, ← hy] at g1
    rw [← hN] at g2
    obtain ⟨r1, r2, r3⟩ := contrastAt_two (N := N) (c := √(1 / 2)) g0 g1 g2
      (by rw [mul_pow, mul_pow, hsq, hsq]; ring) hN0.le (by linarith) hv
    exact ⟨by rw [r1]; exact hdet0, by rw [r2, hw'], by rw [r3, hw]⟩
  have hww : w < w' := by
    rw [hw, hw', ← Real.log_mul (by linarith) (by linarith)]
    have h5 : 0 < ((N + x + (N + y)) / 2) ^ 2 - N ^ 2 := by nlinarith
    have h6 : ((N + x + (N + y)) / 2) ^ 2 - N ^ 2 < (N + x) * (N + y) := by
      have : 0 < (2 * N - (x - y)) * (2 * N + (x - y)) := mul_pos (by linarith) (by linarith)
      nlinarith
    have h7 := Real.log_lt_log h5 h6
    linarith
  have hw0 : 0 ≤ w := by
    obtain ⟨z, h1, -, h3⟩ := hae.exists
    rw [← h3]
    exact contrastAt_nonneg _ h1 hO
  have hc1 : contrast (Measure.pi ν) (jac (world (fun t => |t|) (fun _ : Fin n => 1) 1 β γ)) 1 = ENNReal.ofReal w' := by
    have : contrast (Measure.pi ν) (jac (world (fun t => |t|) (fun _ : Fin n => 1) 1 β γ)) 1
        = ∫⁻ _, ENNReal.ofReal w' ∂(Measure.pi ν) :=
      lintegral_congr_ae (hae.mono fun z hz => by simp only [if_neg hz.1, hz.2.1])
    rw [this, lintegral_const, measure_univ, mul_one]
  have hc2 : contrast (Measure.pi ν) (jac (world (fun t => |t|) (fun _ : Fin n => 1) 1 β γ)) (rot √(1 / 2) √(1 / 2))
      = ENNReal.ofReal w := by
    have : contrast (Measure.pi ν) (jac (world (fun t => |t|) (fun _ : Fin n => 1) 1 β γ)) (rot √(1 / 2) √(1 / 2))
        = ∫⁻ _, ENNReal.ofReal w ∂(Measure.pi ν) :=
      lintegral_congr_ae (hae.mono fun z hz => by simp only [if_neg hz.1, hz.2.2])
    rw [this, lintegral_const, measure_univ, mul_one]
  rw [hc1, hc2]
  refine ⟨ENNReal.ofReal_ne_top, ENNReal.ofReal_ne_top,
    (ENNReal.ofReal_lt_ofReal_iff (hw0.trans_lt hww)).2 hww, fun lam hlam => ?_,
    abs_rms_correct hs (fun _ => one_pos) one_pos hβ hγ⟩
  rw [ENNReal.toReal_ofReal hw0, ENNReal.toReal_ofReal (hw0.trans hww.le)]
  exact add_lt_add_of_lt_of_le hlt (mul_le_mul_of_nonneg_left hww.le hlam)

end Harms

end LatentRotation
