import Mathlib
import CycF
/-! # Lemma 23, lattice form

For a lattice with basis matrix `B` (columns independent) whose span is invariant under the
orthogonal matrix `ζ` of order dividing `c`, the dilation `Dil_a = Id + H_a` satisfies
`det((Dil_a B)ᵀ (Dil_a B)) ≥ (1 + ‖π_V a‖²/‖a‖²)² det(BᵀB)`, where `π_V = B (BᵀB)⁻¹ Bᵀ` is the
orthogonal projection onto the span `V`. Equivalently `det(Dil_a M) ≥ (1 + ‖π_V a‖²/‖a‖²) det M`.
-/
open Matrix Finset
open scoped MatrixOrder
namespace U12L23

/-- Determinant monotonicity: `det (1+K)² ≤ det ((1+K)² + E)` for positive semidefinite `K`, `E`. -/
lemma det_sq_le_det_sq_add {k : ℕ} {K E : Matrix (Fin k) (Fin k) ℝ}
    (hK : K.PosSemidef) (hE : E.PosSemidef) :
    det (1 + K) ^ 2 ≤ det ((1 + K) * (1 + K) + E) := by
  have hdet : 1 + trace K ≤ det (1 + K) := CycF.det_one_add_psd hK
  have htr : 0 ≤ trace K := hK.trace_nonneg
  have hL : IsUnit (1 + K) := by
    rw [isUnit_iff_isUnit_det, isUnit_iff_ne_zero]; intro h; linarith
  have hsym : (1 + K)ᵀ = 1 + K := by
    rw [transpose_add, transpose_one]; congr 1
    simpa [Matrix.IsHermitian, conjTranspose_eq_transpose_of_trivial] using hK.1
  generalize 1 + K = L at hdet hL hsym ⊢
  have hinvsym : (L⁻¹)ᵀ = L⁻¹ := by rw [transpose_nonsing_inv, hsym]
  have hM : (L⁻¹ * E * L⁻¹).PosSemidef := by
    have := hE.conjTranspose_mul_mul_same L⁻¹
    simpa [conjTranspose_eq_transpose_of_trivial, hinvsym] using this
  have hfac : L * L + E = L * (1 + L⁻¹ * E * L⁻¹) * L := by
    have h1 : L * L⁻¹ = 1 := Matrix.mul_nonsing_inv _ (isUnit_iff_isUnit_det _ |>.mp hL)
    have h2 : L⁻¹ * L = 1 := Matrix.nonsing_inv_mul _ (isUnit_iff_isUnit_det _ |>.mp hL)
    have e1 : L * (L⁻¹ * E * L⁻¹) * L = (L * L⁻¹) * E * (L⁻¹ * L) := by
      simp only [Matrix.mul_assoc]
    rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, e1, h1, h2, Matrix.one_mul, Matrix.mul_one]
  have hM1 : 1 ≤ det (1 + L⁻¹ * E * L⁻¹) := by
    have h1 := CycF.det_one_add_psd hM
    have h2 := hM.trace_nonneg
    linarith
  have key : det (L * L + E) = det L * det (1 + L⁻¹ * E * L⁻¹) * det L := by
    rw [hfac, det_mul, det_mul]
  have h3 : 0 ≤ det L ^ 2 := sq_nonneg _
  have h4 := mul_le_mul_of_nonneg_left hM1 h3
  rw [key]
  nlinarith [h4]

/-- Orthonormal frame of the column span of `B`: there is `Q` with `QᵀQ = 1`, `B = Q R`,
`det R ^ 2 = det (BᵀB)`, and `Q Qᵀ = B (BᵀB)⁻¹ Bᵀ`. -/
lemma exists_frame {N k : ℕ} (B : Matrix (Fin N) (Fin k) ℝ) (hB : (Bᵀ * B).PosDef) :
    ∃ (Q : Matrix (Fin N) (Fin k) ℝ) (R : Matrix (Fin k) (Fin k) ℝ),
      Qᵀ * Q = 1 ∧ B = Q * R ∧ Rᵀ = R ∧ det R ^ 2 = det (Bᵀ * B) ∧
      Q * Qᵀ = B * (Bᵀ * B)⁻¹ * Bᵀ := by
  set G := Bᵀ * B with hG
  have hG0 : 0 ≤ G := hB.posSemidef.nonneg
  set R := CFC.sqrt G with hR
  have hRR : R * R = G := CFC.sqrt_mul_sqrt_self G hG0
  have hRsym : Rᵀ = R := by
    have := (CFC.sqrt_nonneg G).posSemidef.1
    simpa [Matrix.IsHermitian, conjTranspose_eq_transpose_of_trivial] using this
  have hdetG : 0 < det G := hB.det_pos
  have hdetR : det R ^ 2 = det G := by rw [sq, ← det_mul, hRR]
  have hRu : IsUnit R := by
    rw [isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
    intro h; rw [h] at hdetR; nlinarith
  have h1 : R * R⁻¹ = 1 := Matrix.mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).mp hRu)
  have h2 : R⁻¹ * R = 1 := Matrix.nonsing_inv_mul _ ((isUnit_iff_isUnit_det _).mp hRu)
  have hSsym : (R⁻¹)ᵀ = R⁻¹ := by rw [transpose_nonsing_inv, hRsym]
  refine ⟨B * R⁻¹, R, ?_, ?_, hRsym, hdetR, ?_⟩
  · rw [transpose_mul, hSsym, Matrix.mul_assoc, ← Matrix.mul_assoc Bᵀ B, ← hG, ← hRR]
    calc R⁻¹ * (R * R * R⁻¹) = (R⁻¹ * R) * (R * R⁻¹) := by simp only [Matrix.mul_assoc]
      _ = 1 := by rw [h1, h2, Matrix.mul_one]
  · rw [Matrix.mul_assoc, h2, Matrix.mul_one]
  · rw [transpose_mul, hSsym]
    have : (G)⁻¹ = R⁻¹ * R⁻¹ := by
      rw [← hRR, Matrix.mul_inv_rev]
    rw [this]; simp only [Matrix.mul_assoc]

section
variable {N k c : ℕ} {ζ : Matrix (Fin N) (Fin N) ℝ} {a : Fin N → ℝ}

/-- The projection `B (BᵀB)⁻¹ Bᵀ` onto the span of an invariant lattice commutes with `ζ`. -/
lemma proj_comm (hζ : ζᵀ * ζ = 1) (hpow : ζ ^ c = 1) (hc : 0 < c)
    (B : Matrix (Fin N) (Fin k) ℝ) (hB : IsUnit (Bᵀ * B).det)
    (T : Matrix (Fin k) (Fin k) ℝ) (hT : ζ * B = B * T) :
    (B * (Bᵀ * B)⁻¹ * Bᵀ) * ζ = ζ * (B * (Bᵀ * B)⁻¹ * Bᵀ) := by
  set G := Bᵀ * B with hG
  have hGu : IsUnit G := (isUnit_iff_isUnit_det _).mpr hB
  have hzt : ζᵀ = ζ ^ (c - 1) := by
    obtain ⟨m, rfl⟩ : ∃ m, c = m + 1 := ⟨c - 1, by omega⟩
    have : ζᵀ = ζᵀ * ζ ^ (m + 1) := by rw [hpow, Matrix.mul_one]
    rw [this, pow_succ', ← Matrix.mul_assoc, hζ, Matrix.one_mul]; simp
  have hT' : ζᵀ * B = B * T ^ (c - 1) := by
    rw [hzt]
    clear hzt
    induction (c - 1) with
    | zero => simp
    | succ m ih => rw [pow_succ, pow_succ, Matrix.mul_assoc, hT, ← Matrix.mul_assoc, ih, Matrix.mul_assoc]
  set T' := T ^ (c - 1)
  have hBt : Bᵀ * ζ = T'ᵀ * Bᵀ := by
    have := congrArg Matrix.transpose hT'
    rw [transpose_mul, transpose_mul, transpose_transpose] at this
    exact this
  have hGT : G * T = T'ᵀ * G := by
    have : Bᵀ * (ζ * B) = (Bᵀ * ζ) * B := by rw [Matrix.mul_assoc]
    rw [hT, hBt] at this
    simpa [hG, Matrix.mul_assoc] using this
  have h1 : G * G⁻¹ = 1 := Matrix.mul_nonsing_inv _ hB
  have h2 : G⁻¹ * G = 1 := Matrix.nonsing_inv_mul _ hB
  have hTG : T * G⁻¹ = G⁻¹ * T'ᵀ := by
    have := congrArg (fun X => G⁻¹ * X * G⁻¹) hGT
    simp only [← Matrix.mul_assoc, h2] at this
    simpa [Matrix.mul_assoc, h1, h2] using this
  calc B * G⁻¹ * Bᵀ * ζ = B * G⁻¹ * (T'ᵀ * Bᵀ) := by rw [Matrix.mul_assoc _ Bᵀ ζ, hBt]
    _ = B * (T * G⁻¹) * Bᵀ := by rw [hTG]; simp only [Matrix.mul_assoc]
    _ = ζ * (B * G⁻¹ * Bᵀ) := by rw [← Matrix.mul_assoc ζ (B * G⁻¹), ← Matrix.mul_assoc ζ B, hT]; simp only [Matrix.mul_assoc]

end

section
variable {N k c : ℕ} {ζ : Matrix (Fin N) (Fin N) ℝ} {a : Fin N → ℝ}

/-- **Lemma 23, lattice form.** Let `B` be a basis matrix of a lattice (columns independent, so
`BᵀB` is positive definite) whose span is invariant under `ζ` (`ζ B = B T`), where `ζ` is orthogonal
with `ζ ^ c = 1`. Then for `a ≠ 0`,
`det (Dil_a B)ᵀ (Dil_a B) ≥ (1 + ‖π_V a‖² / ‖a‖²)² det BᵀB`, with `π_V = B (BᵀB)⁻¹ Bᵀ`. -/
theorem lemma23_lattice (hζ : ζᵀ * ζ = 1) (hpow : ζ ^ c = 1) (hc : 0 < c) (ha : a ≠ 0)
    (B : Matrix (Fin N) (Fin k) ℝ) (hB : (Bᵀ * B).PosDef)
    (T : Matrix (Fin k) (Fin k) ℝ) (hT : ζ * B = B * T) :
    (1 + CycF.nsq ((B * (Bᵀ * B)⁻¹ * Bᵀ) *ᵥ a) / CycF.nsq a) ^ 2 * det (Bᵀ * B) ≤
      det ((CycF.Dil c ζ a * B)ᵀ * (CycF.Dil c ζ a * B)) := by
  obtain ⟨Q, R, hQ, hBQ, hRs, hdR, hQQ⟩ := exists_frame B hB
  have hBu : IsUnit (Bᵀ * B).det := (hB.det_pos).ne'.isUnit
  have hPc : (Q * Qᵀ) * ζ = ζ * (Q * Qᵀ) := by
    rw [hQQ]; exact proj_comm hζ hpow hc B hBu T hT
  have hdet := CycF.dil_det_ge hζ hc ha Q hQ hPc
  set D := CycF.Dil c ζ a with hD
  set P := Q * Qᵀ with hPdef
  have hDs : Dᵀ = D := by
    rw [hD]; unfold CycF.Dil
    rw [transpose_add, transpose_one, CycF.Hmat_symm]
  have hPs : Pᵀ = P := by rw [hPdef, transpose_mul, transpose_transpose]
  have hPP : P * P = P := by
    rw [hPdef, Matrix.mul_assoc, ← Matrix.mul_assoc Qᵀ Q, hQ, Matrix.one_mul]
  have hK : (Qᵀ * CycF.Hmat c ζ a * Q).PosSemidef := by
    simpa using (CycF.Hmat_psd (ζ := ζ) hc ha).conjTranspose_mul_mul_same Q
  have hL : Qᵀ * D * Q = 1 + Qᵀ * CycF.Hmat c ζ a * Q := by
    rw [hD]; unfold CycF.Dil
    rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, hQ]
  set X := (1 - P) * D * Q with hX
  have hE : (Xᵀ * X).PosSemidef := by
    simpa [conjTranspose_eq_transpose_of_trivial] using Matrix.posSemidef_conjTranspose_mul_self X
  have h1P : (1 - P)ᵀ = 1 - P := by rw [transpose_sub, transpose_one, hPs]
  have h1PP : (1 - P) * (1 - P) = 1 - P := by
    simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.one_mul, Matrix.mul_one, hPP]; abel
  have hXX : Xᵀ * X = Qᵀ * D * (1 - P) * D * Q := by
    rw [hX, transpose_mul, transpose_mul, h1P, hDs]
    calc Qᵀ * (D * (1 - P)) * ((1 - P) * D * Q)
        = Qᵀ * D * ((1 - P) * (1 - P)) * D * Q := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [h1PP]
  have hsplit : Qᵀ * D * D * Q = (1 + Qᵀ * CycF.Hmat c ζ a * Q) * (1 + Qᵀ * CycF.Hmat c ζ a * Q)
      + Xᵀ * X := by
    rw [← hL, hXX, hPdef]
    simp only [Matrix.mul_sub, Matrix.mul_one, Matrix.sub_mul, Matrix.mul_assoc]
    abel
  have hmono := det_sq_le_det_sq_add hK hE
  rw [← hsplit, ← hL] at hmono
  have hshape : (D * B)ᵀ * (D * B) = Rᵀ * (Qᵀ * D * D * Q) * R := by
    rw [transpose_mul, hDs, hBQ]
    simp only [transpose_mul, hDs, Matrix.mul_assoc]
  rw [hshape, det_mul, det_mul, det_transpose, ← hdR]
  have hpos : 0 ≤ 1 + CycF.nsq (P *ᵥ a) / CycF.nsq a := by
    have := CycF.nsq_nonneg (P *ᵥ a); have := CycF.nsq_pos ha
    positivity
  have h2 : (1 + CycF.nsq (P *ᵥ a) / CycF.nsq a) ^ 2 ≤ det (Qᵀ * D * Q) ^ 2 :=
    pow_le_pow_left₀ hpos hdet 2
  have h3 : 0 ≤ det R ^ 2 := sq_nonneg _
  have : det (Qᵀ * D * Q) ^ 2 ≤ det (Qᵀ * D * D * Q) := by
    exact hmono
  rw [← hQQ]
  nlinarith [mul_le_mul_of_nonneg_left (h2.trans this) h3]

end

/-- Lattice form with the determinant of the lattice itself: the covolume of `Dil_a M` is at least
`(1 + ‖π_V a‖² / ‖a‖²)` times the covolume of `M`. -/
theorem lemma23_covolume {N k c : ℕ} {ζ : Matrix (Fin N) (Fin N) ℝ} {a : Fin N → ℝ}
    (hζ : ζᵀ * ζ = 1) (hpow : ζ ^ c = 1) (hc : 0 < c) (ha : a ≠ 0)
    (B : Matrix (Fin N) (Fin k) ℝ) (hB : (Bᵀ * B).PosDef)
    (T : Matrix (Fin k) (Fin k) ℝ) (hT : ζ * B = B * T) :
    (1 + CycF.nsq ((B * (Bᵀ * B)⁻¹ * Bᵀ) *ᵥ a) / CycF.nsq a) * Real.sqrt (det (Bᵀ * B)) ≤
      Real.sqrt (det ((CycF.Dil c ζ a * B)ᵀ * (CycF.Dil c ζ a * B))) := by
  have h := lemma23_lattice hζ hpow hc ha B hB T hT
  have hpos : 0 ≤ 1 + CycF.nsq ((B * (Bᵀ * B)⁻¹ * Bᵀ) *ᵥ a) / CycF.nsq a := by
    have := CycF.nsq_nonneg ((B * (Bᵀ * B)⁻¹ * Bᵀ) *ᵥ a); have := CycF.nsq_pos ha
    positivity
  calc _ = Real.sqrt ((1 + CycF.nsq ((B * (Bᵀ * B)⁻¹ * Bᵀ) *ᵥ a) / CycF.nsq a) ^ 2 * det (Bᵀ * B)) := by
        rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hpos]
    _ ≤ _ := Real.sqrt_le_sqrt h

/-- Non-vacuity: `c = 4`, `ζ` the rotation by a right angle of the plane, `B = Id`, `a = (1,0)`.
All hypotheses hold, and the bound reads `4 ≤ 81/16`. -/
theorem lemma23_lattice_nonvacuous :
    ∃ (ζ : Matrix (Fin 2) (Fin 2) ℝ) (a : Fin 2 → ℝ) (B : Matrix (Fin 2) (Fin 2) ℝ)
      (T : Matrix (Fin 2) (Fin 2) ℝ),
      ζᵀ * ζ = 1 ∧ ζ ^ 4 = 1 ∧ a ≠ 0 ∧ (Bᵀ * B).PosDef ∧ ζ * B = B * T ∧
      det ((CycF.Dil 4 ζ a * B)ᵀ * (CycF.Dil 4 ζ a * B)) = 81 / 16 ∧
      (1 + CycF.nsq ((B * (Bᵀ * B)⁻¹ * Bᵀ) *ᵥ a) / CycF.nsq a) ^ 2 * det (Bᵀ * B) = 4 := by
  refine ⟨!![0, -1; 1, 0], ![1, 0], 1, !![0, -1; 1, 0], ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  · ext i j; fin_cases i <;> fin_cases j <;> simp [pow_succ, Matrix.mul_apply, Fin.sum_univ_two]
  · intro h; have := congrFun h 0; simp at this
  · simpa using Matrix.PosDef.one
  · simp
  · simp [CycF.Dil, CycF.Hmat, CycF.nsq, Finset.sum_range_succ, pow_succ, Matrix.mul_apply, Fin.sum_univ_two,
      vecMulVec, Matrix.det_fin_two, dotProduct, Matrix.vecHead, Matrix.vecTail]
    norm_num
  · simp [CycF.nsq, dotProduct, Fin.sum_univ_two]
    norm_num

/-- The invariance hypothesis cannot be dropped: for `B = (1,0)ᵀ` (a line not invariant under the
rotation `ζ` by a right angle), `a = (1,0)`, `c = 4`, the bound `4 ≤ 9/4` fails. -/
theorem lemma23_lattice_fails_without_invariance :
    ∃ (ζ : Matrix (Fin 2) (Fin 2) ℝ) (a : Fin 2 → ℝ) (B : Matrix (Fin 2) (Fin 1) ℝ),
      ζᵀ * ζ = 1 ∧ ζ ^ 4 = 1 ∧ a ≠ 0 ∧ (Bᵀ * B).PosDef ∧
      det ((CycF.Dil 4 ζ a * B)ᵀ * (CycF.Dil 4 ζ a * B)) <
      (1 + CycF.nsq ((B * (Bᵀ * B)⁻¹ * Bᵀ) *ᵥ a) / CycF.nsq a) ^ 2 * det (Bᵀ * B) := by
  have hB : (!![1; 0] : Matrix (Fin 2) (Fin 1) ℝ)ᵀ * (!![1; 0] : Matrix (Fin 2) (Fin 1) ℝ) = 1 := by
    ext i j; fin_cases i; fin_cases j; simp [Matrix.mul_apply, Fin.sum_univ_two]
  refine ⟨!![0, -1; 1, 0], ![1, 0], !![1; 0], ?_, ?_, ?_, ?_, ?_⟩
  · ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  · ext i j; fin_cases i <;> fin_cases j <;> simp [pow_succ, Matrix.mul_apply, Fin.sum_univ_two]
  · intro h; have := congrFun h 0; simp at this
  · rw [hB]; exact Matrix.PosDef.one
  · rw [hB]
    simp [CycF.Dil, CycF.Hmat, CycF.nsq, Finset.sum_range_succ, pow_succ, Matrix.mul_apply, Fin.sum_univ_two,
      vecMulVec, Matrix.det_fin_two, dotProduct, Matrix.vecHead, Matrix.vecTail, Matrix.mulVec]
    norm_num

end U12L23
