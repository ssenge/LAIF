import Mathlib

open Matrix

namespace U13W1

/-- Schur complement formula for the determinant with nonzero upper left entry. -/
lemma det_schur {n : ℕ} (M : Matrix (Fin (n+1)) (Fin (n+1)) ℚ) (h : M 0 0 ≠ 0) :
    M.det = M 0 0 * (Matrix.of fun i j : Fin n => M i.succ j.succ - M i.succ 0 * M 0 j.succ / M 0 0).det := by
  let e : Fin (n+1) ≃ Unit ⊕ Fin n :=
    ((finSuccEquiv n).trans (Equiv.optionEquivSumPUnit _)).trans (Equiv.sumComm _ _)
  let A : Matrix Unit Unit ℚ := Matrix.of fun _ _ => M 0 0
  have hM : M = (Matrix.fromBlocks A (Matrix.of fun (_ : Unit) (j : Fin n) => M 0 j.succ)
      (Matrix.of fun (i : Fin n) (_ : Unit) => M i.succ 0) (Matrix.of fun (i j : Fin n) => M i.succ j.succ)).submatrix e e := by
    ext i j
    refine Fin.cases ?_ ?_ i <;> refine Fin.cases ?_ ?_ j <;> intros <;> simp [e, A]
  have hdet : A.det = M 0 0 := by simp [A, Matrix.det_unique]
  have hu : IsUnit A.det := by rw [hdet]; exact Ne.isUnit h
  letI : Invertible A := Matrix.invertibleOfIsUnitDet A hu
  have hinv : ⅟A = Matrix.of fun _ _ => (M 0 0)⁻¹ := by
    have : ⅟A = A⁻¹ := Matrix.invOf_eq_nonsing_inv A
    rw [this]
    ext i j
    simp [A]
  have h1 : M.det = (Matrix.fromBlocks A (Matrix.of fun (_ : Unit) (j : Fin n) => M 0 j.succ)
      (Matrix.of fun (i : Fin n) (_ : Unit) => M i.succ 0) (Matrix.of fun (i j : Fin n) => M i.succ j.succ)).det := by
    conv_lhs => rw [hM]
    exact Matrix.det_submatrix_equiv_self e _
  rw [h1, Matrix.det_fromBlocks₁₁, hdet]
  congr 2
  ext i j
  simp [hinv, Matrix.mul_apply, A, div_eq_mul_inv]
  ring


/-- One elimination step on the rows below the pivot row. -/
def elimRow (a : ℚ) (r : List ℚ) (row : List ℚ) : List ℚ :=
  List.zipWith (fun b x => b - row.headD 0 / a * x) row.tail r

/-- Gaussian elimination by Schur complements; `none` if a pivot vanishes. -/
def detOpt : ℕ → List (List ℚ) → Option ℚ
  | 0, _ => some 1
  | n+1, L =>
    match L with
    | (a :: r) :: rows =>
      if a = 0 then none else (detOpt n (rows.map (elimRow a r))).map (fun d => a * d)
    | _ => none

/-- The matrix given by a list of rows. -/
def toMat (n : ℕ) (L : List (List ℚ)) : Matrix (Fin n) (Fin n) ℚ :=
  Matrix.of fun i j => (L.getD i []).getD j 0

/-- Square shape of a list of rows. -/
def WF (n : ℕ) (L : List (List ℚ)) : Prop := L.length = n ∧ ∀ row ∈ L, row.length = n

theorem detOpt_eq_det : ∀ (n : ℕ) (L : List (List ℚ)) (d : ℚ),
    detOpt n L = some d → WF n L → (toMat n L).det = d := by
  intro n
  induction n with
  | zero => intro L d h _; simp [detOpt] at h; subst h; simp
  | succ n ih =>
    intro L d h hwf
    match L, h, hwf with
    | [], h, _ => simp [detOpt] at h
    | [] :: rows, h, _ => simp [detOpt] at h
    | (a :: r) :: rows, h, hwf =>
      simp only [detOpt] at h
      by_cases ha : a = 0
      · simp [ha] at h
      · simp only [ha, if_false] at h
        cases hd : detOpt n (rows.map (elimRow a r)) with
        | none => simp [hd] at h
        | some d' =>
          simp [hd] at h
          obtain ⟨hl, hr⟩ := hwf
          have hrows : rows.length = n := by simpa using hl
          have hr0 : (a :: r).length = n + 1 := hr _ (by simp)
          have hrlen : r.length = n := by simpa using hr0
          have hrow : ∀ row ∈ rows, row.length = n + 1 := fun row hm => hr row (by simp [hm])
          have hwf' : WF n (rows.map (elimRow a r)) := by
            refine ⟨by simp [hrows], ?_⟩
            intro row hm
            obtain ⟨row0, hm0, rfl⟩ := List.mem_map.mp hm
            have := hrow row0 hm0
            simp [elimRow, this, hrlen]
          have ih' := ih _ d' hd hwf'
          have hschur := det_schur (toMat (n+1) ((a :: r) :: rows)) (by simpa [toMat] using ha)
          rw [hschur, ← h]
          congr 1
          rw [← ih']
          congr 1
          ext i j
          have hi : i.val < rows.length := by rw [hrows]; exact i.isLt
          have hrowi := hrow (rows[i.val]) (List.getElem_mem hi)
          have hjt : j.val < rows[i.val].tail.length := by simp [hrowi]
          simp [toMat, elimRow, List.getD_eq_getElem?_getD, List.getElem?_zipWith, hi, hrows]
          have h1 : rows[i.val][j.val + 1]? = some rows[i.val][j.val + 1] :=
            List.getElem?_eq_getElem (by omega)
          have h2 : r[j.val]? = some r[j.val] := List.getElem?_eq_getElem (by omega)
          have h3 : rows[i.val].head? = rows[i.val][0]? := by
            cases hh : rows[i.val] with
            | nil => simp [hh] at hrowi
            | cons x xs => simp
          rw [h1, h2, ← h3]
          simp [h3]
          ring

end U13W1
