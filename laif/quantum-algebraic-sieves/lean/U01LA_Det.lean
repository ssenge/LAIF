import U01LA_Matrix

namespace U01LA

open Matrix

universe u

section Schur

variable {F : Type u} [Field F]

/-- Schur complement of the pivot entry in the corner. -/
def schur {m : ℕ} (M : Matrix (Fin (m + 1)) (Fin (m + 1)) F) : Matrix (Fin m) (Fin m) F :=
  Matrix.of fun a b => M a.succ b.succ - (M a.succ 0 / M 0 0) * M 0 b.succ

/-- Determinant of a matrix with nonzero corner entry: corner times the Schur complement. -/
theorem det_eq_corner_mul_schur {m : ℕ} (M : Matrix (Fin (m + 1)) (Fin (m + 1)) F)
    (hp : M 0 0 ≠ 0) : M.det = M 0 0 * (schur M).det := by
  let L : Matrix (Fin (m + 1)) (Fin (m + 1)) F :=
    Matrix.of fun i j => if i = j then 1 else if j = 0 then -(M i 0 / M 0 0) else 0
  have hL : L.det = 1 := by
    rw [det_of_isLowerTriangular]
    · simp [L]
    · intro j i hij
      have hij' : j < i := hij
      have hj : i ≠ 0 := by
        intro h; subst h; exact absurd hij' (by simp)
      have : j ≠ i := ne_of_lt hij'
      simp [L, this, hj]
  have hN : (L * M).det = M.det := by rw [det_mul, hL, one_mul]
  have hLM : ∀ i j, (L * M) i j =
      if i = 0 then M 0 j else M i j - (M i 0 / M 0 0) * M 0 j := by
    intro i j
    rw [Matrix.mul_apply]
    by_cases hi : i = 0
    · subst hi
      have : ∀ k : Fin (m + 1), L 0 k = if k = 0 then 1 else 0 := by
        intro k
        by_cases hk : k = 0
        · subst hk; simp [L]
        · have : (0 : Fin (m + 1)) ≠ k := fun h => hk h.symm
          simp [L, this, hk]
      simp [this]
    · have : ∀ k : Fin (m + 1), L i k =
          (if i = k then 1 else 0) + (if k = 0 then -(M i 0 / M 0 0) else 0) := by
        intro k
        by_cases hk : i = k
        · subst hk; simp [L, hi]
        · simp [L, hk]
      simp only [this, add_mul, Finset.sum_add_distrib, ite_mul, one_mul, zero_mul]
      simp [hi, sub_eq_add_neg]
  rw [← hN, det_succ_column_zero, Finset.sum_eq_single 0]
  · simp only [hLM, if_true, Fin.val_zero, pow_zero, one_mul]
    congr 1
    congr 1
    ext a b
    simp only [Matrix.submatrix_apply, Fin.succAbove_zero]
    rw [hLM, if_neg (Fin.succ_ne_zero a)]
    simp [schur]
  · intro a _ ha
    simp only [hLM, if_neg ha]
    have : M a 0 - M a 0 / M 0 0 * M 0 0 = 0 := by field_simp; ring
    rw [this]; simp
  · simp

end Schur

section Gauss

variable {F : Type u} [Field F] [DecidableEq F]

/-- One counted negation. -/
def negC (a : F) : Counted F := ⟨-a, 1⟩

/-- Search a vector for its first nonzero position, counting one test per position inspected. -/
def findPivot : (n : ℕ) → (Fin n → F) → Counted (Option (Fin n))
  | 0, _ => pure none
  | n + 1, v =>
    if v 0 ≠ 0 then ⟨some 0, 1⟩
    else
      let r := findPivot n (fun i => v i.succ)
      ⟨r.val.map Fin.succ, 1 + r.ops⟩

lemma findPivot_ops : ∀ (n : ℕ) (v : Fin n → F), (findPivot n v).ops ≤ n
  | 0, v => by simp [findPivot]
  | n + 1, v => by
    unfold findPivot
    split_ifs
    · simp
    · have := findPivot_ops n (fun i => v i.succ)
      simp only
      omega

lemma findPivot_spec : ∀ (n : ℕ) (v : Fin n → F),
    (∀ i, (findPivot n v).val = some i → v i ≠ 0) ∧
    ((findPivot n v).val = none → ∀ i, v i = 0)
  | 0, v => by
    refine ⟨fun i => ?_, fun _ i => i.elim0⟩
    simp [findPivot]
  | n + 1, v => by
    unfold findPivot
    split_ifs with h
    · refine ⟨fun i hi => ?_, fun hn => by simp at hn⟩
      simp at hi
      subst hi
      simpa using h
    · have h0 : v 0 = 0 := by simpa using h
      obtain ⟨ih1, ih2⟩ := findPivot_spec n (fun i => v i.succ)
      refine ⟨fun i hi => ?_, fun hn i => ?_⟩
      · simp only [Option.map_eq_some_iff] at hi
        obtain ⟨j, hj, rfl⟩ := hi
        exact ih1 j hj
      · simp only [Option.map_eq_none_iff] at hn
        refine Fin.cases h0 (fun j => ih2 hn j) i

/-- Counted Schur complement of the corner entry. -/
def schurC {m : ℕ} (M : Matrix (Fin (m + 1)) (Fin (m + 1)) F) :
    Counted (Matrix (Fin m) (Fin m) F) :=
  let l : Fin m → Counted F := fun a => divC (M a.succ 0) (M 0 0)
  let e : Fin m → Fin m → Counted F := fun a b => do
    let t ← mulC (l a).val (M 0 b.succ)
    subC (M a.succ b.succ) t
  ⟨Matrix.of fun a b => (e a b).val, ∑ a, (l a).ops + ∑ a, ∑ b, (e a b).ops⟩

lemma schurC_val {m : ℕ} (M : Matrix (Fin (m + 1)) (Fin (m + 1)) F) :
    (schurC M).val = schur M := by
  ext a b
  simp [schurC, schur, divC, mulC, subC]

lemma schurC_ops {m : ℕ} (M : Matrix (Fin (m + 1)) (Fin (m + 1)) F) :
    (schurC M).ops = m + 2 * m * m := by
  simp only [schurC, divC, mulC, subC, Counted.ops_bind, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, smul_eq_mul]
  ring

/-- Determinant by Gaussian elimination: pivot search in the first column, row swap, Schur
complement, recursion on the dimension; a zero first column gives `0`. -/
def detM : (m : ℕ) → Matrix (Fin m) (Fin m) F → Counted F
  | 0, _ => pure 1
  | m + 1, M =>
    let r := findPivot (m + 1) (fun i => M i 0)
    match r.val with
    | none => ⟨0, r.ops⟩
    | some i =>
      let S := schurC (M.submatrix (Equiv.swap 0 i) id)
      let d := detM m S.val
      let t := mulC (M i 0) d.val
      let n : Counted F := if i = 0 then ⟨t.val, 0⟩ else negC t.val
      ⟨n.val, r.ops + S.ops + d.ops + t.ops + n.ops⟩

theorem detM_val : ∀ (m : ℕ) (M : Matrix (Fin m) (Fin m) F), (detM m M).val = M.det
  | 0, M => by simp [detM]
  | m + 1, M => by
    obtain ⟨h1, h2⟩ := findPivot_spec (m + 1) (fun i => M i 0)
    simp only [detM]
    rcases hf : (findPivot (m + 1) fun i => M i 0).val with _ | i
    · simp only
      exact (det_eq_zero_of_column_eq_zero 0 (h2 hf)).symm
    · simp only
      have hpi : M i 0 ≠ 0 := h1 i hf
      have hp : (M.submatrix (Equiv.swap 0 i) id) 0 0 ≠ 0 := by simpa using hpi
      have hd := det_eq_corner_mul_schur _ hp
      rw [det_permute] at hd
      simp only [Matrix.submatrix_apply, id, Equiv.swap_apply_left] at hd
      have hS := detM_val m (schurC (M.submatrix (Equiv.swap 0 i) id)).val
      rw [schurC_val] at hS
      simp only [schurC_val, hS, mulC]
      by_cases hi : i = 0
      · subst hi
        simp at hd
        simp [hd]
      · have hs : Equiv.Perm.sign (Equiv.swap (0 : Fin (m + 1)) i) = -1 := by
          rw [Equiv.Perm.sign_swap (Ne.symm hi)]
        rw [hs] at hd
        simp only [if_neg hi, negC]
        have : M.det = -(M i 0 * (schur (M.submatrix (Equiv.swap 0 i) id)).det) := by
          have := hd
          simp only [Units.val_neg, Units.val_one, neg_mul, one_mul] at this
          linear_combination -this
        rw [this]

theorem detM_ops : ∀ (m : ℕ) (M : Matrix (Fin m) (Fin m) F),
    (detM m M).ops ≤ 4 * m ^ 3 + 4 * m ^ 2 + 4
  | 0, M => by simp [detM]
  | m + 1, M => by
    have hp := findPivot_ops (m + 1) (fun i => M i 0)
    simp only [detM]
    rcases hf : (findPivot (m + 1) fun i => M i 0).val with _ | i
    · simp only
      nlinarith [sq_nonneg m, Nat.zero_le (m ^ 3)]
    · simp only
      have hd := detM_ops m (schurC (M.submatrix (Equiv.swap 0 i) id)).val
      rw [schurC_ops]
      have key : ∀ (b : Prop) [Decidable b] (a : F),
          (if b then (⟨a, 0⟩ : Counted F) else negC a).ops ≤ 1 := by
        intro b _ a; split_ifs <;> simp [negC]
      have := key (i = 0) (M i 0 * (detM m (schurC (M.submatrix (Equiv.swap 0 i) id)).val).val)
      simp only [mulC]
      nlinarith [sq_nonneg m, Nat.zero_le (m ^ 3), Nat.zero_le (m * m)]

end Gauss

end U01LA
