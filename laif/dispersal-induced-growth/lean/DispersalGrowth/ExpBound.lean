import Mathlib

/-!
# Exponentials of Metzler matrices and the route bound

Positivity, support and column sums of the exponential of a Metzler matrix, and the bound
`exp (s (diag r + m L)) j i ≤ exp (s u) * exp (s m L) j i` when every patch on a route from `i` to `j` has
rate at most `u`. The proof writes the exponential as `e^{-c}` times the series of the nonnegative matrix
`A + c I` and compares the walk sums term by term.
Matrices are indexed `M j i` = "to j, from i".
-/

namespace DispersalGrowth

open Matrix

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Off-diagonal entries are nonnegative. -/
def IsMetzler (L : Matrix n n ℝ) : Prop := ∀ j i, j ≠ i → 0 ≤ L j i

/-- `Reach L i j`: patch `j` can be reached from patch `i` along edges `p → q` with `p ≠ q` and `0 < L q p`
(every patch reaches itself). -/
def Reach (L : Matrix n n ℝ) : n → n → Prop := Relation.ReflTransGen (fun p q => p ≠ q ∧ 0 < L q p)

/-! ### Series for the matrix exponential -/

/-- The `(j, i)` entry of the exponential is the sum of the entries of the exponential series. -/
theorem hasSum_exp_apply (B : Matrix n n ℝ) (j i : n) :
    HasSum (fun k : ℕ => ((k.factorial : ℝ)⁻¹) * (B ^ k) j i) (NormedSpace.exp B j i) := by
  let _ := Matrix.linftyOpNormedRing (n := n) (α := ℝ)
  let _ := Matrix.linftyOpNormedAlgebra (n := n) (R := ℝ) (α := ℝ)
  have h := NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) B
  have h2 := (Pi.hasSum.mp h) j
  have h3 := (Pi.hasSum.mp h2) i
  exact h3

/-- A constant diagonal matrix commutes with every matrix. -/
theorem commute_diag_const (A : Matrix n n ℝ) (c : ℝ) :
    Commute A (Matrix.diagonal (fun _ => c)) := by
  rw [← Matrix.smul_one_eq_diagonal]
  exact (Commute.one_right A).smul_right c

/-- The exponential of a sum of commuting matrices. -/
theorem exp_add_of_commute' {X Y : Matrix n n ℝ} (h : Commute X Y) :
    NormedSpace.exp (X + Y) = NormedSpace.exp X * NormedSpace.exp Y := by
  let _ := Matrix.linftyOpNormedRing (n := n) (α := ℝ)
  let _ := Matrix.linftyOpNormedAlgebra (n := n) (R := ℝ) (α := ℝ)
  let _ : NormedAlgebra ℚ (Matrix n n ℝ) := NormedAlgebra.restrictScalars ℚ ℝ _
  exact NormedSpace.exp_add_of_commute h

/-- Shifting the generator by a scalar multiple of the identity rescales the exponential. -/
theorem exp_shift (A : Matrix n n ℝ) (c : ℝ) :
    NormedSpace.exp A = Real.exp (-c) • NormedSpace.exp (A + Matrix.diagonal (fun _ => c)) := by
  have hc := commute_diag_const (A + Matrix.diagonal (fun _ => c)) (-c)
  have : A = (A + Matrix.diagonal (fun _ => c)) + Matrix.diagonal (fun _ => -c) := by
    ext j i; by_cases h : j = i <;> simp [Matrix.diagonal_apply, h]
  conv_lhs => rw [this]
  rw [exp_add_of_commute' hc, Matrix.exp_diagonal]
  have h2 : ∀ x : ℝ, NormedSpace.exp x = Real.exp x := fun x => congrFun Real.exp_eq_exp_ℝ.symm x
  ext j i
  by_cases h : j = i <;> simp [Matrix.mul_apply, Matrix.diagonal_apply, h, h2, mul_comm]

theorem exp_shift_apply (A : Matrix n n ℝ) (c : ℝ) (j i : n) :
    NormedSpace.exp A j i
      = Real.exp (-c) * (NormedSpace.exp (A + Matrix.diagonal (fun _ => c)) : Matrix n n ℝ) j i := by
  have := congrFun (congrFun (exp_shift A c) j) i
  simpa using this

/-! ### Nonnegative matrices -/

theorem pow_entry_nonneg {B : Matrix n n ℝ} (hB : ∀ j i, 0 ≤ B j i) (k : ℕ) (j i : n) :
    0 ≤ (B ^ k) j i := by
  induction k generalizing j with
  | zero => rw [pow_zero, Matrix.one_apply]; split_ifs <;> norm_num
  | succ k ih =>
    rw [pow_succ', Matrix.mul_apply]
    exact Finset.sum_nonneg fun l _ => mul_nonneg (hB _ _) (ih _)

/-- A common lower bound for the diagonal after a shift. -/
noncomputable def shiftC (A : Matrix n n ℝ) : ℝ := ∑ k, |A k k|

theorem shiftC_nonneg (A : Matrix n n ℝ) : 0 ≤ shiftC A :=
  Finset.sum_nonneg fun _ _ => abs_nonneg _

theorem diag_shift (A : Matrix n n ℝ) (i : n) : 0 ≤ A i i + shiftC A := by
  have h1 : |A i i| ≤ shiftC A :=
    Finset.single_le_sum (f := fun k => |A k k|) (fun _ _ => abs_nonneg _) (Finset.mem_univ i)
  have h2 := neg_abs_le (A i i)
  linarith

theorem shift_nonneg {A : Matrix n n ℝ} (hA : IsMetzler A) {c : ℝ} (hc : ∀ i, 0 ≤ A i i + c)
    (j i : n) : 0 ≤ ((A + Matrix.diagonal (fun _ => c) : Matrix n n ℝ)) j i := by
  by_cases h : j = i
  · subst h; simpa using hc j
  · simpa [Matrix.diagonal_apply, h] using hA j i h

/-- Entries of powers of a nonnegative matrix are positive exactly along walks in the graph. -/
theorem reach_of_pow_pos {L B : Matrix n n ℝ} (hB : ∀ j i, 0 ≤ B j i)
    (hoff : ∀ p q, p ≠ q → 0 < B q p → 0 < L q p) {k : ℕ} {i j : n}
    (h : 0 < (B ^ k) j i) : Reach L i j := by
  induction k generalizing j with
  | zero =>
    rw [pow_zero, Matrix.one_apply] at h
    split_ifs at h with hji
    · subst hji; exact Relation.ReflTransGen.refl
    · exact absurd h (lt_irrefl _)
  | succ k ih =>
    rw [pow_succ', Matrix.mul_apply] at h
    obtain ⟨l, -, hl⟩ : ∃ l ∈ Finset.univ, 0 < B j l * (B ^ k) l i := by
      by_contra hno
      push_neg at hno
      exact absurd (Finset.sum_nonpos hno) (not_le.mpr h)
    have hBl : 0 < B j l := lt_of_le_of_ne (hB _ _) (fun h0 => by rw [← h0] at hl; simp at hl)
    have hk : 0 < (B ^ k) l i :=
      lt_of_le_of_ne (pow_entry_nonneg hB _ _ _) (fun h0 => by rw [← h0] at hl; simp at hl)
    have hr := ih hk
    by_cases hlj : l = j
    · subst hlj; exact hr
    · exact hr.tail ⟨hlj, hoff l j hlj hBl⟩

theorem pow_pos_of_reach {L B : Matrix n n ℝ} (hB : ∀ j i, 0 ≤ B j i)
    (hoff : ∀ p q, p ≠ q → 0 < L q p → 0 < B q p) {i j : n}
    (h : Reach L i j) : ∃ k, 0 < (B ^ k) j i := by
  induction h with
  | refl => exact ⟨0, by simp⟩
  | tail _ hbc ih =>
    obtain ⟨k, hk⟩ := ih
    refine ⟨k + 1, ?_⟩
    rw [pow_succ', Matrix.mul_apply]
    exact Finset.sum_pos' (fun l _ => mul_nonneg (hB _ _) (pow_entry_nonneg hB _ _ _))
      ⟨_, Finset.mem_univ _, mul_pos (hoff _ _ hbc.1 hbc.2) hk⟩

theorem pow_eq_zero_of_not_reach {L B : Matrix n n ℝ} (hB : ∀ j i, 0 ≤ B j i)
    (hoff : ∀ p q, p ≠ q → 0 < B q p → 0 < L q p) {i j : n} (h : ¬ Reach L i j) (k : ℕ) :
    (B ^ k) j i = 0 :=
  le_antisymm (not_lt.mp fun hp => h (reach_of_pow_pos hB hoff hp)) (pow_entry_nonneg hB _ _ _)

/-! ### Support of the exponential -/

theorem diag_shift_apply_ne {A : Matrix n n ℝ} {c : ℝ} {p q : n} (h : q ≠ p) :
    (A + Matrix.diagonal (fun _ => c) : Matrix n n ℝ) q p = A q p := by
  simp [Matrix.diagonal_apply, h]

/-- Sign: the exponential of a Metzler matrix is nonnegative. -/
theorem exp_nonneg_of_metzler {A : Matrix n n ℝ} (hA : IsMetzler A) (j i : n) :
    0 ≤ NormedSpace.exp A j i := by
  rw [exp_shift_apply A (shiftC A) j i]
  refine mul_nonneg (Real.exp_pos _).le ?_
  exact HasSum.nonneg (fun k => mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))
    (pow_entry_nonneg (shift_nonneg hA (diag_shift A)) k j i))
    (hasSum_exp_apply (A + Matrix.diagonal (fun _ => shiftC A)) j i)

/-- Support: the entry `(j, i)` is positive exactly when `i` reaches `j`. -/
theorem exp_pos_iff_reach {A : Matrix n n ℝ} (hA : IsMetzler A) (j i : n) :
    0 < NormedSpace.exp A j i ↔ Reach A i j := by
  set B : Matrix n n ℝ := A + Matrix.diagonal (fun _ => shiftC A) with hBdef
  have hB : ∀ j i, 0 ≤ B j i := shift_nonneg hA (diag_shift A)
  have hs := hasSum_exp_apply B j i
  rw [exp_shift_apply A (shiftC A) j i, ← hBdef]
  rw [mul_pos_iff_of_pos_left (Real.exp_pos _)]
  constructor
  · intro hpos
    by_contra hr
    have hz : ∀ k : ℕ, ((k.factorial : ℝ)⁻¹) * (B ^ k) j i = 0 := by
      intro k
      rw [pow_eq_zero_of_not_reach hB (fun p q hpq hpos => by
        rwa [hBdef, diag_shift_apply_ne hpq.symm] at hpos) hr k, mul_zero]
    have h0 : NormedSpace.exp B j i = 0 :=
      hs.unique (by simpa [hz] using (hasSum_zero : HasSum (fun _ : ℕ => (0 : ℝ)) 0))
    exact absurd hpos (by rw [h0]; exact lt_irrefl _)
  · intro hr
    obtain ⟨k, hk⟩ := pow_pos_of_reach hB (fun p q hpq hpos => by
      rw [hBdef, diag_shift_apply_ne hpq.symm]; exact hpos) hr
    have := le_hasSum hs k (fun k' _ => mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))
      (pow_entry_nonneg hB k' j i))
    exact lt_of_lt_of_le (mul_pos (inv_pos.mpr (Nat.cast_pos.mpr (Nat.factorial_pos k))) hk) this

theorem colsum_pow {L : Matrix n n ℝ} (hcol : ∀ i, ∑ j, L j i = 0) (k : ℕ) (i : n) :
    ∑ j, (L ^ k) j i = if k = 0 then 1 else 0 := by
  induction k with
  | zero => simp [Matrix.one_apply]
  | succ k ih =>
    rw [pow_succ']
    simp only [Matrix.mul_apply]
    rw [Finset.sum_comm]
    simp [← Finset.sum_mul, hcol]

/-- Zero column sums of the generator give a column-stochastic exponential. -/
theorem exp_col_sum {L : Matrix n n ℝ} (hcol : ∀ i, ∑ j, L j i = 0) (i : n) :
    ∑ j, NormedSpace.exp L j i = 1 := by
  have hs : HasSum (fun k : ℕ => ∑ j, ((k.factorial : ℝ)⁻¹) * (L ^ k) j i)
      (∑ j, NormedSpace.exp L j i) :=
    hasSum_sum fun j _ => hasSum_exp_apply L j i
  have hz : (fun k : ℕ => ∑ j, ((k.factorial : ℝ)⁻¹) * (L ^ k) j i)
      = fun k => if k = 0 then (1 : ℝ) else 0 := by
    funext k
    rw [← Finset.mul_sum, colsum_pow hcol]
    split_ifs with hk <;> simp [hk]
  rw [hz] at hs
  exact hs.unique (hasSum_ite_eq 0 (1 : ℝ))

/-! ### Season exponentials along routes -/

theorem season_apply_ne (L : Matrix n n ℝ) (r : n → ℝ) (m s : ℝ) {p q : n} (h : q ≠ p) :
    (s • (Matrix.diagonal r + m • L) : Matrix n n ℝ) q p = s * m * L q p := by
  simp [Matrix.diagonal_apply, h, mul_assoc]

theorem season_metzler {L : Matrix n n ℝ} (hL : IsMetzler L) (r : n → ℝ) {m s : ℝ} (hm : 0 < m)
    (hs : 0 ≤ s) : IsMetzler (s • (Matrix.diagonal r + m • L)) := by
  intro j i h
  rw [season_apply_ne L r m s h]
  exact mul_nonneg (mul_nonneg hs hm.le) (hL j i h)

theorem season_pos {L : Matrix n n ℝ} (r : n → ℝ) {m s : ℝ} (hm : 0 < m) (hs : 0 ≤ s) {p q : n}
    (h : q ≠ p) (hpos : 0 < (s • (Matrix.diagonal r + m • L) : Matrix n n ℝ) q p) : 0 < L q p := by
  rw [season_apply_ne L r m s h] at hpos
  by_contra hneg
  push_neg at hneg
  have : s * m * L q p ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hs hm.le) hneg
  linarith

/-- If `i` does not reach `j` in the graph of `L`, the season exponential has entry zero. -/
theorem exp_entry_eq_zero {L : Matrix n n ℝ} (hL : IsMetzler L) (r : n → ℝ) {m s : ℝ} (hm : 0 < m)
    (hs : 0 ≤ s) {i j : n} (h : ¬ Reach L i j) :
    NormedSpace.exp (s • (Matrix.diagonal r + m • L)) j i = 0 := by
  have hC := season_metzler hL r hm hs
  refine le_antisymm (not_lt.mp fun hp => h ?_) (exp_nonneg_of_metzler hC j i)
  have hsub : ∀ {a b : n}, Reach (s • (Matrix.diagonal r + m • L)) a b → Reach L a b := by
    intro a b hr
    unfold Reach at hr ⊢
    induction hr with
    | refl => exact Relation.ReflTransGen.refl
    | tail _ hbc ih => exact ih.tail ⟨hbc.1, season_pos r hm hs hbc.1.symm hbc.2⟩
  exact hsub ((exp_pos_iff_reach hC j i).mp hp)

/-- Entrywise comparison of the shifted powers along routes. -/
theorem pow_entry_le {L C D : Matrix n n ℝ} (hL : IsMetzler L) {i j : n} {c : ℝ}
    (hC : ∀ p l, 0 ≤ (C + Matrix.diagonal (fun _ => c) : Matrix n n ℝ) p l)
    (hD : ∀ p l, 0 ≤ (D + Matrix.diagonal (fun _ => c) : Matrix n n ℝ) p l)
    (hCD : ∀ p l, p ≠ l → C p l = D p l)
    (hC0 : ∀ p l, p ≠ l → L p l = 0 → C p l = 0)
    (hCpos : ∀ p l, p ≠ l → 0 < C p l → 0 < L p l)
    (hdiag : ∀ p, Reach L i p → Reach L p j → C p p ≤ D p p) (k : ℕ) :
    ∀ p, Reach L i p → Reach L p j →
      ((C + Matrix.diagonal (fun _ => c) : Matrix n n ℝ) ^ k) p i
        ≤ ((D + Matrix.diagonal (fun _ => c) : Matrix n n ℝ) ^ k) p i := by
  induction k with
  | zero => intros; simp
  | succ k ih =>
    intro p hip hpj
    rw [pow_succ', pow_succ', Matrix.mul_apply, Matrix.mul_apply]
    refine Finset.sum_le_sum fun l _ => ?_
    by_cases hil : Reach L i l
    · by_cases hlj : Reach L l j
      · have h1 : (C + Matrix.diagonal (fun _ => c) : Matrix n n ℝ) p l
            ≤ (D + Matrix.diagonal (fun _ => c) : Matrix n n ℝ) p l := by
          by_cases hpl : p = l
          · subst hpl
            have := hdiag p hip hpj
            simp only [Matrix.add_apply, Matrix.diagonal_apply_eq]
            linarith
          · rw [diag_shift_apply_ne hpl, diag_shift_apply_ne hpl]
            exact (hCD p l hpl).le
        exact mul_le_mul h1 (ih l hil hlj) (pow_entry_nonneg hC _ _ _) (hD _ _)
      · have hpl : p ≠ l := fun h => hlj (h ▸ hpj)
        have hL0 : L p l = 0 := by
          by_contra hne
          have hpos : 0 < L p l := lt_of_le_of_ne (hL p l hpl) (Ne.symm hne)
          exact hlj (Relation.ReflTransGen.head ⟨hpl.symm, hpos⟩ hpj)
        have hc0 := hC0 p l hpl hL0
        have hd0 := (hCD p l hpl).symm.trans hc0
        rw [diag_shift_apply_ne hpl, diag_shift_apply_ne hpl, hc0, hd0]
        simp
    · have hz1 := pow_eq_zero_of_not_reach hC (L := L) (fun p' q hpq hpos => by
        rw [diag_shift_apply_ne hpq.symm] at hpos; exact hCpos q p' hpq.symm hpos) hil k
      have hz2 := pow_eq_zero_of_not_reach hD (L := L) (fun p' q hpq hpos => by
        rw [diag_shift_apply_ne hpq.symm] at hpos
        exact hCpos q p' hpq.symm (by rw [hCD q p' hpq.symm]; exact hpos)) hil k
      rw [hz1, hz2]
      simp

theorem exp_entry_le_aux {L C D : Matrix n n ℝ} (hL : IsMetzler L) (hCm : IsMetzler C)
    (hDm : IsMetzler D) {i j : n}
    (hCD : ∀ p l, p ≠ l → C p l = D p l)
    (hC0 : ∀ p l, p ≠ l → L p l = 0 → C p l = 0)
    (hCpos : ∀ p l, p ≠ l → 0 < C p l → 0 < L p l)
    (hdiag : ∀ p, Reach L i p → Reach L p j → C p p ≤ D p p) (hij : Reach L i j) :
    NormedSpace.exp C j i ≤ NormedSpace.exp D j i := by
  set c : ℝ := shiftC C + shiftC D with hc
  have hCc : ∀ p, 0 ≤ C p p + c := fun p => by
    have := diag_shift C p; have := shiftC_nonneg D; linarith
  have hDc : ∀ p, 0 ≤ D p p + c := fun p => by
    have := diag_shift D p; have := shiftC_nonneg C; linarith
  have hC := shift_nonneg hCm hCc
  have hD := shift_nonneg hDm hDc
  rw [exp_shift_apply C c j i, exp_shift_apply D c j i]
  refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
  refine hasSum_le (fun k => ?_) (hasSum_exp_apply _ j i) (hasSum_exp_apply _ j i)
  exact mul_le_mul_of_nonneg_left
    (pow_entry_le hL hC hD hCD hC0 hCpos hdiag k j hij Relation.ReflTransGen.refl)
    (inv_nonneg.mpr (Nat.cast_nonneg _))

/-- Entry bound: if every patch `l` on a route `i ⇝ l ⇝ j` has rate `r l ≤ u`, then
`exp (s (diag r + m L)) j i ≤ exp (s u) * exp (s m L) j i`. If `i` does not reach `j`, both sides are zero. -/
theorem exp_entry_le {L : Matrix n n ℝ} (hL : IsMetzler L) (r : n → ℝ) {m s : ℝ} (hm : 0 < m) (hs : 0 ≤ s)
    {i j : n} {u : ℝ} (hu : ∀ l, Reach L i l → Reach L l j → r l ≤ u) :
    NormedSpace.exp (s • (Matrix.diagonal r + m • L)) j i
      ≤ Real.exp (s * u) * NormedSpace.exp ((s * m) • L) j i := by
  have hsmL : IsMetzler ((s * m) • L) := fun a b h => by
    simp only [Matrix.smul_apply, smul_eq_mul]
    exact mul_nonneg (mul_nonneg hs hm.le) (hL a b h)
  by_cases hij : Reach L i j
  · have hDexp : NormedSpace.exp (Matrix.diagonal (fun _ => s * u) + (s * m) • L : Matrix n n ℝ)
        = Matrix.diagonal (fun _ => Real.exp (s * u)) * NormedSpace.exp ((s * m) • L) := by
      rw [exp_add_of_commute' (commute_diag_const _ _).symm, Matrix.exp_diagonal]
      congr 2
      funext x
      simp [congrFun Real.exp_eq_exp_ℝ.symm]
    have hDm : IsMetzler (Matrix.diagonal (fun _ => s * u) + (s * m) • L : Matrix n n ℝ) :=
      fun a b h => by
        simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.diagonal_apply_ne _ h,
          zero_add]
        exact mul_nonneg (mul_nonneg hs hm.le) (hL a b h)
    have key := exp_entry_le_aux (L := L)
      (C := s • (Matrix.diagonal r + m • L))
      (D := Matrix.diagonal (fun _ => s * u) + (s * m) • L) hL (season_metzler hL r hm hs) hDm
      (i := i) (j := j)
      (fun p l hpl => by
        rw [season_apply_ne L r m s hpl]
        simp [Matrix.diagonal_apply_ne _ hpl])
      (fun p l hpl h0 => by rw [season_apply_ne L r m s hpl, h0, mul_zero])
      (fun p l hpl hpos => season_pos r hm hs hpl hpos)
      (fun p hip hpj => by
        have := hu p hip hpj
        simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.diagonal_apply_eq, smul_eq_mul]
        nlinarith [mul_le_mul_of_nonneg_left this hs])
      hij
    rw [hDexp] at key
    simpa [Matrix.diagonal_mul] using key
  · rw [exp_entry_eq_zero hL r hm hs hij]
    exact mul_nonneg (Real.exp_pos _).le (exp_nonneg_of_metzler hsmL j i)

/-! ### Non-vacuity -/

/-- Two patches, one edge `0 → 1`, zero column sums. -/
def L2 : Matrix (Fin 2) (Fin 2) ℝ := !![-1, 0; 1, 0]

theorem L2_metzler : IsMetzler L2 := by
  intro j i h
  fin_cases j <;> fin_cases i <;> simp [L2] at h ⊢

/-- Patch `1` reaches only itself. -/
theorem L2_reach_one {l : Fin 2} (h : Reach L2 1 l) : l = 1 := by
  induction h with
  | refl => rfl
  | @tail b c _ hbc ih =>
    subst ih
    obtain ⟨hne, hpos⟩ := hbc
    fin_cases c <;> simp [L2] at hne hpos ⊢

theorem L2_not_reach : ¬ Reach L2 1 0 := fun h => by
  have := L2_reach_one h
  exact absurd this (by decide)

/-- A concrete instance of Entry bound: patch `0` lies off the route `1 ⇝ 1` and has rate `5`,
larger than the route bound `u = 0`, so the bound is strictly better than the one with `max r`. -/
theorem exp_entry_le_instance {m s : ℝ} (hm : 0 < m) (hs : 0 ≤ s) :
    NormedSpace.exp (s • (Matrix.diagonal ![(5 : ℝ), 0] + m • L2)) 1 1
      ≤ Real.exp (s * 0) * NormedSpace.exp ((s * m) • L2) 1 1 ∧ (0 : ℝ) < ![(5 : ℝ), 0] 0 := by
  refine ⟨exp_entry_le L2_metzler ![(5 : ℝ), 0] hm hs (i := 1) (j := 1) (u := 0) ?_, by simp⟩
  intro l hl _
  have := L2_reach_one hl
  subst this
  simp

/-- A concrete instance with `Reach` false and entry zero. -/
theorem exp_entry_zero_instance {m s : ℝ} (hm : 0 < m) (hs : 0 ≤ s) :
    ¬ Reach L2 1 0 ∧ NormedSpace.exp (s • (Matrix.diagonal ![(5 : ℝ), 0] + m • L2)) 0 1 = 0 :=
  ⟨L2_not_reach, exp_entry_eq_zero L2_metzler _ hm hs L2_not_reach⟩

end DispersalGrowth
