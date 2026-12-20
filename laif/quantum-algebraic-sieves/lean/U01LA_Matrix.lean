import Mathlib

namespace U01LA

universe u

open Matrix

/-! ### Walks with interior vertices in a subset, as matrix powers -/

section Walk

variable {V F : Type*} [Fintype V] [DecidableEq V] [CommSemiring F]

open Classical in
/-- Weighted count of walks `w 0 = u, ..., w (k+1) = v` with exactly `k` interior positions,
all of which lie in `X1`; the weight is the product of the `k+1` step weights. -/
noncomputable def walkSum (x : V → V → F) (X1 : Finset V) (k : ℕ) (u v : V) : F :=
  ∑ w : Fin (k + 2) → V,
    if w 0 = u ∧ w (Fin.last (k + 1)) = v ∧ ∀ i : Fin (k + 2), 0 < i.val → i.val ≤ k → w i ∈ X1
    then ∏ i : Fin (k + 1), x (w i.castSucc) (w i.succ) else 0

lemma walkSum_succ (x : V → V → F) (X1 : Finset V) (k : ℕ) (u v : V) :
    walkSum x X1 (k + 1) u v = ∑ b ∈ X1, x u b * walkSum x X1 k b v := by
  classical
  unfold walkSum
  rw [← (Fin.consEquiv fun _ : Fin (k + 3) => V).sum_comp, Fintype.sum_prod_type]
  have key : ∀ (a : V) (w : Fin (k + 2) → V),
      (if (Fin.cons a w : Fin (k + 3) → V) 0 = u ∧ (Fin.cons a w : Fin (k + 3) → V) (Fin.last (k + 2)) = v ∧
        ∀ i : Fin (k + 3), 0 < i.val → i.val ≤ k + 1 → (Fin.cons a w : Fin (k + 3) → V) i ∈ X1
        then ∏ i : Fin (k + 2), x ((Fin.cons a w : Fin (k + 3) → V) i.castSucc)
          ((Fin.cons a w : Fin (k + 3) → V) i.succ) else 0)
      = if a = u then (if (w (Fin.last (k + 1)) = v ∧ ∀ j : Fin (k + 2), j.val ≤ k → w j ∈ X1)
          then x u (w 0) * ∏ i : Fin (k + 1), x (w i.castSucc) (w i.succ) else 0) else 0 := by
    intro a w
    have h1 : (∀ i : Fin (k + 3), 0 < i.val → i.val ≤ k + 1 →
        (Fin.cons a w : Fin (k + 3) → V) i ∈ X1) ↔ ∀ j : Fin (k + 2), j.val ≤ k → w j ∈ X1 := by
      rw [Fin.forall_fin_succ]
      simp
    by_cases ha : a = u
    · subst ha
      simp only [Fin.cons_zero, true_and, if_true]
      have : (Fin.cons a w : Fin (k + 3) → V) (Fin.last (k + 2)) = w (Fin.last (k + 1)) := by
        rw [← Fin.succ_last]; simp
      simp only [this, h1]
      rw [Fin.prod_univ_succ]
      simp
    · simp [ha]
  have hc : ∀ (a : V) (w : Fin (k + 2) → V),
      (Fin.consEquiv fun _ : Fin (k + 3) => V) (a, w) = Fin.cons a w := fun _ _ => rfl
  simp only [hc, key]
  rw [Finset.sum_comm]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, if_true]
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun w _ => ?_
  by_cases h : w (Fin.last (k + 1)) = v ∧ ∀ j : Fin (k + 2), j.val ≤ k → w j ∈ X1
  · have h0 : w 0 ∈ X1 := h.2 0 (Nat.zero_le _)
    rw [if_pos h, Finset.sum_eq_single (w 0)]
    · rw [if_pos ⟨rfl, h.1, fun i _ hi => h.2 i hi⟩]
    · intro b _ hb
      rw [if_neg (fun hh => hb hh.1.symm), mul_zero]
    · intro hn; exact absurd h0 hn
  · rw [if_neg h]
    refine (Finset.sum_eq_zero fun b hbX => ?_).symm
    rw [if_neg, mul_zero]
    rintro ⟨hb, h1, h2⟩
    apply h
    refine ⟨h1, fun j hj => ?_⟩
    rcases Nat.eq_zero_or_pos j.val with h3 | h3
    · have : j = 0 := Fin.ext h3
      subst this
      rw [hb]; exact hbX
    · exact h2 j h3 hj

lemma walkSum_zero (x : V → V → F) (X1 : Finset V) (u v : V) :
    walkSum x X1 0 u v = x u v := by
  classical
  unfold walkSum
  rw [← (finTwoArrowEquiv V).symm.sum_comp, Fintype.sum_prod_type]
  simp only [finTwoArrowEquiv, Fin.forall_fin_succ]
  simp [ite_and]

/-- The step matrix restricted to `X1`. -/
def stepA (x : V → V → F) (X1 : Finset V) : Matrix X1 X1 F := fun a b => x a b

/-- The step matrix from `V` into `X1`. -/
def stepB (x : V → V → F) (X1 : Finset V) : Matrix V X1 F := fun u b => x u b

/-- The step matrix from `X1` out to `V`. -/
def stepC (x : V → V → F) (X1 : Finset V) : Matrix X1 V F := fun b v => x b v

lemma walkSum_succ_matrix (x : V → V → F) (X1 : Finset V) (k : ℕ) (u v : V) :
    walkSum x X1 (k + 1) u v = ∑ b : X1, x u b * ((stepA x X1) ^ k * stepC x X1) b v := by
  induction k generalizing u with
  | zero =>
    rw [walkSum_succ, ← Finset.sum_coe_sort]
    simp [walkSum_zero, stepC]
  | succ k ih =>
    rw [walkSum_succ, ← Finset.sum_coe_sort]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [ih, pow_succ', Matrix.mul_assoc, Matrix.mul_apply]
    simp [stepA]

/-- Walks with `k ≥ 1` interior positions in `X1` are the entries of `B * A^(k-1) * C`. -/
theorem walkSum_eq_matrix (x : V → V → F) (X1 : Finset V) (k : ℕ) (hk : 1 ≤ k) (u v : V) :
    walkSum x X1 k u v =
      (stepB x X1 * (stepA x X1) ^ (k - 1) * stepC x X1) u v := by
  obtain ⟨k, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  rw [walkSum_succ_matrix, Matrix.mul_assoc, Matrix.mul_apply]
  simp [stepB]

end Walk

/-! ### Counted field operations -/

/-- A value together with the number of field operations spent to compute it. -/
structure Counted (α : Type u) where
  val : α
  ops : ℕ

namespace Counted

instance : Monad Counted where
  pure a := ⟨a, 0⟩
  bind c f := ⟨(f c.val).val, c.ops + (f c.val).ops⟩

@[simp] lemma val_pure {α : Type u} (a : α) : (pure a : Counted α).val = a := rfl
@[simp] lemma ops_pure {α : Type u} (a : α) : (pure a : Counted α).ops = 0 := rfl
@[simp] lemma val_bind {α β : Type u} (c : Counted α) (f : α → Counted β) :
    (c >>= f).val = (f c.val).val := rfl
@[simp] lemma ops_bind {α β : Type u} (c : Counted α) (f : α → Counted β) :
    (c >>= f).ops = c.ops + (f c.val).ops := rfl

end Counted

section Counting

variable {F : Type u} [Field F]

/-- One counted addition. -/
def addC (a b : F) : Counted F := ⟨a + b, 1⟩
/-- One counted subtraction. -/
def subC (a b : F) : Counted F := ⟨a - b, 1⟩
/-- One counted multiplication. -/
def mulC (a b : F) : Counted F := ⟨a * b, 1⟩
/-- One counted division. -/
def divC (a b : F) : Counted F := ⟨a / b, 1⟩

/-- Counted inner product of two vectors of length `n`. -/
def dotC : (n : ℕ) → (Fin n → F) → (Fin n → F) → Counted F
  | 0, _, _ => pure 0
  | n + 1, u, v => do
    let t ← mulC (u 0) (v 0)
    let r ← dotC n (fun i => u i.succ) (fun i => v i.succ)
    addC t r

lemma dotC_val : ∀ (n : ℕ) (u v : Fin n → F), (dotC n u v).val = ∑ i, u i * v i
  | 0, u, v => by simp [dotC]
  | n + 1, u, v => by
    simp only [dotC, Counted.val_bind, addC, mulC, Fin.sum_univ_succ]
    rw [dotC_val n]

lemma dotC_ops : ∀ (n : ℕ) (u v : Fin n → F), (dotC n u v).ops = 2 * n
  | 0, u, v => by simp [dotC]
  | n + 1, u, v => by
    simp only [dotC, Counted.ops_bind, addC, mulC]
    rw [dotC_ops n]
    omega

/-- Counted product of two square matrices, entry by entry through inner products. -/
def mulM {m : ℕ} (A B : Matrix (Fin m) (Fin m) F) : Counted (Matrix (Fin m) (Fin m) F) :=
  ⟨Matrix.of fun i j => (dotC m (A i) (fun k => B k j)).val,
   ∑ i : Fin m, ∑ j : Fin m, (dotC m (A i) (fun k => B k j)).ops⟩

theorem mulM_val {m : ℕ} (A B : Matrix (Fin m) (Fin m) F) : (mulM A B).val = A * B := by
  ext i j
  simp [mulM, dotC_val, Matrix.mul_apply]

theorem mulM_ops {m : ℕ} (A B : Matrix (Fin m) (Fin m) F) : (mulM A B).ops ≤ 2 * m ^ 3 := by
  simp only [mulM, dotC_ops, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  nlinarith [le_refl (m * (m * (2 * m)))]

/-- Counted matrix power by repeated multiplication. -/
def powM {m : ℕ} (A : Matrix (Fin m) (Fin m) F) : ℕ → Counted (Matrix (Fin m) (Fin m) F)
  | 0 => pure 1
  | k + 1 => do
    let P ← powM A k
    mulM A P

theorem powM_val {m : ℕ} (A : Matrix (Fin m) (Fin m) F) :
    ∀ k, (powM A k).val = A ^ k
  | 0 => by simp [powM]
  | k + 1 => by
    simp only [powM, Counted.val_bind, mulM_val, powM_val A k, pow_succ']

theorem powM_ops {m : ℕ} (A : Matrix (Fin m) (Fin m) F) :
    ∀ k, (powM A k).ops ≤ 2 * k * m ^ 3
  | 0 => by simp [powM]
  | k + 1 => by
    simp only [powM, Counted.ops_bind]
    have h1 := powM_ops A k
    have h2 := mulM_ops A (powM A k).val
    nlinarith

end Counting

end U01LA
