import Mathlib
/-! The classical modular exponentiation by repeated squaring, at the level of integers. -/
namespace U10C3b

open Finset

/-- Product of the numbers `a i` over the set bits `i < d` of the block `B`. -/
def Pw (a : ℕ → ℕ) (d B : ℕ) : ℕ := ∏ i ∈ range d, if B / 2 ^ i % 2 = 1 then a i else 1

/-- One round: square modulo `N`, multiply by the selected product, reduce modulo `N`. -/
def rnd (N : ℕ) (a : ℕ → ℕ) (d e B : ℕ) : ℕ := ((e * e % N) * Pw a d B) % N

/-- `m` rounds over the blocks of `d` bits of `R`, most significant round first (lowest block first). -/
def clNum (N : ℕ) (a : ℕ → ℕ) (d : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, e, _ => e
  | m + 1, e, R => clNum N a d m (rnd N a d e (R % 2 ^ d)) (R / 2 ^ d)

/-- Exponent of `a i` accumulated by the first `m` blocks of `R`: block 0 has the largest weight. -/
def uvalN (d : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, _, _ => 0
  | m + 1, R, i => ((R % 2 ^ d) / 2 ^ i % 2) * 2 ^ m + uvalN d m (R / 2 ^ d) i

lemma Pw_pow_mul (N : ℕ) (a : ℕ → ℕ) (d B m : ℕ) (u : ℕ → ℕ) :
    (Pw a d B) ^ (2 ^ m) * ∏ i ∈ range d, a i ^ u i
      = ∏ i ∈ range d, a i ^ ((B / 2 ^ i % 2) * 2 ^ m + u i) := by
  unfold Pw
  rw [← Finset.prod_pow, ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro i _
  have h : B / 2 ^ i % 2 < 2 := Nat.mod_lt _ (by norm_num)
  rcases Nat.lt_succ_iff.mp h |>.lt_or_eq with h0 | h1
  · have : B / 2 ^ i % 2 = 0 := by omega
    simp [this]
  · simp [h1, pow_add, pow_mul]

/-- Lemma (correctness of repeated squaring). -/
lemma clNum_modEq (N : ℕ) (a : ℕ → ℕ) (d : ℕ) : ∀ (m e R : ℕ),
    clNum N a d m e R ≡ e ^ (2 ^ m) * ∏ i ∈ range d, a i ^ uvalN d m R i [MOD N] := by
  intro m
  induction m with
  | zero => intro e R; simp only [clNum, uvalN, pow_zero, pow_one]; simp; exact Nat.ModEq.refl _
  | succ m ih =>
    intro e R
    simp only [clNum, uvalN]
    refine (ih _ _).trans ?_
    have h1 : rnd N a d e (R % 2 ^ d) ≡ e * e * Pw a d (R % 2 ^ d) [MOD N] := by
      unfold rnd
      refine (Nat.mod_modEq _ _).trans ?_
      exact (Nat.ModEq.mul_right _ (Nat.mod_modEq _ _))
    have h2 := (h1.pow (2 ^ m)).mul_right (∏ i ∈ range d, a i ^ uvalN d m (R / 2 ^ d) i)
    refine h2.trans ?_
    rw [mul_pow, mul_assoc, Pw_pow_mul N a d (R % 2 ^ d) m, ← pow_two, ← pow_mul, pow_succ]
    rw [mul_comm (2 ^ m) 2]

lemma rnd_lt (N : ℕ) (a : ℕ → ℕ) (d e B : ℕ) (hN : 0 < N) : rnd N a d e B < N :=
  Nat.mod_lt _ hN

lemma clNum_lt (N : ℕ) (a : ℕ → ℕ) (d : ℕ) (hN : 0 < N) : ∀ (m e R : ℕ), e < N → clNum N a d m e R < N := by
  intro m
  induction m with
  | zero => intro e R h; exact h
  | succ m ih => intro e R _; exact ih _ _ (rnd_lt N a d _ _ hN)

/-- The result of the rounds started from `1` is the exponentiated product modulo `N`. -/
theorem clNum_eq (N : ℕ) (a : ℕ → ℕ) (d : ℕ) (hN : 1 < N) (m R : ℕ) :
    clNum N a d m 1 R = (∏ i ∈ range d, a i ^ uvalN d m R i) % N := by
  have h1 := clNum_modEq N a d m 1 R
  have h2 := clNum_lt N a d (by omega) m 1 R hN
  simp only [one_pow, one_mul] at h1
  unfold Nat.ModEq at h1
  rw [← h1, Nat.mod_eq_of_lt h2]

end U10C3b
