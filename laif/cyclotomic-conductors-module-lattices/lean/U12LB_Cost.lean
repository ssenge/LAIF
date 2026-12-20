import CycM
import CycG
import CycB
import CycE

/-!
# Splitting the cost predicate into steps and bit length

The predicate `CycM.BCost` is the conjunction of a bound on the number of steps and a bound on the bit length of
the output.  The steps bound follows from the family specification after enlarging the constant.
-/

namespace U12LB
open CycG

/-- Bound on the number of steps: at most `2^{2 C log₂² m*} β^C`. -/
def BCostSteps (C n k r β steps : ℕ) : Prop :=
  (steps : ℝ) ≤ (2 : ℝ) ^ (2 * (C : ℝ) * (Real.logb 2 (CycB.mStar C n k r)) ^ 2) * (β : ℝ) ^ (C : ℝ)

/-- Bound on the bit length of the output: at most `(m* β)^C`. -/
def BCostBits (C n k r β bits : ℕ) : Prop :=
  (bits : ℝ) ≤ ((CycB.mStar C n k r : ℝ) * β) ^ (C : ℝ)

theorem bcost_iff (C n k r β steps bits : ℕ) :
    CycM.BCost C n k r β steps bits ↔ BCostSteps C n k r β steps ∧ BCostBits C n k r β bits :=
  Iff.rfl

/-- m* is monotone in the constant (for n >= 1). -/
theorem mStar_mono_C {C C' : ℕ} (h : C ≤ C') (n k r : ℕ) (hn : 1 ≤ n) :
    CycB.mStar C n k r ≤ CycB.mStar C' n k r := by
  unfold CycB.mStar
  apply Nat.mul_le_mul
  · apply Nat.pow_le_pow_right (by omega)
    exact Nat.mul_le_mul_right _ h
  · apply Nat.pow_le_pow_right (by omega)
    exact Nat.mul_le_mul_right _ h

/-- The steps part of BCost from the family specification: with C' = max C (4*C1). -/
theorem bcostSteps_of_family (Tw : ℕ → ℕ → Tower) (C C1 : ℕ) (hC : 1 ≤ C) (hC1 : 1 ≤ C1)
    (hF : CycM.FamilyThm3 Tw C C1) (c k : ℕ) (hc : 3 ≤ c)
    (x : (Tw c k).Inst (CycM.levels c + 1)) (β : ℕ) (hβ : 1 ≤ β)
    (hx : (Tw c k).Sz (CycM.levels c + 1) x ≤ β) :
    BCostSteps (max C (4 * C1)) c.totient k (CycE.bigP c) β ((Tw c k).solve (CycM.levels c + 1) x).2 := by
  have hn : 1 ≤ c.totient := Nat.totient_pos.2 (by omega)
  have h := (CycM.thm3a_steps Tw C C1 hC hC1 hF c k hc x β hβ hx).2.2
  unfold BCostSteps
  refine h.trans ?_
  have hm : 1 ≤ CycB.mStar C c.totient k (CycE.bigP c) := CycM.mStar_pos _ _ _ _ hn
  have hmm : CycB.mStar C c.totient k (CycE.bigP c) ≤
      CycB.mStar (max C (4 * C1)) c.totient k (CycE.bigP c) :=
    mStar_mono_C (le_max_left _ _) _ _ _ hn
  have hL0 : 0 ≤ Real.logb 2 (CycB.mStar C c.totient k (CycE.bigP c)) :=
    Real.logb_nonneg (by norm_num) (by exact_mod_cast hm)
  have hL : Real.logb 2 (CycB.mStar C c.totient k (CycE.bigP c)) ≤
      Real.logb 2 (CycB.mStar (max C (4 * C1)) c.totient k (CycE.bigP c)) :=
    Real.logb_le_logb_of_le (by norm_num) (by exact_mod_cast hm) (by exact_mod_cast hmm)
  have hCC : (4 * (C1 : ℝ)) ≤ ((max C (4 * C1) : ℕ) : ℝ) := by
    exact_mod_cast le_max_right C (4 * C1)
  have hβ' : (1 : ℝ) ≤ β := by exact_mod_cast hβ
  have hβ0 : (0 : ℝ) ≤ β := by positivity
  apply mul_le_mul
  · apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    have h1 : (Real.logb 2 (CycB.mStar C c.totient k (CycE.bigP c))) ^ 2 ≤
        (Real.logb 2 (CycB.mStar (max C (4 * C1)) c.totient k (CycE.bigP c))) ^ 2 :=
      pow_le_pow_left₀ hL0 hL 2
    calc 2 * (4 * (C1 : ℝ)) * (Real.logb 2 (CycB.mStar C c.totient k (CycE.bigP c))) ^ 2
        ≤ 2 * ((max C (4 * C1) : ℕ) : ℝ) *
          (Real.logb 2 (CycB.mStar C c.totient k (CycE.bigP c))) ^ 2 := by
          apply mul_le_mul_of_nonneg_right _ (by positivity); linarith
      _ ≤ _ := mul_le_mul_of_nonneg_left h1 (by positivity)
  · exact Real.rpow_le_rpow_of_exponent_le hβ' hCC
  · positivity
  · positivity

end U12LB
