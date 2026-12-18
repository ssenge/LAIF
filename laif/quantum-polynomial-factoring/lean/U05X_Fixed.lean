import Mathlib
import U05X_Conv

/-!
# The cost of one call of the splitting recursion

The preparatory step of one call (the powers `X^{q^u} mod h`, `u ∈ S ∪ T`) is charged by the count of
modular compositions of the preparatory step (`U05W.compCount`, source: [2, Lemma 4.2]) together with one power
computation. The interval product is charged by its number of ring operations times the cost of one ring
operation, as in `U05W.Prop2Cost`, followed by the gcd and the division. The cost of a call is the sum.
-/

namespace U05X
open U05C2

section
variable (P : Prims) {α β : ℝ} {prep : ℕ → ℕ → ℝ} (D : DivisorData α β prep)

/-- The preparatory step of one call at degree `d`: `compCount S + compCount T` modular compositions and one
power computation (the form of `U05W.Lemma42Cost` with equality). -/
noncomputable def prepFixed (t d : ℕ) (L : ℝ) : ℝ :=
  ((U05W.compCount (toWL (D.S t)) + U05W.compCount (toWL (D.T t)) : ℕ) : ℝ) * P.Cmc d L + P.Cfrob d 1 L

/-- The interval product with the diagonal left out, `ops` ring operations of cost `Cmul d` each, followed by the
gcd and the division. -/
noncomputable def nodeFixed (t d : ℕ) (L : ℝ) : ℝ :=
  (P.Rops (sizeProg D t) + 4 * sizeProg D t + 4) * P.Cmul d L + 2 * P.Cmul d L

/-- The cost of one call of the splitting recursion with the accounting of the extraction by the interval product with the diagonal left out. -/
noncomputable def callCostFixed (t d : ℕ) (L : ℝ) : ℝ := prepFixed P D t d L + nodeFixed P D t d L

variable {P}

theorem bitB_ge {t : ℕ} : (t : ℝ) ^ (α + D.η1 t) ≤ (bitB D t : ℝ) := by
  unfold bitB
  push_cast
  set M := (t : ℝ) ^ (α + D.η1 t) with hM
  have hM0 : 0 ≤ M := Real.rpow_nonneg (Nat.cast_nonneg _) _
  have hl : Real.log 2 < 1 := by have := Real.log_two_lt_d9; linarith
  have hl0 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h1 : M ≤ M / Real.log 2 := by
    rw [le_div_iff₀ hl0]; nlinarith
  have h2 := Nat.le_ceil (M / Real.log 2)
  linarith

theorem numProg_pos {t : ℕ} (ht : D.t0 ≤ t) : 1 ≤ numProg D t := by
  unfold numProg
  by_contra hc
  have hS : (D.S t).length = 0 := by omega
  have hnil : D.S t = [] := List.length_eq_zero_iff.1 hS
  have := (D.pos t ht).1 0 (by simp [hnil, sumsetL])
  omega

theorem compCount_sum_le {t : ℕ} (ht : D.t0 ≤ t) :
    ((U05W.compCount (toWL (D.S t)) + U05W.compCount (toWL (D.T t)) : ℕ) : ℝ) ≤
      (numProg D t : ℝ) * (4 * (bitB D t : ℝ) + 3) + 2 * (sizeProg D t : ℝ) := by
  have hM0 : 0 ≤ (t : ℝ) ^ (α + D.η1 t) := Real.rpow_nonneg (Nat.cast_nonneg _) _
  have hsh := D.shape t ht
  have hS1 : ∀ p ∈ D.S t, 1 ≤ p.2.2 := fun p hp => (hsh p (List.mem_append_left _ hp)).2
  have hT1 : ∀ p ∈ D.T t, 1 ≤ p.2.2 := fun p hp => (hsh p (List.mem_append_right _ hp)).2
  have hsz := D.size t ht
  have c1 := U05W.compCount_le (toWL (D.S t)) hM0 (toWL_bound _ hS1 hsz.1)
  have c2 := U05W.compCount_le (toWL (D.T t)) hM0 (toWL_bound _ hT1 hsz.2)
  rw [toWL_length, setSize_toWL _ hS1] at c1
  rw [toWL_length, setSize_toWL _ hT1] at c2
  have hb := bitB_ge D (t := t)
  unfold numProg sizeProg
  push_cast
  nlinarith [Nat.cast_nonneg (α := ℝ) (D.S t).length, Nat.cast_nonneg (α := ℝ) (D.T t).length]

theorem callCostFixed_le {t n d : ℕ} {L : ℝ} (U : UData P) (ht : D.t0 ≤ t) (hd1 : 1 ≤ d) (hdn : d ≤ n)
    (hL : 2 ≤ L) (hn : 1 ≤ n) (hRops : 0 ≤ P.Rops (sizeProg D t)) :
    callCostFixed P D t d L ≤
      4 * (d * callU U (numProg D t) (bitB D t) (sizeProg D t) (P.Rops (sizeProg D t)) n L) := by
  unfold callCostFixed prepFixed nodeFixed callU
  obtain ⟨hmc0, hmc⟩ := U.mc n d L hd1 hdn hL
  obtain ⟨hmul0, hmul⟩ := U.mul n d L hd1 hdn hL
  obtain ⟨hfr0, hfr⟩ := U.fr n d 1 L hd1 hdn hL
  have hA := U.b_ar.nonneg hn hL
  have hF := U.b_fr.nonneg hn hL
  have hc1 : (1 : ℝ) ≤ numProg D t := by exact_mod_cast numProg_pos D ht
  have hb1 : (1 : ℝ) ≤ bitB D t := by exact_mod_cast bitB_pos D t
  have hN0 : (0 : ℝ) ≤ sizeProg D t := Nat.cast_nonneg _
  have hd0 : (0 : ℝ) ≤ d := Nat.cast_nonneg _
  have hcc := compCount_sum_le D ht
  have hcc0 : (0 : ℝ) ≤ ((U05W.compCount (toWL (D.S t)) + U05W.compCount (toWL (D.T t)) : ℕ) : ℝ) :=
    Nat.cast_nonneg _
  set c : ℝ := (numProg D t : ℝ)
  set b : ℝ := (bitB D t : ℝ)
  set N : ℝ := (sizeProg D t : ℝ)
  set R := P.Rops (sizeProg D t)
  have h1 : ((U05W.compCount (toWL (D.S t)) + U05W.compCount (toWL (D.T t)) : ℕ) : ℝ) * P.Cmc d L ≤
      (c * (4 * b + 3) + 2 * N) * (d * U.Uar n L) :=
    mul_le_mul hcc hmc hmc0 (by positivity)
  have h2 : P.Cfrob d 1 L ≤ 2 * (d * U.Ufr n L) := by
    have : P.Cfrob d 1 L ≤ d * U.Ufr n L * (((1 : ℕ) : ℝ) + 1) := hfr
    simp at this; linarith
  have h3 : (R + 4 * N + 4) * P.Cmul d L ≤ (R + 4 * N + 4) * (d * U.Uar n L) :=
    mul_le_mul_of_nonneg_left hmul (by positivity)
  have h4 : 2 * P.Cmul d L ≤ 2 * (d * U.Uar n L) := by linarith
  have e1 : (c * (4 * b + 3) + 2 * N) ≤ 4 * (2 * c * b + 2 * c * N) := by nlinarith
  have e2 : (c * (4 * b + 3) + 2 * N) * (d * U.Uar n L) ≤ 4 * (2 * c * b + 2 * c * N) * (d * U.Uar n L) :=
    mul_le_mul_of_nonneg_right e1 (by positivity)
  have e3 : 2 * (d * U.Ufr n L) ≤ 4 * (2 * c * U.Ufr n L * (b + 1)) * d := by
    have : 1 ≤ c * (b + 1) := by nlinarith
    nlinarith [mul_nonneg hd0 hF, mul_le_mul_of_nonneg_left this (mul_nonneg hd0 hF)]
  nlinarith [h1, h2, h3, h4, e2, e3, mul_nonneg hd0 hA, mul_nonneg hd0 hF]

end
end U05X
