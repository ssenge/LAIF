import Mathlib
import U05M3_Defs
import U05X_Content
import U05Q2_Main

/-!
# The divisor hypothesis at the boundary `alpha + 2 beta = 1`

`D(1, 0)` and `D(alpha, 0)` for `alpha ≥ 1` hold, with the data `S t = {t! + 1}`, `T t = {1}`.
They give the exponent `3/2` in Corollary 2, which is no improvement; the case `D(1/3, 1/3)` is not covered.
-/

universe u

namespace U05M3
open Filter Topology U05C2

/-- `D(alpha, 0)` for every `alpha ≥ 1`: `S t = {t! + 1}`, `T t = {1}`. Every `e ≤ t` divides `t!`, and
`t! + 1 ≤ exp (t ^ (1 + eta1 t)) ≤ exp (t ^ (alpha + eta1 t))`. The case `D(1/3, 1/3)` is not covered. -/
theorem divisorHyp_of_one_le {α : ℝ} (h : 1 ≤ α) : DivisorHyp α 0 (fun _ _ => 0) := by
  refine ⟨{
    η1 := eta1, η2 := fun _ => 0, η3 := fun _ => 0, η4 := fun _ => 0, t0 := 3,
    S := fun t => [(t.factorial + 1, 1, 1)], T := fun _ => [(1, 1, 1)],
    tend1 := tendsto_eta1, tend2 := tendsto_const_nhds, tend3 := tendsto_const_nhds,
    tend4 := tendsto_const_nhds, pos := ?_, cover := ?_, size := ?_, count := ?_, shape := ?_,
    lens := ?_, compute := ?_ }⟩
  · intro t ht
    refine ⟨fun s hs => ?_, fun s hs => ?_⟩ <;> simp [sumsetL, Prog] at hs <;> subst hs <;> simp [Nat.factorial_pos]
  · intro t ht e he1 het
    refine ⟨t.factorial + 1, by simp [sumsetL, Prog], 1, by simp [sumsetL, Prog], ?_, ?_⟩
    · have := Nat.factorial_pos t; omega
    · push_cast; simp only [add_sub_cancel_right]; exact_mod_cast Nat.dvd_factorial he1 het
  · intro t ht
    have ht1 : (1 : ℝ) ≤ t := by exact_mod_cast (by omega : 1 ≤ t)
    refine ⟨fun s hs => ?_, fun s hs => ?_⟩
    · simp [sumsetL, Prog] at hs; subst hs
      refine (factorial_succ_le_exp_eta1 t ht).trans (Real.exp_le_exp.2 ?_)
      exact Real.rpow_le_rpow_of_exponent_le ht1 (by linarith)
    · simp [sumsetL, Prog] at hs; subst hs
      simp only [Nat.cast_one]
      rw [Real.one_le_exp_iff]; positivity
  · intro t ht; simp [Real.rpow_zero]
  · intro t ht p hp; simp at hp; rcases hp with rfl | rfl <;> simp
  · intro t ht; simp [sumsetL, Prog, lenProd]
  · intro t n ht htn; simp

/-- `D(1, 0)` holds, with `S t = {t! + 1}`, `T t = {1}`. -/
theorem divisorHyp_one_zero : DivisorHyp 1 0 (fun _ _ => 0) := divisorHyp_of_one_le le_rfl

/-- Non-vacuity: at `t = 3` every `e` in `[1, 3]` divides `3! + 1 - 1 = 6`, and the two sumsets are `{7}`
and `{1}`. -/
theorem nonvacuity_t3 :
    (∀ e : ℕ, 1 ≤ e → e ≤ 3 → ∃ s ∈ sumsetL [((3 : ℕ).factorial + 1, 1, 1)],
      ∃ s' ∈ sumsetL [(1, 1, 1)], s ≠ s' ∧ (e : ℤ) ∣ (s : ℤ) - (s' : ℤ)) ∧
    (7 : ℝ) ≤ Real.exp ((3 : ℝ) ^ (1 + eta1 3)) := by
  refine ⟨fun e he1 he3 => ?_, ?_⟩
  · refine ⟨7, by simp [sumsetL, Prog, Nat.factorial], 1, by simp [sumsetL, Prog], by norm_num, ?_⟩
    interval_cases e <;> norm_num
  · have := factorial_succ_le_exp_eta1 3 le_rfl
    norm_num [Nat.factorial] at this
    exact this

/-- Failing case: with `S t = {t! + 2}` and `T t = {1}` the cover clause fails at `e = 2` for `t ≥ 2`. -/
theorem cover_fails_shifted (t : ℕ) (ht : 2 ≤ t) :
    ¬ ∃ s ∈ sumsetL [(t.factorial + 2, 1, 1)], ∃ s' ∈ sumsetL [(1, 1, 1)], s ≠ s' ∧
      ((2 : ℕ) : ℤ) ∣ (s : ℤ) - (s' : ℤ) := by
  rintro ⟨s, hs, s', hs', -, hd⟩
  simp [sumsetL, Prog] at hs hs'
  subst hs; subst hs'
  have h2 : 2 ∣ t.factorial := Nat.dvd_factorial (by norm_num) ht
  obtain ⟨k, hk⟩ := h2
  rw [hk] at hd
  push_cast at hd
  omega

/-- `D(alpha, 0)` fails for `alpha < 1/2`. -/
theorem not_divisorHyp_below_half {α : ℝ} (h : α < 1 / 2) (prep : ℕ → ℕ → ℝ) : ¬ DivisorHyp α 0 prep :=
  U05Q2.not_divisorHyp_of_lt (by linarith) prep

/-- **Corollary 2 at the boundary `(1, 0)`**: exponent `3/2`. -/
theorem corollary2_one_zero (c7 : ℕ) :
    ∃ (D : DivisorData 1 0 (fun _ _ => 0)) (n0 : ℕ) (ε : ℕ → ℝ) (C0 : ℕ),
      (∀ n, 0 ≤ ε n) ∧ Tendsto ε atTop (𝓝 0) ∧
      ∀ (K : Type u) [Field K] [Fintype K] [DecidableEq K] (n : ℕ), 2 ≤ n →
        ∀ run : Run K n (tpar (max (1 : ℝ) 0) n) (GC D (max (1 : ℝ) 0) n) c7,
          algCost P0 D n0 c7 n (Real.logb 2 (Fintype.card K) + 2) run ≤
            (n : ℝ) ^ (1 + max (1 : ℝ) 0 / (1 + max (1 : ℝ) 0) + ε n) *
              (Real.logb 2 (Fintype.card K) + 2) ^ C0 :=
  corollary2 (by norm_num) le_rfl P0 cited_zero divisorHyp_one_zero c7

/-- The exponent at `(1, 0)` is `3/2`. -/
theorem exponent_one_zero : (1 : ℝ) + max (1 : ℝ) 0 / (1 + max (1 : ℝ) 0) = 3 / 2 := by
  rw [max_eq_left (by norm_num)]; norm_num

/-- Wired instances at `(1, 0)` for the zero cost and for the linear cost. -/
theorem wired_one_zero :
    U05X.DivisorTimeWired.{0} 1 0 (fun _ _ => 0) P0 3 ∧
    U05X.DivisorTimeWired.{0} 1 0 (fun _ _ => 0) U05X.P1 3 :=
  ⟨U05X.corollary2_wired (by norm_num) le_rfl P0 cited_zero divisorHyp_one_zero 3,
   U05X.corollary2_wired (by norm_num) le_rfl U05X.P1 U05X.cited_P1 divisorHyp_one_zero 3⟩

/-- Boundary statement: `1 + 2 * 0 = 1`, `D(1, 0)` holds and `D(1/3, 1/4)` fails for every `prep`. -/
theorem divisorHyp_boundary (prep : ℕ → ℕ → ℝ) :
    (1 : ℝ) + 2 * 0 = 1 ∧ DivisorHyp 1 0 (fun _ _ => 0) ∧ ¬ DivisorHyp (1 / 3) (1 / 4) prep :=
  ⟨by norm_num, divisorHyp_one_zero, U05Q2.not_divisorHyp_third_quarter prep⟩

end U05M3
