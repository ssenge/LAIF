import Mathlib
import CycF
import U12Q4_Chain
import U12Q4_Trunc

/-! # Tail of the Gaussian sample and the truncation threshold -/

open Matrix Finset

namespace U12Q4

open Classical

variable {Ω : Type*} [Fintype Ω]

lemma Wts.pr_union_le (P : Wts Ω) (A B : Ω → Prop) :
    P.pr (fun ω => A ω ∨ B ω) ≤ P.pr A + P.pr B := by
  have hpt : ∀ ω, ind (fun ω => A ω ∨ B ω) ω ≤ ind A ω + ind B ω := by
    intro ω
    have := ind_nonneg A ω; have := ind_nonneg B ω
    by_cases hA : A ω
    · have : ind (fun ω => A ω ∨ B ω) ω = 1 := by simp [ind, hA]
      have : ind A ω = 1 := by simp [ind, hA]
      linarith
    · by_cases hB : B ω
      · have : ind (fun ω => A ω ∨ B ω) ω = 1 := by simp [ind, hB]
        have : ind B ω = 1 := by simp [ind, hB]
        linarith
      · have : ind (fun ω => A ω ∨ B ω) ω = 0 := by simp [ind, hA, hB]
        linarith
  have := P.ex_mono hpt
  rwa [P.ex_add] at this

/-- Markov's inequality for `exp(π f / 2)`. -/
theorem markov_tail (P : Wts Ω) (f : Ω → ℝ) (T : ℝ) :
    P.pr (fun ω => T < f ω) ≤
      Real.exp (-(Real.pi * T / 2)) * P.ex (fun ω => Real.exp (Real.pi * f ω / 2)) := by
  rw [← P.ex_const_mul]
  refine P.ex_mono fun ω => ?_
  by_cases h : T < f ω
  · have e : ind (fun ω => T < f ω) ω = 1 := by simp [ind, h]
    rw [e, ← Real.exp_add]
    apply Real.one_le_exp
    nlinarith [Real.pi_pos]
  · have e : ind (fun ω => T < f ω) ω = 0 := by simp [ind, h]
    rw [e]; positivity

/-- Fact 2.3(c) of the lattice paper, in the form used for the truncation: the Gaussian sample
`X ∈ R^d` (here `d = m n`, and `f = ‖X‖_F²`) satisfies `E exp(π ‖X‖²/2) ≤ 2^{d/2}`. -/
def Fact23cHyp (P : Wts Ω) (f : Ω → ℝ) (d : ℕ) : Prop :=
  P.ex (fun ω => Real.exp (Real.pi * f ω / 2)) ≤ (2 : ℝ) ^ ((d : ℝ) / 2)

/-- `Pr[E] ≤ 2 · 2^{mn/2} e^{-π T/2}` for `E = (‖X‖_F² > T or ‖X'‖_F² > T)`, both samples having
the tail bound of Fact 2.3(c). -/
theorem prE_le (P : Wts Ω) (f f' : Ω → ℝ) (d : ℕ) (T : ℝ) (h : Fact23cHyp P f d)
    (h' : Fact23cHyp P f' d) :
    P.pr (fun ω => T < f ω ∨ T < f' ω) ≤
      2 * (2 : ℝ) ^ ((d : ℝ) / 2) * Real.exp (-(Real.pi * T / 2)) := by
  have h1 := markov_tail P f T
  have h2 := markov_tail P f' T
  have hex := Real.exp_pos (-(Real.pi * T / 2))
  have h3 := mul_le_mul_of_nonneg_left h hex.le
  have h4 := mul_le_mul_of_nonneg_left h' hex.le
  have := P.pr_union_le (fun ω => T < f ω) (fun ω => T < f' ω)
  nlinarith

/-- The explicit threshold: for `0 < ρ ≤ 1`, `d ≥ 1` and `T ≥ d + ln(1/ρ)`,
`2 · 2^{d/2} e^{-π T/2} ≤ ρ`. -/
theorem tail_numeric {ρ T : ℝ} {d : ℕ} (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) (hd : 1 ≤ d)
    (hT : (d : ℝ) + Real.log (1 / ρ) ≤ T) :
    2 * (2 : ℝ) ^ ((d : ℝ) / 2) * Real.exp (-(Real.pi * T / 2)) ≤ ρ := by
  have hd' : (1 : ℝ) ≤ d := by exact_mod_cast hd
  set L := Real.log (1 / ρ) with hL
  have hL0 : 0 ≤ L := Real.log_nonneg (by rw [le_div_iff₀ hρ]; linarith)
  have hexpL : Real.exp (-L) = ρ := by
    rw [hL, Real.exp_neg, Real.exp_log (by positivity)]; field_simp
  have hpi : (3 : ℝ) < Real.pi := Real.pi_gt_three
  have hlog2 : Real.log 2 < 0.7 := by
    have := Real.log_two_lt_d9; linarith
  have h2pow : (2 : ℝ) ^ ((d : ℝ) / 2) ≤ Real.exp (0.35 * d) := by
    rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
    apply Real.exp_le_exp.2
    nlinarith
  have hexpT : Real.exp (-(Real.pi * T / 2)) ≤ Real.exp (-(3 / 2 * d) - L) := by
    apply Real.exp_le_exp.2
    nlinarith [Real.pi_pos]
  have hp1 : (2 : ℝ) ^ ((d : ℝ) / 2) * Real.exp (-(Real.pi * T / 2)) ≤
      Real.exp (0.35 * d) * Real.exp (-(3 / 2 * d) - L) :=
    mul_le_mul h2pow hexpT (Real.exp_pos _).le (Real.exp_pos _).le
  have hc : Real.exp (0.35 * d) * Real.exp (-(3 / 2 * d) - L) = Real.exp (-(1.15 * d)) * ρ := by
    rw [← Real.exp_add, ← hexpL, ← Real.exp_add]; congr 1; ring
  have hsmall : 2 * Real.exp (-(1.15 * d)) ≤ 1 := by
    have h1 : Real.exp (-(1.15 * d)) ≤ Real.exp (-(1 : ℝ)) := Real.exp_le_exp.2 (by nlinarith)
    have h2 : (2 : ℝ) ≤ Real.exp 1 := by
      have := Real.add_one_le_exp (1 : ℝ); linarith
    have h3 : Real.exp (-(1 : ℝ)) * Real.exp 1 = 1 := by rw [← Real.exp_add]; simp
    nlinarith [Real.exp_pos (-(1 : ℝ)), Real.exp_pos 1]
  calc 2 * (2 : ℝ) ^ ((d : ℝ) / 2) * Real.exp (-(Real.pi * T / 2))
      = 2 * ((2 : ℝ) ^ ((d : ℝ) / 2) * Real.exp (-(Real.pi * T / 2))) := by ring
    _ ≤ 2 * (Real.exp (-(1.15 * d)) * ρ) := by rw [← hc]; linarith
    _ = (2 * Real.exp (-(1.15 * d))) * ρ := by ring
    _ ≤ 1 * ρ := mul_le_mul_of_nonneg_right hsmall hρ.le
    _ = ρ := one_mul ρ

end U12Q4
