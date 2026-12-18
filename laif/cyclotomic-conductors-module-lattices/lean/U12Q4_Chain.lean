import Mathlib

/-! # Arithmetic chain of the subspace avoidance inequality

A finite weighted model for the randomness (nonnegative weights of total mass one) is used for
expectations and probabilities.  The two inputs from the theory of Gaussians on lattices enter as
named hypotheses (`Lemma56Hyp`, `LargeWidthsHyp`).  All other steps are proved.
-/

open Finset

namespace U12Q4

open Classical

/-- A finite probability space: nonnegative weights of total mass one. -/
structure Wts (Ω : Type*) [Fintype Ω] where
  w : Ω → ℝ
  nonneg : ∀ ω, 0 ≤ w ω
  sum_one : ∑ ω, w ω = 1

variable {Ω : Type*} [Fintype Ω]

/-- Expectation of a real function. -/
noncomputable def Wts.ex (P : Wts Ω) (f : Ω → ℝ) : ℝ := ∑ ω, P.w ω * f ω

/-- Indicator of an event. -/
noncomputable def ind (A : Ω → Prop) (ω : Ω) : ℝ := if A ω then 1 else 0

/-- Probability of an event. -/
noncomputable def Wts.pr (P : Wts Ω) (A : Ω → Prop) : ℝ := P.ex (ind A)

lemma Wts.ex_mono (P : Wts Ω) {f g : Ω → ℝ} (h : ∀ ω, f ω ≤ g ω) : P.ex f ≤ P.ex g :=
  Finset.sum_le_sum fun ω _ => mul_le_mul_of_nonneg_left (h ω) (P.nonneg ω)

lemma Wts.ex_add (P : Wts Ω) (f g : Ω → ℝ) : P.ex (fun ω => f ω + g ω) = P.ex f + P.ex g := by
  unfold Wts.ex; simp [mul_add, Finset.sum_add_distrib]

lemma Wts.ex_const_mul (P : Wts Ω) (c : ℝ) (f : Ω → ℝ) : P.ex (fun ω => c * f ω) = c * P.ex f := by
  unfold Wts.ex; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun ω _ => by ring

lemma Wts.ex_sub (P : Wts Ω) (f g : Ω → ℝ) : P.ex (fun ω => f ω - g ω) = P.ex f - P.ex g := by
  unfold Wts.ex; simp [mul_sub, Finset.sum_sub_distrib]

lemma Wts.ex_nonneg (P : Wts Ω) {f : Ω → ℝ} (h : ∀ ω, 0 ≤ f ω) : 0 ≤ P.ex f :=
  Finset.sum_nonneg fun ω _ => mul_nonneg (P.nonneg ω) (h ω)

lemma Wts.ex_const (P : Wts Ω) (c : ℝ) : P.ex (fun _ => c) = c := by
  unfold Wts.ex; rw [← Finset.sum_mul, P.sum_one, one_mul]

lemma ind_nonneg (A : Ω → Prop) (ω : Ω) : 0 ≤ ind A ω := by unfold ind; split_ifs <;> norm_num

lemma ind_le_one (A : Ω → Prop) (ω : Ω) : ind A ω ≤ 1 := by unfold ind; split_ifs <;> norm_num

lemma Wts.pr_nonneg (P : Wts Ω) (A : Ω → Prop) : 0 ≤ P.pr A := P.ex_nonneg (ind_nonneg A)

lemma Wts.pr_le_one (P : Wts Ω) (A : Ω → Prop) : P.pr A ≤ 1 := by
  have := P.ex_mono (f := ind A) (g := fun _ => 1) (ind_le_one A)
  rwa [P.ex_const] at this

lemma Wts.pr_mono (P : Wts Ω) {A B : Ω → Prop} (h : ∀ ω, A ω → B ω) : P.pr A ≤ P.pr B :=
  P.ex_mono fun ω => by
    by_cases hA : A ω
    · simp [ind, hA, h ω hA]
    · have := ind_nonneg B ω
      simpa [ind, hA] using this

/-! ## The real-number chain -/

/-- The chain of (Subspace avoidance), in numbers: `Q = Pr[χ = 1, ‖u‖ > bs]`, `F = F(s)`,
`Fp = F(s₊)`, `trE = tr E[R]`, `pS` the probability that a vector outside `S` is returned. -/
theorem chain_numbers {Q F Fp δ trE pS : ℝ} (hQ : 0 ≤ Q) (hF : 0 ≤ F)
    (htr : 4 / 5 * (2 * Real.pi * Q - F) + 1 / 2 * (Fp - F) ≤ trE)
    (hpS : 1 / 2 * (28 / 100 * F - Q) ≤ pS) (hFp : 99 / 100 * δ ≤ Fp) :
    1 / 2 * Fp + (8 / 5 * Real.pi - 5) * Q + (14 / 10 - 13 / 10) * F ≤ trE + 10 * pS ∧
    1 / 2 * Fp ≤ trE + 10 * pS ∧ 495 / 1000 * δ ≤ trE + 10 * pS := by
  have hpi : (3.14 : ℝ) < Real.pi := Real.pi_gt_d2
  have h1 : 1 / 2 * Fp + (8 / 5 * Real.pi - 5) * Q + (14 / 10 - 13 / 10) * F ≤ trE + 10 * pS := by
    nlinarith
  have h2 : 1 / 2 * Fp ≤ trE + 10 * pS := by
    have : 0 ≤ (8 / 5 * Real.pi - 5) * Q := mul_nonneg (by linarith) hQ
    nlinarith
  exact ⟨h1, h2, by linarith⟩

/-- Trace of the matrix for `b = 0`, lower bound in expectation:
`E[tr0] ≥ 1.6 (2 π Q - F)` when the trace is `≥ -1.6` on `χ` and `≥ 1.6 (2π - 1)` on the event
`big ⊆ χ`, and `0` off `χ`. -/
theorem trace_expect_lower (P : Wts Ω) (chi big : Ω → Prop) (hb : ∀ ω, big ω → chi ω)
    (tr0 : Ω → ℝ) (h1 : ∀ ω, -(8 / 5) * ind chi ω ≤ tr0 ω)
    (h2 : ∀ ω, big ω → 8 / 5 * (2 * Real.pi - 1) ≤ tr0 ω) :
    8 / 5 * (2 * Real.pi * P.pr big - P.pr chi) ≤ P.ex tr0 := by
  have hpt : ∀ ω, 8 / 5 * (2 * Real.pi * ind big ω - ind chi ω) ≤ tr0 ω := by
    intro ω
    by_cases hB : big ω
    · have hc : chi ω := hb ω hB
      have := h2 ω hB
      simp only [ind, hB, hc, if_true]; linarith
    · have := h1 ω
      have e : ind big ω = 0 := by simp [ind, hB]
      rw [e]; linarith
  have := P.ex_mono hpt
  have e : P.ex (fun ω => 8 / 5 * (2 * Real.pi * ind big ω - ind chi ω))
      = 8 / 5 * (2 * Real.pi * P.pr big - P.pr chi) := by
    rw [P.ex_const_mul, P.ex_sub, P.ex_const_mul]; rfl
  linarith

/-- With `b` uniform and the conditional expectation of the trace for `b = 1` equal to
`F(s₊) - F(s)` (the derivative step), `tr E[R] = (E[tr0] + (Fp - F))/2`; hence the first
inequality of the chain. -/
theorem trace_chain (P : Wts Ω) (chi big : Ω → Prop) (hb : ∀ ω, big ω → chi ω)
    (tr0 : Ω → ℝ) (h1 : ∀ ω, -(8 / 5) * ind chi ω ≤ tr0 ω)
    (h2 : ∀ ω, big ω → 8 / 5 * (2 * Real.pi - 1) ≤ tr0 ω) {Fp trE : ℝ}
    (hE : trE = (P.ex tr0 + (Fp - P.pr chi)) / 2) :
    4 / 5 * (2 * Real.pi * P.pr big - P.pr chi) + 1 / 2 * (Fp - P.pr chi) ≤ trE := by
  have := trace_expect_lower P chi big hb tr0 h1 h2
  rw [hE]; linarith

/-- Lemma 5.6 of the lattice paper in the form in which it is applied: the answers are indexed by
`ans : Ω → Z`; for every answer `z`, `Pr[A and Xz ∈ S] ≤ 0.72 Pr[A]` for the event
`A = (χ = 1, answer = z)`, where `inS` is the event `Xz ∈ S`, for a subspace `S` not containing
the span of `N` (the lattice `N ⊗ Z^m` has `ρ_{√2}(N* \ {0}) ≤ 0.009` by (7.1)). -/
def Lemma56Hyp {Z : Type*} (P : Wts Ω) (chi inS : Ω → Prop) (ans : Ω → Z) : Prop :=
  ∀ z : Z, P.pr (fun ω => chi ω ∧ ans ω = z ∧ inS ω) ≤ 72 / 100 * P.pr (fun ω => chi ω ∧ ans ω = z)

/-- Summation over the answers. -/
theorem lemma56_sum {Z : Type*} [Fintype Z] (P : Wts Ω) (chi inS : Ω → Prop) (ans : Ω → Z)
    (h : Lemma56Hyp P chi inS ans) :
    P.pr (fun ω => chi ω ∧ inS ω) ≤ 72 / 100 * P.pr chi := by
  have key : ∀ A : Ω → Prop, P.pr A = ∑ z : Z, P.pr (fun ω => A ω ∧ ans ω = z) := by
    intro A
    have e : ∀ ω, ind A ω = ∑ z : Z, ind (fun ω => A ω ∧ ans ω = z) ω := by
      intro ω
      unfold ind
      by_cases hA : A ω
      · simp [hA]
      · simp [hA]
    unfold Wts.pr Wts.ex
    simp_rw [e, Finset.mul_sum]
    exact Finset.sum_comm
  have key2 : ∀ B : Ω → Prop, P.pr (fun ω => chi ω ∧ B ω) =
      ∑ z : Z, P.pr (fun ω => chi ω ∧ ans ω = z ∧ B ω) := by
    intro B
    rw [key]
    refine Finset.sum_congr rfl fun z _ => ?_
    congr 1; funext ω; ext; tauto
  rw [key2 inS, key chi, Finset.mul_sum]
  refine Finset.sum_le_sum fun z _ => ?_
  have := h z
  have e : P.pr (fun ω => chi ω ∧ ans ω = z) = P.pr (fun ω => chi ω ∧ ans ω = z) := rfl
  exact this

/-- The probability that a vector outside `S` is returned: at `b = 0` (probability `1/2`) when
`χ = 1`, `‖u‖ ≤ bs` and `Xz ∉ S`. Lower bound `pS ≥ (0.28 F - Q)/2`. -/
theorem pS_lower (P : Wts Ω) (chi big inS : Ω → Prop) (hb : ∀ ω, big ω → chi ω) {pS : ℝ}
    (hp : pS = 1 / 2 * P.pr (fun ω => chi ω ∧ ¬ big ω ∧ ¬ inS ω))
    (hav : P.pr (fun ω => chi ω ∧ inS ω) ≤ 72 / 100 * P.pr chi) :
    1 / 2 * (28 / 100 * P.pr chi - P.pr big) ≤ pS := by
  have hpt : ∀ ω, ind chi ω ≤ ind (fun ω => chi ω ∧ inS ω) ω + ind big ω +
      ind (fun ω => chi ω ∧ ¬ big ω ∧ ¬ inS ω) ω := by
    intro ω
    by_cases hc : chi ω
    · by_cases hB : big ω
      · have := ind_nonneg (fun ω => chi ω ∧ inS ω) ω
        have := ind_nonneg (fun ω => chi ω ∧ ¬ big ω ∧ ¬ inS ω) ω
        simp only [ind, hc, hB, if_true] at *; linarith
      · by_cases hS : inS ω
        · have := ind_nonneg big ω
          have := ind_nonneg (fun ω => chi ω ∧ ¬ big ω ∧ ¬ inS ω) ω
          simp only [ind, hc, hB, hS, true_and, if_true, if_false] at *; linarith
        · have := ind_nonneg big ω
          have := ind_nonneg (fun ω => chi ω ∧ inS ω) ω
          simp only [ind, hc, hB, hS, true_and, not_false_eq_true, if_true, if_false] at *; linarith
    · have := ind_nonneg (fun ω => chi ω ∧ inS ω) ω
      have := ind_nonneg big ω
      have := ind_nonneg (fun ω => chi ω ∧ ¬ big ω ∧ ¬ inS ω) ω
      simp only [ind, hc, if_false] at *; linarith
  have := P.ex_mono hpt
  rw [P.ex_add, P.ex_add] at this
  have h' : P.pr chi ≤ P.pr (fun ω => chi ω ∧ inS ω) + P.pr big +
      P.pr (fun ω => chi ω ∧ ¬ big ω ∧ ¬ inS ω) := this
  rw [hp]; linarith

/-- Large widths (named hypothesis): at the width `s₊` the lattice is smooth, the instance is
within statistical distance `4 n m ε` of a uniform one, on which the oracle succeeds with
probability at least `δ`; hence `F(s₊) ≥ δ - 4 n m ε`. -/
def LargeWidthsHyp (n m : ℕ) (ε δ Fp : ℝ) : Prop := δ - 4 * n * m * ε ≤ Fp

/-- The bound `ε ≤ δ / (10^5 n^3 m^2)` gives `4 n m ε ≤ 0.01 δ`, hence `F(s₊) ≥ 0.99 δ`. -/
theorem largeWidths_bound {n m : ℕ} {ε δ Fp : ℝ} (hn : 1 ≤ n) (hm : 1 ≤ m) (hδ : 0 ≤ δ)
    (hε : ε ≤ δ / (10 ^ 5 * (n : ℝ) ^ 3 * (m : ℝ) ^ 2)) (hLW : LargeWidthsHyp n m ε δ Fp) :
    99 / 100 * δ ≤ Fp := by
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hpos : (0 : ℝ) < 10 ^ 5 * (n : ℝ) ^ 3 * (m : ℝ) ^ 2 := by positivity
  have h1 : 4 * (n : ℝ) * m * ε ≤ 4 * n * m * (δ / (10 ^ 5 * (n : ℝ) ^ 3 * (m : ℝ) ^ 2)) :=
    mul_le_mul_of_nonneg_left hε (by positivity)
  have h2 : 4 * (n : ℝ) * m * (δ / (10 ^ 5 * (n : ℝ) ^ 3 * (m : ℝ) ^ 2)) ≤ 1 / 100 * δ := by
    rw [mul_div_assoc', div_le_iff₀ hpos]
    have : (1 : ℝ) ≤ (n : ℝ) ^ 2 * m := by nlinarith [mul_nonneg (sub_nonneg.2 hn') (sub_nonneg.2 hm')]
    have e : 1 / 100 * δ * (10 ^ 5 * (n : ℝ) ^ 3 * (m : ℝ) ^ 2) = 1000 * δ * ((n : ℝ) ^ 2 * m) * (n * m) := by ring
    have e2 : 4 * (n : ℝ) * m * δ = 4 * δ * (n * m) := by ring
    rw [e, e2]
    have hnm : (0 : ℝ) ≤ n * m := by positivity
    nlinarith [mul_nonneg hδ hnm]
  unfold LargeWidthsHyp at hLW
  linarith

end U12Q4
