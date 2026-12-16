import Mathlib

/-!
One call of the threshold test: search over random partitions and random field points.

The search primitive for an unknown number of marked points is the statement of [3, Theorem 3],
taken as the hypothesis `BBHT`.  A run is a finite probability space with a number of oracle calls
and an output.  Truncating at a cutoff of `τ` calls loses probability at most the expected number of
calls divided by `τ` (Markov).  A repetition first tests one uniformly random point and then runs the
truncated search; it fails with probability at most `1/4` when the marked fraction is at least `θ₀`
and `τ = 8 c₀ / √θ₀`.
-/

open Finset

namespace U01C2

/-- A randomized search run on `{0,1}^q`: a finite probability space, a number of oracle calls and an
output. -/
structure SearchRun (q : ℕ) where
  Ω : Type
  [fin : Fintype Ω]
  μ : Ω → ℝ
  calls : Ω → ℕ
  out : Ω → (Fin q → Bool)

attribute [instance] SearchRun.fin

/-- The run is a probability distribution whose outputs are marked and whose expected number of
oracle calls is at most `c₀ √(2^q / |M|)`. -/
def RunOK (c₀ : ℝ) {q : ℕ} (M : Finset (Fin q → Bool)) (run : SearchRun q) : Prop :=
  (∀ ω, 0 ≤ run.μ ω) ∧ ∑ ω, run.μ ω = 1 ∧ (∀ ω, run.out ω ∈ M) ∧
    ∑ ω, run.μ ω * run.calls ω ≤ c₀ * Real.sqrt (2 ^ q / M.card)

/-- [3, Theorem 3] (search with an unknown number of marked points): there is an absolute constant
`c₀` such that for every nonempty set `M` of marked points with `|M| ≤ 3 · 2^q / 4` there is a run
that outputs a marked point and makes `c₀ √(2^q/|M|)` oracle calls in expectation. -/
def BBHT (c₀ : ℝ) : Prop :=
  0 < c₀ ∧ ∀ (q : ℕ) (M : Finset (Fin q → Bool)), M.Nonempty → 4 * M.card ≤ 3 * 2 ^ q →
    ∃ run : SearchRun q, RunOK c₀ M run

/-- Probability that a run makes at most `τ` oracle calls. -/
noncomputable def pcut {q : ℕ} (run : SearchRun q) (τ : ℝ) : ℝ :=
  ∑ ω ∈ univ.filter (fun ω => (run.calls ω : ℝ) ≤ τ), run.μ ω

/-- Markov inequality for the number of calls. -/
theorem markov_cut {c₀ : ℝ} {q : ℕ} {M : Finset (Fin q → Bool)} {run : SearchRun q}
    (h : RunOK c₀ M run) {τ E : ℝ} (hτ : 0 < τ)
    (hE : ∑ ω, run.μ ω * run.calls ω ≤ E) : 1 - E / τ ≤ pcut run τ := by
  obtain ⟨hμ, hsum, -, -⟩ := h
  have h1 : ∑ ω ∈ univ.filter (fun ω => ¬ (run.calls ω : ℝ) ≤ τ), run.μ ω ≤
      (∑ ω, run.μ ω * run.calls ω) / τ := by
    rw [le_div_iff₀ hτ, Finset.sum_mul]
    calc ∑ ω ∈ univ.filter (fun ω => ¬ (run.calls ω : ℝ) ≤ τ), run.μ ω * τ
        ≤ ∑ ω ∈ univ.filter (fun ω => ¬ (run.calls ω : ℝ) ≤ τ), run.μ ω * run.calls ω := by
          apply Finset.sum_le_sum
          intro ω hω
          simp only [mem_filter, mem_univ, true_and, not_le] at hω
          exact mul_le_mul_of_nonneg_left hω.le (hμ ω)
      _ ≤ ∑ ω, run.μ ω * run.calls ω := by
          apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
          intro ω _ _; exact mul_nonneg (hμ ω) (Nat.cast_nonneg _)
  have h2 : pcut run τ + ∑ ω ∈ univ.filter (fun ω => ¬ (run.calls ω : ℝ) ≤ τ), run.μ ω = 1 := by
    unfold pcut; rw [Finset.sum_filter_add_sum_filter_not]; exact hsum
  have h3 : (∑ ω, run.μ ω * run.calls ω) / τ ≤ E / τ := by
    apply div_le_div_of_nonneg_right hE hτ.le
  linarith

/-- Success probability of one repetition: a random point is marked, or the truncated search
finishes within `τ` calls. -/
noncomputable def repSucc {q : ℕ} (M : Finset (Fin q → Bool)) (run : SearchRun q) (τ : ℝ) : ℝ :=
  M.card / 2 ^ q + (1 - M.card / 2 ^ q) * pcut run τ

/-- A repetition succeeds with probability at least `3/4` when the marked fraction is at least `θ₀`.
-/
theorem rep_success {c₀ : ℝ} (hc : 0 < c₀) {q : ℕ} {M : Finset (Fin q → Bool)}
    (run : SearchRun q) (hrun : RunOK c₀ M run) (hM : M.Nonempty)
    {θ₀ : ℝ} (hθ : 0 < θ₀) (hfrac : θ₀ ≤ M.card / 2 ^ q) :
    3 / 4 ≤ repSucc M run (8 * c₀ * Real.sqrt (1 / θ₀)) := by
  have hq : (0 : ℝ) < 2 ^ q := by positivity
  have hMpos : (0 : ℝ) < M.card := by exact_mod_cast hM.card_pos
  have hτ : 0 < 8 * c₀ * Real.sqrt (1 / θ₀) := by positivity
  have hθ1 : (M.card : ℝ) / 2 ^ q ≤ 1 := by
    rw [div_le_one hq]
    have : M.card ≤ Fintype.card (Fin q → Bool) := Finset.card_le_univ M
    simp at this
    exact_mod_cast this
  have hE : ∑ ω, run.μ ω * run.calls ω ≤ c₀ * Real.sqrt (1 / θ₀) := by
    refine hrun.2.2.2.trans ?_
    apply mul_le_mul_of_nonneg_left _ hc.le
    apply Real.sqrt_le_sqrt
    have : (2 : ℝ) ^ q / M.card = 1 / ((M.card : ℝ) / 2 ^ q) := by
      field_simp
    rw [this]
    exact one_div_le_one_div_of_le hθ hfrac
  have hm := markov_cut hrun hτ hE
  have hdiv : c₀ * Real.sqrt (1 / θ₀) / (8 * c₀ * Real.sqrt (1 / θ₀)) = 1 / 8 := by
    have : 0 < Real.sqrt (1 / θ₀) := by positivity
    field_simp
  rw [hdiv] at hm
  unfold repSucc
  set θ := (M.card : ℝ) / 2 ^ q
  have hp : 7 / 8 ≤ pcut run (8 * c₀ * Real.sqrt (1 / θ₀)) := by linarith
  nlinarith [mul_nonneg (sub_nonneg.2 hθ1) (sub_nonneg.2 hp)]

/-- After `ρ` independent repetitions the failure probability is at most `(1/4)^ρ`. -/
theorem fail_prob (s : ℝ) (hs : 3 / 4 ≤ s) (hs1 : s ≤ 1) (ρ : ℕ) :
    (1 - s) ^ ρ ≤ (1 / 4) ^ ρ := by
  apply pow_le_pow_left₀ (by linarith) (by linarith)

/-- Enough repetitions: `ρ = ⌈log₂ (3B)⌉` repetitions fail with probability at most `1/(3B)`. -/
theorem reps_enough (B : ℕ) (hB : 0 < B) :
    ((1 : ℝ) / 4) ^ (Nat.clog 2 (3 * B)) ≤ 1 / (3 * B) := by
  have h1 : 3 * B ≤ 2 ^ Nat.clog 2 (3 * B) := Nat.le_pow_clog (by norm_num) _
  have h2 : ((3 * B : ℕ) : ℝ) ≤ ((2 ^ Nat.clog 2 (3 * B) : ℕ) : ℝ) := by exact_mod_cast h1
  push_cast at h2
  have h3 : (2 : ℝ) ^ Nat.clog 2 (3 * B) ≤ 4 ^ Nat.clog 2 (3 * B) :=
    pow_le_pow_left₀ (by norm_num) (by norm_num) _
  have hpos : (0 : ℝ) < 3 * B := by positivity
  rw [one_div_pow, div_le_div_iff₀ (by positivity) hpos]
  nlinarith

end U01C2
