import Mathlib
import U01C2_Amplify
import U01C2_Search
import U01C2_Frac

/-!
The threshold test as a one-sided randomized test.

For each threshold `W` let `Mset W` be the marked set of the search space.  One call of the test
makes `ρ` independent repetitions; a repetition samples one point and otherwise runs the search of
[3] truncated after `τ` oracle calls.  If `Mset W` is empty for `W` below the optimum and has marked
fraction at least `θ₀` for `W` at or above it, the test is one-sided with error at most `(1/4)^ρ`.
-/

open Finset

namespace U01C2

/-- Success probability of one repetition for the marked set `M` in `{0,1}^q`. -/
noncomputable def repProb (c₀ θ₀ : ℝ) (hB : BBHT c₀) {q : ℕ} (M : Finset (Fin q → Bool)) : ℝ :=
  if h : M.Nonempty ∧ 4 * M.card ≤ 3 * 2 ^ q then
    repSucc M (Classical.choose (hB.2 q M h.1 h.2)) (8 * c₀ * Real.sqrt (1 / θ₀))
  else M.card / 2 ^ q

/-- Probability that one call of the test answers yes: `ρ` independent repetitions. -/
noncomputable def testProb (c₀ θ₀ : ℝ) (hB : BBHT c₀) (ρ : ℕ) {q : ℕ}
    (M : Finset (Fin q → Bool)) : ℝ :=
  if M = ∅ then 0 else 1 - (1 - repProb c₀ θ₀ hB M) ^ ρ

theorem pcut_mem {c₀ : ℝ} {q : ℕ} {M : Finset (Fin q → Bool)} {run : SearchRun q}
    (h : RunOK c₀ M run) (τ : ℝ) : 0 ≤ pcut run τ ∧ pcut run τ ≤ 1 := by
  obtain ⟨hμ, hsum, -, -⟩ := h
  refine ⟨Finset.sum_nonneg fun ω _ => hμ ω, ?_⟩
  calc pcut run τ ≤ ∑ ω, run.μ ω :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun ω _ _ => hμ ω
    _ = 1 := hsum

theorem repProb_mem {c₀ θ₀ : ℝ} (hB : BBHT c₀) {q : ℕ} (M : Finset (Fin q → Bool)) :
    0 ≤ repProb c₀ θ₀ hB M ∧ repProb c₀ θ₀ hB M ≤ 1 := by
  have hq : (0 : ℝ) < 2 ^ q := by positivity
  have hθ0 : (0 : ℝ) ≤ M.card / 2 ^ q := by positivity
  have hθ1 : (M.card : ℝ) / 2 ^ q ≤ 1 := by
    rw [div_le_one hq]
    have : M.card ≤ Fintype.card (Fin q → Bool) := Finset.card_le_univ M
    simp at this
    exact_mod_cast this
  unfold repProb
  split_ifs with h
  · have hrun := Classical.choose_spec (hB.2 q M h.1 h.2)
    obtain ⟨p0, p1⟩ := pcut_mem hrun (8 * c₀ * Real.sqrt (1 / θ₀))
    unfold repSucc
    constructor <;> nlinarith
  · exact ⟨hθ0, hθ1⟩

theorem repProb_ge {c₀ θ₀ : ℝ} (hB : BBHT c₀) {q : ℕ} (M : Finset (Fin q → Bool))
    (hM : M.Nonempty) (hθ : 0 < θ₀) (hfrac : θ₀ ≤ M.card / 2 ^ q) :
    3 / 4 ≤ repProb c₀ θ₀ hB M := by
  unfold repProb
  split_ifs with h
  · exact rep_success hB.1 _ (Classical.choose_spec (hB.2 q M h.1 h.2)) hM hθ hfrac
  · have hq : (0 : ℝ) < 2 ^ q := by positivity
    have : ¬ (4 * M.card ≤ 3 * 2 ^ q) := fun h' => h ⟨hM, h'⟩
    push_neg at this
    have h4 : (3 : ℝ) * 2 ^ q < 4 * M.card := by exact_mod_cast this
    rw [le_div_iff₀ hq]; linarith

/-- The test is one-sided: never yes below the optimum, yes with probability at least `1 - δ`
at or above it. -/
theorem test_oneSided {c₀ θ₀ : ℝ} (hB : BBHT c₀) (hθ : 0 < θ₀) (Bn : ℕ) (hBn : 0 < Bn)
    {q : ℕ} (Mset : ℤ → Finset (Fin q → Bool)) (OPT : ℤ)
    (hsound : ∀ W, W < OPT → Mset W = ∅)
    (hcomplete : ∀ W, OPT ≤ W → (Mset W).Nonempty ∧ θ₀ ≤ (Mset W).card / 2 ^ q) :
    OneSided (fun W => testProb c₀ θ₀ hB (Nat.clog 2 (3 * Bn)) (Mset W)) OPT (1 / (3 * Bn)) := by
  refine ⟨fun W => ?_, fun W hW => ?_, fun W hW => ?_⟩
  · unfold testProb
    split_ifs with h
    · exact ⟨le_rfl, zero_le_one⟩
    · obtain ⟨r0, r1⟩ := repProb_mem (θ₀ := θ₀) hB (Mset W)
      have h1 : 0 ≤ 1 - repProb c₀ θ₀ hB (Mset W) := by linarith
      have h2 : 1 - repProb c₀ θ₀ hB (Mset W) ≤ 1 := by linarith
      constructor
      · have := pow_le_one₀ h1 h2 (n := Nat.clog 2 (3 * Bn)); linarith
      · have := pow_nonneg h1 (Nat.clog 2 (3 * Bn)); linarith
  · unfold testProb; simp [hsound W hW]
  · obtain ⟨hne, hfr⟩ := hcomplete W hW
    unfold testProb
    rw [if_neg (Finset.nonempty_iff_ne_empty.1 hne)]
    have h3 := repProb_ge (θ₀ := θ₀) hB (Mset W) hne hθ hfr
    obtain ⟨r0, r1⟩ := repProb_mem (θ₀ := θ₀) hB (Mset W)
    have h4 : (1 - repProb c₀ θ₀ hB (Mset W)) ^ Nat.clog 2 (3 * Bn) ≤ (1 / 4) ^ Nat.clog 2 (3 * Bn) :=
      fail_prob _ h3 r1 _
    have h5 := reps_enough Bn hBn
    linarith

end U01C2
