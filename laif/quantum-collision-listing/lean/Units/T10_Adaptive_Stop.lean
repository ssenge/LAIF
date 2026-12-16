import Targets.Defs

/-!
# T10: adaptive number of stages and rare final steps

Two accounting facts for programs built by `CollListMain.chain`.
(1) If a stage is the identity program on every state in a set `Done`, and every state that can occur after
`I₀` stages lies in `Done`, then the stages with index `>= I₀` cost nothing, and the expected cost of `n`
stages is at most the sum of the stage bounds over `i < min n I₀`.
(2) If a continuation costs at most `b` in expectation from every state that the first program can reach, the
sequence costs at most the first cost plus `b`.
These give the number of executed stages `O(log (K+1))` and charge the final scan only on the paths that reach it.
Proof: README, Section 3 ("A stage ends when no class is left, which ends the
run", "So the run ends with g = O(K + 1)").
-/

namespace Targets
open QueryModel QueryModel.Prog CollListMain
open scoped ENNReal

variable {Q : Type} {R : Q → Type} {σ τ : Type}
variable (ans : (q : Q) → PMF (R q)) (cost : Q → ℕ)

theorem bind_expCost_le_support (p : Prog Q R σ) (k : σ → Prog Q R τ) (b : ℝ≥0∞)
    (hk : ∀ z ∈ (eval ans cost p).support, expCost ans cost (k z.1) ≤ b) :
    expCost ans cost (p.bind k) ≤ expCost ans cost p + b := by
  induction p with
  | pure x =>
    have h := hk (x, 0) (by simp [eval])
    simpa [Prog.bind, expCost_pure] using h
  | query q cont ih =>
    rw [Prog.bind, expCost_query, expCost_query]
    calc
      _ ≤ ∑' x, ans q x * ((cost q : ℝ≥0∞) + expCost ans cost (cont x) + b) := by
        refine ENNReal.tsum_le_tsum fun x => ?_
        by_cases hx : ans q x = 0
        · simp [hx]
        rw [add_assoc]
        refine mul_le_mul' le_rfl (add_le_add le_rfl (ih x ?_))
        intro z hz
        refine hk (z.1, z.2 + cost q) ?_
        simp only [eval, PMF.mem_support_bind_iff, PMF.support_map, Set.mem_image]
        exact ⟨x, by simpa [PMF.mem_support_iff] using hx, z, hz, rfl⟩
      _ = _ := by
        have heq : ∀ x, ans q x * ((cost q : ℝ≥0∞) + expCost ans cost (cont x) + b) =
            ans q x * ((cost q : ℝ≥0∞) + expCost ans cost (cont x)) + ans q x * b :=
          fun _ => mul_add _ _ _
        simp_rw [heq]
        rw [ENNReal.tsum_add, ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]

theorem chain_guard_cost (step : ℕ → σ → Prog Q R σ) (Done : σ → Prop) (x : σ) (I₀ n : ℕ) (b : ℕ → ℝ)
    (hb : ∀ i, 0 ≤ b i) (hno : ∀ i y, Done y → step i y = Prog.pure y)
    (hdone : ∀ i, I₀ ≤ i → i ≤ n → ∀ z ∈ (eval ans cost (chain step x i)).support, Done z.1)
    (hs : ∀ i y, expCost ans cost (step i y) ≤ ENNReal.ofReal (b i)) :
    expCost ans cost (chain step x n) ≤ ENNReal.ofReal (∑ i ∈ Finset.range (min n I₀), b i) := by
  induction n with
  | zero => simp [chain, expCost_pure]
  | succ n ih =>
    have h := ih (fun i h1 h2 => hdone i h1 (by omega))
    rw [chain]
    by_cases hn : n < I₀
    · have hm : min (n+1) I₀ = n + 1 := by omega
      have hm' : min n I₀ = n := by omega
      rw [hm]
      rw [hm'] at h
      have hsum : 0 ≤ ∑ i ∈ Finset.range n, b i := Finset.sum_nonneg fun i _ => hb i
      rw [Finset.sum_range_succ, ENNReal.ofReal_add hsum (hb n)]
      exact (bind_expCost_le ans cost _ _ _ (hs n)).trans (add_le_add h le_rfl)
    · have hm : min (n+1) I₀ = min n I₀ := by omega
      rw [hm]
      have := bind_expCost_le_support ans cost (chain step x n) (step n) 0 (by
        intro z hz
        rw [hno n z.1 (hdone n (by omega) (by omega) z hz), expCost_pure])
      simpa using this.trans (by simpa using h)

/-- Non-vacuity: a chain of identity programs costs nothing. -/
theorem chain_guard_content :
    expCost (fun _ : Unit => PMF.pure ()) (fun _ => 1)
      (chain (fun _ (y : ℕ) => (Prog.pure y : Prog Unit (fun _ => Unit) ℕ)) 0 5) ≤ ENNReal.ofReal 0 := by
  have := chain_guard_cost (fun _ : Unit => PMF.pure ()) (fun _ => 1)
    (fun _ (y : ℕ) => (Prog.pure y : Prog Unit (fun _ => Unit) ℕ)) (fun _ => True) 0 0 5 (fun _ => 0)
    (fun _ => le_rfl) (fun _ _ _ => rfl) (fun _ _ _ _ _ => trivial)
    (fun _ _ => by simp [expCost_pure])
  simpa using this

/-- Failing case: without `Done` after `I₀` stages the bound over `i < I₀` fails: one query per stage, `I₀ = 0`. -/
theorem chain_guard_needs_done :
    ∃ (σ : Type) (step : ℕ → σ → Prog Unit (fun _ => Unit) σ) (x : σ),
      ¬ expCost (fun _ : Unit => PMF.pure ()) (fun _ => 1) (chain step x 3) ≤
        ENNReal.ofReal (∑ i ∈ Finset.range (min 3 0), (1:ℝ)) := by
  refine ⟨Unit, fun _ _ => Prog.query () (fun _ => Prog.pure ()), (), ?_⟩
  have key : ∀ n : ℕ, chain (fun (_ : ℕ) (_ : Unit) => (Prog.query () (fun _ => Prog.pure ()) :
      Prog Unit (fun _ => Unit) Unit)) () (n+1) =
      Prog.query () (fun _ => chain (fun (_ : ℕ) (_ : Unit) => (Prog.query () (fun _ => Prog.pure ()) :
      Prog Unit (fun _ => Unit) Unit)) () n) := by
    intro n
    induction n with
    | zero => simp [chain, Prog.bind]
    | succ n ih => conv_lhs => rw [chain, ih]
                   simp only [Prog.bind]; rfl
  have cnt : ∀ n : ℕ, expCost (fun _ : Unit => PMF.pure ()) (fun _ => 1)
      (chain (fun (_ : ℕ) (_ : Unit) => (Prog.query () (fun _ => Prog.pure ()) :
      Prog Unit (fun _ => Unit) Unit)) () n) = n := by
    intro n
    induction n with
    | zero => simp [chain, expCost_pure]
    | succ n ih => rw [key, expCost_query]; simp [ih, add_comm]
  rw [cnt]
  simp

end Targets
