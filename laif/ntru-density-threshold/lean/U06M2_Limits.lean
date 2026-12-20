import Mathlib
import NtruLimits
import U06Z_Main

open MeasureTheory ProbabilityTheory Real Filter Topology
open scoped NNReal ENNReal

namespace NtruThreshold

section
variable {Ω : ℕ → Type*} [∀ i, MeasurableSpace (Ω i)] (P : ∀ i, Measure (Ω i))
  [∀ i, IsProbabilityMeasure (P i)] {n : ℕ → ℕ} {c : ℝ} {q : ℕ → ℝ} {F G : ∀ i, Fin (n i) → Ω i → ℝ}

/-- Convergence in probability of `ln(GM/q)` to the centre `ln(c² e^{1-γ}/2)`, unconditional. -/
theorem ntru_log_gm_tendsto_of_proved (H : KeySeqHyp P n c q F G)
    (hn : Tendsto n atTop atTop) (ε : ℝ) (hε : 0 < ε) :
    Tendsto (fun i => (P i (badSet n c q F G ε i)).toReal) atTop (𝓝 0) :=
  ntru_log_gm_tendsto P U06Z.GammaLogMoments_proved H hn ε hε

/-- Below the threshold, `(★)` holds with probability tending to `1`, unconditional. -/
theorem ntru_limit_one_of_proved (H : KeySeqHyp P n c q F G)
    (hn : Tendsto n atTop atTop) (hlt : c < cStar) :
    Tendsto (fun i => (P i (goodSet n q F G i)).toReal) atTop (𝓝 1) :=
  ntru_limit_one P U06Z.GammaLogMoments_proved H hn hlt

/-- Above the threshold, `(★)` holds with probability tending to `0`, unconditional. -/
theorem ntru_limit_zero_of_proved (H : KeySeqHyp P n c q F G)
    (hn : Tendsto n atTop atTop) (hgt : cStar < c) :
    Tendsto (fun i => (P i (goodSet n q F G i)).toReal) atTop (𝓝 0) :=
  ntru_limit_zero P U06Z.GammaLogMoments_proved H hn hgt

/-- The two limit statements as an equivalence, away from the critical width, unconditional. -/
theorem ntru_limit_iff_of_proved (H : KeySeqHyp P n c q F G)
    (hn : Tendsto n atTop atTop) (hne : c ≠ cStar) :
    (Tendsto (fun i => (P i (goodSet n q F G i)).toReal) atTop (𝓝 1) ↔ c < cStar) ∧
    (Tendsto (fun i => (P i (goodSet n q F G i)).toReal) atTop (𝓝 0) ↔ cStar < c) :=
  ntru_limit_iff P U06Z.GammaLogMoments_proved H hn hne

end

/-- Instance below the threshold, unconditional. -/
theorem ntru_limit_one_instance_of_proved :
    ∃ P : ∀ i, Measure (OmegaSeq i), (∀ i, IsProbabilityMeasure (P i)) ∧
      KeySeqHyp P (fun i => 2 ^ (i + 1)) 1 (fun _ => 1)
        (fun i k ω => ω (Sum.inl k)) (fun i k ω => ω (Sum.inr k)) ∧
      Tendsto (fun i => (P i (goodSet (fun i => 2 ^ (i + 1)) (fun _ => (1:ℝ))
        (fun i k ω => ω (Sum.inl k)) (fun i k ω => ω (Sum.inr k)) i)).toReal) atTop (𝓝 1) :=
  ntru_limit_one_instance U06Z.GammaLogMoments_proved

/-- Wrong side, unconditional: for `c = 2 > c*` the probability tends to `0`, not `1`. -/
theorem ntru_limit_wrong_side_of_proved :
    ∃ P : ∀ i, Measure (OmegaSeq i), (∀ i, IsProbabilityMeasure (P i)) ∧
      KeySeqHyp P (fun i => 2 ^ (i + 1)) 2 (fun _ => 1)
        (fun i k ω => ω (Sum.inl k)) (fun i k ω => ω (Sum.inr k)) ∧
      Tendsto (fun i => (P i (goodSet (fun i => 2 ^ (i + 1)) (fun _ => (1:ℝ))
        (fun i k ω => ω (Sum.inl k)) (fun i k ω => ω (Sum.inr k)) i)).toReal) atTop (𝓝 0) ∧
      ¬ Tendsto (fun i => (P i (goodSet (fun i => 2 ^ (i + 1)) (fun _ => (1:ℝ))
        (fun i k ω => ω (Sum.inl k)) (fun i k ω => ω (Sum.inr k)) i)).toReal) atTop (𝓝 1) :=
  ntru_limit_wrong_side U06Z.GammaLogMoments_proved

/-- Non-vacuity of the equivalence: at the sequence of product Gaussian models with `c = 1`,
the first conjunct yields convergence to `1` since `1 < c*`. -/
theorem ntru_limit_iff_of_proved_instance :
    ∃ P : ∀ i, Measure (OmegaSeq i), (∀ i, IsProbabilityMeasure (P i)) ∧
      KeySeqHyp P (fun i => 2 ^ (i + 1)) 1 (fun _ => 1)
        (fun i k ω => ω (Sum.inl k)) (fun i k ω => ω (Sum.inr k)) ∧
      ((Tendsto (fun i => (P i (goodSet (fun i => 2 ^ (i + 1)) (fun _ => (1:ℝ))
        (fun i k ω => ω (Sum.inl k)) (fun i k ω => ω (Sum.inr k)) i)).toReal) atTop (𝓝 1) ↔ (1:ℝ) < cStar) ∧
      (Tendsto (fun i => (P i (goodSet (fun i => 2 ^ (i + 1)) (fun _ => (1:ℝ))
        (fun i k ω => ω (Sum.inl k)) (fun i k ω => ω (Sum.inr k)) i)).toReal) atTop (𝓝 0) ↔ cStar < 1)) := by
  obtain ⟨P, hP, H, hn⟩ := keyseq_exists 1 1 one_pos one_pos
  haveI := hP
  exact ⟨P, hP, H, ntru_limit_iff_of_proved P H hn (ne_of_lt one_lt_cStar)⟩

end NtruThreshold
