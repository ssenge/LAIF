import U05B_Main
import U05Z_Main

/-!
# Checked extraction in Theorem 1(d)

Lean: cost model with named primitive costs.

The primitive charges are one small degree extraction with its distinct
degree factorization and one verification. A trial passes exactly on
success. Independent trials have the same pass probability p. At a stop
after k failures both charges have been incurred k + 1 times.
-/

namespace U05D
open U05C2 U05CM U05Z U05B

/-- The probability mass, first moment and total charge of the stopping
law. The check is charged on the last trial as well as on every failure. -/
def Stopping (s p a v : ℝ) : Prop :=
  HasSum (fun k : ℕ => (1 - p) ^ k * p) 1 ∧
  HasSum (fun k : ℕ => (1 - p) ^ k * p * ((k : ℝ) + 1)) (1 / p) ∧
  HasSum (fun k : ℕ => (1 - p) ^ k * p * (((k : ℝ) + 1) * (a + v))) ((a + v) / p) ∧
  repeatCost p (a + v) = (a + v) / p ∧ repeatCost p (a + v) ≤ (a + v) / s

/-- The unit charge has positive sum, hence the stopping series is
summable. Multiplication by the trial charge gives the cost series. -/
theorem stopping_sums {s p a v : ℝ} (hs : 0 < s) (hsp : s ≤ p) (hp : p ≤ 1)
    (ha : 0 ≤ a) (hv : 0 ≤ v) : Stopping s p a v := by
  have hp0 := hs.trans_le hsp
  have hunit := repeatCost_eq hp0 hp 1
  unfold repeatCost at hunit
  simp only [mul_one] at hunit
  have hsum : Summable (fun k : ℕ => (1 - p) ^ k * p * ((k : ℝ) + 1)) := by
    by_contra h
    exact (one_div_pos.mpr hp0).ne' (hunit.symm.trans (tsum_eq_zero_of_not_summable h))
  have hcount : HasSum (fun k : ℕ => (1 - p) ^ k * p * ((k : ℝ) + 1)) (1 / p) := by
    rw [← hunit]
    exact hsum.hasSum
  obtain ⟨hmass, _, heq, hle⟩ := geometric_expected hs hsp hp (add_nonneg ha hv)
  refine ⟨hmass, hcount, ?_, heq, hle⟩
  have hcost := hcount.mul_right (a + v)
  rw [show 1 / p * (a + v) = (a + v) / p by ring] at hcost
  simpa only [mul_assoc] using hcost

/-- Theorem 1(d). For each admissible pair of sizes the stopping law
has mean 1/p, and the expected charge satisfies the extraction hypothesis
of Theorem 1(b) for the same γ. -/
theorem theorem1d {γ s : ℝ} {A : Small} (hs : 0 < s) (ha : CheckedTrials γ s A) :
    Extraction γ (checked A) ∧
    ∀ (m t : ℕ) (L : ℝ), 1 ≤ t → t ≤ m → 2 ≤ L →
      Stopping s A.p (A.attempt m t L) (A.check m t L) := by
  refine ⟨checked_extraction hs ha, ?_⟩
  intro m t L ht htm hL
  obtain ⟨_, _, h⟩ := ha.2.2.2.2
  have hcost := h m m t L ht htm le_rfl hL
  exact stopping_sums hs ha.1 ha.2.1 hcost.1.1 hcost.2.1

/-- With pass probability 1/4 two linear charges at degree two cost
16 in expectation. A putative success lower bound of 1/2 fails. -/
theorem theorem1d_content :
    (0 : ℝ) < 1 / 4 ∧ CheckedTrials 0 (1 / 4) quarter ∧
    Extraction 0 (checked quarter) ∧ Stopping (1 / 4) (1 / 4) 2 2 ∧
    checked quarter 2 2 2 = 16 ∧ ¬ Stopping (1 / 2) (1 / 4) 2 2 := by
  have hs : (0 : ℝ) < 1 / 4 := by norm_num
  have ha := U05Z.theorem1d_content.2.1
  obtain ⟨hx, h⟩ := U05D.theorem1d hs ha
  refine ⟨hs, ha, hx, ?_, U05Z.theorem1d_content.2.2.2.2.1, ?_⟩
  · simpa [quarter, linear] using h 2 2 2 (by norm_num) le_rfl le_rfl
  · intro hb
    have hf := hb.2.2.2.1.symm.le.trans hb.2.2.2.2
    norm_num at hf

end U05D
