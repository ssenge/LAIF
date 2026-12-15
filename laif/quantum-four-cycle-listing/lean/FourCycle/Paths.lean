import FourCycle.Counting

/-!
# The number of 2-paths in terms of the number of 4-cycles (Lemma 1(b))
-/

namespace Row

/-- If every 4-cycle corresponds to exactly two colliding pairs of two-paths,
 then the number of 2-paths is at most the number of endpoint pairs plus four
 times the number of 4-cycles. -/
theorem path_count_from_cycle_count {ι : Type*} (s : Finset ι) (c : ι → ℕ) (t : ℕ)
    (hcollisions : ∑ i ∈ s, (c i).choose 2 = 2 * t) :
    ∑ i ∈ s, c i ≤ s.card + 4 * t := by
  calc
    ∑ i ∈ s, c i ≤ s.card + 2 * ∑ i ∈ s, (c i).choose 2 := FourCycle.twoPaths_le s c
    _ = s.card + 4 * t := by rw [hcollisions]; ring

/-- The hypothesis on collision multiplicities is realized by a single
 4-cycle, which has two opposite endpoint pairs and two paths per pair. -/
theorem path_count_nonvacuous :
    ∃ (s : Finset ℕ) (c : ℕ → ℕ) (t : ℕ),
      (∑ i ∈ s, (c i).choose 2 = 2 * t) ∧
      ∑ i ∈ s, c i ≤ s.card + 4 * t := by
  refine ⟨{0, 1}, fun i => if i = 0 then 2 else if i = 1 then 2 else 0, 1, ?_, ?_⟩
  · simp
  · simp

end Row
