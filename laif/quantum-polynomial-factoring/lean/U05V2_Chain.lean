import U05W3_Link

namespace U05V2
open scoped ENNReal
open U05W3

/-- The program of a chain of blocks: each block is charged, then tested; a failed test aborts
the chain and runs the fallback `φ`, a passed test goes on to the next block. -/
def chainProg (s : ℝ≥0∞) (hs : s ≤ 1) (φ : ℝ≥0∞) : List ℝ≥0∞ → Prog
  | [] => .skip
  | c :: cs => .seq (.charge c) (.flip s hs (chainProg s hs φ cs) (.charge φ))

theorem one_sub_pow_succ {s : ℝ≥0∞} (hs : s ≤ 1) (k : ℕ) :
    1 - s ^ (k + 1) = (1 - s) + s * (1 - s ^ k) := by
  have hsk : s ^ (k + 1) ≤ s := by
    rw [pow_succ]; exact mul_le_of_le_one_left' (pow_le_one' hs k)
  have hm : s * (1 - s ^ k) = s - s ^ (k + 1) := by
    rw [ENNReal.mul_sub (fun _ _ => ne_top_of_le_ne_top ENNReal.one_ne_top hs), mul_one,
      ← pow_succ']
  rw [hm]
  exact (tsub_add_tsub_cancel hs hsk).symm

/-- Closed form of the expected charge of a chain of blocks charged before their test:
block `i` is charged with probability `s ^ i`, the fallback with probability `1 - s ^ len`. -/
theorem ert_chainProg (s : ℝ≥0∞) (hs : s ≤ 1) (φ : ℝ≥0∞) (cs : List ℝ≥0∞) :
    ert (chainProg s hs φ cs) =
      (∑ i : Fin cs.length, s ^ (i : ℕ) * cs[i]) + (1 - s ^ cs.length) * φ := by
  induction cs with
  | nil => simp [chainProg, ert]
  | cons c cs ih =>
    simp only [chainProg, ert, ih, List.length_cons, Fin.sum_univ_succ, Fin.val_zero,
      pow_zero, one_mul, Fin.val_succ]
    rw [one_sub_pow_succ hs, add_mul, mul_add, Finset.mul_sum]
    have : ∀ i : Fin cs.length, s * (s ^ (i : ℕ) * cs[i]) = s ^ ((i : ℕ) + 1) * (c :: cs)[i.succ] := by
      intro i; rw [pow_succ']; simp [mul_assoc]
    rw [Finset.sum_congr rfl fun i _ => this i, mul_assoc]
    have h0 : (c :: cs)[(0 : Fin (cs.length + 1))] = c := rfl
    rw [h0]
    ring

end U05V2
