import Mathlib
import U01C2_Exponent
import U01C2_Counting

/-!
Fraction of marked points.

A point of the search space is a pair `(S, f)`: a subset `S` of the vertices and an assignment `f`
of field elements.  It is marked if `|S| = n₁` and the test value is nonzero.  If every subset that
makes a fixed tour admissible is nonzero on at least half of the assignments, the marked fraction is
at least `P_n / (2 (n+1))`.
-/

open Finset

namespace U01C2

/-- Positions of a tour: subsets of `Fin n` of size `n₁` with exactly `m` inside arcs. -/
theorem admissible_count (n : ℕ) [NeZero n] (hn : 6 ≤ n) :
    (nOne n - 1).choose (rr n - 1) * (nTwo n - 1).choose (rr n - 1) ≤
      ((univ : Finset (Finset (Fin n))).filter fun S =>
        S.card = nOne n ∧ arcsInside S = mLab n).card := by
  have := tour_subset_count n (nOne n) (nTwo n) (mLab n) (by simp only [nOne, nTwo]; omega)
    (by simp only [nOne]; omega) (by simp only [nTwo]; omega) (by simp only [nOne, mLab]; omega)
  unfold rr; convert this using 3

/-- Transfer along a bijection of vertices with positions. -/
theorem admissible_count_vertices {V : Type*} [Fintype V] [DecidableEq V] (n : ℕ) [NeZero n]
    (hn : 6 ≤ n)
    (e : Fin n ≃ V) :
    (nOne n - 1).choose (rr n - 1) * (nTwo n - 1).choose (rr n - 1) ≤
      ((univ : Finset (Finset V)).filter fun S =>
        S.card = nOne n ∧ arcsInside (S.map e.symm.toEmbedding) = mLab n).card := by
  refine (admissible_count n hn).trans ?_
  apply Finset.card_le_card_of_injOn (fun S => S.map e.toEmbedding)
  · intro S hS
    simp only [coe_filter, mem_univ, true_and, Set.mem_setOf_eq] at hS ⊢
    refine ⟨by simpa using hS.1, ?_⟩
    have : (S.map e.toEmbedding).map e.symm.toEmbedding = S := by
      ext x; simp
    rw [this]; exact hS.2
  · intro S _ T _ h
    exact Finset.map_injective e.toEmbedding h

/-- The middle binomial coefficient is at least a `1/(n+1)` fraction of `2^n`. -/
theorem choose_middle (n : ℕ) : 2 ^ n ≤ (n + 1) * n.choose (nOne n) := by
  have h : n.choose (nOne n) = n.choose (n / 2) := by
    have : nOne n = n - n / 2 := by simp only [nOne]; omega
    rw [this, Nat.choose_symm (Nat.div_le_self n 2)]
  rw [h]
  calc 2 ^ n = ∑ k ∈ range (n + 1), n.choose k := (Nat.sum_range_choose n).symm
    _ ≤ ∑ _k ∈ range (n + 1), n.choose (n / 2) :=
        Finset.sum_le_sum fun k _ => Nat.choose_le_middle k n
    _ = (n + 1) * n.choose (n / 2) := by simp

/-- The marked fraction. -/
theorem marked_fraction {B X : Type*} [Fintype B] [Fintype X] [DecidableEq B] [DecidableEq X]
    (M : Finset (B × X)) (A : Finset B)
    (hA : ∀ b ∈ A, Fintype.card X ≤ 2 * (univ.filter fun x => (b, x) ∈ M).card) :
    A.card * Fintype.card X ≤ 2 * M.card := by
  have h1 : ∑ b ∈ A, Fintype.card X ≤ ∑ b ∈ A, 2 * (univ.filter fun x => (b, x) ∈ M).card :=
    Finset.sum_le_sum hA
  have h2 : ∑ b ∈ A, (univ.filter fun x => (b, x) ∈ M).card ≤ M.card := by
    calc ∑ b ∈ A, (univ.filter fun x => (b, x) ∈ M).card
        = (A.sigma fun b => univ.filter fun x => (b, x) ∈ M).card := by rw [card_sigma]
      _ ≤ M.card := by
          apply Finset.card_le_card_of_injOn (fun p => (p.1, p.2))
          · intro p hp
            simp only [coe_sigma, Set.mem_sigma_iff, coe_filter, mem_univ, true_and,
              Set.mem_setOf_eq] at hp
            exact hp.2
          · intro p _ q _ h
            obtain ⟨a, x⟩ := p; obtain ⟨b, y⟩ := q
            simp only [Prod.mk.injEq] at h
            obtain ⟨rfl, h⟩ := h
            simp only [Sigma.mk.injEq, heq_eq_eq, true_and]; exact h
  simp only [sum_const, smul_eq_mul, ← mul_sum] at h1
  nlinarith

end U01C2
