import MinCutArray.Lower

/-!
# The complexity on dense graphs

Theorem 1 together with the upper bound of [1, Theorem 21], which is a hypothesis.
-/

namespace MinCutArray

/-- [1, Theorem 21]: a bounded-error algorithm for the minimum cut weight with `Õ(√(m n τ))` adjacency array
queries, on graphs with `n` vertices, at most `m` edges and weights between `1` and `τ`, stated for `n ≤ m` and
`τ ≤ n`, with a fixed power of `log n`. -/
def UpperBound : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∃ e : ℕ, ∀ (V : Type) [Fintype V] [DecidableEq V] (τ m : ℕ),
    2 ≤ Fintype.card V → Fintype.card V ≤ m → 1 ≤ τ → τ ≤ Fintype.card V →
    ∃ (T : ℕ) (S : Type) (_ : Fintype S) (_ : DecidableEq S) (q : QAlg V T S),
      q.ComputesOn τ m ∧
        (T : ℝ) ≤ C * Real.sqrt ((m : ℝ) * Fintype.card V * τ) * Real.log (Fintype.card V) ^ e

/-- **Dense graphs.** For `n = 4t` and `1 ≤ τ ≤ n/4` the quantum query complexity of minimum cut is
`Θ(n^{3/2} √τ)` up to a power of `log n`. -/
theorem minCut_dense (hc : CountDegree) (hu : UpperBound) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∃ e : ℕ, ∀ (t τ : ℕ) [NeZero t], 1 ≤ τ → τ ≤ t →
      (∃ (T : ℕ) (S : Type) (_ : Fintype S) (_ : DecidableEq S) (q : QAlg (Vx t) T S), q.Computes τ ∧
        (T : ℝ) ≤ C * (((4 * t : ℕ) : ℝ) * Real.sqrt (4 * t : ℕ) * Real.sqrt τ) * Real.log (4 * t : ℕ) ^ e) ∧
      (∀ (T : ℕ) (S : Type) [Fintype S] [DecidableEq S] (q : QAlg (Vx t) T S), q.Computes τ →
        c * (((4 * t : ℕ) : ℝ) * Real.sqrt (4 * t : ℕ) * Real.sqrt τ) ≤ T + 1) := by
  obtain ⟨c, hc0, hlow⟩ := minCut_bound hc
  obtain ⟨C, hC0, e, hup⟩ := hu
  refine ⟨c, C, hc0, hC0, e, ?_⟩
  intro t τ _ hτ hτt
  refine ⟨?_, fun T S _ _ q hq => hlow t τ T S q hτ hτt hq⟩
  have ht : 0 < t := Nat.pos_of_ne_zero (NeZero.ne t)
  have hcard : Fintype.card (Vx t) = 4 * t := by
    rw [Fintype.card_prod, ZMod.card]
    rfl
  set n := 4 * t with hn
  have hnn : n ≤ n * n := Nat.le_mul_of_pos_left _ (by omega)
  obtain ⟨T, S, i1, i2, q, hq, hT⟩ := hup (Vx t) τ (n * n) (by omega) (by omega) hτ (by omega)
  rw [hcard] at hT
  refine ⟨T, S, i1, i2, q, ?_, hT.trans (le_of_eq ?_)⟩
  · intro G a m hr hrep hmin
    refine hq G a m hr ?_ hrep hmin
    unfold WGraph.EdgesAtMost
    refine (Finset.card_filter_le _ _).trans ?_
    rw [Finset.card_univ, Fintype.card_prod, hcard]
    omega
  · have h : Real.sqrt (((n * n : ℕ) : ℝ) * (n : ℕ) * τ) = (n : ℝ) * Real.sqrt n * Real.sqrt τ := by
      push_cast
      rw [Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity),
        Real.sqrt_mul_self (by positivity)]
    rw [h]

end MinCutArray
