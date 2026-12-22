import Dominators.LowerBound

/-!
# The lower bounds of the table

Quantum lower bounds in the matrix model rest on the connectivity bound `DHHM_Thm23`, a hypothesis. They are
reductions: a digraph query is one query on the bit string of an undirected graph, so an algorithm for the
digraph problem gives one for connectivity with the same number of queries. The randomized lower bounds
rest on `ClassicalConnectivity`, except the one for dominators, which is proved outright by a reduction from OR.
-/

namespace Dominators

/-- **Theorem 2, lower bound, quantum matrix model.** An algorithm that outputs the dominator tree of every
digraph on `n` vertices with probability at least `2/3` makes at least `c n^{3/2}` queries, for large `n`. -/
theorem theorem2_lower_quantum (h : DHHM_Thm23) :
    ∃ c : ℝ, 0 < c ∧ ∃ n₀ : ℕ, ∀ n, n₀ ≤ n → ∀ (r : Fin n) (S : Type) [Fintype S] [DecidableEq S] (T : ℕ)
      (A : QAlg (Fin n × Fin n) Bool S (Fin n → Option (Fin n)) T), A.Solves (IdomAnswer r) →
        c * (n : ℝ) ^ (3 / 2 : ℝ) ≤ T :=
  dominators_lower_bound h

/-- **Theorem 2, lower bound, classical matrix model.** Randomized algorithms for the dominator tree on
`|X| + |Y| + 2` vertices make at least `|X| |Y| / 3` queries. Nothing is assumed. -/
theorem theorem2_lower_classical {X Y : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
    {Ω : Type} [Fintype Ω] (T : ℕ)
    (A : RandAlg ((Bool ⊕ (X ⊕ Y)) × (Bool ⊕ (X ⊕ Y))) (Bool ⊕ (X ⊕ Y) → Option (Bool ⊕ (X ⊕ Y))) Ω)
    (hA : A.Solves T (IdomAnswer orR)) :
    (Fintype.card X : ℝ) * Fintype.card Y ≤ 3 * T :=
  classical_dominators_lower_bound T A hA

/-- **Theorem 3, lower bound for flow-graph bridges, quantum matrix model.** -/
theorem theorem3_lower_bridges_quantum (h : DHHM_Thm23) :
    ∃ c : ℝ, 0 < c ∧ ∃ n₀ : ℕ, ∀ n, n₀ ≤ n → ∀ (v₀ : Fin n) (S : Type) [Fintype S] [DecidableEq S] (T : ℕ)
      (A : QAlg ((Fin n ⊕ Fin n) × (Fin n ⊕ Fin n)) Bool S (Finset ((Fin n ⊕ Fin n) × (Fin n ⊕ Fin n))) T),
        A.Solves (BridgeAnswer (.inl v₀)) → c * (n : ℝ) ^ (3 / 2 : ℝ) ≤ T :=
  bridges_lower_bound h

/-- **Theorem 3, lower bound for strong bridges, quantum matrix model.** -/
theorem theorem3_lower_strongBridges_quantum (h : DHHM_Thm23) :
    ∃ c : ℝ, 0 < c ∧ ∃ n₀ : ℕ, ∀ n, n₀ ≤ n → ∀ (v₀ : Fin n) (S : Type) [Fintype S] [DecidableEq S] (T : ℕ)
      (A : QAlg ((Fin n ⊕ NewV v₀) × (Fin n ⊕ NewV v₀)) Bool S
        (Finset ((Fin n ⊕ NewV v₀) × (Fin n ⊕ NewV v₀))) T),
        A.Solves StrongBridgeAnswer → c * (n : ℝ) ^ (3 / 2 : ℝ) ≤ T :=
  strongBridges_lower_bound h

/-- **Theorem 3, lower bound for strong articulation points, quantum matrix model.** -/
theorem theorem3_lower_saps_quantum (h : DHHM_Thm23) :
    ∃ c : ℝ, 0 < c ∧ ∃ n₀ : ℕ, ∀ n, n₀ ≤ n → ∀ (v₀ : Fin n) (S : Type) [Fintype S] [DecidableEq S] (T : ℕ)
      (A : QAlg ((Fin n ⊕ (NewV v₀ ⊕ NewV v₀)) × (Fin n ⊕ (NewV v₀ ⊕ NewV v₀))) Bool S
        (Finset (Fin n ⊕ (NewV v₀ ⊕ NewV v₀))) T),
        A.Solves SAPAnswer → c * (n : ℝ) ^ (3 / 2 : ℝ) ≤ T :=
  saps_lower_bound h

/-- **Theorem 3, lower bound for flow-graph bridges, classical matrix model.** -/
theorem theorem3_lower_bridges_classical (h : ClassicalConnectivity) :
    ∃ c : ℝ, 0 < c ∧ ∃ n₀ : ℕ, ∀ n, n₀ ≤ n → ∀ (v₀ : Fin n) (Ω : Type) [Fintype Ω] (T : ℕ)
      (A : RandAlg ((Fin n ⊕ Fin n) × (Fin n ⊕ Fin n)) (Finset ((Fin n ⊕ Fin n) × (Fin n ⊕ Fin n))) Ω),
        A.Solves T (BridgeAnswer (.inl v₀)) → c * (n : ℝ) ^ 2 ≤ T :=
  classical_bridges_lower_bound h

/-- **Theorem 3, lower bound for strong bridges, classical matrix model.** -/
theorem theorem3_lower_strongBridges_classical (h : ClassicalConnectivity) :
    ∃ c : ℝ, 0 < c ∧ ∃ n₀ : ℕ, ∀ n, n₀ ≤ n → ∀ (v₀ : Fin n) (Ω : Type) [Fintype Ω] (T : ℕ)
      (A : RandAlg ((Fin n ⊕ NewV v₀) × (Fin n ⊕ NewV v₀))
        (Finset ((Fin n ⊕ NewV v₀) × (Fin n ⊕ NewV v₀))) Ω),
        A.Solves T StrongBridgeAnswer → c * (n : ℝ) ^ 2 ≤ T :=
  classical_strongBridges_lower_bound h

/-- **Theorem 3, lower bound for strong articulation points, classical matrix model.** -/
theorem theorem3_lower_saps_classical (h : ClassicalConnectivity) :
    ∃ c : ℝ, 0 < c ∧ ∃ n₀ : ℕ, ∀ n, n₀ ≤ n → ∀ (v₀ : Fin n) (Ω : Type) [Fintype Ω] (T : ℕ)
      (A : RandAlg ((Fin n ⊕ (NewV v₀ ⊕ NewV v₀)) × (Fin n ⊕ (NewV v₀ ⊕ NewV v₀)))
        (Finset (Fin n ⊕ (NewV v₀ ⊕ NewV v₀))) Ω),
        A.Solves T SAPAnswer → c * (n : ℝ) ^ 2 ≤ T :=
  classical_saps_lower_bound h

end Dominators
