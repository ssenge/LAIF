import GameLB.Upper

/-!
# The two bounds together
-/

namespace GameLB

/-- **Theorems 1 and 3.** For `n` stones the quantum query complexity of `Win(Γ)` is `Θ(n^{3/2})`, given the
adversary bound [2] and the theorem of [5] with constant `C`. -/
theorem win_theta (adv : AdversaryBound) (C : ℝ) (n : ℕ)
    (conv : StateConversionAt C (fun Γ : Tri n → Bool => Γ) winVec) :
    (∀ (A : Algo (Tri n) Bool) (T : ℕ),
        A.Computes T (fun Γ : Tri n → Bool => Γ) (fun Γ => win (game Γ) n) →
        (n : ℝ) * Real.sqrt n / 2100 ≤ T) ∧
    (∃ (A : Algo (Tri n) Bool) (T : ℕ), (T : ℝ) ≤ C * ((n : ℝ) * Real.sqrt n + 1) ∧
        A.Computes T (fun Γ : Tri n → Bool => Γ) (fun Γ => win (game Γ) n)) :=
  ⟨theorem1 adv n, theorem3_top C n conv⟩

/-- **Corollary 2.** The quantum query complexity of membership of the last vertex in the lexicographically first
maximal independent set of a graph on `n + 1` vertices is `Θ(n^{3/2})`, under the same hypotheses. -/
theorem corollary2 (adv : AdversaryBound) (C : ℝ) (n : ℕ)
    (conv : StateConversionAt C
      (fun G : {G : Fin (n + 1) × Fin (n + 1) → Bool // IsGraph G} => G.1) setVec) :
    (∀ (A : Algo (Fin (n + 1) × Fin (n + 1)) Bool) (T : ℕ),
        A.Computes T (fun G : {G : Fin (n + 1) × Fin (n + 1) → Bool // IsGraph G} => G.1)
          (fun G => inL (graph G.1) n) →
        (n : ℝ) * Real.sqrt n / 2100 ≤ T) ∧
    (∃ (A : Algo (Fin (n + 1) × Fin (n + 1)) Bool) (T : ℕ),
        (T : ℝ) ≤ C * ((n : ℝ) * Real.sqrt n + 1) ∧
        A.Computes T (fun G : {G : Fin (n + 1) × Fin (n + 1) → Bool // IsGraph G} => G.1)
          (fun G => inL (graph G.1) n)) :=
  ⟨corollary2_lower adv n, corollary2_upper_last C n conv⟩

end GameLB
