import U01CM_Packing
import U01C10_Main
import U01C12_NonVacuity

/-!
Lean: cost model with named primitive costs.

* BBHT search iterations, checks, reflection gates and input wires.
* Reversible summand evaluation, addition, zero testing and scratch wires.
* Counting, partition decoding and index registers.

For a polynomial primitive allowance B, K trials and D evaluations per
label subset, the budgets are 42 K / √P queries, 420 B K D 2^L / √P
gates, 3 B qubits and zero quantum random access queries.
-/

namespace U01CM
noncomputable section

variable {c : Parts} {B : ℕ}

section Run
open U01C10
variable {X K σ : Type*} [DecidableEq K] [DecidableEq σ] [Fintype σ]

/-- One reversible query over the powerset of K' and the fraction of
nonzero evaluations for admissible and inadmissible inputs. -/
theorem C10 (hB : BBHT c B) (hA : Reversible c B) (hC : Counting c B)
    {F : Type*} [Field F] [Fintype F] [DecidableEq F] [CharP F 2]
    (K' : Finset K) (Xs : Finset X) (S : X → Finset K) (hS : ∀ x ∈ Xs, S x ⊆ K')
    (μ : X → σ →₀ ℕ) (good : X → Prop) [DecidablePred good] (φ : X → X)
    (hmem : ∀ x ∈ Xs, S x = K' → ¬ good x → φ x ∈ Xs ∧ S (φ x) = K' ∧ ¬ good (φ x))
    (hinv : ∀ x ∈ Xs, S x = K' → ¬ good x → φ (φ x) = x)
    (hne : ∀ x ∈ Xs, S x = K' → ¬ good x → φ x ≠ x)
    (hm : ∀ x ∈ Xs, S x = K' → ¬ good x → μ (φ x) = μ x)
    (hinj : Set.InjOn μ (goodSet K' Xs S good)) (D : ℕ)
    (hD : ∀ x ∈ goodSet K' Xs S good, (μ x).sum (fun _ e => e) ≤ D) :
    Single (run c K'.card 1) B K'.card 1 ∧
    ((goodSet K' Xs S good = ∅) → ∀ p : σ → F, sieveVal K' Xs S μ p = 0) ∧
    ((goodSet K' Xs S good).Nonempty → 2 * D ≤ Fintype.card F →
      Fintype.card F ^ Fintype.card σ ≤
        2 * (Finset.univ.filter (fun p : σ → F => sieveVal K' Xs S μ p ≠ 0)).card) := by
  exact ⟨single_bound hB hA hC K'.card 1 le_rfl,
    run_theorem K' Xs S hS μ good φ hmem hinv hne hm hinj D hD⟩

end Run

/-- Summing over starts in a single accumulator gives zero in
characteristic two. One extra zero summand covers the empty graph. -/
theorem C12 (hB : BBHT c B) (hA : Reversible c B) (hC : Counting c B)
    {V R : Type*} [Fintype V] [DecidableEq V] [CommRing R] [CharP R 2]
    (G : SimpleGraph V) [DecidableRel G.Adj] (V1 : Finset V) {m : ℕ} (hm : 1 ≤ m)
    (k1 l2 : ℕ) (x : Sym2 V → R) (y : V → Fin k1 → R) (z : Sym2 V → Fin l2 → R) :
    Single (run c (k1 + l2) (Fintype.card V + 1)) B (k1 + l2) (Fintype.card V + 1) ∧
    ∑ s : V, U01C12.startSum G V1 m k1 l2 x y z s = 0 :=
  ⟨single_bound hB hA hC _ _ (by omega), U01C12.sum_startSum_eq_zero G V1 hm k1 l2 x y z⟩

end
end U01CM
