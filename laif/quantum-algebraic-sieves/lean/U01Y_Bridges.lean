import U01Y_Run
import U01CM_Instances

/-!
Lean: cost model with named primitive costs.
The primitives are summand computation, addition, zero testing,
partition decoding, reflection and register widths.
-/

namespace U01Y
noncomputable section
open Finset U01CM
open scoped Classical

variable {c : Parts} {B : ℕ}

section Circuit
open U01C11

def circuitTest (D : RunData) : Test := ⟨D.b, circuitMarks D⟩

/-- A trial with at most m queries per random round includes the
verification query. The oracle scratch wires are shared between terms. -/
theorem circuit_bound (D : RunData) (sdec : ℕ) (hd : D.Dec.size ≤ sdec)
    (ht : ∀ m, (D.T m).size ≤ D.st) (hb : 3 ≤ D.b)
    (sol : Prop) (P δ : ℝ) (hp : 0 < P) (hu : P ≤ 1) (hδ : 0 < δ)
    (hr : Promise (circuitTest D) P sol) (hs : U01Y.BBHT (circuitTest D) P) :
    let K := ⌈Real.logb 2 (2 / δ)⌉₊
    (¬ sol → accept (circuitTest D) P K = 0) ∧
    (sol → 1 - δ / 2 ≤ accept (circuitTest D) P K) ∧
    D.oracle.length + (U01C11.reflect D.b hb).length ≤ Gf D sdec + 6 * D.b ∧
    (queries P K : ℝ) * ((Gf D sdec + 6 * D.b : ℕ) : ℝ) ≤
      42 * K * ((Gf D sdec + 6 * D.b : ℕ) : ℝ) / Real.sqrt P ∧
    ∀ g ∈ D.oracle, ∀ j, g.touches j →
      j < D.b + D.ρ + D.r + 1 + max (max sdec D.st) (max (2 * D.r) D.b) := by
  intro K
  have ha := decide_test _ _ K _ hp hu hs hr.1 hr.2
  refine ⟨ha.2.1, fun h => (sub_le_sub_left (half_pow_le δ hδ) 1).trans (ha.2.2 h),
    iteration_gates D sdec hd ht hb, ?_, ?_⟩
  · have hq : (queries P K : ℝ) ≤ 42 * K / Real.sqrt P :=
      (Nat.cast_le.mpr (query_bound unitCosts P K hp hu)).trans (calls_bound unit_search K P hp hu)
    rw [← div_mul_eq_mul_div]
    exact mul_le_mul_of_nonneg_right hq (Nat.cast_nonneg _)
  · exact oracle_wires D (max (max sdec D.st) (max (2 * D.r) D.b))
      (hd.trans (by omega)) (fun m => (ht m).trans (by omega)) (by omega)

end Circuit

section Runs
open QuantumSieveRun

theorem search_runs {Ω W : Type} [Fintype Ω] [Nonempty Ω] [Fintype W] {L M d : ℕ}
    (F : Type*) [Field F] [Fintype F] [CharP F 2] (R : RunModel Ω W L M d)
    (P δ : ℝ) (hp : 0 < P) (hu : P ≤ 1) (hδ : 0 < δ)
    (hadm : (∃ w, R.Sol w) → AdmFrac R P) (hf : 2 * d ≤ Fintype.card F)
    (h : Costs c B) (hb : U01Y.BBHT (runs F R) P) :
    let K := ⌈Real.logb 2 (2 / δ)⌉₊
    (¬ (∃ w, R.Sol w) → accept (runs F R) P K = 0) ∧
    ((∃ w, R.Sol w) → 1 - δ / 2 ≤ accept (runs F R) P K) ∧
    queries P K ≤ calls (allowance c) P K ∧
    Single (run (allowance c) L 1) B L 1 ∧
    Fits (search (allowance c) L 1 P K) B K P (2 ^ L / Real.sqrt P) :=
  U01Y.C11 h _ _ L P δ hp hu hδ (run_promise F R P hp hadm hf) hb

end Runs

section Labels
open U01C10

/-- At one fixed partition the full label set gives a binary
register with marked mass at least 1/4 whenever a good term exists. -/
theorem labelled_query {X K σ : Type*} [DecidableEq K] [DecidableEq σ] [Fintype σ]
    (h : Costs c B) {F : Type*} [Field F] [Fintype F] [DecidableEq F] [CharP F 2]
    (J : Finset K) (Xs : Finset X) (S : X → Finset K) (hS : ∀ x ∈ Xs, S x ⊆ J)
    (μ : X → σ →₀ ℕ) (good : X → Prop) [DecidablePred good] (φ : X → X)
    (hmem : ∀ x ∈ Xs, S x = J → ¬ good x → φ x ∈ Xs ∧ S (φ x) = J ∧ ¬ good (φ x))
    (hinv : ∀ x ∈ Xs, S x = J → ¬ good x → φ (φ x) = x)
    (hne : ∀ x ∈ Xs, S x = J → ¬ good x → φ x ≠ x)
    (hm : ∀ x ∈ Xs, S x = J → ¬ good x → μ (φ x) = μ x)
    (hinj : Set.InjOn μ (goodSet J Xs S good)) (D : ℕ)
    (hD : ∀ x ∈ goodSet J Xs S good, (μ x).sum (fun _ e => e) ≤ D)
    (hf : 2 * D ≤ Fintype.card F) :
    Single (run (allowance c) J.card 1) B J.card 1 ∧
    Promise (pack univ (univ.filter fun p : σ → F => sieveVal J Xs S μ p ≠ 0)) 1
      (goodSet J Xs S good).Nonempty := by
  obtain ⟨hb, ha, hc⟩ := costs_spec h
  obtain ⟨hs, hz, hh⟩ := U01CM.C10 (F := F) hb ha hc J Xs S hS μ good φ
    hmem hinv hne hm hinj D hD
  refine ⟨hs, fun hn => ?_, fun hy => ?_⟩
  · have he := hz (not_nonempty_iff_eq_empty.mp hn)
    have hzero : (univ.filter fun p : σ → F => sieveVal J Xs S μ p ≠ 0) = ∅ := by
      ext p; simp [he]
    rw [hzero]; exact pack_empty _
  · refine pack_density univ (univ.filter fun p : σ → F => sieveVal J Xs S μ p ≠ 0)
      (card_pos.mpr univ_nonempty) (subset_univ _) zero_le_one ?_
    rw [one_mul, card_univ, Fintype.card_fun]
    exact_mod_cast hh hy hf

end Labels

/-- A single accumulator over all starts never produces a marked outcome. -/
theorem summed_starts (h : Costs c B)
    {V R : Type*} [Fintype V] [DecidableEq V] [CommRing R] [CharP R 2]
    (G : SimpleGraph V) [DecidableRel G.Adj] (V1 : Finset V) {m : ℕ} (hm : 1 ≤ m)
    (k1 l2 : ℕ) (x : Sym2 V → R) (y : V → Fin k1 → R) (z : Sym2 V → Fin l2 → R) :
    Single (run (allowance c) (k1 + l2) (Fintype.card V + 1)) B (k1 + l2) (Fintype.card V + 1) ∧
    ∀ P K, accept (direct ((∑ s : V, U01C12.startSum G V1 m k1 l2 x y z s) ≠ 0)) P K = 0 := by
  obtain ⟨hb, ha, hc⟩ := costs_spec h
  obtain ⟨hs, hz⟩ := U01CM.C12 hb ha hc G V1 hm k1 l2 x y z
  rw [hz]
  exact ⟨hs, (empty_test (direct ((0 : R) ≠ 0)) (direct_empty (by simp))).2⟩

end
end U01Y
