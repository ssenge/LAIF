import Mathlib
import CycA
import U12T1_Gram
import U12T1_Hn
import U12T1_Solver
import U12T1_Thm1
set_option linter.unusedSimpArgs false
set_option linter.deprecated false
/-! Non-vacuity of Theorem 1.

* The hypotheses hold together on the lattice of rank `0` (module lattice of conductor `4` and
  rank `0`).
* The conclusion on the terms of the filtration fails for a filtration that is not canonical
  (conductor `12`, `k = 1`).
* The conclusion on correctness fails for an output that is not correct (conductor `12`).
-/
open CycA Polynomial

namespace U12T1

/-- The zero lattice with the zero form. -/
def triv : EucLat where
  Λ := PUnit
  B := 0
  symm := fun _ _ => rfl
  pos := fun x hx => absurd (Subsingleton.elim x 0) hx

instance : Subsingleton triv.Λ := inferInstanceAs (Subsingleton PUnit)

/-- The module lattice of conductor `4` and rank `0` on the zero lattice. -/
def trivMod : ModLat triv (2 ^ 2 * 1) 0 where
  ζ := 0
  iso := fun _ _ => rfl
  root := LinearMap.ext fun _ => Subsingleton.elim _ _
  rank := by
    simp only [zero_mul]
    exact Module.finrank_zero_of_subsingleton

/-- A solver returning the same output for every lattice. -/
def constSolver : Solver := fun L _ _ _ => (⟨fun _ => ⊥, 0, fun _ => 0, fun _ _ => 0⟩, 0)

theorem isHN_of_subsingleton (L : EucLat) [Subsingleton L.Λ] : IsHN L (fun _ => (⊥ : Submodule ℤ L.Λ)) := by
  refine ⟨rfl, 0, fun i _ => Subsingleton.elim _ _, fun i _ n x _ _ => Subsingleton.elim _ _,
    fun i hi => absurd hi (Nat.not_lt_zero _), fun i hi => absurd hi (Nat.not_lt_zero _),
    fun i hi => absurd hi (by omega)⟩

/-- The constant output is correct on every lattice with one point. -/
theorem constOut_correct (L : EucLat) [Subsingleton L.Λ] (γ : ℝ) :
    Correct L γ (⟨fun _ => ⊥, 0, fun _ => 0, fun _ _ => 0⟩ : Out L) := by
  have hn : ∀ x : L.Λ, nrm L x = 0 := fun x => by rw [Subsingleton.elim x 0]; simp [nrm]
  have h0 : Module.finrank ℤ L.Λ = 0 := Module.finrank_zero_of_subsingleton
  have : IsEmpty (Fin (Module.finrank ℤ L.Λ)) := ⟨fun i => by have := i.2; omega⟩
  refine ⟨isHN_of_subsingleton L, ⟨fun h => ?_, fun v hv => absurd (Subsingleton.elim v 0) hv⟩,
    ⟨linearIndependent_empty_type, fun w _ i => isEmptyElim i⟩, ?_⟩
  · exact absurd (inferInstance : Subsingleton L.Λ) (not_subsingleton_iff_nontrivial.2 h)
  · intro x N _ y; simp [hn]

theorem triv_thmAB : ThmAB (fun _ _ => 1) (fun _ _ => 0) constSolver triv :=
  fun _ _ _ _ => ⟨constOut_correct triv _, le_rfl⟩

theorem triv_unique : HNUnique triv := fun _ _ _ _ => Subsingleton.elim _ _

/-- The hypotheses of `theorem1` hold together, on a module lattice of conductor `4`, rank `0`. -/
theorem theorem1_hyps_satisfiable :
    ∃ (γ : ℕ → ℕ → ℝ) (T : ℕ → ℕ → ℕ) (S : Solver) (L : EucLat) (C : ℝ),
      ThmAB γ T S L ∧ HNUnique L ∧ (∀ n' k', 1 ≤ n' → 1 ≤ k' → γ n' k' ≤ C * ((k' : ℝ) * n')) ∧
      Nonempty (ModLat L (2 ^ 2 * 1) 0) :=
  ⟨fun _ _ => 1, fun _ _ => 0, constSolver, triv, 1, triv_thmAB, triv_unique,
    fun n' k' hn hk => by
      have h1 : (1 : ℝ) ≤ k' := by exact_mod_cast hk
      have h2 : (1 : ℝ) ≤ n' := by exact_mod_cast hn
      nlinarith,
    ⟨trivMod⟩⟩

/-- The terms of the filtration are not `ℤ[ζ]`-stable for an arbitrary filtration: the canonical
filtration hypothesis is needed (conductor `12`, `k = 1`). -/
theorem stability_needs_canonical :
    ¬ ∀ (F : ℕ → Submodule ℤ euc12.Λ) (i : ℕ) (p : ℤ[X]) (x : euc12.Λ), x ∈ F i →
        aeval mod12.ζ p x ∈ F i := by
  intro h
  have e0 : (Pi.single 0 1 : Fin 4 → ℤ) ∈ Submodule.span ℤ {(Pi.single 0 1 : Fin 4 → ℤ)} :=
    Submodule.subset_span rfl
  have := h (fun _ => Submodule.span ℤ {(Pi.single 0 1 : Fin 4 → ℤ)}) 0 X _ e0
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1 this
  rw [Polynomial.aeval_X] at hc
  have h4 : (mod12.ζ (Pi.single 0 1 : Fin 4 → ℤ)) 3 = 1 := by
    show (Z12.mulVec (Pi.single 0 1)) 3 = 1
    simp [Z12, Matrix.mulVec, dotProduct, Fin.sum_univ_four, Pi.single_apply]
  have h3 := congrFun hc 3
  rw [h4] at h3
  change (c • (Pi.single 0 1 : Fin 4 → ℤ)) 3 = 1 at h3
  simp [Pi.single_apply] at h3

/-- The constant output is not correct on a lattice of positive rank: a correct output of SVP
is nonzero. -/
theorem constOut_not_correct (γ : ℝ) :
    ¬ Correct euc12 γ (⟨fun _ => ⊥, 0, fun _ => 0, fun _ _ => 0⟩ : Out euc12) := by
  rintro ⟨_, ⟨h, _⟩, _⟩
  exact h (inferInstanceAs (Nontrivial (Fin 4 → ℤ))) rfl

end U12T1
