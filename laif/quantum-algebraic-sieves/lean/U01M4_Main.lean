import Mathlib
import QuantumSieveRun
import U01ZB_KPath
import U01M4_Count

open scoped Classical

/-!
# The marginal count of admissible colourings of a path placed injectively in a vertex set

For `p` an injective placement of the `6 t` path positions in a finite set `V`, the number of
two-colourings of `V` whose restriction to the path is admissible is exactly the fraction
`kpathP t` of all colourings.
-/

namespace U01M4

theorem lemma7_count {V : Type*} [Fintype V] [DecidableEq V] (t : ℕ) (p : Fin (6 * t) ↪ V) :
    (Finset.univ.filter (fun π : V → Bool => U01ZB.kpAdm t (π ∘ p))).card * 2 ^ (6 * t) =
      Fintype.card (V → Bool) * (Finset.univ.filter (U01ZB.kpAdm t)).card :=
  card_filter_split p (U01ZB.kpAdm t)

theorem lemma7_frac {V : Type*} [Fintype V] [DecidableEq V] (t : ℕ) (p : Fin (6 * t) ↪ V) :
    QuantumSieveRun.kpathP t * (Fintype.card (V → Bool) : ℝ) =
      (Finset.univ.filter (fun π : V → Bool => U01ZB.kpAdm t (π ∘ p))).card := by
  have h := lemma7_count t p
  have hc : (Finset.univ.filter (U01ZB.kpAdm t)).card =
      (3 * t + 1).choose (2 * t) * (3 * t - 1).choose t := U01ZB.kpAdm_card t
  unfold QuantumSieveRun.kpathP
  rw [hc] at h
  have h' : (((Finset.univ.filter (fun π : V → Bool => U01ZB.kpAdm t (π ∘ p))).card : ℕ) : ℝ)
      * 2 ^ (6 * t) = (Fintype.card (V → Bool) : ℝ) *
        (((3 * t + 1).choose (2 * t) * (3 * t - 1).choose t : ℕ) : ℝ) := by exact_mod_cast h
  have hp : (0 : ℝ) < 2 ^ (6 * t) := by positivity
  field_simp
  linarith

/-- Non-vacuity: six vertices, `t = 1`, identity placement; the count is 12 of 64. -/
theorem nonvac_count :
    (Finset.univ.filter (fun π : Fin 6 → Bool =>
      U01ZB.kpAdm 1 (π ∘ (Function.Embedding.refl (Fin 6))))).card = 12 := by
  have h := lemma7_count (V := Fin 6) 1 (Function.Embedding.refl (Fin 6))
  rw [U01ZB.kpAdm_card] at h
  simp at h
  have e : Nat.choose 4 2 = 6 := by decide
  rw [e] at h
  omega

theorem nonvac_frac :
    QuantumSieveRun.kpathP 1 * 64 = 12 := by
  have h := lemma7_frac (V := Fin 6) 1 (Function.Embedding.refl (Fin 6))
  have h2 := nonvac_count
  simp [Fintype.card_fun] at h
  norm_num at h
  rw [h]
  exact_mod_cast h2

/-- Failing case: for a constant placement of the six positions in `Fin 5`, no colouring of
the vertices is admissible, so the count formula fails (`0 * 64 ≠ 32 * 12`). -/
theorem failing_count :
    (Finset.univ.filter (fun π : Fin 5 → Bool =>
      U01ZB.kpAdm 1 (π ∘ (fun _ : Fin (6 * 1) => (0 : Fin 5))))).card = 0 := by
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro π _ h
  have h1 := h.1
  have : (π ∘ fun _ : Fin (6 * 1) => (0 : Fin 5)) = fun _ => π 0 := rfl
  rw [this] at h1
  cases hπ : π 0 <;> simp [hπ, List.ofFn_const, List.count_replicate] at h1

theorem failing_formula :
    ¬ ((Finset.univ.filter (fun π : Fin 5 → Bool =>
        U01ZB.kpAdm 1 (π ∘ (fun _ : Fin (6 * 1) => (0 : Fin 5))))).card * 2 ^ (6 * 1) =
      Fintype.card (Fin 5 → Bool) * (Finset.univ.filter (U01ZB.kpAdm 1)).card) := by
  rw [failing_count, U01ZB.kpAdm_card]
  have e : Nat.choose 4 2 = 6 := by decide
  simp [e]

end U01M4
