import Mathlib
import U04V2_Gate

/-!
# The Hadamard layer

Hadamard gates on all qubits map the basis state of the zero configuration to the uniform
superposition with amplitude `(√2)^{-w}`.
-/

open Complex

namespace U04V2

theorem had_step {w : ℕ} (a : Fin w) (S : Finset (Fin w)) (ha : a ∉ S) (c : ℂ) (ψ : St w)
    (hψ : ∀ z, ψ z = if ∀ j, j ∉ S → z j = false then c else 0) (z : Fin w → Bool) :
    (QGate.had a).apply ψ z =
      if ∀ j, j ∉ insert a S → z j = false then c * ((Real.sqrt 2 : ℂ))⁻¹ else 0 := by
  have h1 : ψ (Function.update z a true) = 0 := by
    rw [hψ]
    have : ¬ ∀ j, j ∉ S → Function.update z a true j = false := by
      intro h; have := h a ha; simp at this
    simp [this]
  have h2 : ψ (Function.update z a false) =
      if ∀ j, j ∉ insert a S → z j = false then c else 0 := by
    rw [hψ]
    have : (∀ j, j ∉ S → Function.update z a false j = false) ↔
        ∀ j, j ∉ insert a S → z j = false := by
      constructor
      · intro h j hj
        have hja : j ≠ a := fun e => hj (by simp [e])
        have := h j (fun hS => hj (by simp [hS]))
        simpa [hja] using this
      · intro h j hj
        by_cases hja : j = a
        · simp [hja]
        · have := h j (by simp [hja, hj])
          simpa [hja] using this
    simp only [this]
  simp only [QGate.apply, h1, h2, mul_zero, add_zero]
  split_ifs <;> simp [div_eq_mul_inv]

theorem had_layer {w : ℕ} (l : List (Fin w)) (hl : l.Nodup) (S : Finset (Fin w))
    (hS : ∀ a ∈ l, a ∉ S) (c : ℂ) (ψ : St w)
    (hψ : ∀ z, ψ z = if ∀ j, j ∉ S → z j = false then c else 0) (z : Fin w → Bool) :
    QCirc.run (l.map QGate.had) ψ z =
      if ∀ j, j ∉ S → j ∉ l → z j = false then c * ((Real.sqrt 2 : ℂ))⁻¹ ^ l.length else 0 := by
  induction l generalizing S c ψ with
  | nil => simp [hψ, run_nil]
  | cons a l ih =>
    have ha : a ∉ S := hS a (by simp)
    have hl' := List.nodup_cons.mp hl
    rw [List.map_cons, run_cons]
    rw [ih hl'.2 (insert a S) (fun b hb => by
        simp only [Finset.mem_insert, not_or]
        exact ⟨fun h => hl'.1 (h ▸ hb), hS b (by simp [hb])⟩) (c * ((Real.sqrt 2 : ℂ))⁻¹) _
        (had_step a S ha c ψ hψ)]
    have e : (∀ j, j ∉ insert a S → j ∉ l → z j = false) ↔
        (∀ j, j ∉ S → j ∉ a :: l → z j = false) := by
      constructor
      · intro h j hjS hjl
        simp only [List.mem_cons, not_or] at hjl
        exact h j (by simp [hjl.1, hjS]) hjl.2
      · intro h j hjS hjl
        simp only [Finset.mem_insert, not_or] at hjS
        exact h j hjS.2 (by simp [hjS.1, hjl])
    simp only [e, List.length_cons, pow_succ]
    split_ifs <;> ring

/-- The Hadamard layer maps the zero configuration to the uniform superposition. -/
theorem hadAll_run (w : ℕ) (z : Fin w → Bool) :
    QCirc.run (hadAll w) (basis (fun _ => false)) z = ((Real.sqrt 2 : ℂ))⁻¹ ^ w := by
  have := had_layer (List.finRange w) (List.nodup_finRange w) ∅ (by simp) 1 (basis fun _ => false)
    (fun z => by
      simp only [basis, Finset.notMem_empty, not_false_eq_true, forall_const]
      by_cases h : z = fun _ => false
      · simp [h]
      · have : ¬ ∀ j, z j = false := fun hh => h (funext hh)
        simp [h, this]) z
  simpa [hadAll] using this

end U04V2
