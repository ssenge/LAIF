import Mathlib

/-!
# Canonical form of a network under hidden-unit permutations

Sorting the units of a layer by a key of their incoming weights is invariant under permutations of the units
whenever the keys are pairwise different. For two hidden layers, sorting the first layer, permuting the columns of
the second layer accordingly and then sorting the second layer gives a form that does not change when the hidden units
of both layers are permuted.
-/

open Tuple

namespace ThetaLatent

theorem sort_comp_perm {n : ℕ} {α : Type*} [LinearOrder α] (f : Fin n → α) (hf : Function.Injective f)
    (σ : Equiv.Perm (Fin n)) : sort (f ∘ σ) = σ.symm * sort f := by
  symm
  rw [eq_sort_iff]
  refine ⟨?_, fun i j hij h => ?_⟩
  · have : (f ∘ σ) ∘ ⇑(σ.symm * sort f) = f ∘ sort f := by ext i; simp
    rw [this]; exact monotone_sort f
  · have h' : f (sort f i) = f (sort f j) := by simpa using h
    have : i = j := (sort f).injective (hf h')
    subst this
    exact le_rfl

/-- The units (rows) of a layer reordered by sorting a key of the rows. -/
def canonRows {n : ℕ} {X α : Type*} [LinearOrder α] (g : X → α) (M : Fin n → X) : Fin n → X :=
  M ∘ sort (g ∘ M)

/-- **Invariance, one layer.** If the keys of the rows are pairwise different, the sorted form does not depend on the
order of the rows. -/
theorem canonRows_perm {n : ℕ} {X α : Type*} [LinearOrder α] (g : X → α) (M : Fin n → X)
    (hinj : Function.Injective (g ∘ M)) (σ : Equiv.Perm (Fin n)) : canonRows g (M ∘ σ) = canonRows g M := by
  unfold canonRows
  have h : g ∘ (M ∘ σ) = (g ∘ M) ∘ σ := rfl
  rw [h, sort_comp_perm _ hinj σ]
  ext i; simp

/-- Content: without distinct keys the sorted form can depend on the order. Two rows with equal keys. -/
theorem canonRows_not_invariant : ∃ (M : Fin 2 → ℕ) (σ : Equiv.Perm (Fin 2)),
    canonRows (fun _ : ℕ => 0) (M ∘ σ) ≠ canonRows (fun _ : ℕ => 0) M := by
  have hs : ∀ (M : Fin 2 → ℕ), sort ((fun _ : ℕ => 0) ∘ M) = 1 := by
    intro M
    symm
    rw [eq_sort_iff]
    refine ⟨fun a b _ => le_rfl, fun i j hij _ => ?_⟩
    simpa using hij
  refine ⟨![0, 1], Equiv.swap 0 1, fun h => ?_⟩
  unfold canonRows at h
  rw [hs, hs] at h
  have := congrFun h 0
  simp at this

/-! ### Two hidden layers -/

/-- A network with two hidden layers of widths `n` and `m`, input dimension `d` and output dimension `o`. -/
@[ext] structure MLP2 (d n m o : ℕ) where
  W1 : Fin n → Fin d → ℝ
  W2 : Fin m → Fin n → ℝ
  W3 : Fin o → Fin m → ℝ

/-- Permute the hidden units of layer one by `σ₁` and of layer two by `σ₂`. -/
def MLP2.act {d n m o : ℕ} (N : MLP2 d n m o) (σ₁ : Equiv.Perm (Fin n)) (σ₂ : Equiv.Perm (Fin m)) : MLP2 d n m o :=
  ⟨fun a c => N.W1 (σ₁ a) c, fun a b => N.W2 (σ₂ a) (σ₁ b), fun r a => N.W3 r (σ₂ a)⟩

/-- Sort layer one by a key of its incoming weights, permute the columns of layer two the same way, sort layer two by
a key of its rows, and permute the columns of the output layer the same way. -/
def MLP2.canon {d n m o : ℕ} {α : Type*} [LinearOrder α] (g₁ : (Fin d → ℝ) → α) (g₂ : (Fin n → ℝ) → α)
    (N : MLP2 d n m o) : MLP2 d n m o :=
  ⟨N.W1 ∘ sort (g₁ ∘ N.W1),
   (fun a b => N.W2 a (sort (g₁ ∘ N.W1) b)) ∘ sort (g₂ ∘ fun a b => N.W2 a (sort (g₁ ∘ N.W1) b)),
   fun r a => N.W3 r (sort (g₂ ∘ fun a b => N.W2 a (sort (g₁ ∘ N.W1) b)) a)⟩

/-- **Invariance, two hidden layers.** If the keys of the units of layer one are pairwise different, and so are the
keys of the units of layer two after the columns have been reordered, the canonical form does not change when the
hidden units of both layers are permuted. -/
theorem MLP2.canon_act {d n m o : ℕ} {α : Type*} [LinearOrder α] (g₁ : (Fin d → ℝ) → α) (g₂ : (Fin n → ℝ) → α)
    (N : MLP2 d n m o) (h₁ : Function.Injective (g₁ ∘ N.W1))
    (h₂ : Function.Injective (g₂ ∘ fun a b => N.W2 a (sort (g₁ ∘ N.W1) b)))
    (σ₁ : Equiv.Perm (Fin n)) (σ₂ : Equiv.Perm (Fin m)) :
    (N.act σ₁ σ₂).canon g₁ g₂ = N.canon g₁ g₂ := by
  have t1 : sort (g₁ ∘ fun a c => N.W1 (σ₁ a) c) = σ₁.symm * sort (g₁ ∘ N.W1) :=
    sort_comp_perm (g₁ ∘ N.W1) h₁ σ₁
  have t2 : sort (g₂ ∘ fun a b => N.W2 (σ₂ a) (sort (g₁ ∘ N.W1) b)) =
      σ₂.symm * sort (g₂ ∘ fun a b => N.W2 a (sort (g₁ ∘ N.W1) b)) :=
    sort_comp_perm (g₂ ∘ fun a b => N.W2 a (sort (g₁ ∘ N.W1) b)) h₂ σ₂
  ext a c <;> simp [MLP2.canon, MLP2.act, t1, t2]

/-- Non-vacuity: the hypotheses hold for a network with pairwise different unit keys. -/
example : ∃ N : MLP2 1 2 2 1, Function.Injective ((fun v : Fin 1 → ℝ => v 0) ∘ N.W1) ∧
    Function.Injective ((fun v : Fin 2 → ℝ => v 0) ∘ fun a b => N.W2 a (sort ((fun v : Fin 1 → ℝ => v 0) ∘ N.W1) b)) := by
  refine ⟨⟨fun a _ => (a : ℕ), fun a _ => (a : ℕ), fun _ _ => 0⟩, ?_, ?_⟩ <;>
  · intro a b h
    have h' : ((a : ℕ) : ℝ) = ((b : ℕ) : ℝ) := h
    exact Fin.ext (by exact_mod_cast h')

end ThetaLatent
