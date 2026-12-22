import PermBarrier.Defs

/-!
# Assignments that match every neuron outside a set to a neuron of the same type
-/

namespace PermBarrier

open Classical in
/-- If the neurons outside `D` of each type of `A` can be placed injectively into the neurons of the same type of `B`,
there is a permutation of cost at most the mass of `D`. -/
theorem exists_perm_cost_le {m M : ℕ} (A B : Student m M) (D : Finset (Fin m))
    (hD : ∀ j, (Finset.univ.filter fun i => i ∉ D ∧ A.ty i = j).card ≤ (Finset.univ.filter fun l => B.ty l = j).card) :
    ∃ σ : Equiv.Perm (Fin m), cost A B σ ≤ ∑ i ∈ D, A.r i := by
  have hg : ∀ j, ∃ g : {i // i ∉ D ∧ A.ty i = j} ↪ {l // B.ty l = j}, True := by
    intro j
    have := hD j
    obtain ⟨g⟩ := Function.Embedding.nonempty_of_card_le (α := {i // i ∉ D ∧ A.ty i = j})
      (β := {l // B.ty l = j}) (by rw [Fintype.card_subtype, Fintype.card_subtype]; exact this)
    exact ⟨g, trivial⟩
  choose g _ using hg
  let f : {i // i ∉ D} → Fin m := fun x => (g (A.ty x.1) ⟨x.1, x.2, rfl⟩).1
  have hf_ty : ∀ x, B.ty (f x) = A.ty x.1 := fun x => (g (A.ty x.1) ⟨x.1, x.2, rfl⟩).2
  have hf_inj : Function.Injective f := by
    have key : ∀ (j j' : Fin M) (x : {i // i ∉ D ∧ A.ty i = j}) (x' : {i // i ∉ D ∧ A.ty i = j'}),
        (g j x).1 = (g j' x').1 → x.1 = x'.1 := by
      intro j j' x x' h
      have : j = j' := by rw [← (g j x).2, ← (g j' x').2, h]
      subst this
      exact congrArg Subtype.val ((g j).injective (Subtype.ext h))
    intro x x' h
    exact Subtype.ext (key _ _ _ _ h)
  let e : {i // i ∉ D} ≃ {x // x ∈ Set.range f} := Equiv.ofInjective f hf_inj
  refine ⟨e.extendSubtype, ?_⟩
  unfold cost
  refine (Finset.sum_le_sum (g := fun i => if i ∈ D then A.r i else 0) fun i _ => ?_).trans ?_
  · by_cases hi : i ∈ D
    · simp only [hi, ite_true]
      split_ifs
      · exact A.nonneg i
      · exact min_le_left _ _
    · have : e.extendSubtype i = f ⟨i, hi⟩ := by
        rw [Equiv.extendSubtype_apply_of_mem e i hi]; rfl
      simp [hi, this, hf_ty]
  · simp [Finset.sum_ite_mem]

end PermBarrier
