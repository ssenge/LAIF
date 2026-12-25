import Mathlib.GroupTheory.Perm.Fin
import Mathlib.Data.Set.Lattice.Order
import Mathlib.Data.Set.Lattice.Image
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic

/-!
# Orders in which every point lies outside the closure of the points before it

`H` is a class of subsets of `α`, closed under intersections of nonempty subfamilies, and every
finite set that `H` shatters has at most `d` points. For `k` points inside one member of `H`, at
most `d ^ k` of the `k!` orders are free. Sequences are indexed backwards: index `0` is the newest
point.
-/

namespace ReplayStochastic

variable {α : Type*}

/-- `H` is closed under intersections of nonempty subfamilies. -/
def InterClosed (H : Set (Set α)) : Prop :=
  ∀ S ⊆ H, S.Nonempty → ⋂₀ S ∈ H

/-- Every finite set shattered by `H` has at most `d` points. -/
def VCLe (H : Set (Set α)) (d : ℕ) : Prop :=
  ∀ E : Finset α, (∀ B ⊆ E, ∃ h ∈ H, ∀ x ∈ E, x ∈ h ↔ x ∈ B) → E.card ≤ d

/-- The intersection of all members of `H` that contain `S`. -/
def clos (H : Set (Set α)) (S : Set α) : Set α := ⋂₀ {h | h ∈ H ∧ S ⊆ h}

/-- Every point lies outside the closure of the older points (those with larger index). -/
def Free (H : Set (Set α)) {k : ℕ} (z : Fin k → α) : Prop :=
  ∀ j, z j ∉ clos H (z '' {i | j < i})

lemma subset_clos (H : Set (Set α)) (S : Set α) : S ⊆ clos H S :=
  fun _ hx _ hh => hh.2 hx

lemma clos_mono (H : Set (Set α)) {S U : Set α} (h : S ⊆ U) : clos H S ⊆ clos H U :=
  fun _ hx t ht => hx t ⟨ht.1, h.trans ht.2⟩

lemma clos_mem {H : Set (Set α)} (hH : InterClosed H) {S h : Set α} (hh : h ∈ H) (hS : S ⊆ h) :
    clos H S ∈ H :=
  hH _ (fun _ ht => ht.1) ⟨h, hh, hS⟩

open Classical in
/-- At most `d` of the points lie outside the closure of the others. -/
lemma card_extreme_le {H : Set (Set α)} {d : ℕ} (hH : InterClosed H) (hd : VCLe H d) {k : ℕ}
    (z : Fin k → α) {h : Set α} (hh : h ∈ H) (hz : ∀ i, z i ∈ h) :
    (Finset.univ.filter fun p => z p ∉ clos H (z '' {p}ᶜ)).card ≤ d := by
  set E := Finset.univ.filter fun p => z p ∉ clos H (z '' {p}ᶜ) with hE
  have hinj : Set.InjOn z E := by
    intro p hp q _ hpq
    by_contra hne
    exact (Finset.mem_filter.1 hp).2
      (subset_clos H _ ⟨q, fun h' => hne h'.symm, hpq.symm⟩)
  rw [← Finset.card_image_of_injOn hinj]
  refine hd _ fun B _ => ?_
  refine ⟨clos H (z '' {i | i ∈ E → z i ∈ B}), clos_mem hH hh ?_, ?_⟩
  · rintro _ ⟨i, -, rfl⟩; exact hz i
  · intro x hx
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 hx
    refine ⟨fun hc => ?_, fun hB => subset_clos H _ ⟨p, fun _ => hB, rfl⟩⟩
    by_contra hB
    refine (Finset.mem_filter.1 hp).2 (clos_mono H (Set.image_mono ?_) hc)
    rintro i hi rfl
    exact hB (hi hp)

open Classical in
/-- **Counting lemma.** At most `d ^ k` orders of `k` points of a member of `H` are free. -/
theorem card_free_orders_le {H : Set (Set α)} {d : ℕ} (hH : InterClosed H) (hd : VCLe H d)
    {h : Set α} (hh : h ∈ H) :
    ∀ {k : ℕ} (z : Fin k → α), (∀ i, z i ∈ h) →
      (Finset.univ.filter fun σ : Equiv.Perm (Fin k) => Free H (z ∘ σ)).card ≤ d ^ k
  | 0, z, _ => by
      simpa using Finset.card_le_univ
        (Finset.univ.filter fun σ : Equiv.Perm (Fin 0) => Free H (z ∘ σ))
  | k + 1, z, hz => by
      set X := Finset.univ.filter fun p => z p ∉ clos H (z '' {p}ᶜ)
      let w : Fin (k + 1) → Fin k → α := fun p i => z (Equiv.swap 0 p i.succ)
      let Y : Fin (k + 1) → Finset (Equiv.Perm (Fin k)) := fun p =>
        Finset.univ.filter fun e => Free H (w p ∘ e)
      have key : (Finset.univ.filter fun σ : Equiv.Perm (Fin (k + 1)) => Free H (z ∘ σ)).card
          ≤ (X.sigma Y).card := by
        refine Finset.card_le_card_of_injOn
          (fun σ => ⟨(Equiv.Perm.decomposeFin σ).1, (Equiv.Perm.decomposeFin σ).2⟩) ?_ ?_
        · intro σ hσ
          have hf : Free H (z ∘ σ) := (Finset.mem_filter.1 hσ).2
          obtain ⟨⟨p, e⟩, rfl⟩ := Equiv.Perm.decomposeFin.symm.surjective σ
          simp only [Equiv.apply_symm_apply, Finset.coe_sigma, Set.mem_sigma_iff, Finset.mem_coe]
          refine ⟨Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩,
            Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩⟩
          · have h0 := hf 0
            rw [Function.comp_apply, Equiv.Perm.decomposeFin_symm_apply_zero] at h0
            refine fun hc => h0 (clos_mono H ?_ hc)
            rintro _ ⟨i, hi, rfl⟩
            obtain ⟨j, rfl⟩ := (Equiv.Perm.decomposeFin.symm (p, e)).surjective i
            refine ⟨j, ?_, rfl⟩
            rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨j, rfl⟩
            · exact absurd (Equiv.Perm.decomposeFin_symm_apply_zero p e) hi
            · exact Fin.succ_pos j
          · intro j hc
            have hj := hf j.succ
            rw [Function.comp_apply, Equiv.Perm.decomposeFin_symm_apply_succ] at hj
            refine hj (clos_mono H ?_ hc)
            rintro _ ⟨i, hi, rfl⟩
            exact ⟨i.succ, Fin.succ_lt_succ_iff.2 hi, by
              simp [w, Equiv.Perm.decomposeFin_symm_apply_succ]⟩
        · intro σ _ τ _ hst
          have h1 := congrArg Sigma.fst hst
          have h2 := eq_of_heq (Sigma.mk.inj_iff.1 hst).2
          exact Equiv.Perm.decomposeFin.injective (Prod.ext h1 h2)
      calc _ ≤ (X.sigma Y).card := key
        _ = ∑ p ∈ X, (Y p).card := Finset.card_sigma _ _
        _ ≤ ∑ _p ∈ X, d ^ k :=
            Finset.sum_le_sum fun p _ => card_free_orders_le hH hd hh (w p) fun _ => hz _
        _ = X.card * d ^ k := by simp
        _ ≤ d * d ^ k := Nat.mul_le_mul_right _ (card_extreme_le hH hd z hh hz)
        _ = d ^ (k + 1) := (pow_succ' d k).symm

end ReplayStochastic
