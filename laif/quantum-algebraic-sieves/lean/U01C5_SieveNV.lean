import Mathlib
import U01C5_Sieve

/-!
Existence of a compatible involution for a packing, and the evaluation of the sieve value at
the indicator assignment of a packing.
-/

namespace U01C5

open Finset
open scoped Classical

noncomputable section

variable {U : Type*} [Fintype U] [LinearOrder U]
variable {L : Type*} [Fintype L]
variable {R : Type*} [CommRing R] [CharP R 2] [Nontrivial R]

/-- Traces on `U1` of members of a family with pairwise disjoint traces of size at most two. -/
structure PackingData (F : Finset (Finset U)) (U1 : Finset U) (p0 p1 p2 : ℕ)
    (𝒜 : Finset (Finset U)) : Prop where
  sub : 𝒜 ⊆ F
  disj : ∀ A ∈ 𝒜, ∀ B ∈ 𝒜, A ≠ B → Disjoint A B
  le2 : ∀ A ∈ 𝒜, (A ∩ U1).card ≤ 2
  c0 : (𝒜.filter fun A => (A ∩ U1).card = 0).card = p0
  c1 : (𝒜.filter fun A => (A ∩ U1).card = 1).card = p1
  c2 : (𝒜.filter fun A => (A ∩ U1).card = 2).card = p2

/-- The partner of `u` in a two-point trace, or `u` itself. -/
def partner (U1 : Finset U) (𝒜 : Finset (Finset U)) (u : U) : U :=
  if h : ∃ A ∈ 𝒜, (A ∩ U1).card = 2 ∧ u ∈ A ∩ U1 then
    (((Classical.choose h) ∩ U1).erase u).min' (by
      obtain ⟨hA, h2, hu⟩ := Classical.choose_spec h
      rw [← Finset.card_pos, Finset.card_erase_of_mem hu, h2]; norm_num)
  else u

lemma partner_spec (U1 : Finset U) (𝒜 : Finset (Finset U))
    (hdisj : ∀ A ∈ 𝒜, ∀ B ∈ 𝒜, A ≠ B → Disjoint A B)
    (A : Finset U) (hA : A ∈ 𝒜) (h2 : (A ∩ U1).card = 2) (u : U) (hu : u ∈ A ∩ U1) :
    partner U1 𝒜 u ∈ A ∩ U1 ∧ partner U1 𝒜 u ≠ u := by
  have h : ∃ A ∈ 𝒜, (A ∩ U1).card = 2 ∧ u ∈ A ∩ U1 := ⟨A, hA, h2, hu⟩
  have hc := Classical.choose_spec h
  have hAeq : Classical.choose h = A := by
    by_contra hne
    exact Finset.disjoint_left.1 (hdisj _ hc.1 A hA hne) (Finset.mem_inter.1 hc.2.2).1
      (Finset.mem_inter.1 hu).1
  unfold partner
  rw [dif_pos h]
  set m := ((Classical.choose h ∩ U1).erase u).min' _ with hm
  have hmem : m ∈ (Classical.choose h ∩ U1).erase u := Finset.min'_mem _ _
  rw [hAeq] at hmem
  exact ⟨(Finset.mem_erase.1 hmem).2, (Finset.mem_erase.1 hmem).1⟩

lemma partner_not (U1 : Finset U) (𝒜 : Finset (Finset U)) (u : U)
    (h : ¬ ∃ A ∈ 𝒜, (A ∩ U1).card = 2 ∧ u ∈ A ∩ U1) : partner U1 𝒜 u = u := by
  unfold partner; rw [dif_neg h]

lemma partner_invol (U1 : Finset U) (𝒜 : Finset (Finset U))
    (hdisj : ∀ A ∈ 𝒜, ∀ B ∈ 𝒜, A ≠ B → Disjoint A B) :
    Function.Involutive (partner U1 𝒜) := by
  intro u
  by_cases h : ∃ A ∈ 𝒜, (A ∩ U1).card = 2 ∧ u ∈ A ∩ U1
  · obtain ⟨A, hA, h2, hu⟩ := h
    obtain ⟨hv, hne⟩ := partner_spec U1 𝒜 hdisj A hA h2 u hu
    obtain ⟨hw, hne'⟩ := partner_spec U1 𝒜 hdisj A hA h2 _ hv
    obtain ⟨a, b, hab, hAB⟩ := Finset.card_eq_two.1 h2
    have key : ∀ u v w a b : U, a ≠ b → (u = a ∨ u = b) → (v = a ∨ v = b) → (w = a ∨ w = b) →
        v ≠ u → w ≠ v → w = u := by
      intro u v w a b hab hu hv hw h1 h2
      rcases hu with rfl | rfl <;> rcases hv with rfl | rfl <;> rcases hw with rfl | rfl <;> simp_all
    rw [hAB] at hu hv hw
    simp only [Finset.mem_insert, Finset.mem_singleton] at hu hv hw
    exact key u _ _ a b hab hu hv hw hne hne'
  · have := partner_not U1 𝒜 u h
    rw [this, this]

/-- A compatible involution exists for every packing of a given type. -/
theorem exists_pre (F : Finset (Finset U)) (U1 : Finset U) (p0 p1 p2 : ℕ)
    (𝒜 : Finset (Finset U)) (h : PackingData F U1 p0 p1 p2 𝒜) :
    ∃ ι : Equiv.Perm U, IsPre F U1 p0 p1 p2 𝒜 ι := by
  have hinv := partner_invol U1 𝒜 h.disj
  refine ⟨hinv.toPerm _, h.sub, ?_, ?_, ?_, ?_, h.c0, h.c1, h.c2⟩
  · ext u; simp [Equiv.Perm.mul_apply, hinv u, Function.Involutive.coe_toPerm]
  · intro u hu
    simp only [Function.Involutive.coe_toPerm]
    apply partner_not
    rintro ⟨A, _, _, hu'⟩
    exact hu (Finset.mem_inter.1 hu').2
  · intro A hA
    have hle := h.le2 A hA
    interval_cases hc : (A ∩ U1).card
    · left; exact Finset.card_eq_zero.1 hc
    · right
      obtain ⟨i, hi⟩ := Finset.card_eq_one.1 hc
      refine ⟨i, (Finset.mem_inter.1 (hi ▸ Finset.mem_singleton_self i)).2, ?_⟩
      simp only [Function.Involutive.coe_toPerm]
      rw [partner_not, hi]
      · simp
      · rintro ⟨B, hB, hB2, hiB⟩
        have hiA : i ∈ A ∩ U1 := hi ▸ Finset.mem_singleton_self i
        by_cases hBA : B = A
        · subst hBA; rw [hc] at hB2; omega
        · exact Finset.disjoint_left.1 (h.disj B hB A hA hBA) (Finset.mem_inter.1 hiB).1
            (Finset.mem_inter.1 hiA).1
    · right
      obtain ⟨a, b, hab, hAB⟩ := Finset.card_eq_two.1 hc
      have hmem : a ∈ A ∩ U1 := hAB ▸ by simp
      obtain ⟨hv, hne⟩ := partner_spec U1 𝒜 h.disj A hA hc a hmem
      refine ⟨a, (Finset.mem_inter.1 hmem).2, ?_⟩
      simp only [Function.Involutive.coe_toPerm]
      rw [hAB] at hv ⊢
      simp only [Finset.mem_insert, Finset.mem_singleton] at hv
      rcases hv with h1 | h1
      · exact absurd h1 hne
      · rw [h1]
  · intro A hA B hB hAB
    exact Finset.disjoint_of_subset_left Finset.inter_subset_left
      (Finset.disjoint_of_subset_right Finset.inter_subset_left (h.disj A hA B hB hAB))

lemma orb_aux {α : Type*} [DecidableEq α] (ι : α → α) (hι : ∀ a, ι (ι a) = a) (i j k : α)
    (h : ({i, j} : Finset α) = {k, ι k}) : ι i = j := by
  have h1 : i ∈ ({k, ι k} : Finset α) := by rw [← h]; exact Finset.mem_insert_self _ _
  have h2 : j ∈ ({k, ι k} : Finset α) := by rw [← h]; simp
  have h3 : k ∈ ({i, j} : Finset α) := by rw [h]; exact Finset.mem_insert_self _ _
  have h4 : ι k ∈ ({i, j} : Finset α) := by rw [h]; simp
  simp only [Finset.mem_insert, Finset.mem_singleton] at h1 h2 h3 h4
  clear h
  rcases h1 with e1 | e1
  · subst e1
    rcases h2 with e2 | e2
    · subst e2
      rcases h4 with e4 | e4
      · exact e4
      · exact e4
    · exact e2.symm
  · have hk : ι i = k := by rw [e1]; exact hι k
    rcases h2 with e2 | e2
    · rw [hk, e2]
    · have : j = i := by rw [e2, e1]
      have hki : k = i := by
        rcases h3 with e3 | e3
        · exact e3
        · rw [e3, this]
      calc ι i = ι k := by rw [hki]
        _ = i := e1.symm
        _ = j := this.symm

/-- The indicator weight of the involution vanishes unless it is the given one. -/
lemma yw_eq_zero (U1 : Finset U) (ι ι' : Equiv.Perm U)
    (hι : ι * ι = 1) (hι' : ι' * ι' = 1)
    (hoff : ∀ u, u ∉ U1 → ι u = u) (hoff' : ∀ u, u ∉ U1 → ι' u = u) (hne : ι' ≠ ι) :
    yw U1 (fun T : Finset U => (if ∃ i ∈ U1, T = {i, ι i} then 1 else 0 : R)) ι' = 0 := by
  by_contra hy
  apply hne
  have hinv : ∀ a, ι (ι a) = a := fun a => by
    have := congrArg (fun σ : Equiv.Perm U => σ a) hι
    simpa [Equiv.Perm.mul_apply] using this
  have hinv' : ∀ a, ι' (ι' a) = a := fun a => by
    have := congrArg (fun σ : Equiv.Perm U => σ a) hι'
    simpa [Equiv.Perm.mul_apply] using this
  unfold yw at hy
  have hrep : ∀ i ∈ U1, i ≤ ι' i → ι i = ι' i := by
    intro i hi hle
    have hne0 : (fun T : Finset U => (if ∃ i ∈ U1, T = {i, ι i} then 1 else 0 : R)) {i, ι' i} ^ 2 ≠ 0 := by
      intro h0
      apply hy
      exact Finset.prod_eq_zero (Finset.mem_filter.2 ⟨hi, hle⟩) h0
    by_cases hex : ∃ k ∈ U1, ({i, ι' i} : Finset U) = {k, ι k}
    · obtain ⟨k, _, hk⟩ := hex
      exact orb_aux ι hinv i (ι' i) k hk
    · exfalso; apply hne0
      simp only [hex, ite_false]; simp
  ext j
  by_cases hj : j ∈ U1
  · by_cases hle : j ≤ ι' j
    · exact (hrep j hj hle).symm
    · have hlt : ι' j < j := not_le.1 hle
      have hi1 : ι' j ∈ U1 := by
        by_contra hn
        have := hoff' _ hn
        rw [hinv' j] at this
        exact hn (this ▸ hj)
      have hle' : ι' j ≤ ι' (ι' j) := by rw [hinv']; exact hlt.le
      have := hrep (ι' j) hi1 hle'
      rw [hinv' j] at this
      -- ι (ι' j) = j
      have h2 := congrArg ι this
      rw [hinv] at h2
      exact h2
  · rw [hoff j hj, hoff' j hj]

/-- Indicator of the members of a packing. -/
def xstar (R : Type*) [CommRing R] (𝒜 : Finset (Finset U)) (A : Finset U) : R := if A ∈ 𝒜 then 1 else 0

/-- Indicator of the orbits of the involution. -/
def ystar (R : Type*) [CommRing R] (U1 : Finset U) (ι : Equiv.Perm U) (T : Finset U) : R :=
  if ∃ i ∈ U1, T = {i, ι i} then 1 else 0

lemma slot_unique (U1 : Finset U) (𝒜 : Finset (Finset U))
    (hdisj : ∀ A ∈ 𝒜, ∀ B ∈ 𝒜, A ≠ B → Disjoint A B) (d d' : Finset U × U)
    (hd : d ∈ slots U1 𝒜) (hd' : d' ∈ slots U1 𝒜) (h : d.2 = d'.2) : d = d' := by
  simp only [slots, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, and_true,
    Finset.mem_sdiff] at hd hd'
  by_contra hne
  have hAB : d.1 ≠ d'.1 := fun e => hne (Prod.ext e h)
  exact Finset.disjoint_left.1 (hdisj _ hd.1 _ hd'.1 hAB) hd.2.1 (h ▸ hd'.2.1)

/-- The indicator assignment of a packing evaluates the sieve value to one. -/
theorem Qc_indicator (F : Finset (Finset U)) (U1 : Finset U) (p0 p1 p2 : ℕ)
    (hF : ∀ A ∈ F, A.card = 4) (hL : Fintype.card L = 4 * p0 + 3 * p1 + 2 * p2)
    (𝒜 : Finset (Finset U)) (ι : Equiv.Perm U) (hP : PackingData F U1 p0 p1 p2 𝒜)
    (hι : IsPre F U1 p0 p1 p2 𝒜 ι) :
    ∃ z : U → L → R,
      Qc F U1 p0 p1 p2 (xstar R 𝒜) (ystar R U1 ι) z = 1 := by
  have hS : (slots U1 𝒜).card = Fintype.card L := by
    rw [pre_slots_card F U1 p0 p1 p2 hF 𝒜 ι hι, hL]
  have hcardS : Fintype.card (slots U1 𝒜) = Fintype.card L := by rw [Fintype.card_coe]; exact hS
  let β : (slots U1 𝒜) ≃ L := Fintype.equivOfCardEq hcardS
  let z : U → L → R := fun u l => if ∃ d : (slots U1 𝒜), d.1.2 = u ∧ β d = l then 1 else 0
  refine ⟨z, ?_⟩
  have hzslot : ∀ (d : slots U1 𝒜) (l : L), z d.1.2 l = if β d = l then 1 else 0 := by
    intro d l
    simp only [z]
    by_cases h : β d = l
    · rw [if_pos h, if_pos ⟨d, rfl, h⟩]
    · rw [if_neg h, if_neg]
      rintro ⟨d', hd', hl⟩
      have : d' = d := Subtype.ext (slot_unique U1 𝒜 hP.disj _ _ d'.2 d.2 hd')
      exact h (this ▸ hl)
  unfold Qc
  rw [Finset.sum_eq_single (𝒜, ι)]
  · have h1 : ∏ A ∈ 𝒜, xstar R 𝒜 A ^ 2 = 1 := by
      refine Finset.prod_eq_one fun A hA => ?_
      simp [xstar, hA]
    have h2 : yw U1 (ystar R U1 ι) ι = 1 := by
      unfold yw
      refine Finset.prod_eq_one fun i hi => ?_
      have hi' := (Finset.mem_filter.1 hi).1
      simp only [ystar]
      rw [if_pos ⟨i, hi', rfl⟩]; simp
    have h3 : psi U1 z 𝒜 = 1 := by
      rw [psi_eq U1 z 𝒜 hS]
      rw [Finset.sum_eq_single (⇑β)]
      · refine Finset.prod_eq_one fun d _ => ?_
        rw [hzslot]; simp
      · intro f hf hne
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hf
        have : ∃ d, f d ≠ β d := by
          by_contra hcon
          push_neg at hcon
          exact hne (funext hcon)
        obtain ⟨d, hd⟩ := this
        apply Finset.prod_eq_zero (Finset.mem_univ d)
        rw [hzslot, if_neg (Ne.symm hd)]; simp
      · intro hnot
        exfalso; apply hnot
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact β.bijective
    simp only [h1, h2, h3, mul_one]
  · rintro ⟨𝒜', ι'⟩ hq hne
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_univ, and_true] at hq
    obtain ⟨hmem, hpre'⟩ := hq
    by_cases hA : 𝒜' = 𝒜
    · subst hA
      have hι' : ι' ≠ ι := fun e => hne (by rw [e])
      have := yw_eq_zero (R := R) U1 ι ι' hι.2.1 hpre'.2.1 hι.2.2.1 hpre'.2.2.1 hι'
      simp only [yw, ystar] at this ⊢
      rw [this]; simp [yw, ystar] 
    · have hcard : 𝒜'.card = 𝒜.card := by
        rw [pre_card F U1 p0 p1 p2 𝒜' ι' hpre', pre_card F U1 p0 p1 p2 𝒜 ι hι]
      have : ¬ 𝒜' ⊆ 𝒜 := fun hsub => hA (Finset.eq_of_subset_of_card_le hsub hcard.ge)
      obtain ⟨A, hA', hA⟩ := Finset.not_subset.1 this
      have : ∏ A ∈ 𝒜', xstar R 𝒜 A ^ 2 = 0 :=
        Finset.prod_eq_zero hA' (by simp [xstar, hA])
      rw [this]; simp
  · intro hnot
    exfalso; apply hnot
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_univ, and_true]
    exact ⟨Finset.mem_powerset.2 hι.1, hι⟩

end

end U01C5
