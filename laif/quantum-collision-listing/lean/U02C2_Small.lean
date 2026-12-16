import U02C2_Lower

/-!
# At least one query is needed

For `2 ≤ N ≤ M` and `K ≥ 1`, an algorithm that lists every `K`-promised function correctly with probability at
least `2/3` makes at least one query: the injective function and a function with exactly one class of two
elements are both `K`-promised, and zero queries cannot tell them apart.
-/

namespace U02C2

open Finset CollListMain

section
open Classical
variable {N M : ℕ} [NeZero M]

theorem coll_card_le_one_of_inj {f : Fin N → Fin M} (hf : Function.Injective f) {e : Finset (Fin N)}
    (h : coll f e) : e.card ≤ 1 :=
  Finset.card_le_one.2 fun a ha b hb => hf (h a ha b hb)

theorem Z_eq_zero_of_inj {f : Fin N → Fin M} (hf : Function.Injective f) : Z f = 0 := by
  unfold Z
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro e he hc
  have := coll_card_le_one_of_inj hf hc
  rw [(Finset.mem_powersetCard.1 he).2] at this
  omega

theorem T3_eq_zero_of_inj {f : Fin N → Fin M} (hf : Function.Injective f) : T3 f = 0 := by
  unfold T3
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro e he hc
  have := coll_card_le_one_of_inj hf hc
  rw [(Finset.mem_powersetCard.1 he).2] at this
  omega

/-- The function with positions `0` and `1` identified and otherwise injective. -/
def glue (hN : 2 ≤ N) (x : Fin N) : Fin N := if x.val = 1 then ⟨0, by omega⟩ else x

theorem glue_eq {hN : 2 ≤ N} {a b : Fin N} (hab : a ≠ b) (h : glue hN a = glue hN b) :
    a.val + b.val = 1 := by
  have := congrArg Fin.val h
  have hne : a.val ≠ b.val := fun e => hab (Fin.ext e)
  simp only [glue] at this
  by_cases ha : a.val = 1 <;> by_cases hb : b.val = 1 <;> simp [ha, hb] at this <;> omega

end

section
open Classical
variable {N M : ℕ} [NeZero M]

theorem one_query {Adm : AlgModel} (hzero : ZeroQuery Adm) (hN : 2 ≤ N) (hNM : N ≤ M) {K : ℕ}
    (hK : 1 ≤ K) {T : ℕ} (law : (Fin N → Fin M) → PMF (Out N)) (hA : Adm N M T law)
    (hcorr : ∀ f, Promised K f → (2:ℝ)/3 ≤ (law f (classes f)).toReal) : 1 ≤ T := by
  by_contra hT
  have hT0 : T = 0 := by omega
  subst hT0
  have hconst := hzero N M law hA
  set f1 : Fin N → Fin M := Fin.castLE hNM with hf1
  have hinj : Function.Injective f1 := Fin.castLE_injective hNM
  set f2 : Fin N → Fin M := f1 ∘ glue hN with hf2
  have h2eq : ∀ a b : Fin N, a ≠ b → f2 a = f2 b → a.val + b.val = 1 := fun a b hab h =>
    glue_eq hab (hinj h)
  -- the classes of f1 are empty
  have hZ1 : Z f1 = 0 := Z_eq_zero_of_inj hinj
  have hT1 : T3 f1 = 0 := T3_eq_zero_of_inj hinj
  have hcl1 : classes f1 = ∅ := by
    have := Z_eq_card_classes hT1
    rw [hZ1] at this
    exact Finset.card_eq_zero.1 this
  have hP1 : Promised K f1 := ⟨by simp [hcl1], by rw [hZ1]; omega⟩
  -- f2 has T3 = 0 and one colliding pair
  have hT2 : T3 f2 = 0 := by
    unfold T3
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro e he hc
    obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := Finset.card_eq_three.1 (Finset.mem_powersetCard.1 he).2
    obtain ⟨h1, h2⟩ := (coll_triple a b c f2).1 hc
    have e1 := h2eq b a (Ne.symm hab) h1
    have e2 := h2eq c a (Ne.symm hac) h2
    have e3 := h2eq b c hbc (h1.trans h2.symm)
    omega
  let x0 : Fin N := ⟨0, by omega⟩
  let x1 : Fin N := ⟨1, by omega⟩
  have hx01 : x0 ≠ x1 := fun h => by simpa [x0, x1] using congrArg Fin.val h
  have hf2x : f2 x0 = f2 x1 := by simp [hf2, glue, x0, x1]
  have hmem : ({x0, x1} : Finset (Fin N)) ∈ ((univ : Finset (Fin N)).powersetCard 2).filter (coll f2) := by
    rw [Finset.mem_filter, Finset.mem_powersetCard]
    exact ⟨⟨Finset.subset_univ _, Finset.card_pair hx01⟩, (coll_pair x0 x1 f2).2 hf2x⟩
  have hZ2 : Z f2 ≤ 1 := by
    unfold Z
    refine Finset.card_le_one.2 fun e he e' he' => ?_
    have key : ∀ e ∈ ((univ : Finset (Fin N)).powersetCard 2).filter (coll f2), e = {x0, x1} := by
      intro e he
      obtain ⟨hc, hcoll⟩ := Finset.mem_filter.1 he
      obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.1 (Finset.mem_powersetCard.1 hc).2
      have := h2eq a b hab ((coll_pair a b f2).1 hcoll)
      ext x
      simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff, x0, x1]
      omega
    rw [key e he, key e' he']
  have hP2 : Promised K f2 := by
    refine ⟨fun c hc => ?_, by omega⟩
    rw [classes_eq hT2] at hc
    exact (Finset.mem_powersetCard.1 (Finset.mem_filter.1 hc).1).2
  have hcl2 : classes f2 ≠ ∅ := by
    rw [classes_eq hT2]
    exact Finset.ne_empty_of_mem hmem
  have h1 := hcorr f1 hP1
  have h2 := hcorr f2 hP2
  rw [← hconst f2 f1] at h1
  rw [hcl1] at h1
  -- two different outputs cannot both have probability above one half
  have hsum : law f2 (classes f2) + law f2 ∅ ≤ 1 := by
    have hne : classes f2 ≠ ∅ := hcl2
    calc law f2 (classes f2) + law f2 ∅ = ∑ a ∈ ({classes f2, ∅} : Finset (Out N)), law f2 a := by
          rw [Finset.sum_pair hne]
      _ ≤ ∑ a, law f2 a := Finset.sum_le_sum_of_subset (Finset.subset_univ _)
      _ = 1 := by rw [← tsum_fintype (L := SummationFilter.unconditional _), PMF.tsum_coe]
  have hfin1 : law f2 (classes f2) ≠ ⊤ := PMF.apply_ne_top _ _
  have hfin2 : law f2 ∅ ≠ ⊤ := PMF.apply_ne_top _ _
  have := (ENNReal.toReal_mono ENNReal.one_ne_top hsum)
  rw [ENNReal.toReal_add hfin1 hfin2] at this
  simp at this
  linarith

end

end U02C2
