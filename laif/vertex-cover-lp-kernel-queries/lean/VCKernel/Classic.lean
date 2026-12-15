import VCKernel.Kernel

/-!
# Nemhauser and Trotter, proved

`nt_true : NemhauserTrotter V`.
-/

namespace VCKernel

open scoped Classical
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.deprecated false

variable {V : Type} [Fintype V]

theorem exists_min_cover (adj : V → V → Prop) : ∃ S : Finset V, Cov adj S ∧
    ∀ S' : Finset V, Cov adj S' → S.card ≤ S'.card := by
  have hne : ((Finset.univ : Finset (Finset V)).filter (Cov adj)).Nonempty :=
    ⟨Finset.univ, by simp [Cov]⟩
  obtain ⟨S, hS, hmin⟩ := Finset.exists_min_image _ Finset.card hne
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hS hmin
  exact ⟨S, hS, fun S' h => hmin S' h⟩

theorem nt_true : NemhauserTrotter V := by
  intro adj hsymm hirr cn hle hfeas hopt
  obtain ⟨S₀, hS₀, hmin⟩ := exists_min_cover adj
  set A : Finset V := V1 cn \ S₀ with hA
  set B : Finset V := S₀.filter (fun v => cn v = 0) with hB
  -- the perturbed LP solution
  have hAB : A.card ≤ B.card := by
    by_contra hlt
    push_neg at hlt
    let y : V → ℝ := fun v => (cn v : ℝ) / 2 - (if v ∈ A then 1 / 2 else 0) + (if v ∈ B then 1 / 2 else 0)
    have hmemA : ∀ v, v ∈ A ↔ cn v = 2 ∧ v ∉ S₀ := by intro v; simp [hA, V1]
    have hmemB : ∀ v, v ∈ B ↔ v ∈ S₀ ∧ cn v = 0 := by intro v; simp [hB]
    have hy0 : ∀ v, 0 ≤ y v := by
      intro v
      have hcv : cn v = 0 ∨ cn v = 1 ∨ cn v = 2 := by have := hle v; omega
      by_cases a : v ∈ S₀
      all_goals rcases hcv with h | h | h
      all_goals simp [y, hmemA, hmemB, h, a]
      all_goals norm_num
    have hyf : ∀ v w, adj v w → 1 ≤ y v + y w := by
      intro v w hvw
      have hf := hfeas v w hvw
      have hcv : cn v = 0 ∨ cn v = 1 ∨ cn v = 2 := by have := hle v; omega
      have hcw : cn w = 0 ∨ cn w = 1 ∨ cn w = 2 := by have := hle w; omega
      have hc := hS₀ v w hvw
      by_cases a : v ∈ S₀
      all_goals by_cases b : w ∈ S₀
      all_goals rcases hcv with h1 | h1 | h1
      all_goals rcases hcw with h2 | h2 | h2
      all_goals simp [y, hmemA, hmemB, h1, h2, a, b] at hf hc ⊢
      all_goals norm_num
    have hsum := hopt y hy0 hyf
    have e1 : ∑ v, y v = (∑ v, (cn v : ℝ)) / 2 - (A.card : ℝ) / 2 + (B.card : ℝ) / 2 := by
      have : ∀ v, y v = (cn v : ℝ) / 2 - (1 / 2) * (if v ∈ A then 1 else 0) + (1 / 2) * (if v ∈ B then 1 else 0) := by
        intro v; simp only [y]; split_ifs <;> ring
      simp_rw [this]
      rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
        ← Finset.sum_div, Finset.sum_boole, Finset.sum_boole]
      simp [Finset.filter_mem_eq_inter]
      ring
    have hlt' : (B.card : ℝ) < A.card := by exact_mod_cast hlt
    rw [e1] at hsum
    linarith
  refine ⟨(S₀.filter (fun v => cn v ≠ 0)) ∪ V1 cn, ?_, ?_, ?_⟩
  · intro v w hvw
    have hf := hfeas v w hvw
    have hv := hle v
    have hw := hle w
    have hc := hS₀ v w hvw
    simp only [Finset.mem_union, Finset.mem_filter, V1]
    rcases hc with h | h
    · by_cases h0 : cn v = 0
      · exact Or.inr (Or.inr ⟨Finset.mem_univ _, by omega⟩)
      · left; left; exact ⟨h, h0⟩
    · by_cases h0 : cn w = 0
      · exact Or.inl (Or.inr ⟨Finset.mem_univ _, by omega⟩)
      · right; left; exact ⟨h, h0⟩
  · intro S' hS'
    refine le_trans ?_ (hmin S' hS')
    have h1 : ((S₀.filter (fun v => cn v ≠ 0)) ∪ V1 cn).card ≤
        (S₀.filter (fun v => cn v ≠ 0)).card + A.card := by
      have : (S₀.filter (fun v => cn v ≠ 0)) ∪ V1 cn ⊆ (S₀.filter (fun v => cn v ≠ 0)) ∪ A := by
        intro v hv
        rcases Finset.mem_union.1 hv with h | h
        · exact Finset.mem_union_left _ h
        · by_cases hS : v ∈ S₀
          · have : cn v = 2 := (Finset.mem_filter.1 h).2
            exact Finset.mem_union_left _ (Finset.mem_filter.2 ⟨hS, by omega⟩)
          · exact Finset.mem_union_right _ (Finset.mem_sdiff.2 ⟨h, hS⟩)
      exact (Finset.card_le_card this).trans (Finset.card_union_le _ _)
    have h2 : (S₀.filter (fun v => cn v ≠ 0)).card + B.card = S₀.card := by
      rw [hB, add_comm]
      exact Finset.card_filter_add_card_filter_not (s := S₀) (fun v => cn v = 0)
    omega
  · intro v hv
    exact Finset.mem_union_right _ (by simp [V1, hv])

/-- Weak duality for a cover given by its two sides. -/
theorem card_le_cover {r : V → V → Prop} {M : Finset (V × V)} (hM : IsMatch r M) {A B : Finset V}
    (hc : ∀ v w, r v w → v ∈ A ∨ w ∈ B) : M.card ≤ A.card + B.card := by
  have hsub : M ⊆ M.filter (fun e => e.1 ∈ A) ∪ M.filter (fun e => e.2 ∈ B) := by
    intro e he
    rcases hc _ _ (hM.1 e he) with h | h
    · exact Finset.mem_union_left _ (Finset.mem_filter.2 ⟨he, h⟩)
    · exact Finset.mem_union_right _ (Finset.mem_filter.2 ⟨he, h⟩)
  have h1 : (M.filter (fun e => e.1 ∈ A)).card ≤ A.card :=
    Finset.card_le_card_of_injOn Prod.fst (fun e he => (Finset.mem_filter.1 he).2)
      (fun e he e' he' h => hM.2.1 e (Finset.mem_filter.1 he).1 e' (Finset.mem_filter.1 he').1 h)
  have h2 : (M.filter (fun e => e.2 ∈ B)).card ≤ B.card :=
    Finset.card_le_card_of_injOn Prod.snd (fun e he => (Finset.mem_filter.1 he).2)
      (fun e he e' he' h => hM.2.2 e (Finset.mem_filter.1 he).1 e' (Finset.mem_filter.1 he').1 h)
  have := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
  omega

/-- König's theorem, proved from Hall's theorem (the deficiency form). -/
theorem konig_true : Konig V := by
  intro r M hM hmax
  let N : Finset V → Finset V := fun S => Finset.univ.filter (fun w => ∃ v ∈ S, r v w)
  have hne : (Finset.univ : Finset (Finset V)).Nonempty := ⟨∅, Finset.mem_univ _⟩
  obtain ⟨S, -, hS⟩ := Finset.exists_max_image Finset.univ
    (fun S : Finset V => (S.card : ℤ) - (N S).card) hne
  have hδ0 : (0 : ℤ) ≤ (S.card : ℤ) - (N S).card := by
    have := hS ∅ (Finset.mem_univ _)
    have hN : N ∅ = ∅ := by ext w; simp [N]
    simpa [hN] using this
  obtain ⟨δ, hδ⟩ : ∃ δ : ℕ, (δ : ℤ) = (S.card : ℤ) - (N S).card := ⟨_, Int.toNat_of_nonneg hδ0⟩
  let t : V → Finset (V ⊕ Fin δ) := fun v =>
    (Finset.univ.filter (r v)).image Sum.inl ∪ (Finset.univ : Finset (Fin δ)).image Sum.inr
  have hdisj : ∀ s : Finset V, Disjoint ((N s).image Sum.inl)
      ((Finset.univ : Finset (Fin δ)).image (Sum.inr : Fin δ → V ⊕ Fin δ)) := by
    intro s
    rw [Finset.disjoint_left]
    intro x hx hx'
    obtain ⟨w, -, rfl⟩ := Finset.mem_image.1 hx
    obtain ⟨j, -, h⟩ := Finset.mem_image.1 hx'
    cases h
  have hhall : ∀ s : Finset V, s.card ≤ (s.biUnion t).card := by
    intro s
    by_cases hs : s.Nonempty
    · obtain ⟨v₀, hv₀⟩ := hs
      have hsub : (N s).image Sum.inl ∪ (Finset.univ : Finset (Fin δ)).image Sum.inr ⊆ s.biUnion t := by
        intro x hx
        rcases Finset.mem_union.1 hx with h | h
        · obtain ⟨w, hw, rfl⟩ := Finset.mem_image.1 h
          obtain ⟨-, v, hv, hvw⟩ := Finset.mem_filter.1 hw
          exact Finset.mem_biUnion.2 ⟨v, hv, Finset.mem_union_left _
            (Finset.mem_image.2 ⟨w, Finset.mem_filter.2 ⟨Finset.mem_univ _, hvw⟩, rfl⟩)⟩
        · exact Finset.mem_biUnion.2 ⟨v₀, hv₀, Finset.mem_union_right _ h⟩
      have hc := (Finset.card_le_card hsub)
      rw [Finset.card_union_of_disjoint (hdisj s), Finset.card_image_of_injective _ Sum.inl_injective,
        Finset.card_image_of_injective _ Sum.inr_injective] at hc
      have := hS s (Finset.mem_univ _)
      simp only [Finset.card_univ, Fintype.card_fin] at hc
      omega
    · rw [Finset.not_nonempty_iff_eq_empty] at hs
      simp [hs]
  obtain ⟨f, hfinj, hft⟩ := (Finset.all_card_le_biUnion_card_iff_existsInjective' t).1 hhall
  let M' : Finset (V × V) := Finset.univ.filter (fun e => f e.1 = Sum.inl e.2)
  have hM' : IsMatch r M' := by
    refine ⟨?_, ?_, ?_⟩
    · intro e he
      have h1 := hft e.1
      have h2 : f e.1 = Sum.inl e.2 := (Finset.mem_filter.1 he).2
      rw [h2] at h1
      rcases Finset.mem_union.1 h1 with h | h
      · obtain ⟨w, hw, hwe⟩ := Finset.mem_image.1 h
        have : w = e.2 := Sum.inl.inj hwe
        subst this
        exact (Finset.mem_filter.1 hw).2
      · obtain ⟨j, -, hj⟩ := Finset.mem_image.1 h
        cases hj
    · intro e he e' he' h
      have h1 : f e.1 = Sum.inl e.2 := (Finset.mem_filter.1 he).2
      have h2 : f e'.1 = Sum.inl e'.2 := (Finset.mem_filter.1 he').2
      rw [h] at h1
      have := Sum.inl.inj (h1.symm.trans h2)
      exact Prod.ext h this
    · intro e he e' he' h
      have h1 : f e.1 = Sum.inl e.2 := (Finset.mem_filter.1 he).2
      have h2 : f e'.1 = Sum.inl e'.2 := (Finset.mem_filter.1 he').2
      rw [h] at h1
      have := hfinj (h1.trans h2.symm)
      exact Prod.ext this h
  let P : V → Prop := fun v => ∃ w, f v = Sum.inl w
  have himg : M'.image Prod.fst = Finset.univ.filter P := by
    ext v
    simp only [M', P, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨e, he, rfl⟩; exact ⟨e.2, he⟩
    · rintro ⟨w, hw⟩; exact ⟨(v, w), hw, rfl⟩
  have hcM' : M'.card = (Finset.univ.filter P).card := by
    rw [← himg]
    exact (Finset.card_image_of_injOn fun e he e' he' h => hM'.2.1 e he e' he' h).symm
  have hnotP : (Finset.univ.filter (fun v => ¬ P v)).card ≤ δ := by
    have : (Finset.univ.filter (fun v => ¬ P v)).card ≤
        ((Finset.univ : Finset (Fin δ)).image (Sum.inr : Fin δ → V ⊕ Fin δ)).card := by
      refine Finset.card_le_card_of_injOn f ?_ hfinj.injOn
      intro v hv
      have hv' : ¬ P v := (Finset.mem_filter.1 hv).2
      cases hfv : f v with
      | inl w => exact absurd ⟨w, hfv⟩ hv'
      | inr j => exact Finset.mem_image.2 ⟨j, Finset.mem_univ _, rfl⟩
    rwa [Finset.card_image_of_injective _ Sum.inr_injective, Finset.card_univ, Fintype.card_fin] at this
  have hsplit := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset V)) P
  have hM'le : Fintype.card V ≤ M'.card + δ := by
    rw [Finset.card_univ] at hsplit
    omega
  have hMM' := hmax M' hM'
  refine ⟨Finset.univ \ S, N S, ?_, ?_⟩
  · intro v w hvw
    by_cases hv : v ∈ S
    · exact Or.inr (Finset.mem_filter.2 ⟨Finset.mem_univ _, v, hv, hvw⟩)
    · exact Or.inl (Finset.mem_sdiff.2 ⟨Finset.mem_univ _, hv⟩)
  · have hcov : M.card ≤ (Finset.univ \ S).card + (N S).card := by
      refine card_le_cover hM ?_
      intro v w hvw
      by_cases hv : v ∈ S
      · exact Or.inr (Finset.mem_filter.2 ⟨Finset.mem_univ _, v, hv, hvw⟩)
      · exact Or.inl (Finset.mem_sdiff.2 ⟨Finset.mem_univ _, hv⟩)
    rw [Finset.card_univ_diff] at hcov ⊢
    have hSle : S.card ≤ Fintype.card V := by simpa using Finset.card_le_univ S
    omega

end VCKernel
