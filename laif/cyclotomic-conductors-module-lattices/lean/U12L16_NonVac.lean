import U12L16_Main
/-! # Non-vacuity of Lemma 16

* `lemma16_hyps_satisfiable`: for `p = 5`, `F = Q` (the case `N_F = 1`, `H = (Z/5Z)^*`) all hypotheses
  of `lemma16_of_disc` hold.
* `lemma16_fails_without_index`: if the index hypothesis `[(Z/pZ)^* : H] = N_F` is dropped, the
  relation `f N_F = p - 1` fails.
* `lemma16_gram_fails_without_real`: if `F ⊆ E` is dropped, the Gram matrix formula fails
  (`F = Q(ζ_5)`, `H = 1`). -/
open Classical CycD NumberField

namespace U12L16

/-- All hypotheses of Lemma 16 hold simultaneously (`p = 5`, `F = Q`, `H = (Z/5Z)^*`). -/
theorem lemma16_hyps_satisfiable :
    haveI : Fact (Nat.Prime 5) := ⟨by norm_num⟩
    ∃ (ζ : CyclotomicField 5 ℚ) (g : (ZMod 5)ˣ)
      (F : IntermediateField ℚ (CyclotomicField 5 ℚ)) (H : Subgroup (ZMod 5)ˣ),
      IsPrimitiveRoot ζ 5 ∧ (∀ u, u ∈ Subgroup.zpowers g) ∧ F ≤ Eplus 5 ∧
      (∀ F' : IntermediateField ℚ (CyclotomicField 5 ℚ), F' ≤ F →
        |NumberField.discr F'| = (5 : ℤ) ^ (Module.finrank ℚ F' - 1)) ∧
      H.index = Module.finrank ℚ F := by
  haveI : Fact (Nat.Prime 5) := ⟨by norm_num⟩
  haveI : NeZero (5 : ℕ) := ⟨by norm_num⟩
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := (ZMod 5)ˣ)
  refine ⟨IsCyclotomicExtension.zeta 5 ℚ (CyclotomicField 5 ℚ), g, ⊥, ⊤,
    IsCyclotomicExtension.zeta_spec 5 ℚ (CyclotomicField 5 ℚ), hg, bot_le, ?_, ?_⟩
  · intro F' hF'
    have hF'0 : F' = ⊥ := le_bot_iff.1 hF'
    subst hF'0
    have h1 : NumberField.discr (⊥ : IntermediateField ℚ (CyclotomicField 5 ℚ)) = 1 := by
      rw [NumberField.discr_eq_discr_of_algEquiv _ (IntermediateField.botEquiv ℚ (CyclotomicField 5 ℚ))]
      exact Rat.numberField_discr
    rw [h1, IntermediateField.finrank_bot]
    simp
  · rw [Subgroup.index_top, IntermediateField.finrank_bot]

/-- Without the index hypothesis the relation `f N_F = p - 1` is false (`F = Q`, `H = 1`, `p = 5`). -/
theorem lemma16_fails_without_index :
    haveI : Fact (Nat.Prime 5) := ⟨by norm_num⟩
    ∃ (H : Subgroup (ZMod 5)ˣ), H.index ≠ Module.finrank ℚ (⊥ : IntermediateField ℚ (CyclotomicField 5 ℚ)) ∧
      Nat.card H * Module.finrank ℚ (⊥ : IntermediateField ℚ (CyclotomicField 5 ℚ)) ≠ 5 - 1 := by
  haveI : Fact (Nat.Prime 5) := ⟨by norm_num⟩
  refine ⟨⊥, ?_, ?_⟩
  · rw [Subgroup.index_bot, IntermediateField.finrank_bot, Nat.card_eq_fintype_card, ZMod.card_units]
    norm_num
  · rw [IntermediateField.finrank_bot]
    simp


/-- Without `F ⊆ E` (here `F = Q(ζ_5)`, `H = 1`, so `-1 ∉ H`) the Gram formula `Tr(η_0²) = p - f` fails:
the trace is `-1`, not `4`. -/
theorem lemma16_gram_fails_without_real :
    haveI : Fact (Nat.Prime 5) := ⟨by norm_num⟩
    ∃ (ζ : CyclotomicField 5 ℚ) (g : (ZMod 5)ˣ), IsPrimitiveRoot ζ 5 ∧ (∀ u, u ∈ Subgroup.zpowers g) ∧
      ¬ ((⊤ : IntermediateField ℚ (CyclotomicField 5 ℚ)) ≤ Eplus 5) ∧
      (⊥ : Subgroup (ZMod 5)ˣ).index = Module.finrank ℚ (⊤ : IntermediateField ℚ (CyclotomicField 5 ℚ)) ∧
      Algebra.trace ℚ (CyclotomicField 5 ℚ) (eta 5 ζ g ⊥ 0 * eta 5 ζ g ⊥ 0) ≠
        ((5 : ℚ) - (Nat.card (⊥ : Subgroup (ZMod 5)ˣ) : ℚ)) := by
  haveI : Fact (Nat.Prime 5) := ⟨by norm_num⟩
  haveI : NeZero (5 : ℕ) := ⟨by norm_num⟩
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := (ZMod 5)ˣ)
  have hζ := IsCyclotomicExtension.zeta_spec 5 ℚ (CyclotomicField 5 ℚ)
  set ζ := IsCyclotomicExtension.zeta 5 ℚ (CyclotomicField 5 ℚ) with hζdef
  refine ⟨ζ, g, hζ, hg, ?_, ?_, ?_⟩
  · intro h
    have hmem : ζ ∈ Eplus 5 := h (IntermediateField.mem_top)
    unfold Eplus Ffix at hmem
    rw [IntermediateField.mem_fixedField_iff] at hmem
    have h1 := hmem ((galEquiv 5 (K := CyclotomicField 5 ℚ)).symm (-1)) (by
      show galEquiv 5 ((galEquiv 5 (K := CyclotomicField 5 ℚ)).symm (-1)) ∈ Subgroup.zpowers (-1 : (ZMod 5)ˣ)
      rw [MulEquiv.apply_symm_apply]
      exact Subgroup.mem_zpowers _)
    have h2 := IsCyclotomicExtension.autEquivPow_apply_of_pow_eq_one (CyclotomicField 5 ℚ)
      (Polynomial.cyclotomic.irreducible_rat (by norm_num : 0 < 5))
      ((galEquiv 5 (K := CyclotomicField 5 ℚ)).symm (-1)) (x := ζ) hζ.pow_eq_one
    have h2' : ((galEquiv 5 (K := CyclotomicField 5 ℚ)).symm (-1)) ζ =
        ζ ^ (((galEquiv 5 (K := CyclotomicField 5 ℚ)) ((galEquiv 5 (K := CyclotomicField 5 ℚ)).symm (-1)) :
          (ZMod 5)ˣ) : ZMod 5).val := h2
    have hv : ((((galEquiv 5 (K := CyclotomicField 5 ℚ)) ((galEquiv 5 (K := CyclotomicField 5 ℚ)).symm (-1)) :
          (ZMod 5)ˣ) : ZMod 5)).val = 4 := by
      rw [MulEquiv.apply_symm_apply, Units.val_neg, Units.val_one]
      rfl
    rw [hv, h1] at h2'
    have hz0 : ζ ≠ 0 := hζ.ne_zero (by norm_num)
    have h3 : ζ ^ 3 = 1 := by
      have : ζ * ζ ^ 3 = ζ * 1 := by rw [mul_one, ← pow_succ']; exact h2'.symm
      exact mul_left_cancel₀ hz0 this
    have := (hζ.pow_eq_one_iff_dvd 3).1 h3
    omega
  · rw [Subgroup.index_bot, IntermediateField.finrank_top', finrank_K 5 (K := CyclotomicField 5 ℚ),
      Nat.card_eq_fintype_card, ZMod.card_units]
  · have he : eta 5 ζ g ⊥ 0 = ζ := by
      have h1 : ((default : (⊥ : Subgroup (ZMod 5)ˣ)) : (ZMod 5)ˣ) = 1 :=
        Subgroup.mem_bot.1 (default : (⊥ : Subgroup (ZMod 5)ˣ)).2
      simp [eta, eZ, h1]
      rw [ZMod.val_one]; exact pow_one _
    rw [he, ← pow_two, trace_zeta_pow 5 ζ hζ 2, if_neg (by norm_num)]
    simp
    norm_num

end U12L16
