import U13R5_Real

/-!
# The index of the cyclotomic units in the unit group of `ℤ[ζ_512]`

Let `G = ⟨ζ, (1 - ζ^a)/(1 - ζ) : a odd⟩`, `E` the unit group of `ℤ[ζ]`, `E⁺` the real units and
`C⁺` the real cyclotomic units. Then `G = ⟨ζ⟩ C⁺`, `G ∩ E⁺ = C⁺`, and `E = G E⁺`, hence
`[E : G] = [E⁺ : C⁺]`.
-/

open NumberField

namespace Weber512

lemma zeta_pow_512 : zetaRoot ^ 512 = 1 := zetaRoot_prim.pow_eq_one

lemma zetaUnit_val : ((zetaUnit : CycField ˣ) : CycField) = zetaRoot := rfl

lemma one_sub_zeta_ne : (1 : CycField) - zetaRoot ≠ 0 :=
  sub_ne_zero.2 (Ne.symm (zetaRoot_prim.ne_one (by norm_num)))

lemma neg_one_mem_real : (-1 : CycField ˣ) ∈ realCyclotomicUnits :=
  Subgroup.subset_closure (Or.inl (by simp))

/-- The cyclotomic unit `(1 - ζ^a)/(1 - ζ)` as an element of the unit group, for `a` with
`ζ^a ≠ 1`. -/
lemma u_periodic (a b : ℕ) (h : a % 512 = b) :
    (1 - zetaRoot ^ a) / (1 - zetaRoot) = (1 - zetaRoot ^ b) / (1 - zetaRoot) := by
  rw [← h, ← Nat.mod_add_div a 512, pow_add, pow_mul, zeta_pow_512, one_pow, mul_one]
  simp [Nat.mod_mod]

/-- `G ≤ ⟨ζ⟩ C⁺`. -/
lemma cyclotomicUnits_le_sup :
    cyclotomicUnits ≤ Subgroup.zpowers zetaUnit ⊔ realCyclotomicUnits := by
  have hz : zetaUnit ∈ Subgroup.zpowers zetaUnit ⊔ realCyclotomicUnits :=
    Subgroup.mem_sup_left (Subgroup.mem_zpowers _)
  have hm1 : (-1 : CycField ˣ) ∈ Subgroup.zpowers zetaUnit ⊔ realCyclotomicUnits :=
    Subgroup.mem_sup_right neg_one_mem_real
  refine (Subgroup.closure_le _).mpr ?_
  rintro y (rfl | ⟨a, ha, hy⟩)
  · exact hz
  · -- values `u_b` for odd `b < 256` lie in `⟨ζ⟩ C⁺`
    have small : ∀ b : ℕ, Odd b → b < 256 → ∀ y : CycField ˣ,
        (y : CycField) = (1 - zetaRoot ^ b) / (1 - zetaRoot) →
        y ∈ Subgroup.zpowers zetaUnit ⊔ realCyclotomicUnits := by
      intro b hb hb256 y hy
      by_cases hb1 : b = 1
      · subst hb1
        have : y = 1 := Units.ext (by rw [hy]; simp [div_self one_sub_zeta_ne])
        rw [this]; exact Subgroup.one_mem _
      · have hb1' : 1 < b := by obtain ⟨m, hm⟩ := hb; omega
        set e : ℤ := (1 - (b : ℤ)) / 2 with he
        have hxi : ∃ x : CycField ˣ, (x : CycField) =
            zetaRoot ^ e * ((1 - zetaRoot ^ b) / (1 - zetaRoot)) :=
          ⟨y * zetaUnit ^ e, by
            rw [Units.val_mul, hy, Units.val_zpow_eq_zpow_val, zetaUnit_val, mul_comm]⟩
        obtain ⟨x, hx⟩ := hxi
        have hxC : x ∈ realCyclotomicUnits :=
          Subgroup.subset_closure (Or.inr ⟨b, hb, hb1', hb256, hx⟩)
        have : y = x * zetaUnit ^ (-e) := by
          apply Units.ext
          rw [Units.val_mul, hx, Units.val_zpow_eq_zpow_val, zetaUnit_val, hy, zpow_neg]
          have : zetaRoot ^ e ≠ 0 := zpow_ne_zero _ (zetaRoot_prim.ne_zero (by norm_num))
          field_simp
        rw [this]
        exact Subgroup.mul_mem _ (Subgroup.mem_sup_right hxC)
          (Subgroup.mem_sup_left (Subgroup.zpow_mem _ (Subgroup.mem_zpowers _) _))
    -- reduce `a` modulo 512
    set b := a % 512 with hb
    have hbodd : Odd b := by
      rw [hb]
      have : a % 2 = 1 := Nat.odd_iff.mp ha
      rw [Nat.odd_iff]; omega
    have hb512 : b < 512 := Nat.mod_lt _ (by norm_num)
    have hyb : (y : CycField) = (1 - zetaRoot ^ b) / (1 - zetaRoot) := by
      rw [hy]; exact u_periodic a b hb.symm
    by_cases h256 : b < 256
    · exact small b hbodd h256 y hyb
    · have hb256 : 256 < b := by
        rcases Nat.lt_or_ge 256 b with h | h
        · exact h
        · have : b = 256 := by omega
          obtain ⟨m, hm⟩ := hbodd; omega
      -- b = 512 - c with c odd, c < 256
      obtain ⟨c, hc⟩ : ∃ c : ℕ, c = 512 - b := ⟨_, rfl⟩
      have hcodd : Odd c := by obtain ⟨m, hm⟩ := hbodd; exact ⟨255 - m, by omega⟩
      have hc256 : c < 256 := by omega
      -- u_b = -ζ^{-c} u_c
      obtain ⟨uc, huc⟩ : ∃ uc : CycField ˣ, (uc : CycField) = (1 - zetaRoot ^ c) / (1 - zetaRoot) := by
        by_cases hc1 : c = 1
        · exact ⟨1, by subst hc1; simp [div_self one_sub_zeta_ne]⟩
        · -- reuse `small`'s construction through the unit group of the field
          have hz0 : zetaRoot ^ c ≠ 1 := by
            intro h
            have := (zetaRoot_prim.pow_eq_one_iff_dvd c).mp h
            obtain ⟨d, hd⟩ := this
            obtain ⟨m, hm⟩ := hcodd
            omega
          have hne : (1 - zetaRoot ^ c) / (1 - zetaRoot) ≠ 0 :=
            div_ne_zero (sub_ne_zero.2 (Ne.symm hz0)) one_sub_zeta_ne
          exact ⟨Units.mk0 _ hne, rfl⟩
      have hucm := small c hcodd hc256 uc huc
      have hpow : zetaRoot ^ b = zetaRoot ^ 512 * (zetaRoot ^ c)⁻¹ := by
        have : b + c = 512 := by omega
        have h2 : zetaRoot ^ b * zetaRoot ^ c = zetaRoot ^ 512 := by rw [← pow_add, this]
        have hc0 : zetaRoot ^ c ≠ 0 := pow_ne_zero _ (zetaRoot_prim.ne_zero (by norm_num))
        field_simp
        exact h2
      have hy2 : y = (-1 : CycField ˣ) * (zetaUnit ^ (-(c : ℤ)) * uc) := by
        apply Units.ext
        have hz0 : zetaRoot ≠ 0 := zetaRoot_prim.ne_zero (by norm_num)
        have hc0 : zetaRoot ^ c ≠ 0 := pow_ne_zero _ hz0
        rw [Units.val_mul, Units.val_mul, Units.val_zpow_eq_zpow_val, zetaUnit_val, huc, hyb,
          zpow_neg, zpow_natCast, Units.val_neg, Units.val_one]
        have h1 : zetaRoot ^ b = (zetaRoot ^ c)⁻¹ := by rw [hpow, zeta_pow_512, one_mul]
        rw [h1]; field_simp
        rw [← neg_div, neg_sub]
      rw [hy2]
      refine Subgroup.mul_mem _ hm1 (Subgroup.mul_mem _ ?_ hucm)
      exact Subgroup.mem_sup_left (Subgroup.zpow_mem _ (Subgroup.mem_zpowers _) _)

/-- An integer power of `ζ` in the real unit group is `1` or `-1`. -/
lemma zpow_zeta_real (k : ℤ) (h : zetaUnit ^ k ∈ realUnits) :
    zetaUnit ^ k = 1 ∨ zetaUnit ^ k = -1 := by
  have hk : zetaUnit ^ k = zetaUnit ^ (k % 512).toNat := by
    have h0 : 0 ≤ k % 512 := Int.emod_nonneg _ (by norm_num)
    have h512 : zetaUnit ^ (512 : ℤ) = 1 := by
      apply Units.ext
      simp [zetaUnit_val, zeta_pow_512]
    rw [← zpow_natCast, show ((k % 512).toNat : ℤ) = k % 512 from Int.toNat_of_nonneg h0]
    conv_lhs => rw [← Int.emod_add_mul_ediv k 512]
    rw [zpow_add, zpow_mul, h512, one_zpow, mul_one]
  obtain ⟨-, r, hr⟩ := Subgroup.mem_inf.mp h
  have hval : (r : CycField) = zetaRoot ^ (k % 512).toNat := by
    have := congrArg (fun u : CycField ˣ => (u : CycField)) hr
    simp only [hk, Units.val_pow_eq_pow_val, zetaUnit_val] at this
    exact this
  rcases zeta_pow_real _ r hval with h1 | h1
  · left; rw [hk]; exact Units.ext (by simpa [zetaUnit_val] using h1)
  · right; rw [hk]; exact Units.ext (by simpa [zetaUnit_val] using h1)

/-- `G ∩ E⁺ = C⁺`. -/
lemma cyclotomicUnits_inf_real (hW2 : CyclotomicUnitIndex) :
    cyclotomicUnits ⊓ realUnits = realCyclotomicUnits := by
  apply le_antisymm
  · rintro v ⟨hvG, hvE⟩
    obtain ⟨z, hz, c, hc, rfl⟩ := Subgroup.mem_sup.mp (cyclotomicUnits_le_sup hvG)
    obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.mp hz
    have hzE : zetaUnit ^ k ∈ realUnits := by
      have : zetaUnit ^ k = (zetaUnit ^ k * c) * c⁻¹ := by simp
      rw [this]
      exact Subgroup.mul_mem _ hvE (Subgroup.inv_mem _ (hW2.1 hc))
    rcases zpow_zeta_real k hzE with h | h
    · rw [h, one_mul]; exact hc
    · rw [h]; exact Subgroup.mul_mem _ neg_one_mem_real hc
  · exact le_inf (realCyclotomicUnits_le) hW2.1

/-- `E = E⁺ G`. -/
lemma real_sup_cyclotomicUnits (hW1 : UnitsRootTimesReal) :
    realUnits ⊔ cyclotomicUnits = MonoidHom.range unitsToField := by
  apply le_antisymm
  · exact sup_le inf_le_left cyclotomicUnits_le_range
  · rintro _ ⟨u, rfl⟩
    obtain ⟨k, v, hv, huv⟩ := hW1 u
    rw [huv]
    have hz : zetaUnit ∈ cyclotomicUnits := Subgroup.subset_closure (Or.inl rfl)
    exact Subgroup.mul_mem _ (Subgroup.mem_sup_right (Subgroup.pow_mem _ hz _))
      (Subgroup.mem_sup_left hv)

/-- **Index of the cyclotomic units.** `[E : G] = [E⁺ : C⁺]`, which is the class number `h⁺`
of `ℚ(ζ + ζ⁻¹)` by the index formula. -/
theorem relIndex_cyclotomicUnits (hW1 : UnitsRootTimesReal) (hW2 : CyclotomicUnitIndex) :
    cyclotomicUnits.relIndex (MonoidHom.range unitsToField) = classNumber realSubfield := by
  rw [← real_sup_cyclotomicUnits hW1, Subgroup.relIndex_sup_right, ← Subgroup.inf_relIndex_right,
    cyclotomicUnits_inf_real hW2]
  exact hW2.2

end Weber512
