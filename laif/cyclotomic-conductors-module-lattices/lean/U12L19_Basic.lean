import Mathlib
/-!
# Cyclotomic subrings: saturation and direct summand

Let `L` be a cyclotomic extension of `Q` of conductor `c`, `ζ` a primitive `c`-th root of unity,
`d ∣ c` and `ξ = ζ^(c/d)`, a primitive `d`-th root of unity. We put `R = Z[ζ]`, `R_d = Z[ξ]` and
`F = Q(ξ)`. The ring `R_d` is the intersection of `R` with `F`, and it is a direct summand of `R`
as a `Z`-module.
-/

open Polynomial Algebra IntermediateField

set_option linter.unusedSectionVars false

namespace U12L19

variable {L : Type*} [Field L] [CharZero L] {c : ℕ} [NeZero c] [IsCyclotomicExtension {c} ℚ L]

/-- The primitive `d`-th root of unity `ζ^(c/d)`. -/
lemma isPrimitiveRoot_sub {ζ : L} (hζ : IsPrimitiveRoot ζ c) {d : ℕ} (hd : d ∣ c) :
    IsPrimitiveRoot (ζ ^ (c / d)) d := by
  have hc : 0 < c := Nat.pos_of_ne_zero (NeZero.ne c)
  have hdpos : 0 < d := Nat.pos_of_dvd_of_pos hd hc
  have h := hζ.pow_of_dvd (p := c / d) (Nat.div_pos (Nat.le_of_dvd hc hd) hdpos).ne'
    (Nat.div_dvd_of_dvd hd)
  rwa [Nat.div_div_self hd (NeZero.ne c)] at h

/-- `Z[ζ]`. -/
noncomputable def R (ζ : L) : Subalgebra ℤ L := Algebra.adjoin ℤ {ζ}

/-- `Z[ζ^(c/d)]`. -/
noncomputable def Rd (c d : ℕ) (ζ : L) : Subalgebra ℤ L := Algebra.adjoin ℤ {ζ ^ (c / d)}

/-- `Q(ζ^(c/d))`. -/
noncomputable def Fd (c d : ℕ) (ζ : L) : IntermediateField ℚ L := IntermediateField.adjoin ℚ {ζ ^ (c / d)}

lemma Rd_le_R (d : ℕ) (ζ : L) : Rd c d ζ ≤ R ζ := by
  unfold Rd R
  rw [Algebra.adjoin_le_iff]
  intro x hx
  rw [Set.mem_singleton_iff] at hx
  subst hx
  exact Subalgebra.pow_mem _ (Algebra.self_mem_adjoin_singleton ℤ ζ) _

lemma Rd_le_Fd (d : ℕ) (ζ : L) : (Rd c d ζ : Set L) ⊆ Fd c d ζ := by
  unfold Rd Fd
  intro x hx
  have : Algebra.adjoin ℤ {ζ ^ (c / d)} ≤ ((IntermediateField.adjoin ℚ {ζ ^ (c / d)}).toSubalgebra).restrictScalars ℤ := by
    rw [Algebra.adjoin_le_iff]
    intro y hy
    rw [Set.mem_singleton_iff] at hy
    subst hy
    exact IntermediateField.subset_adjoin ℚ _ (Set.mem_singleton _)
  exact this hx

lemma isIntegral_of_mem_R {ζ : L} (hζ : IsPrimitiveRoot ζ c) {x : L} (hx : x ∈ R ζ) :
    IsIntegral ℤ x := by
  have hint : IsIntegral ℤ ζ := hζ.isIntegral (Nat.pos_of_ne_zero (NeZero.ne c))
  exact (IsIntegral.of_mem_of_fg _ hint.fg_adjoin_singleton x hx)

/-- An element of `Q(ζ^(c/d))` that is integral over `Z` lies in `Z[ζ^(c/d)]`. -/
theorem mem_Rd_of_integral_of_mem_Fd {ζ : L} (hζ : IsPrimitiveRoot ζ c) {d : ℕ} (hd : d ∣ c)
    {x : L} (hint : IsIntegral ℤ x) (hxF : x ∈ Fd c d ζ) : x ∈ Rd c d ζ := by
  have := IsCyclotomicExtension.numberField {c} ℚ L
  have hdpos : 0 < d := Nat.pos_of_dvd_of_pos hd (Nat.pos_of_ne_zero (NeZero.ne c))
  have : NeZero d := ⟨hdpos.ne'⟩
  have hξ := isPrimitiveRoot_sub hζ hd
  have := hξ.intermediateField_adjoin_isCyclotomicExtension ℚ
  set ξ := ζ ^ (c / d) with hξdef
  have hξ' : IsPrimitiveRoot (⟨ξ, IntermediateField.subset_adjoin ℚ _ (Set.mem_singleton _)⟩ :
      ℚ⟮ξ⟯) d := by
    rw [← IsPrimitiveRoot.coe_submonoidClass_iff]; exact hξ
  have hcl := IsCyclotomicExtension.Rat.isIntegralClosure_adjoin_singleton (K := ℚ⟮ξ⟯) hξ'
  have hint' : IsIntegral ℤ (⟨x, hxF⟩ : ℚ⟮ξ⟯) :=
    (isIntegral_algebraMap_iff (R := ℤ) (A := ℚ⟮ξ⟯) (B := L)).1 hint
  obtain ⟨y, hy⟩ := hcl.isIntegral_iff.1 hint'
  have : (y : ℚ⟮ξ⟯) = ⟨x, hxF⟩ := hy
  have hyx : ((y : ℚ⟮ξ⟯) : L) = x := by rw [this]
  have hmem : ((y : ℚ⟮ξ⟯) : L) ∈ Algebra.adjoin ℤ {ξ} := by
    have h2 : ((y : ℚ⟮ξ⟯) : L) ∈ (Algebra.adjoin ℤ {(⟨ξ, IntermediateField.subset_adjoin ℚ _
        (Set.mem_singleton _)⟩ : ℚ⟮ξ⟯)}).map (IsScalarTower.toAlgHom ℤ ℚ⟮ξ⟯ L) :=
      Subalgebra.mem_map.2 ⟨y, y.2, rfl⟩
    rwa [AlgHom.map_adjoin_singleton] at h2
  rw [← hyx]; exact hmem

/-- Saturation: an element of `Z[ζ]` lying in `Q(ζ^(c/d))` lies in `Z[ζ^(c/d)]`. -/
theorem mem_Rd_of_mem_R_of_mem_Fd {ζ : L} (hζ : IsPrimitiveRoot ζ c) {d : ℕ} (hd : d ∣ c)
    {x : L} (hxR : x ∈ R ζ) (hxF : x ∈ Fd c d ζ) : x ∈ Rd c d ζ :=
  mem_Rd_of_integral_of_mem_Fd hζ hd (isIntegral_of_mem_R hζ hxR) hxF

/-- `Z[ζ^(c/d)]` as a `Z`-submodule of `Z[ζ]`. -/
noncomputable def RdIn (c d : ℕ) (ζ : L) : Submodule ℤ (R ζ) :=
  Submodule.comap (R ζ).val.toLinearMap (Rd c d ζ).toSubmodule

lemma finite_R {ζ : L} (hζ : IsPrimitiveRoot ζ c) : Module.Finite ℤ (R ζ) := by
  have hint : IsIntegral ℤ ζ := hζ.isIntegral (Nat.pos_of_ne_zero (NeZero.ne c))
  exact Module.Finite.iff_fg.2 hint.fg_adjoin_singleton

/-- The quotient `Z[ζ] / Z[ζ^(c/d)]` is torsion free. -/
lemma noZeroSMulDivisors_quot {ζ : L} (hζ : IsPrimitiveRoot ζ c) {d : ℕ} (hd : d ∣ c) :
    NoZeroSMulDivisors ℤ (R ζ ⧸ RdIn c d ζ) := by
  refine ⟨fun {n x} h => ?_⟩
  by_cases hn : n = 0
  · exact Or.inl hn
  right
  obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero] at h
  rw [Submodule.Quotient.mk_eq_zero]
  have h1 : ((n • y : R ζ) : L) ∈ Rd c d ζ := h
  have h2 : (n • (y : L)) ∈ Fd c d ζ := Rd_le_Fd d ζ (by simpa using h1)
  have h3 : (y : L) ∈ Fd c d ζ := by
    have hn' : (n : L) ≠ 0 := by exact_mod_cast hn
    have : (y : L) = (n : L)⁻¹ * (n • (y : L)) := by
      rw [zsmul_eq_mul, inv_mul_cancel_left₀ hn']
    rw [this]
    exact (Fd c d ζ).mul_mem ((Fd c d ζ).inv_mem ((Fd c d ζ).intCast_mem n)) h2
  exact mem_Rd_of_mem_R_of_mem_Fd hζ hd y.2 h3

/-- `Z[ζ^(c/d)]` is a direct summand of `Z[ζ]` as a `Z`-module. -/
theorem Rd_directSummand {ζ : L} (hζ : IsPrimitiveRoot ζ c) {d : ℕ} (hd : d ∣ c) :
    ∃ Q : Submodule ℤ (R ζ), IsCompl (RdIn c d ζ) Q := by
  have := finite_R hζ
  have := noZeroSMulDivisors_quot hζ hd
  have hfree : Module.Free ℤ (R ζ ⧸ RdIn c d ζ) := Module.free_of_finite_type_torsion_free'
  obtain ⟨s, hs⟩ := LinearMap.exists_rightInverse_of_surjective (RdIn c d ζ).mkQ
    (Submodule.range_mkQ _)
  have key : ∀ x : R ζ, x - s ((RdIn c d ζ).mkQ x) ∈ RdIn c d ζ := fun x => by
    rw [← Submodule.Quotient.mk_eq_zero, Submodule.Quotient.mk_sub]
    have := LinearMap.congr_fun hs ((RdIn c d ζ).mkQ x)
    simp only [LinearMap.comp_apply, Module.End.one_apply, Submodule.mkQ_apply] at this
    simp only [LinearMap.sub_apply, LinearMap.id_apply, LinearMap.comp_apply,
      Submodule.mkQ_apply] at *
    rw [this, sub_self]
  let r : R ζ →ₗ[ℤ] RdIn c d ζ :=
    LinearMap.codRestrict (RdIn c d ζ) (LinearMap.id - s ∘ₗ (RdIn c d ζ).mkQ) key
  refine ⟨LinearMap.ker r, LinearMap.isCompl_of_proj (f := r) (fun x => ?_)⟩
  apply Subtype.ext
  have hx : (RdIn c d ζ).mkQ (x : R ζ) = 0 := (Submodule.Quotient.mk_eq_zero _).2 x.2
  simp [r, hx]

end U12L19
