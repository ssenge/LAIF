import Mathlib
import Targets.LatDefs
import Units.L5Val

set_option linter.unusedSectionVars false
set_option linter.overlappingInstances false

/-!
# Bases, Gram determinants, and restriction of scalars for Hermitian lattices

Core structural lemmas on `Targets.Herm`:
* `card_above_totallyReal` and `res_valid_of_valid`: validity of `Herm.res` for any extension
  of totally real number fields;
* `exists_isZBasisOf_of_fg`: every finitely generated `ℤ`-submodule of a `ℚ`-vector space has a
  finite `ℤ`-basis;
* `gramDet_of_matrix_mul`, `gramDet_eq_of_isZBasisOf`, `gramDet_pos_of_valid`: change-of-basis
  formula, basis independence, and positivity of the Gram determinant;
* `rankOne_muMax_eq_deg`: every rank-one lattice satisfies `μmax(L) = deg L`;
* `deg_res_shift`, `relSlope_res_shift`, `muMin_res_ge`: the slope shift by `ln c_{F'}`
  between `Res_{F/F'}` and `Res_{F/ℚ}` (Lemma 4(a)).
-/

open scoped BigOperators Matrix
open Targets NumberField Module

namespace U12H4

noncomputable section
open Classical

/-! ### Restriction of scalars validity without a Galois hypothesis -/

/-- For an extension `F/F'` of totally real number fields, every real place of `F'` has
`[F : F']` extensions to `F`. -/
theorem card_above_totallyReal {F' F : Type} [Field F'] [NumberField F'] [IsTotallyReal F']
    [Field F] [NumberField F] [IsTotallyReal F] [Algebra F' F] (σ' : F' →+* ℝ) :
    Fintype.card (Above F' F σ') = Module.finrank F' F := by
  have : FiniteDimensional F' F := Module.Finite.of_restrictScalars_finite ℚ F' F
  let : Algebra F' ℂ := (Complex.ofRealHom.comp σ').toAlgebra
  have e : Above F' F σ' ≃ (F →ₐ[F'] ℂ) :=
    Equiv.ofBijective
      (fun τ => { Complex.ofRealHom.comp τ.1 with
        commutes' := fun a => by
          have := RingHom.congr_fun τ.2 a
          exact congrArg Complex.ofReal this })
      ⟨fun τ₁ τ₂ h => Subtype.ext (RingHom.ext fun x =>
          Complex.ofReal_injective (DFunLike.congr_fun h x)),
       fun φ => by
        have hr := IsTotallyReal.complexEmbedding_isReal (φ : F →+* ℂ)
        refine ⟨⟨hr.embedding, RingHom.ext fun a => ?_⟩, AlgHom.ext fun x => ?_⟩
        · apply Complex.ofReal_injective
          simp only [RingHom.comp_apply]
          rw [ComplexEmbedding.IsReal.coe_embedding_apply]
          simp [RingHom.algebraMap_toAlgebra]
        · exact ComplexEmbedding.IsReal.coe_embedding_apply hr x⟩
  rw [Fintype.card_congr e]
  exact AlgHom.card F' F ℂ

/-- Restriction of scalars preserves `Herm.Valid` for any extension of totally real fields. -/
theorem res_valid_of_valid {F' F : Type} [Field F'] [NumberField F'] [IsTotallyReal F']
    [Field F] [NumberField F] [IsTotallyReal F] [Algebra F' F]
    {V : Type} [AddCommGroup V] [Module F V] [FiniteDimensional F V]
    (H : Herm F V) (hH : H.Valid) : (H.res (F' := F')).Valid := by
  have : FiniteDimensional F' F := Module.Finite.of_restrictScalars_finite ℚ F' F
  obtain ⟨hsym, hpos, hspan, hdim, hsep⟩ := hH
  have hd : (0 : ℝ) < 1 / (Module.finrank F' F : ℝ) :=
    one_div_pos.mpr (Nat.cast_pos.mpr Module.finrank_pos)
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro σ' x y
    show (1 / (Module.finrank F' F : ℝ)) * ∑ σ : Above F' F σ', H.h σ.1 (x σ) (y σ) =
      (1 / (Module.finrank F' F : ℝ)) * ∑ σ : Above F' F σ', H.h σ.1 (y σ) (x σ)
    simp_rw [hsym _ (x _) (y _)]
  · intro σ' x hx
    show 0 < (1 / (Module.finrank F' F : ℝ)) * ∑ σ : Above F' F σ', H.h σ.1 (x σ) (x σ)
    refine mul_pos hd ?_
    obtain ⟨σ1, h1⟩ : ∃ σ, x σ ≠ 0 := by
      by_contra h
      push Not at h
      exact hx (funext h)
    refine Finset.sum_pos' (fun σ _ => ?_) ⟨σ1, Finset.mem_univ _, hpos _ _ h1⟩
    by_cases h : x σ = 0
    · simp [h]
    · exact (hpos _ _ h).le
  · intro σ'
    change Submodule.span ℝ (Set.range fun x : V => fun τ : Above F' F σ' => H.ι τ.1 x) = ⊤
    set S := Submodule.span ℝ (Set.range fun x : V => fun τ : Above F' F σ' => H.ι τ.1 x)
    let G : Subalgebra ℝ (Above F' F σ' → ℝ) :=
      { carrier := {w | ∀ f ∈ S, (fun τ => w τ • f τ) ∈ S}
        mul_mem' := fun {a b} ha hb f hf => by
          have := ha _ (hb f hf)
          convert this using 1
          funext τ
          simp [mul_smul]
        one_mem' := fun f hf => by simpa using hf
        add_mem' := fun {a b} ha hb f hf => by
          have := add_mem (ha f hf) (hb f hf)
          convert this using 1
          funext τ
          simp [add_smul]
        zero_mem' := fun f hf => by
          convert S.zero_mem using 1
          funext τ
          simp
        algebraMap_mem' := fun r f hf => by
          have := S.smul_mem r hf
          convert this using 1
          funext τ
          simp }
    have hD : ∀ a : F, (fun τ : Above F' F σ' => τ.1 a) ∈ G := by
      intro a f hf
      induction hf using Submodule.span_induction with
      | mem f hf =>
        obtain ⟨x, rfl⟩ := hf
        refine Submodule.subset_span ⟨a • x, ?_⟩
        funext τ
        simp [H.ι_smul]
      | zero =>
        convert S.zero_mem using 1
        funext τ
        simp
      | add f g _ _ hf hg =>
        have := add_mem hf hg
        convert this using 1
        funext τ
        simp [smul_add]
      | smul r f _ hf =>
        have := S.smul_mem r hf
        convert this using 1
        funext τ
        exact smul_comm _ _ _
    have hind : ∀ τ0 : Above F' F σ', ∃ e ∈ G, e τ0 = 1 ∧ ∀ τ, τ ≠ τ0 → e τ = 0 := by
      intro τ0
      have hsepτ : ∀ τ, τ ≠ τ0 → ∃ a : F, τ0.1 a ≠ τ.1 a := by
        intro τ hτ
        by_contra h
        push Not at h
        exact hτ (Subtype.ext (RingHom.ext fun a => (h a).symm))
      choose! a ha using hsepτ
      let eα : Above F' F σ' → (Above F' F σ' → ℝ) := fun τ =>
        (τ0.1 (a τ) - τ.1 (a τ))⁻¹ •
          ((fun τ' : Above F' F σ' => τ'.1 (a τ)) - algebraMap ℝ _ (τ.1 (a τ)))
      have heα : ∀ τ, eα τ ∈ G := fun τ =>
        G.smul_mem (G.sub_mem (hD _) (G.algebraMap_mem _)) _
      refine ⟨∏ τ ∈ Finset.univ.erase τ0, eα τ, Subalgebra.prod_mem _ fun τ _ => heα τ, ?_, ?_⟩
      · rw [Finset.prod_apply]
        refine Finset.prod_eq_one fun τ hτ => ?_
        have := sub_ne_zero.mpr (ha τ (Finset.ne_of_mem_erase hτ))
        simp [eα, this]
      · intro τ hτ
        rw [Finset.prod_apply]
        refine Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hτ, Finset.mem_univ _⟩) ?_
        simp [eα]
    have hex : ∀ τ0 : Above F' F σ', ∀ p : H.P τ0.1, ∃ f ∈ S, f τ0 = p := by
      intro τ0 p
      have hp : p ∈ Submodule.span ℝ (Set.range (H.ι τ0.1)) := by
        rw [hspan]; exact Submodule.mem_top
      induction hp using Submodule.span_induction with
      | mem p hp =>
        obtain ⟨x, rfl⟩ := hp
        exact ⟨_, Submodule.subset_span ⟨x, rfl⟩, rfl⟩
      | zero => exact ⟨0, S.zero_mem, rfl⟩
      | add p q _ _ hp hq =>
        obtain ⟨f, hf, rfl⟩ := hp
        obtain ⟨g, hg, rfl⟩ := hq
        exact ⟨f + g, add_mem hf hg, rfl⟩
      | smul r p _ hp =>
        obtain ⟨f, hf, rfl⟩ := hp
        exact ⟨r • f, S.smul_mem r hf, rfl⟩
    have hsingle : ∀ τ0 : Above F' F σ', ∀ p : H.P τ0.1, Pi.single τ0 p ∈ S := by
      intro τ0 p
      obtain ⟨f, hf, hf0⟩ := hex τ0 p
      obtain ⟨e, he, he1, he0⟩ := hind τ0
      have := he f hf
      convert this using 1
      funext τ
      by_cases h : τ = τ0
      · subst h
        simp [he1, hf0]
      · simp [he0 τ h, Pi.single_eq_of_ne h]
    refine eq_top_iff.mpr fun f _ => ?_
    rw [← Finset.univ_sum_single f]
    exact Submodule.sum_mem _ fun τ _ => hsingle τ (f τ)
  · intro σ'
    have : ∀ τ : Above F' F σ', Module.Finite ℝ (H.P τ.1) := fun τ => Targets.finite_P H _ (hspan _)
    change Module.finrank ℝ (∀ τ : Above F' F σ', H.P τ.1) = Module.finrank F' (ResV F' F V)
    rw [Module.finrank_pi_fintype]
    simp only [hdim, Finset.sum_const, Finset.card_univ, card_above_totallyReal, smul_eq_mul]
    let : Module F (ResV F' F V) := inferInstanceAs (Module F V)
    have : IsScalarTower F' F (ResV F' F V) :=
      ⟨fun a b x => by
        show (a • b) • (show V from x) = algebraMap F' F a • (b • (show V from x))
        rw [Algebra.smul_def, mul_smul]⟩
    exact Module.finrank_mul_finrank F' F (ResV F' F V)
  · intro x hx
    refine hsep x fun τ => ?_
    exact congrFun (hx (τ.comp (algebraMap F' F))) ⟨τ, rfl⟩

/-! ### `ℤ`-bases and ranks -/

/-- Every `ℤ`-submodule of a `ℚ`-vector space is `𝓞 ℚ`-stable. -/
theorem isOStable_rat {V : Type*} [AddCommGroup V] [Module ℚ V] (M : Submodule ℤ V) :
    IsOStable ℚ M := by
  intro a x hx
  obtain ⟨y, rfl⟩ := Rat.ringOfIntegersEquiv.symm.surjective a
  rw [Rat.ringOfIntegersEquiv_symm_apply_coe, Int.cast_smul_eq_zsmul ℚ]
  exact M.smul_mem y hx

/-- A `ℚ`-vector space is torsion-free over `ℤ`. -/
theorem isTorsionFree_int_of_rat {V : Type*} [AddCommGroup V] [Module ℚ V] :
    Module.IsTorsionFree ℤ V where
  isSMulRegular r hr x y hxy := by
    have hr0 : (r : ℚ) ≠ 0 := by
      have : r ≠ 0 := hr.ne_zero
      exact_mod_cast this
    have hq : (r : ℚ) • x = (r : ℚ) • y := by
      simpa [Int.cast_smul_eq_zsmul ℚ] using hxy
    have hq' := congrArg ((r : ℚ)⁻¹ • ·) hq
    simpa [smul_smul, inv_mul_cancel₀ hr0] using hq'

/-- The `ℚ`-rank of a subgroup equals the size of any `ℤ`-basis. -/
theorem rk_of_isZBasisOf {V : Type*} [AddCommGroup V] [Module ℚ V]
    {M : Submodule ℤ V} {n : ℕ} {b : Fin n → V} (hb : IsZBasisOf M b) :
    rk ℚ M = n := by
  have hli : LinearIndependent ℚ b := (LinearIndependent.iff_fractionRing ℤ ℚ).mp hb.1
  unfold rk
  rw [← hb.2, Submodule.span_span_of_tower ℤ ℚ, finrank_span_eq_card hli, Fintype.card_fin]

/-- Every finitely generated `ℤ`-submodule of a `ℚ`-vector space admits a `ℤ`-basis of length
`rk ℚ M`. -/
theorem exists_isZBasisOf_of_fg {V : Type*} [AddCommGroup V] [Module ℚ V]
    {M : Submodule ℤ V} (hM : M.FG) :
    ∃ (b : Fin (rk ℚ M) → V), IsZBasisOf M b := by
  have : Module.Finite ℤ M := Module.Finite.iff_fg.mpr hM
  have : Module.IsTorsionFree ℤ V := isTorsionFree_int_of_rat
  obtain ⟨n, B⟩ := Module.basisOfFiniteTypeTorsionFree' (R := ℤ) (M := M)
  let b : Fin n → V := fun i => (B i : V)
  have hb : IsZBasisOf M b := by
    refine ⟨?_, ?_⟩
    · exact B.linearIndependent.map' M.subtype (Submodule.ker_subtype M)
    · refine le_antisymm ?_ ?_
      · rw [Submodule.span_le]
        rintro _ ⟨i, rfl⟩
        exact (B i).2
      · intro x hx
        have hrepr := B.sum_repr ⟨x, hx⟩
        have hval := congrArg M.subtype hrepr
        simp only [map_sum, map_smul, Submodule.coe_subtype] at hval
        rw [← hval]
        refine Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ ?_
        exact Submodule.subset_span ⟨i, rfl⟩
  have hn : rk ℚ M = n := rk_of_isZBasisOf hb
  exact ⟨b ∘ finCongr hn, by
    refine ⟨hb.1.comp _ (finCongr hn).injective, ?_⟩
    rw [Set.range_comp, Equiv.range_eq_univ, Set.image_univ, hb.2]⟩

/-- Any `ℤ`-submodule contained in a finitely generated `ℤ`-submodule is finitely generated. -/
theorem fg_of_le_fg {V : Type*} [AddCommGroup V] {S M : Submodule ℤ V}
    (hSM : S ≤ M) (hM : M.FG) : S.FG := by
  have : Module.Finite ℤ M := Module.Finite.iff_fg.mpr hM
  let S' : Submodule ℤ M := S.comap M.subtype
  have hS' : S'.FG := IsNoetherian.noetherian S'
  have hmap : S'.map M.subtype = S := by
    rw [Submodule.map_comap_eq, Submodule.range_subtype, inf_eq_right.mpr hSM]
  rw [← hmap]
  exact hS'.map M.subtype

/-- View a `ℤ`-submodule of `ResV F' F V` as a `ℤ`-submodule of `ResV ℚ F V`. -/
def toResQ {F' F : Type} [Field F'] [NumberField F'] [Field F] [NumberField F] [Algebra F' F]
    {V : Type*} [AddCommGroup V] [Module F V]
    (S : Submodule ℤ (ResV F' F V)) : Submodule ℤ (ResV ℚ F V) where
  carrier := (S : Set (ResV F' F V))
  add_mem' := S.add_mem
  zero_mem' := S.zero_mem
  smul_mem' := fun c _ hx => S.smul_mem c hx

@[simp]
theorem toResQ_resSub {F' F : Type} [Field F'] [NumberField F'] [Field F] [NumberField F]
    [Algebra F' F] {V : Type*} [AddCommGroup V] [Module F V] (M : Submodule ℤ V) :
    toResQ (resSub (F' := F') (F := F) M) = resSub (F' := ℚ) (F := F) M := rfl

@[simp]
theorem mem_toResQ {F' F : Type} [Field F'] [NumberField F'] [Field F] [NumberField F]
    [Algebra F' F] {V : Type*} [AddCommGroup V] [Module F V]
    {S : Submodule ℤ (ResV F' F V)} {x : V} :
    (show ResV ℚ F V from x) ∈ toResQ S ↔ (show ResV F' F V from x) ∈ S := Iff.rfl

/-- For an `𝓞 F`-stable subgroup `S` of an `F`-vector space `V`, `rk ℚ (resSub S) = [F : ℚ] * rk F S`. -/
theorem rk_rat_eq_finrank_mul_rk {F : Type} [Field F] [NumberField F]
    {V : Type*} [AddCommGroup V] [Module F V] [FiniteDimensional F V]
    (S : Submodule ℤ V) (hS : IsOStable F S) :
    rk ℚ (resSub (F' := ℚ) (F := F) S) = Module.finrank ℚ F * rk F S := by
  let : Module ℚ V := Module.compHom V (algebraMap ℚ F)
  have : IsScalarTower ℚ F V :=
    ⟨fun q a x => by
      show (q • a) • x = algebraMap ℚ F q • (a • x)
      rw [Algebra.smul_def, mul_smul]⟩
  have hspan : Submodule.span ℚ (S : Set V) = (Submodule.span F (S : Set V)).restrictScalars ℚ := by
    apply le_antisymm
    · rw [Submodule.span_le]
      intro x hx
      exact Submodule.subset_span hx
    · intro x hx
      change x ∈ Submodule.span F (S : Set V) at hx
      induction hx using Submodule.span_induction with
      | mem x hx => exact Submodule.subset_span hx
      | zero => exact Submodule.zero_mem _
      | add x y _ _ hx hy => exact Submodule.add_mem _ hx hy
      | smul a x _ hx =>
        obtain ⟨⟨r, ⟨_, k, hk, rfl⟩⟩, hdr⟩ :=
          IsLocalization.surj (Algebra.algebraMapSubmonoid (𝓞 F) (nonZeroDivisors ℤ)) a
        have hk0 : (k : ℚ) ≠ 0 := by
          have : k ≠ 0 := nonZeroDivisors.coe_ne_zero ⟨k, hk⟩
          exact_mod_cast this
        have hka : a = (k : ℚ)⁻¹ • (algebraMap (𝓞 F) F r) := by
          have h1 : a * algebraMap (𝓞 F) F (algebraMap ℤ (𝓞 F) k) = algebraMap (𝓞 F) F r := hdr
          have h2 : algebraMap (𝓞 F) F (algebraMap ℤ (𝓞 F) k) = algebraMap ℚ F (k : ℚ) := by
            simp
          rw [h2] at h1
          have hkF : algebraMap ℚ F (k : ℚ) ≠ 0 := by
            simpa using (algebraMap ℚ F).injective.ne hk0
          rw [Algebra.smul_def, map_inv₀]
          apply mul_right_cancel₀ hkF
          rw [h1, mul_comm, ← mul_assoc, mul_inv_cancel₀ hkF, one_mul]
        have hr_mem : ∀ y ∈ Submodule.span ℚ (S : Set V), (r : F) • y ∈ Submodule.span ℚ (S : Set V) := by
          intro y hy
          induction hy using Submodule.span_induction with
          | mem y hy => exact Submodule.subset_span (hS r y hy)
          | zero => simp
          | add y z _ _ hy hz => rw [smul_add]; exact Submodule.add_mem _ hy hz
          | smul q y _ hy =>
            have hcomm : (r : F) • (q • y) = q • ((r : F) • y) := by
              change (r : F) • (algebraMap ℚ F q • y) = algebraMap ℚ F q • ((r : F) • y)
              rw [smul_smul, smul_smul, mul_comm]
            rw [hcomm]
            exact Submodule.smul_mem _ q hy
        rw [hka, smul_assoc]
        exact Submodule.smul_mem _ (k : ℚ)⁻¹ (hr_mem x hx)
  have h1 : rk ℚ (resSub (F' := ℚ) (F := F) S) = Module.finrank ℚ (Submodule.span ℚ (S : Set V)) := rfl
  rw [h1, hspan]
  exact (Module.finrank_mul_finrank ℚ F (Submodule.span F (S : Set V))).symm

/-- For an `𝓞 F'`-stable subgroup `S` of `ResV F' F V`, `rk ℚ (toResQ S) = [F' : ℚ] * rk F' S`. -/
theorem rk_toResQ_eq {F' F : Type} [Field F'] [NumberField F'] [Field F] [NumberField F]
    [Algebra F' F] {V : Type*} [AddCommGroup V] [Module F V] [FiniteDimensional F V]
    (S : Submodule ℤ (ResV F' F V)) (hS : IsOStable F' S) :
    rk ℚ (toResQ S) = Module.finrank ℚ F' * rk F' S := by
  have : FiniteDimensional F' F := Module.Finite.of_restrictScalars_finite ℚ F' F
  have : FiniteDimensional F' (ResV F' F V) := by
    let : Module F (ResV F' F V) := inferInstanceAs (Module F V)
    have : Module.Finite F (ResV F' F V) := inferInstanceAs (Module.Finite F V)
    have : IsScalarTower F' F (ResV F' F V) :=
      ⟨fun a b x => by
        show (a • b) • (show V from x) = algebraMap F' F a • (b • (show V from x))
        rw [Algebra.smul_def, mul_smul]⟩
    exact Module.Finite.trans (R := F') F (ResV F' F V)
  have h := rk_rat_eq_finrank_mul_rk (F := F') (V := ResV F' F V) S hS
  rw [← h]
  let e : ResV ℚ F V ≃ₗ[ℚ] ResV ℚ F' (ResV F' F V) :=
    { toFun := fun x => x
      invFun := fun x => x
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_add' := fun _ _ => rfl
      map_smul' := fun q x => by
        show (algebraMap ℚ F q) • (show V from x) =
          (algebraMap F' F (algebraMap ℚ F' q)) • (show V from x)
        have hcomp : (algebraMap F' F).comp (algebraMap ℚ F') = algebraMap ℚ F :=
          Subsingleton.elim _ _
        have hq := RingHom.congr_fun hcomp q
        simp only [RingHom.comp_apply] at hq
        rw [hq] }
  have hmap : (Submodule.span ℚ (toResQ S : Set (ResV ℚ F V))).map e.toLinearMap =
      Submodule.span ℚ (resSub (F' := ℚ) (F := F') S : Set (ResV ℚ F' (ResV F' F V))) := by
    rw [Submodule.map_span]
    congr 1
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      change (show ResV F' F V from y) ∈ S
      exact hy
    · intro hx
      exact ⟨(show ResV ℚ F V from x), hx, rfl⟩
  unfold rk
  rw [← hmap, LinearEquiv.finrank_map_eq]

/-- `IsOStable F M` implies `IsOStable F' (resSub M)`. -/
theorem isOStable_resSub {F' F : Type} [Field F'] [NumberField F'] [Field F] [NumberField F]
    [Algebra F' F] {V : Type*} [AddCommGroup V] [Module F V]
    {M : Submodule ℤ V} (hM : IsOStable F M) : IsOStable F' (resSub (F' := F') (F := F) M) := by
  intro a x hx
  have ha : IsIntegral ℤ (algebraMap F' F (a : F')) :=
    IsIntegral.map (IsScalarTower.toAlgHom ℤ F' F) a.2
  exact hM ⟨algebraMap F' F (a : F'), ha⟩ x hx

/-- `S.FG` transfers to `(resSub S).FG`. -/
theorem resSub_fg {F' F : Type} [Field F'] [NumberField F'] [Field F] [NumberField F]
    [Algebra F' F] {V : Type*} [AddCommGroup V] [Module F V]
    {S : Submodule ℤ V} (h : S.FG) : (resSub (F' := F') (F := F) S).FG := by
  obtain ⟨s, hs⟩ := h
  refine ⟨s, ?_⟩
  ext x
  change x ∈ Submodule.span ℤ (s : Set V) ↔ x ∈ S
  rw [hs]

/-- `S.FG` transfers to `(toResQ S).FG`. -/
theorem toResQ_fg {F' F : Type} [Field F'] [NumberField F'] [Field F] [NumberField F]
    [Algebra F' F] {V : Type*} [AddCommGroup V] [Module F V]
    {S : Submodule ℤ (ResV F' F V)} (h : S.FG) : (toResQ S).FG := by
  obtain ⟨s, hs⟩ := h
  refine ⟨s, ?_⟩
  ext x
  exact SetLike.ext_iff.mp hs x

/-- `IsLattice F M` implies `IsLattice F' (resSub M)`. -/
theorem isLattice_resSub {F' F : Type} [Field F'] [NumberField F'] [Field F] [NumberField F]
    [Algebra F' F] {V : Type*} [AddCommGroup V] [Module F V]
    {M : Submodule ℤ V} (hM : IsLattice F M) : IsLattice F' (resSub (F' := F') (F := F) M) :=
  ⟨isOStable_resSub hM.1, resSub_fg hM.2⟩

/-- `rk F' (resSub M) = [F : F'] * rk F M` for `IsOStable F M`. -/
theorem rk_resSub {F' F : Type} [Field F'] [NumberField F'] [Field F] [NumberField F]
    [Algebra F' F] {V : Type*} [AddCommGroup V] [Module F V] [FiniteDimensional F V]
    (M : Submodule ℤ V) (hM : IsOStable F M) :
    rk F' (resSub (F' := F') (F := F) M) = Module.finrank F' F * rk F M := by
  have : FiniteDimensional F' F := Module.Finite.of_restrictScalars_finite ℚ F' F
  have h1 := rk_toResQ_eq (F' := F') (F := F) (resSub (F' := F') (F := F) M) (isOStable_resSub hM)
  have h2 := rk_rat_eq_finrank_mul_rk M hM
  rw [toResQ_resSub, h2, ← Module.finrank_mul_finrank ℚ F' F, mul_assoc] at h1
  exact Nat.eq_of_mul_eq_mul_left Module.finrank_pos h1.symm

/-! ### Gram determinant change of basis, basis independence, and positivity -/

/-- Under a `ℤ`-linear change of generators `b₁ i = ∑ j, z i j • b₂ j`, the Gram determinant scales
by `(det z)^2`. -/
theorem gramDet_of_matrix_mul {F : Type*} [Field F] [NumberField F]
    {V : Type*} [AddCommGroup V] [Module F V] (H : Herm F V)
    {n : ℕ} (b₁ b₂ : Fin n → V) (z : Matrix (Fin n) (Fin n) ℤ)
    (h : ∀ i, b₁ i = ∑ j, z i j • b₂ j) :
    H.gramDet b₁ = (z.det : ℝ) ^ 2 * H.gramDet b₂ := by
  let Z : Matrix (Fin n) (Fin n) ℝ := z.map (Int.cast : ℤ → ℝ)
  let G₂ : Matrix (Fin n) (Fin n) ℝ :=
    Matrix.of fun k l => ∑ σ : F →+* ℝ, H.h σ (H.ι σ (b₂ k)) (H.ι σ (b₂ l))
  have hmat :
      (Matrix.of fun i j : Fin n => ∑ σ : F →+* ℝ, H.h σ (H.ι σ (b₁ i)) (H.ι σ (b₁ j))) =
        Z * G₂ * Zᵀ := by
    ext i j
    simp only [Matrix.of_apply, Matrix.mul_apply, Matrix.transpose_apply, Z, G₂, Matrix.map_apply]
    have hi : ∀ σ, H.ι σ (b₁ i) = ∑ k, (z i k : ℝ) • H.ι σ (b₂ k) := fun σ => by
      rw [h i, map_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [map_zsmul, Int.cast_smul_eq_zsmul ℝ]
    have hj : ∀ σ, H.ι σ (b₁ j) = ∑ l, (z j l : ℝ) • H.ι σ (b₂ l) := fun σ => by
      rw [h j, map_sum]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [map_zsmul, Int.cast_smul_eq_zsmul ℝ]
    simp_rw [hi, hj, map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul,
      Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun σ _ => by ring
  unfold Herm.gramDet
  rw [hmat, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose]
  have hdet : Z.det = (z.det : ℝ) := by
    have := (Int.castRingHom ℝ).map_det z
    rw [RingHom.mapMatrix_apply] at this
    exact this.symm
  rw [hdet]
  ring

/-- Gram determinants of two `ℤ`-bases of the same submodule are equal. -/
theorem gramDet_eq_of_isZBasisOf {F : Type*} [Field F] [NumberField F]
    {V : Type*} [AddCommGroup V] [Module F V] (H : Herm F V)
    {M : Submodule ℤ V} {n₁ n₂ : ℕ} {b₁ : Fin n₁ → V} {b₂ : Fin n₂ → V}
    (h₁ : IsZBasisOf M b₁) (h₂ : IsZBasisOf M b₂) :
    H.gramDet b₁ = H.gramDet b₂ := by
  let : Module ℚ V := Module.compHom V (algebraMap ℚ F)
  have hn : n₁ = n₂ := (rk_of_isZBasisOf h₁).symm.trans (rk_of_isZBasisOf h₂)
  subst hn
  have h12 : ∀ i, ∃ c : Fin n₁ → ℤ, ∑ j, c j • b₂ j = b₁ i := fun i =>
    (Submodule.mem_span_range_iff_exists_fun ℤ).mp
      (h₂.2.symm ▸ h₁.2 ▸ Submodule.subset_span ⟨i, rfl⟩)
  have h21 : ∀ i, ∃ d : Fin n₁ → ℤ, ∑ j, d j • b₁ j = b₂ i := fun i =>
    (Submodule.mem_span_range_iff_exists_fun ℤ).mp
      (h₁.2.symm ▸ h₂.2 ▸ Submodule.subset_span ⟨i, rfl⟩)
  choose c hc using h12
  choose d hd using h21
  let Z₁ : Matrix (Fin n₁) (Fin n₁) ℤ := Matrix.of c
  let Z₂ : Matrix (Fin n₁) (Fin n₁) ℤ := Matrix.of d
  have hmul : Z₂ * Z₁ = 1 := by
    ext i k
    have hsum : ∑ l, ((Z₂ * Z₁) i l - (1 : Matrix (Fin n₁) (Fin n₁) ℤ) i l) • b₂ l = 0 := by
      simp_rw [sub_smul, Finset.sum_sub_distrib]
      rw [sub_eq_zero]
      have hL : ∑ l, (Z₂ * Z₁) i l • b₂ l = b₂ i := by
        calc ∑ l, (∑ j, d i j * c j l) • b₂ l
            = ∑ l, ∑ j, (d i j * c j l) • b₂ l :=
              Finset.sum_congr rfl fun l _ => Finset.sum_smul ..
          _ = ∑ j, ∑ l, d i j • (c j l • b₂ l) := by
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun l _ => ?_
              rw [mul_smul]
          _ = ∑ j, d i j • ∑ l, c j l • b₂ l :=
              Finset.sum_congr rfl fun j _ => (Finset.smul_sum).symm
          _ = ∑ j, d i j • b₁ j := Finset.sum_congr rfl fun j _ => by rw [hc j]
          _ = b₂ i := hd i
      have hR : ∑ l, (1 : Matrix (Fin n₁) (Fin n₁) ℤ) i l • b₂ l = b₂ i := by
        rw [Finset.sum_eq_single i]
        · simp
        · intro l _ hli; simp [hli.symm]
        · intro h; exact absurd (Finset.mem_univ i) h
      rw [hL, hR]
    have h0 := Fintype.linearIndependent_iff.mp h₂.1 _ hsum k
    exact sub_eq_zero.mp h0
  have hdet_mul : Z₂.det * Z₁.det = 1 := by
    rw [← Matrix.det_mul, hmul, Matrix.det_one]
  have hzsq : (Z₁.det : ℝ) ^ 2 = 1 := by
    rcases Int.eq_one_or_neg_one_of_mul_eq_one' hdet_mul with h | h
    · rw [h.2]; norm_num
    · rw [h.2]; norm_num
  rw [gramDet_of_matrix_mul H b₁ b₂ Z₁ (fun i => (hc i).symm), hzsq, one_mul]

/-- The degree of a lattice can be computed using any `ℤ`-basis. -/
theorem deg_eq_of_isZBasisOf {F : Type*} [Field F] [NumberField F]
    {V : Type*} [AddCommGroup V] [Module F V] (H : Herm F V)
    {M : Submodule ℤ V} {n : ℕ} {b : Fin n → V} (hb : IsZBasisOf M b) :
    H.deg M = -(1 / (Module.finrank ℚ F : ℝ)) *
      (1 / 2 * Real.log |H.gramDet b| -
        (rk F M : ℝ) / 2 * Real.log |(NumberField.discr F : ℝ)|) := by
  have hex : ∃ (m : ℕ) (b' : Fin m → V), IsZBasisOf M b' := ⟨n, b, hb⟩
  unfold Herm.deg
  rw [dite_eq_left hex, gramDet_eq_of_isZBasisOf H hex.choose_spec.choose_spec hb]

/-- Summing `H.res` over places of `F'` equals `(1/[F:F'])` times the sum of `H` over places of `F`. -/
theorem sum_places_res {F' F : Type} [Field F'] [NumberField F'] [Field F] [NumberField F]
    [Algebra F' F] {V : Type*} [AddCommGroup V] [Module F V] (H : Herm F V) (x y : V) :
    ∑ σ' : F' →+* ℝ, (H.res (F' := F')).h σ' ((H.res (F' := F')).ι σ' x) ((H.res (F' := F')).ι σ' y) =
      (1 / (Module.finrank F' F : ℝ)) * ∑ σ : F →+* ℝ, H.h σ (H.ι σ x) (H.ι σ y) := by
  change ∑ σ' : F' →+* ℝ,
      (1 / (Module.finrank F' F : ℝ)) * ∑ τ : Above F' F σ', H.h τ.1 (H.ι τ.1 x) (H.ι τ.1 y) = _
  rw [← Finset.mul_sum]
  congr 1
  trans (∑ p : Σ σ' : F' →+* ℝ, Above F' F σ', H.h p.2.1 (H.ι p.2.1 x) (H.ι p.2.1 y))
  · exact (Fintype.sum_sigma (fun p : Σ σ' : F' →+* ℝ, Above F' F σ' =>
      H.h p.2.1 (H.ι p.2.1 x) (H.ι p.2.1 y))).symm
  · let e : (Σ σ' : F' →+* ℝ, Above F' F σ') ≃ (F →+* ℝ) :=
      { toFun := fun p => p.2.1
        invFun := fun σ => ⟨σ.comp (algebraMap F' F), ⟨σ, rfl⟩⟩
        left_inv := fun ⟨σ', ⟨σ, hσ⟩⟩ => by subst hσ; rfl
        right_inv := fun _ => rfl }
    exact Fintype.sum_equiv e _ _ (fun _ => rfl)

/-- Gram determinant of `H.res (F' := F')` scales by `[F : F']^(-n)`. -/
theorem gramDet_res {F' F : Type} [Field F'] [NumberField F'] [Field F] [NumberField F]
    [Algebra F' F] {V : Type*} [AddCommGroup V] [Module F V] (H : Herm F V)
    {n : ℕ} (b : Fin n → V) :
    (H.res (F' := F')).gramDet (fun i => b i) =
      (1 / (Module.finrank F' F : ℝ)) ^ n * H.gramDet b := by
  unfold Herm.gramDet
  have hmat :
      (Matrix.of fun i j : Fin n =>
          ∑ σ' : F' →+* ℝ, (H.res (F' := F')).h σ' ((H.res (F' := F')).ι σ' (b i))
            ((H.res (F' := F')).ι σ' (b j))) =
        (1 / (Module.finrank F' F : ℝ)) •
          (Matrix.of fun i j : Fin n => ∑ σ : F →+* ℝ, H.h σ (H.ι σ (b i)) (H.ι σ (b j))) := by
    ext i j
    simp only [Matrix.of_apply, Matrix.smul_apply, smul_eq_mul]
    exact sum_places_res H (b i) (b j)
  rw [hmat, Matrix.det_smul, Fintype.card_fin]

/-- For a valid Hermitian metric over a totally real field, the Gram determinant of any
`ℤ`-linearly independent family is strictly positive. -/
theorem gramDet_pos_of_valid {F : Type} [Field F] [NumberField F] [IsTotallyReal F]
    {V : Type} [AddCommGroup V] [Module F V] [FiniteDimensional F V]
    (H : Herm F V) (hH : H.Valid) {n : ℕ} (b : Fin n → V) (hb : LinearIndependent ℤ b) :
    0 < H.gramDet b := by
  have hres : (H.res (F' := ℚ)).Valid := res_valid_of_valid H hH
  obtain ⟨hsymQ, hposQ, hspanQ, hdimQ, _⟩ := hres
  let σ₀ : ℚ →+* ℝ := Rat.castHom ℝ
  have hN : (0 : ℝ) < (Module.finrank ℚ F : ℝ) := by exact_mod_cast (Module.finrank_pos (R := ℚ) (M := F))
  let bQ : Fin n → ResV ℚ F V := fun i => b i
  have hbQ : LinearIndependent ℤ bQ := hb
  have : IsScalarTower ℤ ℚ (ResV ℚ F V) := AddCommGroup.intIsScalarTower
  have hliQ : LinearIndependent ℚ bQ := (LinearIndependent.iff_fractionRing ℤ ℚ).mp hbQ
  have : FiniteDimensional ℚ (ResV ℚ F V) := by
    let : Module F (ResV ℚ F V) := inferInstanceAs (Module F V)
    have : Module.Finite F (ResV ℚ F V) := inferInstanceAs (Module.Finite F V)
    have : IsScalarTower ℚ F (ResV ℚ F V) :=
      ⟨fun a b x => by
        show (a • b) • (show V from x) = algebraMap ℚ F a • (b • (show V from x))
        rw [Algebra.smul_def, mul_smul]⟩
    exact Module.Finite.trans (R := ℚ) F (ResV ℚ F V)
  let B : Basis (Fin (Module.finrank ℚ (ResV ℚ F V))) ℚ (ResV ℚ F V) :=
    Module.finBasis ℚ (ResV ℚ F V)
  have hBli : LinearIndependent ℝ (fun k => (H.res (F' := ℚ)).ι σ₀ (B k)) := by
    apply linearIndependent_of_top_le_span_of_card_eq_finrank
    · refine le_of_eq_of_le (hspanQ σ₀).symm ?_
      refine Submodule.span_le.mpr ?_
      rintro _ ⟨x, rfl⟩
      rw [← B.sum_repr x, map_sum]
      refine Submodule.sum_mem _ fun k _ => ?_
      rw [(H.res (F' := ℚ)).ι_smul]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, rfl⟩)
    · rw [hdimQ σ₀, Fintype.card_fin]
  have hliR : LinearIndependent ℝ (fun i => (H.res (F' := ℚ)).ι σ₀ (bQ i)) := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    obtain ⟨K, hK⟩ := Submodule.exists_isCompl (Submodule.span ℚ (Set.range bQ))
    let proj : ResV ℚ F V →ₗ[ℚ] Submodule.span ℚ (Set.range bQ) :=
      Submodule.projectionOnto _ _ hK
    let f : ResV ℚ F V →ₗ[ℚ] (Fin n → ℚ) :=
      (Basis.span hliQ).equivFun.toLinearMap.comp proj
    have hfb : ∀ i j, f (bQ i) j = if i = j then 1 else 0 := by
      intro i j
      have hmem : bQ i ∈ Submodule.span ℚ (Set.range bQ) := Submodule.subset_span ⟨i, rfl⟩
      have hp : proj (bQ i) = ⟨bQ i, hmem⟩ := Submodule.projectionOnto_apply_left hK ⟨bQ i, hmem⟩
      simp only [f, LinearMap.comp_apply, hp, LinearEquiv.coe_coe, Basis.equivFun_apply]
      have hbi : (⟨bQ i, hmem⟩ : Submodule.span ℚ (Set.range bQ)) = Basis.span hliQ i := by
        ext; simp [Basis.span_apply]
      rw [hbi, Basis.repr_self, Finsupp.single_apply]
    have hsum_k : ∀ k, ∑ i, c i * (B.repr (bQ i) k : ℝ) = 0 := by
      have h0 : ∑ k, (∑ i, c i * (B.repr (bQ i) k : ℝ)) • (H.res (F' := ℚ)).ι σ₀ (B k) = 0 := by
        calc ∑ k, (∑ i, c i * (B.repr (bQ i) k : ℝ)) • (H.res (F' := ℚ)).ι σ₀ (B k)
            = ∑ k, ∑ i, (c i * (B.repr (bQ i) k : ℝ)) • (H.res (F' := ℚ)).ι σ₀ (B k) :=
              Finset.sum_congr rfl fun k _ => Finset.sum_smul ..
          _ = ∑ i, ∑ k, c i • ((B.repr (bQ i) k : ℝ) • (H.res (F' := ℚ)).ι σ₀ (B k)) := by
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => ?_
              rw [mul_smul]
          _ = ∑ i, c i • ∑ k, (B.repr (bQ i) k : ℝ) • (H.res (F' := ℚ)).ι σ₀ (B k) :=
              Finset.sum_congr rfl fun i _ => (Finset.smul_sum).symm
          _ = ∑ i, c i • (H.res (F' := ℚ)).ι σ₀ (bQ i) := by
              refine Finset.sum_congr rfl fun i _ => ?_
              congr 1
              conv_rhs => rw [← B.sum_repr (bQ i)]
              rw [map_sum]
              refine Finset.sum_congr rfl fun k _ => ?_
              rw [(H.res (F' := ℚ)).ι_smul]
              rfl
          _ = 0 := hc
      exact Fintype.linearIndependent_iff.mp hBli _ h0
    intro j
    have h1 : ∑ k, (∑ i, c i * (B.repr (bQ i) k : ℝ)) * (f (B k) j : ℝ) = 0 := by
      simp [hsum_k]
    have h2 : ∑ k, (∑ i, c i * (B.repr (bQ i) k : ℝ)) * (f (B k) j : ℝ) = c j := by
      simp_rw [Finset.sum_mul]
      rw [Finset.sum_comm]
      have hinner : ∀ i, ∑ k, c i * (B.repr (bQ i) k : ℝ) * (f (B k) j : ℝ) =
          c i * (f (bQ i) j : ℝ) := fun i => by
        simp_rw [mul_assoc]
        rw [← Finset.mul_sum]
        congr 1
        have hf_eq : f (bQ i) j = ∑ k, B.repr (bQ i) k * f (B k) j := by
          conv_lhs => rw [← B.sum_repr (bQ i)]
          rw [map_sum, Finset.sum_apply]
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [map_smul, Pi.smul_apply, smul_eq_mul]
        rw [hf_eq]
        push_cast
        rfl
      simp_rw [hinner, hfb]
      rw [Finset.sum_eq_single j]
      · simp
      · intro i _ hij; simp [hij]
      · intro hj; exact absurd (Finset.mem_univ j) hj
    linarith
  let G : Matrix (Fin n) (Fin n) ℝ :=
    Matrix.of fun i j => ∑ σ : F →+* ℝ, H.h σ (H.ι σ (b i)) (H.ι σ (b j))
  have hG_eq : ∀ i j, G i j =
      (Module.finrank ℚ F : ℝ) *
        (H.res (F' := ℚ)).h σ₀ ((H.res (F' := ℚ)).ι σ₀ (bQ i)) ((H.res (F' := ℚ)).ι σ₀ (bQ j)) := by
    intro i j
    have hs := sum_places_res (F' := ℚ) H (b i) (b j)
    rw [Finset.sum_eq_single σ₀] at hs
    · have := congrArg ((Module.finrank ℚ F : ℝ) * ·) hs
      simp only [one_div, ← mul_assoc, mul_inv_cancel₀ hN.ne', one_mul] at this
      exact this.symm
    · intro σ _ hσ; exact absurd (Subsingleton.elim σ σ₀) hσ
    · intro h; exact absurd (Finset.mem_univ σ₀) h
  have hposdef : G.PosDef := by
    rw [Matrix.posDef_iff_dotProduct_mulVec]
    refine ⟨?_, ?_⟩
    · ext i j
      simp only [Matrix.conjTranspose_apply, star_trivial, hG_eq, hsymQ]
    · intro c hc
      have hne : ∑ i, c i • (H.res (F' := ℚ)).ι σ₀ (bQ i) ≠ 0 := by
        intro h0
        exact hc (funext (Fintype.linearIndependent_iff.mp hliR c h0))
      have hval : star c ⬝ᵥ (G *ᵥ c) =
          (Module.finrank ℚ F : ℝ) *
            (H.res (F' := ℚ)).h σ₀ (∑ i, c i • (H.res (F' := ℚ)).ι σ₀ (bQ i))
              (∑ j, c j • (H.res (F' := ℚ)).ι σ₀ (bQ j)) := by
        simp only [dotProduct, Matrix.mulVec, star_trivial, map_sum, map_smul,
          LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [hG_eq i j, hsymQ σ₀ ((H.res (F' := ℚ)).ι σ₀ (bQ i))]
        ring
      rw [hval]
      exact mul_pos hN (hposQ σ₀ _ hne)
  exact hposdef.det_pos

/-! ### Monotonicity of degree on same-rank sublattices and rank-one `μmax` -/

/-- A sublattice of the same `F`-rank has degree at most that of the ambient lattice. -/
theorem deg_le_of_le_same_rk {F : Type} [Field F] [NumberField F] [IsTotallyReal F]
    {V : Type} [AddCommGroup V] [Module F V] [FiniteDimensional F V]
    (H : Herm F V) (hH : H.Valid) {S M : Submodule ℤ V}
    (hSM : S ≤ M) (hM : IsLattice F M) (hS : IsOStable F S)
    (hrk : rk F S = rk F M) : H.deg S ≤ H.deg M := by
  have hSFG : S.FG := fg_of_le_fg hSM hM.2
  obtain ⟨bS, hbS⟩ := exists_isZBasisOf_of_fg (M := resSub (F' := ℚ) (F := F) S)
    (resSub_fg (F' := ℚ) (F := F) hSFG)
  obtain ⟨bM, hbM⟩ := exists_isZBasisOf_of_fg (M := resSub (F' := ℚ) (F := F) M)
    (resSub_fg (F' := ℚ) (F := F) hM.2)
  have hn : rk ℚ (resSub (F' := ℚ) (F := F) S) = rk ℚ (resSub (F' := ℚ) (F := F) M) := by
    rw [rk_rat_eq_finrank_mul_rk S hS, rk_rat_eq_finrank_mul_rk M hM.1, hrk]
  let n := rk ℚ (resSub (F' := ℚ) (F := F) M)
  let bS' : Fin n → V := fun i => bS (finCongr hn.symm i)
  let bM' : Fin n → V := fun i => bM i
  have hbS' : IsZBasisOf S bS' := by
    refine ⟨hbS.1.comp _ (finCongr hn.symm).injective, ?_⟩
    ext x
    have hx := SetLike.ext_iff.mp hbS.2 x
    change x ∈ Submodule.span ℤ (Set.range (bS ∘ finCongr hn.symm)) ↔ x ∈ S
    rw [Set.range_comp, Equiv.range_eq_univ, Set.image_univ]
    exact hx
  have hbM' : IsZBasisOf M bM' := ⟨hbM.1, by ext x; exact SetLike.ext_iff.mp hbM.2 x⟩
  have hex : ∀ i, ∃ c : Fin n → ℤ, ∑ j, c j • bM' j = bS' i := fun i =>
    (Submodule.mem_span_range_iff_exists_fun ℤ).mp
      (hbM'.2.symm ▸ hSM (hbS'.2 ▸ Submodule.subset_span ⟨i, rfl⟩))
  choose c hc using hex
  let z : Matrix (Fin n) (Fin n) ℤ := Matrix.of c
  have hgram := gramDet_of_matrix_mul H bS' bM' z (fun i => (hc i).symm)
  have hposM : 0 < H.gramDet bM' := gramDet_pos_of_valid H hH bM' hbM'.1
  have hposS : 0 < H.gramDet bS' := gramDet_pos_of_valid H hH bS' hbS'.1
  have hz_ne : z.det ≠ 0 := by
    intro h0
    rw [h0, Int.cast_zero, zero_pow two_ne_zero, zero_mul] at hgram
    exact hposS.ne' hgram
  have hz_ge : (1 : ℝ) ≤ (z.det : ℝ) ^ 2 := by
    have h1 : (1 : ℤ) ≤ |z.det| := Int.one_le_abs hz_ne
    have h1R : (1 : ℝ) ≤ |(z.det : ℝ)| := by exact_mod_cast h1
    nlinarith [sq_abs (z.det : ℝ)]
  have hle : H.gramDet bM' ≤ H.gramDet bS' := by
    rw [hgram]
    nlinarith
  have hlog : Real.log |H.gramDet bM'| ≤ Real.log |H.gramDet bS'| := by
    rw [abs_of_pos hposM, abs_of_pos hposS]
    exact Real.log_le_log hposM hle
  rw [deg_eq_of_isZBasisOf H hbS', deg_eq_of_isZBasisOf H hbM', hrk]
  have hN : (0 : ℝ) < (Module.finrank ℚ F : ℝ) := by exact_mod_cast (Module.finrank_pos (R := ℚ) (M := F))
  have hNinv : 0 < 1 / (Module.finrank ℚ F : ℝ) := one_div_pos.mpr hN
  nlinarith

/-- For every rank-one lattice `L`, `μmax(L) = deg L`. -/
theorem rankOne_muMax_eq_deg {F : Type} [Field F] [NumberField F] [IsTotallyReal F]
    {V : Type} [AddCommGroup V] [Module F V] [FiniteDimensional F V]
    (H : Herm F V) (hH : H.Valid) {L : Submodule ℤ V}
    (hL : IsLattice F L) (hrk : rk F L = 1) :
    H.muMax L = H.deg L := by
  unfold Herm.muMax
  apply le_antisymm
  · refine csSup_le ⟨H.slope L, L, hL.1, le_rfl, by omega, rfl⟩ ?_
    rintro μ ⟨S, hS, hSL, hpos, rfl⟩
    have hrk_le : rk F S ≤ rk F L := Submodule.finrank_mono (Submodule.span_mono hSL)
    have hrkS : rk F S = 1 := by omega
    have hdeg := deg_le_of_le_same_rk H hH hSL hL hS (by omega)
    unfold Herm.slope
    rw [hrkS, Nat.cast_one, div_one]
    exact hdeg
  · have hbdd : BddAbove {μ | ∃ S : Submodule ℤ V, IsOStable F S ∧ S ≤ L ∧ 0 < rk F S ∧
        μ = H.slope S} := by
      refine ⟨H.deg L, ?_⟩
      rintro μ ⟨S, hS, hSL, hpos, rfl⟩
      have hrk_le : rk F S ≤ rk F L := Submodule.finrank_mono (Submodule.span_mono hSL)
      have hrkS : rk F S = 1 := by omega
      have hdeg := deg_le_of_le_same_rk H hH hSL hL hS (by omega)
      unfold Herm.slope
      rw [hrkS, Nat.cast_one, div_one]
      exact hdeg
    have hmem : H.deg L ∈ {μ | ∃ S : Submodule ℤ V, IsOStable F S ∧ S ≤ L ∧ 0 < rk F S ∧
        μ = H.slope S} := by
      refine ⟨L, hL.1, le_rfl, by omega, ?_⟩
      unfold Herm.slope
      rw [hrk, Nat.cast_one, div_one]
    exact le_csSup hbdd hmem

/-! ### Lemma 4(a): degree and slope shift between `Res_{F/F'}` and `Res_{F/ℚ}` -/

/-- `2 * ln c_F = (1 / N) * ln |Δ_F| - ln N`. -/
theorem two_mul_log_cF (F : Type*) [Field F] [NumberField F] :
    2 * Real.log (cF F) =
      (1 / (Module.finrank ℚ F : ℝ)) * Real.log |(NumberField.discr F : ℝ)| -
        Real.log (Module.finrank ℚ F : ℝ) := by
  have hN : (0 : ℝ) < (Module.finrank ℚ F : ℝ) := by
    exact_mod_cast (Module.finrank_pos (R := ℚ) (M := F))
  have hD : (0 : ℝ) < |(NumberField.discr F : ℝ)| := by
    exact_mod_cast abs_pos.mpr (NumberField.discr_ne_zero F)
  unfold cF
  rw [Real.log_rpow (div_pos hD (pow_pos hN _)), Real.log_div hD.ne' (pow_pos hN _).ne',
    Real.log_pow]
  field_simp

/-- Degree relation between `Res_{F/F'}` and `Res_{F/ℚ}` for an `𝓞 F'`-stable lattice `S`:
`deg_{F'}(S) = (1/N') deg_ℚ(S) + rk_{F'}(S) * ln c_{F'}`. -/
theorem deg_res_shift {F' F : Type} [Field F'] [NumberField F'] [IsTotallyReal F']
    [Field F] [NumberField F] [IsTotallyReal F] [Algebra F' F]
    {V : Type} [AddCommGroup V] [Module F V] [FiniteDimensional F V]
    (H : Herm F V) (hH : H.Valid)
    (S : Submodule ℤ (ResV F' F V)) (hS : IsLattice F' S) :
    (H.res (F' := F')).deg S =
      (1 / (Module.finrank ℚ F' : ℝ)) * (H.res (F' := ℚ)).deg (toResQ S) +
        (rk F' S : ℝ) * Real.log (cF F') := by
  have : FiniteDimensional F' F := Module.Finite.of_restrictScalars_finite ℚ F' F
  obtain ⟨b, hb⟩ := exists_isZBasisOf_of_fg (M := toResQ S) (toResQ_fg hS.2)
  let bV : Fin (rk ℚ (toResQ S)) → V := fun i => b i
  have hbF' : IsZBasisOf S (fun i => bV i) :=
    ⟨hb.1, by ext x; exact SetLike.ext_iff.mp hb.2 x⟩
  have hbQ : IsZBasisOf (toResQ S) (fun i => bV i) := hb
  rw [deg_eq_of_isZBasisOf (H.res (F' := F')) hbF',
    deg_eq_of_isZBasisOf (H.res (F' := ℚ)) hbQ]
  rw [gramDet_res (F' := F') H bV, gramDet_res (F' := ℚ) H bV]
  have hposG : 0 < H.gramDet bV := gramDet_pos_of_valid H hH bV hb.1
  have hN' : (0 : ℝ) < (Module.finrank ℚ F' : ℝ) := by
    exact_mod_cast (Module.finrank_pos (R := ℚ) (M := F'))
  have hr' : (0 : ℝ) < (Module.finrank F' F : ℝ) := by
    exact_mod_cast (Module.finrank_pos (R := F') (M := F))
  have hN : (0 : ℝ) < (Module.finrank ℚ F : ℝ) := by
    exact_mod_cast (Module.finrank_pos (R := ℚ) (M := F))
  have hN_mul : (Module.finrank ℚ F : ℝ) = (Module.finrank ℚ F' : ℝ) * (Module.finrank F' F : ℝ) := by
    exact_mod_cast (Module.finrank_mul_finrank ℚ F' F).symm
  have hrk : (rk ℚ (toResQ S) : ℝ) = (Module.finrank ℚ F' : ℝ) * (rk F' S : ℝ) := by
    exact_mod_cast rk_toResQ_eq S hS.1
  have h1 : Real.log |(1 / (Module.finrank F' F : ℝ)) ^ rk ℚ (toResQ S) * H.gramDet bV| =
      -(rk ℚ (toResQ S) : ℝ) * Real.log (Module.finrank F' F : ℝ) + Real.log (H.gramDet bV) := by
    rw [abs_of_pos (mul_pos (pow_pos (one_div_pos.mpr hr') _) hposG),
      Real.log_mul (pow_pos (one_div_pos.mpr hr') _).ne' hposG.ne',
      Real.log_pow, one_div, Real.log_inv]
    ring
  have h2 : Real.log |(1 / (Module.finrank ℚ F : ℝ)) ^ rk ℚ (toResQ S) * H.gramDet bV| =
      -(rk ℚ (toResQ S) : ℝ) * (Real.log (Module.finrank ℚ F' : ℝ) + Real.log (Module.finrank F' F : ℝ)) +
        Real.log (H.gramDet bV) := by
    rw [abs_of_pos (mul_pos (pow_pos (one_div_pos.mpr hN) _) hposG),
      Real.log_mul (pow_pos (one_div_pos.mpr hN) _).ne' hposG.ne',
      Real.log_pow, one_div, Real.log_inv, hN_mul, Real.log_mul hN'.ne' hr'.ne']
    ring
  rw [h1, h2]
  simp only [Module.finrank_self, Nat.cast_one, div_one, NumberField.discr_rat, Int.cast_one,
    abs_one, Real.log_one, mul_zero, sub_zero]
  have hc := two_mul_log_cF F'
  rw [hrk]
  have hc' : Real.log (cF F') =
      ((1 / (Module.finrank ℚ F' : ℝ)) * Real.log |(NumberField.discr F' : ℝ)| -
        Real.log (Module.finrank ℚ F' : ℝ)) / 2 := by
    linarith
  rw [hc']
  field_simp
  ring

/-- Quotient slope relation between `Res_{F/F'}` and `Res_{F/ℚ}`:
`relSlope_{F'}(S, T) = relSlope_ℚ(S, T) + ln c_{F'}`. -/
theorem relSlope_res_shift {F' F : Type} [Field F'] [NumberField F'] [IsTotallyReal F']
    [Field F] [NumberField F] [IsTotallyReal F] [Algebra F' F]
    {V : Type} [AddCommGroup V] [Module F V] [FiniteDimensional F V]
    (H : Herm F V) (hH : H.Valid)
    (S T : Submodule ℤ (ResV F' F V)) (hS : IsLattice F' S) (hT : IsLattice F' T)
    (hlt : rk F' S < rk F' T) :
    (H.res (F' := F')).relSlope S T =
      (H.res (F' := ℚ)).relSlope (toResQ S) (toResQ T) + Real.log (cF F') := by
  have hN' : (0 : ℝ) < (Module.finrank ℚ F' : ℝ) := by
    exact_mod_cast (Module.finrank_pos (R := ℚ) (M := F'))
  have hdiff : (rk F' T : ℝ) - (rk F' S : ℝ) ≠ 0 := by
    have : (rk F' S : ℝ) < (rk F' T : ℝ) := by exact_mod_cast hlt
    linarith
  have hrkS : (rk ℚ (toResQ S) : ℝ) = (Module.finrank ℚ F' : ℝ) * (rk F' S : ℝ) := by
    exact_mod_cast rk_toResQ_eq S hS.1
  have hrkT : (rk ℚ (toResQ T) : ℝ) = (Module.finrank ℚ F' : ℝ) * (rk F' T : ℝ) := by
    exact_mod_cast rk_toResQ_eq T hT.1
  unfold Herm.relSlope
  rw [deg_res_shift H hH S hS, deg_res_shift H hH T hT, hrkS, hrkT]
  field_simp
  ring

/-- Every `F'`-saturated subgroup of `resSub M` is also `ℚ`-saturated in `resSub M`. -/
theorem isSaturatedIn_toResQ {F' F : Type} [Field F'] [NumberField F'] [Field F] [NumberField F]
    [Algebra F' F] {V : Type*} [AddCommGroup V] [Module F V]
    {M S : Submodule ℤ (ResV F' F V)} (h : IsSaturatedIn F' M S) :
    IsSaturatedIn ℚ (toResQ M) (toResQ S) := by
  refine ⟨h.1, fun x hx hxspan => ?_⟩
  apply h.2 x hx
  have hsub : ∀ y : ResV ℚ F V, y ∈ Submodule.span ℚ (toResQ S : Set (ResV ℚ F V)) →
      (show ResV F' F V from y) ∈ Submodule.span F' (S : Set (ResV F' F V)) := by
    intro y hy
    induction hy using Submodule.span_induction with
    | mem z hz => exact Submodule.subset_span hz
    | zero => exact Submodule.zero_mem _
    | add z w _ _ hz hw => exact Submodule.add_mem _ hz hw
    | smul q z _ hz =>
      have hq : (show ResV F' F V from (q • z : ResV ℚ F V)) =
          (algebraMap ℚ F' q) • (show ResV F' F V from z) := by
        show (algebraMap ℚ F q) • (show V from z) =
          (algebraMap F' F (algebraMap ℚ F' q)) • (show V from z)
        have hcomp : (algebraMap F' F).comp (algebraMap ℚ F') = algebraMap ℚ F :=
          Subsingleton.elim _ _
        have hq' := RingHom.congr_fun hcomp q
        simp only [RingHom.comp_apply] at hq'
        rw [hq']
      rw [hq]
      exact Submodule.smul_mem _ (algebraMap ℚ F' q) hz
  exact hsub x hxspan

/-- The rank of the zero subgroup is `0`. -/
theorem rk_bot (F : Type*) [Field F] {V : Type*} [AddCommGroup V] [Module F V] :
    rk F (⊥ : Submodule ℤ V) = 0 := by
  unfold rk
  have h : Submodule.span F ((⊥ : Submodule ℤ V) : Set V) = ⊥ :=
    le_antisymm (Submodule.span_le.mpr fun x hx => by
      have : x = 0 := (Submodule.mem_bot ℤ).mp hx
      simp [this]) bot_le
  rw [h, finrank_bot]

/-- `μmin(Res_{F/F'} L) ≥ μmin(Res_{F/ℚ} L) + ln c_{F'}` whenever the `ℚ`-quotient slopes are
bounded below. -/
theorem muMin_res_ge {F' F : Type} [Field F'] [NumberField F'] [IsTotallyReal F']
    [Field F] [NumberField F] [IsTotallyReal F] [Algebra F' F]
    {V : Type} [AddCommGroup V] [Module F V] [FiniteDimensional F V]
    (H : Herm F V) (hH : H.Valid) {L : Submodule ℤ V} (hL : IsLattice F L) (hpos : 0 < rk F L)
    (hbdd : BddBelow {μ | ∃ S : Submodule ℤ (ResV ℚ F V),
      IsSaturatedIn ℚ (resSub (F' := ℚ) (F := F) L) S ∧ IsOStable ℚ S ∧
      rk ℚ S < rk ℚ (resSub (F' := ℚ) (F := F) L) ∧
      μ = (H.res (F' := ℚ)).relSlope S (resSub (F' := ℚ) (F := F) L)}) :
    (H.res (F' := ℚ)).muMin (resSub (F' := ℚ) (F := F) L) + Real.log (cF F') ≤
      (H.res (F' := F')).muMin (resSub (F' := F') (F := F) L) := by
  have : FiniteDimensional F' F := Module.Finite.of_restrictScalars_finite ℚ F' F
  have hLF' : IsLattice F' (resSub (F' := F') (F := F) L) := isLattice_resSub hL
  have hrkF' : 0 < rk F' (resSub (F' := F') (F := F) L) := by
    rw [rk_resSub L hL.1]
    exact Nat.mul_pos Module.finrank_pos hpos
  have hne : {μ | ∃ S : Submodule ℤ (ResV F' F V),
      IsSaturatedIn F' (resSub (F' := F') (F := F) L) S ∧ IsOStable F' S ∧
      rk F' S < rk F' (resSub (F' := F') (F := F) L) ∧
      μ = (H.res (F' := F')).relSlope S (resSub (F' := F') (F := F) L)}.Nonempty := by
    refine ⟨(H.res (F' := F')).relSlope ⊥ (resSub (F' := F') (F := F) L), ⊥,
      ⟨bot_le, fun x _ hx => by simpa using hx⟩,
      fun a x hx => by simp only [Submodule.mem_bot] at hx ⊢; rw [hx, smul_zero],
      by rw [rk_bot]; exact hrkF',
      rfl⟩
  unfold Herm.muMin
  refine le_csInf hne ?_
  rintro μ ⟨S, hsat, hSost, hlt, rfl⟩
  have hSFG : S.FG := fg_of_le_fg hsat.1 hLF'.2
  have hSlat : IsLattice F' S := ⟨hSost, hSFG⟩
  rw [relSlope_res_shift H hH S (resSub (F' := F') (F := F) L) hSlat hLF' hlt, toResQ_resSub]
  have hltQ : rk ℚ (toResQ S) < rk ℚ (resSub (F' := ℚ) (F := F) L) := by
    rw [rk_toResQ_eq S hSost, ← toResQ_resSub (F' := F') (F := F) L, rk_toResQ_eq _ hLF'.1]
    exact Nat.mul_lt_mul_of_pos_left hlt Module.finrank_pos
  have hmem : (H.res (F' := ℚ)).relSlope (toResQ S) (resSub (F' := ℚ) (F := F) L) ∈
      {μ | ∃ S : Submodule ℤ (ResV ℚ F V),
        IsSaturatedIn ℚ (resSub (F' := ℚ) (F := F) L) S ∧ IsOStable ℚ S ∧
        rk ℚ S < rk ℚ (resSub (F' := ℚ) (F := F) L) ∧
        μ = (H.res (F' := ℚ)).relSlope S (resSub (F' := ℚ) (F := F) L)} :=
    ⟨toResQ S, isSaturatedIn_toResQ hsat, isOStable_rat _, hltQ, rfl⟩
  linarith [csInf_le hbdd hmem]

end

end U12H4
