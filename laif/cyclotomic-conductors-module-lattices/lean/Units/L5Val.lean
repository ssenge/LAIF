import Mathlib
import Targets.LatDefs

/-!
# Validity of the restricted and base-changed metrics

Facts on the real places of a totally real number field and on the metrics `Herm.res`, `Herm.base`.
-/

open Targets NumberField

namespace Targets

/-- For a totally real field, real and complex embeddings correspond. -/
noncomputable def realEquivComplex (F : Type) [Field F] [NumberField F] [IsTotallyReal F] :
    (F →+* ℝ) ≃ (F →+* ℂ) :=
  Equiv.ofBijective (fun τ => Complex.ofRealHom.comp τ)
    ⟨fun τ₁ τ₂ h => RingHom.ext fun x => Complex.ofReal_injective (RingHom.congr_fun h x),
     fun φ => ⟨(IsTotallyReal.complexEmbedding_isReal φ).embedding, RingHom.ext fun x =>
       ComplexEmbedding.IsReal.coe_embedding_apply (IsTotallyReal.complexEmbedding_isReal φ) x⟩⟩

theorem card_places_real (F : Type) [Field F] [NumberField F] [IsTotallyReal F] :
    Fintype.card (F →+* ℝ) = Module.finrank ℚ F := by
  rw [Fintype.card_congr (realEquivComplex F)]
  exact NumberField.Embeddings.card F ℂ

theorem card_above {F' F : Type} [Field F'] [NumberField F'] [IsTotallyReal F'] [Field F] [NumberField F]
    [IsTotallyReal F] [Algebra F' F] [IsGalois F' F] (σ' : F' →+* ℝ) :
    Fintype.card (Above F' F σ') = Module.finrank F' F := by
  letI : Algebra F' ℂ := (Complex.ofRealHom.comp σ').toAlgebra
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
          have := φ.commutes a
          simp only [RingHom.comp_apply]
          rw [ComplexEmbedding.IsReal.coe_embedding_apply]
          simpa [RingHom.algebraMap_toAlgebra] using this
        · exact ComplexEmbedding.IsReal.coe_embedding_apply hr x⟩
  rw [Fintype.card_congr e]
  exact AlgHom.card F' F ℂ

/-- If the images of `ι σ` span `P σ` over `ℝ`, then `P σ` is finite-dimensional. -/
theorem finite_P {F : Type*} [Field F] {V : Type*} [AddCommGroup V] [Module F V] [FiniteDimensional F V]
    (H : Herm F V) (σ : F →+* ℝ) (hspan : Submodule.span ℝ (Set.range (H.ι σ)) = ⊤) :
    Module.Finite ℝ (H.P σ) := by
  classical
  obtain ⟨s, hs⟩ := Module.finite_def.mp (inferInstance : Module.Finite F V)
  refine Module.finite_def.mpr ⟨s.image (H.ι σ), ?_⟩
  refine eq_top_iff.mpr (le_of_eq_of_le hspan.symm (Submodule.span_le.mpr ?_))
  rintro _ ⟨x, rfl⟩
  have hx : x ∈ Submodule.span F (s : Set V) := hs ▸ Submodule.mem_top
  induction hx using Submodule.span_induction with
  | mem x hx => exact Submodule.subset_span (by simpa using ⟨x, hx, rfl⟩)
  | zero => simp
  | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
  | smul a x _ hx => rw [H.ι_smul]; exact Submodule.smul_mem _ _ hx

theorem res_valid {F' F : Type} [Field F'] [NumberField F'] [IsTotallyReal F'] [Field F] [NumberField F]
    [IsTotallyReal F] [Algebra F' F] [IsGalois F' F] {V : Type} [AddCommGroup V] [Module F V]
    [FiniteDimensional F V] (H : Herm F V) (hH : H.Valid) : (H.res (F' := F')).Valid := by
  classical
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
    set S := Submodule.span ℝ (Set.range fun x : V => fun τ : Above F' F σ' => H.ι τ.1 x) with hS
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
    have : ∀ τ : Above F' F σ', Module.Finite ℝ (H.P τ.1) := fun τ => finite_P H _ (hspan _)
    change Module.finrank ℝ (∀ τ : Above F' F σ', H.P τ.1) = Module.finrank F' (ResV F' F V)
    rw [Module.finrank_pi_fintype]
    simp only [hdim, Finset.sum_const, Finset.card_univ, card_above, smul_eq_mul]
    letI : Module F (ResV F' F V) := inferInstanceAs (Module F V)
    haveI : IsScalarTower F' F (ResV F' F V) :=
      ⟨fun a b x => by
        show (a • b) • (show V from x) = algebraMap F' F a • (b • (show V from x))
        rw [Algebra.smul_def, mul_smul]⟩
    exact Module.finrank_mul_finrank F' F (ResV F' F V)
  · intro x hx
    refine hsep x fun τ => ?_
    exact congrFun (hx (τ.comp (algebraMap F' F))) ⟨τ, rfl⟩

theorem base_valid {F' F : Type} [Field F'] [NumberField F'] [IsTotallyReal F'] [Field F] [NumberField F]
    [IsTotallyReal F] [Algebra F' F] {V' : Type} [AddCommGroup V'] [Module F' V'] [FiniteDimensional F' V']
    (H' : Herm F' V') (hH' : H'.Valid) : (H'.base (F := F)).Valid := by
  obtain ⟨hsym, hpos, hspan, hdim, hsep⟩ := hH'
  refine ⟨fun σ x y => hsym _ x y, fun σ x hx => hpos _ x hx, ?_, ?_, ?_⟩
  · intro σ
    refine eq_top_iff.mpr (le_of_eq_of_le (hspan (σ.comp (algebraMap F' F))).symm ?_)
    apply Submodule.span_mono
    rintro _ ⟨y, rfl⟩
    exact ⟨1 ⊗ₜ y, by show baseIota H' σ (1 ⊗ₜ y) = _; rw [baseIota_tmul]; simp⟩
  · intro σ
    show Module.finrank ℝ (H'.P (σ.comp (algebraMap F' F))) =
      Module.finrank F (TensorProduct F' F V')
    rw [hdim, Module.finrank_baseChange]
  · intro x hx
    have hne : Nonempty (F →+* ℝ) := by
      rw [← Fintype.card_pos_iff, card_places_real]
      exact Module.finrank_pos
    obtain ⟨σ0⟩ := hne
    set σ' := σ0.comp (algebraMap F' F) with hσ'
    let b := Module.finBasis F' V'
    have hli : LinearIndependent ℝ (fun i => H'.ι σ' (b i)) := by
      apply linearIndependent_of_top_le_span_of_card_eq_finrank
      · refine le_of_eq_of_le (hspan σ').symm ?_
        refine Submodule.span_le.mpr ?_
        rintro _ ⟨y, rfl⟩
        rw [← b.sum_repr y, map_sum]
        refine Submodule.sum_mem _ fun i _ => ?_
        rw [H'.ι_smul]
        exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
      · rw [hdim σ']; simp
    let B := Algebra.TensorProduct.basis F b
    have h1 : baseIota H' σ0 x = ∑ i, σ0 (B.repr x i) • H'.ι σ' (b i) := by
      conv_lhs => rw [← B.sum_repr x]
      simp [map_sum, baseIota_smul, B, Algebra.TensorProduct.basis_apply, baseIota_tmul]
      rfl
    have h0 : baseIota H' σ0 x = 0 := hx σ0
    have h2 := Fintype.linearIndependent_iff.mp hli (fun i => σ0 (B.repr x i)) (h1 ▸ h0)
    have h3 : B.repr x = 0 :=
      Finsupp.ext fun i => (map_eq_zero σ0).mp (h2 i)
    exact B.repr.map_eq_zero_iff.mp h3

end Targets
