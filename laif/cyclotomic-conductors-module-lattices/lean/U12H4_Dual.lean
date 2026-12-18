import Mathlib
import Targets.LatDefs
import U12H4_Basis
import U12H4_RankOne

set_option linter.unusedSectionVars false
set_option linter.overlappingInstances false

/-!
# Trace dual of a rank-one lattice in `F ⊗ ℝ` and Euclidean duality

Main contents:
* `euclidDualSub` and `IsEuclidDual`: the concrete Euclidean `ℤ`-dual inside the real completion
  `H.P (Rat.castHom ℝ)`;
* `DualityZ`: cited named hypothesis [1, Lemma 10.5 (Duality)] over Euclidean lattices;
* `Lemma4cConcrete`: named hypothesis for Lemma 4(c) on `Targets.Herm`;
* `dualIdeal` and `dualWeights`: the fractional ideal `(a * D_F)⁻¹` and weights `N_F² / w`;
* `isEuclidDual_rankOne`: the `ℤ`-dual of `Res_{F/ℚ}(a, w)` inside `F ⊗ ℝ` is isometric to
  `Res_{F/ℚ}((a * D_F)⁻¹, N_F² / w)`;
* `deg_dual_rankOne` and `deg_dual_rankOne_cF`: the degree of the dual rank-one lattice is
  `-deg L + ln rd_F - ln N_F = -deg L + 2 ln c_F`.
-/

open scoped BigOperators Matrix nonZeroDivisors
open Targets NumberField Module

namespace U12H4

noncomputable section
open Classical

/-! ### Concrete Euclidean dual and cited hypotheses -/

/-- The `ℤ`-dual of a Euclidean lattice `(H, M)` inside the real completion `H.P (Rat.castHom ℝ)`:
all vectors whose inner product with every element of `H.ι (Rat.castHom ℝ) '' M` is an integer. -/
def euclidDualSub {V : Type*} [AddCommGroup V] [Module ℚ V]
    (H : Herm ℚ V) (M : Submodule ℤ V) : Submodule ℤ (H.P (Rat.castHom ℝ)) where
  carrier := {p | ∀ x ∈ M, ∃ z : ℤ, H.h (Rat.castHom ℝ) p (H.ι (Rat.castHom ℝ) x) = (z : ℝ)}
  add_mem' := by
    rintro p q hp hq x hx
    obtain ⟨a, ha⟩ := hp x hx
    obtain ⟨b, hb⟩ := hq x hx
    exact ⟨a + b, by simp [map_add, ha, hb]⟩
  zero_mem' := fun x _ => ⟨0, by simp⟩
  smul_mem' := by
    rintro c p hp x hx
    obtain ⟨a, ha⟩ := hp x hx
    refine ⟨c * a, ?_⟩
    rw [← Int.cast_smul_eq_zsmul ℝ c p, map_smul, LinearMap.smul_apply, smul_eq_mul, ha]
    push_cast
    rfl

/-- `(H', M')` is isometric to the Euclidean `ℤ`-dual of `(H, M)` via an `ℝ`-linear isometry
`φ : H'.P σ₀ ≃ₗ[ℝ] H.P σ₀` mapping the embedded lattice `M'` onto `euclidDualSub H M`. -/
def IsEuclidDual {V V' : Type*} [AddCommGroup V] [Module ℚ V] [AddCommGroup V'] [Module ℚ V']
    (H : Herm ℚ V) (M : Submodule ℤ V) (H' : Herm ℚ V') (M' : Submodule ℤ V') : Prop :=
  ∃ φ : H'.P (Rat.castHom ℝ) ≃ₗ[ℝ] H.P (Rat.castHom ℝ),
    (∀ u v, H.h (Rat.castHom ℝ) (φ u) (φ v) = H'.h (Rat.castHom ℝ) u v) ∧
    (∀ p : H.P (Rat.castHom ℝ),
      p ∈ euclidDualSub H M ↔ ∃ y ∈ M', φ (H'.ι (Rat.castHom ℝ) y) = p)

/-- **Cited ([1, Lemma 10.5 (Duality)]).**
Verbatim statement from [1, Lemma 10.5]:
"(Duality) μ(M^∨) = -μ(M). The map W ↦ W^⊥ = (M/W)^∨ is a bijection from the saturated
submodules of M to those of M^∨, and M^∨/W^⊥ = W^∨. In particular, μmax(M^∨) = -μmin(M)."
Formulated here for full-rank Euclidean lattices (`Targets.Herm ℚ`): if `(H', M')` is isometric
to the Euclidean `ℤ`-dual of `(H, M)`, then `μ(M') = -μ(M)`, `μmax(M') = -μmin(M)`, and the set
of quotient slopes of `M` is bounded below. -/
def DualityZ : Prop :=
  ∀ (V V' : Type) [AddCommGroup V] [Module ℚ V] [FiniteDimensional ℚ V]
    [AddCommGroup V'] [Module ℚ V'] [FiniteDimensional ℚ V']
    (H : Herm ℚ V) (H' : Herm ℚ V'), H.Valid → H'.Valid →
    ∀ (M : Submodule ℤ V) (M' : Submodule ℤ V'),
      IsLattice ℚ M → IsLattice ℚ M' →
      0 < rk ℚ M → rk ℚ M = Module.finrank ℚ V →
      IsEuclidDual H M H' M' →
      H'.slope M' = -H.slope M ∧
      H'.muMax M' = -H.muMin M ∧
      BddBelow {μ | ∃ S : Submodule ℤ V, IsSaturatedIn ℚ M S ∧ IsOStable ℚ S ∧
        rk ℚ S < rk ℚ M ∧ μ = H.relSlope S M}

/-- Lemma 4(c) on concrete Hermitian lattices (`Targets.Herm`): for totally real number fields
`F' ⊆ F` with `r' = [F : F']`, every valid metric `H` on a finite-dimensional `F`-vector space
`V`, and every nonzero `𝓞 F`-lattice `M`, `μmax(Res_{F/F'} M) ≤ μmax(M) + (1/2) ln r'`. -/
def Lemma4cConcrete : Prop :=
  ∀ (F' F : Type) [Field F'] [NumberField F'] [IsTotallyReal F']
    [Field F] [NumberField F] [IsTotallyReal F] [Algebra F' F]
    (V : Type) [AddCommGroup V] [Module F V] [FiniteDimensional F V]
    (H : Herm F V), H.Valid →
    ∀ (M : Submodule ℤ V), IsLattice F M → 0 < rk F M →
      (H.res (F' := F')).muMax (resSub (F' := F') (F := F) M) ≤
        H.muMax M + Real.log (Module.finrank F' F : ℝ) / 2

/-! ### Dual ideal `(a * D_F)⁻¹` and dual weights `N_F² / w` -/

/-- The dual fractional ideal `(a * D_F)⁻¹`, where `D_F = differentIdeal ℤ (𝓞 F)`. -/
def dualIdeal {F : Type*} [Field F] [NumberField F]
    (a : FractionalIdeal (𝓞 F)⁰ F) : FractionalIdeal (𝓞 F)⁰ F :=
  (a * (differentIdeal ℤ (𝓞 F) : FractionalIdeal (𝓞 F)⁰ F))⁻¹

/-- The dual weights `w^∨(σ) = N_F² / w(σ)`. -/
def dualWeights (F : Type*) [Field F] [NumberField F] (w : (F →+* ℝ) → ℝ) : (F →+* ℝ) → ℝ :=
  fun σ => (Module.finrank ℚ F : ℝ) ^ 2 / w σ

/-- The dual weights are strictly positive when `w` is strictly positive. -/
theorem dualWeights_pos (F : Type*) [Field F] [NumberField F]
    {w : (F →+* ℝ) → ℝ} (hw : ∀ σ, 0 < w σ) (σ : F →+* ℝ) :
    0 < dualWeights F w σ := by
  have hN : (0 : ℝ) < (Module.finrank ℚ F : ℝ) := by
    exact_mod_cast (Module.finrank_pos (R := ℚ) (M := F))
  exact div_pos (pow_pos hN 2) (hw σ)

/-- The different ideal of `F` is nonzero as a fractional ideal. -/
theorem coe_differentIdeal_ne_zero (F : Type*) [Field F] [NumberField F] :
    (differentIdeal ℤ (𝓞 F) : FractionalIdeal (𝓞 F)⁰ F) ≠ 0 := by
  rw [coeIdeal_differentIdeal (A := ℤ) (K := ℚ) (L := F) (B := 𝓞 F)]
  exact inv_ne_zero (FractionalIdeal.dual_ne_zero ℤ ℚ one_ne_zero)

/-- If `a ≠ 0`, then `dualIdeal a ≠ 0`. -/
theorem dualIdeal_ne_zero {F : Type*} [Field F] [NumberField F]
    {a : FractionalIdeal (𝓞 F)⁰ F} (ha : a ≠ 0) :
    dualIdeal a ≠ 0 := by
  unfold dualIdeal
  exact inv_ne_zero (mul_ne_zero ha (coe_differentIdeal_ne_zero F))

/-- Identification of `(a * D_F)⁻¹` with the trace dual `FractionalIdeal.dual ℤ ℚ a`. -/
theorem dualIdeal_eq_traceDual {F : Type*} [Field F] [NumberField F]
    (a : FractionalIdeal (𝓞 F)⁰ F) :
    dualIdeal a = FractionalIdeal.dual ℤ ℚ a := by
  unfold dualIdeal
  have hdiff : (differentIdeal ℤ (𝓞 F) : FractionalIdeal (𝓞 F)⁰ F) =
      (FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 F)⁰ F))⁻¹ :=
    coeIdeal_differentIdeal (A := ℤ) (K := ℚ) (L := F) (B := 𝓞 F)
  rw [hdiff, mul_inv_rev, inv_inv]
  exact (FractionalIdeal.dual_eq_mul_inv ℤ ℚ a).symm

/-- For a totally real number field `F`, the trace of `x : F` over `ℚ` equals the sum of its
real embeddings. -/
theorem trace_eq_sum_real_embeddings {F : Type} [Field F] [NumberField F] [IsTotallyReal F]
    (x : F) :
    ∑ σ : F →+* ℝ, σ x = (Algebra.trace ℚ F x : ℝ) := by
  apply Complex.ofReal_injective
  rw [Complex.ofReal_sum]
  have h1 : ∑ σ : F →+* ℝ, ((σ x : ℝ) : ℂ) = ∑ φ : F →+* ℂ, φ x :=
    Fintype.sum_equiv (Targets.realEquivComplex F) _ _
      (fun _ => by simp only [Targets.realEquivComplex, Equiv.coe_ofBijective, RingHom.comp_apply]; rfl)
  have h2 : ∑ φ : F →+* ℂ, φ x = ∑ φ : F →ₐ[ℚ] ℂ, φ x :=
    Fintype.sum_equiv (RingHom.equivRatAlgHom F ℂ) _ _ (fun _ => rfl)
  have h3 := trace_eq_sum_embeddings (K := ℚ) (L := F) ℂ (x := x)
  rw [h1, h2, ← h3]
  simp

/-! ### Identification of the Euclidean `ℤ`-dual of `Res_{F/ℚ}(a, w)` inside `F ⊗ ℝ` -/

/-- For a totally real field `F`, a nonzero fractional ideal `a`, and positive weights `w`,
the Euclidean `ℤ`-dual of `Res_{F/ℚ}(a, w)` for the trace form `(1/N_F) Tr(w x x')` is
isometric (inside `F ⊗ ℝ`) to `Res_{F/ℚ}((a * D_F)⁻¹, N_F² / w)`. -/
theorem isEuclidDual_rankOne {F : Type} [Field F] [NumberField F] [IsTotallyReal F]
    {a : FractionalIdeal (𝓞 F)⁰ F} (ha : a ≠ 0)
    (w : (F →+* ℝ) → ℝ) (hw : ∀ σ, 0 < w σ) :
    IsEuclidDual
      ((weightHerm F w).res (F' := ℚ)) (resSub (F' := ℚ) (F := F) (fracIdealSub a))
      ((weightHerm F (dualWeights F w)).res (F' := ℚ))
        (resSub (F' := ℚ) (F := F) (fracIdealSub (dualIdeal a))) := by
  set σ₀ : ℚ →+* ℝ := Rat.castHom ℝ
  set N : ℝ := (Module.finrank ℚ F : ℝ)
  have hN : 0 < N := Nat.cast_pos.mpr (Module.finrank_pos (R := ℚ) (M := F))
  let H := (weightHerm F w).res (F' := ℚ)
  let H' := (weightHerm F (dualWeights F w)).res (F' := ℚ)
  -- The coordinatewise scaling isometry `u(τ) ↦ (N / w(τ)) u(τ)` on `F ⊗ ℝ`.
  let φR : (Above ℚ F σ₀ → ℝ) ≃ₗ[ℝ] (Above ℚ F σ₀ → ℝ) :=
    { toFun := fun u τ => (N / w τ.1) * u τ
      invFun := fun p τ => (w τ.1 / N) * p τ
      left_inv := fun u => by
        funext τ
        have hwτ : w τ.1 ≠ 0 := (hw τ.1).ne'
        dsimp only
        rw [← mul_assoc, div_mul_div_comm, mul_comm (w τ.1) N,
          div_self (mul_ne_zero hN.ne' hwτ), one_mul]
      right_inv := fun p => by
        funext τ
        have hwτ : w τ.1 ≠ 0 := (hw τ.1).ne'
        dsimp only
        rw [← mul_assoc, div_mul_div_comm, mul_comm N (w τ.1),
          div_self (mul_ne_zero hwτ hN.ne'), one_mul]
      map_add' := fun u v => by funext τ; dsimp only [Pi.add_apply]; ring
      map_smul' := fun c u => by funext τ; dsimp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring }
  let φ : H'.P σ₀ ≃ₗ[ℝ] H.P σ₀ := φR
  -- Bijection between `Above ℚ F σ₀` and `F →+* ℝ`.
  let eAbove : Above ℚ F σ₀ ≃ (F →+* ℝ) :=
    { toFun := fun τ => τ.1
      invFun := fun σ => ⟨σ, Subsingleton.elim _ _⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  -- Helper: `H.h σ₀ (φ u) (H.ι σ₀ x) = ∑ σ, u (eAbove.symm σ) * σ x`.
  have hpair : ∀ (u : Above ℚ F σ₀ → ℝ) (x : F),
      H.h σ₀ (φ u) (H.ι σ₀ (show ResV ℚ F F from x)) =
        ∑ σ : F →+* ℝ, u (eAbove.symm σ) * σ x := by
    intro u x
    change (1 / N) * ∑ τ : Above ℚ F σ₀, w τ.1 * (((N / w τ.1) * u τ) * τ.1 x) = _
    rw [Finset.mul_sum]
    refine Fintype.sum_equiv eAbove _ _ fun τ => ?_
    have hwτ : w τ.1 ≠ 0 := (hw τ.1).ne'
    have hcancel : (1 / N) * (w τ.1 * (N / w τ.1)) = 1 := by
      rw [mul_div_cancel₀ _ hwτ, one_div, inv_mul_cancel₀ hN.ne']
    change (1 / N) * (w τ.1 * (((N / w τ.1) * u τ) * τ.1 x)) = u τ * τ.1 x
    calc (1 / N) * (w τ.1 * (((N / w τ.1) * u τ) * τ.1 x))
        = ((1 / N) * (w τ.1 * (N / w τ.1))) * (u τ * τ.1 x) := by ring
      _ = u τ * τ.1 x := by rw [hcancel, one_mul]
  refine ⟨φ, ?_, ?_⟩
  · -- `φ` preserves the inner product.
    intro (u : Above ℚ F σ₀ → ℝ) (v : Above ℚ F σ₀ → ℝ)
    change (1 / N) * ∑ τ : Above ℚ F σ₀, w τ.1 * (((N / w τ.1) * u τ) * ((N / w τ.1) * v τ)) =
      (1 / N) * ∑ τ : Above ℚ F σ₀, (N ^ 2 / w τ.1) * (u τ * v τ)
    congr 1
    refine Finset.sum_congr rfl fun τ _ => ?_
    have hwτ : w τ.1 ≠ 0 := (hw τ.1).ne'
    have hsq : w τ.1 * (N / w τ.1) * (N / w τ.1) = N ^ 2 / w τ.1 := by
      rw [mul_div_cancel₀ _ hwτ, mul_div_assoc', sq]
    calc w τ.1 * (((N / w τ.1) * u τ) * ((N / w τ.1) * v τ))
        = (w τ.1 * (N / w τ.1) * (N / w τ.1)) * (u τ * v τ) := by ring
      _ = (N ^ 2 / w τ.1) * (u τ * v τ) := by rw [hsq]
  · -- `φ` maps the embedded lattice `dualIdeal a` onto `euclidDualSub H (resSub (fracIdealSub a))`.
    intro (p : Above ℚ F σ₀ → ℝ)
    constructor
    · -- Direction `→`: every vector in `euclidDualSub` comes from an element of `dualIdeal a`.
      intro hp
      let u : Above ℚ F σ₀ → ℝ := φR.symm p
      have hφu : φ u = p := φR.apply_symm_apply p
      have hu_int : ∀ x ∈ a, ∃ z : ℤ, ∑ σ : F →+* ℝ, u (eAbove.symm σ) * σ x = (z : ℝ) := by
        intro x hx
        obtain ⟨z, hz⟩ := hp (show ResV ℚ F F from x) hx
        refine ⟨z, ?_⟩
        rw [← hpair u x, hφu, hz]
      obtain ⟨b, hb, _⟩ := discr_fracIdealBasis ha
      have hb_mem : ∀ i : Fin (Module.finrank ℚ F), b i ∈ a := fun i => by
        have : b i ∈ fracIdealSub a := hb.2 ▸ Submodule.subset_span ⟨i, rfl⟩
        exact this
      choose z hz using fun i => hu_int (b i) (hb_mem i)
      have : Nonempty (Fin (Module.finrank ℚ F)) :=
        Fin.pos_iff_nonempty.mp (Module.finrank_pos (R := ℚ) (M := F))
      have hliQ : LinearIndependent ℚ b := (LinearIndependent.iff_fractionRing ℤ ℚ).mp hb.1
      let B : Basis (Fin (Module.finrank ℚ F)) ℚ F :=
        basisOfLinearIndependentOfCardEqFinrank hliQ (Fintype.card_fin _)
      have hBi : ∀ i, B i = b i := fun i =>
        congrFun (coe_basisOfLinearIndependentOfCardEqFinrank hliQ (Fintype.card_fin _)) i
      let f : Module.Dual ℚ F := B.constr ℚ (fun i => (z i : ℚ))
      let y : F := ((Algebra.traceForm ℚ F).toDual (traceForm_nondegenerate ℚ F)).symm f
      have hy_trace : ∀ i, Algebra.trace ℚ F (y * b i) = (z i : ℚ) := fun i => by
        have h1 := LinearMap.BilinForm.apply_toDual_symm_apply
          (B := Algebra.traceForm ℚ F) (hB := traceForm_nondegenerate ℚ F) f (b i)
        rw [Algebra.traceForm_apply] at h1
        rw [h1, ← hBi i]
        simp only [f, Basis.constr_basis]
      -- Show `u (eAbove.symm σ) = σ y` for all `σ : F →+* ℝ` via invertibility of the embedding matrix.
      let e : Fin (Module.finrank ℚ F) ≃ (F →+* ℝ) :=
        Fintype.equivOfCardEq (by rw [Fintype.card_fin, Targets.card_places_real])
      let E : Matrix (Fin (Module.finrank ℚ F)) (Fin (Module.finrank ℚ F)) ℝ :=
        Matrix.of fun i k => e k (b i)
      let d : Fin (Module.finrank ℚ F) → ℝ := fun k => u (eAbove.symm (e k)) - e k y
      have hEd : E *ᵥ d = 0 := by
        ext i
        simp only [Matrix.mulVec, dotProduct, E, Matrix.of_apply, d, Pi.zero_apply]
        have hsum : ∑ k : Fin (Module.finrank ℚ F), e k (b i) * (u (eAbove.symm (e k)) - e k y) =
            ∑ σ : F →+* ℝ, u (eAbove.symm σ) * σ (b i) - ∑ σ : F →+* ℝ, σ (y * b i) := by
          rw [← Fintype.sum_equiv e (fun k => u (eAbove.symm (e k)) * e k (b i))
            (fun σ => u (eAbove.symm σ) * σ (b i)) (fun _ => rfl)]
          rw [← Fintype.sum_equiv e (fun k => e k (y * b i)) (fun σ => σ (y * b i)) (fun _ => rfl)]
          rw [← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [map_mul]
          ring
        rw [hsum, hz i, trace_eq_sum_real_embeddings (y * b i), hy_trace i]
        push_cast
        ring
      have hEdet : E.det ≠ 0 := by
        have hsq : E.det ^ 2 = (Algebra.discr ℚ b : ℝ) := det_realEmbeddingsMatrix_sq e b
        have hdiscr_ne : Algebra.discr ℚ b ≠ 0 := by
          have hb_eq : b = (B : Fin (Module.finrank ℚ F) → F) := funext fun i => (hBi i).symm
          rw [hb_eq]
          exact Algebra.discr_not_zero_of_basis ℚ B
        intro h0
        rw [h0, zero_pow two_ne_zero] at hsq
        exact hdiscr_ne (by exact_mod_cast hsq.symm)
      have hd0 : d = 0 := Matrix.eq_zero_of_mulVec_eq_zero hEdet hEd
      have hu_eq : ∀ σ : F →+* ℝ, u (eAbove.symm σ) = σ y := fun σ => by
        have h := congrFun hd0 (e.symm σ)
        simp only [d, Pi.zero_apply, Equiv.apply_symm_apply] at h
        linarith
      have hy_dual : y ∈ dualIdeal a := by
        rw [dualIdeal_eq_traceDual, FractionalIdeal.mem_dual ha]
        intro x hx
        obtain ⟨k, hk⟩ := hu_int x hx
        refine ⟨k, ?_⟩
        apply Rat.cast_injective (α := ℝ)
        rw [Algebra.traceForm_apply, ← trace_eq_sum_real_embeddings (y * x)]
        have hsum : ∑ σ : F →+* ℝ, σ (y * x) = ∑ σ : F →+* ℝ, u (eAbove.symm σ) * σ x := by
          refine Finset.sum_congr rfl fun σ _ => ?_
          rw [map_mul, hu_eq σ]
        rw [hsum, hk]
        simp
      refine ⟨show ResV ℚ F F from y, hy_dual, ?_⟩
      have hιy : H'.ι σ₀ (show ResV ℚ F F from y) = u := by
        funext τ
        have h := hu_eq τ.1
        exact h.symm
      rw [hιy, hφu]
    · -- Direction `←`: every element of `dualIdeal a` maps into `euclidDualSub`.
      rintro ⟨y, hy, rfl⟩
      intro x hx
      let yF : F := y
      let xF : F := x
      have hy' : yF ∈ FractionalIdeal.dual ℤ ℚ a := by
        rw [← dualIdeal_eq_traceDual]
        exact hy
      have hz_mem : Algebra.traceForm ℚ F yF xF ∈ (algebraMap ℤ ℚ).range :=
        (FractionalIdeal.mem_dual ha).mp hy' xF hx
      obtain ⟨z, hz⟩ := RingHom.mem_range.mp hz_mem
      refine ⟨z, ?_⟩
      let u : Above ℚ F σ₀ → ℝ := H'.ι σ₀ y
      change H.h σ₀ (φ u) (H.ι σ₀ (show ResV ℚ F F from xF)) = (z : ℝ)
      rw [hpair u xF]
      have hsum : ∑ σ : F →+* ℝ, u (eAbove.symm σ) * σ xF =
          ∑ σ : F →+* ℝ, σ (yF * xF) := by
        refine Finset.sum_congr rfl fun σ _ => ?_
        change σ yF * σ xF = _
        rw [map_mul]
      rw [hsum, trace_eq_sum_real_embeddings]
      have hz' : Algebra.trace ℚ F (yF * xF) = (z : ℚ) :=
        (Algebra.traceForm_apply (R := ℚ) yF xF).symm.trans
          (hz.symm.trans (eq_intCast (algebraMap ℤ ℚ) z))
      rw [hz']
      exact Rat.cast_intCast z

/-! ### Degree of the dual rank-one lattice -/

/-- Norm of the dual ideal: `Nm((a * D_F)⁻¹) = (Nm(a) * |Δ_F|)⁻¹`. -/
theorem absNorm_dualIdeal {F : Type*} [Field F] [NumberField F]
    {a : FractionalIdeal (𝓞 F)⁰ F} (ha : a ≠ 0) :
    (FractionalIdeal.absNorm (dualIdeal a) : ℝ) =
      ((FractionalIdeal.absNorm a : ℝ) * |(NumberField.discr F : ℝ)|)⁻¹ := by
  have hd_ne : (differentIdeal ℤ (𝓞 F) : FractionalIdeal (𝓞 F)⁰ F) ≠ 0 :=
    coe_differentIdeal_ne_zero F
  have hmul_ne : a * (differentIdeal ℤ (𝓞 F) : FractionalIdeal (𝓞 F)⁰ F) ≠ 0 :=
    mul_ne_zero ha hd_ne
  have hinv : FractionalIdeal.absNorm (dualIdeal a) *
      FractionalIdeal.absNorm (a * (differentIdeal ℤ (𝓞 F) : FractionalIdeal (𝓞 F)⁰ F)) = 1 := by
    rw [← map_mul, dualIdeal, inv_mul_cancel₀ hmul_ne, FractionalIdeal.absNorm_one]
  have hprod : FractionalIdeal.absNorm (a * (differentIdeal ℤ (𝓞 F) : FractionalIdeal (𝓞 F)⁰ F)) =
      FractionalIdeal.absNorm a * ((NumberField.discr F).natAbs : ℚ) := by
    rw [map_mul, FractionalIdeal.coeIdeal_absNorm, NumberField.absNorm_differentIdeal F (𝓞 F)]
  rw [hprod] at hinv
  have hinvR : (FractionalIdeal.absNorm (dualIdeal a) : ℝ) *
      ((FractionalIdeal.absNorm a : ℝ) * |(NumberField.discr F : ℝ)|) = 1 := by
    have := congrArg (Rat.cast : ℚ → ℝ) hinv
    push_cast at this
    rw [Nat.cast_natAbs, Int.cast_abs] at this
    exact this
  exact (mul_eq_one_iff_eq_inv₀ (right_ne_zero_of_mul_eq_one hinvR)).mp hinvR

/-- Degree of the dual rank-one lattice `((a * D_F)⁻¹, N_F² / w)`:
`deg((a * D_F)⁻¹, N_F² / w) = -deg(a, w) + ln rd_F - ln N_F`. -/
theorem deg_dual_rankOne {F : Type} [Field F] [NumberField F] [IsTotallyReal F]
    {a : FractionalIdeal (𝓞 F)⁰ F} (ha : a ≠ 0)
    (w : (F →+* ℝ) → ℝ) (hw : ∀ σ, 0 < w σ) :
    (weightHerm F (dualWeights F w)).deg (fracIdealSub (dualIdeal a)) =
      -(weightHerm F w).deg (fracIdealSub a) + Real.log (rdF F) -
        Real.log (Module.finrank ℚ F : ℝ) := by
  rw [deg_weightHerm_fracIdeal (dualIdeal_ne_zero ha) (dualWeights F w) (dualWeights_pos F hw),
    deg_weightHerm_fracIdeal ha w hw, absNorm_dualIdeal ha]
  have hN : (0 : ℝ) < (Module.finrank ℚ F : ℝ) := by
    exact_mod_cast (Module.finrank_pos (R := ℚ) (M := F))
  have hpos_a : (0 : ℝ) < (FractionalIdeal.absNorm a : ℝ) := by
    have hne : FractionalIdeal.absNorm a ≠ 0 :=
      (FractionalIdeal.absNorm_eq_zero_iff).not.mpr ha
    exact_mod_cast lt_of_le_of_ne (FractionalIdeal.absNorm_nonneg a) hne.symm
  have hpos_d : (0 : ℝ) < |(NumberField.discr F : ℝ)| := by
    exact_mod_cast abs_pos.mpr (NumberField.discr_ne_zero F)
  have hlog_inv : Real.log (((FractionalIdeal.absNorm a : ℝ) * |(NumberField.discr F : ℝ)|)⁻¹) =
      -(Real.log (FractionalIdeal.absNorm a : ℝ) + Real.log |(NumberField.discr F : ℝ)|) := by
    rw [Real.log_inv, Real.log_mul hpos_a.ne' hpos_d.ne']
  have hlog_w : ∑ σ : F →+* ℝ, Real.log (dualWeights F w σ) =
      2 * (Module.finrank ℚ F : ℝ) * Real.log (Module.finrank ℚ F : ℝ) -
        ∑ σ : F →+* ℝ, Real.log (w σ) := by
    have hterm : ∀ σ : F →+* ℝ, Real.log (dualWeights F w σ) =
        2 * Real.log (Module.finrank ℚ F : ℝ) - Real.log (w σ) := fun σ => by
      unfold dualWeights
      rw [Real.log_div (pow_pos hN 2).ne' (hw σ).ne', Real.log_pow]
      push_cast
      ring
    simp_rw [hterm]
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Targets.card_places_real,
      nsmul_eq_mul]
    ring
  have hlog_rd : Real.log (rdF F) =
      (1 / (Module.finrank ℚ F : ℝ)) * Real.log |(NumberField.discr F : ℝ)| := by
    unfold rdF
    rw [Real.log_rpow hpos_d]
  rw [hlog_inv, hlog_w, hlog_rd]
  have hcancel : (1 / (2 * (Module.finrank ℚ F : ℝ))) *
      (2 * (Module.finrank ℚ F : ℝ) * Real.log (Module.finrank ℚ F : ℝ)) =
      Real.log (Module.finrank ℚ F : ℝ) := by
    rw [← mul_assoc, one_div, inv_mul_cancel₀ (mul_ne_zero two_ne_zero hN.ne'), one_mul]
  linear_combination -hcancel

/-- Degree of the dual rank-one lattice in terms of `c_F`:
`deg((a * D_F)⁻¹, N_F² / w) = -deg(a, w) + 2 ln c_F`. -/
theorem deg_dual_rankOne_cF {F : Type} [Field F] [NumberField F] [IsTotallyReal F]
    {a : FractionalIdeal (𝓞 F)⁰ F} (ha : a ≠ 0)
    (w : (F →+* ℝ) → ℝ) (hw : ∀ σ, 0 < w σ) :
    (weightHerm F (dualWeights F w)).deg (fracIdealSub (dualIdeal a)) =
      -(weightHerm F w).deg (fracIdealSub a) + 2 * Real.log (cF F) := by
  rw [deg_dual_rankOne ha w hw, two_mul_log_cF F]
  have hpos_d : (0 : ℝ) < |(NumberField.discr F : ℝ)| := by
    exact_mod_cast abs_pos.mpr (NumberField.discr_ne_zero F)
  have hlog_rd : Real.log (rdF F) =
      (1 / (Module.finrank ℚ F : ℝ)) * Real.log |(NumberField.discr F : ℝ)| := by
    unfold rdF
    rw [Real.log_rpow hpos_d]
  rw [hlog_rd]
  ring

end

end U12H4
