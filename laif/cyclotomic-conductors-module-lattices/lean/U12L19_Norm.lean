import Mathlib
/-!
# The norm of the Setting on a cyclotomic field

For a cyclotomic field `K` of conductor `n` let `cj` be the automorphism with `ζ ↦ ζ⁻¹`; it
corresponds to complex conjugation under every embedding of `K` into `C`. The rational Hermitian
form of the Setting is `⟨x, y⟩ = (1/N) Tr_{K/Q}(x · cj y)` with `N = [K : Q]`, so that
`⟨x, x⟩ = (1/N) ∑_τ |τ x|²` is the squared norm. We show that it is positive definite and that on a
cyclotomic subfield it agrees with the form of the subfield.
-/

open Polynomial Algebra IntermediateField

set_option linter.unusedSectionVars false

namespace U12L19

section Conj

variable (n : ℕ) [NeZero n] (K : Type*) [Field K] [CharZero K] [IsCyclotomicExtension {n} ℚ K]

/-- The automorphism of `K` sending every `n`-th root of unity to its inverse. -/
noncomputable def cj : K ≃ₐ[ℚ] K :=
  (IsCyclotomicExtension.autEquivPow K (cyclotomic.irreducible_rat (NeZero.pos n))).symm (-1)

lemma cj_root {x : K} (hx : x ^ n = 1) : cj n K x = x⁻¹ := by
  have h := IsCyclotomicExtension.autEquivPow_apply_of_pow_eq_one (K := ℚ) (L := K)
    (cyclotomic.irreducible_rat (NeZero.pos n)) ((cj n K)) hx
  unfold cj at h ⊢
  rw [MulEquiv.apply_symm_apply] at h
  rw [h]
  have hx0 : x ≠ 0 := by rintro rfl; simp [NeZero.ne n] at hx
  apply eq_inv_of_mul_eq_one_left
  rw [← pow_succ]
  have : ((-1 : (ZMod n)ˣ) : ZMod n) = -1 := by simp
  rw [this]
  have h2 : (((-1 : ZMod n).val + 1 : ℕ) : ZMod n) = 0 := by simp
  have h3 := (ZMod.natCast_eq_zero_iff _ _).1 h2
  obtain ⟨k, hk⟩ := h3
  rw [hk, pow_mul, hx, one_pow]

end Conj


section Form

variable (n : ℕ) [NeZero n] (K : Type*) [Field K] [CharZero K] [IsCyclotomicExtension {n} ℚ K]
  [NumberField K]

/-- Under every embedding `cj` is complex conjugation. -/
lemma emb_cj (τ : K →ₐ[ℚ] ℂ) (x : K) : τ (cj n K x) = (starRingEnd ℂ) (τ x) := by
  obtain ⟨ζ, hζ⟩ := IsCyclotomicExtension.exists_isPrimitiveRoot ℚ K (Set.mem_singleton n)
    (NeZero.ne n)
  have htop := IsCyclotomicExtension.adjoin_primitive_root_eq_top (A := ℚ) (B := K) hζ
  let f : K →ₐ[ℚ] ℂ := τ.comp (cj n K).toAlgHom
  let g : K →ₐ[ℚ] ℂ := ((Complex.conjAe).toAlgHom.restrictScalars ℚ).comp τ
  have hfg : f = g := by
    apply AlgHom.ext_of_adjoin_eq_top htop
    intro y hy
    rw [Set.mem_singleton_iff] at hy
    subst hy
    have h1 : f y = (τ y)⁻¹ := by
      show τ (cj n K y) = _
      rw [cj_root n K hζ.pow_eq_one, map_inv₀]
    have h2 : ‖τ y‖ = 1 := by
      apply Complex.norm_eq_one_of_pow_eq_one (n := n) _ (NeZero.ne n)
      rw [← map_pow, hζ.pow_eq_one, map_one]
    have h3 : g y = (starRingEnd ℂ) (τ y) := rfl
    rw [h1, h3, Complex.inv_def, Complex.normSq_eq_norm_sq, h2]
    simp
  exact DFunLike.congr_fun hfg x


/-- The rational Hermitian form of the Setting: `⟨x, y⟩ = (1/N) Tr_{K/Q}(x · cj y)`. -/
noncomputable def form (x y : K) : ℚ :=
  (1 / (Module.finrank ℚ K : ℚ)) * Algebra.trace ℚ K (x * cj n K y)

lemma form_cast (x y : K) :
    ((form n K x y : ℚ) : ℂ) =
      (1 / (Module.finrank ℚ K : ℂ)) * ∑ τ : K →ₐ[ℚ] ℂ, τ x * (starRingEnd ℂ) (τ y) := by
  unfold form
  push_cast
  have h := trace_eq_sum_embeddings (K := ℚ) (L := K) (E := ℂ) (x := x * cj n K y)
  have h' : ((Algebra.trace ℚ K (x * cj n K y) : ℚ) : ℂ) = ∑ τ : K →ₐ[ℚ] ℂ, τ (x * cj n K y) := h
  rw [h']
  congr 1
  refine Finset.sum_congr rfl fun τ _ => ?_
  rw [map_mul, emb_cj]

lemma form_self_cast (x : K) :
    ((form n K x x : ℚ) : ℂ) =
      (1 / (Module.finrank ℚ K : ℂ)) * ∑ τ : K →ₐ[ℚ] ℂ, ((‖τ x‖ ^ 2 : ℝ) : ℂ) := by
  rw [form_cast]
  congr 1
  refine Finset.sum_congr rfl fun τ _ => ?_
  rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]

lemma form_symm (x y : K) : form n K x y = form n K y x := by
  have e1 := form_cast n K x y
  have e2 := form_cast n K y x
  have key : (starRingEnd ℂ) ((form n K y x : ℚ) : ℂ) = ((form n K x y : ℚ) : ℂ) := by
    rw [e2, e1]
    simp only [map_mul, map_div₀, map_one, map_natCast, map_sum, Complex.conj_conj]
    congr 1
    refine Finset.sum_congr rfl fun τ _ => ?_
    ring
  rw [map_ratCast] at key
  exact_mod_cast key.symm


lemma form_self_real (x : K) :
    ((form n K x x : ℚ) : ℝ) =
      (1 / (Module.finrank ℚ K : ℝ)) * ∑ τ : K →ₐ[ℚ] ℂ, ‖τ x‖ ^ 2 := by
  apply Complex.ofReal_injective
  have := form_self_cast n K x
  rw [Complex.ofReal_ratCast, this]
  push_cast
  rfl

lemma form_self_pos {x : K} (hx : x ≠ 0) : 0 < form n K x x := by
  have hN : (0 : ℝ) < (Module.finrank ℚ K : ℝ) := by exact_mod_cast Module.finrank_pos
  obtain ⟨τ0⟩ : Nonempty (K →ₐ[ℚ] ℂ) := ⟨IsAlgClosed.lift (R := ℚ) (S := K) (M := ℂ)⟩
  have h1 : (0 : ℝ) < ∑ τ : K →ₐ[ℚ] ℂ, ‖τ x‖ ^ 2 := by
    apply Finset.sum_pos'
    · intro τ _; positivity
    · exact ⟨τ0, Finset.mem_univ _, by
        have : τ0 x ≠ 0 := by simpa using (τ0.injective.ne hx)
        positivity⟩
  have : (0 : ℝ) < ((form n K x x : ℚ) : ℝ) := by
    rw [form_self_real]; positivity
  exact_mod_cast this

end Form


section Restrict

variable {c d : ℕ} [NeZero c] [NeZero d] {L : Type*} [Field L] [CharZero L]
  [IsCyclotomicExtension {c} ℚ L] [NumberField L]
  (F : IntermediateField ℚ L) [IsCyclotomicExtension {d} ℚ F] [NumberField F]

/-- On a cyclotomic subfield the two conjugations agree. -/
lemma cj_restrict (y : F) : cj c L (y : L) = ((cj d F y : F) : L) := by
  obtain ⟨τ0⟩ : Nonempty (L →ₐ[ℚ] ℂ) := ⟨IsAlgClosed.lift (R := ℚ) (S := L) (M := ℂ)⟩
  apply τ0.injective
  have h1 := emb_cj c L τ0 (y : L)
  have h2 := emb_cj d F (τ0.comp F.val) y
  change τ0 (cj c L (y : L)) = τ0 ((cj d F y : F) : L)
  rw [h1]
  exact h2.symm

lemma trace_restrict (z : F) :
    Algebra.trace ℚ L (z : L) = (Module.finrank F L : ℚ) * Algebra.trace ℚ F z := by
  have h := Algebra.trace_trace (R := ℚ) (S := F) (T := L) (algebraMap F L z)
  rw [Algebra.trace_algebraMap] at h
  have h2 : Algebra.trace ℚ L (algebraMap F L z) = Algebra.trace ℚ L (z : L) := rfl
  rw [← h2, ← h, map_nsmul, nsmul_eq_mul]

/-- The form of the Setting of `L` restricts to the form of the Setting of a cyclotomic subfield. -/
theorem form_restrict (x y : F) : form c L (x : L) (y : L) = form d F x y := by
  unfold form
  have hy := cj_restrict (c := c) (d := d) F y
  have hm : (x : L) * cj c L (y : L) = ((x * cj d F y : F) : L) := by rw [hy]; rfl
  rw [hm, trace_restrict F]
  have hN : (Module.finrank ℚ L : ℚ) = (Module.finrank ℚ F : ℚ) * (Module.finrank F L : ℚ) := by
    exact_mod_cast (Module.finrank_mul_finrank ℚ F L).symm
  have h1 : (Module.finrank F L : ℚ) ≠ 0 := by exact_mod_cast Module.finrank_pos.ne'
  have h2 : (Module.finrank ℚ F : ℚ) ≠ 0 := by exact_mod_cast Module.finrank_pos.ne'
  rw [hN]
  field_simp

end Restrict

end U12L19
