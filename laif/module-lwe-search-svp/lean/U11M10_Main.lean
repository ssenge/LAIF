import Mathlib
import U11V2_Main
import U11M10_Slots
import U11M10_Decomp

/-!
# Slot structure of an orthogonal map annihilated by a cyclotomic polynomial

For a conductor `c ≥ 3`, an orthogonal map `R` with `Φ_c(R) = 0` splits the space into the pairwise
orthogonal slot components `ker (R² - 2 cos θ_a R + 1)`, `a ∈ S`. A symmetric map commuting with `R`
preserves each slot and commutes with its complex structure; on a slot of real dimension two it
compresses to a scalar.
-/

open scoped InnerProductSpace
open Polynomial

namespace U11M10

open U11V2

section Main

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- Slot decomposition for a cyclotomic orthogonal map. -/
theorem cyclotomic_slot_decomposition {c : ℕ} (hc : 3 ≤ c) {R Γ : E →ₗ[ℝ] E}
    (hR : ∀ a b, ⟪R a, R b⟫_ℝ = ⟪a, b⟫_ℝ) (hΦ : aeval R (Polynomial.cyclotomic c ℝ) = 0)
    (hΓ : Γ.IsSymmetric) (hcomm : Commute Γ R) :
    DirectSum.IsInternal (fun a : S c => slotSpace R (Real.cos (theta c a))) ∧
    OrthogonalFamily ℝ (fun a : S c => slotSpace R (Real.cos (theta c a)))
      (fun a => (slotSpace R (Real.cos (theta c a))).subtypeₗᵢ) ∧
    ∀ a ∈ S c,
      (∀ x ∈ slotSpace R (Real.cos (theta c a)), Γ x ∈ slotSpace R (Real.cos (theta c a))) ∧
      (∀ x, Γ (cplx R (Real.cos (theta c a)) (Real.sin (theta c a)) x) =
        cplx R (Real.cos (theta c a)) (Real.sin (theta c a)) (Γ x)) ∧
      (Module.finrank ℝ (slotSpace R (Real.cos (theta c a))) = 2 →
        ∀ Q : E →ₗ[ℝ] E, IsOrthProj Q (slotSpace R (Real.cos (theta c a))) →
          Q * Γ * Q = ((1 : ℝ) / 2 * LinearMap.trace ℝ E (Q * Γ)) • Q) := by
  refine ⟨slot_isInternal hc hR hΦ, slot_orthogonalFamily hc hR, fun a ha => ?_⟩
  have hs : Real.sin (theta c a) ≠ 0 := sin_theta_ne_zero hc (mem_S.1 ha).2
  have hcs : Real.cos (theta c a) * Real.cos (theta c a) +
      Real.sin (theta c a) * Real.sin (theta c a) = 1 := by
    have := Real.cos_sq_add_sin_sq (theta c a)
    nlinarith [this]
  exact ⟨fun x hx => Gam_mem hcomm hx, fun x => cplx_comm hcomm x,
    fun hd Q hQ => dim_two_scalar hs hcs hR hΓ hcomm hd hQ⟩

end Main

/-! ### Non-vacuity: `c = 5`, `E = ℂ` -/

/-- Multiplication by `exp (2 π i a / c)` on `ℂ` viewed as a real plane. -/
noncomputable def rotC (c a : ℕ) : ℂ →ₗ[ℝ] ℂ :=
  LinearMap.mulLeft ℝ ((Complex.exp (2 * Real.pi * Complex.I / c)) ^ a)

lemma rotC_apply (c a : ℕ) (z : ℂ) : rotC c a z = (Complex.exp (2 * Real.pi * Complex.I / c)) ^ a * z :=
  rfl

lemma rotC_orth (c a : ℕ) (z w : ℂ) : ⟪rotC c a z, rotC c a w⟫_ℝ = ⟪z, w⟫_ℝ := by
  have hn : ‖(Complex.exp (2 * Real.pi * Complex.I / c)) ^ a‖ = 1 := by
    rw [norm_pow]
    have : Complex.exp (2 * Real.pi * Complex.I / c) = Complex.exp (((2 * Real.pi / c : ℝ) : ℂ) * Complex.I) := by
      congr 1; push_cast; ring
    rw [this, Complex.norm_exp_ofReal_mul_I, one_pow]
  rw [rotC_apply, rotC_apply]
  simp only [Complex.inner, map_mul]
  have h1 : (starRingEnd ℂ) ((Complex.exp (2 * Real.pi * Complex.I / c)) ^ a) *
      ((Complex.exp (2 * Real.pi * Complex.I / c)) ^ a) = 1 := by
    rw [Complex.conj_mul', hn]; simp
  have : (((Complex.exp (2 * Real.pi * Complex.I / c)) ^ a) * w) *
      ((starRingEnd ℂ) ((Complex.exp (2 * Real.pi * Complex.I / c)) ^ a) * (starRingEnd ℂ) z) =
      w * (starRingEnd ℂ) z := by
    calc _ = ((starRingEnd ℂ) ((Complex.exp (2 * Real.pi * Complex.I / c)) ^ a) *
          ((Complex.exp (2 * Real.pi * Complex.I / c)) ^ a)) * (w * (starRingEnd ℂ) z) := by ring
      _ = _ := by rw [h1, one_mul]
  rw [this]

lemma rotC_cyclo {c a : ℕ} (hc : 3 ≤ c) (ha : Nat.Coprime a c) :
    aeval (rotC c a) (Polynomial.cyclotomic c ℝ) = 0 := by
  have : NeZero c := ⟨by omega⟩
  have hprim : IsPrimitiveRoot (Complex.exp (2 * Real.pi * Complex.I / c)) c :=
    Complex.isPrimitiveRoot_exp c (by omega)
  have hp := hprim.pow_of_coprime a ha
  have h0 : aeval ((Complex.exp (2 * Real.pi * Complex.I / c)) ^ a) (Polynomial.cyclotomic c ℝ) = 0 := by
    rw [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map, Polynomial.map_cyclotomic]
    exact hp.isRoot_cyclotomic (by omega)
  have : rotC c a = Algebra.lmul ℝ ℂ ((Complex.exp (2 * Real.pi * Complex.I / c)) ^ a) := rfl
  rw [this, Polynomial.aeval_algHom_apply, h0, map_zero]

/-- The conductor `5` instance: `R` is multiplication by a primitive fifth root of unity on `ℂ`, and
`Γ = 1` is symmetric and commutes with `R`. -/
theorem nonvac_c5 :
    (∀ a b : ℂ, ⟪rotC 5 1 a, rotC 5 1 b⟫_ℝ = ⟪a, b⟫_ℝ) ∧
    aeval (rotC 5 1) (Polynomial.cyclotomic 5 ℝ) = 0 ∧
    (1 : ℂ →ₗ[ℝ] ℂ).IsSymmetric ∧ Commute (1 : ℂ →ₗ[ℝ] ℂ) (rotC 5 1) ∧
    S 5 = {1, 2} :=
  ⟨rotC_orth 5 1, rotC_cyclo (by norm_num) (by norm_num), fun _ _ => rfl, Commute.one_left _, by decide⟩

/-- The decomposition theorem applied to the conductor `5` instance. -/
theorem nonvac_decomposition :
    DirectSum.IsInternal (fun a : S 5 => slotSpace (rotC 5 1) (Real.cos (theta 5 a))) ∧
    OrthogonalFamily ℝ (fun a : S 5 => slotSpace (rotC 5 1) (Real.cos (theta 5 a)))
      (fun a => (slotSpace (rotC 5 1) (Real.cos (theta 5 a))).subtypeₗᵢ) := by
  obtain ⟨h1, h2, h3, h4, _⟩ := nonvac_c5
  have := cyclotomic_slot_decomposition (by norm_num : 3 ≤ 5) h1 h2 h3 h4
  exact ⟨this.1, this.2.1⟩

/-! ### Failing cases -/

/-- For conductor `2` the sine of the slot angle vanishes, so `c ≥ 3` is needed. -/
theorem sin_fails_c2 : Real.sin (theta 2 1) = 0 := by
  have : theta 2 1 = Real.pi := by unfold theta; push_cast; ring
  rw [this, Real.sin_pi]

/-- For conductor `4` there is one slot: `S 4 = {1}` and `φ(4) / 2 = 1`. -/
theorem S_four : S 4 = {1} := by decide

/-- Without the hypothesis `Φ_c(R) = 0` the decomposition fails: for `c = 3`, `E = ℝ`, `R = 1` the
map `R` is orthogonal but the slot component is trivial. -/
theorem decomposition_fails_without_cyclotomic :
    ¬ DirectSum.IsInternal (fun a : S 3 => slotSpace (1 : ℝ →ₗ[ℝ] ℝ) (Real.cos (theta 3 a))) := by
  intro h
  have htop := h.submodule_iSup_eq_top
  have hS : S 3 = {1} := by decide
  have hcos : ∀ a : S 3, Real.cos (theta 3 a) = -1 / 2 := by
    intro a
    have ha : (a : ℕ) = 1 := by
      have h2 : (a : ℕ) ∈ ({1} : Finset ℕ) := hS ▸ a.2
      simpa using h2
    rw [ha]
    have : theta 3 1 = Real.pi - Real.pi / 3 := by unfold theta; push_cast; ring
    rw [this, Real.cos_pi_sub, Real.cos_pi_div_three]
    norm_num
  have hbot : ∀ a : S 3, slotSpace (1 : ℝ →ₗ[ℝ] ℝ) (Real.cos (theta 3 a)) = ⊥ := by
    intro a
    rw [Submodule.eq_bot_iff]
    intro x hx
    have := mem_slot.1 hx
    rw [hcos a] at this
    simp at this
    linarith
  simp only [hbot, iSup_bot] at htop
  have : (1 : ℝ) ∈ (⊥ : Submodule ℝ ℝ) := by rw [htop]; trivial
  simp at this

end U11M10
