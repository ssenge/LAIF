import U12L17_Descent
import U12L17_Instance

/-!
# Lemma 17 (descent of forms with a Z-basis): main statement

For number fields `F' ⊂ F`, a `ℤ`-basis `b_j` of `O_F`, its trace-dual basis `b*_j`, an integer `d` with
`d b*_j ∈ O_F` and a symmetric `O_{F'}`-bilinear form `T'` on an `O_F`-module `M` with values in
`O_{F'}`, the form `T(x, y) = d² Σ_{j,l} T'(b_j x, b_l y) b*_j b*_l` is symmetric and `O_F`-bilinear
with values in `O_F`, and the bases are dual at all places: `Σ_j σ_v(b*_j) σ_w(b_j) = δ_{vw}`, which gives
`σ_v T(x, y) = d² T'_{v'}(x_v, y_v)` and the sandwich bounds at each place.
-/

open NumberField

namespace U12L17

open Classical in
/-- **Lemma 17.** Algebraic part and duality at all places. -/
theorem lemma17 {F' F : Type*} [Field F'] [Field F] [NumberField F'] [NumberField F] [Algebra F' F]
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M : Type*} [AddCommGroup M] [Module (𝓞 F) M] [Module (𝓞 F') M]
    [IsScalarTower (𝓞 F') (𝓞 F) M]
    (B : ZBasis F ι) (T' : M →ₗ[𝓞 F'] M →ₗ[𝓞 F'] 𝓞 F') (hsym : ∀ x y, T' x y = T' y x) (d : ℤ)
    (hd : ∀ j, ∃ o : 𝓞 F, (o : F) = (d : F) * B.dual j) :
    ((∀ x y, descT B T' d x y = descT B T' d y x) ∧
    (∀ x x' y, descT B T' d (x + x') y = descT B T' d x y + descT B T' d x' y) ∧
    (∀ x y y', descT B T' d x (y + y') = descT B T' d x y + descT B T' d x y') ∧
    (∀ (a : 𝓞 F) x y, descT B T' d (a • x) y = (a : F) * descT B T' d x y) ∧
    (∀ (a : 𝓞 F) x y, descT B T' d x (a • y) = (a : F) * descT B T' d x y) ∧
    (∀ x y, ∃ o : 𝓞 F, (o : F) = descT B T' d x y)) ∧
    (∀ v w : F →ₐ[ℚ] ℂ, ∑ j, v (B.dual j) * w (B.b j) = if v = w then 1 else 0) :=
  ⟨lemma17_algebraic B T' hsym d hd, dual_at_embeddings B⟩

/-- The choice `d = p` is allowed whenever `p b*_j ∈ O`, in particular when `p D_F^{-1} ⊆ O`. -/
theorem lemma17_d_eq_p (p : ℕ) {F : Type*} [Field F] [NumberField F] {ι : Type*} [Fintype ι] [DecidableEq ι]
    (B : ZBasis F ι) (h : ∀ j, ∃ o : 𝓞 F, (o : F) = (p : F) * B.dual j) :
    ∀ j, ∃ o : 𝓞 F, (o : F) = (((p : ℤ) : ℤ) : F) * B.dual j := by
  simpa using h

/-- Non-vacuity: the hypotheses hold in the instance `F' = F = ℚ`, `d = 1`, and the conclusion
(integrality) fails for `d = 1/2`, which violates `d b*_j ∈ O`. -/
theorem lemma17_nonvacuous :
    ((∀ x y : 𝓞 ℚ, mulForm x y = mulForm y x) ∧
    (∀ j : Unit, ∃ o : 𝓞 ℚ, (o : ℚ) = ((1 : ℤ) : ℚ) * qBasis.dual j) ∧
    (∀ x y : 𝓞 ℚ, ∃ o : 𝓞 ℚ, (o : ℚ) = descT qBasis mulForm ((1 : ℤ) : ℚ) x y)) ∧
    ¬ ∃ o : 𝓞 ℚ, (o : ℚ) = descT qBasis mulForm (1 / 2 : ℚ) 1 1 :=
  ⟨lemma17_instance, lemma17_needs_integral_d⟩

end U12L17
