import Row.Quot

/-!
# Degrees of `ℚ(ζ_512)` and `ℚ(ζ_512 + ζ_512⁻¹)`

For `ζ` a primitive 512-th root of unity, `F = ℚ(ζ)`, `K = ℚ(ζ + ζ⁻¹)`:
`[F : ℚ] = 256`, `[F : K] = 2`, `[K : ℚ] = 128`, and `K` is totally real.
Also, `x^256 + 1` is irreducible over `ℚ` and is the minimal polynomial of `ζ`.
-/

open NumberField Polynomial

namespace U13R3

open Weber512

set_option maxRecDepth 4000 in
/-- The cyclotomic polynomial of index 512 over `ℚ` is `x^256 + 1`. -/
theorem cyclotomic_512_rat : cyclotomic 512 ℚ = X ^ 256 + 1 := by
  rw [← map_cyclotomic 512 (Int.castRingHom ℚ), cyclotomic_512]
  simp only [g256, Polynomial.map_add, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_one]

/-- `x^256 + 1` is irreducible over `ℚ`. -/
theorem irreducible_x256_add_one : Irreducible (X ^ 256 + 1 : ℚ[X]) := by
  have h := Polynomial.cyclotomic.irreducible_rat (n := 512) (by norm_num)
  rw [← cyclotomic_512_rat]
  exact h

/-- `x^256 + 1` is the minimal polynomial of `ζ_512` over `ℚ`. -/
theorem minpoly_zeta : minpoly ℚ zetaRoot = X ^ 256 + 1 := by
  rw [← cyclotomic_512_rat]
  exact (Polynomial.cyclotomic_eq_minpoly_rat zetaRoot_prim (by norm_num)).symm

/-- `ℚ(ζ_512)` is not totally real (it has no real place). -/
theorem not_totallyReal_cyc : ¬ IsTotallyReal CycField := by
  intro hC
  have h0 := IsCyclotomicExtension.Rat.nrRealPlaces_eq_zero (n := 512) CycField (by norm_num)
  have h2 := IsTotallyReal.finrank (K := CycField)
  rw [Weber512.finrank_cyc] at h2
  simp only [h0] at h2
  omega

/-- Main statement: (a) `[F:ℚ]=256`, (b) `[F:K]=2` and `K` totally real (every embedding of `K` into
`ℂ` has real image), (c) `[K:ℚ]=128`, (d) the minimal polynomial of `ζ` over `ℚ` is `x^256+1`. -/
theorem degrees_512 :
    Module.finrank ℚ CycField = 256 ∧
    Module.finrank realSubfield CycField = 2 ∧
    Module.finrank ℚ realSubfield = 128 ∧
    IsTotallyReal realSubfield ∧
    (∀ φ : realSubfield →+* ℂ, ∀ x, (φ x).im = 0) ∧
    minpoly ℚ zetaRoot = X ^ 256 + 1 := by
  refine ⟨finrank_cyc, finrank_over_real, finrank_realSubfield, inferInstance, ?_, minpoly_zeta⟩
  intro φ x
  have hw : (NumberField.InfinitePlace.mk φ).IsReal := IsTotallyReal.isReal _
  have h1 := NumberField.InfinitePlace.isReal_iff.mp hw
  have hr : ComplexEmbedding.IsReal φ := by
    rcases NumberField.InfinitePlace.embedding_mk_eq φ with h | h
    · rwa [h] at h1
    · rw [h] at h1
      exact ComplexEmbedding.isReal_conjugate_iff.mp h1
  have := ComplexEmbedding.IsReal.coe_embedding_apply hr x
  have h2 : (φ x).im = 0 := by
    rw [← this]
    exact Complex.ofReal_im _
  exact h2

/-- Non-vacuity: the totally real conclusion fails for `F` itself, and `[F:ℚ] ≠ 128`. -/
theorem nonvacuity : ¬ IsTotallyReal CycField ∧ Module.finrank ℚ CycField ≠ 128 :=
  ⟨not_totallyReal_cyc, by rw [Weber512.finrank_cyc]; norm_num⟩

end U13R3
