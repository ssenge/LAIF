import Mathlib
import U12XT10_Num
import U12XT10_Unif

/-!
# Theorem 10 (c): norms of the secret ideal and its windows

For a number field `K` with ring of integers `𝓞 K`: the absolute norm of a principal ideal is the product of the
absolute values of the embeddings, and it is at most `‖s‖^n` for the normalized `ℓ²` norm `‖s‖`.
-/

namespace U12XT10

open NumberField

variable {K : Type*} [Field K] [NumberField K]

/-- The norm of a principal ideal is the product of the absolute values of the embeddings. -/
theorem absNorm_span_singleton_eq_prod (x : 𝓞 K) :
    (Ideal.absNorm (Ideal.span {x}) : ℝ) = ∏ φ : K →+* ℂ, ‖φ x‖ := by
  rw [Ideal.absNorm_span_singleton]
  have h := Algebra.norm_eq_prod_embeddings ℚ ℂ (x : K)
  have h2 : ((Algebra.norm ℤ x : ℤ) : ℚ) = Algebra.norm ℚ (x : K) := (Algebra.coe_norm_int x)
  have h' : ((Algebra.norm ℚ (x : K) : ℚ) : ℂ) = ∏ σ : K →ₐ[ℚ] ℂ, σ (x : K) := by simpa using h
  have h3 : ‖((Algebra.norm ℚ (x : K) : ℚ) : ℂ)‖ = ∏ φ : K →+* ℂ, ‖φ x‖ := by
    rw [h', norm_prod]
    exact (Fintype.prod_equiv (RingHom.equivRatAlgHom K ℂ) (fun φ : K →+* ℂ => ‖φ (x : K)‖)
      (fun σ : K →ₐ[ℚ] ℂ => ‖σ (x : K)‖) (fun _ => by simp [RingHom.equivRatAlgHom_apply])).symm
  rw [← h3, ← h2]
  rw [Complex.norm_ratCast]
  push_cast
  rw [Nat.cast_natAbs]
  push_cast
  congr 1

/-- (R7): `Nm(sR) ≤ ‖s‖^n` for `‖s‖² = (1/n) ∑_σ |σ s|²`. -/
theorem absNorm_span_le (s : 𝓞 K) (nrm : ℝ) (hnrm : 0 ≤ nrm)
    (h : nrm ^ 2 = (∑ φ : K →+* ℂ, ‖φ s‖ ^ 2) / Fintype.card (K →+* ℂ)) :
    (Ideal.absNorm (Ideal.span {s}) : ℝ) ≤ nrm ^ Fintype.card (K →+* ℂ) := by
  rw [absNorm_span_singleton_eq_prod]
  have := norm_le_pow (Finset.univ : Finset (K →+* ℂ)) (fun φ => ‖φ s‖) nrm
    (by simpa using h) hnrm
  simpa using this

/-- (c)(i): for an ideal `a` containing `s`, `Nm(a) ≤ ‖s‖^n`, `s ≠ 0`. -/
theorem absNorm_le_of_mem (a : Ideal (𝓞 K)) (s : 𝓞 K) (hs : s ≠ 0) (hsa : s ∈ a) (nrm : ℝ) (hnrm : 0 ≤ nrm)
    (h : nrm ^ 2 = (∑ φ : K →+* ℂ, ‖φ s‖ ^ 2) / Fintype.card (K →+* ℂ)) :
    (Ideal.absNorm a : ℝ) ≤ nrm ^ Fintype.card (K →+* ℂ) := by
  have hle : Ideal.span {s} ≤ a := (Ideal.span_singleton_le_iff_mem a).2 hsa
  have hpos : 0 < Ideal.absNorm (Ideal.span {s}) :=
    Nat.pos_of_ne_zero (by simpa [Ideal.absNorm_eq_zero_iff] using hs)
  have := Nat.le_of_dvd hpos (Ideal.absNorm_dvd_absNorm_of_le hle)
  exact (by exact_mod_cast this : (Ideal.absNorm a : ℝ) ≤ Ideal.absNorm (Ideal.span {s})).trans
    (absNorm_span_le s nrm hnrm h)

/-- (c)(ii): the secret ideal has norm at most `q^{n/2}` and `nd ≤ ν q^{1/2}`, when the sample entry satisfies
`‖s‖ ≤ ν √q`, `ν ≤ 1`. -/
theorem thm10c_ii (a : Ideal (𝓞 K)) (s : 𝓞 K) (hs : s ≠ 0) (hsa : s ∈ a) (nrm ν q : ℝ) (hnrm : 0 ≤ nrm)
    (h : nrm ^ 2 = (∑ φ : K →+* ℂ, ‖φ s‖ ^ 2) / Fintype.card (K →+* ℂ))
    (hν : 0 ≤ ν) (hν1 : ν ≤ 1) (hq : 0 ≤ q) (hxq : nrm ≤ ν * Real.sqrt q) :
    (Ideal.absNorm a : ℝ) ≤ Real.sqrt q ^ Fintype.card (K →+* ℂ) ∧
    ν * (Ideal.absNorm a : ℝ) ^ (1 / (Fintype.card (K →+* ℂ) : ℝ)) ≤ ν * Real.sqrt q := by
  have hn : 0 < Fintype.card (K →+* ℂ) := Fintype.card_pos
  exact thm10c_norm_chain _ hn _ nrm ν q (Nat.cast_nonneg _) hnrm hν hν1 hq
    (absNorm_le_of_mem a s hs hsa nrm hnrm h) hxq

/-- (c)(iii), the window consequence: if `Nm(a) = q^{deg g} ≤ q^{n/2}` (`n` even, `q ≥ 2`), the coefficient vectors
of the lower half window `0 ≤ j < n/2` and of the upper half window `n/2 ≤ j < n` of the multiples of `g` of
degree below `n` are uniform (all values have the same number of preimages). -/
theorem thm10c_windows {F : Type*} [Field F] (f g : Polynomial F) (n q : ℕ) (hq : 2 ≤ q)
    (hn : Even n) (hf0 : f.coeff 0 ≠ 0) (hgf : g ∣ f) (hgm : g.Monic) (hdeg : g.natDegree ≤ n)
    (hNm : q ^ g.natDegree ≤ q ^ (n / 2)) :
    ∃ κ : ℕ, g.natDegree + κ = n ∧ n / 2 ≤ κ ∧ n - κ ≤ n / 2 ∧ ∃ hh : n / 2 ≤ κ,
      (∀ t t' : Fin (n / 2) → F,
        Nat.card {p : mult g κ //
          (LinearMap.funLeft F F (Fin.castLE hh) ∘ₗ
            (botWin κ).domRestrict (mult g κ)) p = t} =
        Nat.card {p : mult g κ //
          (LinearMap.funLeft F F (Fin.castLE hh) ∘ₗ
            (botWin κ).domRestrict (mult g κ)) p = t'}) := by
  obtain ⟨κ, hκ⟩ : ∃ κ, g.natDegree + κ = n := ⟨n - g.natDegree, by omega⟩
  have hdg : g.natDegree ≤ n / 2 := (Nat.pow_le_pow_iff_right hq).1 hNm
  have hκ2 : n / 2 ≤ κ := by obtain ⟨r, hr⟩ := hn; omega
  refine ⟨κ, hκ, hκ2, by omega, hκ2, ?_⟩
  intro t t'
  exact sub_window_uniform_bot f g n κ hf0 hgf hκ hgm _ (Fin.castLE_injective _) t t'

end U12XT10
