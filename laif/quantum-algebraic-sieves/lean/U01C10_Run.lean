import Mathlib
import U01C10_Tools

/-!
The run statement for a polynomial that is a sum of pairwise distinct monomials with coefficient one
over `GF(2)`: the value at a point vanishes identically when the index set is empty, and for a field
with at least twice the degree many elements it is nonzero at at least half of the points
otherwise.
-/

open Finset MvPolynomial

namespace U01C10

variable {α σ : Type*} [DecidableEq σ] [Fintype σ]

/-- The polynomial given by the sum of the monomials `μ a`, `a ∈ M`, each with coefficient one. -/
noncomputable def monoSum (R : Type*) [CommRing R] (M : Finset α) (μ : α → σ →₀ ℕ) :
    MvPolynomial σ R :=
  ∑ a ∈ M, monomial (μ a) 1

/-- The value at a point `p` of a field `F` of characteristic two of the monomial sum. -/
def monoVal {F : Type*} [CommRing F] (M : Finset α) (μ : α → σ →₀ ℕ) (p : σ → F) : F :=
  ∑ a ∈ M, ∏ i, p i ^ (μ a i)

theorem monoSum_coeff {R : Type*} [CommRing R] (M : Finset α) (μ : α → σ →₀ ℕ) (hinj : Set.InjOn μ M) {a : α} (ha : a ∈ M) :
    (monoSum R M μ).coeff (μ a) = 1 := by
  classical
  unfold monoSum
  rw [coeff_sum]
  rw [Finset.sum_eq_single a]
  · simp
  · intro b hb hba
    rw [coeff_monomial, if_neg]
    intro h
    exact hba (hinj hb ha h)
  · intro h; exact absurd ha h

theorem monoSum_eq_zero_iff {R : Type*} [CommRing R] [Nontrivial R] (M : Finset α) (μ : α → σ →₀ ℕ) (hinj : Set.InjOn μ M) :
    monoSum R M μ = 0 ↔ M = ∅ := by
  constructor
  · intro h
    by_contra hne
    obtain ⟨a, ha⟩ := Finset.nonempty_iff_ne_empty.mpr hne
    have := monoSum_coeff (R := R) M μ hinj ha
    rw [h] at this
    simp at this
  · rintro rfl; simp [monoSum]

theorem monoSum_totalDegree_le {R : Type*} [CommRing R] (M : Finset α) (μ : α → σ →₀ ℕ) (D : ℕ)
    (hD : ∀ a ∈ M, (μ a).sum (fun _ e => e) ≤ D) : (monoSum R M μ).totalDegree ≤ D := by
  unfold monoSum
  refine totalDegree_finsetSum_le fun a ha => ?_
  refine (totalDegree_monomial_le _ _).trans ?_
  exact hD a ha

theorem eval_monoSum {F : Type*} [Field F] (M : Finset α)
    (μ : α → σ →₀ ℕ) (p : σ → F) :
    eval p (monoSum F M μ) = monoVal M μ p := by
  unfold monoSum monoVal
  simp [eval_monomial, Finsupp.prod_fintype]

/-- Without any monomial, the value is zero at every point. -/
theorem run_zero {F : Type*} [CommRing F] (μ : α → σ →₀ ℕ) (p : σ → F) :
    monoVal (∅ : Finset α) μ p = 0 := by simp [monoVal]

/-- Run statement, probability part: if the index set is nonempty, the monomials are distinct and of
degree at most `D`, and `2 D ≤ |F|`, then the value is nonzero at at least half of the points. -/
theorem run_half {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (M : Finset α) (μ : α → σ →₀ ℕ) (hinj : Set.InjOn μ M) (hM : M.Nonempty) (D : ℕ)
    (hD : ∀ a ∈ M, (μ a).sum (fun _ e => e) ≤ D) (hF : 2 * D ≤ Fintype.card F) :
    Fintype.card F ^ Fintype.card σ ≤
      2 * (Finset.univ.filter (fun p : σ → F => monoVal M μ p ≠ 0)).card := by
  classical
  have hmap : monoSum F M μ ≠ 0 := by
    rw [Ne, monoSum_eq_zero_iff M μ hinj]; exact hM.ne_empty
  have hz := zero_test _ hmap
  have hdeg : (monoSum F M μ).totalDegree ≤ D := monoSum_totalDegree_le M μ D hD
  have hFpos : (0 : ℚ≥0) < Fintype.card F := by exact_mod_cast Fintype.card_pos
  have hpow : (0 : ℚ≥0) < (Fintype.card F : ℚ≥0) ^ Fintype.card σ := pow_pos hFpos _
  simp_rw [eval_monoSum] at hz
  have hz2 : ((Finset.univ.filter (fun p : σ → F => monoVal M μ p = 0)).card : ℚ≥0)
      ≤ (D : ℚ≥0) / Fintype.card F * (Fintype.card F : ℚ≥0) ^ Fintype.card σ := by
    rw [div_le_iff₀ hpow] at hz
    refine hz.trans ?_
    gcongr
  have hz3 : ((Finset.univ.filter (fun p : σ → F => monoVal M μ p = 0)).card : ℚ≥0) * 2
      ≤ (Fintype.card F : ℚ≥0) ^ Fintype.card σ := by
    have : (D : ℚ≥0) / Fintype.card F * 2 ≤ 1 := by
      rw [div_mul_eq_mul_div, div_le_one hFpos]
      have : (D : ℚ≥0) * 2 ≤ Fintype.card F := by exact_mod_cast (by omega : D * 2 ≤ _)
      exact this
    calc _ ≤ (D : ℚ≥0) / Fintype.card F * (Fintype.card F : ℚ≥0) ^ Fintype.card σ * 2 := by gcongr
      _ = ((D : ℚ≥0) / Fintype.card F * 2) * (Fintype.card F : ℚ≥0) ^ Fintype.card σ := by ring
      _ ≤ 1 * _ := by gcongr
      _ = _ := one_mul _
  have htot : (Finset.univ.filter (fun p : σ → F => monoVal M μ p = 0)).card
      + (Finset.univ.filter (fun p : σ → F => monoVal M μ p ≠ 0)).card
      = Fintype.card F ^ Fintype.card σ := by
    rw [Finset.card_filter_add_card_filter_not (s := Finset.univ) (p := fun p : σ → F => monoVal M μ p = 0)]
    simp
  have hz4 : (Finset.univ.filter (fun p : σ → F => monoVal M μ p = 0)).card * 2
      ≤ Fintype.card F ^ Fintype.card σ := by exact_mod_cast hz3
  omega

end U01C10
