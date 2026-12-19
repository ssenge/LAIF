import Mathlib
import U12A4_Row

/-!
# Expected Gaussian mass of the fibre of a uniform matrix

The expectation over a uniform matrix `A` over `R / qR` of the Gaussian mass of the pairs
`(x, y)` with `A x ≡ y` modulo `q` is at most the sum, over the ideals `a ∣ qR`, of
`(Nm(a) / q^n)^m` times the `d`-th power of the mass of `a` at width `lam / ω` and the `m`-th
power of the mass of `a` at width `lam`.
-/

open Ideal NumberField RingOfIntegers MeasureTheory U12L13 U12L19

set_option linter.unusedSectionVars false

namespace U12A4

/-- A product weight over a power of a countable set sums to the power of the sum. -/
lemma tsum_pi_prod {R : Type*} (g : R → ENNReal) (n : ℕ) :
    ∑' v : Fin n → R, ∏ i, g (v i) = (∑' x, g x) ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [← Equiv.tsum_eq (Fin.consEquiv fun _ => R)]
    simp only [Fin.consEquiv_apply, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ]
    rw [ENNReal.tsum_prod (f := fun (a : R) (b : Fin n → R) => g a * ∏ x, g (b x))]
    simp_rw [ENNReal.tsum_mul_left, ih, pow_succ', ENNReal.tsum_mul_right]

section Expect
variable (c : ℕ) [NeZero c] (K : Type) [Field K] [NumberField K]
  [IsCyclotomicExtension {c} ℚ K] (q : ℕ) [NeZero q] (d m : ℕ)

/-- Gaussian weight of a pair, as a product over coordinates. -/
lemma weight_split (ω2 lam : ℝ) (hω : 0 < ω2) (x : Fin d → 𝓞 K) (y : Fin m → 𝓞 K) :
    ENNReal.ofReal (Real.exp (-Real.pi * (ω2 * ∑ i, (form c K (x i) (x i) : ℝ)
      + ∑ j, (form c K (y j) (y j) : ℝ)) / lam ^ 2)) =
    (∏ i, ENNReal.ofReal (Real.exp (-Real.pi * (form c K (x i : 𝓞 K) (x i : 𝓞 K) : ℝ)
        / (lam / Real.sqrt ω2) ^ 2))) *
      ∏ j, ENNReal.ofReal (Real.exp (-Real.pi * (form c K (y j : 𝓞 K) (y j : 𝓞 K) : ℝ)
        / lam ^ 2)) := by
  have hs : (lam / Real.sqrt ω2) ^ 2 = lam ^ 2 / ω2 := by
    rw [div_pow, Real.sq_sqrt hω.le]
  rw [← ENNReal.ofReal_prod_of_nonneg (fun _ _ => (Real.exp_pos _).le),
    ← ENNReal.ofReal_prod_of_nonneg (fun _ _ => (Real.exp_pos _).le),
    ← ENNReal.ofReal_mul (Finset.prod_nonneg (fun _ _ => (Real.exp_pos _).le)),
    ← Real.exp_sum, ← Real.exp_sum, ← Real.exp_add, hs]
  congr 2
  rw [mul_add, add_div]
  congr 1
  · rw [Finset.mul_sum, Finset.mul_sum, Finset.sum_div]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [div_div_eq_mul_div]; ring
  · rw [Finset.mul_sum, Finset.sum_div]

/-- The Gaussian weight of a single element at width `lam`, restricted to the ideal `a`. -/
noncomputable def gx (a : Ideal (𝓞 K)) (lam : ℝ) : 𝓞 K → ENNReal :=
  (a : Set (𝓞 K)).indicator
    (fun x => ENNReal.ofReal (Real.exp (-Real.pi * (form c K (x : 𝓞 K) (x : 𝓞 K) : ℝ) / lam ^ 2)))

lemma tsum_gx (a : Ideal (𝓞 K)) (lam : ℝ) : ∑' x, gx c K a lam x = massIdeal c K a lam :=
  (tsum_subtype (a : Set (𝓞 K))
    (fun x => ENNReal.ofReal (Real.exp (-Real.pi * (form c K (x : 𝓞 K) (x : 𝓞 K) : ℝ) / lam ^ 2)))).symm

open Classical in
/-- The expected Gaussian mass of the fibre `{(x, y) : A x ≡ y mod q}` of a uniform matrix is at most
the sum over the divisors `a` of `qR` of `(Nm(a) / q^n)^m` times the masses of `a`. -/
theorem expect_le (hq : 0 < q) (ω2 lam : ℝ) (hω : 0 < ω2) (hlam : 0 < lam) :
    ∫⁻ A, massA c K q A ω2 lam ∂(μA K q d m) ≤
      ∑ a ∈ divs (qI K q), ENNReal.ofReal (((Ideal.absNorm a : ℝ) / (q : ℝ) ^ Nat.totient c) ^ m) *
        (massIdeal c K a (lam / Real.sqrt ω2)) ^ d * (massIdeal c K a lam) ^ m := by
  set w : (Fin d → 𝓞 K) × (Fin m → 𝓞 K) → ENNReal := fun p =>
    ENNReal.ofReal (Real.exp (-Real.pi * (ω2 * ∑ i, (form c K (p.1 i) (p.1 i) : ℝ)
      + ∑ j, (form c K (p.2 j) (p.2 j) : ℝ)) / lam ^ 2)) with hw
  set cc : Ideal (𝓞 K) → ENNReal := fun a =>
    ENNReal.ofReal (((Ideal.absNorm a : ℝ) / (q : ℝ) ^ Nat.totient c) ^ m) with hcc
  set T : (Fin d → 𝓞 K) × (Fin m → 𝓞 K) → Ideal (𝓞 K) → ENNReal := fun p a =>
    if axI K q p.1 = a ∧ ∀ j, p.2 j ∈ a then w p * cc a else 0 with hT
  have h1 : ∀ A : Matrix (Fin m) (Fin d) (Rq K q), massA c K q A ω2 lam =
      ∑' p : (Fin d → 𝓞 K) × (Fin m → 𝓞 K),
        {A' : Matrix (Fin m) (Fin d) (Rq K q) | A'.mulVec (fun i => Ideal.Quotient.mk (qI K q) (p.1 i))
          = fun j => Ideal.Quotient.mk (qI K q) (p.2 j)}.indicator (fun _ => w p) A := by
    intro A
    refine (tsum_subtype {p : (Fin d → 𝓞 K) × (Fin m → 𝓞 K) |
      A.mulVec (fun i => Ideal.Quotient.mk (qI K q) (p.1 i)) = fun j => Ideal.Quotient.mk (qI K q) (p.2 j)} w).trans ?_
    congr 1
  have h2 : ∫⁻ A, massA c K q A ω2 lam ∂(μA K q d m) = ∑' p : (Fin d → 𝓞 K) × (Fin m → 𝓞 K),
      w p * μA K q d m {A | A.mulVec (fun i => Ideal.Quotient.mk (qI K q) (p.1 i))
          = fun j => Ideal.Quotient.mk (qI K q) (p.2 j)} := by
    simp_rw [h1]
    rw [lintegral_tsum (fun p => (Measurable.of_discrete).aemeasurable)]
    congr 1; ext p
    exact lintegral_indicator_const (MeasurableSet.of_discrete) _
  have h3 : ∀ p : (Fin d → 𝓞 K) × (Fin m → 𝓞 K),
      w p * μA K q d m {A | A.mulVec (fun i => Ideal.Quotient.mk (qI K q) (p.1 i))
          = fun j => Ideal.Quotient.mk (qI K q) (p.2 j)} = ∑ a ∈ divs (qI K q), T p a := by
    intro p
    rw [prob_row c K q p.1 p.2]
    have hmem : axI K q p.1 ∈ divs (qI K q) :=
      (mem_divs_iff (qI_ne_bot K hq.ne')).2 (axI_dvd K q p.1).1
    rw [Finset.sum_eq_single_of_mem (axI K q p.1) hmem (fun a _ hne => by simp [hT, hne.symm])]
    simp only [hT, true_and]
    split_ifs <;> simp [hcc]
  simp_rw [h3] at h2
  rw [h2, Summable.tsum_finsetSum (fun _ _ => ENNReal.summable)]
  refine Finset.sum_le_sum (fun a _ => ?_)
  have hpt : ∀ p : (Fin d → 𝓞 K) × (Fin m → 𝓞 K), T p a ≤
      cc a * ((∏ i, gx c K a (lam / Real.sqrt ω2) (p.1 i)) * ∏ j, gx c K a lam (p.2 j)) := by
    intro p
    by_cases hc : axI K q p.1 = a ∧ ∀ j, p.2 j ∈ a
    · obtain ⟨hax, hy⟩ := hc
      have hx : ∀ i, p.1 i ∈ a := fun i =>
        hax ▸ Ideal.mem_sup_left (Ideal.subset_span ⟨i, rfl⟩)
      have hwp : w p = (∏ i, gx c K a (lam / Real.sqrt ω2) (p.1 i)) *
          ∏ j, gx c K a lam (p.2 j) := by
        rw [hw]
        simp only
        rw [weight_split c K d m ω2 lam hω p.1 p.2]
        congr 1
        · refine Finset.prod_congr rfl (fun i _ => ?_)
          simp [gx, Set.indicator_of_mem (show p.1 i ∈ (a : Set (𝓞 K)) from hx i)]
        · refine Finset.prod_congr rfl (fun j _ => ?_)
          simp [gx, Set.indicator_of_mem (show p.2 j ∈ (a : Set (𝓞 K)) from hy j)]
      have : T p a = w p * cc a := by simp only [hT]; rw [if_pos ⟨hax, hy⟩]
      rw [this, hwp, mul_comm]
    · have : T p a = 0 := by simp only [hT]; rw [if_neg hc]
      rw [this]; exact bot_le
  calc ∑' p, T p a
      ≤ ∑' p : (Fin d → 𝓞 K) × (Fin m → 𝓞 K), cc a *
          ((∏ i, gx c K a (lam / Real.sqrt ω2) (p.1 i)) * ∏ j, gx c K a lam (p.2 j)) :=
        ENNReal.tsum_le_tsum hpt
    _ = cc a * ((∑' x : Fin d → 𝓞 K, ∏ i, gx c K a (lam / Real.sqrt ω2) (x i)) *
          ∑' y : Fin m → 𝓞 K, ∏ j, gx c K a lam (y j)) := by
        rw [ENNReal.tsum_mul_left]
        congr 1
        rw [ENNReal.tsum_prod (f := fun (x : Fin d → 𝓞 K) (y : Fin m → 𝓞 K) =>
          (∏ i, gx c K a (lam / Real.sqrt ω2) (x i)) * ∏ j, gx c K a lam (y j))]
        simp_rw [ENNReal.tsum_mul_left]
        rw [ENNReal.tsum_mul_right]
    _ = _ := by
        rw [tsum_pi_prod, tsum_pi_prod, tsum_gx, tsum_gx]
        simp only [hcc]
        ring

end Expect

end U12A4
