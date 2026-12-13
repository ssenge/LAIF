import Mathlib

/-!
# The price of old information: hierarchical information

Steps of Theorem 5 of `laif/price-of-old-information`. On one phase the routers form `g` blocks of `b` routers,
and the link-1 volume of a block depends only on which of its routers rise. `phase_avg` averages the deficit of
the worlds with one rising router and compares it with the world that takes in every block its member of
largest volume. `hier_price_ge` combines the phases into the square-root bound, and `hier_share` is the share
rule on one phase.
-/

namespace OldInfo

open Finset

/-- Averaging on one phase of length `L`. Block `G` sends `h G i` to link 1 when only its router `i` rises and
`h0 G` when none rises, with `∑ G, h0 G ≤ (ν - s) L`. The world with rising router `(G, i)` has phase deficit
`ν L - h G i - ∑_{G' ≠ G} h0 G'`. There is a choice `t` of one router per block with
`b ((g - 1) s L - (∑ G, h G (t G) - ν L)) ≤` the sum of these deficits over all `g b` routers. -/
theorem phase_avg {g b : ℕ} (ν s L : ℝ) (h : Fin g → Fin b → ℝ) (h0 : Fin g → ℝ) (hb : 1 ≤ b) (hg : 1 ≤ g)
    (h0le : ∑ G, h0 G ≤ (ν - s) * L) :
    ∃ t : Fin g → Fin b,
      (b : ℝ) * ((g - 1) * s * L - (∑ G, h G (t G) - ν * L)) ≤
        ∑ G, ∑ i, (ν * L - h G i - (∑ G', h0 G' - h0 G)) := by
  have hne : (univ : Finset (Fin b)).Nonempty := ⟨⟨0, hb⟩, mem_univ _⟩
  choose t ht using fun G => exists_max_image (univ : Finset (Fin b)) (h G) hne
  refine ⟨t, ?_⟩
  have hrow : ∀ G, ∑ i, h G i ≤ b * h G (t G) := by
    intro G
    calc ∑ i, h G i ≤ ∑ _i : Fin b, h G (t G) := sum_le_sum fun i _ => (ht G).2 i (mem_univ i)
      _ = b * h G (t G) := by simp
  have hall : ∑ G, ∑ i, h G i ≤ b * ∑ G, h G (t G) := by
    rw [mul_sum]; exact sum_le_sum fun G _ => hrow G
  set H0 := ∑ G, h0 G
  have e : ∑ G, ∑ i, (ν * L - h G i - (H0 - h0 G)) =
      g * b * (ν * L - H0) + b * H0 - ∑ G, ∑ i, h G i := by
    simp only [sum_sub_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [← mul_sum]
    simp only [sum_sub_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, H0]
    ring
  rw [e]
  have hb0 : (0 : ℝ) ≤ b := by positivity
  have hg1 : (1 : ℝ) ≤ g := by exact_mod_cast hg
  have key : (b : ℝ) * (g - 1) * H0 ≤ b * (g - 1) * ((ν - s) * L) :=
    mul_le_mul_of_nonneg_left h0le (mul_nonneg hb0 (by linarith))
  nlinarith [hall, key]

/-- Combining the phases. Phase `l` has first-order loss `a l` and weight `w l ≥ 0` (here `w l = 1/g_l`). If the
worst loss `ℓ` is at least `δ ∑ (a l - w l v l)` (worlds with one rising router) and at least `v l ² / (2ν)` for
every phase (the world of phase `l` with its queue), then `ℓ ≥ δA - δ c √(2νδA)` with `A = ∑ a l`, `c = ∑ w l`. -/
theorem hier_price_ge {ι : Type*} (I : Finset ι) (a w v : ι → ℝ) (ν δ ℓ : ℝ) (hν : 0 < ν) (hδ : 0 ≤ δ)
    (hw : ∀ l ∈ I, 0 ≤ w l) (hq : ∀ l ∈ I, v l ^ 2 / (2 * ν) ≤ ℓ)
    (hd : δ * ∑ l ∈ I, (a l - w l * v l) ≤ ℓ) :
    δ * ∑ l ∈ I, a l - δ * (∑ l ∈ I, w l) * Real.sqrt (2 * ν * (δ * ∑ l ∈ I, a l)) ≤ ℓ := by
  set A := ∑ l ∈ I, a l
  set R := Real.sqrt (2 * ν * (δ * A))
  have hR : 0 ≤ R := Real.sqrt_nonneg _
  have hc : 0 ≤ ∑ l ∈ I, w l := sum_nonneg hw
  by_cases hℓ : δ * A ≤ ℓ
  · nlinarith [mul_nonneg (mul_nonneg hδ hc) hR]
  push_neg at hℓ
  have hv : ∀ l ∈ I, v l ≤ R := by
    intro l hl
    have h1 : v l ^ 2 ≤ 2 * ν * ℓ := by
      have := hq l hl; rw [div_le_iff₀ (by linarith)] at this; linarith
    have h2 : v l ^ 2 ≤ 2 * ν * (δ * A) := by nlinarith
    exact (le_abs_self _).trans (Real.abs_le_sqrt h2)
  have hs : ∑ l ∈ I, w l * v l ≤ (∑ l ∈ I, w l) * R := by
    rw [sum_mul]; exact sum_le_sum fun l hl => mul_le_mul_of_nonneg_left (hv l hl) (hw l hl)
  have e : ∑ l ∈ I, (a l - w l * v l) = A - ∑ l ∈ I, w l * v l := sum_sub_distrib _ _
  rw [e] at hd
  nlinarith [mul_le_mul_of_nonneg_left hs hδ]

/-- The share rule on one phase of length `L ≥ 0`: when `1 ≤ g' ≤ g` of the `g` blocks contain a rising router
and each such block adds `s/g` on link 1, the link-1 inflow stays at most `ν`, and the deficit against the
optimum, which adds `s`, is `(1 - g'/g) s L ≤ (1 - 1/g) s L`. -/
theorem hier_share {ν s L : ℝ} {g g' : ℕ} (hs : 0 ≤ s) (hL : 0 ≤ L) (hg1 : 1 ≤ g') (hgg : g' ≤ g) :
    ν - s + g' * (s / g) ≤ ν ∧ (s - g' * (s / g)) * L ≤ (1 - 1 / g) * s * L := by
  have hgpos : (0 : ℝ) < g := by exact_mod_cast (lt_of_lt_of_le hg1 hgg)
  have hg' : (g' : ℝ) ≤ g := by exact_mod_cast hgg
  have hg1' : (1 : ℝ) ≤ g' := by exact_mod_cast hg1
  have h1 : (g' : ℝ) * (s / g) ≤ s := by
    rw [mul_div_assoc', div_le_iff₀ hgpos]; nlinarith
  have h2 : s / g ≤ g' * (s / g) := by
    have : 0 ≤ s / g := div_nonneg hs hgpos.le
    nlinarith
  refine ⟨by linarith, ?_⟩
  have e : (1 - 1 / (g : ℝ)) * s = s - s / g := by field_simp
  rw [e]
  exact mul_le_mul_of_nonneg_right (by linarith) hL

/-- Non-vacuity: the hypotheses of `phase_avg` hold for `g = b = 2` (with `ν = s = L = 1`, all volumes `0`), and
those of `hier_price_ge` hold on an instance with a positive bound (`A = 8`, `c = 1/2`, `ν = δ = 1`, `ℓ = 8`,
`v = 0`): the bound is `8 - 2 = 6`. -/
theorem nonvacuous_hier :
    (∑ _G : Fin 2, (0 : ℝ) ≤ (1 - 1) * 1) ∧
    ((1 : ℝ) * 8 - 1 * (1 / 2) * Real.sqrt (2 * 1 * (1 * 8)) = 6 ∧
      (0 : ℝ) ^ 2 / (2 * 1) ≤ 8 ∧ (1 : ℝ) * (8 - 1 / 2 * 0) ≤ 8) := by
  refine ⟨by simp, ?_, by norm_num, by norm_num⟩
  have : Real.sqrt (2 * 1 * (1 * 8)) = 4 := by
    rw [show (2 : ℝ) * 1 * (1 * 8) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  rw [this]; norm_num

end OldInfo
