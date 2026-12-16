import CollList.ClassProb
import CollList.Lemma3

/-!
# Per-class estimates for a random subset (collision-listing, Lemma 3)

Let `D` be a finite set with `P` elements, `Cl ⊆ D` a class with `c` elements, `2 ≤ c ≤ P`, and `S` a
uniformly random `r`-subset of `D`, `K = |S ∩ Cl|`. With `λ = c r / P`, `q = r (r - 1) / (P (P - 1))` and
`μ = C(c, 2) q`:

* (A) `E C(K, j) ≤ λ^j / j!` for every `j ≥ 0` and `0 ≤ r ≤ P`, and `E C(K, 2) = μ`;
* (B) `μ ≥ λ² / 8` for `2 ≤ r ≤ P`; this fails for `r = 1`.
-/

namespace U02L3

open Finset CollList

variable {α : Type*} [DecidableEq α]

/-- Expectation of `C(|S ∩ Cl|, j)` over uniformly random `r`-subsets `S` of `D`. -/
noncomputable def expChoose (D Cl : Finset α) (r j : ℕ) : ℝ :=
  (∑ S ∈ D.powersetCard r, ((S ∩ Cl).card.choose j : ℝ)) / (D.card.choose r : ℝ)

/-- Claim (A): `E C(K, j) ≤ λ^j / j!` for every `j`, for `2 ≤ c ≤ P`, `r ≤ P`. -/
theorem expChoose_le {D Cl : Finset α} (hCl : Cl ⊆ D) (hc : 2 ≤ Cl.card) {r : ℕ} (hr : r ≤ D.card)
    (j : ℕ) :
    expChoose D Cl r j ≤ ((Cl.card : ℝ) * r / D.card) ^ j / j.factorial := by
  have hP : 0 < D.card := lt_of_lt_of_le (by omega) (Finset.card_le_card hCl)
  have hT : (0 : ℝ) < D.card.choose r := choose_total_pos hr
  have hcP : Cl.card ≤ D.card := Finset.card_le_card hCl
  by_cases hjc : j ≤ D.card
  · unfold expChoose
    rw [sum_moment hCl hjc hr, mul_div_cancel_left₀ _ hT.ne']
    exact moment_le hr hP j
  · -- j > P ≥ c, so C(K, j) = 0
    have h0 : ∀ S ∈ D.powersetCard r, ((S ∩ Cl).card.choose j : ℝ) = 0 := by
      intro S _
      have : (S ∩ Cl).card ≤ Cl.card := Finset.card_le_card Finset.inter_subset_right
      rw [Nat.choose_eq_zero_of_lt (by omega)]; simp
    unfold expChoose
    rw [Finset.sum_eq_zero h0]
    have : (0 : ℝ) ≤ ((Cl.card : ℝ) * r / D.card) ^ j / j.factorial := by positivity
    simpa using this

/-- Exact value for `j = 2`: `E C(K, 2) = μ`. -/
theorem expChoose_two {D Cl : Finset α} (hCl : Cl ⊆ D) (hc : 2 ≤ Cl.card) {r : ℕ} (hr2 : 2 ≤ r)
    (hr : r ≤ D.card) :
    expChoose D Cl r 2 = (Cl.card.choose 2 : ℝ) * pairProb D.card r := by
  have hP2 : 2 ≤ D.card := hr2.trans hr
  have hT : (0 : ℝ) < D.card.choose r := choose_total_pos hr
  unfold expChoose
  rw [sum_moment hCl hP2 hr, mul_div_cancel_left₀ _ hT.ne']
  have hP1 : (0 : ℝ) < (D.card : ℝ) - 1 := by
    have : (2 : ℝ) ≤ D.card := by exact_mod_cast hP2
    linarith
  simp only [Nat.cast_choose_two]
  unfold pairProb
  have : (D.card : ℝ) ≠ 0 := by positivity
  field_simp

/-- Claim (B): `μ ≥ λ² / 8` for `2 ≤ c`, `2 ≤ r ≤ P`. -/
theorem mu_ge {c r P : ℕ} (hc : 2 ≤ c) (hr : 2 ≤ r) (hrP : r ≤ P) :
    ((c : ℝ) * r / P) ^ 2 / 8 ≤ (c.choose 2 : ℝ) * pairProb P r :=
  mu_lower hc hr hrP

/-- Without `r ≥ 2` claim (B) is false: for `r = 1` the pair probability is `0`. -/
theorem mu_ge_fails : ¬ ∀ {c r P : ℕ}, 2 ≤ c → r ≤ P → c ≤ P →
    ((c : ℝ) * r / P) ^ 2 / 8 ≤ (c.choose 2 : ℝ) * pairProb P r := by
  intro h
  have := @h 2 1 2 (by norm_num) (by norm_num) (by norm_num)
  have e : pairProb 2 1 = 0 := pairProb_small (by norm_num)
  rw [e] at this
  norm_num at this

/-- Main statement: both estimates together, for `2 ≤ c ≤ P`, `2 ≤ r ≤ P`. -/
theorem lemma3_per_class {D Cl : Finset α} (hCl : Cl ⊆ D) (hc : 2 ≤ Cl.card) {r : ℕ} (hr2 : 2 ≤ r)
    (hr : r ≤ D.card) :
    (∀ j : ℕ, expChoose D Cl r j ≤ ((Cl.card : ℝ) * r / D.card) ^ j / j.factorial) ∧
    expChoose D Cl r 2 = (Cl.card.choose 2 : ℝ) * pairProb D.card r ∧
    ((Cl.card : ℝ) * r / D.card) ^ 2 / 8 ≤ (Cl.card.choose 2 : ℝ) * pairProb D.card r :=
  ⟨expChoose_le hCl hc hr, expChoose_two hCl hc hr2 hr,
    mu_ge hc hr2 (hr)⟩

/-- Non-vacuity: a concrete instance, `D = {0,1,2,3}`, class `{0,1}`, `r = 2`: all hypotheses hold. -/
example : ∃ (D Cl : Finset ℕ), Cl ⊆ D ∧ 2 ≤ Cl.card ∧ 2 ≤ 2 ∧ 2 ≤ D.card :=
  ⟨{0,1,2,3}, {0,1}, by decide, by decide, le_rfl, by decide⟩

/-- Concrete value in that instance: `μ = 1/6 ≥ λ²/8 = 1/8` with `λ = 1`. -/
example : ((2 : ℝ) * 2 / 4) ^ 2 / 8 ≤ ((2 : ℕ).choose 2 : ℝ) * pairProb 4 2 := mu_ge (by norm_num) le_rfl (by norm_num)

end U02L3
