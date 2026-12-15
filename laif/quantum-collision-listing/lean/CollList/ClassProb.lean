import CollList.Factorial

/-!
# The probability that a random subset has two elements of one class

For a class `Cl ⊆ D` with `c ≥ 2` elements and `λ = c r / |D| ≤ 1`, the probability that a uniformly random
`r`-subset of `D` contains at least two elements of `Cl` is at least `μ / 11`, where
`μ = C(c, 2) q` is the expected number of pairs of the class inside the subset.
-/

namespace CollList

open Finset

variable {α : Type*} [DecidableEq α]

theorem sum_moment {D Cl : Finset α} (hCl : Cl ⊆ D) {r j : ℕ} (hjP : j ≤ D.card) (hrP : r ≤ D.card) :
    (∑ S ∈ D.powersetCard r, ((S ∩ Cl).card.choose j : ℝ)) =
      (D.card.choose r : ℝ) * ((Cl.card.choose j : ℝ) * r.choose j / D.card.choose j) := by
  have hPj : (0 : ℝ) < D.card.choose j := by exact_mod_cast Nat.choose_pos hjP
  by_cases hj : j ≤ r
  · have h := sum_choose_inter hCl hj
    have h' : (∑ S ∈ D.powersetCard r, ((S ∩ Cl).card.choose j : ℝ)) =
        (Cl.card.choose j : ℝ) * ((D.card - j).choose (r - j) : ℕ) := by exact_mod_cast h
    rw [h']
    have := choose_ratio (P := D.card) hj
    field_simp
    linear_combination (-(Cl.card.choose j : ℝ)) * this
  · have h0 : ∀ S ∈ D.powersetCard r, ((S ∩ Cl).card.choose j : ℝ) = 0 := by
      intro S hS
      have : (S ∩ Cl).card ≤ r := (Finset.card_le_card Finset.inter_subset_left).trans (Finset.mem_powersetCard.1 hS).2.le
      rw [Nat.choose_eq_zero_of_lt (by omega)]; simp
    rw [Finset.sum_eq_zero h0, Nat.choose_eq_zero_of_lt (by omega : r < j)]
    simp

theorem pairProb_ge {P r : ℕ} (h2 : 2 ≤ r) (hrP : r ≤ P) : (r : ℝ) ^ 2 / (2 * P ^ 2) ≤ pairProb P r := by
  have hr : (2 : ℝ) ≤ r := by exact_mod_cast h2
  have hP : (r : ℝ) ≤ P := by exact_mod_cast hrP
  unfold pairProb
  have hP1 : 0 < (P : ℝ) - 1 := by linarith
  have hPpos : (0 : ℝ) < P := by linarith
  rw [div_le_div_iff₀ (by positivity) (by nlinarith)]
  nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ r) (by linarith : (0 : ℝ) ≤ P - r), sq_nonneg (r : ℝ), mul_nonneg (by linarith : (0 : ℝ) ≤ r - 2) (by linarith : (0 : ℝ) ≤ P)]

theorem class_prob_lower {D Cl : Finset α} (hCl : Cl ⊆ D) (hc : 2 ≤ Cl.card) {r : ℕ} (h2 : 2 ≤ r)
    (hrP : r ≤ D.card) (hlam : Cl.card * r ≤ D.card) :
    (Cl.card.choose 2 : ℝ) * pairProb D.card r / 11 ≤
      (((D.powersetCard r).filter (fun S => 2 ≤ (S ∩ Cl).card)).card : ℝ) / (D.card.choose r : ℝ) := by
  classical
  set P := D.card with hP
  set c := Cl.card with hcdef
  set T : ℝ := (P.choose r : ℝ) with hT
  have hTpos : 0 < T := choose_total_pos hrP
  have hP2 : 2 ≤ P := h2.trans hrP
  have hPr : (0 : ℝ) < P := by exact_mod_cast (by omega : 0 < P)
  set μ : ℝ := (c.choose 2 : ℝ) * pairProb P r with hμ
  set lam : ℝ := (c : ℝ) * r / P with hlamdef
  have hlam1 : lam ≤ 1 := by
    rw [hlamdef, div_le_one hPr]; exact_mod_cast hlam
  have hlam0 : 0 ≤ lam := by positivity
  -- moments
  have hm : ∀ j, j ≤ P → (∑ S ∈ D.powersetCard r, ((S ∩ Cl).card.choose j : ℝ)) =
      T * ((c.choose j : ℝ) * r.choose j / P.choose j) := fun j hj => sum_moment hCl hj hrP
  have hm2 : (∑ S ∈ D.powersetCard r, ((S ∩ Cl).card.choose 2 : ℝ)) = T * μ := by
    rw [hm 2 hP2, hμ]
    have hP1 : (0 : ℝ) < (P : ℝ) - 1 := by
      have : (2 : ℝ) ≤ P := by exact_mod_cast hP2
      linarith
    have e : (c.choose 2 : ℝ) * r.choose 2 / P.choose 2 = (c.choose 2 : ℝ) * pairProb P r := by
      simp only [Nat.cast_choose_two]
      unfold pairProb
      field_simp
    rw [e]
  have hm3 : (∑ S ∈ D.powersetCard r, ((S ∩ Cl).card.choose 3 : ℝ)) ≤ T * (lam ^ 3 / 6) := by
    by_cases h3 : 3 ≤ P
    · rw [hm 3 h3]
      have := moment_le (c := c) hrP (by omega) 3
      simpa [Nat.factorial] using mul_le_mul_of_nonneg_left this hTpos.le
    · have : r < 3 := by omega
      have h0 : ∀ S ∈ D.powersetCard r, ((S ∩ Cl).card.choose 3 : ℝ) = 0 := by
        intro S hS
        have : (S ∩ Cl).card ≤ r := (Finset.card_le_card Finset.inter_subset_left).trans (Finset.mem_powersetCard.1 hS).2.le
        rw [Nat.choose_eq_zero_of_lt (by omega)]; simp
      rw [Finset.sum_eq_zero h0]; positivity
  have hm4 : (∑ S ∈ D.powersetCard r, ((S ∩ Cl).card.choose 4 : ℝ)) ≤ T * (lam ^ 4 / 24) := by
    by_cases h4 : 4 ≤ P
    · rw [hm 4 h4]
      have := moment_le (c := c) hrP (by omega) 4
      simpa [Nat.factorial] using mul_le_mul_of_nonneg_left this hTpos.le
    · have : r < 4 := by omega
      have h0 : ∀ S ∈ D.powersetCard r, ((S ∩ Cl).card.choose 4 : ℝ) = 0 := by
        intro S hS
        have : (S ∩ Cl).card ≤ r := (Finset.card_le_card Finset.inter_subset_left).trans (Finset.mem_powersetCard.1 hS).2.le
        rw [Nat.choose_eq_zero_of_lt (by omega)]; simp
      rw [Finset.sum_eq_zero h0]; positivity
  -- second moment
  have hY2 : (∑ S ∈ D.powersetCard r, (((S ∩ Cl).card.choose 2 : ℝ)) ^ 2) ≤ T * (μ + lam ^ 3 + lam ^ 4 / 4) := by
    have e : ∀ S ∈ D.powersetCard r, (((S ∩ Cl).card.choose 2 : ℝ)) ^ 2 =
        ((S ∩ Cl).card.choose 2 : ℝ) + 6 * ((S ∩ Cl).card.choose 3 : ℝ) + 6 * ((S ∩ Cl).card.choose 4 : ℝ) := by
      intro S _
      exact_mod_cast choose_two_sq (S ∩ Cl).card
    rw [Finset.sum_congr rfl e, Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
      ← Finset.mul_sum, hm2]
    nlinarith [hm3, hm4]
  -- lower bound on mu
  have hμlow : lam ^ 2 / 8 ≤ μ := by
    have hq := pairProb_ge h2 hrP
    have hcc : (c : ℝ) ^ 2 / 4 ≤ c.choose 2 := by
      rw [Nat.cast_choose_two]
      have : (2 : ℝ) ≤ c := by exact_mod_cast hc
      nlinarith
    have : lam ^ 2 / 8 = ((c : ℝ) ^ 2 / 4) * ((r : ℝ) ^ 2 / (2 * P ^ 2)) := by
      rw [hlamdef]; field_simp; ring
    rw [this, hμ]
    exact mul_le_mul hcc hq (by positivity) (by positivity)
  have hsm := second_moment_class hlam0 hlam1 hμlow
  -- Cauchy-Schwarz
  set W := (D.powersetCard r).filter (fun S => 2 ≤ (S ∩ Cl).card) with hW
  have hWsub : W ⊆ D.powersetCard r := Finset.filter_subset _ _
  have hzero : ∀ S ∈ D.powersetCard r, S ∉ W → ((S ∩ Cl).card.choose 2 : ℝ) = 0 := by
    intro S hS hSW
    have : (S ∩ Cl).card < 2 := by
      by_contra h
      exact hSW (Finset.mem_filter.2 ⟨hS, by omega⟩)
    rw [Nat.choose_eq_zero_of_lt this]; simp
  have hlampos : 0 < lam := by
    rw [hlamdef]
    have : (0 : ℝ) < c := by exact_mod_cast (by omega : 0 < c)
    have : (0 : ℝ) < r := by exact_mod_cast (by omega : 0 < r)
    positivity
  have hμpos : 0 < μ := by nlinarith [hμlow, sq_pos_of_pos hlampos]
  have hsum1 : ∑ S ∈ W, ((S ∩ Cl).card.choose 2 : ℝ) = T * μ := by
    rw [← hm2]
    exact Finset.sum_subset hWsub hzero
  have hsum2 : ∑ S ∈ W, (((S ∩ Cl).card.choose 2 : ℝ)) ^ 2 ≤ ∑ S ∈ D.powersetCard r, (((S ∩ Cl).card.choose 2 : ℝ)) ^ 2 :=
    Finset.sum_le_sum_of_subset_of_nonneg hWsub (fun _ _ _ => by positivity)
  have hCS := sq_sum_le_card_mul_sum_sq (s := W) (f := fun S => ((S ∩ Cl).card.choose 2 : ℝ))
  rw [hsum1] at hCS
  have hWn : (0 : ℝ) ≤ W.card := Nat.cast_nonneg _
  have h5 : (T * μ) ^ 2 ≤ (W.card : ℝ) * (T * (11 * μ)) := by
    refine hCS.trans (mul_le_mul_of_nonneg_left (hsum2.trans (hY2.trans ?_)) hWn)
    exact mul_le_mul_of_nonneg_left (by linarith) hTpos.le
  have h6 : T * μ ≤ 11 * W.card := by
    have : (T * μ) * (T * μ) ≤ (11 * W.card) * (T * μ) := by nlinarith [h5]
    exact le_of_mul_le_mul_right this (by positivity)
  rw [le_div_iff₀ hTpos]
  linarith

end CollList
