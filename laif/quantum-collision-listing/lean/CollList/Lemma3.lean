import CollList.Lemma3a

/-!
# Lemma 3: a small marked fraction bounds the expected number of pairs

Let `r ≤ |D|/2` and `η = 1/1500`. If a uniformly random `r`-subset of `D` is marked with probability at most
`2 η`, then `Σ_c μ_c ≤ 1/32`, where `μ_c = C(c, 2) q` for a class of `c` elements of `D` and
`q = r(r-1)/(|D|(|D|-1))`.
-/

namespace CollList

open Finset

variable {α β : Type*} [DecidableEq α] [DecidableEq β]

theorem mu_lower {c r P : ℕ} (hc : 2 ≤ c) (h2 : 2 ≤ r) (hrP : r ≤ P) :
    ((c : ℝ) * r / P) ^ 2 / 8 ≤ (c.choose 2 : ℝ) * pairProb P r := by
  have hq := pairProb_ge h2 hrP
  have hcc : (c : ℝ) ^ 2 / 4 ≤ c.choose 2 := by
    rw [Nat.cast_choose_two]
    have : (2 : ℝ) ≤ c := by exact_mod_cast hc
    nlinarith
  have hPpos : (0 : ℝ) < P := by exact_mod_cast (by omega : 0 < P)
  have : ((c : ℝ) * r / P) ^ 2 / 8 = ((c : ℝ) ^ 2 / 4) * ((r : ℝ) ^ 2 / (2 * P ^ 2)) := by
    field_simp; ring
  rw [this]
  exact mul_le_mul hcc hq (by positivity) (by positivity)

theorem pairProb_small {P r : ℕ} (hr : r < 2) : pairProb P r = 0 := by
  unfold pairProb
  interval_cases r <;> simp

/-- **Lemma 3.** -/
theorem lemma3 {D : Finset α} {f : α → β} {r : ℕ} (hr : 2 * r ≤ D.card) (hNA : NegAssocSample D r)
    (hmarked : (markedCount D f r : ℝ) / (D.card.choose r : ℝ) ≤ 2 * (1 / 1500)) :
    ∑ u ∈ D.image f, ((cls D f u).card.choose 2 : ℝ) * pairProb D.card r ≤ 1 / 32 := by
  classical
  by_cases hr2 : r < 2
  · simp [pairProb_small hr2]
  push_neg at hr2
  have hrP : r ≤ D.card := by omega
  set P := D.card with hP
  have hsum := sum_classProb_le hrP hNA f (η := 1 / 1500) (by norm_num) (by norm_num) hmarked
  have hle : ∀ u ∈ D.image f, classProb D f r u ≤ 4 * (1 / 1500) := fun u hu =>
    (Finset.single_le_sum (fun v _ => classProb_nonneg D f r v) hu).trans hsum
  -- every class satisfies c r ≤ P
  have hlam : ∀ u ∈ D.image f, 2 ≤ (cls D f u).card → (cls D f u).card * r ≤ P := by
    intro u hu hc2
    by_contra hcon
    push_neg at hcon
    set m := P / r with hm
    have hr0 : 0 < r := by omega
    have hm2 : 2 ≤ m := by rw [hm]; exact (Nat.le_div_iff_mul_le hr0).2 (by omega)
    have hmr : m * r ≤ P := by rw [hm]; exact Nat.div_mul_le_self P r
    have hPm : P < (m + 1) * r := by
      have h1 : r * m + P % r = P := Nat.div_add_mod P r
      have h2 := Nat.mod_lt P hr0
      nlinarith
    have hmc : m ≤ (cls D f u).card := by
      by_contra h; push_neg at h
      have : (cls D f u).card * r ≤ m * r := Nat.mul_le_mul_right r (by omega)
      omega
    obtain ⟨Cl', hCl'sub, hCl'card⟩ := Finset.exists_subset_card_eq hmc
    have hCl'D : Cl' ⊆ D := hCl'sub.trans (Finset.filter_subset _ _)
    have key := class_prob_lower hCl'D (by omega) hr2 hrP (by rw [hCl'card]; exact hmr)
    rw [hCl'card] at key
    -- monotonicity
    have hmono : (((D.powersetCard r).filter (fun S => 2 ≤ (S ∩ Cl').card)).card : ℝ) ≤
        (((D.powersetCard r).filter (fun S => 2 ≤ (S ∩ cls D f u).card)).card : ℝ) := by
      refine Nat.cast_le.2 (Finset.card_le_card fun S hS => ?_)
      simp only [mem_filter] at hS ⊢
      exact ⟨hS.1, hS.2.trans (Finset.card_le_card (Finset.inter_subset_inter_left hCl'sub))⟩
    have hT := choose_total_pos hrP
    have hpu : (m.choose 2 : ℝ) * pairProb P r / 11 ≤ classProb D f r u := by
      refine key.trans ?_
      unfold classProb
      exact div_le_div_of_nonneg_right hmono hT.le
    have hlow := mu_lower hm2 hr2 hrP
    have hlam' : (1 : ℝ) / 2 < (m : ℝ) * r / P := by
      have hPpos : (0 : ℝ) < P := by exact_mod_cast (by omega : 0 < P)
      rw [lt_div_iff₀ hPpos]
      have h1 : (P : ℝ) < ((m : ℝ) + 1) * r := by exact_mod_cast hPm
      have h2' : 2 * (r : ℝ) ≤ P := by exact_mod_cast hr
      nlinarith
    have hq : (1 : ℝ) / 4 < ((m : ℝ) * r / P) ^ 2 := by nlinarith
    have := hle u hu
    linarith
  have hμ : ∀ u ∈ D.image f, ((cls D f u).card.choose 2 : ℝ) * pairProb P r ≤ 11 * classProb D f r u := by
    intro u hu
    by_cases hc2 : 2 ≤ (cls D f u).card
    · have := class_prob_lower (Finset.filter_subset _ _ : cls D f u ⊆ D) hc2 hr2 hrP (hlam u hu hc2)
      unfold classProb
      have hT := choose_total_pos hrP
      have : ((cls D f u).card.choose 2 : ℝ) * pairProb P r / 11 ≤
          (((D.powersetCard r).filter (fun S => 2 ≤ (S ∩ cls D f u).card)).card : ℝ) / (P.choose r : ℝ) := this
      linarith
    · have : (cls D f u).card < 2 := by omega
      rw [Nat.choose_eq_zero_of_lt this]
      simp only [Nat.cast_zero, zero_mul]
      exact mul_nonneg (by norm_num) (classProb_nonneg D f r u)
  calc ∑ u ∈ D.image f, ((cls D f u).card.choose 2 : ℝ) * pairProb P r
      ≤ ∑ u ∈ D.image f, 11 * classProb D f r u := Finset.sum_le_sum hμ
    _ = 11 * ∑ u ∈ D.image f, classProb D f r u := by rw [Finset.mul_sum]
    _ ≤ 11 * (4 * (1 / 1500)) := by linarith
    _ ≤ 1 / 32 := by norm_num

end CollList
