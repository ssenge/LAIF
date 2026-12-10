import BestArmOne.Scalar

/-!
# Steps of the r-round regret lower bound

The choice of the planted arm by two Markov counts, the angle shift of the planted arm, and the
final regret arithmetic of the lower bound Ω(K^{1−1/r} T^{1/r}/r²).
-/

namespace BatchBandits

open Finset Real

/-- Markov counting: with weights `w ≥ 0` and `t > 0`, the number of indices with `w a > t`
times `t` is at most the total weight. -/
theorem card_mul_le {ι : Type*} (s : Finset ι) (w : ι → ℝ) (t : ℝ) (hw : ∀ a ∈ s, 0 ≤ w a) :
    ((s.filter (fun a => t < w a)).card : ℝ) * t ≤ ∑ a ∈ s, w a := by
  calc ((s.filter (fun a => t < w a)).card : ℝ) * t
      = ∑ a ∈ s.filter (fun a => t < w a), t := by rw [sum_const, nsmul_eq_mul]
    _ ≤ ∑ a ∈ s.filter (fun a => t < w a), w a :=
        sum_le_sum fun a ha => (mem_filter.1 ha).2.le
    _ ≤ ∑ a ∈ s, w a := sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
        fun a ha _ => hw a ha

/-- Fewer than a quarter of the indices exceed four times the average. -/
theorem card_bad_le {ι : Type*} (s : Finset ι) (w : ι → ℝ) (S : ℝ) (hs : 0 < s.card)
    (hw : ∀ a ∈ s, 0 ≤ w a) (hS : ∑ a ∈ s, w a ≤ S) :
    4 * ((s.filter (fun a => 4 * S / s.card < w a)).card : ℝ) ≤ s.card := by
  have hK : (0 : ℝ) < s.card := by exact_mod_cast hs
  rcases le_or_gt S 0 with h0 | h0
  · have hS0 : ∀ a ∈ s, w a ≤ 0 := fun a ha =>
      (single_le_sum hw ha).trans (hS.trans h0)
    have : s.filter (fun a => 4 * S / s.card < w a) = ∅ := by
      refine filter_eq_empty_iff.2 fun a ha => not_lt.2 ?_
      have hS1 : 0 ≤ S := (sum_nonneg hw).trans hS
      have : 4 * S / s.card = 0 := by rw [show S = 0 by linarith]; simp
      linarith [hw a ha, hS0 a ha]
    rw [this, card_empty, Nat.cast_zero, mul_zero]; exact hK.le
  · have h := card_mul_le s w (4 * S / s.card) hw
    have h' : ((s.filter (fun a => 4 * S / s.card < w a)).card : ℝ) * (4 * S / s.card) ≤ S :=
      h.trans hS
    rw [mul_div_assoc', div_le_iff₀ hK] at h'
    nlinarith

/-- The planted arm: if the expected truncated query counts sum to at most `S` and the
probabilities of receiving more than half of the critical round sum to at most `1`, some arm has
count at most `4S/K` and probability at most `4/K`. -/
theorem exists_good_arm {K : ℕ} (hK : 0 < K) (x y : Fin K → ℝ) (S : ℝ)
    (hx : ∀ a, 0 ≤ x a) (hy : ∀ a, 0 ≤ y a) (hxS : ∑ a, x a ≤ S) (hy1 : ∑ a, y a ≤ 1) :
    ∃ a, x a ≤ 4 * S / K ∧ y a ≤ 4 / K := by
  by_contra hcon
  push_neg at hcon
  have hc : (univ : Finset (Fin K)).card = K := card_fin K
  have hx' := card_bad_le univ x S (by simpa [hc] using hK) (fun a _ => hx a) hxS
  have hy' := card_bad_le univ y 1 (by simpa [hc] using hK) (fun a _ => hy a) hy1
  rw [hc] at hx' hy'
  have hunion : (univ : Finset (Fin K)) ⊆
      univ.filter (fun a => 4 * S / K < x a) ∪ univ.filter (fun a => 4 * 1 / K < y a) := by
    intro a _
    rcases le_or_gt (x a) (4 * S / K) with h | h
    · exact mem_union_right _ (mem_filter.2 ⟨mem_univ _, by simpa using hcon a h⟩)
    · exact mem_union_left _ (mem_filter.2 ⟨mem_univ _, h⟩)
  have hcard := (card_le_card hunion).trans (card_union_le _ _)
  rw [hc] at hcard
  have hcardR : (K : ℝ) ≤ ((univ.filter (fun a => 4 * S / K < x a)).card : ℝ) +
      ((univ.filter (fun a => 4 * 1 / K < y a)).card : ℝ) := by exact_mod_cast hcard
  have hKr : (0 : ℝ) < K := by exact_mod_cast hK
  linarith

/-- The angle shift of the planted arm: for `0 ≤ Δ ≤ 1/40`, `sin²(π/4 + δ) = 1/2 + Δ` holds for
`δ = arcsin(2Δ)/2`, and `δ ≤ 1.1 Δ`. -/
theorem angle_shift {Δ : ℝ} (h0 : 0 ≤ Δ) (h1 : Δ ≤ 1 / 40) :
    Real.sin (π / 4 + Real.arcsin (2 * Δ) / 2) ^ 2 = 1 / 2 + Δ ∧
      Real.arcsin (2 * Δ) / 2 ≤ 1.1 * Δ := by
  refine ⟨?_, ?_⟩
  · have h2 : Real.sin (Real.arcsin (2 * Δ)) = 2 * Δ :=
      Real.sin_arcsin (by linarith) (by linarith)
    have hsq : Real.sin (π / 4 + Real.arcsin (2 * Δ) / 2) ^ 2 =
        (1 - Real.cos (2 * (π / 4 + Real.arcsin (2 * Δ) / 2))) / 2 := by
      rw [Real.cos_two_mul, Real.cos_sq']; ring
    rw [hsq, show 2 * (π / 4 + Real.arcsin (2 * Δ) / 2) = Real.arcsin (2 * Δ) + π / 2 by ring,
      Real.cos_add_pi_div_two, h2]
    ring
  · have := (BestArmOne.offset_bounds h0 (by linarith)).2; linarith

/-- The success factor: for `K ≥ 16 r` and `c = 1/(40 r)`, `1/r − 4/K − 8.8 c ≥ 0.53/r`. -/
theorem factor_bound {r K : ℝ} (hr : 1 ≤ r) (hK : 16 * r ≤ K) :
    0.53 / r ≤ 1 / r - 4 / K - 8.8 * (1 / (40 * r)) := by
  have hr0 : 0 < r := by linarith
  have h4 : 4 / K ≤ 0.25 / r := by
    rw [div_le_div_iff₀ (by linarith) hr0]; nlinarith
  have h88 : 8.8 * (1 / (40 * r)) = 0.22 / r := by field_simp; ring
  rw [h88]
  have : 1 / r - 0.25 / r - 0.22 / r = 0.53 / r := by ring
  linarith

/-- The final arithmetic: with `x = (T/K)^{1/r} ≥ 2`, `Δ = cK/s` and `s' − s = s (x − 1)`, the
regret `Δ (s' − s)/2 · 0.53/r` is at least `K x/(302 r²)`. -/
theorem regret_arith {r K x s : ℝ} (hr : 1 ≤ r) (hK : 0 < K) (hx : 2 ≤ x) (hs : 0 < s) :
    K * x / (302 * r ^ 2) ≤ (1 / (40 * r)) * K / s * (s * x - s) / 2 * (0.53 / r) := by
  have hr0 : 0 < r := by linarith
  have e : (1 / (40 * r)) * K / s * (s * x - s) / 2 * (0.53 / r) =
      0.53 * K * (x - 1) / (80 * r ^ 2) := by field_simp; ring
  rw [e, div_le_div_iff₀ (by positivity) (by positivity)]
  have : 0 ≤ K * r ^ 2 := by positivity
  nlinarith

/-- `K (T/K)^{1/r} = K^{1−1/r} T^{1/r}` for positive `K`, `T`. -/
theorem grid_identity {K T r : ℝ} (hK : 0 < K) (hT : 0 < T) :
    K * (T / K) ^ (1 / r) = K ^ (1 - 1 / r) * T ^ (1 / r) := by
  rw [Real.div_rpow hT.le hK.le, Real.rpow_sub hK, Real.rpow_one]
  field_simp

/-- Content: the condition of `exists_good_arm` can fail for an arm. With `K = 8` and counts
`(8, 0, …, 0)` summing to `S = 8`, arm 0 has count `8 > 4S/K = 4`. -/
theorem exists_good_arm_content :
    4 * 8 / 8 < (![8, 0, 0, 0, 0, 0, 0, 0] : Fin 8 → ℝ) 0 ∧
      ∑ a, (![8, 0, 0, 0, 0, 0, 0, 0] : Fin 8 → ℝ) a ≤ 8 := by
  refine ⟨by norm_num, ?_⟩
  simp [Fin.sum_univ_succ]

/-- Content: for `r = 1`, `K = 16`, `T = 32` the bound is positive. -/
theorem regret_content : (0 : ℝ) < 16 * 2 / (302 * 1 ^ 2) := by norm_num

end BatchBandits
