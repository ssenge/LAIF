import Mathlib
import U06M1_Gamma

open Real Filter Topology

namespace U06W1

/-- A bound for the negative logarithm: for `0 ≤ u ≤ 1/50`,
`-log (1 - u) ≤ u + (21/40) u²`. -/
lemma neg_log_one_sub_le {u : ℝ} (h0 : 0 ≤ u) (h1 : u ≤ 1 / 50) :
    -Real.log (1 - u) ≤ u + 21 / 40 * u ^ 2 := by
  have hu : |u| < 1 := by rw [abs_of_nonneg h0]; linarith
  have h := Real.abs_log_sub_add_sum_range_le hu 2
  rw [abs_of_nonneg h0] at h
  simp only [Finset.sum_range_succ, Finset.sum_range_zero] at h
  have h2 := (abs_le.mp h).1
  have h3 : u ^ (2 + 1) / (1 - u) ≤ u ^ 2 / 49 := by
    rw [div_le_iff₀ (by linarith)]
    have : 0 ≤ u ^ 2 * (1 / 50 - u) := mul_nonneg (sq_nonneg u) (by linarith)
    nlinarith
  norm_num at h2 h3
  nlinarith [sq_nonneg u]

/-- Telescoping bound for the partial sums of `1/(m+2)^2`. -/
lemma sum_inv_sq_le (N : ℕ) :
    ∑ m ∈ Finset.range N, 1 / ((m : ℝ) + 2) ^ 2 ≤ 2 / 3 - 1 / ((N : ℝ) + 3 / 2) := by
  induction N with
  | zero => norm_num
  | succ N ih =>
    rw [Finset.sum_range_succ]
    have hN : (0 : ℝ) ≤ N := Nat.cast_nonneg N
    have : 1 / ((N : ℝ) + 2) ^ 2 ≤ 1 / ((N : ℝ) + 3 / 2) - 1 / (((N + 1 : ℕ) : ℝ) + 3 / 2) := by
      push_cast
      rw [div_sub_div _ _ (by positivity) (by positivity), div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    linarith

lemma sum_inv_sq_le' (N : ℕ) : ∑ m ∈ Finset.range N, 1 / ((m : ℝ) + 2) ^ 2 ≤ 2 / 3 := by
  have := sum_inv_sq_le N
  have : 0 ≤ 1 / ((N : ℝ) + 3 / 2) := by positivity
  linarith

/-- The finite approximation: `log Γseq(2-s) - log Γseq(2)`. -/
lemma seq_diff_le {s : ℝ} (hs0 : 0 < s) (hs1 : s ≤ 1 / 25) (n : ℕ) :
    Real.BohrMollerup.logGammaSeq (2 - s) n - Real.BohrMollerup.logGammaSeq 2 n
      ≤ -s * Real.log n + s * ((harmonic (n + 2) : ℚ) - 1 : ℝ) + 7 / 20 * s ^ 2 := by
  unfold Real.BohrMollerup.logGammaSeq
  have key : ∀ m ∈ Finset.range (n + 1),
      Real.log (2 + (m : ℝ)) - Real.log (2 - s + m) ≤ s * (1 / ((m : ℝ) + 2)) + 21 / 40 * s ^ 2 * (1 / ((m : ℝ) + 2) ^ 2) := by
    intro m _
    have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    set u := s / ((m : ℝ) + 2) with hu
    have hu0 : 0 ≤ u := by positivity
    have hu1 : u ≤ 1 / 50 := by
      rw [hu, div_le_iff₀ (by positivity)]; nlinarith
    have h1 := neg_log_one_sub_le hu0 hu1
    have e : (2 - s + m) = (2 + m) * (1 - u) := by
      rw [hu]; field_simp; ring
    have hlog : Real.log (2 - s + m) = Real.log (2 + m) + Real.log (1 - u) := by
      rw [e, Real.log_mul (by positivity) (by linarith)]
    rw [hlog]
    have : s * (1 / ((m : ℝ) + 2)) + 21 / 40 * s ^ 2 * (1 / ((m : ℝ) + 2) ^ 2) = u + 21 / 40 * u ^ 2 := by
      rw [hu]; field_simp
    rw [this]; linarith
  have hsum := Finset.sum_le_sum key
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at hsum
  have hq := sum_inv_sq_le' (n + 1)
  have hH : ∑ m ∈ Finset.range (n + 1), 1 / ((m : ℝ) + 2) = ((harmonic (n + 2) : ℚ) - 1 : ℝ) := by
    simp only [harmonic, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast]
    rw [Finset.sum_range_succ' _ (n + 1)]
    push_cast
    simp only [one_div]
    rw [inv_one, add_sub_cancel_right]
    refine Finset.sum_congr rfl (fun x _ => ?_)
    ring_nf
  rw [hH] at hsum
  rw [Finset.sum_sub_distrib] at hsum
  have h3 : 21 / 40 * s ^ 2 * ∑ m ∈ Finset.range (n + 1), 1 / ((m : ℝ) + 2) ^ 2 ≤ 21 / 40 * s ^ 2 * (2 / 3) :=
    mul_le_mul_of_nonneg_left hq (by positivity)
  nlinarith

lemma tendsto_log_shift : Tendsto (fun n : ℕ => Real.log ((n : ℝ) + 2) - Real.log n) atTop (𝓝 0) := by
  have h1 : Tendsto (fun n : ℕ => 1 + 2 / (n : ℝ)) atTop (𝓝 (1 + 0)) :=
    tendsto_const_nhds.add (tendsto_const_div_atTop_nhds_zero_nat 2)
  have h2 := (h1.log (by norm_num))
  rw [add_zero, Real.log_one] at h2
  refine h2.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  rw [← Real.log_div (by positivity) hn'.ne']
  congr 1
  field_simp

/-- Upper bound for the logarithm of the Gamma function near `2`:
for `0 < s ≤ 1/25`, `log Γ(2 - s) ≤ -s (1 - γ) + (7/20) s²`. -/
theorem log_gamma_two_sub_le {s : ℝ} (hs0 : 0 < s) (hs1 : s ≤ 1 / 25) :
    Real.log (Real.Gamma (2 - s)) ≤ -s * (1 - Real.eulerMascheroniConstant) + 7 / 20 * s ^ 2 := by
  have hA : Tendsto (fun n => Real.BohrMollerup.logGammaSeq (2 - s) n - Real.BohrMollerup.logGammaSeq 2 n)
      atTop (𝓝 (Real.log (Real.Gamma (2 - s)) - Real.log (Real.Gamma 2))) :=
    (Real.BohrMollerup.tendsto_log_gamma (by linarith)).sub (Real.BohrMollerup.tendsto_log_gamma (by norm_num))
  rw [Real.Gamma_two, Real.log_one, sub_zero] at hA
  have hH : Tendsto (fun n : ℕ => ((harmonic (n + 2) : ℚ) : ℝ) - Real.log ((n + 2 : ℕ) : ℝ)) atTop
      (𝓝 Real.eulerMascheroniConstant) :=
    Real.tendsto_harmonic_sub_log.comp (tendsto_add_atTop_nat 2)
  have hB : Tendsto (fun n : ℕ => s * (((harmonic (n + 2) : ℚ) : ℝ) - Real.log ((n + 2 : ℕ) : ℝ) - 1)
      + s * (Real.log ((n : ℝ) + 2) - Real.log n) + 7 / 20 * s ^ 2) atTop
      (𝓝 (s * (Real.eulerMascheroniConstant - 1) + s * 0 + 7 / 20 * s ^ 2)) :=
    ((hH.sub_const 1).const_mul s |>.add (tendsto_log_shift.const_mul s)).add_const _
  have hB' : Tendsto (fun n : ℕ => s * (((harmonic (n + 2) : ℚ) : ℝ) - Real.log ((n + 2 : ℕ) : ℝ) - 1)
      + s * (Real.log ((n : ℝ) + 2) - Real.log n) + 7 / 20 * s ^ 2) atTop
      (𝓝 (-s * (1 - Real.eulerMascheroniConstant) + 7 / 20 * s ^ 2)) := by
    convert hB using 2; ring
  refine le_of_tendsto_of_tendsto hA hB' (Eventually.of_forall fun n => ?_)
  have := seq_diff_le hs0 hs1 n
  push_cast at this ⊢
  linarith
  

end U06W1
