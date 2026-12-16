import Mathlib
import U01C5_Binom

/-!
Dyadic approximation of the sampling probability. For `1 ≤ j`, `2 j ≤ N`, `N ≥ 4`
and `T ≥ 2 N^2`, any `π` within `1/(2T)` of `j/N` satisfies
`C(N,j) π^j (1-π)^(N-j) ≥ 1/(2 (N+1))`.
-/

namespace U01C5

/-- Real form of the central binomial bound at `θ = j/N`. -/
lemma binom_mode_real (N j : ℕ) (hj : j ≤ N) (hN : 0 < N) :
    1 / ((N : ℝ) + 1) ≤ (N.choose j : ℝ) * ((j : ℝ) / N) ^ j * (1 - (j : ℝ) / N) ^ (N - j) := by
  have h := le_succ_mul_choose N j hj
  have hNp : (0 : ℝ) < (N : ℝ) ^ N := by positivity
  have h' : ((N : ℝ) ^ N) ≤ ((N : ℝ) + 1) * ((N.choose j : ℝ) * (j : ℝ) ^ j * ((N - j : ℕ) : ℝ) ^ (N - j)) := by
    exact_mod_cast h
  have e : (N.choose j : ℝ) * ((j : ℝ) / N) ^ j * (1 - (j : ℝ) / N) ^ (N - j)
      = ((N.choose j : ℝ) * (j : ℝ) ^ j * ((N - j : ℕ) : ℝ) ^ (N - j)) / (N : ℝ) ^ N := by
    have hNr : (N : ℝ) ≠ 0 := by positivity
    have : 1 - (j : ℝ) / N = ((N - j : ℕ) : ℝ) / N := by
      rw [Nat.cast_sub hj]; field_simp
    rw [this, div_pow, div_pow]
    have hsplit : (N : ℝ) ^ N = (N : ℝ) ^ j * (N : ℝ) ^ (N - j) := by
      rw [← pow_add]; congr 1; omega
    rw [hsplit]; field_simp
  rw [e, div_le_div_iff₀ (by positivity) hNp]
  nlinarith

/-- Existence of a dyadic approximation with numerator in `[1, T-1]`. -/
lemma exists_dyadic (N j T : ℕ) (hN : 4 ≤ N) (hj1 : 1 ≤ j) (hj2 : 2 * j ≤ N) (hT : 2 * N ^ 2 ≤ T) :
    ∃ ρ : ℕ, 0 < ρ ∧ ρ < T ∧ |(ρ : ℝ) / T - (j : ℝ) / N| ≤ 1 / (2 * T) := by
  have hNr : (0 : ℝ) < N := by positivity
  have hTr : (2 * (N : ℝ) ^ 2) ≤ T := by exact_mod_cast hT
  have hTpos : (0 : ℝ) < T := by nlinarith [sq_nonneg (N : ℝ)]
  set x : ℝ := (j : ℝ) * T / N with hx
  have hr := abs_sub_round x
  set r : ℤ := round x with hr0
  have hjr : (1 : ℝ) ≤ j := by exact_mod_cast hj1
  have h2j : 2 * (j : ℝ) ≤ N := by exact_mod_cast hj2
  have hN4 : (4 : ℝ) ≤ N := by exact_mod_cast hN
  have hx1 : (T : ℝ) / N ≤ x := by
    rw [hx]; apply div_le_div_of_nonneg_right _ hNr.le; nlinarith
  have hx2 : x ≤ (T : ℝ) / 2 := by
    rw [hx, div_le_iff₀ hNr]; nlinarith
  have hTN : 2 * (N : ℝ) ≤ T / N := by
    rw [le_div_iff₀ hNr]; nlinarith
  have hrabs := abs_le.1 hr
  have hlo : (1 : ℝ) ≤ r := by nlinarith
  have hhi : (r : ℝ) < T := by nlinarith
  have hr1 : (1 : ℤ) ≤ r := by exact_mod_cast hlo
  refine ⟨r.toNat, by omega, ?_, ?_⟩
  · have : (r.toNat : ℝ) = r := by exact_mod_cast Int.toNat_of_nonneg (by omega)
    have h3 : (r.toNat : ℝ) < T := by rw [this]; exact hhi
    exact_mod_cast h3
  · have : (r.toNat : ℝ) = r := by exact_mod_cast Int.toNat_of_nonneg (by omega)
    rw [this]
    have e : (r : ℝ) / T - j / N = ((r : ℝ) - x) / T := by
      rw [hx]; field_simp
    rw [e, abs_div, abs_of_pos hTpos, div_le_div_iff₀ hTpos (by positivity)]
    rw [abs_sub_comm] at hr
    nlinarith [mul_le_mul_of_nonneg_right hr hTpos.le]

/-- Main dyadic estimate. -/
theorem dyadic_bound (N j T ρ : ℕ) (hN : 4 ≤ N) (hj1 : 1 ≤ j) (hj2 : 2 * j ≤ N)
    (hT : 2 * N ^ 2 ≤ T)
    (hρ : |(ρ : ℝ) / T - (j : ℝ) / N| ≤ 1 / (2 * T)) :
    1 / (2 * ((N : ℝ) + 1)) ≤
      (N.choose j : ℝ) * ((ρ : ℝ) / T) ^ j * (1 - (ρ : ℝ) / T) ^ (N - j) := by
  have hNr : (4 : ℝ) ≤ N := by exact_mod_cast hN
  have hjr : (1 : ℝ) ≤ j := by exact_mod_cast hj1
  have h2j : 2 * (j : ℝ) ≤ N := by exact_mod_cast hj2
  have hTr : (2 * (N : ℝ) ^ 2) ≤ T := by exact_mod_cast hT
  have hNpos : (0 : ℝ) < N := by linarith
  have hTpos : (0 : ℝ) < T := by nlinarith
  set π0 : ℝ := (j : ℝ) / N with hπ0
  set π : ℝ := (ρ : ℝ) / T with hπ
  have hπ0pos : 0 < π0 := by positivity
  have hπ0N : π0 * N = j := by rw [hπ0]; field_simp
  have hπ0half : π0 ≤ 1 / 2 := by
    rw [hπ0, div_le_iff₀ hNpos]; linarith
  have hd := abs_le.1 hρ
  -- lower bounds
  set u : ℝ := (N : ℝ) / (2 * T) with hu
  set v : ℝ := 1 / (T : ℝ) with hv
  have h2T : 0 < 2 * (T : ℝ) := by positivity
  have hu0 : 0 ≤ u := by positivity
  have hv0 : 0 ≤ v := by positivity
  have hπ0u : π0 * u = j / (2 * T) := by
    rw [hu, hπ0]; field_simp
  have hπlow : π0 * (1 - u) ≤ π := by
    have h2 : 1 / (2 * (T : ℝ)) ≤ π0 * u := by
      rw [hπ0u]; exact div_le_div_of_nonneg_right hjr h2T.le
    nlinarith
  have hlowπ : (1 - π0) * (1 - v) ≤ 1 - π := by
    have h2 : 1 / (2 * (T : ℝ)) ≤ (1 - π0) * v := by
      have : 1 / (2 * (T : ℝ)) = (1 / 2) * v := by rw [hv]; field_simp
      rw [this]; exact mul_le_mul_of_nonneg_right (by linarith) hv0
    nlinarith
  have hNT : (N : ℝ) ^ 2 * 2 ≤ T := by nlinarith
  have hu1 : u ≤ 1 := by
    rw [hu, div_le_one h2T]; nlinarith
  have hv1 : v ≤ 1 := by
    rw [hv, div_le_one hTpos]; nlinarith
  have hju : (j : ℝ) * u ≤ 1 / 8 := by
    rw [hu, ← mul_div_assoc, div_le_iff₀ h2T]; nlinarith
  have hNj : ((N - j : ℕ) : ℝ) * v ≤ 1 / 8 := by
    rw [hv, mul_one_div, div_le_iff₀ hTpos]
    have : ((N - j : ℕ) : ℝ) ≤ N := by exact_mod_cast Nat.sub_le N j
    nlinarith
  have hb1 : 1 - (j : ℝ) * u ≤ (1 - u) ^ j := by
    have := one_add_mul_le_pow (show (-2 : ℝ) ≤ -u by linarith) j
    simpa [sub_eq_add_neg, mul_comm] using this
  have hb2 : 1 - ((N - j : ℕ) : ℝ) * v ≤ (1 - v) ^ (N - j) := by
    have := one_add_mul_le_pow (show (-2 : ℝ) ≤ -v by linarith) (N - j)
    simpa [sub_eq_add_neg, mul_comm] using this
  have hprod : (1 : ℝ) / 2 ≤ (1 - u) ^ j * (1 - v) ^ (N - j) := by
    have h0 : 0 ≤ 1 - (j : ℝ) * u := by linarith
    have h0' : 0 ≤ 1 - ((N - j : ℕ) : ℝ) * v := by linarith
    calc (1 : ℝ) / 2 ≤ (1 - (j : ℝ) * u) * (1 - ((N - j : ℕ) : ℝ) * v) := by
          nlinarith [mul_nonneg (by positivity : (0:ℝ) ≤ j * u) (by positivity : (0:ℝ) ≤ ((N - j : ℕ) : ℝ) * v)]
      _ ≤ _ := mul_le_mul hb1 hb2 h0' (pow_nonneg (by linarith) _)
  have hπ1 : (π0 * (1 - u)) ^ j ≤ π ^ j :=
    pow_le_pow_left₀ (mul_nonneg hπ0pos.le (by linarith)) hπlow j
  have hπ2 : ((1 - π0) * (1 - v)) ^ (N - j) ≤ (1 - π) ^ (N - j) :=
    pow_le_pow_left₀ (mul_nonneg (by linarith) (by linarith)) hlowπ _
  have hmode := binom_mode_real N j (by omega) (by omega)
  have hC : (0 : ℝ) ≤ (N.choose j : ℝ) := by positivity
  calc 1 / (2 * ((N : ℝ) + 1)) = (1 / ((N : ℝ) + 1)) * (1 / 2) := by field_simp
    _ ≤ ((N.choose j : ℝ) * π0 ^ j * (1 - π0) ^ (N - j)) * ((1 - u) ^ j * (1 - v) ^ (N - j)) :=
        mul_le_mul hmode hprod (by norm_num) (mul_nonneg (mul_nonneg hC (pow_nonneg hπ0pos.le _)) (pow_nonneg (by linarith) _))
    _ = (N.choose j : ℝ) * (π0 * (1 - u)) ^ j * ((1 - π0) * (1 - v)) ^ (N - j) := by
        rw [mul_pow, mul_pow]; ring
    _ ≤ _ := by
        have : (N.choose j : ℝ) * (π0 * (1 - u)) ^ j * ((1 - π0) * (1 - v)) ^ (N - j)
            ≤ (N.choose j : ℝ) * π ^ j * (1 - π) ^ (N - j) := by
          have a1 : 0 ≤ (π0 * (1 - u)) ^ j := pow_nonneg (mul_nonneg hπ0pos.le (by linarith)) _
          have a2 : 0 ≤ ((1 - π0) * (1 - v)) ^ (N - j) := pow_nonneg (mul_nonneg (by linarith) (by linarith)) _
          have a3 : 0 ≤ π ^ j := le_trans a1 hπ1
          exact mul_le_mul (mul_le_mul_of_nonneg_left hπ1 hC) hπ2 a2 (mul_nonneg hC a3)
        exact this

end U01C5
