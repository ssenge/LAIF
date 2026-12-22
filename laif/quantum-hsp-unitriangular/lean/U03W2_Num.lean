import Mathlib

/-!
# Numerics of the amplification window

For `N ≥ 3`, `N ≠ 6, 7`, a number `m ≤ ⌊√N⌋` of rotations exists such that every success mass `a` with
`9 / (10 N) ≤ a ≤ 1 / N` is amplified to at least `9/10`. For `N = 2, 6, 7` no admissible `m` works.
-/

namespace U03W2

/-- If `M θ` lies in `[1.26, 1.89]` then `sin (M θ) ^ 2 ≥ 9/10`. -/
theorem core_bound (θ M : ℝ) (h1 : 1.26 ≤ M * θ) (h2 : M * θ ≤ 1.89) :
    9 / 10 ≤ Real.sin (M * θ) ^ 2 := by
  have hp1 := Real.pi_gt_d2
  have hp2 := Real.pi_lt_d2
  have hs : Real.sin (M * θ) = Real.cos (M * θ - Real.pi / 2) := by
    rw [Real.cos_sub_pi_div_two]
  have hc := Real.one_sub_sq_div_two_le_cos (x := M * θ - Real.pi / 2)
  have hb : (M * θ - Real.pi / 2) ^ 2 ≤ 0.32 ^ 2 := by
    apply sq_le_sq'  <;> nlinarith
  rw [hs]
  nlinarith

/-- Lower bound for the angle. -/
theorem le_arcsin_sqrt (a : ℝ) (ha : 0 ≤ a) (ha1 : a ≤ 1) : Real.sqrt a ≤ Real.arcsin (Real.sqrt a) := by
  have h0 : 0 ≤ Real.sqrt a := Real.sqrt_nonneg a
  have h1 : Real.sqrt a ≤ 1 := by rw [Real.sqrt_le_one]; exact ha1
  have hs := Real.sin_arcsin (x := Real.sqrt a) (by linarith) h1
  have hn : 0 ≤ Real.arcsin (Real.sqrt a) := Real.arcsin_nonneg.mpr h0
  have := Real.sin_le hn
  linarith

/-- Upper bound for the angle. -/
theorem arcsin_sqrt_le (a X : ℝ) (hX0 : 0 ≤ X) (hX1 : X ≤ 1)
    (h : a ≤ (X - X ^ 3 / 6) ^ 2) (hpos : 0 ≤ X - X ^ 3 / 6) :
    Real.arcsin (Real.sqrt a) ≤ X := by
  have hsq : Real.sqrt a ≤ Real.sin X := by
    have h1 : Real.sqrt a ≤ X - X ^ 3 / 6 := by
      rw [Real.sqrt_le_iff]; exact ⟨hpos, h⟩
    have h2 : X - X ^ 3 / 6 ≤ Real.sin X := by
      rcases hX0.lt_or_eq with h0 | h0
      · exact (Real.sin_gt_sub_cube h0).le
      · subst h0; simp
    linarith
  rw [Real.arcsin_le_iff_le_sin']
  · exact hsq
  · have := Real.pi_gt_d2
    constructor <;> linarith

/-- Window bound from a lower bound `1.26 / M ≤ √a` and an upper bound on the angle. -/
theorem from_bounds (N : ℕ) (hN : 0 < N) (M X : ℝ) (hM : 0 < M) (hX0 : 0 ≤ X) (hX1 : X ≤ 1)
    (hpos : 0 ≤ X - X ^ 3 / 6) (hup : 1 / (N : ℝ) ≤ (X - X ^ 3 / 6) ^ 2) (hMX : M * X ≤ 1.89)
    (hlo : (1.26 / M) ^ 2 ≤ 9 / (10 * (N : ℝ))) :
    ∀ a : ℝ, 9 / (10 * (N : ℝ)) ≤ a → a ≤ 1 / (N : ℝ) →
      9 / 10 ≤ Real.sin (M * Real.arcsin (Real.sqrt a)) ^ 2 := by
  intro a ha1 ha2
  have hNp : (0 : ℝ) < N := by exact_mod_cast hN
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have ha0 : 0 ≤ a := le_trans (by positivity) ha1
  have haN : a ≤ 1 := le_trans ha2 (by rw [div_le_one hNp]; exact hN1)
  have hlow := le_arcsin_sqrt a ha0 haN
  have hupp := arcsin_sqrt_le a X hX0 hX1 (le_trans ha2 hup) hpos
  have hsq : 1.26 / M ≤ Real.sqrt a := by
    exact Real.le_sqrt_of_sq_le (le_trans hlo ha1)
  have h1 : 1.26 ≤ M * Real.arcsin (Real.sqrt a) := by
    have : 1.26 ≤ M * Real.sqrt a := by
      have := (div_le_iff₀ hM).mp hsq
      linarith
    nlinarith
  have h2 : M * Real.arcsin (Real.sqrt a) ≤ 1.89 := by nlinarith
  exact core_bound _ _ h1 h2

/-- Small case: `M = 2 m + 1`, `X = 1.89 / M`. -/
theorem small_case (N m : ℕ) (hN : 0 < N) (hm : 1 ≤ m)
    (hpos : 0 ≤ 1.89 / (2 * (m : ℝ) + 1) - (1.89 / (2 * (m : ℝ) + 1)) ^ 3 / 6)
    (hup : 1 / (N : ℝ) ≤ (1.89 / (2 * (m : ℝ) + 1) - (1.89 / (2 * (m : ℝ) + 1)) ^ 3 / 6) ^ 2)
    (hlo : (1.26 / (2 * (m : ℝ) + 1)) ^ 2 ≤ 9 / (10 * (N : ℝ))) :
    ∀ a : ℝ, 9 / (10 * (N : ℝ)) ≤ a → a ≤ 1 / (N : ℝ) →
      9 / 10 ≤ Real.sin ((2 * (m : ℝ) + 1) * Real.arcsin (Real.sqrt a)) ^ 2 := by
  have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hM : (0 : ℝ) < 2 * m + 1 := by linarith
  refine from_bounds N hN _ _ hM (by positivity) ?_ hpos hup ?_ hlo
  · rw [div_le_one hM]; linarith
  · rw [mul_div_cancel₀ _ hM.ne']

/-- Large case: `N ≥ 25`. -/
theorem large_case (N : ℕ) (hN : 25 ≤ N) :
    ∃ m : ℕ, m ≤ Nat.sqrt N ∧ ∀ a : ℝ, 9 / (10 * (N : ℝ)) ≤ a → a ≤ 1 / (N : ℝ) →
      9 / 10 ≤ Real.sin ((2 * (m : ℝ) + 1) * Real.arcsin (Real.sqrt a)) ^ 2 := by
  have hN' : (25 : ℝ) ≤ N := by exact_mod_cast hN
  set r := Real.sqrt N with hr
  have hr2 : r ^ 2 = N := Real.sq_sqrt (by positivity)
  have hr5 : 5 ≤ r := by
    rw [hr]; exact Real.le_sqrt_of_sq_le (by linarith)
  set u := 1 / r with hu
  have hur : u * r = 1 := by rw [hu]; field_simp
  have hu0 : 0 < u := by positivity
  have hu2 : u ≤ 0.2 := by
    rw [hu, div_le_iff₀ (by linarith)]; linarith
  have hc0 : 0 ≤ (1.34 * r - 1) / 2 := by linarith
  set m := Nat.ceil ((1.34 * r - 1) / 2) with hm
  have hm1 : (1.34 * r - 1) / 2 ≤ m := Nat.le_ceil _
  have hm2 : (m : ℝ) < (1.34 * r - 1) / 2 + 1 := Nat.ceil_lt_add_one hc0
  have hM1 : 1.34 * r ≤ 2 * (m : ℝ) + 1 := by linarith
  have hM2 : 2 * (m : ℝ) + 1 < 1.34 * r + 2 := by linarith
  refine ⟨m, ?_, ?_⟩
  · rw [Nat.le_sqrt]
    have : (m : ℝ) * m ≤ N := by nlinarith
    exact_mod_cast this
  · have hNp : 0 < N := by omega
    have hMu1 : 1.34 ≤ (2 * (m : ℝ) + 1) * u := by nlinarith
    have hMu2 : (2 * (m : ℝ) + 1) * u ≤ 1.34 + 2 * u := by nlinarith
    have hM : (0 : ℝ) < 2 * m + 1 := by linarith
    have hNu : (N : ℝ) = 1 / u ^ 2 := by
      rw [← hr2, hu]; field_simp
    have hu3 : (1 + u ^ 2) ^ 3 ≤ 6 := by
      have : 1 + u ^ 2 ≤ 1.04 := by nlinarith
      calc (1 + u ^ 2) ^ 3 ≤ 1.04 ^ 3 := pow_le_pow_left₀ (by positivity) this 3
        _ ≤ 6 := by norm_num
    have hX : u - (u + u ^ 3) ^ 3 / 6 ≥ 0 ∧ u ≤ (u + u ^ 3) - (u + u ^ 3) ^ 3 / 6 := by
      have e : (u + u ^ 3) - (u + u ^ 3) ^ 3 / 6 - u = u ^ 3 * (6 - (1 + u ^ 2) ^ 3) / 6 := by ring
      have : 0 ≤ u ^ 3 * (6 - (1 + u ^ 2) ^ 3) / 6 := by
        have := sub_nonneg.mpr hu3
        positivity
      constructor <;> nlinarith [pow_pos hu0 3]
    refine from_bounds N hNp _ (u + u ^ 3) hM (by positivity) ?_ (by linarith [hX.2]) ?_ ?_ ?_
    · nlinarith
    · have h1 : 1 / (N : ℝ) = u ^ 2 := by rw [hNu]; field_simp
      rw [h1]
      exact pow_le_pow_left₀ hu0.le hX.2 2
    · have : (2 * (m : ℝ) + 1) * (u + u ^ 3) = ((2 * (m : ℝ) + 1) * u) * (1 + u ^ 2) := by ring
      rw [this]
      nlinarith
    · have h9 : 9 / (10 * (N : ℝ)) = 0.9 * u ^ 2 := by rw [hNu]; field_simp; norm_num
      rw [h9, div_pow, div_le_iff₀ (by positivity)]
      nlinarith

/-- The window statement for `N ≥ 3`, `N ≠ 6`, `N ≠ 7`. -/
theorem window_numeric (N : ℕ) (hN : 3 ≤ N) (h6 : N ≠ 6) (h7 : N ≠ 7) :
    ∃ m : ℕ, m ≤ Nat.sqrt N ∧ ∀ a : ℝ, 9 / (10 * (N : ℝ)) ≤ a → a ≤ 1 / (N : ℝ) →
      9 / 10 ≤ Real.sin ((2 * (m : ℝ) + 1) * Real.arcsin (Real.sqrt a)) ^ 2 := by
  by_cases hbig : 25 ≤ N
  · exact large_case N hbig
  · have hlt : N < 25 := by omega
    interval_cases N
    · exact ⟨1, by norm_num [Nat.le_sqrt], small_case 3 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
    · exact ⟨1, by norm_num [Nat.le_sqrt], small_case 4 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
    · exact ⟨1, by norm_num [Nat.le_sqrt], small_case 5 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
    · exact absurd rfl h6
    · exact absurd rfl h7
    · exact ⟨2, by norm_num [Nat.le_sqrt], small_case 8 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
    · exact ⟨2, by norm_num [Nat.le_sqrt], small_case 9 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
    · exact ⟨2, by norm_num [Nat.le_sqrt], small_case 10 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
    · exact ⟨2, by norm_num [Nat.le_sqrt], small_case 11 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
    · exact ⟨2, by norm_num [Nat.le_sqrt], small_case 12 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
    · exact ⟨2, by norm_num [Nat.le_sqrt], small_case 13 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
    · exact ⟨2, by norm_num [Nat.le_sqrt], small_case 14 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
    · exact ⟨3, by norm_num [Nat.le_sqrt], small_case 15 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
    · exact ⟨3, by norm_num [Nat.le_sqrt], small_case 16 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
    · exact ⟨3, by norm_num [Nat.le_sqrt], small_case 17 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
    · exact ⟨3, by norm_num [Nat.le_sqrt], small_case 18 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
    · exact ⟨3, by norm_num [Nat.le_sqrt], small_case 19 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
    · exact ⟨3, by norm_num [Nat.le_sqrt], small_case 20 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
    · exact ⟨3, by norm_num [Nat.le_sqrt], small_case 21 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
    · exact ⟨3, by norm_num [Nat.le_sqrt], small_case 22 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
    · exact ⟨3, by norm_num [Nat.le_sqrt], small_case 23 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
    · exact ⟨3, by norm_num [Nat.le_sqrt], small_case 24 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩

/-- Closed forms of `sin ((2 m + 1) θ)` for `m = 0, 1, 2`, in terms of `a = sin θ ^ 2`. -/
theorem sin_sq_forms (a : ℝ) (ha0 : 0 ≤ a) (ha1 : a ≤ 1) :
    Real.sin (1 * Real.arcsin (Real.sqrt a)) ^ 2 = a ∧
    Real.sin (3 * Real.arcsin (Real.sqrt a)) ^ 2 = a * (3 - 4 * a) ^ 2 ∧
    Real.sin (5 * Real.arcsin (Real.sqrt a)) ^ 2 = a * (5 - 20 * a + 16 * a ^ 2) ^ 2 := by
  set θ := Real.arcsin (Real.sqrt a) with hθ
  have h1 : Real.sqrt a ≤ 1 := by rw [Real.sqrt_le_one]; exact ha1
  have hs : Real.sin θ = Real.sqrt a := Real.sin_arcsin (by linarith [Real.sqrt_nonneg a]) h1
  have hs2 : Real.sin θ ^ 2 = a := by rw [hs]; exact Real.sq_sqrt ha0
  have hc : Real.cos θ ^ 2 = 1 - Real.sin θ ^ 2 := by rw [Real.cos_sq']
  have e3 : Real.sin (3 * θ) = 3 * Real.sin θ - 4 * Real.sin θ ^ 3 := Real.sin_three_mul θ
  have e5 : Real.sin (5 * θ) = 16 * Real.sin θ ^ 5 - 20 * Real.sin θ ^ 3 + 5 * Real.sin θ := by
    have : 5 * θ = 3 * θ + 2 * θ := by ring
    rw [this, Real.sin_add, Real.sin_three_mul, Real.cos_three_mul, Real.sin_two_mul, Real.cos_two_mul]
    linear_combination (-8 * Real.sin θ ^ 3 + 8 * Real.sin θ * (Real.cos θ ^ 2 + (1 - Real.sin θ ^ 2))) * hc
  refine ⟨by rw [one_mul, hs2], ?_, ?_⟩
  · rw [e3]; rw [← hs2]; ring
  · rw [e5]; rw [← hs2]; ring

/-- No admissible `m` for `N = 2`: the value at `a = 1/2` is `1/2`. -/
theorem window_fails_two :
    ¬ ∃ m : ℕ, m ≤ Nat.sqrt 2 ∧ ∀ a : ℝ, 9 / (10 * ((2 : ℕ) : ℝ)) ≤ a → a ≤ 1 / ((2 : ℕ) : ℝ) →
      9 / 10 ≤ Real.sin ((2 * (m : ℝ) + 1) * Real.arcsin (Real.sqrt a)) ^ 2 := by
  rintro ⟨m, hm, h⟩
  have hm2 : m * m ≤ 2 := Nat.le_sqrt.mp hm
  have hm : m ≤ 1 := by nlinarith
  have key := h (1 / 2) (by norm_num) (by norm_num)
  interval_cases m
  · have := (sin_sq_forms (1 / 2) (by norm_num) (by norm_num)).1
    norm_num at key this; linarith
  · have := (sin_sq_forms (1 / 2) (by norm_num) (by norm_num)).2.1
    norm_num at key this; linarith

/-- No admissible `m` for `N = 6`: the value at `a = 3/20` is below `9/10` for `m = 0, 1, 2`. -/
theorem window_fails_six :
    ¬ ∃ m : ℕ, m ≤ Nat.sqrt 6 ∧ ∀ a : ℝ, 9 / (10 * ((6 : ℕ) : ℝ)) ≤ a → a ≤ 1 / ((6 : ℕ) : ℝ) →
      9 / 10 ≤ Real.sin ((2 * (m : ℝ) + 1) * Real.arcsin (Real.sqrt a)) ^ 2 := by
  rintro ⟨m, hm, h⟩
  have hm2 : m * m ≤ 6 := Nat.le_sqrt.mp hm
  have hm : m ≤ 2 := by nlinarith
  have key := h (3 / 20) (by norm_num) (by norm_num)
  have f := sin_sq_forms (3 / 20) (by norm_num) (by norm_num)
  interval_cases m
  · have := f.1; norm_num at key this; linarith
  · have := f.2.1; norm_num at key this; linarith
  · have := f.2.2; norm_num at key this; linarith

/-- No admissible `m` for `N = 7`: the values at `a = 1/7` (`m = 2`) and at `a = 9/70` (`m = 1`) are below `9/10`. -/
theorem window_fails_seven :
    ¬ ∃ m : ℕ, m ≤ Nat.sqrt 7 ∧ ∀ a : ℝ, 9 / (10 * ((7 : ℕ) : ℝ)) ≤ a → a ≤ 1 / ((7 : ℕ) : ℝ) →
      9 / 10 ≤ Real.sin ((2 * (m : ℝ) + 1) * Real.arcsin (Real.sqrt a)) ^ 2 := by
  rintro ⟨m, hm, h⟩
  have hm2 : m * m ≤ 7 := Nat.le_sqrt.mp hm
  have hm : m ≤ 2 := by nlinarith
  interval_cases m
  · have key := h (1 / 7) (by norm_num) (by norm_num)
    have := (sin_sq_forms (1 / 7) (by norm_num) (by norm_num)).1
    norm_num at key this; linarith
  · have key := h (9 / 70) (by norm_num) (by norm_num)
    have := (sin_sq_forms (9 / 70) (by norm_num) (by norm_num)).2.1
    norm_num at key this; linarith
  · have key := h (1 / 7) (by norm_num) (by norm_num)
    have := (sin_sq_forms (1 / 7) (by norm_num) (by norm_num)).2.2
    norm_num at key this; linarith

/-- The upper end of the window is needed: for `N = 4` and `m = 1` the window holds, but at
`a = 1/2 = 2 / N` the value is `1/2`. -/
theorem outside_window_fails :
    (∀ a : ℝ, 9 / (10 * ((4 : ℕ) : ℝ)) ≤ a → a ≤ 1 / ((4 : ℕ) : ℝ) →
      9 / 10 ≤ Real.sin ((2 * ((1 : ℕ) : ℝ) + 1) * Real.arcsin (Real.sqrt a)) ^ 2) ∧
    Real.sin ((2 * ((1 : ℕ) : ℝ) + 1) * Real.arcsin (Real.sqrt (1 / 2))) ^ 2 < 9 / 10 := by
  refine ⟨small_case 4 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num), ?_⟩
  have := (sin_sq_forms (1 / 2) (by norm_num) (by norm_num)).2.1
  norm_num at this ⊢
  linarith

end U03W2
