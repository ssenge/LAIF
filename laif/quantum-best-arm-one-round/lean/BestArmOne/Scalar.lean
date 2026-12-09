import Mathlib

/-!
# Scalar steps of the one-round lower bound for quantum best-arm identification

The angle of the best arm is `θ* = π/4 + h` with `h = arcsin(2Δ)/2`, the background angles form
`A = [π/6, π/4]`, and a good arm has average output probability at most `10/n` over the background
and output probability at least `0.9` at `θ*`.
-/

namespace BestArmOne

open Real

/-- `x ≤ arcsin x` for `0 ≤ x ≤ 1`. -/
theorem le_arcsin_self {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1) : x ≤ arcsin x := by
  have hs := sin_arcsin (by linarith) h1
  have := sin_le (arcsin_nonneg.2 h0)
  linarith

/-- `arcsin x ≤ (π/3) x` for `0 ≤ x ≤ 1/2`, by concavity of `sin` on `[0, π/6]`. -/
theorem arcsin_le_pi_div_three_mul {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1 / 2) :
    arcsin x ≤ π / 3 * x := by
  set y := arcsin x with hy
  have hy0 : 0 ≤ y := arcsin_nonneg.2 h0
  have hy6 : y ≤ π / 6 := by
    have h6 : arcsin (1 / 2) = π / 6 := by
      rw [← sin_pi_div_six]; exact arcsin_sin (by linarith [pi_pos]) (by linarith [pi_pos])
    rw [← h6]; exact arcsin_le_arcsin h1
  have hsx : sin y = x := sin_arcsin (by linarith) (by linarith)
  set t := y / (π / 6) with ht
  have hpi : 0 < π / 6 := by linarith [pi_pos]
  have ht0 : 0 ≤ t := div_nonneg hy0 hpi.le
  have ht1 : t ≤ 1 := (div_le_one hpi).2 hy6
  have hc := strictConcaveOn_sin_Icc.concaveOn.2 (x := π / 6) (y := 0)
    ⟨hpi.le, by linarith [pi_pos]⟩ ⟨le_rfl, pi_pos.le⟩ ht0 (sub_nonneg.2 ht1) (by ring)
  simp only [smul_eq_mul, sin_zero, mul_zero, add_zero, sin_pi_div_six] at hc
  have hty : t * (π / 6) = y := by rw [ht]; field_simp
  rw [hty, hsx] at hc
  -- hc : t * (1/2) ≤ x, so y = t π/6 ≤ π x / 3
  have : y = t * (π / 6) := hty.symm
  nlinarith [pi_pos]

/-- The offset `h = arcsin(2Δ)/2` of the best arm's angle satisfies `Δ ≤ h ≤ 1.05 Δ`. -/
theorem offset_bounds {Δ : ℝ} (h0 : 0 ≤ Δ) (h1 : Δ ≤ 1 / 4) :
    Δ ≤ arcsin (2 * Δ) / 2 ∧ arcsin (2 * Δ) / 2 ≤ 1.05 * Δ := by
  constructor
  · have := le_arcsin_self (x := 2 * Δ) (by linarith) (by linarith); linarith
  · have := arcsin_le_pi_div_three_mul (x := 2 * Δ) (by linarith) (by linarith)
    nlinarith [pi_lt_d2]

/-- On the background angles `θ ∈ [π/6, π/4]`, `sin 2θ ≥ √3/2`, so the density change from `p` to
`θ` costs at most this factor. -/
theorem sin_two_mul_ge {θ : ℝ} (h0 : π / 6 ≤ θ) (h1 : θ ≤ π / 4) : √3 / 2 ≤ sin (2 * θ) := by
  rw [← sin_pi_div_three]
  exact sin_le_sin_of_le_of_le_pi_div_two (by linarith [pi_pos]) (by linarith) (by linarith)

/-- `10/(2√3) ≤ 3`: an average of at most `10/n` gives an integral over `A` of at most `3/n`. -/
theorem avg_to_integral {n : ℝ} (hn : 0 < n) : 10 / n / (2 * √3) ≤ 3 / n := by
  have h3 : (5 / 3 : ℝ) ≤ √3 := by
    rw [show (5 / 3 : ℝ) = √((5 / 3) ^ 2) by rw [sqrt_sq (by norm_num)]]
    exact sqrt_le_sqrt (by norm_num)
  rw [div_div, div_le_div_iff₀ (by positivity) hn]
  nlinarith

/-- Lemma 2 of the README, scalar part: if `(M/2) min(M/(2D), λ/2) ≤ 3/n`, then
`M ≤ max(√(12D/n), 12/(λn))`. -/
theorem pointwise_bound {M D n l : ℝ} (hM : 0 ≤ M) (hD : 0 < D) (hn : 0 < n) (hl : 0 < l)
    (h : M / 2 * min (M / (2 * D)) (l / 2) ≤ 3 / n) :
    M ≤ max (√(12 * D / n)) (12 / (l * n)) := by
  rcases le_total (M / (2 * D)) (l / 2) with hmin | hmin
  · rw [min_eq_left hmin] at h
    refine le_max_of_le_left (Real.le_sqrt_of_sq_le ?_)
    rw [le_div_iff₀ hn]
    have : M / 2 * (M / (2 * D)) = M ^ 2 / (4 * D) := by field_simp; ring
    rw [this, div_le_div_iff₀ (by positivity) hn] at h
    nlinarith
  · rw [min_eq_right hmin] at h
    refine le_max_of_le_right ?_
    rw [le_div_iff₀ (by positivity)]
    rw [le_div_iff₀ hn] at h
    nlinarith

/-- With `λ = π/12`, `12/(λn) ≤ 46/n`. -/
theorem twelve_div_arc {n : ℝ} (hn : 0 < n) : 12 / (π / 12 * n) ≤ 46 / n := by
  rw [div_le_div_iff₀ (by positivity) hn]
  nlinarith [pi_gt_d2]

/-- Lemma 1 of the README (counting). If the averages `a i ≥ 0` sum to at most 1 and the success
values `b i ≤ 1` sum to at least `0.98 n`, at least `0.7 n` arms have `a i ≤ 10/n` and
`b i ≥ 0.9`. -/
theorem good_arms {n : ℕ} (hn : 0 < n) (a b : Fin n → ℝ) (ha : ∀ i, 0 ≤ a i)
    (hsa : ∑ i, a i ≤ 1) (hb : ∀ i, b i ≤ 1) (hsb : 0.98 * (n : ℝ) ≤ ∑ i, b i) :
    0.7 * (n : ℝ) ≤ ((Finset.univ.filter fun i => a i ≤ 10 / n ∧ 0.9 ≤ b i).card : ℝ) := by
  classical
  have hnr : (0 : ℝ) < n := by exact_mod_cast hn
  set Sa := Finset.univ.filter fun i : Fin n => 10 / (n : ℝ) < a i
  set Sb := Finset.univ.filter fun i : Fin n => b i < 0.9
  -- arms with a large average
  have hA : (Sa.card : ℝ) * (10 / n) ≤ 1 := by
    calc (Sa.card : ℝ) * (10 / n) = ∑ i ∈ Sa, (10 / (n : ℝ)) := by simp
      _ ≤ ∑ i ∈ Sa, a i := Finset.sum_le_sum fun i hi => (Finset.mem_filter.1 hi).2.le
      _ ≤ ∑ i, a i := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
            (fun i _ _ => ha i)
      _ ≤ 1 := hsa
  have hA' : (Sa.card : ℝ) ≤ n / 10 := by
    rw [mul_div_assoc', div_le_one hnr] at hA; linarith
  -- arms with a small success value
  have hB : ∑ i, b i ≤ n - 0.1 * Sb.card := by
    have hsplit : ∑ i ∈ Sb, b i + ∑ i ∈ Finset.univ.filter (fun i => ¬ b i < 0.9), b i =
        ∑ i, b i := Finset.sum_filter_add_sum_filter_not Finset.univ (fun i => b i < 0.9) b
    have h1 : ∑ i ∈ Sb, b i ≤ 0.9 * Sb.card := by
      calc ∑ i ∈ Sb, b i ≤ ∑ i ∈ Sb, (0.9 : ℝ) :=
            Finset.sum_le_sum fun i hi => (Finset.mem_filter.1 hi).2.le
        _ = 0.9 * Sb.card := by simp [mul_comm]
    have h2 : ∑ i ∈ Finset.univ.filter (fun i => ¬ b i < 0.9), b i ≤
        ((Finset.univ.filter (fun i : Fin n => ¬ b i < 0.9)).card : ℝ) := by
      calc _ ≤ ∑ i ∈ Finset.univ.filter (fun i => ¬ b i < 0.9), (1 : ℝ) :=
            Finset.sum_le_sum fun i _ => hb i
        _ = _ := by simp
    have hc : Sb.card + (Finset.univ.filter (fun i : Fin n => ¬ b i < 0.9)).card = n := by
      simpa using Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin n)))
        (fun i : Fin n => b i < 0.9)
    have hc' : ((Finset.univ.filter (fun i : Fin n => ¬ b i < 0.9)).card : ℝ) =
        n - Sb.card := by
      rw [eq_sub_iff_add_eq, add_comm]; exact_mod_cast hc
    linarith
  have hB' : (Sb.card : ℝ) ≤ 0.2 * n := by linarith
  -- the good arms are the complement of the union
  have hsub : Finset.univ \ (Sa ∪ Sb) ⊆
      Finset.univ.filter fun i => a i ≤ 10 / n ∧ 0.9 ≤ b i := by
    intro i hi
    simp only [Finset.mem_sdiff, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
      not_or, not_lt, Sa, Sb] at hi ⊢
    exact hi
  have hcard := Finset.card_le_card hsub
  have hunion := Finset.card_union_le Sa Sb
  have hsd : (Finset.univ \ (Sa ∪ Sb)).card = n - (Sa ∪ Sb).card := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin]
  have hle : (Sa ∪ Sb).card ≤ n := by
    simpa using Finset.card_le_univ (Sa ∪ Sb)
  have : (n : ℝ) - (Sa.card + Sb.card) ≤
      ((Finset.univ.filter fun i => a i ≤ 10 / n ∧ 0.9 ≤ b i).card : ℝ) := by
    have h1 : ((n - (Sa ∪ Sb).card : ℕ) : ℝ) = n - (Sa ∪ Sb).card := by
      rw [Nat.cast_sub hle]
    have h2 : ((Sa ∪ Sb).card : ℝ) ≤ Sa.card + Sb.card := by exact_mod_cast hunion
    have h3 : (((Finset.univ \ (Sa ∪ Sb)).card : ℕ) : ℝ) ≤
        ((Finset.univ.filter fun i => a i ≤ 10 / n ∧ 0.9 ≤ b i).card : ℝ) := by
      exact_mod_cast hcard
    rw [hsd, h1] at h3
    linarith
  linarith

/-- Step 4: the key inequality `log 0.9 ≤ 4Dh − c₀ L` gives `D ≥ (c₀ L − log(1/0.9))/(4h)`. -/
theorem degree_of_key {D h c0 L : ℝ} (hh : 0 < h)
    (key : Real.log 0.9 ≤ 4 * D * h - c0 * L) :
    (c0 * L - Real.log (1 / 0.9)) / (4 * h) ≤ D := by
  rw [div_le_iff₀ (by positivity)]
  have : Real.log (1 / 0.9) = - Real.log 0.9 := by
    rw [one_div, Real.log_inv]
  rw [this]; linarith

/-- Step 4: if `0 < M ≤ √(12D/n)` and `D ≤ n^(1-η)`, then `log(1/M) ≥ (η/2) log n − log 12 / 2`. -/
theorem log_inv_bound {M D n η : ℝ} (hn : 1 ≤ n) (hM : 0 < M) (hD : 0 ≤ D)
    (hDn : D ≤ n ^ (1 - η)) (hMb : M ≤ √(12 * D / n)) :
    η / 2 * Real.log n - Real.log 12 / 2 ≤ Real.log (1 / M) := by
  have hn0 : 0 < n := by linarith
  have hsq : M ^ 2 ≤ 12 * n ^ (-η) := by
    have h1 : M ^ 2 ≤ 12 * D / n := by
      calc M ^ 2 ≤ (√(12 * D / n)) ^ 2 := pow_le_pow_left₀ hM.le hMb 2
        _ = 12 * D / n := Real.sq_sqrt (by positivity)
    have h2 : 12 * D / n ≤ 12 * n ^ (1 - η) / n := by gcongr
    have h3 : n ^ (1 - η) / n = n ^ (-η) := by
      rw [Real.rpow_sub hn0, Real.rpow_one]; field_simp
      rw [Real.rpow_neg hn0.le]; field_simp
    calc M ^ 2 ≤ 12 * n ^ (1 - η) / n := h1.trans h2
      _ = 12 * n ^ (-η) := by rw [mul_div_assoc, h3]
  have hlog := Real.log_le_log (by positivity) hsq
  rw [Real.log_pow, Real.log_mul (by norm_num) (by positivity), Real.log_rpow hn0] at hlog
  rw [one_div, Real.log_inv]
  push_cast at hlog
  linarith

/-! ### Content -/

/-- The hypotheses of `good_arms` can hold: one arm with average 1 and success 1. -/
theorem good_arms_content :
    ∃ (a b : Fin 1 → ℝ), (∀ i, 0 ≤ a i) ∧ ∑ i, a i ≤ 1 ∧ (∀ i, b i ≤ 1) ∧
      0.98 * ((1 : ℕ) : ℝ) ≤ ∑ i, b i :=
  ⟨fun _ => 1, fun _ => 1, fun _ => zero_le_one, by simp, fun _ => le_rfl, by norm_num⟩

/-- The hypotheses of `pointwise_bound` can hold with `M > 0` and its conclusion is attained:
`M = √(12D/n)` with `D = n = 1`, `λ = 1`. -/
theorem pointwise_bound_content :
    (√12 : ℝ) / 2 * min (√12 / 2) (1 / 2) ≤ 3 / 1 ∧ (0 : ℝ) < √12 := by
  constructor
  · have h12 : (√12 : ℝ) ≤ 4 := by
      rw [show (4 : ℝ) = √(4 ^ 2) by rw [Real.sqrt_sq (by norm_num)]]
      exact Real.sqrt_le_sqrt (by norm_num)
    have : min (√12 / 2 : ℝ) (1 / 2) ≤ 1 / 2 := min_le_right _ _
    have h0 : (0 : ℝ) ≤ √12 / 2 := by positivity
    nlinarith
  · positivity

/-- The bound of `offset_bounds` is not trivial: at `Δ = 1/4` the offset is `π/12`, which lies
strictly between `Δ` and `1.05 Δ`. -/
theorem offset_content : Real.arcsin (2 * (1 / 4 : ℝ)) / 2 = π / 12 := by
  have : Real.arcsin (1 / 2 : ℝ) = π / 6 := by
    rw [← sin_pi_div_six]; exact arcsin_sin (by linarith [pi_pos]) (by linarith [pi_pos])
  rw [show 2 * (1 / 4 : ℝ) = 1 / 2 by norm_num, this]; ring

end BestArmOne
