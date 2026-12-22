import WildQuery.Upper

/-!
# The real-number form of the bounds of Theorem 1
-/

namespace WildQuery

open QueryModel QueryModel.Prog
open scoped ENNReal

theorem sq_le_two_sqrt {a : ℕ} (ha : 1 ≤ a) : (sq a : ℝ) ≤ 2 * Real.sqrt a := by
  unfold sq
  have h1 : (Nat.sqrt a : ℝ) ≤ Real.sqrt a := Real.nat_sqrt_le_real_sqrt
  have h2 : (1 : ℝ) ≤ Real.sqrt a := by
    rw [Real.le_sqrt (by norm_num) (by positivity)]
    have : (1 : ℝ) ≤ a := by exact_mod_cast ha
    nlinarith
  push_cast
  linarith

theorem one_le_sqrt_nat {a : ℕ} (ha : 1 ≤ a) : (1 : ℝ) ≤ Real.sqrt a := by
  rw [Real.le_sqrt (by norm_num) (by positivity)]
  have : (1 : ℝ) ≤ a := by exact_mod_cast ha
  nlinarith

/-- `ℓ ≤ 7 w`. -/
theorem le_seven_w (ℓ : ℕ) : ℓ ≤ 7 * wBlk ℓ := by
  unfold wBlk
  rcases Nat.lt_or_ge (ℓ / 4) 1 with h | h
  · rw [max_eq_left (by omega)]; omega
  · rw [max_eq_right h]; omega

theorem numBlocks_real {m n ℓ : ℕ} (hℓ : 1 ≤ ℓ) :
    (numBlocks m n ℓ : ℝ) ≤ 7 * (1 + ((n - m : ℕ) : ℝ) / ℓ) := by
  obtain ⟨hw1, -, -⟩ := wBlk_facts ℓ hℓ
  have hw : (0 : ℝ) < wBlk ℓ := by exact_mod_cast hw1
  have hl : (0 : ℝ) < ℓ := by exact_mod_cast hℓ
  have h7 : (ℓ : ℝ) ≤ 7 * wBlk ℓ := by exact_mod_cast le_seven_w ℓ
  unfold numBlocks
  push_cast
  have h1 : (((n - m) / wBlk ℓ : ℕ) : ℝ) ≤ ((n - m : ℕ) : ℝ) / wBlk ℓ := Nat.cast_div_le
  have h2 : ((n - m : ℕ) : ℝ) / wBlk ℓ ≤ 7 * (((n - m : ℕ) : ℝ) / ℓ) := by
    rw [div_le_iff₀ hw]
    have : (0 : ℝ) ≤ ((n - m : ℕ) : ℝ) := Nat.cast_nonneg _
    have h3 : ((n - m : ℕ) : ℝ) / ℓ * ℓ = ((n - m : ℕ) : ℝ) := div_mul_cancel₀ _ hl.ne'
    have h4 : 0 ≤ ((n - m : ℕ) : ℝ) / ℓ := by positivity
    nlinarith
  linarith

/-- **The cost bound of Theorem 1.** -/
theorem bound_real (C k m n ℓ : ℕ) (hC : 1 ≤ C) (hm : 1 ≤ m) (hℓ : 1 ≤ ℓ) :
    ((C * sq (numBlocks m n ℓ) * (4 * (C * sq m) + C * sq (2 * (k + 1)) * sq m) +
        (4 * (C * sq m) + C * sq (2 * (k + 1)) * sq m) : ℕ) : ℝ) ≤
      100 * (C : ℝ) ^ 2 * Real.sqrt (((k : ℝ) + 1) * m * (1 + ((n - m : ℕ) : ℝ) / ℓ)) := by
  set g : ℝ := 1 + ((n - m : ℕ) : ℝ) / ℓ with hg
  have hg1 : 1 ≤ g := by
    have : (0 : ℝ) ≤ ((n - m : ℕ) : ℝ) / ℓ := by positivity
    linarith
  set u := Real.sqrt m with hu
  set v := Real.sqrt ((k : ℝ) + 1) with hv
  set z := Real.sqrt g with hz
  have hu1 : 1 ≤ u := one_le_sqrt_nat hm
  have hv1 : 1 ≤ v := by
    rw [hv, Real.le_sqrt (by norm_num) (by positivity)]
    have : (0 : ℝ) ≤ k := Nat.cast_nonneg _
    nlinarith
  have hz1 : 1 ≤ z := by
    rw [hz, Real.le_sqrt (by norm_num) (by positivity)]; nlinarith
  have hc : (1 : ℝ) ≤ C := by exact_mod_cast hC
  have h1 : (sq m : ℝ) ≤ 2 * u := sq_le_two_sqrt hm
  have h2 : (sq (2 * (k + 1)) : ℝ) ≤ 3 * v := by
    have := sq_le_two_sqrt (a := 2 * (k + 1)) (by omega)
    have e : Real.sqrt ((2 * (k + 1) : ℕ) : ℝ) = Real.sqrt 2 * v := by
      rw [hv, ← Real.sqrt_mul (by norm_num)]
      congr 1; push_cast; ring
    rw [e] at this
    have : Real.sqrt 2 ≤ 3 / 2 := by
      rw [Real.sqrt_le_left (by norm_num)]; norm_num
    nlinarith
  have h3 : (sq (numBlocks m n ℓ) : ℝ) ≤ 6 * z := by
    have := sq_le_two_sqrt (a := numBlocks m n ℓ) (Nat.le_add_left 1 _)
    have hK := numBlocks_real (m := m) (n := n) hℓ
    have : Real.sqrt (numBlocks m n ℓ : ℝ) ≤ 3 * z := by
      rw [Real.sqrt_le_left (by positivity)]
      have : z ^ 2 = g := Real.sq_sqrt (by linarith)
      nlinarith
    linarith
  have hsqm0 : (0 : ℝ) ≤ sq m := Nat.cast_nonneg _
  have hsqk0 : (0 : ℝ) ≤ sq (2 * (k + 1)) := Nat.cast_nonneg _
  have hT : ((4 * (C * sq m) + C * sq (2 * (k + 1)) * sq m : ℕ) : ℝ) ≤ 14 * C * (u * v) := by
    push_cast
    have e1 : (C : ℝ) * sq (2 * (k + 1)) * sq m ≤ C * (3 * v) * (2 * u) := by
      apply mul_le_mul (mul_le_mul_of_nonneg_left h2 (by linarith)) h1 hsqm0 (by positivity)
    have a1 : (C : ℝ) * sq m ≤ C * (2 * u) := mul_le_mul_of_nonneg_left h1 (by linarith)
    have a2 : (C : ℝ) * (2 * u) ≤ C * (2 * u) * v := le_mul_of_one_le_right (by positivity) hv1
    nlinarith
  have hT0 : (0 : ℝ) ≤ ((4 * (C * sq m) + C * sq (2 * (k + 1)) * sq m : ℕ) : ℝ) := Nat.cast_nonneg _
  have hs : Real.sqrt (((k : ℝ) + 1) * m * g) = v * u * z := by
    rw [Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity)]
  rw [hs]
  push_cast at hT hT0 ⊢
  have hK0 : (0 : ℝ) ≤ sq (numBlocks m n ℓ) := Nat.cast_nonneg _
  calc (C : ℝ) * sq (numBlocks m n ℓ) * (4 * (C * sq m) + C * sq (2 * (k + 1)) * sq m) +
        (4 * (C * sq m) + C * sq (2 * (k + 1)) * sq m)
      = (C * sq (numBlocks m n ℓ) + 1) * (4 * (C * sq m) + C * sq (2 * (k + 1)) * sq m) := by ring
    _ ≤ (7 * C * z) * (14 * C * (u * v)) := by
        apply mul_le_mul _ hT hT0 (by positivity)
        have := mul_le_mul_of_nonneg_left h3 (by linarith : (0 : ℝ) ≤ C)
        nlinarith
    _ ≤ 100 * (C : ℝ) ^ 2 * (v * u * z) := by
        have : 0 ≤ (C : ℝ) ^ 2 * (v * u * z) := by positivity
        nlinarith

end WildQuery
