import Targets.Common
import Units.T18Bridge

/-!
# Lower bound for the cost ratio at `p = 200`

For every split of `p = 200`, the ratio `4^L / packP` exceeds `201^4 (5.3^2)^200`.  Four reference
values of `κ` cover the range `0 ≤ k ≤ 400` of `k = p1 + 2 p2`.
-/

open Real

namespace T18

lemma exp_nat_le (m : ℕ) : exp (m : ℝ) ≤ (2.7182818286 : ℝ) ^ m := by
  have := Real.exp_one_lt_d9
  rw [← Real.exp_one_pow]
  exact pow_le_pow_left₀ (Real.exp_pos 1).le this.le m

lemma node_aux (a b c : ℕ) (hp : a + b + c = 200) (α β γ κ Λ : ℝ) (m : ℕ)
    (hα : 0 < α) (hβ : 0 < β) (hγ : 0 < γ) (hκ0 : 0 < κ) (hκ1 : κ < 1) (hs : α + β + γ = 1)
    (hΛ : 0 < Λ) (hA : Λ ≤ cA α κ) (hB : Λ ≤ cB β κ) (hC : Λ ≤ cC γ κ)
    (hχ : ((b + 2 * c : ℕ) : ℝ) * (((b + 2 * c : ℕ) : ℝ) / (4 * ((200 : ℕ) : ℝ) * κ) - 1) +
      ((4 * a + 3 * b + 2 * c : ℕ) : ℝ) * (((4 * a + 3 * b + 2 * c : ℕ) : ℝ) /
        (4 * ((200 : ℕ) : ℝ) * (1 - κ)) - 1) ≤ m)
    (hnum : (2.7182818286 : ℝ) ^ m * 801 * (201 ^ 4 * ((5.3 : ℝ) ^ 2) ^ 200) < Λ ^ 200) :
    ¬ ((4 : ℝ) ^ (4 * a + 3 * b + 2 * c) / Targets.packP 4 200 a b c ≤
      (((200 : ℕ) : ℝ) + 1) ^ 4 * ((5.3 : ℝ) ^ 2) ^ 200) := by
  intro hle
  have hl := ratio_lower a b c 200 (b + 2 * c) (4 * a + 3 * b + 2 * c) hp.symm rfl rfl (by norm_num)
    α β γ κ hα hβ hγ hκ0 hκ1 hs
  have hA0 : 0 ≤ cA α κ := hΛ.le.trans hA
  have hB0 : 0 ≤ cB β κ := hΛ.le.trans hB
  have hC0 : 0 ≤ cC γ κ := hΛ.le.trans hC
  have h1 : Λ ^ 200 ≤ cA α κ ^ a * cB β κ ^ b * cC γ κ ^ c := by
    have hA' : Λ ^ a ≤ cA α κ ^ a := pow_le_pow_left₀ hΛ.le hA a
    have hB' : Λ ^ b ≤ cB β κ ^ b := pow_le_pow_left₀ hΛ.le hB b
    have hC' : Λ ^ c ≤ cC γ κ ^ c := pow_le_pow_left₀ hΛ.le hC c
    calc Λ ^ 200 = Λ ^ a * Λ ^ b * Λ ^ c := by rw [← hp, pow_add, pow_add]
      _ ≤ _ := mul_le_mul (mul_le_mul hA' hB' (pow_pos hΛ b).le (pow_nonneg hA0 a))
          hC' (pow_pos hΛ c).le (mul_nonneg (pow_nonneg hA0 a) (pow_nonneg hB0 b))
  have hexp := (Real.exp_le_exp.2 hχ).trans (exp_nat_le m)
  have h200 : ((200 : ℕ) : ℝ) = 200 := by norm_num
  rw [h200] at hl hle hexp
  have hQ : (4 : ℝ) ^ (4 * a + 3 * b + 2 * c) / Targets.packP 4 200 a b c ≤
      201 ^ 4 * ((5.3 : ℝ) ^ 2) ^ 200 := by
    have : ((200 : ℝ) + 1) = 201 := by norm_num
    rw [this] at hle; exact hle
  set Q := (4 : ℝ) ^ (4 * a + 3 * b + 2 * c) / Targets.packP 4 200 a b c with hQdef
  set E := exp (((b + 2 * c : ℕ) : ℝ) * (((b + 2 * c : ℕ) : ℝ) / (4 * (200 : ℝ) * κ) - 1) +
      ((4 * a + 3 * b + 2 * c : ℕ) : ℝ) * (((4 * a + 3 * b + 2 * c : ℕ) : ℝ) /
        (4 * (200 : ℝ) * (1 - κ)) - 1)) with hEdef
  have hQ0 : 0 ≤ Q := by
    rw [hQdef]
    have := ratio_upper a b c 200 (b + 2 * c) (4 * a + 3 * b + 2 * c) hp.symm rfl rfl (by norm_num)
      α β γ κ hα hβ hγ hκ0 hκ1
    exact div_nonneg (by positivity) this.1.le
  have hE0 : 0 ≤ E := (Real.exp_pos _).le
  have h2 : Λ ^ 200 ≤ E * ((4 * 200 + 1) * Q) := h1.trans hl
  have h3 : E * ((4 * 200 + 1) * Q) ≤ (2.7182818286 : ℝ) ^ m * (801 * (201 ^ 4 * ((5.3 : ℝ) ^ 2) ^ 200)) := by
    have h4 : (4 * 200 + 1 : ℝ) * Q ≤ 801 * (201 ^ 4 * ((5.3 : ℝ) ^ 2) ^ 200) := by
      have := mul_le_mul_of_nonneg_left hQ (by norm_num : (0 : ℝ) ≤ 4 * 200 + 1)
      linarith
    exact mul_le_mul hexp h4 (by positivity) (by positivity)
  linarith [h2, h3, hnum]


lemma chi_node1 (k L : ℝ) (h : k + L = 800) (h0 : 0 ≤ k) (h1 : k ≤ 190) :
    k * (k / (4 * ((200 : ℕ) : ℝ) * (1/10 : ℝ)) - 1) +
      L * (L / (4 * ((200 : ℕ) : ℝ) * (1 - (1/10 : ℝ))) - 1) ≤ ((169 : ℕ) : ℝ) := by
  have hL : L = 800 - k := by linarith
  subst hL
  norm_num
  nlinarith [mul_nonneg (sub_nonneg.2 h0) (sub_nonneg.2 h1)]

lemma node1 (a b c : ℕ) (hp : a + b + c = 200) (h0 : 0 ≤ ((b + 2 * c : ℕ) : ℝ))
    (h1 : ((b + 2 * c : ℕ) : ℝ) ≤ 190) :
    ¬ ((4 : ℝ) ^ (4 * a + 3 * b + 2 * c) / Targets.packP 4 200 a b c ≤
      (((200 : ℕ) : ℝ) + 1) ^ 4 * ((5.3 : ℝ) ^ 2) ^ 200) := by
  refine node_aux a b c hp (25234/100000 : ℝ) (4486/10000 : ℝ) (29906/100000 : ℝ) (1/10 : ℝ) (98 : ℝ) 169
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by unfold cA; norm_num) (by unfold cB; norm_num) (by unfold cC; norm_num) ?_ ?_
  · apply chi_node1 _ _ _ h0 h1
    have : 4 * a + 3 * b + 2 * c + (b + 2 * c) = 800 := by omega
    have := congrArg (fun x : ℕ => (x : ℝ)) this
    push_cast at this ⊢
    linarith
  · norm_num

lemma chi_node2 (k L : ℝ) (h : k + L = 800) (h0 : 190 ≤ k) (h1 : k ≤ 310) :
    k * (k / (4 * ((200 : ℕ) : ℝ) * (3/10 : ℝ)) - 1) +
      L * (L / (4 * ((200 : ℕ) : ℝ) * (1 - (3/10 : ℝ))) - 1) ≤ ((30 : ℕ) : ℝ) := by
  have hL : L = 800 - k := by linarith
  subst hL
  norm_num
  nlinarith [mul_nonneg (sub_nonneg.2 h0) (sub_nonneg.2 h1)]

lemma node2 (a b c : ℕ) (hp : a + b + c = 200) (h0 : 190 ≤ ((b + 2 * c : ℕ) : ℝ))
    (h1 : ((b + 2 * c : ℕ) : ℝ) ≤ 310) :
    ¬ ((4 : ℝ) ^ (4 * a + 3 * b + 2 * c) / Targets.packP 4 200 a b c ≤
      (((200 : ℕ) : ℝ) + 1) ^ 4 * ((5.3 : ℝ) ^ 2) ^ 200) := by
  refine node_aux a b c hp (3923/100000 : ℝ) (26902/100000 : ℝ) (69175/100000 : ℝ) (3/10 : ℝ) (41.8 : ℝ) 30
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by unfold cA; norm_num) (by unfold cB; norm_num) (by unfold cC; norm_num) ?_ ?_
  · apply chi_node2 _ _ _ h0 h1
    have : 4 * a + 3 * b + 2 * c + (b + 2 * c) = 800 := by omega
    have := congrArg (fun x : ℕ => (x : ℝ)) this
    push_cast at this ⊢
    linarith
  · norm_num

lemma chi_node3 (k L : ℝ) (h : k + L = 800) (h0 : 310 ≤ k) (h1 : k ≤ 350) :
    k * (k / (4 * ((200 : ℕ) : ℝ) * (41/100 : ℝ)) - 1) +
      L * (L / (4 * ((200 : ℕ) : ℝ) * (1 - (41/100 : ℝ))) - 1) ≤ ((3 : ℕ) : ℝ) := by
  have hL : L = 800 - k := by linarith
  subst hL
  norm_num
  nlinarith [mul_nonneg (sub_nonneg.2 h0) (sub_nonneg.2 h1)]

lemma node3 (a b c : ℕ) (hp : a + b + c = 200) (h0 : 310 ≤ ((b + 2 * c : ℕ) : ℝ))
    (h1 : ((b + 2 * c : ℕ) : ℝ) ≤ 350) :
    ¬ ((4 : ℝ) ^ (4 * a + 3 * b + 2 * c) / Targets.packP 4 200 a b c ≤
      (((200 : ℕ) : ℝ) + 1) ^ 4 * ((5.3 : ℝ) ^ 2) ^ 200) := by
  refine node_aux a b c hp (171/10000 : ℝ) (19013/100000 : ℝ) (79277/100000 : ℝ) (41/100 : ℝ) (36.1 : ℝ) 3
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by unfold cA; norm_num) (by unfold cB; norm_num) (by unfold cC; norm_num) ?_ ?_
  · apply chi_node3 _ _ _ h0 h1
    have : 4 * a + 3 * b + 2 * c + (b + 2 * c) = 800 := by omega
    have := congrArg (fun x : ℕ => (x : ℝ)) this
    push_cast at this ⊢
    linarith
  · norm_num

lemma chi_node4 (k L : ℝ) (h : k + L = 800) (h0 : 350 ≤ k) (h1 : k ≤ 400) :
    k * (k / (4 * ((200 : ℕ) : ℝ) * (46/100 : ℝ)) - 1) +
      L * (L / (4 * ((200 : ℕ) : ℝ) * (1 - (46/100 : ℝ))) - 1) ≤ ((6 : ℕ) : ℝ) := by
  have hL : L = 800 - k := by linarith
  subst hL
  norm_num
  nlinarith [mul_nonneg (sub_nonneg.2 h0) (sub_nonneg.2 h1)]

lemma node4 (a b c : ℕ) (hp : a + b + c = 200) (h0 : 350 ≤ ((b + 2 * c : ℕ) : ℝ))
    (h1 : ((b + 2 * c : ℕ) : ℝ) ≤ 400) :
    ¬ ((4 : ℝ) ^ (4 * a + 3 * b + 2 * c) / Targets.packP 4 200 a b c ≤
      (((200 : ℕ) : ℝ) + 1) ^ 4 * ((5.3 : ℝ) ^ 2) ^ 200) := by
  refine node_aux a b c hp (1186/100000 : ℝ) (1617/10000 : ℝ) (82644/100000 : ℝ) (46/100 : ℝ) (35.7 : ℝ) 6
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by unfold cA; norm_num) (by unfold cB; norm_num) (by unfold cC; norm_num) ?_ ?_
  · apply chi_node4 _ _ _ h0 h1
    have : 4 * a + 3 * b + 2 * c + (b + 2 * c) = 800 := by omega
    have := congrArg (fun x : ℕ => (x : ℝ)) this
    push_cast at this ⊢
    linarith
  · norm_num

end T18
