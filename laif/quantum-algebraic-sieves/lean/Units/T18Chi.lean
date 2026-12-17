import Mathlib

/-!
# Rounding error in the exponent

For shares `α = 0.01255`, `β = 0.16584`, `γ = 0.82161` and a split `(a, b, c)` of `p`
obtained by rounding `p α` and `p β` down, the quantity
`χ = a (a / (p α) - 1) + b (b / (p β) - 1) + c (c / (p γ) - 1)` satisfies `exp χ ≤ (p + 1)^2`.
-/

open Real

namespace T18

lemma chi_eq (P a b c α β γ : ℝ) (hP : 0 < P) (hα : 0 < α) (hβ : 0 < β) (hγ : 0 < γ)
    (hs : α + β + γ = 1) (habc : a + b + c = P) :
    a * (a / (P * α) - 1) + b * (b / (P * β) - 1) + c * (c / (P * γ) - 1) =
      (P * α - a) ^ 2 / (P * α) + (P * β - b) ^ 2 / (P * β) +
        ((P * α - a) + (P * β - b)) ^ 2 / (P * γ) := by
  have hc : c = P - a - b := by linarith
  have hγ' : γ = 1 - α - β := by linarith
  subst hc
  rw [hγ']
  have h3 : 1 - α - β ≠ 0 := by rw [← hγ']; exact hγ.ne'
  field_simp
  ring

lemma chi_bound (p a b c : ℕ) (hp : 1 ≤ p) (hc : a + b + c = p)
    (ha1 : (a : ℝ) ≤ p * (1255 / 100000)) (ha2 : (p : ℝ) * (1255 / 100000) < a + 1)
    (hb1 : (b : ℝ) ≤ p * (16584 / 100000)) (hb2 : (p : ℝ) * (16584 / 100000) < b + 1) :
    exp ((a : ℝ) * (a / (p * (1255 / 100000)) - 1) + b * (b / (p * (16584 / 100000)) - 1) +
      c * (c / (p * (82161 / 100000)) - 1)) ≤ ((p : ℝ) + 1) ^ 2 := by
  have hP : (1 : ℝ) ≤ p := by exact_mod_cast hp
  have habc : (a : ℝ) + b + c = p := by exact_mod_cast hc
  rw [chi_eq (p : ℝ) a b c (1255 / 100000) (16584 / 100000) (82161 / 100000) (by positivity)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) habc]
  generalize hPdef : (p : ℝ) = P at *
  obtain ⟨da, hda⟩ : ∃ d : ℝ, d = P * (1255 / 100000) - a := ⟨_, rfl⟩
  obtain ⟨db, hdb⟩ : ∃ d : ℝ, d = P * (16584 / 100000) - b := ⟨_, rfl⟩
  rw [← hda, ← hdb]
  have hda0 : 0 ≤ da := by rw [hda]; linarith
  have hdb0 : 0 ≤ db := by rw [hdb]; linarith
  have hda1 : da ≤ 1 := by rw [hda]; linarith
  have hdb1 : db ≤ 1 := by rw [hdb]; linarith
  have ha0 : (0 : ℝ) ≤ a := by positivity
  have hb0 : (0 : ℝ) ≤ b := by positivity
  have hdaP : da ≤ P * (1255 / 100000) := by rw [hda]; linarith
  have hdbP : db ≤ P * (16584 / 100000) := by rw [hdb]; linarith
  have hpa : 0 < P * (1255 / 100000) := by positivity
  have hpb : 0 < P * (16584 / 100000) := by positivity
  have hpc : 0 < P * (82161 / 100000) := by positivity
  have t1 : da ^ 2 / (P * (1255 / 100000)) ≤ min 1 (P * (1255 / 100000)) := by
    rw [div_le_iff₀ hpa]
    rcases le_total 1 (P * (1255 / 100000)) with h | h
    · rw [min_eq_left h]; nlinarith
    · rw [min_eq_right h]; nlinarith
  have t2 : db ^ 2 / (P * (16584 / 100000)) ≤ min 1 (P * (16584 / 100000)) := by
    rw [div_le_iff₀ hpb]
    rcases le_total 1 (P * (16584 / 100000)) with h | h
    · rw [min_eq_left h]; nlinarith
    · rw [min_eq_right h]; nlinarith
  by_cases h7 : 7 ≤ p
  · have hP7 : (7 : ℝ) ≤ P := by rw [← hPdef]; exact_mod_cast h7
    have t3 : (da + db) ^ 2 / (P * (82161 / 100000)) ≤ 1 := by
      rw [div_le_iff₀ hpc]
      have h4 : (da + db) ^ 2 ≤ 2 ^ 2 := pow_le_pow_left₀ (by linarith) (by linarith) 2
      have h5 : (2 : ℝ) ^ 2 ≤ P * (82161 / 100000) * 1 := by norm_num; linarith
      linarith
    have h1 : da ^ 2 / (P * (1255 / 100000)) ≤ 1 := t1.trans (min_le_left _ _)
    have h2 : db ^ 2 / (P * (16584 / 100000)) ≤ 1 := t2.trans (min_le_left _ _)
    have hexp : exp 3 ≤ 64 := by
      have := Real.exp_one_lt_d9
      have h3 : exp 3 = exp 1 ^ 3 := by rw [← Real.exp_nat_mul]; norm_num
      rw [h3]
      have h0 := Real.exp_pos 1
      calc exp 1 ^ 3 ≤ (2.7182818286 : ℝ) ^ 3 := pow_le_pow_left₀ h0.le this.le 3
        _ ≤ 64 := by norm_num
    calc _ ≤ exp 3 := Real.exp_le_exp.2 (by linarith)
      _ ≤ 64 := hexp
      _ ≤ (P + 1) ^ 2 := by nlinarith
  · rw [not_le] at h7
    have hp6 : p ≤ 6 := by omega
    have t3 : (da + db) ^ 2 / (P * (82161 / 100000)) ≤ P * (18139 / 100000) ^ 2 / (82161 / 100000) := by
      rw [div_le_iff₀ hpc]
      have hs : da + db ≤ P * (18139 / 100000) := by linarith
      have h0 : 0 ≤ da + db := by linarith
      have : (da + db) ^ 2 ≤ (P * (18139 / 100000)) ^ 2 := pow_le_pow_left₀ h0 hs 2
      calc (da + db) ^ 2 ≤ (P * (18139 / 100000)) ^ 2 := this
        _ = P * (18139 / 100000) ^ 2 / (82161 / 100000) * (P * (82161 / 100000)) := by
          field_simp
    have hsum : da ^ 2 / (P * (1255 / 100000)) + db ^ 2 / (P * (16584 / 100000)) +
        (da + db) ^ 2 / (P * (82161 / 100000)) ≤ P * (222 / 1000) := by
      have h1 : da ^ 2 / (P * (1255 / 100000)) ≤ P * (1255 / 100000) :=
        t1.trans (min_le_right (1 : ℝ) _)
      have h2 : db ^ 2 / (P * (16584 / 100000)) ≤ P * (16584 / 100000) :=
        t2.trans (min_le_right (1 : ℝ) _)
      have : P * (18139 / 100000) ^ 2 / (82161 / 100000) ≤ P * (405 / 10000) := by
        rw [div_le_iff₀ (by norm_num)]; nlinarith
      linarith
    have hx : exp (222 / 1000 : ℝ) ≤ 1.3 := by
      have h := Real.exp_bound_div_one_sub_of_interval' (x := (222 / 1000 : ℝ)) (by norm_num) (by norm_num)
      have h' : (1 : ℝ) / (1 - 222 / 1000) ≤ 1.3 := by norm_num
      exact h.le.trans h'
    have hexp : exp (P * (222 / 1000)) ≤ (1.3 : ℝ) ^ p := by
      have : exp (P * (222 / 1000)) = exp (222 / 1000 : ℝ) ^ p := by
        rw [← hPdef, ← Real.exp_nat_mul]
      rw [this]
      exact pow_le_pow_left₀ (Real.exp_pos _).le hx p
    refine (Real.exp_le_exp.2 hsum).trans (hexp.trans ?_)
    have hp6' : ∀ q : ℕ, 1 ≤ q → q ≤ 6 → (1.3 : ℝ) ^ q ≤ ((q : ℝ) + 1) ^ 2 := by
      intro q h1 h2
      interval_cases q <;> norm_num
    rw [← hPdef]
    exact hp6' p hp hp6

end T18
