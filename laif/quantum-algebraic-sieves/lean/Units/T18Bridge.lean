import Targets.Common
import Units.T18Binom
import Units.T18Core

/-!
# From `packP` to the exponent comparison (`q = 4`)
-/

open Real

namespace T18

lemma nat_pow_self_pos (n : ℕ) : (0 : ℝ) < (n : ℝ) ^ n := by
  rcases Nat.eq_zero_or_pos n with rfl | h
  · simp
  · have : (0 : ℝ) < n := by exact_mod_cast h
    positivity

lemma packP_eq (p a b c : ℕ) :
    Targets.packP 4 p a b c =
      ((p.choose a : ℝ) * ((p - a).choose b : ℝ) * 4 ^ b * 6 ^ c) / (((4 * p).choose (b + 2 * c) : ℕ) : ℝ) := by
  unfold Targets.packP
  have : (4 : ℕ).choose 2 = 6 := by decide
  rw [this]; push_cast; ring

/-- Upper bound for the cost ratio. -/
theorem ratio_upper (a b c p k L : ℕ) (hp : p = a + b + c) (hk : k = b + 2 * c)
    (hL : L = 4 * a + 3 * b + 2 * c) (hp0 : 0 < p) (α β γ κ : ℝ) (hα : 0 < α) (hβ : 0 < β)
    (hγ : 0 < γ) (hκ0 : 0 < κ) (hκ1 : κ < 1) :
    0 < Targets.packP 4 p a b c ∧
    (4 : ℝ) ^ L / Targets.packP 4 p a b c ≤ ((p : ℝ) + 1) ^ 2 *
      (exp (a * (a / (p * α) - 1) + b * (b / (p * β) - 1) + c * (c / (p * γ) - 1)) *
        (cA α κ ^ a * cB β κ ^ b * cC γ κ ^ c)) := by
  have hcore := upper_core a b c p k L hp hk hL hp0 α β γ κ hα hβ hγ hκ0 hκ1
  have hN : 0 < ((4 * p).choose (b + 2 * c) : ℝ) := by
    exact_mod_cast Nat.choose_pos (by omega)
  have hM1 : 0 < (p.choose a : ℝ) := by exact_mod_cast Nat.choose_pos (by omega)
  have hM2 : 0 < ((p - a).choose b : ℝ) := by exact_mod_cast Nat.choose_pos (by omega)
  have hP : 0 < Targets.packP 4 p a b c := by
    rw [packP_eq]; positivity
  refine ⟨hP, ?_⟩
  rw [div_le_iff₀ hP, packP_eq]
  -- combinatorial facts
  have hi : (((4 * p).choose k : ℕ) : ℝ) * ((k : ℝ) ^ k * (L : ℝ) ^ L) ≤ ((4 * p : ℕ) : ℝ) ^ (4 * p) := by
    have h := choose_mul_pow_le k L
    have e : k + L = 4 * p := by omega
    rw [e] at h
    have : (((4 * p).choose k * k ^ k * L ^ L : ℕ) : ℝ) ≤ (((4 * p) ^ (4 * p) : ℕ) : ℝ) := by
      exact_mod_cast h
    push_cast at this ⊢
    linarith [this]
  have hii : ((p : ℝ) ^ p) ≤ ((p : ℝ) + 1) ^ 2 *
      ((p.choose a : ℝ) * ((p - a).choose b : ℝ) * ((a : ℝ) ^ a * (b : ℝ) ^ b * (c : ℝ) ^ c)) := by
    have h1 := le_choose_mul_pow a (p - a)
    have h2 := le_choose_mul_pow b c
    have e1 : a + (p - a) = p := by omega
    have e2 : b + c = p - a := by omega
    rw [e1] at h1
    rw [e2] at h2
    have h1' : (p : ℝ) ^ p ≤ ((p : ℝ) + 1) * ((p.choose a : ℝ) * (a : ℝ) ^ a * (((p - a : ℕ)) : ℝ) ^ (p - a)) := by
      have : ((p ^ p : ℕ) : ℝ) ≤ (((p + 1) * (p.choose a * a ^ a * (p - a) ^ (p - a)) : ℕ) : ℝ) := by
        exact_mod_cast h1
      push_cast at this
      linarith [this]
    have h2' : (((p - a : ℕ)) : ℝ) ^ (p - a) ≤ (((p - a : ℕ) : ℝ) + 1) *
        (((p - a).choose b : ℝ) * (b : ℝ) ^ b * (c : ℝ) ^ c) := by
      have : (((p - a) ^ (p - a) : ℕ) : ℝ) ≤ ((((p - a) + 1) * ((p - a).choose b * b ^ b * c ^ c) : ℕ) : ℝ) := by
        exact_mod_cast h2
      push_cast at this
      linarith [this]
    have hpa : ((p - a : ℕ) : ℝ) + 1 ≤ (p : ℝ) + 1 := by
      have : ((p - a : ℕ) : ℝ) ≤ p := by exact_mod_cast Nat.sub_le p a
      linarith
    have hpos : (0 : ℝ) ≤ (p.choose a : ℝ) * (a : ℝ) ^ a := by positivity
    calc (p : ℝ) ^ p ≤ ((p : ℝ) + 1) * ((p.choose a : ℝ) * (a : ℝ) ^ a * (((p - a : ℕ)) : ℝ) ^ (p - a)) := h1'
      _ ≤ ((p : ℝ) + 1) * ((p.choose a : ℝ) * (a : ℝ) ^ a *
            ((((p - a : ℕ) : ℝ) + 1) * (((p - a).choose b : ℝ) * (b : ℝ) ^ b * (c : ℝ) ^ c))) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          exact mul_le_mul_of_nonneg_left h2' hpos
      _ ≤ ((p : ℝ) + 1) * ((p.choose a : ℝ) * (a : ℝ) ^ a *
            (((p : ℝ) + 1) * (((p - a).choose b : ℝ) * (b : ℝ) ^ b * (c : ℝ) ^ c))) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          apply mul_le_mul_of_nonneg_left _ hpos
          exact mul_le_mul_of_nonneg_right hpa (by positivity)
      _ = _ := by ring
  have hkk : 0 < (k : ℝ) ^ k * (L : ℝ) ^ L := mul_pos (nat_pow_self_pos k) (nat_pow_self_pos L)
  have habc : 0 < (a : ℝ) ^ a * (b : ℝ) ^ b * (c : ℝ) ^ c :=
    mul_pos (mul_pos (nat_pow_self_pos a) (nat_pow_self_pos b)) (nat_pow_self_pos c)
  rw [← hk]
  set X := (a : ℝ) ^ a * (b : ℝ) ^ b * (c : ℝ) ^ c with hX
  set KL := (k : ℝ) ^ k * (L : ℝ) ^ L with hKL
  set N := (((4 * p).choose k : ℕ) : ℝ) with hNdef
  set M := (p.choose a : ℝ) * ((p - a).choose b : ℝ) with hMdef
  set E := exp (a * (a / (p * α) - 1) + b * (b / (p * β) - 1) + c * (c / (p * γ) - 1)) with hE
  set ABC := cA α κ ^ a * cB β κ ^ b * cC γ κ ^ c with hABC
  have hMpos : 0 < M := mul_pos hM1 hM2
  have hEA : 0 ≤ E * ABC := by
    have : 0 < 1 - κ := by linarith
    have : 0 ≤ ABC := by rw [hABC]; unfold cA cB cC; positivity
    positivity
  -- 4^L N KL X ≤ 4^L (4p)^(4p) X ≤ E ABC (KL p^p 4^b 6^c) ≤ E ABC KL (p+1)^2 M X 4^b 6^c
  have step : (4 : ℝ) ^ L * N * (KL * X) ≤
      ((p : ℝ) + 1) ^ 2 * (E * ABC) * (M * 4 ^ b * 6 ^ c) * (KL * X) := by
    calc (4 : ℝ) ^ L * N * (KL * X) = (4 : ℝ) ^ L * (N * KL) * X := by ring
      _ ≤ (4 : ℝ) ^ L * ((4 * p : ℕ) : ℝ) ^ (4 * p) * X := by
          apply mul_le_mul_of_nonneg_right _ habc.le
          exact mul_le_mul_of_nonneg_left hi (by positivity)
      _ ≤ E * ABC * (KL * (p : ℝ) ^ p * 4 ^ b * 6 ^ c) := by
          exact hcore
      _ ≤ E * ABC * (KL * (((p : ℝ) + 1) ^ 2 * (M * X)) * 4 ^ b * 6 ^ c) := by
          apply mul_le_mul_of_nonneg_left _ hEA
          have : (0 : ℝ) ≤ 4 ^ b * 6 ^ c := by positivity
          calc KL * (p : ℝ) ^ p * 4 ^ b * 6 ^ c = (KL * (p : ℝ) ^ p) * (4 ^ b * 6 ^ c) := by ring
            _ ≤ (KL * (((p : ℝ) + 1) ^ 2 * (M * X))) * (4 ^ b * 6 ^ c) := by
                apply mul_le_mul_of_nonneg_right _ this
                exact mul_le_mul_of_nonneg_left hii hkk.le
            _ = _ := by ring
      _ = _ := by ring
  have := le_of_mul_le_mul_right step (mul_pos hkk habc)
  have hN' : 0 < N := by rw [hNdef]; exact_mod_cast Nat.choose_pos (by omega)
  rw [← mul_div_assoc, le_div_iff₀ hN']
  linarith [this]

/-- Lower bound for the cost ratio. -/
theorem ratio_lower (a b c p k L : ℕ) (hp : p = a + b + c) (hk : k = b + 2 * c)
    (hL : L = 4 * a + 3 * b + 2 * c) (hp0 : 0 < p) (α β γ κ : ℝ) (hα : 0 < α) (hβ : 0 < β)
    (hγ : 0 < γ) (hκ0 : 0 < κ) (hκ1 : κ < 1) (hs : α + β + γ = 1) :
    cA α κ ^ a * cB β κ ^ b * cC γ κ ^ c ≤
      exp (k * (k / (4 * p * κ) - 1) + L * (L / (4 * p * (1 - κ)) - 1)) *
        ((4 * (p : ℝ) + 1) * ((4 : ℝ) ^ L / Targets.packP 4 p a b c)) := by
  have hcore := lower_core a b c p k L hp hk hL hp0 α β γ κ hα hβ hγ hκ0 hκ1 hs
  have hM1 : 0 < (p.choose a : ℝ) := by exact_mod_cast Nat.choose_pos (by omega)
  have hM2 : 0 < ((p - a).choose b : ℝ) := by exact_mod_cast Nat.choose_pos (by omega)
  have hP : 0 < Targets.packP 4 p a b c := by
    rw [packP_eq]
    have hN : 0 < ((4 * p).choose (b + 2 * c) : ℝ) := by
      exact_mod_cast Nat.choose_pos (by omega)
    positivity
  have hN : 0 < ((4 * p).choose k : ℝ) := by exact_mod_cast Nat.choose_pos (by omega)
  have hi : ((4 * p : ℕ) : ℝ) ^ (4 * p) ≤ (4 * (p : ℝ) + 1) *
      ((((4 * p).choose k : ℕ) : ℝ) * ((k : ℝ) ^ k * (L : ℝ) ^ L)) := by
    have h := le_choose_mul_pow k L
    have e : k + L = 4 * p := by omega
    rw [e] at h
    have : (((4 * p) ^ (4 * p) : ℕ) : ℝ) ≤ (((4 * p + 1) * ((4 * p).choose k * k ^ k * L ^ L) : ℕ) : ℝ) := by
      exact_mod_cast h
    push_cast at this ⊢
    linarith [this]
  have hii : ((p.choose a : ℝ) * ((p - a).choose b : ℝ)) *
      ((a : ℝ) ^ a * (b : ℝ) ^ b * (c : ℝ) ^ c) ≤ (p : ℝ) ^ p := by
    have h1 := choose_mul_pow_le a (p - a)
    have h2 := choose_mul_pow_le b c
    have e1 : a + (p - a) = p := by omega
    have e2 : b + c = p - a := by omega
    rw [e1] at h1
    rw [e2] at h2
    have h1' : (p.choose a : ℝ) * (a : ℝ) ^ a * (((p - a : ℕ)) : ℝ) ^ (p - a) ≤ (p : ℝ) ^ p := by
      have : ((p.choose a * a ^ a * (p - a) ^ (p - a) : ℕ) : ℝ) ≤ ((p ^ p : ℕ) : ℝ) := by
        exact_mod_cast h1
      push_cast at this
      linarith [this]
    have h2' : ((p - a).choose b : ℝ) * (b : ℝ) ^ b * (c : ℝ) ^ c ≤ (((p - a : ℕ)) : ℝ) ^ (p - a) := by
      have : (((p - a).choose b * b ^ b * c ^ c : ℕ) : ℝ) ≤ (((p - a) ^ (p - a) : ℕ) : ℝ) := by
        exact_mod_cast h2
      push_cast at this ⊢
      linarith [this]
    have hpos : (0 : ℝ) ≤ (p.choose a : ℝ) * (a : ℝ) ^ a := by positivity
    calc (p.choose a : ℝ) * ((p - a).choose b : ℝ) * ((a : ℝ) ^ a * (b : ℝ) ^ b * (c : ℝ) ^ c)
        = ((p.choose a : ℝ) * (a : ℝ) ^ a) *
          (((p - a).choose b : ℝ) * (b : ℝ) ^ b * (c : ℝ) ^ c) := by ring
      _ ≤ ((p.choose a : ℝ) * (a : ℝ) ^ a) * (((p - a : ℕ)) : ℝ) ^ (p - a) :=
          mul_le_mul_of_nonneg_left h2' hpos
      _ ≤ _ := by linarith [h1']
  have hkk : 0 < (k : ℝ) ^ k * (L : ℝ) ^ L := mul_pos (nat_pow_self_pos k) (nat_pow_self_pos L)
  have habc : 0 < (a : ℝ) ^ a * (b : ℝ) ^ b * (c : ℝ) ^ c :=
    mul_pos (mul_pos (nat_pow_self_pos a) (nat_pow_self_pos b)) (nat_pow_self_pos c)
  set X := (a : ℝ) ^ a * (b : ℝ) ^ b * (c : ℝ) ^ c with hX
  set KL := (k : ℝ) ^ k * (L : ℝ) ^ L with hKL
  set N := (((4 * p).choose k : ℕ) : ℝ) with hNdef
  set M := (p.choose a : ℝ) * ((p - a).choose b : ℝ) with hMdef
  set E := exp (k * (k / (4 * p * κ) - 1) + L * (L / (4 * p * (1 - κ)) - 1)) with hE
  set ABC := cA α κ ^ a * cB β κ ^ b * cC γ κ ^ c with hABC
  have hEpos : 0 < E := exp_pos _
  have hABC0 : 0 ≤ ABC := by
    have : 0 < 1 - κ := by linarith
    rw [hABC]; unfold cA cB cC; positivity
  have h46 : (0 : ℝ) ≤ 4 ^ b * 6 ^ c := by positivity
  have step : ABC * (M * 4 ^ b * 6 ^ c) * (KL * X) ≤
      E * (4 * (p : ℝ) + 1) * (4 : ℝ) ^ L * N * (KL * X) := by
    calc ABC * (M * 4 ^ b * 6 ^ c) * (KL * X) = ABC * ((M * X) * (KL * 4 ^ b * 6 ^ c)) := by ring
      _ ≤ ABC * ((p : ℝ) ^ p * (KL * 4 ^ b * 6 ^ c)) := by
          apply mul_le_mul_of_nonneg_left _ hABC0
          exact mul_le_mul_of_nonneg_right hii (by positivity)
      _ = ABC * (KL * (p : ℝ) ^ p * 4 ^ b * 6 ^ c) := by ring
      _ ≤ E * ((4 : ℝ) ^ L * ((4 * p : ℕ) : ℝ) ^ (4 * p) * X) := hcore
      _ ≤ E * ((4 : ℝ) ^ L * ((4 * (p : ℝ) + 1) * (N * KL)) * X) := by
          apply mul_le_mul_of_nonneg_left _ hEpos.le
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hi (by positivity)) habc.le
      _ = _ := by ring
  have := le_of_mul_le_mul_right step (mul_pos hkk habc)
  rw [packP_eq, ← hk]
  have hNk : (((4 * p).choose (k) : ℕ) : ℝ) = N := rfl
  have e3 : (4 : ℝ) ^ L / (M * 4 ^ b * 6 ^ c / N) = (4 : ℝ) ^ L * N / (M * 4 ^ b * 6 ^ c) := by
    field_simp
  rw [show ((p.choose a : ℝ) * ((p - a).choose b : ℝ) * 4 ^ b * 6 ^ c) = M * 4 ^ b * 6 ^ c from by
    rw [hMdef]] at *
  rw [e3]
  have hMp : 0 < M * 4 ^ b * 6 ^ c := by positivity
  rw [mul_div_assoc', ← mul_div_assoc, le_div_iff₀ hMp]
  nlinarith [this]

end T18
