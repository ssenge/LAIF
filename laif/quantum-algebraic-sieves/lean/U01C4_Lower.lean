import Mathlib
import U01C4_Num
import U01C4_Choice
import U01C4_Multi
import U01C4_Upper
import U01C4_Mode

/-!
# Claim C4, no parameter choice does better

For all integers `p0 + p1 + p2 = p`, `X = p1 + 2 p2`, and every admissible `n1`,
`2^L / sqrt P ≥ (8 sqrt Phistar)^p / sqrt (3p+1)`.
-/

namespace U01C4
open Finset

lemma term_le (a b c : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (p0 p1 p2 : ℕ) :
    (mult p0 p1 p2 : ℝ) * a ^ p0 * b ^ p1 * c ^ p2 ≤ (a + b + c) ^ (p0 + p1 + p2) := by
  set p := p0 + p1 + p2 with hp
  rw [← sum_term a b c p]
  have hmem : (⟨p1 + p2, p2⟩ : Σ _ : ℕ, ℕ) ∈ idx p := by
    simp only [idx, mem_sigma, mem_range]; omega
  have h := single_le_sum (f := term a b c p) (fun i _ => by unfold term; positivity) hmem
  have e : term a b c p ⟨p1 + p2, p2⟩ = (mult p0 p1 p2 : ℝ) * a ^ p0 * b ^ p1 * c ^ p2 := by
    simp only [term]
    have e1 : p - (p1 + p2) = p0 := by omega
    have e2 : p1 + p2 - p2 = p1 := by omega
    rw [e1, e2]
  rw [← e]; exact h

lemma choose_mul_le (n N X n1 : ℕ) (hNn : N ≤ n) :
    N.choose X * (n - N).choose (n1 - X) ≤ n.choose n1 ∨ n1 < X := by
  by_cases h : n1 < X
  · exact Or.inr h
  · left
    have hv := Nat.add_choose_eq N (n - N) n1
    rw [show N + (n - N) = n by omega] at hv
    rw [hv]
    have hmem : (X, n1 - X) ∈ antidiagonal n1 := by
      simp only [HasAntidiagonal.mem_antidiagonal]; omega
    have := single_le_sum (f := fun ij : ℕ × ℕ => N.choose ij.1 * (n - N).choose ij.2)
      (fun _ _ => Nat.zero_le _) hmem
    exact this

theorem lower_bound {p n p0 p1 p2 n1 : ℕ} (hp : 1 ≤ p) (hsum : p0 + p1 + p2 = p)
    (hn : 3 * p ≤ n) (hn1a : p1 + 2 * p2 ≤ n1) (hn1b : n1 - (p1 + 2 * p2) ≤ n - 3 * p) :
    (8 * √Phistar) ^ p / √(3 * p + 1) ≤
      (2 : ℝ) ^ (Lexp p0 p1 p2) / √(Pprob n n1 p0 p1 p2) := by
  subst hsum
  set p := p0 + p1 + p2 with hpdef
  set X := p1 + 2 * p2 with hX
  have hXN : X ≤ 3 * p := by omega
  have hbin1 : 0 < (n - 3 * p).choose (n1 - X) := Nat.choose_pos hn1b
  have hbin2 : 0 < n.choose n1 := Nat.choose_pos (by omega)
  have hmpos : (0 : ℝ) < mult p0 p1 p2 := by exact_mod_cast mult_pos p0 p1 p2
  set m : ℝ := (mult p0 p1 p2 : ℝ) with hm
  set cc : ℝ := ((n - 3 * p).choose (n1 - X) : ℝ) with hcc
  set cn : ℝ := (n.choose n1 : ℝ) with hcn
  set c : ℝ := ((3 * p).choose X : ℝ) with hc
  have hccpos : 0 < cc := by rw [hcc]; exact_mod_cast hbin1
  have hcnpos : 0 < cn := by rw [hcn]; exact_mod_cast hbin2
  have hcpos : 0 < c := by rw [hc]; exact_mod_cast Nat.choose_pos hXN
  have hcle : c * cc ≤ cn := by
    rcases choose_mul_le n (3 * p) X n1 hn with h | h
    · rw [hc, hcc, hcn]; exact_mod_cast h
    · omega
  have hPeq : Pprob n n1 p0 p1 p2 = m * 3 ^ p1 * 3 ^ p2 * cc / cn := rfl
  set T : ℝ := m * 3 ^ p1 * 3 ^ p2 with hT
  have hTpos : 0 < T := by positivity
  have hPpos : 0 < Pprob n n1 p0 p1 p2 := by rw [hPeq]; positivity
  have h4pos : (0 : ℝ) < 4 ^ (Lexp p0 p1 p2) := by positivity
  have hPhi0 : 0 < Phistar := Phistar_pos
  have hPhi1 : Phistar ≤ 1 := by
    have := s3_bounds.1; unfold Phistar; nlinarith
  -- main inequality: 4^L c / T ≥ (64 Phistar)^p / (3p+1)
  have hmain : (64 * Phistar) ^ p ≤ (3 * p + 1) * ((4 : ℝ) ^ (Lexp p0 p1 p2) * c / T) := by
    by_cases hX0 : X = 0
    · have hp1 : p1 = 0 := by omega
      have hp2 : p2 = 0 := by omega
      have hc1 : c = 1 := by rw [hc, hX0]; simp
      have hT1 : T = 1 := by rw [hT, hm, hp1, hp2]; simp [mult]
      have hL : Lexp p0 p1 p2 = 3 * p := by unfold Lexp; omega
      rw [hc1, hT1, hL]
      have h64 : (64 * Phistar) ^ p ≤ 64 ^ p := pow_le_pow_left₀ (by positivity) (by nlinarith) p
      have : (64 : ℝ) ^ p = 4 ^ (3 * p) := by rw [pow_mul]; norm_num
      have h1 : (1 : ℝ) ≤ 3 * p + 1 := by have : (0 : ℝ) ≤ p := Nat.cast_nonneg p; linarith
      calc (64 * Phistar) ^ p ≤ 64 ^ p := h64
        _ = 4 ^ (3 * p) * 1 / 1 := by rw [this]; ring
        _ ≤ (3 * p + 1) * (4 ^ (3 * p) * 1 / 1) := by
            have : (0 : ℝ) ≤ 4 ^ (3 * p) * 1 / 1 := by positivity
            nlinarith
    · have hX0' : 0 < X := Nat.pos_of_ne_zero hX0
      have hXlt : X < 3 * p := by omega
      set u : ℝ := (X : ℝ) / ((3 * p : ℕ) - X) with hu
      have hupos : 0 < u := by
        rw [hu]
        have : (X : ℝ) < ((3 * p : ℕ) : ℝ) := by exact_mod_cast hXlt
        have : (0 : ℝ) < X := by exact_mod_cast hX0'
        apply div_pos this; linarith
      have hmode := mode_bound hX0' hXlt
      rw [← hu] at hmode
      have hD : 0 < D u := D_pos hupos.le
      -- weight identity
      have hE : (1 / 64 : ℝ) ^ p0 * (3 * u / 16) ^ p1 * (3 * u ^ 2 / 4) ^ p2 * 4 ^ (Lexp p0 p1 p2)
          = 3 ^ p1 * 3 ^ p2 * u ^ X := by
        have h4 : (4 : ℝ) ^ (Lexp p0 p1 p2) = 64 ^ p0 * 16 ^ p1 * 4 ^ p2 := by
          unfold Lexp
          rw [pow_add, pow_add, pow_mul, pow_mul]; norm_num
        rw [h4, hX, pow_add, pow_mul]
        simp only [div_pow, mul_pow, one_pow]
        field_simp
      have hsumw : (1 / 64 : ℝ) + 3 * u / 16 + 3 * u ^ 2 / 4 = D u / 64 := by unfold D; ring
      have hle := term_le (1 / 64) (3 * u / 16) (3 * u ^ 2 / 4) (by norm_num) (by positivity)
        (by positivity) p0 p1 p2
      rw [hsumw, ← hpdef] at hle
      -- T u^X ≤ 4^L D^p / 64^p
      have hTu : T * u ^ X * 64 ^ p ≤ 4 ^ (Lexp p0 p1 p2) * D u ^ p := by
        have h1 := mul_le_mul_of_nonneg_right hle h4pos.le
        have e : (m * (1 / 64 : ℝ) ^ p0 * (3 * u / 16) ^ p1 * (3 * u ^ 2 / 4) ^ p2) *
            4 ^ (Lexp p0 p1 p2) = T * u ^ X := by
          rw [hT]; linear_combination m * hE
        rw [e, div_pow (D u) 64 p] at h1
        have h64 : (0 : ℝ) < 64 ^ p := by positivity
        rw [div_mul_eq_mul_div, le_div_iff₀ h64] at h1
        linarith
      have hmode' : (1 + u) ^ (3 * p) ≤ (3 * p + 1) * (c * u ^ X) := by
        have : ((3 * p : ℕ) : ℝ) = 3 * (p : ℝ) := by push_cast; ring
        rw [this] at hmode
        exact_mod_cast hmode
      have hPhip : (64 * Phi u) ^ p * D u ^ p = 64 ^ p * (1 + u) ^ (3 * p) := by
        rw [← mul_pow, pow_mul]
        unfold Phi
        rw [← mul_pow]
        congr 1
        field_simp
      have hPhige : (64 * Phistar) ^ p ≤ (64 * Phi u) ^ p :=
        pow_le_pow_left₀ (by positivity) (by nlinarith [Phi_ge hupos]) p
      -- combine
      have hDp : 0 < D u ^ p := by positivity
      have hupX : 0 < u ^ X := by positivity
      -- goal: (64 Phi u)^p ≤ (3p+1) * (4^L c / T)
      have hfin : (64 * Phi u) ^ p ≤ (3 * p + 1) * ((4 : ℝ) ^ (Lexp p0 p1 p2) * c / T) := by
        rw [← mul_div_assoc, le_div_iff₀ hTpos]
        have hh : (64 * Phi u) ^ p * D u ^ p * (T * u ^ X) ≤
            (3 * p + 1) * (4 ^ (Lexp p0 p1 p2) * c) * D u ^ p * u ^ X := by
          rw [hPhip]
          calc 64 ^ p * (1 + u) ^ (3 * p) * (T * u ^ X)
              ≤ 64 ^ p * ((3 * p + 1) * (c * u ^ X)) * (T * u ^ X) := by
                gcongr
            _ = ((3 * p + 1) * c * u ^ X) * (T * u ^ X * 64 ^ p) := by ring
            _ ≤ ((3 * p + 1) * c * u ^ X) * (4 ^ (Lexp p0 p1 p2) * D u ^ p) :=
                mul_le_mul_of_nonneg_left hTu (by positivity)
            _ = _ := by ring
        refine le_of_mul_le_mul_right ?_ (mul_pos hDp hupX)
        calc (64 * Phi u) ^ p * T * (D u ^ p * u ^ X)
            = (64 * Phi u) ^ p * D u ^ p * (T * u ^ X) := by ring
          _ ≤ (3 * p + 1) * (4 ^ (Lexp p0 p1 p2) * c) * D u ^ p * u ^ X := hh
          _ = (3 * p + 1) * (4 ^ (Lexp p0 p1 p2) * c) * (D u ^ p * u ^ X) := by ring
      exact hPhige.trans hfin
  -- 4^L / P ≥ 4^L c / T
  have hrat : (4 : ℝ) ^ (Lexp p0 p1 p2) * c / T ≤ (4 : ℝ) ^ (Lexp p0 p1 p2) / Pprob n n1 p0 p1 p2 := by
    rw [hPeq, div_div_eq_mul_div, div_le_div_iff₀ hTpos (by positivity)]
    have : c * cc ≤ cn := hcle
    nlinarith [mul_pos h4pos hTpos]
  -- square roots
  have hL : (0 : ℝ) ≤ 8 * √Phistar := by positivity
  have hsq1 : ((8 * √Phistar) ^ p / √(3 * p + 1)) ^ 2 = (64 * Phistar) ^ p / (3 * p + 1) := by
    rw [div_pow, ← pow_mul, mul_comm p 2, pow_mul, mul_pow, Real.sq_sqrt hPhi0.le,
      Real.sq_sqrt (by positivity)]; norm_num
  have hsq2 : ((2 : ℝ) ^ (Lexp p0 p1 p2) / √(Pprob n n1 p0 p1 p2)) ^ 2 =
      (4 : ℝ) ^ (Lexp p0 p1 p2) / Pprob n n1 p0 p1 p2 := by
    rw [div_pow, Real.sq_sqrt hPpos.le, ← pow_mul, mul_comm, pow_mul]; norm_num
  have hnn : 0 ≤ (2 : ℝ) ^ (Lexp p0 p1 p2) / √(Pprob n n1 p0 p1 p2) := by positivity
  by_contra hcon
  push Not at hcon
  have := mul_self_lt_mul_self hnn hcon
  have h3 : (64 * Phistar) ^ p / (3 * p + 1) ≤ 4 ^ (Lexp p0 p1 p2) * c / T := by
    rw [div_le_iff₀ (by positivity)]; linarith
  nlinarith [hsq1, hsq2, hrat, h3]

end U01C4
