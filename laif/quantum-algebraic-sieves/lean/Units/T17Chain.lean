import Targets.Common
import Units.T17Types
import Units.T17Gibbs

open Finset Real

namespace T17q3

lemma coef_id (t x : ℝ) (hx : x ≠ 0) (a b c : ℕ) :
    t ^ (3 * a + 2 * b + c) / (x ^ (b + 2 * c) * 3 ^ (b + c)) =
      (t ^ 3) ^ a * (t ^ 2 / (3 * x)) ^ b * (t / (3 * x ^ 2)) ^ c := by
  have h3 : (3:ℝ) ≠ 0 := by norm_num
  rw [div_eq_iff (by positivity)]
  simp only [div_pow, mul_pow, ← pow_mul]
  field_simp
  ring

lemma packP_three (p n0 n1 n2 : ℕ) :
    Targets.packP 3 p n0 n1 n2 =
      (tri p n0 n1 : ℝ) * 3 ^ (n1 + n2) / (((3 * p).choose (n1 + 2 * n2) : ℕ) : ℝ) := by
  unfold Targets.packP tri
  have h3 : Nat.choose 3 2 = 3 := by decide
  rw [h3]
  push_cast
  rw [pow_add]
  ring

/-- Upper bound for `4^L / P` in terms of a relative entropy factor. -/
lemma chain (p n0 n1 n2 : ℕ) (hn : n0 + n1 + n2 = p) (hp : 0 < p)
    (x S q0 q1 q2 : ℝ) (hx0 : 0 < x) (hx1 : x < 1) (hS : 0 < S)
    (h0 : 0 < q0) (h1 : 0 < q1) (h2 : 0 < q2)
    (e0 : (4 / (1 - x)) ^ 3 = 1 / (S * q0))
    (e1 : (4 / (1 - x)) ^ 2 / (3 * x) = 1 / (S * q1))
    (e2 : (4 / (1 - x)) / (3 * x ^ 2) = 1 / (S * q2)) :
    (4 : ℝ) ^ (3 * n0 + 2 * n1 + n2) / Targets.packP 3 p n0 n1 n2 ≤
      ((p : ℝ) + 1) ^ 2 * (1 / S) ^ p *
        (((n0 : ℝ) / (p * q0)) ^ n0 * ((n1 : ℝ) / (p * q1)) ^ n1 * ((n2 : ℝ) / (p * q2)) ^ n2) := by
  have hpR : (0 : ℝ) < p := by exact_mod_cast hp
  have hx1' : 0 < 1 - x := by linarith
  set L := 3 * n0 + 2 * n1 + n2 with hL
  set k := n1 + 2 * n2 with hk
  have hk3 : k ≤ 3 * p := by omega
  have hNk : 3 * p - k = L := by omega
  have hA : 0 < (tri p n0 n1 : ℝ) := by
    exact_mod_cast tri_pos p n0 n1 (by omega) (by omega)
  have hCb : 0 < (((3 * p).choose k : ℕ) : ℝ) := by
    exact_mod_cast Nat.choose_pos hk3
  rw [packP_three]
  set A := (tri p n0 n1 : ℝ) with hAdef
  set Cb := (((3 * p).choose k : ℕ) : ℝ) with hCbdef
  set Bp := ((n0 : ℝ) / p) ^ n0 * ((n1 : ℝ) / p) ^ n1 * ((n2 : ℝ) / p) ^ n2 with hBp
  have hBp0 : 0 ≤ Bp := by positivity
  have hTL := types_lower p n0 n1 n2 hn hp
  have hTL' : 1 ≤ ((p : ℝ) + 1) ^ 2 * (A * Bp) := by
    have : A * Bp = (tri p n0 n1 : ℝ) * ((n0 : ℝ) / p) ^ n0 * ((n1 : ℝ) / p) ^ n1 *
        ((n2 : ℝ) / p) ^ n2 := by rw [hBp]; ring
    rw [this]
    rw [div_le_iff₀ (by positivity)] at hTL
    linarith
  have hC := binom_upper (3 * p) k x hx0.le hx1.le hk3
  rw [hNk] at hC
  set D := x ^ k * (1 - x) ^ L with hD
  have hDpos : 0 < D := by positivity
  have hm : (0 : ℝ) < 3 ^ (n1 + n2) := by positivity
  have h4 : (0 : ℝ) < 4 ^ L := by positivity
  -- main chain
  have step1 : (4 : ℝ) ^ L / (A * 3 ^ (n1 + n2) / Cb) ≤
      ((p : ℝ) + 1) ^ 2 * (Bp * (4 ^ L / (D * 3 ^ (n1 + n2)))) := by
    rw [div_div_eq_mul_div, div_le_iff₀ (by positivity)]
    have hCb' : Cb ≤ 1 / D := by
      rw [le_div_iff₀ hDpos]; nlinarith [hC]
    have : (4 : ℝ) ^ L * Cb ≤ 4 ^ L * (1 / D) := by gcongr
    calc (4 : ℝ) ^ L * Cb ≤ 4 ^ L * (1 / D) := this
      _ = 4 ^ L / D := by ring
      _ ≤ 4 ^ L / D * (((p : ℝ) + 1) ^ 2 * (A * Bp)) := by
          have : 0 ≤ (4 : ℝ) ^ L / D := by positivity
          nlinarith [hTL']
      _ = _ := by field_simp
  have hx0' : x ≠ 0 := hx0.ne'
  have step2 : (4 : ℝ) ^ L / (D * 3 ^ (n1 + n2)) =
      (1 / (S * q0)) ^ n0 * (1 / (S * q1)) ^ n1 * (1 / (S * q2)) ^ n2 := by
    have hid := coef_id (4 / (1 - x)) x hx0' n0 n1 n2
    rw [e0, e1, e2] at hid
    rw [← hid, hD, div_pow]
    have : (1 - x) ^ L ≠ 0 := by positivity
    have : (3 : ℝ) ^ (n1 + n2) ≠ 0 := by positivity
    have : x ^ (n1 + 2 * n2) ≠ 0 := by positivity
    field_simp
    rw [hL, hk]; ring
  have step3 : Bp * ((1 / (S * q0)) ^ n0 * (1 / (S * q1)) ^ n1 * (1 / (S * q2)) ^ n2) =
      (1 / S) ^ p * (((n0 : ℝ) / (p * q0)) ^ n0 * ((n1 : ℝ) / (p * q1)) ^ n1 *
        ((n2 : ℝ) / (p * q2)) ^ n2) := by
    have hp' : (1 / S) ^ p = (1 / S) ^ n0 * (1 / S) ^ n1 * (1 / S) ^ n2 := by
      rw [← pow_add, ← pow_add, hn]
    rw [hp', hBp]
    have hS0 : S ≠ 0 := hS.ne'
    have hq0 : q0 ≠ 0 := h0.ne'
    have hq1 : q1 ≠ 0 := h1.ne'
    have hq2 : q2 ≠ 0 := h2.ne'
    have hp0 : (p : ℝ) ≠ 0 := hpR.ne'
    simp only [div_pow, one_pow, mul_pow]
    field_simp
  calc _ = (4 : ℝ) ^ L / (A * 3 ^ (n1 + n2) / Cb) := rfl
    _ ≤ _ := step1
    _ = ((p : ℝ) + 1) ^ 2 * (Bp * ((1 / (S * q0)) ^ n0 * (1 / (S * q1)) ^ n1 *
          (1 / (S * q2)) ^ n2)) := by rw [step2]
    _ = _ := by rw [step3]; ring

end T17q3
