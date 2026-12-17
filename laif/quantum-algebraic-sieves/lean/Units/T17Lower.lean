import Targets.Common
import Units.T17Chain

open Finset Real

namespace T17q3

/-- Lower bound for `4^L / P` in terms of the rate `1/S`, for `x = k / (3p)`. -/
lemma chain_lower (p n0 n1 n2 : ℕ) (hn : n0 + n1 + n2 = p) (hp : 0 < p)
    (x S q0 q1 q2 : ℝ) (hx0 : 0 < x) (hx1 : x < 1) (hS : 0 < S)
    (h0 : 0 < q0) (h1 : 0 < q1) (h2 : 0 < q2) (hqs : q0 + q1 + q2 = 1)
    (hxk : ((n1 + 2 * n2 : ℕ) : ℝ) = x * (3 * p))
    (e0 : (4 / (1 - x)) ^ 3 = 1 / (S * q0))
    (e1 : (4 / (1 - x)) ^ 2 / (3 * x) = 1 / (S * q1))
    (e2 : (4 / (1 - x)) / (3 * x ^ 2) = 1 / (S * q2)) :
    (1 / S) ^ p / ((3 * (p : ℝ)) + 1) ^ 2 ≤
      (4 : ℝ) ^ (3 * n0 + 2 * n1 + n2) / Targets.packP 3 p n0 n1 n2 := by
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
  have hTU := types_upper p n0 n1 n2 hn hp
  have hTU' : A * Bp ≤ 1 := by
    have : A * Bp = (tri p n0 n1 : ℝ) * ((n0 : ℝ) / p) ^ n0 * ((n1 : ℝ) / p) ^ n1 *
        ((n2 : ℝ) / p) ^ n2 := by rw [hBp]; ring
    rw [this]; exact hTU
  -- binomial lower bound through the type bound with three parts `k, L, 0`
  have hN : (0 : ℝ) < 3 * p := by positivity
  have hxk' : (k : ℝ) / (3 * p) = x := by
    rw [hk, hxk]; field_simp
  have hxL : (L : ℝ) / (3 * p) = 1 - x := by
    have : (L : ℝ) + k = 3 * p := by
      have : L + k = 3 * p := by omega
      exact_mod_cast this
    rw [← hxk']; field_simp; linarith
  have hBin := types_lower (3 * p) k L 0 (by omega) (by omega)
  have htri : (tri (3 * p) k L : ℝ) = Cb := by
    unfold tri
    rw [hCbdef]
    have : (3 * p - k) = L := hNk
    rw [this, Nat.choose_self]; simp
  rw [htri] at hBin
  simp only [Nat.cast_zero, zero_div, pow_zero, mul_one, Nat.cast_mul, Nat.cast_ofNat] at hBin
  rw [hxk', hxL] at hBin
  set D := x ^ k * (1 - x) ^ L with hD
  have hDpos : 0 < D := by positivity
  have hBin' : 1 ≤ ((3 * (p : ℝ)) + 1) ^ 2 * (Cb * D) := by
    rw [div_le_iff₀ (by positivity)] at hBin
    have : Cb * x ^ k * (1 - x) ^ L = Cb * D := by rw [hD]; ring
    rw [this] at hBin; linarith
  have hm : (0 : ℝ) < 3 ^ (n1 + n2) := by positivity
  have h4 : (0 : ℝ) < 4 ^ L := by positivity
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
  have hG := gibbs_lower p q0 q1 q2 n0 n1 n2 hpR h0 h1 h2 hqs (by exact_mod_cast hn)
  have hSp : 0 < (1 / S) ^ p := by positivity
  -- assemble
  have key : (1 / S) ^ p ≤ Bp * (4 ^ L / (D * 3 ^ (n1 + n2))) := by
    rw [step2, step3]
    nlinarith [hG, hSp]
  set Q := ((3 * (p : ℝ)) + 1) ^ 2 with hQ
  have hQpos : 0 < Q := by positivity
  have hCb2 : 1 / (Q * D) ≤ Cb := by
    rw [div_le_iff₀ (by positivity)]
    have : Cb * (Q * D) = Q * (Cb * D) := by ring
    rw [this]; exact hBin'
  have hinv : Bp ≤ 1 / A := by rw [le_div_iff₀ hA]; linarith
  set T := (4 : ℝ) ^ L / (D * 3 ^ (n1 + n2)) with hT
  have hT0 : 0 ≤ T := by positivity
  rw [div_div_eq_mul_div]
  calc (1 / S) ^ p / Q ≤ Bp * T / Q := by gcongr
    _ ≤ (1 / A) * T / Q := by gcongr
    _ = (4 : ℝ) ^ L * (1 / (Q * D)) / (A * 3 ^ (n1 + n2)) := by
        rw [hT]; field_simp
    _ ≤ (4 : ℝ) ^ L * Cb / (A * 3 ^ (n1 + n2)) := by gcongr

end T17q3
