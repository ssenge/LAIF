import Mathlib
import U01C7_Binom
import U01C7_Hyper
import U01C7_Numeric

/-!
The exponent bound: for `p ≥ 100`, `p1 = ⌊0.19 p⌋`, `p2 = ⌊0.79 p⌋`, `p0 = p - p1 - p2`,
`s = p1 + 2 p2`, `L = 6p - s`:
`4^L C(6p,s) ≤ (p+1)(p1+p2+1) e^4 A_0^2 (25.08^2)^p Pref`
where `Pref = C(p,p1+p2) C(p1+p2,p2) 6^p1 15^p2`.
-/

namespace U01C7

open Finset Real

/-- `exp (k - k^2/y) ≤ (y/k)^k`. -/
lemma gibbs1 (k : ℕ) (hk : 0 < k) (y : ℝ) (hy : 0 < y) :
    Real.exp ((k : ℝ) - (k : ℝ) ^ 2 / y) ≤ (y / k) ^ k := by
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have hx : 0 < y / k := by positivity
  have h := Real.one_sub_inv_le_log_of_pos hx
  have e : (1 : ℝ) - (y / k)⁻¹ = 1 - k / y := by rw [inv_div]
  rw [e] at h
  have : (y / k) ^ k = Real.exp (k * Real.log (y / k)) := by
    rw [Real.exp_nat_mul, Real.exp_log hx]
  rw [this]
  apply Real.exp_le_exp.2
  have : (k : ℝ) - (k : ℝ) ^ 2 / y = k * (1 - k / y) := by ring
  rw [this]
  exact mul_le_mul_of_nonneg_left h hk'.le

/-- The entropy comparison: `p0^p0 p1^p1 p2^p2 ≤ e^4 p^p β0^p0 β1^p1 β2^p2`. -/
lemma gibbs3 (p p0 p1 p2 : ℕ) (hp : p = p0 + p1 + p2) (hp100 : 100 ≤ p)
    (h0 : 2 ≤ p0) (h1 : 0 < p1) (h2 : 0 < p2)
    (b0 : 100 * p0 ≤ 2 * p + 200) (b1 : 100 * p1 ≤ 19 * p) (b2 : 100 * p2 ≤ 79 * p) :
    (p0 : ℝ) ^ p0 * (p1 : ℝ) ^ p1 * (p2 : ℝ) ^ p2 ≤
      Real.exp 4 * ((p : ℝ) ^ p * ((1 / 50 : ℝ) ^ p0 * (19 / 100 : ℝ) ^ p1 * (79 / 100 : ℝ) ^ p2)) := by
  have hpR : (100 : ℝ) ≤ p := by exact_mod_cast hp100
  have hpe : (p : ℝ) = p0 + p1 + p2 := by exact_mod_cast hp
  have c0 : (0 : ℝ) < p0 := by exact_mod_cast (by omega : 0 < p0)
  have c1 : (0 : ℝ) < p1 := by exact_mod_cast h1
  have c2 : (0 : ℝ) < p2 := by exact_mod_cast h2
  have d0 : 100 * (p0 : ℝ) ≤ 2 * p + 200 := by exact_mod_cast b0
  have d1 : 100 * (p1 : ℝ) ≤ 19 * p := by exact_mod_cast b1
  have d2 : 100 * (p2 : ℝ) ≤ 79 * p := by exact_mod_cast b2
  set y0 : ℝ := (1 / 50) * p with hy0
  set y1 : ℝ := (19 / 100) * p with hy1
  set y2 : ℝ := (79 / 100) * p with hy2
  have g0 := gibbs1 p0 (by omega) y0 (by positivity)
  have g1 := gibbs1 p1 h1 y1 (by positivity)
  have g2 := gibbs1 p2 h2 y2 (by positivity)
  -- sum of the quadratic terms
  have q0 : (p0 : ℝ) ^ 2 / y0 ≤ p0 + 4 := by
    rw [div_le_iff₀ (by positivity)]
    nlinarith
  have q1 : (p1 : ℝ) ^ 2 / y1 ≤ p1 := by
    rw [div_le_iff₀ (by positivity)]
    nlinarith
  have q2 : (p2 : ℝ) ^ 2 / y2 ≤ p2 := by
    rw [div_le_iff₀ (by positivity)]
    nlinarith
  have hprod : Real.exp (-4) ≤ Real.exp ((p0 : ℝ) - (p0 : ℝ) ^ 2 / y0) * Real.exp ((p1 : ℝ) - (p1 : ℝ) ^ 2 / y1)
      * Real.exp ((p2 : ℝ) - (p2 : ℝ) ^ 2 / y2) := by
    rw [← Real.exp_add, ← Real.exp_add]
    apply Real.exp_le_exp.2
    linarith
  have hge : Real.exp (-4) ≤ (y0 / p0) ^ p0 * (y1 / p1) ^ p1 * (y2 / p2) ^ p2 := by
    refine hprod.trans ?_
    gcongr
  have hy_eq : (y0 / p0) ^ p0 * (y1 / p1) ^ p1 * (y2 / p2) ^ p2
      = ((p : ℝ) ^ p * ((1 / 50 : ℝ) ^ p0 * (19 / 100 : ℝ) ^ p1 * (79 / 100 : ℝ) ^ p2)) /
        ((p0 : ℝ) ^ p0 * (p1 : ℝ) ^ p1 * (p2 : ℝ) ^ p2) := by
    rw [div_pow, div_pow, div_pow, hy0, hy1, hy2, mul_pow, mul_pow, mul_pow]
    have : (p : ℝ) ^ p = (p : ℝ) ^ p0 * (p : ℝ) ^ p1 * (p : ℝ) ^ p2 := by
      rw [← pow_add, ← pow_add, ← hp]
    rw [this]
    field_simp
  rw [hy_eq, le_div_iff₀ (by positivity)] at hge
  have he : Real.exp 4 * Real.exp (-4) = 1 := by rw [← Real.exp_add]; simp
  have hpos : 0 ≤ (p0 : ℝ) ^ p0 * (p1 : ℝ) ^ p1 * (p2 : ℝ) ^ p2 := by positivity
  nlinarith [Real.exp_pos 4, Real.exp_pos (-4)]

/-- Multinomial lower bound: `p^p ≤ (p+1)(m+1) C(p,m) C(m,p2) p0^p0 p1^p1 p2^p2`. -/
lemma pref_lower (p p0 p1 p2 : ℕ) (hp : p = p0 + p1 + p2) :
    (p : ℝ) ^ p ≤ ((p : ℝ) + 1) * (((p1 + p2 : ℕ) : ℝ) + 1) *
      (((p.choose (p1 + p2) : ℝ) * ((p1 + p2).choose p2 : ℝ)) *
        ((p0 : ℝ) ^ p0 * (p1 : ℝ) ^ p1 * (p2 : ℝ) ^ p2)) := by
  have h1 := le_choose_mul (p1 + p2) p0
  have h2 := le_choose_mul p2 p1
  rw [show p1 + p2 + p0 = p by omega] at h1
  rw [show p2 + p1 = p1 + p2 by omega] at h2
  have e3 := h2
  have hp0 : (0 : ℝ) ≤ (p0 : ℝ) ^ p0 := by positivity
  have hC : (0 : ℝ) ≤ (p.choose (p1 + p2) : ℝ) := by positivity
  calc (p : ℝ) ^ p ≤ ((p : ℝ) + 1) * ((p.choose (p1 + p2) : ℝ) * ((p1 + p2 : ℕ) : ℝ) ^ (p1 + p2) * (p0 : ℝ) ^ p0) := h1
    _ ≤ ((p : ℝ) + 1) * ((p.choose (p1 + p2) : ℝ) * ((((p1 + p2 : ℕ) : ℝ) + 1) *
      (((p1 + p2).choose p2 : ℝ) * (p2 : ℝ) ^ p2 * (p1 : ℝ) ^ p1)) * (p0 : ℝ) ^ p0) := by
        gcongr
    _ = _ := by ring

/-- `C(a,s) σ^s (1-σ)^(a-s) ≤ 1`. -/
lemma choose_sigma_le (a s : ℕ) (hs : s ≤ a) :
    (a.choose s : ℝ) * (59 / 200 : ℝ) ^ s * (141 / 200 : ℝ) ^ (a - s) ≤ 1 := by
  have h := add_pow (59 / 200 : ℝ) (141 / 200) a
  have h1 : (59 / 200 : ℝ) + 141 / 200 = 1 := by norm_num
  rw [h1, one_pow] at h
  have : (a.choose s : ℝ) * (59 / 200 : ℝ) ^ s * (141 / 200 : ℝ) ^ (a - s) ≤
      ∑ m ∈ range (a + 1), (59 / 200 : ℝ) ^ m * (141 / 200 : ℝ) ^ (a - m) * (a.choose m : ℝ) := by
    have := single_le_sum (f := fun m => (59 / 200 : ℝ) ^ m * (141 / 200 : ℝ) ^ (a - m) * (a.choose m : ℝ))
      (s := range (a + 1)) (fun m _ => by positivity) (a := s) (by simp; omega)
    linarith [this, show (a.choose s : ℝ) * (59 / 200 : ℝ) ^ s * (141 / 200 : ℝ) ^ (a - s)
      = (59 / 200 : ℝ) ^ s * (141 / 200 : ℝ) ^ (a - s) * (a.choose s : ℝ) by ring]
  linarith

lemma rpow_nat_le {A : ℝ} (hA : 1 ≤ A) (k : ℕ) (e : ℝ) (h : (k : ℝ) ≤ e) : A ^ k ≤ A ^ e := by
  rw [← Real.rpow_natCast]
  exact Real.rpow_le_rpow_of_exponent_le hA h

lemma rpow_mul_nat {A : ℝ} (hA : 0 ≤ A) (c : ℕ) (t : ℝ) : A ^ ((c : ℝ) * t) = (A ^ c) ^ t := by
  rw [Real.rpow_mul hA, Real.rpow_natCast]

/-- Rounding: the block factors raised to the integer counts are at most `A0^2 (25.08^2)^p`. -/
lemma prod_le (p p0 p1 p2 : ℕ)
    (b0 : 100 * p0 ≤ 2 * p + 200) (b1 : 100 * p1 ≤ 19 * p) (b2 : 100 * p2 ≤ 79 * p) :
    A0 ^ p0 * A1 ^ p1 * A2 ^ p2 ≤ A0 ^ 2 * ((2508 / 100 : ℝ) ^ 2) ^ p := by
  set t : ℝ := (p : ℝ) / 100 with ht
  have ht0 : 0 ≤ t := by positivity
  have d0 : (p0 : ℝ) ≤ ((2 : ℕ) : ℝ) * t + 2 := by
    have : 100 * (p0 : ℝ) ≤ 2 * p + 200 := by exact_mod_cast b0
    rw [ht]; push_cast; linarith
  have d1 : (p1 : ℝ) ≤ ((19 : ℕ) : ℝ) * t := by
    have : 100 * (p1 : ℝ) ≤ 19 * p := by exact_mod_cast b1
    rw [ht]; push_cast; linarith
  have d2 : (p2 : ℝ) ≤ ((79 : ℕ) : ℝ) * t := by
    have : 100 * (p2 : ℝ) ≤ 79 * p := by exact_mod_cast b2
    rw [ht]; push_cast; linarith
  have a0 := A0_pos; have a1 := A1_pos; have a2 := A2_pos
  have s0 := one_le_A0; have s1 := one_le_A1; have s2 := one_le_A2
  have r0 := rpow_nat_le s0 p0 _ d0
  have r1 := rpow_nat_le s1 p1 _ d1
  have r2 := rpow_nat_le s2 p2 _ d2
  rw [Real.rpow_add a0, rpow_mul_nat a0.le] at r0
  rw [rpow_mul_nat a1.le] at r1
  rw [rpow_mul_nat a2.le] at r2
  have r0' : A0 ^ (2 : ℝ) = A0 ^ 2 := by exact_mod_cast Real.rpow_natCast A0 2
  have hX : ((A0 ^ 2) ^ t) * ((A1 ^ 19) ^ t) * ((A2 ^ 79) ^ t) ≤ ((2508 / 100 : ℝ) ^ 2) ^ p := by
    rw [← Real.mul_rpow (by positivity) (by positivity), ← Real.mul_rpow (by positivity) (by positivity)]
    calc (A0 ^ 2 * A1 ^ 19 * A2 ^ 79) ^ t ≤ (((2508 / 100 : ℝ) ^ 2) ^ 100) ^ t :=
          Real.rpow_le_rpow (by positivity) numeric_main ht0
      _ = ((2508 / 100 : ℝ) ^ 2) ^ p := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
          rw [show ((100 : ℕ) : ℝ) * t = (p : ℝ) by rw [ht]; push_cast; ring]
          rw [Real.rpow_natCast]
  have hp0 : 0 ≤ (A0 ^ 2) ^ t := by positivity
  calc A0 ^ p0 * A1 ^ p1 * A2 ^ p2
      ≤ (A0 ^ (2 : ℝ) * (A0 ^ 2) ^ t) * (A1 ^ 19) ^ t * (A2 ^ 79) ^ t := by
        have := Real.rpow_natCast A0 p0
        gcongr
        · rw [mul_comm]; exact_mod_cast r0
    _ = A0 ^ 2 * (((A0 ^ 2) ^ t) * ((A1 ^ 19) ^ t) * ((A2 ^ 79) ^ t)) := by rw [r0']; ring
    _ ≤ _ := by gcongr

lemma blockProd (p0 p1 p2 : ℕ) :
    A0 ^ p0 * A1 ^ p1 * A2 ^ p2 * (6 ^ p1 * 15 ^ p2) =
      (4 : ℝ) ^ (6 * p0 + 5 * p1 + 4 * p2) * (200 / 59 : ℝ) ^ (p1 + 2 * p2) *
        (200 / 141 : ℝ) ^ (6 * p0 + 5 * p1 + 4 * p2) *
        ((1 / 50 : ℝ) ^ p0 * (19 / 100 : ℝ) ^ p1 * (79 / 100 : ℝ) ^ p2) := by
  have e0 : A0 = (800 / 141 : ℝ) ^ 6 * (1 / 50) := by unfold A0; norm_num
  have e1 : A1 = (800 / 141 : ℝ) ^ 5 * (200 / 59) * (19 / 100) / 6 := by unfold A1; norm_num
  have e2 : A2 = (800 / 141 : ℝ) ^ 4 * (200 / 59) ^ 2 * (79 / 100) / 15 := by unfold A2; norm_num
  rw [e0, e1, e2]
  have key : ∀ N : ℕ, (4 : ℝ) ^ N * (200 / 141 : ℝ) ^ N = (800 / 141 : ℝ) ^ N := by
    intro N; rw [← mul_pow]; norm_num
  have rhs : (4 : ℝ) ^ (6 * p0 + 5 * p1 + 4 * p2) * (200 / 59 : ℝ) ^ (p1 + 2 * p2) *
        (200 / 141 : ℝ) ^ (6 * p0 + 5 * p1 + 4 * p2) *
        ((1 / 50 : ℝ) ^ p0 * (19 / 100 : ℝ) ^ p1 * (79 / 100 : ℝ) ^ p2)
      = (800 / 141 : ℝ) ^ (6 * p0 + 5 * p1 + 4 * p2) * (200 / 59 : ℝ) ^ (p1 + 2 * p2) *
        ((1 / 50 : ℝ) ^ p0 * (19 / 100 : ℝ) ^ p1 * (79 / 100 : ℝ) ^ p2) := by
    rw [← key]; ring
  rw [rhs]
  generalize (800 / 141 : ℝ) = x
  generalize (200 / 59 : ℝ) = u
  simp only [mul_pow, div_pow, ← pow_mul, pow_add]
  field_simp

theorem exponent_core (p p0 p1 p2 : ℕ) (hp : p = p0 + p1 + p2) (hp100 : 100 ≤ p)
    (h0 : 2 ≤ p0) (h1 : 0 < p1) (h2 : 0 < p2)
    (b0 : 100 * p0 ≤ 2 * p + 200) (b1 : 100 * p1 ≤ 19 * p) (b2 : 100 * p2 ≤ 79 * p) :
    (4 : ℝ) ^ (6 * p - (p1 + 2 * p2)) * ((6 * p).choose (p1 + 2 * p2) : ℝ) ≤
      ((p : ℝ) + 1) * (((p1 + p2 : ℕ) : ℝ) + 1) * Real.exp 4 * (A0 ^ p0 * A1 ^ p1 * A2 ^ p2) *
        (((p.choose (p1 + p2) : ℝ) * ((p1 + p2).choose p2 : ℝ)) * (6 ^ p1 * 15 ^ p2)) := by
  set Q : ℝ := (p.choose (p1 + p2) : ℝ) * ((p1 + p2).choose p2 : ℝ) with hQ
  set B : ℝ := (1 / 50 : ℝ) ^ p0 * (19 / 100 : ℝ) ^ p1 * (79 / 100 : ℝ) ^ p2 with hB
  set Pk : ℝ := (p0 : ℝ) ^ p0 * (p1 : ℝ) ^ p1 * (p2 : ℝ) ^ p2 with hPk
  set C : ℝ := ((6 * p).choose (p1 + 2 * p2) : ℝ) with hC
  have pl := pref_lower p p0 p1 p2 hp
  have g3 := gibbs3 p p0 p1 p2 hp hp100 h0 h1 h2 b0 b1 b2
  have hpp : (0 : ℝ) < (p : ℝ) ^ p := by
    have : (0 : ℝ) < p := by exact_mod_cast (by omega : 0 < p)
    positivity
  have hB0 : 0 ≤ B := by positivity
  have hQ0 : 0 ≤ Q := by positivity
  have hPk0 : 0 ≤ Pk := by positivity
  have star : 1 ≤ ((p : ℝ) + 1) * (((p1 + p2 : ℕ) : ℝ) + 1) * Real.exp 4 * (Q * B) := by
    have : (p : ℝ) ^ p ≤ (((p : ℝ) + 1) * (((p1 + p2 : ℕ) : ℝ) + 1) * Real.exp 4 * (Q * B)) * (p : ℝ) ^ p := by
      calc (p : ℝ) ^ p ≤ ((p : ℝ) + 1) * (((p1 + p2 : ℕ) : ℝ) + 1) * (Q * Pk) := pl
        _ ≤ ((p : ℝ) + 1) * (((p1 + p2 : ℕ) : ℝ) + 1) * (Q * (Real.exp 4 * ((p : ℝ) ^ p * B))) := by
            gcongr
        _ = _ := by ring
    by_contra hlt
    push Not at hlt
    nlinarith
  -- the binomial bound
  have hs : p1 + 2 * p2 ≤ 6 * p := by omega
  have cs := choose_sigma_le (6 * p) (p1 + 2 * p2) hs
  have hL : 6 * p - (p1 + 2 * p2) = 6 * p0 + 5 * p1 + 4 * p2 := by omega
  rw [hL] at cs ⊢
  have hCle : C ≤ (200 / 59 : ℝ) ^ (p1 + 2 * p2) * (200 / 141 : ℝ) ^ (6 * p0 + 5 * p1 + 4 * p2) := by
    have hpos : (0 : ℝ) < (59 / 200 : ℝ) ^ (p1 + 2 * p2) * (141 / 200 : ℝ) ^ (6 * p0 + 5 * p1 + 4 * p2) := by
      positivity
    have e : (200 / 59 : ℝ) ^ (p1 + 2 * p2) * (200 / 141 : ℝ) ^ (6 * p0 + 5 * p1 + 4 * p2) =
        1 / ((59 / 200 : ℝ) ^ (p1 + 2 * p2) * (141 / 200 : ℝ) ^ (6 * p0 + 5 * p1 + 4 * p2)) := by
      rw [one_div, mul_inv, ← inv_pow, ← inv_pow]; norm_num
    rw [e, le_div_iff₀ hpos]
    have hL' : 6 * p - (p1 + 2 * p2) = 6 * p0 + 5 * p1 + 4 * p2 := hL
    simpa [hC, mul_assoc, hL'] using cs
  have hI := blockProd p0 p1 p2
  have h4 : (0 : ℝ) ≤ (4 : ℝ) ^ (6 * p0 + 5 * p1 + 4 * p2) := by positivity
  have hCn : 0 ≤ C := by positivity
  calc (4 : ℝ) ^ (6 * p0 + 5 * p1 + 4 * p2) * C
      ≤ (4 : ℝ) ^ (6 * p0 + 5 * p1 + 4 * p2) * C *
          (((p : ℝ) + 1) * (((p1 + p2 : ℕ) : ℝ) + 1) * Real.exp 4 * (Q * B)) :=
        le_mul_of_one_le_right (by positivity) star
    _ = ((p : ℝ) + 1) * (((p1 + p2 : ℕ) : ℝ) + 1) * Real.exp 4 * Q *
          ((4 : ℝ) ^ (6 * p0 + 5 * p1 + 4 * p2) * C * B) := by ring
    _ ≤ ((p : ℝ) + 1) * (((p1 + p2 : ℕ) : ℝ) + 1) * Real.exp 4 * Q *
          ((4 : ℝ) ^ (6 * p0 + 5 * p1 + 4 * p2) * ((200 / 59 : ℝ) ^ (p1 + 2 * p2) *
            (200 / 141 : ℝ) ^ (6 * p0 + 5 * p1 + 4 * p2)) * B) := by
        gcongr
    _ = _ := by
        rw [show (4 : ℝ) ^ (6 * p0 + 5 * p1 + 4 * p2) * ((200 / 59 : ℝ) ^ (p1 + 2 * p2) *
            (200 / 141 : ℝ) ^ (6 * p0 + 5 * p1 + 4 * p2)) * B
            = A0 ^ p0 * A1 ^ p1 * A2 ^ p2 * (6 ^ p1 * 15 ^ p2) by rw [hI]; ring]
        ring

/-- The rounded parameters `p1 = ⌊0.19 p⌋`, `p2 = ⌊0.79 p⌋`. -/
def P1 (p : ℕ) : ℕ := 19 * p / 100
/-- `p2 = ⌊0.79 p⌋`. -/
def P2 (p : ℕ) : ℕ := 79 * p / 100
/-- `p0 = p - p1 - p2`. -/
def P0 (p : ℕ) : ℕ := p - P1 p - P2 p
/-- The number `s = p1 + 2 p2` of points of `U1` inside the packing. -/
def Ss (p : ℕ) : ℕ := P1 p + 2 * P2 p
/-- The packing prefactor `C(p,p1+p2) C(p1+p2,p2) 6^p1 15^p2`. -/
noncomputable def Pref (p : ℕ) : ℝ :=
  ((p.choose (P1 p + P2 p) : ℝ) * ((P1 p + P2 p).choose (P2 p) : ℝ)) * (6 ^ P1 p * 15 ^ P2 p)

/-- Exponent bound for the rounded parameters, `p ≥ 100`:
`4^(6p-s) C(6p,s) ≤ (p+1)^2 e^4 A_0^2 (25.08^2)^p Pref`. -/
theorem exponent_bound (p : ℕ) (hp : 100 ≤ p) :
    (4 : ℝ) ^ (6 * p - Ss p) * ((6 * p).choose (Ss p) : ℝ) ≤
      (((p : ℝ) + 1) ^ 2 * Real.exp 4 * A0 ^ 2) * ((2508 / 100 : ℝ) ^ 2) ^ p * Pref p := by
  have h1 : 100 * P1 p ≤ 19 * p := by unfold P1; omega
  have h2 : 100 * P2 p ≤ 79 * p := by unfold P2; omega
  have h1' : 19 * p < 100 * (P1 p + 1) := by unfold P1; omega
  have h2' : 79 * p < 100 * (P2 p + 1) := by unfold P2; omega
  have hp0 : p = P0 p + P1 p + P2 p := by unfold P0; omega
  have b0 : 100 * P0 p ≤ 2 * p + 200 := by unfold P0; omega
  have hc := exponent_core p (P0 p) (P1 p) (P2 p) hp0 hp (by unfold P0; omega) (by omega) (by omega)
    b0 h1 h2
  have hpr := prod_le p (P0 p) (P1 p) (P2 p) b0 h1 h2
  have hm : ((P1 p + P2 p : ℕ) : ℝ) + 1 ≤ (p : ℝ) + 1 := by
    have : P1 p + P2 p ≤ p := by omega
    have : ((P1 p + P2 p : ℕ) : ℝ) ≤ p := by exact_mod_cast this
    linarith
  have hQ : 0 ≤ ((p.choose (P1 p + P2 p) : ℝ) * ((P1 p + P2 p).choose (P2 p) : ℝ)) * (6 ^ P1 p * 15 ^ P2 p) := by
    positivity
  have hs : Ss p = P1 p + 2 * P2 p := rfl
  rw [hs]
  unfold Pref
  refine hc.trans ?_
  have e4 := Real.exp_pos 4
  have a0 := A0_pos; have a1 := A1_pos; have a2 := A2_pos
  calc ((p : ℝ) + 1) * (((P1 p + P2 p : ℕ) : ℝ) + 1) * Real.exp 4 * (A0 ^ P0 p * A1 ^ P1 p * A2 ^ P2 p) *
        (((p.choose (P1 p + P2 p) : ℝ) * ((P1 p + P2 p).choose (P2 p) : ℝ)) * (6 ^ P1 p * 15 ^ P2 p))
      ≤ ((p : ℝ) + 1) * ((p : ℝ) + 1) * Real.exp 4 * (A0 ^ 2 * ((2508 / 100 : ℝ) ^ 2) ^ p) *
        (((p.choose (P1 p + P2 p) : ℝ) * ((P1 p + P2 p).choose (P2 p) : ℝ)) * (6 ^ P1 p * 15 ^ P2 p)) := by
        gcongr
    _ = _ := by ring

end U01C7
