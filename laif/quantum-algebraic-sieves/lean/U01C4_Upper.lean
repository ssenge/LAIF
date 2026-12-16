import Mathlib
import U01C4_Num
import U01C4_Choice
import U01C4_Multi

/-!
# Claim C4, the upper bound for the 3-set packing exponent

`Pprob n n1 p0 p1 p2` is the probability that a fixed `p`-packing of 3-sets in a universe of
size `n` is a `(p0,p1,p2)`-packing for a uniformly random subset of size `n1`, and
`Lexp p0 p1 p2 = 3 p0 + 2 p1 + p2`. For every `u > 0`, some admissible parameters give
`2^L / sqrt P ≤ sqrt((3p+1)(p+1)(p+2)/2) * (8 sqrt (Phi u))^p`.
-/

namespace U01C4
open Finset

/-- The exponent `L = 3 p0 + 2 p1 + p2`. -/
def Lexp (p0 p1 p2 : ℕ) : ℕ := 3 * p0 + 2 * p1 + p2

/-- The probability that a fixed packing of `p = p0+p1+p2` triples meets a random `n1`-subset of
an `n`-set so that exactly `p1` triples meet it in one point and `p2` in two points. -/
noncomputable def Pprob (n n1 p0 p1 p2 : ℕ) : ℝ :=
  (mult p0 p1 p2 : ℝ) * 3 ^ p1 * 3 ^ p2 *
    ((n - 3 * (p0 + p1 + p2)).choose (n1 - (p1 + 2 * p2)) : ℝ) / (n.choose n1 : ℝ)

lemma choose_mul_pow_le (N X : ℕ) {u : ℝ} (hu : 0 ≤ u) (hX : X ≤ N) :
    (N.choose X : ℝ) * u ^ X ≤ (1 + u) ^ N := by
  have h : (u + 1) ^ N = ∑ j ∈ range (N + 1), u ^ j * 1 ^ (N - j) * (N.choose j : ℝ) :=
    add_pow _ _ _
  rw [add_comm, h]
  have := single_le_sum (f := fun j => u ^ j * 1 ^ (N - j) * (N.choose j : ℝ))
    (fun j _ => by positivity) (mem_range.2 (Nat.lt_succ_of_le hX))
  simp only [one_pow, mul_one] at this ⊢
  rw [mul_comm]; exact this

set_option maxHeartbeats 2000000 in
theorem upper_bound {p n : ℕ} (hp : 1 ≤ p) (hn : 3 * p ≤ n) {u : ℝ} (hu : 0 < u) :
    ∃ p0 p1 p2 n1 : ℕ, p0 + p1 + p2 = p ∧ p1 + 2 * p2 ≤ n1 ∧
      n1 - (p1 + 2 * p2) ≤ n - 3 * p ∧ 0 < Pprob n n1 p0 p1 p2 ∧
      (2 : ℝ) ^ (Lexp p0 p1 p2) / √(Pprob n n1 p0 p1 p2) ≤
        √((3 * p + 1) * (((p + 1) * (p + 2) : ℝ) / 2)) * (8 * √(Phi u)) ^ p := by
  have hω0 : (0 : ℝ) ≤ 1 / 64 := by norm_num
  have hω1 : (0 : ℝ) ≤ 3 * u / 16 := by positivity
  have hω2 : (0 : ℝ) ≤ 3 * u ^ 2 / 4 := by positivity
  obtain ⟨p0, p1, p2, hsum, hmax⟩ := exists_max_term hω0 hω1 hω2 p
  set X := p1 + 2 * p2 with hX
  have hXN : X ≤ 3 * p := by omega
  obtain ⟨n1, hn1a, hn1b, hn1c⟩ := exists_split (n := n) hXN hn
  refine ⟨p0, p1, p2, n1, hsum, hn1a, hn1b, ?_⟩
  subst hsum
  set p := p0 + p1 + p2 with hpdef
  have hbin1 : 0 < (n - 3 * p).choose (n1 - X) := Nat.choose_pos hn1b
  have hbin2 : 0 < n.choose n1 := Nat.choose_pos (by omega)
  have hmpos : (0 : ℝ) < mult p0 p1 p2 := by exact_mod_cast mult_pos p0 p1 p2
  have hPpos : 0 < Pprob n n1 p0 p1 p2 := by
    unfold Pprob; positivity
  refine ⟨hPpos, ?_⟩
  have hD : 0 < D u := D_pos hu.le
  have hPhi : 0 < Phi u := by
    unfold Phi; exact div_pos (by positivity) hD
  -- real quantities
  set m : ℝ := (mult p0 p1 p2 : ℝ) with hm
  set cc : ℝ := ((n - 3 * p).choose (n1 - X) : ℝ) with hcc
  set cn : ℝ := (n.choose n1 : ℝ) with hcn
  set c : ℝ := ((3 * p).choose X : ℝ) with hc
  have hccpos : 0 < cc := by rw [hcc]; exact_mod_cast hbin1
  have hcnpos : 0 < cn := by rw [hcn]; exact_mod_cast hbin2
  have hcpos : 0 < c := by rw [hc]; exact_mod_cast Nat.choose_pos hXN
  have hsplit : cn ≤ ((3 * p : ℝ) + 1) * (c * cc) := by
    have := hn1c
    rw [hcn, hc, hcc]; exact_mod_cast this
  have hPeq : Pprob n n1 p0 p1 p2 = m * 3 ^ p1 * 3 ^ p2 * cc / cn := rfl
  set T : ℝ := m * 3 ^ p1 * 3 ^ p2 with hT
  have hTpos : 0 < T := by positivity
  -- identity for the weights
  have hE : (1 / 64 : ℝ) ^ p0 * (3 * u / 16) ^ p1 * (3 * u ^ 2 / 4) ^ p2 * 4 ^ (Lexp p0 p1 p2)
      = 3 ^ p1 * 3 ^ p2 * u ^ X := by
    have h4 : (4 : ℝ) ^ (Lexp p0 p1 p2) = 64 ^ p0 * 16 ^ p1 * 4 ^ p2 := by
      unfold Lexp
      rw [pow_add, pow_add, pow_mul, pow_mul]; norm_num
    rw [h4, hX, pow_add, pow_mul]
    simp only [div_pow, mul_pow, one_pow]
    field_simp
  have hsumw : (1 / 64 : ℝ) + 3 * u / 16 + 3 * u ^ 2 / 4 = D u / 64 := by unfold D; ring
  have h4pos : (0 : ℝ) < 4 ^ (Lexp p0 p1 p2) := by positivity
  rw [hsumw] at hmax
  -- hmax : (D/64)^p * 2 ≤ (p+1)(p+2) * (m * w0^p0 * w1^p1 * w2^p2)
  have hmax2 : (D u) ^ p * 4 ^ (Lexp p0 p1 p2) * 2 ≤ ((p + 1) * (p + 2) : ℝ) * 64 ^ p * (T * u ^ X) := by
    have hh := mul_le_mul_of_nonneg_right hmax h4pos.le
    have e : (m * (1 / 64 : ℝ) ^ p0 * (3 * u / 16) ^ p1 * (3 * u ^ 2 / 4) ^ p2) * 4 ^ (Lexp p0 p1 p2)
        = T * u ^ X := by
      rw [hT]; linear_combination m * hE
    have e2 : ((p + 1) * (p + 2) : ℝ) * (m * (1 / 64 : ℝ) ^ p0 * (3 * u / 16) ^ p1 * (3 * u ^ 2 / 4) ^ p2)
        * 4 ^ (Lexp p0 p1 p2) = ((p + 1) * (p + 2) : ℝ) * (T * u ^ X) := by
      rw [mul_assoc, e]
    have e3 : (D u / 64) ^ p = D u ^ p / 64 ^ p := div_pow _ _ _
    rw [e3] at hh
    have h64 : (0 : ℝ) < 64 ^ p := by positivity
    have : D u ^ p / 64 ^ p * 2 * 4 ^ (Lexp p0 p1 p2) ≤ ((p + 1) * (p + 2) : ℝ) * (T * u ^ X) := by
      calc _ ≤ _ := hh
        _ = _ := e2
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, div_le_iff₀ h64] at this
    nlinarith
  have hcu : c * u ^ X ≤ (1 + u) ^ (3 * p) := choose_mul_pow_le (3 * p) X hu.le hXN
  -- 4^L / P ≤ (3p+1) K (64 Phi)^p
  have hkey : (4 : ℝ) ^ (Lexp p0 p1 p2) / Pprob n n1 p0 p1 p2 ≤
      ((3 * p + 1) * (((p + 1) * (p + 2) : ℝ) / 2)) * (64 * Phi u) ^ p := by
    rw [hPeq, div_div_eq_mul_div, div_le_iff₀ (by positivity)]
    -- 4^L * cn ≤ ... * (T * cc)
    have hA : (4 : ℝ) ^ (Lexp p0 p1 p2) * cn ≤
        (4 : ℝ) ^ (Lexp p0 p1 p2) * (((3 * p : ℝ) + 1) * (c * cc)) :=
      mul_le_mul_of_nonneg_left hsplit h4pos.le
    have hDp : 0 < D u ^ p := by positivity
    have hPhip : (64 * Phi u) ^ p * D u ^ p = 64 ^ p * (1 + u) ^ (3 * p) := by
      rw [← mul_pow, pow_mul]
      unfold Phi
      rw [← mul_pow]
      congr 1
      field_simp
    -- Goal: 4^L * cn ≤ A * (64 Phi)^p * (T * cc), where A = (3p+1) * K
    set K : ℝ := ((p + 1) * (p + 2) : ℝ) / 2 with hK
    have hKpos : 0 < K := by positivity
    have hupos : 0 < u ^ X := by positivity
    have h1 : c * u ^ X * (4 ^ (Lexp p0 p1 p2) * D u ^ p) ≤
        (1 + u) ^ (3 * p) * (K * 64 ^ p * T * u ^ X) :=
      mul_le_mul hcu (by rw [hK]; nlinarith [hmax2]) (by positivity) (by positivity)
    have hfin : 4 ^ (Lexp p0 p1 p2) * c ≤ K * (64 * Phi u) ^ p * T := by
      refine le_of_mul_le_mul_right ?_ (mul_pos hDp hupos)
      calc 4 ^ (Lexp p0 p1 p2) * c * (D u ^ p * u ^ X)
          = c * u ^ X * (4 ^ (Lexp p0 p1 p2) * D u ^ p) := by ring
        _ ≤ (1 + u) ^ (3 * p) * (K * 64 ^ p * T * u ^ X) := h1
        _ = K * T * u ^ X * ((64 * Phi u) ^ p * D u ^ p) := by rw [hPhip]; ring
        _ = K * (64 * Phi u) ^ p * T * (D u ^ p * u ^ X) := by ring
    calc (4 : ℝ) ^ (Lexp p0 p1 p2) * cn
        ≤ 4 ^ (Lexp p0 p1 p2) * (((3 * p : ℝ) + 1) * (c * cc)) := hA
      _ = ((3 * p : ℝ) + 1) * cc * (4 ^ (Lexp p0 p1 p2) * c) := by ring
      _ ≤ ((3 * p : ℝ) + 1) * cc * (K * (64 * Phi u) ^ p * T) :=
          mul_le_mul_of_nonneg_left hfin (by positivity)
      _ = ((3 * p + 1) * K) * (64 * Phi u) ^ p * (T * cc) := by ring
  -- take square roots
  have hsq : ((2 : ℝ) ^ (Lexp p0 p1 p2) / √(Pprob n n1 p0 p1 p2)) ^ 2 =
      (4 : ℝ) ^ (Lexp p0 p1 p2) / Pprob n n1 p0 p1 p2 := by
    rw [div_pow, Real.sq_sqrt hPpos.le, ← pow_mul, mul_comm, pow_mul]; norm_num
  have hrhs : (√((3 * p + 1) * (((p + 1) * (p + 2) : ℝ) / 2)) * (8 * √(Phi u)) ^ p) ^ 2 =
      ((3 * p + 1) * (((p + 1) * (p + 2) : ℝ) / 2)) * (64 * Phi u) ^ p := by
    rw [mul_pow, Real.sq_sqrt (by positivity), ← pow_mul, mul_comm p 2, pow_mul, mul_pow,
      Real.sq_sqrt hPhi.le]; norm_num
  have hnn : 0 ≤ √((3 * p + 1) * (((p + 1) * (p + 2) : ℝ) / 2)) * (8 * √(Phi u)) ^ p := by positivity
  by_contra hcon
  push Not at hcon
  have := mul_self_lt_mul_self hnn hcon
  nlinarith [hsq, hrhs, hkey]

end U01C4
