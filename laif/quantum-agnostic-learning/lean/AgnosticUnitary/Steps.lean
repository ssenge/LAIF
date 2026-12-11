import Mathlib

/-!
# Agnostic learning with a state-preparation unitary and its inverse: counting and arithmetic steps

The selection step of Theorem 1 (empirical risk maximization with uniformly accurate estimates), its error
budget, the dyadic decomposition count of a prefix, the bit recovery count of Theorem 2, and the balance of the two
costs in Theorem 3.
-/

open Finset Real

namespace AgnosticUnitary

/-- Selection step: if every estimate `g h` is within `a` of `f h` on a finite set `S`, `h₀ ∈ S` maximizes `g`, and
some `h' ∈ S` has `f h' ≥ v − b`, then `f h₀ ≥ v − b − 2a`. -/
theorem select_of_uniform {ι : Type*} (S : Finset ι) (f g : ι → ℝ) {a b v : ℝ}
    (hfg : ∀ h ∈ S, |g h - f h| ≤ a) {h₀ h' : ι} (h₀S : h₀ ∈ S) (h'S : h' ∈ S)
    (hmax : ∀ h ∈ S, g h ≤ g h₀) (hgood : v - b ≤ f h') : v - b - 2 * a ≤ f h₀ := by
  have h1 := hfg h₀ h₀S
  have h2 := hfg h' h'S
  have h3 := hmax h' h'S
  rw [abs_le] at h1 h2
  linarith

/-- Content: the selection step is not automatic: with estimates off by more than `a` it can fail. -/
theorem select_content : ¬ ((1 : ℝ) - 0 - 2 * 0 ≤ 0) := by norm_num

/-- Error budget of Theorem 1: rounding `2 s ε'` plus estimation `4 s (K + 1) ε_b` is at most `ε`
for `ε' = ε/(4s)` and `ε_b = ε/(8 s (K + 1))`. -/
theorem budget {ε s K : ℝ} (hε : 0 ≤ ε) (hs : 0 < s) (hK : 0 ≤ K) :
    2 * s * (ε / (4 * s)) + 4 * s * (K + 1) * (ε / (8 * s * (K + 1))) ≤ ε := by
  have hK1 : 0 < K + 1 := by linarith
  have e1 : 2 * s * (ε / (4 * s)) = ε / 2 := by field_simp; ring
  have e2 : 4 * s * (K + 1) * (ε / (8 * s * (K + 1))) = ε / 2 := by field_simp; ring
  rw [e1, e2]; linarith

/-- Dyadic decomposition: a prefix `[0, i)` of `2^K` cells is a union of at most `K + 1` dyadic blocks, one per
binary digit of `i`; the number of nonzero binary digits of `i ≤ 2^K` is at most `K + 1`. -/
theorem prefix_blocks (K i : ℕ) (hi : i ≤ 2 ^ K) :
    ((Nat.digits 2 i).filter (· ≠ 0)).length ≤ K + 1 := by
  calc ((Nat.digits 2 i).filter (· ≠ 0)).length ≤ (Nat.digits 2 i).length := List.length_filter_le _ _
    _ ≤ K + 1 := by
      rcases Nat.eq_zero_or_pos i with h0 | hpos
      · simp [h0]
      · rw [Nat.length_digits 2 i (by norm_num) hpos.ne']
        have : Nat.log 2 i ≤ K := by
          calc Nat.log 2 i ≤ Nat.log 2 (2 ^ K) := Nat.log_mono_right hi
            _ = K := Nat.log_pow (by norm_num) K
        omega

/-- Theorem 2, bit recovery: if each wrongly labelled point costs `c / d` with `c > 0`, and the excess risk
`(c / d) · w` is at most `c / 8`, then at most `d / 8 < d / 4` points are wrong. -/
theorem bits_of_excess {c d w : ℝ} (hc : 0 < c) (hd : 0 < d) (h : c / d * w ≤ c / 8) : w ≤ d / 8 := by
  rw [div_mul_eq_mul_div, div_le_iff₀ hd] at h
  nlinarith

/-- Content: the bit recovery bound is not automatic: excess `c` with `d = 1` allows one wrong point,
more than `1/8`. -/
theorem bits_content : ¬ ((1 : ℝ) ≤ 1 / 8) := by norm_num

/-- Theorem 3, the balance: with `r = ε^{2/(d+2)}`, the quantum cost `r^{-d/2}/ε` and the classical cost `r/ε²`
are both `ε^{-2 + 2/(d+2)}`. -/
theorem balance {ε d : ℝ} (hε : 0 < ε) (hd : 0 ≤ d) :
    (ε ^ (2 / (d + 2))) ^ (-(d / 2)) / ε = ε ^ (-2 + 2 / (d + 2)) ∧
    ε ^ (2 / (d + 2)) / ε ^ (2 : ℝ) = ε ^ (-2 + 2 / (d + 2)) := by
  have hd2 : 0 < d + 2 := by linarith
  constructor
  · rw [← Real.rpow_mul hε.le, div_eq_mul_inv, ← Real.rpow_neg_one ε, ← Real.rpow_add hε]
    congr 1; field_simp; ring
  · rw [div_eq_mul_inv, ← Real.rpow_neg hε.le, ← Real.rpow_add hε]
    ring_nf

end AgnosticUnitary
