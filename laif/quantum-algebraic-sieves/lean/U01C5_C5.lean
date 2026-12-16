import Mathlib
import U01C5_Main
import U01C5_Grover

/-!
The packing algorithm: assembled statements.

Part (a): a nonzero sieve value certifies a packing of the required size.
Part (b): when a packing exists, one evaluation succeeds with probability at least
`0.7 * P_lb` (theorem `succ_prob`).
Part (c): amplitude amplification with `m = ⌈1/√ε0⌉` randomized iterations succeeds in a round
with probability at least `1/4`, and twelve rounds fail with probability below `0.032`.
Part (d): the oracle cost times `2^ℓ` is `O(p^{3/2} 5.976^p)`.
-/

namespace U01C5

open Finset
open scoped Classical

noncomputable section

/-- A round with `m = ⌈1/√ε0⌉` randomized iterations succeeds with probability at least `1/4`
whenever the true initial success probability `ε` lies in `[ε0, 3/4]`. -/
theorem amplify (ε0 ε : ℝ) (h0 : 0 < ε0) (h1 : ε0 ≤ ε) (h2 : ε ≤ 3 / 4) :
    ∃ θ : ℝ, 0 < θ ∧ θ < Real.pi / 2 ∧ Real.sin θ ^ 2 = ε ∧
      1 / 4 ≤ gAvg θ ⌈1 / Real.sqrt ε0⌉₊ ∧
      ((⌈1 / Real.sqrt ε0⌉₊ : ℕ) : ℝ) ≤ 1 / Real.sqrt ε0 + 1 := by
  have hε : 0 < ε := lt_of_lt_of_le h0 h1
  have hsq : 0 < Real.sqrt ε := Real.sqrt_pos.2 hε
  have hsq1 : Real.sqrt ε < 1 := by
    rw [Real.sqrt_lt' one_pos]; linarith
  have hs0 : 0 < Real.sqrt ε0 := Real.sqrt_pos.2 h0
  set m := ⌈1 / Real.sqrt ε0⌉₊ with hm
  have hmge : 1 / Real.sqrt ε0 ≤ m := Nat.le_ceil _
  have hmpos : 0 < m := by
    have : (0 : ℝ) < m := lt_of_lt_of_le (by positivity) hmge
    exact_mod_cast this
  have hθs : Real.sin (Real.arcsin (Real.sqrt ε)) = Real.sqrt ε :=
    Real.sin_arcsin (by linarith) hsq1.le
  have hθ0 : 0 < Real.arcsin (Real.sqrt ε) := Real.arcsin_pos.2 hsq
  have hθ1 : Real.arcsin (Real.sqrt ε) < Real.pi / 2 := by
    have := Real.arcsin_lt_pi_div_two.2 hsq1; exact this
  have hsin2 : Real.sin (Real.arcsin (Real.sqrt ε)) ^ 2 = ε := by
    rw [hθs, Real.sq_sqrt hε.le]
  have hm1 : 1 ≤ (m : ℝ) * Real.sqrt ε0 := by
    have := mul_le_mul_of_nonneg_right hmge hs0.le
    rwa [one_div, inv_mul_cancel₀ hs0.ne'] at this
  have hang := angle_cond _ ε0 m hθ0 hθ1 h0 (by rw [hsin2]; exact h1) (by rw [hsin2]; exact h2) hm1
  refine ⟨_, hθ0, hθ1, hsin2, gAvg_ge _ m hmpos hang, ?_⟩
  exact (Nat.ceil_lt_add_one (by positivity)).le

/-- The number `1/√(0.7 P)` is at most `1.2/√P`. -/
lemma inv_sqrt_scale (P : ℝ) (hP : 0 < P) :
    1 / Real.sqrt (7 / 10 * P) ≤ (6 / 5) * (1 / Real.sqrt P) := by
  have h1 : (5 / 6 : ℝ) * Real.sqrt P ≤ Real.sqrt (7 / 10 * P) := by
    rw [show (5 / 6 : ℝ) = Real.sqrt ((5 / 6) ^ 2) by rw [Real.sqrt_sq (by norm_num)],
      ← Real.sqrt_mul (by norm_num)]
    exact Real.sqrt_le_sqrt (by nlinarith)
  have hs : 0 < Real.sqrt P := Real.sqrt_pos.2 hP
  rw [div_le_iff₀ (lt_of_lt_of_le (by positivity) h1)]
  calc (1 : ℝ) = (6 / 5) * (1 / Real.sqrt P) * ((5 / 6) * Real.sqrt P) := by field_simp
    _ ≤ (6 / 5) * (1 / Real.sqrt P) * Real.sqrt (7 / 10 * P) := by gcongr

/-- Total classical-oracle cost of the amplified search: twelve rounds, each with at most
`m + 1` oracle calls of cost `2^ℓ`. -/
theorem total_cost (p p1 p2 : ℕ) (hp : 1300 ≤ p)
    (hx1 : (0.1658 : ℝ) * p - 1 < p1) (hx2 : (p1 : ℝ) ≤ 0.1658 * p)
    (hy1 : (0.8216 : ℝ) * p - 1 < p2) (hy2 : (p2 : ℝ) ≤ 0.8216 * p) :
    12 * (((⌈1 / Real.sqrt (7 / 10 * Plb p p1 p2)⌉₊ : ℕ) : ℝ) + 1) *
        (2 : ℝ) ^ (4 * (p - p1 - p2) + 3 * p1 + 2 * p2) ≤
      12 * (2 * (2 : ℝ) ^ (4 * (p - p1 - p2) + 3 * p1 + 2 * p2) +
        (6 / 5) * (Real.sqrt (9 * (p : ℝ) ^ 3) * (5.976 : ℝ) ^ p)) := by
  have hpr : (1300 : ℝ) ≤ p := by exact_mod_cast hp
  have hle1 : p1 + p2 ≤ p := by
    have : ((p1 + p2 : ℕ) : ℝ) ≤ p := by push_cast; linarith
    exact_mod_cast this
  have hP := Plb_pos p p1 p2 hle1 (Nat.le_add_left _ _) (by
    have : ((p1 + 2 * p2 : ℕ) : ℝ) ≤ ((4 * p : ℕ) : ℝ) := by push_cast; linarith
    exact_mod_cast this)
  have hc := cost_bound p p1 p2 hp hx1 hx2 hy1 hy2
  have hsc := inv_sqrt_scale _ hP
  set ℓ := 4 * (p - p1 - p2) + 3 * p1 + 2 * p2
  have h2l : (0 : ℝ) < (2 : ℝ) ^ ℓ := by positivity
  have hceil : (((⌈1 / Real.sqrt (7 / 10 * Plb p p1 p2)⌉₊ : ℕ) : ℝ)) ≤
      1 / Real.sqrt (7 / 10 * Plb p p1 p2) + 1 := (Nat.ceil_lt_add_one (by positivity)).le
  have hs : 0 < Real.sqrt (Plb p p1 p2) := Real.sqrt_pos.2 hP
  have e : (2 : ℝ) ^ ℓ * (1 / Real.sqrt (Plb p p1 p2)) = (2 : ℝ) ^ ℓ / Real.sqrt (Plb p p1 p2) := by ring
  have key : (2 : ℝ) ^ ℓ * (1 / Real.sqrt (7 / 10 * Plb p p1 p2)) ≤
      (6 / 5) * (Real.sqrt (9 * (p : ℝ) ^ 3) * (5.976 : ℝ) ^ p) := by
    calc (2 : ℝ) ^ ℓ * (1 / Real.sqrt (7 / 10 * Plb p p1 p2))
        ≤ (2 : ℝ) ^ ℓ * ((6 / 5) * (1 / Real.sqrt (Plb p p1 p2))) :=
          mul_le_mul_of_nonneg_left hsc h2l.le
      _ = (6 / 5) * ((2 : ℝ) ^ ℓ / Real.sqrt (Plb p p1 p2)) := by ring
      _ ≤ (6 / 5) * (Real.sqrt (9 * (p : ℝ) ^ 3) * (5.976 : ℝ) ^ p) := by gcongr
  have := mul_le_mul_of_nonneg_right (add_le_add_right hceil 1) h2l.le
  nlinarith [key]

end

end U01C5
