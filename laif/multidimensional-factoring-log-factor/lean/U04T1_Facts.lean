import Mathlib
import MultiFactorSBDefs
namespace U04T1
open MultiFactor

open Real

/-- Numeric fact: for `D ≥ 340`, `m = D + 4` and a lattice index `0 < ι < 2^(D²)`, the inequality
`2^{(D+m)/2} √(D+m) √(m+1) T < δ⁻¹ (4 ι)^{-1/m} / 6` holds for `T = e^{31 D}`, `δ = e^{-33 D}`. -/
theorem factL2 (D : ℕ) (hD : 340 ≤ D) (idx : ℝ) (hidx0 : 0 < idx) (hidx : idx < 2 ^ (D ^ 2)) :
    2 ^ (((D : ℝ) + ((D + 4 : ℕ) : ℝ)) / 2) * Real.sqrt ((D : ℝ) + ((D + 4 : ℕ) : ℝ)) *
        Real.sqrt (((D + 4 : ℕ) : ℝ) + 1) * Real.exp (31 * (D : ℝ)) <
      (Real.exp (-(33 * (D : ℝ))))⁻¹ * ((4 * idx) ^ (-(1 / ((D + 4 : ℕ) : ℝ)))) / 6 := by
  have hDr : (340 : ℝ) ≤ D := by exact_mod_cast hD
  have hx : 4 * idx ≤ ((2 : ℝ) ^ D) ^ (D + 4) := by
    have : (4 : ℝ) * 2 ^ (D ^ 2) ≤ ((2 : ℝ) ^ D) ^ (D + 4) := by
      rw [← pow_mul]
      have : (4 : ℝ) = 2 ^ 2 := by norm_num
      rw [this, ← pow_add]
      exact pow_le_pow_right₀ (by norm_num) (by nlinarith)
    linarith
  have hp : (4 * idx) ^ (1 / ((D + 4 : ℕ) : ℝ)) ≤ 2 ^ D := by
    calc (4 * idx) ^ (1 / ((D + 4 : ℕ) : ℝ)) ≤ (((2 : ℝ) ^ D) ^ (D + 4)) ^ (1 / ((D + 4 : ℕ) : ℝ)) :=
          Real.rpow_le_rpow (by positivity) hx (by positivity)
      _ = 2 ^ D := by
          rw [one_div]; exact Real.pow_rpow_inv_natCast (by positivity) (by omega)
  have hpos : 0 < (4 * idx) ^ (1 / ((D + 4 : ℕ) : ℝ)) := Real.rpow_pos_of_pos (by linarith) _
  have hneg : (4 * idx) ^ (-(1 / ((D + 4 : ℕ) : ℝ))) ≥ ((2 : ℝ) ^ D)⁻¹ := by
    rw [Real.rpow_neg (by linarith)]
    exact inv_anti₀ hpos hp
  rw [Real.exp_neg, inv_inv]
  have hE : Real.exp (33 * (D : ℝ)) = Real.exp (31 * (D : ℝ)) * Real.exp (2 * D) := by
    rw [← Real.exp_add]; ring_nf
  -- the left side
  have hpow : (2 : ℝ) ^ (((D : ℝ) + ((D + 4 : ℕ) : ℝ)) / 2) = 2 ^ (D + 2) := by
    rw [show (((D : ℝ) + ((D + 4 : ℕ) : ℝ)) / 2) = ((D + 2 : ℕ) : ℝ) by push_cast; ring]
    exact Real.rpow_natCast _ _
  have hs1 : Real.sqrt ((D : ℝ) + ((D + 4 : ℕ) : ℝ)) ≤ (D : ℝ) + ((D + 4 : ℕ) : ℝ) :=
    Real.sqrt_le_iff.mpr ⟨by push_cast; linarith, by push_cast; nlinarith⟩
  have hs2 : Real.sqrt (((D + 4 : ℕ) : ℝ) + 1) ≤ ((D + 4 : ℕ) : ℝ) + 1 :=
    Real.sqrt_le_iff.mpr ⟨by push_cast; linarith, by push_cast; nlinarith⟩
  have hs1' : Real.sqrt ((D : ℝ) + ((D + 4 : ℕ) : ℝ)) ≤ 3 * D := by
    refine hs1.trans ?_; push_cast; linarith
  have hs2' : Real.sqrt (((D + 4 : ℕ) : ℝ) + 1) ≤ 2 * D := by
    refine hs2.trans ?_; push_cast; linarith
  -- exponential estimate
  have hq := Real.quadratic_le_exp_of_nonneg (x := 0.3 * (D : ℝ)) (by positivity)
  have hq2 : 0.045 * (D : ℝ) ^ 2 ≤ Real.exp (0.3 * (D : ℝ)) := by nlinarith
  have hexp6 : Real.exp (0.6 * (D : ℝ)) = Real.exp (0.3 * (D : ℝ)) * Real.exp (0.3 * D) := by
    rw [← Real.exp_add]; ring_nf
  have hexp6' : 0.002 * (D : ℝ) ^ 4 ≤ Real.exp (0.6 * (D : ℝ)) := by
    rw [hexp6]
    have h0 : 0 ≤ 0.045 * (D : ℝ) ^ 2 := by positivity
    nlinarith [mul_le_mul hq2 hq2 h0 (h0.trans hq2)]
  have hD2 : 144 * (D : ℝ) ^ 2 < Real.exp (0.6 * (D : ℝ)) := by
    have : (71200 : ℝ) ≤ (D : ℝ) ^ 2 := by nlinarith
    nlinarith [sq_nonneg ((D : ℝ) ^ 2)]
  have h4 : (4 : ℝ) ^ D ≤ Real.exp (1.4 * D) := by
    have : (4 : ℝ) = Real.exp (Real.log 4) := (Real.exp_log (by norm_num)).symm
    rw [this, ← Real.exp_nat_mul]
    apply Real.exp_le_exp.mpr
    have : Real.log 4 ≤ 1.4 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
      have := Real.log_two_lt_d9; push_cast; linarith
    nlinarith
  have hE2 : Real.exp (2 * (D : ℝ)) = Real.exp (1.4 * D) * Real.exp (0.6 * D) := by
    rw [← Real.exp_add]; ring_nf
  have key : 2 ^ (D + 2) * (3 * D) * (2 * D) * Real.exp (31 * (D : ℝ)) * (6 * 2 ^ D) <
      Real.exp (33 * (D : ℝ)) := by
    rw [hE, hE2]
    have hA : (0 : ℝ) < Real.exp (31 * (D : ℝ)) := Real.exp_pos _
    have h2 : (2 : ℝ) ^ (D + 2) * 2 ^ D = 4 * 4 ^ D := by
      rw [pow_add, show (4 : ℝ) = 2 * 2 by norm_num, mul_pow]; ring
    have : 2 ^ (D + 2) * (3 * (D : ℝ)) * (2 * D) * (6 * 2 ^ D) = 144 * D ^ 2 * 4 ^ D := by
      have := h2; nlinarith [this]
    calc 2 ^ (D + 2) * (3 * (D : ℝ)) * (2 * D) * Real.exp (31 * (D : ℝ)) * (6 * 2 ^ D)
        = (2 ^ (D + 2) * (3 * (D : ℝ)) * (2 * D) * (6 * 2 ^ D)) * Real.exp (31 * (D : ℝ)) := by ring
      _ = 144 * (D : ℝ) ^ 2 * 4 ^ D * Real.exp (31 * (D : ℝ)) := by rw [this]
      _ < Real.exp (0.6 * D) * Real.exp (1.4 * D) * Real.exp (31 * (D : ℝ)) := by
          have h4p : (0 : ℝ) < 4 ^ D := by positivity
          have := mul_lt_mul_of_pos_right hD2 h4p
          have h5 := mul_le_mul_of_nonneg_left h4 (Real.exp_pos (0.6 * (D : ℝ))).le
          have h6 : 144 * (D : ℝ) ^ 2 * 4 ^ D < Real.exp (0.6 * D) * Real.exp (1.4 * D) := by
            calc _ < Real.exp (0.6 * (D : ℝ)) * 4 ^ D := this
              _ ≤ _ := h5
          exact mul_lt_mul_of_pos_right h6 hA
      _ = _ := by ring
  rw [hpow]
  have hL : (2 : ℝ) ^ (D + 2) * Real.sqrt ((D : ℝ) + ((D + 4 : ℕ) : ℝ)) *
      Real.sqrt (((D + 4 : ℕ) : ℝ) + 1) * Real.exp (31 * (D : ℝ)) ≤
      2 ^ (D + 2) * (3 * D) * (2 * D) * Real.exp (31 * (D : ℝ)) := by
    have := Real.sqrt_nonneg ((D : ℝ) + ((D + 4 : ℕ) : ℝ))
    have := Real.sqrt_nonneg (((D + 4 : ℕ) : ℝ) + 1)
    gcongr
  have hR : Real.exp (33 * (D : ℝ)) * ((2 : ℝ) ^ D)⁻¹ / 6 ≤
      Real.exp (33 * (D : ℝ)) * (4 * idx) ^ (-(1 / ((D + 4 : ℕ) : ℝ))) / 6 := by
    have := Real.exp_pos (33 * (D : ℝ))
    gcongr
  refine lt_of_le_of_lt hL (lt_of_lt_of_le ?_ hR)
  have h2D : (0 : ℝ) < 2 ^ D := by positivity
  rw [lt_div_iff₀ (by norm_num), mul_assoc, ← div_eq_mul_inv, lt_div_iff₀ h2D]
  nlinarith [key]

/-- The index of the relation lattice of a tuple of units is at most `φ(N) < N`; with
`N ≤ 2^n` and `n ≤ D²` it is below `2^(D²)`. -/
theorem index_lt {N n D k : ℕ} [NeZero N] (hN : 2 ≤ N) (hNn : N ≤ 2 ^ n) (hnD : n ≤ D ^ 2)
    (c : Fin k → (ZMod N)ˣ) : ((relLat c).index : ℝ) < 2 ^ (D ^ 2) := by
  rw [index_relLat]
  have h1 : subOrd c ≤ Nat.card (ZMod N)ˣ := by
    unfold subOrd; exact Nat.card_le_card_of_injective _ Subtype.val_injective
  rw [Nat.card_eq_fintype_card, ZMod.card_units_eq_totient] at h1
  have h2 : N.totient < N := Nat.totient_lt N (by omega)
  have h3 : (2 : ℕ) ^ n ≤ 2 ^ (D ^ 2) := Nat.pow_le_pow_right (by norm_num) hnD
  have : subOrd c < 2 ^ (D ^ 2) := by omega
  exact_mod_cast this

/-- The decoding accuracy of the sampler: `√(D/2) 2^{-50√n} ≤ e^{-33 D}` for `D = ⌈√n⌉`,
`n ≥ 115600`. -/
theorem factL3 (n : ℕ) (hn : 115600 ≤ n) :
    Real.sqrt ((⌈Real.sqrt n⌉₊ : ℝ) / 2) * (2 : ℝ) ^ (-(50 * Real.sqrt n)) ≤
      Real.exp (-(33 * (⌈Real.sqrt n⌉₊ : ℝ))) := by
  set s := Real.sqrt n with hs
  have hs340 : (340 : ℝ) ≤ s := by
    rw [hs]; apply Real.le_sqrt_of_sq_le; have : (115600 : ℝ) ≤ n := by exact_mod_cast hn
    nlinarith
  have hD : (⌈s⌉₊ : ℝ) < s + 1 := Nat.ceil_lt_add_one (by linarith)
  have hD0 : (0 : ℝ) ≤ (⌈s⌉₊ : ℝ) := by positivity
  have h2 : (2 : ℝ) ^ (-(50 * s)) ≤ Real.exp (-(34.6 * s)) := by
    rw [Real.rpow_def_of_pos (by norm_num)]
    apply Real.exp_le_exp.mpr
    have := Real.log_two_gt_d9
    nlinarith
  have h3 : Real.sqrt ((⌈s⌉₊ : ℝ) / 2) ≤ s + 1 := by
    apply Real.sqrt_le_iff.mpr; constructor <;> nlinarith
  have h4 : s + 1 ≤ Real.exp s := by linarith [Real.add_one_le_exp s]
  calc Real.sqrt ((⌈s⌉₊ : ℝ) / 2) * (2 : ℝ) ^ (-(50 * s))
      ≤ Real.exp s * Real.exp (-(34.6 * s)) := by
        apply mul_le_mul (h3.trans h4) h2 (by positivity) (Real.exp_pos _).le
    _ = Real.exp (-(33.6 * s)) := by rw [← Real.exp_add]; ring_nf
    _ ≤ Real.exp (-(33 * (⌈s⌉₊ : ℝ))) := by
        apply Real.exp_le_exp.mpr; nlinarith

end U04T1
