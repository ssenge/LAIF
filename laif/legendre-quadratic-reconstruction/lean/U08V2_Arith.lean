import Mathlib
import LegHCore

/-!
# Residues of the field operations of `ZMod p`

For an odd prime `p`, the inverse is `a ^ (p - 2)`, the Legendre symbol is `a ^ ((p - 1) / 2)`
(Euler's criterion), and the residues of sums, differences and products are computed with natural
number arithmetic.
-/

namespace U08V2

open LegH

variable {p : ℕ} [Fact p.Prime]

theorem two_lt_of_ne_two (hp2 : p ≠ 2) : 2 < p := by
  have := (Fact.out : p.Prime).two_le
  omega

/-- The inverse in `ZMod p` is `a ^ (p - 2)` (also for `a = 0`, when `p ≥ 3`). -/
theorem inv_eq_pow_sub_two (hp2 : p ≠ 2) (a : ZMod p) : a⁻¹ = a ^ (p - 2) := by
  have h3 := two_lt_of_ne_two hp2
  by_cases ha : a = 0
  · subst ha
    rw [inv_zero, zero_pow (by omega)]
  · apply inv_eq_of_mul_eq_one_right
    show a * a ^ (p - 2) = 1
    have := ZMod.pow_card_sub_one_eq_one ha
    rw [← pow_succ']
    rw [show p - 2 + 1 = p - 1 by omega]
    exact this

/-- Euler's criterion: the value of the Legendre symbol as a field element is `a ^ ((p-1)/2)`. -/
theorem legVal_eq_pow (hp2 : p ≠ 2) (a : ZMod p) : legVal a = a ^ ((p - 1) / 2) := by
  have hF : ringChar (ZMod p) ≠ 2 := by
    rw [ZMod.ringChar_zmod_n]; exact hp2
  have h := quadraticChar_eq_pow_of_char_ne_two' hF a
  rw [ZMod.card] at h
  have hodd : p % 2 = 1 := by
    rcases (Fact.out : p.Prime).eq_two_or_odd with h | h
    · exact absurd h hp2
    · exact h
  have : p / 2 = (p - 1) / 2 := by omega
  unfold legVal
  rw [h, this]

theorem val_pow_eq (a : ZMod p) (k : ℕ) : (a ^ k).val = a.val ^ k % p := by
  conv_lhs => rw [← ZMod.natCast_zmod_val a]
  rw [← Nat.cast_pow, ZMod.val_natCast]

theorem val_add_eq (a b : ZMod p) : (a + b).val = (a.val + b.val) % p := ZMod.val_add a b

theorem val_sub_eq (a b : ZMod p) : (a - b).val = (a.val + (p - b.val)) % p := by
  have hb : b.val ≤ p := (ZMod.val_lt b).le
  have : (a - b) = ((a.val + (p - b.val) : ℕ) : ZMod p) := by
    push_cast
    rw [Nat.cast_sub hb]
    simp
    ring
  rw [this, ZMod.val_natCast]

theorem val_mul_eq (a b : ZMod p) : (a * b).val = a.val * b.val % p := ZMod.val_mul a b

theorem val_inv_eq (hp2 : p ≠ 2) (a : ZMod p) : (a⁻¹).val = a.val ^ (p - 2) % p := by
  rw [inv_eq_pow_sub_two hp2, val_pow_eq]

theorem val_legVal_eq (hp2 : p ≠ 2) (a : ZMod p) :
    (legVal a).val = a.val ^ ((p - 1) / 2) % p := by
  rw [legVal_eq_pow hp2, val_pow_eq]

end U08V2
