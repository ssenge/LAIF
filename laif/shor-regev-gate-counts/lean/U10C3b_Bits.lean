import Mathlib
import U10C3b_Circuit
/-! Bit vectors, universal circuits, carry scans and the multiplier interface.

Words are lists of bits, least significant first. `HasC` (from `U10C3b_Circuit`) is the size calculus.
-/
namespace U10C3b

/-- Value of a little-endian bit list. -/
def ofBits : List Bool → ℕ
  | [] => 0
  | b :: l => b.toNat + 2 * ofBits l

/-- The `w` low bits of `x`, least significant first. -/
def toBits : ℕ → ℕ → List Bool
  | 0, _ => []
  | w + 1, x => decide (x % 2 = 1) :: toBits w (x / 2)

@[simp] lemma toBits_length (w x : ℕ) : (toBits w x).length = w := by
  induction w generalizing x with
  | zero => rfl
  | succ w ih => simp [toBits, ih]

lemma ofBits_toBits (w x : ℕ) : ofBits (toBits w x) = x % 2 ^ w := by
  induction w generalizing x with
  | zero => simp [toBits, ofBits, Nat.mod_one]
  | succ w ih =>
    simp only [toBits, ofBits, ih, pow_succ']
    rw [Nat.mod_mul]
    rcases Nat.mod_two_eq_zero_or_one x with h | h <;> simp [h]

lemma ofBits_lt (l : List Bool) : ofBits l < 2 ^ l.length := by
  induction l with
  | nil => simp [ofBits]
  | cons b l ih => cases b <;> simp [ofBits, pow_succ] <;> omega

lemma toBits_ofBits (l : List Bool) : toBits l.length (ofBits l) = l := by
  induction l with
  | nil => rfl
  | cons b l ih =>
    have e1 : (b.toNat + 2 * ofBits l) % 2 = b.toNat := by cases b <;> simp <;> omega
    have e2 : (b.toNat + 2 * ofBits l) / 2 = ofBits l := by cases b <;> simp <;> omega
    simp only [List.length_cons, toBits, ofBits, e1, e2, ih]
    cases b <;> simp

lemma ofBits_append (l m : List Bool) : ofBits (l ++ m) = ofBits l + 2 ^ l.length * ofBits m := by
  induction l with
  | nil => simp [ofBits]
  | cons b l ih => simp [ofBits, ih, pow_succ]; ring

lemma ofBits_replicate_false (k : ℕ) : ofBits (List.replicate k false) = 0 := by
  induction k with
  | zero => rfl
  | succ k ih => simp [List.replicate_succ, ofBits, ih]

lemma toBits_add (w v x : ℕ) : toBits (w + v) x = toBits w x ++ toBits v (x / 2 ^ w) := by
  induction w generalizing x with
  | zero => simp [toBits]
  | succ w ih =>
    rw [show w + 1 + v = (w + v) + 1 by omega]
    simp only [toBits, List.cons_append, ih]
    rw [Nat.div_div_eq_div_mul, pow_succ']

lemma toBits_take (w v x : ℕ) : (toBits (w + v) x).take w = toBits w x := by
  rw [toBits_add, List.take_left' (by simp)]

lemma toBits_mod (w x : ℕ) : toBits w (x % 2 ^ w) = toBits w x := by
  have h := toBits_ofBits (toBits w x)
  rw [toBits_length, ofBits_toBits] at h
  exact h

lemma toBits_congr {w x y : ℕ} (h : x % 2 ^ w = y % 2 ^ w) : toBits w x = toBits w y := by
  rw [← toBits_mod w x, h, toBits_mod]

end U10C3b
