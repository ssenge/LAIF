import Mathlib
import U04T1_Product

/-!
# The product circuit with squared logarithm

Multiplication and division circuits of size `O(x (log x)^2)` enter as named hypotheses, and the
tree size is bounded with the squared logarithm.
-/

namespace U04M3

open U04T1 U04T1.Circ

/-- Circuits for multiplication of two `x`-bit integers with `O(x (log x)^2)` gates.
Multiplication of two `x`-bit integers in multitape Turing machine time `O(x log x)`
(Harvey and van der Hoeven, Annals of Mathematics 193 (2021), Theorem 1.1), combined with the
classical conversion of a time-`T` multitape machine to Boolean circuits of size `O(T log T)`
(Pippenger and Fischer, 1979), gives circuits of size `O(x (log x)^2)`. This is a published
consequence and is not instantiated here. The product has `2x` bits. -/
def MulCircuitPF : Prop :=
  ∃ c : ℝ, 0 ≤ c ∧ ∀ x : ℕ, 2 ≤ x → ∃ C : Circ (x + x) (x + x),
    (C.size : ℝ) ≤ c * x * (Real.logb 2 x) ^ 2 ∧
    ∀ a b : Fin x → Bool, bitsToNat (C.eval (Fin.append a b)) = bitsToNat a * bitsToNat b

/-- Circuits for division with remainder of an `x`-bit integer by a positive `x`-bit integer with
`O(x (log x)^2)` gates. Division with remainder by Newton iteration costs `O(M(x))` in the same
multitape model (classical; Brent and Zimmermann, Modern Computer Arithmetic, Section 2.4), so
together with the conversion of a time-`T` multitape machine to Boolean circuits of size
`O(T log T)` (Pippenger and Fischer, 1979) there are circuits of size `O(x (log x)^2)`. This is a
published consequence and is not instantiated here. -/
def ModCircuitPF : Prop :=
  ∃ c : ℝ, 0 ≤ c ∧ ∀ x : ℕ, 2 ≤ x → ∃ C : Circ (x + x) x,
    (C.size : ℝ) ≤ c * x * (Real.logb 2 x) ^ 2 ∧
    ∀ a b : Fin x → Bool, 0 < bitsToNat b →
      bitsToNat (C.eval (Fin.append a b)) = bitsToNat a % bitsToNat b

/-- Size of the multiplication tree with the squared logarithm. -/
theorem prodTree_size_le_PF (M : (x : ℕ) → Circ (x + x) (x + x)) (w : ℕ) (hw : 2 ≤ w)
    (a : ℕ → ℕ) (c : ℝ) (hc : 0 ≤ c)
    (hM : ∀ x : ℕ, 2 ≤ x → ((M x).size : ℝ) ≤ c * x * (Real.logb 2 x) ^ 2) (l : ℕ) :
    ∀ off, ((prodTree M w a l off).size : ℝ) ≤
      w * 2 ^ l * (1 + c * l * (Real.logb 2 (w * 2 ^ l)) ^ 2) := by
  induction l with
  | zero => intro off; simp [prodTree_size]
  | succ l ih =>
    intro off
    have hx : 2 ≤ w * 2 ^ l := by
      have : 1 ≤ 2 ^ l := Nat.one_le_two_pow
      nlinarith
    have hL : 0 ≤ Real.logb 2 ((w * 2 ^ l : ℕ) : ℝ) := by
      apply Real.logb_nonneg (by norm_num)
      exact_mod_cast (by omega : 1 ≤ w * 2 ^ l)
    have hmono : Real.logb 2 ((w * 2 ^ l : ℕ) : ℝ) ≤ Real.logb 2 ((w * 2 ^ (l + 1) : ℕ) : ℝ) := by
      apply Real.logb_le_logb_of_le (by norm_num)
      · exact_mod_cast (by omega : 0 < w * 2 ^ l)
      · exact_mod_cast Nat.mul_le_mul_left w (Nat.pow_le_pow_right (by norm_num) (Nat.le_succ l))
    rw [prodTree_size]
    simp only [Nat.succ_ne_zero, ite_false]
    rw [show l + 1 - 1 = l from rfl]
    have h1 := ih off
    have h2 := ih (off + 2 ^ l)
    have h3 := hM _ hx
    push_cast at *
    set Ll := Real.logb 2 ((w : ℝ) * 2 ^ l)
    set Ln := Real.logb 2 ((w : ℝ) * 2 ^ (l + 1))
    have hLl : 0 ≤ Ll := hL
    have hm : Ll ^ 2 ≤ Ln ^ 2 := pow_le_pow_left₀ hLl hmono 2
    have hp : (0 : ℝ) < w * 2 ^ l := by positivity
    have hl : (0 : ℝ) ≤ l := Nat.cast_nonneg l
    rw [pow_succ]
    calc _ ≤ (w * 2 ^ l * (1 + c * l * Ll ^ 2)) + (w * 2 ^ l * (1 + c * l * Ll ^ 2))
          + c * (w * 2 ^ l) * Ll ^ 2 := by linarith
      _ ≤ _ := by
        have : c * (w * 2 ^ l) * Ll ^ 2 * (2 * l + 1) ≤ c * (w * 2 ^ l) * Ln ^ 2 * (2 * l + 2) := by
          have a1 : c * (w * 2 ^ l) ≥ 0 := by positivity
          apply mul_le_mul (mul_le_mul_of_nonneg_left hm a1) (by linarith) (by linarith)
            (by have := mul_nonneg a1 (le_trans (sq_nonneg Ll) hm); exact this)
        push_cast
        nlinarith [this]

/-- A product circuit from the two cited arithmetic circuit families: for `w ≥ 2`, constants
`a_j < 2^w` and a modulus `0 < N < 2^(w 2^l)` there is a circuit on `2^l` input bits computing
`∏ a_j ^ t_j mod N`, of size at most `c · (w 2^l) · (l + 1) · (log₂ (w 2^l))^2`. -/
theorem product_circuit_PF (hMul : MulCircuitPF) (hMod : ModCircuitPF) :
    ∃ c : ℝ, 0 ≤ c ∧ ∀ (w l N : ℕ) (a : ℕ → ℕ), 2 ≤ w → (∀ j, a j < 2 ^ w) →
      0 < N → N < 2 ^ (w * 2 ^ l) →
      ∃ P : Circ (2 ^ l) (w * 2 ^ l),
        (P.size : ℝ) ≤ c * (w * 2 ^ l) * (l + 1) * (Real.logb 2 (w * 2 ^ l : ℕ)) ^ 2 ∧
        ∀ t : Fin (2 ^ l) → Bool,
          bitsToNat (P.eval t) = (∏ j : Fin (2 ^ l), (if t j then a j else 1)) % N := by
  obtain ⟨c1, hc1, h1⟩ := hMul
  obtain ⟨c2, hc2, h2⟩ := hMod
  have h1' : ∀ x : ℕ, ∃ C : Circ (x + x) (x + x), 2 ≤ x →
      ((C.size : ℝ) ≤ c1 * x * (Real.logb 2 x) ^ 2 ∧
      ∀ a b : Fin x → Bool, bitsToNat (C.eval (Fin.append a b)) = bitsToNat a * bitsToNat b) := by
    intro x
    by_cases hx : 2 ≤ x
    · obtain ⟨C, hC⟩ := h1 x hx; exact ⟨C, fun _ => hC⟩
    · exact ⟨Circ.wire id, fun h => absurd h hx⟩
  have h2' : ∀ x : ℕ, ∃ C : Circ (x + x) x, 2 ≤ x →
      ((C.size : ℝ) ≤ c2 * x * (Real.logb 2 x) ^ 2 ∧
      ∀ a b : Fin x → Bool, 0 < bitsToNat b →
        bitsToNat (C.eval (Fin.append a b)) = bitsToNat a % bitsToNat b) := by
    intro x
    by_cases hx : 2 ≤ x
    · obtain ⟨C, hC⟩ := h2 x hx; exact ⟨C, fun _ => hC⟩
    · exact ⟨Circ.wire (fun j => Fin.castAdd _ j), fun h => absurd h hx⟩
  choose M hM using h1'
  choose Dv hDv using h2'
  refine ⟨2 + c1 + c2, by positivity, fun w l N a hw ha hN0 hN => ⟨prodMod M Dv w l N a, ?_, ?_⟩⟩
  · rw [prodMod_size]
    have hx : 2 ≤ w * 2 ^ l := by
      have : 1 ≤ 2 ^ l := Nat.one_le_two_pow
      nlinarith
    have hT := prodTree_size_le_PF M w hw a c1 hc1 (fun x hx => (hM x hx).1) l 0
    have hDs := (hDv _ hx).1
    have hL1 : 1 ≤ Real.logb 2 ((w * 2 ^ l : ℕ) : ℝ) := by
      rw [Real.le_logb_iff_rpow_le (by norm_num) (by exact_mod_cast (by omega : 0 < w * 2 ^ l))]
      simpa using (by exact_mod_cast hx : (2 : ℝ) ≤ ((w * 2 ^ l : ℕ) : ℝ))
    push_cast at hT hDs hL1 ⊢
    set L := Real.logb 2 ((w : ℝ) * 2 ^ l)
    have hS : 1 ≤ L ^ 2 := one_le_pow₀ hL1
    generalize L ^ 2 = S at hT hDs hS ⊢
    have hp : (0 : ℝ) < w * 2 ^ l := by positivity
    have hl : (0 : ℝ) ≤ l := Nat.cast_nonneg l
    have e1 : (w : ℝ) * 2 ^ l * (1 + c1 * l * S) + w * 2 ^ l + c2 * (w * 2 ^ l) * S ≤
        (2 + c1 + c2) * (w * 2 ^ l) * (l + 1) * S := by
      have hc : 0 ≤ c1 * l := mul_nonneg hc1 hl
      nlinarith [mul_nonneg hp.le (sub_nonneg.2 hS), mul_nonneg (mul_nonneg hp.le hc) (sub_nonneg.2 hS),
        mul_nonneg (mul_nonneg hp.le hc2) (sub_nonneg.2 hS), mul_nonneg (mul_nonneg hp.le hc1) (sub_nonneg.2 hS),
        mul_nonneg (mul_nonneg hp.le hl) (sub_nonneg.2 hS), mul_nonneg (mul_nonneg hp.le (mul_nonneg hc2 hl)) (sub_nonneg.2 hS)]
    push_cast at hDs
    linarith
  · intro t
    have hx := fun x hx => (hM x hx).2
    exact prodMod_val M Dv w hw l N a ha hN0 hN hx (fun x hx' => (hDv x hx').2) t

end U04M3
