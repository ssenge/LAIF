import Mathlib
import U04T1_Circuit

/-!
# The product circuit

The circuit computes `∏ a_i ^ t_i mod N` for bits `t_i`, where the `a_i` are classical constants of
at most `w` bits, by a balanced tree of multiplications without reduction followed by one
division with remainder. Multiplication and division circuits of size `O(x log x)` enter as
named hypotheses.
-/

namespace U04T1

open Circ

/-- Circuits for multiplication of two `x`-bit integers with `O(x log x)` gates
(Harvey and van der Hoeven, Integer multiplication in time O(n log n), Theorem 1.1). Circuit size
is taken equal to the multitape Turing machine time `O(x log x)`, the convention of the circuit
compilation in Lemmas 4.1 and 4.2 of the cited reference; this convention is part of the
hypothesis, and a general conversion of a multitape machine to circuits costs one more
logarithmic factor. The product has `2x` bits. -/
def MulCircuitCited : Prop :=
  ∃ c : ℝ, 0 ≤ c ∧ ∀ x : ℕ, 2 ≤ x → ∃ C : Circ (x + x) (x + x),
    (C.size : ℝ) ≤ c * x * Real.logb 2 x ∧
    ∀ a b : Fin x → Bool, bitsToNat (C.eval (Fin.append a b)) = bitsToNat a * bitsToNat b

/-- Circuits for division with remainder of an `x`-bit integer by a positive `x`-bit integer with
`O(x log x)` gates (Newton division on top of fast multiplication). As for multiplication,
circuit size is taken equal to the Turing machine time `O(x log x)`, the convention of Lemmas 4.1
and 4.2 of the cited reference; this convention is part of the hypothesis, and a general
conversion of a multitape machine to circuits costs one more logarithmic factor. -/
def ModCircuitCited : Prop :=
  ∃ c : ℝ, 0 ≤ c ∧ ∀ x : ℕ, 2 ≤ x → ∃ C : Circ (x + x) x,
    (C.size : ℝ) ≤ c * x * Real.logb 2 x ∧
    ∀ a b : Fin x → Bool, 0 < bitsToNat b →
      bitsToNat (C.eval (Fin.append a b)) = bitsToNat a % bitsToNat b

/-- Leaf: the `w`-bit number `A` if the input bit is set, the number `1` otherwise. -/
def leaf (w A : ℕ) : Circ 1 w :=
  (Circ.wire (fun _ : Fin w => (0 : Fin 1))).comp
    (Circ.gates1 (fun (j : Fin w) (t : Bool) => if t then A.testBit j else decide (j.val = 0)))

theorem leaf_size (w A : ℕ) : (leaf w A).size = w := by simp [leaf, Circ.size]

theorem leaf_val (w A : ℕ) (hw : 1 ≤ w) (hA : A < 2 ^ w) (t : Fin 1 → Bool) :
    bitsToNat ((leaf w A).eval t) = if t 0 then A else 1 := by
  have h1 : 1 < 2 ^ w := Nat.one_lt_two_pow (by omega)
  by_cases h : t 0
  · have : (leaf w A).eval t = natToBits w A := by
      funext j; simp [leaf, Circ.eval, h, natToBits]
    rw [this, bitsToNat_natToBits w A hA]; simp [h]
  · have : (leaf w A).eval t = natToBits w 1 := by
      funext j; simp [leaf, Circ.eval, h, natToBits]
      cases hj : (j : ℕ) with
      | zero => simp
      | succ k => simp [Nat.testBit_succ]
    rw [this, bitsToNat_natToBits w 1 h1]; simp [h]

/-- The multiplication tree over the constants `a (off), ..., a (off + 2^l - 1)`; `M x` is the
multiplier of `x`-bit numbers. -/
def prodTree (M : (x : ℕ) → Circ (x + x) (x + x)) (w : ℕ) (a : ℕ → ℕ) :
    (l off : ℕ) → Circ (2 ^ l) (w * 2 ^ l)
  | 0, off => (leaf w (a off)).cast (by simp) (by simp)
  | l + 1, off =>
      ((Circ.par (prodTree M w a l off) (prodTree M w a l (off + 2 ^ l))).comp
        (M (w * 2 ^ l))).cast (by ring) (by ring)

theorem prodTree_size (M : (x : ℕ) → Circ (x + x) (x + x)) (w : ℕ) (a : ℕ → ℕ) (l off : ℕ) :
    (prodTree M w a l off).size = if l = 0 then w else
      (prodTree M w a (l - 1) off).size + (prodTree M w a (l - 1) (off + 2 ^ (l - 1))).size
        + (M (w * 2 ^ (l - 1))).size := by
  cases l with
  | zero => simp [prodTree, Circ.size_cast, leaf_size]
  | succ l => simp [prodTree, Circ.size_cast, Circ.size]

theorem prodTree_size_le (M : (x : ℕ) → Circ (x + x) (x + x)) (w : ℕ) (hw : 2 ≤ w) (a : ℕ → ℕ)
    (c : ℝ) (hc : 0 ≤ c)
    (hM : ∀ x : ℕ, 2 ≤ x → ((M x).size : ℝ) ≤ c * x * Real.logb 2 x) (l : ℕ) :
    ∀ off, ((prodTree M w a l off).size : ℝ) ≤
      w * 2 ^ l * (1 + c * l * Real.logb 2 (w * 2 ^ l)) := by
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
    have hm : Ll ≤ Ln := hmono
    have hp : (0 : ℝ) < w * 2 ^ l := by positivity
    have hl : (0 : ℝ) ≤ l := Nat.cast_nonneg l
    rw [pow_succ]
    calc _ ≤ (w * 2 ^ l * (1 + c * l * Ll)) + (w * 2 ^ l * (1 + c * l * Ll)) + c * (w * 2 ^ l) * Ll := by
            linarith
      _ ≤ _ := by
        have : c * (w * 2 ^ l) * Ll * (2 * l + 1) ≤ c * (w * 2 ^ l) * Ln * (2 * l + 2) := by
          have a1 : c * (w * 2 ^ l) ≥ 0 := by positivity
          apply mul_le_mul (mul_le_mul_of_nonneg_left hm a1) (by linarith) (by linarith)
            (by have := mul_nonneg a1 (le_trans hLl hm); exact this)
        push_cast
        nlinarith [this]


theorem bitsToNat_eval_cast {i o i' o' : ℕ} (C : Circ i o) (hi : i = i') (ho : o = o')
    (x : Fin i' → Bool) :
    bitsToNat ((C.cast hi ho).eval x) = bitsToNat (C.eval (fun k => x (Fin.cast hi k))) := by
  have : (C.cast hi ho).eval x = fun j : Fin o' => C.eval (fun k => x (Fin.cast hi k)) (Fin.cast ho.symm j) := by
    funext j; exact Circ.eval_cast C hi ho x j
  rw [this]
  exact bitsToNat_cast ho.symm _

theorem prodTree_val (M : (x : ℕ) → Circ (x + x) (x + x)) (w : ℕ) (hw : 2 ≤ w) (a : ℕ → ℕ)
    (ha : ∀ j, a j < 2 ^ w)
    (hM : ∀ x : ℕ, 2 ≤ x → ∀ u v : Fin x → Bool,
      bitsToNat ((M x).eval (Fin.append u v)) = bitsToNat u * bitsToNat v) (l : ℕ) :
    ∀ (off : ℕ) (t : Fin (2 ^ l) → Bool),
      bitsToNat ((prodTree M w a l off).eval t) =
        ∏ j : Fin (2 ^ l), (if t j then a (off + j) else 1) := by
  induction l with
  | zero =>
    intro off t
    simp only [prodTree]
    rw [bitsToNat_eval_cast, leaf_val w (a off) (by omega) (ha off)]
    simp
  | succ l ih =>
    intro off t
    simp only [prodTree]
    rw [bitsToNat_eval_cast]
    have hx : 2 ≤ w * 2 ^ l := by
      have : 1 ≤ 2 ^ l := Nat.one_le_two_pow
      nlinarith
    simp only [Circ.eval]
    rw [hM _ hx, ih, ih]
    have e : 2 ^ l + 2 ^ l = 2 ^ (l + 1) := by ring
    have key : ∀ g : Fin (2 ^ (l + 1)) → ℕ, ∏ j, g j =
        (∏ j : Fin (2 ^ l), g (Fin.cast e (Fin.castAdd _ j))) *
          ∏ j : Fin (2 ^ l), g (Fin.cast e (Fin.natAdd _ j)) := by
      intro g
      rw [← Fin.prod_univ_add (fun j : Fin (2 ^ l + 2 ^ l) => g (Fin.cast e j))]
      exact (Fintype.prod_equiv (finCongr e) _ _ (fun j => rfl)).symm
    rw [key (fun j => if t j then a (off + j) else 1)]
    simp only [Fin.val_cast, Fin.val_castAdd, Fin.val_natAdd, add_assoc]


/-- The product circuit: tree product followed by division with remainder by the constant `N`. -/
def prodMod (M : (x : ℕ) → Circ (x + x) (x + x)) (Dv : (x : ℕ) → Circ (x + x) x)
    (w l N : ℕ) (a : ℕ → ℕ) : Circ (2 ^ l) (w * 2 ^ l) :=
  ((Circ.par (prodTree M w a l 0) (Circ.consts (natToBits (w * 2 ^ l) N))).cast
      (by simp) rfl).comp (Dv (w * 2 ^ l))

theorem prodMod_size (M : (x : ℕ) → Circ (x + x) (x + x)) (Dv : (x : ℕ) → Circ (x + x) x)
    (w l N : ℕ) (a : ℕ → ℕ) :
    (prodMod M Dv w l N a).size =
      (prodTree M w a l 0).size + w * 2 ^ l + (Dv (w * 2 ^ l)).size := by
  simp [prodMod, Circ.size, Circ.size_cast]

theorem prodMod_val (M : (x : ℕ) → Circ (x + x) (x + x)) (Dv : (x : ℕ) → Circ (x + x) x)
    (w : ℕ) (hw : 2 ≤ w) (l N : ℕ) (a : ℕ → ℕ) (ha : ∀ j, a j < 2 ^ w)
    (hN0 : 0 < N) (hN : N < 2 ^ (w * 2 ^ l))
    (hM : ∀ x : ℕ, 2 ≤ x → ∀ u v : Fin x → Bool,
      bitsToNat ((M x).eval (Fin.append u v)) = bitsToNat u * bitsToNat v)
    (hD : ∀ x : ℕ, 2 ≤ x → ∀ u v : Fin x → Bool, 0 < bitsToNat v →
      bitsToNat ((Dv x).eval (Fin.append u v)) = bitsToNat u % bitsToNat v)
    (t : Fin (2 ^ l) → Bool) :
    bitsToNat ((prodMod M Dv w l N a).eval t) =
      (∏ j : Fin (2 ^ l), (if t j then a j else 1)) % N := by
  have hx : 2 ≤ w * 2 ^ l := by
    have : 1 ≤ 2 ^ l := Nat.one_le_two_pow
    nlinarith
  have hc : bitsToNat (natToBits (w * 2 ^ l) N) = N := bitsToNat_natToBits _ _ hN
  simp only [prodMod, Circ.eval]
  have : ((Circ.par (prodTree M w a l 0) (Circ.consts (natToBits (w * 2 ^ l) N))).cast
      (by simp) rfl).eval t = Fin.append ((prodTree M w a l 0).eval t) (natToBits (w * 2 ^ l) N) := by
    funext j
    rw [Circ.eval_cast]
    simp only [Circ.eval]
    congr 1
  rw [this, hD _ hx _ _ (by rw [hc]; exact hN0), hc, prodTree_val M w hw a ha hM]
  simp

/-- A product circuit from the two cited arithmetic circuit families: for `w ≥ 2`, constants
`a_j < 2^w` and a modulus `0 < N < 2^(w 2^l)` there is a circuit on `2^l` input bits computing
`∏ a_j ^ t_j mod N`, of size at most `c · (w 2^l) · (l + 1) · log₂ (w 2^l)`. -/
theorem product_circuit (hMul : MulCircuitCited) (hMod : ModCircuitCited) :
    ∃ c : ℝ, 0 ≤ c ∧ ∀ (w l N : ℕ) (a : ℕ → ℕ), 2 ≤ w → (∀ j, a j < 2 ^ w) →
      0 < N → N < 2 ^ (w * 2 ^ l) →
      ∃ P : Circ (2 ^ l) (w * 2 ^ l),
        (P.size : ℝ) ≤ c * (w * 2 ^ l) * (l + 1) * Real.logb 2 (w * 2 ^ l : ℕ) ∧
        ∀ t : Fin (2 ^ l) → Bool,
          bitsToNat (P.eval t) = (∏ j : Fin (2 ^ l), (if t j then a j else 1)) % N := by
  obtain ⟨c1, hc1, h1⟩ := hMul
  obtain ⟨c2, hc2, h2⟩ := hMod
  have h1' : ∀ x : ℕ, ∃ C : Circ (x + x) (x + x), 2 ≤ x →
      ((C.size : ℝ) ≤ c1 * x * Real.logb 2 x ∧
      ∀ a b : Fin x → Bool, bitsToNat (C.eval (Fin.append a b)) = bitsToNat a * bitsToNat b) := by
    intro x
    by_cases hx : 2 ≤ x
    · obtain ⟨C, hC⟩ := h1 x hx; exact ⟨C, fun _ => hC⟩
    · exact ⟨Circ.wire id, fun h => absurd h hx⟩
  have h2' : ∀ x : ℕ, ∃ C : Circ (x + x) x, 2 ≤ x →
      ((C.size : ℝ) ≤ c2 * x * Real.logb 2 x ∧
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
    have hT := prodTree_size_le M w hw a c1 hc1 (fun x hx => (hM x hx).1) l 0
    have hDs := (hDv _ hx).1
    have hL1 : 1 ≤ Real.logb 2 ((w * 2 ^ l : ℕ) : ℝ) := by
      rw [Real.le_logb_iff_rpow_le (by norm_num) (by exact_mod_cast (by omega : 0 < w * 2 ^ l))]
      simpa using (by exact_mod_cast hx : (2 : ℝ) ≤ ((w * 2 ^ l : ℕ) : ℝ))
    push_cast at hT hDs hL1 ⊢
    set L := Real.logb 2 ((w : ℝ) * 2 ^ l)
    have hp : (0 : ℝ) < w * 2 ^ l := by positivity
    have hl : (0 : ℝ) ≤ l := Nat.cast_nonneg l
    push_cast
    have e1 : (w : ℝ) * 2 ^ l * (1 + c1 * l * L) + w * 2 ^ l + c2 * (w * 2 ^ l) * L ≤
        (2 + c1 + c2) * (w * 2 ^ l) * (l + 1) * L := by
      have hc : 0 ≤ c1 * l := mul_nonneg hc1 hl
      nlinarith [mul_nonneg hp.le (sub_nonneg.2 hL1), mul_nonneg (mul_nonneg hp.le hc) (sub_nonneg.2 hL1),
        mul_nonneg (mul_nonneg hp.le hc2) (sub_nonneg.2 hL1), mul_nonneg (mul_nonneg hp.le hc1) (sub_nonneg.2 hL1),
        mul_nonneg (mul_nonneg hp.le hl) (sub_nonneg.2 hL1), mul_nonneg (mul_nonneg hp.le (mul_nonneg hc2 hl)) (sub_nonneg.2 hL1)]
    push_cast at hDs
    linarith
  · intro t
    have hx := fun x hx => (hM x hx).2
    exact prodMod_val M Dv w hw l N a ha hN0 hN hx (fun x hx' => (hDv x hx').2) t

end U04T1
