import Mathlib

/-!
# Boolean circuits with an evaluation semantics

A circuit with `i` inputs and `o` outputs is built from free wiring (permutation, duplication,
deletion of wires), single unary and binary gates of the full binary basis, constant
sources, and sequential and parallel composition. The size is the number of gates and
constant sources. Numbers are read from bit vectors with the least significant bit first.
-/

namespace U04T1

/-- Circuits over the full binary basis. `gates1 f` is `o` unary gates in parallel, `consts v` is
`o` constant sources. -/
inductive Circ : ℕ → ℕ → Type
  | wire {i o : ℕ} (f : Fin o → Fin i) : Circ i o
  | gate2 (f : Bool → Bool → Bool) : Circ 2 1
  | gates1 {o : ℕ} (f : Fin o → Bool → Bool) : Circ o o
  | consts {o : ℕ} (v : Fin o → Bool) : Circ 0 o
  | comp {i m o : ℕ} : Circ i m → Circ m o → Circ i o
  | par {i₁ o₁ i₂ o₂ : ℕ} : Circ i₁ o₁ → Circ i₂ o₂ → Circ (i₁ + i₂) (o₁ + o₂)

namespace Circ

/-- Evaluation of a circuit. -/
def eval : {i o : ℕ} → Circ i o → (Fin i → Bool) → (Fin o → Bool)
  | _, _, wire f, x => fun j => x (f j)
  | _, _, gate2 f, x => fun _ => f (x 0) (x 1)
  | _, _, gates1 f, x => fun j => f j (x j)
  | _, _, consts v, _ => v
  | _, _, comp C D, x => D.eval (C.eval x)
  | _, _, par C D, x =>
      Fin.append (C.eval fun j => x (Fin.castAdd _ j)) (D.eval fun j => x (Fin.natAdd _ j))

/-- Number of gates and constant sources. -/
def size : {i o : ℕ} → Circ i o → ℕ
  | _, _, wire _ => 0
  | _, _, gate2 _ => 1
  | _, _, @gates1 o _ => o
  | _, _, @consts o _ => o
  | _, _, comp C D => C.size + D.size
  | _, _, par C D => C.size + D.size

/-- Change of the (equal) input and output counts. -/
def cast {i o i' o' : ℕ} (C : Circ i o) (hi : i = i') (ho : o = o') : Circ i' o' :=
  hi ▸ ho ▸ C

theorem size_cast {i o i' o' : ℕ} (C : Circ i o) (hi : i = i') (ho : o = o') :
    (C.cast hi ho).size = C.size := by
  subst hi; subst ho; rfl

theorem eval_cast {i o i' o' : ℕ} (C : Circ i o) (hi : i = i') (ho : o = o')
    (x : Fin i' → Bool) (j : Fin o') :
    (C.cast hi ho).eval x j = C.eval (fun k => x (Fin.cast hi k)) (Fin.cast ho.symm j) := by
  subst hi; subst ho; rfl

end Circ

/-- The number with the given bits, least significant bit first. -/
def bitsToNat {w : ℕ} (v : Fin w → Bool) : ℕ := ∑ j : Fin w, if v j then 2 ^ (j : ℕ) else 0

theorem bitsToNat_lt {w : ℕ} (v : Fin w → Bool) : bitsToNat v < 2 ^ w := by
  induction w with
  | zero => simp [bitsToNat]
  | succ w ih =>
    unfold bitsToNat at *
    rw [Fin.sum_univ_castSucc]
    have h := ih (fun j => v (Fin.castSucc j))
    simp only [Fin.val_castSucc, Fin.val_last]
    split_ifs <;> rw [pow_succ] <;> omega

theorem bitsToNat_append {m k : ℕ} (a : Fin m → Bool) (b : Fin k → Bool) :
    bitsToNat (Fin.append a b) = bitsToNat a + 2 ^ m * bitsToNat b := by
  unfold bitsToNat
  rw [Fin.sum_univ_add]
  simp only [Fin.append_left, Fin.append_right, Fin.val_castAdd, Fin.val_natAdd, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  split_ifs <;> simp [pow_add]

theorem bitsToNat_cast {w w' : ℕ} (h : w = w') (v : Fin w' → Bool) :
    bitsToNat (fun j : Fin w => v (Fin.cast h j)) = bitsToNat v := by
  subst h; rfl

/-- The `w` low bits of `n`. -/
def natToBits (w n : ℕ) : Fin w → Bool := fun j => n.testBit j

theorem bitsToNat_natToBits (w n : ℕ) (h : n < 2 ^ w) : bitsToNat (natToBits w n) = n := by
  induction w generalizing n with
  | zero => simp at h; simp [bitsToNat, h]
  | succ w ih =>
    have h2 : n / 2 < 2 ^ w := by rw [pow_succ] at h; omega
    have ih' := ih (n / 2) h2
    unfold bitsToNat at ih' ⊢
    rw [Fin.sum_univ_succ]
    have e : ∀ j : Fin w, (natToBits (w + 1) n (Fin.succ j)) = natToBits w (n / 2) j := by
      intro j; simp [natToBits, Nat.testBit_succ]
    have e2 : ∑ j : Fin w, (if natToBits (w + 1) n (Fin.succ j) then 2 ^ ((Fin.succ j : Fin (w+1)) : ℕ) else 0)
        = 2 * ∑ j : Fin w, (if natToBits w (n / 2) j then 2 ^ (j : ℕ) else 0) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [e j]; split_ifs <;> simp [pow_succ, mul_comm]
    rw [e2, ih']
    have : n % 2 = if natToBits (w + 1) n 0 then 1 else 0 := by
      simp [natToBits, Nat.testBit_zero]
      rcases Nat.mod_two_eq_zero_or_one n with h | h <;> simp [h]
    simp only [Fin.val_zero, pow_zero]
    omega

end U04T1
