import Mathlib
import U10C4_Decoder
import U10C4_Compose
import U10C4_Mult

/-!
# The shift circuit

A multiplier circuit `M` for `n`-bit integers is composed with the decoder of `m` bits, where
`n ≤ 2^m`.  The result has inputs `x_0, ..., x_{n-1}` and `e_0, ..., e_{m-1}`; when the digits
`e` spell a number `E < n`, the output node number `j + E` carries the bit `x_j`, for every
`j < n`: the circuit multiplies `x` by `2^E`.
-/

set_option linter.unusedSectionVars false

namespace U10C4
namespace Shift

open Circuit

variable {n m : ℕ} {GM : Type}

/-- The outputs of the decoder used as the second factor of the multiplier: the digit string
that has a single one, in position `v`. -/
def outN (hm : 1 ≤ m) (hn : n ≤ 2 ^ m) (v : Fin n) : Decoder.Gate m :=
  Decoder.out m hm ⟨v.1, lt_of_lt_of_le v.2 hn⟩

lemma outN_injective (hm : 1 ≤ m) (hn : n ≤ 2 ^ m) : Function.Injective (outN hm hn) := by
  intro a b h
  have := Decoder.out_injective m hm h
  exact Fin.ext (by simpa using congrArg Fin.val this)

/-- The composed circuit: the decoder feeds the second factor of the multiplier. -/
def shiftCirc (hm : 1 ≤ m) (hn : n ≤ 2 ^ m) (M : Circuit (Fin n ⊕ Fin n) GM) :
    Circuit (Fin n ⊕ Fin m) (Decoder.Gate m ⊕ GM) :=
  Circuit.compose (Decoder.decoder m) M (outN hm hn)

/-- The bit `x_j` appears at the output node `j + E`. -/
theorem shift_val (hm : 1 ≤ m) (hn : n ≤ 2 ^ m) {M : Circuit (Fin n ⊕ Fin n) GM}
    {z : Fin (2 * n) → (Fin n ⊕ Fin n) ⊕ GM} (hM : ComputesMul M z)
    (a : Fin n → Bool) (e : Fin m → Bool) (he : Nat.ofBits e < n) (j : Fin n) (k : Fin (2 * n))
    (hk : k.1 = j.1 + Nat.ofBits e) :
    (shiftCirc hm hn M).val (Sum.elim a e) (phi (outN hm hn) (z k)) = a j := by
  unfold shiftCirc
  rw [val_phi]
  have hfeed : feed (Decoder.decoder m) (outN hm hn) (fun a' => (Sum.elim a e) (Sum.inl a'))
      (fun i => (Sum.elim a e) (Sum.inr i)) =
      Sum.elim a (fun v : Fin n => decide (v = ⟨Nat.ofBits e, he⟩)) := by
    unfold feed
    congr 1
    funext v
    simp only [outN, Sum.elim_inr]
    rw [Decoder.val_out]
    simp [Fin.ext_iff]
  rw [hfeed, val_eq_testBit hM, bitsVal_indicator]
  simp only [Nat.testBit_mul_two_pow, hk]
  have : j.1 + Nat.ofBits e - Nat.ofBits e = j.1 := by omega
  simp [this, testBit_bitsVal]

section Degrees
variable [Fintype GM] [DecidableEq GM]

theorem shiftCirc_size (hm : 1 ≤ m) (hn : n ≤ 2 ^ m) (M : Circuit (Fin n ⊕ Fin n) GM) :
    (shiftCirc hm hn M).size ≤ 4 * 2 ^ m + M.size := by
  unfold shiftCirc
  rw [size_compose]
  have := Decoder.size_le m
  omega

theorem shiftCirc_fanLE (hm : 1 ≤ m) (hn : n ≤ 2 ^ m) (M : Circuit (Fin n ⊕ Fin n) GM)
    (hM : M.FanLE 2 2) : (shiftCirc hm hn M).FanLE 2 2 := by
  unfold shiftCirc
  refine ⟨fanin_compose _ _ _ (Decoder.fanLE m).1 hM.1,
    fanout_compose_le _ _ _ (outN_injective hm hn) (Decoder.fanLE m).2 ?_ hM.2⟩
  intro b
  exact Decoder.fanout_out m hm _

end Degrees
end Shift
end U10C4
