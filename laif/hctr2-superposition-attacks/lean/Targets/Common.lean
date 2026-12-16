import Mathlib
import SimonHCTR.Shift
import SimonHCTR.Recovery

/-!
# Common definitions for the unit targets

The real HCTR2 instance of the hash-encrypt-hash layer for a fixed tweak: block cipher a
permutation `π` of the block field `K`, mask `L = π 1`, keystream
`X S i = π (S + (i + 1))` (the counter blocks `S + 1, S + 2, ...`), hash
`H N = c + lamPoly l w N` with the polynomial point `w` and the tweak constant `c`.
-/

namespace Targets

open SimonHCTR

variable {K : Type*} [Field K] [CharP K 2]

/-- HCTR2 for one fixed tweak and a rest of `l` full blocks, with block cipher `π`,
polynomial point `w` of the hash and tweak constant `c`. -/
def hctr2KeyOf (l : ℕ) (π : Equiv.Perm K) (w c : K) : HCTR2Key K l where
  E := π
  Einv := π.symm
  L := π 1
  X := fun S i => π (S + (((i : ℕ) : K) + 1))
  c := c
  lam := lamPoly l w

section Horner

variable {K' F : Type*} [CommRing K'] [Field F]

/-- Horner evaluation of a list of blocks: `S_0 = 0`, `S_j = (S_{j-1} + b_j) · w`. -/
def horner (w : F) (bs : List F) : F := bs.foldl (fun s b => (s + b) * w) 0

/-- The bit string of the number `i` (three bits) as an element of `K`, with `x` the block element
of the bit `2^1` and `1` the block element of the bit `2^0`. -/
def bitConst (x : K') (i : ℕ) : K' :=
  (if i.testBit 0 then 1 else 0) + (if i.testBit 1 then x else 0) +
    (if i.testBit 2 then x ^ 2 else 0)

end Horner

end Targets
