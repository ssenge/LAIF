import SsspFlow.ExactWhole
import SsspFlow.PathPipe
import Mathlib.Data.Int.ConditionallyCompleteOrder

/-!
# Local data for scaling

A corner records the capacity of its dart. Relay pointers link each corner to
the reverse dart and to the corner on the other face.
-/

set_option autoImplicit false
open scoped ENNReal
namespace SsspFlow.Congest

open XNode Kind FourColor FlowScaling
open Cslib.Congest Cslib.Congest.Algorithm

/-! ### Definitions: the local data of a node of the dual network -/

/-- The fixed local input of a node of the dual network. -/
structure DualLoc (n : ℕ) where
  nbrs : List (Fin n)
  /-- The arc to `u`: `none` if missing, `some true` if it carries the cost of the dart. -/
  arcOut : Fin n → Option Bool
  arcIn : Fin n → Option Bool
  r : Fin n
  sp : Fin n → Bool
  fl : Option (Fin n × Bool → Bool × Bool)
  prev : Option (Fin n)
  next : Option (Fin n)
  /-- Pointer corner → m1 → m2 → corner of the other face. -/
  oppF : Option (Fin n)
  /-- Pointer corner → r2 → r1 → corner of the reverse dart. -/
  symF : Option (Fin n)
  /-- At an `m1` node, its corner. -/
  cFrom : Option (Fin n)
  isCorner : Bool
  /-- The sign of the dart on the path. -/
  sig : ℤ
  /-- At the corner of `a k`, the node of the other corner. -/
  pA : Option (Fin n)
  /-- Whether this is the corner of `rot⁻¹ (a k)`. -/
  pB : Bool
  /-- The capacity of the dart, at its corner; `0` elsewhere. -/
  cap : ℕ

/-- The data of a node between two passes. -/
structure PassData (n : ℕ) where
  c : ℕ
  Φ : ℕ
  β : ℕ
  S : ℕ
  i : ℕ
  par : Option (Fin n)

/-- The length of an arc, from its type, `M`, the cost of the dart and whether the dart is on the path. -/
def locLen (M c : ℕ) (onR : Bool) : Option Bool → ℕ
  | none => M
  | some false => 0
  | some true => if onR then M else c

/-- The input of the portal-bound algorithm, from local data, `M` and the cost `c`. -/
def DualLoc.flag {n : ℕ} (l : DualLoc n) (M c : ℕ) : FlagIn n :=
  ({ nbrs := l.nbrs
     lenOut := fun u => if u ∈ l.nbrs then 18 * n * locLen M c (decide (l.sig ≠ 0)) (l.arcOut u) + 1 else 0
     lenIn := fun u => if u ∈ l.nbrs then 18 * n * locLen M c (decide (l.sig ≠ 0)) (l.arcIn u) + 1 else 0 },
   l.r, l.sp, l.fl)

/-- The input of the oracle, from local data, `M`, the cost `c` and the offset. -/
def DualLoc.oracle {n : ℕ} (l : DualLoc n) (M c : ℕ) (off : ℕ∞) : OracleIn (Fin n) where
  nbrs := l.nbrs
  lenOut u := if u ∈ l.nbrs then (locLen M c (decide (l.sig ≠ 0)) (l.arcOut u) : ℕ∞) else ⊤
  lenIn u := if u ∈ l.nbrs then (locLen M c (decide (l.sig ≠ 0)) (l.arcIn u) : ℕ∞) else ⊤
  offset := off

namespace Net

variable {V : Type} [Fintype V] [DecidableEq V] {N : Net V}

open Classical in
/-- The local data of all nodes of the dual network. -/
noncomputable def RPath.dloc (R : N.RPath) {n : ℕ} (e : V × V × Kind ≃ Fin n) (Q : SPath (dualNet N e))
    (x₀ y₀ : (dualNet N e).G.Dart × Bool) (cap : N.G.Dart → ℤ) (a : Fin n) : DualLoc n :=
  let p := e.symm a
  let d : Option N.G.Dart := if h : N.G.Adj p.1 p.2.1 then some ⟨(p.1, p.2.1), h⟩ else none
  let k := p.2.2
  let at_ (k' : Kind) (f : N.G.Dart → Option (Fin n)) : Option (Fin n) := if k = k' then d.bind f else none
  { nbrs := (dualNet N e).rotList a
    arcOut := fun u => (dualW e (fun _ _ => 1) a u).map fun z => decide (z = 1)
    arcIn := fun u => (dualW e (fun _ _ => 1) u a).map fun z => decide (z = 1)
    r := Q.r
    sp := Q.sp a
    fl := (dualNet N e).flN (some (x₀, y₀)) a
    prev := if h : ∃ j, j < Q.m ∧ Q.s (j + 1) = a then some (Q.s h.choose) else none
    next := if h : ∃ j, j < Q.m ∧ Q.s j = a then some (Q.s (h.choose + 1)) else none
    oppF := (at_ corner fun x => some (idx N e m1 x)) <|> (at_ m1 fun x => some (idx N e m2 x)) <|>
      (at_ m2 fun x => some (idx N e corner (N.rotPerm.symm x)))
    symF := (at_ corner fun x => some (idx N e r2 (N.rotPerm x))) <|> (at_ r2 fun x => some (idx N e r1 x.symm)) <|>
      (at_ r1 fun x => some (idx N e corner x))
    cFrom := at_ m1 fun x => some (idx N e corner x)
    isCorner := decide (k = corner) && d.isSome
    sig := (d.map R.sig).getD 0
    pA := at_ corner fun x =>
      if ∃ j, j < R.L ∧ x = R.a j then some (idx N e corner (N.rotPerm.symm x)) else none
    pB := decide (k = corner ∧ ∃ x ∈ d, ∃ j, j < R.L ∧ x = N.rotPerm.symm (R.a j))
    cap := if k = corner then (d.map fun x => (cap x).toNat).getD 0 else 0 }

end Net

end SsspFlow.Congest
