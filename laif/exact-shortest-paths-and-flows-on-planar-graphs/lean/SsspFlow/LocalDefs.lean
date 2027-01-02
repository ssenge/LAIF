import SsspFlow.FlowOneAlg

set_option autoImplicit false

/-!
# Local inputs of the dual network

The local input of a node of the dual network, the marks of the path, the zigzag path through the corners next
to it, the prescribed cut corners at its two ends, and the local data with the arcs restricted to neighbours.
-/

namespace SsspFlow.Congest

open XNode Kind FourColor FlowScaling
open Cslib.Congest Cslib.Congest.Algorithm

/-- The mark of a dart of the path: whether it points back (`a k`) or on (`(a k).symm`), and whether `k` is odd. -/
abbrev PMark := Bool × Bool

/-- The local input of a node of the dual network: data of the node and of its host vertex only. -/
structure LocIn (n : ℕ) where
  /-- The neighbours of the node in the dual network, in rotation order. -/
  nbrs : List (Fin n)
  /-- `none`: a pendant node; `some none`: a centre; `some (some k)`: the node of kind `k` of a dart. -/
  role : Option (Option Kind)
  /-- The marks of the darts at the host vertex, in rotation order of `N`. -/
  marks : List (Option PMark)
  /-- The position of the own dart in that order. -/
  pos : ℕ
  /-- The capacity of the own dart, at its corner; `0` elsewhere. -/
  cap : ℕ
  /-- The identifier of the corner of the first dart of the path. -/
  root : Fin n

namespace Net

variable {V : Type} [Fintype V] [DecidableEq V] {N : Net V}

open Classical in
noncomputable def RPath.mark (R : N.RPath) (x : N.G.Dart) : Option PMark :=
  if h : ∃ k, k < R.L ∧ x = R.a k then some (true, decide (h.choose % 2 = 1))
  else if h : ∃ k, k < R.L ∧ x = (R.a k).symm then some (false, decide (h.choose % 2 = 1))
  else none

open Classical in
noncomputable def RPath.locIn (R : N.RPath) {n : ℕ} (e : V × V × Kind ≃ Fin n) (cap : N.G.Dart → ℤ)
    (a : Fin n) : LocIn n :=
  let p := e.symm a
  { nbrs := (dualNet N e).rotList a
    role := if N.G.Adj p.1 p.2.1 then some (some p.2.2)
      else if p.2.1 = p.1 ∧ p.2.2 = corner then some none else none
    marks := (N.dartsAt p.1).map R.mark
    pos := (N.rotList p.1).idxOf p.2.1
    cap := if h : N.G.Adj p.1 p.2.1 then (if p.2.2 = corner then (cap ⟨(p.1, p.2.1), h⟩).toNat else 0) else 0
    root := idx N e corner (R.a 0) }

/-- The path of `exists_spath`, as a definition. -/
noncomputable def RPath.zigPath (R : N.RPath) (hL : 1 ≤ R.L) {n : ℕ} (e : V × V × Kind ≃ Fin n) :
    SPath (dualNet N e) :=
  SPath.ofList (R.zig.map (xPad N e).ι)
    (by
      intro h
      have hhd := (R.zig_spec hL).2.2.2.1
      rw [List.map_eq_nil_iff] at h
      rw [h] at hhd
      simp at hhd)
    ((R.zig_spec hL).1.map (Function.LeftInverse.injective (xPad N e).back_ι))
    (List.isChain_map_of_isChain _ (fun _ _ h => padNet_adj_ι (P := xPad N e) (N₀ := N.xNet) h)
      (R.zig_spec hL).2.1)

/-- The prescribed corner at the node `a`: the dart to its first neighbour. -/
def IsCut {n : ℕ} (M : Net (Fin n)) (a : Fin n) (x : M.G.Dart × Bool) : Prop :=
  x.1.fst = a ∧ (M.rotList a).head? = some x.1.snd ∧ x.2 = true

/-- `dloc` with the arcs restricted to neighbours (the only values the algorithms read). -/
noncomputable def RPath.dlocR (R : N.RPath) {n : ℕ} (e : V × V × Kind ≃ Fin n) (Q : SPath (dualNet N e))
    (x y : (dualNet N e).G.Dart × Bool) (cap : N.G.Dart → ℤ) (a : Fin n) : DualLoc n :=
  { R.dloc e Q x y cap a with
    arcOut := fun u => if u ∈ (dualNet N e).rotList a then (R.dloc e Q x y cap a).arcOut u else none
    arcIn := fun u => if u ∈ (dualNet N e).rotList a then (R.dloc e Q x y cap a).arcIn u else none }

end Net

/-- The second neighbour in rotation order. -/
def snd1 {n : ℕ} (M : Net (Fin n)) (a : Fin n) : Fin n := ((M.rotList a)[1]?).getD a


end SsspFlow.Congest
