import SsspFlow.LocalFixed
import SsspFlow.LocalFun
import SsspFlow.HostSimK

/-!
# Hosts of the dual network

The input of a vertex of the network, the identifiers of the expansion and their hosts, and the local input of
a vertex as data for the nodes of the expansion that it hosts.
-/

set_option autoImplicit false

namespace SsspFlow.Congest

open XNode Kind FourColor FlowScaling
open Cslib.Congest Cslib.Congest.Algorithm

/-- What a vertex of `N` knows: its rotation list, marks and capacities of its darts in that order,
and tail and head of the first dart of the path. Its own identifier is the argument of the algorithm. -/
structure NodeIn (m : ℕ) where
  nbrs : List (Fin m)
  marks : List (Option PMark)
  caps : List ℕ
  root : Fin m × Fin m

/-- The number of identifiers of the dual network over `Fin m`. -/
abbrev idCard (m : ℕ) : ℕ := Fintype.card (Fin m × Fin m × Kind)

/-- The fixed naming of the nodes of the dual network; every vertex can compute it. -/
noncomputable def idEquiv (m : ℕ) : Fin m × Fin m × Kind ≃ Fin (idCard m) := Fintype.equivFin _

/-- The vertex of `N` that simulates the node `a` of the dual network. -/
noncomputable def simHost (m : ℕ) (a : Fin (idCard m)) : Fin m := ((idEquiv m).symm a).1

namespace Net

variable {m : ℕ} {N : Net (Fin m)}

noncomputable def RPath.nodeIn (R : N.RPath) (cap : N.G.Dart → ℤ) (v : Fin m) : NodeIn m :=
  { nbrs := N.rotList v
    marks := (N.dartsAt v).map R.mark
    caps := (N.dartsAt v).map fun x => (cap x).toNat
    root := ((R.a 0).fst, (R.a 0).snd) }

end Net

end SsspFlow.Congest
