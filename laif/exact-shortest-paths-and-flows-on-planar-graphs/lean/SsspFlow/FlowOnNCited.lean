import SsspFlow.FlowOnN
import SsspFlow.AggProof
import SsspFlow.SmoothRun

/-!
# The exact maximum flow on the network from the three cited results

`exactFlow_onN_of_cited`: the statement of `exactFlow_onN_of_boxes` with the aggregation primitive proved
(`aggBox`) and the Exact SSSP bound derived from the cited results (`exactSssp_of_cited`), so that only
`RealizationBox`, `DistanceLabelBox` and `FaceIdBox` remain as hypotheses.
-/

set_option autoImplicit false

namespace SsspFlow.Congest

open XNode Kind FourColor FlowScaling
open Cslib.Congest Cslib.Congest.Algorithm

/-- **The exact maximum st-flow, with the flow on every dart, on the network itself**, from the realization of
metrics, the distance labels and the names of the faces. -/
theorem exactFlow_onN_of_cited {Cr Cl cl : ℕ} (hC : RealizationBox Cr) (hL : DistanceLabelBox Cl cl)
    (hF : FaceIdBox) (a : ℕ) :
    ∃ C c : ℕ, ∀ m D : ℕ, 1 ≤ D →
      ∃ (σ : Type) (A : Algorithm (Fin m) (NodeIn m) σ (C * (logN m + 1) ^ c))
        (out : Fin m → σ → Fin m → ℤ) (T : ℕ),
        T ≤ C * (logN m + 1) ^ c * D ∧
        ∀ (N : Net (Fin m)) (R : N.RPath),
          N.toRot.Planar → N.toRot.Connected → (∀ v, ∃ u, N.G.Adj v u) → N.DiamLE D → 1 ≤ R.L → R.L ≤ D →
          ∀ cap : N.G.Dart → ℤ, (∀ z, 0 ≤ cap z) →
            (m + 1) * (∑ z : N.G.Dart, (cap z).toNat + 1) ≤ (m + 2) ^ a →
            let f := fun z : N.G.Dart => out z.fst (A.run N.G (R.nodeIn cap) T z.fst) z.snd
            ∃ lam : ℤ, R.IsStFlow f lam ∧ (∀ z, f z ≤ cap z) ∧
              ∀ (g : N.G.Dart → ℤ) (y' : ℤ), R.IsStFlow g y' → (∀ z, g z ≤ cap z) → y' ≤ lam :=
  exactFlow_onN_of_boxes hC hL hF aggBox (exactSssp_of_cited hC hL hF) a


end SsspFlow.Congest
