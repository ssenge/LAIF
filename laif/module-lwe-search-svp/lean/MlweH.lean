import Mathlib
import MlweC
import MlweD
import MlweE
import MlweF
import MlweG
import MlweH0
import MlweH1
import MlweH2b
import MlweH3c

/-!
# Corollary 6 in a concrete world; algebraic core of Lemma 8

`corollary6_model`: Corollary 6 for every `SWorld` whose cited hypotheses hold.
`lemma8_alg` (module MlweH3c): the algebraic instantiation of the distinguisher-to-search step
over a finite torus, with success probability at least `3/4`.
-/

open MlweH in
/-- Corollary 6 in one world, from the cited primitives only. -/
theorem corollary6_model (W : SWorld) {C1 Ce : ℝ} (hC1 : 0 < C1) (hCe : 0 < Ce)
    (hW : W.WorldOK) (hP : W.PinskerAll) (hK : W.GaussKL) (hm : W.OutMonoW)
    (hI : W.InitOut) (h22 : W.Prop22 Ce) :
    ∃ C₆ : ℝ, 1 ≤ C₆ ∧ MlweD.Cor6Spec W.iface C₆ :=
  SWorld.cor6Spec_world hC1 hCe hW hP hK hm hI h22

#print axioms corollary6_model
#print axioms MlweH.lemma8_alg
