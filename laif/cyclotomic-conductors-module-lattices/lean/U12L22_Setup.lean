import Mathlib
import CycA
import CycF

/-!
# Lemma 22: the objects

`R = Z[X]/(Phi_c)` is the ring `Z[zeta_c]`. A module lattice `M` of conductor `c` (a Euclidean lattice with an
isometry `zeta`, `Phi_c(zeta) = 0`) is an `R`-module, `R_q = R/qR`, `M/qM = M / (qR . M)`, and for
`g in M^k` the matrix of coordinates of the vectors `zeta^j g_i` is `Dmat`.
-/

open Polynomial

namespace U12L22

noncomputable section

/-- The ring `R = Z[zeta_c] = Z[X]/(Phi_c)`. -/
abbrev Rc (c : ℕ) := AdjoinRoot (cyclotomic c ℤ)

variable {L : CycA.EucLat} {c k : ℕ}

/-- The action of `R` on a module lattice: `X` acts as `zeta`. -/
noncomputable def actHom (M : CycA.ModLat L c k) : Rc c →+* Module.End ℤ L.Λ :=
  Ideal.Quotient.lift (Ideal.span {cyclotomic c ℤ}) (Polynomial.aeval M.ζ).toRingHom (by
    intro a ha
    obtain ⟨b, rfl⟩ := Ideal.mem_span_singleton.mp ha
    simp [M.root])

/-- The underlying group of a module lattice, as an `R`-module. -/
def RMod (_M : CycA.ModLat L c k) : Type := L.Λ

instance (M : CycA.ModLat L c k) : AddCommGroup (RMod M) := inferInstanceAs (AddCommGroup L.Λ)

noncomputable instance (M : CycA.ModLat L c k) : Module (Rc c) (RMod M) :=
  Module.compHom L.Λ (actHom M)

/-- The ideal `qR`. -/
noncomputable def qIdeal (c q : ℕ) : Ideal (Rc c) := Ideal.span {(q : Rc c)}

/-- `R_q = R / qR`. -/
abbrev Rq (c q : ℕ) := Rc c ⧸ qIdeal c q

/-- `M / qM`. -/
abbrev MQ (M : CycA.ModLat L c k) (q : ℕ) := RMod M ⧸ (qIdeal c q • (⊤ : Submodule (Rc c) (RMod M)))

example (M : CycA.ModLat L c k) (q : ℕ) : Module (Rq c q) (MQ M q) := inferInstance

end

end U12L22
