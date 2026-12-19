import Mathlib
import CycA
import U12A1_Defs

set_option linter.unusedSimpArgs false
set_option linter.deprecated false

/-!
# A sublattice as a Euclidean lattice

A sublattice `W` of a Euclidean lattice `L` is a Euclidean lattice with the restricted form.
Its rank, squared covolume and normalized determinant agree with those of `W` inside `L`, and its
Gaussian mass is at most that of `L`.
-/

open CycA

namespace U12A3
open U12A1

/-- The sublattice `W` of `L` with the restricted bilinear form. -/
noncomputable def subEuc (L : EucLat) (W : Submodule ℤ L.Λ) : EucLat where
  Λ := W
  B := L.B.compl₁₂ W.subtype W.subtype
  symm := fun x y => L.symm x.1 y.1
  pos := fun x hx => L.pos x.1 (fun h => hx (Subtype.ext h))
  free := inferInstance
  fin := inferInstance

theorem subEuc_B (L : EucLat) (W : Submodule ℤ L.Λ) (x y : (subEuc L W).Λ) :
    (subEuc L W).B x y = L.B x.1 y.1 := rfl

theorem rkL_subEuc (L : EucLat) (W : Submodule ℤ L.Λ) : rkL (subEuc L W) ⊤ = rkL L W := by
  simp only [rkL, finrank_top]
  rfl

theorem detSq_subEuc (L : EucLat) (W : Submodule ℤ L.Λ) :
    detSq (subEuc L W) ⊤ = detSq L W := by
  let b := Module.finBasis ℤ W
  let bT : Module.Basis (Fin (Module.finrank ℤ W)) ℤ (⊤ : Submodule ℤ (subEuc L W).Λ) :=
    b.map (Submodule.topEquiv (R := ℤ) (M := W)).symm
  rw [detSq_eq (subEuc L W) ⊤ bT, detSq]
  congr 2

theorem nd_subEuc (L : EucLat) (W : Submodule ℤ L.Λ) :
    nd (subEuc L W) ⊤ = nd L W := by
  rw [nd, nd, detSq_subEuc, rkL_subEuc]

theorem rho_subEuc_le (L : EucLat) (W : Submodule ℤ L.Λ) (s : ℝ) :
    rho (subEuc L W) s ⊤ ≤ rho L s ⊤ := by
  let f : (⊤ : Set (subEuc L W).Λ) → (⊤ : Set L.Λ) := fun y => ⟨y.1.1, trivial⟩
  have hf : Function.Injective f := fun y z h => by
    have h1 : y.1.1 = z.1.1 := congrArg (fun t : (⊤ : Set L.Λ) => t.1) h
    exact Subtype.ext (Subtype.ext h1)
  exact ENNReal.tsum_comp_le_tsum_of_injective hf
    (fun x : (⊤ : Set L.Λ) => ENNReal.ofReal (Real.exp (-Real.pi * (L.B x.1 x.1 : ℝ) / s ^ 2)))

end U12A3
