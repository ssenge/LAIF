import Mathlib
import CycA
import U12A1_Defs
import U12Y2_Index
import U12Y2_Prod

/-!
# Weighted orthogonal sums and the covolume of an isometric embedding up to a scalar
-/

open CycA U12A1 Polynomial Matrix

namespace U12Y2

/-- A Euclidean lattice with its form multiplied by a positive integer. -/
@[reducible] noncomputable def scEuc (A : EucLat) (s : ℕ) (hs : 0 < s) : EucLat where
  Λ := A.Λ
  B := (s : ℚ) • A.B
  symm := fun x y => by
    show (s : ℚ) * A.B x y = (s : ℚ) * A.B y x
    rw [A.symm]
  pos := fun x hx => by
    show 0 < (s : ℚ) * A.B x x
    exact mul_pos (by exact_mod_cast hs) (A.pos x hx)
  free := inferInstanceAs (Module.Free ℤ A.Λ)
  fin := inferInstanceAs (Module.Finite ℤ A.Λ)

theorem scEuc_B (A : EucLat) (s : ℕ) (hs : 0 < s) (x y : (scEuc A s hs).Λ) :
    (scEuc A s hs).B x y = (s : ℚ) * A.B x y := rfl

/-- The module structure of the weighted lattice. -/
noncomputable def scMod {A : EucLat} {c k : ℕ} (M : ModLat A c k) (s : ℕ) (hs : 0 < s) :
    ModLat (scEuc A s hs) c k where
  ζ := M.ζ
  iso := fun x y => by
    show (s : ℚ) * A.B (M.ζ x) (M.ζ y) = (s : ℚ) * A.B x y
    rw [M.iso]
  root := M.root
  rank := M.rank

/-- The covolume of the image of an embedding that multiplies the form by `s`. -/
theorem detSq_range_scaled (A L : EucLat) (f : A.Λ →ₗ[ℤ] L.Λ) (hf : Function.Injective f)
    (s : ℚ) (hB : ∀ x y, L.B (f x) (f y) = s * A.B x y) :
    rkL L (LinearMap.range f) = rkL A ⊤ ∧
      detSq L (LinearMap.range f) = ((s : ℚ) : ℝ) ^ (rkL A ⊤) * detSq A ⊤ := by
  let bA := Module.finBasis ℤ A.Λ
  let e := LinearEquiv.ofInjective f hf
  let b' : Module.Basis (Fin (Module.finrank ℤ A.Λ)) ℤ (LinearMap.range f) := bA.map e
  let bt : Module.Basis (Fin (Module.finrank ℤ A.Λ)) ℤ (⊤ : Submodule ℤ A.Λ) :=
    bA.map Submodule.topEquiv.symm
  refine ⟨?_, ?_⟩
  · unfold rkL
    rw [finrank_top]
    exact e.symm.finrank_eq
  · rw [detSq_eq_gram_det L _ b', detSq_eq_gram_det A ⊤ bt]
    have : gramMat L (fun i => ((b' i : LinearMap.range f) : L.Λ)) =
        s • gramMat A (fun i => ((bt i : (⊤ : Submodule ℤ A.Λ)) : A.Λ)) := by
      ext i j
      simp only [gramMat, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul]
      exact hB _ _
    rw [this, Matrix.det_smul]
    push_cast
    simp [rkL, finrank_top]

end U12Y2
