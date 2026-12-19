import Mathlib
import CycA
import U12A1_Defs

/-!
# Orthogonal sums of Euclidean and module lattices
-/

open CycA U12A1 Polynomial

namespace U12Y2

/-- The orthogonal sum of two Euclidean lattices. -/
@[reducible] noncomputable def prodEuc (A B : EucLat) : EucLat where
  Λ := A.Λ × B.Λ
  B := A.B.compl₁₂ (LinearMap.fst ℤ A.Λ B.Λ) (LinearMap.fst ℤ A.Λ B.Λ) +
    B.B.compl₁₂ (LinearMap.snd ℤ A.Λ B.Λ) (LinearMap.snd ℤ A.Λ B.Λ)
  symm := fun x y => by
    show A.B x.1 y.1 + B.B x.2 y.2 = A.B y.1 x.1 + B.B y.2 x.2
    rw [A.symm x.1 y.1, B.symm x.2 y.2]
  pos := fun x hx => by
    show 0 < A.B x.1 x.1 + B.B x.2 x.2
    by_cases h1 : x.1 = 0
    · have h2 : x.2 ≠ 0 := fun h2 => hx (Prod.ext h1 h2)
      rw [h1]; simpa using B.pos _ h2
    · have := A.pos _ h1
      have := B_self_nonneg B x.2
      linarith
  free := inferInstanceAs (Module.Free ℤ (A.Λ × B.Λ))
  fin := inferInstanceAs (Module.Finite ℤ (A.Λ × B.Λ))

theorem prodEuc_B (A B : EucLat) (x y : (prodEuc A B).Λ) :
    (prodEuc A B).B x y = A.B x.1 y.1 + B.B x.2 y.2 := rfl

theorem rkL_prod (A B : EucLat) : rkL (prodEuc A B) ⊤ = rkL A ⊤ + rkL B ⊤ := by
  simp only [rkL, finrank_top]
  exact Module.finrank_prod

theorem detSq_prod (A B : EucLat) :
    detSq (prodEuc A B) ⊤ = detSq A ⊤ * detSq B ⊤ := by
  let bA := Module.finBasis ℤ A.Λ
  let bB := Module.finBasis ℤ B.Λ
  let b : Module.Basis (Fin (Module.finrank ℤ A.Λ) ⊕ Fin (Module.finrank ℤ B.Λ)) ℤ
      (⊤ : Submodule ℤ (prodEuc A B).Λ) :=
    (bA.prod bB).map (Submodule.topEquiv.symm : (A.Λ × B.Λ) ≃ₗ[ℤ] _)
  let bAt : Module.Basis (Fin (Module.finrank ℤ A.Λ)) ℤ (⊤ : Submodule ℤ A.Λ) :=
    bA.map Submodule.topEquiv.symm
  let bBt : Module.Basis (Fin (Module.finrank ℤ B.Λ)) ℤ (⊤ : Submodule ℤ B.Λ) :=
    bB.map Submodule.topEquiv.symm
  rw [detSq_eq (prodEuc A B) ⊤ b, detSq_eq A ⊤ bAt, detSq_eq B ⊤ bBt, ← abs_mul]
  congr 1
  have : (Matrix.of fun i j => (((prodEuc A B).B (b i) (b j) : ℚ) : ℝ)) =
      Matrix.fromBlocks (Matrix.of fun i j => ((A.B (bAt i) (bAt j) : ℚ) : ℝ)) 0 0
        (Matrix.of fun i j => ((B.B (bBt i) (bBt j) : ℚ) : ℝ)) := by
    have hb : ∀ i, ((b i : (⊤ : Submodule ℤ (A.Λ × B.Λ))) : A.Λ × B.Λ) =
        Sum.elim (fun i => (bA i, 0)) (fun j => (0, bB j)) i := by
      rintro (i | j) <;> simp [b, Module.Basis.prod_apply]
    have hbA : ∀ i, ((bAt i : (⊤ : Submodule ℤ A.Λ)) : A.Λ) = bA i := fun i => by simp [bAt]
    have hbB : ∀ i, ((bBt i : (⊤ : Submodule ℤ B.Λ)) : B.Λ) = bB i := fun i => by simp [bBt]
    ext i j
    rcases i with i | i <;> rcases j with j | j <;>
      simp [hb, hbA, hbB, prodEuc_B, Matrix.fromBlocks]
  rw [this, Matrix.det_fromBlocks_zero₂₁]

/-- The diagonal action of module lattices of the same conductor on the orthogonal sum. -/
noncomputable def prodMod {A B : EucLat} {c k l : ℕ} (MA : ModLat A c k) (MB : ModLat B c l) :
    ModLat (prodEuc A B) c (k + l) where
  ζ := LinearMap.prodMap MA.ζ MB.ζ
  iso := fun x y => by
    show A.B (MA.ζ x.1) (MA.ζ y.1) + B.B (MB.ζ x.2) (MB.ζ y.2) = A.B x.1 y.1 + B.B x.2 y.2
    rw [MA.iso, MB.iso]
  root := by
    have hpow : ∀ (n : ℕ) (x : A.Λ × B.Λ),
        (LinearMap.prodMap MA.ζ MB.ζ ^ n) x = ((MA.ζ ^ n) x.1, (MB.ζ ^ n) x.2) := by
      intro n
      induction n with
      | zero => intro x; simp
      | succ n ih =>
        intro x
        rw [pow_succ, Module.End.mul_apply, ih, pow_succ, pow_succ]
        simp
    have key : ∀ (p : ℤ[X]) (x : A.Λ × B.Λ),
        aeval (LinearMap.prodMap MA.ζ MB.ζ) p x = (aeval MA.ζ p x.1, aeval MB.ζ p x.2) := by
      intro p
      induction p using Polynomial.induction_on' with
      | add p q hp hq =>
        intro x
        simp only [map_add, LinearMap.add_apply, hp, hq]
        rfl
      | monomial n a =>
        intro x
        simp only [aeval_monomial, Module.End.mul_apply, Module.algebraMap_end_apply, hpow]
        simp
    refine LinearMap.ext fun x => ?_
    rw [key, LinearMap.zero_apply]
    exact Prod.ext (by simp [MA.root]) (by simp [MB.root])
  rank := by
    have : Module.finrank ℤ (A.Λ × B.Λ) = Module.finrank ℤ A.Λ + Module.finrank ℤ B.Λ :=
      Module.finrank_prod
    show Module.finrank ℤ (A.Λ × B.Λ) = _
    rw [this, MA.rank, MB.rank]; ring

end U12Y2
