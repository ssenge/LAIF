import Mathlib
import CycA
import U12A1_Defs

set_option linter.unusedSimpArgs false

/-!
# Module lattice instances of conductor `c`

An instance of conductor `c` is a rational symmetric positive definite Gram matrix `G` on `ℤ^r`
together with an integer matrix `Z` that is an isometry of `G` and a root of the cyclotomic
polynomial `Φ_c`.
-/

open CycA Matrix Polynomial

namespace U12Y5

/-- A module lattice of conductor `c` on `ℤ^r`: a symmetric positive definite rational Gram matrix `G`
and an integer isometry `Z` of `G` with `Φ_c(Z) = 0`, with `φ(c) ∣ r` and `0 < r`. -/
structure FiltInst (c : ℕ) where
  r : ℕ
  G : Matrix (Fin r) (Fin r) ℚ
  symm : G.IsSymm
  pd : G.PosDef
  Z : Matrix (Fin r) (Fin r) ℤ
  iso : (Z.map (Int.cast : ℤ → ℚ))ᵀ * G * Z.map Int.cast = G
  root : Polynomial.aeval Z (Polynomial.cyclotomic c ℤ) = 0
  hr : Nat.totient c ∣ r ∧ 0 < r

namespace FiltInst

variable {c : ℕ}

/-- Bit length of the entries: the rank plus the sizes of numerators and denominators of `G` and of
the entries of `Z`. -/
def bits (x : FiltInst c) : ℕ :=
  x.r + ∑ i, ∑ j, (Nat.size (x.G i j).num.natAbs + Nat.size (x.G i j).den) +
    ∑ i, ∑ j, Nat.size (x.Z i j).natAbs

/-- Entrywise cast of an integer vector to `ℚ`. -/
def cv {r : ℕ} (u : Fin r → ℤ) : Fin r → ℚ := fun i => (u i : ℚ)

lemma cv_add {r : ℕ} (u v : Fin r → ℤ) : cv (u + v) = cv u + cv v := by ext; simp [cv]
lemma cv_smul {r : ℕ} (a : ℤ) (u : Fin r → ℤ) : cv (a • u) = (a : ℚ) • cv u := by ext; simp [cv]

/-- The bilinear form `(u, v) ↦ uᵀ G v` on `ℤ^r`. -/
def form (x : FiltInst c) : (Fin x.r → ℤ) →ₗ[ℤ] (Fin x.r → ℤ) →ₗ[ℤ] ℚ :=
  LinearMap.mk₂ ℤ (fun u v => cv u ⬝ᵥ (x.G *ᵥ cv v))
    (by intro u u' v; simp [cv_add, add_dotProduct])
    (by intro a u v; simp only [cv_smul, smul_dotProduct]; simp [zsmul_eq_mul])
    (by intro u v v'; simp [cv_add, Matrix.mulVec_add, dotProduct_add])
    (by intro a u v; simp only [cv_smul, Matrix.mulVec_smul, dotProduct_smul]; simp [zsmul_eq_mul])

lemma form_apply (x : FiltInst c) (u v : Fin x.r → ℤ) :
    x.form u v = cv u ⬝ᵥ (x.G *ᵥ cv v) := rfl

lemma form_symm (x : FiltInst c) (u v : Fin x.r → ℤ) : x.form u v = x.form v u := by
  rw [form_apply, form_apply, dotProduct_mulVec, dotProduct_comm, ← Matrix.mulVec_transpose,
    x.symm.eq]

lemma form_pos (x : FiltInst c) (u : Fin x.r → ℤ) (hu : u ≠ 0) : 0 < x.form u u := by
  have h := x.pd.dotProduct_mulVec_pos (x := cv u) (by
    intro h; apply hu; ext i; have := congrFun h i; simpa [cv] using this)
  simpa [form_apply] using h

/-- The Euclidean lattice `ℤ^r` with the form `uᵀ G v`. -/
def toEuc (x : FiltInst c) : EucLat where
  Λ := Fin x.r → ℤ
  B := x.form
  symm := x.form_symm
  pos := x.form_pos

lemma cv_mulVec {r : ℕ} (Z : Matrix (Fin r) (Fin r) ℤ) (u : Fin r → ℤ) :
    cv (Z *ᵥ u) = (Z.map (Int.cast : ℤ → ℚ)) *ᵥ cv u := by
  ext i
  simp [cv, Matrix.mulVec, dotProduct]

lemma form_Z (x : FiltInst c) (u v : Fin x.r → ℤ) : x.form (x.Z *ᵥ u) (x.Z *ᵥ v) = x.form u v := by
  rw [form_apply, form_apply, cv_mulVec, cv_mulVec]
  set Zq := x.Z.map (Int.cast : ℤ → ℚ)
  have h := x.iso
  calc (Zq *ᵥ cv u) ⬝ᵥ (x.G *ᵥ (Zq *ᵥ cv v))
      = cv u ⬝ᵥ (Zqᵀ *ᵥ (x.G *ᵥ (Zq *ᵥ cv v))) := by
        rw [dotProduct_comm, dotProduct_mulVec, ← Matrix.mulVec_transpose, dotProduct_comm]
    _ = cv u ⬝ᵥ ((Zqᵀ * x.G * Zq) *ᵥ cv v) := by
        rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
    _ = cv u ⬝ᵥ (x.G *ᵥ cv v) := by rw [h]

/-- The module structure: `ζ = Z`. -/
def toMod (x : FiltInst c) : ModLat x.toEuc c (x.r / Nat.totient c) where
  ζ := (Matrix.toLinAlgEquiv' (R := ℤ) (n := Fin x.r)) x.Z
  iso := fun u v => x.form_Z u v
  root := by
    have := Polynomial.aeval_algHom_apply
      ((Matrix.toLinAlgEquiv' (R := ℤ) (n := Fin x.r)).toAlgHom) x.Z (cyclotomic c ℤ)
    refine this.trans ?_
    rw [x.root]; exact map_zero _
  rank := by
    change Module.finrank ℤ (Fin x.r → ℤ) = _
    rw [Module.finrank_fintype_fun_eq_card]
    simp [Nat.div_mul_cancel x.hr.1]

end FiltInst
end U12Y5
