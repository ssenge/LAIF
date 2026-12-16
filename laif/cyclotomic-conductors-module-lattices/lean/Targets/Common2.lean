import Mathlib
import Targets.Common

/-!
# Lattice objects over `R = Z[ζ_c]`

Weighted norm on `R^k`, Gram determinants of `Z`-sublattices, the normalised determinant `nd` and
`ndmin` of an `R`-submodule of `R^k`.
-/

open scoped NumberField

namespace Targets

/-- Weighted Hermitian form on `K^k`: `⟨x, y⟩_w = Σ_i w_i² ⟨x_i, y_i⟩`. -/
noncomputable def hipW (c : ℕ) [NeZero c] {k : ℕ} (w : Fin k → ℝ) (x y : Fin k → Kc c) : ℝ :=
  ∑ i, w i ^ 2 * hip c (x i) (y i)

/-- Gram determinant of a finite family in `K^k` for the weighted form. -/
noncomputable def gramDetW (c : ℕ) [NeZero c] {k r : ℕ} (w : Fin k → ℝ) (v : Fin r → Fin k → Kc c) : ℝ :=
  (Matrix.of fun i j => hipW c w (v i) (v j)).det

/-- Gram determinant of a family in `K` for `hip`. -/
noncomputable def gramDet (c : ℕ) [NeZero c] {r : ℕ} (v : Fin r → Kc c) : ℝ :=
  (Matrix.of fun i j => hip c (v i) (v j)).det

/-- Normalised determinant of a `Z`-submodule `X ⊆ R^k` of rank `r`: `nd(X) = (Gram det)^(1/(2r))`
for a `Z`-basis of `X` (the Gram determinant does not depend on the basis). -/
noncomputable def ndSub (c : ℕ) [NeZero c] {k : ℕ} (w : Fin k → ℝ) (X : Submodule ℤ (Fin k → Rc c)) : ℝ :=
  haveI := Classical.propDecidable
  if h : ∃ b : Module.Basis (Fin (Module.finrank ℤ X)) ℤ X, True then
    (gramDetW c w (fun i => fun j => (((Classical.choose h) i : Fin k → Rc c) j : Kc c))) ^
      (1 / (2 * (Module.finrank ℤ X : ℝ)))
  else 0

/-- `ndmin(L)`: the least `nd(X)` over the nonzero `R`-submodules `X ≤ L`. -/
noncomputable def ndmin (c : ℕ) [NeZero c] {k : ℕ} (w : Fin k → ℝ) (L : Submodule (Rc c) (Fin k → Rc c)) : ℝ :=
  sInf {t | ∃ X : Submodule (Rc c) (Fin k → Rc c), X ≤ L ∧ X ≠ ⊥ ∧ t = ndSub c w (X.restrictScalars ℤ)}

/-- Weights of the `ω`-norm on `R^(d+m)`: `ω` on the `d` coordinates of `s`, `1` on the `m` coordinates of `e`. -/
def wOm (d m : ℕ) (ω : ℝ) : Fin (d + m) → ℝ := Fin.append (fun _ : Fin d => ω) (fun _ : Fin m => 1)

/-- The `R`-linear map `(s, e) ↦ A s + e` from `R^(d+m)` to `R_q^m`. -/
noncomputable def LamAmap (c : ℕ) [NeZero c] (q d m : ℕ) (A : Matrix (Fin m) (Fin d) (Rq c q)) :
    (Fin (d + m) → Rc c) →ₗ[Rc c] (Fin m → Rq c q) where
  toFun x := fun j => (∑ i, A j i * Ideal.Quotient.mk (qI c q) (x (Fin.castAdd m i))) +
    Ideal.Quotient.mk (qI c q) (x (Fin.natAdd d j))
  map_add' x y := by
    ext j
    simp only [Pi.add_apply, map_add, mul_add, Finset.sum_add_distrib]
    ring
  map_smul' r x := by
    ext j
    simp only [Pi.smul_apply, smul_eq_mul, map_mul, RingHom.id_apply, Algebra.smul_def,
      Ideal.Quotient.algebraMap_eq, Finset.mul_sum, mul_add]
    congr 1
    exact Finset.sum_congr rfl fun i _ => by ring

/-- The lattice `Λ_A = {(s, e) ∈ R^d × R^m : A s + e ≡ 0 mod q}`, an `R`-submodule of `R^(d+m)` of index `q^(mn)`. -/
noncomputable def LamA (c : ℕ) [NeZero c] (q d m : ℕ) (A : Matrix (Fin m) (Fin d) (Rq c q)) :
    Submodule (Rc c) (Fin (d + m) → Rc c) :=
  LinearMap.ker (LamAmap c q d m A)

/-- `λ_q = ω^(d/k) q^(m/k)`, `k = d + m`. -/
noncomputable def lamQ (q d m : ℕ) (ω : ℝ) : ℝ :=
  ω ^ ((d : ℝ) / (d + m : ℕ)) * (q : ℝ) ^ ((m : ℝ) / (d + m : ℕ))

end Targets
