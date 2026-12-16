import Mathlib
import U12L7_Descent
open Finset Module

/-!
# Lemma 7 (descent of forms), real places

`σ'` is a real place of `F'`.  The real places of `F` above it are given by embeddings `ev w : F → ℝ`
with `ev w ∘ (F' → F) = σ'` whose sum is the trace: `Σ_w ev w x = σ'(Tr_{F/F'} x)`.
On `E = ℝ ⊗_{F'} M` the element `θ` acts by `Θ`, and `T'` extends to a real bilinear form `T'_ℝ`.
The part of `E` at the place `w` is the eigenspace of `Θ` for `ev w θ`.
-/

namespace U12L7

section Places
variable {F' F : Type*} [Field F'] [Field F] [Algebra F' F] [CharZero F'] [FiniteDimensional F' F]

/-- The real places of `F` above the real place `σ'` of `F'`: a finite family of real embeddings of `F`
over `σ'` whose sum is `σ' ∘ Tr_{F/F'}` (all embeddings, each once; `F` totally real). -/
structure Places (σ' : F' →+* ℝ) where
  ι : Type
  [fin : Fintype ι]
  ev : ι → F →+* ℝ
  above : ∀ w, (ev w).comp (algebraMap F' F) = σ'
  trace : ∀ x : F, ∑ w, ev w x = σ' (Algebra.trace F' F x)

attribute [instance] Places.fin

variable {σ' : F' →+* ℝ} (P : Places (F' := F') (F := F) σ') (pb : PowerBasis F' F) {b : Fin pb.dim → F}

/-- `Σ_w σ_w(b_j) σ_w(θ)^i = δ_{ij}`. -/
lemma places_dual (hb : IsDualBasis pb b) (i j : Fin pb.dim) :
    ∑ w, P.ev w (b j) * P.ev w pb.gen ^ (i : ℕ) = if i = j then 1 else 0 := by
  have : ∀ w, P.ev w (b j) * P.ev w pb.gen ^ (i : ℕ) = P.ev w (b j * pb.gen ^ (i : ℕ)) := by
    intro w; simp
  simp only [this]
  rw [P.trace, hb i j]
  split_ifs <;> simp

lemma places_card : Fintype.card P.ι = pb.dim := by
  have h := P.trace 1
  have h1 : Algebra.trace F' F (1 : F) = (pb.dim : F') := by
    have := Algebra.trace_algebraMap (R := F') (S := F) (1 : F')
    rw [map_one] at this
    rw [this, ← pb.finrank, nsmul_eq_mul, mul_one]
  simp only [map_one, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one, h1, map_natCast] at h
  exact_mod_cast h

/-- Inverse matrices: `Σ_j σ_v(b_j) σ_w(θ)^j = δ_{vw}`. -/
lemma places_dual' [DecidableEq P.ι] (hb : IsDualBasis pb b) (v w : P.ι) :
    ∑ j : Fin pb.dim, P.ev v (b j) * P.ev w pb.gen ^ (j : ℕ) = if v = w then 1 else 0 := by
  let A : Matrix (Fin pb.dim) P.ι ℝ := Matrix.of fun j w => P.ev w (b j)
  let Θ : Matrix P.ι (Fin pb.dim) ℝ := Matrix.of fun w i => P.ev w pb.gen ^ (i : ℕ)
  have h1 : A * Θ = 1 := by
    ext j i
    simp only [Matrix.mul_apply, A, Θ, Matrix.of_apply, Matrix.one_apply]
    rw [places_dual P pb hb i j]
    by_cases h : j = i
    · subst h; simp
    · simp [h, Ne.symm h]
  have h2 : Θ * A = 1 :=
    (Matrix.mul_eq_one_comm_of_card_eq (A := A) (B := Θ) (eq := by rw [places_card P pb]; simp)).mp h1
  have h3 := congrFun (congrFun h2 w) v
  simp only [Matrix.mul_apply, A, Θ, Matrix.of_apply, Matrix.one_apply] at h3
  have h4 : ∑ j : Fin pb.dim, P.ev v (b j) * P.ev w pb.gen ^ (j : ℕ)
      = ∑ j : Fin pb.dim, P.ev w pb.gen ^ (j : ℕ) * P.ev v (b j) :=
    Finset.sum_congr rfl fun j _ => mul_comm _ _
  rw [h4, h3]
  by_cases h : w = v
  · subst h; simp
  · simp [h, Ne.symm h]

section Real
variable {M : Type*} [AddCommGroup M] [Module F M] [Module F' M] [IsScalarTower F' F M]
variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- The part `M_w` of `E` at the place `w`: the eigenspace of `Θ` for `σ_w(θ)`. -/
def part (Θ : E →ₗ[ℝ] E) (w : P.ι) : Submodule ℝ E :=
  LinearMap.ker (Θ - (P.ev w pb.gen) • (1 : E →ₗ[ℝ] E))

lemma mem_part {Θ : E →ₗ[ℝ] E} {w : P.ι} {x : E} : x ∈ part P pb Θ w ↔ Θ x = P.ev w pb.gen • x := by
  simp [part, sub_eq_zero]

/-- The projection `x ↦ Σ_j σ_w(b_j) Θ^j x` onto the place `w`. -/
noncomputable def proj (b : Fin pb.dim → F) (Θ : E →ₗ[ℝ] E) (w : P.ι) : E →ₗ[ℝ] E :=
  ∑ j : Fin pb.dim, P.ev w (b j) • (Θ ^ (j : ℕ))

lemma pow_apply_part {Θ : E →ₗ[ℝ] E} {w : P.ι} {x : E} (hx : x ∈ part P pb Θ w) (j : ℕ) :
    (Θ ^ j) x = P.ev w pb.gen ^ j • x := by
  induction j with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, Module.End.mul_apply, (mem_part P pb).mp hx, map_smul, ih, smul_smul, pow_succ,
      mul_comm]

/-- `x ∈ M_v` has `v`-component `x` and `w`-component `0` for `w ≠ v`. -/
lemma proj_part [DecidableEq P.ι] (hb : IsDualBasis pb b) {Θ : E →ₗ[ℝ] E} {v w : P.ι} {x : E}
    (hx : x ∈ part P pb Θ v) : proj P pb b Θ w x = if w = v then x else 0 := by
  unfold proj
  rw [LinearMap.sum_apply]
  simp only [LinearMap.smul_apply, pow_apply_part P pb hx, smul_smul]
  rw [← Finset.sum_smul, places_dual' P pb hb w v]
  split_ifs <;> simp

/-- **Place formula.** `Σ_{j,l} σ_v(b_j) σ_v(b_l) T'(Θ^j x, Θ^l y) = T'(e_v x, e_v y)`. -/
theorem place_formula (Bℝ : E →ₗ[ℝ] E →ₗ[ℝ] ℝ) (Θ : E →ₗ[ℝ] E) (v : P.ι) (x y : E) :
    ∑ j : Fin pb.dim, ∑ l : Fin pb.dim, P.ev v (b j) * P.ev v (b l) * Bℝ ((Θ ^ (j : ℕ)) x) ((Θ ^ (l : ℕ)) y)
      = Bℝ (proj P pb b Θ v x) (proj P pb b Θ v y) := by
  unfold proj
  simp only [LinearMap.sum_apply, LinearMap.smul_apply, map_sum, map_smul, LinearMap.sum_apply,
    LinearMap.smul_apply, smul_eq_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => by ring

end Real
end Places
end U12L7
