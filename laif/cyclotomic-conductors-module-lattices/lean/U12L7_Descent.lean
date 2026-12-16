import Mathlib
open Finset Module

/-!
# Lemma 7 (descent of forms), algebraic part

`F'` is a subfield of the field `F`, finite over it, `θ` generates `F` over `F'` (a power basis `pb`),
`b` is the basis of `F` dual to `1, θ, ..., θ^{r'-1}` for `Tr_{F/F'}`, `M` is an `F`-vector space and
`T'` a symmetric `F'`-bilinear form on `M` with values in `F'`.  The form
`T(x,y) = d² Σ_{j,l} T'(θ^j x, θ^l y) b_j b_l` is a symmetric `F`-bilinear form on `M` with values in `F`.
-/

namespace U12L7

section Algebraic
variable {F' F M : Type*} [Field F'] [Field F] [Algebra F' F] [CharZero F'] [FiniteDimensional F' F]
  [AddCommGroup M] [Module F M] [Module F' M] [IsScalarTower F' F M]

/-- `b` is the basis of `F` dual to `1, θ, ..., θ^{r'-1}` for the trace `Tr_{F/F'}`. -/
def IsDualBasis (pb : PowerBasis F' F) (b : Fin pb.dim → F) : Prop :=
  ∀ i j : Fin pb.dim, Algebra.trace F' F (b j * pb.gen ^ (i : ℕ)) = if i = j then 1 else 0

variable (pb : PowerBasis F' F) {b : Fin pb.dim → F}

/-- Coordinates in the power basis: `f = Σ_i Tr(f b_i) θ^i`. -/
lemma coord_expand (hb : IsDualBasis pb b) (f : F) :
    f = ∑ i : Fin pb.dim, Algebra.trace F' F (f * b i) • pb.gen ^ (i : ℕ) := by
  have h1 : f = ∑ i : Fin pb.dim, pb.basis.repr f i • pb.gen ^ (i : ℕ) := by
    conv_lhs => rw [← pb.basis.sum_repr f]
    simp [PowerBasis.coe_basis]
  have h2 : ∀ j, Algebra.trace F' F (f * b j) = pb.basis.repr f j := by
    intro j
    conv_lhs => rw [h1]
    rw [Finset.sum_mul, map_sum]
    have : ∀ i : Fin pb.dim, Algebra.trace F' F ((pb.basis.repr f i • pb.gen ^ (i : ℕ)) * b j)
        = pb.basis.repr f i * (if i = j then 1 else 0) := by
      intro i
      rw [smul_mul_assoc, map_smul, mul_comm, hb i j, smul_eq_mul]
    rw [Finset.sum_congr rfl fun i _ => this i]
    simp
  conv_lhs => rw [h1]
  exact Finset.sum_congr rfl fun i _ => by rw [h2]

/-- Expansion in the dual basis: `z = Σ_k Tr(z θ^k) b_k`. -/
lemma dual_expand (hb : IsDualBasis pb b) (z : F) :
    z = ∑ k : Fin pb.dim, Algebra.trace F' F (z * pb.gen ^ (k : ℕ)) • b k := by
  set w := z - ∑ k : Fin pb.dim, Algebra.trace F' F (z * pb.gen ^ (k : ℕ)) • b k with hw
  have hwi : ∀ i : Fin pb.dim, Algebra.trace F' F (w * pb.gen ^ (i : ℕ)) = 0 := by
    intro i
    rw [hw, sub_mul, map_sub, Finset.sum_mul, map_sum]
    have : ∀ k : Fin pb.dim, Algebra.trace F' F ((Algebra.trace F' F (z * pb.gen ^ (k : ℕ)) • b k)
        * pb.gen ^ (i : ℕ)) = Algebra.trace F' F (z * pb.gen ^ (k : ℕ)) * (if i = k then 1 else 0) := by
      intro k
      rw [smul_mul_assoc, map_smul, hb i k, smul_eq_mul]
    rw [Finset.sum_congr rfl fun k _ => this k]
    simp
  have hw0 : w = 0 := by
    apply (traceForm_nondegenerate F' F).1 w
    intro f
    rw [Algebra.traceForm_apply, coord_expand pb hb f, Finset.mul_sum, map_sum]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [mul_smul_comm, map_smul, hwi, smul_zero]
  have := sub_eq_zero.mp hw0
  exact this

/-- The `F`-linear extension of an `F'`-linear functional `H : M → F`:
`x ↦ Σ_j b_j H(θ^j x)`. -/
noncomputable def ext (b : Fin pb.dim → F) (H : M →ₗ[F'] F) (x : M) : F :=
  ∑ j : Fin pb.dim, b j * H (pb.gen ^ (j : ℕ) • x)

lemma ext_add (H : M →ₗ[F'] F) (x y : M) : ext pb b H (x + y) = ext pb b H x + ext pb b H y := by
  simp only [ext, smul_add, map_add, mul_add, Finset.sum_add_distrib]

lemma ext_smul_base (H : M →ₗ[F'] F) (a : F') (x : M) :
    ext pb b H (algebraMap F' F a • x) = algebraMap F' F a * ext pb b H x := by
  simp only [ext, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  have : pb.gen ^ (j : ℕ) • (algebraMap F' F a • x) = a • (pb.gen ^ (j : ℕ) • x) := by
    rw [smul_comm, algebraMap_smul]
  rw [this, map_smul, Algebra.smul_def]; ring

/-- Multiplication by `θ`. -/
lemma ext_smul_gen (hb : IsDualBasis pb b) (H : M →ₗ[F'] F) (x : M) :
    ext pb b H (pb.gen • x) = pb.gen * ext pb b H x := by
  have hc : ∀ k : Fin pb.dim, H (pb.gen ^ (k : ℕ) • pb.gen • x)
      = ∑ i : Fin pb.dim, Algebra.trace F' F (pb.gen * b i * pb.gen ^ (k : ℕ)) • H (pb.gen ^ (i : ℕ) • x) := by
    intro k
    have e : pb.gen ^ (k : ℕ) • pb.gen • x = ∑ i : Fin pb.dim,
        Algebra.trace F' F (pb.gen * b i * pb.gen ^ (k : ℕ)) • (pb.gen ^ (i : ℕ) • x) := by
      have := coord_expand pb hb (pb.gen ^ (k : ℕ) * pb.gen)
      calc pb.gen ^ (k : ℕ) • pb.gen • x = (pb.gen ^ (k : ℕ) * pb.gen) • x := by rw [smul_smul]
        _ = _ := by
          conv_lhs => rw [this]
          rw [Finset.sum_smul]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [IsScalarTower.smul_assoc]
          congr 2
          ring
    rw [e, map_sum]
    simp only [map_smul]
  set c : Fin pb.dim → Fin pb.dim → F' := fun i k => Algebra.trace F' F (pb.gen * b i * pb.gen ^ (k : ℕ))
    with hcdef
  calc ext pb b H (pb.gen • x)
      = ∑ k : Fin pb.dim, ∑ i : Fin pb.dim, b k * (c i k • H (pb.gen ^ (i : ℕ) • x)) := by
        simp only [ext, hc, Finset.mul_sum]
        rfl
    _ = ∑ i : Fin pb.dim, ∑ k : Fin pb.dim, (c i k • b k) * H (pb.gen ^ (i : ℕ) • x) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => ?_
        rw [mul_smul_comm, smul_mul_assoc]
    _ = ∑ i : Fin pb.dim, (pb.gen * b i) * H (pb.gen ^ (i : ℕ) • x) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [← Finset.sum_mul, ← dual_expand pb hb (pb.gen * b i)]
    _ = pb.gen * ext pb b H x := by
        simp only [ext, Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ => by ring

lemma ext_smul (hb : IsDualBasis pb b) (H : M →ₗ[F'] F) (f : F) (x : M) :
    ext pb b H (f • x) = f * ext pb b H x := by
  have hf : f ∈ Algebra.adjoin F' {pb.gen} := by rw [pb.adjoin_gen_eq_top]; trivial
  induction hf using Algebra.adjoin_induction generalizing x with
  | mem g hg =>
    rw [Set.mem_singleton_iff] at hg; subst hg; exact ext_smul_gen pb hb H x
  | algebraMap a => exact ext_smul_base pb H a x
  | add g h _ _ ihg ihh =>
    rw [add_smul, ext_add, ihg, ihh, add_mul]
  | mul g h _ _ ihg ihh =>
    rw [mul_smul, ihg, ihh, mul_assoc]

/-- The descent form `T(x,y) = d² Σ_{j,l} T'(θ^j x, θ^l y) b_j b_l`. -/
noncomputable def descent (b : Fin pb.dim → F) (d : F) (B : M →ₗ[F'] M →ₗ[F'] F') (x y : M) : F :=
  d ^ 2 * ∑ j : Fin pb.dim, ∑ l : Fin pb.dim,
    algebraMap F' F (B (pb.gen ^ (j : ℕ) • x) (pb.gen ^ (l : ℕ) • y)) * (b j * b l)

/-- The `F'`-linear functional `x ↦ T'(x, θ^l y)` with values in `F`. -/
noncomputable def sec (B : M →ₗ[F'] M →ₗ[F'] F') (u : M) : M →ₗ[F'] F :=
  (Algebra.linearMap F' F).comp (B.flip u)

lemma descent_eq (d : F) (B : M →ₗ[F'] M →ₗ[F'] F') (x y : M) :
    descent pb b d B x y = d ^ 2 * ∑ l : Fin pb.dim,
      b l * ext pb b (sec B (pb.gen ^ (l : ℕ) • y)) x := by
  unfold descent ext sec
  congr 1
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [LinearMap.coe_comp, Function.comp_apply, LinearMap.flip_apply, Algebra.linearMap_apply]
  ring

lemma descent_symm (d : F) (B : M →ₗ[F'] M →ₗ[F'] F') (hB : ∀ x y, B x y = B y x) (x y : M) :
    descent pb b d B x y = descent pb b d B y x := by
  unfold descent
  congr 1
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun l _ => ?_
  rw [hB, mul_comm (b l) (b j)]

lemma descent_add_left (d : F) (B : M →ₗ[F'] M →ₗ[F'] F') (x x' y : M) :
    descent pb b d B (x + x') y = descent pb b d B x y + descent pb b d B x' y := by
  unfold descent
  simp only [smul_add, map_add, LinearMap.add_apply, mul_add, add_mul, Finset.sum_add_distrib]

lemma descent_smul_left (hb : IsDualBasis pb b) (d : F) (B : M →ₗ[F'] M →ₗ[F'] F') (f : F) (x y : M) :
    descent pb b d B (f • x) y = f * descent pb b d B x y := by
  rw [descent_eq, descent_eq]
  simp only [ext_smul pb hb, Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ => by ring

/-- **Lemma 7, bilinearity.** For a symmetric `F'`-bilinear `T'`, the form `T` is `F`-bilinear. -/
noncomputable def descentForm (hb : IsDualBasis pb b) (d : F) (B : M →ₗ[F'] M →ₗ[F'] F')
    (hB : ∀ x y, B x y = B y x) : M →ₗ[F] M →ₗ[F] F :=
  LinearMap.mk₂ F (descent pb b d B) (descent_add_left pb d B) (fun f x y => by rw [descent_smul_left pb hb, smul_eq_mul])
    (fun x y y' => by
      rw [descent_symm pb d B hB, descent_add_left, descent_symm pb d B hB x y,
        descent_symm pb d B hB x y'])
    (fun f x y => by
      rw [descent_symm pb d B hB, descent_smul_left pb hb, descent_symm pb d B hB y x, smul_eq_mul])

lemma descentForm_apply (hb : IsDualBasis pb b) (d : F) (B : M →ₗ[F'] M →ₗ[F'] F')
    (hB : ∀ x y, B x y = B y x) (x y : M) :
    descentForm pb hb d B hB x y = descent pb b d B x y := rfl

/-- **Lemma 7, symmetry.** -/
theorem descentForm_symm (hb : IsDualBasis pb b) (d : F) (B : M →ₗ[F'] M →ₗ[F'] F')
    (hB : ∀ x y, B x y = B y x) (x y : M) :
    descentForm pb hb d B hB x y = descentForm pb hb d B hB y x :=
  descent_symm pb d B hB x y

end Algebraic
end U12L7
