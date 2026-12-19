import Mathlib
import U12A1_Defs
import U12L19_Norm
import U12L19_RdLat
import U12L13_Split
import U12L13_Window

set_option linter.unusedSimpArgs false
set_option linter.deprecated false
set_option linter.unusedSectionVars false

/-!
# Concrete lattices over the ring of integers of a cyclotomic field

Defines weighted Euclidean lattices on `𝓞 K`-submodules of `(𝓞 K)^k` (`subLat`), ideal lattices
(`idealSub`, `idealLat`), the `ω`-scaling weights (`omegaWt`), the `q`-ary module lattice `Λ_A`
(`LamAMap`, `LamA`), and the module-lattice structure induced by coordinatewise multiplication by
the primitive `c`-th root of unity (`zetaMod`).
-/

open scoped NumberField
open CycA U12A1 NumberField RingOfIntegers

namespace U12A2

section SubLat

variable (c : ℕ) [NeZero c] (K : Type) [Field K] [NumberField K]
  [IsCyclotomicExtension {c} ℚ K]

private lemma form_self_nonneg (x : K) : 0 ≤ U12L19.form c K x x := by
  by_cases hx : x = 0
  · subst hx; simp [U12L19.form]
  · exact (U12L19.form_self_pos c K hx).le

/-- Weighted `ℤ`-bilinear form `∑ i, wt i * form c K (x i) (y i)` on an `𝓞 K`-submodule `M` of
`Fin k → 𝓞 K`. -/
noncomputable def subLatForm {k : ℕ} (M : Submodule (𝓞 K) (Fin k → 𝓞 K)) (wt : Fin k → ℚ) :
    ↥M →ₗ[ℤ] ↥M →ₗ[ℤ] ℚ :=
  LinearMap.mk₂ ℤ
    (fun x y => ∑ i : Fin k, wt i * U12L19.form c K (x.1 i : K) (y.1 i : K))
    (fun x x' y => by
      simp only [Submodule.coe_add, Pi.add_apply, map_add, U12L19.form, add_mul, mul_add,
        Finset.sum_add_distrib])
    (fun m x y => by
      simp only [Submodule.coe_smul_of_tower, Pi.smul_apply, zsmul_eq_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      have hz : (((m : 𝓞 K) * x.1 i : 𝓞 K) : K) = m • (x.1 i : K) := by
        rw [RingOfIntegers.coe_eq_algebraMap, map_mul, map_intCast, ← zsmul_eq_mul,
          ← RingOfIntegers.coe_eq_algebraMap]
      rw [hz, U12L19.form_zsmul_left]
      ring)
    (fun x y y' => by
      simp only [Submodule.coe_add, Pi.add_apply, map_add, U12L19.form, add_mul, mul_add,
        Finset.sum_add_distrib])
    (fun m x y => by
      simp only [Submodule.coe_smul_of_tower, Pi.smul_apply, zsmul_eq_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      have hz : (((m : 𝓞 K) * y.1 i : 𝓞 K) : K) = m • (y.1 i : K) := by
        rw [RingOfIntegers.coe_eq_algebraMap, map_mul, map_intCast, ← zsmul_eq_mul,
          ← RingOfIntegers.coe_eq_algebraMap]
      rw [hz, U12L19.form_zsmul_right]
      ring)

/-- The Euclidean lattice on an `𝓞 K`-submodule `M` of `Fin k → 𝓞 K` with positive rational
coordinate weights `wt` and the canonical cyclotomic Hermitian form `U12L19.form c K`. -/
noncomputable def subLat {k : ℕ} (M : Submodule (𝓞 K) (Fin k → 𝓞 K))
    (wt : Fin k → ℚ) (hwt : ∀ i, 0 < wt i) : EucLat where
  Λ := ↥M
  B := subLatForm c K M wt
  symm := fun x y => by
    change ∑ i : Fin k, wt i * U12L19.form c K (x.1 i : K) (y.1 i : K) =
      ∑ i : Fin k, wt i * U12L19.form c K (y.1 i : K) (x.1 i : K)
    exact Finset.sum_congr rfl fun i _ => by rw [U12L19.form_symm]
  pos := fun x hx => by
    have hne : x.1 ≠ 0 := fun h => hx (Subtype.ext h)
    obtain ⟨i₀, hi₀⟩ : ∃ i₀ : Fin k, x.1 i₀ ≠ 0 := by
      by_contra hall
      push Not at hall
      exact hne (funext hall)
    have hi₀K : (x.1 i₀ : K) ≠ 0 := fun h => hi₀ (RingOfIntegers.ext (by simpa using h))
    exact Finset.sum_pos'
      (fun i _ => mul_nonneg (hwt i).le (form_self_nonneg c K _))
      ⟨i₀, Finset.mem_univ i₀, mul_pos (hwt i₀) (U12L19.form_self_pos c K hi₀K)⟩
  free := show Module.Free ℤ ↥(M.restrictScalars ℤ) from inferInstance
  fin := show Module.Finite ℤ ↥(M.restrictScalars ℤ) from inferInstance

@[simp]
theorem subLat_B {k : ℕ} (M : Submodule (𝓞 K) (Fin k → 𝓞 K))
    (wt : Fin k → ℚ) (hwt : ∀ i, 0 < wt i) (x y : (subLat c K M wt hwt).Λ) :
    (subLat c K M wt hwt).B x y =
      ∑ i : Fin k, wt i * U12L19.form c K (x.1 i : K) (y.1 i : K) :=
  rfl

end SubLat

section IdealsAndWeights

/-- An ideal `a` of `𝓞 K` viewed as a rank-one `𝓞 K`-submodule of `Fin 1 → 𝓞 K`. -/
def idealSub {K : Type} [Field K] [NumberField K] (a : Ideal (𝓞 K)) :
    Submodule (𝓞 K) (Fin 1 → 𝓞 K) :=
  Submodule.pi Set.univ (fun _ : Fin 1 => a)

/-- The Euclidean lattice associated to a nonzero ideal `a` of `𝓞 K` with unit weight. -/
noncomputable def idealLat (c : ℕ) [NeZero c] (K : Type) [Field K] [NumberField K]
    [IsCyclotomicExtension {c} ℚ K] (a : Ideal (𝓞 K)) (_ha : a ≠ ⊥) : EucLat :=
  subLat c K (idealSub a) (fun _ => 1) (fun _ => one_pos)

@[simp]
theorem idealLat_B (c : ℕ) [NeZero c] (K : Type) [Field K] [NumberField K]
    [IsCyclotomicExtension {c} ℚ K] (a : Ideal (𝓞 K)) (ha : a ≠ ⊥)
    (x y : (idealLat c K a ha).Λ) :
    (idealLat c K a ha).B x y = U12L19.form c K (x.1 0 : K) (y.1 0 : K) := by
  change ∑ i : Fin 1, (1 : ℚ) * U12L19.form c K (x.1 i : K) (y.1 i : K) = _
  simp

/-- Coordinate weights `ω²` on the first `d` coordinates and `1` on the last `m` coordinates. -/
def omegaWt (d m : ℕ) (ω2 : ℚ) : Fin (d + m) → ℚ :=
  Fin.append (fun _ : Fin d => ω2) (fun _ : Fin m => 1)

@[simp]
theorem omegaWt_castAdd (d m : ℕ) (ω2 : ℚ) (i : Fin d) :
    omegaWt d m ω2 (Fin.castAdd m i) = ω2 :=
  Fin.append_left _ _ i

@[simp]
theorem omegaWt_natAdd (d m : ℕ) (ω2 : ℚ) (j : Fin m) :
    omegaWt d m ω2 (Fin.natAdd d j) = 1 :=
  Fin.append_right _ _ j

theorem omegaWt_pos (d m : ℕ) {ω2 : ℚ} (hω2 : 0 < ω2) : ∀ i, 0 < omegaWt d m ω2 i := by
  intro i
  refine Fin.addCases ?_ ?_ i
  · intro i'; simpa [omegaWt_castAdd] using hω2
  · intro j'; simp [omegaWt_natAdd]

/-- The `𝓞 K`-linear map `(x, y) ↦ y - A x mod q` from `(𝓞 K)^(d+m)` to `(𝓞 K / q 𝓞 K)^m`. -/
noncomputable def LamAMap {K : Type} [Field K] [NumberField K] {d m : ℕ} (q : ℕ)
    (A : Matrix (Fin m) (Fin d) (𝓞 K ⧸ U12L13.qI K q)) :
    (Fin (d + m) → 𝓞 K) →ₗ[𝓞 K] (Fin m → 𝓞 K ⧸ U12L13.qI K q) where
  toFun v j := Ideal.Quotient.mk (U12L13.qI K q) (v (Fin.natAdd d j)) -
    ∑ i : Fin d, A j i * Ideal.Quotient.mk (U12L13.qI K q) (v (Fin.castAdd m i))
  map_add' u v := by
    ext j
    simp only [Pi.add_apply, map_add, mul_add, Finset.sum_add_distrib]
    ring
  map_smul' r v := by
    ext j
    simp only [Pi.smul_apply, smul_eq_mul, map_mul, RingHom.id_apply, Algebra.smul_def,
      Ideal.Quotient.algebraMap_eq, Finset.mul_sum, mul_sub]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    ring

/-- The `q`-ary module lattice `Λ_A = { (x, y) ∈ R^d × R^m | y ≡ A x mod q }` as an
`𝓞 K`-submodule of `(𝓞 K)^(d+m)`. -/
noncomputable def LamA {K : Type} [Field K] [NumberField K] {d m : ℕ} (q : ℕ)
    (A : Matrix (Fin m) (Fin d) (𝓞 K ⧸ U12L13.qI K q)) :
    Submodule (𝓞 K) (Fin (d + m) → 𝓞 K) :=
  LinearMap.ker (LamAMap q A)

@[simp]
theorem mem_LamA_iff {K : Type} [Field K] [NumberField K] {d m : ℕ} (q : ℕ)
    (A : Matrix (Fin m) (Fin d) (𝓞 K ⧸ U12L13.qI K q)) (v : Fin (d + m) → 𝓞 K) :
    v ∈ LamA q A ↔ ∀ j : Fin m,
      Ideal.Quotient.mk (U12L13.qI K q) (v (Fin.natAdd d j)) =
        ∑ i : Fin d, A j i * Ideal.Quotient.mk (U12L13.qI K q) (v (Fin.castAdd m i)) := by
  simp [LamA, LamAMap, LinearMap.mem_ker, funext_iff, sub_eq_zero]

end IdealsAndWeights

section ZetaMod

variable (c : ℕ) [NeZero c] (K : Type) [Field K] [NumberField K]
  [IsCyclotomicExtension {c} ℚ K]

/-- Multiplication by a primitive `c`-th root of unity preserves `U12L19.form c K`. -/
lemma form_mul_zeta (x y : K) :
    U12L19.form c K (IsCyclotomicExtension.zeta c ℚ K * x)
      (IsCyclotomicExtension.zeta c ℚ K * y) = U12L19.form c K x y := by
  have hζ := IsCyclotomicExtension.zeta_spec c ℚ K
  unfold U12L19.form
  have hcj : U12L19.cj c K (IsCyclotomicExtension.zeta c ℚ K * y) =
      (IsCyclotomicExtension.zeta c ℚ K)⁻¹ * U12L19.cj c K y := by
    rw [map_mul, U12L19.cj_root c K hζ.pow_eq_one]
  have hne : IsCyclotomicExtension.zeta c ℚ K ≠ 0 := hζ.ne_zero (NeZero.ne c)
  rw [hcj]
  congr 2
  field_simp

/-- The `ℤ`-rank of `𝓞 K` equals `φ(c)`. -/
theorem finrank_ringOfIntegers : Module.finrank ℤ (𝓞 K) = c.totient := by
  rw [(U12L13.pbZ c K).finrank, U12L13.pbZ_dim c K]

/-- The `ℤ`-rank of `Fin k → 𝓞 K` equals `k * φ(c)`. -/
theorem finrank_pi_ringOfIntegers (k : ℕ) :
    Module.finrank ℤ (Fin k → 𝓞 K) = k * c.totient := by
  rw [Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    smul_eq_mul, finrank_ringOfIntegers c K]

/-- Any finite-index `𝓞 K`-submodule `M` of `Fin k → 𝓞 K` has `ℤ`-rank `k * φ(c)`. -/
theorem finrank_of_index_ne_zero {k : ℕ} (M : Submodule (𝓞 K) (Fin k → 𝓞 K))
    (hfin : M.toAddSubgroup.index ≠ 0) :
    Module.finrank ℤ ↥M = k * c.totient := by
  have : Module.Finite ℤ ↥(M.restrictScalars ℤ) := inferInstance
  have hle : Module.finrank ℤ ↥(M.restrictScalars ℤ) ≤ Module.finrank ℤ (Fin k → 𝓞 K) :=
    Submodule.finrank_le (M.restrictScalars ℤ)
  set m : ℕ := M.toAddSubgroup.index with hm_def
  have hmem : ∀ v : Fin k → 𝓞 K, (m : ℤ) • v ∈ M := by
    intro v
    have hq : m • v ∈ M.toAddSubgroup := by
      rw [← QuotientAddGroup.eq_zero_iff]
      have hcard : m = Nat.card ((Fin k → 𝓞 K) ⧸ M.toAddSubgroup) := rfl
      rw [hcard, QuotientAddGroup.mk_nsmul]
      exact card_nsmul_eq_zero'
    simpa [natCast_zsmul] using hq
  let f : (Fin k → 𝓞 K) →ₗ[ℤ] ↥(M.restrictScalars ℤ) :=
    { toFun := fun v => ⟨(m : ℤ) • v, hmem v⟩
      map_add' := fun u v => Subtype.ext (smul_add (m : ℤ) u v)
      map_smul' := fun r v => Subtype.ext (smul_comm (m : ℤ) r v) }
  have hfinj : Function.Injective f := by
    intro u v huv
    funext i
    have hi : ((m : ℤ) : 𝓞 K) * u i = ((m : ℤ) : 𝓞 K) * v i := by
      have h1 := congrFun (congrArg Subtype.val huv) i
      simpa [f, zsmul_eq_mul] using h1
    have hm0 : ((m : ℤ) : 𝓞 K) ≠ 0 := by exact_mod_cast hfin
    exact mul_left_cancel₀ hm0 hi
  have hge : Module.finrank ℤ (Fin k → 𝓞 K) ≤ Module.finrank ℤ ↥(M.restrictScalars ℤ) :=
    LinearMap.finrank_le_finrank_of_injective hfinj
  have heq : Module.finrank ℤ ↥M = Module.finrank ℤ (Fin k → 𝓞 K) :=
    le_antisymm hle hge
  rw [heq, finrank_pi_ringOfIntegers c K k]

/-- The `ℤ`-algebra homomorphism sending `r : 𝓞 K` to coordinatewise multiplication by `r` on `↥M`. -/
private def smulEnd {k : ℕ} (M : Submodule (𝓞 K) (Fin k → 𝓞 K)) :
    𝓞 K →ₐ[ℤ] Module.End ℤ ↥M where
  toFun r :=
    { toFun := fun x => r • x
      map_add' := fun x y => smul_add r x y
      map_smul' := fun n x => by
        ext i
        simp [zsmul_eq_mul, mul_left_comm] }
  map_one' := by ext x i; simp
  map_mul' r s := by ext x i; simp [mul_assoc]
  map_zero' := by ext x i; simp
  map_add' r s := by ext x i; simp [add_mul]
  commutes' n := by
    apply LinearMap.ext; intro x
    apply Subtype.ext; funext i
    rw [Module.algebraMap_end_apply]
    change (algebraMap ℤ (𝓞 K) n) * x.1 i = n • x.1 i
    rw [eq_intCast, zsmul_eq_mul]

/-- The primitive `c`-th root of unity in `𝓞 K` is a root of `Φ_c`. -/
private lemma aeval_toInteger_cyclotomic :
    Polynomial.aeval (IsCyclotomicExtension.zeta_spec c ℚ K).toInteger
      (Polynomial.cyclotomic c ℤ) = 0 := by
  have hζ := IsCyclotomicExtension.zeta_spec c ℚ K
  apply RingOfIntegers.ext
  change (IsScalarTower.toAlgHom ℤ (𝓞 K) K)
      (Polynomial.aeval hζ.toInteger (Polynomial.cyclotomic c ℤ)) = (0 : K)
  rw [← Polynomial.aeval_algHom_apply (IsScalarTower.toAlgHom ℤ (𝓞 K) K)]
  have hval : (IsScalarTower.toAlgHom ℤ (𝓞 K) K) hζ.toInteger =
      IsCyclotomicExtension.zeta c ℚ K := hζ.coe_toInteger
  rw [hval]
  simp only [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map, Polynomial.map_cyclotomic]
  exact hζ.isRoot_cyclotomic (NeZero.pos c)

/-- Coordinatewise multiplication by the primitive `c`-th root of unity preserves `subLatForm`. -/
private lemma subLatForm_smul_zeta {k : ℕ} (M : Submodule (𝓞 K) (Fin k → 𝓞 K))
    (wt : Fin k → ℚ) (x y : ↥M) :
    subLatForm c K M wt (smulEnd K M (IsCyclotomicExtension.zeta_spec c ℚ K).toInteger x)
      (smulEnd K M (IsCyclotomicExtension.zeta_spec c ℚ K).toInteger y) =
    subLatForm c K M wt x y := by
  change ∑ i : Fin k, wt i * _ = ∑ i : Fin k, wt i * _
  refine Finset.sum_congr rfl fun i _ => ?_
  congr 1
  have hζ := IsCyclotomicExtension.zeta_spec c ℚ K
  have hmul : ∀ z : ↥M, (((smulEnd K M hζ.toInteger z).1 i : 𝓞 K) : K) =
      IsCyclotomicExtension.zeta c ℚ K * (z.1 i : K) := by
    intro z
    change algebraMap (𝓞 K) K (hζ.toInteger * z.1 i) =
      algebraMap (𝓞 K) K hζ.toInteger * algebraMap (𝓞 K) K (z.1 i)
    exact map_mul (algebraMap (𝓞 K) K) hζ.toInteger (z.1 i)
  rw [hmul x, hmul y, form_mul_zeta c K]

/-- Any finite-index `𝓞 K`-submodule `M` of `(𝓞 K)^k` equipped with positive rational coordinate
weights `wt` is a module lattice of conductor `c` and rank `k`, with `ζ` acting by coordinatewise
multiplication by the primitive `c`-th root of unity in `𝓞 K`. -/
noncomputable def zetaMod {k : ℕ} (M : Submodule (𝓞 K) (Fin k → 𝓞 K))
    (wt : Fin k → ℚ) (hwt : ∀ i, 0 < wt i) (hfin : M.toAddSubgroup.index ≠ 0) :
    ModLat (subLat c K M wt hwt) c k where
  ζ := smulEnd K M (IsCyclotomicExtension.zeta_spec c ℚ K).toInteger
  iso := subLatForm_smul_zeta c K M wt
  root := by
    have h := Polynomial.aeval_algHom_apply (smulEnd K M)
      (IsCyclotomicExtension.zeta_spec c ℚ K).toInteger (Polynomial.cyclotomic c ℤ)
    rw [aeval_toInteger_cyclotomic c K, map_zero] at h
    exact h
  rank := finrank_of_index_ne_zero c K M hfin

end ZetaMod

end U12A2
