import Mathlib
import U12L24_Action

open Polynomial Matrix

namespace U12L24

section Tower
variable {K V : Type*} [Field K] [Algebra ℚ K] [FiniteDimensional ℚ K] [AddCommGroup V]
  [Module ℚ V] [Module K V] [IsScalarTower ℚ K V] [FiniteDimensional K V]

theorem trace_smul_tower (u : K) :
    LinearMap.trace ℚ V ((LinearMap.lsmul K V u).restrictScalars ℚ) =
      (Module.finrank K V : ℚ) * Algebra.trace ℚ K u := by
  classical
  let b := Module.finBasis ℚ K
  let c := Module.finBasis K V
  rw [LinearMap.trace_eq_matrix_trace ℚ (b.smulTower c), Algebra.trace_eq_matrix_trace b]
  simp only [Matrix.trace, Matrix.diag, LinearMap.toMatrix_apply]
  rw [← Finset.univ_product_univ, Finset.sum_product_right]
  simp [Module.Basis.smulTower_apply, Module.Basis.smulTower_repr, smul_smul, mul_comm, Algebra.leftMulMatrix_eq_repr_mul]

end Tower

theorem trace_adjoinRoot (c : ℕ) (hc : 0 < c) (q : ℚ[X]) [Fact (Irreducible (cyclotomic c ℚ))]
    (inst : Algebra ℚ (AdjoinRoot (cyclotomic c ℚ))) (hinst : inst = AdjoinRoot.instAlgebra _) :
    algebraMap ℚ ℂ (Algebra.trace ℚ (AdjoinRoot (cyclotomic c ℚ)) (AdjoinRoot.mk _ q)) =
      ∑ ξ ∈ primitiveRoots c ℂ, aeval ξ q := by
  classical
  subst hinst
  letI : Algebra ℚ (AdjoinRoot (cyclotomic c ℚ)) := AdjoinRoot.instAlgebra _
  have hne : cyclotomic c ℚ ≠ 0 := cyclotomic_ne_zero c ℚ
  have : FiniteDimensional ℚ (AdjoinRoot (cyclotomic c ℚ)) := (AdjoinRoot.powerBasis hne).finite
  rw [trace_eq_sum_embeddings ℂ]
  have h1 : ∀ σ : AdjoinRoot (cyclotomic c ℚ) →ₐ[ℚ] ℂ,
      σ (AdjoinRoot.mk _ q) = aeval ((AdjoinRoot.equiv ℂ ℚ _ hne σ).1) q := by
    intro σ
    rw [← AdjoinRoot.aeval_eq, ← Polynomial.aeval_algHom_apply]
    rfl
  simp_rw [h1]
  rw [Fintype.sum_equiv (AdjoinRoot.equiv ℂ ℚ _ hne) _ (fun x : {x // x ∈ (cyclotomic c ℚ).aroots ℂ} =>
    aeval x.1 q) (fun _ => rfl)]
  refine (Finset.sum_subtype (primitiveRoots c ℂ) (p := fun x => x ∈ (cyclotomic c ℚ).aroots ℂ) ?_
    (fun x => aeval x q)).symm
  intro x
  haveI : NeZero (c : ℂ) := ⟨by exact_mod_cast hc.ne'⟩
  rw [mem_primitiveRoots hc, Polynomial.aroots_def, map_cyclotomic,
    mem_roots (cyclotomic_ne_zero c ℂ)]
  exact (isRoot_cyclotomic_iff (n := c) (R := ℂ)).symm

theorem trace_aeval_cyclotomic (c : ℕ) (hc : 0 < c) {W : Type*} [AddCommGroup W] [Module ℚ W]
    [FiniteDimensional ℚ W] (T : Module.End ℚ W) (hT : aeval T (cyclotomic c ℚ) = 0) (k : ℕ)
    (hk : Module.finrank ℚ W = k * Nat.totient c) (p : ℤ[X]) :
    ((LinearMap.trace ℚ W (aeval T p) : ℚ) : ℂ) = k * ∑ ξ ∈ primitiveRoots c ℂ, aeval ξ p := by
  classical
  haveI : Fact (Irreducible (cyclotomic c ℚ)) := ⟨cyclotomic.irreducible_rat hc⟩
  letI : Algebra ℚ (AdjoinRoot (cyclotomic c ℚ)) := AdjoinRoot.instAlgebra _
  have hne : cyclotomic c ℚ ≠ 0 := cyclotomic_ne_zero c ℚ
  have hfd : FiniteDimensional ℚ (AdjoinRoot (cyclotomic c ℚ)) := (AdjoinRoot.powerBasis hne).finite
  let A := Algebra.adjoin ℚ {T}
  let t : A := ⟨T, Algebra.self_mem_adjoin_singleton ℚ T⟩
  have ht : aeval t (cyclotomic c ℚ) = 0 := by
    apply Subtype.val_injective
    have := Polynomial.aeval_algHom_apply (A.val) t (cyclotomic c ℚ)
    simp only [Subalgebra.coe_val] at this
    exact this.symm.trans hT
  let f0 : AdjoinRoot (cyclotomic c ℚ) →+* A :=
    AdjoinRoot.lift (algebraMap ℚ A) t (by rw [← aeval_def]; exact ht)
  let f : AdjoinRoot (cyclotomic c ℚ) →+* Module.End ℚ W := (A.val : A →ₐ[ℚ] _).toRingHom.comp f0
  have hfmk : ∀ q : ℚ[X], f (AdjoinRoot.mk _ q) = aeval T q := by
    intro q
    show A.val (f0 (AdjoinRoot.mk _ q)) = _
    rw [show f0 (AdjoinRoot.mk _ q) = aeval t q by
      show AdjoinRoot.lift _ _ _ _ = _
      rw [AdjoinRoot.lift_mk, aeval_def]]
    exact (Polynomial.aeval_algHom_apply (A.val) t q).symm
  have hfalg : ∀ r : ℚ, f (algebraMap ℚ (AdjoinRoot (cyclotomic c ℚ)) r) = algebraMap ℚ (Module.End ℚ W) r := by
    intro r
    have := hfmk (C r)
    rw [AdjoinRoot.mk_C] at this
    rw [show algebraMap ℚ (AdjoinRoot (cyclotomic c ℚ)) r = AdjoinRoot.of _ r from rfl, this]
    simp
  letI : Module (AdjoinRoot (cyclotomic c ℚ)) W := Module.compHom W f
  have hsc : IsScalarTower ℚ (AdjoinRoot (cyclotomic c ℚ)) W := by
    refine IsScalarTower.of_algebraMap_smul fun r w => ?_
    show f (algebraMap ℚ _ r) w = r • w
    rw [hfalg]; simp
  have hfin : Module.Finite (AdjoinRoot (cyclotomic c ℚ)) W :=
    Module.Finite.of_restrictScalars_finite ℚ _ W
  set u : AdjoinRoot (cyclotomic c ℚ) := AdjoinRoot.mk _ (p.map (Int.castRingHom ℚ)) with hu
  have hmul : aeval T p = (LinearMap.lsmul (AdjoinRoot (cyclotomic c ℚ)) W u).restrictScalars ℚ := by
    ext w
    show aeval T p w = f u w
    rw [hu, hfmk]
    have : aeval T (p.map (Int.castRingHom ℚ)) = aeval T p := aeval_map_algebraMap (R := ℤ) ℚ T p
    rw [this]
  have hk' : Module.finrank (AdjoinRoot (cyclotomic c ℚ)) W = k := by
    have h1 := Module.finrank_mul_finrank ℚ (AdjoinRoot (cyclotomic c ℚ)) W
    have h2 : Module.finrank ℚ (AdjoinRoot (cyclotomic c ℚ)) = Nat.totient c := by
      rw [(AdjoinRoot.powerBasis hne).finrank, AdjoinRoot.powerBasis_dim, natDegree_cyclotomic]
    rw [h2, hk] at h1
    have := Nat.totient_pos.mpr hc
    nlinarith
  rw [hmul, trace_smul_tower, hk']
  have e := trace_adjoinRoot c hc (p.map (Int.castRingHom ℚ)) _ rfl
  push_cast
  have e2 : ((Algebra.trace ℚ (AdjoinRoot (cyclotomic c ℚ)) u : ℚ) : ℂ) =
      algebraMap ℚ ℂ (Algebra.trace ℚ (AdjoinRoot (cyclotomic c ℚ)) u) := by simp
  rw [e2, hu, e]
  congr 1
  refine Finset.sum_congr rfl fun ξ _ => ?_
  have := aeval_map_algebraMap (R := ℤ) ℚ ξ p
  rwa [show algebraMap ℤ ℚ = Int.castRingHom ℚ from rfl] at this

section Matrices
variable {c d D : ℕ} (S : Setting c d D)

/-- A `ζ`-invariant `ℚ`-subspace `V` of `ℚ^{nd}`. -/
def Setting.Inv (V : Submodule ℚ (Fin D → ℚ)) : Prop :=
  ∀ v ∈ V, S.Z *ᵥ v ∈ V

theorem Setting.Inv.pow {V : Submodule ℚ (Fin D → ℚ)} (hV : S.Inv V) (j : ℕ) :
    ∀ v ∈ V, (S.Z ^ j) *ᵥ v ∈ V := by
  intro v hv
  induction j with
  | zero => simpa using hv
  | succ j ih =>
    rw [pow_succ', ← Matrix.mulVec_mulVec]
    exact hV _ ih

theorem Setting.Inv.M {V : Submodule ℚ (Fin D → ℚ)} (hV : S.Inv V) (p : ℤ[X]) :
    ∀ v ∈ V, S.M p *ᵥ v ∈ V := by
  intro v hv
  unfold Setting.M
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simpa [Matrix.add_mulVec] using V.add_mem hp hq
  | monomial n a =>
    simp only [aeval_monomial, ← Algebra.smul_def]
    rw [Matrix.smul_mulVec]
    exact V.smul_of_tower_mem a (hV.pow S n v hv)

variable {V : Submodule ℚ (Fin D → ℚ)}

/-- The restriction of `ζ` to an invariant subspace. -/
noncomputable def Setting.T (hV : S.Inv V) : Module.End ℚ V := (Matrix.toLin' S.Z).restrict hV

theorem Setting.T_pow (hV : S.Inv V) (n : ℕ) (v : V) :
    (((S.T hV) ^ n) v : Fin D → ℚ) = (S.Z ^ n) *ᵥ (v : Fin D → ℚ) := by
  induction n generalizing v with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, Module.End.mul_apply, ih, pow_succ, ← Matrix.mulVec_mulVec]
    rfl

theorem Setting.aeval_T (hV : S.Inv V) (p : ℤ[X]) (v : V) :
    ((aeval (S.T hV) p) v : Fin D → ℚ) = S.M p *ᵥ (v : Fin D → ℚ) := by
  unfold Setting.M
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simp [hp, hq, Matrix.add_mulVec]
  | monomial n a =>
    simp only [aeval_monomial, ← Algebra.smul_def]
    rw [LinearMap.smul_apply, Submodule.coe_smul_of_tower, S.T_pow hV n v, Matrix.smul_mulVec]

theorem Setting.T_root (hV : S.Inv V) : aeval (S.T hV) (cyclotomic c ℚ) = 0 := by
  have h : aeval (S.T hV) (cyclotomic c ℤ) = 0 := by
    ext v : 1
    refine Subtype.ext ?_
    rw [S.aeval_T hV]
    show S.M _ *ᵥ _ = _
    unfold Setting.M; rw [S.root]; simp
  rw [← map_cyclotomic c (Int.castRingHom ℚ)]
  rw [show (Int.castRingHom ℚ) = algebraMap ℤ ℚ from rfl, aeval_map_algebraMap]
  exact h

theorem Setting.trace_aeval (hV : S.Inv V) (k : ℕ) (hk : Module.finrank ℚ V = k * Nat.totient c)
    (p : ℤ[X]) :
    ((LinearMap.trace ℚ V (aeval (S.T hV) p) : ℚ) : ℂ) = k * ∑ ξ ∈ primitiveRoots c ℂ, aeval ξ p :=
  trace_aeval_cyclotomic c (by have := S.hc; omega) (S.T hV) (S.T_root hV) k hk p

theorem aeval_sig {m : ℕ} (c : ℕ) (hc : 0 < c) (z : Fin m → ℤ[X]) {ξ : ℂ} (hξ : ξ ∈ primitiveRoots c ℂ) :
    aeval ξ (∑ i, z i * conj c (z i)) = ((∑ i, ‖aeval ξ (z i)‖ ^ 2 : ℝ) : ℂ) := by
  rw [map_sum]; push_cast
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_mul, aeval_conj hc _ hξ]
  exact Complex.mul_conj' _

/-- The trace of `Σ_z` on an invariant subspace `V` of `ℚ`-dimension `k n` is `k n ‖z‖²`. -/
theorem Setting.trace_Sig (hV : S.Inv V) (k : ℕ) (hk : Module.finrank ℚ V = k * Nat.totient c)
    {m : ℕ} (z : Fin m → ℤ[X]) :
    ((LinearMap.trace ℚ V (aeval (S.T hV) (∑ i, z i * conj c (z i))) : ℚ) : ℝ) =
      k * Nat.totient c * znorm c z ^ 2 := by
  have hc : 0 < c := by have := S.hc; omega
  have hn : (0 : ℝ) < Nat.totient c := by exact_mod_cast Nat.totient_pos.mpr hc
  apply Complex.ofReal_injective
  have h := S.trace_aeval hV k hk (∑ i, z i * conj c (z i))
  rw [Finset.sum_congr rfl (fun ξ hξ => aeval_sig c hc z hξ)] at h
  have hz : znorm c z ^ 2 = ∑ i, cnormSq c (z i) := by
    unfold znorm
    rw [Real.sq_sqrt (Finset.sum_nonneg fun i _ => by unfold cnormSq; positivity)]
  have h2 : ∑ ξ ∈ primitiveRoots c ℂ, ∑ i, ‖aeval ξ (z i)‖ ^ 2 = (Nat.totient c : ℝ) * znorm c z ^ 2 := by
    rw [Finset.sum_comm, hz, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    unfold cnormSq; field_simp
  have h3 : (((LinearMap.trace ℚ V (aeval (S.T hV) (∑ i, z i * conj c (z i))) : ℚ) : ℝ) : ℂ) =
      ((LinearMap.trace ℚ V (aeval (S.T hV) (∑ i, z i * conj c (z i))) : ℚ) : ℂ) := by
    simp
  rw [h3, h, ← Complex.ofReal_sum, h2]
  push_cast; ring

end Matrices
end U12L24
