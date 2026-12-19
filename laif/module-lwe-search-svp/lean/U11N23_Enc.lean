import Mathlib
import U11N18_NearModel

/-!
# Canonical Euclidean encodings and Frobenius bounds for Algorithm 21.11

Constructs the ambient Euclidean encodings and `1`-Lipschitz linear readouts for the three
median-of-means estimators of [1, Algorithm 21.11]:

* `frobE`: Frobenius norm on `U11G.ES n N →L[ℝ] U11G.ES n N` in the product orthonormal basis
  `esProdBasis n N`, together with the trace bound `(trE (Ei ∘L T)) ^ 2 ≤ 2 * frobE T ^ 2`
  (`abs_trE_comp_sq_le`) and composition bounds `frob_comp_sq_le`, `frobM_matOfOp_sq_le`;
* Step 1 (`d1 n N = 1 + n * (n + N)`): `pack1`, `toΘ`, `toW`, with `1`-Lipschitz readouts
  (`toΘ_lip`, `toW_lip`), linearity, exact inversion (`toΘ_pack1`, `toW_pack1`), and the
  single-copy observable `step1Vec` with pointwise bound `step1Vec_norm_sq_le`;
* Step 2 (`d2 n = n * n`): `pack2`, `toG`, with exact Frobenius isometry (`pack2_norm_sq`,
  `toG_lip`), linearity, exact inversion (`toG_pack2`), and the single-copy observable `step2Vec`
  with pointwise bound `step2Vec_norm_sq_le`.
-/

noncomputable section

open Finset Classical Real Set
open scoped RealInnerProductSpace

namespace U11N23

/-! ## Product orthonormal basis and Frobenius norm on `ES n N →L[ℝ] ES n N` -/

/-- Canonical orthonormal basis of `U11G.ES n N = VS n ⊕ RN N` indexed by `Fin n ⊕ Fin N`. -/
def esProdBasis (n N : ℕ) : OrthonormalBasis (Fin n ⊕ Fin N) ℝ (U11G.ES n N) :=
  (EuclideanSpace.basisFun (Fin n) ℝ).prod (EuclideanSpace.basisFun (Fin N) ℝ)

lemma esProdBasis_inl (n N : ℕ) (k : Fin n) :
    esProdBasis n N (Sum.inl k) =
      U11N18.K0CLM n N ((EuclideanSpace.basisFun (Fin n) ℝ) k) := by
  simp [esProdBasis, OrthonormalBasis.prod_apply, U11N18.K0CLM_apply, U11M6.toES]

/-- Frobenius norm of a continuous linear endomorphism of `U11G.ES n N`. -/
def frobE {n N : ℕ} (T : U11G.ES n N →L[ℝ] U11G.ES n N) : ℝ :=
  Real.sqrt (∑ j : Fin n ⊕ Fin N, ‖T (esProdBasis n N j)‖ ^ 2)

lemma frobE_nonneg {n N : ℕ} (T : U11G.ES n N →L[ℝ] U11G.ES n N) : 0 ≤ frobE T :=
  Real.sqrt_nonneg _

lemma frobE_sq {n N : ℕ} (T : U11G.ES n N →L[ℝ] U11G.ES n N) :
    frobE T ^ 2 = ∑ j : Fin n ⊕ Fin N, ‖T (esProdBasis n N j)‖ ^ 2 :=
  Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)

lemma frobE_zero {n N : ℕ} : frobE (0 : U11G.ES n N →L[ℝ] U11G.ES n N) = 0 := by
  simp [frobE]

/-- Trace bound for a rank-2 orthogonal projection `Ei`: `(trE (Ei ∘L T)) ^ 2 ≤ 2 * frobE T ^ 2`. -/
theorem abs_trE_comp_sq_le {n N : ℕ} {Ei : U11G.ES n N →L[ℝ] U11G.ES n N}
    (hsa : IsSelfAdjoint Ei) (hid : Ei ∘L Ei = Ei) (htr : U11G.trE Ei = 2)
    (T : U11G.ES n N →L[ℝ] U11G.ES n N) :
    (U11G.trE (Ei ∘L T)) ^ 2 ≤ 2 * frobE T ^ 2 := by
  set b := esProdBasis n N
  have hsym := ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp hsa
  have htr_eq : U11G.trE (Ei ∘L T) = ∑ j : Fin n ⊕ Fin N, ⟪Ei (b j), T (b j)⟫ := by
    unfold U11G.trE
    rw [LinearMap.trace_eq_sum_inner (Ei ∘L T).toLinearMap b]
    refine Finset.sum_congr rfl fun j _ => ?_
    have h1 := hsym (b j) (T (b j))
    simp only [ContinuousLinearMap.coe_coe] at h1
    simpa [ContinuousLinearMap.comp_apply] using h1.symm
  have habs_le : |U11G.trE (Ei ∘L T)| ≤ ∑ j : Fin n ⊕ Fin N, ‖Ei (b j)‖ * ‖T (b j)‖ := by
    rw [htr_eq]
    calc |∑ j : Fin n ⊕ Fin N, ⟪Ei (b j), T (b j)⟫|
        ≤ ∑ j : Fin n ⊕ Fin N, |⟪Ei (b j), T (b j)⟫| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ j : Fin n ⊕ Fin N, ‖Ei (b j)‖ * ‖T (b j)‖ :=
          Finset.sum_le_sum fun j _ => abs_real_inner_le_norm _ _
  have hsq_le : (U11G.trE (Ei ∘L T)) ^ 2 ≤
      (∑ j : Fin n ⊕ Fin N, ‖Ei (b j)‖ ^ 2) * (∑ j : Fin n ⊕ Fin N, ‖T (b j)‖ ^ 2) := by
    calc (U11G.trE (Ei ∘L T)) ^ 2 = |U11G.trE (Ei ∘L T)| ^ 2 := (sq_abs _).symm
      _ ≤ (∑ j : Fin n ⊕ Fin N, ‖Ei (b j)‖ * ‖T (b j)‖) ^ 2 :=
          pow_le_pow_left₀ (abs_nonneg _) habs_le 2
      _ ≤ (∑ j : Fin n ⊕ Fin N, ‖Ei (b j)‖ ^ 2) * (∑ j : Fin n ⊕ Fin N, ‖T (b j)‖ ^ 2) :=
          Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun j => ‖Ei (b j)‖) (fun j => ‖T (b j)‖)
  have hEi_sq : ∑ j : Fin n ⊕ Fin N, ‖Ei (b j)‖ ^ 2 = 2 := by
    have hterm : ∀ j : Fin n ⊕ Fin N, ‖Ei (b j)‖ ^ 2 = ⟪b j, Ei (b j)⟫ := fun j => by
      rw [← real_inner_self_eq_norm_sq]
      have h1 := hsym (b j) (Ei (b j))
      simp only [ContinuousLinearMap.coe_coe] at h1
      have h2 := DFunLike.congr_fun hid (b j)
      simp only [ContinuousLinearMap.comp_apply] at h2
      rw [h1, h2]
    simp_rw [hterm]
    have htr' : U11G.trE Ei = ∑ j : Fin n ⊕ Fin N, ⟪b j, Ei (b j)⟫ := by
      unfold U11G.trE
      exact LinearMap.trace_eq_sum_inner Ei.toLinearMap b
    rw [← htr', htr]
  rw [hEi_sq, ← frobE_sq] at hsq_le
  exact hsq_le

/-- Frobenius norm bound for composition on the left: `frob (A ∘L T)^2 ≤ ‖A‖^2 * frobE T^2`. -/
theorem frob_comp_sq_le {n N : ℕ} (A : U11G.ES n N →L[ℝ] U11G.VS n)
    (T : U11G.ES n N →L[ℝ] U11G.ES n N) :
    U11G.frob (A ∘L T) ^ 2 ≤ ‖A‖ ^ 2 * frobE T ^ 2 := by
  rw [U11AD.frobG_sq_eq_sum (esProdBasis n N), frobE_sq, Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => ?_
  calc ‖(A ∘L T) (esProdBasis n N j)‖ ^ 2
      ≤ (‖A‖ * ‖T (esProdBasis n N j)‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) (A.le_opNorm _) 2
    _ = ‖A‖ ^ 2 * ‖T (esProdBasis n N j)‖ ^ 2 := mul_pow _ _ 2

/-- Adjoint specialization of `frob_comp_sq_le`. -/
theorem frob_adjoint_comp_sq_le {n N : ℕ} (J : U11G.VS n →L[ℝ] U11G.ES n N)
    (T : U11G.ES n N →L[ℝ] U11G.ES n N) :
    U11G.frob (ContinuousLinearMap.adjoint J ∘L T) ^ 2 ≤ ‖J‖ ^ 2 * frobE T ^ 2 := by
  have hnorm : ‖ContinuousLinearMap.adjoint J‖ = ‖J‖ :=
    LinearIsometryEquiv.norm_map ContinuousLinearMap.adjoint J
  simpa [hnorm] using frob_comp_sq_le (ContinuousLinearMap.adjoint J) T

/-! ## Step-2 matrix readout `matOfOp` and Frobenius bound -/

/-- Matrix of `J^T T K_0` in the standard orthonormal basis of `VS n`. -/
def matOfOp {n N : ℕ} (J : U11G.VS n →L[ℝ] U11G.ES n N)
    (T : U11G.ES n N →L[ℝ] U11G.ES n N) : U11N4.Mat n :=
  Matrix.of fun i k =>
    ⟪(EuclideanSpace.basisFun (Fin n) ℝ) i,
      ContinuousLinearMap.adjoint J
        (T (U11N18.K0CLM n N ((EuclideanSpace.basisFun (Fin n) ℝ) k)))⟫

lemma matOfOp_apply {n N : ℕ} (J : U11G.VS n →L[ℝ] U11G.ES n N)
    (T : U11G.ES n N →L[ℝ] U11G.ES n N) (i k : Fin n) :
    matOfOp J T i k =
      ⟪(EuclideanSpace.basisFun (Fin n) ℝ) i,
        ContinuousLinearMap.adjoint J
          (T (U11N18.K0CLM n N ((EuclideanSpace.basisFun (Fin n) ℝ) k)))⟫ := rfl

lemma matOfOp_gammaLam {n N : ℕ} (E : U11M6.Exp n N) (μ l : ℝ) :
    matOfOp (E.Jμ μ) (U11N18.gammaLam E μ l) = U11N18.matLam E μ l := rfl

lemma matOfOp_zero {n N : ℕ} (J : U11G.VS n →L[ℝ] U11G.ES n N) :
    matOfOp J (0 : U11G.ES n N →L[ℝ] U11G.ES n N) = 0 := by
  ext i k
  simp [matOfOp_apply]

lemma matOfOp_add {n N : ℕ} (J : U11G.VS n →L[ℝ] U11G.ES n N)
    (T₁ T₂ : U11G.ES n N →L[ℝ] U11G.ES n N) :
    matOfOp J (T₁ + T₂) = matOfOp J T₁ + matOfOp J T₂ := by
  ext i k
  simp [matOfOp_apply, inner_add_right]

lemma matOfOp_smul {n N : ℕ} (J : U11G.VS n →L[ℝ] U11G.ES n N) (c : ℝ)
    (T : U11G.ES n N →L[ℝ] U11G.ES n N) :
    matOfOp J (c • T) = c • matOfOp J T := by
  ext i k
  simp [matOfOp_apply, real_inner_smul_right]

lemma matOfOp_sum {n N : ℕ} {ι : Type*} (s : Finset ι)
    (J : U11G.VS n →L[ℝ] U11G.ES n N) (f : ι → U11G.ES n N →L[ℝ] U11G.ES n N) :
    matOfOp J (∑ a ∈ s, f a) = ∑ a ∈ s, matOfOp J (f a) := by
  induction s using Finset.cons_induction with
  | empty => simp [matOfOp_zero]
  | cons a s ha ih => rw [Finset.sum_cons, Finset.sum_cons, matOfOp_add, ih]

lemma frobM_sq {n : ℕ} (G : U11N4.Mat n) :
    U11N4.frobM G ^ 2 = ∑ i : Fin n, ∑ k : Fin n, G i k ^ 2 :=
  Real.sq_sqrt (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)

/-- Frobenius norm bound for `matOfOp J T`: `frobM (matOfOp J T)^2 ≤ ‖J‖^2 * frobE T^2`. -/
theorem frobM_matOfOp_sq_le {n N : ℕ} (J : U11G.VS n →L[ℝ] U11G.ES n N)
    (T : U11G.ES n N →L[ℝ] U11G.ES n N) :
    U11N4.frobM (matOfOp J T) ^ 2 ≤ ‖J‖ ^ 2 * frobE T ^ 2 := by
  have hnorm : ‖ContinuousLinearMap.adjoint J‖ = ‖J‖ :=
    LinearIsometryEquiv.norm_map ContinuousLinearMap.adjoint J
  rw [frobM_sq, Finset.sum_comm]
  have hcol : ∀ k : Fin n,
      ∑ i : Fin n, matOfOp J T i k ^ 2 =
        ‖ContinuousLinearMap.adjoint J
          (T (U11N18.K0CLM n N ((EuclideanSpace.basisFun (Fin n) ℝ) k)))‖ ^ 2 := fun k => by
    rw [← (EuclideanSpace.basisFun (Fin n) ℝ).sum_sq_norm_inner_right]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [matOfOp_apply, Real.norm_eq_abs, sq_abs]
  simp_rw [hcol]
  have hstep1 :
      ∑ k : Fin n,
          ‖ContinuousLinearMap.adjoint J
            (T (U11N18.K0CLM n N ((EuclideanSpace.basisFun (Fin n) ℝ) k)))‖ ^ 2 ≤
        ‖J‖ ^ 2 * ∑ k : Fin n, ‖T (esProdBasis n N (Sum.inl k))‖ ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun k _ => ?_
    rw [esProdBasis_inl]
    calc ‖ContinuousLinearMap.adjoint J
            (T (U11N18.K0CLM n N ((EuclideanSpace.basisFun (Fin n) ℝ) k)))‖ ^ 2
        ≤ (‖ContinuousLinearMap.adjoint J‖ *
            ‖T (U11N18.K0CLM n N ((EuclideanSpace.basisFun (Fin n) ℝ) k))‖) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) ((ContinuousLinearMap.adjoint J).le_opNorm _) 2
      _ = ‖J‖ ^ 2 * ‖T (U11N18.K0CLM n N ((EuclideanSpace.basisFun (Fin n) ℝ) k))‖ ^ 2 := by
          rw [hnorm, mul_pow]
  have hstep2 : ∑ k : Fin n, ‖T (esProdBasis n N (Sum.inl k))‖ ^ 2 ≤ frobE T ^ 2 := by
    rw [frobE_sq, Fintype.sum_sum_type]
    have hnn : 0 ≤ ∑ r : Fin N, ‖T (esProdBasis n N (Sum.inr r))‖ ^ 2 :=
      Finset.sum_nonneg fun _ _ => sq_nonneg _
    linarith
  exact hstep1.trans (mul_le_mul_of_nonneg_left hstep2 (sq_nonneg _))

/-! ## Step-1 Euclidean encoding (`d1`, `pack1`, `toΘ`, `toW`) -/

/-- Ambient Euclidean dimension `1 + n * (n + N)` for the step-1 estimator `(Θ', W')`. -/
def d1 (n N : ℕ) : ℕ := 1 + n * (n + N)

/-- Index equivalence separating the scalar coordinate from the `n × (n + N)` operator
coordinates. -/
def e1 (n N : ℕ) : Fin 1 ⊕ (Fin n × (Fin n ⊕ Fin N)) ≃ Fin (d1 n N) :=
  (Equiv.sumCongr (Equiv.refl (Fin 1))
    ((Equiv.prodCongr (Equiv.refl (Fin n)) finSumFinEquiv).trans finProdFinEquiv)).trans
    finSumFinEquiv

/-- Packs a scalar `θ` and linear operator `W : ES n N →L[ℝ] VS n` into `U11M8.Euc (d1 n N)`. -/
def pack1 {n N : ℕ} (θ : ℝ) (W : U11G.ES n N →L[ℝ] U11G.VS n) : U11M8.Euc (d1 n N) :=
  WithLp.toLp 2 fun idx =>
    match (e1 n N).symm idx with
    | Sum.inl _ => θ
    | Sum.inr (i, j) => (W (esProdBasis n N j)) i

/-- Scalar readout `toΘ : Euc (d1 n N) → ℝ`. -/
def toΘ {n N : ℕ} (y : U11M8.Euc (d1 n N)) : ℝ :=
  y (e1 n N (Sum.inl 0))

/-- Linear-map construction underlying `toW`. -/
def toWLin {n N : ℕ} (y : U11M8.Euc (d1 n N)) : U11G.ES n N →ₗ[ℝ] U11G.VS n where
  toFun x := WithLp.toLp 2 fun i : Fin n =>
    ∑ j : Fin n ⊕ Fin N, y (e1 n N (Sum.inr (i, j))) * ⟪esProdBasis n N j, x⟫
  map_add' x₁ x₂ := by
    ext i
    simp only [PiLp.add_apply, inner_add_right, mul_add, Finset.sum_add_distrib]
  map_smul' c x := by
    ext i
    simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply,
      real_inner_smul_right, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => by ring

/-- Operator readout `toW : Euc (d1 n N) → (ES n N →L[ℝ] VS n)`. -/
def toW {n N : ℕ} (y : U11M8.Euc (d1 n N)) : U11G.ES n N →L[ℝ] U11G.VS n :=
  LinearMap.toContinuousLinearMap (toWLin y)

lemma toW_apply_coord {n N : ℕ} (y : U11M8.Euc (d1 n N)) (x : U11G.ES n N) (i : Fin n) :
    toW y x i = ∑ j : Fin n ⊕ Fin N, y (e1 n N (Sum.inr (i, j))) * ⟪esProdBasis n N j, x⟫ := rfl

lemma toW_esProdBasis_coord {n N : ℕ} (y : U11M8.Euc (d1 n N)) (k : Fin n ⊕ Fin N) (i : Fin n) :
    toW y (esProdBasis n N k) i = y (e1 n N (Sum.inr (i, k))) := by
  rw [toW_apply_coord]
  have horth : ∀ j : Fin n ⊕ Fin N,
      ⟪esProdBasis n N j, esProdBasis n N k⟫ = if j = k then 1 else 0 :=
    fun j => orthonormal_iff_ite.1 (esProdBasis n N).orthonormal j k
  simp_rw [horth, mul_ite, mul_one, mul_zero]
  simp

lemma toΘ_pack1 {n N : ℕ} (θ : ℝ) (W : U11G.ES n N →L[ℝ] U11G.VS n) :
    toΘ (pack1 θ W) = θ := by
  unfold toΘ pack1
  simp [Equiv.symm_apply_apply]

lemma toW_pack1 {n N : ℕ} (θ : ℝ) (W : U11G.ES n N →L[ℝ] U11G.VS n) :
    toW (pack1 θ W) = W := by
  ext x i
  rw [toW_apply_coord]
  have hterm : ∀ j : Fin n ⊕ Fin N,
      pack1 θ W (e1 n N (Sum.inr (i, j))) * ⟪esProdBasis n N j, x⟫ =
        (⟪esProdBasis n N j, x⟫ • W (esProdBasis n N j)) i := fun j => by
    have hp : pack1 θ W (e1 n N (Sum.inr (i, j))) = W (esProdBasis n N j) i := by
      unfold pack1
      simp [Equiv.symm_apply_apply]
    rw [hp, PiLp.smul_apply, smul_eq_mul, mul_comm]
  simp_rw [hterm]
  have hsum : ∑ j : Fin n ⊕ Fin N, (⟪esProdBasis n N j, x⟫ • W (esProdBasis n N j)) i =
      (W (∑ j : Fin n ⊕ Fin N, ⟪esProdBasis n N j, x⟫ • esProdBasis n N j)) i := by
    rw [map_sum]
    change ∑ j, (EuclideanSpace.proj (𝕜 := ℝ) i) (⟪esProdBasis n N j, x⟫ • W (esProdBasis n N j)) =
      (EuclideanSpace.proj (𝕜 := ℝ) i) (∑ j, W (⟪esProdBasis n N j, x⟫ • esProdBasis n N j))
    rw [map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [map_smul]
  rw [hsum, (esProdBasis n N).sum_repr' x]

lemma pack1_norm_sq {n N : ℕ} (θ : ℝ) (W : U11G.ES n N →L[ℝ] U11G.VS n) :
    ‖pack1 θ W‖ ^ 2 = θ ^ 2 + U11G.frob W ^ 2 := by
  rw [PiLp.norm_sq_eq_of_L2, U11AD.frobG_sq_eq_sum (esProdBasis n N)]
  rw [← Equiv.sum_comp (e1 n N), Fintype.sum_sum_type, Fin.sum_univ_one]
  have hleft : ‖pack1 θ W (e1 n N (Sum.inl 0))‖ ^ 2 = θ ^ 2 := by
    unfold pack1
    simp [Equiv.symm_apply_apply, Real.norm_eq_abs, sq_abs]
  rw [hleft]
  congr 1
  rw [Fintype.sum_prod_type, Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [PiLp.norm_sq_eq_of_L2]
  refine Finset.sum_congr rfl fun i _ => ?_
  unfold pack1
  simp [Equiv.symm_apply_apply, Real.norm_eq_abs, sq_abs]

lemma toΘ_zero {n N : ℕ} : toΘ (0 : U11M8.Euc (d1 n N)) = 0 := rfl

lemma toΘ_add {n N : ℕ} (y z : U11M8.Euc (d1 n N)) : toΘ (y + z) = toΘ y + toΘ z := rfl

lemma toΘ_smul {n N : ℕ} (c : ℝ) (y : U11M8.Euc (d1 n N)) : toΘ (c • y) = c * toΘ y := rfl

lemma toΘ_sum {n N : ℕ} {ι : Type*} (s : Finset ι) (f : ι → U11M8.Euc (d1 n N)) :
    toΘ (∑ a ∈ s, f a) = ∑ a ∈ s, toΘ (f a) := by
  induction s using Finset.cons_induction with
  | empty => simp [toΘ_zero]
  | cons a s ha ih => rw [Finset.sum_cons, Finset.sum_cons, toΘ_add, ih]

lemma toΘ_lip {n N : ℕ} (y z : U11M8.Euc (d1 n N)) : |toΘ y - toΘ z| ≤ ‖y - z‖ := by
  simpa only [toΘ, PiLp.sub_apply, Real.norm_eq_abs] using
    PiLp.norm_apply_le (y - z) (e1 n N (Sum.inl 0))

lemma toW_zero {n N : ℕ} : toW (0 : U11M8.Euc (d1 n N)) = 0 := by
  ext x i
  simp [toW_apply_coord, PiLp.zero_apply]

lemma toW_add {n N : ℕ} (y z : U11M8.Euc (d1 n N)) : toW (y + z) = toW y + toW z := by
  ext x i
  simp [toW_apply_coord, PiLp.add_apply, add_mul, Finset.sum_add_distrib]

lemma toW_sub {n N : ℕ} (y z : U11M8.Euc (d1 n N)) : toW (y - z) = toW y - toW z := by
  ext x i
  simp [toW_apply_coord, PiLp.sub_apply, sub_mul, Finset.sum_sub_distrib]

lemma toW_smul {n N : ℕ} (c : ℝ) (y : U11M8.Euc (d1 n N)) : toW (c • y) = c • toW y := by
  ext x i
  simp only [toW_apply_coord, PiLp.smul_apply, smul_eq_mul, smul_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => by ring

lemma toW_sum {n N : ℕ} {ι : Type*} (s : Finset ι) (f : ι → U11M8.Euc (d1 n N)) :
    toW (∑ a ∈ s, f a) = ∑ a ∈ s, toW (f a) := by
  induction s using Finset.cons_induction with
  | empty => simp [toW_zero]
  | cons a s ha ih => rw [Finset.sum_cons, Finset.sum_cons, toW_add, ih]

lemma toW_lip {n N : ℕ} (y z : U11M8.Euc (d1 n N)) :
    U11G.frob (toW y - toW z) ≤ ‖y - z‖ := by
  rw [← toW_sub]
  refine le_of_sq_le_sq ?_ (norm_nonneg (y - z))
  have hrhs : ‖y - z‖ ^ 2 =
      ‖(y - z) (e1 n N (Sum.inl 0))‖ ^ 2 +
        ∑ p : Fin n × (Fin n ⊕ Fin N), ‖(y - z) (e1 n N (Sum.inr p))‖ ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2, ← Equiv.sum_comp (e1 n N), Fintype.sum_sum_type, Fin.sum_univ_one]
  have hlhs : U11G.frob (toW (y - z)) ^ 2 =
      ∑ p : Fin n × (Fin n ⊕ Fin N), ‖(y - z) (e1 n N (Sum.inr p))‖ ^ 2 := by
    rw [U11AD.frobG_sq_eq_sum (esProdBasis n N), Fintype.sum_prod_type, Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [PiLp.norm_sq_eq_of_L2]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [toW_esProdBasis_coord]
  rw [hlhs, hrhs]
  linarith [sq_nonneg ‖(y - z) (e1 n N (Sum.inl 0))‖]

/-! ## Step-2 Euclidean encoding (`d2`, `pack2`, `toG`) -/

/-- Ambient Euclidean dimension `n * n` for the step-2 matrix estimators `G' false`, `G' true`. -/
def d2 (n : ℕ) : ℕ := n * n

/-- Index equivalence for the `n × n` step-2 matrix coordinates. -/
def e2 (n : ℕ) : Fin n × Fin n ≃ Fin (d2 n) := finProdFinEquiv

/-- Packs an `n × n` matrix `G` into `U11M8.Euc (d2 n)`. -/
def pack2 {n : ℕ} (G : U11N4.Mat n) : U11M8.Euc (d2 n) :=
  WithLp.toLp 2 fun idx => G ((e2 n).symm idx).1 ((e2 n).symm idx).2

/-- Matrix readout `toG : Euc (d2 n) → U11N4.Mat n`. -/
def toG {n : ℕ} (y : U11M8.Euc (d2 n)) : U11N4.Mat n :=
  Matrix.of fun i k => y (e2 n (i, k))

lemma toG_pack2 {n : ℕ} (G : U11N4.Mat n) : toG (pack2 G) = G := by
  ext i k
  simp [toG, pack2]

lemma pack2_toG {n : ℕ} (y : U11M8.Euc (d2 n)) : pack2 (toG y) = y := by
  ext idx
  simp [toG, pack2]

lemma pack2_norm_sq {n : ℕ} (G : U11N4.Mat n) : ‖pack2 G‖ ^ 2 = U11N4.frobM G ^ 2 := by
  rw [PiLp.norm_sq_eq_of_L2, ← Equiv.sum_comp (e2 n), Fintype.sum_prod_type, frobM_sq]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => ?_
  simp [pack2, Real.norm_eq_abs, sq_abs]

lemma toG_zero {n : ℕ} : toG (0 : U11M8.Euc (d2 n)) = 0 := by
  ext i k; rfl

lemma toG_add {n : ℕ} (y z : U11M8.Euc (d2 n)) : toG (y + z) = toG y + toG z := by
  ext i k; rfl

lemma toG_sub {n : ℕ} (y z : U11M8.Euc (d2 n)) : toG (y - z) = toG y - toG z := by
  ext i k; rfl

lemma toG_smul {n : ℕ} (c : ℝ) (y : U11M8.Euc (d2 n)) : toG (c • y) = c • toG y := by
  ext i k; rfl

lemma toG_sum {n : ℕ} {ι : Type*} (s : Finset ι) (f : ι → U11M8.Euc (d2 n)) :
    toG (∑ a ∈ s, f a) = ∑ a ∈ s, toG (f a) := by
  induction s using Finset.cons_induction with
  | empty => simp [toG_zero]
  | cons a s ha ih => rw [Finset.sum_cons, Finset.sum_cons, toG_add, ih]

lemma toG_lip {n : ℕ} (y z : U11M8.Euc (d2 n)) : U11N4.frobM (toG y - toG z) ≤ ‖y - z‖ := by
  rw [← toG_sub]
  refine le_of_sq_le_sq ?_ (norm_nonneg (y - z))
  have h := pack2_norm_sq (toG (y - z))
  rw [pack2_toG] at h
  exact h.symm.le

/-! ## Algorithm 21.11 single-copy observables and pointwise norm bounds -/

/-- Step-1 single-copy vector encoding `(tr(E_i Ξ) tr(E_i Ξ'), tr(E_i Ξ) e^μ J_μ^T Ξ')` in
`U11M8.Euc (d1 n N)`. -/
def step1Vec {n N : ℕ} (E : U11M6.Exp n N) (μ : ℝ)
    (Ξ Ξ' : U11G.ES n N →L[ℝ] U11G.ES n N) : U11M8.Euc (d1 n N) :=
  pack1
    (U11G.trE (E.Ei ∘L Ξ) * U11G.trE (E.Ei ∘L Ξ'))
    ((U11G.trE (E.Ei ∘L Ξ) * Real.exp μ) • (ContinuousLinearMap.adjoint (E.Jμ μ) ∘L Ξ'))

lemma toΘ_step1Vec {n N : ℕ} (E : U11M6.Exp n N) (μ : ℝ)
    (Ξ Ξ' : U11G.ES n N →L[ℝ] U11G.ES n N) :
    toΘ (step1Vec E μ Ξ Ξ') = U11G.trE (E.Ei ∘L Ξ) * U11G.trE (E.Ei ∘L Ξ') :=
  toΘ_pack1 _ _

lemma toW_step1Vec {n N : ℕ} (E : U11M6.Exp n N) (μ : ℝ)
    (Ξ Ξ' : U11G.ES n N →L[ℝ] U11G.ES n N) :
    toW (step1Vec E μ Ξ Ξ') =
      (U11G.trE (E.Ei ∘L Ξ) * Real.exp μ) • (ContinuousLinearMap.adjoint (E.Jμ μ) ∘L Ξ') :=
  toW_pack1 _ _

/-- Pointwise squared-norm bound for `step1Vec`: when `μ ≤ hh N` and `‖E.Jμ μ‖ ≤ √2`,
`‖step1Vec E μ Ξ Ξ'‖^2 ≤ 4 * (1 + exp (2 * hh N)) * frobE Ξ ^ 2 * frobE Ξ' ^ 2`. -/
theorem step1Vec_norm_sq_le {n N : ℕ} (E : U11M6.Exp n N) {μ : ℝ}
    (hμ : μ ≤ U11G.hh N) (hJ : ‖E.Jμ μ‖ ≤ Real.sqrt 2)
    (Ξ Ξ' : U11G.ES n N →L[ℝ] U11G.ES n N) :
    ‖step1Vec E μ Ξ Ξ'‖ ^ 2 ≤
      4 * (1 + Real.exp (2 * U11G.hh N)) * frobE Ξ ^ 2 * frobE Ξ' ^ 2 := by
  rw [step1Vec, pack1_norm_sq]
  have htr1 : (U11G.trE (E.Ei ∘L Ξ)) ^ 2 ≤ 2 * frobE Ξ ^ 2 :=
    abs_trE_comp_sq_le E.Ei_sa E.Ei_idem E.Ei_tr Ξ
  have htr2 : (U11G.trE (E.Ei ∘L Ξ')) ^ 2 ≤ 2 * frobE Ξ' ^ 2 :=
    abs_trE_comp_sq_le E.Ei_sa E.Ei_idem E.Ei_tr Ξ'
  have hJsq : ‖E.Jμ μ‖ ^ 2 ≤ 2 := by
    calc ‖E.Jμ μ‖ ^ 2 ≤ Real.sqrt 2 ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hJ 2
      _ = 2 := Real.sq_sqrt (by norm_num)
  have hfrobW :
      U11G.frob ((U11G.trE (E.Ei ∘L Ξ) * Real.exp μ) •
          (ContinuousLinearMap.adjoint (E.Jμ μ) ∘L Ξ')) ^ 2 =
        (U11G.trE (E.Ei ∘L Ξ)) ^ 2 * Real.exp (2 * μ) *
          U11G.frob (ContinuousLinearMap.adjoint (E.Jμ μ) ∘L Ξ') ^ 2 := by
    have hc : ∀ (c : ℝ) (W : U11G.ES n N →L[ℝ] U11G.VS n),
        U11G.frob (c • W) ^ 2 = c ^ 2 * U11G.frob W ^ 2 := fun c W => by
      rw [U11AD.frobG_sq_eq_sum (esProdBasis n N), U11AD.frobG_sq_eq_sum (esProdBasis n N),
        Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [smul_apply, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
    rw [hc, mul_pow, ← Real.exp_nat_mul]
    have h2 : ((2 : ℕ) : ℝ) * μ = 2 * μ := by push_cast; ring
    rw [h2]
  have hfrobJ : U11G.frob (ContinuousLinearMap.adjoint (E.Jμ μ) ∘L Ξ') ^ 2 ≤ 2 * frobE Ξ' ^ 2 :=
    (frob_adjoint_comp_sq_le (E.Jμ μ) Ξ').trans
      (mul_le_mul_of_nonneg_right hJsq (sq_nonneg _))
  have hexp : Real.exp (2 * μ) ≤ Real.exp (2 * U11G.hh N) :=
    Real.exp_le_exp.2 (by linarith)
  rw [mul_pow, hfrobW]
  have hterm1 : (U11G.trE (E.Ei ∘L Ξ)) ^ 2 * (U11G.trE (E.Ei ∘L Ξ')) ^ 2 ≤
      4 * frobE Ξ ^ 2 * frobE Ξ' ^ 2 := by
    calc (U11G.trE (E.Ei ∘L Ξ)) ^ 2 * (U11G.trE (E.Ei ∘L Ξ')) ^ 2
        ≤ (2 * frobE Ξ ^ 2) * (2 * frobE Ξ' ^ 2) :=
          mul_le_mul htr1 htr2 (sq_nonneg _) (by positivity)
      _ = 4 * frobE Ξ ^ 2 * frobE Ξ' ^ 2 := by ring
  have hterm2 :
      (U11G.trE (E.Ei ∘L Ξ)) ^ 2 * Real.exp (2 * μ) *
          U11G.frob (ContinuousLinearMap.adjoint (E.Jμ μ) ∘L Ξ') ^ 2 ≤
        4 * Real.exp (2 * U11G.hh N) * frobE Ξ ^ 2 * frobE Ξ' ^ 2 := by
    have h1 : (U11G.trE (E.Ei ∘L Ξ)) ^ 2 * Real.exp (2 * μ) ≤
        (2 * frobE Ξ ^ 2) * Real.exp (2 * U11G.hh N) :=
      mul_le_mul htr1 hexp (Real.exp_pos _).le (by positivity)
    calc (U11G.trE (E.Ei ∘L Ξ)) ^ 2 * Real.exp (2 * μ) *
            U11G.frob (ContinuousLinearMap.adjoint (E.Jμ μ) ∘L Ξ') ^ 2
        ≤ ((2 * frobE Ξ ^ 2) * Real.exp (2 * U11G.hh N)) * (2 * frobE Ξ' ^ 2) :=
          mul_le_mul h1 hfrobJ (sq_nonneg _) (by positivity)
      _ = 4 * Real.exp (2 * U11G.hh N) * frobE Ξ ^ 2 * frobE Ξ' ^ 2 := by ring
  linarith

/-- Step-2 single-copy vector encoding `h_λ J_{μ_b}^T Ξ K_0` in `U11M8.Euc (d2 n)`. -/
def step2Vec {n N : ℕ} (E : U11M6.Exp n N) (σplus : ℝ) (b : Bool)
    (Ξ : U11G.ES n N →L[ℝ] U11G.ES n N) : U11M8.Euc (d2 n) :=
  pack2 (U11N18.hLam E σplus • matOfOp (E.Jμ (U11N4.NearOrthModel.mu (N := N) b)) Ξ)

lemma toG_step2Vec {n N : ℕ} (E : U11M6.Exp n N) (σplus : ℝ) (b : Bool)
    (Ξ : U11G.ES n N →L[ℝ] U11G.ES n N) :
    toG (step2Vec E σplus b Ξ) =
      U11N18.hLam E σplus • matOfOp (E.Jμ (U11N4.NearOrthModel.mu (N := N) b)) Ξ :=
  toG_pack2 _

/-- Pointwise squared-norm bound for `step2Vec`: when `‖E.Jμ (mu b)‖ ≤ √2`,
`‖step2Vec E σplus b Ξ‖^2 ≤ 2 * (hLam E σplus)^2 * frobE Ξ ^ 2`. -/
theorem step2Vec_norm_sq_le {n N : ℕ} (E : U11M6.Exp n N) (σplus : ℝ) (b : Bool)
    (hJ : ‖E.Jμ (U11N4.NearOrthModel.mu (N := N) b)‖ ≤ Real.sqrt 2)
    (Ξ : U11G.ES n N →L[ℝ] U11G.ES n N) :
    ‖step2Vec E σplus b Ξ‖ ^ 2 ≤ 2 * U11N18.hLam E σplus ^ 2 * frobE Ξ ^ 2 := by
  rw [step2Vec, pack2_norm_sq, U11N18.frobM_smul_nonneg (U11N18.hLam_nonneg E σplus), mul_pow]
  have hJsq : ‖E.Jμ (U11N4.NearOrthModel.mu (N := N) b)‖ ^ 2 ≤ 2 := by
    calc ‖E.Jμ (U11N4.NearOrthModel.mu (N := N) b)‖ ^ 2
        ≤ Real.sqrt 2 ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hJ 2
      _ = 2 := Real.sq_sqrt (by norm_num)
  have hf : U11N4.frobM (matOfOp (E.Jμ (U11N4.NearOrthModel.mu (N := N) b)) Ξ) ^ 2 ≤
      2 * frobE Ξ ^ 2 :=
    (frobM_matOfOp_sq_le _ _).trans (mul_le_mul_of_nonneg_right hJsq (sq_nonneg _))
  calc U11N18.hLam E σplus ^ 2 *
          U11N4.frobM (matOfOp (E.Jμ (U11N4.NearOrthModel.mu (N := N) b)) Ξ) ^ 2
      ≤ U11N18.hLam E σplus ^ 2 * (2 * frobE Ξ ^ 2) :=
        mul_le_mul_of_nonneg_left hf (sq_nonneg _)
    _ = 2 * U11N18.hLam E σplus ^ 2 * frobE Ξ ^ 2 := by ring

end U11N23

end
