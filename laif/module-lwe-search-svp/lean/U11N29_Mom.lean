import Mathlib
import U11N29_Spec
import U11N16_MoM
import U11N3_FinProb

/-!
# The median-of-means specification of the `ℤ^16` round

The round specification `specOf` has one choice and one outcome, and its stage estimates are the
segment invariants `(Θ, A)` read at the rescaled offset along the state recursion `xs`. The batches
of the median-of-means estimator are constant: every batch equals the packaged invariant
`zf = (Θ, A) ∈ ℝ^{1 + n}`. Hence the median of means is exactly the invariant, the mean of the
reference law is the invariant, and the batch law equals the product law.

* `momSpecOf`: the `MomSpec` for any invariants `Θ`, `A`, with scale `1`, `ε_mom = θ0 / 1200`,
  and a variance bound `vmom` equal to one plus the sum of the squared norms of the finitely many
  packaged invariants on kept vectors.
-/

noncomputable section

set_option maxHeartbeats 1000000

open MeasureTheory U11NV

namespace U11N29

/-! ## Packaging of `(θ, a)` into `ℝ^{1+n}` -/

/-- The packaged pair `(θ, a)` as the vector `(θ, a_1, …, a_n)`. -/
def zvec (θ : ℝ) (a : U11N7.En par16.n) : U11M8.Euc (1 + par16.n) :=
  WithLp.toLp 2 (Fin.append (fun _ : Fin 1 => θ) (fun k : Fin par16.n => a k))

/-- The first coordinate. -/
def toThC (y : U11M8.Euc (1 + par16.n)) : ℝ := y (Fin.castAdd par16.n 0)

/-- The last `n` coordinates. -/
def toAC (y : U11M8.Euc (1 + par16.n)) : U11N7.En par16.n :=
  WithLp.toLp 2 (fun k => y (Fin.natAdd 1 k))

@[simp] lemma toThC_zvec (θ : ℝ) (a : U11N7.En par16.n) : toThC (zvec θ a) = θ := by
  simp [toThC, zvec]

@[simp] lemma toAC_zvec (θ : ℝ) (a : U11N7.En par16.n) : toAC (zvec θ a) = a := by
  ext k
  simp [toAC, zvec]

lemma toThC_lip (y z : U11M8.Euc (1 + par16.n)) : |toThC y - toThC z| ≤ ‖y - z‖ := by
  have := PiLp.norm_apply_le (y - z) (Fin.castAdd par16.n 0)
  simpa [toThC, Real.norm_eq_abs] using this

lemma toAC_lip (y z : U11M8.Euc (1 + par16.n)) : ‖toAC y - toAC z‖ ≤ ‖y - z‖ := by
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
  have hsplit : ∑ m : Fin (1 + par16.n), ‖(y - z) m‖ ^ 2 =
      ∑ i : Fin 1, ‖(y - z) (Fin.castAdd par16.n i)‖ ^ 2 +
        ∑ k : Fin par16.n, ‖(y - z) (Fin.natAdd 1 k)‖ ^ 2 :=
    Fin.sum_univ_add (fun m : Fin (1 + par16.n) => ‖(y - z) m‖ ^ 2)
  have h0 : 0 ≤ ∑ i : Fin 1, ‖(y - z) (Fin.castAdd par16.n i)‖ ^ 2 :=
    Finset.sum_nonneg fun _ _ => sq_nonneg _
  have h1 : ∑ k : Fin par16.n, ‖(toAC y - toAC z) k‖ ^ 2 =
      ∑ k : Fin par16.n, ‖(y - z) (Fin.natAdd 1 k)‖ ^ 2 := by
    refine Finset.sum_congr rfl fun k _ => ?_
    simp [toAC]
  rw [h1]
  linarith

/-! ## The packaged invariants along the coset recursion -/

section Data

variable (Θ : ℕ → Fin 1 → (Fin 1 → U11N7.En par16.n) → ℝ)
  (Av : ℕ → Fin 1 → (Fin 1 → U11N7.En par16.n) → U11N7.En par16.n)

/-- The packaged invariants of the segment of the coset `c` at stage `i`. -/
def zf (c : U11N15.Coset lat16) (i : ℕ) (j : Fin 1) : U11M8.Euc (1 + par16.n) :=
  zvec (Θ i j (uC (7 / 2) rho0 Θ Av c i)) (Av i j (uC (7 / 2) rho0 Θ Av c i))

/-- The variance bound: one plus the sum of squared norms of the packaged invariants over the kept
vectors and the stages. -/
def vmom : ℝ :=
  1 + ∑ v ∈ U11N15.keptBall lat16 R_val R_val_pos rho0,
    ∑ i ∈ Finset.range (U11N24.IOf 1 (7 / 2)), ∑ j : Fin 1,
      ‖zf Θ Av (QuotientAddGroup.mk v) i j‖ ^ 2

lemma vmom_pos : 0 < vmom Θ Av := by
  unfold vmom
  have : 0 ≤ ∑ v ∈ U11N15.keptBall lat16 R_val R_val_pos rho0,
      ∑ i ∈ Finset.range (U11N24.IOf 1 (7 / 2)), ∑ j : Fin 1,
        ‖zf Θ Av (QuotientAddGroup.mk v) i j‖ ^ 2 :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
      Finset.sum_nonneg fun _ _ => sq_nonneg _
  linarith

lemma zf_sq_le {v : U11M2.Eu par16.n} (hv : v ∈ U11N15.keptBall lat16 R_val R_val_pos rho0)
    {i : ℕ} (hi : i < U11N24.IOf 1 (7 / 2)) (j : Fin 1) :
    ‖zf Θ Av (QuotientAddGroup.mk v) i j‖ ^ 2 ≤ vmom Θ Av := by
  have h1 : ‖zf Θ Av (QuotientAddGroup.mk v) i j‖ ^ 2 ≤
      ∑ j' : Fin 1, ‖zf Θ Av (QuotientAddGroup.mk v) i j'‖ ^ 2 :=
    Finset.single_le_sum (f := fun j' : Fin 1 => ‖zf Θ Av (QuotientAddGroup.mk v) i j'‖ ^ 2)
      (fun _ _ => sq_nonneg _) (Finset.mem_univ j)
  have h2 : ∑ j' : Fin 1, ‖zf Θ Av (QuotientAddGroup.mk v) i j'‖ ^ 2 ≤
      ∑ i' ∈ Finset.range (U11N24.IOf 1 (7 / 2)), ∑ j' : Fin 1,
        ‖zf Θ Av (QuotientAddGroup.mk v) i' j'‖ ^ 2 :=
    Finset.single_le_sum
      (f := fun i' : ℕ => ∑ j' : Fin 1, ‖zf Θ Av (QuotientAddGroup.mk v) i' j'‖ ^ 2)
      (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) (Finset.mem_range.2 hi)
  have h3 : ∑ i' ∈ Finset.range (U11N24.IOf 1 (7 / 2)), ∑ j' : Fin 1,
        ‖zf Θ Av (QuotientAddGroup.mk v) i' j'‖ ^ 2 ≤
      ∑ v' ∈ U11N15.keptBall lat16 R_val R_val_pos rho0,
        ∑ i' ∈ Finset.range (U11N24.IOf 1 (7 / 2)), ∑ j' : Fin 1,
          ‖zf Θ Av (QuotientAddGroup.mk v') i' j'‖ ^ 2 :=
    Finset.single_le_sum
      (f := fun v' : U11M2.Eu par16.n => ∑ i' ∈ Finset.range (U11N24.IOf 1 (7 / 2)),
        ∑ j' : Fin 1, ‖zf Θ Av (QuotientAddGroup.mk v') i' j'‖ ^ 2)
      (fun _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) hv
  unfold vmom
  linarith

end Data

/-! ## Facts on the coset recursion -/

lemma vrep_mk {ρ : ℝ} (hρ : ρ < 1 / 2) {v : U11M2.Eu par16.n}
    (hv : v ∈ U11N15.keptBall lat16 R_val R_val_pos ρ) :
    vrep ρ (QuotientAddGroup.mk v) = v := by
  have h : ∃ w ∈ U11N15.keptBall lat16 R_val R_val_pos ρ,
      (QuotientAddGroup.mk w : U11N15.Coset lat16) = QuotientAddGroup.mk v := ⟨v, hv, rfl⟩
  unfold vrep
  rw [dif_pos h]
  obtain ⟨hw, hmk⟩ := Classical.choose_spec h
  exact coset_inj (P := par16) R_val_pos hρ hw hv hmk

lemma reach_eq (d0 ρ : ℝ) (Θ : ℕ → Fin 1 → (Fin 1 → U11N7.En par16.n) → ℝ)
    (Av : ℕ → Fin 1 → (Fin 1 → U11N7.En par16.n) → U11N7.En par16.n)
    (c : U11N15.Coset lat16) (i : ℕ) (x : Fin 1 → U11N7.En par16.n)
    (h : U11N16.cosetReachable (specOf d0 ρ Θ Av) d0 c i x) :
    x = xs d0 ρ Θ Av c i := by
  by_contra hne
  unfold U11N16.cosetReachable U11Q.prob at h
  have hz : ∀ y : (specOf d0 ρ Θ Av).W × (specOf d0 ρ Θ Av).T,
      U11N16.cosetJointWeight (specOf d0 ρ Θ Av) c y *
        U11Q.ind (U11N16.cosetAtState (specOf d0 ρ Θ Av) d0 c i x y) = 0 := by
    intro y
    have hn : ¬ U11N16.cosetAtState (specOf d0 ρ Θ Av) d0 c i x y := by
      intro hy
      have hy' : U11N15.xiC (specOf d0 ρ Θ Av) d0 i y.1 c y.2 = x := hy
      exact hne (hy'.symm.trans (xiC_specOf d0 ρ Θ Av i y.1 c y.2))
    simp [U11Q.ind, hn]
  rw [Finset.sum_eq_zero (fun y _ => hz y)] at h
  exact lt_irrefl _ h

/-! ## The `MomSpec` -/

lemma hε1200 : 0 < U11G.theta0 2 1 / 1200 := by
  have := U11N4.theta0_pos
  positivity

/-- The failure parameter of the median-of-means stage. -/
def pMom : ℝ :=
  (1 / 16 : ℝ) / (5 * (((U11N24.IOf 1 (7 / 2) : ℕ) : ℝ) + 1) *
    ((U11N24.N1Of (1 / 16) (U11N24.f0Of 1) : ℕ) : ℝ))

lemma N1_pos : 0 < U11N24.N1Of (1 / 16) (U11N24.f0Of 1) := by
  unfold U11N24.N1Of
  apply Nat.ceil_pos.2
  have hf := U11N24.f0Of_pos (N := 1) le_rfl
  have hl : 0 < Real.log (5 / (1 / 16 : ℝ)) := Real.log_pos (by norm_num)
  exact div_pos (mul_pos two_pos hl) hf

lemma pMom_den_pos : 0 < 5 * (((U11N24.IOf 1 (7 / 2) : ℕ) : ℝ) + 1) *
    ((U11N24.N1Of (1 / 16) (U11N24.f0Of 1) : ℕ) : ℝ) := by
  have h1 : (0 : ℝ) < ((U11N24.N1Of (1 / 16) (U11N24.f0Of 1) : ℕ) : ℝ) := by
    exact_mod_cast N1_pos
  have h2 : (0 : ℝ) ≤ ((U11N24.IOf 1 (7 / 2) : ℕ) : ℝ) := Nat.cast_nonneg _
  exact mul_pos (mul_pos (by norm_num) (by linarith)) h1

lemma pMom_pos : 0 < pMom := div_pos (by norm_num) pMom_den_pos

lemma pMom_lt_one : pMom < 1 := by
  unfold pMom
  rw [div_lt_one pMom_den_pos]
  have h1 : (1 : ℝ) ≤ ((U11N24.N1Of (1 / 16) (U11N24.f0Of 1) : ℕ) : ℝ) := by
    exact_mod_cast N1_pos
  have h2 : (0 : ℝ) ≤ ((U11N24.IOf 1 (7 / 2) : ℕ) : ℝ) := Nat.cast_nonneg _
  nlinarith

/-- The `MomSpec` of the round specification for any segment invariants `Θ`, `A`. -/
def momSpecOf (Θ : ℕ → Fin 1 → (Fin 1 → U11N7.En par16.n) → ℝ)
    (Av : ℕ → Fin 1 → (Fin 1 → U11N7.En par16.n) → U11N7.En par16.n) :
    U11N16.MomSpec R_val_pos (specOf (7 / 2) rho0 Θ Av) (U11G.theta0 2 1) (7 / 2) pMom Θ Av
      (U11N24.IOf 1 (7 / 2)) where
  d_mom := 1 + par16.n
  v_mom := vmom Θ Av
  ε_mom := U11G.theta0 2 1 / 1200
  scale := 1
  hv := vmom_pos Θ Av
  hε := hε1200
  scale_pos := one_pos
  hε3 := by
    have := U11N4.theta0_pos
    linarith
  hbucket_big := by
    change (7 / 2 : ℝ) < ‖bvec i0‖
    rw [norm_bvec, cf_i0]
    norm_num
  toTh := toThC
  toA := toAC
  toTh_lip := toThC_lip
  toA_lip := toAC_lip
  refWC := fun _ _ _ _ _ => 1
  refWC_nonneg := fun _ _ _ _ _ => zero_le_one
  refWC_sum := fun _ _ _ _ => by
    change ∑ _ : Unit × Unit, (1 : ℝ) = 1
    simp
  ZC := fun c i j _ _ => zf Θ Av c i j
  batchesC := fun c i j _ _ _ _ => zf Θ Av c i j
  batchLawC := fun c i j _ _ => Measure.dirac (fun _ => zf Θ Av c i j)
  batchLawC_prob := fun _ _ _ _ _ => inferInstance
  thC_eq := fun v _ _ i _ j x _ y _ => by
    have hb : 0 < U11M8.momBatchSize (vmom Θ Av) (U11G.theta0 2 1 / 1200) :=
      U11N3.momBatchSize_pos (vmom_pos Θ Av) hε1200
    have hm : 0 < U11M8.momNumBatches (pMom / ((1 : ℕ) : ℝ)) :=
      U11N3.momNumBatches_pos (by simpa using pMom_pos) (by simpa using pMom_lt_one)
    change Θ i j (uC (7 / 2) rho0 Θ Av (QuotientAddGroup.mk v) i) =
      (1 : ℝ)⁻¹ * toThC (U11M8.medOfMeans (U11G.theta0 2 1 / 1200)
        (fun _ : Fin (U11M8.momNumBatches (pMom / ((1 : ℕ) : ℝ))) =>
          U11M8.batchMean (fun _ : Fin (U11M8.momBatchSize (vmom Θ Av)
            (U11G.theta0 2 1 / 1200)) => zf Θ Av (QuotientAddGroup.mk v) i j)))
    simp only [U11N3.batchMean_const hb, U11N3.medOfMeans_const hm hε1200.le, inv_one, one_mul,
      zf, toThC_zvec]
  AC_eq := fun v _ _ i _ j x _ y _ => by
    have hb : 0 < U11M8.momBatchSize (vmom Θ Av) (U11G.theta0 2 1 / 1200) :=
      U11N3.momBatchSize_pos (vmom_pos Θ Av) hε1200
    have hm : 0 < U11M8.momNumBatches (pMom / ((1 : ℕ) : ℝ)) :=
      U11N3.momNumBatches_pos (by simpa using pMom_pos) (by simpa using pMom_lt_one)
    change Av i j (uC (7 / 2) rho0 Θ Av (QuotientAddGroup.mk v) i) =
      (1 : ℝ)⁻¹ • toAC (U11M8.medOfMeans (U11G.theta0 2 1 / 1200)
        (fun _ : Fin (U11M8.momNumBatches (pMom / ((1 : ℕ) : ℝ))) =>
          U11M8.batchMean (fun _ : Fin (U11M8.momBatchSize (vmom Θ Av)
            (U11G.theta0 2 1 / 1200)) => zf Θ Av (QuotientAddGroup.mk v) i j)))
    simp only [U11N3.batchMean_const hb, U11N3.medOfMeans_const hm hε1200.le, inv_one, one_smul,
      zf, toAC_zvec]
  hsplit := fun v _ _ i _ j =>
    ⟨{ WBefore := Unit
       WBatch := Unit
       TBefore := Unit
       TBatch := Unit
       eW :=
         { toFun := fun _ => ((), fun _ => ())
           invFun := fun _ => ()
           left_inv := fun _ => rfl
           right_inv := fun ⟨(), _⟩ => Prod.ext rfl (funext fun _ => rfl) }
       eT :=
         { toFun := fun _ => ((), fun _ => ())
           invFun := fun _ => ()
           left_inv := fun _ => rfl
           right_inv := fun ⟨(), _⟩ => Prod.ext rfl (funext fun _ => rfl) }
       μBefore := fun _ => 1
       μBatch := fun _ _ => 1
       μBatch_nonneg := fun _ _ => zero_le_one
       μBatch_sum := fun _ => by simp
       μ_prod := fun _ => by simp [specOf]
       xiBefore := fun _ => xs (7 / 2) rho0 Θ Av (QuotientAddGroup.mk v) i
       xi_eq := fun y => xiC_specOf (7 / 2) rho0 Θ Av i y.1 (QuotientAddGroup.mk v) y.2
       lamBefore := fun _ _ => 1
       lamBatch := fun _ _ _ _ => 1
       lamBatch_nonneg := fun _ _ _ _ => zero_le_one
       lamBatch_sum := fun _ _ _ => by simp
       lam_prod := fun _ _ => by simp [specOf]
       batchFn := fun _ _ _ _ => zf Θ Av (QuotientAddGroup.mk v) i j
       batches_eq := fun _ _ _ _ => rfl
       batchLaw_eq := fun _ _ => by
         change Measure.dirac (fun _ => zf Θ Av (QuotientAddGroup.mk v) i j) =
           U11N3.finLaw (fun _ : Unit × Unit => (1 : ℝ) * 1)
             (fun _ _ => zf Θ Av (QuotientAddGroup.mk v) i j)
         exact (U11N3.finLaw_const (fun _ => by norm_num) (by simp)
           (fun _ => zf Θ Av (QuotientAddGroup.mk v) i j)).symm }⟩
  hvar := fun v hv _ i hi j x _ _ => by
    have h1 : ∑ _y : Unit × Unit, (1 : ℝ) * ‖zf Θ Av (QuotientAddGroup.mk v) i j‖ ^ 2 =
        ‖zf Θ Av (QuotientAddGroup.mk v) i j‖ ^ 2 := by simp
    change ∑ _y : Unit × Unit, (1 : ℝ) * ‖zf Θ Av (QuotientAddGroup.mk v) i j‖ ^ 2 ≤ vmom Θ Av
    rw [h1]
    exact zf_sq_le Θ Av hv hi j
  hmean := fun v hv _ i hi j x _ hreach => by
    have hx' : x = xs (7 / 2) rho0 Θ Av (QuotientAddGroup.mk v) i :=
      reach_eq (7 / 2) rho0 Θ Av (QuotientAddGroup.mk v) i x hreach
    have hvr : vrep rho0 (QuotientAddGroup.mk v) = v := vrep_mk rho0_lt hv
    have hsum : ∑ _y : Unit × Unit, (1 : ℝ) • zf Θ Av (QuotientAddGroup.mk v) i j =
        zf Θ Av (QuotientAddGroup.mk v) i j := by simp
    subst hx'
    change toThC (∑ _y : Unit × Unit, (1 : ℝ) • zf Θ Av (QuotientAddGroup.mk v) i j) =
        1 * Θ i j (U11Q.ubar (7 / 2) (emb1 v) (xs (7 / 2) rho0 Θ Av (QuotientAddGroup.mk v) i) i) ∧
      toAC (∑ _y : Unit × Unit, (1 : ℝ) • zf Θ Av (QuotientAddGroup.mk v) i j) =
        (1 : ℝ) • Av i j (U11Q.ubar (7 / 2) (emb1 v)
          (xs (7 / 2) rho0 Θ Av (QuotientAddGroup.mk v) i) i)
    rw [hsum]
    constructor <;> simp only [zf, uC, hvr, toThC_zvec, toAC_zvec, one_mul, one_smul]
  hbatch := fun v _ _ i _ j x _ _ k Aset _ => by
    have hlaw : U11N3.finLaw (fun _ : Unit × Unit => (1 : ℝ))
        (fun _ => zf Θ Av (QuotientAddGroup.mk v) i j) =
        Measure.dirac (zf Θ Av (QuotientAddGroup.mk v) i j) :=
      U11N3.finLaw_const (fun _ => zero_le_one) (by simp) _
    have hpi : (Measure.pi fun _ : Fin (U11M8.momBatchSize (vmom Θ Av)
          (U11G.theta0 2 1 / 1200)) =>
        U11N3.finLaw (fun _ : Unit × Unit => (1 : ℝ))
          (fun _ => zf Θ Av (QuotientAddGroup.mk v) i j)) =
        Measure.dirac (fun _ => zf Θ Av (QuotientAddGroup.mk v) i j) := by
      simp_rw [hlaw]
      exact U11N3.pi_dirac (fun _ => zf Θ Av (QuotientAddGroup.mk v) i j)
    change |(Measure.dirac (fun _ => zf Θ Av (QuotientAddGroup.mk v) i j)).real Aset -
        (Measure.pi fun _ : Fin (U11M8.momBatchSize (vmom Θ Av) (U11G.theta0 2 1 / 1200)) =>
          U11N3.finLaw (fun _ : Unit × Unit => (1 : ℝ))
            (fun _ => zf Θ Av (QuotientAddGroup.mk v) i j)).real Aset| ≤ 1 / 8
    rw [hpi, sub_self, abs_zero]
    norm_num

end U11N29

end
