import Mathlib
import U11N29_Mom

/-!
# The `MomSpec` of the round specification for an arbitrary threshold `θ > 0`

`momSpecOfθ θ hθ Θ A` is `U11N29.momSpecOf` with the threshold `θ` in place of `theta0 2 1`: the
median-of-means accuracy is `θ / 1200`.
-/

noncomputable section

set_option maxHeartbeats 1000000

open MeasureTheory U11NV

namespace U11N29

lemma hε1200θ {θ : ℝ} (hθ : 0 < θ) : 0 < θ / 1200 := by positivity

/-- The `MomSpec` of the round specification for any segment invariants `Θ`, `A`. -/
def momSpecOfθ (θ : ℝ) (hθ : 0 < θ) (Θ : ℕ → Fin 1 → (Fin 1 → U11N7.En par16.n) → ℝ)
    (Av : ℕ → Fin 1 → (Fin 1 → U11N7.En par16.n) → U11N7.En par16.n) :
    U11N16.MomSpec R_val_pos (specOf (7 / 2) rho0 Θ Av) (θ) (7 / 2) pMom Θ Av
      (U11N24.IOf 1 (7 / 2)) where
  d_mom := 1 + par16.n
  v_mom := vmom Θ Av
  ε_mom := θ / 1200
  scale := 1
  hv := vmom_pos Θ Av
  hε := (hε1200θ hθ)
  scale_pos := one_pos
  hε3 := by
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
    have hb : 0 < U11M8.momBatchSize (vmom Θ Av) (θ / 1200) :=
      U11N3.momBatchSize_pos (vmom_pos Θ Av) (hε1200θ hθ)
    have hm : 0 < U11M8.momNumBatches (pMom / ((1 : ℕ) : ℝ)) :=
      U11N3.momNumBatches_pos (by simpa using pMom_pos) (by simpa using pMom_lt_one)
    change Θ i j (uC (7 / 2) rho0 Θ Av (QuotientAddGroup.mk v) i) =
      (1 : ℝ)⁻¹ * toThC (U11M8.medOfMeans (θ / 1200)
        (fun _ : Fin (U11M8.momNumBatches (pMom / ((1 : ℕ) : ℝ))) =>
          U11M8.batchMean (fun _ : Fin (U11M8.momBatchSize (vmom Θ Av)
            (θ / 1200)) => zf Θ Av (QuotientAddGroup.mk v) i j)))
    simp only [U11N3.batchMean_const hb, U11N3.medOfMeans_const hm (hε1200θ hθ).le, inv_one, one_mul,
      zf, toThC_zvec]
  AC_eq := fun v _ _ i _ j x _ y _ => by
    have hb : 0 < U11M8.momBatchSize (vmom Θ Av) (θ / 1200) :=
      U11N3.momBatchSize_pos (vmom_pos Θ Av) (hε1200θ hθ)
    have hm : 0 < U11M8.momNumBatches (pMom / ((1 : ℕ) : ℝ)) :=
      U11N3.momNumBatches_pos (by simpa using pMom_pos) (by simpa using pMom_lt_one)
    change Av i j (uC (7 / 2) rho0 Θ Av (QuotientAddGroup.mk v) i) =
      (1 : ℝ)⁻¹ • toAC (U11M8.medOfMeans (θ / 1200)
        (fun _ : Fin (U11M8.momNumBatches (pMom / ((1 : ℕ) : ℝ))) =>
          U11M8.batchMean (fun _ : Fin (U11M8.momBatchSize (vmom Θ Av)
            (θ / 1200)) => zf Θ Av (QuotientAddGroup.mk v) i j)))
    simp only [U11N3.batchMean_const hb, U11N3.medOfMeans_const hm (hε1200θ hθ).le, inv_one, one_smul,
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
          (θ / 1200)) =>
        U11N3.finLaw (fun _ : Unit × Unit => (1 : ℝ))
          (fun _ => zf Θ Av (QuotientAddGroup.mk v) i j)) =
        Measure.dirac (fun _ => zf Θ Av (QuotientAddGroup.mk v) i j) := by
      simp_rw [hlaw]
      exact U11N3.pi_dirac (fun _ => zf Θ Av (QuotientAddGroup.mk v) i j)
    change |(Measure.dirac (fun _ => zf Θ Av (QuotientAddGroup.mk v) i j)).real Aset -
        (Measure.pi fun _ : Fin (U11M8.momBatchSize (vmom Θ Av) (θ / 1200)) =>
          U11N3.finLaw (fun _ : Unit × Unit => (1 : ℝ))
            (fun _ => zf Θ Av (QuotientAddGroup.mk v) i j)).real Aset| ≤ 1 / 8
    rw [hpi, sub_self, abs_zero]
    norm_num

end U11N29

end
