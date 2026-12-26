import LVUnique.Average
import LVUnique.Support
import LVUnique.Exponent

/-!
# The first moment as an integral over the equilibrium

For `M = 1 - K G` the mean of a function of `M⁻¹ 1` on `{det M < 0, M⁻¹ 1 > 0}` is bounded through the integral over positive `x` of the
density of `M x` at `b` times the mean of the negative part of `det M` given `M x = b`, for `b` near the vector of ones.
-/

namespace LVUnique

open Matrix MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology

noncomputable section

open MomentProof SplitProof in
/-- The mean of a weight of the solution `x` of `(1 - K G) x = 1`, on the event that `x` is positive and the determinant is negative, is
at most any common bound of `psi` near the vector of ones. -/
theorem first_moment {k S : ℕ} (hS : 0 < S) (hk : 0 < k) {K δ : ℝ} (hK : 0 < K) (hδ : 0 < δ)
    {w : (Fin k → ℝ) → ℝ≥0∞} (hw : Measurable w) (hwc : ContinuousOn w {x | ∀ i, 0 < x i}) {B : ℝ≥0∞}
    (h : ∀ b : Fin k → ℝ, (∀ i, b i ∈ Icc 1 (1 + δ)) → psi K S w b ≤ B) :
    ∫⁻ G, {G : Fin k → Fin k → ℝ | (1 - K • Matrix.of G).det < 0 ∧
        ∀ i, 0 < ((1 - K • Matrix.of G)⁻¹ *ᵥ 1) i}.indicator
      (fun G => w ((1 - K • Matrix.of G)⁻¹ *ᵥ 1)) G
        ∂(Measure.pi fun _ : Fin k => Measure.pi fun _ : Fin k => gaussianReal 0 (1 / (S : ℝ≥0))) ≤ B := by
  let ε : ℕ → ℝ := fun n => δ / (n + 1)
  have hε (n) : 0 < ε n := by unfold ε; positivity
  have hεδ (n) : ε n ≤ δ := div_le_self hδ.le (by linarith [Nat.cast_nonneg (α := ℝ) n])
  have hε0 : Tendsto ε atTop (𝓝 0) := by
    simpa [ε, div_eq_mul_inv] using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul δ
  let μ := (DetProof.law k S).prod (volume.restrict (cube k))
  have hm (n) : Measurable fun p : (Fin k → Fin k → ℝ) × (Fin k → ℝ) => H K w (p.1, 1 + ε n • p.2) :=
    (H_meas K hw).comp (measurable_fst.prodMk (measurable_const.add (measurable_snd.const_smul (ε n))))
  have hm1 : Measurable fun p : (Fin k → Fin k → ℝ) × (Fin k → ℝ) => H K w (p.1, 1) :=
    (H_meas K hw).comp (measurable_fst.prodMk measurable_const)
  change ∫⁻ G, H K w (G, 1) ∂DetProof.law k S ≤ B
  calc
    _ = ∫⁻ p, H K w (p.1, 1) ∂μ := by
      rw [lintegral_prod _ hm1.aemeasurable]
      simp [cube_vol]
    _ ≤ ∫⁻ p, liminf (fun n => H K w (p.1, 1 + ε n • p.2)) atTop ∂μ := by
      refine lintegral_mono fun p => lower hwc p.1 ?_
      simpa using (hε0.smul_const p.2).const_add (1 : Fin k → ℝ)
    _ ≤ liminf (fun n => ∫⁻ p, H K w (p.1, 1 + ε n • p.2) ∂μ) atTop := lintegral_liminf_le hm
    _ ≤ B := by
      refine liminf_le_of_le (by isBoundedDefault) fun a ha => ?_
      obtain ⟨n, hn⟩ := ha.exists
      refine hn.trans ?_
      rw [lintegral_prod _ (hm n).aemeasurable]
      exact average hS hK hk (hε n) (hεδ n) hw h

/-- The probability that the `S - k` remaining species cannot invade, for a community `x` of `k` species. -/
def outWeight {k : ℕ} (K : ℝ) (S : ℕ) (x : Fin k → ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (Phi (-(√S / (K * √(∑ i, x i ^ 2)))) ^ (S - k))

open private Phi_deriv Phi_pos from LVUnique.Exponent

namespace MomentProof

open SplitProof

lemma Phi_cont : Continuous Phi :=
  continuous_iff_continuousAt.mpr fun x => (Phi_deriv x).continuousAt

lemma outWeight_meas {k : ℕ} (K : ℝ) (S : ℕ) : Measurable (outWeight (k := k) K S) := by
  have h : Measurable fun x : Fin k → ℝ => -(√(S : ℝ) / (K * √(∑ i, x i ^ 2))) := by fun_prop
  exact ((Phi_cont.measurable.comp h).pow_const _).ennreal_ofReal

lemma outWeight_cont {k : ℕ} (hk : 0 < k) {K : ℝ} (hK : 0 < K) (S : ℕ) :
    ContinuousOn (outWeight (k := k) K S) {x | ∀ i, 0 < x i} := by
  have h : ContinuousOn (fun x : Fin k → ℝ => -(√(S : ℝ) / (K * √(∑ i, x i ^ 2)))) {x | ∀ i, 0 < x i} := by
    refine (ContinuousOn.div continuousOn_const (by fun_prop) fun x hx => ?_).neg
    have : 0 < ∑ i, x i ^ 2 :=
      Finset.sum_pos (fun i _ => pow_pos (hx i) 2) ⟨⟨0, hk⟩, Finset.mem_univ _⟩
    positivity
  exact ENNReal.continuous_ofReal.comp_continuousOn ((Phi_cont.comp_continuousOn h).pow _)

end MomentProof

open MomentProof SplitProof in
/-- The summand of `bad_prob` for the support `A` is at most any common bound of `psi` near the vector of ones. -/
theorem first_moment_support {S : ℕ} (hS : 0 < S) {K δ : ℝ} (hK : 0 < K) (hδ : 0 < δ) (A : Finset (Fin S))
    (hA : A.Nonempty) {B : ℝ} (hB : 0 ≤ B)
    (h : ∀ b : Fin A.card → ℝ, (∀ i, b i ∈ Icc 1 (1 + δ)) →
      psi K S (outWeight K S) b ≤ ENNReal.ofReal B) :
    ∫ G, Set.indicator {G | (subM K A G).det < 0 ∧ ∀ i, 0 < xA K A G i}
      (fun G => Phi (-(√S / (K * √(∑ i, xA K A G i ^ 2)))) ^ (S - A.card)) G ∂(gaussMat S) ≤ B := by
  let e : Fin A.card ≃ A := (Fintype.equivFinOfCardEq (Fintype.card_coe A)).symm
  let f := fun i => (e i).val
  have hf : Function.Injective f := Subtype.val_injective.comp e.injective
  let block := fun G : Fin S → Fin S → ℝ => fun i j => G (f i) (f j)
  have hl : MeasurePreserving block (gaussMat S) (DetProof.law A.card S) := DetProof.blockLaw hf
  let W := outWeight (k := A.card) K S
  have hs (G : Fin S → Fin S → ℝ) : (subM K A G).submatrix e e = mat K (block G) := by
    change ((1 : Matrix A A ℝ).submatrix e e - K • Matrix.of (block G)) = _
    rw [submatrix_one_equiv]
  have hd (G : Fin S → Fin S → ℝ) : (subM K A G).det = (mat K (block G)).det := by
    rw [← hs, det_submatrix_equiv_self]
  have hx (G : Fin S → Fin S → ℝ) (i : Fin A.card) : xA K A G (e i) = ((mat K (block G))⁻¹ *ᵥ 1) i := by
    rw [← hs, inv_submatrix_equiv, submatrix_mulVec_equiv]
    rfl
  have hp (G : Fin S → Fin S → ℝ) : (∀ i, 0 < xA K A G i) ↔ ∀ i, 0 < ((mat K (block G))⁻¹ *ᵥ 1) i := by
    simp only [← hx]
    exact (e.forall_congr_left (p := fun i => 0 < xA K A G (e i))).trans (by simp) |>.symm
  have hsum (G : Fin S → Fin S → ℝ) :
      ∑ i, xA K A G i ^ 2 = ∑ i, ((mat K (block G))⁻¹ *ᵥ 1) i ^ 2 := by
    simp only [← hx]
    exact (e.sum_comp fun i => xA K A G i ^ 2).symm
  have hH : Measurable fun G : Fin A.card → Fin A.card → ℝ => H K W (G, 1) :=
    (H_meas K (outWeight_meas K S)).comp (measurable_id.prodMk measurable_const)
  have he (G : Fin S → Fin S → ℝ) :
      Set.indicator {G | (subM K A G).det < 0 ∧ ∀ i, 0 < xA K A G i}
        (fun G => Phi (-(√S / (K * √(∑ i, xA K A G i ^ 2)))) ^ (S - A.card)) G =
      (H K W (block G, 1)).toReal := by
    by_cases hg : (block G, (1 : Fin A.card → ℝ)) ∈ good K
    · rw [indicator_of_mem (show G ∈ {G | (subM K A G).det < 0 ∧ ∀ i, 0 < xA K A G i} from
        ⟨(hd G).trans_lt hg.1, (hp G).mpr hg.2⟩), H, indicator_of_mem hg, hsum]
      exact (ENNReal.toReal_ofReal (pow_nonneg (Phi_pos _).le _)).symm
    · rw [indicator_of_notMem (show G ∉ {G | (subM K A G).det < 0 ∧ ∀ i, 0 < xA K A G i} from
        fun hn => hg ⟨(hd G).symm.trans_lt hn.1, (hp G).mp hn.2⟩), H, indicator_of_notMem hg]
      rfl
  have hfin (G : Fin S → Fin S → ℝ) : H K W (block G, 1) < ⊤ := by
    unfold H
    by_cases hg : (block G, (1 : Fin A.card → ℝ)) ∈ good K
    · rw [indicator_of_mem hg]
      exact ENNReal.ofReal_lt_top
    · rw [indicator_of_notMem hg]
      exact ENNReal.zero_lt_top
  have hHb : Measurable fun G : Fin S → Fin S → ℝ => H K W (block G, 1) := hH.comp hl.measurable
  simp only [he]
  rw [integral_toReal hHb.aemeasurable (Eventually.of_forall hfin),
    hl.lintegral_comp (f := fun G => H K W (G, 1)) hH]
  exact ENNReal.toReal_le_of_le_ofReal hB
    (first_moment hS (Finset.card_pos.mpr hA) hK hδ (outWeight_meas K S)
      (outWeight_cont (Finset.card_pos.mpr hA) hK S) h)

/-- For a single species the determinant given the value is positive, so its negative part vanishes. -/
theorem condDet_one {S : ℕ} {K : ℝ} {x b : Fin 1 → ℝ} (hx : 0 < x 0) (hb : 0 < b 0) : condDet K S x b = 0 := by
  have h (G : Fin 1 → Fin 1 → ℝ) : (condMat K x b (Matrix.of G)).det = b 0 / x 0 := by
    rw [det_fin_one]
    simp only [condMat, proj, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, vecMulVec_apply, Matrix.mul_apply,
      Finset.univ_unique, Finset.sum_singleton, dotProduct, one_apply_eq, smul_eq_mul, Fin.default_eq_zero,
      Fin.isValue]
    field_simp
    ring
  unfold condDet
  simp only [h]
  rw [ENNReal.ofReal_of_nonpos (by have := div_pos hb hx; linarith), lintegral_zero]

/-- The hypotheses of `first_moment` hold with a finite bound: for a single species `psi` vanishes. The event in its conclusion is not
empty for two species, by `support_nonvacuous`. -/
theorem first_moment_nonvacuous : ∀ b : Fin 1 → ℝ, (∀ i, b i ∈ Icc (1 : ℝ) (1 + 1)) →
    psi 1 1 (outWeight 1 1) b ≤ 0 := by
  intro b hb
  have hpos : MeasurableSet {x : Fin 1 → ℝ | ∀ i, 0 < x i} := by
    rw [show {x : Fin 1 → ℝ | ∀ i, 0 < x i} = ⋂ i, {x | 0 < x i} by ext; simp]
    exact MeasurableSet.iInter fun i => measurableSet_lt measurable_const (measurable_pi_apply i)
  have h : psi 1 1 (outWeight 1 1) b = ∫⁻ x in {x : Fin 1 → ℝ | ∀ i, 0 < x i}, 0 :=
    setLIntegral_congr_fun hpos fun x hx => by
      simp only [condDet_one (hx 0) (zero_lt_one.trans_le (hb 0).1), mul_zero]
  rw [h, lintegral_zero]

end

end LVUnique
