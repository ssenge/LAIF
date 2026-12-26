import LVUnique.GaussSplit

/-!
# The joint law of `(1 - K G) x` and the determinant

The mean of a function of `(1 - K G) x` times the negative part of `det (1 - K G)` is an integral over the value `b` of `(1 - K G) x`.
-/

namespace LVUnique

open Matrix MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal

noncomputable section

namespace SplitProof

variable {k S : ℕ} {K : ℝ} {α : Type} [MeasurableSpace α] {x : Fin k → ℝ} {ψ : (Fin k → ℝ) → ℝ≥0∞}

lemma meas_mulVec {f : α → Matrix (Fin k) (Fin k) ℝ} (hf : ∀ i j, Measurable fun a => f a i j)
    {v : α → Fin k → ℝ} (hv : Measurable v) : Measurable fun a => f a *ᵥ v a := by
  refine measurable_pi_iff.mpr fun i => ?_
  simp only [mulVec]
  exact meas_dot (measurable_pi_iff.mpr (hf i)) hv

lemma mat_meas (K : ℝ) (i j : Fin k) :
    Measurable fun G : Fin k → Fin k → ℝ => (1 - K • Matrix.of G) i j := by
  simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul]
  fun_prop

/-- The integrand as a function of the matrix. -/
def valueFun (K : ℝ) (x : Fin k → ℝ) (ψ : (Fin k → ℝ) → ℝ≥0∞) (G : Fin k → Fin k → ℝ) : ℝ≥0∞ :=
  ψ ((1 - K • Matrix.of G) *ᵥ x) * ENNReal.ofReal (-(1 - K • Matrix.of G).det)

lemma valueFun_meas (K : ℝ) (x : Fin k → ℝ) (hψ : Measurable ψ) : Measurable (valueFun K x ψ) :=
  (hψ.comp (meas_mulVec (mat_meas K) measurable_const)).mul (meas_det (mat_meas K)).neg.ennreal_ofReal

/-- The negative part of the determinant with value `b` at `x`. -/
def negPart (K : ℝ) (x b : Fin k → ℝ) (G : Fin k → Fin k → ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (-(condMat K x b (Matrix.of G)).det)

lemma negPart_meas (K : ℝ) (x : Fin k → ℝ) :
    Measurable fun p : (Fin k → Fin k → ℝ) × (Fin k → ℝ) => negPart K x p.2 p.1 := by
  have h := (negDet_meas (k := k) K).comp
    (f := fun p : (Fin k → Fin k → ℝ) × (Fin k → ℝ) => ((x, p.2), p.1)) (by fun_prop)
  simpa only [Function.comp_def, negPart] using h

lemma condDet_eq_negPart (K : ℝ) (S : ℕ) (x b : Fin k → ℝ) :
    condDet K S x b = ∫⁻ G, negPart K x b G ∂DetProof.law k S := by
  unfold condDet negPart
  rfl

lemma valueFun_merge (hx : 0 < x ⬝ᵥ x) (z : (Fin k → Fin k → ℝ) × (Fin k → ℝ)) :
    valueFun K x ψ (merge x z) =
      ψ (x - (K * √(x ⬝ᵥ x)) • z.2) * negPart K x (x - (K * √(x ⬝ᵥ x)) • z.2) z.1 := by
  obtain ⟨G, g⟩ := z
  unfold valueFun negPart
  rw [merge_mulVec hx, merge_condMat hx]

lemma value_step (hS : 0 < S) (hK : 0 < K) (hx : 0 < x ⬝ᵥ x) (hψ : Measurable ψ) :
    ∫⁻ G, valueFun K x ψ G ∂DetProof.law k S =
      ∫⁻ g, ψ (x - (K * √(x ⬝ᵥ x)) • g) * condDet K S x (x - (K * √(x ⬝ᵥ x)) • g)
        ∂Measure.pi fun _ => entry S := by
  have hm : Measurable fun g : Fin k → ℝ => x - (K * √(x ⬝ᵥ x)) • g := (valueLaw hS hK hx).measurable
  have hD : Measurable fun z : (Fin k → Fin k → ℝ) × (Fin k → ℝ) =>
      negPart K x (x - (K * √(x ⬝ᵥ x)) • z.2) z.1 := by
    have h := (negPart_meas K x).comp
      (f := fun z : (Fin k → Fin k → ℝ) × (Fin k → ℝ) => (z.1, x - (K * √(x ⬝ᵥ x)) • z.2))
      (measurable_fst.prodMk (hm.comp measurable_snd))
    simpa only [Function.comp_def] using h
  have hP : Measurable fun z : (Fin k → Fin k → ℝ) × (Fin k → ℝ) => ψ (x - (K * √(x ⬝ᵥ x)) • z.2) :=
    hψ.comp (hm.comp measurable_snd)
  have hPD : Measurable fun z : (Fin k → Fin k → ℝ) × (Fin k → ℝ) =>
      ψ (x - (K * √(x ⬝ᵥ x)) • z.2) * negPart K x (x - (K * √(x ⬝ᵥ x)) • z.2) z.1 := hP.mul hD
  rw [← (splitLaw hx S).lintegral_comp (valueFun_meas K x hψ), lintegral_congr (valueFun_merge hx),
    lintegral_prod_symm' _ hPD]
  refine lintegral_congr fun g => ?_
  have hg : Measurable fun G : Fin k → Fin k → ℝ => negPart K x (x - (K * √(x ⬝ᵥ x)) • g) G := by
    have h := hD.comp (measurable_prodMk_right (y := g))
    simpa only [Function.comp_def] using h
  rw [condDet_eq_negPart]
  dsimp only
  exact lintegral_const_mul (ψ (x - (K * √(x ⬝ᵥ x)) • g)) hg

lemma value_density (hS : 0 < S) (hK : 0 < K) (hx : 0 < x ⬝ᵥ x) {f : (Fin k → ℝ) → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ g, f (x - (K * √(x ⬝ᵥ x)) • g) ∂(Measure.pi fun _ => entry S) = ∫⁻ b, dens K S x b * f b := by
  have hd : Measurable (dens K S x) := by
    have h := (dens_meas (k := k) K S).comp (measurable_prodMk_left (x := x))
    simpa only [Function.comp_def] using h
  rw [(valueLaw hS hK hx).lintegral_comp hf, lintegral_withDensity_eq_lintegral_mul _ hd hf]
  rfl

end SplitProof

open SplitProof in
/-- The joint law of `(1 - K G) x` and the negative part of the determinant. -/
theorem split_value {k S : ℕ} {K : ℝ} (hS : 0 < S) (hK : 0 < K) {x : Fin k → ℝ} (hx : 0 < x ⬝ᵥ x)
    {ψ : (Fin k → ℝ) → ℝ≥0∞} (hψ : Measurable ψ) :
    ∫⁻ G, ψ ((1 - K • Matrix.of G) *ᵥ x) * ENNReal.ofReal (-(1 - K • Matrix.of G).det) ∂DetProof.law k S =
      ∫⁻ b, ψ b * (dens K S x b * condDet K S x b) := by
  have hc : Measurable (condDet K S x) := by
    have h := (condDet_meas (k := k) K S).comp (measurable_prodMk_left (x := x))
    simpa only [Function.comp_def] using h
  refine (value_step hS hK hx hψ).trans ((value_density hS hK hx (hψ.mul hc)).trans ?_)
  refine lintegral_congr fun b => ?_
  exact mul_left_comm _ _ _

end

end LVUnique
