import Mathlib
import CycB
import U12L8_Gamma

/-!
# Lemma 8: Gaussian sums over cosets of the ring of integers of a totally real field

For a totally real number field `F` of degree `N`, `F ⊗ ℝ` is identified with `ℝ^{Hom(F,ℂ)}` through the
real parts of the embeddings, and `tr(x²) = (1/N) Σ_σ x_σ²`.  The ring of integers `O` is a discrete subgroup
whose nonzero elements satisfy `tr(z²) ≥ 1` (arithmetic-geometric mean inequality and `|Nm z| ≥ 1`).  Hence
every coset `w0 + O` is `1`-separated for the norm `tr(x²)^{1/2}`, and the packing estimate gives
`Σ_{x ∈ w0 + O} exp(-π tr(x²)/s²) ≤ e^{π/(4s²)} (√2 s)^N / V(½) ≤ e^{π/(4s²)} (1.6 s (N/2+1)^{1/2})^N`.
-/

open Real MeasureTheory Metric NumberField

namespace U12L8

variable (F : Type*) [Field F] [NumberField F]

/-- `tr(x²) = (1/N) Σ_σ x_σ²` for `x ∈ F ⊗ ℝ = ℝ^{Hom(F,ℂ)}`. -/
noncomputable def trSq (x : (F →+* ℂ) → ℝ) : ℝ :=
  (1 / (Module.finrank ℚ F : ℝ)) * ∑ σ, x σ ^ 2

/-- Coordinates of an element of `F` in `F ⊗ ℝ = ℝ^{Hom(F,ℂ)}` (real parts of the embeddings; the embeddings
are real when `F` is totally real). -/
noncomputable def emb (a : F) : (F →+* ℂ) → ℝ := fun σ => (σ a).re

/-- The volume of the ball of radius `½` in a Euclidean space of dimension `N`:
`V(½) = (1/2)^N √π^N / Γ(N/2+1)`. -/
noncomputable def halfBallVol (N : ℕ) : ℝ :=
  (1 / 2) ^ N * (Real.sqrt π ^ N / Real.Gamma ((N : ℝ) / 2 + 1))

variable {F}

/-- The product of the absolute values of the embeddings is the absolute norm. -/
theorem prod_abs_embeddings (z : F) :
    ∏ σ : F →+* ℂ, ‖σ z‖ = |Algebra.norm ℚ z| := by
  classical
  have h := congr(‖$(Algebra.norm_eq_prod_embeddings ℚ ℂ z)‖)
  rw [norm_prod] at h
  calc ∏ σ : F →+* ℂ, ‖σ z‖ = ∏ f : F →ₐ[ℚ] ℂ, ‖f z‖ :=
        Fintype.prod_equiv (RingHom.equivRatAlgHom F ℂ) _ _ (fun _ => by simp [RingHom.equivRatAlgHom_apply])
    _ = ‖algebraMap ℚ ℂ (Algebra.norm ℚ z)‖ := h.symm
    _ = _ := by
      rw [eq_ratCast, Rat.cast_abs, ← Real.norm_eq_abs, ← Complex.norm_real, Complex.ofReal_ratCast]

/-- For a nonzero algebraic integer the product of the absolute values of its embeddings is `≥ 1`. -/
theorem one_le_prod_abs_embeddings {z : 𝓞 F} (hz : z ≠ 0) :
    1 ≤ ∏ σ : F →+* ℂ, ‖σ (z : F)‖ := by
  rw [prod_abs_embeddings, ← Algebra.coe_norm_int, ← Int.cast_one, ← Int.cast_abs, Rat.cast_intCast,
    Int.cast_le]
  exact Int.one_le_abs (Algebra.norm_ne_zero_iff.mpr hz)

variable [IsTotallyReal F]

/-- For a totally real field the embeddings are real, so `‖σ z‖ = |Re σ z|`. -/
theorem norm_embedding_eq_abs_re (σ : F →+* ℂ) (z : F) : ‖σ z‖ = |(σ z).re| := by
  have hr := ComplexEmbedding.isReal_iff.mp (IsTotallyReal.complexEmbedding_isReal σ)
  have h : (σ z).im = 0 := by
    have := congrArg (fun f => f z) hr
    simp only [ComplexEmbedding.conjugate_coe_eq] at this
    exact Complex.conj_eq_iff_im.mp this
  rw [Complex.norm_def, Complex.normSq_apply, h]
  simp [Real.sqrt_mul_self_eq_abs]

/-- For a nonzero algebraic integer `z`, `tr(z²) ≥ 1`. -/
theorem one_le_trSq {z : 𝓞 F} (hz : z ≠ 0) : 1 ≤ trSq F (emb F (z : F)) := by
  have hN : 0 < Module.finrank ℚ F := Module.finrank_pos
  have hcard : Fintype.card (F →+* ℂ) = Module.finrank ℚ F := NumberField.Embeddings.card F ℂ
  let e : (F →+* ℂ) ≃ Fin (Module.finrank ℚ F) := (Fintype.equivFinOfCardEq hcard)
  have hprod := one_le_prod_abs_embeddings hz
  have key := CycB.amgm_trace hN (fun i => emb F (z : F) (e.symm i)) (by
    have : ∏ i, |emb F (z : F) (e.symm i)| = ∏ σ : F →+* ℂ, ‖σ (z : F)‖ := by
      rw [Equiv.prod_comp e.symm (fun σ => |emb F (z : F) σ|)]
      exact Finset.prod_congr rfl (fun σ _ => (norm_embedding_eq_abs_re σ _).symm)
    rw [this]; exact hprod)
  unfold trSq
  rw [← Equiv.sum_comp e.symm] 
  simpa using key

/-- The isometric copy of the coset `w0 + O` in the Euclidean space `ℝ^{Hom(F,ℂ)}`: coordinates divided by `√N`
so that the Euclidean norm squared is `tr(x²)`. -/
noncomputable def cosetPt (w0 : (F →+* ℂ) → ℝ) (a : 𝓞 F) : EuclideanSpace ℝ (F →+* ℂ) :=
  WithLp.toLp 2 (fun σ => (w0 σ + emb F (a : F) σ) / Real.sqrt (Module.finrank ℚ F : ℝ))

theorem norm_sq_cosetPt (w0 : (F →+* ℂ) → ℝ) (a b : 𝓞 F) :
    ‖cosetPt w0 a - cosetPt w0 b‖ ^ 2 = trSq F (emb F ((a - b : 𝓞 F) : F)) := by
  have hN : (0 : ℝ) < Module.finrank ℚ F := by exact_mod_cast Module.finrank_pos
  rw [EuclideanSpace.norm_sq_eq]
  unfold trSq
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun σ _ => ?_
  simp only [cosetPt, emb, PiLp.sub_apply, Real.norm_eq_abs, sq_abs, map_sub,
    Complex.sub_re]
  rw [← sub_div, div_pow, Real.sq_sqrt hN.le]
  field_simp
  ring

theorem norm_sq_cosetPt_self (w0 : (F →+* ℂ) → ℝ) (a : 𝓞 F) :
    ‖cosetPt w0 a‖ ^ 2 = trSq F (fun σ => w0 σ + emb F (a : F) σ) := by
  have hN : (0 : ℝ) < Module.finrank ℚ F := by exact_mod_cast Module.finrank_pos
  rw [EuclideanSpace.norm_sq_eq]
  unfold trSq
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun σ _ => ?_
  simp only [cosetPt, Real.norm_eq_abs, sq_abs]
  rw [div_pow, Real.sq_sqrt hN.le]
  field_simp

theorem cosetPt_sep (w0 : (F →+* ℂ) → ℝ) {a b : 𝓞 F} (hab : a ≠ b) :
    1 ≤ ‖cosetPt w0 a - cosetPt w0 b‖ := by
  have h := one_le_trSq (sub_ne_zero.mpr hab)
  rw [← norm_sq_cosetPt] at h
  exact one_le_sq_iff_one_le_abs _ |>.mp h |>.trans_eq (abs_of_nonneg (norm_nonneg _))

theorem cosetPt_injective (w0 : (F →+* ℂ) → ℝ) : Function.Injective (cosetPt w0) := by
  intro a b hab
  by_contra h
  have := cosetPt_sep w0 h
  rw [hab, sub_self, norm_zero] at this
  exact absurd this (by norm_num)

/-- **Lemma 8 (Gaussian sums over cosets).** Let `F` be a totally real number field of degree `N`, `O` its ring
of integers, `tr(x²) = (1/N) Σ_σ x_σ²`, `w0 ∈ F ⊗ ℝ = ℝ^{Hom(F,ℂ)}` and `s > 0`.  Then
`Σ_{x ∈ w0 + O} exp(-π tr(x²)/s²) ≤ e^{π/(4s²)} (√2 s)^N / V(½) ≤ e^{π/(4s²)} (1.6 s (N/2+1)^{1/2})^N`,
where `V(½) = (1/2)^N √π^N / Γ(N/2+1)` is the volume of the ball of radius `½` for `tr`. -/
theorem lemma8_coset (w0 : (F →+* ℂ) → ℝ) (s : ℝ) (hs : 0 < s) :
    ∑' a : 𝓞 F, Real.exp (-π * trSq F (fun σ => w0 σ + emb F (a : F) σ) / s ^ 2) ≤
        Real.exp (π / (4 * s ^ 2)) * (Real.sqrt 2 * s) ^ (Module.finrank ℚ F) /
          halfBallVol (Module.finrank ℚ F) ∧
      Real.exp (π / (4 * s ^ 2)) * (Real.sqrt 2 * s) ^ (Module.finrank ℚ F) /
          halfBallVol (Module.finrank ℚ F) ≤
        Real.exp (π / (4 * s ^ 2)) *
          (1.6 * s * Real.sqrt ((Module.finrank ℚ F : ℝ) / 2 + 1)) ^ (Module.finrank ℚ F) := by
  have hdim : Module.finrank ℝ (EuclideanSpace ℝ (F →+* ℂ)) = Module.finrank ℚ F := by
    rw [finrank_euclideanSpace, Fintype.card_eq_nat_card, ← Fintype.card_eq_nat_card,
      NumberField.Embeddings.card F ℂ]
  set S : Set (EuclideanSpace ℝ (F →+* ℂ)) := Set.range (cosetPt w0) with hS
  have hsep : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → 1 ≤ ‖x - y‖ := by
    rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩ hne
    exact cosetPt_sep w0 (fun h => hne (by rw [h]))
  have hsum : ∑' a : 𝓞 F, Real.exp (-π * trSq F (fun σ => w0 σ + emb F (a : F) σ) / s ^ 2) =
      ∑' x : S, Real.exp (-π * ‖(x : EuclideanSpace ℝ (F →+* ℂ))‖ ^ 2 / s ^ 2) := by
    rw [← (Equiv.ofInjective (cosetPt w0) (cosetPt_injective w0)).tsum_eq]
    refine tsum_congr fun a => ?_
    simp [Equiv.ofInjective_apply, norm_sq_cosetPt_self]
  have hL := CycB.lemma8 (V := EuclideanSpace ℝ (F →+* ℂ)) (fun x hx => gamma_upper x hx) S hsep s hs
  rw [hsum]
  have hvol := CycB.volume_half_ball (V := EuclideanSpace ℝ (F →+* ℂ))
  rw [hdim] at hL hvol
  have hv : halfBallVol (Module.finrank ℚ F) = (volume (ball (0 : EuclideanSpace ℝ (F →+* ℂ)) (1 / 2))).toReal := by
    rw [hvol]; rfl
  rw [hv]
  exact hL

theorem halfBallVol_pos (N : ℕ) : 0 < halfBallVol N := by
  unfold halfBallVol
  have : 0 < Real.Gamma ((N : ℝ) / 2 + 1) := Real.Gamma_pos_of_pos (by positivity)
  have := Real.sqrt_pos.mpr Real.pi_pos
  positivity

/-- Non-vacuity: for `F = ℚ` (totally real, `N = 1`), `w0 = 0` and `s = 1` all hypotheses hold and the
conclusion of `lemma8_coset` is available. -/
theorem lemma8_coset_instance :
    ∑' a : 𝓞 ℚ, Real.exp (-π * trSq ℚ (fun σ => (fun _ : ℚ →+* ℂ => (0 : ℝ)) σ + emb ℚ (a : ℚ) σ) / 1 ^ 2) ≤
        Real.exp (π / (4 * 1 ^ 2)) * (Real.sqrt 2 * 1) ^ (Module.finrank ℚ ℚ) /
          halfBallVol (Module.finrank ℚ ℚ) :=
  (lemma8_coset (F := ℚ) (fun _ => 0) 1 one_pos).1

/-- Non-vacuity: the hypothesis `0 < s` cannot be dropped.  For `F = ℚ` and `s = -1` the left side is
nonnegative while the right side is negative. -/
theorem lemma8_coset_needs_pos_s :
    ¬ (∑' a : 𝓞 ℚ, Real.exp (-π * trSq ℚ (fun σ => (fun _ : ℚ →+* ℂ => (0 : ℝ)) σ + emb ℚ (a : ℚ) σ) / (-1) ^ 2) ≤
        Real.exp (π / (4 * (-1) ^ 2)) * (Real.sqrt 2 * (-1)) ^ (Module.finrank ℚ ℚ) /
          halfBallVol (Module.finrank ℚ ℚ)) := by
  intro h
  have h0 : 0 ≤ ∑' a : 𝓞 ℚ, Real.exp (-π * trSq ℚ (fun σ => (fun _ : ℚ →+* ℂ => (0 : ℝ)) σ + emb ℚ (a : ℚ) σ) / (-1) ^ 2) :=
    tsum_nonneg fun _ => (Real.exp_pos _).le
  have hneg : Real.exp (π / (4 * (-1) ^ 2)) * (Real.sqrt 2 * (-1)) ^ (Module.finrank ℚ ℚ) /
      halfBallVol (Module.finrank ℚ ℚ) < 0 := by
    rw [Module.finrank_self, pow_one]
    have := halfBallVol_pos 1
    have h2 : 0 < Real.sqrt 2 := by positivity
    have h3 := Real.exp_pos (π / (4 * (-1) ^ 2))
    apply div_neg_of_neg_of_pos _ this
    nlinarith
  linarith

end U12L8
