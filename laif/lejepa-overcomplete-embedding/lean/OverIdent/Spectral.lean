import Mathlib

/-!
# Whitened encoders in a normal world with nuisance coordinates

Setting: `x ∼ N(0, I_d)` and `x' = R x + (I - R²)^{1/2} η` with `R = diag(ρ₁, …, ρ_d)`, `0 ≤ ρᵢ < 1`.
* Hermite polynomials under the standard normal law: integration by parts, orthogonality, the noise average, and
  completeness of the products of Hermite polynomials in `L²(N(0, I_d))` (`hermite_complete`, `hermiteBasis`);
* the variational characterization of the sum of the largest eigenvalues (`ky_fan_op`, `ky_fan_eq_iff`,
  `ky_fan_eq_iff_span`);
* the noise operator (`noiseOp_inner`, `noiseOp_isSelfAdjoint`, `noiseOp_eigen`);
* whitened encoders (`whitened_lower`, `whitened_eq_iff`, `whitened_eq_iff_span`, `linear_optimal`,
  `identifiable_iff`, `corollary6`).
-/

open MeasureTheory ProbabilityTheory Real Polynomial
open scoped ENNReal NNReal RealInnerProductSpace

namespace OverIdent

/-- The standard normal law on `ℝ`. -/
noncomputable abbrev g1 : Measure ℝ := gaussianReal 0 1

/-- The standard normal law `N(0, I_d)`. -/
noncomputable abbrev gd (d : ℕ) : Measure (Fin d → ℝ) := Measure.pi fun _ => g1

/-- The Hermite polynomial `He_n` with real coefficients. -/
noncomputable def He (n : ℕ) : ℝ[X] := (hermite n).map (Int.castRingHom ℝ)

lemma He_zero : He 0 = 1 := by simp [He]

lemma He_one : He 1 = X := by simp [He, hermite_one]

lemma He_succ (n : ℕ) : He (n + 1) = X * He n - derivative (He n) := by
  simp [He, hermite_succ, derivative_map]

lemma He_two : He 2 = X ^ 2 - 1 := by
  rw [He_succ, He_one, derivative_X]; ring

lemma derivative_He (n : ℕ) : derivative (He n) = (n : ℝ[X]) * He (n - 1) := by
  induction n with
  | zero => simp [He_zero]
  | succ n ih =>
    rw [He_succ, derivative_sub, derivative_mul, derivative_X, ih, derivative_mul, derivative_natCast]
    rcases n with _ | m
    · simp [He_zero]
    · simp only [Nat.add_sub_cancel]
      rw [He_succ m]; push_cast; ring

lemma memLp_pow_g1 (n : ℕ) (p : ℝ≥0) : MemLp (fun x : ℝ => x ^ n) p g1 := by
  rcases eq_or_ne n 0 with rfl | hn
  · simpa using memLp_const (1 : ℝ)
  have h : MemLp (id : ℝ → ℝ) ((p * n : ℝ≥0)) g1 := memLp_id_gaussianReal _
  have h' := h.norm_rpow_div (n : ℝ≥0∞)
  have e : ((p * n : ℝ≥0) : ℝ≥0∞) / (n : ℝ≥0∞) = p := by
    push_cast
    exact ENNReal.mul_div_cancel_right (by exact_mod_cast hn) (by simp)
  rw [e] at h'
  refine h'.mono (by fun_prop) (Filter.Eventually.of_forall fun x => ?_)
  simp

lemma memLp_poly (q : ℝ[X]) (p : ℝ≥0) : MemLp (fun x => q.eval x) p g1 := by
  induction q using Polynomial.induction_on' with
  | add a b ha hb => simp only [eval_add]; exact ha.add hb
  | monomial n a => simp only [eval_monomial]; exact (memLp_pow_g1 n p).const_mul a

lemma integrable_poly (q : ℝ[X]) : Integrable (fun x => q.eval x) g1 :=
  memLp_one_iff_integrable.1 (memLp_poly q 1)

lemma integrable_g1_iff (f : ℝ → ℝ) : Integrable f g1 ↔ Integrable (fun x => gaussianPDFReal 0 1 x * f x) := by
  rw [g1, gaussianReal_of_var_ne_zero 0 one_ne_zero,
    integrable_withDensity_iff_integrable_smul' (measurable_gaussianPDF 0 1)
      (Filter.Eventually.of_forall fun _ => gaussianPDF_lt_top)]
  simp [toReal_gaussianPDF]

/-- Gaussian integration by parts: `E q'(b) = E b q(b)`. -/
lemma stein (q : ℝ[X]) : ∫ x, (derivative q).eval x ∂g1 = ∫ x, (X * q).eval x ∂g1 := by
  have key : ∫ x, gaussianPDFReal 0 1 x * (derivative q - X * q).eval x = 0 := by
    refine integral_eq_zero_of_hasDerivAt_of_integrable
      (f := fun x => gaussianPDFReal 0 1 x * q.eval x) (fun x => ?_) ?_ ?_
    · have hd : HasDerivAt (gaussianPDFReal 0 1) (-x * gaussianPDFReal 0 1 x) x := by
        have h1 : HasDerivAt (fun y : ℝ => -(y - 0) ^ 2 / (2 * ((1 : ℝ≥0) : ℝ))) (-x) x := by
          have := (((hasDerivAt_id x).sub_const 0).pow 2).neg.div_const (2 * ((1 : ℝ≥0) : ℝ))
          refine this.congr_deriv ?_
          simp; ring
        have h2 := h1.exp.const_mul (√(2 * π * ((1 : ℝ≥0) : ℝ)))⁻¹
        rw [gaussianPDFReal_def]
        refine h2.congr_deriv ?_
        ring
      refine (hd.mul (q.hasDerivAt x)).congr_deriv ?_
      simp; ring
    · exact (integrable_g1_iff _).1 (integrable_poly _)
    · exact (integrable_g1_iff _).1 (integrable_poly _)
  have h2 : ∫ x, (derivative q - X * q).eval x ∂g1 = 0 := by
    rw [g1, integral_gaussianReal_eq_integral_smul one_ne_zero]; simpa using key
  simp only [eval_sub] at h2
  rw [integral_sub (integrable_poly _) (integrable_poly _)] at h2
  linarith

lemma integral_He_succ_mul (n : ℕ) (q : ℝ[X]) :
    ∫ x, (He (n + 1) * q).eval x ∂g1 = ∫ x, (He n * derivative q).eval x ∂g1 := by
  have h : He (n + 1) * q = X * (He n * q) - derivative (He n * q) + He n * derivative q := by
    rw [He_succ, derivative_mul]; ring
  rw [h]
  simp only [eval_add, eval_sub]
  rw [integral_add, integral_sub, stein, sub_self, zero_add]
  · exact integrable_poly _
  · exact integrable_poly _
  · exact (integrable_poly _).sub (integrable_poly _)
  · exact integrable_poly _

/-- Orthogonality: `E He_n He_m = n!` if `n = m` and `0` otherwise. -/
lemma integral_He_mul (n m : ℕ) :
    ∫ x, (He n).eval x * (He m).eval x ∂g1 = if n = m then (n.factorial : ℝ) else 0 := by
  induction n generalizing m with
  | zero =>
    cases m with
    | zero => simp [He_zero]
    | succ m =>
      have := integral_He_succ_mul m 1
      simp only [mul_one, derivative_one, mul_zero, eval_zero, integral_zero] at this
      simp [He_zero, this]
  | succ n ih =>
    have h := integral_He_succ_mul n (He m)
    simp only [eval_mul] at h
    rw [h, derivative_He]
    cases m with
    | zero => simp
    | succ m =>
      simp only [Nat.add_sub_cancel]
      simp only [eval_mul, eval_natCast]
      simp_rw [mul_left_comm]
      rw [integral_const_mul, ih]
      by_cases hnm : n = m
      · subst hnm; simp [Nat.factorial_succ]
      · simp [hnm]

/-- The noise average of `He_n` is `ρ^n He_n`. -/
lemma mehler {ρ σ : ℝ} (h : ρ ^ 2 + σ ^ 2 = 1) (x : ℝ) (n : ℕ) :
    ∫ b, (He n).eval (ρ * x + σ * b) ∂g1 = ρ ^ n * (He n).eval x := by
  set ℓ : ℝ[X] := C (ρ * x) + C σ * X with hℓ
  have hc : ∀ (q : ℝ[X]) (b : ℝ), q.eval (ρ * x + σ * b) = (q.comp ℓ).eval b := by
    intro q b; simp [hℓ, eval_comp]
  have hint : ∀ q : ℝ[X], Integrable (fun b => q.eval (ρ * x + σ * b)) g1 := by
    intro q; simp_rw [hc]; exact integrable_poly _
  have hst : ∀ q : ℝ[X], ∫ b, b * q.eval (ρ * x + σ * b) ∂g1
      = σ * ∫ b, (derivative q).eval (ρ * x + σ * b) ∂g1 := by
    intro q
    have := stein (q.comp ℓ)
    simp only [derivative_comp, eval_mul, eval_X] at this
    simp_rw [← hc] at this
    have hd : ∀ b : ℝ, (derivative ℓ).eval b = σ := by intro b; simp [hℓ]
    simp only [hd] at this
    rw [← this, integral_const_mul]
  have rec_ : ∀ n : ℕ, ∫ b, (He (n + 1)).eval (ρ * x + σ * b) ∂g1
      = ρ * x * (∫ b, (He n).eval (ρ * x + σ * b) ∂g1)
        - ρ ^ 2 * n * ∫ b, (He (n - 1)).eval (ρ * x + σ * b) ∂g1 := by
    intro n
    have e : ∀ b : ℝ, (He (n + 1)).eval (ρ * x + σ * b)
        = ρ * x * (He n).eval (ρ * x + σ * b) + σ * (b * (He n).eval (ρ * x + σ * b))
          - (derivative (He n)).eval (ρ * x + σ * b) := by
      intro b; rw [He_succ, eval_sub, eval_mul, eval_X]; ring
    have i1 : Integrable (fun b => ρ * x * (He n).eval (ρ * x + σ * b)) g1 := (hint _).const_mul _
    have i2 : Integrable (fun b => σ * (b * (He n).eval (ρ * x + σ * b))) g1 := by
      have : Integrable (fun b => ((X * (He n).comp ℓ)).eval b) g1 := integrable_poly _
      simp only [eval_mul, eval_X, ← hc] at this
      exact this.const_mul _
    have i12 : Integrable (fun b => ρ * x * (He n).eval (ρ * x + σ * b)
        + σ * (b * (He n).eval (ρ * x + σ * b))) g1 := i1.add i2
    simp_rw [e]
    rw [integral_sub i12 (hint _), integral_add i1 i2, integral_const_mul, integral_const_mul, hst,
      derivative_He]
    simp only [eval_mul, eval_natCast]
    rw [integral_const_mul]
    have hs : σ ^ 2 = 1 - ρ ^ 2 := by linarith
    linear_combination ((n : ℝ) * ∫ b, (He (n - 1)).eval (ρ * x + σ * b) ∂g1) * hs
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 => simp [He_zero]
    | 1 =>
      rw [rec_ 0]; simp [He_zero, He_one]
    | m + 2 =>
      rw [rec_ (m + 1), ih (m + 1) (by omega), Nat.add_sub_cancel, ih m (by omega), He_succ (m + 1),
        derivative_He, Nat.add_sub_cancel]
      simp only [eval_sub, eval_mul, eval_X, eval_natCast]
      ring

/-! ### Products of Hermite polynomials -/

variable {d : ℕ}

/-- The normalized product `∏ᵢ He_{kᵢ}(xᵢ) / √(kᵢ!)`. -/
noncomputable def Phi (k : Fin d → ℕ) (x : Fin d → ℝ) : ℝ :=
  ∏ i, (He (k i)).eval (x i) / √((k i).factorial)

lemma measurable_Phi (k : Fin d → ℕ) : Measurable (Phi k) := by
  unfold Phi; fun_prop

lemma integral_Phi_mul (k l : Fin d → ℕ) :
    ∫ x, Phi k x * Phi l x ∂(gd d) = if k = l then 1 else 0 := by
  unfold Phi
  simp_rw [← Finset.prod_mul_distrib]
  rw [integral_fintype_prod_eq_prod (𝕜 := ℝ) (μ := fun _ : Fin d => g1)
    (fun i (t : ℝ) => (He (k i)).eval t / √((k i).factorial) * ((He (l i)).eval t / √((l i).factorial)))]
  have h1 : ∀ i, ∫ t, (He (k i)).eval t / √((k i).factorial) * ((He (l i)).eval t / √((l i).factorial)) ∂g1
      = if k i = l i then 1 else 0 := by
    intro i
    simp_rw [div_mul_div_comm]
    rw [integral_div, integral_He_mul]
    split_ifs with h
    · rw [h, Real.mul_self_sqrt (by positivity), div_self (by positivity)]
    · simp
  simp_rw [h1]
  split_ifs with h
  · subst h; simp
  · obtain ⟨i, hi⟩ := Function.ne_iff.1 h
    exact Finset.prod_eq_zero (Finset.mem_univ i) (ite_eq_right hi)

lemma memLp_Phi (k : Fin d → ℕ) : MemLp (Phi k) 2 (gd d) := by
  rw [memLp_two_iff_integrable_sq (measurable_Phi k).aestronglyMeasurable]
  have : (fun x => Phi k x ^ 2) = fun x => ∏ i, ((He (k i)).eval (x i) / √((k i).factorial)) ^ 2 := by
    funext x; simp [Phi, Finset.prod_pow]
  rw [this]
  refine Integrable.fintype_prod (f := fun i (t : ℝ) => ((He (k i)).eval t / √((k i).factorial)) ^ 2)
    fun i => ?_
  have := integrable_poly ((He (k i)) ^ 2)
  simp only [eval_pow] at this
  simp_rw [div_pow]
  exact this.div_const _

/-! ### Completeness -/

lemma X_pow_mem_span (m : ℕ) : (X : ℝ[X]) ^ m ∈ Submodule.span ℝ (Set.range He) := by
  have hX : ∀ q ∈ Submodule.span ℝ (Set.range He), X * q ∈ Submodule.span ℝ (Set.range He) := by
    intro q hq
    induction hq using Submodule.span_induction with
    | mem q hq =>
      obtain ⟨n, rfl⟩ := hq
      have e : X * He n = He (n + 1) + (n : ℝ) • He (n - 1) := by
        rw [He_succ, derivative_He, smul_eq_C_mul, map_natCast]; ring
      rw [e]
      exact add_mem (Submodule.subset_span ⟨_, rfl⟩)
        (Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, rfl⟩))
    | zero => simp
    | add a b _ _ ha hb => rw [mul_add]; exact add_mem ha hb
    | smul c a _ ha => rw [mul_smul_comm]; exact Submodule.smul_mem _ _ ha
  induction m with
  | zero => rw [pow_zero, ← He_zero]; exact Submodule.subset_span ⟨0, rfl⟩
  | succ m ih => rw [pow_succ']; exact hX _ ih

/-- The product of the noncentred factors is square integrable. -/
lemma memLp_prod_poly (q : Fin d → ℝ[X]) : MemLp (fun x => ∏ i, (q i).eval (x i)) 2 (gd d) := by
  rw [memLp_two_iff_integrable_sq (Continuous.aestronglyMeasurable (by fun_prop))]
  simp_rw [← Finset.prod_pow]
  refine Integrable.fintype_prod (f := fun i (t : ℝ) => ((q i).eval t) ^ 2) fun i => ?_
  have := integrable_poly (q i ^ 2)
  simp only [eval_pow] at this
  exact this

/-- The products of Hermite polynomials are complete in `L²(N(0, I_d))`. -/
theorem hermite_complete {f : (Fin d → ℝ) → ℝ} (hf : MemLp f 2 (gd d))
    (h0 : ∀ k : Fin d → ℕ, ∫ x, f x * Phi k x ∂(gd d) = 0) : f =ᵐ[gd d] 0 := by
  have hI : ∀ g : (Fin d → ℝ) → ℝ, MemLp g 2 (gd d) → Integrable (fun x => f x * g x) (gd d) :=
    fun g hg => hf.integrable_mul hg
  have hHe : ∀ k : Fin d → ℕ, ∫ x, f x * ∏ i, (He (k i)).eval (x i) ∂(gd d) = 0 := by
    intro k
    have e : ∀ x : Fin d → ℝ, f x * ∏ i, (He (k i)).eval (x i)
        = (∏ i, √((k i).factorial)) * (f x * Phi k x) := by
      intro x
      have hne : (∏ i, √((k i).factorial : ℝ)) ≠ 0 :=
        Finset.prod_ne_zero_iff.2 fun i _ => by positivity
      rw [Phi, Finset.prod_div_distrib]; field_simp
    simp_rw [e]
    rw [integral_const_mul, h0, mul_zero]
  have hmono : ∀ m : Fin d → ℕ, ∫ x, f x * ∏ i, x i ^ m i ∂(gd d) = 0 := by
    intro m
    have hc : ∀ i, ∃ c : ℕ →₀ ℝ, (X : ℝ[X]) ^ (m i) = ∑ j ∈ c.support, c j • He j := by
      intro i
      obtain ⟨c, hc⟩ := Finsupp.mem_span_range_iff_exists_finsupp.1 (X_pow_mem_span (m i))
      exact ⟨c, hc.symm⟩
    choose c hc using hc
    have e : ∀ x : Fin d → ℝ, f x * ∏ i, x i ^ m i
        = ∑ k ∈ Fintype.piFinset fun i => (c i).support,
            (∏ i, c i (k i)) * (f x * ∏ i, (He (k i)).eval (x i)) := by
      intro x
      have h1 : ∀ i, x i ^ m i = ∑ j ∈ (c i).support, c i j * (He j).eval (x i) := by
        intro i
        have := congrArg (Polynomial.eval (x i)) (hc i)
        simpa [eval_finsetSum, eval_smul] using this
      simp_rw [h1]
      rw [Finset.prod_univ_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Finset.prod_mul_distrib]; ring
    simp_rw [e]
    rw [integral_finsetSum]
    · exact Finset.sum_eq_zero fun k _ => by rw [integral_const_mul, hHe, mul_zero]
    · exact fun k _ => (hI _ (memLp_prod_poly fun i => He (k i))).const_mul _
  have hmonoI : ∀ m : Fin d → ℕ, Integrable (fun x => f x * ∏ i, x i ^ m i) (gd d) := by
    intro m
    have := hI _ (memLp_prod_poly fun i => (X : ℝ[X]) ^ m i)
    simpa only [eval_pow, eval_X] using this
  have hpow : ∀ (t : Fin d → ℝ) (n : ℕ), Integrable (fun x => f x * (∑ i, t i * x i) ^ n) (gd d)
      ∧ ∫ x, f x * (∑ i, t i * x i) ^ n ∂(gd d) = 0 := by
    intro t n
    have e : ∀ x : Fin d → ℝ, f x * (∑ i, t i * x i) ^ n
        = ∑ p : Fin n → Fin d, (∏ j, t (p j)) *
            (f x * ∏ i, x i ^ (Finset.univ.filter fun j => p j = i).card) := by
      intro x
      rw [Fintype.sum_pow, Finset.mul_sum]
      refine Finset.sum_congr rfl fun p _ => ?_
      have : ∏ j, x (p j) = ∏ i, x i ^ (Finset.univ.filter fun j => p j = i).card := by
        rw [← Finset.prod_fiberwise' Finset.univ p x]
        simp
      rw [Finset.prod_mul_distrib, this]; ring
    simp_rw [e]
    refine ⟨integrable_finsetSum _ fun p _ => (hmonoI _).const_mul _, ?_⟩
    rw [integral_finsetSum _ fun p _ => (hmonoI _).const_mul _]
    exact Finset.sum_eq_zero fun p _ => by rw [integral_const_mul, hmono, mul_zero]
  have hexp : ∀ t : Fin d → ℝ, MemLp (fun x => Real.exp (∑ i, t i * x i)) 2 (gd d) := by
    intro t
    rw [memLp_two_iff_integrable_sq (Continuous.aestronglyMeasurable (by fun_prop))]
    have e : (fun x : Fin d → ℝ => Real.exp (∑ i, t i * x i) ^ 2)
        = fun x => ∏ i, Real.exp (2 * t i * x i) := by
      funext x
      rw [← Real.exp_nat_mul, Finset.mul_sum, Real.exp_sum]
      exact Finset.prod_congr rfl fun i _ => by push_cast; ring_nf
    rw [e]
    exact Integrable.fintype_prod (f := fun i (s : ℝ) => Real.exp (2 * t i * s))
      fun i => integrable_exp_mul_gaussianReal _
  have hfi : Integrable f (gd d) := hf.integrable one_le_two
  have hchar : ∀ t : Fin d → ℝ,
      ∫ x, (f x : ℂ) * Complex.exp ((∑ i, t i * x i : ℝ) * Complex.I) ∂(gd d) = 0 := by
    intro t
    set s : (Fin d → ℝ) → ℝ := fun x => ∑ i, t i * x i with hs
    have hsm : Measurable s := by fun_prop
    have hbound : Integrable (fun x => |f x| * Real.exp |s x|) (gd d) := by
      have h1 : Integrable (fun x => |f x| * (Real.exp (s x) + Real.exp (∑ i, (-t i) * x i))) (gd d) :=
        hf.abs.integrable_mul ((hexp t).add (hexp fun i => -t i))
      refine h1.mono' (hfi.aestronglyMeasurable.norm.mul (by fun_prop)) (Filter.Eventually.of_forall fun x => ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
      have : ∑ i, (-t i) * x i = -s x := by simp [hs, Finset.sum_neg_distrib]
      rw [this]; exact Real.exp_abs_le _
    have hsum : HasSum (fun n : ℕ => ∫ x, (f x : ℂ) * (((s x : ℂ) * Complex.I) ^ n / n.factorial) ∂(gd d))
        (∫ x, (f x : ℂ) * Complex.exp ((s x : ℂ) * Complex.I) ∂(gd d)) := by
      refine hasSum_integral_of_dominated_convergence (fun n x => |f x| * (|s x| ^ n / n.factorial))
        (fun n => ?_) (fun n => ?_) ?_ ?_ ?_
      · exact (Complex.continuous_ofReal.comp_aestronglyMeasurable hfi.aestronglyMeasurable).mul
          (Continuous.aestronglyMeasurable (by fun_prop))
      · refine Filter.Eventually.of_forall fun x => le_of_eq ?_
        simp
      · exact Filter.Eventually.of_forall fun x => (Real.summable_pow_div_factorial _).mul_left _
      · have e : (fun x => ∑' n : ℕ, |f x| * (|s x| ^ n / n.factorial)) = fun x => |f x| * Real.exp |s x| := by
          funext x
          rw [tsum_mul_left, Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]
        rw [e]; exact hbound
      · refine Filter.Eventually.of_forall fun x => ?_
        refine HasSum.mul_left _ ?_
        rw [Complex.exp_eq_exp_ℂ]
        exact NormedSpace.expSeries_div_hasSum_exp _
    have hz : ∀ n : ℕ, ∫ x, (f x : ℂ) * (((s x : ℂ) * Complex.I) ^ n / n.factorial) ∂(gd d) = 0 := by
      intro n
      have e : ∀ x, (f x : ℂ) * (((s x : ℂ) * Complex.I) ^ n / n.factorial)
          = (Complex.I ^ n / n.factorial) * ((f x * s x ^ n : ℝ) : ℂ) := by
        intro x; push_cast; ring
      simp_rw [e]
      rw [integral_const_mul, integral_complex_ofReal, (hpow t n).2]; simp
    simp_rw [hz] at hsum
    exact hsum.unique hasSum_zero
  set μp := (gd d).withDensity fun x => ENNReal.ofReal (f x) with hμp
  set μm := (gd d).withDensity fun x => ENNReal.ofReal (-f x) with hμm
  have : IsFiniteMeasure μp := isFiniteMeasure_withDensity_ofReal hfi.2
  have : IsFiniteMeasure μm := isFiniteMeasure_withDensity_ofReal hfi.neg.2
  have hfm : AEMeasurable f (gd d) := hfi.aemeasurable
  have heq : μp = μm := by
    refine Measure.ext_of_charFunDual (funext fun L => ?_)
    set t : Fin d → ℝ := fun i => L (Pi.single i 1) with ht
    have hL : ∀ x, L x = ∑ i, t i * x i := by
      intro x
      have : x = ∑ i, x i • (Pi.single i 1 : Fin d → ℝ) := by
        conv_lhs => rw [← Finset.univ_sum_single x]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [← Pi.single_smul, smul_eq_mul, mul_one]
      conv_lhs => rw [this]
      rw [map_sum]
      exact Finset.sum_congr rfl fun i _ => by rw [map_smul, smul_eq_mul, mul_comm]
    have key : ∀ g : (Fin d → ℝ) → ℝ, AEMeasurable g (gd d) →
        ∫ x, Complex.exp (L x * Complex.I) ∂((gd d).withDensity fun x => ENNReal.ofReal (g x))
          = ∫ x, ((max (g x) 0 : ℝ) : ℂ) * Complex.exp ((∑ i, t i * x i : ℝ) * Complex.I) ∂(gd d) := by
      intro g hg
      rw [integral_withDensity_eq_integral_toReal_smul₀ hg.ennreal_ofReal
        (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
      refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
      simp only [ENNReal.toReal_ofReal', Complex.real_smul, hL]
    rw [charFunDual_apply, charFunDual_apply, key f hfm, key (fun x => -f x) hfm.neg, ← sub_eq_zero]
    have hint : ∀ g : (Fin d → ℝ) → ℝ, Integrable g (gd d) → Integrable (fun x =>
        ((g x : ℝ) : ℂ) * Complex.exp ((∑ i, t i * x i : ℝ) * Complex.I)) (gd d) := by
      intro g hg
      refine Integrable.mono' hg.norm ((Complex.continuous_ofReal.comp_aestronglyMeasurable
        hg.aestronglyMeasurable).mul (Continuous.aestronglyMeasurable (by fun_prop))) (Filter.Eventually.of_forall fun x => ?_)
      rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real]
    have h1 : Integrable (fun x => max (f x) 0) (gd d) := hfi.pos_part
    have h2 : Integrable (fun x => max (-f x) 0) (gd d) := hfi.neg.pos_part
    rw [← integral_sub (hint _ h1) (hint _ h2), ← hchar t]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    have : ((max (f x) 0 : ℝ) : ℂ) - ((max (-f x) 0 : ℝ) : ℂ) = (f x : ℂ) := by
      rw [← Complex.ofReal_sub, max_zero_sub_max_neg_zero_eq_self]
    simp only [← sub_mul, this]
  have hae : (fun x => ENNReal.ofReal (f x)) =ᵐ[gd d] fun x => ENNReal.ofReal (-f x) :=
    (withDensity_eq_iff hfm.ennreal_ofReal hfm.neg.ennreal_ofReal (by
      have := measure_ne_top μp Set.univ
      rwa [hμp, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ] at this)).1 heq
  filter_upwards [hae] with x hx
  have := congrArg ENNReal.toReal hx
  simp only [ENNReal.toReal_ofReal'] at this
  have h2 := max_zero_sub_max_neg_zero_eq_self (f x)
  rw [this, sub_self] at h2
  simpa using h2.symm


/-! ## Orthonormal eigenbases and the largest eigenvalues -/

section KyFan

variable {ι H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] {M : ℕ}

lemma eig_hasSum (b : HilbertBasis ι ℝ H) (T : H →L[ℝ] H) (lam : ι → ℝ) (hT : ∀ k, T (b k) = lam k • b k)
    (g h : H) : HasSum (fun k => lam k * (⟪b k, g⟫ * ⟪b k, h⟫)) ⟪g, T h⟫ := by
  have := ((b.hasSum_repr h).mapL T).mapL (innerSL ℝ g)
  refine this.congr_fun fun k => ?_
  simp only [map_smul, hT, b.repr_apply_apply, innerSL_apply_apply, smul_eq_mul]
  rw [real_inner_comm g]; ring

/-- An operator with an orthonormal eigenbasis is symmetric. -/
lemma eig_symm (b : HilbertBasis ι ℝ H) (T : H →L[ℝ] H) (lam : ι → ℝ) (hT : ∀ k, T (b k) = lam k • b k)
    (g h : H) : ⟪T g, h⟫ = ⟪g, T h⟫ := by
  rw [real_inner_comm]
  refine (eig_hasSum b T lam hT h g).unique ((eig_hasSum b T lam hT g h).congr_fun fun k => ?_)
  ring

/-- The sum of weights argument: weights in `[0, 1]` of total mass `M` give at most the sum of the `M` largest
values, with equality exactly if the weights are `1` above the threshold and `0` below it. -/
lemma sum_weights (w lam : ι → ℝ) (hw0 : ∀ k, 0 ≤ w k) (hw1 : ∀ k, w k ≤ 1) {V : ℝ} (S : Finset ι)
    (hsum : HasSum w S.card) (hV : HasSum (fun k => lam k * w k) V) (t : ℝ) (htS : ∀ s ∈ S, t ≤ lam s)
    (ht : ∀ k ∉ S, lam k ≤ t) :
    V ≤ ∑ s ∈ S, lam s ∧
      (V = ∑ s ∈ S, lam s ↔ (∀ k, t < lam k → w k = 1) ∧ (∀ k, lam k < t → w k = 0)) := by
  classical
  set a : ι → ℝ := fun k => (if k ∈ S then lam k - t else 0) - (lam k * w k - t * w k) with ha
  have h1 : HasSum (fun k => if k ∈ S then lam k - t else 0) (∑ s ∈ S, (lam s - t)) := by
    have : ∑ s ∈ S, (lam s - t) = ∑ s ∈ S, (if s ∈ S then lam s - t else 0) :=
      Finset.sum_congr rfl fun s hs => (ite_eq_left hs).symm
    rw [this]; exact hasSum_sum_of_ne_finset_zero fun k hk => ite_eq_right hk
  have h2 : HasSum a (∑ s ∈ S, lam s - V) := by
    have := h1.sub (hV.sub (hsum.mul_left t))
    have e : ∑ s ∈ S, lam s - V = ∑ s ∈ S, (lam s - t) - (V - t * S.card) := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]; ring
    rw [e]; exact this
  have h0 : ∀ k, 0 ≤ a k := by
    intro k
    by_cases hk : k ∈ S
    · have : a k = (lam k - t) * (1 - w k) := by simp only [ha, ite_eq_left hk]; ring
      rw [this]; exact mul_nonneg (sub_nonneg.2 (htS k hk)) (sub_nonneg.2 (hw1 k))
    · have : a k = (t - lam k) * w k := by simp only [ha, ite_eq_right hk]; ring
      rw [this]; exact mul_nonneg (sub_nonneg.2 (ht k hk)) (hw0 k)
  refine ⟨sub_nonneg.1 (h2.nonneg h0), ?_⟩
  have h3 : V = ∑ s ∈ S, lam s ↔ a = 0 := by
    rw [← (hasSum_zero_iff_of_nonneg h0 : HasSum a 0 ↔ a = 0)]
    constructor
    · intro h; rwa [h, sub_self] at h2
    · intro h; have := h2.unique h; linarith
  rw [h3, funext_iff]
  constructor
  · intro h
    refine ⟨fun k hk => ?_, fun k hk => ?_⟩
    · have hS : k ∈ S := by
        by_contra hS; exact absurd (ht k hS) (not_le.2 hk)
      have : (lam k - t) * (1 - w k) = 0 := by
        have := h k; simp only [ha, ite_eq_left hS, Pi.zero_apply] at this; linear_combination this
      rcases mul_eq_zero.1 this with h | h <;> linarith
    · have hS : k ∉ S := fun hS => absurd (htS k hS) (not_le.2 hk)
      have : (t - lam k) * w k = 0 := by
        have := h k; simp only [ha, ite_eq_right hS, Pi.zero_apply] at this; linear_combination this
      rcases mul_eq_zero.1 this with h | h
      · linarith
      · exact h
  · rintro ⟨h4, h5⟩ k
    by_cases hk : k ∈ S
    · have e : a k = (lam k - t) * (1 - w k) := by simp only [ha, ite_eq_left hk]; ring
      rw [e, Pi.zero_apply]
      rcases (htS k hk).lt_or_eq with h | h
      · rw [h4 k h]; ring
      · rw [h]; ring
    · have e : a k = (t - lam k) * w k := by simp only [ha, ite_eq_right hk]; ring
      rw [e, Pi.zero_apply]
      rcases (ht k hk).lt_or_eq with h | h
      · rw [h5 k h]; ring
      · rw [h]; ring

/-- The weight `Σᵢ ⟨v, hᵢ⟩²` of a unit vector is at most `1`, and equals `1` exactly on the span of `h`. -/
lemma weight_props {h : Fin M → H} (hh : Orthonormal ℝ h) {v : H} (hv : ‖v‖ = 1) :
    (∑ i, ⟪v, h i⟫ ^ 2) ≤ 1 ∧
      ((∑ i, ⟪v, h i⟫ ^ 2) = 1 ↔ v ∈ Submodule.span ℝ (Set.range h)) := by
  set p := ∑ i, ⟪v, h i⟫ • h i with hp
  have h1 : ⟪v, p⟫ = ∑ i, ⟪v, h i⟫ ^ 2 := by
    rw [hp, inner_sum]; exact Finset.sum_congr rfl fun i _ => by rw [real_inner_smul_right, sq]
  have h2 : ⟪p, p⟫ = ∑ i, ⟪v, h i⟫ ^ 2 := by
    rw [hp, hh.inner_sum]; exact Finset.sum_congr rfl fun i _ => by simp [sq]
  have h3 : ‖v - p‖ ^ 2 = 1 - ∑ i, ⟪v, h i⟫ ^ 2 := by
    rw [norm_sub_sq_real, ← real_inner_self_eq_norm_sq p, hv, h1, h2]; ring
  refine ⟨by nlinarith [sq_nonneg ‖v - p‖], ⟨fun h4 => ?_, fun h4 => ?_⟩⟩
  · have : v = p := by
      rw [h4, sub_self] at h3
      exact sub_eq_zero.1 (norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 h3))
    rw [this, hp]
    exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  · obtain ⟨c, hc⟩ := Submodule.mem_span_range_iff_exists_fun ℝ |>.1 h4
    have hci : ∀ i, ⟪v, h i⟫ = c i := by
      intro i; rw [real_inner_comm, ← hc, hh.inner_right_fintype]
    have : v = p := by
      rw [hp]; simp_rw [hci]; exact hc.symm
    rw [← h1, ← this, real_inner_self_eq_norm_sq, hv, one_pow]

lemma parseval_weights (b : HilbertBasis ι ℝ H) {h : Fin M → H} (hh : Orthonormal ℝ h) :
    HasSum (fun k => ∑ i, ⟪b k, h i⟫ ^ 2) M := by
  have h1 : ∀ i, HasSum (fun k => ⟪b k, h i⟫ ^ 2) 1 := by
    intro i
    have := b.hasSum_inner_mul_inner (h i) (h i)
    rw [real_inner_self_eq_norm_sq, hh.1 i, one_pow] at this
    exact this.congr_fun fun k => by rw [real_inner_comm (b k), sq]
  simpa using hasSum_sum (s := Finset.univ) fun i _ => h1 i

lemma energy_weights (b : HilbertBasis ι ℝ H) (T : H →L[ℝ] H) (lam : ι → ℝ) (hT : ∀ k, T (b k) = lam k • b k)
    (h : Fin M → H) : HasSum (fun k => lam k * ∑ i, ⟪b k, h i⟫ ^ 2) (∑ i, ⟪h i, T (h i)⟫) := by
  have := hasSum_sum (s := Finset.univ) fun i _ => eig_hasSum b T lam hT (h i) (h i)
  refine this.congr_fun fun k => ?_
  rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by rw [sq]

variable (b : HilbertBasis ι ℝ H) (T : H →L[ℝ] H) (lam : ι → ℝ) (hT : ∀ k, T (b k) = lam k • b k)
  {h : Fin M → H} (hh : Orthonormal ℝ h) (S : Finset ι) (hS : S.card = M)

include hT hh hS in
lemma ky_fan_aux (t : ℝ) (htS : ∀ s ∈ S, t ≤ lam s) (ht : ∀ k ∉ S, lam k ≤ t) :
    ∑ i, ⟪h i, T (h i)⟫ ≤ ∑ s ∈ S, lam s ∧
      (∑ i, ⟪h i, T (h i)⟫ = ∑ s ∈ S, lam s ↔
        (∀ k, t < lam k → b k ∈ Submodule.span ℝ (Set.range h)) ∧ (∀ k, lam k < t → ∀ i, ⟪b k, h i⟫ = 0)) := by
  have hw : ∀ k, (∑ i, ⟪b k, h i⟫ ^ 2) ≤ 1 ∧
      ((∑ i, ⟪b k, h i⟫ ^ 2) = 1 ↔ b k ∈ Submodule.span ℝ (Set.range h)) :=
    fun k => weight_props hh (b.orthonormal.1 k)
  have hsum : HasSum (fun k => ∑ i, ⟪b k, h i⟫ ^ 2) (S.card : ℝ) := by
    rw [hS]; exact parseval_weights b hh
  obtain ⟨h1, h2⟩ := sum_weights (fun k => ∑ i, ⟪b k, h i⟫ ^ 2) lam
    (fun k => Finset.sum_nonneg fun i _ => sq_nonneg _) (fun k => (hw k).1) S hsum
    (energy_weights b T lam hT h) t htS ht
  have z : ∀ k, (∑ i, ⟪b k, h i⟫ ^ 2) = 0 ↔ ∀ i, ⟪b k, h i⟫ = 0 := by
    intro k
    rw [Finset.sum_eq_zero_iff_of_nonneg fun i _ => sq_nonneg _]
    simp
  refine ⟨h1, h2.trans (and_congr ?_ ?_)⟩
  · exact forall_congr' fun k => imp_congr_right fun _ => (hw k).2
  · exact forall_congr' fun k => imp_congr_right fun _ => z k

include hS in
lemma exists_threshold (htop : ∀ s ∈ S, ∀ k ∉ S, lam k ≤ lam s) (hM : 0 < M) :
    ∃ t, (∀ s ∈ S, t ≤ lam s) ∧ (∀ k ∉ S, lam k ≤ t) ∧ ∃ s ∈ S, lam s = t := by
  have hne : S.Nonempty := Finset.card_pos.1 (hS ▸ hM)
  obtain ⟨s, hs, h⟩ := S.exists_min_image lam hne
  exact ⟨lam s, h, htop s hs, s, hs, rfl⟩

include hT hh hS in
/-- **Variational characterization of the sum of the largest eigenvalues.** For an operator with an orthonormal
eigenbasis, orthonormal `h₁, …, h_M` satisfy `Σ ⟨hᵢ, T hᵢ⟩ ≤` the sum of the `M` largest eigenvalues. -/
theorem ky_fan_op (htop : ∀ s ∈ S, ∀ k ∉ S, lam k ≤ lam s) :
    ∑ i, ⟪h i, T (h i)⟫ ≤ ∑ s ∈ S, lam s := by
  rcases Nat.eq_zero_or_pos M with rfl | hM
  · simp [Finset.card_eq_zero.1 hS]
  obtain ⟨t, h1, h2, -⟩ := exists_threshold lam S hS htop hM
  exact (ky_fan_aux b T lam hT hh S hS t h1 h2).1

include hT hh hS in
/-- Equality case for any threshold `t` separating the `M` largest eigenvalues from the others. -/
theorem ky_fan_eq_iff (t : ℝ) (htS : ∀ s ∈ S, t ≤ lam s) (ht : ∀ k ∉ S, lam k ≤ t) :
    ∑ i, ⟪h i, T (h i)⟫ = ∑ s ∈ S, lam s ↔
      (∀ k, t < lam k → b k ∈ Submodule.span ℝ (Set.range h)) ∧ (∀ k, lam k < t → ∀ i, ⟪b k, h i⟫ = 0) :=
  (ky_fan_aux b T lam hT hh S hS t htS ht).2

include hT hh hS in
/-- Equality case under a strict gap: the span of `h` is the span of the top eigenvectors. -/
theorem ky_fan_eq_iff_span (hgap : ∀ s ∈ S, ∀ k ∉ S, lam k < lam s) :
    ∑ i, ⟪h i, T (h i)⟫ = ∑ s ∈ S, lam s ↔
      Submodule.span ℝ (Set.range h) = Submodule.span ℝ (b '' S) := by
  classical
  rcases Nat.eq_zero_or_pos M with rfl | hM
  · simp [Finset.card_eq_zero.1 hS, Set.range_eq_empty]
  obtain ⟨t, h1, h2, s0, hs0, hst⟩ := exists_threshold lam S hS (fun s hs k hk => (hgap s hs k hk).le) hM
  have hlt : ∀ k ∉ S, lam k < t := fun k hk => hst ▸ hgap s0 hs0 k hk
  have eb : b '' (S : Set ι) = Set.range (fun s : S => b s) := by
    ext v; simp
  have hbS : Orthonormal ℝ (fun s : S => b s) := b.orthonormal.comp _ Subtype.val_injective
  have r1 : Module.finrank ℝ (Submodule.span ℝ (Set.range h)) = M := by
    rw [finrank_span_eq_card hh.linearIndependent, Fintype.card_fin]
  have r2 : Module.finrank ℝ (Submodule.span ℝ (b '' (S : Set ι))) = M := by
    rw [eb, finrank_span_eq_card hbS.linearIndependent, Fintype.card_coe, hS]
  have : FiniteDimensional ℝ (Submodule.span ℝ (b '' (S : Set ι))) :=
    FiniteDimensional.span_of_finite ℝ (S.finite_toSet.image _)
  rw [ky_fan_eq_iff b T lam hT hh S hS t h1 h2]
  constructor
  · rintro ⟨-, h4⟩
    refine Submodule.eq_of_le_of_finrank_eq (Submodule.span_le.2 ?_) (r1.trans r2.symm)
    rintro _ ⟨i, rfl⟩
    have e : h i = ∑ s ∈ S, ⟪b s, h i⟫ • b s := by
      have hz : ∀ k ∉ S, b.repr (h i) k • b k = 0 := fun k hk => by
        rw [b.repr_apply_apply, h4 k (hlt k hk), zero_smul]
      have := (b.hasSum_repr (h i)).unique (hasSum_sum_of_ne_finset_zero hz)
      simpa only [b.repr_apply_apply] using this
    rw [SetLike.mem_coe, e]
    exact Submodule.sum_mem _ fun s hs => Submodule.smul_mem _ _ (Submodule.subset_span ⟨s, hs, rfl⟩)
  · intro he
    refine ⟨fun k hk => ?_, fun k hk i => ?_⟩
    · have hkS : k ∈ S := by
        by_contra hkS; exact absurd (h2 k hkS) (not_le.2 hk)
      rw [he]; exact Submodule.subset_span ⟨k, hkS, rfl⟩
    · have hkS : k ∉ S := fun hkS => absurd (h1 k hkS) (not_le.2 hk)
      have hi : h i ∈ Submodule.span ℝ (b '' (S : Set ι)) := he ▸ Submodule.subset_span ⟨i, rfl⟩
      refine Submodule.span_induction (p := fun v _ => ⟪b k, v⟫ = 0) ?_ (inner_zero_right _)
        (fun u v _ _ hu hv => by rw [inner_add_right, hu, hv, add_zero])
        (fun c v _ hv => by rw [real_inner_smul_right, hv, mul_zero]) hi
      rintro _ ⟨s, hs, rfl⟩
      exact b.orthonormal.2 fun e => hkS (by rw [e]; exact hs)

end KyFan

/-! ## The views and the noise operator -/

/-- The joint law of the two views `x` and `x' = R x + (I - R²)^{1/2} η`. -/
noncomputable def views (ρ : Fin d → ℝ) : Measure ((Fin d → ℝ) × (Fin d → ℝ)) :=
  ((gd d).prod (gd d)).map fun p => (p.1, fun i => ρ i * p.1 i + √(1 - ρ i ^ 2) * p.2 i)

/-- Correlations in `[0, 1)`. -/
def Corr (ρ : Fin d → ℝ) : Prop := ∀ i, 0 ≤ ρ i ∧ ρ i < 1

variable {ρ : Fin d → ℝ}

lemma sq_add_sq_noise (hρ : Corr ρ) (i : Fin d) : ρ i ^ 2 + √(1 - ρ i ^ 2) ^ 2 = 1 := by
  rw [Real.sq_sqrt (by nlinarith [(hρ i).1, (hρ i).2])]; ring

lemma mp_combine {a c : ℝ} (h : a ^ 2 + c ^ 2 = 1) :
    MeasurePreserving (fun q : ℝ × ℝ => a * q.1 + c * q.2) (g1.prod g1) g1 := by
  refine ⟨by fun_prop, ?_⟩
  have e : (fun q : ℝ × ℝ => a * q.1 + c * q.2)
      = (fun q : ℝ × ℝ => q.1 + q.2) ∘ Prod.map (a * ·) (c * ·) := rfl
  rw [e, ← Measure.map_map (by fun_prop) (by fun_prop),
    ← Measure.map_prod_map _ _ (by fun_prop) (by fun_prop), g1, gaussianReal_map_const_mul,
    gaussianReal_map_const_mul, ← Measure.conv, gaussianReal_conv_gaussianReal]
  congr 1
  · ring
  · ext; push_cast; linarith

lemma mp_second (hρ : Corr ρ) : MeasurePreserving
    (fun p : (Fin d → ℝ) × (Fin d → ℝ) => fun i => ρ i * p.1 i + √(1 - ρ i ^ 2) * p.2 i)
    ((gd d).prod (gd d)) (gd d) := by
  have h1 := measurePreserving_arrowProdEquivProdArrow ℝ ℝ (Fin d) (fun _ => g1) (fun _ => g1)
  have h2 := measurePreserving_pi (fun _ : Fin d => g1.prod g1) (fun _ => g1)
    fun i => mp_combine (sq_add_sq_noise hρ i)
  exact h2.comp (h1.symm _)

lemma measurable_views_map (ρ : Fin d → ℝ) : Measurable (fun p : (Fin d → ℝ) × (Fin d → ℝ) =>
    (p.1, fun i => ρ i * p.1 i + √(1 - ρ i ^ 2) * p.2 i)) := by fun_prop

lemma mp_fst (ρ : Fin d → ℝ) : MeasurePreserving Prod.fst (views ρ) (gd d) := by
  refine ⟨measurable_fst, ?_⟩
  rw [views, Measure.map_map measurable_fst (measurable_views_map ρ)]
  exact measurePreserving_fst.map_eq

lemma mp_snd (hρ : Corr ρ) : MeasurePreserving Prod.snd (views ρ) (gd d) := by
  refine ⟨measurable_snd, ?_⟩
  rw [views, Measure.map_map measurable_snd (measurable_views_map ρ)]
  exact (mp_second hρ).map_eq

/-- `L²(N(0, I_d))`. -/
noncomputable abbrev L2g (d : ℕ) := Lp ℝ 2 (gd d)

/-- `f ↦ f(x)` as an isometry into `L²` of the two views. -/
noncomputable def U1 (ρ : Fin d → ℝ) : L2g d →L[ℝ] Lp ℝ 2 (views ρ) :=
  (Lp.compMeasurePreservingₗᵢ ℝ Prod.fst (mp_fst ρ)).toContinuousLinearMap

/-- `f ↦ f(x')` as an isometry into `L²` of the two views. -/
noncomputable def U2 (hρ : Corr ρ) : L2g d →L[ℝ] Lp ℝ 2 (views ρ) :=
  (Lp.compMeasurePreservingₗᵢ ℝ Prod.snd (mp_snd hρ)).toContinuousLinearMap

/-- The noise operator `T f(x) = E[f(x') | x]`, defined by `⟨f, T g⟩ = E f(x) g(x')`. -/
noncomputable def noiseOp (hρ : Corr ρ) : L2g d →L[ℝ] L2g d :=
  (ContinuousLinearMap.adjoint (U1 ρ)).comp (U2 hρ)

lemma noiseOp_inner_U (hρ : Corr ρ) (f g : L2g d) : ⟪f, noiseOp hρ g⟫ = ⟪U1 ρ f, U2 hρ g⟫ :=
  ContinuousLinearMap.adjoint_inner_right (U1 ρ) f (U2 hρ g)

lemma U1_coe (f : L2g d) : U1 ρ f =ᵐ[views ρ] fun p => f p.1 :=
  Lp.coeFn_compMeasurePreserving f (mp_fst ρ)

lemma U2_coe (hρ : Corr ρ) (f : L2g d) : U2 hρ f =ᵐ[views ρ] fun p => f p.2 :=
  Lp.coeFn_compMeasurePreserving f (mp_snd hρ)

lemma inner_L2 {α : Type*} [MeasurableSpace α] {m : Measure α} (f g : Lp ℝ 2 m) :
    ⟪f, g⟫ = ∫ a, f a * g a ∂m := by
  rw [L2.inner_def]; exact integral_congr_ae (Filter.Eventually.of_forall fun a => by simp [mul_comm])

lemma inner_toLp {α : Type*} [MeasurableSpace α] {m : Measure α} {f g : α → ℝ} (hf : MemLp f 2 m)
    (hg : MemLp g 2 m) : ⟪hf.toLp f, hg.toLp g⟫ = ∫ a, f a * g a ∂m := by
  rw [inner_L2]
  refine integral_congr_ae ?_
  filter_upwards [hf.coeFn_toLp, hg.coeFn_toLp] with a h1 h2
  rw [h1, h2]

/-- `⟨f, T g⟩ = E f(x) g(x')`. -/
theorem noiseOp_inner (hρ : Corr ρ) (f g : L2g d) : ⟪f, noiseOp hρ g⟫ = ∫ p, f p.1 * g p.2 ∂(views ρ) := by
  rw [noiseOp_inner_U, inner_L2]
  refine integral_congr_ae ?_
  filter_upwards [U1_coe (ρ := ρ) f, U2_coe hρ g] with p h1 h2
  rw [h1, h2]

/-- The normalized Hermite product as an element of `L²`. -/
noncomputable def ePhi (k : Fin d → ℕ) : L2g d := (memLp_Phi k).toLp (Phi k)

lemma orthonormal_ePhi : Orthonormal ℝ (ePhi (d := d)) := by
  rw [orthonormal_iff_ite]
  intro k l
  rw [ePhi, ePhi, inner_toLp, integral_Phi_mul]

/-- The orthonormal basis of `L²(N(0, I_d))` of normalized Hermite products. -/
noncomputable def hermiteBasis (d : ℕ) : HilbertBasis (Fin d → ℕ) ℝ (L2g d) :=
  HilbertBasis.mkOfOrthogonalEqBot (orthonormal_ePhi (d := d)) <| by
    rw [Submodule.eq_bot_iff]
    intro f hf
    have h0 : ∀ k : Fin d → ℕ, ∫ x, f x * Phi k x ∂(gd d) = 0 := by
      intro k
      have h := hf (ePhi k) (Submodule.subset_span ⟨k, rfl⟩)
      rw [inner_L2] at h
      rw [← h]
      refine integral_congr_ae ?_
      filter_upwards [(memLp_Phi k).coeFn_toLp] with x hx
      rw [ePhi, hx, mul_comm]
    exact Lp.eq_zero_iff_ae_eq_zero.2 (hermite_complete (Lp.memLp f) h0)

@[simp] lemma hermiteBasis_apply (k : Fin d → ℕ) : hermiteBasis d k = ePhi k := by
  simp [hermiteBasis]

/-- The eigenvalue `ρ^k = ρ₁^{k₁} ⋯ ρ_d^{k_d}`. -/
def lamR (ρ : Fin d → ℝ) (k : Fin d → ℕ) : ℝ := ∏ i, ρ i ^ k i

lemma noise_Phi (hρ : Corr ρ) (k : Fin d → ℕ) (x : Fin d → ℝ) :
    ∫ η, Phi k (fun i => ρ i * x i + √(1 - ρ i ^ 2) * η i) ∂(gd d) = lamR ρ k * Phi k x := by
  unfold Phi lamR
  rw [integral_fintype_prod_eq_prod (𝕜 := ℝ) (μ := fun _ : Fin d => g1)
    (fun i (t : ℝ) => (He (k i)).eval (ρ i * x i + √(1 - ρ i ^ 2) * t) / √((k i).factorial)),
    ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [integral_div, mehler (sq_add_sq_noise hρ i), mul_div_assoc]

/-- The normalized Hermite products are eigenfunctions of the noise operator with eigenvalues `ρ^k`. -/
theorem noiseOp_eigen (hρ : Corr ρ) (k : Fin d → ℕ) : noiseOp hρ (ePhi k) = lamR ρ k • ePhi k := by
  refine ext_inner_left ℝ fun f => ?_
  have hf : MemLp f 2 (gd d) := Lp.memLp f
  have hint : Integrable (fun p : (Fin d → ℝ) × (Fin d → ℝ) =>
      f p.1 * Phi k (fun i => ρ i * p.1 i + √(1 - ρ i ^ 2) * p.2 i)) ((gd d).prod (gd d)) :=
    (hf.comp_measurePreserving measurePreserving_fst).integrable_mul
      ((memLp_Phi k).comp_measurePreserving (mp_second hρ))
  have h1 : ⟪f, noiseOp hρ (ePhi k)⟫ = ∫ p, f p.1 * Phi k p.2 ∂(views ρ) := by
    rw [noiseOp_inner]
    refine integral_congr_ae ?_
    filter_upwards [(mp_snd hρ).quasiMeasurePreserving.ae_eq_comp (memLp_Phi k).coeFn_toLp] with p hp
    simp only [Function.comp] at hp
    rw [ePhi, hp]
  have h2 : ∫ p, f p.1 * Phi k p.2 ∂(views ρ)
      = ∫ p, f p.1 * Phi k (fun i => ρ i * p.1 i + √(1 - ρ i ^ 2) * p.2 i) ∂((gd d).prod (gd d)) := by
    rw [views, integral_map (measurable_views_map ρ).aemeasurable]
    rw [← views]
    exact ((hf.aestronglyMeasurable.comp_measurePreserving (mp_fst ρ))).mul
      ((measurable_Phi k).comp measurable_snd).aestronglyMeasurable
  rw [h1, h2, integral_prod _ hint, real_inner_smul_right, ePhi, inner_L2, ← integral_const_mul]
  refine integral_congr_ae ?_
  filter_upwards [(memLp_Phi k).coeFn_toLp] with x hx
  rw [integral_const_mul, noise_Phi hρ, hx]; ring

theorem noiseOp_isSelfAdjoint (hρ : Corr ρ) : IsSelfAdjoint (noiseOp hρ) := by
  rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]
  intro f g
  exact eig_symm (hermiteBasis d) _ (lamR ρ) (fun k => by rw [hermiteBasis_apply, noiseOp_eigen]) f g

/-! ## Whitened encoders -/

variable {M : ℕ}

/-- `h ∈ L²`, `E h = 0` and `E h hᵀ = I_M`. -/
structure Whitened (h : (Fin d → ℝ) → Fin M → ℝ) : Prop where
  memLp : ∀ i, MemLp (fun x => h x i) 2 (gd d)
  mean : ∀ i, ∫ x, h x i ∂(gd d) = 0
  cov : ∀ i j, ∫ x, h x i * h x j ∂(gd d) = if i = j then 1 else 0

/-- The alignment loss `E ‖h(x') - h(x)‖²`. -/
noncomputable def loss (ρ : Fin d → ℝ) (h : (Fin d → ℝ) → Fin M → ℝ) : ℝ :=
  ∫ p, ∑ i, (h p.2 i - h p.1 i) ^ 2 ∂(views ρ)

/-- The coordinates of a whitened encoder as elements of `L²`. -/
noncomputable def coordL {h : (Fin d → ℝ) → Fin M → ℝ} (w : Whitened h) (i : Fin M) : L2g d :=
  (w.memLp i).toLp _

variable {h : (Fin d → ℝ) → Fin M → ℝ}

lemma orthonormal_coordL (w : Whitened h) : Orthonormal ℝ (coordL w) := by
  rw [orthonormal_iff_ite]
  intro i j
  rw [coordL, coordL, inner_toLp, w.cov]

lemma Phi_zero (x : Fin d → ℝ) : Phi (0 : Fin d → ℕ) x = 1 := by simp [Phi, He_zero]

lemma inner_ePhi (w : Whitened h) (k : Fin d → ℕ) (i : Fin M) :
    ⟪ePhi k, coordL w i⟫ = ∫ x, Phi k x * h x i ∂(gd d) := by
  rw [ePhi, coordL, inner_toLp]

lemma inner_ePhi_zero (w : Whitened h) (i : Fin M) : ⟪ePhi (0 : Fin d → ℕ), coordL w i⟫ = 0 := by
  rw [inner_ePhi]; simp only [Phi_zero, one_mul, w.mean]

/-- `L(h) = 2M - 2 Σᵢ ⟨hᵢ, T hᵢ⟩`. -/
lemma loss_eq (hρ : Corr ρ) (w : Whitened h) :
    loss ρ h = 2 * M - 2 * ∑ i, ⟪coordL w i, noiseOp hρ (coordL w i)⟫ := by
  have hi : ∀ i, Integrable (fun p => (h p.2 i - h p.1 i) ^ 2) (views ρ) := fun i =>
    (((w.memLp i).comp_measurePreserving (mp_snd hρ)).sub
      ((w.memLp i).comp_measurePreserving (mp_fst ρ))).integrable_sq
  have key : ∀ i, ∫ p, (h p.2 i - h p.1 i) ^ 2 ∂(views ρ)
      = 2 - 2 * ⟪coordL w i, noiseOp hρ (coordL w i)⟫ := by
    intro i
    have n1 : ‖coordL w i‖ = 1 := (orthonormal_coordL w).1 i
    have e1 : ‖U1 ρ (coordL w i)‖ = 1 :=
      ((Lp.compMeasurePreservingₗᵢ ℝ Prod.fst (mp_fst ρ)).norm_map _).trans n1
    have e2 : ‖U2 hρ (coordL w i)‖ = 1 :=
      ((Lp.compMeasurePreservingₗᵢ ℝ Prod.snd (mp_snd hρ)).norm_map _).trans n1
    have e3 : ‖U2 hρ (coordL w i) - U1 ρ (coordL w i)‖ ^ 2 = ∫ p, (h p.2 i - h p.1 i) ^ 2 ∂(views ρ) := by
      rw [← real_inner_self_eq_norm_sq, inner_L2]
      refine integral_congr_ae ?_
      filter_upwards [Lp.coeFn_sub (U2 hρ (coordL w i)) (U1 ρ (coordL w i)), U1_coe (ρ := ρ) (coordL w i),
        U2_coe hρ (coordL w i), (mp_snd hρ).quasiMeasurePreserving.ae_eq_comp (w.memLp i).coeFn_toLp,
        (mp_fst ρ).quasiMeasurePreserving.ae_eq_comp (w.memLp i).coeFn_toLp] with p a b c e f
      simp only [Function.comp] at e f
      rw [a, Pi.sub_apply, b, c, coordL, e, f, sq]
    rw [← e3, norm_sub_sq_real, e1, e2, real_inner_comm, ← noiseOp_inner_U]; ring
  rw [loss, integral_finsetSum _ fun i _ => hi i]
  simp_rw [key]
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul]; ring

/-- `S` consists of `M` multi-indices `k ≠ 0` carrying the `M` largest eigenvalues `ρ^k`, `k ≠ 0`. -/
structure TopSet (ρ : Fin d → ℝ) (M : ℕ) (S : Finset (Fin d → ℕ)) : Prop where
  card : S.card = M
  ne : ∀ s ∈ S, s ≠ 0
  top : ∀ s ∈ S, ∀ k, k ≠ 0 → k ∉ S → lamR ρ k ≤ lamR ρ s

lemma whitened_aux (hρ : Corr ρ) (w : Whitened h) {S : Finset (Fin d → ℕ)} (hS : S.card = M)
    (hne : ∀ s ∈ S, s ≠ 0) (t : ℝ) (htS : ∀ s ∈ S, t ≤ lamR ρ s) (ht : ∀ k, k ≠ 0 → k ∉ S → lamR ρ k ≤ t) :
    ∑ i, ⟪coordL w i, noiseOp hρ (coordL w i)⟫ ≤ ∑ s ∈ S, lamR ρ s ∧
      (∑ i, ⟪coordL w i, noiseOp hρ (coordL w i)⟫ = ∑ s ∈ S, lamR ρ s ↔
        (∀ k, k ≠ 0 → t < lamR ρ k → ePhi k ∈ Submodule.span ℝ (Set.range (coordL w))) ∧
          (∀ k, k ≠ 0 → lamR ρ k < t → ∀ i, ⟪ePhi k, coordL w i⟫ = 0)) := by
  classical
  have hw := fun k : Fin d → ℕ => weight_props (orthonormal_coordL w) (orthonormal_ePhi.1 k)
  have hon := orthonormal_coordL w
  have hT : ∀ k, noiseOp hρ (hermiteBasis d k) = lamR ρ k • hermiteBasis d k := fun k => by
    rw [hermiteBasis_apply, noiseOp_eigen]
  have hsupp : ∀ f : (Fin d → ℕ) → ℝ, Function.support (fun k => f k * ∑ i, ⟪ePhi k, coordL w i⟫ ^ 2)
      ⊆ {k | k ≠ 0} := by
    intro f k hk h0
    subst h0
    exact hk (by simp [inner_ePhi_zero])
  have p1 := parseval_weights (hermiteBasis d) hon
  have p2 := energy_weights (hermiteBasis d) (noiseOp hρ) (lamR ρ) hT (coordL w)
  simp only [hermiteBasis_apply] at p1 p2
  have q1 : HasSum (fun k : {k : Fin d → ℕ // k ≠ 0} => ∑ i, ⟪ePhi k.1, coordL w i⟫ ^ 2) M :=
    (hasSum_subtype_iff_of_support_subset (s := {k : Fin d → ℕ | k ≠ 0}) (by simpa using hsupp 1)).2 p1
  have q2 : HasSum (fun k : {k : Fin d → ℕ // k ≠ 0} => lamR ρ k.1 * ∑ i, ⟪ePhi k.1, coordL w i⟫ ^ 2)
      (∑ i, ⟪coordL w i, noiseOp hρ (coordL w i)⟫) :=
    (hasSum_subtype_iff_of_support_subset (s := {k : Fin d → ℕ | k ≠ 0}) (hsupp _)).2 p2
  set S' : Finset {k : Fin d → ℕ // k ≠ 0} := S.subtype (· ≠ 0) with hS'
  have hc : S'.card = M := by
    rw [hS', Finset.card_subtype, Finset.filter_true_of_mem hne, hS]
  have hs : ∑ s ∈ S', lamR ρ s.1 = ∑ s ∈ S, lamR ρ s := Finset.sum_subtype_of_mem (lamR ρ) hne
  have := sum_weights (fun k : {k : Fin d → ℕ // k ≠ 0} => ∑ i, ⟪ePhi k.1, coordL w i⟫ ^ 2)
    (fun k => lamR ρ k.1) (fun k => Finset.sum_nonneg fun i _ => sq_nonneg _) (fun k => (hw k.1).1) S'
    (hc ▸ q1) q2 t (fun s hs => htS _ (Finset.mem_subtype.1 hs))
    (fun k hk => ht _ k.2 (fun h => hk (Finset.mem_subtype.2 h)))
  rw [hs] at this
  refine ⟨this.1, this.2.trans (and_congr ?_ ?_)⟩
  · rw [Subtype.forall]
    exact forall_congr' fun k => forall_congr' fun _ => imp_congr_right fun _ => (hw k).2
  · rw [Subtype.forall]
    refine forall_congr' fun k => forall_congr' fun _ => imp_congr_right fun _ => ?_
    rw [Finset.sum_eq_zero_iff_of_nonneg fun i _ => sq_nonneg _]
    simp

lemma topSet_threshold {S : Finset (Fin d → ℕ)} (hS : TopSet ρ M S) (hM : 0 < M) :
    ∃ t, (∀ s ∈ S, t ≤ lamR ρ s) ∧ (∀ k, k ≠ 0 → k ∉ S → lamR ρ k ≤ t) := by
  obtain ⟨s, hs, hmin⟩ := S.exists_min_image (lamR ρ) (Finset.card_pos.1 (hS.card ▸ hM))
  exact ⟨lamR ρ s, hmin, hS.top s hs⟩

/-- **Theorem 5.** A whitened encoder has `L(h) ≥ 2 (M - λ₁ - ⋯ - λ_M)`. -/
theorem whitened_lower (hρ : Corr ρ) (w : Whitened h) {S : Finset (Fin d → ℕ)} (hS : TopSet ρ M S) :
    2 * ((M : ℝ) - ∑ s ∈ S, lamR ρ s) ≤ loss ρ h := by
  rw [loss_eq hρ w]
  rcases Nat.eq_zero_or_pos M with rfl | hM
  · simp [Finset.card_eq_zero.1 hS.card]
  obtain ⟨t, h1, h2⟩ := topSet_threshold hS hM
  have := (whitened_aux hρ w hS.card hS.ne t h1 h2).1
  linarith

lemma mem_span_coordL_iff (w : Whitened h) (k : Fin d → ℕ) :
    ePhi k ∈ Submodule.span ℝ (Set.range (coordL w)) ↔
      ∃ a : Fin M → ℝ, Phi k =ᵐ[gd d] fun x => ∑ i, a i * h x i := by
  have key : ∀ a : Fin M → ℝ, (∑ i, a i • coordL w i : L2g d) =ᵐ[gd d] fun x => ∑ i, a i * h x i := by
    intro a
    have h1 : ∀ᵐ x ∂(gd d), ∀ i, (a i • coordL w i : L2g d) x = a i * h x i := by
      rw [ae_all_iff]
      intro i
      filter_upwards [Lp.coeFn_smul (a i) (coordL w i), (w.memLp i).coeFn_toLp] with x h1 h2
      rw [h1, Pi.smul_apply, coordL, h2, smul_eq_mul]
    filter_upwards [Lp.coeFn_finsetSum Finset.univ fun i => a i • coordL w i, h1] with x h2 h3
    rw [h2, Finset.sum_apply]
    exact Finset.sum_congr rfl fun i _ => h3 i
  rw [Submodule.mem_span_range_iff_exists_fun]
  refine exists_congr fun a => ⟨fun e => ?_, fun e => ?_⟩
  · have h1 := key a
    rw [e] at h1
    exact (memLp_Phi k).coeFn_toLp.symm.trans h1
  · exact Lp.ext ((key a).trans (e.symm.trans (memLp_Phi k).coeFn_toLp.symm))

/-- Equality case of Theorem 5, for any threshold `t` separating the `M` largest eigenvalues from the others:
the eigenfunctions above `t` are linear combinations of the coordinates of `h`, and the coordinates of `h` are
orthogonal to the eigenfunctions below `t`. -/
theorem whitened_eq_iff (hρ : Corr ρ) (w : Whitened h) {S : Finset (Fin d → ℕ)} (hS : TopSet ρ M S) (t : ℝ)
    (htS : ∀ s ∈ S, t ≤ lamR ρ s) (ht : ∀ k, k ≠ 0 → k ∉ S → lamR ρ k ≤ t) :
    loss ρ h = 2 * ((M : ℝ) - ∑ s ∈ S, lamR ρ s) ↔
      (∀ k, k ≠ 0 → t < lamR ρ k → ∃ a : Fin M → ℝ, Phi k =ᵐ[gd d] fun x => ∑ i, a i * h x i) ∧
        (∀ k, k ≠ 0 → lamR ρ k < t → ∀ i, ∫ x, Phi k x * h x i ∂(gd d) = 0) := by
  have e : loss ρ h = 2 * ((M : ℝ) - ∑ s ∈ S, lamR ρ s) ↔
      ∑ i, ⟪coordL w i, noiseOp hρ (coordL w i)⟫ = ∑ s ∈ S, lamR ρ s := by
    rw [loss_eq hρ w]; constructor <;> intro h <;> linarith
  rw [e, (whitened_aux hρ w hS.card hS.ne t htS ht).2]
  simp only [mem_span_coordL_iff, inner_ePhi]

/-- Equality case of Theorem 5 under a strict gap: the coordinates of `h` span the top eigenspace. -/
theorem whitened_eq_iff_span (hρ : Corr ρ) (w : Whitened h) {S : Finset (Fin d → ℕ)} (hS : TopSet ρ M S)
    (hgap : ∀ s ∈ S, ∀ k, k ≠ 0 → k ∉ S → lamR ρ k < lamR ρ s) :
    loss ρ h = 2 * ((M : ℝ) - ∑ s ∈ S, lamR ρ s) ↔
      ∀ i, ∃ c : (Fin d → ℕ) → ℝ, (fun x => h x i) =ᵐ[gd d] fun x => ∑ k ∈ S, c k * Phi k x := by
  classical
  have hon := orthonormal_coordL w
  set V := Submodule.span ℝ (ePhi '' (S : Set (Fin d → ℕ))) with hV
  -- membership of a coordinate in the top eigenspace
  have hmem : ∀ i, coordL w i ∈ V ↔
      ∃ c : (Fin d → ℕ) → ℝ, (fun x => h x i) =ᵐ[gd d] fun x => ∑ k ∈ S, c k * Phi k x := by
    intro i
    have key : ∀ c : (Fin d → ℕ) → ℝ, (∑ k ∈ S, c k • ePhi k : L2g d)
        =ᵐ[gd d] fun x => ∑ k ∈ S, c k * Phi k x := by
      intro c
      have h1 : ∀ᵐ x ∂(gd d), ∀ k ∈ S, (c k • ePhi k : L2g d) x = c k * Phi k x := by
        refine (Filter.eventually_all_finset S).2 fun k _ => ?_
        filter_upwards [Lp.coeFn_smul (c k) (ePhi k), (memLp_Phi k).coeFn_toLp] with x h1 h2
        rw [h1, Pi.smul_apply, ePhi, h2, smul_eq_mul]
      filter_upwards [Lp.coeFn_finsetSum S fun k => c k • ePhi k, h1] with x h2 h3
      rw [h2, Finset.sum_apply]
      exact Finset.sum_congr rfl fun k hk => h3 k hk
    constructor
    · intro hi
      have : ∃ c : (Fin d → ℕ) → ℝ, ∑ k ∈ S, c k • ePhi k = coordL w i := by
        obtain ⟨c, -, hc⟩ := Submodule.mem_span_finset.1 (show coordL w i ∈
          Submodule.span ℝ (↑(S.image ePhi) : Set (L2g d)) by rwa [Finset.coe_image])
        refine ⟨fun k => c (ePhi k), ?_⟩
        rw [← hc, Finset.sum_image fun a _ b _ e => orthonormal_ePhi.linearIndependent.injective e]
      obtain ⟨c, hc⟩ := this
      refine ⟨c, ?_⟩
      have h1 := key c
      rw [hc] at h1
      exact (w.memLp i).coeFn_toLp.symm.trans h1
    · rintro ⟨c, hc⟩
      have : coordL w i = ∑ k ∈ S, c k • ePhi k :=
        Lp.ext ((w.memLp i).coeFn_toLp.trans (hc.trans (key c).symm))
      rw [this]
      exact Submodule.sum_mem _ fun k hk => Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, hk, rfl⟩)
  simp_rw [← hmem]
  rcases Nat.eq_zero_or_pos M with rfl | hM
  · rw [loss_eq hρ w]; simp [Finset.card_eq_zero.1 hS.card]
  obtain ⟨s0, hs0, hmin⟩ := S.exists_min_image (lamR ρ) (Finset.card_pos.1 (hS.card ▸ hM))
  have hlt : ∀ k, k ≠ 0 → k ∉ S → lamR ρ k < lamR ρ s0 := hgap s0 hs0
  have e : loss ρ h = 2 * ((M : ℝ) - ∑ s ∈ S, lamR ρ s) ↔
      ∑ i, ⟪coordL w i, noiseOp hρ (coordL w i)⟫ = ∑ s ∈ S, lamR ρ s := by
    rw [loss_eq hρ w]; constructor <;> intro h <;> linarith
  rw [e, (whitened_aux hρ w hS.card hS.ne _ hmin (fun k h1 h2 => (hlt k h1 h2).le)).2]
  have r1 : Module.finrank ℝ (Submodule.span ℝ (Set.range (coordL w))) = M := by
    rw [finrank_span_eq_card hon.linearIndependent, Fintype.card_fin]
  have eb : ePhi '' (S : Set (Fin d → ℕ)) = Set.range (fun s : S => ePhi (s : Fin d → ℕ)) := by
    ext v; simp
  have r2 : Module.finrank ℝ V = M := by
    have hbS : Orthonormal ℝ (fun s : S => ePhi (s : Fin d → ℕ)) :=
      orthonormal_ePhi.comp _ Subtype.val_injective
    rw [hV, eb, finrank_span_eq_card hbS.linearIndependent, Fintype.card_coe, hS.card]
  have : FiniteDimensional ℝ V := FiniteDimensional.span_of_finite ℝ (S.finite_toSet.image _)
  have : FiniteDimensional ℝ (Submodule.span ℝ (Set.range (coordL w))) :=
    FiniteDimensional.span_of_finite ℝ (Set.finite_range _)
  have horth : ∀ k ∉ S, ∀ v ∈ V, ⟪ePhi k, v⟫ = 0 := by
    intro k hk v hv
    induction hv using Submodule.span_induction with
    | mem v hv =>
      obtain ⟨s, hs, rfl⟩ := hv
      exact orthonormal_ePhi.2 fun e => hk (by rw [e]; exact hs)
    | zero => simp
    | add u v _ _ hu hv => rw [inner_add_right, hu, hv, add_zero]
    | smul c v _ hv => rw [real_inner_smul_right, hv, mul_zero]
  constructor
  · rintro ⟨-, h4⟩ i
    have hz : ∀ k ∉ S, (hermiteBasis d).repr (coordL w i) k • hermiteBasis d k = 0 := by
      intro k hk
      rw [HilbertBasis.repr_apply_apply, hermiteBasis_apply]
      by_cases h0 : k = 0
      · rw [h0, inner_ePhi_zero, zero_smul]
      · rw [h4 k h0 (hlt k h0 hk), zero_smul]
    have := ((hermiteBasis d).hasSum_repr (coordL w i)).unique (hasSum_sum_of_ne_finset_zero hz)
    rw [this]
    refine Submodule.sum_mem _ fun k hk => Submodule.smul_mem _ _ ?_
    rw [hermiteBasis_apply]
    exact Submodule.subset_span ⟨k, hk, rfl⟩
  · intro hall
    have he : Submodule.span ℝ (Set.range (coordL w)) = V :=
      Submodule.eq_of_le_of_finrank_eq
        (Submodule.span_le.2 (by rintro _ ⟨i, rfl⟩; exact hall i)) (r1.trans r2.symm)
    refine ⟨fun k _ hk => ?_, fun k h0 hk i => ?_⟩
    · have hkS : k ∈ S := by
        by_contra hkS; exact absurd (hlt k ‹_› hkS) (not_lt.2 hk.le)
      rw [he]; exact Submodule.subset_span ⟨k, hkS, rfl⟩
    · exact horth k (fun hkS => absurd (hmin k hkS) (not_le.2 hk)) _ (hall i)


/-! ### Existence of the `M` largest eigenvalues -/

lemma finite_le_lamR (hρ : Corr ρ) {c : ℝ} (hc : 0 < c) : {k : Fin d → ℕ | c ≤ lamR ρ k}.Finite := by
  have hi : ∀ i, ∃ n : ℕ, ρ i ^ n < c := fun i => exists_pow_lt_of_lt_one hc (hρ i).2
  choose n hn using hi
  refine (Set.Finite.pi (t := fun i => Set.Iio (n i)) fun i => Set.finite_Iio _).subset fun k hk i _ => ?_
  by_contra hki
  have h1 : lamR ρ k ≤ ρ i ^ k i := by
    rw [lamR, ← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
    exact mul_le_of_le_one_right (pow_nonneg (hρ i).1 _)
      (Finset.prod_le_one₀ (fun j _ => pow_nonneg (hρ j).1 _) fun j _ => pow_le_one₀ (hρ j).1 (hρ j).2.le)
  have h2 : ρ i ^ k i ≤ ρ i ^ n i := pow_le_pow_of_le_one (hρ i).1 (hρ i).2.le (by simpa using hki)
  exact absurd (hn i) (not_lt.2 (le_trans hk (h1.trans h2)))

lemma exists_max_lamR (hρ : Corr ρ) {A : Set (Fin d → ℕ)} (hA : A.Nonempty) :
    ∃ k ∈ A, ∀ l ∈ A, lamR ρ l ≤ lamR ρ k := by
  obtain ⟨a, ha⟩ := hA
  have h0 : ∀ k, 0 ≤ lamR ρ k := fun k => Finset.prod_nonneg fun i _ => pow_nonneg (hρ i).1 _
  by_cases h : ∃ b ∈ A, 0 < lamR ρ b
  · obtain ⟨b, hb, hpos⟩ := h
    have hf : (A ∩ {k | lamR ρ b ≤ lamR ρ k}).Finite := (finite_le_lamR hρ hpos).inter_of_right A
    obtain ⟨k, hk, hmax⟩ := Set.exists_max_image _ (lamR ρ) hf ⟨b, hb, le_refl (lamR ρ b)⟩
    refine ⟨k, hk.1, fun l hl => ?_⟩
    rcases le_total (lamR ρ b) (lamR ρ l) with h | h
    · exact hmax l ⟨hl, h⟩
    · exact h.trans hk.2
  · push Not at h
    exact ⟨a, ha, fun l hl => (h l hl).trans (h0 a)⟩

/-- For `d ≥ 1` the `M` largest eigenvalues `ρ^k`, `k ≠ 0`, are attained by a set of `M` multi-indices. -/
theorem exists_topSet (hρ : Corr ρ) (hd : 0 < d) (M : ℕ) : ∃ S, TopSet ρ M S := by
  induction M with
  | zero => exact ⟨∅, rfl, by simp, by simp⟩
  | succ M ih =>
    obtain ⟨S, hS⟩ := ih
    have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
    have hne : ({k : Fin d → ℕ | k ≠ 0 ∧ k ∉ S}).Nonempty := by
      have h1 : ({k : Fin d → ℕ | k ≠ 0}).Infinite := by
        have := (Set.finite_singleton (0 : Fin d → ℕ)).infinite_compl
        exact this.mono fun k hk => by simpa using hk
      obtain ⟨k, hk, hkS⟩ := (h1.sdiff S.finite_toSet).nonempty
      exact ⟨k, hk, by simpa using hkS⟩
    obtain ⟨k, ⟨hk0, hkS⟩, hmax⟩ := exists_max_lamR hρ hne
    refine ⟨insert k S, by rw [Finset.card_insert_of_notMem hkS, hS.card], ?_, ?_⟩
    · intro s hs
      rcases Finset.mem_insert.1 hs with rfl | hs
      exacts [hk0, hS.ne s hs]
    · intro s hs l hl0 hl
      rw [Finset.mem_insert, not_or] at hl
      rcases Finset.mem_insert.1 hs with rfl | hs
      exacts [hmax l ⟨hl0, hl.2⟩, hS.top s hs l hl0 hl.2]

/-! ### Exact normality implies whitening -/

lemma Phi_single (i : Fin d) (x : Fin d → ℝ) : Phi (Pi.single i 1) x = x i := by
  unfold Phi
  rw [Finset.prod_eq_single i]
  · simp [He_one]
  · intro j _ hj; simp [hj, He_zero]
  · simp

lemma single_one_ne_zero (i : Fin d) : (Pi.single i 1 : Fin d → ℕ) ≠ 0 := by simp

lemma single_one_inj : Function.Injective (fun i : Fin d => (Pi.single i 1 : Fin d → ℕ)) := by
  intro i j h
  by_contra hij
  have := congrFun h i
  simp [hij] at this

lemma lamR_single (i : Fin d) : lamR ρ (Pi.single i 1) = ρ i := by
  unfold lamR
  rw [Finset.prod_eq_single i]
  · simp
  · intro j _ hj; simp [hj]
  · simp

lemma integral_coord (i : Fin d) : ∫ x, x i ∂(gd d) = 0 := by
  have h := integral_Phi_mul (Pi.single i 1) (0 : Fin d → ℕ)
  simpa only [Phi_single, Phi_zero, mul_one, single_one_ne_zero, ite_false] using h

lemma integral_coord_mul (i j : Fin d) : ∫ x, x i * x j ∂(gd d) = if i = j then 1 else 0 := by
  have h := integral_Phi_mul (Pi.single i 1) (Pi.single j 1 : Fin d → ℕ)
  simp only [Phi_single] at h
  rw [h]; exact if_congr single_one_inj.eq_iff rfl rfl

lemma memLp_coord (i : Fin d) : MemLp (fun x : Fin d → ℝ => x i) 2 (gd d) := by
  have := memLp_Phi (Pi.single i 1 : Fin d → ℕ)
  rwa [show Phi (Pi.single i 1 : Fin d → ℕ) = fun x => x i from funext (Phi_single i)] at this

/-- An encoder with `h(x) ∼ N(0, I_M)` is whitened. -/
theorem whitened_of_law (hm : Measurable h) (hl : (gd d).map h = gd M) : Whitened h := by
  have mp : MeasurePreserving h (gd d) (gd M) := ⟨hm, hl⟩
  have tr : ∀ f : (Fin M → ℝ) → ℝ, AEStronglyMeasurable f (gd M) →
      ∫ x, f (h x) ∂(gd d) = ∫ y, f y ∂(gd M) := by
    intro f hf
    rw [← hl] at hf ⊢
    exact (integral_map hm.aemeasurable hf).symm
  refine ⟨fun i => (memLp_coord i).comp_measurePreserving mp, fun i => ?_, fun i j => ?_⟩
  · rw [tr (fun y => y i) (measurable_pi_apply i).aestronglyMeasurable, integral_coord]
  · rw [tr (fun y => y i * y j)
      ((measurable_pi_apply i).mul (measurable_pi_apply j)).aestronglyMeasurable, integral_coord_mul]

/-! ### Encoders made of Hermite products -/

lemma integral_Phi {k : Fin d → ℕ} (hk : k ≠ 0) : ∫ x, Phi k x ∂(gd d) = 0 := by
  have h := integral_Phi_mul k (0 : Fin d → ℕ)
  simpa only [Phi_zero, mul_one, hk, ite_false] using h

lemma whitened_hermite (e : Fin M → (Fin d → ℕ)) (he : Function.Injective e) (h0 : ∀ a, e a ≠ 0) :
    Whitened (fun x a => Phi (e a) x) :=
  ⟨fun _ => memLp_Phi _, fun a => integral_Phi (h0 a), fun a b => by
    rw [integral_Phi_mul]; exact if_congr he.eq_iff rfl rfl⟩

lemma loss_hermite (hρ : Corr ρ) (e : Fin M → (Fin d → ℕ)) (he : Function.Injective e) (h0 : ∀ a, e a ≠ 0) :
    loss ρ (fun x a => Phi (e a) x) = 2 * M - 2 * ∑ a, lamR ρ (e a) := by
  have w := whitened_hermite e he h0
  rw [loss_eq hρ w]
  have : ∀ a, ⟪coordL w a, noiseOp hρ (coordL w a)⟫ = lamR ρ (e a) := by
    intro a
    have e1 : coordL w a = ePhi (e a) := rfl
    rw [e1, noiseOp_eigen, real_inner_smul_right, real_inner_self_eq_norm_sq, orthonormal_ePhi.1]
    ring
  simp_rw [this]

/-! ### The linear optimum -/

/-- A multi-index other than `0` and the unit vectors has eigenvalue at most the square of a correlation. -/
lemma lamR_le_sq (hρ : Corr ρ) {k : Fin d → ℕ} (h0 : k ≠ 0) (h1 : ∀ j, k ≠ Pi.single j 1) :
    ∃ j, lamR ρ k ≤ ρ j ^ 2 := by
  have p1 : ∀ i, ρ i ^ k i ≤ 1 := fun i => pow_le_one₀ (hρ i).1 (hρ i).2.le
  have pn : ∀ i, 0 ≤ ρ i ^ k i := fun i => pow_nonneg (hρ i).1 _
  have split : ∀ (j : Fin d), lamR ρ k = ρ j ^ k j * ∏ i ∈ Finset.univ.erase j, ρ i ^ k i :=
    fun j => (Finset.mul_prod_erase _ (fun i => ρ i ^ k i) (Finset.mem_univ j)).symm
  have le1 : ∀ s : Finset (Fin d), ∏ i ∈ s, ρ i ^ k i ≤ 1 := fun s =>
    Finset.prod_le_one₀ (fun i _ => pn i) fun i _ => p1 i
  obtain ⟨j, hj⟩ := Function.ne_iff.1 h0
  have hj0 : k j ≠ 0 := by simpa using hj
  by_cases h2 : 2 ≤ k j
  · refine ⟨j, ?_⟩
    rw [split j]
    exact (mul_le_of_le_one_right (pn j) (le1 _)).trans (pow_le_pow_of_le_one (hρ j).1 (hρ j).2.le h2)
  have hj1 : k j = 1 := by omega
  obtain ⟨l, hl⟩ := Function.ne_iff.1 (h1 j)
  have hlj : l ≠ j := by
    rintro rfl; rw [Pi.single_eq_same] at hl; exact hl hj1
  rw [Pi.single_eq_of_ne hlj] at hl
  have hlm : l ∈ Finset.univ.erase j := Finset.mem_erase.2 ⟨hlj, Finset.mem_univ l⟩
  have h3 : lamR ρ k ≤ ρ j * ρ l := by
    rw [split j, hj1, pow_one]
    refine mul_le_mul_of_nonneg_left ?_ (hρ j).1
    rw [← Finset.mul_prod_erase _ (fun i => ρ i ^ k i) hlm]
    refine (mul_le_of_le_one_right (pn l) (le1 _)).trans ?_
    simpa using pow_le_pow_of_le_one (hρ l).1 (hρ l).2.le (Nat.one_le_iff_ne_zero.2 hl)
  rcases le_total (ρ j) (ρ l) with h | h
  · exact ⟨l, h3.trans (by rw [sq]; exact mul_le_mul_of_nonneg_right h (hρ l).1)⟩
  · exact ⟨j, h3.trans (by rw [sq]; exact mul_le_mul_of_nonneg_left h (hρ j).1)⟩

/-- The unit multi-indices of the coordinates in `I`. -/
def unitSet (I : Finset (Fin d)) : Finset (Fin d → ℕ) := I.image fun i => Pi.single i 1

lemma sum_unitSet (I : Finset (Fin d)) (f : (Fin d → ℕ) → ℝ) :
    ∑ k ∈ unitSet I, f k = ∑ i ∈ I, f (Pi.single i 1) :=
  Finset.sum_image fun _ _ _ _ h => single_one_inj h

lemma unitSet_gap (hρ : Corr ρ) {I : Finset (Fin d)} (g1' : ∀ i ∈ I, ∀ j ∉ I, ρ j < ρ i)
    (g2 : ∀ i ∈ I, ∀ j, ρ j ^ 2 < ρ i) :
    ∀ s ∈ unitSet I, ∀ k, k ≠ 0 → k ∉ unitSet I → lamR ρ k < lamR ρ s := by
  intro s hs k hk hkS
  obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hs
  rw [lamR_single]
  by_cases h : ∃ j, k = Pi.single j 1
  · obtain ⟨j, rfl⟩ := h
    rw [lamR_single]
    exact g1' i hi j fun hj => hkS (Finset.mem_image_of_mem _ hj)
  · obtain ⟨j, hj⟩ := lamR_le_sq hρ hk (not_exists.1 h)
    exact hj.trans_lt (g2 i hi j)

lemma unitSet_top (hρ : Corr ρ) {I : Finset (Fin d)} (hI : I.card = M) (g1' : ∀ i ∈ I, ∀ j ∉ I, ρ j < ρ i)
    (g2 : ∀ i ∈ I, ∀ j, ρ j ^ 2 < ρ i) : TopSet ρ M (unitSet I) :=
  ⟨by rw [unitSet, Finset.card_image_of_injective _ single_one_inj, hI],
    fun s hs => by
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hs
      exact single_one_ne_zero i,
    fun s hs k hk hkS => (unitSet_gap hρ g1' g2 s hs k hk hkS).le⟩

/-- The linear encoder `Q (x_{i₁}, …, x_{i_M})` of the coordinates in `I`. -/
noncomputable def linEnc (I : Finset (Fin d)) (hI : I.card = M) (Q : Matrix (Fin M) (Fin M) ℝ)
    (x : Fin d → ℝ) : Fin M → ℝ :=
  Q.mulVec fun a => x (I.orderEmbOfFin hI a)

variable {I : Finset (Fin d)} {hI : I.card = M}

lemma linEnc_apply (Q : Matrix (Fin M) (Fin M) ℝ) (x : Fin d → ℝ) (i : Fin M) :
    linEnc I hI Q x i = ∑ a, Q i a * x (I.orderEmbOfFin hI a) := rfl

lemma sum_unitSet_emb (f : (Fin d → ℕ) → ℝ) :
    ∑ k ∈ unitSet I, f k = ∑ a : Fin M, f (Pi.single (I.orderEmbOfFin hI a) 1) := by
  have h : Finset.univ.image (I.orderEmbOfFin hI) = I := by
    apply Finset.coe_injective
    rw [Finset.coe_image, Finset.coe_univ, Set.image_univ, Finset.range_orderEmbOfFin]
  rw [sum_unitSet]
  conv_lhs => rw [← h]
  exact Finset.sum_image fun a _ b _ e => (I.orderEmbOfFin hI).injective e

lemma integral_lin_mul (Q : Matrix (Fin M) (Fin M) ℝ) (i j : Fin M) :
    ∫ x, linEnc I hI Q x i * linEnc I hI Q x j ∂(gd d) = (Q * Q.transpose) i j := by
  simp_rw [linEnc_apply, Finset.sum_mul_sum]
  have hint : ∀ a b, Integrable (fun x : Fin d → ℝ =>
      Q i a * x (I.orderEmbOfFin hI a) * (Q j b * x (I.orderEmbOfFin hI b))) (gd d) := fun a b =>
    ((memLp_coord _).const_mul _).integrable_mul ((memLp_coord _).const_mul _)
  rw [integral_finsetSum _ fun a _ => integrable_finsetSum _ fun b _ => hint a b, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [integral_finsetSum _ fun b _ => hint a b, Finset.sum_eq_single a]
  · simp_rw [mul_mul_mul_comm]
    rw [integral_const_mul, integral_coord_mul, ite_eq_left rfl, mul_one, Matrix.transpose_apply]
  · intro b _ hb
    simp_rw [mul_mul_mul_comm]
    rw [integral_const_mul, integral_coord_mul, ite_eq_right (fun e => hb ((I.orderEmbOfFin hI).injective e).symm),
      mul_zero]
  · simp

lemma linEnc_whitened {Q : Matrix (Fin M) (Fin M) ℝ} (hQ : Q ∈ Matrix.orthogonalGroup (Fin M) ℝ) :
    Whitened (linEnc I hI Q) := by
  have hm : ∀ i, MemLp (fun x => linEnc I hI Q x i) 2 (gd d) := fun i => by
    simp_rw [linEnc_apply]
    exact memLp_finsetSum _ fun a _ => (memLp_coord _).const_mul _
  refine ⟨hm, fun i => ?_, fun i j => ?_⟩
  · simp_rw [linEnc_apply]
    rw [integral_finsetSum _ fun a _ => ((memLp_coord _).integrable one_le_two).const_mul _]
    exact Finset.sum_eq_zero fun a _ => by rw [integral_const_mul, integral_coord, mul_zero]
  · rw [integral_lin_mul, (Matrix.mem_orthogonalGroup_iff (Fin M) ℝ).1 hQ, Matrix.one_apply]

lemma char_gd (c : Fin d → ℝ) : ∫ x, Complex.exp ((∑ i, c i * x i : ℝ) * Complex.I) ∂(gd d)
    = Complex.exp (-(∑ i, (c i : ℂ) ^ 2) / 2) := by
  have e : ∀ x : Fin d → ℝ, Complex.exp ((∑ i, c i * x i : ℝ) * Complex.I)
      = ∏ i, Complex.exp ((c i : ℂ) * (x i : ℂ) * Complex.I) := by
    intro x
    rw [← Complex.exp_sum, Complex.ofReal_sum, Finset.sum_mul]
    simp
  simp_rw [e]
  rw [integral_fintype_prod_eq_prod (𝕜 := ℂ) (μ := fun _ : Fin d => g1)
    (fun i (t : ℝ) => Complex.exp ((c i : ℂ) * (t : ℂ) * Complex.I)),
    neg_div, Finset.sum_div, ← Finset.sum_neg_distrib, Complex.exp_sum]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [← charFun_apply_real, g1, charFun_gaussianReal]
  simp

/-- A linear map with orthonormal rows sends `N(0, I_d)` to `N(0, I_M)`. -/
lemma map_gd_linear (A : Fin M → Fin d → ℝ) (hA : ∀ i j, ∑ a, A i a * A j a = if i = j then 1 else 0) :
    (gd d).map (fun x i => ∑ a, A i a * x a) = gd M := by
  have hm : Measurable (fun (x : Fin d → ℝ) (i : Fin M) => ∑ a, A i a * x a) := by fun_prop
  refine Measure.ext_of_charFunDual (funext fun L => ?_)
  set t : Fin M → ℝ := fun i => L (Pi.single i 1) with ht
  have hL : ∀ y, L y = ∑ i, t i * y i := by
    intro y
    have : y = ∑ i, y i • (Pi.single i 1 : Fin M → ℝ) := by
      conv_lhs => rw [← Finset.univ_sum_single y]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Pi.single_smul, smul_eq_mul, mul_one]
    conv_lhs => rw [this]
    rw [map_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [map_smul, smul_eq_mul, mul_comm]
  rw [charFunDual_apply, charFunDual_apply,
    integral_map hm.aemeasurable (Continuous.aestronglyMeasurable (by fun_prop))]
  have h1 : ∀ x : Fin d → ℝ, L (fun i => ∑ a, A i a * x a) = ∑ a, (∑ i, t i * A i a) * x a := by
    intro x
    rw [hL]
    simp_rw [Finset.mul_sum, Finset.sum_mul, ← mul_assoc]
    exact Finset.sum_comm
  simp_rw [h1, hL]
  rw [char_gd, char_gd]
  have h2 : ∑ a, (∑ i, t i * A i a) ^ 2 = ∑ i, t i ^ 2 := by
    have : ∀ a, (∑ i, t i * A i a) ^ 2 = ∑ i, ∑ j, (t i * t j) * (A i a * A j a) := by
      intro a
      rw [sq, Finset.sum_mul_sum]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    simp_rw [this]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_comm]
    simp_rw [← Finset.mul_sum, hA]
    simp [sq]
  have h3 : ∑ a, ((∑ i, t i * A i a : ℝ) : ℂ) ^ 2 = ∑ i, (t i : ℂ) ^ 2 := by exact_mod_cast h2
  rw [h3]

/-- The linear encoders of the coordinates in `I` have the law `N(0, I_M)`. -/
theorem linEnc_law {Q : Matrix (Fin M) (Fin M) ℝ} (hQ : Q ∈ Matrix.orthogonalGroup (Fin M) ℝ) :
    (gd d).map (linEnc I hI Q) = gd M := by
  set A : Fin M → Fin d → ℝ := fun i k => ∑ a, if I.orderEmbOfFin hI a = k then Q i a else 0 with hA
  have e : linEnc I hI Q = fun x i => ∑ k, A i k * x k := by
    funext x i
    rw [linEnc_apply]
    simp_rw [hA, Finset.sum_mul, ite_mul, zero_mul]
    rw [Finset.sum_comm]
    simp
  rw [e]
  refine map_gd_linear A fun i j => ?_
  have h1 : ∑ k, A i k * A j k = ∑ a, Q i a * Q j a := by
    have : ∀ k, A i k * A j k = ∑ a, if I.orderEmbOfFin hI a = k then Q i a * A j k else 0 := by
      intro k
      rw [hA]; simp only [Finset.sum_mul, ite_mul, zero_mul]
    simp_rw [this]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_ite_eq]
    simp [hA, (I.orderEmbOfFin hI).injective.eq_iff]
  have h2 : (Q * Q.transpose) i j = ∑ a, Q i a * Q j a := by simp [Matrix.mul_apply]
  rw [h1, ← h2, (Matrix.mem_orthogonalGroup_iff (Fin M) ℝ).1 hQ, Matrix.one_apply]

/-- **Theorem 5, linear optimum.** If the correlations in `I`, `|I| = M`, exceed all other correlations and all
squared correlations, then `L(h) ≥ 2 (M - Σ_{i ∈ I} ρᵢ)` for every whitened `h`, with equality exactly for
`h = Q (x_i)_{i ∈ I}` with an orthogonal `Q`. -/
theorem linear_optimal (hρ : Corr ρ) (hI : I.card = M) (g1' : ∀ i ∈ I, ∀ j ∉ I, ρ j < ρ i)
    (g2 : ∀ i ∈ I, ∀ j, ρ j ^ 2 < ρ i) (w : Whitened h) :
    2 * ((M : ℝ) - ∑ i ∈ I, ρ i) ≤ loss ρ h ∧
      (loss ρ h = 2 * ((M : ℝ) - ∑ i ∈ I, ρ i) ↔
        ∃ Q ∈ Matrix.orthogonalGroup (Fin M) ℝ, h =ᵐ[gd d] linEnc I hI Q) := by
  have hS := unitSet_top hρ hI g1' g2
  have es : ∑ s ∈ unitSet I, lamR ρ s = ∑ i ∈ I, ρ i := by
    rw [sum_unitSet]; simp_rw [lamR_single]
  have low := whitened_lower hρ w hS
  have iff := whitened_eq_iff_span hρ w hS (unitSet_gap hρ g1' g2)
  rw [es] at low iff
  refine ⟨low, iff.trans ⟨fun hc => ?_, ?_⟩⟩
  · choose c hc using hc
    set Q : Matrix (Fin M) (Fin M) ℝ := Matrix.of fun i a => c i (Pi.single (I.orderEmbOfFin hI a) 1) with hQ
    have e : ∀ i, (fun x => h x i) =ᵐ[gd d] fun x => linEnc I hI Q x i := by
      intro i
      refine (hc i).trans (Filter.Eventually.of_forall fun x => ?_)
      simp only []
      rw [sum_unitSet_emb (hI := hI), linEnc_apply]
      exact Finset.sum_congr rfl fun a _ => by rw [Phi_single]; rfl
    refine ⟨Q, ?_, ?_⟩
    · rw [Matrix.mem_orthogonalGroup_iff (Fin M) ℝ]
      ext i j
      show (Q * Q.transpose) i j = (1 : Matrix (Fin M) (Fin M) ℝ) i j
      rw [← integral_lin_mul (I := I) (hI := hI), Matrix.one_apply, ← w.cov i j]
      refine integral_congr_ae ?_
      filter_upwards [e i, e j] with x h1 h2
      rw [h1, h2]
    · filter_upwards [ae_all_iff.2 e] with x hx
      exact funext hx
  · rintro ⟨Q, -, hQ⟩ i
    refine ⟨fun k => ∑ a, if Pi.single (I.orderEmbOfFin hI a) 1 = k then Q i a else 0, ?_⟩
    filter_upwards [hQ] with x hx
    rw [hx, sum_unitSet_emb (hI := hI), linEnc_apply]
    refine Finset.sum_congr rfl fun a _ => ?_
    have : ∀ b, (Pi.single (I.orderEmbOfFin hI b) 1 : Fin d → ℕ) = Pi.single (I.orderEmbOfFin hI a) 1 ↔ b = a :=
      fun b => (single_one_inj.comp (I.orderEmbOfFin hI).injective).eq_iff
    simp [this, Phi_single]

/-- **Theorem 5, identifiability.** A set `J` of coordinates is a linear function of an optimal encoder
`Q (x_i)_{i ∈ I}` exactly if `J ⊆ I`. -/
theorem identifiable_iff {Q : Matrix (Fin M) (Fin M) ℝ} (hQ : Q ∈ Matrix.orthogonalGroup (Fin M) ℝ)
    (hh : h =ᵐ[gd d] linEnc I hI Q) (J : Finset (Fin d)) :
    (∃ A : Matrix (Fin d) (Fin M) ℝ, ∀ j ∈ J, (fun x : Fin d → ℝ => x j) =ᵐ[gd d] fun x => A.mulVec (h x) j)
      ↔ J ⊆ I := by
  constructor
  · rintro ⟨A, hA⟩ j hj
    by_contra hjI
    have e : (fun x : Fin d → ℝ => x j)
        =ᵐ[gd d] fun x => ∑ a, A.mulVec (fun i => Q i a) j * x (I.orderEmbOfFin hI a) := by
      filter_upwards [hA j hj, hh] with x h1 h2
      rw [h1, h2]
      show (A.mulVec (Q.mulVec _)) j = _
      rw [Matrix.mulVec_mulVec]
      rfl
    have h1 : ∫ x, x j * x j ∂(gd d) = 1 := by rw [integral_coord_mul, ite_eq_left rfl]
    have h2 : ∫ x, x j * x j ∂(gd d) = 0 := by
      have : ∫ x, x j * x j ∂(gd d)
          = ∫ x, ∑ a, A.mulVec (fun i => Q i a) j * (x (I.orderEmbOfFin hI a) * x j) ∂(gd d) := by
        refine integral_congr_ae ?_
        filter_upwards [e] with x hx
        conv_lhs => arg 1; rw [hx]
        rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun a _ => by ring
      have hint : ∀ a, Integrable (fun x : Fin d → ℝ =>
          A.mulVec (fun i => Q i a) j * (x (I.orderEmbOfFin hI a) * x j)) (gd d) := fun a =>
        ((memLp_coord _).integrable_mul (memLp_coord _)).const_mul _
      rw [this, integral_finsetSum _ fun a _ => hint a]
      refine Finset.sum_eq_zero fun a _ => ?_
      rw [integral_const_mul, integral_coord_mul,
        ite_eq_right (fun h : I.orderEmbOfFin hI a = j => hjI (h ▸ I.orderEmbOfFin_mem hI a)), mul_zero]
    exact one_ne_zero (h1.symm.trans h2)
  · intro hJ
    refine ⟨Matrix.of fun j i => ∑ a, if I.orderEmbOfFin hI a = j then Q i a else 0, fun j hj => ?_⟩
    have hr : j ∈ Set.range (I.orderEmbOfFin hI) := by
      rw [Finset.range_orderEmbOfFin]; exact hJ hj
    obtain ⟨a, rfl⟩ := hr
    filter_upwards [hh] with x hx
    rw [hx]
    have row : (fun i => ∑ b, if I.orderEmbOfFin hI b = I.orderEmbOfFin hI a then Q i b else 0)
        = fun i => Q i a := by
      funext i
      simp [(I.orderEmbOfFin hI).injective.eq_iff]
    have hQ' := (Matrix.mem_orthogonalGroup_iff' (Fin M) ℝ).1 hQ
    show _ = dotProduct (fun i => ∑ b, if I.orderEmbOfFin hI b = I.orderEmbOfFin hI a then Q i b else 0)
      (Q.mulVec fun b => x (I.orderEmbOfFin hI b))
    rw [row]
    have : dotProduct (fun i => Q i a) (Q.mulVec fun b => x (I.orderEmbOfFin hI b))
        = (Q.transpose.mulVec (Q.mulVec fun b => x (I.orderEmbOfFin hI b))) a := rfl
    have hQ'' : Q.transpose * Q = 1 := hQ'
    rw [this, Matrix.mulVec_mulVec, hQ'', Matrix.one_mulVec]

/-! ## Corollary 6: no nuisance -/

/-- **Corollary 6.** For `N < M ≤ N + N(N+1)/2` and equal correlation `r`, every whitened encoder has
`L(h) ≥ 2N(1 - r) + 2(M - N)(1 - r²)`, and a whitened encoder made of `z` and quadratic features attains this
value. Its first `N` coordinates are `z`, and its law is not `N(0, I_M)`. -/
theorem corollary6 {N M : ℕ} (hNM : N < M) (hM : M ≤ N + N * (N + 1) / 2) {r : ℝ} (h0 : 0 ≤ r) (h1 : r < 1) :
    (∀ h : (Fin N → ℝ) → Fin M → ℝ, Whitened h →
        2 * (N : ℝ) * (1 - r) + 2 * ((M : ℝ) - N) * (1 - r ^ 2) ≤ loss (fun _ => r) h) ∧
      ∃ h : (Fin N → ℝ) → Fin M → ℝ, Measurable h ∧ Whitened h ∧
        (∀ x i, h x (Fin.castLE hNM.le i) = x i) ∧
        loss (fun _ => r) h = 2 * (N : ℝ) * (1 - r) + 2 * ((M : ℝ) - N) * (1 - r ^ 2) ∧
        (gd N).map h ≠ gd M := by
  classical
  obtain ⟨m, rfl⟩ : ∃ m, M = N + m := ⟨M - N, by omega⟩
  have hm0 : 0 < m := by omega
  have hρ : Corr (fun _ : Fin N => r) := fun _ => ⟨h0, h1⟩
  have hN : 0 < N := by
    rcases Nat.eq_zero_or_pos N with rfl | h
    · simp at hM; omega
    · exact h
  -- the multi-indices of degree two
  set f : Sym (Fin N) 2 → (Fin N → ℕ) := fun s i => (s.1).count i with hf
  have finj : Function.Injective f := fun s t h => Subtype.ext (Multiset.ext.2 fun i => congrFun h i)
  have fdeg : ∀ s, ∑ i, f s i = 2 := by
    intro s
    rw [hf]
    simp only []
    rw [Multiset.sum_count_eq_card (s := Finset.univ) fun a _ => Finset.mem_univ a]
    exact s.2
  set z : Fin N := ⟨0, hN⟩ with hz
  set q0 : Fin N → ℕ := f (Sym.replicate 2 z) with hq0
  have q0v : q0 = Pi.single z 2 := by
    funext i
    rw [hq0, hf]
    simp only [Sym.val_eq_coe, Sym.coe_replicate, Multiset.count_replicate]
    by_cases h : z = i
    · subst h; simp
    · rw [ite_eq_right h, Pi.single_eq_of_ne (Ne.symm h)]
  have cardP : (Finset.univ.image f).card = N * (N + 1) / 2 := by
    rw [Finset.card_image_of_injective _ finj, Finset.card_univ, Sym.card_sym_eq_choose, Fintype.card_fin,
      Nat.choose_two_right]
    have e1 : N + 2 - 1 = N + 1 := by omega
    rw [e1, Nat.add_sub_cancel, mul_comm]
  obtain ⟨T, hqT, hTP, hTc⟩ := Finset.exists_subsuperset_card_eq (s := {q0}) (t := Finset.univ.image f) (n := m)
    (by
      rw [Finset.singleton_subset_iff]
      exact Finset.mem_image_of_mem _ (Finset.mem_univ _))
    (by rw [Finset.card_singleton]; omega) (by omega)
  have Tdeg : ∀ t ∈ T, ∑ i, t i = 2 := by
    intro t ht
    obtain ⟨s, -, rfl⟩ := Finset.mem_image.1 (hTP ht)
    exact fdeg s
  have sdeg : ∀ i : Fin N, ∑ j, (Pi.single i 1 : Fin N → ℕ) j = 1 := by
    intro i; simp
  set eT := T.equivFinOfCardEq hTc with heT
  set e0 : Fin N ⊕ Fin m → (Fin N → ℕ) := Sum.elim (fun i => Pi.single i 1) (fun j => (eT.symm j).1) with he0
  have e0inj : Function.Injective e0 := by
    refine Function.Injective.sumElim single_one_inj
      (Subtype.val_injective.comp eT.symm.injective) fun i j h => ?_
    have h2 := Tdeg _ (eT.symm j).2
    rw [← h, sdeg] at h2
    omega
  set e : Fin (N + m) → (Fin N → ℕ) := fun a => e0 (finSumFinEquiv.symm a) with he
  have einj : Function.Injective e := e0inj.comp finSumFinEquiv.symm.injective
  have ene : ∀ a, e a ≠ 0 := by
    intro a
    rw [he]
    simp only []
    cases finSumFinEquiv.symm a with
    | inl i => exact single_one_ne_zero i
    | inr j =>
      intro h
      have h2 := Tdeg _ (eT.symm j).2
      simp only [he0, Sum.elim_inr] at h
      rw [h] at h2
      simp at h2
  have lamdeg : ∀ k : Fin N → ℕ, lamR (fun _ => r) k = r ^ (∑ i, k i) := fun k =>
    Finset.prod_pow_eq_pow_sum _ _ _
  have lsum : ∑ a, lamR (fun _ => r) (e a) = N * r + m * r ^ 2 := by
    rw [he]
    simp only []
    rw [Equiv.sum_comp finSumFinEquiv.symm (fun x => lamR (fun _ => r) (e0 x)), Fintype.sum_sum_type]
    have a1 : ∀ i : Fin N, lamR (fun _ => r) (e0 (Sum.inl i)) = r := fun i => by
      simp only [he0, Sum.elim_inl, lamR_single]
    have a2 : ∀ j : Fin m, lamR (fun _ => r) (e0 (Sum.inr j)) = r ^ 2 := fun j => by
      simp only [he0, Sum.elim_inr]; rw [lamdeg, Tdeg _ (eT.symm j).2]
    simp [a1, a2]
  have value : 2 * ((N + m : ℕ) : ℝ) - 2 * ∑ a, lamR (fun _ => r) (e a)
      = 2 * (N : ℝ) * (1 - r) + 2 * (((N + m : ℕ) : ℝ) - N) * (1 - r ^ 2) := by
    rw [lsum]; push_cast; ring
  have top : TopSet (fun _ : Fin N => r) (N + m) (Finset.univ.image e) := by
    refine ⟨by rw [Finset.card_image_of_injective _ einj, Finset.card_univ, Fintype.card_fin], ?_, ?_⟩
    · intro s hs
      obtain ⟨a, -, rfl⟩ := Finset.mem_image.1 hs
      exact ene a
    · intro s hs k hk hkS
      obtain ⟨a, -, rfl⟩ := Finset.mem_image.1 hs
      have d2 : ∑ i, e a i ≤ 2 := by
        rw [he]
        simp only []
        cases finSumFinEquiv.symm a with
        | inl i => simp only [he0, Sum.elim_inl, sdeg]; omega
        | inr j => simp only [he0, Sum.elim_inr, Tdeg _ (eT.symm j).2, le_refl]
      have dk : 2 ≤ ∑ i, k i := by
        by_contra hlt
        have hpos : ∑ i, k i ≠ 0 := fun h => hk (funext fun i =>
          (Finset.sum_eq_zero_iff.1 h) i (Finset.mem_univ i))
        have hone : ∑ i, k i = 1 := by omega
        obtain ⟨i, hi⟩ := Function.ne_iff.1 hk
        have hi1 : k i ≠ 0 := by simpa using hi
        have hsplit := Finset.add_sum_erase Finset.univ k (Finset.mem_univ i)
        have hrest : ∑ j ∈ Finset.univ.erase i, k j = 0 := by omega
        have : k = Pi.single i 1 := by
          funext j
          by_cases hj : j = i
          · subst hj; rw [Pi.single_eq_same]; omega
          · rw [Pi.single_eq_of_ne hj]
            exact Finset.sum_eq_zero_iff.1 hrest j (Finset.mem_erase.2 ⟨hj, Finset.mem_univ j⟩)
        refine hkS (Finset.mem_image.2 ⟨finSumFinEquiv (Sum.inl i), Finset.mem_univ _, ?_⟩)
        rw [he, this]
        simp only [Equiv.symm_apply_apply, he0, Sum.elim_inl]
      rw [lamdeg, lamdeg]
      exact (pow_le_pow_of_le_one h0 h1.le dk).trans (pow_le_pow_of_le_one h0 h1.le d2)
  refine ⟨fun h w => ?_, fun x a => Phi (e a) x, ?_, whitened_hermite e einj ene, ?_, ?_, ?_⟩
  · have := whitened_lower hρ w top
    rw [Finset.sum_image fun a _ b _ h => einj h] at this
    linarith [value]
  · exact Measurable.of_eval fun a => measurable_Phi (e a)
  · intro x i
    have : e (Fin.castLE hNM.le i) = Pi.single i 1 := by
      have c : Fin.castLE hNM.le i = finSumFinEquiv (Sum.inl i : Fin N ⊕ Fin m) := Fin.ext (by simp)
      rw [he]
      simp only [c, Equiv.symm_apply_apply, he0, Sum.elim_inl]
    simp only [this, Phi_single]
  · rw [loss_hermite hρ e einj ene, value]
  · intro hlaw
    set j0 := eT ⟨q0, hqT (Finset.mem_singleton_self q0)⟩ with hj0
    set a0 : Fin (N + m) := finSumFinEquiv (Sum.inr j0) with ha0
    have ea : e a0 = Pi.single z 2 := by
      rw [he]
      simp only [ha0, Equiv.symm_apply_apply, he0, Sum.elim_inr, hj0, q0v]
    have low : ∀ x : Fin N → ℝ, -1 ≤ Phi (e a0) x := by
      intro x
      have : Phi (e a0) x = (x z ^ 2 - 1) / √2 := by
        rw [ea, Phi, Finset.prod_eq_single z]
        · simp [He_two]
        · intro j _ hj; simp [hj, He_zero]
        · simp
      rw [this, le_div_iff₀ (by positivity)]
      have h2 : (1 : ℝ) ≤ √2 := Real.one_le_sqrt.2 (by norm_num)
      nlinarith [sq_nonneg (x z)]
    have hmeas : Measurable (fun (x : Fin N → ℝ) (a : Fin (N + m)) => Phi (e a) x) :=
      Measurable.of_eval fun a => measurable_Phi (e a)
    have hs : MeasurableSet {y : Fin (N + m) → ℝ | y a0 < -1} :=
      measurableSet_lt (measurable_pi_apply a0) measurable_const
    have z1 : gd (N + m) {y | y a0 < -1} = 0 := by
      rw [← hlaw, Measure.map_apply hmeas hs]
      convert measure_empty (μ := gd N)
      ext x
      simpa using low x
    have z2 : gd (N + m) {y | y a0 < -1} = g1 (Set.Iio (-1)) :=
      (measurePreserving_eval (fun _ : Fin (N + m) => g1) a0).measure_preimage
        measurableSet_Iio.nullMeasurableSet
    rw [z2] at z1
    have := gaussianReal_absolutelyContinuous' 0 one_ne_zero z1
    simp at this

/-! ## Non-vacuity -/

lemma corr_half : Corr (fun _ : Fin 1 => (1 / 2 : ℝ)) := fun _ => by norm_num

/-- A concrete instance of the noise operator: `z` is an eigenfunction with the eigenvalue `1/2 ≠ 0`. -/
theorem noiseOp_nonvacuous :
    noiseOp corr_half (ePhi (Pi.single 0 1)) = (1 / 2 : ℝ) • ePhi (Pi.single 0 1) ∧
      ePhi (Pi.single (0 : Fin 1) 1) ≠ 0 := by
  refine ⟨by rw [noiseOp_eigen, lamR_single], fun h => ?_⟩
  have := orthonormal_ePhi.1 (Pi.single (0 : Fin 1) 1)
  rw [h, norm_zero] at this
  exact zero_ne_one this

/-- A concrete instance of the Ky Fan bound: all hypotheses hold and the inequality is strict (`1/2 < 1`). -/
theorem ky_fan_nonvacuous :
    let T := noiseOp corr_half
    let h : Fin 1 → L2g 1 := fun _ => ePhi (Pi.single 0 1)
    Orthonormal ℝ h ∧ (∀ s ∈ ({0} : Finset (Fin 1 → ℕ)), ∀ k ∉ ({0} : Finset (Fin 1 → ℕ)),
        lamR (fun _ => (1 / 2 : ℝ)) k ≤ lamR (fun _ => (1 / 2 : ℝ)) s) ∧
      ∑ i, ⟪h i, T (h i)⟫ < ∑ s ∈ ({0} : Finset (Fin 1 → ℕ)), lamR (fun _ => (1 / 2 : ℝ)) s := by
  intro T h
  have l0 : lamR (fun _ : Fin 1 => (1 / 2 : ℝ)) 0 = 1 := by simp [lamR]
  refine ⟨⟨fun _ => orthonormal_ePhi.1 _, fun i j hij => absurd (Subsingleton.elim i j) hij⟩, ?_, ?_⟩
  · intro s hs k _
    rw [Finset.mem_singleton.1 hs, l0]
    exact Finset.prod_le_one₀ (fun _ _ => by positivity) fun _ _ => pow_le_one₀ (by norm_num) (by norm_num)
  · simp only [T, h, Finset.univ_unique, Finset.sum_const, Finset.card_singleton, one_smul,
      Finset.sum_singleton, l0, noiseOp_eigen, lamR_single, real_inner_smul_right,
      real_inner_self_eq_norm_sq, orthonormal_ePhi.1]
    norm_num

/-- A concrete instance of Theorem 5 (`d = M = 1`, `ρ = 1/2`): the encoder `h = x` is whitened, the hypotheses on
the top set hold, and the bound `1` is attained. Without the condition `E h = 0` the conclusion fails: the constant
encoder `1` has `E h² = 1` and loss `0`. -/
theorem whitened_nonvacuous :
    let ρ : Fin 1 → ℝ := fun _ => 1 / 2
    (∃ h : (Fin 1 → ℝ) → Fin 1 → ℝ, Whitened h ∧ TopSet ρ 1 (unitSet Finset.univ) ∧ loss ρ h = 1 ∧
        2 * (((1 : ℕ) : ℝ) - ∑ s ∈ unitSet Finset.univ, lamR ρ s) = 1) ∧
      ((∫ _, (1 : ℝ) * 1 ∂(gd 1)) = 1 ∧
        loss ρ (fun _ (_ : Fin 1) => 1) < 2 * (((1 : ℕ) : ℝ) - ∑ s ∈ unitSet Finset.univ, lamR ρ s)) := by
  intro ρ
  have hb : 2 * (((1 : ℕ) : ℝ) - ∑ s ∈ unitSet Finset.univ, lamR ρ s) = 1 := by
    rw [sum_unitSet]; simp [lamR_single, ρ]; norm_num
  have e : Function.Injective (fun a : Fin 1 => (Pi.single a 1 : Fin 1 → ℕ)) := single_one_inj
  have ne : ∀ a : Fin 1, (Pi.single a 1 : Fin 1 → ℕ) ≠ 0 := single_one_ne_zero
  refine ⟨⟨_, whitened_hermite _ e ne, ?_, ?_, hb⟩, by simp, ?_⟩
  · exact unitSet_top corr_half (by simp) (fun _ _ j hj => absurd (Finset.mem_univ j) hj)
      (fun _ _ _ => by norm_num [ρ])
  · rw [loss_hermite corr_half _ e ne]
    simp [lamR_single]
    norm_num
  · rw [hb]; simp [loss]

/-- A concrete instance of Corollary 6 (`N = 1`, `M = 2`, `r = 1/2`): a whitened encoder with loss `5/2`. -/
theorem corollary6_nonvacuous :
    ∃ h : (Fin 1 → ℝ) → Fin 2 → ℝ, Whitened h ∧ loss (fun _ => (1 / 2 : ℝ)) h = 5 / 2 := by
  obtain ⟨-, h, -, w, -, hl, -⟩ := corollary6 (N := 1) (M := 2) (r := 1 / 2) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
  exact ⟨h, w, by rw [hl]; norm_num⟩

end OverIdent
