import FinIdent.Score

/-!
# Theorem 2: Fisher information and the Hermite decomposition

Latents `z ∼ γ = N(0, I)`, views `z' = ρ z + √(1 - ρ²) ξ` with `ξ ∼ γ` independent.

* One dimension: `gaussian_stein`, `hermite_orthogonal`, `hermite_noise_kernel`.
* Products: `HeN a = ∏ᵢ He_{aᵢ}(Xᵢ)`, `hermiteN_pair`: `E[He_a(z) He_b(z')] = ρ^|a| a! δ_ab`.
* `loss_hermite`: the expected normalized loss of a finite Hermite expansion.
* `fisher_pure`: the Fisher information of polynomial fields that preserve `γ`.
* `fisher_v2`, `fisher_u`: the two examples.
-/

namespace FinIdent

open MeasureTheory ProbabilityTheory MvPolynomial Finset
open scoped NNReal

/-- The standard normal law on the real line. -/
noncomputable abbrev γ1 : Measure ℝ := gaussianReal 0 1

/-- The standard normal law on `ℝ^ι`. -/
noncomputable abbrev γN (ι : Type*) [Fintype ι] : Measure (ι → ℝ) := Measure.pi fun _ : ι => γ1

/-! ## One-dimensional Gaussian integration by parts -/

lemma integrable_pow_gauss (n : ℕ) : Integrable (fun x : ℝ => x ^ n) γ1 := by
  have h : MemLp (id : ℝ → ℝ) n γ1 := memLp_id_gaussianReal' _ (by simp)
  have := h.integrable_norm_pow'
  refine this.mono' (by fun_prop) (Filter.Eventually.of_forall fun x => ?_)
  simp

lemma integrable_poly_gauss (p : Polynomial ℝ) : Integrable (fun x : ℝ => p.eval x) γ1 := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simpa [Polynomial.eval_add, Pi.add_def] using hp.add hq
  | monomial n a => simpa [Polynomial.eval_monomial] using (integrable_pow_gauss n).const_mul a

lemma hasDerivAt_pdf (x : ℝ) :
    HasDerivAt (gaussianPDFReal 0 1) (-(x * gaussianPDFReal 0 1 x)) x := by
  have h : HasDerivAt (fun y : ℝ => (√(2 * Real.pi * 1))⁻¹ * Real.exp (-(y - 0) ^ 2 / (2 * 1)))
      (-(x * ((√(2 * Real.pi * 1))⁻¹ * Real.exp (-(x - 0) ^ 2 / (2 * 1))))) x := by
    have h1 : HasDerivAt (fun y : ℝ => -(y - 0) ^ 2 / (2 * 1)) (-x) x := by
      have := ((((hasDerivAt_id x).sub_const 0).pow 2).neg).div_const (2 * 1)
      refine this.congr_deriv ?_
      simp only [id, sub_zero]; push_cast; ring
    refine (h1.exp.const_mul _).congr_deriv ?_
    ring
  have e : gaussianPDFReal 0 1 = fun y : ℝ => (√(2 * Real.pi * 1))⁻¹ * Real.exp (-(y - 0) ^ 2 / (2 * 1)) := by
    funext y; simp [gaussianPDFReal]
  rw [e]; exact h

lemma integrable_poly_pdf (p : Polynomial ℝ) :
    Integrable (fun x : ℝ => p.eval x * gaussianPDFReal 0 1 x) := by
  have h := integrable_poly_gauss p
  rw [γ1, gaussianReal_of_var_ne_zero 0 one_ne_zero] at h
  rw [integrable_withDensity_iff (measurable_gaussianPDF 0 1)
    (Filter.Eventually.of_forall fun _ => gaussianPDF_lt_top)] at h
  simpa [toReal_gaussianPDF] using h

/-- Gaussian integration by parts for polynomials: `E[x p(x)] = E[p'(x)]`. -/
theorem gaussian_stein (p : Polynomial ℝ) :
    ∫ x, x * p.eval x ∂γ1 = ∫ x, p.derivative.eval x ∂γ1 := by
  have key : ∫ x, p.eval x * (-(x * gaussianPDFReal 0 1 x)) =
      -∫ x, p.derivative.eval x * gaussianPDFReal 0 1 x := by
    apply integral_mul_deriv_eq_deriv_mul_of_integrable (u := fun x => p.eval x)
      (v := gaussianPDFReal 0 1) (u' := fun x => p.derivative.eval x)
      (v' := fun x => -(x * gaussianPDFReal 0 1 x))
    · exact fun x _ => p.hasDerivAt x
    · exact fun x _ => hasDerivAt_pdf x
    · refine (integrable_poly_pdf (-(Polynomial.X * p))).congr (Filter.Eventually.of_forall fun x => ?_)
      simp only [Pi.mul_apply, Polynomial.eval_neg, Polynomial.eval_mul, Polynomial.eval_X]; ring
    · exact integrable_poly_pdf p.derivative
    · exact integrable_poly_pdf p
  rw [γ1, integral_gaussianReal_eq_integral_smul one_ne_zero,
    integral_gaussianReal_eq_integral_smul one_ne_zero]
  simp only [smul_eq_mul]
  have e1 : (fun x => gaussianPDFReal 0 1 x * (x * p.eval x)) =
      fun x => -(p.eval x * (-(x * gaussianPDFReal 0 1 x))) := by funext x; ring
  have e2 : (fun x => gaussianPDFReal 0 1 x * p.derivative.eval x) =
      fun x => p.derivative.eval x * gaussianPDFReal 0 1 x := by funext x; ring
  rw [e1, e2, integral_neg, key, neg_neg]

/-! ## Hermite polynomials in one variable -/

/-- The probabilists' Hermite polynomial with real coefficients. -/
noncomputable def He (n : ℕ) : Polynomial ℝ := (Polynomial.hermite n).map (Int.castRingHom ℝ)

lemma He_zero : He 0 = 1 := by simp [He]

lemma He_succ (n : ℕ) : He (n + 1) = Polynomial.X * He n - (He n).derivative := by
  simp [He, Polynomial.hermite_succ, Polynomial.derivative_map]

lemma He_one : He 1 = Polynomial.X := by rw [He_succ, He_zero]; simp

lemma He_derivative (n : ℕ) : (He (n + 1)).derivative = ((n + 1 : ℕ) : Polynomial ℝ) * He n := by
  induction n with
  | zero => simp [He_one, He_zero]
  | succ n ih =>
    rw [He_succ (n + 1), map_sub, Polynomial.derivative_mul, Polynomial.derivative_X, ih,
      Polynomial.derivative_mul, Polynomial.derivative_natCast, He_succ n]
    push_cast
    ring

/-- The three term recurrence `x He_n = He_{n+1} + n He_{n-1}`. -/
lemma X_mul_He (n : ℕ) : Polynomial.X * He n = He (n + 1) + (n : Polynomial ℝ) * He (n - 1) := by
  cases n with
  | zero => simp [He_zero, He_one]
  | succ n => rw [He_succ (n + 1), He_derivative, Nat.add_sub_cancel]; ring

lemma He_derivative' (n : ℕ) : (He n).derivative = (n : Polynomial ℝ) * He (n - 1) := by
  cases n with
  | zero => simp [He_zero]
  | succ n => rw [He_derivative, Nat.add_sub_cancel]

lemma He_raise (n : ℕ) (p : Polynomial ℝ) :
    ∫ x, (He (n + 1)).eval x * p.eval x ∂γ1 = ∫ x, (He n).eval x * p.derivative.eval x ∂γ1 := by
  have h := gaussian_stein (He n * p)
  have i1 := integrable_poly_gauss (Polynomial.X * (He n * p))
  have i2 := integrable_poly_gauss ((He n).derivative * p)
  have i3 := integrable_poly_gauss (He n * p.derivative)
  simp only [Polynomial.eval_mul, Polynomial.eval_X] at h i1 i2 i3
  rw [Polynomial.derivative_mul] at h
  simp only [Polynomial.eval_add, Polynomial.eval_mul] at h
  rw [integral_add i2 i3] at h
  have e : (fun x => (He (n + 1)).eval x * p.eval x) =
      fun x => x * ((He n).eval x * p.eval x) - (He n).derivative.eval x * p.eval x := by
    funext x; rw [He_succ]; simp; ring
  rw [e, integral_sub i1 i2, h]; ring

/-- `E[He_j He_k] = k!` if `j = k` and `0` otherwise, for `j, k ≥ 0`. -/
theorem hermite_orthogonal (j k : ℕ) :
    ∫ x, Polynomial.aeval x (Polynomial.hermite j) * Polynomial.aeval x (Polynomial.hermite k) ∂γ1 =
      if j = k then (k.factorial : ℝ) else 0 := by
  have e : ∀ (n : ℕ) (x : ℝ), Polynomial.aeval x (Polynomial.hermite n) = (He n).eval x := fun n x => by
    rw [He, Polynomial.eval_map, Polynomial.aeval_def, algebraMap_int_eq]
  simp only [e]
  induction j generalizing k with
  | zero =>
    cases k with
    | zero => simp [He_zero]
    | succ k =>
      have h := He_raise k 1
      simp only [Polynomial.eval_one, mul_one, Polynomial.derivative_one, Polynomial.eval_zero,
        mul_zero, integral_zero] at h
      simp [He_zero, h]
  | succ j ih =>
    rw [He_raise, He_derivative']
    cases k with
    | zero => simp
    | succ k =>
      simp only [Nat.add_sub_cancel, Polynomial.eval_mul, Polynomial.eval_natCast]
      have : (fun x => (He j).eval x * (((k + 1 : ℕ) : ℝ) * (He k).eval x)) =
          fun x => ((k + 1 : ℕ) : ℝ) * ((He j).eval x * (He k).eval x) := by funext x; ring
      rw [this, integral_const_mul, ih]
      by_cases hjk : j = k
      · subst hjk; simp [Nat.factorial_succ]
      · simp [hjk]

lemma integrable_poly_affine (p : Polynomial ℝ) (a s : ℝ) :
    Integrable (fun g : ℝ => p.eval (a + s * g)) γ1 := by
  have := integrable_poly_gauss (p.comp (Polynomial.C a + Polynomial.C s * Polynomial.X))
  simpa [Polynomial.eval_comp] using this

lemma stein_affine (p : Polynomial ℝ) (a s : ℝ) :
    ∫ g, g * p.eval (a + s * g) ∂γ1 = s * ∫ g, p.derivative.eval (a + s * g) ∂γ1 := by
  have h := gaussian_stein (p.comp (Polynomial.C a + Polynomial.C s * Polynomial.X))
  simp only [Polynomial.derivative_comp, Polynomial.derivative_add, Polynomial.derivative_C,
    Polynomial.derivative_mul, Polynomial.derivative_X, zero_mul, mul_one, zero_add, Polynomial.eval_mul,
    Polynomial.eval_C, Polynomial.eval_comp, Polynomial.eval_add, Polynomial.eval_X] at h
  rw [h, integral_const_mul]

lemma noise_He (ρ s : ℝ) (hs : s ^ 2 = 1 - ρ ^ 2) (x : ℝ) (k : ℕ) :
    ∫ g, (He k).eval (ρ * x + s * g) ∂γ1 = ρ ^ k * (He k).eval x := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    match k with
    | 0 => simp [He_zero]
    | n + 1 =>
      have hd : ∫ g, (He n).derivative.eval (ρ * x + s * g) ∂γ1 =
          (n : ℝ) * (ρ ^ (n - 1) * (He (n - 1)).eval x) := by
        simp only [He_derivative', Polynomial.eval_mul, Polynomial.eval_natCast]
        rw [integral_const_mul, ih (n - 1) (by omega)]
      have e : (fun g => (He (n + 1)).eval (ρ * x + s * g)) = fun g =>
          (ρ * x) * (He n).eval (ρ * x + s * g) + s * (g * (He n).eval (ρ * x + s * g)) -
            (He n).derivative.eval (ρ * x + s * g) := by
        funext g; rw [He_succ]; simp; ring
      have i1 := (integrable_poly_affine (He n) (ρ * x) s).const_mul (ρ * x)
      have i2 : Integrable (fun g => s * (g * (He n).eval (ρ * x + s * g))) γ1 := by
        have := integrable_poly_gauss
          (Polynomial.X * (He n).comp (Polynomial.C (ρ * x) + Polynomial.C s * Polynomial.X))
        simp only [Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_comp, Polynomial.eval_add,
          Polynomial.eval_C] at this
        exact this.const_mul s
      have i3 := integrable_poly_affine (He n).derivative (ρ * x) s
      have i12 : Integrable (fun g => ρ * x * (He n).eval (ρ * x + s * g) +
          s * (g * (He n).eval (ρ * x + s * g))) γ1 := i1.add i2
      rw [e, integral_sub i12 i3, integral_add i1 i2, integral_const_mul, integral_const_mul,
        stein_affine, ih n (by omega), hd]
      have hX : x * (He n).eval x = (He (n + 1)).eval x + n * (He (n - 1)).eval x := by
        have := congrArg (Polynomial.eval x) (X_mul_He n)
        simpa using this
      cases n with
      | zero => simp [He_zero, He_one]
      | succ m =>
        simp only [Nat.add_sub_cancel] at hX ⊢
        linear_combination (ρ ^ (m + 2)) * hX +
          (((m + 1 : ℕ) : ℝ) * ρ ^ m * (He m).eval x) * hs

/-- The noise kernel: `E[He_k(ρ x + √(1-ρ²) G)] = ρ^k He_k(x)`. -/
theorem hermite_noise_kernel (ρ x : ℝ) (hρ : ρ ^ 2 ≤ 1) (k : ℕ) :
    ∫ g, Polynomial.aeval (ρ * x + √(1 - ρ ^ 2) * g) (Polynomial.hermite k) ∂γ1 =
      ρ ^ k * Polynomial.aeval x (Polynomial.hermite k) := by
  have e : ∀ (x : ℝ), Polynomial.aeval x (Polynomial.hermite k) = (He k).eval x := fun x => by
    rw [He, Polynomial.eval_map, Polynomial.aeval_def, algebraMap_int_eq]
  simp only [e]
  exact noise_He ρ _ (Real.sq_sqrt (by linarith)) x k

/-! ## Gaussian integrals of polynomials in several variables -/

section Several

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

lemma eval_monomial_prod (α : ι →₀ ℕ) (c : ℝ) (y : ι → ℝ) :
    eval y (monomial α c) = c * ∏ i, y i ^ α i := by
  rw [eval_monomial, Finsupp.prod_fintype]
  intro i; simp

lemma integrable_mv (p : MvPolynomial ι ℝ) : Integrable (fun y => eval y p) (γN ι) := by
  induction p using MvPolynomial.induction_on' with
  | monomial α c =>
    simp only [eval_monomial_prod]
    exact (Integrable.fintype_prod (f := fun i (t : ℝ) => t ^ α i)
      fun i => integrable_pow_gauss (α i)).const_mul c
  | add p q hp hq => simpa [map_add, Pi.add_def] using hp.add hq

/-- The Gaussian expectation of a polynomial. -/
noncomputable def G (p : MvPolynomial ι ℝ) : ℝ := ∫ y, eval y p ∂(γN ι)

lemma G_add (p q : MvPolynomial ι ℝ) : G (p + q) = G p + G q := by
  simp only [G, map_add]
  exact integral_add (integrable_mv p) (integrable_mv q)

lemma G_C_mul (r : ℝ) (p : MvPolynomial ι ℝ) : G (C r * p) = r * G p := by
  simp only [G, map_mul, eval_C]
  exact integral_const_mul _ _

lemma G_sub (p q : MvPolynomial ι ℝ) : G (p - q) = G p - G q := by
  simp only [G, map_sub]
  exact integral_sub (integrable_mv p) (integrable_mv q)

lemma G_one : G (1 : MvPolynomial ι ℝ) = 1 := by
  simp [G]

lemma G_monomial (α : ι →₀ ℕ) (c : ℝ) : G (monomial α c) = c * ∏ i, ∫ t, t ^ α i ∂γ1 := by
  simp only [G, eval_monomial_prod]
  rw [integral_const_mul]
  exact congrArg (c * ·) (integral_fintype_prod_eq_prod (ι := ι) (𝕜 := ℝ) (μ := fun _ => γ1)
    (fun i (t : ℝ) => t ^ α i))

lemma moment_stein (n : ℕ) : ∫ t, t ^ (n + 1) ∂γ1 = n * ∫ t, t ^ (n - 1) ∂γ1 := by
  have h := gaussian_stein (Polynomial.X ^ n)
  simp only [Polynomial.eval_pow, Polynomial.eval_X, Polynomial.derivative_X_pow, Polynomial.eval_mul,
    Polynomial.eval_C] at h
  rw [integral_const_mul] at h
  simpa only [pow_succ'] using h

/-- Integration by parts in the variable `i`: `E[X_i p] = E[∂_i p]`. -/
lemma G_stein (i : ι) (p : MvPolynomial ι ℝ) : G (X i * p) = G (pderiv i p) := by
  induction p using MvPolynomial.induction_on' with
  | add p q hp hq => rw [mul_add, G_add, map_add, G_add, hp, hq]
  | monomial α c =>
    have h1 : X i * monomial α c = monomial (α + Finsupp.single i 1) c := by
      rw [X, monomial_mul, one_mul, add_comm]
    rw [h1, pderiv_monomial, G_monomial, G_monomial]
    have hsplit : ∀ β : ι →₀ ℕ, (∏ j, ∫ t, t ^ β j ∂γ1) =
        (∫ t, t ^ β i ∂γ1) * ∏ j ∈ univ.erase i, ∫ t, t ^ β j ∂γ1 := fun β =>
      (mul_prod_erase univ (fun j => ∫ t, t ^ β j ∂γ1) (mem_univ i)).symm
    rw [hsplit, hsplit (α - Finsupp.single i 1)]
    have e1 : (∏ j ∈ univ.erase i, ∫ t, t ^ (α + Finsupp.single i 1 : ι →₀ ℕ) j ∂γ1) =
        ∏ j ∈ univ.erase i, ∫ t, t ^ α j ∂γ1 := prod_congr rfl fun j hj => by
      rw [Finsupp.add_apply, Finsupp.single_eq_of_ne (ne_of_mem_erase hj), add_zero]
    have e2 : (∏ j ∈ univ.erase i, ∫ t, t ^ (α - Finsupp.single i 1 : ι →₀ ℕ) j ∂γ1) =
        ∏ j ∈ univ.erase i, ∫ t, t ^ α j ∂γ1 := prod_congr rfl fun j hj => by
      rw [Finsupp.tsub_apply, Finsupp.single_eq_of_ne (ne_of_mem_erase hj), Nat.sub_zero]
    rw [e1, e2, Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_eq_same, moment_stein]
    ring

/-! ## The correlated pair -/

/-- The expectation `E f(z, z')` with `z' = ρ z + s ξ` and `z, ξ` independent standard normal. -/
noncomputable def E2 (ρ s : ℝ) (f : (ι → ℝ) → (ι → ℝ) → ℝ) : ℝ :=
  ∫ p, f p.1 (ρ • p.1 + s • p.2) ∂((γN ι).prod (γN ι))

/-- Substitution `x = z`, `x' = ρ z + s ξ` in a polynomial of the pair. -/
noncomputable def sig (ρ s : ℝ) : MvPolynomial (ι ⊕ ι) ℝ →ₐ[ℝ] MvPolynomial (ι ⊕ ι) ℝ :=
  aeval (Sum.elim (fun i => X (Sum.inl i)) (fun i => C ρ * X (Sum.inl i) + C s * X (Sum.inr i)))

lemma eval_sig (ρ s : ℝ) (Φ : MvPolynomial (ι ⊕ ι) ℝ) (y : ι ⊕ ι → ℝ) :
    eval y (sig ρ s Φ) = eval (Sum.elim (fun i => y (Sum.inl i))
      (fun i => ρ * y (Sum.inl i) + s * y (Sum.inr i))) Φ := by
  induction Φ using MvPolynomial.induction_on with
  | C a => simp [sig]
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p n hp =>
    simp only [map_mul, hp]
    congr 1
    cases n <;> simp [sig]

/-- The polynomial pair expectation. -/
noncomputable def P (ρ s : ℝ) (Φ : MvPolynomial (ι ⊕ ι) ℝ) : ℝ := G (sig ρ s Φ)

lemma sum_elim_measurePreserving : MeasurePreserving
    (MeasurableEquiv.sumPiEquivProdPi (fun _ : ι ⊕ ι => ℝ)) (γN (ι ⊕ ι)) ((γN ι).prod (γN ι)) :=
  measurePreserving_sumPiEquivProdPi (fun _ : ι ⊕ ι => γ1)

lemma integrand_sig (ρ s : ℝ) (Φ : MvPolynomial (ι ⊕ ι) ℝ) (y : ι ⊕ ι → ℝ) :
    eval (Sum.elim (MeasurableEquiv.sumPiEquivProdPi (fun _ : ι ⊕ ι => ℝ) y).1
      (ρ • (MeasurableEquiv.sumPiEquivProdPi (fun _ : ι ⊕ ι => ℝ) y).1 +
        s • (MeasurableEquiv.sumPiEquivProdPi (fun _ : ι ⊕ ι => ℝ) y).2)) Φ = eval y (sig ρ s Φ) := by
  rw [eval_sig]; rfl

lemma E2_eq_P (ρ s : ℝ) (Φ : MvPolynomial (ι ⊕ ι) ℝ) :
    E2 ρ s (fun x x' => eval (Sum.elim x x') Φ) = P ρ s Φ := by
  unfold E2 P G
  rw [← (sum_elim_measurePreserving (ι := ι)).integral_comp']
  exact integral_congr_ae (Filter.Eventually.of_forall fun y => integrand_sig ρ s Φ y)

lemma integrable_pair (ρ s : ℝ) (Φ : MvPolynomial (ι ⊕ ι) ℝ) :
    Integrable (fun p : (ι → ℝ) × (ι → ℝ) => eval (Sum.elim p.1 (ρ • p.1 + s • p.2)) Φ)
      ((γN ι).prod (γN ι)) := by
  refine ((sum_elim_measurePreserving (ι := ι)).integrable_comp_emb
    (MeasurableEquiv.measurableEmbedding _)).mp ?_
  exact (integrable_mv (sig ρ s Φ)).congr
    (Filter.Eventually.of_forall fun y => (integrand_sig ρ s Φ y).symm)

lemma P_add (ρ s : ℝ) (p q : MvPolynomial (ι ⊕ ι) ℝ) : P ρ s (p + q) = P ρ s p + P ρ s q := by
  simp only [P, map_add, G_add]

lemma P_sub (ρ s : ℝ) (p q : MvPolynomial (ι ⊕ ι) ℝ) : P ρ s (p - q) = P ρ s p - P ρ s q := by
  simp only [P, map_sub, G_sub]

lemma P_C_mul (ρ s r : ℝ) (p : MvPolynomial (ι ⊕ ι) ℝ) : P ρ s (C r * p) = r * P ρ s p := by
  have : sig ρ s (C r : MvPolynomial (ι ⊕ ι) ℝ) = C r := by simp [sig]
  simp only [P, map_mul, this, G_C_mul]

lemma P_zero (ρ s : ℝ) : P ρ s (0 : MvPolynomial (ι ⊕ ι) ℝ) = 0 := by
  simpa using P_C_mul ρ s 0 (0 : MvPolynomial (ι ⊕ ι) ℝ)

lemma P_sum {κ : Type*} (ρ s : ℝ) (S : Finset κ) (f : κ → MvPolynomial (ι ⊕ ι) ℝ) :
    P ρ s (∑ k ∈ S, f k) = ∑ k ∈ S, P ρ s (f k) := by
  induction S using Finset.cons_induction with
  | empty => simp [P_zero]
  | cons a S ha ih => simp [sum_cons, P_add, ih]

lemma pderiv_sig_inr (ρ s : ℝ) (i : ι) (Φ : MvPolynomial (ι ⊕ ι) ℝ) :
    pderiv (Sum.inr i) (sig ρ s Φ) = C s * sig ρ s (pderiv (Sum.inr i) Φ) := by
  induction Φ using MvPolynomial.induction_on with
  | C a => simp [sig]
  | add p q hp hq => simp only [map_add, hp, hq, mul_add]
  | mul_X p n hp =>
    have : pderiv (Sum.inr i) (sig ρ s (X n : MvPolynomial (ι ⊕ ι) ℝ)) =
        C s * sig ρ s (pderiv (Sum.inr i) (X n : MvPolynomial (ι ⊕ ι) ℝ)) := by
      rcases n with n | n
      · simp [sig, pderiv_X, Pi.single_apply]
      · by_cases h : n = i
        · subst h; simp [sig, pderiv_X]
        · simp [sig, pderiv_X, h]
    simp only [map_mul, pderiv_mul, map_add, hp, this]
    ring

lemma pderiv_sig_inl (ρ s : ℝ) (i : ι) (Φ : MvPolynomial (ι ⊕ ι) ℝ) :
    pderiv (Sum.inl i) (sig ρ s Φ) =
      sig ρ s (pderiv (Sum.inl i) Φ) + C ρ * sig ρ s (pderiv (Sum.inr i) Φ) := by
  induction Φ using MvPolynomial.induction_on with
  | C a => simp [sig]
  | add p q hp hq => simp only [map_add, hp, hq]; ring
  | mul_X p n hp =>
    have : pderiv (Sum.inl i) (sig ρ s (X n : MvPolynomial (ι ⊕ ι) ℝ)) =
        sig ρ s (pderiv (Sum.inl i) (X n : MvPolynomial (ι ⊕ ι) ℝ)) +
          C ρ * sig ρ s (pderiv (Sum.inr i) (X n : MvPolynomial (ι ⊕ ι) ℝ)) := by
      rcases n with n | n <;> by_cases h : n = i
      · subst h; simp [sig, pderiv_X]
      · simp [sig, pderiv_X, h]
      · subst h; simp [sig, pderiv_X]
      · simp [sig, pderiv_X, h]
    simp only [map_mul, pderiv_mul, map_add, hp, this]
    ring

/-- Integration by parts in the noise: `E[(x'_i - ρ x_i) Φ] = (1 - ρ²) E[∂_{x'_i} Φ]`. -/
lemma P_ibp_right (ρ s : ℝ) (i : ι) (Φ : MvPolynomial (ι ⊕ ι) ℝ) :
    P ρ s ((X (Sum.inr i) - C ρ * X (Sum.inl i)) * Φ) = s ^ 2 * P ρ s (pderiv (Sum.inr i) Φ) := by
  have e : sig ρ s ((X (Sum.inr i) - C ρ * X (Sum.inl i)) * Φ) =
      C s * (X (Sum.inr i) * sig ρ s Φ) := by
    have : sig ρ s (X (Sum.inr i) - C ρ * X (Sum.inl i) : MvPolynomial (ι ⊕ ι) ℝ) =
        C s * X (Sum.inr i) := by simp [sig]
    rw [map_mul, this]; ring
  unfold P
  rw [e, G_C_mul, G_stein, pderiv_sig_inr, G_C_mul]
  ring

/-- The same in the other direction: `E[(x_i - ρ x'_i) Φ] = (1 - ρ²) E[∂_{x_i} Φ]`. -/
lemma P_ibp_left (ρ s : ℝ) (hs : s ^ 2 = 1 - ρ ^ 2) (i : ι) (Φ : MvPolynomial (ι ⊕ ι) ℝ) :
    P ρ s ((X (Sum.inl i) - C ρ * X (Sum.inr i)) * Φ) = s ^ 2 * P ρ s (pderiv (Sum.inl i) Φ) := by
  have e : sig ρ s ((X (Sum.inl i) - C ρ * X (Sum.inr i)) * Φ) =
      C (s ^ 2) * (X (Sum.inl i) * sig ρ s Φ) - C (ρ * s) * (X (Sum.inr i) * sig ρ s Φ) := by
    have : sig ρ s (X (Sum.inl i) - C ρ * X (Sum.inr i) : MvPolynomial (ι ⊕ ι) ℝ) =
        C (s ^ 2) * X (Sum.inl i) - C (ρ * s) * X (Sum.inr i) := by
      have h : (C (s ^ 2) : MvPolynomial (ι ⊕ ι) ℝ) = 1 - C ρ * C ρ := by
        rw [hs, pow_two, map_sub, map_one, map_mul]
      simp only [sig, map_sub, map_mul, aeval_X, aeval_C, Sum.elim_inl, Sum.elim_inr,
        MvPolynomial.algebraMap_eq]
      rw [h]; ring
    rw [map_mul, this]; ring
  unfold P
  rw [e, G_sub, G_C_mul, G_C_mul, G_stein, G_stein, pderiv_sig_inl, pderiv_sig_inr, G_add,
    G_C_mul, G_C_mul]
  ring

/-- `E[(x_i Φ - ∂_i Φ)(x) ψ(x, x')] = ρ E[Φ ∂_{x'_i} ψ]` when `Φ` depends on `x` only and `ψ` on `x'` only. -/
lemma P_adjoint (ρ s : ℝ) (hs : s ^ 2 = 1 - ρ ^ 2) (h1 : 1 - ρ ^ 2 ≠ 0) (i : ι)
    (Φ Ψ : MvPolynomial (ι ⊕ ι) ℝ) (hΦ : pderiv (Sum.inr i) Φ = 0) (hΨ : pderiv (Sum.inl i) Ψ = 0) :
    P ρ s ((X (Sum.inl i) * Φ - pderiv (Sum.inl i) Φ) * Ψ) = ρ * P ρ s (Φ * pderiv (Sum.inr i) Ψ) := by
  have hl := P_ibp_left ρ s hs i (Φ * Ψ)
  have hr := P_ibp_right ρ s i (Φ * Ψ)
  rw [pderiv_mul, hΨ, mul_zero, add_zero] at hl
  rw [pderiv_mul, hΦ, zero_mul, zero_add] at hr
  have key : C (1 - ρ ^ 2) * (X (Sum.inl i) * (Φ * Ψ)) =
      (X (Sum.inl i) - C ρ * X (Sum.inr i)) * (Φ * Ψ) +
        C ρ * ((X (Sum.inr i) - C ρ * X (Sum.inl i)) * (Φ * Ψ)) := by
    have : (C (1 - ρ ^ 2) : MvPolynomial (ι ⊕ ι) ℝ) = 1 - C ρ * C ρ := by
      rw [pow_two, map_sub, map_one, map_mul]
    rw [this]; ring
  have h := congrArg (P ρ s) key
  rw [P_C_mul, P_add, P_C_mul, hl, hr, hs] at h
  have h' : P ρ s (X (Sum.inl i) * (Φ * Ψ)) =
      P ρ s (pderiv (Sum.inl i) Φ * Ψ) + ρ * P ρ s (Φ * pderiv (Sum.inr i) Ψ) :=
    mul_left_cancel₀ h1 (by rw [h]; ring)
  rw [sub_mul, mul_assoc, P_sub, h']; ring

/-! ## Hermite polynomials in several variables -/

/-- The product Hermite polynomial `He_a = ∏ᵢ He_{aᵢ}(Xᵢ)`. -/
noncomputable def HeN (a : ι → ℕ) : MvPolynomial ι ℝ := ∏ i, Polynomial.aeval (X i) (He (a i))

/-- `a! = ∏ᵢ aᵢ!`. -/
def mfact (a : ι → ℕ) : ℝ := ∏ i, ((a i).factorial : ℝ)

/-- `|a| = Σᵢ aᵢ`. -/
def deg (a : ι → ℕ) : ℕ := ∑ i, a i

lemma eval_aeval_X (y : ι → ℝ) (i : ι) (p : Polynomial ℝ) :
    eval y (Polynomial.aeval (X i : MvPolynomial ι ℝ) p) = p.eval (y i) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simp only [map_add, Polynomial.eval_add, hp, hq]
  | monomial n a => simp [Polynomial.aeval_monomial, Polynomial.eval_monomial]

lemma eval_HeN (a : ι → ℕ) (y : ι → ℝ) : eval y (HeN a) = ∏ i, (He (a i)).eval (y i) := by
  simp only [HeN, map_prod, eval_aeval_X]

/-- `E[He_a(z) He_b(z')] = ρ^|a| a! δ_ab` for `z' = ρ z + √(1-ρ²) ξ`. -/
theorem hermiteN_pair (ρ s : ℝ) (hs : s ^ 2 = 1 - ρ ^ 2) (a b : ι → ℕ) :
    E2 ρ s (fun x x' => eval x (HeN a) * eval x' (HeN b)) =
      if a = b then ρ ^ deg a * mfact a else 0 := by
  have hint : Integrable (fun p : (ι → ℝ) × (ι → ℝ) =>
      eval p.1 (HeN a) * eval (ρ • p.1 + s • p.2) (HeN b)) ((γN ι).prod (γN ι)) := by
    refine (integrable_pair ρ s (rename Sum.inl (HeN a) * rename Sum.inr (HeN b))).congr
      (Filter.Eventually.of_forall fun p => ?_)
    simp [eval_rename, Function.comp_def, Pi.add_def, Pi.smul_def]
  unfold E2
  rw [integral_prod _ hint]
  have inner : ∀ x : ι → ℝ, ∫ ξ, eval x (HeN a) * eval (ρ • x + s • ξ) (HeN b) ∂(γN ι) =
      ρ ^ deg b * ∏ i, ((He (a i)).eval (x i) * (He (b i)).eval (x i)) := by
    intro x
    simp only [eval_HeN]
    rw [integral_const_mul]
    have h := integral_fintype_prod_eq_prod (ι := ι) (𝕜 := ℝ) (μ := fun _ => γ1)
      (fun i (t : ℝ) => (He (b i)).eval (ρ * x i + s * t))
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rw [h]
    simp only [noise_He ρ s hs]
    rw [prod_mul_distrib, prod_pow_eq_pow_sum, prod_mul_distrib, deg]
    ring
  simp only [inner]
  have h := integral_fintype_prod_eq_prod (ι := ι) (𝕜 := ℝ) (μ := fun _ => γ1)
    (fun i (t : ℝ) => (He (a i)).eval t * (He (b i)).eval t)
  rw [integral_const_mul, h]
  have orth : ∀ i, ∫ t, (He (a i)).eval t * (He (b i)).eval t ∂γ1 =
      if a i = b i then ((b i).factorial : ℝ) else 0 := fun i => by
    have e : ∀ (n : ℕ) (x : ℝ), (He n).eval x = Polynomial.aeval x (Polynomial.hermite n) := fun n x => by
      rw [He, Polynomial.eval_map, Polynomial.aeval_def, algebraMap_int_eq]
    simp only [e]
    exact hermite_orthogonal _ _
  simp only [orth]
  split_ifs with hab
  · subst hab; simp [mfact]
  · obtain ⟨i, hi⟩ := Function.ne_iff.mp hab
    rw [prod_eq_zero (mem_univ i) (if_neg hi), mul_zero]

/-! ## Finite Hermite expansions -/

/-- The finite Hermite expansion with coefficients `c`. -/
noncomputable def expand (c : (ι → ℕ) →₀ ℝ) : MvPolynomial ι ℝ := ∑ a ∈ c.support, C (c a) * HeN a

lemma expand_eq_linear (c : (ι → ℕ) →₀ ℝ) : expand c = Finsupp.linearCombination ℝ HeN c := by
  rw [Finsupp.linearCombination_apply, Finsupp.sum]
  exact sum_congr rfl fun a _ => (MvPolynomial.C_mul' ..)

lemma expand_of_subset (c : (ι → ℕ) →₀ ℝ) (S : Finset (ι → ℕ)) (h : c.support ⊆ S) :
    expand c = ∑ a ∈ S, C (c a) * HeN a :=
  sum_subset h fun a _ ha => by simp [Finsupp.notMem_support_iff.mp ha]

lemma X_mul_HeN (i : ι) (a : ι → ℕ) :
    X i * HeN a = HeN (Function.update a i (a i + 1)) + (a i : ℝ) • HeN (Function.update a i (a i - 1)) := by
  have hsplit : ∀ m : ℕ, HeN (Function.update a i m) = Polynomial.aeval (X i : MvPolynomial ι ℝ) (He m) *
      ∏ j ∈ univ.erase i, Polynomial.aeval (X j : MvPolynomial ι ℝ) (He (a j)) := fun m => by
    unfold HeN
    rw [← mul_prod_erase univ _ (mem_univ i), Function.update_self]
    congr 1
    exact prod_congr rfl fun j hj => by rw [Function.update_of_ne (ne_of_mem_erase hj)]
  have h0 := hsplit (a i)
  rw [Function.update_eq_self] at h0
  have hX := congrArg (Polynomial.aeval (X i : MvPolynomial ι ℝ)) (X_mul_He (a i))
  simp only [map_mul, map_add, map_natCast, Polynomial.aeval_X] at hX
  rw [hsplit, hsplit, h0, ← mul_assoc, hX, Algebra.smul_def]
  simp only [map_natCast]
  ring

/-- Every polynomial is a finite Hermite expansion. -/
theorem exists_expand (p : MvPolynomial ι ℝ) : ∃ c : (ι → ℕ) →₀ ℝ, p = expand c := by
  set V := Submodule.span ℝ (Set.range (HeN (ι := ι))) with hV
  have hX : ∀ (i : ι) (q : MvPolynomial ι ℝ), q ∈ V → X i * q ∈ V := by
    intro i q hq
    induction hq using Submodule.span_induction with
    | mem q h =>
      obtain ⟨a, rfl⟩ := h
      rw [X_mul_HeN]
      exact add_mem (Submodule.subset_span ⟨_, rfl⟩)
        (Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, rfl⟩))
    | zero => simp
    | add x y _ _ hx hy => rw [mul_add]; exact add_mem hx hy
    | smul r x _ hx => rw [mul_smul_comm]; exact Submodule.smul_mem _ _ hx
  have h1 : (1 : MvPolynomial ι ℝ) ∈ V := by
    refine Submodule.subset_span ⟨0, ?_⟩
    simp [HeN, He_zero]
  have hall : ∀ q : MvPolynomial ι ℝ, ∀ r ∈ V, q * r ∈ V := by
    intro q
    induction q using MvPolynomial.induction_on with
    | C a => intro r hr; rw [C_mul']; exact Submodule.smul_mem _ _ hr
    | add p q hp hq => intro r hr; rw [add_mul]; exact add_mem (hp r hr) (hq r hr)
    | mul_X p i hp => intro r hr; rw [mul_assoc]; exact hp _ (hX i r hr)
  have hp : p ∈ V := by simpa using hall p 1 h1
  obtain ⟨c, hc⟩ := (Finsupp.mem_span_range_iff_exists_finsupp).mp hp
  refine ⟨c, ?_⟩
  rw [expand_eq_linear, Finsupp.linearCombination_apply]
  exact hc.symm

lemma P_HeN (ρ s : ℝ) (hs : s ^ 2 = 1 - ρ ^ 2) (a b : ι → ℕ) :
    P ρ s (rename Sum.inl (HeN a) * rename Sum.inr (HeN b)) =
      if a = b then ρ ^ deg a * mfact a else 0 := by
  rw [← E2_eq_P, ← hermiteN_pair ρ s hs]
  simp [eval_rename, Function.comp_def]

lemma P_expand (ρ s : ℝ) (hs : s ^ 2 = 1 - ρ ^ 2) (c d : (ι → ℕ) →₀ ℝ) (S : Finset (ι → ℕ))
    (hc : c.support ⊆ S) (hd : d.support ⊆ S) :
    P ρ s (rename Sum.inl (expand c) * rename Sum.inr (expand d)) =
      ∑ a ∈ S, ρ ^ deg a * mfact a * (c a * d a) := by
  rw [expand_of_subset c S hc, expand_of_subset d S hd]
  simp only [map_sum, map_mul, rename_C, sum_mul_sum, P_sum]
  refine sum_congr rfl fun a ha => ?_
  have : ∀ b, P ρ s (C (c a) * rename Sum.inl (HeN a) * (C (d b) * rename Sum.inr (HeN b))) =
      c a * d b * (if a = b then ρ ^ deg a * mfact a else 0) := fun b => by
    rw [show C (c a) * rename Sum.inl (HeN a) * (C (d b) * rename Sum.inr (HeN b)) =
      (C (c a * d b) : MvPolynomial (ι ⊕ ι) ℝ) * (rename Sum.inl (HeN a) * rename Sum.inr (HeN b)) by
      rw [map_mul]; ring, P_C_mul, P_HeN ρ s hs]
  simp only [this, mul_ite, mul_zero, sum_ite_eq, ha, if_true]
  ring

/-! ## The two marginals -/

/-- A normalized linear functional on polynomials that satisfies integration by parts is the Gaussian one. -/
lemma eq_G_of_stein (L : MvPolynomial ι ℝ →ₗ[ℝ] ℝ) (h1 : L 1 = 1)
    (hst : ∀ i p, L (X i * p) = L (pderiv i p)) (p : MvPolynomial ι ℝ) : L p = G p := by
  have mono : ∀ (n : ℕ) (α : ι →₀ ℕ), ∑ i, α i = n → L (monomial α 1) = G (monomial α 1) := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro α hα
      by_cases h0 : α = 0
      · subst h0; simp [h1, G_one]
      obtain ⟨i, hi⟩ := Finsupp.ne_iff.mp h0
      simp only [Finsupp.coe_zero, Pi.zero_apply] at hi
      set β := α - Finsupp.single i 1 with hβ
      have hle : Finsupp.single i 1 ≤ α := by
        rw [Finsupp.single_le_iff]; omega
      have hsum : β + Finsupp.single i 1 = α := tsub_add_cancel_of_le hle
      have e : monomial α (1 : ℝ) = X i * monomial β 1 := by
        rw [X, monomial_mul, one_mul, add_comm, hsum]
      rw [e, hst, G_stein, pderiv_monomial, one_mul]
      have e2 : monomial (β - Finsupp.single i 1) ((β i : ℕ) : ℝ) =
          ((β i : ℕ) : ℝ) • monomial (β - Finsupp.single i 1) (1 : ℝ) := by
        rw [smul_monomial, smul_eq_mul, mul_one]
      have hlt : ∑ j, (β - Finsupp.single i 1 : ι →₀ ℕ) j < n := by
        rw [← hα]
        refine sum_lt_sum (fun j _ => ?_) ⟨i, mem_univ i, ?_⟩
        · simp only [hβ, Finsupp.tsub_apply]; omega
        · simp only [hβ, Finsupp.tsub_apply, Finsupp.single_eq_same]; omega
      have := ih _ hlt (β - Finsupp.single i 1) rfl
      rw [e2, map_smul, this, smul_eq_mul, ← G_C_mul, C_mul']
  induction p using MvPolynomial.induction_on' with
  | monomial α c =>
    have e : monomial α c = c • monomial α (1 : ℝ) := by rw [smul_monomial, smul_eq_mul, mul_one]
    rw [e, map_smul, mono _ α rfl, smul_eq_mul, ← G_C_mul, C_mul']
  | add p q hp hq => rw [map_add, G_add, hp, hq]

lemma P_inl (ρ s : ℝ) (p : MvPolynomial ι ℝ) : P ρ s (rename Sum.inl p) = G p := by
  let L : MvPolynomial ι ℝ →ₗ[ℝ] ℝ :=
    { toFun := fun p => P ρ s (rename Sum.inl p)
      map_add' := fun p q => by rw [map_add, P_add]
      map_smul' := fun r p => by
        rw [← C_mul', map_mul, rename_C, P_C_mul]; rfl }
  refine eq_G_of_stein L ?_ (fun i q => ?_) p
  · change P ρ s (rename Sum.inl 1) = 1
    simp [P, G_one]
  · change P ρ s (rename Sum.inl (X i * q)) = P ρ s (rename Sum.inl (pderiv i q))
    have e : sig ρ s (rename Sum.inl (X i * q)) = X (Sum.inl i) * sig ρ s (rename Sum.inl q) := by
      rw [map_mul, map_mul, rename_X]; simp [sig]
    have hz : pderiv (Sum.inr i) (rename Sum.inl q : MvPolynomial (ι ⊕ ι) ℝ) = 0 := by
      apply pderiv_eq_zero_of_notMem_vars
      intro h
      obtain ⟨j, _, hj⟩ := mem_image.mp (vars_rename _ _ h)
      exact Sum.inl_ne_inr hj
    unfold P
    rw [e, G_stein, pderiv_sig_inl, hz, pderiv_rename Sum.inl_injective]
    simp

lemma P_inr (ρ s : ℝ) (hs : s ^ 2 = 1 - ρ ^ 2) (h1 : 1 - ρ ^ 2 ≠ 0) (p : MvPolynomial ι ℝ) :
    P ρ s (rename Sum.inr p) = G p := by
  let L : MvPolynomial ι ℝ →ₗ[ℝ] ℝ :=
    { toFun := fun p => P ρ s (rename Sum.inr p)
      map_add' := fun p q => by rw [map_add, P_add]
      map_smul' := fun r p => by
        rw [← C_mul', map_mul, rename_C, P_C_mul]; rfl }
  refine eq_G_of_stein L ?_ (fun i q => ?_) p
  · change P ρ s (rename Sum.inr 1) = 1
    simp [P, G_one]
  · change P ρ s (rename Sum.inr (X i * q)) = P ρ s (rename Sum.inr (pderiv i q))
    have hz : pderiv (Sum.inl i) (rename Sum.inr q : MvPolynomial (ι ⊕ ι) ℝ) = 0 := by
      apply pderiv_eq_zero_of_notMem_vars
      intro h
      obtain ⟨j, _, hj⟩ := mem_image.mp (vars_rename _ _ h)
      exact Sum.inr_ne_inl hj
    have h := P_adjoint ρ s hs h1 i 1 (rename Sum.inr q) (by simp) hz
    simp only [mul_one, one_mul, pderiv_one, sub_zero, pderiv_rename Sum.inr_injective] at h
    have hr := P_ibp_right ρ s i (rename Sum.inr q : MvPolynomial (ι ⊕ ι) ℝ)
    rw [pderiv_rename Sum.inr_injective, sub_mul, P_sub, mul_assoc, P_C_mul, h, hs] at hr
    rw [map_mul, rename_X]
    linear_combination hr

/-! ## The expected normalized loss -/

/-- Energy of the Hermite expansion with coefficients `c` in degree `k`, over the multi-indices in `S`. -/
def innerDeg (S : Finset (ι → ℕ)) (c d : ι → (ι → ℕ) →₀ ℝ) (k : ℕ) : ℝ :=
  ∑ a ∈ S with deg a = k, mfact a * ∑ i, c i a * d i a

/-- The multi-indices that occur in some coordinate. -/
def suppF (c : ι → (ι → ℕ) →₀ ℝ) : Finset (ι → ℕ) := univ.biUnion fun i => (c i).support

/-- The value of the field with coefficients `c`. -/
noncomputable def field (c : ι → (ι → ℕ) →₀ ℝ) (x : ι → ℝ) : ι → ℝ := fun i => eval x (expand (c i))

lemma support_sub_suppF (c : ι → (ι → ℕ) →₀ ℝ) (i : ι) : (c i).support ⊆ suppF c :=
  fun _ h => mem_biUnion.mpr ⟨i, mem_univ i, h⟩

lemma sum_by_degree (S : Finset (ι → ℕ)) (D : Finset ℕ) (hD : ∀ a ∈ S, deg a ∈ D) (w : ℕ → ℝ)
    (c d : ι → (ι → ℕ) →₀ ℝ) :
    ∑ k ∈ D, w k * innerDeg S c d k = ∑ i, ∑ a ∈ S, w (deg a) * mfact a * (c i a * d i a) := by
  rw [sum_comm, ← sum_fiberwise_of_maps_to hD]
  refine sum_congr rfl fun k _ => ?_
  rw [innerDeg, mul_sum]
  refine sum_congr rfl fun a ha => ?_
  rw [(mem_filter.mp ha).2, mul_sum, mul_sum]
  exact sum_congr rfl fun i _ => by ring

/-- Second moments of two fields across the pair: `E[v(z) · w(z')] = Σ_k ρ^k ⟨v_k, w_k⟩`. -/
lemma P_fields (ρ s : ℝ) (hs : s ^ 2 = 1 - ρ ^ 2) (c d : ι → (ι → ℕ) →₀ ℝ) (S : Finset (ι → ℕ))
    (hc : ∀ i, (c i).support ⊆ S) (hd : ∀ i, (d i).support ⊆ S) (D : Finset ℕ)
    (hD : ∀ a ∈ S, deg a ∈ D) :
    P ρ s (∑ i, rename Sum.inl (expand (c i)) * rename Sum.inr (expand (d i))) =
      ∑ k ∈ D, ρ ^ k * innerDeg S c d k := by
  rw [P_sum, sum_by_degree S D hD]
  exact sum_congr rfl fun i _ => P_expand ρ s hs _ _ S (hc i) (hd i)

/-- `E[v(z) · w(z)] = Σ_k ⟨v_k, w_k⟩`, so `innerDeg` is the inner product of the degree parts. -/
theorem gauss_inner (c d : ι → (ι → ℕ) →₀ ℝ) (S : Finset (ι → ℕ))
    (hc : ∀ i, (c i).support ⊆ S) (hd : ∀ i, (d i).support ⊆ S) (D : Finset ℕ)
    (hD : ∀ a ∈ S, deg a ∈ D) :
    ∫ x, ∑ i, field c x i * field d x i ∂(γN ι) = ∑ k ∈ D, innerDeg S c d k := by
  have h := P_fields (1 : ℝ) 0 (by ring) c d S hc hd D hD
  simp only [one_pow, one_mul] at h
  rw [← h, ← E2_eq_P]
  unfold E2
  have e : (fun p : (ι → ℝ) × (ι → ℝ) => eval (Sum.elim p.1 ((1 : ℝ) • p.1 + (0 : ℝ) • p.2))
      (∑ i, rename Sum.inl (expand (c i)) * rename Sum.inr (expand (d i)))) =
      fun p => (fun x => ∑ i, field c x i * field d x i) p.1 := by
    funext p
    simp [field, eval_rename, Function.comp_def]
  rw [e, integral_fun_fst (μ := γN ι) (ν := γN ι) (fun x => ∑ i, field c x i * field d x i)]
  simp

/-- The degree `k` part of the coefficients. -/
noncomputable def degPart (c : ι → (ι → ℕ) →₀ ℝ) (k : ℕ) : ι → (ι → ℕ) →₀ ℝ :=
  fun i => (c i).filter fun a => deg a = k

/-- `innerDeg S c d k` is `⟨c_k, d_k⟩` in `L²(γ)`, for the degree `k` parts `c_k, d_k` of the fields. -/
theorem gauss_inner_degPart (c d : ι → (ι → ℕ) →₀ ℝ) (S : Finset (ι → ℕ))
    (hc : ∀ i, (c i).support ⊆ S) (hd : ∀ i, (d i).support ⊆ S) (k : ℕ) :
    ∫ x, ∑ i, field (degPart c k) x i * field (degPart d k) x i ∂(γN ι) = innerDeg S c d k := by
  have hsub : ∀ (e : ι → (ι → ℕ) →₀ ℝ), (∀ i, (e i).support ⊆ S) →
      ∀ i, (degPart e k i).support ⊆ S.filter fun a => deg a = k := fun e he i a ha => by
    rw [degPart, Finsupp.support_filter, mem_filter] at ha
    exact mem_filter.mpr ⟨he i ha.1, ha.2⟩
  rw [gauss_inner _ _ _ (hsub c hc) (hsub d hd) {k} fun a ha => mem_singleton.mpr (mem_filter.mp ha).2,
    sum_singleton, innerDeg, innerDeg, filter_filter]
  simp only [and_self]
  refine sum_congr rfl fun a ha => ?_
  have h := (mem_filter.mp ha).2
  simp [degPart, h]

/-- The expected normalized loss of an encoder with finitely many Hermite terms:
`E[|h(z) - h(z')|² - (1 - ρ)(|h(z)|² + |h(z')|²)] = 2 Σ_k (ρ - ρ^k) E_k(h)`. -/
theorem loss_hermite (ρ : ℝ) (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (c : ι → (ι → ℕ) →₀ ℝ) :
    E2 ρ (√(1 - ρ ^ 2)) (fun x x' =>
        ∑ i, (field c x i - field c x' i) ^ 2 -
          (1 - ρ) * (∑ i, field c x i ^ 2 + ∑ i, field c x' i ^ 2)) =
      2 * ∑ k ∈ (suppF c).image deg, (ρ - ρ ^ k) * innerDeg (suppF c) c c k := by
  have h1 : 1 - ρ ^ 2 ≠ 0 := by nlinarith
  have hs : (√(1 - ρ ^ 2)) ^ 2 = 1 - ρ ^ 2 := Real.sq_sqrt (by nlinarith)
  set s := √(1 - ρ ^ 2)
  set S := suppF c
  have hc : ∀ i, (c i).support ⊆ S := support_sub_suppF c
  have hD : ∀ a ∈ S, deg a ∈ S.image deg := fun a ha => mem_image_of_mem _ ha
  set A : MvPolynomial (ι ⊕ ι) ℝ := ∑ i, rename Sum.inl (expand (c i) * expand (c i)) with hA
  set B : MvPolynomial (ι ⊕ ι) ℝ := ∑ i, rename Sum.inr (expand (c i) * expand (c i)) with hB
  set M : MvPolynomial (ι ⊕ ι) ℝ := ∑ i, rename Sum.inl (expand (c i)) * rename Sum.inr (expand (c i))
    with hM
  have e : (fun x x' : ι → ℝ => ∑ i, (field c x i - field c x' i) ^ 2 -
      (1 - ρ) * (∑ i, field c x i ^ 2 + ∑ i, field c x' i ^ 2)) =
      fun x x' => eval (Sum.elim x x') (C ρ * (A + B) - C 2 * M) := by
    funext x x'
    simp only [hA, hB, hM, field, map_sub, map_mul, map_add, map_sum, eval_C, eval_rename,
      Sum.elim_comp_inl, Sum.elim_comp_inr, mul_sum, ← sum_add_distrib, ← sum_sub_distrib]
    exact sum_congr rfl fun i _ => by ring
  rw [e, E2_eq_P, P_sub, P_C_mul, P_C_mul, P_add]
  have hG : ∑ i, G (expand (c i) * expand (c i)) = ∑ k ∈ S.image deg, innerDeg S c c k := by
    rw [← gauss_inner c c S hc hc _ hD]
    have : (fun x => ∑ i, field c x i * field c x i) =
        fun x => eval x (∑ i, expand (c i) * expand (c i)) := by
      funext x; simp [field]
    rw [this, integral_congr_ae (Filter.Eventually.of_forall fun x => by rw [map_sum])]
    rw [integral_finsetSum _ fun i _ => integrable_mv _]
    rfl
  have hPA : P ρ s A = ∑ k ∈ S.image deg, innerDeg S c c k := by
    rw [hA, P_sum, ← hG]; exact sum_congr rfl fun i _ => P_inl _ _ _
  have hPB : P ρ s B = ∑ k ∈ S.image deg, innerDeg S c c k := by
    rw [hB, P_sum, ← hG]; exact sum_congr rfl fun i _ => P_inr _ _ hs h1 _
  rw [hPA, hPB, hM, P_fields ρ s hs c c S hc hc _ hD]
  simp only [mul_add, mul_sum, ← sum_add_distrib, ← sum_sub_distrib]
  exact sum_congr rfl fun k _ => by ring

/-! ## Fisher information -/

/-- A polynomial field preserves the standard normal law: `div v(z) = z · v(z)` for all `z`. -/
def GammaPreserving (v : ι → MvPolynomial ι ℝ) : Prop :=
  ∀ z : ι → ℝ, ∑ i, eval z (pderiv i (v i)) = ∑ i, z i * eval z (v i)

/-- `pderiv` is the partial derivative of the polynomial function. -/
lemma hasDerivAt_eval (p : MvPolynomial ι ℝ) (z : ι → ℝ) (i : ι) :
    HasDerivAt (fun t : ℝ => eval (Function.update z i t) p) (eval z (pderiv i p)) (z i) := by
  induction p using MvPolynomial.induction_on with
  | C a => simpa using hasDerivAt_const (z i) a
  | add p q hp hq =>
    simp only [map_add]; exact hp.add hq
  | mul_X p n hp =>
    have hX : HasDerivAt (fun t : ℝ => Function.update z i t n) (eval z (pderiv i (X n))) (z i) := by
      by_cases h : n = i
      · subst h
        simp only [Function.update_self, pderiv_X_self, map_one]
        exact hasDerivAt_id' (z n)
      · simp only [Function.update_of_ne h, pderiv_X_of_ne h, map_zero]
        exact hasDerivAt_const (z i) (z n)
    have := hp.mul hX
    simp only [Function.update_eq_self] at this
    simp only [map_mul, eval_X, pderiv_mul, map_add]
    exact this

/-- The pair score along a field (first order in the deformation). -/
noncomputable def pairScore (ρ : ℝ) (v : ι → MvPolynomial ι ℝ) (x x' : ι → ℝ) : ℝ :=
  score (E := EuclideanSpace ℝ ι) ρ (WithLp.toLp 2 x) (WithLp.toLp 2 x')
    (WithLp.toLp 2 fun i => eval x (v i)) (WithLp.toLp 2 fun i => eval x' (v i))

/-- The part of the score that is odd in the noise, seen from `x`. -/
noncomputable def Aa (ρ : ℝ) (v : ι → MvPolynomial ι ℝ) : MvPolynomial (ι ⊕ ι) ℝ :=
  ∑ i, (X (Sum.inr i) - C ρ * X (Sum.inl i)) * rename Sum.inl (v i)

/-- The same seen from `x'`. -/
noncomputable def Bb (ρ : ℝ) (v : ι → MvPolynomial ι ℝ) : MvPolynomial (ι ⊕ ι) ℝ :=
  ∑ i, (X (Sum.inl i) - C ρ * X (Sum.inr i)) * rename Sum.inr (v i)

lemma pairScore_eq (ρ : ℝ) (v : ι → MvPolynomial ι ℝ) (x x' : ι → ℝ) :
    pairScore ρ v x x' = -ρ * eval (Sum.elim x x') (Aa ρ v + Bb ρ v) / (1 - ρ ^ 2) := by
  unfold pairScore score
  congr 2
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Aa, Bb, map_add, map_sum, map_mul,
    map_sub, eval_X, eval_C, eval_rename, Sum.elim_inl, Sum.elim_inr, Sum.elim_comp_inl,
    Sum.elim_comp_inr, mul_sum, ← sum_add_distrib, ← sum_sub_distrib]
  exact sum_congr rfl fun i _ => by ring

omit [Fintype ι] in
lemma pderiv_inr_rename_inl (i : ι) (q : MvPolynomial ι ℝ) :
    pderiv (Sum.inr i) (rename Sum.inl q : MvPolynomial (ι ⊕ ι) ℝ) = 0 := by
  classical
  apply pderiv_eq_zero_of_notMem_vars
  intro h
  obtain ⟨j, _, hj⟩ := mem_image.mp (vars_rename _ _ h)
  exact Sum.inl_ne_inr hj

omit [Fintype ι] in
lemma pderiv_inl_rename_inr (i : ι) (q : MvPolynomial ι ℝ) :
    pderiv (Sum.inl i) (rename Sum.inr q : MvPolynomial (ι ⊕ ι) ℝ) = 0 := by
  classical
  apply pderiv_eq_zero_of_notMem_vars
  intro h
  obtain ⟨j, _, hj⟩ := mem_image.mp (vars_rename _ _ h)
  exact Sum.inr_ne_inl hj

omit [Fintype ι] in
lemma pderiv_comm' (i j : ι) (p : MvPolynomial ι ℝ) : pderiv i (pderiv j p) = pderiv j (pderiv i p) := by
  classical
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p n hp =>
    have h0 : ∀ a b : ι, pderiv a (pderiv b (X n : MvPolynomial ι ℝ)) = 0 := fun a b => by
      rw [pderiv_X]
      by_cases h : n = b
      · subst h; simp
      · simp [h]
    simp only [pderiv_mul, map_add, h0, hp]
    ring

/-- For a `γ`-preserving field, `Σᵢ (xᵢ - ∂ᵢ) ∂ⱼ vᵢ = -vⱼ`. -/
lemma adjoint_identity (v : ι → MvPolynomial ι ℝ) (hv : GammaPreserving v) (j : ι) :
    ∑ i, (X i * pderiv j (v i) - pderiv i (pderiv j (v i))) = -v j := by
  have hp : ∑ i, pderiv i (v i) = ∑ i, X i * v i :=
    MvPolynomial.funext fun z => by simpa using hv z
  have h := congrArg (pderiv j) hp
  simp only [map_sum, pderiv_mul, pderiv_X, sum_add_distrib, Pi.single_apply, ite_mul, one_mul,
    zero_mul, sum_ite_eq', mem_univ, if_true] at h
  have h' : ∑ i, pderiv i (pderiv j (v i)) = v j + ∑ i, X i * pderiv j (v i) := by
    rw [sum_congr rfl fun i _ => pderiv_comm' i j (v i)]; exact h
  rw [sum_sub_distrib, h']; ring

lemma P_Aa_Aa (ρ s : ℝ) (v w : ι → MvPolynomial ι ℝ) :
    P ρ s (Aa ρ v * Aa ρ w) = s ^ 2 * G (∑ i, v i * w i) := by
  have h : ∀ i, P ρ s ((X (Sum.inr i) - C ρ * X (Sum.inl i)) * rename Sum.inl (v i) * Aa ρ w) =
      s ^ 2 * P ρ s (rename Sum.inl (v i * w i)) := fun i => by
    rw [mul_assoc, P_ibp_right]
    congr 2
    have hd : ∀ j, pderiv (Sum.inr i) ((X (Sum.inr j) - C ρ * X (Sum.inl j)) *
        rename Sum.inl (w j) : MvPolynomial (ι ⊕ ι) ℝ) =
        if i = j then rename Sum.inl (w j) else 0 := fun j => by
      rw [pderiv_mul, pderiv_inr_rename_inl, mul_zero, add_zero, map_sub, pderiv_C_mul]
      by_cases hij : i = j
      · subst hij; simp [pderiv_X]
      · simp [pderiv_X, hij, Ne.symm hij]
    rw [pderiv_mul, pderiv_inr_rename_inl, zero_mul, zero_add, Aa, map_sum]
    simp only [hd, sum_ite_eq, mem_univ, if_true]
    rw [map_mul]
  calc P ρ s (Aa ρ v * Aa ρ w)
      = ∑ i, P ρ s ((X (Sum.inr i) - C ρ * X (Sum.inl i)) * rename Sum.inl (v i) * Aa ρ w) := by
        rw [show Aa ρ v * Aa ρ w = ∑ i, (X (Sum.inr i) - C ρ * X (Sum.inl i)) *
          rename Sum.inl (v i) * Aa ρ w from by rw [← sum_mul]; rfl, P_sum]
    _ = s ^ 2 * G (∑ i, v i * w i) := by
        simp only [h, P_inl, ← mul_sum]
        congr 1
        rw [G, integral_congr_ae (Filter.Eventually.of_forall fun x => by rw [map_sum]),
          integral_finsetSum _ fun i _ => integrable_mv _]
        rfl

lemma P_Bb_Bb (ρ s : ℝ) (hs : s ^ 2 = 1 - ρ ^ 2) (h1 : 1 - ρ ^ 2 ≠ 0) (v w : ι → MvPolynomial ι ℝ) :
    P ρ s (Bb ρ v * Bb ρ w) = s ^ 2 * G (∑ i, v i * w i) := by
  have h : ∀ i, P ρ s ((X (Sum.inl i) - C ρ * X (Sum.inr i)) * rename Sum.inr (v i) * Bb ρ w) =
      s ^ 2 * P ρ s (rename Sum.inr (v i * w i)) := fun i => by
    rw [mul_assoc, P_ibp_left ρ s hs]
    congr 2
    have hd : ∀ j, pderiv (Sum.inl i) ((X (Sum.inl j) - C ρ * X (Sum.inr j)) *
        rename Sum.inr (w j) : MvPolynomial (ι ⊕ ι) ℝ) =
        if i = j then rename Sum.inr (w j) else 0 := fun j => by
      rw [pderiv_mul, pderiv_inl_rename_inr, mul_zero, add_zero, map_sub, pderiv_C_mul]
      by_cases hij : i = j
      · subst hij; simp [pderiv_X]
      · simp [pderiv_X, hij, Ne.symm hij]
    rw [pderiv_mul, pderiv_inl_rename_inr, zero_mul, zero_add, Bb, map_sum]
    simp only [hd, sum_ite_eq, mem_univ, if_true]
    rw [map_mul]
  calc P ρ s (Bb ρ v * Bb ρ w)
      = ∑ i, P ρ s ((X (Sum.inl i) - C ρ * X (Sum.inr i)) * rename Sum.inr (v i) * Bb ρ w) := by
        rw [show Bb ρ v * Bb ρ w = ∑ i, (X (Sum.inl i) - C ρ * X (Sum.inr i)) *
          rename Sum.inr (v i) * Bb ρ w from by rw [← sum_mul]; rfl, P_sum]
    _ = s ^ 2 * G (∑ i, v i * w i) := by
        simp only [h, P_inr ρ s hs h1, ← mul_sum]
        congr 1
        rw [G, integral_congr_ae (Filter.Eventually.of_forall fun x => by rw [map_sum]),
          integral_finsetSum _ fun i _ => integrable_mv _]
        rfl

/-- The cross term: `ρ E[A_v B_w] = -(1 - ρ²) E[v(x) · w(x')]` for `γ`-preserving `v`. -/
lemma P_Aa_Bb (ρ s : ℝ) (hs : s ^ 2 = 1 - ρ ^ 2) (h1 : 1 - ρ ^ 2 ≠ 0) (v w : ι → MvPolynomial ι ℝ)
    (hv : GammaPreserving v) :
    ρ * P ρ s (Aa ρ v * Bb ρ w) =
      -s ^ 2 * P ρ s (∑ i, rename Sum.inl (v i) * rename Sum.inr (w i)) := by
  set V := fun i => (rename Sum.inl (v i) : MvPolynomial (ι ⊕ ι) ℝ) with hV
  set W := fun i => (rename Sum.inr (w i) : MvPolynomial (ι ⊕ ι) ℝ) with hW
  -- integration by parts in the noise
  have step1 : ∀ i, P ρ s ((X (Sum.inr i) - C ρ * X (Sum.inl i)) * V i * Bb ρ w) =
      s ^ 2 * ∑ j, (P ρ s ((X (Sum.inl j) - C ρ * X (Sum.inr j)) * (V i * pderiv (Sum.inr i) (W j)))
        - ρ * P ρ s (if i = j then V i * W j else 0)) := by
    intro i
    rw [mul_assoc, P_ibp_right]
    congr 1
    have hd : ∀ j, V i * pderiv (Sum.inr i) ((X (Sum.inl j) - C ρ * X (Sum.inr j)) * W j) =
        (X (Sum.inl j) - C ρ * X (Sum.inr j)) * (V i * pderiv (Sum.inr i) (W j))
          - C ρ * (if i = j then V i * W j else 0) := fun j => by
      rw [pderiv_mul, map_sub, pderiv_C_mul]
      by_cases hij : i = j
      · subst hij; simp [pderiv_X]; ring
      · simp [pderiv_X, hij, Ne.symm hij]; ring
    have e : pderiv (Sum.inr i) (V i * Bb ρ w) =
        ∑ j, ((X (Sum.inl j) - C ρ * X (Sum.inr j)) * (V i * pderiv (Sum.inr i) (W j))
          - C ρ * (if i = j then V i * W j else 0)) := by
      rw [pderiv_mul, show pderiv (Sum.inr i) (V i) = 0 from pderiv_inr_rename_inl _ _, zero_mul,
        zero_add, show Bb ρ w = ∑ j, (X (Sum.inl j) - C ρ * X (Sum.inr j)) * W j from rfl, map_sum,
        mul_sum]
      exact sum_congr rfl fun j _ => hd j
    rw [e, P_sum]
    exact sum_congr rfl fun j _ => by rw [P_sub, P_C_mul]
  -- integration by parts in the first view
  have step2 : ∀ i j, P ρ s ((X (Sum.inl j) - C ρ * X (Sum.inr j)) * (V i * pderiv (Sum.inr i) (W j))) =
      s ^ 2 * P ρ s (rename Sum.inl (pderiv j (v i)) * rename Sum.inr (pderiv i (w j))) := by
    intro i j
    rw [P_ibp_left ρ s hs]
    congr 2
    rw [show pderiv (Sum.inr i) (W j) = rename Sum.inr (pderiv i (w j)) from
      pderiv_rename Sum.inr_injective _ _, pderiv_mul, pderiv_inl_rename_inr, mul_zero, add_zero,
      show pderiv (Sum.inl j) (V i) = rename Sum.inl (pderiv j (v i)) from
        pderiv_rename Sum.inl_injective _ _]
  -- the adjoint identity
  have step3 : ∀ j, ρ * ∑ i, P ρ s (rename Sum.inl (pderiv j (v i)) * rename Sum.inr (pderiv i (w j))) =
      -P ρ s (V j * W j) := by
    intro j
    have h : ∀ i, ρ * P ρ s (rename Sum.inl (pderiv j (v i)) * rename Sum.inr (pderiv i (w j))) =
        P ρ s (rename Sum.inl (X i * pderiv j (v i) - pderiv i (pderiv j (v i))) * W j) := fun i => by
      have := P_adjoint ρ s hs h1 i (rename Sum.inl (pderiv j (v i))) (W j)
        (pderiv_inr_rename_inl _ _) (pderiv_inl_rename_inr _ _)
      rw [show pderiv (Sum.inr i) (W j) = rename Sum.inr (pderiv i (w j)) from
        pderiv_rename Sum.inr_injective _ _, pderiv_rename Sum.inl_injective] at this
      rw [← this, map_sub, map_mul, rename_X]
    rw [mul_sum]
    simp only [h]
    rw [← P_sum, ← sum_mul, ← map_sum, adjoint_identity v hv, map_neg, neg_mul,
      show -(rename Sum.inl (v j) * W j) = C (-1) * (V j * W j) by simp [hV], P_C_mul]
    ring
  have total : P ρ s (Aa ρ v * Bb ρ w) =
      s ^ 2 * ∑ i, ∑ j, (s ^ 2 * P ρ s (rename Sum.inl (pderiv j (v i)) * rename Sum.inr (pderiv i (w j)))
        - ρ * P ρ s (if i = j then V i * W j else 0)) := by
    rw [show Aa ρ v * Bb ρ w = ∑ i, (X (Sum.inr i) - C ρ * X (Sum.inl i)) * V i * Bb ρ w from by
      rw [← sum_mul]; rfl, P_sum]
    simp only [step1, step2, ← mul_sum]
  have hdiag : ∑ i, ∑ j, P ρ s (if i = j then V i * W j else 0) = ∑ j, P ρ s (V j * W j) :=
    sum_congr rfl fun i _ => by
      rw [sum_eq_single i (fun j _ hj => by rw [if_neg hj.symm, P_zero]) (by simp), if_pos rfl]
  have hD : ρ * ∑ i, ∑ j, P ρ s (rename Sum.inl (pderiv j (v i)) * rename Sum.inr (pderiv i (w j))) =
      -∑ j, P ρ s (V j * W j) := by
    rw [sum_comm, mul_sum, ← sum_neg_distrib]
    exact sum_congr rfl fun j _ => step3 j
  rw [total, P_sum]
  simp only [sum_sub_distrib, ← mul_sum]
  rw [hdiag]
  linear_combination (s ^ 2) ^ 2 * hD - s ^ 2 * (∑ j, P ρ s (V j * W j)) * hs

/-- **Theorem 2.** For polynomial `γ`-preserving fields `v, w` with Hermite coefficients `c, d`,
`E[s_v s_w] = (ρ / (2 (1 - ρ²))) · 4 Σ_k (ρ - ρ^k) ⟨v_k, w_k⟩`. -/
theorem fisher_pure (ρ : ℝ) (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (c d : ι → (ι → ℕ) →₀ ℝ)
    (hv : GammaPreserving fun i => expand (c i)) (hw : GammaPreserving fun i => expand (d i))
    (S : Finset (ι → ℕ)) (hc : ∀ i, (c i).support ⊆ S) (hd : ∀ i, (d i).support ⊆ S)
    (D : Finset ℕ) (hD : ∀ a ∈ S, deg a ∈ D) :
    E2 ρ (√(1 - ρ ^ 2)) (fun x x' =>
        pairScore ρ (fun i => expand (c i)) x x' * pairScore ρ (fun i => expand (d i)) x x') =
      ρ / (2 * (1 - ρ ^ 2)) * (4 * ∑ k ∈ D, (ρ - ρ ^ k) * innerDeg S c d k) := by
  have h1 : 1 - ρ ^ 2 ≠ 0 := by nlinarith
  have hρ : ρ ≠ 0 := hρ0.ne'
  have hs : (√(1 - ρ ^ 2)) ^ 2 = 1 - ρ ^ 2 := Real.sq_sqrt (by nlinarith)
  set s := √(1 - ρ ^ 2)
  set v := fun i => expand (c i) with hvdef
  set w := fun i => expand (d i) with hwdef
  have e : (fun x x' : ι → ℝ => pairScore ρ v x x' * pairScore ρ w x x') =
      fun x x' => eval (Sum.elim x x')
        (C (ρ ^ 2 / (1 - ρ ^ 2) ^ 2) * ((Aa ρ v + Bb ρ v) * (Aa ρ w + Bb ρ w))) := by
    funext x x'
    rw [pairScore_eq, pairScore_eq, map_mul, map_mul, eval_C]
    generalize (1 - ρ ^ 2) = t
    ring
  rw [e, E2_eq_P, P_C_mul]
  have hBA : Bb ρ v * Aa ρ w = Aa ρ w * Bb ρ v := mul_comm _ _
  rw [show (Aa ρ v + Bb ρ v) * (Aa ρ w + Bb ρ w) =
    Aa ρ v * Aa ρ w + Aa ρ v * Bb ρ w + (Aa ρ w * Bb ρ v + Bb ρ v * Bb ρ w) by rw [← hBA]; ring,
    P_add, P_add, P_add, P_Aa_Aa, P_Bb_Bb ρ s hs h1]
  have cross1 := P_Aa_Bb ρ s hs h1 v w hv
  have cross2 := P_Aa_Bb ρ s hs h1 w v hw
  have m1 : P ρ s (∑ i, rename Sum.inl (v i) * rename Sum.inr (w i)) =
      ∑ k ∈ D, ρ ^ k * innerDeg S c d k := P_fields ρ s hs c d S hc hd D hD
  have m2 : P ρ s (∑ i, rename Sum.inl (w i) * rename Sum.inr (v i)) =
      ∑ k ∈ D, ρ ^ k * innerDeg S c d k := by
    have hsymm : ∀ k, innerDeg S d c k = innerDeg S c d k := fun k =>
      sum_congr rfl fun a _ => by simp only [mul_comm]
    rw [show (∑ k ∈ D, ρ ^ k * innerDeg S c d k) = ∑ k ∈ D, ρ ^ k * innerDeg S d c k by
      simp only [hsymm]]
    exact P_fields ρ s hs d c S hd hc D hD
  have m0 : G (∑ i, v i * w i) = ∑ k ∈ D, innerDeg S c d k := by
    rw [← gauss_inner c d S hc hd D hD]
    exact integral_congr_ae (Filter.Eventually.of_forall fun x => by
      simp [field, hvdef, hwdef])
  rw [m1] at cross1
  rw [m2] at cross2
  have c1 : P ρ s (Aa ρ v * Bb ρ w) = -s ^ 2 * (∑ k ∈ D, ρ ^ k * innerDeg S c d k) / ρ := by
    rw [← cross1]; field_simp
  have c2 : P ρ s (Aa ρ w * Bb ρ v) = -s ^ 2 * (∑ k ∈ D, ρ ^ k * innerDeg S c d k) / ρ := by
    rw [← cross2]; field_simp
  have hsum : ∑ k ∈ D, (ρ - ρ ^ k) * innerDeg S c d k =
      ρ * (∑ k ∈ D, innerDeg S c d k) - ∑ k ∈ D, ρ ^ k * innerDeg S c d k := by
    rw [mul_sum, ← sum_sub_distrib]
    exact sum_congr rfl fun k _ => by ring
  rw [c1, c2, m0, hs, hsum]
  field_simp
  ring

/-- Theorem 2 for arbitrary polynomial fields: they have finite Hermite expansions, and the formula holds. -/
theorem fisher_polynomial (ρ : ℝ) (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (v w : ι → MvPolynomial ι ℝ)
    (hv : GammaPreserving v) (hw : GammaPreserving w) :
    ∃ c d : ι → (ι → ℕ) →₀ ℝ, v = (fun i => expand (c i)) ∧ w = (fun i => expand (d i)) ∧
      E2 ρ (√(1 - ρ ^ 2)) (fun x x' => pairScore ρ v x x' * pairScore ρ w x x') =
        ρ / (2 * (1 - ρ ^ 2)) * (4 * ∑ k ∈ (suppF c ∪ suppF d).image deg,
          (ρ - ρ ^ k) * innerDeg (suppF c ∪ suppF d) c d k) := by
  choose c hc using fun i => exists_expand (v i)
  choose d hd using fun i => exists_expand (w i)
  obtain rfl : v = fun i => expand (c i) := funext hc
  obtain rfl : w = fun i => expand (d i) := funext hd
  exact ⟨c, d, rfl, rfl, fisher_pure ρ hρ0 hρ1 c d hv hw _
    (fun i => (support_sub_suppF c i).trans subset_union_left)
    (fun i => (support_sub_suppF d i).trans subset_union_right) _ fun a ha => mem_image_of_mem _ ha⟩

/-- A `γ`-preserving field of pure degree `0` vanishes. -/
lemma coeff_zero_of_degree_zero (c : ι → (ι → ℕ) →₀ ℝ) (hv : GammaPreserving fun i => expand (c i))
    (h0 : ∀ i, ∀ a ∈ (c i).support, deg a = 0) (i : ι) : c i = 0 := by
  have hsub : ∀ j, (c j).support ⊆ {0} := fun j a ha => by
    have := h0 j a ha
    rw [deg, sum_eq_zero_iff] at this
    exact mem_singleton.mpr (funext fun k => this k (mem_univ k))
  have hC : ∀ j, expand (c j) = C (c j 0) := fun j => by
    rw [expand_of_subset (c j) {0} (hsub j), sum_singleton]
    simp [HeN, He_zero]
  have h := hv (Pi.single i 1)
  simp only [hC, pderiv_C, map_zero, sum_const_zero, eval_C] at h
  rw [sum_eq_single i (fun j _ hj => by simp [hj]) (by simp)] at h
  have h00 : c i 0 = 0 := by simpa using h.symm
  ext a
  by_cases ha : a ∈ (c i).support
  · rw [mem_singleton.mp (hsub i ha)]; simpa using h00
  · simpa using ha

/-- The squared norm `‖v‖² = E|v(z)|²`. -/
noncomputable def normSq (v : ι → MvPolynomial ι ℝ) : ℝ := ∫ x, ∑ i, eval x (v i) ^ 2 ∂(γN ι)

/-- Fisher information of a field of pure Hermite degree `k`:
`I_v = 2 ρ² (1 - ρ^(k-1)) ‖v‖² / (1 - ρ²)`. -/
theorem fisher_degree (ρ : ℝ) (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (k : ℕ) (c : ι → (ι → ℕ) →₀ ℝ)
    (hv : GammaPreserving fun i => expand (c i)) (hk : ∀ i, ∀ a ∈ (c i).support, deg a = k) :
    E2 ρ (√(1 - ρ ^ 2)) (fun x x' => pairScore ρ (fun i => expand (c i)) x x' ^ 2) =
      2 * ρ ^ 2 * (1 - ρ ^ (k - 1)) * normSq (fun i => expand (c i)) / (1 - ρ ^ 2) := by
  have hS : ∀ a ∈ suppF c, deg a ∈ ({k} : Finset ℕ) := fun a ha => by
    obtain ⟨i, _, hi⟩ := mem_biUnion.mp ha
    exact mem_singleton.mpr (hk i a hi)
  have hn : normSq (fun i => expand (c i)) = innerDeg (suppF c) c c k := by
    have h := gauss_inner c c (suppF c) (support_sub_suppF c) (support_sub_suppF c) {k} hS
    rw [sum_singleton] at h
    rw [← h]
    exact integral_congr_ae (Filter.Eventually.of_forall fun x => by simp [field, pow_two])
  have h := fisher_pure ρ hρ0 hρ1 c c hv hv (suppF c) (support_sub_suppF c) (support_sub_suppF c) {k} hS
  simp only [← pow_two, sum_singleton] at h
  rw [h, hn]
  have h1 : 1 - ρ ^ 2 ≠ 0 := by nlinarith
  cases k with
  | zero =>
    have h0 := coeff_zero_of_degree_zero c hv hk
    have : innerDeg (suppF c) c c 0 = 0 := sum_eq_zero fun a _ => by simp [h0]
    simp [this]
  | succ m =>
    rw [Nat.add_sub_cancel]
    field_simp
    ring

end Several

/-! ## Examples in two variables -/

/-- Coefficients of `v₂ = (z₁ z₂, 1 - z₁²) = (He_{(1,1)}, -He_{(2,0)})`. -/
noncomputable def cv2 : Fin 2 → (Fin 2 → ℕ) →₀ ℝ :=
  ![Finsupp.single ![1, 1] 1, Finsupp.single ![2, 0] (-1)]

/-- Coefficients of `u = (|z|² - 4) J z`, `J z = (-z₂, z₁)`. -/
noncomputable def cu : Fin 2 → (Fin 2 → ℕ) →₀ ℝ :=
  ![Finsupp.single ![2, 1] (-1) + Finsupp.single ![0, 3] (-1),
    Finsupp.single ![1, 2] 1 + Finsupp.single ![3, 0] 1]

lemma He_two : He 2 = Polynomial.X ^ 2 - 1 := by
  rw [He_succ, He_one, Polynomial.derivative_X]; ring

lemma He_three : He 3 = Polynomial.X ^ 3 - 3 * Polynomial.X := by
  rw [He_succ, He_two]
  simp [Polynomial.derivative_X_pow, Polynomial.C_eq_natCast]
  ring

lemma HeN_two (m n : ℕ) : HeN ![m, n] = Polynomial.aeval (X 0 : MvPolynomial (Fin 2) ℝ) (He m) *
    Polynomial.aeval (X 1 : MvPolynomial (Fin 2) ℝ) (He n) := by
  simp [HeN, Fin.prod_univ_two]

lemma expand_single (a : Fin 2 → ℕ) (r : ℝ) : expand (Finsupp.single a r) = C r * HeN a := by
  rw [expand_of_subset _ {a} Finsupp.support_single_subset, sum_singleton, Finsupp.single_eq_same]

lemma expand_add {ι : Type*} [Fintype ι] [DecidableEq ι] (c d : (ι → ℕ) →₀ ℝ) :
    expand (c + d) = expand c + expand d := by
  simp only [expand_eq_linear, map_add]

lemma expand_neg {ι : Type*} [Fintype ι] [DecidableEq ι] (c : (ι → ℕ) →₀ ℝ) :
    expand (-c) = -expand c := by
  simp only [expand_eq_linear, map_neg]

/-- The field `v₂` is `(z₁ z₂, 1 - z₁²)`. -/
lemma cv2_eq : (fun i => expand (cv2 i)) = ![X 0 * X 1, 1 - X 0 ^ 2] := by
  funext i
  fin_cases i
  · simp [cv2, expand_single, HeN_two, He_one]
  · simp [cv2, expand_neg, expand_single, HeN_two, He_zero, He_two]

/-- The field `u` is `(|z|² - 4) J z`. -/
lemma cu_eq : (fun i => expand (cu i)) =
    ![(X 0 ^ 2 + X 1 ^ 2 - 4) * (-X 1), (X 0 ^ 2 + X 1 ^ 2 - 4) * X 0] := by
  have h3 : ∀ p : MvPolynomial (Fin 2) ℝ, Polynomial.aeval p (He 3) = p ^ 3 - 3 * p := fun p => by
    rw [He_three]; simp [map_ofNat]
  have h2 : ∀ p : MvPolynomial (Fin 2) ℝ, Polynomial.aeval p (He 2) = p ^ 2 - 1 := fun p => by
    rw [He_two]; simp
  funext i
  fin_cases i <;>
    simp [cu, expand_add, expand_neg, expand_single, HeN_two, He_zero, He_one, h2, h3] <;> ring

lemma v2_preserving : GammaPreserving fun i => expand (cv2 i) := by
  intro z
  rw [cv2_eq]
  have : (fun i => expand (cv2 i)) = _ := cv2_eq
  simp [Fin.sum_univ_two, pderiv_mul, pderiv_X, pderiv_pow]
  ring

lemma u_preserving : GammaPreserving fun i => expand (cu i) := by
  intro z
  rw [cu_eq]
  have h4 : ∀ i : Fin 2, pderiv i (4 : MvPolynomial (Fin 2) ℝ) = 0 := fun i => by
    rw [show (4 : MvPolynomial (Fin 2) ℝ) = C 4 by rw [map_ofNat], pderiv_C]
  simp [Fin.sum_univ_two, pderiv_mul, pderiv_X, pderiv_pow, h4]
  ring

lemma v2_degree : ∀ i, ∀ a ∈ (cv2 i).support, deg a = 2 := by
  intro i a ha
  fin_cases i <;> simp [cv2] at ha <;> subst ha <;> simp [deg, Fin.sum_univ_two]

lemma u_degree : ∀ i, ∀ a ∈ (cu i).support, deg a = 3 := by
  have key : ∀ (b b' : Fin 2 → ℕ) (r r' : ℝ), deg b = 3 → deg b' = 3 →
      ∀ a ∈ (Finsupp.single b r + Finsupp.single b' r').support, deg a = 3 := by
    intro b b' r r' hb hb' a ha
    rcases mem_union.mp (Finsupp.support_add ha) with h | h
    · rw [mem_singleton.mp (Finsupp.support_single_subset h)]; exact hb
    · rw [mem_singleton.mp (Finsupp.support_single_subset h)]; exact hb'
  intro i
  fin_cases i <;> exact key _ _ _ _ (by simp [deg, Fin.sum_univ_two]) (by simp [deg, Fin.sum_univ_two])

lemma HeN_sq_integral (a b : Fin 2 → ℕ) :
    G (HeN a * HeN b) = if a = b then mfact a else 0 := by
  have h := P_HeN (ι := Fin 2) 1 0 (by ring) a b
  simp only [one_pow, one_mul] at h
  rw [← h, ← E2_eq_P]
  unfold E2
  have e : (fun p : (Fin 2 → ℝ) × (Fin 2 → ℝ) => eval (Sum.elim p.1 ((1 : ℝ) • p.1 + (0 : ℝ) • p.2))
      (rename Sum.inl (HeN a) * rename Sum.inr (HeN b))) = fun p => (fun x => eval x (HeN a * HeN b)) p.1 := by
    funext p; simp [eval_rename, Function.comp_def]
  rw [e, integral_fun_fst (μ := γN (Fin 2)) (ν := γN (Fin 2)) (fun x => eval x (HeN a * HeN b))]
  simp [G]

lemma normSq_eq (c : Fin 2 → (Fin 2 → ℕ) →₀ ℝ) :
    normSq (fun i => expand (c i)) = ∑ a ∈ suppF c, mfact a * ∑ i, c i a * c i a := by
  have h := gauss_inner c c (suppF c) (support_sub_suppF c) (support_sub_suppF c) ((suppF c).image deg)
    fun a ha => mem_image_of_mem _ ha
  have h2 := sum_by_degree (suppF c) ((suppF c).image deg) (fun a ha => mem_image_of_mem _ ha)
    (fun _ => 1) c c
  simp only [one_mul] at h2
  rw [h2, sum_comm] at h
  simp only [← mul_sum] at h
  rw [← h]
  exact integral_congr_ae (Filter.Eventually.of_forall fun x => by simp [field, pow_two])

lemma normSq_v2 : normSq (fun i => expand (cv2 i)) = 3 := by
  have h0 : normSq (fun i => expand (cv2 i)) =
      G (HeN ![1, 1] * HeN ![1, 1]) + G (HeN ![2, 0] * HeN ![2, 0]) := by
    rw [← G_add]
    exact integral_congr_ae (Filter.Eventually.of_forall fun x => by
      simp [cv2, expand_neg, expand_single, Fin.sum_univ_two, pow_two])
  rw [h0, HeN_sq_integral, HeN_sq_integral, if_pos rfl, if_pos rfl]
  norm_num [mfact, Fin.prod_univ_two, Nat.factorial]

lemma normSq_u : normSq (fun i => expand (cu i)) = 16 := by
  have h0 : normSq (fun i => expand (cu i)) =
      G ((HeN ![2, 1] * HeN ![2, 1] + HeN ![2, 1] * HeN ![0, 3] + HeN ![0, 3] * HeN ![2, 1] +
          HeN ![0, 3] * HeN ![0, 3]) +
        (HeN ![1, 2] * HeN ![1, 2] + HeN ![1, 2] * HeN ![3, 0] + HeN ![3, 0] * HeN ![1, 2] +
          HeN ![3, 0] * HeN ![3, 0])) := by
    refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    simp [cu, expand_add, expand_neg, expand_single, Fin.sum_univ_two]
    ring
  have n1 : (![2, 1] : Fin 2 → ℕ) ≠ ![0, 3] := fun h => by simpa using congrFun h 0
  have n2 : (![1, 2] : Fin 2 → ℕ) ≠ ![3, 0] := fun h => by simpa using congrFun h 0
  simp only [h0, G_add, HeN_sq_integral, if_pos, if_neg n1, if_neg n1.symm, if_neg n2, if_neg n2.symm]
  norm_num [mfact, Fin.prod_univ_two, Nat.factorial]

/-- The degree two example: `‖v₂‖² = 3` and `I = 6 ρ² / (1 + ρ)`. -/
theorem fisher_v2 (ρ : ℝ) (hρ0 : 0 < ρ) (hρ1 : ρ < 1) :
    normSq (fun i => expand (cv2 i)) = 3 ∧
      E2 ρ (√(1 - ρ ^ 2)) (fun x x' => pairScore ρ (fun i => expand (cv2 i)) x x' ^ 2) =
        6 * ρ ^ 2 / (1 + ρ) := by
  refine ⟨normSq_v2, ?_⟩
  rw [fisher_degree ρ hρ0 hρ1 2 cv2 v2_preserving v2_degree, normSq_v2]
  have a : 1 - ρ ^ 2 ≠ 0 := by nlinarith
  have b : 1 + ρ ≠ 0 := by linarith
  rw [div_eq_div_iff a b]; ring

/-- The degree three example: `‖u‖² = 16` and `I = 32 ρ²`. -/
theorem fisher_u (ρ : ℝ) (hρ0 : 0 < ρ) (hρ1 : ρ < 1) :
    normSq (fun i => expand (cu i)) = 16 ∧
      E2 ρ (√(1 - ρ ^ 2)) (fun x x' => pairScore ρ (fun i => expand (cu i)) x x' ^ 2) = 32 * ρ ^ 2 := by
  refine ⟨normSq_u, ?_⟩
  rw [fisher_degree ρ hρ0 hρ1 3 cu u_preserving u_degree, normSq_u]
  have a : 1 - ρ ^ 2 ≠ 0 := by nlinarith
  rw [show (3 - 1 : ℕ) = 2 by norm_num]
  field_simp
  norm_num

/-! ## Non-vacuity -/

/-- The two examples are `γ`-preserving with nonzero information `E[s_v²]`, so the hypotheses of
`fisher_pure` hold together and both sides are positive. -/
theorem fisher_nonvacuous :
    GammaPreserving (fun i => expand (cu i)) ∧
      E2 (1 / 2) (√(1 - (1 / 2) ^ 2)) (fun x x' => pairScore (1 / 2) (fun i => expand (cu i)) x x' ^ 2) = 8 := by
  refine ⟨u_preserving, ?_⟩
  rw [(fisher_u (1 / 2) (by norm_num) (by norm_num)).2]; norm_num

/-- The hypothesis `γ`-preserving is not automatic: the constant field `(1, 0)` fails it. -/
theorem not_preserving_const : ¬ GammaPreserving (ι := Fin 2) ![1, 0] := by
  intro h
  have := h ![1, 0]
  simp [Fin.sum_univ_two] at this

/-- The expected normalized loss of `v₂` as an encoder at `ρ = 1/2` is the nonzero value `3/2`. -/
theorem loss_nonvacuous :
    E2 (1 / 2) (√(1 - (1 / 2) ^ 2)) (fun x x' =>
      ∑ i, (field cv2 x i - field cv2 x' i) ^ 2 -
        (1 - 1 / 2) * (∑ i, field cv2 x i ^ 2 + ∑ i, field cv2 x' i ^ 2)) = 3 / 2 := by
  rw [loss_hermite (1 / 2) (by norm_num) (by norm_num) cv2]
  have hS : ∀ a ∈ suppF cv2, deg a = 2 := fun a ha => by
    obtain ⟨i, _, hi⟩ := mem_biUnion.mp ha
    exact v2_degree i a hi
  have h3 : ∑ a ∈ suppF cv2, mfact a * ∑ i, cv2 i a * cv2 i a = 3 := by
    rw [← normSq_eq, normSq_v2]
  have hne : (suppF cv2).Nonempty := by
    refine ⟨![1, 1], mem_biUnion.mpr ⟨0, mem_univ _, ?_⟩⟩
    simp [cv2]
  have himg : (suppF cv2).image deg = {2} := by
    ext k
    simp only [mem_image, mem_singleton]
    constructor
    · rintro ⟨a, ha, rfl⟩; exact hS a ha
    · rintro rfl
      obtain ⟨a, ha⟩ := hne
      exact ⟨a, ha, hS a ha⟩
  rw [himg, sum_singleton, innerDeg, filter_true_of_mem hS, h3]
  norm_num

end FinIdent
