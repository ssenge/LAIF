import Mathlib

/-!
# LeJEPA with a finite SIGReg weight: total collapse

For a direction `θ` and an embedding `X : Ω → ℝ^M`, the SIGReg statistic for the Gaussian weight `e^{-t²/2}`
is, up to the factor `√(2π)/2`, the squared maximum mean discrepancy of `θ ⬝ X` from `N(0, 1)` for the kernel
`k(a, b) = e^{-(a-b)²/2}`:

  `stat(Y) = E e^{-(Y - Y')²/2} - 2 E e^{-Y²/4}/√2 + 1/√3`   (`Y'` an independent copy of `Y`),

using `E_G k(y, G) = e^{-y²/4}/√2` and `E k(G, G') = 1/√3` for standard normal `G, G'`. The sliced statistic
averages `stat(θ ⬝ X)` over a finite set of directions `θₖ` with weights `wₖ` and second moment
`Σ wₖ θₖ θₖᵀ = I / M`.

* `stat_ge`: `stat(Y) ≥ D₀ - Var Y` with `D₀ = 1 - √2 + 1/√3`, the value at `Y = 0` (`stat_zero`).
* `sliced_ge`: the sliced statistic is at least `D₀ - tr Cov(X) / M`.
* `align_ge`: per-coordinate correlation at most `ρ` across the views gives `L ≥ 2 (1 - ρ) tr Cov(X)`.
* `collapse_bound` (Theorem 8): `L + μ D(X) ≥ μ D₀ + (2 (1 - ρ) - μ / M) tr Cov(X)`, so for `μ ≤ 2 M (1 - ρ)` the
  zero encoder, with objective `μ D₀`, is optimal.
* `collapse_bound_nonvacuous`: the hypotheses hold for a nonconstant embedding with `ρ = 0`.
-/

open MeasureTheory Real

namespace OverIdent

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- Variance `E Y² - (E Y)²`. -/
noncomputable def var1 (μ : Measure Ω) (Y : Ω → ℝ) : ℝ := (∫ ω, Y ω ^ 2 ∂μ) - (∫ ω, Y ω ∂μ) ^ 2

/-- The one-direction statistic. -/
noncomputable def stat (μ : Measure Ω) (Y : Ω → ℝ) : ℝ :=
  (∫ p, exp (-(Y p.1 - Y p.2) ^ 2 / 2) ∂(μ.prod μ)) - 2 * (∫ ω, exp (-(Y ω) ^ 2 / 4) / √2 ∂μ) + 1 / √3

/-- The value of the statistic at a point mass at 0. -/
noncomputable def D0 : ℝ := 1 - √2 + 1 / √3

lemma stat_zero : stat μ (fun _ => 0) = D0 := by
  have h : (2 : ℝ) / √2 = √2 := by
    rw [div_eq_iff (by positivity)]; exact (Real.mul_self_sqrt (by norm_num)).symm
  simp only [stat, D0, sub_self, neg_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div,
    exp_zero, integral_const, probReal_univ, smul_eq_mul, one_mul]
  rw [mul_one_div, h]

lemma ker_ge {Y : Ω → ℝ} (hY : MemLp Y 2 μ) :
    1 - var1 μ Y ≤ ∫ p, exp (-(Y p.1 - Y p.2) ^ 2 / 2) ∂(μ.prod μ) := by
  have h1 : Integrable Y μ := hY.integrable one_le_two
  have h2 : Integrable (fun ω => Y ω ^ 2) μ := hY.integrable_sq
  have a1 := h2.comp_fst μ
  have a2 := h2.comp_snd μ
  have a3 := h1.mul_prod h1
  have i1 : Integrable (fun p : Ω × Ω => Y p.1 ^ 2 / 2) (μ.prod μ) := a1.div_const 2
  have i2 : Integrable (fun p : Ω × Ω => Y p.2 ^ 2 / 2) (μ.prod μ) := a2.div_const 2
  have i12 : Integrable (fun p : Ω × Ω => 1 - Y p.1 ^ 2 / 2) (μ.prod μ) := (integrable_const 1).sub i1
  have i123 : Integrable (fun p : Ω × Ω => 1 - Y p.1 ^ 2 / 2 - Y p.2 ^ 2 / 2) (μ.prod μ) := i12.sub i2
  have hg : Integrable (fun p : Ω × Ω => 1 - Y p.1 ^ 2 / 2 - Y p.2 ^ 2 / 2 + Y p.1 * Y p.2) (μ.prod μ) :=
    i123.add a3
  have hc : Continuous (fun q : ℝ × ℝ => exp (-(q.1 - q.2) ^ 2 / 2)) := by fun_prop
  have hm : AEStronglyMeasurable (fun p : Ω × Ω => exp (-(Y p.1 - Y p.2) ^ 2 / 2)) (μ.prod μ) :=
    hc.comp_aestronglyMeasurable
      ((h1.comp_fst μ).aestronglyMeasurable.prodMk (h1.comp_snd μ).aestronglyMeasurable)
  have he : Integrable (fun p : Ω × Ω => exp (-(Y p.1 - Y p.2) ^ 2 / 2)) (μ.prod μ) :=
    (integrable_const (1 : ℝ)).mono' hm (Filter.Eventually.of_forall fun p => by
      rw [Real.norm_eq_abs, abs_of_pos (exp_pos _)]
      exact exp_le_one_iff.2 (by nlinarith [sq_nonneg (Y p.1 - Y p.2)]))
  have f1 : ∫ p, Y p.1 ^ 2 ∂(μ.prod μ) = ∫ ω, Y ω ^ 2 ∂μ := by
    simpa using integral_fun_fst (μ := μ) (ν := μ) (fun ω => Y ω ^ 2)
  have f2 : ∫ p, Y p.2 ^ 2 ∂(μ.prod μ) = ∫ ω, Y ω ^ 2 ∂μ := by
    simpa using integral_fun_snd (μ := μ) (ν := μ) (fun ω => Y ω ^ 2)
  have f3 : ∫ p, Y p.1 * Y p.2 ∂(μ.prod μ) = (∫ ω, Y ω ∂μ) * ∫ ω, Y ω ∂μ := integral_prod_mul Y Y
  have hint : ∫ p, (1 - Y p.1 ^ 2 / 2 - Y p.2 ^ 2 / 2 + Y p.1 * Y p.2) ∂(μ.prod μ) = 1 - var1 μ Y := by
    rw [integral_add i123 a3, integral_sub i12 i2, integral_sub (integrable_const 1) i1, integral_div,
      integral_div, f1, f2, f3]
    simp only [var1, integral_const, probReal_univ, smul_eq_mul, mul_one]
    ring
  rw [← hint]
  refine integral_mono hg he fun p => ?_
  have := add_one_le_exp (-(Y p.1 - Y p.2) ^ 2 / 2)
  nlinarith

lemma cross_le (Y : Ω → ℝ) : ∫ ω, exp (-(Y ω) ^ 2 / 4) / √2 ∂μ ≤ 1 / √2 := by
  have h := norm_integral_le_of_norm_le_const (μ := μ) (f := fun ω => exp (-(Y ω) ^ 2 / 4) / √2)
    (C := 1 / √2) (Filter.Eventually.of_forall fun ω => by
      rw [Real.norm_eq_abs, abs_of_pos (by positivity)]
      gcongr
      exact exp_le_one_iff.2 (by nlinarith [sq_nonneg (Y ω)]))
  simp only [probReal_univ, mul_one, Real.norm_eq_abs] at h
  exact (le_abs_self _).trans h

/-- One direction: `stat(Y) ≥ D₀ - Var Y`. -/
theorem stat_ge {Y : Ω → ℝ} (hY : MemLp Y 2 μ) : D0 - var1 μ Y ≤ stat μ Y := by
  have hk := ker_ge hY
  have hc := cross_le (μ := μ) Y
  have h2 : 2 * (1 / √2) = √2 := by
    field_simp; rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  simp only [stat, D0]
  nlinarith

variable {M K : ℕ}

/-- Covariance of two coordinates. -/
noncomputable def cov (μ : Measure Ω) (X : Ω → Fin M → ℝ) (i j : Fin M) : ℝ :=
  (∫ ω, X ω i * X ω j ∂μ) - (∫ ω, X ω i ∂μ) * (∫ ω, X ω j ∂μ)

lemma var1_dot {X : Ω → Fin M → ℝ} (hX : ∀ i, MemLp (fun ω => X ω i) 2 μ) (θ : Fin M → ℝ) :
    var1 μ (fun ω => θ ⬝ᵥ X ω) = ∑ i, ∑ j, θ i * θ j * cov μ X i j := by
  have h1 : ∀ i, Integrable (fun ω => X ω i) μ := fun i => (hX i).integrable one_le_two
  have h2 : ∀ i j, Integrable (fun ω => X ω i * X ω j) μ := fun i j => (hX i).integrable_mul (hX j)
  have hsq : ∀ ω, (θ ⬝ᵥ X ω) ^ 2 = ∑ i, ∑ j, θ i * θ j * (X ω i * X ω j) := fun ω => by
    simp only [dotProduct, sq, Finset.sum_mul_sum]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  have e1 : ∫ ω, (θ ⬝ᵥ X ω) ^ 2 ∂μ = ∑ i, ∑ j, θ i * θ j * ∫ ω, X ω i * X ω j ∂μ := by
    simp_rw [hsq]
    rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => (h2 i j).const_mul _]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [integral_finsetSum _ fun j _ => (h2 i j).const_mul _]
    simp only [integral_const_mul]
  have e2 : ∫ ω, θ ⬝ᵥ X ω ∂μ = ∑ i, θ i * ∫ ω, X ω i ∂μ := by
    simp only [dotProduct]
    rw [integral_finsetSum _ fun i _ => (h1 i).const_mul _]
    simp only [integral_const_mul]
  rw [var1, e1, e2, sq, Finset.sum_mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun j _ => by simp only [cov]; ring

/-- Finite direction sets with weights `w ≥ 0`, `Σ w = 1` and second moment `Σ wₖ θₖ θₖᵀ = I / M`. -/
def TightFrame (θ : Fin K → Fin M → ℝ) (w : Fin K → ℝ) : Prop :=
  (∀ k, 0 ≤ w k) ∧ ∑ k, w k = 1 ∧ ∀ i j, ∑ k, w k * (θ k i * θ k j) = if i = j then 1 / (M : ℝ) else 0

/-- The sliced statistic. -/
noncomputable def sliced (μ : Measure Ω) (θ : Fin K → Fin M → ℝ) (w : Fin K → ℝ) (X : Ω → Fin M → ℝ) : ℝ :=
  ∑ k, w k * stat μ (fun ω => θ k ⬝ᵥ X ω)

/-- The trace of the covariance. -/
noncomputable def trCov (μ : Measure Ω) (X : Ω → Fin M → ℝ) : ℝ := ∑ i, cov μ X i i

/-- The sliced statistic is at least `D₀ - tr Cov(X) / M`. -/
theorem sliced_ge {θ : Fin K → Fin M → ℝ} {w : Fin K → ℝ} (hT : TightFrame θ w) {X : Ω → Fin M → ℝ}
    (hX : ∀ i, MemLp (fun ω => X ω i) 2 μ) : D0 - trCov μ X / M ≤ sliced μ θ w X := by
  obtain ⟨hw, hs, ht⟩ := hT
  have hY : ∀ k, MemLp (fun ω => θ k ⬝ᵥ X ω) 2 μ := fun k => by
    simp only [dotProduct]; exact memLp_finsetSum _ fun i _ => (hX i).const_mul _
  calc D0 - trCov μ X / M = ∑ k, w k * (D0 - var1 μ (fun ω => θ k ⬝ᵥ X ω)) := by
        simp only [var1_dot hX, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hs, one_mul,
          Finset.mul_sum]
        congr 1
        rw [Finset.sum_comm]
        simp only [trCov, div_eq_mul_inv, Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.sum_comm]
        have : ∀ j, ∑ k, w k * (θ k i * θ k j * cov μ X i j) = (if i = j then 1 / (M : ℝ) else 0) * cov μ X i j :=
          fun j => by rw [← ht i j, Finset.sum_mul]; exact Finset.sum_congr rfl fun k _ => by ring
        simp only [this, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
        ring
    _ ≤ sliced μ θ w X := Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left (stat_ge (hY k)) (hw k)

omit [IsProbabilityMeasure μ] in
/-- Alignment: if every coordinate of the second view has the same second moment and correlation at most
`ρ` with the first (`E[Xᵢ X'ᵢ] - (E Xᵢ)² ≤ ρ Var Xᵢ`, which the maximal correlation `ρ` of the views guarantees for
an encoder applied to both), then `L = E ‖X' - X‖² ≥ 2 (1 - ρ) tr Cov(X)`. -/
theorem align_ge {ρ : ℝ} {X X' : Ω → Fin M → ℝ} (hX : ∀ i, MemLp (fun ω => X ω i) 2 μ)
    (hX' : ∀ i, MemLp (fun ω => X' ω i) 2 μ)
    (hq : ∀ i, ∫ ω, X' ω i ^ 2 ∂μ = ∫ ω, X ω i ^ 2 ∂μ)
    (hc : ∀ i, (∫ ω, X ω i * X' ω i ∂μ) - (∫ ω, X ω i ∂μ) ^ 2 ≤ ρ * var1 μ (fun ω => X ω i)) :
    2 * (1 - ρ) * trCov μ X ≤ ∫ ω, ∑ i, (X' ω i - X ω i) ^ 2 ∂μ := by
  have hsq : ∀ i, Integrable (fun ω => (X' ω i - X ω i) ^ 2) μ := fun i => ((hX' i).sub (hX i)).integrable_sq
  rw [integral_finsetSum _ fun i _ => hsq i, trCov, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  have a : Integrable (fun ω => X ω i ^ 2) μ := (hX i).integrable_sq
  have b : Integrable (fun ω => X' ω i ^ 2) μ := (hX' i).integrable_sq
  have c : Integrable (fun ω => X ω i * X' ω i) μ := (hX i).integrable_mul (hX' i)
  have c2 : Integrable (fun ω => 2 * (X ω i * X' ω i)) μ := c.const_mul 2
  have bc : Integrable (fun ω => X' ω i ^ 2 - 2 * (X ω i * X' ω i)) μ := b.sub c2
  have e : ∫ ω, (X' ω i - X ω i) ^ 2 ∂μ
      = (∫ ω, X' ω i ^ 2 ∂μ) - 2 * (∫ ω, X ω i * X' ω i ∂μ) + ∫ ω, X ω i ^ 2 ∂μ := by
    have : ∀ ω, (X' ω i - X ω i) ^ 2 = X' ω i ^ 2 - 2 * (X ω i * X' ω i) + X ω i ^ 2 := fun ω => by ring
    simp_rw [this]
    rw [integral_add bc a, integral_sub b c2, integral_const_mul]
  rw [e, hq i]
  have hci := hc i
  simp only [var1, cov, sq] at hci ⊢
  nlinarith

/-- **Theorem 8.** For an encoder with embeddings `X, X'` of the two views as in `align_ge`, a tight direction set and
weight `c ≥ 0`: `L + c D(X) ≥ c D₀ + (2 (1 - ρ) - c / M) tr Cov(X)`. The zero encoder has `L = 0` and `D = D₀`
(`stat_zero`), so it is optimal when `c ≤ 2 M (1 - ρ)`. -/
theorem collapse_bound {ρ c : ℝ} (hc0 : 0 ≤ c) {θ : Fin K → Fin M → ℝ} {w : Fin K → ℝ} (hT : TightFrame θ w)
    {X X' : Ω → Fin M → ℝ} (hX : ∀ i, MemLp (fun ω => X ω i) 2 μ) (hX' : ∀ i, MemLp (fun ω => X' ω i) 2 μ)
    (hq : ∀ i, ∫ ω, X' ω i ^ 2 ∂μ = ∫ ω, X ω i ^ 2 ∂μ)
    (hcor : ∀ i, (∫ ω, X ω i * X' ω i ∂μ) - (∫ ω, X ω i ∂μ) ^ 2 ≤ ρ * var1 μ (fun ω => X ω i)) :
    c * D0 + (2 * (1 - ρ) - c / M) * trCov μ X
      ≤ (∫ ω, ∑ i, (X' ω i - X ω i) ^ 2 ∂μ) + c * sliced μ θ w X := by
  have h1 := align_ge hX hX' hq hcor
  have h2 := mul_le_mul_of_nonneg_left (sliced_ge hT hX) hc0
  have : c * (D0 - trCov μ X / M) = c * D0 - c / M * trCov μ X := by ring
  nlinarith

/-- The sliced statistic of the zero embedding is `D₀`, the objective of the zero encoder. -/
lemma sliced_zero {θ : Fin K → Fin M → ℝ} {w : Fin K → ℝ} (hT : TightFrame θ w) :
    sliced μ θ w (fun _ => 0) = D0 := by
  simp only [sliced, dotProduct_zero]
  rw [show (fun _ : Ω => (0 : ℝ)) = fun _ => 0 from rfl]
  simp only [stat_zero, ← Finset.sum_mul, hT.2.1, one_mul]

/-- The fair coin on `Bool`. -/
noncomputable def fairBool : Measure Bool := (2⁻¹ : ENNReal) • (Measure.dirac true + Measure.dirac false)

instance : IsProbabilityMeasure fairBool :=
  ⟨by rw [fairBool, Measure.smul_apply, Measure.add_apply, measure_univ, measure_univ, one_add_one_eq_two,
    smul_eq_mul, ENNReal.inv_mul_cancel two_ne_zero ENNReal.ofNat_ne_top]⟩

/-- **Non-vacuity of Theorem 8.** A fair sign `X = ±1` with `X' = -X`, one direction (`M = K = 1`) and `ρ = 0`
satisfies every hypothesis of `collapse_bound`, with `tr Cov(X) = 1`, so the bound reads
`L + c D(X) ≥ c D₀ + (2 - c)` there. -/
theorem collapse_bound_nonvacuous :
    let X : Bool → Fin 1 → ℝ := fun ω _ => if ω then 1 else -1
    TightFrame (M := 1) (K := 1) (fun _ _ => (1 : ℝ)) (fun _ => 1) ∧ (∀ i, MemLp (fun ω => X ω i) 2 fairBool) ∧
      (∀ i, ∫ ω, (-X ω i) ^ 2 ∂fairBool = ∫ ω, X ω i ^ 2 ∂fairBool) ∧
      (∀ i, (∫ ω, X ω i * -X ω i ∂fairBool) - (∫ ω, X ω i ∂fairBool) ^ 2 ≤ 0 * var1 fairBool (fun ω => X ω i)) ∧
      trCov fairBool X = 1 := by
  intro X
  have hs : ∀ b, fairBool.real {b} = 1 / 2 := fun b => by
    cases b <;> simp [fairBool, Measure.real]
  have hint : ∀ f : Bool → ℝ, ∫ ω, f ω ∂fairBool = (f true + f false) / 2 := fun f => by
    rw [integral_fintype .of_finite]; simp [hs]; ring
  refine ⟨⟨fun _ => zero_le_one, by simp, fun i j => by fin_cases i; fin_cases j; simp⟩,
    fun _ => .of_discrete, fun _ => ?_, fun _ => ?_, ?_⟩ <;>
    simp [hint, X, var1, trCov, cov]

end OverIdent
