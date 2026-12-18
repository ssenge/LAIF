import U11M6b_Defs

/-!
# Gaussian summability and domination on lattice-times-Euclidean sample spaces

For a linearly independent lattice basis `b : Fin n → VS n` and positive rate `c > 0`, the
Gaussian weight `z ↦ exp (-c * ‖latPt b z‖²)` is summable over `Fin n → ℤ`. On the product
measure `ν1 b N = (νY b).prod volume`, every polynomial-times-Gaussian function
`g ↦ (1 + ‖g‖²)^k * exp (-c * (‖g.1‖² + ‖g.2‖²))` is integrable. For an orthogonal projection
`Ei` on `ES n N`, the `m`-sample weight `wt Ei a y` admits a uniform product-Gaussian dominator
on every unit ball `Metric.ball μ 1`, all polynomial-times-Gaussian dominators are integrable
with respect to `νm b N m`, every bounded measurable function times `wt Ei a` is integrable,
and the normalization integral `Fden b Ei m a` is strictly positive.

Concrete instances satisfying every hypothesis and counterexamples showing that neither `c > 0`
nor linear independence of `b` can be dropped are included.
-/

noncomputable section

open Real MeasureTheory Set
open scoped RealInnerProductSpace ENNReal

namespace U11M6

open U11G U11H3

/-! ## Lattice Gaussian summability -/

private def latLinearMap {n : ℕ} (b : Fin n → VS n) : VS n →ₗ[ℝ] VS n where
  toFun x := ∑ i, x i • b i
  map_add' x y := by
    simp only [PiLp.add_apply, add_smul, Finset.sum_add_distrib]
  map_smul' r x := by
    simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply, mul_smul, Finset.smul_sum]

private lemma latLinearMap_injective {n : ℕ} {b : Fin n → VS n} (hb : LinearIndependent ℝ b) :
    Function.Injective (latLinearMap b) := by
  intro x y h
  have h0 : ∑ i, (x i - y i) • b i = 0 := by
    simp_rw [sub_smul, Finset.sum_sub_distrib]
    exact sub_eq_zero.2 h
  ext i
  exact sub_eq_zero.1
    (linearIndependent_iff'.1 hb Finset.univ (fun j => x j - y j) h0 i (Finset.mem_univ i))

/-- Coercivity of a linearly independent lattice basis: there exists `α > 0` such that
`α * ∑ i, (z i)² ≤ ‖latPt b z‖²` for every integer vector `z`. -/
theorem exists_pos_le_norm_latPt_sq {n : ℕ} {b : Fin n → VS n} (hb : LinearIndependent ℝ b) :
    ∃ α : ℝ, 0 < α ∧ ∀ z : Fin n → ℤ, α * ∑ i, (z i : ℝ) ^ 2 ≤ ‖latPt b z‖ ^ 2 := by
  let e : VS n ≃L[ℝ] VS n :=
    (LinearEquiv.ofInjectiveEndo (latLinearMap b) (latLinearMap_injective hb)).toContinuousLinearEquiv
  let M : ℝ := max ‖e.symm.toContinuousLinearMap‖ 1
  have hMpos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  refine ⟨1 / M ^ 2, by positivity, fun z => ?_⟩
  let x : VS n := WithLp.toLp 2 (fun i : Fin n => (z i : ℝ))
  have hex : e x = latPt b z := by
    change latLinearMap b x = ∑ i, (z i : ℝ) • b i
    rfl
  have hxnorm : ‖x‖ ^ 2 = ∑ i, (z i : ℝ) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [x, sq_abs]
  have hle : ‖x‖ ≤ M * ‖e x‖ := by
    calc ‖x‖ = ‖e.symm (e x)‖ := by rw [e.symm_apply_apply]
      _ ≤ ‖e.symm.toContinuousLinearMap‖ * ‖e x‖ := e.symm.toContinuousLinearMap.le_opNorm (e x)
      _ ≤ M * ‖e x‖ := mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _)
  have hsq : ‖x‖ ^ 2 ≤ M ^ 2 * ‖e x‖ ^ 2 := by
    calc ‖x‖ ^ 2 ≤ (M * ‖e x‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hle 2
      _ = M ^ 2 * ‖e x‖ ^ 2 := by ring
  rw [hex, hxnorm] at hsq
  rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ (sq_pos_of_pos hMpos)]
  linarith

private lemma summable_exp_neg_mul_sq_nat {a : ℝ} (ha : 0 < a) :
    Summable fun k : ℕ => Real.exp (-a * (k : ℝ) ^ 2) := by
  have hgeom : Summable fun k : ℕ => (Real.exp (-a)) ^ k :=
    summable_geometric_of_lt_one (Real.exp_pos _).le (Real.exp_lt_one_iff.2 (neg_lt_zero.2 ha))
  refine Summable.of_nonneg_of_le (fun _ => (Real.exp_pos _).le) (fun k => ?_) hgeom
  rw [← Real.exp_nat_mul]
  apply Real.exp_le_exp.2
  have hk : (k : ℝ) ≤ (k : ℝ) ^ 2 := by
    rcases k with _ | k
    · simp
    · have h1 : (1 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos k
      nlinarith
  nlinarith

private lemma summable_exp_neg_mul_sq_int {a : ℝ} (ha : 0 < a) :
    Summable fun k : ℤ => Real.exp (-a * (k : ℝ) ^ 2) := by
  rw [summable_int_iff_summable_nat_and_neg]
  simp only [Int.cast_natCast, Int.cast_neg, neg_sq, and_self]
  exact summable_exp_neg_mul_sq_nat ha

private lemma summable_fin_prod {n : ℕ} {f : ℤ → ℝ} (hf0 : ∀ k, 0 ≤ f k) (hf : Summable f) :
    Summable fun z : Fin n → ℤ => ∏ i, f (z i) := by
  induction n with
  | zero => exact Summable.of_finite
  | succ n ih =>
    have hprod : Summable fun p : ℤ × (Fin n → ℤ) => f p.1 * ∏ j, f (p.2 j) :=
      hf.mul_of_nonneg ih hf0 (fun z => Finset.prod_nonneg fun j _ => hf0 (z j))
    rw [← (Fin.consEquiv (fun _ : Fin (n + 1) => ℤ)).summable_iff]
    refine hprod.congr fun p => ?_
    simp [Fin.prod_univ_succ]

/-- Summability of the Gaussian weight `z ↦ exp (-c * ‖latPt b z‖²)` over `Fin n → ℤ` for any
linearly independent basis `b` and `c > 0`. -/
theorem summable_gauss_lat {n : ℕ} {b : Fin n → VS n} (hb : LinearIndependent ℝ b)
    {c : ℝ} (hc : 0 < c) :
    Summable fun z : Fin n → ℤ => Real.exp (-c * ‖latPt b z‖ ^ 2) := by
  obtain ⟨α, hα, hlat⟩ := exists_pos_le_norm_latPt_sq hb
  have hca : 0 < c * α := mul_pos hc hα
  have hdom : Summable fun z : Fin n → ℤ => ∏ i, Real.exp (-(c * α) * (z i : ℝ) ^ 2) :=
    summable_fin_prod (f := fun k : ℤ => Real.exp (-(c * α) * (k : ℝ) ^ 2))
      (fun _ => (Real.exp_pos _).le) (summable_exp_neg_mul_sq_int hca)
  refine Summable.of_nonneg_of_le (fun _ => (Real.exp_pos _).le) (fun z => ?_) hdom
  rw [← Real.exp_sum]
  apply Real.exp_le_exp.2
  rw [← Finset.mul_sum]
  have h1 : (c * α) * ∑ i, (z i : ℝ) ^ 2 ≤ c * ‖latPt b z‖ ^ 2 := by
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (hlat z) hc.le
  rw [neg_mul, neg_mul]
  exact neg_le_neg h1

/-! ## Single-sample polynomial-times-Gaussian integrability -/

/-- Integrability of `v ↦ exp (-a * ‖v‖²)` with respect to the lattice counting measure `νY b`. -/
theorem integrable_gauss_νY {n : ℕ} {b : Fin n → VS n} (hb : LinearIndependent ℝ b)
    {a : ℝ} (ha : 0 < a) :
    Integrable (fun v : VS n => Real.exp (-a * ‖v‖ ^ 2)) (νY b) := by
  have hcont : Continuous (fun v : VS n => Real.exp (-a * ‖v‖ ^ 2)) := by fun_prop
  refine ⟨hcont.aestronglyMeasurable, ?_⟩
  unfold HasFiniteIntegral
  rw [νY, lintegral_sum_measure]
  simp_rw [lintegral_dirac, Real.enorm_eq_ofReal (Real.exp_pos _).le]
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => (Real.exp_pos _).le) (summable_gauss_lat hb ha)]
  exact ENNReal.ofReal_lt_top

/-- Lower bound `1 ≤ ∫ v, exp (-a * ‖v‖²) ∂(νY b)` coming from the origin `z = 0`. -/
theorem integral_gauss_νY_ge_one {n : ℕ} {b : Fin n → VS n} (hb : LinearIndependent ℝ b)
    {a : ℝ} (ha : 0 < a) :
    1 ≤ ∫ v : VS n, Real.exp (-a * ‖v‖ ^ 2) ∂(νY b) := by
  have hcont : Continuous (fun v : VS n => Real.exp (-a * ‖v‖ ^ 2)) := by fun_prop
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun _ => (Real.exp_pos _).le)
    hcont.aestronglyMeasurable]
  rw [νY, lintegral_sum_measure]
  simp_rw [lintegral_dirac]
  have hfin : (∑' z : Fin n → ℤ, ENNReal.ofReal (Real.exp (-a * ‖latPt b z‖ ^ 2))) ≠ ⊤ := by
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => (Real.exp_pos _).le) (summable_gauss_lat hb ha)]
    exact ENNReal.ofReal_ne_top
  have h1 : (1 : ℝ≥0∞) ≤ ∑' z : Fin n → ℤ, ENNReal.ofReal (Real.exp (-a * ‖latPt b z‖ ^ 2)) := by
    have h0 : ENNReal.ofReal (Real.exp (-a * ‖latPt b 0‖ ^ 2)) = 1 := by
      simp [latPt]
    rw [← h0]
    exact ENNReal.le_tsum
      (f := fun z : Fin n → ℤ => ENNReal.ofReal (Real.exp (-a * ‖latPt b z‖ ^ 2))) 0
  have htoReal := ENNReal.toReal_mono hfin h1
  simpa using htoReal

/-- Integrability of `e ↦ exp (-a * ‖e‖²)` on `RN N` with respect to Lebesgue measure. -/
theorem integrable_gauss_RN {N : ℕ} {a : ℝ} (ha : 0 < a) :
    Integrable (fun e : RN N => Real.exp (-a * ‖e‖ ^ 2)) volume := by
  rw [← (PiLp.volume_preserving_toLp (Fin N)).integrable_comp_emb
    (MeasurableEquiv.toLp 2 (Fin N → ℝ)).measurableEmbedding]
  have hfun : (fun e : RN N => Real.exp (-a * ‖e‖ ^ 2)) ∘ WithLp.toLp 2 =
      fun v : Fin N → ℝ => ∏ j : Fin N, Real.exp (-a * v j ^ 2) := by
    ext v
    simp only [Function.comp_apply, EuclideanSpace.real_norm_sq_eq, ← Real.exp_sum, Finset.mul_sum]
  rw [hfun]
  exact Integrable.fintype_prod (f := fun (_ : Fin N) (t : ℝ) => Real.exp (-a * t ^ 2))
    (fun _ => integrable_exp_neg_mul_sq ha)

/-- Value of the `N`-dimensional Gaussian integral `∫ e, exp (-a * ‖e‖²) = (√(π / a))^N`. -/
theorem integral_gauss_RN {N : ℕ} (a : ℝ) :
    ∫ e : RN N, Real.exp (-a * ‖e‖ ^ 2) ∂volume = (Real.sqrt (π / a)) ^ N := by
  rw [← (PiLp.volume_preserving_toLp (Fin N)).integral_comp
    (MeasurableEquiv.toLp 2 (Fin N → ℝ)).measurableEmbedding]
  have hfun : (fun v : Fin N → ℝ => Real.exp (-a * ‖WithLp.toLp 2 v‖ ^ 2)) =
      fun v : Fin N → ℝ => ∏ j : Fin N, Real.exp (-a * v j ^ 2) := by
    ext v
    simp only [EuclideanSpace.real_norm_sq_eq, ← Real.exp_sum, Finset.mul_sum]
  rw [hfun, integral_fintype_prod_volume_eq_pow (f := fun t : ℝ => Real.exp (-a * t ^ 2)),
    integral_gaussian]
  simp

private lemma poly_mul_exp_le {δ : ℝ} (hδ : 0 < δ) (k : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    (1 + t) ^ k * Real.exp (-δ * t) ≤ (k.factorial : ℝ) * Real.exp δ / δ ^ k := by
  have hx : 0 ≤ δ * (1 + t) := by positivity
  have hexp : (δ * (1 + t)) ^ k / (k.factorial : ℝ) ≤ Real.exp (δ * (1 + t)) :=
    Real.pow_div_factorial_le_exp (δ * (1 + t)) hx k
  have hsplit : Real.exp (δ * (1 + t)) = Real.exp δ * Real.exp (δ * t) := by
    rw [mul_add, mul_one, Real.exp_add]
  rw [hsplit, mul_pow] at hexp
  have hfac : (0 : ℝ) < (k.factorial : ℝ) := by positivity
  have hδk : (0 : ℝ) < δ ^ k := pow_pos hδ k
  rw [div_le_iff₀ hfac] at hexp
  have h2 : (1 + t) ^ k ≤ (k.factorial : ℝ) * Real.exp δ / δ ^ k * Real.exp (δ * t) := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hδk]
    calc (1 + t) ^ k * δ ^ k = δ ^ k * (1 + t) ^ k := by ring
      _ ≤ Real.exp δ * Real.exp (δ * t) * (k.factorial : ℝ) := hexp
      _ = (k.factorial : ℝ) * Real.exp δ * Real.exp (δ * t) := by ring
  have hneg : Real.exp (-δ * t) = (Real.exp (δ * t))⁻¹ := by
    rw [neg_mul, Real.exp_neg]
  rw [hneg]
  have hpos : 0 < Real.exp (δ * t) := Real.exp_pos _
  calc (1 + t) ^ k * (Real.exp (δ * t))⁻¹
      ≤ ((k.factorial : ℝ) * Real.exp δ / δ ^ k * Real.exp (δ * t)) * (Real.exp (δ * t))⁻¹ :=
        mul_le_mul_of_nonneg_right h2 (inv_nonneg.2 hpos.le)
    _ = (k.factorial : ℝ) * Real.exp δ / δ ^ k := by
        rw [mul_assoc, mul_inv_cancel₀ hpos.ne', mul_one]

/-- Integrability of `(1 + ‖g‖²)^k * exp (-c * (‖g.1‖² + ‖g.2‖²))` with respect to the
single-sample product measure `ν1 b N`. -/
theorem integrable_polygauss {n N : ℕ} {b : Fin n → VS n} (hb : LinearIndependent ℝ b)
    {c : ℝ} (hc : 0 < c) (k : ℕ) :
    Integrable (fun g : VS n × RN N =>
      (1 + ‖g‖ ^ 2) ^ k * Real.exp (-c * (‖g.1‖ ^ 2 + ‖g.2‖ ^ 2))) (ν1 b N) := by
  have hc2 : 0 < c / 2 := half_pos hc
  have hbase : Integrable
      (fun g : VS n × RN N =>
        Real.exp (-(c / 2) * ‖g.1‖ ^ 2) * Real.exp (-(c / 2) * ‖g.2‖ ^ 2)) (ν1 b N) :=
    (integrable_gauss_νY hb hc2).mul_prod (integrable_gauss_RN hc2)
  set C : ℝ := (k.factorial : ℝ) * Real.exp (c / 2) / (c / 2) ^ k
  have hcont : Continuous (fun g : VS n × RN N =>
      (1 + ‖g‖ ^ 2) ^ k * Real.exp (-c * (‖g.1‖ ^ 2 + ‖g.2‖ ^ 2))) := by fun_prop
  refine (hbase.const_mul C).mono' hcont.aestronglyMeasurable (ae_of_all _ fun g => ?_)
  have hnn : 0 ≤ (1 + ‖g‖ ^ 2) ^ k * Real.exp (-c * (‖g.1‖ ^ 2 + ‖g.2‖ ^ 2)) := by positivity
  rw [Real.norm_of_nonneg hnn]
  set t : ℝ := ‖g.1‖ ^ 2 + ‖g.2‖ ^ 2
  have ht : 0 ≤ t := by positivity
  have hle1 : (1 + ‖g‖ ^ 2) ^ k ≤ (1 + t) ^ k :=
    pow_le_pow_left₀ (by positivity) (by linarith [prod_norm_sq_le g]) k
  have hexp_split : Real.exp (-c * t) = Real.exp (-(c / 2) * t) * Real.exp (-(c / 2) * t) := by
    rw [← Real.exp_add]; congr 1; ring
  have hexp_prod : Real.exp (-(c / 2) * t) =
      Real.exp (-(c / 2) * ‖g.1‖ ^ 2) * Real.exp (-(c / 2) * ‖g.2‖ ^ 2) := by
    rw [← Real.exp_add]; congr 1; simp only [t]; ring
  calc (1 + ‖g‖ ^ 2) ^ k * Real.exp (-c * t)
      ≤ (1 + t) ^ k * Real.exp (-c * t) :=
        mul_le_mul_of_nonneg_right hle1 (Real.exp_pos _).le
    _ = ((1 + t) ^ k * Real.exp (-(c / 2) * t)) * Real.exp (-(c / 2) * t) := by
        rw [hexp_split]; ring
    _ ≤ C * Real.exp (-(c / 2) * t) :=
        mul_le_mul_of_nonneg_right (poly_mul_exp_le hc2 k ht) (Real.exp_pos _).le
    _ = C * (Real.exp (-(c / 2) * ‖g.1‖ ^ 2) * Real.exp (-(c / 2) * ‖g.2‖ ^ 2)) := by
        rw [hexp_prod]

/-! ## Uniform domination, product integrability, and positivity of the denominator -/

/-- Explicit local Gaussian domination of `wt Ei a y` for `a ∈ Metric.ball μ 1` with decay rate
`π * exp (-2 * (|μ| + 1))`. -/
theorem dom_wt_explicit {n N m : ℕ} {Ei : ES n N →L[ℝ] ES n N}
    (hsa : IsSelfAdjoint Ei) (hidem : Ei ∘L Ei = Ei) (μ : ℝ) :
    ∀ a ∈ Metric.ball μ 1, ∀ y : Fin m → VS n × RN N,
      wt Ei a y ≤ ∏ i, Real.exp (-(π * Real.exp (-2 * (|μ| + 1))) * ‖y i‖ ^ 2) := by
  intro a ha y
  rw [Metric.mem_ball, Real.dist_eq] at ha
  have habs : |a| ≤ |μ| + 1 := by
    have hsplit : a = (a - μ) + μ := by ring
    calc |a| = |(a - μ) + μ| := by rw [← hsplit]
      _ ≤ |a - μ| + |μ| := abs_add_le (a - μ) μ
      _ ≤ |μ| + 1 := by linarith
  have hexp_le : Real.exp (-2 * (|μ| + 1)) ≤ Real.exp (-2 * |a|) :=
    Real.exp_le_exp.2 (by linarith)
  have hterm : ∀ i : Fin m,
      π * Real.exp (-2 * (|μ| + 1)) * ‖y i‖ ^ 2 ≤ π * ‖Mμ Ei a (toES n N (y i))‖ ^ 2 := by
    intro i
    have hge := norm_Mμ_ge hsa hidem a (toES n N (y i))
    have hsq : Real.exp (-2 * |a|) * ‖toES n N (y i)‖ ^ 2 ≤ ‖Mμ Ei a (toES n N (y i))‖ ^ 2 := by
      calc Real.exp (-2 * |a|) * ‖toES n N (y i)‖ ^ 2
          = (Real.exp (-|a|) * ‖toES n N (y i)‖) ^ 2 := by
              rw [mul_pow, sq (Real.exp (-|a|)), ← Real.exp_add]; congr 2; ring
        _ ≤ ‖Mμ Ei a (toES n N (y i))‖ ^ 2 :=
              pow_le_pow_left₀ (by positivity) hge 2
    have hnorm : ‖y i‖ ^ 2 ≤ ‖toES n N (y i)‖ ^ 2 := by
      rw [norm_toES_sq]
      exact prod_norm_sq_le (y i)
    calc π * Real.exp (-2 * (|μ| + 1)) * ‖y i‖ ^ 2
        ≤ π * Real.exp (-2 * |a|) * ‖y i‖ ^ 2 := by gcongr
      _ ≤ π * Real.exp (-2 * |a|) * ‖toES n N (y i)‖ ^ 2 := by gcongr
      _ = π * (Real.exp (-2 * |a|) * ‖toES n N (y i)‖ ^ 2) := by ring
      _ ≤ π * ‖Mμ Ei a (toES n N (y i))‖ ^ 2 := by gcongr
  rw [wt, ← Real.exp_sum]
  apply Real.exp_le_exp.2
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  linarith [hterm i]

/-- Local uniform Gaussian domination of `wt Ei a y` on `Metric.ball μ 1`. -/
theorem dom_wt {n N m : ℕ} {Ei : ES n N →L[ℝ] ES n N}
    (hsa : IsSelfAdjoint Ei) (hidem : Ei ∘L Ei = Ei) (μ : ℝ) :
    ∃ c > 0, ∀ a ∈ Metric.ball μ 1, ∀ y : Fin m → VS n × RN N,
      wt Ei a y ≤ ∏ i, Real.exp (-c * ‖y i‖ ^ 2) :=
  ⟨π * Real.exp (-2 * (|μ| + 1)), by positivity, dom_wt_explicit hsa hidem μ⟩

private lemma one_add_sum_le_prod_one_add {ι : Type*} (s : Finset ι) (f : ι → ℝ)
    (hf : ∀ i ∈ s, 0 ≤ f i) :
    1 + ∑ i ∈ s, f i ≤ ∏ i ∈ s, (1 + f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t hat ih =>
    rw [Finset.sum_insert hat, Finset.prod_insert hat]
    have ha : 0 ≤ f a := hf a (Finset.mem_insert_self a t)
    have ht : ∀ i ∈ t, 0 ≤ f i := fun i hi => hf i (Finset.mem_insert_of_mem hi)
    have hsum_nn : 0 ≤ ∑ i ∈ t, f i := Finset.sum_nonneg ht
    calc 1 + (f a + ∑ i ∈ t, f i)
        ≤ (1 + f a) * (1 + ∑ i ∈ t, f i) := by nlinarith
      _ ≤ (1 + f a) * ∏ i ∈ t, (1 + f i) :=
          mul_le_mul_of_nonneg_left (ih ht) (by linarith)

/-- Integrability of the polynomial-times-Gaussian dominator
`y ↦ (1 + ∑ i, ‖y i‖²)^k * ∏ i, exp (-c * ‖y i‖²)` with respect to `νm b N m`. -/
theorem integrable_dom {n N m : ℕ} {b : Fin n → VS n} (hb : LinearIndependent ℝ b)
    (k : ℕ) {c : ℝ} (hc : 0 < c) :
    Integrable (fun y : Fin m → VS n × RN N =>
      (1 + ∑ i, ‖y i‖ ^ 2) ^ k * ∏ i, Real.exp (-c * ‖y i‖ ^ 2)) (νm b N m) := by
  have : SigmaFinite (ν1 b N) := sigmaFinite_ν1 hb
  have hc2 : 0 < c / 2 := half_pos hc
  have hprod : Integrable (fun y : Fin m → VS n × RN N =>
      ∏ i, ((1 + ‖y i‖ ^ 2) ^ k * Real.exp (-(c / 2) * (‖(y i).1‖ ^ 2 + ‖(y i).2‖ ^ 2))))
      (νm b N m) :=
    Integrable.fintype_prod
      (f := fun (_ : Fin m) (g : VS n × RN N) =>
        (1 + ‖g‖ ^ 2) ^ k * Real.exp (-(c / 2) * (‖g.1‖ ^ 2 + ‖g.2‖ ^ 2)))
      (fun _ => integrable_polygauss hb hc2 k)
  have hcont : Continuous (fun y : Fin m → VS n × RN N =>
      (1 + ∑ i, ‖y i‖ ^ 2) ^ k * ∏ i, Real.exp (-c * ‖y i‖ ^ 2)) := by fun_prop
  refine hprod.mono' hcont.aestronglyMeasurable (ae_of_all _ fun y => ?_)
  have hsum0 : 0 ≤ 1 + ∑ i : Fin m, ‖y i‖ ^ 2 :=
    add_nonneg zero_le_one (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  have hnn : 0 ≤ (1 + ∑ i, ‖y i‖ ^ 2) ^ k * ∏ i, Real.exp (-c * ‖y i‖ ^ 2) :=
    mul_nonneg (pow_nonneg hsum0 k) (Finset.prod_nonneg fun _ _ => (Real.exp_pos _).le)
  rw [Real.norm_of_nonneg hnn]
  have hpoly : (1 + ∑ i, ‖y i‖ ^ 2) ^ k ≤ ∏ i, (1 + ‖y i‖ ^ 2) ^ k := by
    rw [Finset.prod_pow]
    exact pow_le_pow_left₀ hsum0
      (one_add_sum_le_prod_one_add Finset.univ (fun i => ‖y i‖ ^ 2) (fun _ _ => sq_nonneg _)) k
  have hexp : ∏ i, Real.exp (-c * ‖y i‖ ^ 2) ≤
      ∏ i, Real.exp (-(c / 2) * (‖(y i).1‖ ^ 2 + ‖(y i).2‖ ^ 2)) := by
    refine Finset.prod_le_prod₀ (fun _ _ => (Real.exp_pos _).le) fun i _ => ?_
    apply Real.exp_le_exp.2
    have h2 := sum_sq_le_two_prod_norm_sq (y i)
    nlinarith
  calc (1 + ∑ i, ‖y i‖ ^ 2) ^ k * ∏ i, Real.exp (-c * ‖y i‖ ^ 2)
      ≤ (∏ i, (1 + ‖y i‖ ^ 2) ^ k) * ∏ i, Real.exp (-(c / 2) * (‖(y i).1‖ ^ 2 + ‖(y i).2‖ ^ 2)) :=
        mul_le_mul hpoly hexp (Finset.prod_nonneg fun _ _ => (Real.exp_pos _).le)
          (Finset.prod_nonneg fun _ _ => pow_nonneg (by positivity) k)
    _ = ∏ i, ((1 + ‖y i‖ ^ 2) ^ k * Real.exp (-(c / 2) * (‖(y i).1‖ ^ 2 + ‖(y i).2‖ ^ 2))) := by
        rw [← Finset.prod_mul_distrib]

/-- Integrability of `Φ0 * wt Ei a` with respect to `νm b N m` for any measurable bounded
function `Φ0`. -/
theorem integrable_wt {n N m : ℕ} {b : Fin n → VS n} (hb : LinearIndependent ℝ b)
    {Ei : ES n N →L[ℝ] ES n N} (hsa : IsSelfAdjoint Ei) (hidem : Ei ∘L Ei = Ei)
    {Φ0 : (Fin m → VS n × RN N) → ℝ} (hΦm : Measurable Φ0) {M : ℝ} (hΦb : ∀ y, |Φ0 y| ≤ M)
    (a : ℝ) :
    Integrable (fun y => Φ0 y * wt Ei a y) (νm b N m) := by
  obtain ⟨c, hc, hdom⟩ := dom_wt (m := m) hsa hidem a
  have hwt_cont : Continuous (wt Ei a : (Fin m → VS n × RN N) → ℝ) := by
    unfold wt
    simp_rw [← toESL_apply]
    fun_prop
  have hdom0 : Integrable (fun y : Fin m → VS n × RN N => ∏ i, Real.exp (-c * ‖y i‖ ^ 2))
      (νm b N m) := by
    simpa only [pow_zero, one_mul] using integrable_dom (N := N) (m := m) hb 0 hc
  have hmeas : AEStronglyMeasurable (fun y => Φ0 y * wt Ei a y) (νm b N m) :=
    (hΦm.mul hwt_cont.measurable).aestronglyMeasurable
  refine (hdom0.const_mul M).mono' hmeas (ae_of_all _ fun y => ?_)
  have hM : 0 ≤ M := le_trans (abs_nonneg _) (hΦb 0)
  have hwt_pos : 0 < wt Ei a y := Real.exp_pos _
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hwt_pos.le]
  calc |Φ0 y| * wt Ei a y
      ≤ M * wt Ei a y := mul_le_mul_of_nonneg_right (hΦb y) hwt_pos.le
    _ ≤ M * ∏ i, Real.exp (-c * ‖y i‖ ^ 2) :=
        mul_le_mul_of_nonneg_left (hdom a (Metric.mem_ball_self zero_lt_one) y) hM

/-- Integrability of the bare Gaussian weight `wt Ei a` with respect to `νm b N m`. -/
theorem integrable_wt_only {n N m : ℕ} {b : Fin n → VS n} (hb : LinearIndependent ℝ b)
    {Ei : ES n N →L[ℝ] ES n N} (hsa : IsSelfAdjoint Ei) (hidem : Ei ∘L Ei = Ei) (a : ℝ) :
    Integrable (wt Ei a : (Fin m → VS n × RN N) → ℝ) (νm b N m) := by
  simpa using integrable_wt (Φ0 := fun _ => (1 : ℝ)) hb hsa hidem measurable_const
    (M := 1) (fun _ => by norm_num) a

/-- Strict positivity of the normalization integral `Fden b Ei m a = ∫ y, wt Ei a y ∂(νm b N m)`. -/
theorem Fden_pos {n N : ℕ} {b : Fin n → VS n} (hb : LinearIndependent ℝ b)
    {Ei : ES n N →L[ℝ] ES n N} (hsa : IsSelfAdjoint Ei) (hidem : Ei ∘L Ei = Ei) (m : ℕ) (a : ℝ) :
    0 < Fden b Ei m a := by
  have : SigmaFinite (νY b) := sigmaFinite_νY hb
  have : SigmaFinite (ν1 b N) := sigmaFinite_ν1 hb
  set d : ℝ := π * Real.exp (2 * |a|)
  have hd : 0 < d := by positivity
  have h1int : Integrable
      (fun g : VS n × RN N => Real.exp (-d * ‖g.1‖ ^ 2) * Real.exp (-d * ‖g.2‖ ^ 2)) (ν1 b N) :=
    (integrable_gauss_νY hb hd).mul_prod (integrable_gauss_RN hd)
  have hlow_int : Integrable
      (fun y : Fin m → VS n × RN N =>
        ∏ i, (Real.exp (-d * ‖(y i).1‖ ^ 2) * Real.exp (-d * ‖(y i).2‖ ^ 2))) (νm b N m) :=
    Integrable.fintype_prod
      (f := fun (_ : Fin m) (g : VS n × RN N) =>
        Real.exp (-d * ‖g.1‖ ^ 2) * Real.exp (-d * ‖g.2‖ ^ 2))
      (fun _ => h1int)
  have hlow_le : ∀ y : Fin m → VS n × RN N,
      ∏ i, (Real.exp (-d * ‖(y i).1‖ ^ 2) * Real.exp (-d * ‖(y i).2‖ ^ 2)) ≤ wt Ei a y := by
    intro y
    simp_rw [← Real.exp_add]
    rw [← Real.exp_sum, wt]
    apply Real.exp_le_exp.2
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    have hle := norm_Mμ_le hsa hidem a (toES n N (y i))
    have hsq : ‖Mμ Ei a (toES n N (y i))‖ ^ 2 ≤ Real.exp (2 * |a|) * ‖toES n N (y i)‖ ^ 2 := by
      calc ‖Mμ Ei a (toES n N (y i))‖ ^ 2
          ≤ (Real.exp |a| * ‖toES n N (y i)‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hle 2
        _ = Real.exp (2 * |a|) * ‖toES n N (y i)‖ ^ 2 := by
            rw [mul_pow, sq (Real.exp |a|), ← Real.exp_add]; congr 2; ring
    rw [norm_toES_sq] at hsq
    have hmul : π * ‖Mμ Ei a (toES n N (y i))‖ ^ 2 ≤ d * (‖(y i).1‖ ^ 2 + ‖(y i).2‖ ^ 2) := by
      calc π * ‖Mμ Ei a (toES n N (y i))‖ ^ 2
          ≤ π * (Real.exp (2 * |a|) * (‖(y i).1‖ ^ 2 + ‖(y i).2‖ ^ 2)) :=
            mul_le_mul_of_nonneg_left hsq Real.pi_pos.le
        _ = d * (‖(y i).1‖ ^ 2 + ‖(y i).2‖ ^ 2) := by simp only [d]; ring
    linarith
  have hint_le :
      ∫ y, ∏ i, (Real.exp (-d * ‖(y i).1‖ ^ 2) * Real.exp (-d * ‖(y i).2‖ ^ 2)) ∂(νm b N m) ≤
        Fden b Ei m a :=
    integral_mono hlow_int (integrable_wt_only hb hsa hidem a) hlow_le
  have heq :
      ∫ y, ∏ i, (Real.exp (-d * ‖(y i).1‖ ^ 2) * Real.exp (-d * ‖(y i).2‖ ^ 2)) ∂(νm b N m) =
        ((∫ v, Real.exp (-d * ‖v‖ ^ 2) ∂(νY b)) *
          (∫ e : RN N, Real.exp (-d * ‖e‖ ^ 2) ∂volume)) ^ m := by
    rw [νm, integral_fintype_prod_eq_pow
      (f := fun g : VS n × RN N => Real.exp (-d * ‖g.1‖ ^ 2) * Real.exp (-d * ‖g.2‖ ^ 2)),
      Fintype.card_fin, ν1,
      integral_prod_mul (fun v : VS n => Real.exp (-d * ‖v‖ ^ 2))
        (fun e : RN N => Real.exp (-d * ‖e‖ ^ 2))]
  have hposY : 0 < ∫ v, Real.exp (-d * ‖v‖ ^ 2) ∂(νY b) :=
    lt_of_lt_of_le zero_lt_one (integral_gauss_νY_ge_one hb hd)
  have hposR : 0 < ∫ e : RN N, Real.exp (-d * ‖e‖ ^ 2) ∂volume := by
    rw [integral_gauss_RN d]
    exact pow_pos (Real.sqrt_pos.2 (div_pos Real.pi_pos hd)) N
  have hpos : 0 < ((∫ v, Real.exp (-d * ‖v‖ ^ 2) ∂(νY b)) *
      (∫ e : RN N, Real.exp (-d * ‖e‖ ^ 2) ∂volume)) ^ m :=
    pow_pos (mul_pos hposY hposR) m
  rw [← heq] at hpos
  exact lt_of_lt_of_le hpos hint_le

/-- If `1 / 2 ≤ Φ0 y ≤ 1` for all `y` and `Φ0` is measurable, then the normalized expectation
`Fnum b Ei Φ0 a / Fden b Ei m a` is at least `1 / 2`. -/
theorem Fμ_ge_half {n N m : ℕ} {b : Fin n → VS n} (hb : LinearIndependent ℝ b)
    {Ei : ES n N →L[ℝ] ES n N} (hsa : IsSelfAdjoint Ei) (hidem : Ei ∘L Ei = Ei)
    {Φ0 : (Fin m → VS n × RN N) → ℝ} (hΦm : Measurable Φ0)
    (hΦbd : ∀ y, 1 / 2 ≤ Φ0 y ∧ Φ0 y ≤ 1) (a : ℝ) :
    1 / 2 ≤ Fnum b Ei Φ0 a / Fden b Ei m a := by
  have hΦabs : ∀ y, |Φ0 y| ≤ 1 := fun y => by
    rw [abs_le]
    have hy := hΦbd y
    constructor <;> linarith
  have hden_pos : 0 < Fden b Ei m a := Fden_pos hb hsa hidem m a
  rw [le_div_iff₀ hden_pos]
  have hleft : (1 / 2 : ℝ) * Fden b Ei m a = ∫ y, (1 / 2 : ℝ) * wt Ei a y ∂(νm b N m) := by
    rw [Fden, integral_const_mul (1 / 2 : ℝ) (wt Ei a)]
  rw [hleft, Fnum]
  refine integral_mono ((integrable_wt_only hb hsa hidem a).const_mul (1 / 2 : ℝ))
    (integrable_wt hb hsa hidem hΦm hΦabs a) fun y => ?_
  have hwt_nn : 0 ≤ wt Ei a y := (Real.exp_pos _).le
  exact mul_le_mul_of_nonneg_right (hΦbd y).1 hwt_nn

/-! ## Concrete instances and failure cases -/

/-- The standard orthonormal basis of `VS n`. -/
def exBasis (n : ℕ) : Fin n → VS n := fun i => EuclideanSpace.basisFun (Fin n) ℝ i

theorem exBasis_li (n : ℕ) : LinearIndependent ℝ (exBasis n) :=
  (EuclideanSpace.basisFun (Fin n) ℝ).orthonormal.linearIndependent

/-- The subspace `0 ⊕ RN 2` of `ES 1 2`. -/
def exPlane : Submodule ℝ (ES 1 2) :=
  LinearMap.range
    ((WithLp.linearEquiv 2 ℝ (VS 1 × RN 2)).symm.toLinearMap ∘ₗ LinearMap.inr ℝ (VS 1) (RN 2))

/-- The orthogonal projection onto `0 ⊕ RN 2` in `ES 1 2`. -/
def exProj : ES 1 2 →L[ℝ] ES 1 2 := exPlane.starProjection

theorem exProj_sa : IsSelfAdjoint exProj := isSelfAdjoint_starProjection exPlane

theorem exProj_idem : exProj ∘L exProj = exProj := exPlane.isIdempotentElem_starProjection

/-- Concrete instance for `summable_gauss_lat`: standard basis on `VS 1` with `c = 1`. -/
theorem ex_summable_gauss_lat :
    ∃ (b : Fin 1 → VS 1) (c : ℝ), LinearIndependent ℝ b ∧ 0 < c ∧
      Summable fun z : Fin 1 → ℤ => Real.exp (-c * ‖latPt b z‖ ^ 2) :=
  ⟨exBasis 1, 1, exBasis_li 1, one_pos, summable_gauss_lat (exBasis_li 1) one_pos⟩

/-- Concrete instance for `integrable_polygauss`: standard basis on `VS 1 × RN 2` with `c = 1`
and degree `k = 1`. -/
theorem ex_integrable_polygauss :
    ∃ (b : Fin 1 → VS 1) (c : ℝ), LinearIndependent ℝ b ∧ 0 < c ∧
      Integrable (fun g : VS 1 × RN 2 =>
        (1 + ‖g‖ ^ 2) ^ 1 * Real.exp (-c * (‖g.1‖ ^ 2 + ‖g.2‖ ^ 2))) (ν1 b 2) :=
  ⟨exBasis 1, 1, exBasis_li 1, one_pos, integrable_polygauss (exBasis_li 1) one_pos 1⟩

/-- Concrete instance for `dom_wt`: the orthogonal projection `exProj` on `ES 1 2` at `μ = 0`. -/
theorem ex_dom_wt :
    ∃ (Ei : ES 1 2 →L[ℝ] ES 1 2), IsSelfAdjoint Ei ∧ Ei ∘L Ei = Ei ∧
      ∃ c > 0, ∀ a ∈ Metric.ball (0 : ℝ) 1, ∀ y : Fin 1 → VS 1 × RN 2,
        wt Ei a y ≤ ∏ i, Real.exp (-c * ‖y i‖ ^ 2) :=
  ⟨exProj, exProj_sa, exProj_idem, dom_wt (m := 1) exProj_sa exProj_idem 0⟩

/-- Concrete instance for `integrable_dom`: `m = 2` samples on `VS 1 × RN 2` with `k = 1` and
`c = 1`. -/
theorem ex_integrable_dom :
    ∃ (b : Fin 1 → VS 1) (c : ℝ), LinearIndependent ℝ b ∧ 0 < c ∧
      Integrable (fun y : Fin 2 → VS 1 × RN 2 =>
        (1 + ∑ i, ‖y i‖ ^ 2) ^ 1 * ∏ i, Real.exp (-c * ‖y i‖ ^ 2)) (νm b 2 2) :=
  ⟨exBasis 1, 1, exBasis_li 1, one_pos, integrable_dom (exBasis_li 1) 1 one_pos⟩

/-- Concrete instance for `integrable_wt` and `Fden_pos`: standard basis on `VS 1 × RN 2`,
projection `exProj`, constant test `Φ0 = 1`, and `a = 0`. -/
theorem ex_integrable_wt :
    ∃ (b : Fin 1 → VS 1) (Ei : ES 1 2 →L[ℝ] ES 1 2) (Φ0 : (Fin 1 → VS 1 × RN 2) → ℝ),
      LinearIndependent ℝ b ∧ IsSelfAdjoint Ei ∧ Ei ∘L Ei = Ei ∧
      Measurable Φ0 ∧ (∀ y, |Φ0 y| ≤ 1) ∧
      Integrable (fun y => Φ0 y * wt Ei 0 y) (νm b 2 1) ∧ 0 < Fden b Ei 1 0 :=
  ⟨exBasis 1, exProj, fun _ => 1, exBasis_li 1, exProj_sa, exProj_idem,
    measurable_const, fun _ => by norm_num,
    integrable_wt (exBasis_li 1) exProj_sa exProj_idem measurable_const
      (M := 1) (fun _ => by norm_num) 0,
    Fden_pos (exBasis_li 1) exProj_sa exProj_idem 1 0⟩

/-- Concrete instance for `Fμ_ge_half`: standard basis on `VS 1 × RN 2`, projection `exProj`,
constant test `Φ0 = 1`, and `a = 0`. -/
theorem ex_Fμ_ge_half :
    ∃ (b : Fin 1 → VS 1) (Ei : ES 1 2 →L[ℝ] ES 1 2) (Φ0 : (Fin 1 → VS 1 × RN 2) → ℝ),
      LinearIndependent ℝ b ∧ IsSelfAdjoint Ei ∧ Ei ∘L Ei = Ei ∧
      Measurable Φ0 ∧ (∀ y, 1 / 2 ≤ Φ0 y ∧ Φ0 y ≤ 1) ∧
      1 / 2 ≤ Fnum b Ei Φ0 0 / Fden b Ei 1 0 :=
  ⟨exBasis 1, exProj, fun _ => 1, exBasis_li 1, exProj_sa, exProj_idem,
    measurable_const, fun _ => by norm_num,
    Fμ_ge_half (Φ0 := fun _ => (1 : ℝ)) (exBasis_li 1) exProj_sa exProj_idem measurable_const
      (fun _ => by norm_num) 0⟩

private lemma not_summable_const_one {n : ℕ} (hn : 1 ≤ n) :
    ¬ Summable (fun _ : Fin n → ℤ => (1 : ℝ)) := by
  intro hs
  obtain ⟨N, hN⟩ := exists_nat_gt (∑' _ : Fin n → ℤ, (1 : ℝ))
  let f : ℕ → Fin n → ℤ := fun k _ => (k : ℤ)
  have hf_inj : Function.Injective f := by
    intro k₁ k₂ h
    exact Nat.cast_injective (congrFun h ⟨0, hn⟩)
  let s : Finset (Fin n → ℤ) := (Finset.range N).image f
  have hcard : s.card = N := by
    rw [Finset.card_image_of_injective _ hf_inj, Finset.card_range]
  have hle : (N : ℝ) ≤ ∑' _ : Fin n → ℤ, (1 : ℝ) := by
    calc (N : ℝ) = ∑ _ ∈ s, (1 : ℝ) := by simp [hcard]
      _ ≤ ∑' _ : Fin n → ℤ, (1 : ℝ) := hs.sum_le_tsum s (fun _ _ => zero_le_one)
  linarith

/-- Dropping `0 < c` causes lattice Gaussian summability to fail for every `n ≥ 1`: at `c = 0`
every summand equals `1`. -/
theorem not_summable_gauss_zero {n : ℕ} (hn : 1 ≤ n) (b : Fin n → VS n) :
    ¬ Summable fun z : Fin n → ℤ => Real.exp (-(0 : ℝ) * ‖latPt b z‖ ^ 2) := by
  have hfun : (fun z : Fin n → ℤ => Real.exp (-(0 : ℝ) * ‖latPt b z‖ ^ 2)) = fun _ => (1 : ℝ) := by
    ext z; simp
  rw [hfun]
  exact not_summable_const_one hn

/-- Dropping linear independence of `b` causes lattice Gaussian summability to fail even for
`c > 0`: for `n = 1` and `b = 0`, every summand equals `1`. -/
theorem not_summable_gauss_dep (c : ℝ) :
    ∃ b : Fin 1 → VS 1, ¬ LinearIndependent ℝ b ∧
      ¬ Summable fun z : Fin 1 → ℤ => Real.exp (-c * ‖latPt b z‖ ^ 2) := by
  refine ⟨fun _ => 0, ?_, ?_⟩
  · intro h
    exact h.ne_zero (0 : Fin 1) rfl
  · have hfun : (fun z : Fin 1 → ℤ => Real.exp (-c * ‖latPt (fun _ => (0 : VS 1)) z‖ ^ 2)) =
        fun _ => (1 : ℝ) := by
      ext z
      simp [latPt]
    rw [hfun]
    exact not_summable_const_one le_rfl

private lemma νY_univ_eq_top {n : ℕ} (hn : 1 ≤ n) (b : Fin n → VS n) :
    νY b Set.univ = ⊤ := by
  rw [νY, Measure.sum_apply _ MeasurableSet.univ]
  have h1 : ∀ z : Fin n → ℤ, Measure.dirac (latPt b z) Set.univ = 1 := fun z =>
    Measure.dirac_apply_of_mem (Set.mem_univ _)
  simp_rw [h1]
  by_contra hne
  obtain ⟨N, hN⟩ := exists_nat_gt (∑' _ : Fin n → ℤ, (1 : ℝ≥0∞)).toReal
  let f : ℕ → Fin n → ℤ := fun k _ => (k : ℤ)
  have hf_inj : Function.Injective f := by
    intro k₁ k₂ h
    exact Nat.cast_injective (congrFun h ⟨0, hn⟩)
  let s : Finset (Fin n → ℤ) := (Finset.range N).image f
  have hcard : s.card = N := by
    rw [Finset.card_image_of_injective _ hf_inj, Finset.card_range]
  have hle : (N : ℝ≥0∞) ≤ ∑' _ : Fin n → ℤ, (1 : ℝ≥0∞) := by
    calc (N : ℝ≥0∞) = ∑ _ ∈ s, (1 : ℝ≥0∞) := by simp [hcard]
      _ ≤ ∑' _ : Fin n → ℤ, (1 : ℝ≥0∞) := ENNReal.sum_le_tsum s
  have hle' := ENNReal.toReal_mono hne hle
  rw [ENNReal.toReal_natCast] at hle'
  linarith

/-- Dropping `0 < c` causes `integrable_polygauss` to fail: at `c = 0`, `k = 0`, `n = N = 1`, the
constant function `1` is not integrable on the infinite-measure space `ν1 b 1`. -/
theorem not_integrable_polygauss_zero :
    ∃ b : Fin 1 → VS 1, LinearIndependent ℝ b ∧
      ¬ Integrable (fun g : VS 1 × RN 1 =>
        (1 + ‖g‖ ^ 2) ^ 0 * Real.exp (-(0 : ℝ) * (‖g.1‖ ^ 2 + ‖g.2‖ ^ 2))) (ν1 b 1) := by
  refine ⟨exBasis 1, exBasis_li 1, ?_⟩
  have hfun : (fun g : VS 1 × RN 1 =>
      (1 + ‖g‖ ^ 2) ^ 0 * Real.exp (-(0 : ℝ) * (‖g.1‖ ^ 2 + ‖g.2‖ ^ 2))) = fun _ => (1 : ℝ) := by
    ext g; simp
  rw [hfun, integrable_const_iff]
  rintro (h0 | hfin)
  · norm_num at h0
  · have huniv : ν1 (exBasis 1) 1 Set.univ = ⊤ := by
      rw [ν1, ← Set.univ_prod_univ, Measure.prod_prod, νY_univ_eq_top le_rfl]
      have hvol : (volume : Measure (RN 1)) Set.univ ≠ 0 := by
        intro h0
        have hμ0 : (volume : Measure (RN 1)) = 0 := Measure.measure_univ_eq_zero.1 h0
        have hint := integral_gauss_RN (N := 1) 1
        rw [hμ0, integral_zero_measure] at hint
        have hpos : 0 < (Real.sqrt (π / 1)) ^ 1 :=
          pow_pos (Real.sqrt_pos.2 (div_pos Real.pi_pos one_pos)) 1
        linarith
      exact ENNReal.top_mul hvol
    have hlt := hfin.measure_univ_lt_top
    rw [huniv] at hlt
    exact lt_irrefl ⊤ hlt

end U11M6

end
