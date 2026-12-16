import Mathlib
import NtruParseval
import NtruGamma
import NtruFamily
import NtruEmb
import NtruLog
namespace NtruThreshold
open MeasureTheory ProbabilityTheory Real
open scoped NNReal ENNReal

/-- Classical: for Γ ~ Gamma(2,1) (density x e^{-x} on (0,∞)), E ln Γ = ψ(2) = 1 - γ and Var ln Γ = ψ'(2) = π²/6 - 1. Source: ψ(1) = -γ, ψ'(1) = π²/6 and the recurrences ψ(z+1) = ψ(z) + 1/z, ψ'(z+1) = ψ'(z) - 1/z² (Abramowitz-Stegun 6.3.2, 6.3.5, 6.4.2, 6.4.6). -/
def GammaLogMoments : Prop :=
  (∫ x in Set.Ioi (0:ℝ), Real.log x * (x * Real.exp (-x))) = 1 - Real.eulerMascheroniConstant ∧
  (∫ x in Set.Ioi (0:ℝ), (Real.log x - (1 - Real.eulerMascheroniConstant)) ^ 2 * (x * Real.exp (-x))) = Real.pi ^ 2 / 6 - 1

/-- (G) threshold algebra -/
theorem threshold_algebra (c : ℝ) (hc : 0 < c) :
    c ^ 2 * Real.exp (1 - Real.eulerMascheroniConstant) / 2 < 1 ↔ c < Real.sqrt (2 * Real.exp (Real.eulerMascheroniConstant - 1)) := by
  have hpos : 0 < 2 * Real.exp (Real.eulerMascheroniConstant - 1) := by positivity
  rw [Real.lt_sqrt hc.le]
  have h : Real.exp (1 - Real.eulerMascheroniConstant) * Real.exp (Real.eulerMascheroniConstant - 1) = 1 := by
    rw [← Real.exp_add]; simp
  have he := Real.exp_pos (1 - Real.eulerMascheroniConstant)
  constructor
  · intro H
    have : c ^ 2 * Real.exp (1 - Real.eulerMascheroniConstant) < 2 := by linarith
    have := mul_lt_mul_of_pos_right this (Real.exp_pos (Real.eulerMascheroniConstant - 1))
    nlinarith [h]
  · intro H
    have := mul_lt_mul_of_pos_right H he
    nlinarith [h]

/-- (F) with centre μ = ln(c² e^{1-γ}/2) and variance (π²/3-2)/n: Chebyshev for an average of n/2 i.i.d. scaled terms.
Abstract form: Γ_j i.i.d. (j < m), L_j = ln Γ_j with mean 1-γ, variance v = π²/6-1, S = (2/n) Σ L_j, n = 2m:
P(|S - (1-γ)| ≥ ε) ≤ (2 v / n) / ε². -/
theorem chebyshev_step {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (m : ℕ) (hm : 0 < m) (L : Fin m → Ω → ℝ) (hL : ∀ j, Measurable (L j))
    (hind : iIndepFun L P) (hmean : ∀ j, ∫ ω, L j ω ∂P = 1 - Real.eulerMascheroniConstant)
    (hvar : ∀ j, variance (L j) P = Real.pi ^ 2 / 6 - 1) (hL2 : ∀ j, MemLp (L j) 2 P) (ε : ℝ) (hε : 0 < ε) :
    (P {ω | ε ≤ |(1 / (m : ℝ)) * ∑ j, L j ω - (1 - Real.eulerMascheroniConstant)|}).toReal
      ≤ (Real.pi ^ 2 / 6 - 1) / (m * ε ^ 2) := by
  have hmR : (0:ℝ) < m := by exact_mod_cast hm
  set μ := 1 - Real.eulerMascheroniConstant
  set v := Real.pi ^ 2 / 6 - 1
  set X : Ω → ℝ := fun ω => (1 / (m : ℝ)) * ∑ j, L j ω with hX
  have hS : MemLp (∑ j, L j) 2 P := memLp_finsetSum' _ (fun j _ => hL2 j)
  have hSfun : (∑ j, L j) = fun ω => ∑ j, L j ω := by ext ω; simp
  have hXm : MemLp X 2 P := by
    have := hS.const_mul (1 / (m:ℝ))
    simpa [hX, hSfun] using this
  have hEX : P[X] = μ := by
    simp only [hX]
    rw [integral_const_mul, integral_finsetSum _ (fun j _ => (hL2 j).integrable one_le_two)]
    simp [hmean]
    field_simp
  have hVX : variance X P = v / m := by
    have h1 : variance X P = (1 / (m:ℝ)) ^ 2 * variance (∑ j, L j) P := by
      have : X = fun ω => (1 / (m:ℝ)) * (∑ j, L j) ω := by ext ω; simp [hX]
      rw [this, variance_const_mul]
    rw [h1, IndepFun.variance_sum (fun j _ => hL2 j)]
    · simp [hvar]; field_simp
    · intro i _ j _ hij
      exact hind.indepFun hij
  have hcheb := meas_ge_le_variance_div_sq hXm hε
  rw [hEX, hVX] at hcheb
  have : ((v / m) / ε ^ 2) = v / (m * ε ^ 2) := by field_simp
  rw [this] at hcheb
  have hnn : 0 ≤ v / (m * ε ^ 2) := by
    have : 0 ≤ variance X P := variance_nonneg _ _
    rw [hVX] at this
    have : 0 ≤ v / m / ε^2 := by positivity
    simpa [div_div, mul_comm] using this
  calc (P {ω | ε ≤ |X ω - μ|}).toReal ≤ (ENNReal.ofReal (v / (m * ε ^ 2))).toReal :=
        ENNReal.toReal_mono ENNReal.ofReal_ne_top hcheb
    _ = _ := ENNReal.toReal_ofReal hnn

/-- (A) Parseval identity for the odd roots of unity of `x^n + 1`, `n` even, in real form. With
`re_j(f) = Σ_k f_k cos((2j+1) k π/n)` and `im_j(f) = Σ_k f_k sin((2j+1) k π/n)` for `j < n/2`:
`Σ_j (re_j f * re_j g + im_j f * im_j g) = (n/2) Σ_k f_k g_k`.
The evenness of `n` is needed (see `embedding_parseval_odd_false`); it holds for every power of two `n ≥ 2`. -/
theorem embedding_parseval (n : ℕ) (hn : 2 ≤ n) (he : Even n) (f g : Fin n → ℝ) :
    ∑ j : Fin (n / 2), ((∑ k : Fin n, f k * Real.cos ((2 * (j : ℝ) + 1) * k * Real.pi / n)) *
        (∑ k : Fin n, g k * Real.cos ((2 * (j : ℝ) + 1) * k * Real.pi / n)) +
      (∑ k : Fin n, f k * Real.sin ((2 * (j : ℝ) + 1) * k * Real.pi / n)) *
        (∑ k : Fin n, g k * Real.sin ((2 * (j : ℝ) + 1) * k * Real.pi / n)))
      = (n / 2 : ℝ) * ∑ k : Fin n, f k * g k := by
  exact embedding_parseval_even n hn he f g
/-- Theorem 1 (density threshold). `n ≥ 2` a power of two, the coefficient families `F`, `G` of `f`, `g` are
independent with law `N(0, σ²)`, `σ² = c² q / (2 n)`.  `GM = Nm(f f̄ + g ḡ)^{1/n}`.  For every `ε > 0`:
`P(|ln(GM/q) - ln(c² e^{1-γ}/2)| ≥ ε) ≤ (π²/3 - 2)/(n ε²)`. -/
theorem ntru_density_threshold (hΓ : GammaLogMoments)
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (n : ℕ) (hn : 2 ≤ n) (hpow : ∃ k : ℕ, n = 2 ^ k) (c q : ℝ) (hc : 0 < c) (hq : 0 < q)
    (F G : Fin n → Ω → ℝ) (hF : ∀ k, Measurable (F k)) (hG : ∀ k, Measurable (G k))
    (hind : iIndepFun (Sum.elim F G) P)
    (hlaw : ∀ a, P.map (Sum.elim F G a) = gaussianReal 0 (Real.toNNReal (c ^ 2 * q / (2 * n))))
    (ε : ℝ) (hε : 0 < ε) :
    (P {ω | ε ≤ |Real.log (GM n (fun k => F k ω) (fun k => G k ω) / q)
        - Real.log (c ^ 2 * Real.exp (1 - Real.eulerMascheroniConstant) / 2)|}).toReal
      ≤ (Real.pi ^ 2 / 3 - 2) / (n * ε ^ 2) := by
  classical
  obtain ⟨k, hk⟩ := hpow
  have hk0 : k ≠ 0 := by rintro rfl; omega
  have hev : Even n := by rw [hk]; exact (Nat.even_pow.mpr ⟨even_two, hk0⟩)
  obtain ⟨m, rfl⟩ := hev
  have hm : 0 < m := by omega
  have hmR : (0:ℝ) < m := by exact_mod_cast hm
  have hnR : ((m + m : ℕ) : ℝ) = m + m := by push_cast; ring
  set γ := Real.eulerMascheroniConstant with hγ
  set v : ℝ≥0 := Real.toNNReal (c ^ 2 * q / (2 * ((m + m : ℕ) : ℝ))) with hv
  have hvpos : (0:ℝ) < c ^ 2 * q / (2 * ((m + m : ℕ) : ℝ)) := by rw [hnR]; positivity
  have hvR : (v : ℝ) = c ^ 2 * q / (2 * ((m + m : ℕ) : ℝ)) := Real.coe_toNNReal _ hvpos.le
  have hv0 : 0 < v := by
    have : (0:ℝ) < v := by rw [hvR]; exact hvpos
    exact_mod_cast this
  have hmeas : ∀ a, Measurable (Sum.elim F G a) := by
    intro a; cases a with
    | inl k => exact hF k
    | inr k => exact hG k
  obtain ⟨Γ, hΓm, hΓind, hΓlaw, hΓeq⟩ := gamma_family P m hm (Sum.elim F G) v hv0 hmeas hind hlaw
  -- the logs
  have hmom : ∀ j, MemLp (fun ω => Real.log (Γ j ω)) 2 P ∧ ∫ ω, Real.log (Γ j ω) ∂P = 1 - γ ∧
      variance (fun ω => Real.log (Γ j ω)) P = Real.pi ^ 2 / 6 - 1 :=
    fun j => log_moments P (Γ j) (hΓm j) (hΓlaw j) hΓ.1 hΓ.2
  have hLind : iIndepFun (fun j ω => Real.log (Γ j ω)) P :=
    hΓind.comp (fun _ => Real.log) (fun _ => Real.measurable_log)
  have hcheb := chebyshev_step P m hm (fun j ω => Real.log (Γ j ω))
    (fun j => Real.measurable_log.comp (hΓm j)) hLind (fun j => (hmom j).2.1) (fun j => (hmom j).2.2)
    (fun j => (hmom j).1) ε hε
  -- positivity a.e.
  have hpos : ∀ᵐ ω ∂P, ∀ j, 0 < Γ j ω := by
    rw [ae_all_iff]
    intro j
    have h := gamma2_ae_pos
    rw [← hΓlaw j] at h
    exact (ae_map_iff (hΓm j).aemeasurable measurableSet_Ioi).1 h
  have hset : {ω | ε ≤ |Real.log (GM (m + m) (fun k => F k ω) (fun k => G k ω) / q)
        - Real.log (c ^ 2 * Real.exp (1 - γ) / 2)|}
      =ᵐ[P] {ω | ε ≤ |(1 / (m : ℝ)) * ∑ j, Real.log (Γ j ω) - (1 - γ)|} := by
    filter_upwards [hpos] with ω hω
    apply propext
    try simp only [Set.mem_setOf_eq]
    have hX : ∀ j : Fin m, embNormSq (m + m) (Fin.castAdd m j) (fun k => F k ω) (fun k => G k ω)
        = 2 * ((v : ℝ) * m) * Γ j ω := by
      intro j
      rw [Xj_eq]
      have : (fun a => Sum.elim (fun k => F k ω) (fun k => G k ω) a) = fun a => Sum.elim F G a ω := by
        funext a; cases a <;> rfl
      simp only [this]
      exact hΓeq ω j
    have h2vm : 2 * ((v : ℝ) * m) = c ^ 2 * q / 2 := by
      rw [hvR, hnR]; field_simp; ring
    have hXpos : ∀ j : Fin m, 0 < embNormSq (m + m) (Fin.castAdd m j) (fun k => F k ω) (fun k => G k ω) := by
      intro j; rw [hX j, h2vm]; have := hω j; positivity
    have hNm : Nm (m + m) (fun k => F k ω) (fun k => G k ω) =
        (∏ j : Fin m, embNormSq (m + m) (Fin.castAdd m j) (fun k => F k ω) (fun k => G k ω)) ^ 2 := Nm_eq _ _ _
    have hprodpos : 0 < ∏ j : Fin m, embNormSq (m + m) (Fin.castAdd m j) (fun k => F k ω) (fun k => G k ω) :=
      Finset.prod_pos (fun j _ => hXpos j)
    have hlogGM : Real.log (GM (m + m) (fun k => F k ω) (fun k => G k ω))
        = Real.log (c ^ 2 * q / 2) + (1 / (m : ℝ)) * ∑ j, Real.log (Γ j ω) := by
      unfold GM
      rw [Real.log_rpow (by rw [hNm]; positivity), hNm, Real.log_pow, Real.log_prod (fun j _ => (hXpos j).ne')]
      simp_rw [hX, h2vm]
      have : ∀ j : Fin m, Real.log (c ^ 2 * q / 2 * Γ j ω) = Real.log (c ^ 2 * q / 2) + Real.log (Γ j ω) := by
        intro j
        rw [Real.log_mul (by positivity) (hω j).ne']
      simp_rw [this]
      rw [Finset.sum_add_distrib]
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      rw [hnR]
      push_cast
      field_simp
      ring
    have hGMpos : 0 < GM (m + m) (fun k => F k ω) (fun k => G k ω) := by
      unfold GM; rw [hNm]; positivity
    have hcenter : Real.log (c ^ 2 * Real.exp (1 - γ) / 2) = Real.log (c ^ 2 / 2) + (1 - γ) := by
      rw [show c ^ 2 * Real.exp (1 - γ) / 2 = c ^ 2 / 2 * Real.exp (1 - γ) by ring,
        Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_exp]
    have hq2 : Real.log (c ^ 2 * q / 2) = Real.log (c ^ 2 / 2) + Real.log q := by
      rw [show c ^ 2 * q / 2 = c ^ 2 / 2 * q by ring, Real.log_mul (by positivity) hq.ne']
    have hdiff : Real.log (GM (m + m) (fun k => F k ω) (fun k => G k ω) / q)
        - Real.log (c ^ 2 * Real.exp (1 - γ) / 2) = (1 / (m : ℝ)) * ∑ j, Real.log (Γ j ω) - (1 - γ) := by
      rw [Real.log_div hGMpos.ne' hq.ne', hlogGM, hcenter, hq2]; ring
    rw [hdiff]
  rw [measure_congr hset]
  refine hcheb.trans (le_of_eq ?_)
  rw [hnR]
  field_simp
  ring

/-- Non-vacuity (hypotheses): for every `n` there is a probability space carrying independent
`N(0, σ²)` coefficient families `F`, `G`, namely the product Gaussian measure on `ℝ^{n ⊕ n}`. -/
theorem ntru_hyp_satisfiable (n : ℕ) (c q : ℝ) :
    ∃ P : Measure (Fin n ⊕ Fin n → ℝ), IsProbabilityMeasure P ∧
      (∀ k, Measurable (fun ω : Fin n ⊕ Fin n → ℝ => ω (Sum.inl k))) ∧
      (∀ k, Measurable (fun ω : Fin n ⊕ Fin n → ℝ => ω (Sum.inr k))) ∧
      iIndepFun (Sum.elim (fun k (ω : Fin n ⊕ Fin n → ℝ) => ω (Sum.inl k))
        (fun k (ω : Fin n ⊕ Fin n → ℝ) => ω (Sum.inr k))) P ∧
      ∀ a, P.map (Sum.elim (fun k (ω : Fin n ⊕ Fin n → ℝ) => ω (Sum.inl k))
        (fun k (ω : Fin n ⊕ Fin n → ℝ) => ω (Sum.inr k)) a)
        = gaussianReal 0 (Real.toNNReal (c ^ 2 * q / (2 * n))) := by
  set v : ℝ≥0 := Real.toNNReal (c ^ 2 * q / (2 * n))
  refine ⟨Measure.pi (fun _ : Fin n ⊕ Fin n => gaussianReal 0 v), inferInstance,
    fun k => measurable_pi_apply _, fun k => measurable_pi_apply _, ?_, ?_⟩
  · have := iIndepFun_pi (μ := fun _ : Fin n ⊕ Fin n => gaussianReal 0 v) (X := fun _ x => x)
      (fun _ => aemeasurable_id)
    convert this using 1
    funext a ω; cases a <;> rfl
  · intro a
    have e : Sum.elim (fun k (ω : Fin n ⊕ Fin n → ℝ) => ω (Sum.inl k))
        (fun k (ω : Fin n ⊕ Fin n → ℝ) => ω (Sum.inr k)) a = fun ω => ω a := by
      cases a <;> rfl
    rw [e]
    exact (measurePreserving_eval (fun _ : Fin n ⊕ Fin n => gaussianReal 0 v) a).map_eq

/-- Non-vacuity (content): the bound is positive, and below `1` for `ε = 1`, `n ≥ 2`; so the
statement is a genuine concentration bound. -/
theorem ntru_bound_content (n : ℕ) (hn : 2 ≤ n) (ε : ℝ) (hε : 0 < ε) :
    0 < (Real.pi ^ 2 / 3 - 2) / (n * ε ^ 2) ∧
      (Real.pi ^ 2 / 3 - 2) / ((n : ℝ) * 1 ^ 2) < 1 := by
  have h3 := Real.pi_gt_three
  have h4 := Real.pi_lt_d2
  have hn' : (2:ℝ) ≤ n := by exact_mod_cast hn
  constructor
  · apply div_pos (by nlinarith) (by positivity)
  · rw [div_lt_one (by positivity)]
    have : Real.pi ^ 2 < 10 := by nlinarith
    nlinarith

/-- Instance of Theorem 1 on the product space, `n ≥ 2` a power of two. -/
theorem ntru_nonvacuous (hΓ : GammaLogMoments) (k : ℕ) (hk : 1 ≤ k) (c q : ℝ) (hc : 0 < c) (hq : 0 < q)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ (P : Measure (Fin (2 ^ k) ⊕ Fin (2 ^ k) → ℝ)), IsProbabilityMeasure P ∧
      (P {ω | ε ≤ |Real.log (GM (2 ^ k) (fun i => ω (Sum.inl i)) (fun i => ω (Sum.inr i)) / q)
        - Real.log (c ^ 2 * Real.exp (1 - Real.eulerMascheroniConstant) / 2)|}).toReal
      ≤ (Real.pi ^ 2 / 3 - 2) / ((2 ^ k : ℕ) * ε ^ 2) := by
  obtain ⟨P, hP, hF, hG, hind, hlaw⟩ := ntru_hyp_satisfiable (2 ^ k) c q
  refine ⟨P, hP, ?_⟩
  have h2 : 2 ≤ 2 ^ k := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) hk
  exact ntru_density_threshold hΓ P (2 ^ k) h2 ⟨k, rfl⟩ c q hc hq _ _ hF hG hind hlaw ε hε

/-- The Parseval identity of the statement of `embedding_parseval` fails for odd `n`
(`n = 3`, `f = g = e₀`): the hypothesis `Even n` cannot be dropped. -/
theorem embedding_parseval_odd_false :
    ¬ (∀ f g : Fin 3 → ℝ,
      ∑ j : Fin (3 / 2), ((∑ k : Fin 3, f k * Real.cos ((2 * (j : ℝ) + 1) * k * Real.pi / (3:ℕ))) *
        (∑ k : Fin 3, g k * Real.cos ((2 * (j : ℝ) + 1) * k * Real.pi / (3:ℕ))) +
      (∑ k : Fin 3, f k * Real.sin ((2 * (j : ℝ) + 1) * k * Real.pi / (3:ℕ))) *
        (∑ k : Fin 3, g k * Real.sin ((2 * (j : ℝ) + 1) * k * Real.pi / (3:ℕ))))
      = ((3:ℕ) / 2 : ℝ) * ∑ k : Fin 3, f k * g k) := by
  intro h
  have := h (fun k => if k = 0 then 1 else 0) (fun k => if k = 0 then 1 else 0)
  simp [Fin.sum_univ_succ] at this
  norm_num at this

#print axioms threshold_algebra
#print axioms chebyshev_step
#print axioms embedding_parseval
#print axioms ntru_density_threshold
#print axioms ntru_hyp_satisfiable
#print axioms ntru_bound_content
#print axioms ntru_nonvacuous
#print axioms embedding_parseval_odd_false

end NtruThreshold
