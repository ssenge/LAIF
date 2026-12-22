import NoiseGrowth.Defs
import NoiseGrowth.Step
import NoiseGrowth.Cone

/-!
# Expansion of the logarithmic mass and existence of the growth rate

The expected logarithm of the mass after `t` steps is the sum of the expected one-step gains, by independence of
the noise from the past. The growth rate exists by subadditivity of the expected logarithm of the total population.
-/

namespace NoiseGrowth

open MeasureTheory ProbabilityTheory Filter Topology

variable {n Ω : Type*} [Fintype n] [DecidableEq n] [MeasurableSpace Ω]

section PopLemmas

lemma pop_succ_apply (B : Matrix n n ℝ) (s : ℝ) (z : ℕ → n × n → ℝ) (t : ℕ) (i : n) :
    pop B s z (t + 1) i = ∑ j, B i j * Real.exp (s * z t (i, j)) * pop B s z t j := by
  simp only [pop, Matrix.mulVec, dotProduct, noisy, Matrix.of_apply]

lemma pop_congr (B : Matrix n n ℝ) (s : ℝ) {z z' : ℕ → n × n → ℝ} :
    ∀ t, (∀ τ < t, z τ = z' τ) → pop B s z t = pop B s z' t
  | 0, _ => rfl
  | t + 1, h => by
    simp only [pop]
    rw [h t (Nat.lt_succ_self t), pop_congr B s t fun τ hτ => h τ (Nat.lt_succ_of_lt hτ)]

lemma measurable_pop {α : Type*} [MeasurableSpace α] (B : Matrix n n ℝ) (s : ℝ) {z : α → ℕ → n × n → ℝ}
    (hz : ∀ τ e, Measurable fun a => z a τ e) : ∀ t i, Measurable fun a => pop B s (z a) t i
  | 0, _ => by simp only [pop]; exact measurable_const
  | t + 1, i => by
    simp only [pop_succ_apply]
    exact Finset.measurable_sum _ fun j _ =>
      (measurable_const.mul (Real.measurable_exp.comp (measurable_const.mul (hz t (i, j))))).mul
        (measurable_pop B s hz t j)

lemma measurable_mass_pop {α : Type*} [MeasurableSpace α] (B : Matrix n n ℝ) (s : ℝ) {z : α → ℕ → n × n → ℝ}
    (hz : ∀ τ e, Measurable fun a => z a τ e) (v : n → ℝ) (t : ℕ) :
    Measurable fun a => mass v (pop B s (z a) t) := by
  unfold mass
  exact Finset.measurable_sum _ fun i _ => measurable_const.mul (measurable_pop B s hz t i)

lemma measurable_weight_pop {α : Type*} [MeasurableSpace α] (B : Matrix n n ℝ) (s lam : ℝ)
    {z : α → ℕ → n × n → ℝ} (hz : ∀ τ e, Measurable fun a => z a τ e) (v : n → ℝ) (t : ℕ) :
    Measurable fun a => weight B lam v (pop B s (z a) t) := by
  refine Measurable.of_eval fun e => ?_
  unfold weight
  exact (measurable_const.mul (measurable_pop B s hz t e.2)).div
    (measurable_const.mul (measurable_mass_pop B s hz v t))

/-- The state lies between fixed multiples of the noiseless state. -/
lemma pop_bounds {B : Matrix n n ℝ} (hB : IsPrim B) (s : ℝ) {z : ℕ → n × n → ℝ} {M : ℝ}
    (hz : ∀ t e, |z t e| ≤ M) (t : ℕ) (i : n) :
    Real.exp (-(|s| * M)) ^ t * pop B 0 z t i ≤ pop B s z t i ∧
      pop B s z t i ≤ Real.exp (|s| * M) ^ t * pop B 0 z t i := by
  induction t generalizing i with
  | zero => simp [pop]
  | succ t ih =>
    have he : ∀ e : n × n, |s * z t e| ≤ |s| * M := fun e => by
      rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hz t e) (abs_nonneg s)
    have h0 : ∀ j, 0 ≤ pop B 0 z t j := fun j => (pop_pos hB 0 z t j).le
    simp only [pop_succ_apply, zero_mul, Real.exp_zero, mul_one, Finset.mul_sum]
    constructor
    · refine Finset.sum_le_sum fun j _ => ?_
      calc Real.exp (-(|s| * M)) ^ (t + 1) * (B i j * pop B 0 z t j)
          = B i j * Real.exp (-(|s| * M)) * (Real.exp (-(|s| * M)) ^ t * pop B 0 z t j) := by ring
        _ ≤ B i j * Real.exp (s * z t (i, j)) * pop B s z t j :=
            mul_le_mul (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (abs_le.1 (he _)).1) (hB.nonneg i j))
              (ih j).1 (mul_nonneg (pow_nonneg (Real.exp_pos _).le _) (h0 j))
              (mul_nonneg (hB.nonneg i j) (Real.exp_pos _).le)
    · refine Finset.sum_le_sum fun j _ => ?_
      calc B i j * Real.exp (s * z t (i, j)) * pop B s z t j
          ≤ B i j * Real.exp (|s| * M) * (Real.exp (|s| * M) ^ t * pop B 0 z t j) :=
            mul_le_mul (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (abs_le.1 (he _)).2) (hB.nonneg i j))
              (ih j).2 (pop_pos hB s z t j).le (mul_nonneg (hB.nonneg i j) (Real.exp_pos _).le)
        _ = Real.exp (|s| * M) ^ (t + 1) * (B i j * pop B 0 z t j) := by ring

lemma mass_pos [Nonempty n] {v x : n → ℝ} (hv : ∀ i, 0 < v i) (hx : ∀ i, 0 < x i) : 0 < mass v x :=
  Finset.sum_pos (fun i _ => mul_pos (hv i) (hx i)) Finset.univ_nonempty

lemma integrable_log_mass (P : Measure Ω) [IsProbabilityMeasure P] [Nonempty n] {B : Matrix n n ℝ}
    (hB : IsPrim B) {Z : ℕ → Ω → n × n → ℝ} {M : ℝ} (hZ : IsNoise P B Z M) {v : n → ℝ} (hv : ∀ i, 0 < v i)
    (s : ℝ) (t : ℕ) : Integrable (fun ω => Real.log (mass v (pop B s (fun τ => Z τ ω) t))) P := by
  have hm : ∀ τ e, Measurable fun ω => Z τ ω e := fun τ e => measurable_coord (hZ.meas τ) e
  set c : n → ℝ := pop B 0 (fun _ _ => 0) t with hc
  have hc0 : ∀ ω, pop B 0 (fun τ => Z τ ω) t = c := by
    intro ω
    have : ∀ k, pop B 0 (fun τ => Z τ ω) k = pop B 0 (fun _ _ => 0) k := by
      intro k
      induction k with
      | zero => rfl
      | succ k ih =>
        funext i
        simp only [pop_succ_apply, zero_mul, ih]
    exact this t
  have hcpos : ∀ i, 0 < c i := fun i => pop_pos hB 0 _ t i
  set lo := mass v (fun i => Real.exp (-(|s| * M)) ^ t * c i)
  set hi := mass v (fun i => Real.exp (|s| * M) ^ t * c i)
  have hlo : 0 < lo := mass_pos hv fun i => mul_pos (pow_pos (Real.exp_pos _) _) (hcpos i)
  refine Integrable.of_bound
    (Real.measurable_log.comp (measurable_mass_pop B s hm v t)).aestronglyMeasurable
    (max |Real.log lo| |Real.log hi|) (ae_of_all _ fun ω => ?_)
  have hb := fun i => pop_bounds hB s (z := fun τ => Z τ ω) (fun τ e => hZ.bound τ ω e) t i
  simp only [hc0 ω] at hb
  have h1 : lo ≤ mass v (pop B s (fun τ => Z τ ω) t) :=
    Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hb i).1 (hv i).le
  have h2 : mass v (pop B s (fun τ => Z τ ω) t) ≤ hi :=
    Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hb i).2 (hv i).le
  rw [Real.norm_eq_abs]
  have l1 := Real.log_le_log hlo h1
  have l2 := Real.log_le_log (hlo.trans_le h1) h2
  exact abs_le_max_abs_abs l1 l2

lemma mass_one (x : n → ℝ) : mass (fun _ => 1) x = ∑ i, x i := by simp [mass]

lemma integrable_log_total (P : Measure Ω) [IsProbabilityMeasure P] [Nonempty n] {B : Matrix n n ℝ}
    (hB : IsPrim B) {Z : ℕ → Ω → n × n → ℝ} {M : ℝ} (hZ : IsNoise P B Z M) (s : ℝ) (t : ℕ) :
    Integrable (fun ω => Real.log (∑ i, pop B s (fun τ => Z τ ω) t i)) P := by
  simpa only [mass_one] using integrable_log_mass P hB hZ (v := fun _ => 1) (fun _ => one_pos) s t

end PopLemmas

theorem integrable_gain_weight (P : Measure Ω) [IsProbabilityMeasure P] [Nonempty n] {B : Matrix n n ℝ}
    (hB : IsPrim B) {Z : ℕ → Ω → n × n → ℝ} {M : ℝ} (hZ : IsNoise P B Z M) {lam : ℝ} (hlam : 0 < lam)
    {v : n → ℝ} (hv : ∀ i, 0 < v i) (hvB : Matrix.vecMul v B = lam • v) (s : ℝ) (t : ℕ) :
    Integrable (fun ω => gain P (Z 0) s (weight B lam v (pop B s (fun τ => Z τ ω) t))) P := by
  have hm : ∀ τ e, Measurable fun ω => Z τ ω e := fun τ e => measurable_coord (hZ.meas τ) e
  have hq := measurable_weight_pop B s lam hm v t
  have hF : Measurable fun p : Ω × Ω => Real.log (∑ e, weight B lam v (pop B s (fun τ => Z τ p.1) t) e *
      Real.exp (s * Z 0 p.2 e)) :=
    Real.measurable_log.comp (Finset.measurable_sum _ fun e _ =>
      (((measurable_pi_iff.1 hq) e).comp measurable_fst).mul
        (Real.measurable_exp.comp (measurable_const.mul ((hm 0 e).comp measurable_snd))))
  have hG : StronglyMeasurable fun ω => gain P (Z 0) s (weight B lam v (pop B s (fun τ => Z τ ω) t)) := by
    unfold gain
    exact hF.stronglyMeasurable.integral_prod_right'
  refine Integrable.of_bound hG.aestronglyMeasurable (|s| * M) (ae_of_all _ fun ω => ?_)
  have hx : ∀ i, 0 < pop B s (fun τ => Z τ ω) t i := fun i => pop_pos hB s _ t i
  unfold gain
  refine (norm_integral_le_of_norm_le_const (C := |s| * M) (ae_of_all _ fun ω' => ?_)).trans
    (by simp)
  rw [Real.norm_eq_abs]
  exact abs_logsum_le (Z := Z 0) (hZ.bound 0) (weight_nonneg hB.nonneg hlam hv hx)
    (weight_sum hlam hv hvB hx) ω'

/-- The state at time `t` is independent of the noise at time `t`. -/
lemma indepFun_weight (P : Measure Ω) {B : Matrix n n ℝ}
    {Z : ℕ → Ω → n × n → ℝ} {M : ℝ} (hZ : IsNoise P B Z M) (lam : ℝ) (v : n → ℝ) (s : ℝ) (t : ℕ) :
    IndepFun (fun ω => weight B lam v (pop B s (fun τ => Z τ ω) t)) (Z t) P := by
  have h := hZ.indep.indepFun_finset (Finset.range t) {t} (by simp) hZ.meas
  set ext : (Finset.range t → n × n → ℝ) → ℕ → n × n → ℝ :=
    fun y τ => if h : τ ∈ Finset.range t then y ⟨τ, h⟩ else 0 with hext
  have hextm : ∀ τ e, Measurable fun y => ext y τ e := by
    intro τ e
    by_cases hτ : τ ∈ Finset.range t
    · simp only [hext, dif_pos hτ]
      exact (measurable_pi_apply e).comp (measurable_pi_apply _)
    · simp only [hext, dif_neg hτ]
      exact measurable_const
  have h' := h.comp (measurable_weight_pop B s lam hextm v t)
    (measurable_pi_apply (⟨t, Finset.mem_singleton_self t⟩ : ({t} : Finset ℕ)))
  have e : (fun ω => weight B lam v (pop B s (fun τ => Z τ ω) t))
      = (fun y => weight B lam v (pop B s (ext y) t)) ∘ fun ω (i : Finset.range t) => Z i ω := by
    funext ω
    simp only [Function.comp_apply]
    rw [pop_congr B s t (z := fun τ => Z τ ω) (z' := ext fun i => Z i ω) fun τ hτ => by
      simp only [hext, dif_pos (Finset.mem_range.2 hτ)]]
  rw [e]
  exact h'

/-- The expected logarithmic factor of one step is the expected gain at the current state. -/
lemma integral_log_factor (P : Measure Ω) [IsProbabilityMeasure P] [Nonempty n] {B : Matrix n n ℝ}
    (hB : IsPrim B) {Z : ℕ → Ω → n × n → ℝ} {M : ℝ} (hZ : IsNoise P B Z M) {lam : ℝ} (hlam : 0 < lam)
    {v : n → ℝ} (hv : ∀ i, 0 < v i) (hvB : Matrix.vecMul v B = lam • v) (s : ℝ) (t : ℕ) :
    Integrable (fun ω => Real.log (∑ e, weight B lam v (pop B s (fun τ => Z τ ω) t) e *
      Real.exp (s * Z t ω e))) P ∧
    ∫ ω, Real.log (∑ e, weight B lam v (pop B s (fun τ => Z τ ω) t) e * Real.exp (s * Z t ω e)) ∂P
      = ∫ ω, gain P (Z 0) s (weight B lam v (pop B s (fun τ => Z τ ω) t)) ∂P := by
  have hm : ∀ τ e, Measurable fun ω => Z τ ω e := fun τ e => measurable_coord (hZ.meas τ) e
  set q : Ω → n × n → ℝ := fun ω => weight B lam v (pop B s (fun τ => Z τ ω) t) with hqdef
  have hq : Measurable q := measurable_weight_pop B s lam hm v t
  set F : (n × n → ℝ) × (n × n → ℝ) → ℝ :=
    fun p => Real.log (∑ e, p.1 e * Real.exp (s * p.2 e)) with hFdef
  have hF : Measurable F :=
    Real.measurable_log.comp (Finset.measurable_sum _ fun e _ =>
      ((measurable_pi_apply e).comp measurable_fst).mul
        (Real.measurable_exp.comp (measurable_const.mul ((measurable_pi_apply e).comp measurable_snd))))
  have hpair : Measurable fun ω => (q ω, Z t ω) := hq.prodMk (hZ.meas t)
  have hint : Integrable (fun ω => F (q ω, Z t ω)) P := by
    refine Integrable.of_bound (hF.comp hpair).aestronglyMeasurable (|s| * M) (ae_of_all _ fun ω => ?_)
    have hx : ∀ i, 0 < pop B s (fun τ => Z τ ω) t i := fun i => pop_pos hB s _ t i
    rw [Real.norm_eq_abs]
    exact abs_logsum_le (Z := Z t) (hZ.bound t) (weight_nonneg hB.nonneg hlam hv hx)
      (weight_sum hlam hv hvB hx) ω
  refine ⟨hint, ?_⟩
  have hmap : P.map (fun ω => (q ω, Z t ω)) = (P.map q).prod (P.map (Z t)) :=
    (indepFun_iff_map_prod_eq_prod_map_map hq.aemeasurable (hZ.meas t).aemeasurable).1
      (indepFun_weight P hZ lam v s t)
  have : IsProbabilityMeasure (P.map q) := (Measure.isProbabilityMeasure_map_iff hq.aemeasurable).2 inferInstance
  have : IsProbabilityMeasure (P.map (Z t)) := (Measure.isProbabilityMeasure_map_iff (hZ.meas t).aemeasurable).2 inferInstance
  have hFint : Integrable F ((P.map q).prod (P.map (Z t))) := by
    rw [← hmap]
    exact (integrable_map_measure hF.aestronglyMeasurable hpair.aemeasurable).2 hint
  have hinner : ∀ a : n × n → ℝ, ∫ b, F (a, b) ∂(P.map (Z t)) = gain P (Z 0) s a := by
    intro a
    have ha : Measurable fun b => F (a, b) := hF.comp measurable_prodMk_left
    rw [(hZ.ident t).map_eq, integral_map (hZ.meas 0).aemeasurable ha.aestronglyMeasurable]
    rfl
  calc ∫ ω, F (q ω, Z t ω) ∂P = ∫ p, F p ∂(P.map fun ω => (q ω, Z t ω)) :=
        (integral_map hpair.aemeasurable hF.aestronglyMeasurable).symm
    _ = ∫ a, ∫ b, F (a, b) ∂(P.map (Z t)) ∂(P.map q) := by rw [hmap, integral_prod F hFint]
    _ = ∫ a, gain P (Z 0) s a ∂(P.map q) := by simp only [hinner]
    _ = ∫ ω, gain P (Z 0) s (q ω) ∂P := by
        refine integral_map hq.aemeasurable ?_
        have : StronglyMeasurable fun a : n × n → ℝ => ∫ b, F (a, b) ∂(P.map (Z t)) :=
          hF.stronglyMeasurable.integral_prod_right'
        simp only [hinner] at this
        exact this.aestronglyMeasurable

theorem log_mass_expansion (P : Measure Ω) [IsProbabilityMeasure P] [Nonempty n] {B : Matrix n n ℝ}
    (hB : IsPrim B) {Z : ℕ → Ω → n × n → ℝ} {M : ℝ} (hZ : IsNoise P B Z M) {lam : ℝ} (hlam : 0 < lam)
    {v : n → ℝ} (hv : ∀ i, 0 < v i) (hvB : Matrix.vecMul v B = lam • v) (s : ℝ) (t : ℕ) :
    ∫ ω, Real.log (mass v (pop B s (fun τ => Z τ ω) t)) ∂P = Real.log (∑ i, v i) + t * Real.log lam +
      ∑ τ ∈ Finset.range t, ∫ ω, gain P (Z 0) s (weight B lam v (pop B s (fun σ => Z σ ω) τ)) ∂P := by
  induction t with
  | zero => simp [pop, mass]
  | succ t ih =>
    obtain ⟨hint, heq⟩ := integral_log_factor P hB hZ hlam hv hvB s t
    have hstep : ∀ ω, Real.log (mass v (pop B s (fun τ => Z τ ω) (t + 1)))
        = Real.log lam + Real.log (mass v (pop B s (fun τ => Z τ ω) t))
          + Real.log (∑ e, weight B lam v (pop B s (fun τ => Z τ ω) t) e * Real.exp (s * Z t ω e)) := by
      intro ω
      have hx : ∀ i, 0 < pop B s (fun τ => Z τ ω) t i := fun i => pop_pos hB s _ t i
      have ha := mass_pos hv hx
      have hS : 0 < ∑ e, weight B lam v (pop B s (fun τ => Z τ ω) t) e * Real.exp (s * Z t ω e) :=
        lt_of_lt_of_le (Real.exp_pos _) (sumexp_bounds _ (fun e => s * Z t ω e)
          (weight_nonneg hB.nonneg hlam hv hx) (weight_sum hlam hv hvB hx) (B := |s| * M) fun e => by
            rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hZ.bound t ω e) (abs_nonneg s)).1
      rw [mass_succ hB hlam hv s (fun τ => Z τ ω) t,
        Real.log_mul (mul_pos hlam ha).ne' hS.ne', Real.log_mul hlam.ne' ha.ne']
    have h1 := integrable_log_mass P hB hZ hv s t
    have h2 : Integrable (fun ω => Real.log lam + Real.log (mass v (pop B s (fun τ => Z τ ω) t))) P :=
      (integrable_const _).add h1
    simp only [hstep]
    rw [integral_add h2 hint, integral_add (integrable_const _) h1, integral_const, heq, ih,
      Finset.sum_range_succ]
    simp
    ring

theorem growthAvg_sub_mass (P : Measure Ω) [IsProbabilityMeasure P] [Nonempty n] {B : Matrix n n ℝ}
    (hB : IsPrim B) {Z : ℕ → Ω → n × n → ℝ} {M : ℝ} (hZ : IsNoise P B Z M) {v : n → ℝ} (hv : ∀ i, 0 < v i)
    (s : ℝ) : Tendsto (fun t : ℕ => growthAvg P B Z s t -
      (∫ ω, Real.log (mass v (pop B s (fun τ => Z τ ω) t)) ∂P) / t) atTop (𝓝 0) := by
  obtain ⟨imin, _, hmin⟩ := Finset.exists_min_image Finset.univ v Finset.univ_nonempty
  obtain ⟨imax, _, hmax⟩ := Finset.exists_max_image Finset.univ v Finset.univ_nonempty
  set C := max |Real.log (v imin)| |Real.log (v imax)| with hC
  have hd : ∀ t : ℕ, |(∫ ω, Real.log (∑ i, pop B s (fun τ => Z τ ω) t i) ∂P)
      - ∫ ω, Real.log (mass v (pop B s (fun τ => Z τ ω) t)) ∂P| ≤ C := by
    intro t
    rw [← integral_sub (integrable_log_total P hB hZ s t) (integrable_log_mass P hB hZ hv s t),
      ← Real.norm_eq_abs]
    refine (norm_integral_le_of_norm_le_const (C := C) (ae_of_all _ fun ω => ?_)).trans (by simp)
    have hx : ∀ i, 0 < pop B s (fun τ => Z τ ω) t i := fun i => pop_pos hB s _ t i
    have hS : 0 < ∑ i, pop B s (fun τ => Z τ ω) t i := Finset.sum_pos (fun i _ => hx i) Finset.univ_nonempty
    have ha := mass_pos hv hx
    have h1 : v imin * ∑ i, pop B s (fun τ => Z τ ω) t i ≤ mass v (pop B s (fun τ => Z τ ω) t) := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (hmin i (Finset.mem_univ _)) (hx i).le
    have h2 : mass v (pop B s (fun τ => Z τ ω) t) ≤ v imax * ∑ i, pop B s (fun τ => Z τ ω) t i := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (hmax i (Finset.mem_univ _)) (hx i).le
    have l1 := Real.log_le_log (mul_pos (hv _) hS) h1
    have l2 := Real.log_le_log ha h2
    rw [Real.log_mul (hv _).ne' hS.ne'] at l1 l2
    rw [Real.norm_eq_abs, abs_le]
    have a1 := le_abs_self (Real.log (v imin))
    have a2 := neg_abs_le (Real.log (v imax))
    have b1 : |Real.log (v imin)| ≤ C := le_max_left _ _
    have b2 : |Real.log (v imax)| ≤ C := le_max_right _ _
    have a3 := neg_abs_le (Real.log (v imin))
    have a4 := le_abs_self (Real.log (v imax))
    constructor <;> linarith
  refine squeeze_zero_norm (fun t => ?_) (tendsto_const_div_atTop_nhds_zero_nat C)
  unfold growthAvg
  rw [← sub_div, Real.norm_eq_abs, abs_div, Nat.abs_cast]
  exact div_le_div_of_nonneg_right (hd t) (Nat.cast_nonneg _)

/-- Submultiplicativity of the total population along consecutive blocks of the noise. -/
lemma pop_add_le {B : Matrix n n ℝ} (hB : IsPrim B) (s : ℝ) (z : ℕ → n × n → ℝ) (m k : ℕ) (i : n) :
    pop B s z (m + k) i ≤ (∑ j, pop B s z m j) * pop B s (fun τ => z (m + τ)) k i := by
  induction k generalizing i with
  | zero =>
    simp only [add_zero, pop, mul_one]
    exact Finset.single_le_sum (f := fun j => pop B s z m j) (fun j _ => (pop_pos hB s z m j).le)
      (Finset.mem_univ i)
  | succ k ih =>
    rw [← add_assoc, pop_succ_apply, pop_succ_apply, Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ => ?_
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left (ih j) (mul_nonneg (hB.nonneg i j) (Real.exp_pos _).le)

/-- A later block of the noise gives the same expected logarithm of the total population. -/
lemma integral_log_total_shift (P : Measure Ω) [IsProbabilityMeasure P] {B : Matrix n n ℝ}
    {Z : ℕ → Ω → n × n → ℝ} {M : ℝ} (hZ : IsNoise P B Z M) (s : ℝ) (m k : ℕ) :
    ∫ ω, Real.log (∑ i, pop B s (fun τ => Z (m + τ) ω) k i) ∂P
      = ∫ ω, Real.log (∑ i, pop B s (fun τ => Z τ ω) k i) ∂P := by
  set ext : (Fin k → n × n → ℝ) → ℕ → n × n → ℝ := fun y τ => if h : τ < k then y ⟨τ, h⟩ else 0 with hext
  have hextm : ∀ τ e, Measurable fun y => ext y τ e := by
    intro τ e
    by_cases hτ : τ < k
    · simp only [hext, dif_pos hτ]
      exact (measurable_pi_apply e).comp (measurable_pi_apply _)
    · simp only [hext, dif_neg hτ]
      exact measurable_const
  set F : (Fin k → n × n → ℝ) → ℝ := fun y => Real.log (∑ i, pop B s (ext y) k i) with hFdef
  have hF : Measurable F :=
    Real.measurable_log.comp (Finset.measurable_sum _ fun i _ => measurable_pop B s hextm k i)
  have key : ∀ m : ℕ, ∫ ω, Real.log (∑ i, pop B s (fun τ => Z (m + τ) ω) k i) ∂P
      = ∫ y, F y ∂(Measure.pi fun _ : Fin k => P.map (Z 0)) := by
    intro m
    have hmeas : Measurable fun ω (i : Fin k) => Z (m + i) ω :=
      Measurable.of_eval fun i => hZ.meas _
    have hind : iIndepFun (fun i : Fin k => Z (m + i)) P :=
      hZ.indep.precomp (g := fun i : Fin k => m + (i : ℕ)) fun a b h => Fin.ext (Nat.add_left_cancel h)
    have hmap := (iIndepFun_iff_map_fun_eq_pi_map fun i : Fin k => (hZ.meas (m + i)).aemeasurable).1 hind
    have hid : (fun i : Fin k => P.map (Z (m + i))) = fun _ => P.map (Z 0) :=
      funext fun i => (hZ.ident _).map_eq
    rw [hid] at hmap
    rw [← hmap, integral_map hmeas.aemeasurable hF.aestronglyMeasurable]
    refine integral_congr_ae (ae_of_all _ fun ω => ?_)
    simp only [hFdef]
    rw [pop_congr B s k (z := fun τ => Z (m + τ) ω) (z' := ext fun i => Z (m + i) ω) fun τ hτ => by
      simp only [hext, dif_pos hτ]]
  rw [key m]
  simpa using (key 0).symm

theorem exists_growth (P : Measure Ω) [IsProbabilityMeasure P] [Nonempty n] {B : Matrix n n ℝ}
    (hB : IsPrim B) {Z : ℕ → Ω → n × n → ℝ} {M : ℝ} (hZ : IsNoise P B Z M) {lam : ℝ} (hlam : 0 < lam)
    {v : n → ℝ} (hv : ∀ i, 0 < v i) (hvB : Matrix.vecMul v B = lam • v) (s : ℝ) :
    ∃ g : ℝ, Tendsto (growthAvg P B Z s) atTop (𝓝 g) := by
  set A : ℕ → ℝ := fun t => ∫ ω, Real.log (∑ i, pop B s (fun τ => Z τ ω) t i) ∂P with hA
  have hsub : Subadditive A := by
    intro m k
    have hshift : Integrable (fun ω => Real.log (∑ i, pop B s (fun τ => Z (m + τ) ω) k i)) P := by
      have hZ' : IsNoise P B (fun τ => Z (m + τ)) M :=
        { meas := fun τ => hZ.meas _
          indep := hZ.indep.precomp (add_right_injective m)
          ident := fun τ => (hZ.ident _).trans (hZ.ident _).symm
          bound := fun τ => hZ.bound _
          mean_zero := fun e he => by
            have h := ((hZ.ident (m + 0)).comp (measurable_pi_apply e)).integral_eq
            exact h.trans (hZ.mean_zero e he) }
      exact integrable_log_total P hB hZ' s k
    have h1 := integrable_log_total P hB hZ s m
    simp only [hA]
    rw [← integral_log_total_shift P hZ s m k, ← integral_add h1 hshift]
    refine integral_mono (integrable_log_total P hB hZ s (m + k)) (h1.add hshift) fun ω => ?_
    have hpos : ∀ (z : ℕ → n × n → ℝ) t, 0 < ∑ i, pop B s z t i := fun z t =>
      Finset.sum_pos (fun i _ => pop_pos hB s z t i) Finset.univ_nonempty
    simp only
    rw [← Real.log_mul (hpos _ _).ne' (hpos _ _).ne']
    refine Real.log_le_log (hpos _ _) ?_
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ => pop_add_le hB s (fun τ => Z τ ω) m k i
  have hlow : ∀ t : ℕ, t * Real.log lam ≤ A t := by
    intro t
    obtain ⟨imax, _, hmax⟩ := Finset.exists_max_image Finset.univ v Finset.univ_nonempty
    have hsumv : v imax ≤ ∑ i, v i :=
      Finset.single_le_sum (fun j _ => (hv j).le) (Finset.mem_univ imax)
    have hgain : 0 ≤ ∑ τ ∈ Finset.range t,
        ∫ ω, gain P (Z 0) s (weight B lam v (pop B s (fun σ => Z σ ω) τ)) ∂P := by
      refine Finset.sum_nonneg fun τ _ => integral_nonneg fun ω => ?_
      have hx : ∀ i, 0 < pop B s (fun σ => Z σ ω) τ i := fun i => pop_pos hB s _ τ i
      refine gain_nonneg P (hZ.meas 0) (hZ.bound 0) (Finset.univ.filter fun e : n × n => 0 < B e.1 e.2)
        (fun e he => hZ.mean_zero e (Finset.mem_filter.1 he).2) s (weight_nonneg hB.nonneg hlam hv hx)
        (fun e he => weight_eq_zero lam v _ ?_) (weight_sum hlam hv hvB hx)
      have : ¬ 0 < B e.1 e.2 := fun h => he (Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩)
      exact le_antisymm (not_lt.1 this) (hB.nonneg _ _)
    have hle : ∫ ω, Real.log (mass v (pop B s (fun τ => Z τ ω) t)) ∂P ≤ Real.log (v imax) + A t := by
      have h1 := integrable_log_total P hB hZ s t
      have h2 : ∫ ω, (Real.log (v imax) + Real.log (∑ i, pop B s (fun τ => Z τ ω) t i)) ∂P
          = Real.log (v imax) + A t := by
        rw [integral_add (integrable_const _) h1, integral_const]
        simp [hA]
      rw [← h2]
      refine integral_mono (integrable_log_mass P hB hZ hv s t) ((integrable_const _).add h1) fun ω => ?_
      have hx : ∀ i, 0 < pop B s (fun τ => Z τ ω) t i := fun i => pop_pos hB s _ t i
      have hS : 0 < ∑ i, pop B s (fun τ => Z τ ω) t i :=
        Finset.sum_pos (fun i _ => hx i) Finset.univ_nonempty
      simp only
      rw [← Real.log_mul (hv _).ne' hS.ne']
      refine Real.log_le_log (mass_pos hv hx) ?_
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (hmax i (Finset.mem_univ _)) (hx i).le
    rw [log_mass_expansion P hB hZ hlam hv hvB s t] at hle
    have := Real.log_le_log (hv imax) hsumv
    linarith
  have hbdd : BddBelow (Set.range fun t => A t / t) := by
    refine ⟨min 0 (Real.log lam), ?_⟩
    rintro _ ⟨t, rfl⟩
    rcases Nat.eq_zero_or_pos t with h | h
    · simp [h]
    · refine (min_le_right _ _).trans ?_
      rw [le_div_iff₀ (by exact_mod_cast h), mul_comm]
      exact hlow t
  exact ⟨_, hsub.tendsto_lim hbdd⟩

/-! ### Non-vacuity: independent fair coins on the product space -/

section Coins

/-- The law of an infinite sequence of independent fair coins. -/
noncomputable def coinsP : Measure (ℕ → Bool) := Measure.infinitePi fun _ => coinP

/-- Noise of size one, with the sign of the coin on the diagonal and the opposite sign off it. -/
def coinsZ (n : Type*) [DecidableEq n] : ℕ → (ℕ → Bool) → n × n → ℝ :=
  fun t ω e => (if ω t then 1 else -1) * (if e.1 = e.2 then 1 else -1)

instance : IsProbabilityMeasure coinsP := by unfold coinsP; infer_instance

/-- The independent fair coins satisfy `IsNoise` for every matrix `B`. -/
theorem coins_isNoise (B : Matrix n n ℝ) : IsNoise coinsP B (coinsZ n) 1 := by
  set f : Bool → n × n → ℝ := fun b e => (if b then 1 else -1) * (if e.1 = e.2 then 1 else -1) with hf
  have hfm : Measurable f := measurable_of_finite _
  have hZ : ∀ t, coinsZ n t = fun ω => f (ω t) := fun t => rfl
  have hmeas : ∀ t, Measurable (coinsZ n t) := fun t => by
    rw [hZ]; exact hfm.comp (measurable_pi_apply t)
  have hmp : ∀ t : ℕ, MeasurePreserving (fun ω : ℕ → Bool => ω t) coinsP coinP := fun t =>
    measurePreserving_eval_infinitePi (fun _ : ℕ => coinP) t
  have hmap : ∀ t, coinsP.map (coinsZ n t) = coinP.map f := fun t => by
    rw [hZ, ← (hmp t).map_eq, Measure.map_map hfm (measurable_pi_apply t)]
    rfl
  refine ⟨hmeas, ?_, fun t => ⟨(hmeas t).aemeasurable, (hmeas 0).aemeasurable, by rw [hmap, hmap]⟩,
    fun t ω e => ?_, fun e _ => ?_⟩
  · exact iIndepFun_infinitePi (P := fun _ : ℕ => coinP) (X := fun _ => f) fun _ => hfm
  · simp only [coinsZ]
    split_ifs <;> simp
  · have h : ∫ ω, coinsZ n 0 ω e ∂coinsP = ∫ b, f b e ∂coinP := by
      rw [← (hmp 0).map_eq, integral_map (measurable_pi_apply 0).aemeasurable
        (measurable_of_finite _).aestronglyMeasurable]
      rfl
    rw [h, coin_integral]
    by_cases he : e.1 = e.2 <;> simp [hf, he]

/-- The all-ones matrix on two stages. -/
def onesB : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun _ _ => 1

lemma onesB_isPrim : IsPrim onesB :=
  ⟨fun _ _ => zero_le_one, 1, one_pos, fun i j => by simp [onesB]⟩

lemma onesB_vecMul : Matrix.vecMul (fun _ => (1 : ℝ)) onesB = (2 : ℝ) • fun _ => (1 : ℝ) := by
  funext i
  simp [Matrix.vecMul, dotProduct, onesB]

/-- Non-vacuity of `integrable_gain_weight`. -/
theorem integrable_gain_weight_nonvacuous (s : ℝ) (t : ℕ) :
    Integrable (fun ω => gain coinsP (coinsZ (Fin 2) 0) s
      (weight onesB 2 (fun _ => 1) (pop onesB s (fun τ => coinsZ (Fin 2) τ ω) t))) coinsP :=
  integrable_gain_weight coinsP onesB_isPrim (coins_isNoise onesB) two_pos (fun _ => one_pos) onesB_vecMul s t

/-- Non-vacuity of `log_mass_expansion`. -/
theorem log_mass_expansion_nonvacuous (s : ℝ) (t : ℕ) :
    ∫ ω, Real.log (mass (fun _ => 1) (pop onesB s (fun τ => coinsZ (Fin 2) τ ω) t)) ∂coinsP
      = Real.log (∑ _i : Fin 2, (1 : ℝ)) + t * Real.log 2 +
        ∑ τ ∈ Finset.range t, ∫ ω, gain coinsP (coinsZ (Fin 2) 0) s
          (weight onesB 2 (fun _ => 1) (pop onesB s (fun σ => coinsZ (Fin 2) σ ω) τ)) ∂coinsP :=
  log_mass_expansion coinsP onesB_isPrim (coins_isNoise onesB) two_pos (fun _ => one_pos) onesB_vecMul s t

/-- Non-vacuity of `growthAvg_sub_mass`. -/
theorem growthAvg_sub_mass_nonvacuous (s : ℝ) :
    Tendsto (fun t : ℕ => growthAvg coinsP onesB (coinsZ (Fin 2)) s t -
      (∫ ω, Real.log (mass (fun _ => 1) (pop onesB s (fun τ => coinsZ (Fin 2) τ ω) t)) ∂coinsP) / t)
      atTop (𝓝 0) :=
  growthAvg_sub_mass coinsP onesB_isPrim (coins_isNoise onesB) (fun _ => one_pos) s

/-- Non-vacuity of `exists_growth`. -/
theorem exists_growth_nonvacuous (s : ℝ) :
    ∃ g : ℝ, Tendsto (growthAvg coinsP onesB (coinsZ (Fin 2)) s) atTop (𝓝 g) :=
  exists_growth coinsP onesB_isPrim (coins_isNoise onesB) two_pos (fun _ => one_pos) onesB_vecMul s

end Coins

end NoiseGrowth
