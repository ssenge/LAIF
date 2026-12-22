import NoiseGrowth.Main

/-!
# The LPA model

Corollary 2: unless the three noise terms are almost surely equal, the critical birth rate is strictly below
its deterministic value.
-/

namespace NoiseGrowth
open MeasureTheory ProbabilityTheory Filter Topology
variable {n Ω : Type*} [Fintype n] [DecidableEq n] [MeasurableSpace Ω]

/-- Low-density LPA matrix, stage order larva, pupa, adult. -/
def lpa (μl μa b : ℝ) : Matrix (Fin 3) (Fin 3) ℝ := !![0, 0, b; 1 - μl, 0, 0; 0, 1, 1 - μa]

/-- Noise terms of larval recruitment, larval survival and adult recruitment and survival, acting on the rows. -/
def rowNoise (ξ : ℕ → Ω → Fin 3 → ℝ) : ℕ → Ω → Fin 3 × Fin 3 → ℝ := fun t ω e => ξ t ω e.1

/-- Birth rates with positive growth rate when rare. -/
def GrowsAt (P : Measure Ω) (μl μa : ℝ) (ξ : ℕ → Ω → Fin 3 → ℝ) (b : ℝ) : Prop :=
  ∃ g : ℝ, 0 < g ∧ Tendsto (growthAvg P (lpa μl μa b) (rowNoise ξ) 1) atTop (𝓝 g)

/-- The LPA matrix is primitive. -/
lemma lpa_isPrim {μl μa b : ℝ} (hl1 : μl < 1) (ha1 : μa < 1) (hb : 0 < b) : IsPrim (lpa μl μa b) := by
  have h1 : 0 < 1 - μl := by linarith
  have h2 : 0 < 1 - μa := by linarith
  constructor
  · intro i j
    fin_cases i <;> fin_cases j <;> simp [lpa, h1.le, h2.le, hb.le]
  · refine ⟨5, by norm_num, fun i j => ?_⟩
    fin_cases i <;> fin_cases j <;>
      simp [lpa, pow_succ, Matrix.mul_apply, Fin.sum_univ_three] <;> positivity

/-- A positive left eigenvector of the LPA matrix, from the positive root of its characteristic
polynomial. -/
lemma lpa_left_eigen {μl μa b : ℝ} (hl1 : μl < 1) (ha : 0 < μa) (ha1 : μa < 1) (hb : 0 < b) :
    ∃ (lam : ℝ) (v : Fin 3 → ℝ), 0 < lam ∧ (∀ i, 0 < v i) ∧
      Matrix.vecMul v (lpa μl μa b) = lam • v := by
  set c := b * (1 - μl) with hc
  have hc0 : 0 < c := mul_pos hb (by linarith)
  set f : ℝ → ℝ := fun x => x ^ 3 - (1 - μa) * x ^ 2 - c with hf
  have hcont : Continuous f := by rw [hf]; fun_prop
  have hX : 0 ≤ f (1 + c) := by
    have h1 : c ≤ 1 + c - (1 - μa) ∨ c ≤ 1 + c - (1 - μa) := Or.inl (by linarith)
    have h2 : (1 : ℝ) ≤ (1 + c) ^ 2 := one_le_pow₀ (by linarith)
    have h3 : 1 * c ≤ (1 + c) ^ 2 * (1 + c - (1 - μa)) :=
      mul_le_mul h2 (h1.elim id id) hc0.le (by positivity)
    have e : f (1 + c) = (1 + c) ^ 2 * (1 + c - (1 - μa)) - c := by simp only [hf]; ring
    rw [e]; linarith
  have h00 : f 0 = -c := by simp [hf]
  obtain ⟨lam, hmem, hroot⟩ := intermediate_value_Icc (by linarith : (0 : ℝ) ≤ 1 + c)
    hcont.continuousOn (show (0 : ℝ) ∈ Set.Icc (f 0) (f (1 + c)) from ⟨by linarith, hX⟩)
  have hlam : 0 < lam := by
    rcases hmem.1.lt_or_eq with h | h
    · exact h
    · rw [← h, h00] at hroot; linarith
  refine ⟨lam, ![(1 - μl) / lam, 1, lam], hlam, ?_, ?_⟩
  · intro i
    fin_cases i
    · exact div_pos (by linarith) hlam
    · exact one_pos
    · exact hlam
  · have hr : lam ^ 3 - (1 - μa) * lam ^ 2 - b * (1 - μl) = 0 := hroot
    funext j
    fin_cases j <;> simp [lpa, Matrix.vecMul, dotProduct, Fin.sum_univ_three]
    · field_simp
    · field_simp
      linear_combination -hr

/-- The noise acting on the rows meets the hypotheses of the theorem. -/
lemma rowNoise_isNoise (P : Measure Ω) {B : Matrix (Fin 3) (Fin 3) ℝ} {ξ : ℕ → Ω → Fin 3 → ℝ} {M : ℝ}
    (hmeas : ∀ t, Measurable (ξ t)) (hind : iIndepFun ξ P) (hid : ∀ t, IdentDistrib (ξ t) (ξ 0) P P)
    (hbd : ∀ t ω i, |ξ t ω i| ≤ M) (hmean : ∀ i, ∫ ω, ξ 0 ω i ∂P = 0) :
    IsNoise P B (rowNoise ξ) M := by
  have hg : Measurable fun (x : Fin 3 → ℝ) (e : Fin 3 × Fin 3) => x e.1 :=
    measurable_pi_iff.2 fun e => measurable_pi_apply e.1
  exact
    { meas := fun t => hg.comp (hmeas t)
      indep := hind.comp (fun _ (x : Fin 3 → ℝ) (e : Fin 3 × Fin 3) => x e.1) fun _ => hg
      ident := fun t => (hid t).comp hg
      bound := fun t ω e => hbd t ω e.1
      mean_zero := fun e _ => hmean e.1 }

/-- Comparison of the population vectors of two matrices with `c B ≤ B'`. -/
lemma pop_mono {B B' : Matrix n n ℝ} (hB : ∀ i j, 0 ≤ B i j) {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ i j, c * B i j ≤ B' i j) (s : ℝ) (z : ℕ → n × n → ℝ) (t : ℕ) (i : n) :
    0 ≤ pop B s z t i ∧ c ^ t * pop B s z t i ≤ pop B' s z t i := by
  induction t generalizing i with
  | zero => simp [pop]
  | succ t ih =>
    simp only [pop, Matrix.mulVec, dotProduct, noisy, Matrix.of_apply]
    refine ⟨Finset.sum_nonneg fun j _ =>
      mul_nonneg (mul_nonneg (hB i j) (Real.exp_pos _).le) (ih j).1, ?_⟩
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ => ?_
    calc c ^ (t + 1) * (B i j * Real.exp (s * z t (i, j)) * pop B s z t j)
        = (c * B i j) * Real.exp (s * z t (i, j)) * (c ^ t * pop B s z t j) := by ring
      _ ≤ B' i j * Real.exp (s * z t (i, j)) * pop B' s z t j :=
          mul_le_mul (mul_le_mul_of_nonneg_right (h i j) (Real.exp_pos _).le) (ih j).2
            (mul_nonneg (pow_nonneg hc _) (ih j).1)
            (mul_nonneg ((mul_nonneg hc (hB i j)).trans (h i j)) (Real.exp_pos _).le)

/-- The population vector under bounded noise is within exponential factors of the deterministic one. -/
lemma lpa_pop_bounds {B : Matrix n n ℝ} (hB : ∀ i j, 0 ≤ B i j) (s : ℝ) (z : ℕ → n × n → ℝ) {M : ℝ}
    (hz : ∀ t e, |z t e| ≤ M) (t : ℕ) (i : n) :
    Real.exp (-(|s| * M)) ^ t * pop B 0 (fun _ _ => 0) t i ≤ pop B s z t i ∧
      pop B s z t i ≤ Real.exp (|s| * M) ^ t * pop B 0 (fun _ _ => 0) t i := by
  have hx : ∀ t e, |s * z t e| ≤ |s| * M := fun t e => by
    rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hz t e) (abs_nonneg s)
  have h0 : ∀ (t : ℕ) i, 0 ≤ pop B 0 (fun _ _ => 0) t i ∧ 0 ≤ pop B s z t i := by
    intro t
    induction t with
    | zero => simp [pop]
    | succ t ih =>
      intro i
      simp only [pop, Matrix.mulVec, dotProduct, noisy, Matrix.of_apply]
      exact ⟨Finset.sum_nonneg fun j _ =>
        mul_nonneg (mul_nonneg (hB i j) (Real.exp_pos _).le) (ih j).1,
        Finset.sum_nonneg fun j _ =>
        mul_nonneg (mul_nonneg (hB i j) (Real.exp_pos _).le) (ih j).2⟩
  induction t generalizing i with
  | zero => simp [pop]
  | succ t ih =>
    simp only [pop, Matrix.mulVec, dotProduct, noisy, Matrix.of_apply, zero_mul, Real.exp_zero, mul_one]
    rw [Finset.mul_sum, Finset.mul_sum]
    constructor
    · refine Finset.sum_le_sum fun j _ => ?_
      calc Real.exp (-(|s| * M)) ^ (t + 1) * (B i j * pop B 0 (fun _ _ => 0) t j)
          = B i j * Real.exp (-(|s| * M)) *
              (Real.exp (-(|s| * M)) ^ t * pop B 0 (fun _ _ => 0) t j) := by ring
        _ ≤ B i j * Real.exp (s * z t (i, j)) * pop B s z t j :=
            mul_le_mul (mul_le_mul_of_nonneg_left
              (Real.exp_le_exp.2 (abs_le.1 (hx t (i, j))).1) (hB i j)) (ih j).1
              (mul_nonneg (pow_nonneg (Real.exp_pos _).le _) (h0 t j).1)
              (mul_nonneg (hB i j) (Real.exp_pos _).le)
    · refine Finset.sum_le_sum fun j _ => ?_
      calc B i j * Real.exp (s * z t (i, j)) * pop B s z t j
          ≤ B i j * Real.exp (|s| * M) *
              (Real.exp (|s| * M) ^ t * pop B 0 (fun _ _ => 0) t j) :=
            mul_le_mul (mul_le_mul_of_nonneg_left
              (Real.exp_le_exp.2 (abs_le.1 (hx t (i, j))).2) (hB i j)) (ih j).2 (h0 t j).2
              (mul_nonneg (hB i j) (Real.exp_pos _).le)
        _ = Real.exp (|s| * M) ^ (t + 1) * (B i j * pop B 0 (fun _ _ => 0) t j) := by ring

/-- The logarithm of the total population is integrable. -/
lemma integrable_log_pop (P : Measure Ω) [IsProbabilityMeasure P] [Nonempty n] {B : Matrix n n ℝ}
    (hB : IsPrim B) {Z : ℕ → Ω → n × n → ℝ} {M : ℝ} (hZ : IsNoise P B Z M) (s : ℝ) (t : ℕ) :
    Integrable (fun ω => Real.log (∑ i, pop B s (fun τ => Z τ ω) t i)) P := by
  have hm : ∀ (t : ℕ) i, Measurable fun ω => pop B s (fun τ => Z τ ω) t i := by
    intro t
    induction t with
    | zero => intro i; simp [pop]
    | succ t ih =>
      intro i
      simp only [pop, Matrix.mulVec, dotProduct, noisy, Matrix.of_apply]
      exact Finset.measurable_sum _ fun j _ => (measurable_const.mul (Real.measurable_exp.comp
        (measurable_const.mul (measurable_coord (hZ.meas t) (i, j))))).mul (ih j)
  set D := ∑ i, pop B 0 (fun _ _ => (0 : ℝ)) t i with hD
  have hD0 : 0 < D := Finset.sum_pos (fun i _ => pop_pos hB _ _ _ i) Finset.univ_nonempty
  refine Integrable.of_bound (Real.measurable_log.comp
    (Finset.measurable_sum _ fun i _ => hm t i)).aestronglyMeasurable
    (|Real.log D| + |(t : ℝ) * (|s| * M)|) (ae_of_all _ fun ω => ?_)
  have hb := fun i => lpa_pop_bounds hB.nonneg s (fun τ => Z τ ω) (fun t e => hZ.bound t ω e) t i
  have hlo : Real.exp (-(|s| * M)) ^ t * D ≤ ∑ i, pop B s (fun τ => Z τ ω) t i := by
    rw [hD, Finset.mul_sum]; exact Finset.sum_le_sum fun i _ => (hb i).1
  have hhi : ∑ i, pop B s (fun τ => Z τ ω) t i ≤ Real.exp (|s| * M) ^ t * D := by
    rw [hD, Finset.mul_sum]; exact Finset.sum_le_sum fun i _ => (hb i).2
  have hpos : 0 < Real.exp (-(|s| * M)) ^ t * D := mul_pos (pow_pos (Real.exp_pos _) _) hD0
  have h1 := Real.log_le_log hpos hlo
  have h2 := Real.log_le_log (hpos.trans_le hlo) hhi
  rw [Real.log_mul (pow_ne_zero _ (Real.exp_pos _).ne') hD0.ne', Real.log_pow, Real.log_exp] at h1 h2
  rw [Real.norm_eq_abs, abs_le]
  have h3 := le_abs_self (Real.log D)
  have h4 := neg_abs_le (Real.log D)
  have h5 := le_abs_self ((t : ℝ) * (|s| * M))
  constructor <;> linarith

/-- Growth rates of two matrices with `c B ≤ B'` differ by at least `log c`. -/
lemma growth_mono (P : Measure Ω) [IsProbabilityMeasure P] [Nonempty n] {B B' : Matrix n n ℝ}
    (hB : IsPrim B) (hB' : IsPrim B') {Z : ℕ → Ω → n × n → ℝ} {M : ℝ} (hZ : IsNoise P B Z M)
    (hZ' : IsNoise P B' Z M) {c : ℝ} (hc : 0 < c) (h : ∀ i j, c * B i j ≤ B' i j) (s g g' : ℝ)
    (hg : Tendsto (growthAvg P B Z s) atTop (𝓝 g)) (hg' : Tendsto (growthAvg P B' Z s) atTop (𝓝 g')) :
    g + Real.log c ≤ g' := by
  refine le_of_tendsto_of_tendsto (hg.add_const (Real.log c)) hg' ?_
  filter_upwards [eventually_gt_atTop 0] with t ht
  have ht0 : (0 : ℝ) < t := by exact_mod_cast ht
  have hi := integrable_log_pop P hB hZ s t
  have hi' := integrable_log_pop P hB' hZ' s t
  have hmono : (t : ℝ) * Real.log c + ∫ ω, Real.log (∑ i, pop B s (fun τ => Z τ ω) t i) ∂P
      ≤ ∫ ω, Real.log (∑ i, pop B' s (fun τ => Z τ ω) t i) ∂P := by
    have hm := integral_mono (μ := P) ((integrable_const ((t : ℝ) * Real.log c)).add hi) hi'
      (fun ω => by
        have hpos : 0 < ∑ i, pop B s (fun τ => Z τ ω) t i :=
          Finset.sum_pos (fun i _ => pop_pos hB _ _ _ i) Finset.univ_nonempty
        have hle : c ^ t * ∑ i, pop B s (fun τ => Z τ ω) t i
            ≤ ∑ i, pop B' s (fun τ => Z τ ω) t i := by
          rw [Finset.mul_sum]
          exact Finset.sum_le_sum fun i _ => (pop_mono hB.nonneg hc.le h s _ t i).2
        have := Real.log_le_log (mul_pos (pow_pos hc _) hpos) hle
        rw [Real.log_mul (pow_ne_zero _ hc.ne') hpos.ne', Real.log_pow] at this
        exact this)
    simp only [Pi.add_apply] at hm
    rw [integral_add (integrable_const _) hi] at hm
    simpa using hm
  unfold growthAvg
  rw [div_add' _ _ _ ht0.ne', div_le_div_iff_of_pos_right ht0]
  linarith

/-- At the deterministic critical birth rate the vector `(1 - μl, 1, 1)` is a left eigenvector with
eigenvalue `1`. -/
lemma lpa_crit_eigen {μl μa : ℝ} (hl1 : μl < 1) :
    Matrix.vecMul ![1 - μl, 1, 1] (lpa μl μa (μa / (1 - μl))) = (1 : ℝ) • ![1 - μl, 1, 1] := by
  have h : (1 - μl) ≠ 0 := by intro h; linarith
  funext j
  fin_cases j <;> simp [lpa, Matrix.vecMul, dotProduct, Fin.sum_univ_three]
  field_simp
  ring

lemma lpa_crit_pos {μl : ℝ} (hl1 : μl < 1) : ∀ i, 0 < (![1 - μl, 1, 1] : Fin 3 → ℝ) i := by
  intro i
  fin_cases i <;> simp <;> linarith

/-- The noise on the rows is constant on the positive entries only if the three terms are equal. -/
lemma rowNoise_scalar_iff (P : Measure Ω) {μl μa b : ℝ} (hl1 : μl < 1) (hb : 0 < b)
    (ξ : ℕ → Ω → Fin 3 → ℝ) :
    IsScalarNoise P (lpa μl μa b) (rowNoise ξ) ↔
      ∀ᵐ ω ∂P, ξ 0 ω 0 = ξ 0 ω 1 ∧ ξ 0 ω 1 = ξ 0 ω 2 := by
  constructor
  · rintro ⟨ζ, h⟩
    filter_upwards [h] with ω hω
    have h0 : ξ 0 ω 0 = ζ ω := hω (0, 2) (by simpa [lpa] using hb)
    have h1 : ξ 0 ω 1 = ζ ω := hω (1, 0) (by simp [lpa]; linarith)
    have h2 : ξ 0 ω 2 = ζ ω := hω (2, 1) (by simp [lpa])
    exact ⟨h0.trans h1.symm, h1.trans h2.symm⟩
  · intro h
    refine ⟨fun ω => ξ 0 ω 0, ?_⟩
    filter_upwards [h] with ω hω e _
    obtain ⟨i, j⟩ := e
    show ξ 0 ω i = ξ 0 ω 0
    fin_cases i
    · rfl
    · exact hω.1.symm
    · exact (hω.1.trans hω.2).symm

/-- Corollary 2: unless the three noise terms are almost surely equal, the growth rate when rare is already positive
for all birth rates above some `b₁` strictly below the deterministic critical value `μa / (1 - μl)`. -/
theorem lpa_critical_lt (P : Measure Ω) [IsProbabilityMeasure P] {μl μa : ℝ} (hl : 0 < μl) (hl1 : μl < 1)
    (ha : 0 < μa) (ha1 : μa < 1) {ξ : ℕ → Ω → Fin 3 → ℝ} {M : ℝ} (hmeas : ∀ t, Measurable (ξ t))
    (hind : iIndepFun ξ P) (hid : ∀ t, IdentDistrib (ξ t) (ξ 0) P P) (hbd : ∀ t ω i, |ξ t ω i| ≤ M)
    (hmean : ∀ i, ∫ ω, ξ 0 ω i ∂P = 0)
    (hne : ¬ ∀ᵐ ω ∂P, ξ 0 ω 0 = ξ 0 ω 1 ∧ ξ 0 ω 1 = ξ 0 ω 2) :
    (∃ b₁ : ℝ, 0 < b₁ ∧ b₁ < μa / (1 - μl) ∧ ∀ b, b₁ < b → GrowsAt P μl μa ξ b) ∧
      sInf {b : ℝ | 0 < b ∧ GrowsAt P μl μa ξ b} < μa / (1 - μl) := by
  set b0 := μa / (1 - μl) with hb0def
  have hb0 : 0 < b0 := div_pos ha (by linarith)
  have hZ : ∀ b, IsNoise P (lpa μl μa b) (rowNoise ξ) M := fun b =>
    rowNoise_isNoise P hmeas hind hid hbd hmean
  have hprim0 := lpa_isPrim hl1 ha1 hb0
  obtain ⟨γ0, hγ0, -, -, -, hgt⟩ := growth_main P hprim0 (hZ b0) one_pos (lpa_crit_pos hl1)
    (lpa_crit_eigen hl1)
  have hg0 : 0 < γ0 1 := by
    have := hgt (mt (rowNoise_scalar_iff P hl1 hb0 ξ).1 hne) 1 one_ne_zero
    rwa [Real.log_one] at this
  set b1 := b0 * Real.exp (-(γ0 1 / 2)) with hb1
  have hb10 : 0 < b1 := mul_pos hb0 (Real.exp_pos _)
  have hb1lt : b1 < b0 := by
    have : Real.exp (-(γ0 1 / 2)) < 1 := Real.exp_lt_one_iff.2 (by linarith)
    calc b1 < b0 * 1 := mul_lt_mul_of_pos_left this hb0
      _ = b0 := mul_one _
  have hgrow : ∀ b, b1 < b → GrowsAt P μl μa ξ b := by
    intro b hb
    have hbpos : 0 < b := hb10.trans hb
    have hprim := lpa_isPrim hl1 ha1 hbpos
    obtain ⟨lam, v, hlam, hv, hvB⟩ := lpa_left_eigen hl1 ha ha1 hbpos
    obtain ⟨g, hg⟩ := exists_growth P hprim (hZ b) hlam hv hvB 1
    refine ⟨g, ?_, hg⟩
    set c := min 1 (b / b0) with hc
    have hc0 : 0 < c := lt_min one_pos (div_pos hbpos hb0)
    have hcb : c * b0 ≤ b := by
      calc c * b0 ≤ (b / b0) * b0 := mul_le_mul_of_nonneg_right (min_le_right _ _) hb0.le
        _ = b := div_mul_cancel₀ _ hb0.ne'
    have hle : ∀ i j, c * lpa μl μa b0 i j ≤ lpa μl μa b i j := by
      intro i j
      have hc1 : c ≤ 1 := min_le_left _ _
      have h1 : c * (1 - μl) ≤ 1 - μl := mul_le_of_le_one_left (by linarith) hc1
      have h2 : c * (1 - μa) ≤ 1 - μa := mul_le_of_le_one_left (by linarith) hc1
      fin_cases i <;> fin_cases j <;> simp [lpa] <;> assumption
    have h := growth_mono P hprim0 hprim (hZ b0) (hZ b) hc0 hle 1 (γ0 1) g (hγ0 1) hg
    have hlogc : -(γ0 1 / 2) ≤ Real.log c := by
      rw [Real.le_log_iff_exp_le hc0]
      refine le_min (Real.exp_le_one_iff.2 (by linarith)) ?_
      rw [le_div_iff₀ hb0, mul_comm]
      exact hb.le
    linarith
  refine ⟨⟨b1, hb10, hb1lt, hgrow⟩, ?_⟩
  have hmid : b1 < (b1 + b0) / 2 := by linarith
  have hbdd : BddBelow {b : ℝ | 0 < b ∧ GrowsAt P μl μa ξ b} := ⟨0, fun x hx => hx.1.le⟩
  exact (csInf_le hbdd ⟨hb10.trans hmid, hgrow _ hmid⟩).trans_lt (by linarith)

/-- Contrast case: with one common noise term the growth rate at `μa / (1 - μl)` is exactly zero. -/
theorem lpa_common_noise (P : Measure Ω) [IsProbabilityMeasure P] {μl μa : ℝ} (hl : 0 < μl) (hl1 : μl < 1)
    (ha : 0 < μa) (ha1 : μa < 1) {ξ : ℕ → Ω → Fin 3 → ℝ} {M : ℝ} (hmeas : ∀ t, Measurable (ξ t))
    (hind : iIndepFun ξ P) (hid : ∀ t, IdentDistrib (ξ t) (ξ 0) P P) (hbd : ∀ t ω i, |ξ t ω i| ≤ M)
    (hmean : ∀ i, ∫ ω, ξ 0 ω i ∂P = 0)
    (heq : ∀ᵐ ω ∂P, ξ 0 ω 0 = ξ 0 ω 1 ∧ ξ 0 ω 1 = ξ 0 ω 2) :
    Tendsto (growthAvg P (lpa μl μa (μa / (1 - μl))) (rowNoise ξ) 1) atTop (𝓝 0) := by
  have hb0 : 0 < μa / (1 - μl) := div_pos ha (by linarith)
  obtain ⟨γ, hγ, -, -, hsc, -⟩ := growth_main P (lpa_isPrim hl1 ha1 hb0)
    (rowNoise_isNoise P hmeas hind hid hbd hmean) one_pos (lpa_crit_pos hl1) (lpa_crit_eigen hl1)
  have h := hsc ((rowNoise_scalar_iff P hl1 hb0 ξ).2 heq) 1
  rw [Real.log_one] at h
  exact h ▸ hγ 1

/-! ### Non-vacuity: independent fair coins -/

/-- The law of three independent fair coins at each time, independent over time. -/
noncomputable def coinSpace : Measure (ℕ → Fin 3 → Bool) :=
  Measure.infinitePi fun _ => Measure.pi fun _ => coinP

instance : IsProbabilityMeasure coinSpace := by unfold coinSpace; infer_instance

/-- Noise `±1` given by the coins. -/
def coinXi : ℕ → (ℕ → Fin 3 → Bool) → Fin 3 → ℝ := fun t ω i => if ω t i then 1 else -1

lemma coinXi_hyps : (∀ t, Measurable (coinXi t)) ∧ iIndepFun coinXi coinSpace ∧
    (∀ t, IdentDistrib (coinXi t) (coinXi 0) coinSpace coinSpace) ∧
    (∀ t ω i, |coinXi t ω i| ≤ 1) ∧ (∀ i, ∫ ω, coinXi 0 ω i ∂coinSpace = 0) ∧
    ¬ ∀ᵐ ω ∂coinSpace, coinXi 0 ω 0 = coinXi 0 ω 1 ∧ coinXi 0 ω 1 = coinXi 0 ω 2 := by
  set f : (Fin 3 → Bool) → Fin 3 → ℝ := fun x i => if x i then 1 else -1 with hf
  have hfm : Measurable f := measurable_of_finite _
  have hm : ∀ t, Measurable (coinXi t) := fun t => hfm.comp (measurable_pi_apply t)
  have hlaw : ∀ t, MeasurePreserving (Function.eval t) coinSpace
      (Measure.pi fun _ : Fin 3 => coinP) := fun t =>
    measurePreserving_eval_infinitePi (fun _ : ℕ => Measure.pi fun _ : Fin 3 => coinP) t
  refine ⟨hm, ?_, ?_, ?_, ?_, ?_⟩
  · exact iIndepFun_infinitePi (P := fun _ : ℕ => Measure.pi fun _ : Fin 3 => coinP)
      (X := fun _ => f) fun _ => hfm
  · intro t
    have h : IdentDistrib (Function.eval t) (Function.eval 0) coinSpace coinSpace :=
      ⟨(hlaw t).measurable.aemeasurable, (hlaw 0).measurable.aemeasurable,
        (hlaw t).map_eq.trans (hlaw 0).map_eq.symm⟩
    exact h.comp hfm
  · intro t ω i
    unfold coinXi
    split <;> simp
  · intro i
    have h1 : ∫ ω, coinXi 0 ω i ∂coinSpace = ∫ x, f x i ∂(Measure.pi fun _ : Fin 3 => coinP) := by
      rw [← (hlaw 0).map_eq, integral_map (hlaw 0).measurable.aemeasurable
        (measurable_of_finite (fun x : Fin 3 → Bool => f x i)).aestronglyMeasurable]
      rfl
    have h2 : ∫ x, f x i ∂(Measure.pi fun _ : Fin 3 => coinP)
        = ∫ b, (if b then (1 : ℝ) else -1) ∂coinP :=
      integral_comp_eval (μ := fun _ : Fin 3 => coinP) (i := i)
        (f := fun b : Bool => if b then (1 : ℝ) else -1)
        (measurable_of_finite _).aestronglyMeasurable
    rw [h1, h2, coin_integral]
    simp
  · intro h
    have hc : coinP {true} ≠ 0 ∧ coinP {false} ≠ 0 := by simp [coinP]
    set x0 : Fin 3 → Bool := ![true, false, true] with hx0
    have hx : (Measure.pi fun _ : Fin 3 => coinP) {x0} ≠ 0 := by
      rw [Measure.pi_singleton]
      refine Finset.prod_ne_zero_iff.2 fun i _ => ?_
      cases x0 i
      · exact hc.2
      · exact hc.1
    have hpre : coinSpace (Function.eval 0 ⁻¹' {x0}) ≠ 0 := by
      rw [(hlaw 0).measure_preimage (measurableSet_singleton _).nullMeasurableSet]
      exact hx
    refine hpre (measure_mono_null (fun ω hω => ?_) (ae_iff.1 h))
    have h0 : ω 0 = x0 := hω
    simp [coinXi, h0, hx0]
    norm_num

/-- Non-vacuity of `lpa_critical_lt`: independent fair coins meet all its hypotheses. -/
theorem lpa_critical_lt_nonvacuous :
    sInf {b : ℝ | 0 < b ∧ GrowsAt coinSpace (1 / 2) (1 / 2) coinXi b} < (1 / 2) / (1 - 1 / 2) := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := coinXi_hyps
  exact (lpa_critical_lt coinSpace (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    h1 h2 h3 h4 h5 h6).2

/-- Non-vacuity of `lpa_common_noise`: one common fair coin. -/
theorem lpa_common_noise_nonvacuous :
    Tendsto (growthAvg coinSpace (lpa (1 / 2) (1 / 2) ((1 / 2) / (1 - 1 / 2)))
      (rowNoise fun t ω _ => coinXi t ω 0) 1) atTop (𝓝 0) := by
  obtain ⟨h1, h2, h3, h4, h5, -⟩ := coinXi_hyps
  have hg : Measurable fun (x : Fin 3 → ℝ) (_ : Fin 3) => x 0 :=
    measurable_pi_iff.2 fun _ => measurable_pi_apply 0
  exact lpa_common_noise coinSpace (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (ξ := fun t ω _ => coinXi t ω 0) (M := 1) (fun t => hg.comp (h1 t))
    (h2.comp (fun _ (x : Fin 3 → ℝ) (_ : Fin 3) => x 0) fun _ => hg) (fun t => (h3 t).comp hg) (fun t ω _ => h4 t ω 0)
    (fun _ => h5 0) (ae_of_all _ fun _ => ⟨rfl, rfl⟩)

/-- Non-vacuity of `growth_main`: a primitive matrix with noise that is not constant on the positive
entries, and a growth rate strictly above `log lam`. -/
theorem growth_main_nonvacuous :
    ∃ γ : ℝ → ℝ, (∀ s, Tendsto (growthAvg coinSpace (lpa (1 / 2) (1 / 2) ((1 / 2) / (1 - 1 / 2)))
      (rowNoise coinXi) s) atTop (𝓝 (γ s))) ∧ Real.log 1 < γ 1 := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := coinXi_hyps
  have hl : (1 / 2 : ℝ) < 1 := by norm_num
  have hb : (0 : ℝ) < (1 / 2) / (1 - 1 / 2) := by norm_num
  obtain ⟨γ, hγ, -, -, -, hgt⟩ := growth_main coinSpace (lpa_isPrim hl hl hb)
    (rowNoise_isNoise coinSpace h1 h2 h3 h4 h5) one_pos (lpa_crit_pos hl) (lpa_crit_eigen hl)
  exact ⟨γ, hγ, hgt (mt (rowNoise_scalar_iff coinSpace hl hb coinXi).1 h6) 1 one_ne_zero⟩

/-- Non-vacuity of `growth_second_order`: the matrix whose four entries are `1/2` has both Perron
vectors, and independent fair coins on the rows meet the noise hypotheses. -/
theorem growth_second_order_nonvacuous :
    ∃ C : ℝ, ∀ s : ℝ, |s| ≤ 1 → ∀ g : ℝ,
      Tendsto (growthAvg coinSpace (Matrix.of fun _ _ : Fin 2 => (1 / 2 : ℝ))
        (fun t ω e => coinXi t ω e.1.castSucc) s) atTop (𝓝 g) →
      |g - Real.log 1 - s ^ 2 / 2 * ∫ ω, wvar (weight (Matrix.of fun _ _ : Fin 2 => (1 / 2 : ℝ)) 1
        (fun _ => 1) (fun _ => 1 / 2)) (fun e => coinXi 0 ω e.1.castSucc) ∂coinSpace|
        ≤ C * |s| ^ 3 := by
  obtain ⟨h1, h2, h3, h4, h5, -⟩ := coinXi_hyps
  have hg : Measurable fun (x : Fin 3 → ℝ) (e : Fin 2 × Fin 2) => x e.1.castSucc :=
    measurable_pi_iff.2 fun e => measurable_pi_apply _
  have hB : IsPrim (Matrix.of fun _ _ : Fin 2 => (1 / 2 : ℝ)) :=
    ⟨fun _ _ => by simp, ⟨1, one_pos, fun _ _ => by simp⟩⟩
  have hZ : IsNoise coinSpace (Matrix.of fun _ _ : Fin 2 => (1 / 2 : ℝ))
      (fun t ω e => coinXi t ω e.1.castSucc) 1 :=
    { meas := fun t => hg.comp (h1 t)
      indep := h2.comp (fun _ (x : Fin 3 → ℝ) (e : Fin 2 × Fin 2) => x e.1.castSucc) fun _ => hg
      ident := fun t => (h3 t).comp hg
      bound := fun t ω e => h4 t ω _
      mean_zero := fun e _ => h5 _ }
  exact growth_second_order coinSpace hB hZ one_pos (v := fun _ => 1) (u := fun _ => 1 / 2)
    (fun _ => one_pos) (by funext j; simp [Matrix.vecMul, dotProduct]) (fun _ => by norm_num)
    (by funext j; simp [Matrix.mulVec, dotProduct]) (by simp [mass])

end NoiseGrowth
