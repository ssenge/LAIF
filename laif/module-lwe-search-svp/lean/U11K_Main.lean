import MlweA
import MlweC

/-!
# Corollary 4. Divergence of independent Gaussian coordinates

In the orthonormal coordinates of a slot plane a rate a gives two real
variances a²/(2π). There are N real coordinates in each of m' samples.
For the perturbed law relative to the spherical law the variance ratio r
lies in [1, 1 + ρ]. In the opposite order it lies in [1/(1 + ρ), 1].
Both intervals give (r - 1 - log r)/2 ≤ x²/2 for 0 ≤ ρ ≤ 1/50 and
x = 1 - 1/(1 + ρ). Statistical distance is half the total variation norm.

The statement is proved for the Gaussian product measures themselves. The
abstract finite laws used elsewhere in the project carry their own
divergence hypothesis.

The probability inequalities have no computational cost primitives.
-/

noncomputable section

open Real MeasureTheory ProbabilityTheory InformationTheory
open scoped ENNReal

namespace U11K

/-- A centered Gaussian with density proportional to exp(-π y²/a²) for a > 0. -/
def normal (a : ℝ) : Measure ℝ := gaussianReal 0 (MlweA.gv (a ^ 2))

variable {ι : Type} [Fintype ι]

/-- Joint law in independent real coordinates. -/
def noise (s : ι → ℝ) : Measure (ι → ℝ) :=
  Measure.pi fun i => normal (s i)

instance noise_prob (s : ι → ℝ) : IsProbabilityMeasure (noise s) := by
  unfold noise normal
  infer_instance

/-- One coordinate of the Gaussian divergence at variance ratio r. -/
def coordKL (r : ℝ) : ℝ := (r - 1 - log r) / 2

/-- Gaussian divergence and additivity for independent coordinates,
as in [1, Lemma 20.2]. The common variance factor 1/(2π) cancels. -/
def GaussianKLFormula (s t : ι → ℝ) : Prop :=
  (∀ i, 0 < s i → 0 < t i →
    klDiv (normal (s i)) (normal (t i)) =
      ENNReal.ofReal (coordKL (s i ^ 2 / t i ^ 2))) ∧
  klDiv (noise s) (noise t) = ∑ i, klDiv (normal (s i)) (normal (t i))

variable {Ω : Type} [MeasurableSpace Ω]

/-- Statistical distance in the normalization of half the total variation norm. -/
def sd (μ ν : Measure Ω) : ℝ := tvDist μ ν / 2

/-- Elements of Information Theory, Lemma 11.6.1, with natural logarithms
and finite relative entropy. -/
def PinskerIneq (μ ν : Measure Ω) : Prop :=
  IsProbabilityMeasure μ → IsProbabilityMeasure ν → klDiv μ ν ≠ ∞ →
    sd μ ν ≤ √((klDiv μ ν).toReal / 2)

/-- The relative decrease of the reciprocal variance ratio. -/
def gap (ρ : ℝ) : ℝ := 1 - 1 / (1 + ρ)

lemma gap_eq {ρ : ℝ} (hρ : 0 ≤ ρ) : gap ρ = ρ / (1 + ρ) := by
  unfold gap
  field_simp <;> ring

lemma gap_le {ρ : ℝ} (hρ : 0 ≤ ρ) : gap ρ ≤ ρ := by
  rw [gap_eq hρ, div_le_iff₀ (by positivity)]
  nlinarith [sq_nonneg ρ]

/-- The tangent bound for log at the square root gives a quadratic
remainder with coefficient (t + 2)/t for t = √r. -/
lemma log_remainder {r : ℝ} (hr : 0 < r) :
    r - 1 - log r ≤ (√r - 1) ^ 2 * ((√r + 2) / √r) := by
  have ht := Real.sqrt_pos.2 hr
  have hl := Real.one_sub_inv_le_log_of_pos ht
  rw [Real.log_sqrt hr.le] at hl
  calc
    _ ≤ (√r) ^ 2 - 1 - 2 * (1 - (√r)⁻¹) := by
      rw [Real.sq_sqrt hr.le]
      linarith
    _ = _ := by field_simp <;> ring

/-- The reciprocal and direct variance ratios obey the same bound. -/
theorem coordKL_le {ρ r : ℝ} (hρ : 0 ≤ ρ) (hsmall : ρ ≤ 1 / 50)
    (hlo : 1 / (1 + ρ) ≤ r) (hhi : r ≤ 1 + ρ) :
    coordKL r ≤ gap ρ ^ 2 / 2 := by
  have hd : 1 - ρ ≤ r := by
    have hg := gap_le hρ
    unfold gap at hg
    linarith
  have hr : 0 < r := by linarith
  have ht : 19 / 20 ≤ √r := Real.le_sqrt_of_sq_le (by linarith)
  have hc : (√r + 2) / √r ≤ 7 / 2 := by
    rw [div_le_iff₀ (Real.sqrt_pos.2 hr)]
    linarith
  have hb : (7 / 2 : ℝ) * (1 + ρ) ^ 2 ≤ (√r + 1) ^ 2 := by
    have h : (1 + ρ) ^ 2 ≤ (51 / 50 : ℝ) ^ 2 := by gcongr <;> linarith
    have h' : (39 / 20 : ℝ) ^ 2 ≤ (√r + 1) ^ 2 := by gcongr <;> linarith
    linarith
  have hs : (r - 1) ^ 2 ≤ ρ ^ 2 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hhi) (sub_nonneg.mpr hd)]
  unfold coordKL
  refine div_le_div_of_nonneg_right ?_ (by norm_num : (0 : ℝ) ≤ 2)
  calc
    r - 1 - log r ≤ (√r - 1) ^ 2 * ((√r + 2) / √r) := log_remainder hr
    _ ≤ (√r - 1) ^ 2 * (7 / 2) := mul_le_mul_of_nonneg_left hc (sq_nonneg _)
    _ ≤ gap ρ ^ 2 := by
      rw [gap_eq hρ, div_pow, le_div_iff₀ (by positivity), mul_assoc]
      calc
        _ ≤ (√r - 1) ^ 2 * (√r + 1) ^ 2 :=
          mul_le_mul_of_nonneg_left hb (sq_nonneg _)
        _ = (r - 1) ^ 2 := by
          rw [← mul_pow, mul_comm, ← sq_sub_sq, Real.sq_sqrt hr.le, one_pow]
        _ ≤ _ := hs

/-- Conversion from the rate interval to the forward variance ratio. -/
lemma variance_ratio {a α ρ : ℝ} (hα : 0 < α) (hρ : 0 ≤ ρ)
    (ha : α ≤ a) (hb : a ≤ α * √(1 + ρ)) :
    1 ≤ a ^ 2 / α ^ 2 ∧ a ^ 2 / α ^ 2 ≤ 1 + ρ := by
  constructor
  · rw [le_div_iff₀ (by positivity), one_mul]
    gcongr
  · rw [div_le_iff₀ (by positivity)]
    calc
      _ ≤ (α * √(1 + ρ)) ^ 2 := by gcongr <;> linarith
      _ = _ := by rw [mul_pow, Real.sq_sqrt (by positivity), mul_comm]

/-- Summation of the coordinate estimates for a product law. -/
theorem product_kl {s t : ι → ℝ} (hG : GaussianKLFormula s t)
    {ρ : ℝ} (hρ : 0 ≤ ρ) (hsmall : ρ ≤ 1 / 50)
    (hs : ∀ i, 0 < s i) (ht : ∀ i, 0 < t i)
    (hr : ∀ i, 1 / (1 + ρ) ≤ s i ^ 2 / t i ^ 2 ∧ s i ^ 2 / t i ^ 2 ≤ 1 + ρ) :
    klDiv (noise s) (noise t) ≤ ENNReal.ofReal (Fintype.card ι * gap ρ ^ 2 / 2) := by
  rw [hG.2]
  calc
    _ ≤ ∑ _i : ι, ENNReal.ofReal (gap ρ ^ 2 / 2) := by
      refine Finset.sum_le_sum fun i _ => ?_
      rw [hG.1 i (hs i) (ht i)]
      exact ENNReal.ofReal_le_ofReal (coordKL_le hρ hsmall (hr i).1 (hr i).2)
    _ = _ := by
      rw [← ENNReal.ofReal_sum_of_nonneg (f := fun _ : ι => gap ρ ^ 2 / 2)
          (fun _ _ => by positivity),
        Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← mul_div_assoc]

/-- The perturbation parameter for Y independent real coordinates. -/
def rho (Y δ : ℝ) : ℝ := δ / (50 * √Y)

lemma rho_range {Y δ : ℝ} (hY : 1 ≤ Y) (hδ : 0 < δ) (hδ' : δ ≤ 1) :
    0 < rho Y δ ∧ rho Y δ ≤ 1 / 50 := by
  have hs : 1 ≤ √Y := Real.one_le_sqrt.mpr hY
  have hpos : 0 < √Y := by linarith
  unfold rho
  refine ⟨by positivity, ?_⟩
  rw [div_le_iff₀ (by positivity)]
  linarith

lemma rho_scale {Y : ℝ} (hY : 0 < Y) (δ : ℝ) : rho Y δ * √Y / 2 = δ / 100 := by
  have hs := Real.sqrt_pos.2 hY
  unfold rho
  field_simp <;> ring

/-- Divergence, statistical distance and the exact scaling of the perturbation. -/
def Bounds (Y δ : ℝ) (μ ν : Measure Ω) : Prop :=
  let ρ := rho Y δ
  gap ρ ≤ ρ ∧
  klDiv μ ν ≤ ENNReal.ofReal (Y * gap ρ ^ 2 / 2) ∧
  sd μ ν ≤ ρ * √Y / 2 ∧ ρ * √Y / 2 = δ / 100 ∧ sd μ ν ≤ δ / 100

/-- The statistical distance estimate for a finite divergence bound. -/
lemma bounds_of_kl {Y δ : ℝ} (hY : 0 < Y) (hδ : 0 < δ)
    {μ ν : Measure Ω} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hP : PinskerIneq μ ν)
    (hK : klDiv μ ν ≤ ENNReal.ofReal (Y * gap (rho Y δ) ^ 2 / 2)) :
    Bounds Y δ μ ν := by
  have hf : klDiv μ ν ≠ ∞ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hK
  have hk := ENNReal.toReal_le_of_le_ofReal (by positivity) hK
  have htv : sd μ ν ≤ δ / 100 := by
    refine (hP inferInstance inferInstance hf).trans ?_
    have h := MlweC.cor4_sd_le hY hδ.le (rfl : rho Y δ = δ / (50 * √Y))
    exact (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hk (by norm_num : (0 : ℝ) ≤ 2))).trans h
  have he := rho_scale hY δ
  exact ⟨gap_le (by unfold rho; positivity), hK, htv.trans_eq he.symm, he, htv⟩

/-- Each of the m' samples has the same vector of real coordinate rates. -/
def repeatRates (m' : ℕ) (a : ι → ℝ) : Fin m' × ι → ℝ := fun i => a i.2

/-- Corollary 4 for the perturbed Gaussian noise relative to spherical noise.
The index type of one sample has cardinality N. -/
theorem cor4_divergence {m' N : ℕ} (hm : 1 ≤ m') (hN : 1 ≤ N)
    (hcard : Fintype.card ι = N) {δ α : ℝ} (hδ : 0 < δ) (hδ' : δ ≤ 1) (hα : 0 < α)
    (a : ι → ℝ) (ha : ∀ i, α ≤ a i ∧ a i ≤ α * √(1 + rho (m' * (N : ℝ)) δ))
    (hP : PinskerIneq (noise (repeatRates m' a)) (noise (fun _ : Fin m' × ι => α)))
    (hG : GaussianKLFormula (repeatRates m' a) (fun _ => α)) :
    Bounds (m' * (N : ℝ)) δ (noise (repeatRates m' a)) (noise (fun _ : Fin m' × ι => α)) := by
  have hY : 1 ≤ (m' : ℝ) * N :=
    one_le_mul_of_one_le_of_one_le (by exact_mod_cast hm) (by exact_mod_cast hN)
  obtain ⟨hρ, hsmall⟩ := rho_range hY hδ hδ'
  apply bounds_of_kl (by linarith : 0 < (m' : ℝ) * N) hδ hP
  have hc : Fintype.card (Fin m' × ι) = m' * N := by
    rw [Fintype.card_prod, Fintype.card_fin, hcard]
  have hk := product_kl hG hρ.le hsmall (fun i => hα.trans_le (ha i.2).1)
    (fun _ => hα) (fun i => by
      obtain ⟨hl, hu⟩ := variance_ratio hα hρ.le (ha i.2).1 (ha i.2).2
      refine ⟨le_trans ?_ hl, hu⟩
      rw [div_le_one (by positivity)]
      linarith)
  rw [hc, Nat.cast_mul] at hk
  exact hk

/-- With M slot planes each rate occurs twice among N = 2M real coordinates. -/
theorem cor4_slots {m' M : ℕ} (hm : 1 ≤ m') (hM : 1 ≤ M)
    {δ α : ℝ} (hδ : 0 < δ) (hδ' : δ ≤ 1) (hα : 0 < α)
    (a : Fin M → ℝ)
    (ha : ∀ j, α ≤ a j ∧ a j ≤ α * √(1 + rho (m' * ((2 * M : ℕ) : ℝ)) δ))
    (hP : PinskerIneq (noise (repeatRates m' (fun i : Fin M × Fin 2 => a i.1)))
      (noise (fun _ : Fin m' × (Fin M × Fin 2) => α)))
    (hG : GaussianKLFormula (repeatRates m' (fun i : Fin M × Fin 2 => a i.1)) (fun _ => α)) :
    Bounds (m' * ((2 * M : ℕ) : ℝ)) δ
      (noise (repeatRates m' (fun i : Fin M × Fin 2 => a i.1)))
      (noise (fun _ : Fin m' × (Fin M × Fin 2) => α)) :=
  cor4_divergence (ι := Fin M × Fin 2) hm (N := 2 * M) (by omega)
    (by rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, Nat.mul_comm])
    hδ hδ' hα (fun i : Fin M × Fin 2 => a i.1) (fun i => ha i.1) hP hG

lemma rho_four : rho 4 1 = 1 / 100 := by
  have hs : √(4 : ℝ) = 2 := (Real.sqrt_eq_iff_eq_sq (by norm_num) (by norm_num)).2
    (by norm_num)
  norm_num [rho, hs]

/-- Two samples of two unit-rate coordinates at δ = 1 give ρ = 1/100
and x = 1/101. Both probability identities hold for these laws. -/
theorem cor4_divergence_nonvacuous :
    let a : Fin 2 → ℝ := fun _ => 1
    let s := repeatRates 2 a
    1 ≤ (2 : ℕ) ∧ Fintype.card (Fin 2) = 2 ∧ (0 : ℝ) < 1 ∧ (1 : ℝ) ≤ 1 ∧
    rho 4 1 = 1 / 100 ∧ gap (rho 4 1) = 1 / 101 ∧
    (∀ i, 1 ≤ a i ∧ a i ≤ 1 * √(1 + rho 4 1)) ∧
    PinskerIneq (noise s) (noise s) ∧ GaussianKLFormula s s ∧
    Bounds 4 1 (noise s) (noise s) := by
  let a : Fin 2 → ℝ := fun _ => 1
  let s := repeatRates 2 a
  have ha : ∀ i, 1 ≤ a i ∧ a i ≤ 1 * √(1 + rho 4 1) := by
    intro i
    refine ⟨le_rfl, ?_⟩
    change (1 : ℝ) ≤ 1 * √(1 + rho 4 1)
    rw [one_mul, Real.one_le_sqrt, rho_four]
    norm_num
  have hp : PinskerIneq (noise s) (noise s) := by
    intro _ _ _
    simp [sd]
  have hg : GaussianKLFormula s s := by
    constructor
    · intro i _ _
      simp [s, repeatRates, a, normal, coordKL]
    · simp [normal]
  refine ⟨by norm_num, Fintype.card_fin 2, zero_lt_one, le_rfl, rho_four,
    by norm_num [gap, rho_four], ha, hp, hg, ?_⟩
  have h4 : ((2 : ℕ) : ℝ) * ((2 : ℕ) : ℝ) = 4 := by norm_num
  have hb := cor4_divergence (m' := 2) (N := 2) (δ := 1) (α := 1)
    (by norm_num) (by norm_num) (Fintype.card_fin 2) zero_lt_one le_rfl zero_lt_one a
    (by rw [h4]; exact ha) hp hg
  rw [h4] at hb
  exact hb

/-- At δ = 1 and four coordinates, the variance ratios 1/2 and 2
violate the coordinate estimate on opposite sides of the interval. -/
theorem cor4_divergence_fails :
    (1 : ℝ) / 2 < 1 / (1 + rho 4 1) ∧
    gap (rho 4 1) ^ 2 / 2 < coordKL (1 / 2) ∧
    1 + rho 4 1 < 2 ∧ gap (rho 4 1) ^ 2 / 2 < coordKL 2 := by
  have hl : log ((1 : ℝ) / 2) = -log 2 := by rw [one_div, Real.log_inv]
  rw [rho_four]
  refine ⟨by norm_num, ?_, by norm_num, ?_⟩
  · unfold gap coordKL
    rw [hl]
    norm_num
    linarith only [Real.log_two_gt_d9]
  · unfold gap coordKL
    norm_num
    linarith only [Real.log_two_lt_d9]

end U11K
