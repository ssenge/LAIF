import Mathlib

/-!
# The expected logarithmic gain of one step

The gain is nonnegative, vanishes for constant noise, has a uniform positive lower bound otherwise, and has a
second-order expansion in the noise scale.
-/

namespace NoiseGrowth

open MeasureTheory

variable {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]

/-- Expected logarithmic gain of one step with entry weights `q`, noise scale `s` and noise `Z`. -/
noncomputable def gain (P : Measure Ω) (Z : Ω → ι → ℝ) (s : ℝ) (q : ι → ℝ) : ℝ :=
  ∫ ω, Real.log (∑ i, q i * Real.exp (s * Z ω i)) ∂P

/-- Variance of `z` under the weights `q`. -/
noncomputable def wvar (q z : ι → ℝ) : ℝ := ∑ i, q i * z i ^ 2 - (∑ i, q i * z i) ^ 2


section Aux

variable {ι' : Type*} [Fintype ι']

lemma sumexp_bounds (q x : ι' → ℝ) (hq : ∀ i, 0 ≤ q i) (hq1 : ∑ i, q i = 1) {B : ℝ}
    (hx : ∀ i, |x i| ≤ B) :
    Real.exp (-B) ≤ ∑ i, q i * Real.exp (x i) ∧ ∑ i, q i * Real.exp (x i) ≤ Real.exp B := by
  constructor
  · calc Real.exp (-B) = ∑ i, q i * Real.exp (-B) := by rw [← Finset.sum_mul, hq1, one_mul]
      _ ≤ _ := Finset.sum_le_sum fun i _ =>
          mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by linarith [(abs_le.1 (hx i)).1])) (hq i)
  · calc ∑ i, q i * Real.exp (x i) ≤ ∑ i, q i * Real.exp B :=
          Finset.sum_le_sum fun i _ =>
            mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by linarith [(abs_le.1 (hx i)).2])) (hq i)
      _ = Real.exp B := by rw [← Finset.sum_mul, hq1, one_mul]

lemma abs_log_sumexp_le (q x : ι' → ℝ) (hq : ∀ i, 0 ≤ q i) (hq1 : ∑ i, q i = 1) {B : ℝ}
    (hx : ∀ i, |x i| ≤ B) : |Real.log (∑ i, q i * Real.exp (x i))| ≤ B := by
  obtain ⟨h1, h2⟩ := sumexp_bounds q x hq hq1 hx
  have hpos : 0 < ∑ i, q i * Real.exp (x i) := lt_of_lt_of_le (Real.exp_pos _) h1
  rw [abs_le]
  exact ⟨(Real.le_log_iff_exp_le hpos).2 h1, (Real.log_le_iff_le_exp hpos).2 h2⟩

/-- Third-order expansion of the log-sum-exp of centred, bounded data. -/
lemma centered_expansion (q y : ι' → ℝ) (hq : ∀ i, 0 ≤ q i) (hq1 : ∑ i, q i = 1)
    (hy0 : ∑ i, q i * y i = 0) {a : ℝ} (hy : ∀ i, |y i| ≤ a) (s : ℝ) :
    |Real.log (∑ i, q i * Real.exp (s * y i)) - s ^ 2 / 2 * ∑ i, q i * y i ^ 2|
      ≤ 5 * a ^ 3 * |s| ^ 3 := by
  have : Nonempty ι' := by
    by_contra h
    rw [not_nonempty_iff] at h
    simp at hq1
  obtain ⟨i0⟩ := this
  have ha : 0 ≤ a := (abs_nonneg _).trans (hy i0)
  set T := ∑ i, q i * Real.exp (s * y i) with hT
  set v := ∑ i, q i * y i ^ 2 with hv
  have hv0 : v ≤ a ^ 2 := by
    calc v ≤ ∑ i, q i * a ^ 2 := Finset.sum_le_sum fun i _ =>
          mul_le_mul_of_nonneg_left (by nlinarith [abs_nonneg (y i), hy i, sq_abs (y i)]) (hq i)
      _ = a ^ 2 := by rw [← Finset.sum_mul, hq1, one_mul]
  have hv1 : 0 ≤ v := Finset.sum_nonneg fun i _ => mul_nonneg (hq i) (sq_nonneg _)
  have hbd : ∀ i, |s * y i| ≤ |s| * a := fun i => by
    rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hy i) (abs_nonneg s)
  have hlog : |Real.log T| ≤ |s| * a := abs_log_sumexp_le q _ hq hq1 hbd
  have hs2 : s ^ 2 = |s| ^ 2 := (sq_abs s).symm
  have hk : 5 * a ^ 3 * |s| ^ 3 = 5 * (|s| * a) ^ 3 := by ring
  rw [hk]
  set t := |s| * a with ht
  have ht0 : 0 ≤ t := mul_nonneg (abs_nonneg _) ha
  by_cases hsmall : t ≤ 1 / 2
  · -- small case
    have hR : ∀ i, |Real.exp (s * y i) - 1 - s * y i - (s * y i) ^ 2 / 2| ≤ 2 / 9 * t ^ 3 := by
      intro i
      have hx : |s * y i| ≤ 1 := (hbd i).trans (by linarith)
      have h := Real.exp_bound hx (n := 3) (by norm_num)
      simp [Finset.sum_range_succ, Nat.factorial] at h
      have h3 : (|s| * |y i|) ^ 3 ≤ t ^ 3 :=
        pow_le_pow_left₀ (by positivity) (by rw [← abs_mul]; exact hbd i) 3
      have : Real.exp (s * y i) - 1 - s * y i - (s * y i) ^ 2 / 2
          = Real.exp (s * y i) - (1 + s * y i + (s * y i) ^ 2 / 2) := by ring
      rw [this]
      refine h.trans ?_
      norm_num
      nlinarith [h3]
    set R1 := ∑ i, q i * (Real.exp (s * y i) - 1 - s * y i - (s * y i) ^ 2 / 2) with hR1
    have hR1b : |R1| ≤ 2 / 9 * t ^ 3 := by
      calc |R1| ≤ ∑ i, |q i * (Real.exp (s * y i) - 1 - s * y i - (s * y i) ^ 2 / 2)| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ i, q i * (2 / 9 * t ^ 3) := Finset.sum_le_sum fun i _ => by
            rw [abs_mul, abs_of_nonneg (hq i)]
            exact mul_le_mul_of_nonneg_left (hR i) (hq i)
        _ = 2 / 9 * t ^ 3 := by rw [← Finset.sum_mul, hq1, one_mul]
    have hu : T - 1 = s ^ 2 / 2 * v + R1 := by
      have e : ∀ i, q i * Real.exp (s * y i) - q i = s * (q i * y i) + s ^ 2 / 2 * (q i * y i ^ 2)
          + q i * (Real.exp (s * y i) - 1 - s * y i - (s * y i) ^ 2 / 2) := fun i => by ring
      have : T - 1 = ∑ i, (q i * Real.exp (s * y i) - q i) := by
        rw [Finset.sum_sub_distrib, hq1]
      rw [this]
      simp only [e, Finset.sum_add_distrib, ← Finset.mul_sum, hy0, mul_zero, zero_add]
      rfl
    have hsv : s ^ 2 / 2 * v ≤ t ^ 2 / 2 := by
      rw [hs2]
      have : |s| ^ 2 * v ≤ |s| ^ 2 * a ^ 2 := mul_le_mul_of_nonneg_left hv0 (sq_nonneg _)
      nlinarith [this, ht]
    have hsv0 : 0 ≤ s ^ 2 / 2 * v := by positivity
    have hu1 : |T - 1| ≤ t ^ 2 := by
      rw [hu]
      calc |s ^ 2 / 2 * v + R1| ≤ |s ^ 2 / 2 * v| + |R1| := abs_add_le _ _
        _ ≤ t ^ 2 / 2 + 2 / 9 * t ^ 3 := by
            rw [abs_of_nonneg hsv0]; exact add_le_add hsv hR1b
        _ ≤ t ^ 2 := by nlinarith [sq_nonneg t]
    have hu2 : |T - 1| ≤ 1 / 4 := hu1.trans (by nlinarith)
    have hl := Real.abs_log_sub_add_sum_range_le (x := -(T - 1)) (by rw [abs_neg]; linarith) 1
    simp only [Finset.sum_range_one, abs_neg] at hl
    have hlog2 : |Real.log T - (T - 1)| ≤ 2 * (T - 1) ^ 2 := by
      have h1 : 1 - -(T - 1) = T := by ring
      rw [h1] at hl
      have : |(-(T - 1)) ^ (0 + 1) / ((0:ℕ) + 1 : ℝ) + Real.log T| = |Real.log T - (T - 1)| := by
        congr 1; push_cast; ring
      rw [this] at hl
      refine hl.trans ?_
      have hd : (1 : ℝ) / 2 ≤ 1 - |T - 1| := by linarith
      rw [div_le_iff₀ (by linarith)]
      have e2 : |T - 1| ^ (1 + 1) = (T - 1) ^ 2 := by rw [← sq_abs (T - 1)]
      rw [e2]
      nlinarith [sq_nonneg (T - 1)]
    have hfin : |Real.log T - s ^ 2 / 2 * v| ≤ 2 * (T - 1) ^ 2 + |R1| := by
      have : Real.log T - s ^ 2 / 2 * v = (Real.log T - (T - 1)) + R1 := by linarith
      rw [this]
      exact (abs_add_le _ _).trans (add_le_add hlog2 le_rfl)
    have hu3 : (T - 1) ^ 2 ≤ t ^ 3 / 2 := by
      have : (T - 1) ^ 2 = |T - 1| ^ 2 := (sq_abs _).symm
      rw [this]
      have h4 : |T - 1| ^ 2 ≤ (t ^ 2) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hu1 2
      nlinarith [pow_nonneg ht0 3]
    linarith [pow_nonneg ht0 3]
  · -- large case
    rw [not_le] at hsmall
    have h1 : |s ^ 2 / 2 * v| ≤ t ^ 2 / 2 := by
      rw [abs_of_nonneg (by positivity)]
      have hsv : s ^ 2 / 2 * v ≤ t ^ 2 / 2 := by
        rw [hs2]
        have : |s| ^ 2 * v ≤ |s| ^ 2 * a ^ 2 := mul_le_mul_of_nonneg_left hv0 (sq_nonneg _)
        nlinarith [this, ht]
      exact hsv
    calc |Real.log T - s ^ 2 / 2 * v| ≤ |Real.log T| + |s ^ 2 / 2 * v| := abs_sub _ _
      _ ≤ t + t ^ 2 / 2 := add_le_add hlog h1
      _ ≤ 5 * t ^ 3 := by nlinarith [sq_nonneg t, mul_pos (by linarith : (0:ℝ) < t) (by linarith : (0:ℝ) < t)]



/-- Pointwise second-order expansion of the log-sum-exp for bounded data. -/
lemma pointwise_second_order (q z : ι' → ℝ) (hq : ∀ i, 0 ≤ q i) (hq1 : ∑ i, q i = 1) {M : ℝ}
    (hz : ∀ i, |z i| ≤ M) (s : ℝ) :
    |Real.log (∑ i, q i * Real.exp (s * z i)) - s * ∑ i, q i * z i - s ^ 2 / 2 * wvar q z|
      ≤ 40 * |M| ^ 3 * |s| ^ 3 := by
  set m := ∑ i, q i * z i with hm
  have hzM : ∀ i, |z i| ≤ |M| := fun i => (hz i).trans (le_abs_self M)
  have hmM : |m| ≤ |M| := by
    calc |m| ≤ ∑ i, |q i * z i| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i, q i * |M| := Finset.sum_le_sum fun i _ => by
          rw [abs_mul, abs_of_nonneg (hq i)]; exact mul_le_mul_of_nonneg_left (hzM i) (hq i)
      _ = |M| := by rw [← Finset.sum_mul, hq1, one_mul]
  have hy : ∀ i, |z i - m| ≤ 2 * |M| := fun i =>
    (abs_sub _ _).trans (by linarith [hzM i])
  have hy0 : ∑ i, q i * (z i - m) = 0 := by
    simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hq1, one_mul, ← hm]; ring
  have hv : wvar q z = ∑ i, q i * (z i - m) ^ 2 := by
    unfold wvar
    have : ∀ i, q i * (z i - m) ^ 2 = q i * z i ^ 2 - 2 * m * (q i * z i) + m ^ 2 * q i :=
      fun i => by ring
    simp only [this, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hq1, ← hm]
    ring
  have hS : ∑ i, q i * Real.exp (s * z i)
      = Real.exp (s * m) * ∑ i, q i * Real.exp (s * (z i - m)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [show s * z i = s * m + s * (z i - m) by ring, Real.exp_add]; ring
  have hT : 0 < ∑ i, q i * Real.exp (s * (z i - m)) :=
    lt_of_lt_of_le (Real.exp_pos _) (sumexp_bounds q (fun i => s * (z i - m)) hq hq1
      (B := |s| * (2 * |M|)) (fun i => by
        rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hy i) (abs_nonneg s))).1
  have hlog : Real.log (∑ i, q i * Real.exp (s * z i))
      = s * m + Real.log (∑ i, q i * Real.exp (s * (z i - m))) := by
    rw [hS, Real.log_mul (Real.exp_pos _).ne' hT.ne', Real.log_exp]
  have h := centered_expansion q (fun i => z i - m) hq hq1 hy0 hy s
  rw [hlog, hv]
  have e : 5 * (2 * |M|) ^ 3 * |s| ^ 3 = 40 * |M| ^ 3 * |s| ^ 3 := by ring
  rw [e] at h
  convert h using 2
  ring


lemma abs_wvar_le (q z : ι' → ℝ) (hq : ∀ i, 0 ≤ q i) (hq1 : ∑ i, q i = 1) {M : ℝ}
    (hz : ∀ i, |z i| ≤ M) : |wvar q z| ≤ |M| ^ 2 := by
  have hzM : ∀ i, |z i| ≤ |M| := fun i => (hz i).trans (le_abs_self M)
  have hmM : |∑ i, q i * z i| ≤ |M| := by
    calc |∑ i, q i * z i| ≤ ∑ i, |q i * z i| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i, q i * |M| := Finset.sum_le_sum fun i _ => by
          rw [abs_mul, abs_of_nonneg (hq i)]; exact mul_le_mul_of_nonneg_left (hzM i) (hq i)
      _ = |M| := by rw [← Finset.sum_mul, hq1, one_mul]
  have h1 : 0 ≤ ∑ i, q i * z i ^ 2 := Finset.sum_nonneg fun i _ => mul_nonneg (hq i) (sq_nonneg _)
  have h2 : ∑ i, q i * z i ^ 2 ≤ |M| ^ 2 := by
    calc ∑ i, q i * z i ^ 2 ≤ ∑ i, q i * |M| ^ 2 := Finset.sum_le_sum fun i _ =>
          mul_le_mul_of_nonneg_left (by nlinarith [abs_nonneg (z i), hzM i, sq_abs (z i)]) (hq i)
      _ = |M| ^ 2 := by rw [← Finset.sum_mul, hq1, one_mul]
  have h3 : (∑ i, q i * z i) ^ 2 ≤ |M| ^ 2 := by
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hmM 2
  rw [abs_le]; unfold wvar
  constructor <;> nlinarith [sq_nonneg (∑ i, q i * z i)]

end Aux

section Measure

variable {P : Measure Ω} {Z : Ω → ι → ℝ}

lemma measurable_coord (hZ : Measurable Z) (i : ι) : Measurable fun ω => Z ω i :=
  (measurable_pi_iff.1 hZ) i

lemma integrable_coord [IsProbabilityMeasure P] (hZ : Measurable Z) {M : ℝ}
    (hM : ∀ ω i, |Z ω i| ≤ M) (i : ι) : Integrable (fun ω => Z ω i) P :=
  Integrable.of_bound (measurable_coord hZ i).aestronglyMeasurable M
    (ae_of_all _ fun ω => by simpa using hM ω i)

lemma measurable_logsum (hZ : Measurable Z) (s : ℝ) (q : ι → ℝ) :
    Measurable fun ω => Real.log (∑ i, q i * Real.exp (s * Z ω i)) :=
  Real.measurable_log.comp (Finset.measurable_sum _ fun i _ =>
    measurable_const.mul (Real.measurable_exp.comp (measurable_const.mul (measurable_coord hZ i))))

lemma abs_logsum_le {M : ℝ} (hM : ∀ ω i, |Z ω i| ≤ M) {s : ℝ} {q : ι → ℝ} (hq : ∀ i, 0 ≤ q i)
    (hq1 : ∑ i, q i = 1) (ω : Ω) :
    |Real.log (∑ i, q i * Real.exp (s * Z ω i))| ≤ |s| * M :=
  abs_log_sumexp_le q (fun i => s * Z ω i) hq hq1 fun i => by
    rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hM ω i) (abs_nonneg s)

lemma integrable_logsum [IsProbabilityMeasure P] (hZ : Measurable Z) {M : ℝ}
    (hM : ∀ ω i, |Z ω i| ≤ M) {s : ℝ} {q : ι → ℝ} (hq : ∀ i, 0 ≤ q i) (hq1 : ∑ i, q i = 1) :
    Integrable (fun ω => Real.log (∑ i, q i * Real.exp (s * Z ω i))) P :=
  Integrable.of_bound (measurable_logsum hZ s q).aestronglyMeasurable (|s| * M)
    (ae_of_all _ fun ω => by simpa using abs_logsum_le hM hq hq1 ω)

lemma integrable_lin [IsProbabilityMeasure P] (hZ : Measurable Z) {M : ℝ}
    (hM : ∀ ω i, |Z ω i| ≤ M) (q : ι → ℝ) :
    Integrable (fun ω => ∑ i, q i * Z ω i) P :=
  integrable_finsetSum _ fun i _ => (integrable_coord hZ hM i).const_mul _

lemma integral_lin [IsProbabilityMeasure P] (hZ : Measurable Z) {M : ℝ}
    (hM : ∀ ω i, |Z ω i| ≤ M) (E : Finset ι) (hmean : ∀ i ∈ E, ∫ ω, Z ω i ∂P = 0)
    {q : ι → ℝ} (hq0 : ∀ i, i ∉ E → q i = 0) : ∫ ω, ∑ i, q i * Z ω i ∂P = 0 := by
  rw [integral_finsetSum _ fun i _ => (integrable_coord hZ hM i).const_mul _]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [integral_const_mul]
  by_cases hi : i ∈ E
  · rw [hmean i hi, mul_zero]
  · rw [hq0 i hi, zero_mul]

/-- Jensen's inequality for the exponential. -/
lemma jensen_pointwise {q : ι → ℝ} (hq : ∀ i, 0 ≤ q i) (hq1 : ∑ i, q i = 1) (x : ι → ℝ) (s : ℝ) :
    Real.exp (s * ∑ i, q i * x i) ≤ ∑ i, q i * Real.exp (s * x i) := by
  have h := convexOn_exp.map_sum_le (t := (Finset.univ : Finset ι)) (w := q)
    (p := fun i => s * x i) (fun i _ => hq i) hq1 (fun i _ => Set.mem_univ _)
  simp only [smul_eq_mul] at h
  rw [show s * ∑ i, q i * x i = ∑ i, q i * (s * x i) by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring]
  exact h

lemma jensen_log {q : ι → ℝ} (hq : ∀ i, 0 ≤ q i) (hq1 : ∑ i, q i = 1) (x : ι → ℝ) (s : ℝ) {B : ℝ}
    (hB : ∀ i, |s * x i| ≤ B) :
    s * ∑ i, q i * x i ≤ Real.log (∑ i, q i * Real.exp (s * x i)) := by
  have hpos : 0 < ∑ i, q i * Real.exp (s * x i) :=
    lt_of_lt_of_le (Real.exp_pos _) (sumexp_bounds q (fun i => s * x i) hq hq1 hB).1
  exact (Real.le_log_iff_exp_le hpos).2 (jensen_pointwise hq hq1 x s)

lemma gain_eq_integral [IsProbabilityMeasure P] (hZ : Measurable Z) {M : ℝ}
    (hM : ∀ ω i, |Z ω i| ≤ M) (E : Finset ι) (hmean : ∀ i ∈ E, ∫ ω, Z ω i ∂P = 0) (s : ℝ)
    {q : ι → ℝ} (hq : ∀ i, 0 ≤ q i) (hq0 : ∀ i, i ∉ E → q i = 0) (hq1 : ∑ i, q i = 1) :
    gain P Z s q = ∫ ω, (Real.log (∑ i, q i * Real.exp (s * Z ω i)) - s * ∑ i, q i * Z ω i) ∂P := by
  rw [integral_sub (integrable_logsum hZ hM hq hq1) ((integrable_lin hZ hM q).const_mul s),
    integral_const_mul, integral_lin hZ hM E hmean hq0, mul_zero, sub_zero]
  rfl

lemma integrand_nonneg {M : ℝ} (hM : ∀ ω i, |Z ω i| ≤ M) {s : ℝ} {q : ι → ℝ} (hq : ∀ i, 0 ≤ q i)
    (hq1 : ∑ i, q i = 1) (ω : Ω) :
    0 ≤ Real.log (∑ i, q i * Real.exp (s * Z ω i)) - s * ∑ i, q i * Z ω i :=
  sub_nonneg.2 (jensen_log hq hq1 (fun i => Z ω i) s fun i => by
    rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hM ω i) (abs_nonneg s))

end Measure

lemma exists_mem_of_sum_one (E : Finset ι) {q : ι → ℝ} (hq0 : ∀ i, i ∉ E → q i = 0)
    (hq1 : ∑ i, q i = 1) : ∃ i, i ∈ E := by
  by_contra h
  push Not at h
  simp [Finset.sum_eq_zero fun i _ => hq0 i (h i)] at hq1

/-- (2a) -/
theorem gain_nonneg (P : Measure Ω) [IsProbabilityMeasure P] {Z : Ω → ι → ℝ} (hZ : Measurable Z) {M : ℝ}
    (hM : ∀ ω i, |Z ω i| ≤ M) (E : Finset ι) (hmean : ∀ i ∈ E, ∫ ω, Z ω i ∂P = 0) (s : ℝ) {q : ι → ℝ}
    (hq : ∀ i, 0 ≤ q i) (hq0 : ∀ i, i ∉ E → q i = 0) (hq1 : ∑ i, q i = 1) : 0 ≤ gain P Z s q := by
  rw [gain_eq_integral hZ hM E hmean s hq hq0 hq1]
  exact integral_nonneg fun ω => integrand_nonneg hM hq hq1 ω

/-- (2b) -/
theorem gain_gap (P : Measure Ω) [IsProbabilityMeasure P] {Z : Ω → ι → ℝ} (hZ : Measurable Z) {M : ℝ}
    (hM : ∀ ω i, |Z ω i| ≤ M) (E : Finset ι) (hmean : ∀ i ∈ E, ∫ ω, Z ω i ∂P = 0)
    (hne : ¬ ∃ ζ : Ω → ℝ, ∀ᵐ ω ∂P, ∀ i ∈ E, Z ω i = ζ ω) {s : ℝ} (hs : s ≠ 0) {c : ℝ} (hc : 0 < c) :
    ∃ κ : ℝ, 0 < κ ∧ ∀ q : ι → ℝ, (∀ i ∈ E, c ≤ q i) → (∀ i, i ∉ E → q i = 0) → ∑ i, q i = 1 →
      κ ≤ gain P Z s q := by
  classical
  set K : Set (ι → ℝ) := {q | (∀ i ∈ E, c ≤ q i) ∧ (∀ i, i ∉ E → q i = 0) ∧ ∑ i, q i = 1} with hK
  have hKnn : ∀ q ∈ K, ∀ i, 0 ≤ q i := by
    intro q hq i
    by_cases hi : i ∈ E
    · exact hc.le.trans (hq.1 i hi)
    · rw [hq.2.1 i hi]
  by_cases hKe : K.Nonempty
  swap
  · exact ⟨1, one_pos, fun q h1 h2 h3 => absurd ⟨q, h1, h2, h3⟩ hKe⟩
  have hclosed : IsClosed K := by
    have h1 : IsClosed {q : ι → ℝ | ∀ i ∈ E, c ≤ q i} := by
      simp only [Set.setOf_forall]
      exact isClosed_iInter fun i => isClosed_iInter fun _ =>
        isClosed_le continuous_const (continuous_apply i)
    have h2 : IsClosed {q : ι → ℝ | ∀ i, i ∉ E → q i = 0} := by
      simp only [Set.setOf_forall]
      exact isClosed_iInter fun i => isClosed_iInter fun _ =>
        isClosed_eq (continuous_apply i) continuous_const
    have h3 : IsClosed {q : ι → ℝ | ∑ i, q i = 1} :=
      isClosed_eq (continuous_finsetSum _ fun i _ => continuous_apply i) continuous_const
    exact h1.inter (h2.inter h3)
  have hbdd : Bornology.IsBounded K := by
    refine (Metric.isBounded_closedBall (x := (0 : ι → ℝ)) (r := 1)).subset fun q hq => ?_
    rw [mem_closedBall_zero_iff]
    refine (pi_norm_le_iff_of_nonneg zero_le_one).2 fun i => ?_
    rw [Real.norm_eq_abs, abs_of_nonneg (hKnn q hq i)]
    calc q i ≤ ∑ j, q j := Finset.single_le_sum (fun j _ => hKnn q hq j) (Finset.mem_univ i)
      _ = 1 := hq.2.2
  have hcompact : IsCompact K := Metric.isCompact_of_isClosed_isBounded hclosed hbdd
  have hcont : ContinuousOn (fun q : ι → ℝ => gain P Z s q) K := by
    unfold gain
    refine continuousOn_of_dominated (bound := fun _ => |s| * M) ?_ ?_ (integrable_const _) ?_
    · intro q _
      exact (measurable_logsum hZ s q).aestronglyMeasurable
    · intro q hq
      exact ae_of_all _ fun ω => by
        rw [Real.norm_eq_abs]; exact abs_logsum_le hM (hKnn q hq) hq.2.2 ω
    · refine ae_of_all _ fun ω => ?_
      refine ContinuousOn.log
        (continuous_finsetSum _ fun i _ => (continuous_apply i).mul continuous_const).continuousOn
        fun q hq => ?_
      exact (lt_of_lt_of_le (Real.exp_pos _) (sumexp_bounds q (fun i => s * Z ω i) (hKnn q hq) hq.2.2
        (B := |s| * M) fun i => by
          rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hM ω i) (abs_nonneg s)).1).ne'
  obtain ⟨q0, hq0K, hmin⟩ := hcompact.exists_isMinOn hKe hcont
  refine ⟨gain P Z s q0, ?_, fun q h1 h2 h3 => isMinOn_iff.1 hmin q ⟨h1, h2, h3⟩⟩
  have hq0nn := hKnn q0 hq0K
  obtain ⟨hcq, hq00, hq01⟩ := hq0K
  have hg0 : 0 ≤ gain P Z s q0 := gain_nonneg P hZ hM E hmean s hq0nn hq00 hq01
  rcases hg0.lt_or_eq with h | h
  · exact h
  exfalso
  have hFint : Integrable (fun ω => Real.log (∑ i, q0 i * Real.exp (s * Z ω i))
      - s * ∑ i, q0 i * Z ω i) P :=
    (integrable_logsum hZ hM hq0nn hq01).sub ((integrable_lin hZ hM q0).const_mul s)
  rw [gain_eq_integral hZ hM E hmean s hq0nn hq00 hq01] at h
  have hF := (integral_eq_zero_iff_of_nonneg
    (fun ω => integrand_nonneg hM hq0nn hq01 ω) hFint).1 h.symm
  obtain ⟨i0, hi0⟩ := exists_mem_of_sum_one E hq00 hq01
  have hsumE : ∀ f : ι → ℝ, ∑ i, q0 i * f i = ∑ i ∈ E, q0 i * f i := fun f =>
    (Finset.sum_subset (Finset.subset_univ E) (fun i _ hi => by rw [hq00 i hi, zero_mul])).symm
  have hE1 : ∑ i ∈ E, q0 i = 1 := by
    have := hsumE (fun _ => 1); simpa using this.symm.trans (by simpa using hq01)
  apply hne
  refine ⟨fun ω => Z ω i0, ?_⟩
  filter_upwards [hF] with ω hω
  have hω' : Real.log (∑ i, q0 i * Real.exp (s * Z ω i)) - s * ∑ i, q0 i * Z ω i = 0 := hω
  have hpos : 0 < ∑ i, q0 i * Real.exp (s * Z ω i) :=
    lt_of_lt_of_le (Real.exp_pos _) (sumexp_bounds q0 (fun i => s * Z ω i) hq0nn hq01
      (B := |s| * M) fun i => by
        rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hM ω i) (abs_nonneg s)).1
  have hSexp : ∑ i, q0 i * Real.exp (s * Z ω i) = Real.exp (s * ∑ i, q0 i * Z ω i) := by
    rw [← Real.exp_log hpos]; congr 1; linarith
  have heq : Real.exp (∑ i ∈ E, q0 i • (s * Z ω i)) = ∑ i ∈ E, q0 i • Real.exp (s * Z ω i) := by
    simp only [smul_eq_mul]
    rw [← hsumE (fun i => Real.exp (s * Z ω i)), hSexp, hsumE (fun i => Z ω i), Finset.mul_sum]
    congr 1
    exact Finset.sum_congr rfl fun i _ => by ring
  have hall := (strictConvexOn_exp.map_sum_eq_iff_of_pos (t := E) (w := q0)
    (p := fun i => s * Z ω i) (fun i hi => lt_of_lt_of_le hc (hcq i hi)) hE1
    (fun i _ => Set.mem_univ _)).1 heq
  intro i hi
  exact mul_left_cancel₀ hs (hall hi hi0)

/-- Equality case: noise that is constant on `E` gives gain zero. -/
theorem gain_eq_zero_of_const (P : Measure Ω) [IsProbabilityMeasure P] {Z : Ω → ι → ℝ} (hZ : Measurable Z)
    {M : ℝ} (hM : ∀ ω i, |Z ω i| ≤ M) (E : Finset ι) (hmean : ∀ i ∈ E, ∫ ω, Z ω i ∂P = 0)
    (hconst : ∃ ζ : Ω → ℝ, ∀ᵐ ω ∂P, ∀ i ∈ E, Z ω i = ζ ω) (s : ℝ) {q : ι → ℝ} (hq : ∀ i, 0 ≤ q i)
    (hq0 : ∀ i, i ∉ E → q i = 0) (hq1 : ∑ i, q i = 1) : gain P Z s q = 0 := by
  obtain ⟨ζ, hζ⟩ := hconst
  obtain ⟨i0, hi0⟩ := exists_mem_of_sum_one E hq0 hq1
  have hlog : ∀ᵐ ω ∂P, Real.log (∑ i, q i * Real.exp (s * Z ω i)) = s * Z ω i0 := by
    filter_upwards [hζ] with ω hω
    have : ∑ i, q i * Real.exp (s * Z ω i) = Real.exp (s * Z ω i0) := by
      calc ∑ i, q i * Real.exp (s * Z ω i) = ∑ i, q i * Real.exp (s * Z ω i0) := by
            refine Finset.sum_congr rfl fun i _ => ?_
            by_cases hi : i ∈ E
            · rw [hω i hi, hω i0 hi0]
            · rw [hq0 i hi, zero_mul, zero_mul]
        _ = Real.exp (s * Z ω i0) := by rw [← Finset.sum_mul, hq1, one_mul]
    rw [this, Real.log_exp]
  unfold gain
  rw [integral_congr_ae hlog, integral_const_mul, hmean i0 hi0, mul_zero]

/-- (2c), with a constant that depends on `M` only. -/
theorem gain_second_order (M : ℝ) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ (Ω' : Type*) (ι' : Type*) [MeasurableSpace Ω'] [Fintype ι'] (P : Measure Ω') [IsProbabilityMeasure P]
      (Z : Ω' → ι' → ℝ), Measurable Z → (∀ ω i, |Z ω i| ≤ M) →
      ∀ E : Finset ι', (∀ i ∈ E, ∫ ω, Z ω i ∂P = 0) →
      ∀ q : ι' → ℝ, (∀ i, 0 ≤ q i) → (∀ i, i ∉ E → q i = 0) → ∑ i, q i = 1 →
      ∀ s : ℝ, |s| ≤ 1 →
        |gain P Z s q - s ^ 2 / 2 * ∫ ω, wvar q (Z ω) ∂P| ≤ C * |s| ^ 3 := by
  refine ⟨40 * |M| ^ 3, by positivity, ?_⟩
  intro Ω' ι' _ _ P _ Z hZ hM E hmean q hq hq0 hq1 s _
  have hwm : Measurable fun ω => wvar q (Z ω) := by
    unfold wvar
    refine (Finset.measurable_sum _ fun i _ => measurable_const.mul
      ((measurable_coord hZ i).pow_const 2)).sub ?_
    exact (Finset.measurable_sum _ fun i _ => measurable_const.mul (measurable_coord hZ i)).pow_const 2
  have hwint : Integrable (fun ω => wvar q (Z ω)) P :=
    Integrable.of_bound hwm.aestronglyMeasurable (|M| ^ 2)
      (ae_of_all _ fun ω => by
        rw [Real.norm_eq_abs]; exact abs_wvar_le q (Z ω) hq hq1 (hM ω))
  have hFint : Integrable (fun ω => Real.log (∑ i, q i * Real.exp (s * Z ω i))
      - s * ∑ i, q i * Z ω i) P :=
    (integrable_logsum hZ hM hq hq1).sub ((integrable_lin hZ hM q).const_mul s)
  rw [gain_eq_integral hZ hM E hmean s hq hq0 hq1, ← integral_const_mul, ← integral_sub hFint
    (hwint.const_mul _)]
  have hb := norm_integral_le_of_norm_le_const (μ := P) (C := 40 * |M| ^ 3 * |s| ^ 3)
    (f := fun ω => (Real.log (∑ i, q i * Real.exp (s * Z ω i)) - s * ∑ i, q i * Z ω i)
      - s ^ 2 / 2 * wvar q (Z ω))
    (ae_of_all _ fun ω => by
      rw [Real.norm_eq_abs]; exact pointwise_second_order q (Z ω) hq hq1 (hM ω) s)
  simpa [mul_comm] using hb


/-! ### Non-vacuity: the fair coin with noise `![z, -z]` -/

section Coin

/-- The fair coin on `Bool`. -/
noncomputable def coinP : Measure Bool := (2⁻¹ : ENNReal) • (Measure.dirac true + Measure.dirac false)

/-- The noise `![z, -z]` with `z = 1` on `true` and `z = -1` on `false`. -/
def coinZ : Bool → Fin 2 → ℝ := fun ω => ![if ω then 1 else -1, if ω then -1 else 1]

instance coinP_prob : IsProbabilityMeasure coinP :=
  ⟨by simp [coinP, ← two_mul, ENNReal.mul_inv_cancel]⟩

lemma coin_integral (f : Bool → ℝ) : ∫ ω, f ω ∂coinP = (f true + f false) / 2 := by
  have h1 : coinP {true} = 2⁻¹ := by simp [coinP]
  have h2 : coinP {false} = 2⁻¹ := by simp [coinP]
  rw [integral_fintype Integrable.of_finite]
  simp [Measure.real, h1, h2, Fintype.sum_bool]
  ring

lemma coinZ_measurable : Measurable coinZ := measurable_of_finite _

lemma coinZ_bound (ω : Bool) (i : Fin 2) : |coinZ ω i| ≤ 1 := by
  fin_cases i <;> cases ω <;> simp [coinZ]

lemma coinZ_mean (i : Fin 2) : ∫ ω, coinZ ω i ∂coinP = 0 := by
  rw [coin_integral]
  fin_cases i <;> simp [coinZ]

lemma coinZ_not_const : ¬ ∃ ζ : Bool → ℝ, ∀ᵐ ω ∂coinP, ∀ i ∈ (Finset.univ : Finset (Fin 2)), coinZ ω i = ζ ω := by
  rintro ⟨ζ, h⟩
  have h2 : ∀ᵐ ω ∂coinP, False := h.mono fun ω hω => by
    have h0 := hω 0 (Finset.mem_univ _)
    have h1 := hω 1 (Finset.mem_univ _)
    cases ω <;> simp [coinZ] at h0 h1 <;> linarith
  obtain ⟨_, hx⟩ := h2.exists
  exact hx

/-- Non-vacuity of `gain_gap`: the fair coin with noise `![z, -z]` meets all hypotheses, and the
conclusion holds with a positive constant. -/
theorem gain_gap_nonvacuous :
    ∃ κ : ℝ, 0 < κ ∧ (∃ q : Fin 2 → ℝ, (∀ i ∈ (Finset.univ : Finset (Fin 2)), 1 / 4 ≤ q i) ∧
      (∀ i, i ∉ (Finset.univ : Finset (Fin 2)) → q i = 0) ∧ ∑ i, q i = 1) ∧
    ∀ q : Fin 2 → ℝ, (∀ i ∈ (Finset.univ : Finset (Fin 2)), 1 / 4 ≤ q i) →
      (∀ i, i ∉ (Finset.univ : Finset (Fin 2)) → q i = 0) → ∑ i, q i = 1 →
      κ ≤ gain coinP coinZ 1 q := by
  obtain ⟨κ, hκ, h⟩ := gain_gap coinP coinZ_measurable coinZ_bound Finset.univ
    (fun i _ => coinZ_mean i) coinZ_not_const (s := 1) one_ne_zero (c := 1 / 4) (by norm_num)
  refine ⟨κ, hκ, ⟨![1 / 2, 1 / 2], ?_, by simp, by simp [Fin.sum_univ_two]; norm_num⟩, h⟩
  intro i _
  fin_cases i <;> simp <;> norm_num

/-- An explicit positive gain: the fair coin, noise `![z, -z]`, scale `1` and weights `(1/2, 1/2)`. -/
theorem coin_gain_pos : 0 < gain coinP coinZ 1 ![1 / 2, 1 / 2] := by
  unfold gain
  rw [coin_integral]
  have h : ∀ ω : Bool, Real.log (∑ i, (![1 / 2, 1 / 2] : Fin 2 → ℝ) i * Real.exp (1 * coinZ ω i))
      = Real.log (Real.cosh 1) := by
    intro ω
    rw [Real.cosh_eq]
    congr 1
    cases ω <;> simp [Fin.sum_univ_two, coinZ] <;> ring
  rw [h, h]
  have : 0 < Real.log (Real.cosh 1) := Real.log_pos (Real.one_lt_cosh.2 one_ne_zero)
  linarith

end Coin

end NoiseGrowth
