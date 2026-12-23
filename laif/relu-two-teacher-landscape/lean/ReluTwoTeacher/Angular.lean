import ReluTwoTeacher.Defs

namespace ReluTwoTeacher

open Real MeasureTheory intervalIntegral

private lemma polarXY (x y : ℝ) :
    ∃ r t : ℝ, 0 ≤ r ∧ x = r * cos t ∧ y = r * sin t := by
  let z : ℂ := ⟨x, y⟩
  exact ⟨‖z‖, z.arg, norm_nonneg _, (Complex.norm_mul_cos_arg z).symm,
    (Complex.norm_mul_sin_arg z).symm⟩

private lemma residual_scale {m : ℕ} (w : Fin m → ℝ × ℝ) (r x y : ℝ) (hr : 0 ≤ r) :
    residual w (r*x) (r*y) = r * residual w x y := by
  have hs (z : ℝ) : relu (r*z) = r * relu z := by
    simp [relu, mul_max_of_nonneg _ _ hr]
  unfold residual teacher student
  rw [mul_sub, mul_add r (relu x), Finset.mul_sum, hs, hs]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  rw [← hs]
  congr 1
  ring

private lemma residual_cont {m : ℕ} (w : Fin m → ℝ × ℝ) :
    Continuous (fun t => residual w (cos t) (sin t)) := by
  unfold residual teacher student relu
  fun_prop

private lemma relu_sub (z : ℝ) : relu z - relu (-z) = z := by
  unfold relu
  rcases le_total 0 z with h|h
  · rw [max_eq_left h, max_eq_right (neg_nonpos.mpr h), sub_zero]
  · rw [max_eq_right h, max_eq_left (neg_nonneg.mpr h), zero_sub, neg_neg]

private lemma relu_add (z : ℝ) : relu z + relu (-z) = |z| := by
  unfold relu
  rcases le_total 0 z with h|h
  · rw [max_eq_left h, max_eq_right (neg_nonpos.mpr h), add_zero, abs_of_nonneg h]
  · rw [max_eq_right h, max_eq_left (neg_nonneg.mpr h), zero_add, abs_of_nonpos h]

private lemma residual_odd {m : ℕ} (w : Fin m → ℝ × ℝ) (x y : ℝ) :
    residual w x y - residual w (-x) (-y) =
      (1 - ∑ i, (w i).1) * x + (1 - ∑ i, (w i).2) * y := by
  have hs : student w x y - student w (-x) (-y) =
      (∑ i, (w i).1) * x + (∑ i, (w i).2) * y := by
    unfold student
    rw [← Finset.sum_sub_distrib, Finset.sum_mul, Finset.sum_mul, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    rw [mul_neg, mul_neg, ← neg_add, relu_sub]
  unfold residual teacher
  linarith only [hs, relu_sub x, relu_sub y]

private lemma residual_even {m : ℕ} (w : Fin m → ℝ × ℝ) (t : ℝ) :
    residual w (-sin t) (cos t) + residual w (sin t) (-cos t) = q w t := by
  have hs : student w (-sin t) (cos t) + student w (sin t) (-cos t) =
      ∑ i, |-(w i).1 * sin t + (w i).2 * cos t| := by
    unfold student
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    rw [← relu_add, mul_neg, neg_mul, neg_add, neg_neg, mul_neg]
  unfold residual teacher q
  linarith only [hs, relu_add (sin t), relu_add (cos t)]

private lemma eq_on_circle {m : ℕ} (w : Fin m → ℝ × ℝ)
    (hz : ∀ t, residual w (cos t) (sin t) = 0) (x y : ℝ) :
    student w x y = teacher x y := by
  obtain ⟨r,t,hr,rfl,rfl⟩ := polarXY x y
  apply Eq.symm
  apply sub_eq_zero.mp
  change residual w _ _ = 0
  rw [residual_scale w _ _ _ hr, hz, mul_zero]

theorem eq_of_even_odd {m : ℕ} (w : Fin m → ℝ × ℝ) (hq : ∀ t, q w t = 0) (h1 : ∑ i, (w i).1 = 1) (h2 : ∑ i, (w i).2 = 1) (x y : ℝ) : student w x y = teacher x y := by
  refine eq_on_circle w ?_ x y
  intro t
  have he := residual_even w (t - π/2)
  rw [hq, sin_sub_pi_div_two, cos_sub_pi_div_two, neg_neg] at he
  have ho := residual_odd w (cos t) (sin t)
  rw [h1,h2] at ho
  linarith

theorem eq_of_loss_zero {m : ℕ} (w : Fin m → ℝ × ℝ) (h : loss w = 0) (x y : ℝ) : student w x y = teacher x y := by
  let f := fun t => residual w (cos t) (sin t) ^ 2
  have hf : Continuous f := (residual_cont w).pow 2
  have hp : Function.Periodic f (2*π) := by
    intro t
    simp only [f, cos_add_two_pi, sin_add_two_pi]
  have hi : (∫ t in (0:ℝ)..2*π, f t) = 0 := by
    unfold loss avg at h
    exact (mul_eq_zero.mp ((mul_eq_zero.mp h).resolve_left (by norm_num))).resolve_left
      (by positivity)
  refine eq_on_circle w ?_ x y
  intro t
  have ht := hp.intervalIntegral_add_eq (t-π) 0
  rw [zero_add, hi] at ht
  have hae := (integral_eq_zero_iff_of_le_of_nonneg_ae (f := f) (μ := volume)
    (show t-π ≤ t-π+2*π by linarith [pi_pos])
    (Filter.Eventually.of_forall (fun u => sq_nonneg (residual w (cos u) (sin u))))
    (hf.intervalIntegrable (t-π) (t-π+2*π))).mp ht
  have hz : f t = 0 := Measure.eqOn_Ioc_of_ae_eq volume hae hf.continuousOn continuous_zero.continuousOn
    (show t ∈ Set.Ioc (t-π) (t-π+2*π) from ⟨by linarith [pi_pos], by linarith [pi_pos]⟩)
  exact sq_eq_zero_iff.mp hz

private lemma gate_scale (r : ℝ) (hr : 0 < r) (b : ℝ × ℝ) (x y : ℝ) :
    0 < (r • b).1 * x + (r • b).2 * y ↔ 0 < b.1 * x + b.2 * y := by
  change 0 < r * b.1 * x + r * b.2 * y ↔ _
  rw [mul_assoc, mul_assoc r b.2, ← mul_add, mul_pos_iff_of_pos_left hr]

theorem force₁_smul {m : ℕ} (w : Fin m → ℝ × ℝ) (r : ℝ) (hr : 0 < r) (b : ℝ × ℝ) : force₁ w (r • b) = force₁ w b := by
  simp only [force₁, avg, gate_scale r hr]

theorem force₂_smul {m : ℕ} (w : Fin m → ℝ × ℝ) (r : ℝ) (hr : 0 < r) (b : ℝ × ℝ) : force₂ w (r • b) = force₂ w b := by
  simp only [force₂, avg, gate_scale r hr]

private lemma gate_int (b : ℝ × ℝ) {f : ℝ → ℝ} (hf : Continuous f) (a c : ℝ) :
    IntervalIntegrable (fun t => if 0 < b.1*cos t + b.2*sin t then f t else 0)
      volume a c := by
  apply (hf.intervalIntegrable a c).mono_fun
  · apply Measurable.aestronglyMeasurable
    have hm : Measurable (fun t => b.1*cos t + b.2*sin t) := by fun_prop
    exact Measurable.ite (measurableSet_lt measurable_const hm)
      hf.measurable measurable_const
  · apply Filter.Eventually.of_forall
    intro t
    by_cases ht : 0 < b.1*cos t + b.2*sin t <;> simp [ht]

private lemma gate_arc (t : ℝ) {f : ℝ → ℝ} (hf : Continuous f)
    (hp : Function.Periodic f (2*π)) :
    (∫ y in (0:ℝ)..2*π, if 0 < cos t*cos y + sin t*sin y then f y else 0) =
      ∫ y in (t - π/2)..(t + π/2), f y := by
  let g := fun y => if 0 < cos t*cos y + sin t*sin y then f y else 0
  have pg : Function.Periodic g (2*π) := by
    intro y
    simp only [g, cos_add_two_pi, sin_add_two_pi, hp y]
  have gi (a b : ℝ) : IntervalIntegrable g volume a b := gate_int (cos t,sin t) hf a b
  have hs := pg.intervalIntegral_add_eq 0 (t-π/2)
  rw [zero_add, ← integral_add_adjacent_intervals (gi (t-π/2) (t+π/2))
    (gi _ (t-π/2+2*π))] at hs
  refine hs.trans ?_
  have hzero : (∫ y in (t+π/2)..(t-π/2+2*π), g y) = ∫ _y in (t+π/2)..(t-π/2+2*π), (0:ℝ) := by
    apply integral_congr_Ioo_of_le (by linarith [pi_pos])
    rintro y ⟨hy,hz⟩
    dsimp [g]
    rw [← cos_sub, if_neg]
    have hn := cos_pos_of_mem_Ioo (x := t-y+π) ⟨by linarith, by linarith⟩
    rw [cos_add_pi] at hn
    linarith
  rw [hzero, intervalIntegral.integral_zero, add_zero]
  apply integral_congr_Ioo_of_le (by linarith [pi_pos])
  rintro y ⟨hy,hz⟩
  dsimp [g]
  rw [← cos_sub, if_pos (cos_pos_of_mem_Ioo (x := t-y) ⟨by linarith, by linarith⟩)]

theorem force₁_angle {m : ℕ} (w : Fin m → ℝ × ℝ) (t : ℝ) : force₁ w (cos t, sin t) = (1 / π) * ∫ y in (t - π/2)..(t + π/2), residual w (cos y) (sin y) * cos y := by
  unfold force₁ avg
  apply congrArg ((1 / π) * ·)
  apply gate_arc t ((residual_cont w).fun_mul continuous_cos)
  intro y
  simp only [cos_add_two_pi, sin_add_two_pi]

theorem force₂_angle {m : ℕ} (w : Fin m → ℝ × ℝ) (t : ℝ) : force₂ w (cos t, sin t) = (1 / π) * ∫ y in (t - π/2)..(t + π/2), residual w (cos y) (sin y) * sin y := by
  unfold force₂ avg
  apply congrArg ((1 / π) * ·)
  apply gate_arc t ((residual_cont w).fun_mul continuous_sin)
  intro y
  simp only [cos_add_two_pi, sin_add_two_pi]

private lemma arc_deriv {f : ℝ → ℝ} (hf : Continuous f) (t : ℝ) :
    HasDerivAt (fun s => (1 / π) * ∫ y in (s - π/2)..(s + π/2), f y)
      ((1/π) * (f (t+π/2) - f (t-π/2))) t := by
  have hd (x : ℝ) := integral_hasDerivAt_right (hf.intervalIntegrable 0 x)
    (hf.stronglyMeasurableAtFilter _ _) hf.continuousAt
  have u := (hd (t+π/2)).comp t ((hasDerivAt_id' t).add_const (π/2))
  have v := (hd (t-π/2)).comp t ((hasDerivAt_id' t).sub_const (π/2))
  have h := (u.fun_sub v).const_mul (1/π)
  have hi (a b : ℝ) : ((∫ y in (0:ℝ)..b, f y) - ∫ y in (0:ℝ)..a, f y) = ∫ y in a..b, f y :=
    integral_interval_sub_left (hf.intervalIntegrable _ _) (hf.intervalIntegrable _ _)
  simpa only [Function.comp_apply, mul_one, hi] using h

theorem hasDerivAt_force₁ {m : ℕ} (w : Fin m → ℝ × ℝ) (t : ℝ) : HasDerivAt (fun s => force₁ w (cos s, sin s)) (-(q w t * sin t) / π) t := by
  simp only [force₁_angle]
  convert arc_deriv ((residual_cont w).fun_mul continuous_cos) t using 1
  simp only [cos_add_pi_div_two, sin_add_pi_div_two, cos_sub_pi_div_two, sin_sub_pi_div_two,
    ← residual_even w t]
  ring

theorem hasDerivAt_force₂ {m : ℕ} (w : Fin m → ℝ × ℝ) (t : ℝ) : HasDerivAt (fun s => force₂ w (cos s, sin s)) (q w t * cos t / π) t := by
  simp only [force₂_angle]
  convert arc_deriv ((residual_cont w).fun_mul continuous_sin) t using 1
  simp only [cos_add_pi_div_two, sin_add_pi_div_two, cos_sub_pi_div_two, sin_sub_pi_div_two,
    ← residual_even w t]
  ring

private lemma opposite_arcs {m : ℕ} (w : Fin m → ℝ × ℝ) (t : ℝ)
    {k : ℝ → ℝ} (hk : Continuous k) (hop : ∀ y, k (y+π) = -k y) :
    (1/π) * (∫ y in (t-π/2)..(t+π/2), residual w (cos y) (sin y) * k y) +
    (1/π) * (∫ y in (t+π-π/2)..(t+π+π/2), residual w (cos y) (sin y) * k y) =
    (1/π) * ∫ y in (t-π/2)..(t+π/2),
      ((1-∑ i, (w i).1)*cos y + (1-∑ i, (w i).2)*sin y)*k y := by
  let f := fun y => residual w (cos y) (sin y) * k y
  have hf : Continuous f := (residual_cont w).fun_mul hk
  have hg : Continuous (fun y => f (y+π)) := hf.comp (continuous_id.add continuous_const)
  rw [← mul_add, show t+π-π/2 = t-π/2+π by ring, show t+π+π/2 = t+π/2+π by ring,
    ← integral_comp_add_right f π,
    ← intervalIntegral.integral_add (hf.intervalIntegrable (μ := volume) _ _)
      (hg.intervalIntegrable _ _)]
  apply congrArg ((1/π) * ·)
  apply intervalIntegral.integral_congr
  intro y _
  dsimp only [f]
  rw [cos_add_pi, sin_add_pi, hop, ← residual_odd]
  ring

theorem force₁_add_pi {m : ℕ} (w : Fin m → ℝ × ℝ) (t : ℝ) : force₁ w (cos t, sin t) + force₁ w (cos (t + π), sin (t + π)) = (1 - ∑ i, (w i).1) / 2 := by
  rw [force₁_angle, force₁_angle, opposite_arcs w t continuous_cos cos_add_pi]
  have aux (a b y : ℝ) : (a*cos y + b*sin y)*cos y = a*(cos y ^ 2) + b*(sin y * cos y) := by ring
  simp only [aux]
  have hi : Continuous (fun y => (1-∑ i, (w i).1)*(cos y ^ 2)) := by fun_prop
  have hj : Continuous (fun y => (1-∑ i, (w i).2)*(sin y * cos y)) := by fun_prop
  rw [intervalIntegral.integral_add (hi.intervalIntegrable (μ := volume) _ _)
    (hj.intervalIntegrable _ _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    integral_cos_sq, integral_sin_mul_cos₁, cos_add_pi_div_two, cos_sub_pi_div_two,
    sin_add_pi_div_two, sin_sub_pi_div_two]
  field_simp
  <;> ring

theorem force₂_add_pi {m : ℕ} (w : Fin m → ℝ × ℝ) (t : ℝ) : force₂ w (cos t, sin t) + force₂ w (cos (t + π), sin (t + π)) = (1 - ∑ i, (w i).2) / 2 := by
  rw [force₂_angle, force₂_angle, opposite_arcs w t continuous_sin sin_add_pi]
  have aux (a b y : ℝ) : (a*cos y + b*sin y)*sin y = a*(sin y * cos y) + b*(sin y ^ 2) := by ring
  simp only [aux]
  have hi : Continuous (fun y => (1-∑ i, (w i).1)*(sin y * cos y)) := by fun_prop
  have hj : Continuous (fun y => (1-∑ i, (w i).2)*(sin y ^ 2)) := by fun_prop
  rw [intervalIntegral.integral_add (hi.intervalIntegrable (μ := volume) _ _)
    (hj.intervalIntegrable _ _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    integral_sin_sq, integral_sin_mul_cos₁, cos_add_pi_div_two, cos_sub_pi_div_two,
    sin_add_pi_div_two, sin_sub_pi_div_two]
  field_simp
  <;> ring

private noncomputable def testProduct {m : ℕ} (w : Fin m → ℝ × ℝ) (b : ℝ × ℝ) (t : ℝ) :=
  residual w (cos t) (sin t) * relu (b.1*cos t + b.2*sin t)

private lemma test_cont {m : ℕ} (w : Fin m → ℝ × ℝ) (b : ℝ × ℝ) :
    Continuous (testProduct w b) := by
  unfold testProduct relu
  exact (residual_cont w).fun_mul (by fun_prop)

private lemma test_integral {m : ℕ} (w : Fin m → ℝ × ℝ) (b : ℝ × ℝ) :
    (1/π) * (∫ t in (0:ℝ)..2*π, testProduct w b t) =
      b.1 * force₁ w b + b.2 * force₂ w b := by
  let g := fun (k : ℝ → ℝ) (t : ℝ) =>
    if 0 < b.1*cos t + b.2*sin t then residual w (cos t) (sin t) * k t else 0
  have gi (k : ℝ → ℝ) (hk : Continuous k) : IntervalIntegrable (g k) volume 0 (2*π) :=
    gate_int b ((residual_cont w).fun_mul hk) _ _
  have he : testProduct w b = fun t => b.1 * g cos t + b.2 * g sin t := by
    funext t
    unfold testProduct relu
    dsimp only [g]
    by_cases h : 0 < b.1*cos t + b.2*sin t
    · rw [if_pos h, if_pos h, max_eq_left h.le]
      ring
    · rw [if_neg h, if_neg h, max_eq_right (not_lt.mp h)]
      ring
  rw [he, intervalIntegral.integral_add ((gi cos continuous_cos).const_mul b.1)
    ((gi sin continuous_sin).const_mul b.2),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
  unfold force₁ force₂ avg
  dsimp only [g]
  ring

theorem zero_row {m : ℕ} (w : Fin m → ℝ × ℝ) (hc : Critical w) (h0 : ∃ i, w i = 0) (x y : ℝ) : student w x y = teacher x y := by
  have unit (u : ℝ × ℝ) (hu : u.1 ^ 2 + u.2 ^ 2 = 1) :
      (1/π) * (∫ t in (0:ℝ)..2*π, testProduct w u t) ≤ 0 := by
    rw [test_integral]
    exact hc.2 h0 u hu
  have row (i : Fin m) : (1/π) * (∫ t in (0:ℝ)..2*π, testProduct w (w i) t) = 0 := by
    rw [test_integral]
    by_cases h : w i = 0
    · simp [h]
    · simp [(hc.1 i h).1, (hc.1 i h).2]
  let e : ℝ × ℝ := (1,0)
  let d : ℝ × ℝ := (0,1)
  have he : (fun t => residual w (cos t) (sin t) ^ 2) =
      fun t => testProduct w e t + testProduct w d t - ∑ i, testProduct w (w i) t := by
    funext t
    simp only [testProduct, e, d, one_mul, zero_mul, zero_add, add_zero, ← Finset.mul_sum]
    unfold residual teacher student
    ring
  have hs : Continuous (fun t => ∑ i, testProduct w (w i) t) :=
    continuous_finsetSum _ (fun i _ => test_cont w (w i))
  have hi (b : ℝ × ℝ) := (test_cont w b).intervalIntegrable 0 (2*π) (μ := volume)
  refine eq_of_loss_zero w ?_ x y
  unfold loss avg
  have hn : 0 ≤ ∫ t in (0:ℝ)..2*π, residual w (cos t) (sin t) ^ 2 :=
    intervalIntegral.integral_nonneg_of_forall (by positivity) (fun _ => sq_nonneg _)
  refine le_antisymm ?_ (by positivity)
  rw [he, intervalIntegral.integral_sub ((hi e).add (hi d)) (hs.intervalIntegrable _ _),
    intervalIntegral.integral_add (hi e) (hi d),
    intervalIntegral.integral_finsetSum (f := fun i => testProduct w (w i)) (fun i _ => hi _),
    mul_sub (1/π), mul_add (1/π), Finset.mul_sum]
  simp only [row, Finset.sum_const_zero, sub_zero]
  exact mul_nonpos_of_nonneg_of_nonpos (by norm_num)
    (add_nonpos (unit e (by norm_num [e])) (unit d (by norm_num [d])))

theorem critical_zero_row_example : ∃ w : Fin 3 → ℝ × ℝ, Critical w ∧ ∃ i, w i = 0 := by
  let w : Fin 3 → ℝ × ℝ := ![(1,0), (0,1), (0,0)]
  have hz (x y : ℝ) : residual w x y = 0 := by
    simp [residual, teacher, student, w, Fin.sum_univ_succ, relu]
  have h1 (b : ℝ × ℝ) : force₁ w b = 0 := by simp [force₁, avg, hz]
  have h2 (b : ℝ × ℝ) : force₂ w b = 0 := by simp [force₂, avg, hz]
  exact ⟨w, ⟨fun i _ => ⟨h1 _,h2 _⟩, fun _ u _ => by simp [h1,h2]⟩, 2, rfl⟩

theorem not_critical_zero : ¬ Critical (fun _ : Fin 2 => ((0 : ℝ), (0 : ℝ))) := by
  intro hc
  have h := zero_row _ hc ⟨0,rfl⟩ 1 0
  norm_num [student, teacher, relu] at h

end ReluTwoTeacher

#print axioms ReluTwoTeacher.eq_of_even_odd
#print axioms ReluTwoTeacher.eq_of_loss_zero
#print axioms ReluTwoTeacher.force₁_smul
#print axioms ReluTwoTeacher.force₂_smul
#print axioms ReluTwoTeacher.force₁_angle
#print axioms ReluTwoTeacher.force₂_angle
#print axioms ReluTwoTeacher.hasDerivAt_force₁
#print axioms ReluTwoTeacher.hasDerivAt_force₂
#print axioms ReluTwoTeacher.force₁_add_pi
#print axioms ReluTwoTeacher.force₂_add_pi
#print axioms ReluTwoTeacher.zero_row
#print axioms ReluTwoTeacher.critical_zero_row_example
#print axioms ReluTwoTeacher.not_critical_zero
