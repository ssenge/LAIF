import ReluTwoTeacher.GapForce

namespace ReluTwoTeacher

open Real Set MeasureTheory intervalIntegral

variable {m : ℕ} (w : Fin m → ℝ × ℝ)

theorem opposite_force (hc : Critical w) {a : ℝ} (ha : Occupied w a) :
    force₁ w (cos (a+π),sin (a+π)) = dx w / 2 ∧
    force₂ w (cos (a+π),sin (a+π)) = dy w / 2 := by
  obtain ⟨hx,hy⟩ := occupied_force w hc ha
  have hu := force₁_add_pi w a
  have hv := force₂_add_pi w a
  rw [hx,zero_add] at hu
  rw [hy,zero_add] at hv
  exact ⟨hu,hv⟩

/-- Scalar tests on an increasing arc from an occupied direction to an antipode. -/
theorem switch_test (hc : Critical w) {a b : ℝ}
    (ha : Occupied w a) (hb : Occupied w b) (c : ℝ) :
    (∫ t in a..(b+π), q w t * sin (t-c)) =
      -π * (dx w / 2 * cos c + dy w / 2 * sin c) := by
  obtain ⟨hx,hy⟩ := occupied_force w hc ha
  obtain ⟨hu,hv⟩ := opposite_force w hc hb
  rw [force_tests,hx,hy,hu,hv,sub_zero,sub_zero]

theorem switch_moment (hc : Critical w) {a b : ℝ}
    (ha : Occupied w a) (hb : Occupied w b) :
    GapMoment (b+π-a) (fun t => q w (a+t))
      (dx w*cos a + dy w*sin a) (-dx w*sin a + dy w*cos a) := by
  have ht (c : ℝ) :
      (∫ t in (0:ℝ)..(b+π-a), q w (a+t) * sin (t-c)) =
        -π * (dx w / 2 * cos (a+c) + dy w / 2 * sin (a+c)) := by
    obtain ⟨hx,hy⟩ := occupied_force w hc ha
    obtain ⟨hu,hv⟩ := opposite_force w hc hb
    rw [local_test, show a+(b+π-a) = b+π by ring, hx,hy,hu,hv,sub_zero,sub_zero]
  constructor
  · have he := ht (-(π/2))
    simp only [sub_neg_eq_add, sin_add_pi_div_two, show a+ -(π/2) = a-π/2 by ring,
      cos_sub_pi_div_two, sin_sub_pi_div_two] at he
    rw [he]
    ring
  · have he := ht (b+π-a-π/2)
    have heq (t h : ℝ) : sin (t-(h-π/2)) = cos (h-t) := by
      rw [show t-(h-π/2) = -(h-t)+π/2 by ring, sin_add_pi_div_two, cos_neg]
    simp only [heq] at he
    rw [he, show a+(b+π-a-π/2) = (a+(b+π-a))-π/2 by ring,
      cos_sub_pi_div_two, sin_sub_pi_div_two, sin_add a (b+π-a), cos_add a (b+π-a)]
    ring

private lemma twice_relu (x : ℝ) : 2 * relu x = |x| + x := by
  unfold relu
  rcases le_total 0 x with h | h
  · rw [max_eq_left h,abs_of_nonneg h]
    ring
  · rw [max_eq_right h,abs_of_nonpos h]
    ring

theorem exterior_value {a b : ℝ} (hf : Fan w a b) {t : ℝ} (ht : t ∈ Icc b (a+π)) :
    q w t = 2 * teacher (-sin t) (cos t) - (-dx w * sin t + dy w * cos t) := by
  have hrow (i : Fin m) : -(w i).1 * sin t + (w i).2 * cos t ≤ 0 := by
    by_cases hi : w i = 0
    · simp [hi]
    obtain ⟨y,hy,r,hr,he⟩ := hf.2.2.2.2 i hi
    have hs := sin_nonpos_of_nonpos_of_neg_pi_le (x := y-t)
      (by linarith [hy.2,ht.1]) (by linarith [hy.1,ht.2])
    rw [he]
    change -(r*cos y)*sin t + r*sin y*cos t ≤ 0
    rw [sin_sub] at hs
    linarith only [mul_nonpos_of_nonneg_of_nonpos hr.le hs]
  have hs : (∑ i, |-(w i).1 * sin t + (w i).2 * cos t|) =
      (∑ i, (w i).1) * sin t + (∑ i, (w i).2) * (-cos t) := by
    rw [Finset.sum_mul,Finset.sum_mul,← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    rw [abs_of_nonpos (hrow i)]
    ring
  unfold q teacher dx dy
  rw [hs, mul_add 2, twice_relu, twice_relu, abs_neg]
  ring

theorem switch_energy (hc : Critical w) {a b : ℝ} (ha : Occupied w a) (hb : Occupied w b) :
    (∫ t in a..(b+π), q w t * (-dx w * sin t + dy w * cos t)) =
      π / 2 * (dx w ^ 2 + dy w ^ 2) := by
  have hu := switch_test w hc ha hb 0
  have hv := switch_test w hc ha hb (π/2)
  simp only [sub_zero, cos_zero, sin_zero] at hu
  simp only [sin_sub_pi_div_two,mul_neg,intervalIntegral.integral_neg,
    cos_pi_div_two,sin_pi_div_two] at hv
  have he (t : ℝ) : q w t * (-dx w * sin t + dy w * cos t) =
      -dx w * (q w t * sin t) + dy w * (q w t * cos t) := by ring
  have h₁ := ((q_continuous w).fun_mul continuous_sin).intervalIntegrable
    (μ := volume) a (b+π)
  have h₂ := ((q_continuous w).fun_mul continuous_cos).intervalIntegrable
    (μ := volume) a (b+π)
  simp only [he]
  rw [intervalIntegral.integral_add (h₁.const_mul (-dx w)) (h₂.const_mul (dy w)),
    intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul]
  linear_combination (-dx w) * hu - dy w * hv

theorem exterior (hc : Critical w) {a b : ℝ} (hf : Fan w a b) :
    (∀ t ∈ Icc b (a+π), q w t =
      2 * teacher (-sin t) (cos t) - (-dx w * sin t + dy w * cos t)) ∧
    dx w ^ 2 + dy w ^ 2 ≤
      (2/π) * ∫ t in b..(a+π), teacher (-sin t) (cos t) ^ 2 := by
  refine ⟨fun _ ht => exterior_value w hf ht, ?_⟩
  have hab : b ≤ a+π := by linarith [hf.2.1]
  have hc₁ : Continuous (fun t => q w t * (-dx w * sin t + dy w * cos t)) :=
    (q_continuous w).fun_mul (by fun_prop)
  have hc₂ : Continuous (fun t => teacher (-sin t) (cos t) ^ 2) := by
    unfold teacher relu
    fun_prop
  have hi : (∫ t in b..(a+π), q w t * (-dx w * sin t + dy w * cos t)) ≤
      ∫ t in b..(a+π), teacher (-sin t) (cos t) ^ 2 := by
    apply intervalIntegral.integral_mono_on hab (hc₁.intervalIntegrable _ _)
      (hc₂.intervalIntegrable _ _)
    intro t ht
    change q w t * (-dx w * sin t + dy w * cos t) ≤ teacher (-sin t) (cos t) ^ 2
    rw [exterior_value w hf ht]
    linarith only [sq_nonneg (teacher (-sin t) (cos t) - (-dx w * sin t + dy w * cos t))]
  rw [switch_energy w hc hf.2.2.2.1 hf.2.2.1] at hi
  rw [div_mul_eq_mul_div, le_div_iff₀ pi_pos]
  linarith only [hi]

end ReluTwoTeacher
