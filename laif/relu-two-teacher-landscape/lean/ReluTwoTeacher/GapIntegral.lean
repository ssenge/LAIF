import ReluTwoTeacher.GapSign

namespace ReluTwoTeacher

open Real Set MeasureTheory intervalIntegral

/-- The left cosine moment defect, zero on sinusoids. -/
noncomputable def defect (h : ℝ) (f : ℝ → ℝ) : ℝ :=
  h * f 0 + sin h * f h - 2 * ∫ t in (0:ℝ)..h, f t * cos t

/-- The two defects in the forward and reflected coordinates. -/
def Defects (h : ℝ) (f : ℝ → ℝ) (x y : ℝ) : Prop :=
  defect h f = x ∧ defect h (fun t => f (h-t)) = y

/-- Projections of the vector moment on the initial and final normals. -/
def GapMoment (h : ℝ) (f : ℝ → ℝ) (d p : ℝ) : Prop :=
  2 * (∫ t in (0:ℝ)..h, f t * cos t) = π * p ∧
  2 * (∫ t in (0:ℝ)..h, f t * cos (h-t)) = π * (cos h * p - sin h * d)

theorem ZeroMoment.gapMoment {h : ℝ} {f : ℝ → ℝ} (hm : ZeroMoment h f) :
    GapMoment h f 0 0 := by
  constructor
  · have he := hm (π/2)
    simp only [sin_sub_pi_div_two, mul_neg, intervalIntegral.integral_neg] at he
    linarith only [he]
  · have he := hm (h+π/2)
    have ht (t : ℝ) : sin (t-(h+π/2)) = -cos (h-t) := by
      rw [show t-(h+π/2) = -(h-t)-π/2 by ring, sin_sub_pi_div_two, cos_neg]
    simp only [ht, mul_neg, intervalIntegral.integral_neg] at he
    linarith only [he]

private lemma defect_add {f g : ℝ → ℝ} (h : ℝ) (hf : Continuous f) (hg : Continuous g) :
    defect h (fun t => f t + g t) = defect h f + defect h g := by
  unfold defect
  have he (t : ℝ) : (f t + g t) * cos t = f t * cos t + g t * cos t := add_mul _ _ _
  simp only [he]
  rw [intervalIntegral.integral_add ((hf.fun_mul continuous_cos).intervalIntegrable (μ := volume) 0 h)
    ((hg.fun_mul continuous_cos).intervalIntegrable (μ := volume) 0 h)]
  ring

theorem defects_add {h x y z r : ℝ} {f g : ℝ → ℝ}
    (hf : Continuous f) (hg : Continuous g)
    (hu : Defects h f x y) (hv : Defects h g z r) :
    Defects h (fun t => f t + g t) (x+z) (y+r) := by
  constructor
  · exact (defect_add h hf hg).trans (congrArg₂ (· + ·) hu.1 hv.1)
  · have hfc : Continuous (fun t => f (h-t)) := by fun_prop
    have hgc : Continuous (fun t => g (h-t)) := by fun_prop
    exact (defect_add h hfc hgc).trans (congrArg₂ (· + ·) hu.2 hv.2)

theorem defects_congr {h x y : ℝ} {f g : ℝ → ℝ} (hp : 0 ≤ h)
    (he : EqOn f g (Icc 0 h)) (hf : Defects h f x y) : Defects h g x y := by
  have aux (u v : ℝ → ℝ) (hu : EqOn u v (Icc 0 h)) : defect h u = defect h v := by
    have hi : (∫ t in (0:ℝ)..h, u t * cos t) = ∫ t in (0:ℝ)..h, v t * cos t := by
      apply intervalIntegral.integral_congr
      rw [uIcc_of_le hp]
      intro t ht
      exact congrArg (fun z : ℝ => z * cos t) (hu ht)
    unfold defect
    rw [hi, hu (left_mem_Icc.mpr hp), hu (right_mem_Icc.mpr hp)]
  refine ⟨(aux f g he).symm.trans hf.1, ?_⟩
  have hr : EqOn (fun t => f (h-t)) (fun t => g (h-t)) (Icc 0 h) := by
    intro t ht
    exact he (show h-t ∈ Icc 0 h from ⟨sub_nonneg.mpr ht.2, sub_le_self h ht.1⟩)
  exact (aux _ _ hr).symm.trans hf.2

private lemma wave_integral (h u v : ℝ) :
    2 * (∫ t in (0:ℝ)..h, (u*cos t + v*sin t) * cos t) =
      h*u + sin h * (u*cos h + v*sin h) := by
  have he (t : ℝ) : (u*cos t + v*sin t) * cos t = u * cos t ^ 2 + v * (sin t * cos t) := by
    ring
  have hc : Continuous (fun t => u * cos t ^ 2) := by fun_prop
  have hs : Continuous (fun t => v * (sin t * cos t)) := by fun_prop
  simp only [he]
  rw [intervalIntegral.integral_add (hc.intervalIntegrable (μ := volume) 0 h) (hs.intervalIntegrable (μ := volume) 0 h),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    integral_cos_sq, integral_sin_mul_cos₁, cos_zero, sin_zero]
  ring

private lemma defect_wave (h u v : ℝ) :
    defect h (fun t => u*cos t + v*sin t) = 0 := by
  simp only [defect]
  rw [wave_integral, cos_zero, sin_zero]
  ring

theorem defects_wave (h u v : ℝ) :
    Defects h (fun t => u * cos t + v * sin t) 0 0 := by
  refine ⟨defect_wave h u v, ?_⟩
  have he : (fun t : ℝ => u*cos (h-t) + v*sin (h-t)) =
      (fun t => (u*cos h + v*sin h)*cos t + (u*sin h - v*cos h)*sin t) := by
    funext t
    rw [cos_sub, sin_sub]
    ring
  rw [he]
  exact defect_wave _ _ _

private lemma corner_integral (a x : ℝ) :
    2 * (∫ t in (0:ℝ)..x, sin (a-t) * cos t) =
      x*sin a + sin x * sin (a-x) := by
  have he (t : ℝ) : sin (a-t) = sin a * cos t + (-cos a) * sin t := by
    rw [sin_sub]
    ring
  simp only [he]
  exact wave_integral _ _ _

private lemma defect_corner {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hh : a+b < π) :
    defect (a+b) (fun t => |sin (a-t)|) = 2*b*sin a := by
  have hle : a ≤ a+b := by linarith
  let g := fun t : ℝ => sin (a-t) * cos t
  let f := fun t : ℝ => |sin (a-t)| * cos t
  have hg : Continuous g := by unfold g; fun_prop
  have hf : Continuous f := by unfold f; fun_prop
  have hl : (∫ t in (0:ℝ)..a, f t) = ∫ t in (0:ℝ)..a, g t := by
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le ha]
    intro t ht
    have hs := sin_nonneg_of_nonneg_of_le_pi (sub_nonneg.mpr ht.2)
      (show a-t ≤ π by linarith [ht.1])
    simp only [f, g, abs_of_nonneg hs]
  have hr : (∫ t in a..(a+b), f t) = -(∫ t in a..(a+b), g t) := by
    rw [← intervalIntegral.integral_neg]
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le hle]
    intro t ht
    have hs : sin (a-t) ≤ 0 := by
      rw [← neg_sub t a, sin_neg]
      exact neg_nonpos.mpr (sin_nonneg_of_nonneg_of_le_pi (sub_nonneg.mpr ht.1)
        (by linarith [ht.2]))
    simp only [f, g, abs_of_nonpos hs, neg_mul]
  have hi := intervalIntegral.integral_add_adjacent_intervals
    (hg.intervalIntegrable (μ := volume) 0 a) (hg.intervalIntegrable (μ := volume) a (a+b))
  have hi' := intervalIntegral.integral_add_adjacent_intervals
    (hf.intervalIntegrable (μ := volume) 0 a) (hf.intervalIntegrable (μ := volume) a (a+b))
  rw [hl, hr] at hi'
  have hu := corner_integral a a
  rw [sub_self, sin_zero] at hu
  have hv := corner_integral a (a+b)
  have hs : sin (a-(a+b)) ≤ 0 := by
    rw [show a-(a+b) = -b by ring, sin_neg]
    exact neg_nonpos.mpr (sin_nonneg_of_nonneg_of_le_pi hb (by linarith))
  simp only [defect]
  rw [sub_zero, abs_of_nonneg (sin_nonneg_of_nonneg_of_le_pi ha (by linarith)),
    abs_of_nonpos hs]
  unfold f g at hi'
  unfold g at hi
  linarith only [hi, hi', hu, hv]

theorem defects_corner {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hh : a+b < π) :
    Defects (a+b) (fun t => |sin (a-t)|) (2*b*sin a) (2*a*sin b) := by
  refine ⟨defect_corner ha hb hh, ?_⟩
  have he : (fun t : ℝ => |sin (a-(a+b-t))|) = (fun t => |sin (b-t)|) := by
    funext t
    rw [show a-(a+b-t) = -(b-t) by ring, sin_neg, abs_neg]
  rw [he, add_comm a b]
  exact defect_corner hb ha (by linarith)

theorem reflected_defect (h : ℝ) (f : ℝ → ℝ) :
    defect h (fun t => f (h-t)) =
      h*f h + sin h*f 0 - 2 * ∫ t in (0:ℝ)..h, f t * cos (h-t) := by
  have hi := intervalIntegral.integral_comp_sub_left (a := 0) (b := h)
    (fun t => f t * cos (h-t)) h
  simp only [sub_sub_cancel, sub_self, sub_zero] at hi
  simp only [defect]
  rw [sub_zero, sub_self, hi]

end ReluTwoTeacher
