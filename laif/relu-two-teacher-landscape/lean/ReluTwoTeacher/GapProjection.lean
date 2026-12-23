import ReluTwoTeacher.GapIntegral
import ReluTwoTeacher.Ineq

namespace ReluTwoTeacher

open Real Set

/-- Solving the two cosine moment equations separates the wave and corner terms. -/
theorem gap_endpoints {h d p x y : ℝ} {f : ℝ → ℝ}
    (hp : 0 < h) (hh : h < π) (hm : GapMoment h f d p) (he : Defects h f x y) :
    f 0 = cA h*d + cB h*p + (h*x - sin h*y)/dl h ∧
    f h = -cL h*d - cJ h*p + (h*y - sin h*x)/dl h := by
  obtain ⟨hl,hr⟩ := he
  unfold defect at hl
  rw [hm.1] at hl
  rw [reflected_defect, hm.2] at hr
  have hd := (coeff_pos hp hh).1
  constructor
  · calc
      f 0 = (π * sin h ^ 2 * d + π * (h - sin h * cos h) * p +
          (h*x - sin h*y)) / dl h := by
        rw [eq_div_iff hd.ne']
        unfold dl
        linear_combination h * hl - sin h * hr
      _ = _ := by unfold cA cB; ring
  · calc
      f h = (-π * (h * sin h) * d - π * (sin h - h * cos h) * p +
          (h*y - sin h*x)) / dl h := by
        rw [eq_div_iff hd.ne']
        unfold dl
        linear_combination h * hr - sin h * hl
      _ = _ := by unfold cL cJ; ring

private lemma error_sum_diff (a b : ℝ) :
    eS a b = 2 * (a*sin b + b*sin a) / (a+b+sin (a+b)) ∧
    eD a b = 2 * (a*sin b - b*sin a) / (a+b-sin (a+b)) := by
  have ha := sin_add ((a+b)/2) ((a-b)/2)
  have hb := sin_sub ((a+b)/2) ((a-b)/2)
  rw [show (a+b)/2+(a-b)/2 = a by ring] at ha
  rw [show (a+b)/2-(a-b)/2 = b by ring] at hb
  unfold eS eD
  constructor <;> rw [ha,hb] <;> ring

theorem corner_errors {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hp : 0 < a+b) (hh : a+b < π) :
    ((a+b)*(2*b*sin a) - sin (a+b)*(2*a*sin b))/dl (a+b) = eL a b ∧
    ((a+b)*(2*a*sin b) - sin (a+b)*(2*b*sin a))/dl (a+b) = eR a b := by
  have hs := sin_pos_of_pos_of_lt_pi hp hh
  have hm := sub_pos.mpr (sin_lt hp)
  have hk := add_pos hp hs
  unfold eL eR dl
  rw [(error_sum_diff a b).1, (error_sum_diff a b).2, sq_sub_sq]
  constructor <;> field_simp <;> ring

/-- Each corner adds its two endpoint errors to those of the remaining terms. -/
theorem gap_add_corner {a b d p x y : ℝ} {f g : ℝ → ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hp : 0 < a+b) (hh : a+b < π)
    (hm : GapMoment (a+b) f d p) (hc : Continuous g) (he : Defects (a+b) g x y)
    (hf : EqOn f (fun t => g t + |sin (a-t)|) (Icc 0 (a+b))) :
    f 0 = cA (a+b)*d + cB (a+b)*p + ((a+b)*x - sin (a+b)*y)/dl (a+b) + eL a b ∧
    f (a+b) = -cL (a+b)*d - cJ (a+b)*p + ((a+b)*y - sin (a+b)*x)/dl (a+b) + eR a b := by
  have hc' : Continuous (fun t => |sin (a-t)|) := by fun_prop
  have hdef := defects_congr hp.le hf.symm
    (defects_add hc hc' he (defects_corner ha hb hh))
  obtain ⟨hl,hr⟩ := gap_endpoints hp hh hm hdef
  obtain ⟨hel,her⟩ := corner_errors ha hb hp hh
  constructor
  · rw [hl, ← hel]
    ring
  · rw [hr, ← her]
    ring

/-- A wave plus one absolute sine with vanishing moments. -/
theorem gap_one_corner {a b u v : ℝ} {f : ℝ → ℝ}
    (ha : 0 < a) (hb : 0 < b) (hh : a+b < π) (hm : ZeroMoment (a+b) f)
    (hf : EqOn f (fun t => (u*cos t + v*sin t) + |sin (a-t)|) (Icc 0 (a+b))) :
    f 0 = eL a b ∧ f (a+b) = eR a b := by
  have hc : Continuous (fun t => u*cos t + v*sin t) := by fun_prop
  simpa only [mul_zero,sub_zero,zero_div,zero_add,add_zero] using gap_add_corner ha.le hb.le (add_pos ha hb) hh hm.gapMoment hc
    (defects_wave _ u v) hf

/-- Two corners in a gap contribute independently, even when their order is unspecified. -/
theorem gap_two_corners {a b c r u v : ℝ} {f : ℝ → ℝ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hr : 0 < r)
    (hs : c+r = a+b) (hh : a+b < π) (hm : ZeroMoment (a+b) f)
    (hf : EqOn f (fun t => (u*cos t + v*sin t) + |sin (c-t)| + |sin (a-t)|)
      (Icc 0 (a+b))) :
    f 0 = eL c r + eL a b ∧ f (a+b) = eR c r + eR a b := by
  have h₁ : Continuous (fun t => u*cos t + v*sin t) := by fun_prop
  have h₂ : Continuous (fun t => |sin (c-t)|) := by fun_prop
  have hcr : c+r < π := hs.trans_lt hh
  have hdef := defects_add h₁ h₂ (defects_wave _ u v) (defects_corner hc.le hr.le hcr)
  have herr := corner_errors hc.le hr.le (add_pos hc hr) hcr
  rw [hs] at hdef herr
  have hres := gap_add_corner ha.le hb.le (add_pos ha hb) hh hm.gapMoment
    (h₁.add h₂) hdef hf
  simpa only [mul_zero, zero_add, sub_zero, herr.1, herr.2] using hres

/-- The only wave with vanishing moments on a proper gap is zero there. -/
theorem gap_zero_wave {h u v : ℝ} {f : ℝ → ℝ} (hp : 0 < h) (hh : h < π)
    (hm : ZeroMoment h f) (hf : EqOn f (fun t => u*cos t + v*sin t) (Icc 0 h)) :
    EqOn f (fun _ => 0) (Icc 0 h) := by
  have he := gap_endpoints hp hh hm.gapMoment
    (defects_congr hp.le hf.symm (defects_wave h u v))
  have hl := hf (left_mem_Icc.mpr hp.le)
  have hr := hf (right_mem_Icc.mpr hp.le)
  simp only [mul_zero,sub_zero,zero_div,add_zero] at he
  simp only [cos_zero,sin_zero,mul_one,mul_zero,add_zero] at hl
  have hu : u = 0 := hl.symm.trans he.1
  simp only [hu, zero_mul, zero_add] at hr
  have hv := (mul_eq_zero.mp (hr.symm.trans he.2)).resolve_right
    (sin_pos_of_pos_of_lt_pi hp hh).ne'
  intro t ht
  simpa only [hu,hv,zero_mul,zero_add] using hf ht

end ReluTwoTeacher
