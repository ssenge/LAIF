import ReluTwoTeacher.GapShape
import ReluTwoTeacher.GapProjection

namespace ReluTwoTeacher

open Real Set

private lemma abs_wave_of_no_zero {h : ℝ} (f : ℝ → ℝ) (hc : Continuous f)
    (hn : ∀ t ∈ Ioo 0 h, f t ≠ 0) :
    ∃ k : ℝ, ∀ t ∈ Icc 0 h, |f t| = k * f t := by
  rcases gap_fixed_sign hc hn with hs | hs
  · exact ⟨1,fun t ht => by rw [abs_of_nonneg (hs t ht),one_mul]⟩
  · exact ⟨-1,fun t ht => by rw [abs_of_nonpos (hs t ht),neg_one_mul]⟩

variable {m : ℕ} (w : Fin m → ℝ × ℝ)

theorem gap_no_axis_shape {a b : ℝ} (hg : Adjacent w a b)
    (hn : ∀ t ∈ Ioo a b, ¬ Axis t) :
    ∃ u v : ℝ, EqOn (fun t => q w (a+t)) (fun t => u*cos t + v*sin t) (Icc 0 (b-a)) := by
  obtain ⟨u,v,he⟩ := gap_shape w hg
  have ht (t : ℝ) (h : t ∈ Ioo 0 (b-a)) : ¬ Axis (a+t) :=
    hn _ ⟨by linarith [h.1],by linarith [h.2]⟩
  obtain ⟨k,hk⟩ := abs_wave_of_no_zero (h := b-a) (fun t => cos (a+t)) (by fun_prop)
    (fun t h hz => ht t h (Or.inr hz))
  obtain ⟨s,hs⟩ := abs_wave_of_no_zero (h := b-a) (fun t => sin (a+t)) (by fun_prop)
    (fun t h hz => ht t h (Or.inl hz))
  refine ⟨u+k*cos a+s*sin a,v-k*sin a+s*cos a,?_⟩
  intro t h
  have hk' : |cos (a+t)| = k * cos (a+t) := hk t h
  have hs' : |sin (a+t)| = s * sin (a+t) := hs t h
  change q w (a+t) = _
  rw [he t h,hk',hs',cos_add,sin_add]
  ring

theorem gap_no_axis_zero {a b : ℝ} (hg : Adjacent w a b)
    (hn : ∀ t ∈ Ioo a b, ¬ Axis t) (hm : ZeroMoment (b-a) (fun t => q w (a+t))) :
    EqOn (q w) (fun _ => 0) (Icc a b) := by
  obtain ⟨u,v,he⟩ := gap_no_axis_shape w hg hn
  have hz := gap_zero_wave (sub_pos.mpr hg.2.2.1) hg.2.2.2.1 hm he
  intro t ht
  have hv := hz (show t-a ∈ Icc 0 (b-a) from
    ⟨sub_nonneg.mpr ht.1,sub_le_sub_right ht.2 a⟩)
  simpa only [show a+(t-a) = t by ring] using hv

theorem gap_no_axis_ends {a b d p : ℝ} (hg : Adjacent w a b)
    (hn : ∀ t ∈ Ioo a b, ¬ Axis t) (hm : GapMoment (b-a) (fun t => q w (a+t)) d p) :
    q w a = cA (b-a)*d + cB (b-a)*p ∧ q w b = -cL (b-a)*d - cJ (b-a)*p := by
  obtain ⟨u,v,he⟩ := gap_no_axis_shape w hg hn
  have hp := sub_pos.mpr hg.2.2.1
  have hr := gap_endpoints hp hg.2.2.2.1 hm (defects_congr hp.le he.symm (defects_wave _ u v))
  simpa only [add_zero, show a+(b-a) = b by ring, mul_zero, sub_zero, zero_div] using hr

/-- A horizontal teacher in a gap with no vertical interior teacher. -/
theorem gap_horizontal {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (hu : a ≤ π/2) (hv : b ≤ π/2)
    (hg : Adjacent w (-a) b) (hm : ZeroMoment (a+b) (fun t => q w (-a+t))) :
    q w (-a) = eL a b ∧ q w b = eR a b := by
  obtain ⟨u,v,he⟩ := gap_shape w hg
  rw [show b - -a = a+b by ring] at he
  have hh : a+b < π := by linarith [hg.2.2.2.1]
  have hw : EqOn (fun t => q w (-a+t))
      (fun t => ((u+cos a)*cos t + (v+sin a)*sin t) + |sin (a-t)|) (Icc 0 (a+b)) := by
    intro t ht
    have hk := cos_nonneg_of_mem_Icc (x := -a+t)
      ⟨by linarith [ht.1],by linarith [ht.2]⟩
    change q w (-a+t) = _
    rw [he t ht,abs_of_nonneg hk,show -a+t = -(a-t) by ring,cos_neg,sin_neg,abs_neg,cos_sub]
    ring
  simpa only [add_zero,show -a+(a+b) = b by ring] using gap_one_corner ha hb hh hm hw

/-- The selected axes in the mixed orientation are the negative vertical and positive horizontal. -/
theorem gap_mixed {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hg : Adjacent w (-(π/2)-a) b)
    (hm : ZeroMoment (π/2+a+b) (fun t => q w (-(π/2)-a+t))) :
    q w (-(π/2)-a) = eL a (π/2+b) + eL (π/2+a) b ∧
    q w b = eR a (π/2+b) + eR (π/2+a) b := by
  obtain ⟨u,v,he⟩ := gap_shape w hg
  rw [show b - (-(π/2)-a) = π/2+a+b by ring] at he
  have hh : π/2+a+b < π := by linarith [hg.2.2.2.1]
  have hw : EqOn (fun t => q w (-(π/2)-a+t))
      (fun t => (u*cos t + v*sin t) + |sin (a-t)| + |sin (π/2+a-t)|) (Icc 0 (π/2+a+b)) := by
    intro t ht
    have hk : |cos (-(π/2)-a+t)| = |sin (a-t)| := by
      rw [show -(π/2)-a+t = -(a-t)-π/2 by ring,cos_sub_pi_div_two,sin_neg,abs_neg]
    have hs : |sin (-(π/2)-a+t)| = |sin (π/2+a-t)| := by
      rw [show -(π/2)-a+t = -(π/2+a-t) by ring,sin_neg,abs_neg]
    change q w (-(π/2)-a+t) = _
    rw [he t ht,hk,hs]
    ring
  have hr := gap_two_corners (add_pos pi_div_two_pos ha) hb ha (add_pos pi_div_two_pos hb)
    (by ring) hh hm hw
  simpa only [add_zero,show -(π/2)-a+(π/2+a+b) = b by ring] using hr

end ReluTwoTeacher
