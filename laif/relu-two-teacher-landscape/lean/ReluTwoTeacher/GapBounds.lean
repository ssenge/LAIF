import ReluTwoTeacher.GapSwitch
import ReluTwoTeacher.GapShape
import ReluTwoTeacher.GapExterior

namespace ReluTwoTeacher

open Real Set MeasureTheory intervalIntegral

/-- Two independent cosine tests span all sine tests. -/
theorem GapMoment.zero {h : ℝ} {f : ℝ → ℝ} (hm : GapMoment h f 0 0)
    (hp : 0 < h) (hh : h < π) (hc : Continuous f) : ZeroMoment h f := by
  have hs := sin_pos_of_pos_of_lt_pi hp hh
  have hl : (∫ t in (0:ℝ)..h, f t * cos t) = 0 := by linarith only [hm.1]
  have hr : (∫ t in (0:ℝ)..h, f t * cos (h-t)) = 0 := by linarith only [hm.2]
  have hc' : Continuous (fun t => f t * cos (h-t)) := hc.fun_mul (by fun_prop)
  have hi := hc'.intervalIntegrable (μ := volume) 0 h
  have hj := (hc.fun_mul continuous_cos).intervalIntegrable (μ := volume) 0 h
  intro c
  have he (t : ℝ) : sin h * (f t * sin (t-c)) =
      cos c * (f t * cos (h-t)) - cos (h-c) * (f t * cos t) := by
    rw [sin_sub t c,cos_sub h t,cos_sub h c]
    ring
  refine (mul_eq_zero.mp (show sin h * (∫ t in (0:ℝ)..h, f t * sin (t-c)) = 0 from ?_)).resolve_left hs.ne'
  rw [← intervalIntegral.integral_const_mul]
  simp only [he]
  rw [intervalIntegral.integral_sub (hi.const_mul (cos c)) (hj.const_mul (cos (h-c))),
    intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul,hl,hr]
  ring

private lemma wave_system {h : ℝ} (hp : 0 < h) (hh : h < π) (d p : ℝ) :
    h * (cA h*d + cB h*p) + sin h * (-cL h*d - cJ h*p) = π*p ∧
    h * (-cL h*d - cJ h*p) + sin h * (cA h*d + cB h*p) =
      π * (cos h*p - sin h*d) := by
  have hd := (coeff_pos hp hh).1
  unfold cA cB cL cJ
  constructor <;> field_simp <;> unfold dl <;> ring

/-- The projections at the two ends of a sine-convex function are lower bounds.
Equality at either end implies equality at both. -/
theorem gap_bounds {h d p : ℝ} {f : ℝ → ℝ}
    (hp : 0 < h) (hh : h < π) (hc : Continuous f)
    (hv : SineConvex h f) (hm : GapMoment h f d p) :
    (f 0 = cA h*d + cB h*p ∧ f h = -cL h*d - cJ h*p) ∨
    (cA h*d + cB h*p < f 0 ∧ -cL h*d - cJ h*p < f h) := by
  let l := cA h*d + cB h*p
  let r := -cL h*d - cJ h*p
  let v := (l*cos h - r) / sin h
  let g := fun t => (-l)*cos t + v*sin t
  have hg : Continuous g := by unfold g; fun_prop
  have hg₀ : g 0 = -l := by simp [g]
  have hgh : g h = -r := by
    unfold g v
    rw [div_mul_cancel₀ _ (sin_pos_of_pos_of_lt_pi hp hh).ne']
    ring
  have hd : Defects h g 0 0 := defects_wave h (-l) v
  obtain ⟨hl,hr⟩ := hd
  unfold defect at hl
  rw [reflected_defect] at hr
  rw [hg₀,hgh] at hl hr
  have hs₁ : h*l + sin h*r = π*p := (wave_system hp hh d p).1
  have hs₂ : h*r + sin h*l = π * (cos h*p - sin h*d) := (wave_system hp hh d p).2
  have hm' : GapMoment h (fun t => f t + g t) 0 0 := by
    have ha (t z : ℝ) : (f t + g t) * z = f t*z + g t*z := add_mul _ _ _
    have hi (k : ℝ → ℝ) (hk : Continuous k) :
        (∫ t in (0:ℝ)..h, (f t + g t) * k t) =
        (∫ t in (0:ℝ)..h, f t*k t) + ∫ t in (0:ℝ)..h, g t*k t := by
      simp only [ha]
      exact intervalIntegral.integral_add ((hc.fun_mul hk).intervalIntegrable 0 h)
        ((hg.fun_mul hk).intervalIntegrable 0 h)
    constructor
    · rw [hi cos continuous_cos]
      linarith only [hl,hs₁,hm.1]
    · rw [hi (fun t => cos (h-t)) (by fun_prop)]
      linarith only [hr,hs₂,hm.2]
  have hc' : Continuous (fun t => f t + g t) := hc.add hg
  have hv' : SineConvex h (fun t => f t + g t) :=
    sineConvex_add hv (sineConvex_wave h (-l) v)
  change (f 0 = l ∧ f h = r) ∨ (l < f 0 ∧ r < f h)
  rcases zero_moment_endpoints hp hh hc' (hm'.zero hp hh hc') hv' with hz | ht
  · have h₀ : f 0 + g 0 = 0 := hz (left_mem_Icc.mpr hp.le)
    have h₁ : f h + g h = 0 := hz (right_mem_Icc.mpr hp.le)
    rw [hg₀] at h₀
    rw [hgh] at h₁
    left
    constructor <;> linarith only [h₀,h₁]
  · change 0 < f 0 + g 0 ∧ 0 < f h + g h at ht
    rw [hg₀,hgh] at ht
    right
    constructor <;> linarith only [ht.1,ht.2]

theorem switch_endpoints {m : ℕ} (w : Fin m → ℝ × ℝ) (hc : Critical w)
    {a b : ℝ} (ha : Occupied w a) (hb : Occupied w b) (hg : Adjacent w a (b+π)) :
    cA (b+π-a) * (dx w*cos a + dy w*sin a) +
      cB (b+π-a) * (-dx w*sin a + dy w*cos a) ≤ q w a ∧
    -cL (b+π-a) * (dx w*cos a + dy w*sin a) -
      cJ (b+π-a) * (-dx w*sin a + dy w*cos a) ≤ q w b := by
  have hcont : Continuous (fun t => q w (a+t)) :=
    (q_continuous w).comp (show Continuous (fun t : ℝ => a+t) by fun_prop)
  have he := gap_bounds (sub_pos.mpr hg.2.2.1) hg.2.2.2.1 hcont
    (gap_convex w hg) (switch_moment w hc ha hb)
  simp only [add_zero,show a+(b+π-a) = b+π by ring,q_period] at he
  rcases he with he | he
  · exact ⟨he.1.ge,he.2.ge⟩
  · exact ⟨he.1.le,he.2.le⟩

end ReluTwoTeacher
