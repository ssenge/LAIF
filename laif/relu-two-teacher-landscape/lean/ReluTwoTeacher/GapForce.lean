import ReluTwoTeacher.Angular
import ReluTwoTeacher.GapLines
import ReluTwoTeacher.GapIntegral

namespace ReluTwoTeacher

open Real Set MeasureTheory intervalIntegral

variable {m : ℕ} (w : Fin m → ℝ × ℝ)

theorem force_tests (a b c : ℝ) :
    (∫ t in a..b, q w t * sin (t-c)) =
      -π * ((force₁ w (cos b,sin b) - force₁ w (cos a,sin a))*cos c +
        (force₂ w (cos b,sin b) - force₂ w (cos a,sin a))*sin c) := by
  let F := fun t => -π * (force₁ w (cos t,sin t) * cos c + force₂ w (cos t,sin t) * sin c)
  have hd (t : ℝ) : HasDerivAt F (q w t * sin (t-c)) t := by
    have hu := (hasDerivAt_force₁ w t).mul_const (cos c)
    have hv := (hasDerivAt_force₂ w t).mul_const (sin c)
    unfold F
    convert (hu.fun_add hv).const_mul (-π) using 1
    rw [sin_sub]
    have hn := pi_pos.ne'
    field_simp
    <;> ring
  have hc : Continuous (fun t => q w t * sin (t-c)) :=
    (q_continuous w).fun_mul (by fun_prop)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hd t)
    (hc.intervalIntegrable a b)]
  unfold F
  ring

theorem occupied_force (hc : Critical w) {a : ℝ} (ha : Occupied w a) :
    force₁ w (cos a,sin a) = 0 ∧ force₂ w (cos a,sin a) = 0 := by
  obtain ⟨i,r,hr,he⟩ := ha
  have hi : w i ≠ 0 := by
    intro hz
    have hx : r*cos a = 0 := congrArg Prod.fst (he.symm.trans hz)
    have hy : r*sin a = 0 := congrArg Prod.snd (he.symm.trans hz)
    have hs := sin_sq_add_cos_sq a
    rw [(mul_eq_zero.mp hx).resolve_left hr.ne', (mul_eq_zero.mp hy).resolve_left hr.ne'] at hs
    norm_num at hs
  have hf := hc.1 i hi
  have he' : w i = r • (cos a,sin a) := he
  rw [he', force₁_smul w r hr, force₂_smul w r hr] at hf
  exact hf

theorem balanced_force (hc : Critical w) (hd : Balanced w) {a : ℝ} (ha : RowLine w a) :
    force₁ w (cos a,sin a) = 0 ∧ force₂ w (cos a,sin a) = 0 := by
  rcases ha with h | h
  · exact occupied_force w hc h
  · obtain ⟨h₁,h₂⟩ := occupied_force w hc h
    have hx := force₁_add_pi w a
    have hy := force₂_add_pi w a
    rw [hd.1,h₁] at hx
    rw [hd.2,h₂] at hy
    constructor <;> linarith only [hx,hy]

theorem local_test (a h c : ℝ) :
    (∫ t in (0:ℝ)..h, q w (a+t) * sin (t-c)) =
      -π * ((force₁ w (cos (a+h),sin (a+h)) - force₁ w (cos a,sin a))*cos (a+c) +
        (force₂ w (cos (a+h),sin (a+h)) - force₂ w (cos a,sin a))*sin (a+c)) := by
  rw [← force_tests w a (a+h) (a+c)]
  have hi := intervalIntegral.integral_comp_add_left (a := 0) (b := h)
    (fun t => q w t * sin (t-(a+c))) a
  simpa only [add_zero, add_sub_add_left_eq_sub] using hi

theorem equal_force_moment {a b : ℝ}
    (h₁ : force₁ w (cos b,sin b) = force₁ w (cos a,sin a))
    (h₂ : force₂ w (cos b,sin b) = force₂ w (cos a,sin a)) :
    ZeroMoment (b-a) (fun t => q w (a+t)) := by
  intro c
  rw [local_test w a (b-a) c, show a+(b-a) = b by ring, h₁, h₂]
  ring

theorem balanced_moment (hc : Critical w) (hd : Balanced w)
    {a b : ℝ} (ha : RowLine w a) (hb : RowLine w b) :
    ZeroMoment (b-a) (fun t => q w (a+t)) := by
  obtain ⟨ha₁,ha₂⟩ := balanced_force w hc hd ha
  obtain ⟨hb₁,hb₂⟩ := balanced_force w hc hd hb
  exact equal_force_moment w (hb₁.trans ha₁.symm) (hb₂.trans ha₂.symm)

theorem sector_bound {a : ℝ} (ha : -(π/2) ≤ a) (hb : a ≤ 0) :
    q w a ≤ -dx w * sin a + dy w * cos a := by
  have hs : sin a ≤ 0 := by
    have he := sin_nonneg_of_nonneg_of_le_pi (neg_nonneg.mpr hb) (by linarith [pi_pos])
    rw [sin_neg] at he
    linarith
  have hk := cos_nonneg_of_mem_Icc (x := a) ⟨ha,by linarith [pi_pos]⟩
  have he : (∑ i, (w i).1) * (-sin a) + (∑ i, (w i).2) * cos a ≤
      ∑ i, |-(w i).1 * sin a + (w i).2 * cos a| := by
    rw [Finset.sum_mul, Finset.sum_mul, ← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro i _
    rw [mul_neg, neg_mul]
    exact le_abs_self _
  unfold q dx dy
  rw [abs_of_nonneg hk, abs_of_nonpos hs]
  linarith only [he]

end ReluTwoTeacher
