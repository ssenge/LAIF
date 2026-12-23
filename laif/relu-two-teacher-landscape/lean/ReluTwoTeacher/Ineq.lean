import Mathlib

namespace ReluTwoTeacher

open Real

noncomputable def dl (h : ℝ) : ℝ := h ^ 2 - sin h ^ 2
noncomputable def cA (h : ℝ) : ℝ := π / dl h * sin h ^ 2
noncomputable def cB (h : ℝ) : ℝ := π / dl h * (h - sin h * cos h)
noncomputable def cL (h : ℝ) : ℝ := π / dl h * (h * sin h)
noncomputable def cJ (h : ℝ) : ℝ := π / dl h * (sin h - h * cos h)
/-- sum and right-minus-left difference of the projection errors at the ends of a gap -/
noncomputable def eS (a b : ℝ) : ℝ := 2 * ((a+b) * sin ((a+b)/2) * cos ((a-b)/2) - (a-b) * sin ((a-b)/2) * cos ((a+b)/2)) / (a + b + sin (a+b))
noncomputable def eD (a b : ℝ) : ℝ := 2 * ((a-b) * cos ((a-b)/2) * sin ((a+b)/2) - (a+b) * cos ((a+b)/2) * sin ((a-b)/2)) / (a + b - sin (a+b))
noncomputable def eR (a b : ℝ) : ℝ := (eS a b + eD a b) / 2
noncomputable def eL (a b : ℝ) : ℝ := (eS a b - eD a b) / 2

private lemma gap_pos {x : ℝ} (hx : 0 < x) (hu : x ≤ π) : 0 < dl x := by
  have hs := sin_nonneg_of_nonneg_of_le_pi hx.le hu
  unfold dl
  rw [sq_sub_sq]
  exact mul_pos (by positivity) (sub_pos.mpr (sin_lt hx))

private lemma gap_J {x : ℝ} (hx : 0 < x) (hu : x < π) : 0 < sin x - x * cos x := by
  rcases lt_or_ge x (π/2) with h|h
  · have ht := lt_tan hx h
    rw [tan_eq_sin_div_cos, lt_div_iff₀ (cos_pos_of_mem_Ioo (x := x) ⟨by linarith,h⟩)] at ht
    exact sub_pos.mpr ht
  · have hc := cos_le_cos_of_nonneg_of_le_pi pi_div_two_pos.le hu.le h
    rw [cos_pi_div_two] at hc
    exact sub_pos.mpr ((mul_nonpos_of_nonneg_of_nonpos hx.le hc).trans_lt
      (sin_pos_of_pos_of_lt_pi hx hu))

theorem coeff_pos {h : ℝ} (h0 : 0 < h) (h1 : h < π) : 0 < dl h ∧ 0 < cA h ∧ 1 < cB h ∧ 0 < cL h ∧ 0 < cJ h := by
  have hd := gap_pos h0 h1.le
  have hs := sin_pos_of_pos_of_lt_pi h0 h1
  have hj := gap_J h0 h1
  refine ⟨hd, ?_, ?_, ?_, ?_⟩
  · unfold cA
    positivity
  · unfold cB
    rw [div_mul_eq_mul_div, lt_div_iff₀ hd]
    have hk : 0 < h - sin h * cos h := by
      nlinarith [sin_lt h0, mul_le_mul_of_nonneg_left (cos_le_one h) hs.le]
    unfold dl
    nlinarith only [mul_pos (sub_pos.mpr h1) hk, mul_pos hs hj]
  · unfold cL
    positivity
  · unfold cJ
    positivity

theorem coeff_two {h : ℝ} (h0 : 0 < h) (h1 : h < π) : 0 < (cB h - 1) * cL h - cA h * cJ h := by
  have hd := gap_pos h0 h1.le
  have hs := sin_pos_of_pos_of_lt_pi h0 h1
  have hp := sub_pos.mpr h1
  calc
    0 < π * (π-h) * sin h / dl h := by positivity
    _ = _ := by
      unfold cB cL cA cJ
      field_simp
      <;> unfold dl
      <;> ring

theorem coeff_three {h : ℝ} (h0 : 0 < h) (h1 : h ≤ π / 2) : 1 < cJ h := by
  let f := fun x => π * (sin x - x*cos x) - (x^2 - sin x^2)
  have hm : StrictMonoOn f (Set.Icc 0 (π/2)) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc _ _) ?_ ?_
    · unfold f
      fun_prop
    intro x hx
    rw [interior_Icc] at hx
    obtain ⟨hx,hu⟩ := hx
    have hs := sin_pos_of_pos_of_lt_pi hx (by linarith)
    have hc := cos_pos_of_mem_Ioo (x := x) ⟨by linarith,hu⟩
    have hj := gap_J hx (by linarith)
    have he : x - sin x * cos x ≤ x * sin x := by
      have hk : 1 - sin x ≤ cos x ^ 2 := by
        nlinarith [sin_sq_add_cos_sq x, sin_le_one x]
      nlinarith only [mul_le_mul_of_nonneg_left hk hx.le, mul_pos hj hc]
    have hd : HasDerivAt f (π*x*sin x - 2*(x - sin x*cos x)) x := by
      unfold f
      convert (((hasDerivAt_sin x).fun_sub ((hasDerivAt_id' x).fun_mul
        (hasDerivAt_cos x))).const_mul π).fun_sub
        (((hasDerivAt_id' x).fun_pow 2).fun_sub ((hasDerivAt_sin x).fun_pow 2)) using 1
      <;> norm_num <;> ring
    rw [hd.deriv]
    nlinarith only [he, mul_pos (show 0 < π-2 by linarith [pi_gt_three]) (mul_pos hx hs)]
  have he := hm (show (0:ℝ) ∈ Set.Icc 0 (π/2) from ⟨le_rfl, pi_div_two_pos.le⟩) ⟨h0.le,h1⟩ h0
  unfold cJ
  rw [div_mul_eq_mul_div, lt_div_iff₀ (gap_pos h0 (by linarith)), one_mul]
  simpa [f,dl,sub_pos] using he

private lemma gap_chord {x y : ℝ} (hx : 0 < x) (hxy : x < y) (hy : y ≤ π) :
    x * sin y < y * sin x := by
  have hp := hx.trans hxy
  have h := strictConcaveOn_sin_Icc.2 ⟨le_rfl,pi_pos.le⟩ ⟨hp.le,hy⟩ hp.ne
    (sub_pos.mpr ((div_lt_one hp).mpr hxy)) (div_pos hx hp)
    (sub_add_cancel 1 (x/y))
  simp only [smul_eq_mul, mul_zero, zero_add, sin_zero, div_mul_cancel₀ _ hp.ne'] at h
  rw [div_mul_eq_mul_div, div_lt_iff₀ hp] at h
  exact h.trans_eq (mul_comm _ _)

private lemma error_forms (a b : ℝ) :
    eS a b = 2 * (a*sin b + b*sin a) / (a+b+sin (a+b)) ∧
    eD a b = 2 * (a*sin b - b*sin a) / (a+b-sin (a+b)) := by
  have ha := sin_add ((a+b)/2) ((a-b)/2)
  have hb := sin_sub ((a+b)/2) ((a-b)/2)
  rw [show (a+b)/2+(a-b)/2 = a by ring] at ha
  rw [show (a+b)/2-(a-b)/2 = b by ring] at hb
  unfold eS eD
  constructor <;> rw [ha,hb] <;> ring

theorem eD_pos {a b : ℝ} (hb : 0 < b) (hab : b < a) (h : a + b < π) : 0 < eD a b := by
  rw [(error_forms a b).2]
  exact div_pos (mul_pos two_pos (sub_pos.mpr (gap_chord hb hab (by linarith))))
    (sub_pos.mpr (sin_lt (by linarith)))

theorem eD_neg {a b : ℝ} (ha : 0 < a) (hab : a < b) (h : a + b < π) : eD a b < 0 := by
  rw [(error_forms a b).2]
  exact div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg two_pos
    (sub_neg.mpr (gap_chord ha hab (by linarith)))) (sub_pos.mpr (sin_lt (by linarith)))

private lemma reflect_error (a b : ℝ) : eL a b = eR b a := by
  unfold eL eR
  rw [(error_forms a b).1, (error_forms a b).2, (error_forms b a).1,
    (error_forms b a).2, add_comm b a]
  ring

private noncomputable def numR (a b : ℝ) :=
  a*(a+b)*sin b - b*sin a*sin (a+b)

private lemma error_ratio {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (h : a + b ≤ π) :
    eR a b = 2 * numR a b / dl (a+b) := by
  have hp := add_pos ha hb
  have hs := sin_nonneg_of_nonneg_of_le_pi hp.le h
  have hm := sub_pos.mpr (sin_lt hp)
  have hk := add_pos_of_pos_of_nonneg hp hs
  unfold eR numR dl
  rw [(error_forms a b).1, (error_forms a b).2, sq_sub_sq]
  field_simp
  <;> ring

private lemma num_pos {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (h : a + b < π) :
    0 < numR a b := by
  have hc := gap_chord hb (show b < a+b by linarith) h.le
  have hs := sin_pos_of_pos_of_lt_pi (add_pos ha hb) h
  unfold numR
  nlinarith only [mul_lt_mul_of_pos_left hc ha,
    mul_lt_mul_of_pos_right (sin_lt ha) (mul_pos hb hs)]

theorem eR_pos {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (h : a + b < π) : 0 < eR a b := by
  rw [error_ratio ha hb h.le]
  exact div_pos (mul_pos two_pos (num_pos ha hb h)) (gap_pos (add_pos ha hb) h.le)

theorem eL_pos {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (h : a + b < π) : 0 < eL a b := by
  rw [reflect_error]
  exact eR_pos hb ha (by linarith)

private lemma num_deriv (a b : ℝ) :
    HasDerivAt (fun x => numR x b) (2 * (a*sin b - b*sin a*cos (a+b))) a := by
  have ht := sin_sub (a+b) a
  rw [add_sub_cancel_left] at ht
  have hi := hasDerivAt_id' a
  have hs := (hi.add_const b).sin
  unfold numR
  convert ((hi.fun_mul (hi.add_const b)).mul_const (sin b)).fun_sub
    (((hasDerivAt_sin a).const_mul b).fun_mul hs) using 1
  <;> rw [ht]
  <;> ring

private lemma ratio_deriv {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (h : a+b < π) :
    0 < deriv (fun x => numR x b / dl (x+b)) a := by
  have hi := (hasDerivAt_id' a).add_const b
  have hd : HasDerivAt (fun x => dl (x+b)) (2*((a+b)-sin (a+b)*cos (a+b))) a := by
    unfold dl
    convert (hi.fun_pow 2).fun_sub (hi.sin.fun_pow 2) using 1 <;> norm_num <;> ring
  have hp := gap_pos (add_pos ha hb) h.le
  rw [((num_deriv a b).fun_div hd hp.ne').deriv]
  refine div_pos ?_ (pow_pos hp _)
  have he : 2 * (a*sin b - b*sin a*cos (a+b)) * dl (a+b) -
      numR a b * (2*((a+b)-sin (a+b)*cos (a+b))) =
      2 * (sin (a+b) - (a+b)*cos (a+b)) * numR b a := by
    unfold dl numR
    rw [add_comm b a]
    ring
  rw [he]
  exact mul_pos (mul_pos two_pos (gap_J (add_pos ha hb) h)) (num_pos hb ha (by linarith))

private lemma extend_right {a b c : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hac : a ≤ c) (h : c+b ≤ π) : eR a b ≤ eR c b := by
  let f := fun x => numR x b / dl (x+b)
  have hm : StrictMonoOn f (Set.Icc a c) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc _ _)
    · refine ContinuousOn.div (f := fun x => numR x b) (g := fun x => dl (x+b)) ?_ ?_ ?_
      · unfold numR
        fun_prop
      · unfold dl
        fun_prop
      · intro x hx
        obtain ⟨hl,hu⟩ := hx
        exact (gap_pos (x := x+b) (by linarith) (by linarith)).ne'
    · intro x hx
      rw [interior_Icc] at hx
      obtain ⟨hl,hu⟩ := hx
      exact ratio_deriv (by linarith) hb (by linarith)
  rw [error_ratio ha hb (by linarith), error_ratio (ha.trans_le hac) hb h,
    mul_div_assoc, mul_div_assoc]
  exact mul_le_mul_of_nonneg_left (hm.monotoneOn ⟨le_rfl,hac⟩ ⟨hac,le_rfl⟩ hac) two_pos.le

theorem eR_le {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (h : a + b < π) : eR a b ≤ 2 * (1 - b / π) * sin b := by
  refine (extend_right (c := π-b) ha hb (by linarith) (by linarith)).trans_eq ?_
  rw [error_ratio (a := π-b) (by linarith) hb (by linarith)]
  unfold numR dl
  rw [sub_add_cancel, sin_pi, zero_pow (by decide : (2:ℕ) ≠ 0), sub_zero]
  field_simp
  <;> ring

theorem eL_le {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (h : a + b < π) : eL a b ≤ 2 * (1 - a / π) * sin a := by
  rw [reflect_error]
  exact eR_le hb ha (by linarith)

private lemma short_gap_bound {x : ℝ} (hx : 0 < x) (hu : x < π) :
    x^2 * sin x / 3 ≤ sin x - x*cos x := by
  let f := fun t => sin t - t*cos t - t^2*sin t/3
  have hm : StrictMonoOn f (Set.Icc 0 π) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc _ _) ?_ ?_
    · unfold f
      fun_prop
    intro t ht
    rw [interior_Icc] at ht
    have hi := hasDerivAt_id' t
    have hd : HasDerivAt f (t * (sin t - t*cos t) / 3) t := by
      unfold f
      convert ((hasDerivAt_sin t).fun_sub (hi.fun_mul (hasDerivAt_cos t))).fun_sub
        (((hi.fun_pow 2).fun_mul (hasDerivAt_sin t)).div_const 3) using 1
      <;> norm_num <;> ring
    rw [hd.deriv]
    exact div_pos (mul_pos ht.1 (gap_J ht.1 ht.2)) (by norm_num)
  have he := hm ⟨le_rfl,pi_pos.le⟩ ⟨hx.le,hu.le⟩ hx
  simpa [f,sub_nonneg] using he.le

theorem eR_lt_cos {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (h : a + b ≤ π / 2) : eR a b < cos b := by
  let x := π/2-b
  have hx : 0 < x := by unfold x; linarith
  have hu : x < π := by unfold x; linarith
  have he : x+b = π/2 := by unfold x; ring
  have hs := sin_pos_of_pos_of_lt_pi hx hu
  refine (extend_right (c := x) ha hb (by linarith) (by linarith)).trans_lt ?_
  rw [error_ratio hx hb (by linarith), div_lt_iff₀ (gap_pos (add_pos hx hb) (by linarith))]
  have hsin : sin b = cos x := by unfold x; rw [cos_pi_div_two_sub]
  have hcos : cos b = sin x := by unfold x; rw [sin_pi_div_two_sub]
  unfold numR dl
  rw [he, sin_pi_div_two, hsin, hcos, show b = π/2 - x by linarith]
  have hq : 2 * (x - (π/2)*x^2/3) < (π/2)^2 - 1 := by
    nlinarith only [sq_nonneg (x-1), mul_pos (sub_pos.mpr pi_gt_three) (pow_pos hx 2),
      pow_lt_pow_left₀ pi_gt_three (by norm_num) (by decide : (2:ℕ) ≠ 0)]
  nlinarith only [mul_le_mul_of_nonneg_left (short_gap_bound hx hu) pi_pos.le,
    mul_lt_mul_of_pos_right hq hs]

theorem ineq_eight {c l : ℝ} (h1 : l / 2 < c) (h2 : c ≤ l) (h3 : l < π / 2) (h4 : 0 < l) : 1 / (π + l) - cos l / sin l < 1 / c - cos c / sin c := by
  have hc : 0 < c := by linarith
  have hs := sin_pos_of_pos_of_lt_pi hc (by linarith)
  have ht := lt_tan (show 0 < π/2-l by linarith) (by linarith)
  rw [tan_eq_sin_div_cos, sin_pi_div_two_sub, cos_pi_div_two_sub] at ht
  have hr : 1 / (π+l) < l/6 + (π/2-l) := by
    rw [div_lt_iff₀ (by positivity : 0 < π+l)]
    nlinarith only [mul_nonneg (show 0 ≤ π/2-l by linarith)
      (show 0 ≤ 9*π+10*l by positivity), pi_gt_three, sq_nonneg (π-3)]
  have he : c/3 ≤ 1/c - cos c/sin c := by
    field_simp
    <;> linarith only [short_gap_bound hc (by linarith)]
  linarith

theorem ineq_nine {c : ℝ} (h0 : 0 ≤ c) (h1 : c < π / 3) : (c - sin c * cos c + 2 * sin c ^ 2) / π ≤ sin (2 * c) := by
  rcases h0.eq_or_lt with rfl|hc
  · simp
  have hs := sin_pos_of_pos_of_lt_pi hc (by linarith)
  have ht := sin_pos_of_pos_of_lt_pi (show 0 < 2*c by positivity) (by linarith)
  have hu := gap_chord (show 0 < 2*c by positivity)
    (show 2*c < π - π/3 by linarith) (by linarith)
  rw [sin_pi_sub, sin_pi_div_three] at hu
  have hr : (8:ℝ)/5 < √3 := by
    nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3), Real.sqrt_nonneg (3:ℝ)]
  have he : c ≤ 5/12 * π * sin (2*c) := by
    nlinarith only [hu, mul_lt_mul_of_pos_left hr hc]
  have hk := cos_le_cos_of_nonneg_of_le_pi h0 (by linarith : π/3 ≤ π) h1.le
  rw [cos_pi_div_three] at hk
  have hl : sin c ≤ 2*cos c := by linarith [sin_le_one c]
  rw [div_le_iff₀ pi_pos]
  nlinarith only [he, mul_le_mul_of_nonneg_left hl hs.le,
    mul_lt_mul_of_pos_right pi_gt_three ht, sin_two_mul c, ht]

private lemma tangent_bound {x : ℝ} (hx : 0 ≤ x) (hu : x < π/4) :
    π/4 * tan x ≤ x := by
  rcases hx.eq_or_lt with rfl|hp
  · simp
  have he := gap_chord (show 0 < π/4-x by linarith)
    (show π/4-x < π/4+x by linarith) (by linarith)
  rw [sin_add, sin_sub, ← show sin (π/4) = cos (π/4) by
    rw [sin_pi_div_four,cos_pi_div_four]] at he
  have hs := sin_pos_of_pos_of_lt_pi (show 0 < π/4 by positivity) (by linarith)
  rw [tan_eq_sin_div_cos, ← mul_div_assoc, div_le_iff₀
    (cos_pos_of_mem_Ioo (x := x) ⟨by linarith, by linarith⟩)]
  refine le_of_mul_le_mul_left ?_ hs
  linarith only [he]

set_option maxHeartbeats 600000 in
private lemma impossible_pair {h l s d t u : ℝ}
    (hl : 0 < l) (hlp : l < π/2) (hh : h+l = π)
    (hs : 0 < s) (hsl : s < l) (hsu : s ≤ 1) (hu : l/2 < u)
    (hd : l-h < 2*d)
    (htn : d ≤ 0 → t ≤ 0 ∧ π/2*t ≥ d)
    (htp : 0 < d → d/2 < t)
    (hS : (h-(d*t+π/2)*u)*(π+l+s) = (1+t)*π*(h+s))
    (hD : (d-π/2*t)*(π+l-s) = u*(π*(h-s)+t*(h*(l-s)+π*s))) :
    False := by
  have hp : π/2 < h := by linarith
  have hh0 : 0 < h := by linarith
  have hup : 0 < u := by linarith
  have hm : 0 < π+l-s := by linarith
  have hk : 0 < h*(l-s)+π*s :=
    add_pos (mul_pos hh0 (sub_pos.mpr hsl)) (mul_pos pi_pos hs)
  rcases le_or_gt d 0 with hn|hn
  · obtain ⟨ht,hdn⟩ := htn hn
    have hc : h*(l-s)+π*s ≤ π*l := by
      nlinarith only [mul_nonneg (show 0 ≤ π-h by linarith) (sub_nonneg.mpr hsl.le)]
    have hb : 0 < π*(h-s)+t*(h*(l-s)+π*s) := by
      have hb₁ : 0 < h-l+π*t := by linarith
      have hb₂ := mul_pos hl hb₁
      have hb₃ := mul_pos (show 0 < π-l by linarith) (show 0 < h-l by linarith)
      linarith only [hb₂, hb₃, mul_pos pi_pos (sub_pos.mpr hsl),
        mul_le_mul_of_nonpos_left hc ht]
    have hn' := mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hdn) hm.le
    rw [hD] at hn'
    exact (mul_pos hup hb).not_ge hn'
  · have hdt := htp hn
    have ht : 0 < t := by linarith
    have ht' : t * π < l := by
      have he : (1+t)*π*(h+s) < h*(π+l+s) := by
        rw [← hS]
        exact mul_lt_mul_of_pos_right (sub_lt_self _ (by positivity)) (by positivity)
      refine lt_of_mul_lt_mul_right ?_ (show 0 ≤ h+s by positivity)
      linarith only [he, congrArg (fun z => z*s) hh, mul_pos hl hs]
    have hb : d-π/2*t < l/6 := by
      nlinarith only [hdt, ht', mul_pos (sub_pos.mpr pi_gt_three) ht]
    have hleft : (d-π/2*t)*(π+l-s) < l*π/4 := by
      have hx := mul_lt_mul_of_pos_right hb hm
      linarith only [hx, mul_pos hl (show 0 < 3*π/2-(π+l-s) by linarith)]
    have hr : π/2 < π*(h-s)+t*(h*(l-s)+π*s) := by
      linarith only [mul_pos pi_pos (show 0 < h-s-1/2 by linarith [pi_gt_three]),
        mul_pos ht hk]
    have hr' := mul_lt_mul_of_pos_left hr hup
    linarith only [hr', mul_lt_mul_of_pos_right hu pi_pos, hleft, hD]

set_option maxHeartbeats 600000 in
theorem two_directions {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (hab : a + b < π / 2)
    (hS : ((π/2 + a + b) - ((a-b) * tan ((a-b)/2) + π/2) * (cos ((π/2+a+b)/2) / sin ((π/2+a+b)/2))) / ((π/2+a+b) + sin (π/2+a+b)) = (1 + tan ((a-b)/2)) / (1 + ((π/2-a-b) + sin (π/2-a-b)) / π))
    (hD : ((a-b) - π/2 * tan ((a-b)/2) - (π/2+a+b) * tan ((a-b)/2) * (cos ((π/2+a+b)/2) / sin ((π/2+a+b)/2))) / ((π/2+a+b) - sin (π/2+a+b)) = (cos ((π/2+a+b)/2) / sin ((π/2+a+b)/2)) * (1 - tan ((a-b)/2)) / (1 + ((π/2-a-b) - sin (π/2-a-b)) / π)) : False := by
  let h := π/2+a+b
  let l := π/2-a-b
  let d := a-b
  let t := tan (d/2)
  let u := cos (h/2)/sin (h/2)
  have hl : 0 < l := by unfold l; linarith
  have hlp : l < π/2 := by unfold l; linarith
  have hh : h+l = π := by unfold h l; ring
  have hp : 0 < h := by linarith
  have hs := sin_pos_of_pos_of_lt_pi hl (by linarith)
  have he : sin h = sin l := by rw [show h = π-l by linarith, sin_pi_sub]
  have hu : l/2 < u := by
    have ht := lt_tan (show 0 < l/2 by positivity) (by linarith)
    rw [tan_eq_sin_div_cos, show l/2 = π/2-h/2 by linarith, sin_pi_div_two_sub,
      cos_pi_div_two_sub] at ht
    unfold u
    linarith
  have hd : l-h < 2*d := by unfold l h d; linarith
  have hd' : d < π/2 := by unfold d; linarith
  refine impossible_pair (d := d) (t := t) hl hlp hh hs (sin_lt hl) (sin_le_one l) hu hd
    ?_ ?_ ?_ ?_
  · intro hn
    have ht := tangent_bound (x := -(d/2)) (by linarith) (by linarith)
    rw [tan_neg] at ht
    exact ⟨tan_nonpos_of_nonpos_of_neg_pi_div_two_le (by linarith) (by linarith),
      by unfold t; linarith⟩
  · intro hn
    exact lt_tan (by linarith) (by linarith)
  · change (h-(d*t+π/2)*u)/(h+sin h) = (1+t)/(1+(l+sin l)/π) at hS
    rw [he, div_eq_div_iff (show h+sin l ≠ 0 by positivity)
      (show 1+(l+sin l)/π ≠ 0 by positivity)] at hS
    field_simp at hS
    linarith only [hS]
  · change (d-π/2*t-h*t*u)/(h-sin h) = u*(1-t)/(1+(l-sin l)/π) at hD
    have hd₁ : 0 < h - sin l := by linarith [sin_lt hl]
    have hd₂ := sub_pos.mpr (sin_lt hl)
    rw [he, div_eq_div_iff hd₁.ne' (show 1+(l-sin l)/π ≠ 0 by positivity)] at hD
    field_simp at hD
    linarith only [hD]

end ReluTwoTeacher

#print axioms ReluTwoTeacher.coeff_pos
#print axioms ReluTwoTeacher.coeff_two
#print axioms ReluTwoTeacher.coeff_three
#print axioms ReluTwoTeacher.eD_pos
#print axioms ReluTwoTeacher.eD_neg
#print axioms ReluTwoTeacher.eR_pos
#print axioms ReluTwoTeacher.eL_pos
#print axioms ReluTwoTeacher.eR_le
#print axioms ReluTwoTeacher.eL_le
#print axioms ReluTwoTeacher.eR_lt_cos
#print axioms ReluTwoTeacher.ineq_eight
#print axioms ReluTwoTeacher.ineq_nine
#print axioms ReluTwoTeacher.two_directions
