import ReluTwoTeacher.GapBalanced
import ReluTwoTeacher.GapBounds
import ReluTwoTeacher.GapTeachers

namespace ReluTwoTeacher
open Real Set MeasureTheory intervalIntegral

variable {m : ℕ} (w : Fin m → ℝ × ℝ)

private lemma fan_line {a b t : ℝ} (hf : Fan w a b) (ht : RowLine w t) :
    ∃ y ∈ Icc a b, Occupied w y ∧ sin (y-t) = 0 := by
  obtain ⟨i,hi,hz⟩ := (rowLine_iff w t).mp ht
  obtain ⟨y,hy,r,hr,he⟩ := hf.2.2.2.2 i hi
  refine ⟨y,hy,⟨i,r,hr,he⟩,?_⟩
  rw [he] at hz
  change -(r*cos y)*sin t + r*sin y*cos t = 0 at hz
  apply (mul_eq_zero.mp (show r * sin (y-t) = 0 from ?_)).resolve_left hr.ne'
  rw [sin_sub]
  linarith only [hz]

private lemma outer_gap {a b : ℝ} (hf : Fan w a b) : Adjacent w b (a+π) := by
  refine ⟨Or.inl hf.2.2.2.1,(rowLine_period w a).mpr (Or.inl hf.2.2.1),
    by linarith [hf.2.1],by linarith [hf.1],?_⟩
  rintro t ⟨hl,hu⟩ ht
  obtain ⟨y,⟨hy,hy'⟩,_,hz⟩ := fan_line w hf ht
  exact (sin_neg_of_neg_of_neg_pi_lt (x := y-t) (by linarith) (by linarith)).ne hz

private lemma inner_zero {a b : ℝ} (hc : Critical w) (hf : Fan w a b)
    {x y : ℝ} (hx : RowLine w x) (hy : RowLine w y) (ha : a ≤ x) (hb : y ≤ b)
    (h : x < y) : ZeroMoment (y-x) (fun t => q w (x+t)) := by
  have aux (t : ℝ) (ht : RowLine w t) (hl : a ≤ t) (hu : t ≤ b) : Occupied w t := by
    obtain ⟨z,⟨hz,hz'⟩,ho,he⟩ := fan_line w hf ht
    have eq := sub_eq_zero.mp ((sin_eq_zero_iff_of_lt_of_lt
      (x := z-t) (by linarith [hf.2.1]) (by linarith [hf.2.1])).mp he)
    exact eq ▸ ho
  obtain ⟨h₁,h₂⟩ := occupied_force w hc (aux x hx ha (h.le.trans hb))
  obtain ⟨h₃,h₄⟩ := occupied_force w hc (aux y hy (ha.trans h.le) hb)
  exact equal_force_moment w (h₃.trans h₁.symm) (h₄.trans h₂.symm)

private lemma outer_zero (hc : Critical w) {a b : ℝ} (hf : Fan w a b)
    (ha : q w a = 0) (hb : q w b = 0) : Balanced w := by
  have hg := outer_gap w hf
  have hh := hg.2.2.2.1
  have hp := hg.2.2.1
  have hn : ∀ t ∈ Icc b (a+π), q w t ≤ 0 := by
    rintro t ⟨ht,hu⟩
    rcases ht.eq_or_lt with rfl|ht
    · exact hb.le
    rcases hu.eq_or_lt with rfl|hu
    · rw [q_period,ha]
    have he := gap_convex w hg 0 (t-b) (a+π-b) le_rfl (by linarith) (by linarith) le_rfl
    simp only [add_zero,show b+(t-b) = t by ring,show b+(a+π-b) = a+π by ring,sub_zero,q_period,ha,hb,zero_mul,zero_add] at he
    exact nonpos_of_mul_nonpos_left he (sin_pos_of_pos_of_lt_pi (sub_pos.mpr hp) hh)
  have he := switch_energy w hc hf.2.2.2.1 hf.2.2.1
  have hi : 0 ≤ ∫ t in b..(a+π), -(q w t * (-dx w*sin t + dy w*cos t)) := by
    apply intervalIntegral.integral_nonneg hp.le
    intro t ht
    have hF : 0 ≤ teacher (-sin t) (cos t) :=
      add_nonneg (le_max_right (-sin t) 0) (le_max_right (cos t) 0)
    exact neg_nonneg.mpr (mul_nonpos_of_nonpos_of_nonneg (hn t ht)
      (by linarith only [hn t ht,hF,exterior_value w hf ht]))
  rw [intervalIntegral.integral_neg,he,neg_nonneg] at hi
  have hs := nonpos_of_mul_nonpos_right hi pi_div_two_pos
  have hx : dx w = 0 := sq_eq_zero_iff.mp
    (by linarith only [hs,sq_nonneg (dx w),sq_nonneg (dy w)])
  have hy : dy w = 0 := sq_eq_zero_iff.mp
    (by linarith only [hs,sq_nonneg (dx w),sq_nonneg (dy w)])
  unfold dx at hx
  unfold dy at hy
  exact ⟨by linarith only [hx],by linarith only [hy]⟩

private lemma inner_chain (hc : Critical w) {a b : ℝ} (hf : Fan w a b)
    (s : Finset ℝ) {x y : ℝ} (hx : RowLine w x) (hy : RowLine w y)
    (ha : a ≤ x) (hb : y ≤ b) (h : x < y)
    (hs : ∀ t ∈ Ioo x y, RowLine w t → t ∈ s) :
    (q w x = 0 ∧ q w y = 0) ∨
    (0 < q w x ∧ 0 < q w y ∧ ∃ t ∈ Ioo x y, Axis t) := by
  classical
  induction s using Finset.strongInductionOn generalizing x y with
  | _ s ih =>
    by_cases he : ∃ t ∈ Ioo x y, RowLine w t
    · obtain ⟨t,⟨hl,hu⟩,ht⟩ := he
      have sub := Finset.erase_ssubset (hs t ⟨hl,hu⟩ ht)
      have l := @ih _ sub x t hx ht ha (hu.le.trans hb) hl
        (fun z hz hr => Finset.mem_erase.mpr ⟨hz.2.ne,hs z ⟨hz.1,hz.2.trans hu⟩ hr⟩)
      have r := @ih _ sub t y ht hy (ha.trans hl.le) hb hu
        (fun z hz hr => Finset.mem_erase.mpr ⟨hz.1.ne',hs z ⟨hl.trans hz.1,hz.2⟩ hr⟩)
      rcases l with l|⟨lx,lt,z,hz,hz'⟩ <;> rcases r with r|⟨rt,ry,_⟩
      · exact Or.inl ⟨l.1,r.2⟩
      · exact (rt.ne' l.2).elim
      · exact (lt.ne' r.1).elim
      · exact Or.inr ⟨lx,ry,z,⟨hz.1,hz.2.trans hu⟩,hz'⟩
    have hg : Adjacent w x y :=
      ⟨hx,hy,h,by linarith [hf.2.1],fun t ht hr => he ⟨t,ht,hr⟩⟩
    have hm := inner_zero w hc hf hx hy ha hb h
    have hz (hz : EqOn (q w) (fun _ => 0) (Icc x y)) : q w x = 0 ∧ q w y = 0 :=
      ⟨hz (left_mem_Icc.mpr h.le),hz (right_mem_Icc.mpr h.le)⟩
    by_cases ht : ∃ t ∈ Ioo x y, Axis t
    · have hcont : Continuous (fun t => q w (x+t)) :=
        (q_continuous w).comp (show Continuous (fun t : ℝ => x+t) by fun_prop)
      rcases zero_moment_endpoints (sub_pos.mpr h) hg.2.2.2.1 hcont hm
        (gap_convex w hg) with hv|hv
      · left
        exact hz (gap_start_zero w hg hm (by
          have e : q w (x+0) = 0 := hv (left_mem_Icc.mpr (sub_nonneg.mpr h.le))
          simpa using e.le))
      · simp only [add_zero,show x+(y-x) = y by ring] at hv
        exact Or.inr ⟨hv.1,hv.2,ht⟩
    exact Or.inl (hz (gap_no_axis_zero w hg (fun t h' e => ht ⟨t,h',e⟩) hm))

private lemma fan_nonparallel_aux {a b : ℝ} (hf : Fan w a b) : HasNonparallel w := by
  obtain ⟨hab,hu,⟨i,r,hr,hi⟩,⟨j,s,hs,hj⟩,_⟩ := hf
  refine ⟨i,j,?_⟩
  rw [hi,hj]
  change r*cos a * (s*sin b) - r*sin a * (s*cos b) ≠ 0
  have he := mul_pos (mul_pos hr hs) (sin_pos_of_pos_of_lt_pi (sub_pos.mpr hab) hu)
  rw [sin_sub] at he
  exact ne_of_gt (by linarith only [he])

private lemma inner_split (hc : Critical w) {a b : ℝ} (hf : Fan w a b)
    (hd : ¬ Balanced w) {t : ℝ} (ht : t ∈ Ioo a b) (hr : RowLine w t) :
    0 < q w t ∧ (∃ x ∈ Ioo a t, Axis x) ∧ ∃ y ∈ Ioo t b, Axis y := by
  obtain ⟨s,_,hs⟩ := line_table_at w a (fan_nonparallel_aux w hf)
  have l := inner_chain w hc hf s (Or.inl hf.2.2.1) hr le_rfl ht.2.le ht.1
    (fun z hz h => (hs z).mpr ⟨⟨hz.1.le,by linarith [hf.2.1,hz.2,ht.2]⟩,h⟩)
  have r := inner_chain w hc hf s hr (Or.inl hf.2.2.2.1) ht.1.le le_rfl ht.2
    (fun z hz h => (hs z).mpr ⟨⟨(ht.1.trans hz.1).le,by linarith [hf.2.1,hz.2]⟩,h⟩)
  rcases l with l|l <;> rcases r with r|r
  · exact (hd (outer_zero w hc hf l.1 r.2)).elim
  · exact (r.1.ne' l.2).elim
  · exact (l.2.1.ne' r.1).elim
  · exact ⟨r.1,l.2.2,r.2.2⟩

private lemma single_inner (hc : Critical w) {a b : ℝ} (hf : Fan w a b)
    (hd : ¬ Balanced w) (hn : ¬ TwoInside a b) : Adjacent w a b := by
  refine ⟨Or.inl hf.2.2.1,Or.inl hf.2.2.2.1,hf.1,hf.2.1,?_⟩
  intro t ht hr
  obtain ⟨_,⟨x,hx,hx'⟩,y,hy,hy'⟩ := inner_split w hc hf hd ht hr
  exact hn ⟨x,⟨hx.1,hx.2.trans ht.2⟩,y,⟨ht.1.trans hy.1,hy.2⟩,hx.2.trans hy.1,hx',hy'⟩

theorem fan_empty (hc : Critical w) {a b : ℝ} (hf : Fan w a b)
    (he : ∀ t ∈ Ioo a b, ¬ Axis t) : Balanced w := by
  by_contra hd
  have hg := single_inner w hc hf hd (by rintro ⟨t,ht,_,_,_,ha,_⟩; exact he t ht ha)
  have hz := gap_no_axis_zero w hg he (inner_zero w hc hf hg.1 hg.2.1 le_rfl le_rfl hf.1)
  exact hd (outer_zero w hc hf (hz (left_mem_Icc.mpr hf.1.le)) (hz (right_mem_Icc.mpr hf.1.le)))

private lemma outer_equations (hc : Critical w) {a b l x y : ℝ} (hf : Fan w a b)
    (hl : a+π-b = l) (he : Defects l (fun t => q w (b+t)) x y) :
    (π+l)*q w b + sin l*q w a = 2*π*teacher (-sin b) (cos b)+x ∧
    (π+l)*q w a + sin l*q w b = 2*π*teacher (-sin (a+π)) (cos (a+π))+y := by
  have hm := switch_moment w hc hf.2.2.2.1 hf.2.2.1
  rw [hl] at hm
  obtain ⟨h₁,h₂⟩ := he
  have eq : b+l = a+π := by linarith
  unfold defect at h₁
  rw [reflected_defect l (fun t => q w (b+t))] at h₂
  rw [hm.1] at h₁
  rw [hm.2] at h₂
  simp only [add_zero,eq,q_period] at h₁ h₂
  have h := (outer_gap w hf).2.2.1.le
  have ha := exterior_value w hf (right_mem_Icc.mpr h)
  have hb := exterior_value w hf (left_mem_Icc.mpr h)
  rw [q_period] at ha
  have e : -dx w*sin (a+π)+dy w*cos (a+π) =
      cos l*(-dx w*sin b+dy w*cos b)-sin l*(dx w*cos b+dy w*sin b) := by
    rw [← eq,sin_add,cos_add]
    ring
  rw [e] at ha
  constructor
  · linear_combination h₁ + π * hb
  · linear_combination h₂ + π * ha

private lemma exterior_corner {a b c r : ℝ} (hf : Fan w a b)
    (hl : a+π-b = c+r) (hc : 0 ≤ c) (hr : 0 ≤ r)
    (k : ℝ) (hw : ∀ t ∈ Icc 0 (c+r), |cos (b+t)| = |sin (c-t)|)
    (hs : ∀ t ∈ Icc 0 (c+r), |sin (b+t)| = k*sin (b+t))
    : Defects (c+r) (fun t => q w (b+t)) (2*r*sin c) (2*c*sin r) := by
  obtain ⟨u,v,he⟩ := gap_shape w (outer_gap w hf)
  rw [hl] at he
  have hh : c+r < π := by linarith [hf.1]
  have hd := defects_add (f := fun t => (u+k*sin b)*cos t+(v+k*cos b)*sin t)
    (g := fun t => |sin (c-t)|) (by fun_prop) (by fun_prop)
    (defects_wave _ _ _) (defects_corner hc hr hh)
  rw [zero_add,zero_add] at hd
  refine defects_congr (add_nonneg hc hr) ?_ hd
  intro t ht
  change _ = q w (b+t)
  rw [he t ht,hw t ht,hs t ht,sin_add]
  ring

private lemma q_small (t : ℝ) : q w t < π/2 := by
  have he : |cos t| + |sin t| < 3/2 := by
    linarith only [sq_abs (cos t),sq_abs (sin t),sin_sq_add_cos_sq t,
      sq_nonneg (|cos t|-|sin t|),sq_nonneg (|cos t|+|sin t|-3/2)]
  unfold q
  exact (sub_le_self _ (Finset.sum_nonneg fun _ _ => abs_nonneg _)).trans_lt
    (by linarith [pi_gt_three])

set_option maxHeartbeats 500000 in
private lemma backward_impossible {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hu : a ≤ π/2) (hv : b ≤ π/2) (hc : Critical w)
    (hf : Fan w (π-a) (π+b)) (hg : Adjacent w (π-a) (π+b)) : False := by
  let c := π/2-b
  let r := π/2-a
  have hn : 0 ≤ c := sub_nonneg.mpr hv
  have hr : 0 ≤ r := sub_nonneg.mpr hu
  have hl : π-a+π-(π+b) = c+r := by unfold c r; ring
  have h : a+b < π := by linarith [hf.2.1]
  have hd := exterior_corner w hf hl hn hr (-1) (by
    intro t ht
    rw [show π+b+t = π+(π/2-(c-t)) by unfold c; ring,add_comm π,cos_add_pi,
      cos_pi_div_two_sub,abs_neg]) (by
    intro t ht
    have hs := sin_nonneg_of_nonneg_of_le_pi (x := b+t) (by linarith [ht.1])
      (by linarith [ht.2,hl])
    rw [show π+b+t = b+t+π by ring,sin_add_pi,abs_neg,abs_of_nonneg hs]
    ring)
  have hy := (outer_equations w hc hf hl hd).2
  have sa := sin_pos_of_pos_of_lt_pi ha (by linarith)
  have ca := cos_nonneg_of_mem_Icc (x := a) ⟨by linarith,hu⟩
  have sw : 1 ≤ sin a + cos a := by
    nlinarith [sin_sq_add_cos_sq a,mul_nonneg sa.le ca]
  have ht : teacher (-sin (π-a+π)) (cos (π-a+π)) = sin a+cos a := by
    unfold teacher relu
    rw [sin_add_pi,cos_add_pi,sin_pi_sub,cos_pi_sub,neg_neg,neg_neg,
      max_eq_left sa.le,max_eq_left ca]
  rw [ht] at hy
  have hq : q w (π-a) ≤ sin a+cos a := by
    unfold q
    rw [sin_pi_sub,cos_pi_sub,abs_neg,abs_of_nonneg ca,abs_of_pos sa,add_comm (cos a)]
    exact sub_le_self _ (Finset.sum_nonneg fun _ _ => abs_nonneg _)
  have hs : sin (c+r)*q w (π+b) < a+b := by
    rw [show c+r = π-(a+b) by linarith,sin_pi_sub]
    have sp := sin_pos_of_pos_of_lt_pi (add_pos ha hb) h
    rcases le_or_gt (a+b) (π/2) with hh|hh
    · have hg' : Adjacent w (-a) b := by
        rw [show π-a = -a+π by ring,add_comm π b] at hg
        refine ⟨(rowLine_period w _).mp hg.1,(rowLine_period w _).mp hg.2.1,
          by linarith,by linarith,?_⟩
        intro t ht hr'
        exact hg.2.2.2.2 (t+π) ⟨by linarith [ht.1],by linarith [ht.2]⟩
          ((rowLine_period w _).mpr hr')
      have hm := inner_zero w hc hf hg.1 hg.2.1 le_rfl le_rfl hf.1
      rw [show π+b-(π-a) = a+b by ring] at hm
      have hm' : ZeroMoment (a+b) (fun t => q w (-a+t)) := by
        have eq (t : ℝ) : q w (π-a+t) = q w (-a+t) := by
          rw [show π-a+t = -a+t+π by ring,q_period]
        simpa only [eq] using hm
      rw [add_comm π b,q_period,(gap_horizontal w ha hb hu hv hg' hm').2]
      linarith only [mul_lt_mul_of_pos_left ((eR_lt_cos ha hb hh).trans_le (cos_le_one b)) sp,
        sin_lt (add_pos ha hb)]
    · linarith only [mul_lt_mul_of_pos_left (q_small w (π+b)) sp,
        mul_le_mul_of_nonneg_right (sin_le_one (a+b)) pi_div_two_pos.le,hh]
  have sy := sin_nonneg_of_nonneg_of_le_pi hr (by unfold r; linarith)
  linarith only [hy,hs,mul_le_mul_of_nonneg_left hq (show 0 ≤ π+(c+r) by positivity),
    mul_le_mul_of_nonneg_left sw (add_pos ha hb).le,mul_nonneg hn sy,
    congrArg (fun z => z*(sin a+cos a)) hl]

set_option maxHeartbeats 500000 in
private lemma forward_impossible {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hu : a ≤ π/2) (hv : b ≤ π/2) (hc : Critical w)
    (hf : Fan w (-a) b) (hg : Adjacent w (-a) b) : False := by
  let c := π/2-b
  let r := π/2-a
  have hn : 0 ≤ c := sub_nonneg.mpr hv
  have hr : 0 ≤ r := sub_nonneg.mpr hu
  have hl : -a+π-b = c+r := by unfold c r; ring
  have h : a+b < π := by linarith [hf.2.1]
  have hm := inner_zero w hc hf hg.1 hg.2.1 le_rfl le_rfl hf.1
  rw [show b - -a = a+b by ring] at hm
  obtain ⟨hlq,hrq⟩ := gap_horizontal w ha hb hu hv hg hm
  have hd := exterior_corner w hf hl hn hr 1 (by
    intro t ht
    rw [show b+t = π/2-(c-t) by unfold c; ring,cos_pi_div_two_sub]) (by
    intro t ht
    rw [one_mul,abs_of_nonneg (sin_nonneg_of_nonneg_of_le_pi (x := b+t)
      (by linarith [ht.1]) (by linarith [ht.2,hl]))])
  obtain ⟨hx,hy⟩ := outer_equations w hc hf hl hd
  have ht : teacher (-sin b) (cos b) = sin c := by
    unfold teacher relu c
    rw [max_eq_right (neg_nonpos.mpr (sin_pos_of_pos_of_lt_pi hb (by linarith)).le),
      max_eq_left (cos_nonneg_of_mem_Icc (x := b) ⟨by linarith,hv⟩),zero_add,sin_pi_div_two_sub]
  have ht' : teacher (-sin (-a+π)) (cos (-a+π)) = 0 := by
    unfold teacher relu
    rw [sin_add_pi,cos_add_pi,sin_neg,cos_neg,neg_neg,
      max_eq_right (neg_nonpos.mpr (sin_pos_of_pos_of_lt_pi ha (by linarith)).le),
      max_eq_right (neg_nonpos.mpr (cos_nonneg_of_mem_Icc (x := a) ⟨by linarith,hu⟩)),zero_add]
  rw [ht,hlq,hrq] at hx
  rw [ht',hlq,hrq] at hy
  have sp := sin_pos_of_pos_of_lt_pi (x := c+r) (by linarith) (by linarith)
  have pl := eL_pos ha hb h
  have pr := eR_pos ha hb h
  have cp : 0 < c := by
    rcases hn.eq_or_lt with hz|hz
    · have he : sin c = 0 := by rw [← hz,sin_zero]
      rw [he] at hx
      linarith only [hx,mul_pos sp pl,mul_pos (show 0 < π+(c+r) by positivity) pr]
    exact hz
  have sc := sin_pos_of_pos_of_lt_pi cp (by unfold c; linarith)
  have lt : eL a b < eR a b := by
    have le := mul_le_sin hn (by unfold c; linarith)
    rw [div_mul_eq_mul_div,div_le_iff₀ pi_pos] at le
    refine lt_of_mul_lt_mul_left ?_ (show 0 ≤ π+(c+r)-sin (c+r) by linarith [sin_le_one (c+r),pi_gt_three])
    linarith only [hx,hy,le,cp,mul_nonneg hr sc.le,
      mul_le_mul_of_nonneg_left (sin_le_one r) hn]
  have big : cos b < eR a b := by
    rw [show cos b = sin c by unfold c; rw [sin_pi_div_two_sub]]
    refine lt_of_mul_lt_mul_left ?_ (show 0 ≤ π+(c+r)+sin (c+r) by positivity)
    have hc' : c < π/2 := by unfold c; linarith
    linarith only [hx,mul_lt_mul_of_pos_left lt sp,
      mul_pos (show 0 < π+r-c-sin (c+r) by linarith [pi_gt_three,sin_le_one (c+r)]) sc]
  have long : π/2 < a+b := lt_of_not_ge fun z => big.asymm (eR_lt_cos ha hb z)
  have ba : b < a := by
    unfold eL eR at lt
    rcases lt_trichotomy a b with z|z|z
    · linarith [eD_neg ha z h]
    · have eq : eD a b = 0 := by simp [eD,z]
      linarith
    exact z
  have he := ineq_eight (c := c) (l := c+r) (by unfold c r; linarith)
    (by linarith) (by linarith) (by linarith)
  have pm : 0 < π+(c+r)-sin (c+r) := by linarith [sin_le_one (c+r),pi_gt_three]
  have pp : 0 < π+(c+r)+sin (c+r) := by positivity
  have aux : (π+(c+r))*c*sin r < sin (c+r)*(π+r)*sin c := by
    have eq : sin r = sin (c+r)*cos c - cos (c+r)*sin c := by
      rw [← sin_sub,show c+r-c = r by ring]
    rw [eq]
    field_simp at he
    linarith only [he]
  linarith only [mul_pos (mul_pos pm pp) pl,aux,
    congrArg (fun z => sin (c+r)*z) hx,congrArg (fun z => (π+(c+r))*z) hy]

private lemma mixed_equations {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hc : Critical w) (hf : Fan w (-(π/2)-a) b) :
    (π+(π/2-a-b))*q w b + sin (π/2-a-b)*q w (-(π/2)-a) = 2*π*cos b ∧
    (π+(π/2-a-b))*q w (-(π/2)-a) + sin (π/2-a-b)*q w b = 2*π*sin a := by
  have h : a+b < π/2 := by linarith [hf.2.1]
  have hl : -(π/2)-a+π-b = π/2-a-b := by ring
  have ht : ∀ t ∈ Icc b (-(π/2)-a+π), teacher (-sin t) (cos t) = cos t := by
    intro t ht
    unfold teacher relu
    rw [max_eq_right (neg_nonpos.mpr (sin_nonneg_of_nonneg_of_le_pi (x := t)
      (by linarith [ht.1]) (by linarith [ht.2]))),
      max_eq_left (cos_nonneg_of_mem_Icc (x := t) ⟨by linarith [ht.1],by linarith [ht.2]⟩),zero_add]
  have hle := (outer_gap w hf).2.2.1.le
  have he : Defects (π/2-a-b) (fun t => q w (b+t)) 0 0 := by
    refine defects_congr (by linarith) ?_ (defects_wave _ (2*cos b+dx w*sin b-dy w*cos b)
      (-2*sin b+dx w*cos b+dy w*sin b))
    intro t ht'
    have hmem : b+t ∈ Icc b (-(π/2)-a+π) := ⟨by linarith [ht'.1],by linarith [ht'.2]⟩
    change _ = q w (b+t)
    rw [exterior_value w hf hmem,ht _ hmem,sin_add,cos_add]
    ring
  have eq := outer_equations w hc hf hl he
  rw [ht _ (left_mem_Icc.mpr hle),ht _ (right_mem_Icc.mpr hle),
    show -(π/2)-a+π = π/2-a by ring,cos_pi_div_two_sub,add_zero,add_zero] at eq
  exact eq

set_option maxHeartbeats 800000 in
private lemma mixed_pair {a b L R : ℝ} (ha : 0 < a) (hb : 0 < b) (h : a+b < π/2)
    (hl : L = eL a (π/2+b) + eL (π/2+a) b)
    (hr : R = eR a (π/2+b) + eR (π/2+a) b)
    (hx : (π+(π/2-a-b))*R + sin (π/2-a-b)*L = 2*π*cos b)
    (hy : (π+(π/2-a-b))*L + sin (π/2-a-b)*R = 2*π*sin a) : False := by
  let z := π/4
  let c := (a-b)/2
  let H := (π/2+a+b)/2
  let k := 4*cos z*cos c*sin H
  have hz : sin z = cos z := by unfold z; rw [sin_pi_div_four,cos_pi_div_four]
  have cz : 0 < cos z := cos_pos_of_mem_Ioo ⟨by unfold z; linarith,by unfold z; linarith⟩
  have cc : 0 < cos c := cos_pos_of_mem_Ioo ⟨by unfold c; linarith,by unfold c; linarith⟩
  have sh : 0 < sin H := sin_pos_of_pos_of_lt_pi (by unfold H; linarith) (by unfold H; linarith)
  have hk : 0 < k := by unfold k; positivity
  have eq₁ : cos b = sin (H+(z-c)) := by
    rw [show H+(z-c) = π/2+b by unfold H z c; ring,add_comm,sin_add_pi_div_two]
  have eq₂ : sin a = sin (H-(z-c)) := by rw [show H-(z-c) = a by unfold H z c; ring]
  have sum : 2*(cos b+sin a) = k*(1+tan c) := by
    rw [eq₁,eq₂]
    simp only [sin_add,sin_sub,cos_sub,hz,tan_eq_sin_div_cos]
    unfold k
    field_simp
    <;> ring
  have dif : 2*(cos b-sin a) = k*(cos H/sin H)*(1-tan c) := by
    rw [eq₁,eq₂]
    simp only [sin_add,sin_sub,cos_sub,hz,tan_eq_sin_div_cos]
    unfold k
    field_simp
    <;> ring
  have hp : 0 < π/2+a+b := by positivity
  have hd := sub_pos.mpr (sin_lt hp)
  have hs := add_pos hp (sin_pos_of_pos_of_lt_pi hp (by linarith))
  have hs' : R+L = k*((π/2+a+b)-((a-b)*tan c+π/2)*(cos H/sin H))/(π/2+a+b+sin (π/2+a+b)) := by
    rw [hr,hl]
    unfold eL eR
    have e : ∀ u v x y : ℝ, (u+v)/2+(x+y)/2+((u-v)/2+(x-y)/2) = u+x := by intros; ring
    rw [e]
    unfold eS
    rw [show a+(π/2+b) = π/2+a+b by ring,show (a-(π/2+b))/2 = c-z by unfold c z; ring,
      show (π/2+a-b)/2 = c+z by unfold c z; ring,cos_sub c z,sin_sub c z,cos_add c z,sin_add c z,hz,
      tan_eq_sin_div_cos]
    unfold k
    rw [← add_div]
    congr 1
    field_simp
    <;> unfold H c
    <;> ring1_nf
  have hd' : R-L = k*((a-b)-π/2*tan c-(π/2+a+b)*tan c*(cos H/sin H))/(π/2+a+b-sin (π/2+a+b)) := by
    rw [hr,hl]
    unfold eL eR
    have e : ∀ u v x y : ℝ, (u+v)/2+(x+y)/2-((u-v)/2+(x-y)/2) = v+y := by intros; ring
    rw [e]
    unfold eD
    rw [show a+(π/2+b) = π/2+a+b by ring,show (a-(π/2+b))/2 = c-z by unfold c z; ring,
      show (π/2+a-b)/2 = c+z by unfold c z; ring,cos_sub c z,sin_sub c z,cos_add c z,sin_add c z,hz,
      tan_eq_sin_div_cos]
    unfold k
    rw [← add_div]
    congr 1
    field_simp
    <;> unfold H c
    <;> ring1_nf
  have lp : 0 < π/2-a-b := by linarith
  have lm := sub_pos.mpr (sin_lt lp)
  have ls := add_pos lp (sin_pos_of_pos_of_lt_pi lp (by linarith))
  have aux {x y u : ℝ} (p : 0 < u) (he : (π+u)*x = π*y) :
      x = y/(1+u/π) := by
    rw [eq_div_iff (by positivity)]
    field_simp
    <;> linarith only [he]
  apply two_directions ha hb h
  · apply mul_left_cancel₀ hk.ne'
    rw [← mul_div_assoc,← hs',← mul_div_assoc]
    apply aux ls
    linarith only [hx,hy,congrArg (fun x => π*x) sum]
  · apply mul_left_cancel₀ hk.ne'
    rw [← mul_div_assoc,← hd',← mul_div_assoc]
    apply aux lm
    linarith only [hx,hy,congrArg (fun x => π*x) dif]

private lemma no_axis_pos {t : ℝ} (ht : 0 < t) (hu : t < π/2) : ¬ Axis t := by
  rintro (he|he)
  · exact (sin_pos_of_pos_of_lt_pi ht (by linarith)).ne' he
  · exact (cos_pos_of_mem_Ioo ⟨by linarith,hu⟩).ne' he

private lemma no_axis_neg {t : ℝ} (ht : -(π/2) < t) (hu : t < 0) : ¬ Axis t := by
  rintro (he|he)
  · exact (sin_neg_of_neg_of_neg_pi_lt hu (by linarith)).ne he
  · exact (cos_pos_of_mem_Ioo ⟨ht,by linarith⟩).ne' he

set_option maxHeartbeats 600000 in
private lemma mixed_impossible {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hc : Critical w) (hf : Fan w (-(π/2)-a) b) (hd : ¬ Balanced w) : False := by
  let A := -(π/2)-a
  have h : a+b < π/2 := by linarith [hf.2.1]
  have hl : 0 < π/2-a-b := by linarith
  have hs := sin_pos_of_pos_of_lt_pi hl (by linarith)
  have hk := sin_lt hl
  obtain ⟨hx,hy⟩ := mixed_equations w ha hb hc hf
  have hcos := cos_pos_of_mem_Ioo (x := b) ⟨by linarith,by linarith⟩
  have lt : q w A < q w b := by
    have le := sin_lt_sin_of_lt_of_le_pi_div_two (x := a) (y := π/2-b)
      (by linarith) (by linarith) (by linarith)
    rw [sin_pi_div_two_sub] at le
    unfold A
    refine lt_of_mul_lt_mul_left ?_ (show 0 ≤ π+(π/2-a-b)-sin (π/2-a-b) by linarith)
    linarith only [hx,hy,mul_lt_mul_of_pos_left le pi_pos]
  have big : cos b < q w b := by
    unfold A at lt
    refine lt_of_mul_lt_mul_left ?_ (show 0 ≤ π+(π/2-a-b)+sin (π/2-a-b) by positivity)
    linarith only [hx,mul_lt_mul_of_pos_left lt hs,
      mul_pos (show 0 < π-(π/2-a-b)-sin (π/2-a-b) by linarith) hcos]
  by_cases he : ∃ t ∈ Ioo A b, RowLine w t
  · have loc (t : ℝ) (ht : t ∈ Ioo A b) (hr : RowLine w t) :
        0 < q w t ∧ -(π/2) < t ∧ t < 0 := by
      obtain ⟨p,⟨x,⟨xl,xu⟩,ex⟩,y,⟨yl,yu⟩,ey⟩ := inner_split w hc hf hd ht hr
      refine ⟨p,?_,?_⟩
      · by_contra! hle
        have xl' : -(π/2)-a < x := xl
        have hn := no_axis_pos (t := -x-π/2) (by linarith) (by linarith)
        apply hn
        unfold Axis at ex ⊢
        rw [sin_sub_pi_div_two,cos_sub_pi_div_two,cos_neg,sin_neg]
        rcases ex with ex|ex <;> simp [ex]
      · by_contra! hle
        exact no_axis_pos (by linarith : 0 < y) (by linarith) ey
    obtain ⟨t,ht,hr⟩ := he
    obtain ⟨pt,tl,tu⟩ := loc t ht hr
    have hg : Adjacent w t b := by
      refine ⟨hr,Or.inl hf.2.2.2.1,ht.2,by linarith,?_⟩
      intro z hz hz'
      have zu := (loc z ⟨ht.1.trans hz.1,hz.2⟩ hz').2.2
      obtain ⟨s,_,hs'⟩ := line_table_at w t (fan_nonparallel_aux w hf)
      rcases inner_chain w hc hf s hr hz' ht.1.le hz.2.le hz.1
          (fun v hv hv' => (hs' v).mpr ⟨⟨hv.1.le,by linarith [hv.2]⟩,hv'⟩) with hz0|hz0
      · exact pt.ne' hz0.1
      obtain ⟨v,hv,hv'⟩ := hz0.2.2
      exact no_axis_neg (tl.trans hv.1) (hv.2.trans zu) hv'
    have hm := inner_zero w hc hf hr hg.2.1 ht.1.le le_rfl ht.2
    have eq : q w b = eR (-t) b := by
      rw [show b-t = -t+b by ring] at hm
      exact (gap_horizontal w (neg_pos.mpr tu) hb (by linarith) (by linarith)
        (by simpa only [neg_neg] using hg) (by simpa only [neg_neg] using hm)).2
    have long : π/2 < -t+b := by
      by_contra! hle
      linarith only [eq,big,eR_lt_cos (neg_pos.mpr tu) hb hle]
    have left : 0 < q w A := by
      obtain ⟨s,_,hs'⟩ := line_table_at w A (fan_nonparallel_aux w hf)
      rcases inner_chain w hc hf s (Or.inl hf.2.2.1) hr le_rfl ht.2.le ht.1
          (fun v hv hv' => (hs' v).mpr ⟨⟨hv.1.le,by
            have hh : b-A < π := hf.2.1
            linarith [hv.2,ht.2]⟩,hv'⟩) with hz|hz
      · exact (pt.ne' hz.2).elim
      exact hz.1
    have p : 0 < -dx w*sin t+dy w*cos t := pt.trans_le (sector_bound w tl.le tu.le)
    have hi := switch_test w hc hf.2.2.2.1 hf.2.2.1 (t-π/2)
    rw [cos_sub_pi_div_two,sin_sub_pi_div_two] at hi
    have le : b < A+π := by unfold A; linarith
    have hn : 0 ≤ ∫ x in b..(A+π), -(q w x * sin (x-(t-π/2))) := by
      apply intervalIntegral.integral_nonneg le.le
      intro x hx'
      have hcos' : sin (x-(t-π/2)) ≤ 0 := by
        rw [show x-(t-π/2) = x-t+π/2 by ring,sin_add_pi_div_two]
        exact cos_nonpos_of_pi_div_two_le_of_le (by linarith [hx'.1])
          (by have eq : A = -(π/2)-a := rfl; linarith [hx'.2])
      apply neg_nonneg.mpr
      apply mul_nonpos_of_nonneg_of_nonpos _ hcos'
      rcases hx' with ⟨ll,uu⟩
      rcases ll.eq_or_lt with rfl|ll
      · exact (hcos.trans big).le
      rcases uu.eq_or_lt with rfl|uu
      · rw [q_period]; exact left.le
      have chord := sector_concave w hb.le (show A+π ≤ π/2 by unfold A; linarith)
        0 (x-b) (A+π-b) le_rfl (by linarith) (by linarith) le_rfl
      simp only [add_zero,sub_zero,show b+(x-b) = x by ring,show b+(A+π-b) = A+π by ring,
        q_period,show A+π-b-(x-b) = A+π-x by ring] at chord
      have hlen : A+π-b < π := by unfold A; linarith
      have s₁ := sin_pos_of_pos_of_lt_pi (sub_pos.mpr uu) (by linarith)
      have s₂ := sin_pos_of_pos_of_lt_pi (sub_pos.mpr ll) (by linarith)
      exact nonneg_of_mul_nonneg_left (by
        linarith only [chord,mul_pos left s₂,mul_pos (hcos.trans big) s₁])
        (sin_pos_of_pos_of_lt_pi (sub_pos.mpr le) hlen)
    unfold A at hn
    rw [intervalIntegral.integral_neg,hi] at hn
    linarith only [hn,mul_pos pi_pos p]
  have hg : Adjacent w (-(π/2)-a) b :=
    ⟨Or.inl hf.2.2.1,Or.inl hf.2.2.2.1,hf.1,hf.2.1,fun t ht hr => he ⟨t,ht,hr⟩⟩
  have hm := inner_zero w hc hf hg.1 hg.2.1 le_rfl le_rfl hf.1
  rw [show b-(-(π/2)-a) = π/2+a+b by ring] at hm
  obtain ⟨el,er⟩ := gap_mixed w ha hb hg hm
  exact mixed_pair ha hb h el er hx hy

private lemma avg_swap (f : ℝ → ℝ → ℝ) :
    avg (fun x y => f y x) = avg f := by
  let g := fun t => f (cos t) (sin t)
  have hp : Function.Periodic g (2*π) := by
    intro t
    simp only [g,cos_add_two_pi,sin_add_two_pi]
  have hi := intervalIntegral.integral_comp_sub_left (a := 0) (b := 2*π) g (π/2)
  have he := hp.intervalIntegral_add_eq (π/2-2*π) 0
  rw [sub_add_cancel,zero_add] at he
  rw [sub_zero,he] at hi
  simp only [g,cos_pi_div_two_sub,sin_pi_div_two_sub] at hi
  unfold avg
  rw [hi]

noncomputable def exchange (i : Fin m) : ℝ × ℝ := ((w i).2,(w i).1)

theorem exchange_forces (x y : ℝ) :
    force₁ (exchange w) (y,x) = force₂ w (x,y) ∧
    force₂ (exchange w) (y,x) = force₁ w (x,y) := by
  have he (u v : ℝ) : residual (exchange w) v u = residual w u v := by
    simp only [residual,teacher,student,exchange,add_comm]
  unfold force₁ force₂
  constructor
  all_goals conv_lhs => rw [← avg_swap]
  all_goals simp only [he,add_comm]

private lemma critical_swap (hc : Critical w) : Critical (exchange w) := by
  constructor
  · intro i hi
    have hn : w i ≠ 0 := fun h => hi (congrArg (fun z : ℝ × ℝ => (z.2,z.1)) h)
    obtain ⟨hx,hy⟩ := hc.1 i hn
    obtain ⟨hu,hv⟩ := exchange_forces w (w i).1 (w i).2
    exact ⟨hu.trans hy,hv.trans hx⟩
  · rintro ⟨i,hi⟩ ⟨x,y⟩ hu
    have hz : w i = 0 := by
      exact Prod.ext (congrArg Prod.snd hi) (congrArg Prod.fst hi)
    obtain ⟨ha,hb⟩ := exchange_forces w y x
    change x*force₁ (exchange w) (x,y)+y*force₂ (exchange w) (x,y) ≤ 0
    rw [ha,hb,add_comm]
    exact hc.2 ⟨i,hz⟩ (y,x) (by change y^2+x^2 = 1; rw [add_comm]; exact hu)

private lemma swap_balance (h : Balanced (exchange w)) : Balanced w := ⟨h.2,h.1⟩

private lemma swap_fan {a b : ℝ} (hf : Fan w a b) :
    Fan (exchange w) (π/2-b) (π/2-a) := by
  have aux (i : Fin m) (t r : ℝ) (he : w i = (r*cos t,r*sin t)) :
      exchange w i = (r*cos (π/2-t),r*sin (π/2-t)) := by
    simp only [exchange,he,cos_pi_div_two_sub,sin_pi_div_two_sub]
  obtain ⟨i,r,hr,hi⟩ := hf.2.2.1
  obtain ⟨j,s,hs,hj⟩ := hf.2.2.2.1
  refine ⟨by linarith [hf.1],by linarith [hf.2.1],⟨j,s,hs,aux j _ _ hj⟩,
    ⟨i,r,hr,aux i _ _ hi⟩,?_⟩
  intro k hk
  have hn : w k ≠ 0 := fun h => hk (congrArg (fun z : ℝ × ℝ => (z.2,z.1)) h)
  obtain ⟨t,⟨l,u⟩,v,hv,he⟩ := hf.2.2.2.2 k hn
  exact ⟨π/2-t,⟨by linarith,by linarith⟩,v,hv,aux k _ _ he⟩

private lemma translate_fan {a b : ℝ} (hf : Fan w a b) (d : ℝ)
    (hs : sin d = 0) (hc : cos d = 1) : Fan w (a-d) (b-d) := by
  have aux (t : ℝ) : cos (t-d) = cos t ∧ sin (t-d) = sin t := by
    simp [sin_sub,cos_sub,hs,hc]
  have move (t : ℝ) (ht : Occupied w t) : Occupied w (t-d) := by
    obtain ⟨i,r,hr,he⟩ := ht
    exact ⟨i,r,hr,by rw [(aux t).1,(aux t).2,he]⟩
  refine ⟨by linarith [hf.1],by linarith [hf.2.1],move _ hf.2.2.1,move _ hf.2.2.2.1,?_⟩
  intro i hi
  obtain ⟨t,⟨l,u⟩,r,hr,he⟩ := hf.2.2.2.2 i hi
  exact ⟨t-d,⟨by linarith,by linarith⟩,r,hr,by rw [(aux t).1,(aux t).2,he]⟩

private lemma short_axes {a b : ℝ} (hu : a ≤ π/2) (hv : b ≤ π/2) :
    ¬ TwoInside (-a) b := by
  have aux (t : ℝ) (ht : t ∈ Ioo (-a) b) (he : Axis t) : t = 0 := by
    rcases lt_trichotomy t 0 with h|h|h
    · exact (no_axis_neg (by linarith [ht.1]) h he).elim
    · exact h
    · exact (no_axis_pos h (by linarith [ht.2]) he).elim
  rintro ⟨x,hx,y,hy,lt,ex,ey⟩
  exact lt.ne ((aux x hx ex).trans (aux y hy ey).symm)

private lemma positive_inside {a b : ℝ} (hc : Critical w) (ha : 0 < a) (hb : 0 < b)
    (hf : Fan w (-a) b) : Balanced w := by
  by_contra hd
  by_cases hu : π/2 < a
  · have hh : Fan w (-(π/2)-(a-π/2)) b := by
      rw [show -(π/2)-(a-π/2) = -a by ring]; exact hf
    exact mixed_impossible w (sub_pos.mpr hu) hb hc hh hd
  by_cases hv : π/2 ≤ b
  · have he := (exterior w hc hf).2
    have hi : (∫ t in b..(-a+π), teacher (-sin t) (cos t)^2) =
        ∫ _ in b..(-a+π), (0:ℝ) := by
      apply intervalIntegral.integral_congr
      rw [uIcc_of_le (outer_gap w hf).2.2.1.le]
      intro t ht
      have hl := hv.trans ht.1
      have hh : t ≤ π := by linarith [ht.2]
      simp only [teacher,relu,max_eq_right (neg_nonpos.mpr
        (sin_nonneg_of_nonneg_of_le_pi (pi_div_two_pos.le.trans hl) hh)),
        max_eq_right (cos_nonpos_of_pi_div_two_le_of_le hl (by linarith)),zero_add]
      norm_num
    rw [hi,intervalIntegral.integral_zero,mul_zero] at he
    apply hd
    have hx : dx w = 0 := sq_eq_zero_iff.mp
      (by linarith only [he,sq_nonneg (dx w),sq_nonneg (dy w)])
    have hy : dy w = 0 := sq_eq_zero_iff.mp
      (by linarith only [he,sq_nonneg (dx w),sq_nonneg (dy w)])
    unfold dx at hx
    unfold dy at hy
    exact ⟨by linarith only [hx],by linarith only [hy]⟩
  have l := not_lt.mp hu
  have r := (not_le.mp hv).le
  exact forward_impossible w ha hb l r hc hf (single_inner w hc hf hd (short_axes l r))

private lemma negative_inside {a b : ℝ} (hc : Critical w) (ha : 0 < a) (hb : 0 < b)
    (hf : Fan w (π-a) (π+b)) : Balanced w := by
  have hh : a+b < π := by linarith [hf.2.1]
  by_cases hu : π/2 < a
  · have hm := swap_fan w hf
    rw [show π/2-(π+b) = -(π/2+b) by ring,show π/2-(π-a) = a-π/2 by ring] at hm
    exact swap_balance w (positive_inside _ (critical_swap w hc)
      (add_pos pi_div_two_pos hb) (sub_pos.mpr hu) hm)
  have hl := not_lt.mp hu
  by_contra hd
  by_cases hv : b ≤ π/2
  · apply backward_impossible w ha hb hl hv hc hf
    apply single_inner w hc hf hd
    rintro ⟨x,hx,y,hy,lt,ex,ey⟩
    have aux (t : ℝ) (ht : Axis t) : Axis (t-π) := by
      simpa only [Axis,cos_sub_pi,sin_sub_pi,neg_eq_zero] using ht
    exact short_axes hl hv ⟨x-π,⟨by linarith [hx.1],by linarith [hx.2]⟩,
      y-π,⟨by linarith [hy.1],by linarith [hy.2]⟩,by linarith,aux _ ex,aux _ ey⟩
  let A := π-a
  let B := π+b
  let l := A+π-B
  have hp : 0 < l := by unfold l A B; linarith
  have hs := sin_pos_of_pos_of_lt_pi hp (by unfold l A B; linarith)
  have small : l+sin l < π := by
    have le : l < π/2 := by unfold l A B; linarith
    linarith [sin_lt hp]
  have sign (x : ℝ) (hx : x ∈ Icc B (A+π)) : sin x ≤ 0 ∧ 0 ≤ cos x := by
    unfold A B at hx
    have hl' : -(π/2) ≤ x-2*π := by linarith [hx.1]
    have hu' : x-2*π ≤ 0 := by linarith [hx.2]
    have s := sin_nonpos_of_nonpos_of_neg_pi_le hu' (by linarith)
    have c := cos_nonneg_of_mem_Icc (x := x-2*π) ⟨hl',by linarith⟩
    rw [sin_sub_two_pi] at s
    rw [cos_sub_two_pi] at c
    exact ⟨s,c⟩
  have aux (x : ℝ) (hx : x ∈ Icc B (A+π)) :
      q w x ≤ teacher (-sin x) (cos x) ∧ 1 ≤ teacher (-sin x) (cos x) := by
    obtain ⟨s,c⟩ := sign x hx
    unfold q teacher relu
    rw [max_eq_left (neg_nonneg.mpr s),max_eq_left c,abs_of_nonneg c,abs_of_nonpos s,add_comm (cos x)]
    refine ⟨sub_le_self _ (Finset.sum_nonneg fun _ _ => abs_nonneg _),?_⟩
    nlinarith [sin_sq_add_cos_sq x,mul_nonpos_of_nonpos_of_nonneg s c]
  obtain ⟨u,v,he⟩ := gap_shape w (outer_gap w hf)
  have hdef : Defects l (fun t => q w (B+t)) 0 0 := by
    refine defects_congr hp.le ?_ (defects_wave _ (u+cos B-sin B) (v-sin B-cos B))
    intro t ht
    have hm : B+t ∈ Icc B (A+π) := by
      unfold l at ht
      exact ⟨by linarith [ht.1],by linarith [ht.2]⟩
    change ∀ t ∈ Icc 0 l, q w (B+t) = |cos (B+t)| + |sin (B+t)| + (u*cos t+v*sin t) at he
    change _ = q w (B+t)
    rw [he t ht,abs_of_nonneg (sign _ hm).2,abs_of_nonpos (sign _ hm).1,
      sin_add B t,cos_add B t]
    ring
  obtain ⟨hx,hy⟩ := outer_equations w hc hf (show π-a+π-(π+b) = l from rfl) hdef
  have hab : B ≤ A+π := by unfold A B; linarith
  obtain ⟨qx,px⟩ := aux B (left_mem_Icc.mpr hab)
  obtain ⟨qy,py⟩ := aux (A+π) (right_mem_Icc.mpr hab)
  rw [q_period] at qy
  have hsum := add_le_add qx qy
  have ht := mul_lt_mul_of_pos_right small (show 0 < teacher (-sin B) (cos B) +
    teacher (-sin (A+π)) (cos (A+π)) by linarith)
  have hh' := mul_le_mul_of_nonneg_left hsum (show 0 ≤ π+l+sin l by positivity)
  unfold A B at ht hh'
  linarith only [hx,hy,ht,hh']

private lemma horizontal_inside (hc : Critical w) {a b x : ℝ} (hf : Fan w a b)
    (hx : x ∈ Ioo a b) (hs : sin x = 0) : Balanced w := by
  have he := sin_sq_add_cos_sq x
  rw [hs] at he
  have ha := sub_pos.mpr hx.1
  have hb := sub_pos.mpr hx.2
  rcases mul_eq_zero.mp (show (cos x-1)*(cos x+1) = 0 by nlinarith only [he]) with h|h
  · have hg := translate_fan w hf x hs (by linarith)
    rw [show a-x = -(x-a) by ring] at hg
    exact positive_inside w hc ha hb hg
  · have hg := translate_fan w hf (x-π) (by rw [sin_sub_pi,hs,neg_zero])
      (by rw [cos_sub_pi]; linarith)
    rw [show a-(x-π) = π-(x-a) by ring,show b-(x-π) = π+(b-x) by ring] at hg
    exact negative_inside w hc ha hb hg

private lemma axis_inside (hc : Critical w) {a b : ℝ} (hf : Fan w a b)
    (he : ∃ t ∈ Ioo a b, Axis t) : Balanced w := by
  obtain ⟨t,ht,hs|hs⟩ := he
  · exact horizontal_inside w hc hf ht hs
  · exact swap_balance w (horizontal_inside _ (critical_swap w hc) (swap_fan w hf)
      (show π/2-t ∈ Ioo (π/2-b) (π/2-a) from ⟨by linarith [ht.2],by linarith [ht.1]⟩)
      (by rw [sin_pi_div_two_sub,hs]))

theorem fan_one (hc : Critical w) {a b : ℝ} (hf : Fan w a b)
    (he : ∃ t ∈ Ioo a b, Axis t) (hn : ¬ TwoInside a b) : Balanced w := by
  exact axis_inside w hc hf he

theorem fan_two (hc : Critical w) {a b : ℝ} (hf : Fan w a b)
    (he : TwoInside a b) : Balanced w := by
  obtain ⟨x,hx,_,_,_,ex,_⟩ := he
  exact axis_inside w hc hf ⟨x,hx,ex⟩

end ReluTwoTeacher

