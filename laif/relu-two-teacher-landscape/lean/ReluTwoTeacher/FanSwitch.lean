import ReluTwoTeacher.GapBalanced
import ReluTwoTeacher.GapBounds
import ReluTwoTeacher.GapTeachers

namespace ReluTwoTeacher
open Real Set MeasureTheory intervalIntegral

variable {m : ℕ} (w : Fin m → ℝ × ℝ)
open Classical

private noncomputable def mark (t : ℝ) : ℝ := if Occupied w t then 1 else -1
private noncomputable def rad (t : ℝ) := dx w*cos t+dy w*sin t
private noncomputable def nor (t : ℝ) := -dx w*sin t+dy w*cos t

private lemma unit_mark (t : ℝ) : mark w t = 1 ∨ mark w t = -1 := by
  unfold mark
  split <;> simp

private lemma flip {x y : ℝ} (h : mark w x ≠ mark w y) : mark w y = -mark w x := by
  rcases unit_mark w x with hx|hx <;> rcases unit_mark w y with hy|hy <;> grind

private lemma forces (hc : Critical w) {t : ℝ} (ht : RowLine w t) :
    force₁ w (cos t,sin t) = (1-mark w t)*dx w/4 ∧
    force₂ w (cos t,sin t) = (1-mark w t)*dy w/4 := by
  unfold mark
  split
  next h => simpa using occupied_force w hc h
  next h =>
    obtain ⟨hx,hy⟩ := occupied_force w hc (ht.resolve_left h)
    unfold dx dy
    constructor <;> linarith only [hx,hy,force₁_add_pi w t,force₂_add_pi w t]

private lemma shift_mark (hc : Critical w) (hd : ¬ Balanced w) {x : ℝ} (hx : RowLine w x) :
    mark w (x+π) = -mark w x := by
  by_cases ho : Occupied w x
  · have hn : ¬ Occupied w (x+π) := by
      intro h
      obtain ⟨u,v⟩ := occupied_force w hc h
      obtain ⟨p,q'⟩ := opposite_force w hc ho
      unfold dx at p
      unfold dy at q'
      exact hd ⟨by linarith only [u,p],by linarith only [v,q']⟩
    simp [mark,ho,hn]
  · simp [mark,ho,hx.resolve_left ho]

private lemma same (hc : Critical w) {x y : ℝ} (hx : RowLine w x) (hy : RowLine w y)
    (he : mark w x = mark w y) : ZeroMoment (y-x) (fun t => q w (x+t)) := by
  obtain ⟨a,b⟩ := forces w hc hx
  obtain ⟨c,d⟩ := forces w hc hy
  exact equal_force_moment w (by rw [c,a,he]) (by rw [d,b,he])

private lemma equal_sign (hc : Critical w) {x y : ℝ} (hg : Adjacent w x y)
    (he : mark w x = mark w y) : 0 ≤ q w x ∧ 0 ≤ q w y := by
  have hm := same w hc hg.1 hg.2.1 he
  have hp := sub_pos.mpr hg.2.2.1
  have cont : Continuous (fun t => q w (x+t)) :=
    (q_continuous w).comp (show Continuous (fun t : ℝ => x+t) by fun_prop)
  rcases zero_moment_endpoints hp hg.2.2.2.1 cont hm (gap_convex w hg) with h|h
  · have a : q w (x+0) = 0 := h (left_mem_Icc.mpr hp.le)
    have b : q w (x+(y-x)) = 0 := h (right_mem_Icc.mpr hp.le)
    rw [add_zero] at a
    rw [show x+(y-x) = y by ring] at b
    exact ⟨a.ge,b.ge⟩
  · simp only [add_zero,show x+(y-x) = y by ring] at h
    exact ⟨h.1.le,h.2.le⟩

private lemma marked_test (hc : Critical w) {x y : ℝ} (hx : RowLine w x)
    (hy : RowLine w y) (he : mark w x ≠ mark w y) (c : ℝ) :
    (∫ t in x..y, q w t*sin (t-c)) = -π/2*(mark w x*rad w c) := by
  obtain ⟨a,b⟩ := forces w hc hx
  obtain ⟨u,v⟩ := forces w hc hy
  rw [force_tests,a,b,u,v,flip w he]
  unfold rad
  ring

private lemma rot (x y : ℝ) :
    nor w y = cos (y-x)*nor w x - sin (y-x)*rad w x ∧
    nor w x = cos (y-x)*nor w y + sin (y-x)*rad w y := by
  constructor
  · conv_lhs => rw [show y = x+(y-x) by ring]
    unfold nor rad
    rw [sin_add,cos_add]
    ring
  · conv_lhs => rw [show x = y-(y-x) by ring]
    unfold nor rad
    rw [sin_sub y (y-x),cos_sub y (y-x)]
    ring

private def Estimate (h d p l r : ℝ) :=
  cA h*d+cB h*p ≤ l ∧ -cL h*d-cJ h*p ≤ r

set_option maxHeartbeats 600000 in
private lemma edge (hc : Critical w) {x y : ℝ} (hg : Adjacent w x y)
    (he : mark w x ≠ mark w y) :
    Estimate (y-x) (mark w x*rad w x) (mark w x*nor w x) (q w x) (q w y) ∧
    Estimate (y-x) (mark w y*rad w y) (-(mark w y*nor w y)) (q w y) (q w x) ∧
    ((∀ t ∈ Ioo x y, ¬ Axis t) →
      q w x = cA (y-x)*(mark w x*rad w x)+cB (y-x)*(mark w x*nor w x) ∧
      q w y = cA (y-x)*(mark w y*rad w y)+cB (y-x)*(-(mark w y*nor w y))) := by
  let f := fun t => q w (x+t)
  let h := y-x
  have hp : 0 < h := sub_pos.mpr hg.2.2.1
  have hu : h < π := hg.2.2.2.1
  have cont : Continuous f :=
    (q_continuous w).comp (show Continuous (fun t : ℝ => x+t) by fun_prop)
  have ht (z : ℝ) : (∫ t in (0:ℝ)..h, f t*cos (z-(x+t))) = π/2*(mark w x*nor w z) := by
    have e := marked_test w hc hg.1 hg.2.1 he (z-π/2)
    have eq (t : ℝ) : sin (t-(z-π/2)) = cos (z-t) := by
      rw [show t-(z-π/2) = -(z-t)+π/2 by ring,sin_add_pi_div_two,cos_neg]
    simp only [eq,rad,cos_sub_pi_div_two,sin_sub_pi_div_two] at e
    have i := intervalIntegral.integral_comp_add_left (a := 0) (b := h)
      (fun t => q w t*cos (z-t)) x
    rw [add_zero,show x+h = y by unfold h; ring,e] at i
    unfold f nor
    rw [i]
    ring
  have l := ht x
  have r := ht y
  simp only [show ∀ t : ℝ, x-(x+t) = -t by intro t; ring,cos_neg] at l
  simp only [show ∀ t : ℝ, y-(x+t) = h-t by intro t; unfold h; ring] at r
  have hm : GapMoment h f (mark w x*rad w x) (mark w x*nor w x) := by
    constructor
    · rw [l]; ring
    · rw [r,(rot w x y).1]; unfold h; ring
  have hv := gap_bounds hp hu cont (gap_convex w hg) hm
  have f0 : f 0 = q w x := by simp [f]
  have fh : f h = q w y := by unfold f h; rw [show x+(y-x) = y by ring]
  rw [f0,fh] at hv
  have e₁ : cA h*(mark w y*rad w y)+cB h*(-(mark w y*nor w y)) =
      -cL h*(mark w x*rad w x)-cJ h*(mark w x*nor w x) := by
    have ry : rad w y = cos h*rad w x + sin h*nor w x := by
      conv_lhs => rw [show y = x+h by unfold h; ring]
      unfold rad nor
      rw [cos_add,sin_add]
      ring
    rw [flip w he,ry,(rot w x y).1]
    unfold cA cB cL cJ h
    linear_combination -(π / dl (y-x))*sin (y-x)*(mark w x*nor w x) * sin_sq_add_cos_sq (y-x)
  have e₂ : -cL h*(mark w y*rad w y)-cJ h*(-(mark w y*nor w y)) =
      cA h*(mark w x*rad w x)+cB h*(mark w x*nor w x) := by
    have ry : rad w y = cos h*rad w x + sin h*nor w x := by
      conv_lhs => rw [show y = x+h by unfold h; ring]
      unfold rad nor
      rw [cos_add,sin_add]
      ring
    rw [flip w he,ry,(rot w x y).1]
    unfold cA cB cL cJ h
    linear_combination π / dl (y-x)*(y-x)*(mark w x*nor w x) * sin_sq_add_cos_sq (y-x)

  refine ⟨?_,?_,?_⟩
  · rcases hv with a|a
    · exact ⟨a.1.ge,a.2.ge⟩
    · exact ⟨a.1.le,a.2.le⟩
  · unfold Estimate
    rw [e₁,e₂]
    rcases hv with a|a
    · exact ⟨a.2.ge,a.1.ge⟩
    · exact ⟨a.2.le,a.1.le⟩
  · intro hn
    obtain ⟨a,b⟩ := gap_no_axis_ends w hg hn hm
    exact ⟨a,b.trans e₁.symm⟩

private lemma double (hc : Critical w) (hd : ¬ Balanced w) {x y z : ℝ}
    (l : Adjacent w x y) (r : Adjacent w y z)
    (hl : mark w x ≠ mark w y) (hr : mark w y ≠ mark w z)
    (hq : q w y ≤ |nor w y|) :
    mark w y*rad w y < 0 ∧ 0 < q w x ∧ 0 < q w z ∧
    (y-x ≤ π/2 → |nor w x| < q w x) ∧ (z-y ≤ π/2 → |nor w z| < q w z) := by
  have lp := sub_pos.mpr l.2.2.1
  have rp := sub_pos.mpr r.2.2.1
  have lu := l.2.2.2.1
  have ru := r.2.2.2.1
  have a := (edge w hc l hl).2.1
  have b := (edge w hc r hr).1
  have ne : mark w y*rad w y ≠ 0 ∨ mark w y*nor w y ≠ 0 := by
    by_contra! h
    have e : rad w y = 0 ∧ nor w y = 0 := by
      rcases unit_mark w y with eq|eq <;> simpa [eq] using h
    obtain ⟨u,v⟩ := e
    unfold rad at u
    unfold nor at v
    have ex : dx w = 0 := by
      linear_combination cos y * u - sin y * v - dx w * sin_sq_add_cos_sq y
    have ey : dy w = 0 := by
      linear_combination sin y * u + cos y * v - dy w * sin_sq_add_cos_sq y
    unfold dx at ex
    unfold dy at ey
    exact hd ⟨by linarith only [ex],by linarith only [ey]⟩
  have eq (t : ℝ) : |mark w y*t| = |t| := by
    rcases unit_mark w y with e|e <;> simp [e]
  rw [← eq (nor w y)] at hq
  have al := a.1.trans (show q w y ≤ |-(mark w y*nor w y)| by rw [abs_neg]; exact hq)
  have br := b.1.trans hq
  have nr : mark w y*rad w y ≠ 0 ∨ -(mark w y*nor w y) ≠ 0 := by
    rcases ne with h|h
    · exact Or.inl h
    · exact Or.inr (fun e => h (by linarith only [e]))
  have hn : mark w y*rad w y < 0 := by
    rcases le_total 0 (mark w y*nor w y) with h|h
    · rw [abs_of_nonneg h] at br
      exact switch_negative rp ru ne h br
    · rw [abs_of_nonneg (neg_nonneg.mpr h)] at al
      exact switch_negative lp lu nr (neg_nonneg.mpr h) al
  refine ⟨hn,(switch_far lp lu hn al).trans_le a.2,(switch_far rp ru hn br).trans_le b.2,?_,?_⟩
  · intro h
    have e : cos (y-x)*(-(mark w y*nor w y))-sin (y-x)*(mark w y*rad w y) =
        -(mark w y*nor w x) := by rw [(rot w x y).2]; ring
    have s := (switch_short lp h hn al).trans_le a.2
    rwa [e,abs_neg,eq] at s
  · intro h
    have e : cos (z-y)*(mark w y*nor w y)-sin (z-y)*(mark w y*rad w y) =
        mark w y*nor w z := by rw [(rot w y z).1]; ring
    have s := (switch_short rp h hn br).trans_le b.2
    rwa [e,eq] at s

private lemma next_line (hp : HasNonparallel w) {x : ℝ} (hx : RowLine w x) :
    ∃ y, Adjacent w x y := by
  obtain ⟨s,hs,hm⟩ := line_table_at w x hp
  obtain ⟨a,ha,b,hb,ne⟩ := Finset.one_lt_card.mp hs
  have hn : (s.erase x).Nonempty := by
    by_cases h : a = x
    · exact ⟨b,Finset.mem_erase.mpr ⟨by exact fun e => ne (h.trans e.symm),hb⟩⟩
    exact ⟨a,Finset.mem_erase.mpr ⟨h,ha⟩⟩
  let y := (s.erase x).min' hn
  obtain ⟨he,hy⟩ := Finset.mem_erase.mp ((s.erase x).min'_mem hn)
  obtain ⟨⟨hl,hu⟩,hr⟩ := (hm y).mp hy
  refine ⟨y,hx,hr,lt_of_le_of_ne hl he.symm,by linarith,?_⟩
  intro t ht hr'
  exact ht.2.not_ge ((s.erase x).min'_le _ (Finset.mem_erase.mpr
    ⟨ht.1.ne',(hm t).mpr ⟨⟨ht.1.le,ht.2.trans hu⟩,hr'⟩⟩))

private lemma prev_line (hp : HasNonparallel w) {x : ℝ} (hx : RowLine w x) :
    ∃ y, Adjacent w y x := by
  obtain ⟨s,hs,hm⟩ := line_table_at w (x-π) hp
  rw [sub_add_cancel] at hm
  obtain ⟨a,ha,b,hb,ne⟩ := Finset.one_lt_card.mp hs
  have hn : s.Nonempty := ⟨a,ha⟩
  let y := s.max' hn
  obtain ⟨⟨hl,hu⟩,hr⟩ := (hm y).mp (s.max'_mem hn)
  have le : a ≤ y := s.le_max' _ ha
  have le' : b ≤ y := s.le_max' _ hb
  refine ⟨y,hr,hx,hu,?_,?_⟩
  · by_contra! h
    exact ne (by linarith [((hm a).mp ha).1.1,((hm b).mp hb).1.1])
  intro t ht hr'
  exact ht.1.not_ge (s.le_max' _ ((hm t).mpr ⟨⟨hl.trans ht.1.le,ht.2⟩,hr'⟩))

private lemma negative (hc : Critical w) (hp : HasNonparallel w) (hd : ¬ Balanced w)
    {x y : ℝ} (hg : Adjacent w x y) :
    (q w x < 0 → 0 < q w y) ∧ (q w y < 0 → 0 < q w x) := by
  constructor
  · intro h
    obtain ⟨z,hz⟩ := prev_line w hp hg.1
    exact (double w hc hd hz hg (fun e => h.not_ge (equal_sign w hc hz e).2)
      (fun e => h.not_ge (equal_sign w hc hg e).1) (h.le.trans (abs_nonneg _))).2.2.1
  · intro h
    obtain ⟨z,hz⟩ := next_line w hp hg.2.1
    exact (double w hc hd hg hz (fun e => h.not_ge (equal_sign w hc hg e).2)
      (fun e => h.not_ge (equal_sign w hc hz e).1) (h.le.trans (abs_nonneg _))).2.1

private def Clear (a b : ℝ) := ∀ t ∈ Ioo a b, ¬ Axis t

set_option maxHeartbeats 600000 in
private lemma strict_chord {x y z : ℝ} (h : Clear x z) (hl : x < y) (hr : y < z)
    (hu : z-x < π) (hy : RowLine w y) :
    q w x*sin (z-y)+q w z*sin (y-x) < q w y*sin (z-x) := by
  have p := sin_pos_of_pos_of_lt_pi (sub_pos.mpr hl) (by linarith)
  have r := sin_pos_of_pos_of_lt_pi (sub_pos.mpr hr) (by linarith)
  have s := sin_pos_of_pos_of_lt_pi (sub_pos.mpr (hl.trans hr)) hu
  have wave (u v : ℝ) :
      (u*cos y+v*sin y)*sin (z-x) =
      (u*cos x+v*sin x)*sin (z-y)+(u*cos z+v*sin z)*sin (y-x) := by
    simp only [sin_sub]; ring
  have teacherEq (f : ℝ → ℝ) (cf : Continuous f) (hn : ∀ t ∈ Ioo x z, f t ≠ 0)
      (e : f y*sin (z-x) = f x*sin (z-y)+f z*sin (y-x)) :
      |f y| * sin (z-x) = |f x| * sin (z-y) + |f z| * sin (y-x) := by
    have c := gap_fixed_sign (h := z-x) (f := fun t => f (x+t))
      (cf.comp (show Continuous (fun t : ℝ => x+t) by fun_prop))
      (fun t ht => hn (x+t) ⟨by linarith [ht.1],by linarith [ht.2]⟩)
    rcases c with c|c
    · have a := c 0 ⟨le_rfl,by linarith⟩
      have b := c (y-x) ⟨by linarith,by linarith⟩
      have d := c (z-x) ⟨by linarith,le_rfl⟩
      simp only [add_zero,show x+(y-x) = y by ring,show x+(z-x) = z by ring] at a b d
      rwa [abs_of_nonneg a,abs_of_nonneg b,abs_of_nonneg d]
    · have a := c 0 ⟨le_rfl,by linarith⟩
      have b := c (y-x) ⟨by linarith,by linarith⟩
      have d := c (z-x) ⟨by linarith,le_rfl⟩
      simp only [add_zero,show x+(y-x) = y by ring,show x+(z-x) = z by ring] at a b d
      rw [abs_of_nonpos a,abs_of_nonpos b,abs_of_nonpos d]
      linarith only [e]
  have c := teacherEq cos continuous_cos (fun t ht e => h t ht (Or.inr e)) (by simpa using wave 1 0)
  have d := teacherEq sin continuous_sin (fun t ht e => h t ht (Or.inl e)) (by simpa using wave 0 1)
  have sum : (∑ i, |normalPart (w i) y|)*sin (z-x) <
      (∑ i, |normalPart (w i) x|)*sin (z-y)+(∑ i, |normalPart (w i) z|)*sin (y-x) := by
    rw [Finset.sum_mul,Finset.sum_mul,Finset.sum_mul,← Finset.sum_add_distrib]
    apply Finset.sum_lt_sum
    · intro i _
      have e := wave (w i).2 (-(w i).1)
      have v := (congrArg (fun t : ℝ => |t|) e).le.trans (abs_add_le _ _)
      simp only [abs_mul,abs_of_pos p,abs_of_pos r,abs_of_pos s] at v
      simpa only [normalPart,add_comm] using v
    obtain ⟨i,hi,he⟩ := (rowLine_iff w y).mp hy
    refine ⟨i,Finset.mem_univ _,?_⟩
    have hn : normalPart (w i) x ≠ 0 := by
      intro hx
      unfold normalPart at hx he
      apply hi
      apply Prod.ext
      · change (w i).1 = 0
        refine (mul_eq_zero.mp (show (w i).1*sin (y-x) = 0 from ?_)).resolve_right p.ne'
        rw [sin_sub]
        linear_combination cos y * hx - cos x * he
      · change (w i).2 = 0
        refine (mul_eq_zero.mp (show (w i).2*sin (y-x) = 0 from ?_)).resolve_right p.ne'
        rw [sin_sub]
        linear_combination sin y * hx - sin x * he
    rw [he,abs_zero,zero_mul]
    exact add_pos_of_pos_of_nonneg (mul_pos (abs_pos.mpr hn) r) (mul_nonneg (abs_nonneg _) p.le)
  unfold normalPart at sum
  unfold q
  linarith only [sum,c,d]

private lemma alternate (hc : Critical w) (hp : HasNonparallel w) (hd : ¬ Balanced w)
    {x y z : ℝ} (l : Adjacent w x y) (r : Adjacent w y z)
    (hu : z-x < π) (h : Clear x z) :
    mark w x ≠ mark w y ∧ mark w y ≠ mark w z := by
  have a := l.2.2.1
  have b := r.2.2.1
  have e := strict_chord w h a b hu l.2.1
  constructor
  · intro eq
    have hz := gap_no_axis_zero w l (fun t ht => h t ⟨ht.1,ht.2.trans b⟩)
      (same w hc l.1 l.2.1 eq)
    have hx : q w x = 0 := hz (left_mem_Icc.mpr a.le)
    have hy : q w y = 0 := hz (right_mem_Icc.mpr a.le)
    have hn : q w z < 0 := by
      rw [hx,hy,zero_mul,zero_mul,zero_add] at e
      exact lt_of_mul_lt_mul_right (by rw [zero_mul]; exact e)
        (sin_pos_of_pos_of_lt_pi (sub_pos.mpr a) l.2.2.2.1).le
    exact ((negative w hc hp hd r).2 hn).ne' hy
  · intro eq
    have hz := gap_no_axis_zero w r (fun t ht => h t ⟨a.trans ht.1,ht.2⟩)
      (same w hc r.1 r.2.1 eq)
    have hy : q w y = 0 := hz (left_mem_Icc.mpr b.le)
    have hzz : q w z = 0 := hz (right_mem_Icc.mpr b.le)
    have hn : q w x < 0 := by
      rw [hy,hzz,zero_mul,zero_mul,add_zero] at e
      exact lt_of_mul_lt_mul_right (by rw [zero_mul]; exact e)
        (sin_pos_of_pos_of_lt_pi (sub_pos.mpr b) r.2.2.2.1).le
    exact ((negative w hc hp hd l).1 hn).ne' hy

private lemma clearA {x z : ℝ} (hx : 0 ≤ x) (hz : z ≤ π/2) : Clear x z := by
  rintro t ⟨a,b⟩ (e|e)
  · exact (sin_pos_of_pos_of_lt_pi (hx.trans_lt a) (by linarith)).ne' e
  · exact (cos_pos_of_mem_Ioo ⟨by linarith,b.trans_le hz⟩).ne' e

private lemma clearB {x z : ℝ} (hx : -(π/2) ≤ x) (hz : z ≤ 0) : Clear x z := by
  rintro t ⟨a,b⟩ (e|e)
  · exact (sin_neg_of_neg_of_neg_pi_lt (b.trans_le hz) (by linarith)).ne e
  · exact (cos_pos_of_mem_Ioo ⟨hx.trans_lt a,by linarith⟩).ne' e

private lemma atriple (hc : Critical w) (hp : HasNonparallel w) (hd : ¬ Balanced w)
    {x y z : ℝ} (l : Adjacent w x y) (r : Adjacent w y z)
    (hx : 0 ≤ x) (hz : z ≤ π/2) :
    mark w x ≠ mark w y ∧ mark w x = mark w z ∧ q w x < 0 ∧ 0 < q w y ∧ q w z < 0 := by
  have a := l.2.2.1
  have b := r.2.2.1
  have hu : z-x < π := by linarith
  obtain ⟨u,v⟩ := alternate w hc hp hd l r hu (clearA hx hz)
  have he : mark w x = mark w z := by rw [flip w v,flip w u,neg_neg]
  have hm := same w hc l.1 r.2.1 he
  have hn : ZeroMoment (z-x) (fun t => -q w (x+t)) := by
    intro c
    simp only [neg_mul,intervalIntegral.integral_neg]
    rw [hm c,neg_zero]
  have cont : Continuous (fun t => q w (x+t)) :=
    (q_continuous w).comp (show Continuous (fun t : ℝ => x+t) by fun_prop)
  have p := sub_pos.mpr (a.trans b)
  have cont' : Continuous (fun t => -q w (x+t)) := cont.neg
  rcases zero_moment_endpoints p hu cont' hn (sector_concave w hx hz) with h|h
  · have l' : -q w (x+0) = 0 := h (left_mem_Icc.mpr p.le)
    have m' : -q w (x+(y-x)) = 0 := h (show y-x ∈ Icc 0 (z-x) from ⟨by linarith,by linarith⟩)
    have r' : -q w (x+(z-x)) = 0 := h (right_mem_Icc.mpr p.le)
    simp only [add_zero,show x+(y-x) = y by ring,show x+(z-x) = z by ring,neg_eq_zero] at l' m' r'
    have hh := strict_chord w (clearA hx hz) a b hu l.2.1
    simp [l',m',r'] at hh
  · simp only [add_zero,show x+(z-x) = z by ring,neg_pos] at h
    exact ⟨u,he,h.1,(negative w hc hp hd l).1 h.1,h.2⟩

private lemma bbound {t : ℝ} (hl : -(π/2) ≤ t) (hu : t ≤ 0) :
    q w t ≤ |nor w t| := (sector_bound w hl hu).trans (le_abs_self _)

private lemma next_le {x y z : ℝ} (h : Adjacent w x y) (hz : RowLine w z) (lt : x < z) :
    y ≤ z := le_of_not_gt fun e => h.2.2.2.2 z ⟨lt,e⟩ hz

private lemma first_two (hp : HasNonparallel w) {x z : ℝ}
    (hx : RowLine w x) (hz : RowLine w z) (h : x < z) :
    Adjacent w x z ∨ ∃ y u, Adjacent w x y ∧ Adjacent w y u ∧ u ≤ z := by
  obtain ⟨y,l⟩ := next_line w hp hx
  rcases (next_le w l hz h).eq_or_lt with e|e
  · exact Or.inl (e ▸ l)
  obtain ⟨u,r⟩ := next_line w hp l.2.1
  exact Or.inr ⟨y,u,l,r,next_le w r hz e⟩

private lemma bpair (hc : Critical w) (hp : HasNonparallel w) (hd : ¬ Balanced w)
    {x z : ℝ} (hx : RowLine w x) (hz : RowLine w z) (h : x < z)
    (hl : -(π/2) ≤ x) (hu : z ≤ 0) : Adjacent w x z := by
  rcases first_two w hp hx hz h with g|⟨y,u,l,r,e⟩
  · exact g
  have a := l.2.2.1
  have b := r.2.2.1
  obtain ⟨p,q'⟩ := alternate w hc hp hd l r (by linarith) (clearB hl (e.trans hu))
  have d := double w hc hd l r p q' (bbound w (by linarith) (by linarith))
  exact ((d.2.2.2.1 (by linarith)).not_ge (bbound w hl (by linarith))).elim

private lemma apair (hc : Critical w) (hp : HasNonparallel w) (hd : ¬ Balanced w)
    {x z : ℝ} (hx : RowLine w x) (hz : RowLine w z) (h : x < z)
    (hl : 0 ≤ x) (hu : z ≤ π/2) :
    Adjacent w x z ∨ ∃ y, Adjacent w x y ∧ Adjacent w y z := by
  rcases first_two w hp hx hz h with g|⟨y,u,l,r,e⟩
  · exact Or.inl g
  rcases e.eq_or_lt with eq|lt
  · exact Or.inr ⟨y,l,eq ▸ r⟩
  obtain ⟨v,t⟩ := next_line w hp r.2.1
  have a := atriple w hc hp hd l r hl (e.trans hu)
  have b := atriple w hc hp hd r t (hl.trans l.2.2.1.le) ((next_le w t hz lt).trans hu)
  exact (b.2.2.1.asymm a.2.2.2.1).elim

private lemma raise_gap {x y : ℝ} (hg : Adjacent w x y) : Adjacent w (x+π) (y+π) := by
  refine ⟨(rowLine_period w _).mpr hg.1,(rowLine_period w _).mpr hg.2.1,
    by linarith [hg.2.2.1],by linarith [hg.2.2.2.1],?_⟩
  intro t ht hr
  apply hg.2.2.2.2 (t-π) ⟨by linarith [ht.1],by linarith [ht.2]⟩
  exact (rowLine_period w _).mp (by rwa [sub_add_cancel])

private lemma opposite_positive (hc : Critical w) {c d t : ℝ} (g : Adjacent w c d)
    (hl : 0 ≤ c) (hu : d ≤ π/2) (p : 0 ≤ q w c) (r : 0 ≤ q w d)
    (he : mark w c ≠ mark w d) (ht : t < c) (ht' : d < t+π)
    (hn : mark w c*rad w t > 0) : False := by
  have a := g.2.2.1
  have pos := sin_pos_of_pos_of_lt_pi (sub_pos.mpr a) g.2.2.2.1
  have hi : 0 ≤ ∫ x in c..d, q w x*sin (x-t) := by
    apply intervalIntegral.integral_nonneg a.le
    rintro x ⟨l,u⟩
    refine mul_nonneg ?_ (sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)).le
    rcases l.eq_or_lt with rfl|l
    · exact p
    rcases u.eq_or_lt with rfl|u
    · exact r
    have e := sector_concave w hl hu 0 (x-c) (d-c) le_rfl (by linarith) (by linarith) le_rfl
    simp only [add_zero,sub_zero,show c+(x-c) = x by ring,show c+(d-c) = d by ring,
      show d-c-(x-c) = d-x by ring] at e
    refine nonneg_of_mul_nonneg_left ?_ pos
    linarith only [e,
      mul_nonneg p (sin_pos_of_pos_of_lt_pi (sub_pos.mpr u) (by linarith)).le,
      mul_nonneg r (sin_pos_of_pos_of_lt_pi (sub_pos.mpr l) (by linarith)).le]
  rw [marked_test w hc g.1 g.2.1 he] at hi
  linarith only [hi,mul_pos pi_pos hn]

private lemma onlyA (hc : Critical w) (hp : HasNonparallel w) (hd : ¬ Balanced w)
    {x y z : ℝ} (l : Adjacent w x y) (r : Adjacent w y z)
    (g : Adjacent w z (x+π)) (hx : 0 ≤ x) (hz : z ≤ π/2) : False := by
  obtain ⟨ne,eq,px,py,pz⟩ := atriple w hc hp hd l r hx hz
  have a := l.2.2.1
  have b := r.2.2.1
  have h₁ := ((edge w hc l ne).2.2 (clearA hx (by linarith))).2
  have h₂ := ((edge w hc r (by rw [← eq]; exact Ne.symm ne)).2.2
    (clearA (by linarith) hz)).1
  have hn : 0 < mark w y*rad w y := by
    by_contra! h
    rcases le_total 0 (mark w y*nor w y) with h'|h'
    · obtain ⟨_,u,v,_⟩ := coeff_pos (sub_pos.mpr a) l.2.2.2.1
      linarith only [py,h₁,mul_nonpos_of_nonneg_of_nonpos u.le h,
        mul_nonneg (show 0 ≤ cB (y-x) by linarith) h']
    · obtain ⟨_,u,v,_⟩ := coeff_pos (sub_pos.mpr b) r.2.2.2.1
      linarith only [py,h₂,mul_nonpos_of_nonneg_of_nonpos u.le h,
        mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ cB (z-y) by linarith) h']
  have hu := g.2.2.2.1
  have pos := sin_pos_of_pos_of_lt_pi (sub_pos.mpr g.2.2.1) hu
  have hi : 0 ≤ ∫ t in z..(x+π), -(q w t*sin (t-y)) := by
    apply intervalIntegral.integral_nonneg g.2.2.1.le
    rintro t ⟨lt,ut⟩
    apply neg_nonneg.mpr
    refine mul_nonpos_of_nonpos_of_nonneg ?_ (sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)).le
    rcases lt.eq_or_lt with rfl|lt
    · exact pz.le
    rcases ut.eq_or_lt with rfl|ut
    · rw [q_period]; exact px.le
    have e := gap_convex w g 0 (t-z) (x+π-z) le_rfl (by linarith) (by linarith) le_rfl
    simp only [add_zero,sub_zero,show z+(t-z) = t by ring,show z+(x+π-z) = x+π by ring,
      q_period,show x+π-z-(t-z) = x+π-t by ring] at e
    refine nonpos_of_mul_nonpos_left ?_ pos
    linarith only [e,
      mul_neg_of_neg_of_pos pz (sin_pos_of_pos_of_lt_pi (sub_pos.mpr ut) (by linarith)),
      mul_neg_of_neg_of_pos px (sin_pos_of_pos_of_lt_pi (sub_pos.mpr lt) (by linarith))]
  have hf := shift_mark w hc hd l.1
  have hne : mark w z ≠ mark w (x+π) := by rw [← eq,hf,← flip w ne]; exact ne
  rw [intervalIntegral.integral_neg,marked_test w hc g.1 g.2.1 hne,← eq] at hi
  rw [flip w ne] at hn
  linarith only [hi,mul_pos pi_pos hn]

private lemma three (hc : Critical w) (hd : ¬ Balanced w)
    {a c d : ℝ} (l : Adjacent w a c) (g : Adjacent w c d) (r : Adjacent w d (a+π))
    (ha : -(π/2) ≤ a) (ha' : a ≤ 0) (hl : 0 ≤ c) (hu : d ≤ π/2)
    (e : mark w a ≠ mark w c) (f : mark w c ≠ mark w d) : False := by
  have eq := shift_mark w hc hd l.1
  have eq' := shift_mark w hc hd g.1
  have ne : mark w d ≠ mark w (a+π) := by rw [eq,← flip w e]; exact Ne.symm f
  have ne' : mark w (a+π) ≠ mark w (c+π) := by rw [eq,eq']; intro he; exact e (by linarith only [he])
  have hq : q w (a+π) ≤ |nor w (a+π)| := by
    have h : nor w (a+π) = -nor w a := by unfold nor; rw [sin_add_pi,cos_add_pi]; ring
    rw [q_period,h,abs_neg]
    exact bbound w ha ha'
  obtain ⟨hn,pd,pc,_⟩ := double w hc hd r (raise_gap w l) ne ne' hq
  rw [q_period] at pc
  apply opposite_positive w hc g hl hu pc.le pd.le f l.2.2.1 r.2.2.1
  rw [eq] at hn
  unfold rad at hn ⊢
  rw [cos_add_pi,sin_add_pi] at hn
  rw [flip w e]
  linarith only [hn]

set_option maxHeartbeats 600000 in
private lemma four (hc : Critical w) (hd : ¬ Balanced w)
    {a b c d : ℝ} (s : Adjacent w a b) (l : Adjacent w b c)
    (g : Adjacent w c d) (r : Adjacent w d (a+π))
    (ha : -(π/2) ≤ a) (hb : b ≤ 0) (hl : 0 ≤ c) (hu : d ≤ π/2)
    (e : mark w a = mark w b) (f : mark w b ≠ mark w c)
    (k : mark w c ≠ mark w d) : False := by
  have ab := s.2.2.1
  have bc := l.2.2.1
  have cd := g.2.2.1
  have da := r.2.2.1
  have z := gap_no_axis_zero w s (clearB ha hb) (same w hc s.1 s.2.1 e)
  have za : q w a = 0 := z (left_mem_Icc.mpr ab.le)
  have zb : q w b = 0 := z (right_mem_Icc.mpr ab.le)
  have pa : 0 ≤ nor w a := za.ge.trans (sector_bound w ha (by linarith))
  have pb : 0 ≤ nor w b := zb.ge.trans (sector_bound w (by linarith) hb)
  have eq := shift_mark w hc hd s.1
  have ne : mark w d ≠ mark w (a+π) := by rw [eq,e,← flip w f]; exact Ne.symm k
  have l' := (edge w hc l f).1
  have r' := (edge w hc r ne).2.1
  have ea : rad w (a+π) = -rad w a := by unfold rad; rw [sin_add_pi,cos_add_pi]; ring
  have eb : nor w (a+π) = -nor w a := by unfold nor; rw [sin_add_pi,cos_add_pi]; ring
  rw [eq,e,ea,eb,q_period,za,neg_mul_neg,neg_mul_neg] at r'
  rw [zb] at l'
  have cp := cos_nonneg_of_mem_Icc (x := b-a) ⟨by linarith,by linarith⟩
  have sp := sin_pos_of_pos_of_lt_pi (sub_pos.mpr ab) s.2.2.2.1
  have lp := sub_pos.mpr bc
  have rp := sub_pos.mpr da
  have lu := l.2.2.2.1
  have ru := r.2.2.2.1
  have nz (t : ℝ) : mark w b*rad w t ≠ 0 ∨ mark w b*nor w t ≠ 0 := by
    by_contra! hh
    have he : rad w t = 0 ∧ nor w t = 0 := by
      rcases unit_mark w b with m'|m' <;> simpa [m'] using hh
    obtain ⟨u,v⟩ := he
    unfold rad at u
    unfold nor at v
    have ex : dx w = 0 := by
      linear_combination cos t * u - sin t * v - dx w * sin_sq_add_cos_sq t
    have ey : dy w = 0 := by
      linear_combination sin t * u + cos t * v - dy w * sin_sq_add_cos_sq t
    unfold dx at ex
    unfold dy at ey
    exact hd ⟨by linarith only [ex],by linarith only [ey]⟩
  rcases unit_mark w b with m'|m'
  · have pn : 0 ≤ mark w b*nor w b := by rw [m',one_mul]; exact pb
    have hn := switch_negative lp lu (nz b) pn (l'.1.trans pn)
    have pc := (switch_far lp lu hn (l'.1.trans (abs_nonneg _))).trans_le l'.2
    have hn' : mark w b*rad w a ≤ 0 := by
      have h : rad w a = cos (b-a)*rad w b - sin (b-a)*nor w b := by
        conv_lhs => rw [show a = b-(b-a) by ring]
        unfold rad nor
        rw [cos_sub b (b-a),sin_sub b (b-a)]; ring
      rw [h]
      linarith only [mul_nonpos_of_nonneg_of_nonpos cp hn.le,mul_nonneg sp.le pn]
    obtain ⟨_,_,_,u,v⟩ := coeff_pos rp ru
    have pd : 0 ≤ q w d := by
      have p : 0 ≤ mark w b*nor w a := by rw [m',one_mul]; exact pa
      linarith only [r'.2,mul_nonpos_of_nonneg_of_nonpos u.le hn',mul_nonneg v.le p]
    apply opposite_positive w hc g hl hu pc.le pd k bc (by linarith)
    rw [flip w f]; linarith only [hn]
  · have pn : 0 ≤ -(mark w b*nor w a) := by rw [m',neg_one_mul,neg_neg]; exact pa
    have nr : mark w b*rad w a ≠ 0 ∨ -(mark w b*nor w a) ≠ 0 := by
      rcases nz a with h|h
      · exact Or.inl h
      · exact Or.inr (fun he => h (by linarith only [he]))
    have hn := switch_negative rp ru nr pn (r'.1.trans pn)
    have pd := (switch_far rp ru hn (r'.1.trans (abs_nonneg _))).trans_le r'.2
    have hn' : mark w b*rad w b ≤ 0 := by
      have h : rad w b = cos (b-a)*rad w a + sin (b-a)*nor w a := by
        conv_lhs => rw [show b = a+(b-a) by ring]
        unfold rad nor
        rw [cos_add,sin_add]; ring
      rw [h]
      linarith only [mul_nonpos_of_nonneg_of_nonpos cp hn.le,mul_nonneg sp.le pn]
    obtain ⟨_,_,_,u,v⟩ := coeff_pos lp lu
    have pc : 0 ≤ q w c := by
      have p : mark w b*nor w b ≤ 0 := by rw [m',neg_one_mul]; exact neg_nonpos.mpr pb
      linarith only [l'.2,mul_nonpos_of_nonneg_of_nonpos u.le hn',
        mul_nonpos_of_nonneg_of_nonpos v.le p]
    apply opposite_positive w hc g hl hu pc pd.le k (ab.trans bc) da
    rw [flip w f]; linarith only [hn]

private def Flat (x y : ℝ) : Prop :=
  RowLine w x ∧ RowLine w y ∧ x ≤ y ∧ ∀ t ∈ Icc x y, RowLine w t → mark w t = mark w x

private lemma flat_join {x y z : ℝ} (l : Flat w x y) (r : Flat w y z) : Flat w x z := by
  refine ⟨l.1,r.2.1,l.2.2.1.trans r.2.2.1,?_⟩
  intro t ht hr
  rcases le_total t y with h|h
  · exact l.2.2.2 t ⟨ht.1,h⟩ hr
  · exact (r.2.2.2 t ⟨h,ht.2⟩ hr).trans (l.2.2.2 y (right_mem_Icc.mpr l.2.2.1) r.1)

private lemma flat_edge {x y : ℝ} (g : Adjacent w x y) (e : mark w x = mark w y) :
    Flat w x y := by
  refine ⟨g.1,g.2.1,g.2.2.1.le,?_⟩
  rintro t ⟨hl,hu⟩ ht
  rcases hl.eq_or_lt with rfl|a
  · rfl
  rcases hu.eq_or_lt with rfl|b
  · exact e.symm
  exact (g.2.2.2.2 _ ⟨a,b⟩ ht).elim

private lemma flat_shift (hc : Critical w) (hd : ¬ Balanced w) {x y : ℝ}
    (l : Flat w x y) : Flat w (x+π) (y+π) := by
  refine ⟨(rowLine_period w _).mpr l.1,(rowLine_period w _).mpr l.2.1,
    by linarith [l.2.2.1],?_⟩
  rintro t ⟨a,b⟩ hr
  have ht := (rowLine_period w (t-π)).mp (by rwa [sub_add_cancel])
  have e := shift_mark w hc hd ht
  rw [sub_add_cancel,l.2.2.2 _ ⟨by linarith,by linarith⟩ ht] at e
  rw [shift_mark w hc hd l.1,e]

private lemma flat_fan (hc : Critical w) (hd : ¬ Balanced w)
    {x y : ℝ} (g : Adjacent w x y) (h : Flat w y (x+π))
    (p : mark w y = 1) : Fan w y (x+π) := by
  have a := g.2.2.1
  have b := g.2.2.2.1
  have occ (t : ℝ) (ht : t ∈ Icc y (x+π)) (hr : RowLine w t) : Occupied w t := by
    have e := (h.2.2.2 _ ht hr).trans p
    by_contra hn
    norm_num [mark,hn] at e
  refine ⟨by linarith,by linarith,occ y (left_mem_Icc.mpr h.2.2.1) h.1,
    occ _ (right_mem_Icc.mpr h.2.2.1) h.2.1,?_⟩
  intro i hi
  let z : ℂ := ⟨(w i).1,(w i).2⟩
  have nz : z ≠ 0 := by
    intro he
    exact hi (Prod.ext (congrArg Complex.re he) (congrArg Complex.im he))
  obtain ⟨n,ht,_⟩ := existsUnique_sub_zsmul_mem_Ico (show 0 < 2*π by positivity) z.arg x
  let t := z.arg - n • (2*π)
  have he : w i = (‖z‖*cos t,‖z‖*sin t) := by
    unfold t
    rw [Real.cos_periodic.sub_zsmul_eq,Real.sin_periodic.sub_zsmul_eq,
      Complex.norm_mul_cos_arg,Complex.norm_mul_sin_arg]
  have ho : Occupied w t := ⟨i,‖z‖,norm_pos_iff.mpr nz,he⟩
  have ex (u : ℝ) (hu : x ≤ u) (hv : u < x+π) (hr : RowLine w u) :
      u = x ∨ u ∈ Icc y (x+π) := by
    rcases hu.eq_or_lt with e|e
    · exact Or.inl e.symm
    exact Or.inr ⟨next_le w g hr e,hv.le⟩
  have mt : mark w t = 1 := by simp [mark,ho]
  have mx := shift_mark w hc hd g.1
  have me := (h.2.2.2 _ (right_mem_Icc.mpr h.2.2.1) h.2.1).trans p
  change t ∈ Ico x (x+2*π) at ht
  suffices hh : t ∈ Icc y (x+π) from ⟨t,hh,‖z‖,norm_pos_iff.mpr nz,he⟩
  rcases lt_or_ge t (x+π) with l|l
  · rcases ex t ht.1 l (Or.inl ho) with e|e
    · rw [e] at mt
      linarith only [mt,mx,me]
    exact e
  have hr := (rowLine_period w (t-π)).mp (by rw [sub_add_cancel]; exact Or.inl ho)
  rcases ex (t-π) (by linarith) (by linarith [ht.2]) hr with e|e
  · exact ⟨by linarith,by linarith⟩
  have hn := shift_mark w hc hd hr
  rw [sub_add_cancel,mt,h.2.2.2 _ e hr,p] at hn
  norm_num at hn

private lemma cut (hc : Critical w) (hd : ¬ Balanced w) (nf : ¬ ∃ a b, Fan w a b)
    {x y : ℝ} (g : Adjacent w x y) (h : Flat w y (x+π)) : False := by
  rcases unit_mark w y with p|p
  · exact nf ⟨_,_,flat_fan w hc hd g h p⟩
  · exact nf ⟨_,_,flat_fan w hc hd (raise_gap w g) (flat_shift w hc hd h)
      (by rw [shift_mark w hc hd g.2.1,p,neg_neg])⟩

private lemma two_blocks (hc : Critical w) (hd : ¬ Balanced w) (nf : ¬ ∃ a b, Fan w a b)
    {a b c d : ℝ} (s : Flat w a b) (l : Adjacent w b c) (g : Flat w c d)
    (r : Adjacent w d (a+π)) : False := by
  by_cases e : mark w b = mark w c
  · exact cut w hc hd nf r (flat_shift w hc hd (flat_join w (flat_join w s (flat_edge w l e)) g))
  have eq : mark w d = mark w (a+π) := by
    rw [g.2.2.2 d (right_mem_Icc.mpr g.2.2.1) g.2.1,flip w e,shift_mark w hc hd s.1,
      s.2.2.2 b (right_mem_Icc.mpr s.2.2.1) s.2.1]
  exact cut w hc hd nf l (flat_join w (flat_join w g (flat_edge w r eq)) (flat_shift w hc hd s))

private lemma flat_refl {x : ℝ} (h : RowLine w x) : Flat w x x := by
  exact ⟨h,h,le_rfl,fun t ht _ => by rw [le_antisymm ht.2 ht.1]⟩

set_option maxHeartbeats 600000 in
private lemma blocks (hc : Critical w) (hp : HasNonparallel w) (hd : ¬ Balanced w)
    (nf : ¬ ∃ a b, Fan w a b) {a b c d : ℝ} (s : a = b ∨ Adjacent w a b)
    (l : Adjacent w b c) (r : Adjacent w d (a+π))
    (ha : -(π/2) ≤ a) (hb : b ≤ 0) (hl : 0 ≤ c) (hu : d ≤ π/2)
    (hcd : c ≤ d) : False := by
  have ra := (rowLine_period w a).mp r.2.1
  have ab : a ≤ b := s.elim (fun h => h.le) (fun t => t.2.2.1.le)
  have left : mark w a ≠ mark w b → mark w b = mark w c ∧ mark w d = mark w (a+π) := by
    intro h
    have t := s.resolve_left (fun e => h (by rw [e]))
    constructor
    · by_contra ne
      have hh := double w hc hd t l h ne (bbound w (by linarith) hb)
      exact (hh.2.2.2.1 (by linarith)).not_ge (bbound w ha (by linarith))
    · by_contra ne
      have e : mark w (a+π) ≠ mark w (b+π) := by
        rw [shift_mark w hc hd ra,shift_mark w hc hd l.1]; intro he; exact h (by linarith only [he])
      have ht (x : ℝ) (hx : -(π/2) ≤ x) (hx' : x ≤ 0) :
          q w (x+π) ≤ |nor w (x+π)| := by
        have hn : nor w (x+π) = -nor w x := by unfold nor; rw [sin_add_pi,cos_add_pi]; ring
        rw [q_period,hn,abs_neg]
        exact bbound w hx hx'
      have hh := double w hc hd r (raise_gap w t) ne e (ht _ ha (by linarith))
      exact (hh.2.2.2.2 (by linarith)).not_ge (ht _ (by linarith) hb)
  have right (g : Flat w c d) : False := by
    by_cases e : mark w a = mark w b
    · refine two_blocks w hc hd nf ?_ l g r
      rcases s with eq|t
      · rw [eq]; exact flat_refl w l.1
      exact flat_edge w t e
    have t := s.resolve_left (fun eq => e (by rw [eq]))
    obtain ⟨u,v⟩ := left e
    exact cut w hc hd nf t (flat_join w (flat_join w (flat_edge w l u) g) (flat_edge w r v))
  rcases hcd.eq_or_lt with eq|lt
  · apply right; rw [eq]; exact flat_refl w r.1
  rcases apair w hc hp hd l.2.1 r.1 lt hl hu with g|⟨y,u,v⟩
  · by_cases k : mark w c = mark w d
    · exact right (flat_edge w g k)
    have e : mark w a = mark w b := by
      by_contra h
      obtain ⟨i,j⟩ := left h
      rw [shift_mark w hc hd ra,← flip w h,i] at j
      exact k j.symm
    have f : mark w b ≠ mark w c := by
      intro eq
      have ne : mark w d = mark w (a+π) := by rw [flip w k,shift_mark w hc hd ra,e,eq]
      have t : Flat w a b := by
        rcases s with he|t
        · rw [he]; exact flat_refl w l.1
        exact flat_edge w t e
      exact cut w hc hd nf g (flat_join w (flat_edge w r ne)
        (flat_shift w hc hd (flat_join w t (flat_edge w l eq))))
    rcases s with eq|t
    · subst b
      exact three w hc hd l g r ha hb hl hu f k
    exact four w hc hd t l g r ha hb hl hu e f k
  obtain ⟨_,eq,p,_,q'⟩ := atriple w hc hp hd u v hl hu
  have f : mark w b ≠ mark w c := fun j => p.not_ge (equal_sign w hc l j).2
  have k : mark w d ≠ mark w (a+π) := fun j => q'.not_ge (equal_sign w hc r j).1
  by_cases e : mark w a = mark w b
  · exact k (by rw [← eq,flip w f,shift_mark w hc hd ra,e])
  exact f (left e).1

theorem one_switch (hc : Critical w) (hp : HasNonparallel w) (hd : ¬ Balanced w) :
    ∃ a b, Fan w a b := by
  by_contra nf
  obtain ⟨s,hs,hm⟩ := line_table w hp
  obtain ⟨i,hi,j,hj,ne⟩ := Finset.one_lt_card.mp hs
  have hn : s.Nonempty := ⟨i,hi⟩
  let a := s.min' hn
  let d := s.max' hn
  have ma : a ∈ s := s.min'_mem hn
  have md : d ∈ s := s.max'_mem hn
  obtain ⟨⟨ha,ha'⟩,ra⟩ := (hm a).mp ma
  obtain ⟨⟨hd',hu⟩,rd⟩ := (hm d).mp md
  have lo (x : ℝ) (hx : x ∈ s) : a ≤ x := s.min'_le x hx
  have up (x : ℝ) (hx : x ∈ s) : x ≤ d := s.le_max' x hx
  have ad : a < d := by
    by_contra! h
    exact ne (by linarith [lo i hi,lo j hj,up i hi,up j hj])
  have wrap : Adjacent w d (a+π) := by
    refine ⟨rd,(rowLine_period w a).mpr ra,by linarith,by linarith,?_⟩
    rintro t ⟨l,u⟩ ht
    rcases lt_or_ge t (π/2) with h|h
    · exact l.not_ge (up t ((hm t).mpr ⟨⟨hd'.trans l.le,h⟩,ht⟩))
    have hr := (rowLine_period w (t-π)).mp (by rwa [sub_add_cancel])
    have e := lo (t-π) ((hm _).mpr ⟨⟨by linarith,by linarith⟩,hr⟩)
    linarith
  have pair (g : Adjacent w a d) : False :=
    two_blocks w hc hd nf (flat_refl w ra) g (flat_refl w rd) wrap
  rcases le_or_gt d 0 with h|h
  · exact pair (bpair w hc hp hd ra rd ad ha h)
  rcases le_or_gt 0 a with k|k
  · rcases apair w hc hp hd ra rd ad k hu.le with g|⟨y,l,r⟩
    · exact pair g
    exact onlyA w hc hp hd l r wrap k hu.le
  let B := s.filter (fun t => t ≤ 0)
  let A := s.filter (fun t => 0 < t)
  have bn : B.Nonempty := ⟨a,Finset.mem_filter.mpr ⟨ma,k.le⟩⟩
  have an : A.Nonempty := ⟨d,Finset.mem_filter.mpr ⟨md,h⟩⟩
  let b := B.max' bn
  let c := A.min' an
  have mb : b ∈ B := B.max'_mem bn
  have mc : c ∈ A := A.min'_mem an
  obtain ⟨sb,hb⟩ := Finset.mem_filter.mp mb
  obtain ⟨sc,hl⟩ := Finset.mem_filter.mp mc
  have rb := ((hm b).mp sb).2
  have rc := ((hm c).mp sc).2
  have e : a = b ∨ Adjacent w a b := by
    rcases (lo b sb).eq_or_lt with eq|lt
    · exact Or.inl eq
    · exact Or.inr (bpair w hc hp hd ra rb lt ha hb)
  refine blocks w hc hp hd nf e ⟨rb,rc,by linarith,by linarith [lo b sb,up c sc],?_⟩
    wrap ha hb hl.le hu.le (up c sc)
  rintro t ⟨l,u⟩ ht
  have st := (hm t).mpr ⟨⟨by linarith [lo b sb],by linarith [up c sc]⟩,ht⟩
  rcases le_or_gt t 0 with z|z
  · exact l.not_ge (B.le_max' _ (Finset.mem_filter.mpr ⟨st,z⟩))
  · exact u.not_ge (A.min'_le _ (Finset.mem_filter.mpr ⟨st,z⟩))

end ReluTwoTeacher
