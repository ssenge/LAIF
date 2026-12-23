import ReluTwoTeacher.GapShape
import ReluTwoTeacher.GapForce

namespace ReluTwoTeacher

open Real Set

variable {m : ℕ} (w : Fin m → ℝ × ℝ)

theorem gap_start_zero {a b : ℝ} (hg : Adjacent w a b)
    (hm : ZeroMoment (b-a) (fun t => q w (a+t))) (hq : q w a ≤ 0) :
    EqOn (q w) (fun _ => 0) (Icc a b) := by
  have hc : Continuous (fun t => q w (a+t)) := (q_continuous w).comp
    (show Continuous (fun t : ℝ => a+t) by fun_prop)
  rcases zero_moment_endpoints (sub_pos.mpr hg.2.2.1) hg.2.2.2.1 hc hm
      (gap_convex w hg) with hz | hp
  · intro t ht
    have he := hz (show t-a ∈ Icc 0 (b-a) from
      ⟨sub_nonneg.mpr ht.1,sub_le_sub_right ht.2 a⟩)
    simpa only [show a+(t-a) = t by ring] using he
  · have he : 0 < q w a := by simpa only [add_zero] using hp.1
    exact (he.not_ge hq).elim

/-- On a closed first-quadrant interval with equal forces the initial value is nonpositive. -/
theorem sector_start_nonpos {a b : ℝ} (ha : 0 ≤ a) (hb : b ≤ π/2) (hab : a < b)
    (hm : ZeroMoment (b-a) (fun t => q w (a+t))) : q w a ≤ 0 := by
  have hc : Continuous (fun t => q w (a+t)) := (q_continuous w).comp
    (show Continuous (fun t : ℝ => a+t) by fun_prop)
  have hn : ZeroMoment (b-a) (fun t => -q w (a+t)) := by
    intro c
    simp only [neg_mul, intervalIntegral.integral_neg]
    rw [hm c,neg_zero]
  have hp := sub_pos.mpr hab
  rcases zero_moment_endpoints hp (by linarith [pi_pos]) hc.neg hn
      (sector_concave w ha hb) with hz | ht
  · have he : -q w (a+0) = 0 := hz (left_mem_Icc.mpr hp.le)
    rw [add_zero] at he
    linarith
  · have he : 0 < -q w (a+0) := ht.1
    rw [add_zero] at he
    linarith

theorem balanced_anchor (hc : Critical w) (hp : HasNonparallel w) (hd : Balanced w) :
    ∃ a, RowLine w a ∧ q w a ≤ 0 := by
  obtain ⟨s,hcard,hs⟩ := line_table w hp
  obtain ⟨x,hx,y,hy,hne⟩ := Finset.one_lt_card.mp hcard
  have aux (a b : ℝ) (ha : a ∈ s) (hb : b ∈ s) (hab : a < b) : q w a ≤ 0 := by
    obtain ⟨hta,hra⟩ := (hs a).mp ha
    obtain ⟨htb,hrb⟩ := (hs b).mp hb
    rcases le_total a 0 with h | h
    · have he := sector_bound w hta.1 h
      simpa [dx,dy,hd.1,hd.2] using he
    · exact sector_start_nonpos w h htb.2.le hab (balanced_moment w hc hd hra hrb)
  rcases lt_or_gt_of_ne hne with h | h
  · exact ⟨x,((hs x).mp hx).2,aux x y hx hy h⟩
  · exact ⟨y,((hs y).mp hy).2,aux y x hy hx h⟩

/-- Split at an arbitrary interior row, removing it from the finite set of remaining cuts. -/
theorem balanced_interval (hc : Critical w) (hd : Balanced w) (s : Finset ℝ)
    {a b : ℝ} (ha : RowLine w a) (hb : RowLine w b) (hab : a < b) (hu : b-a < π)
    (hs : ∀ t ∈ Ioo a b, RowLine w t → t ∈ s) (hq : q w a ≤ 0) :
    EqOn (q w) (fun _ => 0) (Icc a b) := by
  classical
  induction s using Finset.strongInductionOn generalizing a b with
  | _ s ih =>
    by_cases he : ∃ t ∈ Ioo a b, RowLine w t
    · obtain ⟨t,⟨hat,htb⟩,ht⟩ := he
      have hsub := Finset.erase_ssubset (hs t ⟨hat,htb⟩ ht)
      have hl := @ih _ hsub a t ha ht hat (by linarith)
        (fun x hx hr => Finset.mem_erase.mpr
          ⟨hx.2.ne,hs x ⟨hx.1,hx.2.trans htb⟩ hr⟩) hq
      have hqt : q w t = 0 := hl (right_mem_Icc.mpr hat.le)
      have hr := @ih _ hsub t b ht hb htb (by linarith)
        (fun x hx hr => Finset.mem_erase.mpr
          ⟨hx.1.ne',hs x ⟨hat.trans hx.1,hx.2⟩ hr⟩) hqt.le
      intro x hx
      rcases le_total x t with h | h
      · exact hl (show x ∈ Icc a t from ⟨hx.1,h⟩)
      · exact hr (show x ∈ Icc t b from ⟨h,hx.2⟩)
    · exact gap_start_zero w ⟨ha,hb,hab,hu,fun t ht hr => he ⟨t,ht,hr⟩⟩
        (balanced_moment w hc hd ha hb) hq

theorem balanced_even (hc : Critical w) (hp : HasNonparallel w) (hd : Balanced w) :
    ∀ t, q w t = 0 := by
  obtain ⟨a,ha,hq⟩ := balanced_anchor w hc hp hd
  obtain ⟨s,hs,hm⟩ := line_table_at w a hp
  obtain ⟨x,hx,y,hy,hne⟩ := Finset.one_lt_card.mp hs
  have hex : ∃ b ∈ s, a ≠ b := by
    by_cases he : a = x
    · exact ⟨y,hy,he.symm ▸ hne⟩
    · exact ⟨x,hx,he⟩
  obtain ⟨b,hb,hne'⟩ := hex
  obtain ⟨⟨hle,hu⟩,hr⟩ := (hm b).mp hb
  have hab := lt_of_le_of_ne hle hne'
  have hl := balanced_interval w hc hd s ha hr hab (by linarith)
    (fun t ht h => (hm t).mpr ⟨⟨ht.1.le,ht.2.trans hu⟩,h⟩) hq
  have hqb : q w b = 0 := hl (right_mem_Icc.mpr hab.le)
  have hu' := balanced_interval w hc hd s hr ((rowLine_period w a).mpr ha) hu (by linarith)
    (fun t ht h => (hm t).mpr ⟨⟨(hab.trans ht.1).le,ht.2⟩,h⟩) hqb.le
  intro t
  obtain ⟨n,ht,_⟩ := existsUnique_sub_zsmul_mem_Ico pi_pos t a
  have hper : Function.Periodic (q w) π := q_period w
  rw [← hper.sub_zsmul_eq (x := t) n]
  rcases le_total (t - n • π) b with h | h
  · exact hl (show t - n • π ∈ Icc a b from ⟨ht.1,h⟩)
  · exact hu' (show t - n • π ∈ Icc b (a+π) from ⟨h,ht.2.le⟩)

theorem critical_balanced (hc : Critical w) (hp : HasNonparallel w) (hd : Balanced w)
    (x y : ℝ) : student w x y = teacher x y :=
  eq_of_even_odd w (balanced_even w hc hp hd) hd.1 hd.2 x y

end ReluTwoTeacher
