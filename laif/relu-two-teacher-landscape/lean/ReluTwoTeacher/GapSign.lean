import ReluTwoTeacher.Defs

namespace ReluTwoTeacher

open Real Set MeasureTheory intervalIntegral

/-- Convexity after dividing by the centered cosine and taking the centered tangent
as abscissa, with the positive denominators cleared. -/
def SineConvex (h : ℝ) (f : ℝ → ℝ) : Prop :=
  ∀ x y z : ℝ, 0 ≤ x → x < y → y < z → z ≤ h →
    f y * sin (z-x) ≤ f x * sin (z-y) + f z * sin (y-x)

/-- Vanishing of both sinusoidal moments. -/
def ZeroMoment (h : ℝ) (f : ℝ → ℝ) : Prop :=
  ∀ c : ℝ, (∫ t in (0:ℝ)..h, f t * sin (t-c)) = 0

private lemma wave_chord (x y z u v : ℝ) :
    (u*cos y + v*sin y) * sin (z-x) =
      (u*cos x + v*sin x) * sin (z-y) + (u*cos z + v*sin z) * sin (y-x) := by
  simp only [sin_sub]
  ring

theorem sineConvex_wave (h u v : ℝ) :
    SineConvex h (fun t => u * cos t + v * sin t) := by
  intro x y z _ _ _ _
  exact (wave_chord x y z u v).le

theorem sineConvex_abs (h u v : ℝ) (hh : h < π) :
    SineConvex h (fun t => |u * cos t + v * sin t|) := by
  intro x y z hx hxy hyz hz
  have hs : ∀ a b : ℝ, 0 ≤ a → a < b → b ≤ h → 0 < sin (b-a) := by
    intro a b ha hab hb
    exact sin_pos_of_pos_of_lt_pi (sub_pos.mpr hab) (by linarith)
  have he := (congrArg (fun r : ℝ => |r|) (wave_chord x y z u v)).le.trans
    (abs_add_le _ _)
  simpa only [abs_mul, abs_of_pos (hs x z hx (hxy.trans hyz) hz),
    abs_of_pos (hs y z (by linarith) hyz hz), abs_of_pos (hs x y hx hxy (by linarith))]
    using he

theorem sineConvex_add {h : ℝ} {f g : ℝ → ℝ}
    (hf : SineConvex h f) (hg : SineConvex h g) :
    SineConvex h (fun t => f t + g t) := by
  intro x y z hx hxy hyz hz
  linarith only [hf x y z hx hxy hyz hz, hg x y z hx hxy hyz hz]

private lemma vanishes_of_integral {h : ℝ} {g : ℝ → ℝ} (hp : 0 < h)
    (hc : Continuous g) (hi : (∫ t in (0:ℝ)..h, g t) = 0)
    (hg : ∀ x ∈ Ioo 0 h, 0 ≤ g x) : EqOn g (fun _ => 0) (Icc 0 h) := by
  have hle : Icc (0:ℝ) h ⊆ {x | 0 ≤ g x} := by
    rw [← closure_Ioo hp.ne]
    exact closure_minimal (fun x hx => hg x hx) (isClosed_le continuous_const hc)
  intro x hx
  refine le_antisymm (le_of_not_gt ?_) (hle hx)
  intro hpos
  have hi' := intervalIntegral.integral_pos hp hc.continuousOn
    (fun t ht => hle (Ioc_subset_Icc_self ht)) ⟨x, hx, hpos⟩
  exact hi'.ne' hi

/-- A nonzero sine test of zero integral has witnesses of both signs in the interior. -/
theorem moment_test_sign {h : ℝ} {f : ℝ → ℝ} (hp : 0 < h)
    (hc : Continuous f) (hm : ZeroMoment h f) (c : ℝ)
    (hn : ∃ t ∈ Icc 0 h, f t * sin (t-c) ≠ 0) :
    (∃ x ∈ Ioo 0 h, f x * sin (x-c) < 0) ∧
    (∃ y ∈ Ioo 0 h, 0 < f y * sin (y-c)) := by
  obtain ⟨t, ht, hne⟩ := hn
  have hcont : Continuous (fun x => f x * sin (x-c)) := by fun_prop
  constructor
  · by_contra! hge
    exact hne (vanishes_of_integral hp hcont (hm c) hge ht)
  · by_contra! hle
    have hi : (∫ x in (0:ℝ)..h, -(f x * sin (x-c))) = 0 := by
      rw [intervalIntegral.integral_neg, hm c, neg_zero]
    have he := vanishes_of_integral hp hcont.neg hi
      (fun x hx => neg_nonneg.mpr (hle x hx)) ht
    apply hne
    change -(f t * sin (t-c)) = 0 at he
    linarith only [he]

theorem zero_moment_sign {h : ℝ} {f : ℝ → ℝ}
    (hp : 0 < h) (hh : h < π) (hc : Continuous f) (hm : ZeroMoment h f)
    (hn : ¬ EqOn f (fun _ => 0) (Icc 0 h)) :
    (∃ x ∈ Ioo 0 h, f x < 0) ∧ (∃ y ∈ Ioo 0 h, 0 < f y) := by
  have hs (x : ℝ) (hx : x ∈ Ioo 0 h) : 0 < sin (x-0) := by
    rw [sub_zero]
    exact sin_pos_of_pos_of_lt_pi hx.1 (hx.2.trans hh)
  have hex : ∃ t ∈ Ioo 0 h, f t ≠ 0 := by
    by_contra! he
    have hz : EqOn f (fun _ => 0) (Ioo 0 h) := fun x hx => he x hx
    apply hn
    rw [← closure_Ioo hp.ne]
    exact hz.closure hc continuous_const
  obtain ⟨t, ht, hne⟩ := hex
  obtain ⟨⟨x,hx,hx'⟩,⟨y,hy,hy'⟩⟩ := moment_test_sign hp hc hm 0
    ⟨t, Ioo_subset_Icc_self ht, mul_ne_zero hne (hs t ht).ne'⟩
  constructor
  · refine ⟨x,hx,lt_of_not_ge ?_⟩
    exact fun h0 => hx'.not_ge (mul_nonneg h0 (hs x hx).le)
  · refine ⟨y,hy,lt_of_not_ge ?_⟩
    exact fun h0 => hy'.not_ge (mul_nonpos_of_nonpos_of_nonneg h0 (hs y hy).le)

theorem zero_moment_endpoints {h : ℝ} {f : ℝ → ℝ}
    (hp : 0 < h) (hh : h < π) (hc : Continuous f) (hm : ZeroMoment h f)
    (hv : SineConvex h f) :
    EqOn f (fun _ => 0) (Icc 0 h) ∨ (0 < f 0 ∧ 0 < f h) := by
  refine or_iff_not_imp_left.mpr fun hn => ?_
  obtain ⟨⟨x,hx,hx'⟩,⟨y,hy,hy'⟩⟩ := zero_moment_sign hp hh hc hm hn
  have hex : ∃ c ∈ Ioo 0 h, f c = 0 := by
    rcases le_total x y with hxy | hyx
    · obtain ⟨c, htc, hfc⟩ := intermediate_value_Icc hxy hc.continuousOn
        (show (0:ℝ) ∈ Icc (f x) (f y) from ⟨hx'.le,hy'.le⟩)
      exact ⟨c, ⟨hx.1.trans_le htc.1, htc.2.trans_lt hy.2⟩, hfc⟩
    · obtain ⟨c, htc, hfc⟩ := intermediate_value_Icc' hyx hc.continuousOn
        (show (0:ℝ) ∈ Icc (f x) (f y) from ⟨hx'.le,hy'.le⟩)
      exact ⟨c, ⟨hy.1.trans_le htc.1, htc.2.trans_lt hx.2⟩, hfc⟩
  obtain ⟨c, ⟨hc0,hch⟩, hfc⟩ := hex
  have hs (a b : ℝ) (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ h) :
      0 < sin (b-a) := sin_pos_of_pos_of_lt_pi (sub_pos.mpr hab) (by linarith)
  have hsg (t : ℝ) (ht : t ∈ Ioo 0 h) (htc : t < c) : sin (t-c) < 0 :=
    sin_neg_of_neg_of_neg_pi_lt (sub_neg.mpr htc) (by linarith [ht.1])
  have hne : sin (x-c) ≠ 0 := by
    rcases lt_trichotomy x c with hlt | heq | hgt
    · exact (hsg x hx hlt).ne
    · exact False.elim (hx'.ne ((congrArg f heq).trans hfc))
    · exact (hs c x hc0.le hgt hx.2.le).ne'
  obtain ⟨⟨u,hu,hu'⟩,⟨v,hv',hv''⟩⟩ := moment_test_sign hp hc hm c
    ⟨x, Ioo_subset_Icc_self hx, mul_ne_zero hx'.ne hne⟩
  have hsc := hs 0 c le_rfl hc0 hch.le
  have hsh := hs c h hc0.le hch le_rfl
  constructor
  · by_contra! hf
    rcases lt_trichotomy u c with hlt | heq | hgt
    · have hq := hv 0 u c le_rfl hu.1 hlt hch.le
      rw [hfc, zero_mul, add_zero] at hq
      have hfu : f u ≤ 0 := nonpos_of_mul_nonpos_left
        (hq.trans (mul_nonpos_of_nonpos_of_nonneg hf (hs u c hu.1.le hlt hch.le).le)) hsc
      exact hu'.not_ge (mul_nonneg_of_nonpos_of_nonpos hfu (hsg u hu hlt).le)
    · simp [heq] at hu'
    · have hq := hv 0 c u le_rfl hc0 hgt hu.2.le
      rw [hfc, zero_mul] at hq
      have hnp := mul_nonpos_of_nonpos_of_nonneg hf (hs c u hc0.le hgt hu.2.le).le
      have hfu : 0 ≤ f u := nonneg_of_mul_nonneg_left (by linarith only [hq, hnp]) hsc
      exact hu'.not_ge (mul_nonneg hfu (hs c u hc0.le hgt hu.2.le).le)
  · by_contra! hf
    rcases lt_trichotomy v c with hlt | heq | hgt
    · have hq := hv v c h hv'.1.le hlt hch le_rfl
      rw [hfc, zero_mul] at hq
      have hnp := mul_nonpos_of_nonpos_of_nonneg hf (hs v c hv'.1.le hlt hch.le).le
      have hfv : 0 ≤ f v := nonneg_of_mul_nonneg_left (by linarith only [hq, hnp]) hsh
      exact hv''.not_ge (mul_nonpos_of_nonneg_of_nonpos hfv (hsg v hv' hlt).le)
    · simp [heq] at hv''
    · have hq := hv c v h hc0.le hgt hv'.2 le_rfl
      rw [hfc, zero_mul, zero_add] at hq
      have hfv : f v ≤ 0 := nonpos_of_mul_nonpos_left
        (hq.trans (mul_nonpos_of_nonpos_of_nonneg hf (hs c v hc0.le hgt hv'.2.le).le)) hsh
      exact hv''.not_ge (mul_nonpos_of_nonpos_of_nonneg hfv (hs c v hc0.le hgt hv'.2.le).le)

end ReluTwoTeacher
