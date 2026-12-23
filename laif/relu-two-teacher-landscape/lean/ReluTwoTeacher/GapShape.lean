import ReluTwoTeacher.GapLines

namespace ReluTwoTeacher

open Real Set

theorem sineConvex_congr {h : ℝ} {f g : ℝ → ℝ} (hf : SineConvex h f)
    (he : EqOn f g (Icc 0 h)) : SineConvex h g := by
  intro x y z hx hxy hyz hz
  rw [← he (show y ∈ Icc 0 h from ⟨by linarith,by linarith⟩),
    ← he (show x ∈ Icc 0 h from ⟨hx,by linarith⟩),
    ← he (show z ∈ Icc 0 h from ⟨by linarith,hz⟩)]
  exact hf x y z hx hxy hyz hz

theorem sineConvex_sum {ι : Type*} (s : Finset ι) {h : ℝ} (f : ι → ℝ → ℝ)
    (hf : ∀ i, SineConvex h (f i)) : SineConvex h (fun t => ∑ i ∈ s, f i t) := by
  intro x y z hx hxy hyz hz
  simp only [Finset.sum_mul, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun i _ => hf i x y z hx hxy hyz hz

theorem gap_fixed_sign {f : ℝ → ℝ} {h : ℝ} (hc : Continuous f)
    (hn : ∀ x ∈ Ioo 0 h, f x ≠ 0) :
    (∀ x ∈ Icc 0 h, 0 ≤ f x) ∨ (∀ x ∈ Icc 0 h, f x ≤ 0) := by
  by_contra! he
  obtain ⟨⟨x,hx,hx'⟩,⟨y,hy,hy'⟩⟩ := he
  have aux (c : ℝ) (he₁ : x ≤ c ∧ c ≤ y ∨ y ≤ c ∧ c ≤ x)
      (hz : f c = 0) : False := by
    have h₁ : x ≠ c := fun eq => hx'.ne (eq.symm ▸ hz)
    have h₂ : y ≠ c := fun eq => hy'.ne' (eq.symm ▸ hz)
    refine hn c ?_ hz
    rcases he₁ with ⟨hxc,hcy⟩ | ⟨hyc,hcx⟩
    · exact ⟨hx.1.trans_lt (lt_of_le_of_ne hxc h₁),
        (lt_of_le_of_ne hcy h₂.symm).trans_le hy.2⟩
    · exact ⟨hy.1.trans_lt (lt_of_le_of_ne hyc h₂),
        (lt_of_le_of_ne hcx h₁.symm).trans_le hx.2⟩
  rcases le_total x y with hxy | hyx
  · obtain ⟨c,ht,hz⟩ := intermediate_value_Icc hxy hc.continuousOn
      (show (0:ℝ) ∈ Icc (f x) (f y) from ⟨hx'.le,hy'.le⟩)
    exact aux c (Or.inl ht) hz
  · obtain ⟨c,ht,hz⟩ := intermediate_value_Icc' hyx hc.continuousOn
      (show (0:ℝ) ∈ Icc (f x) (f y) from ⟨hx'.le,hy'.le⟩)
    exact aux c (Or.inr ht) hz

private lemma normal_shift (z : ℝ × ℝ) (a t : ℝ) :
    normalPart z (a+t) =
      normalPart z a * cos t + (-z.1*cos a - z.2*sin a) * sin t := by
  unfold normalPart
  rw [sin_add,cos_add]
  ring

variable {m : ℕ} (w : Fin m → ℝ × ℝ)

private lemma row_wave {a b : ℝ} (hg : Adjacent w a b) (i : Fin m) :
    ∃ u v : ℝ, ∀ t ∈ Icc 0 (b-a), |normalPart (w i) (a+t)| = u*cos t + v*sin t := by
  by_cases hi : w i = 0
  · exact ⟨0,0,fun t _ => by simp [hi,normalPart]⟩
  have hc : Continuous (fun t => normalPart (w i) (a+t)) := by unfold normalPart; fun_prop
  have hn (t : ℝ) (ht : t ∈ Ioo 0 (b-a)) : normalPart (w i) (a+t) ≠ 0 := by
    intro he
    exact hg.2.2.2.2 (a+t) ⟨by linarith [ht.1],by linarith [ht.2]⟩
      ((rowLine_iff w _).mpr ⟨i,hi,he⟩)
  rcases gap_fixed_sign hc hn with hs | hs
  · refine ⟨normalPart (w i) a, -(w i).1*cos a - (w i).2*sin a, ?_⟩
    intro t ht
    have hn' : 0 ≤ normalPart (w i) (a+t) := hs t ht
    rw [abs_of_nonneg hn',normal_shift]
  · refine ⟨-normalPart (w i) a, -(-(w i).1*cos a - (w i).2*sin a), ?_⟩
    intro t ht
    have hn' : normalPart (w i) (a+t) ≤ 0 := hs t ht
    rw [abs_of_nonpos hn',normal_shift]
    ring

theorem gap_shape {a b : ℝ} (hg : Adjacent w a b) :
    ∃ u v : ℝ, ∀ t ∈ Icc 0 (b-a), q w (a+t) =
      |cos (a+t)| + |sin (a+t)| + (u*cos t + v*sin t) := by
  choose u v huv using row_wave w hg
  refine ⟨-(∑ i, u i), -(∑ i, v i), ?_⟩
  intro t ht
  have he : (∑ i, |normalPart (w i) (a+t)|) = (∑ i, u i)*cos t + (∑ i, v i)*sin t := by
    rw [Finset.sum_mul,Finset.sum_mul,← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => huv i t ht
  unfold normalPart at he
  unfold q
  rw [he]
  ring

theorem gap_convex {a b : ℝ} (hg : Adjacent w a b) :
    SineConvex (b-a) (fun t => q w (a+t)) := by
  obtain ⟨u,v,he⟩ := gap_shape w hg
  have hh := hg.2.2.2.1
  refine sineConvex_congr (sineConvex_add (sineConvex_add
    (sineConvex_abs _ (cos a) (-sin a) hh) (sineConvex_abs _ (sin a) (cos a) hh))
    (sineConvex_wave _ u v)) ?_
  intro t ht
  simp only [he t ht, cos_add, sin_add, neg_mul, sub_eq_add_neg]

theorem sector_concave {a b : ℝ} (ha : 0 ≤ a) (hb : b ≤ π/2) :
    SineConvex (b-a) (fun t => -q w (a+t)) := by
  have hh : b-a < π := by linarith [pi_pos]
  have hs (i : Fin m) :
      SineConvex (b-a) (fun t => |normalPart (w i) (a+t)|) := by
    refine sineConvex_congr (sineConvex_abs _ (normalPart (w i) a)
      (-(w i).1*cos a - (w i).2*sin a) hh) ?_
    intro t _
    simp only [normal_shift]
  refine sineConvex_congr (sineConvex_add
    (sineConvex_sum Finset.univ (fun i t => |normalPart (w i) (a+t)|) hs)
    (sineConvex_wave _ (-cos a - sin a) (sin a - cos a))) ?_
  intro t ht
  have hl : 0 ≤ a+t := by linarith [ht.1]
  have hu : a+t ≤ π/2 := by linarith [ht.2]
  have hk := cos_nonneg_of_mem_Icc (x := a+t) ⟨by linarith [pi_pos],hu⟩
  have hj := sin_nonneg_of_nonneg_of_le_pi hl (by linarith [pi_pos])
  change (∑ i, |normalPart (w i) (a+t)|) +
    ((-cos a - sin a)*cos t + (sin a - cos a)*sin t) = -q w (a+t)
  unfold q normalPart
  rw [abs_of_nonneg hk,abs_of_nonneg hj,cos_add,sin_add]
  ring

end ReluTwoTeacher
