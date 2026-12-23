import ReluTwoTeacher.GapSign

namespace ReluTwoTeacher

open Real Set

variable {m : ℕ} (w : Fin m → ℝ × ℝ)

def HasNonparallel : Prop :=
  ∃ i j, (w i).1 * (w j).2 - (w i).2 * (w j).1 ≠ 0

def Balanced : Prop := (∑ i, (w i).1) = 1 ∧ (∑ i, (w i).2) = 1

def Occupied (t : ℝ) : Prop :=
  ∃ (i : Fin m) (r : ℝ), 0 < r ∧ w i = (r * cos t, r * sin t)

def RowLine (t : ℝ) : Prop := Occupied w t ∨ Occupied w (t+π)

def Adjacent (a b : ℝ) : Prop :=
  RowLine w a ∧ RowLine w b ∧ a < b ∧ b-a < π ∧ ∀ t ∈ Ioo a b, ¬ RowLine w t

def Fan (a b : ℝ) : Prop :=
  a < b ∧ b-a < π ∧ Occupied w a ∧ Occupied w b ∧
  ∀ i, w i ≠ 0 → ∃ t ∈ Icc a b, ∃ r : ℝ, 0 < r ∧ w i = (r*cos t,r*sin t)

def Axis (t : ℝ) : Prop := sin t = 0 ∨ cos t = 0

def TwoInside (a b : ℝ) : Prop :=
  ∃ x ∈ Ioo a b, ∃ y ∈ Ioo a b, x < y ∧ Axis x ∧ Axis y

noncomputable def dx : ℝ := 1 - ∑ i, (w i).1
noncomputable def dy : ℝ := 1 - ∑ i, (w i).2

noncomputable def normalPart (z : ℝ × ℝ) (t : ℝ) : ℝ :=
  -z.1 * sin t + z.2 * cos t

theorem q_continuous : Continuous (q w) := by
  unfold q
  fun_prop

theorem q_period (t : ℝ) : q w (t+π) = q w t := by
  have he (z : ℝ × ℝ) :
      -z.1 * -sin t + z.2 * -cos t = -(-z.1 * sin t + z.2 * cos t) := by ring
  simp only [q, sin_add_pi, cos_add_pi, he, abs_neg]

theorem rowLine_iff (t : ℝ) :
    RowLine w t ↔ ∃ i, w i ≠ 0 ∧ normalPart (w i) t = 0 := by
  have aux (i : Fin m) (r : ℝ) (hr : r ≠ 0) (he : w i = (r*cos t,r*sin t)) :
      w i ≠ 0 ∧ normalPart (w i) t = 0 := by
    constructor
    · intro hz
      have hx : r*cos t = 0 := congrArg Prod.fst (he.symm.trans hz)
      have hy : r*sin t = 0 := congrArg Prod.snd (he.symm.trans hz)
      have hs := sin_sq_add_cos_sq t
      rw [(mul_eq_zero.mp hx).resolve_left hr, (mul_eq_zero.mp hy).resolve_left hr] at hs
      norm_num at hs
    · rw [he]
      simp only [normalPart]
      ring
  constructor
  · rintro (⟨i,r,hr,he⟩ | ⟨i,r,hr,he⟩)
    · exact ⟨i,aux i r hr.ne' he⟩
    · simp only [cos_add_pi,sin_add_pi,mul_neg] at he
      exact ⟨i,aux i (-r) (neg_lt_zero.mpr hr).ne (by simpa only [neg_mul] using he)⟩
  · rintro ⟨i,hi,hz⟩
    let r := (w i).1*cos t + (w i).2*sin t
    unfold normalPart at hz
    have he : w i = (r*cos t,r*sin t) := by
      apply Prod.ext
      · change (w i).1 = r*cos t
        unfold r
        linear_combination -(w i).1 * sin_sq_add_cos_sq t - sin t * hz
      · change (w i).2 = r*sin t
        unfold r
        linear_combination -(w i).2 * sin_sq_add_cos_sq t + cos t * hz
    rcases lt_trichotomy r 0 with hr | hr | hr
    · right
      refine ⟨i,-r,neg_pos.mpr hr,?_⟩
      simpa only [cos_add_pi,sin_add_pi,neg_mul_neg] using he
    · exfalso
      apply hi
      change w i = (0, 0)
      simpa only [hr, zero_mul] using he
    · exact Or.inl ⟨i,r,hr,he⟩

theorem rowLine_period (t : ℝ) : RowLine w (t+π) ↔ RowLine w t := by
  have he (z : ℝ × ℝ) : normalPart z (t+π) = -normalPart z t := by
    unfold normalPart
    rw [sin_add_pi,cos_add_pi]
    ring
  simp [rowLine_iff, he]

private lemma normal_zeros {z : ℝ × ℝ} (hz : z ≠ 0) {x y : ℝ}
    (hx : normalPart z x = 0) (hy : normalPart z y = 0)
    (hl : -π < x-y) (hu : x-y < π) : x = y := by
  unfold normalPart at hx hy
  have he : sin (x-y) = 0 := by
    by_contra hn
    apply hz
    apply Prod.ext
    · change z.1 = 0
      refine (mul_eq_zero.mp (show z.1 * sin (x-y) = 0 from ?_)).resolve_right hn
      rw [sin_sub]
      linear_combination cos x * hy - cos y * hx
    · change z.2 = 0
      refine (mul_eq_zero.mp (show z.2 * sin (x-y) = 0 from ?_)).resolve_right hn
      rw [sin_sub]
      linear_combination sin x * hy - sin y * hx
  exact sub_eq_zero.mp ((sin_eq_zero_iff_of_lt_of_lt hl hu).mp he)

private lemma normal_root (z : ℝ × ℝ) (a : ℝ) :
    ∃ t ∈ Ico a (a+π), normalPart z t = 0 := by
  have hc : Continuous (normalPart z) := by unfold normalPart; fun_prop
  have he : normalPart z (a+π) = -normalPart z a := by
    unfold normalPart
    rw [sin_add_pi,cos_add_pi]
    ring
  have hab : a ≤ a+π := by linarith [pi_pos]
  have hex : ∃ t ∈ Icc a (a+π), normalPart z t = 0 := by
    rcases le_total (normalPart z a) 0 with hn | hn
    · exact intermediate_value_Icc hab hc.continuousOn
        (show (0:ℝ) ∈ Icc (normalPart z a) (normalPart z (a+π)) from ⟨hn,by linarith⟩)
    · exact intermediate_value_Icc' hab hc.continuousOn
        (show (0:ℝ) ∈ Icc (normalPart z (a+π)) (normalPart z a) from ⟨by linarith,hn⟩)
  obtain ⟨t,⟨ht,hu⟩,hz⟩ := hex
  rcases hu.eq_or_lt with h | h
  · rw [h] at hz
    exact ⟨a,⟨le_rfl,by linarith [pi_pos]⟩,by linarith⟩
  · exact ⟨t,⟨ht,h⟩,hz⟩

/-- A table on any half-open interval of length π, retaining one copy of each row line. -/
theorem line_table_at (a : ℝ) (hp : HasNonparallel w) :
    ∃ s : Finset ℝ, 2 ≤ s.card ∧ ∀ t, t ∈ s ↔ t ∈ Ico a (a+π) ∧ RowLine w t := by
  classical
  have hex (i : Fin m) := normal_root (w i) a
  choose t ht hz using hex
  let s := (Finset.univ.filter (fun i => w i ≠ 0)).image t
  have hs (x : ℝ) : x ∈ s ↔ x ∈ Ico a (a+π) ∧ RowLine w x := by
    rw [rowLine_iff]
    constructor
    · intro hx
      obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hx
      exact ⟨ht i,i,(Finset.mem_filter.mp hi).2,hz i⟩
    · rintro ⟨⟨hx,hx'⟩,i,hi,he⟩
      exact Finset.mem_image.mpr ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi⟩,
        normal_zeros hi (hz i) he (by linarith [(ht i).1]) (by linarith [(ht i).2])⟩
  refine ⟨s,Finset.one_lt_card.mpr ?_,hs⟩
  obtain ⟨i,j,hij⟩ := hp
  have hi : w i ≠ 0 := by intro he; simp [he] at hij
  have hj : w j ≠ 0 := by intro he; simp [he] at hij
  have mem (k : Fin m) (hk : w k ≠ 0) : t k ∈ s :=
    (hs _).mpr ⟨ht k,(rowLine_iff w _).mpr ⟨k,hk,hz k⟩⟩
  refine ⟨t i,mem i hi,t j,mem j hj,?_⟩
  intro he
  have h₁ := hz i
  have h₂ := hz j
  rw [he] at h₁
  unfold normalPart at h₁ h₂
  have hsin : sin (t j) = 0 := by
    refine (mul_eq_zero.mp (show ((w i).1 * (w j).2 - (w i).2 * (w j).1) *
      sin (t j) = 0 from ?_)).resolve_left hij
    linear_combination (w i).2 * h₂ - (w j).2 * h₁
  have hcos : cos (t j) = 0 := by
    refine (mul_eq_zero.mp (show ((w i).1 * (w j).2 - (w i).2 * (w j).1) *
      cos (t j) = 0 from ?_)).resolve_left hij
    linear_combination (w i).1 * h₂ - (w j).1 * h₁
  have hsq := sin_sq_add_cos_sq (t j)
  rw [hsin,hcos] at hsq
  norm_num at hsq

theorem line_table (hp : HasNonparallel w) :
    ∃ s : Finset ℝ, 2 ≤ s.card ∧ ∀ t, t ∈ s ↔ t ∈ Ico (-(π/2)) (π/2) ∧ RowLine w t := by
  have ht := line_table_at w (-(π/2)) hp
  rw [show -(π/2)+π = π/2 by ring] at ht
  exact ht

end ReluTwoTeacher
