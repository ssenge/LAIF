import ReluTwoTeacher.FanCases
import ReluTwoTeacher.FanSwitch
import ReluTwoTeacher.GapBalanced
import ReluTwoTeacher.GapBounds
import ReluTwoTeacher.GapTeachers

namespace ReluTwoTeacher

open Real Set

variable {m : ℕ} (w : Fin m → ℝ × ℝ)

/-- Opposite occupied directions force the signed row sum to equal the teacher sum. -/
theorem balanced_of_opposite (hc : Critical w) {a : ℝ}
    (ha : Occupied w a) (hb : Occupied w (a+π)) : Balanced w := by
  obtain ⟨hx,hy⟩ := occupied_force w hc hb
  obtain ⟨hu,hv⟩ := opposite_force w hc ha
  unfold dx at hu
  unfold dy at hv
  constructor <;> linarith only [hx,hy,hu,hv]

theorem critical_opposite (hc : Critical w) (hp : HasNonparallel w) {a : ℝ}
    (ha : Occupied w a) (hb : Occupied w (a+π)) (x y : ℝ) :
    student w x y = teacher x y :=
  critical_balanced w hc hp (balanced_of_opposite w hc ha hb) x y

theorem fan_nonparallel {a b : ℝ} (hf : Fan w a b) : HasNonparallel w := by
  obtain ⟨hab,hu,⟨i,r,hr,hi⟩,⟨j,s,hs,hj⟩,_⟩ := hf
  refine ⟨i,j,?_⟩
  rw [hi,hj]
  change r*cos a * (s*sin b) - r*sin a * (s*cos b) ≠ 0
  have he := mul_pos (mul_pos hr hs) (sin_pos_of_pos_of_lt_pi (sub_pos.mpr hab) hu)
  rw [sin_sub] at he
  exact ne_of_gt (by linarith only [he])

/-- If the teacher is inactive on all exterior normals the exterior energy is zero. -/
theorem balanced_of_inactive (hc : Critical w) {a b : ℝ} (hf : Fan w a b)
    (hz : ∀ t ∈ Icc b (a+π), teacher (-sin t) (cos t) = 0) : Balanced w := by
  have hi : (∫ t in b..(a+π), teacher (-sin t) (cos t) ^ 2) =
      ∫ _ in b..(a+π), (0:ℝ) := by
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le (show b ≤ a+π by linarith [hf.2.1])]
    intro t ht
    simp [hz t ht]
  have he := (exterior w hc hf).2
  rw [hi,intervalIntegral.integral_zero,mul_zero] at he
  have hx : dx w = 0 := sq_eq_zero_iff.mp
    (by linarith only [he,sq_nonneg (dx w),sq_nonneg (dy w)])
  have hy : dy w = 0 := sq_eq_zero_iff.mp
    (by linarith only [he,sq_nonneg (dx w),sq_nonneg (dy w)])
  unfold dx at hx
  unfold dy at hy
  exact ⟨by linarith only [hx], by linarith only [hy]⟩

/-- A fan containing both positive teacher directions has zero residual. -/
theorem critical_fan_positive (hc : Critical w) {a b : ℝ} (hf : Fan w a b)
    (ha : a ≤ 0) (hb : π/2 ≤ b) (x y : ℝ) : student w x y = teacher x y := by
  refine critical_balanced w hc (fan_nonparallel w hf) (balanced_of_inactive w hc hf ?_) x y
  intro t ht
  have hl := hb.trans ht.1
  have hu : t ≤ π := by linarith [ht.2]
  have hs := sin_nonneg_of_nonneg_of_le_pi (pi_div_two_pos.le.trans hl) hu
  have hk := cos_nonpos_of_pi_div_two_le_of_le hl (by linarith [pi_pos])
  unfold teacher relu
  rw [max_eq_right (neg_nonpos.mpr hs),max_eq_right hk,zero_add]

theorem critical_nonparallel {m : ℕ} (w : Fin m → ℝ × ℝ) (hc : Critical w) (hp : ∃ i j, (w i).1 * (w j).2 - (w i).2 * (w j).1 ≠ 0) (x y : ℝ) : student w x y = teacher x y := by
  apply critical_balanced w hc hp
  by_contra hd
  obtain ⟨a,b,hf⟩ := one_switch w hc hp hd
  apply hd
  by_cases ht : TwoInside a b
  · exact fan_two w hc hf ht
  by_cases he : ∃ t ∈ Ioo a b, Axis t
  · exact fan_one w hc hf he ht
  exact fan_empty w hc hf (fun t h e => he ⟨t,h,e⟩)

theorem theoremA {m : ℕ} (w : Fin m → ℝ × ℝ) (hc : Critical w) (h : (∃ i, w i = 0) ∨ ∃ i j, (w i).1 * (w j).2 - (w i).2 * (w j).1 ≠ 0) (x y : ℝ) : student w x y = teacher x y := by
  rcases h with hz | hp
  · exact zero_row w hc hz x y
  · exact critical_nonparallel w hc hp x y

end ReluTwoTeacher
