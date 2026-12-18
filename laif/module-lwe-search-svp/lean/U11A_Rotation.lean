import U11Z_Main
import U11V2_Main

/-!
# Multiplication by the indeterminate

In dimension N = 2M, the slot planes are the kernels of the real quadratic
factors of the shift. The density uses the squared Euclidean norms of
the projections, equal to 2/N times the squared embedding norms.
-/

noncomputable section

open Real MeasureTheory ProbabilityTheory MlweM U11Z

namespace U11A

variable {M k q : ℕ} [NeZero M]

def plane (j : Fin M) : Submodule ℝ (Co (2 * M)) :=
  U11V2.slotSpace (xlin (2 * M)) (cos (theta M j))

lemma plane_map (j : Fin M) : (plane j).map (xlin (2 * M)) = plane j := by
  apply le_antisymm
  · rintro _ ⟨y, hy, rfl⟩
    exact U11V2.R_mem hy
  · intro y hy
    refine ⟨(2 * cos (theta M j)) • y - xlin (2 * M) y,
      (plane j).sub_mem ((plane j).smul_mem _ hy) (U11V2.R_mem hy), ?_⟩
    rw [map_sub, map_smul, U11V2.mem_slot.mp hy, sub_sub_cancel]

lemma projection_x (j : Fin M) (e : Co (2 * M)) :
    (plane j).starProjection (xmul (2 * M) e) =
      xmul (2 * M) ((plane j).starProjection e) := by
  have h := Submodule.starProjection_map_apply (xmul (2 * M)) (plane j) (xmul (2 * M) e)
  rw [LinearIsometryEquiv.symm_apply_apply] at h
  have hm : (plane j).map ((xmul (2 * M)).toLinearEquiv : Co (2 * M) →ₗ[ℝ] Co (2 * M)) =
      plane j := plane_map j
  simpa only [hm] using h

/-- Gaussian density with arbitrary proportionality constant C. -/
def density (r : Fin M → ℝ) (C : ℝ) (e : Co (2 * M)) : ENNReal :=
  ENNReal.ofReal (C * exp (-π * ∑ j, ‖(plane j).starProjection e‖ ^ 2 / r j ^ 2))

theorem density_x (r : Fin M → ℝ) (C : ℝ) (e : Co (2 * M)) :
    density r C (xmul (2 * M) e) = density r C e := by
  simp only [density, projection_x, LinearIsometryEquiv.norm_map]

theorem gaussian_rotation (r : Fin M → ℝ) (C : ℝ) :
    MeasurePreserving (xmul (2 * M)) (volume.withDensity (density r C))
      (volume.withDensity (density r C)) := by
  have h := (xmul (2 * M)).measurePreserving
  refine ⟨h.measurable, ?_⟩
  ext s hs
  rw [Measure.map_apply h.measurable hs, withDensity_apply _ (h.measurable hs),
    withDensity_apply _ hs]
  have hd : Measurable (density r C) := by unfold density; fun_prop
  simpa only [density_x] using h.setLIntegral_comp_preimage hs hd

/-- Multiplication by x on each component of the public row. -/
def keyX (a : Key M k q) : Key M k q :=
  fun t c => if c = 0 then -a t (c - 1) else a t (c - 1)

lemma keyX_bijective : Function.Bijective (keyX (M := M) (k := k) (q := q)) := by
  let g : Key M k q → Key M k q :=
    fun a t c => if c + 1 = 0 then -a t (c + 1) else a t (c + 1)
  have hl : Function.LeftInverse g keyX := by
    intro a
    funext t c
    simp only [g, keyX, add_sub_cancel_right]
    by_cases h : c + 1 = 0 <;> simp [h]
  have hr : Function.RightInverse g keyX := by
    intro a
    funext t c
    simp only [g, keyX, sub_add_cancel]
    by_cases h : c = 0 <;> simp [h]
  exact ⟨hl.injective, hr.surjective⟩

set_option maxHeartbeats 1000000 in
lemma dot_term (i j c : Fin (2 * M)) (u v : ZMod q) :
    (if i.val + j.val = c.val then (if i = 0 then -u else u) * v
     else if i.val + j.val = c.val + 2 * M then -((if i = 0 then -u else u) * v) else 0) =
    (if c = 0 then -1 else 1 : ZMod q) *
      (if (i - 1).val + j.val = (c - 1).val then u * v
       else if (i - 1).val + j.val = (c - 1).val + 2 * M then -(u * v) else 0) := by
  have hM := NeZero.pos M
  rw [val_sub_one (by omega : 2 ≤ 2 * M) i, val_sub_one (by omega : 2 ≤ 2 * M) c]
  have hi : i = 0 ↔ i.val = 0 := Fin.val_eq_zero_iff.symm
  have hc : c = 0 ↔ c.val = 0 := Fin.val_eq_zero_iff.symm
  simp only [hi, hc]
  split_ifs <;> first | omega | simp

set_option maxHeartbeats 800000 in
theorem dot_keyX (a s : Key M k q) (c : Fin (2 * M)) :
    dotCoeff (keyX a) s c = (if c = 0 then -1 else 1 : ZMod q) * dotCoeff a s (c - 1) := by
  unfold dotCoeff
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [Finset.mul_sum]
  conv_rhs => rw [← Equiv.sum_comp (Equiv.subRight (1 : Fin (2 * M)))]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => dot_term i j c (a t (i - 1)) (s t j)

/-- Negacyclic shift on representatives of the torus. -/
def torusX (b : Coeff M) : Coeff M :=
  fun c => if c = 0 then Int.fract (-b (c - 1)) else b (c - 1)

def rotate (y : Sample M k q) : Sample M k q := (keyX y.1, torusX y.2)

lemma fract_neg_fract (x : ℝ) : Int.fract (-Int.fract x) = Int.fract (-x) := by
  simpa using Int.fract_sub_fract (0 : ℝ) x

variable [NeZero q]

lemma neg_phase (a : ZMod q) (z : ℝ) :
    Int.fract (-((a.val : ℝ) / q + z)) = Int.fract (((-a).val : ℝ) / q + -z) := by
  by_cases ha : a = 0
  · simp [ha]
  rw [ZMod.neg_val, if_neg ha, Nat.cast_sub (ZMod.val_lt a).le]
  have hq : (q : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne q
  rw [show ((q : ℝ) - a.val) / q + -z = 1 + -(a.val / (q : ℝ) + z) by
        field_simp
        <;> ring, Int.fract_one_add]

theorem rotate_sample (a s : Key M k q) (e : Co (2 * M)) :
    rotate (sample a s (fun c => e c)) =
      sample (keyX a) s (fun c => xmul (2 * M) e c) := by
  refine Prod.ext rfl (funext fun c => ?_)
  simp only [rotate, torusX, sample, phase, dot_keyX, xmul_apply, sg]
  by_cases hc : c = 0
  · simp only [if_pos hc, neg_one_mul, fract_neg_fract]
    exact neg_phase _ _
  · simp [hc]

lemma rotate_meas : Measurable (rotate (M := M) (k := k) (q := q)) := by
  refine ((measurable_of_finite (keyX (M := M) (k := k) (q := q))).comp measurable_fst).prodMk
    (measurable_pi_iff.mpr fun c => ?_)
  change Measurable fun y : Sample M k q =>
    if c = 0 then Int.fract (-y.2 (c - 1)) else y.2 (c - 1)
  by_cases hc : c = 0
  · simp only [if_pos hc]
    exact ((measurable_pi_apply _).comp measurable_snd).neg.fract
  · simp only [if_neg hc]
    exact (measurable_pi_apply _).comp measurable_snd

theorem keyX_preserving :
    MeasurePreserving keyX (keyLaw M k q) (keyLaw M k q) := by
  classical
  have hm := measurable_of_finite (keyX (M := M) (k := k) (q := q))
  refine ⟨hm, Measure.ext_of_singleton fun a => ?_⟩
  obtain ⟨b, rfl⟩ := keyX_bijective.surjective a
  have he : keyX ⁻¹' ({keyX b} : Set (Key M k q)) = {b} := by
    ext x
    exact keyX_bijective.injective.eq_iff
  rw [Measure.map_apply hm (measurableSet_singleton _), he]
  simp [keyLaw]

end U11A
