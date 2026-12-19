import Mathlib
import MlweM
import U11M6g_Slot

/-!
# Concrete four-dimensional negacyclic slot model

For `N = 4` and `n = 4`, the negacyclic shift `R_0` on `ℝ^4` satisfies `R_0^4 = -1` and is
orthogonal. Its slot-0 projection is `p_0 = (1/2) + (√2/4)(R_0 - R_0^3)`, with idempotent
`e_0 = p_0 (1, 0, 0, 0)` of norm `1 / √2`.

Constructs:
- `Γ_good4`: a self-adjoint operator commuting with `R = R_0 ⊕ R_0`, with trace `tr(E_0 Γ) = 2`
  and all three terms of the slot identity nonzero at `μ = 1`.
- `Γ_swap4`: a self-adjoint operator satisfying `E_0 Γ E_0 = 0 = (1/2) tr(E_0 Γ) E_0` that fails
  to commute with `R` and maps `(0, e_0)` into slot 1, violating the slot identity.
- `Γ_proj1_4`: the orthogonal projection onto `(0, (1, 0, 0, 0))`, which fails to commute with `R`
  and violates the slot identity.
-/

noncomputable section

open scoped RealInnerProductSpace
open U11G

namespace U11M6

/-- The negacyclic shift `x` on `ℝ^4`. -/
def R0_4 : RN 4 →ₗ[ℝ] RN 4 := MlweM.xlin 4

lemma R0_4_zero (v : RN 4) : R0_4 v 0 = -v 3 := by
  change MlweM.sg (0 : Fin 4) * v ((0 : Fin 4) - 1) = -v 3
  have h : (0 : Fin 4) - 1 = 3 := by decide
  rw [h]; simp [MlweM.sg]

lemma R0_4_one (v : RN 4) : R0_4 v 1 = v 0 := by
  change MlweM.sg (1 : Fin 4) * v ((1 : Fin 4) - 1) = v 0
  have h : (1 : Fin 4) - 1 = 0 := by decide
  have hne : (1 : Fin 4) ≠ 0 := by decide
  rw [h]; simp [MlweM.sg, hne]

lemma R0_4_two (v : RN 4) : R0_4 v 2 = v 1 := by
  change MlweM.sg (2 : Fin 4) * v ((2 : Fin 4) - 1) = v 1
  have h : (2 : Fin 4) - 1 = 1 := by decide
  have hne : (2 : Fin 4) ≠ 0 := by decide
  rw [h]; simp [MlweM.sg, hne]

lemma R0_4_three (v : RN 4) : R0_4 v 3 = v 2 := by
  change MlweM.sg (3 : Fin 4) * v ((3 : Fin 4) - 1) = v 2
  have h : (3 : Fin 4) - 1 = 2 := by decide
  have hne : (3 : Fin 4) ≠ 0 := by decide
  rw [h]; simp [MlweM.sg, hne]

lemma fin4_cases (c : Fin 4) : c = 0 ∨ c = 1 ∨ c = 2 ∨ c = 3 := by
  revert c
  decide

lemma fin4_eq {u v : RN 4} (h0 : u 0 = v 0) (h1 : u 1 = v 1) (h2 : u 2 = v 2) (h3 : u 3 = v 3) :
    u = v := by
  ext c
  rcases fin4_cases c with rfl | rfl | rfl | rfl <;> assumption

lemma pw4_apply (i j : Fin 4) : MlweM.pw 4 i j = if j = i then 1 else 0 := by
  simp [MlweM.pw, PiLp.single_apply]

lemma R0_4_pow2_apply (v : RN 4) : (R0_4 ^ 2) v = R0_4 (R0_4 v) := by
  rw [pow_two]; rfl

lemma R0_4_pow3_apply (v : RN 4) : (R0_4 ^ 3) v = R0_4 (R0_4 (R0_4 v)) := by
  rw [pow_three]; rfl

lemma R0_4_mul_pow3 (v : RN 4) : R0_4 ((R0_4 ^ 3) v) = (R0_4 ^ 4) v :=
  (LinearMap.congr_fun (pow_succ' R0_4 3) v).symm

lemma R0_4_pow3_mul (v : RN 4) : (R0_4 ^ 3) (R0_4 v) = (R0_4 ^ 4) v :=
  (LinearMap.congr_fun (pow_succ R0_4 3) v).symm

lemma R0_4_pow4_apply (v : RN 4) : (R0_4 ^ 4) v = -v := by
  rw [← R0_4_mul_pow3, R0_4_pow3_apply]
  apply fin4_eq <;> simp [R0_4_zero, R0_4_one, R0_4_two, R0_4_three]

lemma R0_4_orth (a b : RN 4) : inner ℝ (R0_4 a) (R0_4 b) = inner ℝ a b :=
  (MlweM.xmul 4).inner_map_map a b

lemma inner_R0_4_left (a b : RN 4) : inner ℝ (R0_4 a) b = inner ℝ a (-((R0_4 ^ 3) b)) := by
  have h : R0_4 (-((R0_4 ^ 3) b)) = b := by
    rw [map_neg, R0_4_mul_pow3, R0_4_pow4_apply, neg_neg]
  conv_lhs => rw [← h]
  exact R0_4_orth a (-((R0_4 ^ 3) b))

lemma inner_R0_4_pow3_left (a b : RN 4) : inner ℝ ((R0_4 ^ 3) a) b = inner ℝ a (-(R0_4 b)) := by
  have h1 := inner_R0_4_left b a
  rw [inner_neg_right] at h1
  rw [inner_neg_right, real_inner_comm (R0_4 b) a, h1, neg_neg, real_inner_comm]

lemma cos_theta_4_0 : Real.cos (U11V2.theta 4 0) = Real.sqrt 2 / 2 := by
  unfold U11V2.theta
  rw [show Real.pi * (2 * ((0 : ℕ) : ℝ) + 1) / (4 : ℕ) = Real.pi / 4 by push_cast; ring]
  exact Real.cos_pi_div_four

/-- Orthogonal projection onto slot 0 of `ℝ^4` for `R_0`. -/
def p0_4 : RN 4 →ₗ[ℝ] RN 4 :=
  (1 / 2 : ℝ) • (1 : RN 4 →ₗ[ℝ] RN 4) + (Real.sqrt 2 / 4 : ℝ) • (R0_4 - R0_4 ^ 3)

/-- Orthogonal projection onto slot 1 of `ℝ^4` for `R_0`. -/
def p1_4 : RN 4 →ₗ[ℝ] RN 4 := (1 : RN 4 →ₗ[ℝ] RN 4) - p0_4

lemma p0_4_apply (v : RN 4) :
    p0_4 v = (1 / 2 : ℝ) • v + (Real.sqrt 2 / 4 : ℝ) • (R0_4 v - (R0_4 ^ 3) v) := rfl

lemma p1_4_apply (v : RN 4) : p1_4 v = v - p0_4 v := rfl

lemma p0_4_isSymmetric : p0_4.IsSymmetric := by
  intro a b
  simp only [p0_4_apply, inner_add_left, inner_add_right, real_inner_smul_left,
    real_inner_smul_right, inner_sub_left, inner_sub_right, inner_R0_4_left,
    inner_R0_4_pow3_left, inner_neg_right]
  ring

lemma R0_4_sub_pow3_sq (v : RN 4) :
    (R0_4 - R0_4 ^ 3) ((R0_4 - R0_4 ^ 3) v) = (2 : ℝ) • v := by
  have h1 : R0_4 ((R0_4 ^ 3) v) = -v := by
    rw [R0_4_mul_pow3, R0_4_pow4_apply]
  have h2 : (R0_4 ^ 3) (R0_4 v) = -v := by
    rw [R0_4_pow3_mul, R0_4_pow4_apply]
  have h3 : (R0_4 ^ 3) ((R0_4 ^ 3) v) = -(R0_4 (R0_4 v)) := by
    have : (R0_4 ^ 3) ((R0_4 ^ 3) v) = (R0_4 ^ 2) ((R0_4 ^ 4) v) := by
      have hm : (R0_4 ^ 3) * (R0_4 ^ 3) = (R0_4 ^ 2) * (R0_4 ^ 4) := by
        rw [← pow_add, ← pow_add]
      exact LinearMap.congr_fun hm v
    rw [this, R0_4_pow4_apply, map_neg, R0_4_pow2_apply]
  simp only [LinearMap.sub_apply, map_sub, h1, h2, h3]
  module

lemma p0_4_idem (v : RN 4) : p0_4 (p0_4 v) = p0_4 v := by
  have hsq : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  have hc1 : (1 / 2 : ℝ) * (1 / 2) + (Real.sqrt 2 / 4) * ((Real.sqrt 2 / 4) * 2) = 1 / 2 := by
    nlinarith [hsq]
  have hc2 : (1 / 2 : ℝ) * (Real.sqrt 2 / 4) + (Real.sqrt 2 / 4) * (1 / 2) = Real.sqrt 2 / 4 := by
    ring
  set D : RN 4 →ₗ[ℝ] RN 4 := R0_4 - R0_4 ^ 3
  have hD : D (D v) = (2 : ℝ) • v := R0_4_sub_pow3_sq v
  calc p0_4 (p0_4 v)
      = (1 / 2 : ℝ) • ((1 / 2 : ℝ) • v + (Real.sqrt 2 / 4 : ℝ) • D v) +
          (Real.sqrt 2 / 4 : ℝ) • D ((1 / 2 : ℝ) • v + (Real.sqrt 2 / 4 : ℝ) • D v) := rfl
    _ = ((1 / 2 : ℝ) * (1 / 2) + (Real.sqrt 2 / 4) * ((Real.sqrt 2 / 4) * 2)) • v +
          ((1 / 2 : ℝ) * (Real.sqrt 2 / 4) + (Real.sqrt 2 / 4) * (1 / 2)) • D v := by
        rw [map_add, map_smul, map_smul, hD]
        module
    _ = (1 / 2 : ℝ) • v + (Real.sqrt 2 / 4 : ℝ) • D v := by rw [hc1, hc2]
    _ = p0_4 v := rfl

lemma p0_4_comm_R0_4 (v : RN 4) : p0_4 (R0_4 v) = R0_4 (p0_4 v) := by
  have h3 : (R0_4 ^ 3) (R0_4 v) = R0_4 ((R0_4 ^ 3) v) := by
    have hm : (R0_4 ^ 3) * R0_4 = R0_4 * (R0_4 ^ 3) := by
      rw [← pow_succ, ← pow_succ']
    exact LinearMap.congr_fun hm v
  simp only [p0_4_apply, map_add, map_smul, map_sub, h3]

lemma p0_4_p1_4 (v : RN 4) : p0_4 (p1_4 v) = 0 := by
  rw [p1_4_apply, map_sub, p0_4_idem, sub_self]

lemma p1_4_p0_4 (v : RN 4) : p1_4 (p0_4 v) = 0 := by
  rw [p1_4_apply, p0_4_idem, sub_self]

lemma p0_4_mem_slot (v : RN 4) :
    p0_4 v ∈ U11V2.slotSpace R0_4 (Real.cos (U11V2.theta 4 0)) := by
  rw [cos_theta_4_0, U11V2.mem_slot]
  have hsq : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  have h4 : R0_4 ((R0_4 ^ 3) v) = -v := by
    rw [R0_4_mul_pow3, R0_4_pow4_apply]
  have hR1 : R0_4 (p0_4 v) =
      (Real.sqrt 2 / 4 : ℝ) • v + (1 / 2 : ℝ) • R0_4 v + (Real.sqrt 2 / 4 : ℝ) • R0_4 (R0_4 v) := by
    rw [p0_4_apply, map_add, map_smul, map_smul, map_sub, h4]
    module
  have hR2 : R0_4 (R0_4 (p0_4 v)) =
      (Real.sqrt 2 / 4 : ℝ) • R0_4 v + (1 / 2 : ℝ) • R0_4 (R0_4 v) +
        (Real.sqrt 2 / 4 : ℝ) • (R0_4 ^ 3) v := by
    rw [hR1, map_add, map_add, map_smul, map_smul, map_smul, ← R0_4_pow3_apply]
  have hc0 : (2 * (Real.sqrt 2 / 2)) * (Real.sqrt 2 / 4) - 1 / 2 = 0 := by nlinarith [hsq]
  have hc1 : (2 * (Real.sqrt 2 / 2)) * (1 / 2) - Real.sqrt 2 / 4 = Real.sqrt 2 / 4 := by ring
  have hc2 : (2 * (Real.sqrt 2 / 2)) * (Real.sqrt 2 / 4) = 1 / 2 := by nlinarith [hsq]
  rw [hR2, hR1, p0_4_apply]
  calc (Real.sqrt 2 / 4 : ℝ) • R0_4 v + (1 / 2 : ℝ) • R0_4 (R0_4 v) +
        (Real.sqrt 2 / 4 : ℝ) • (R0_4 ^ 3) v
      = ((2 * (Real.sqrt 2 / 2)) * (Real.sqrt 2 / 4) - 1 / 2) • v +
          ((2 * (Real.sqrt 2 / 2)) * (1 / 2) - Real.sqrt 2 / 4) • R0_4 v +
          ((2 * (Real.sqrt 2 / 2)) * (Real.sqrt 2 / 4)) • R0_4 (R0_4 v) +
          (Real.sqrt 2 / 4 : ℝ) • (R0_4 ^ 3) v := by
        rw [hc0, hc1, hc2, zero_smul, zero_add]
    _ = (2 * (Real.sqrt 2 / 2)) •
          ((Real.sqrt 2 / 4 : ℝ) • v + (1 / 2 : ℝ) • R0_4 v +
            (Real.sqrt 2 / 4 : ℝ) • R0_4 (R0_4 v)) -
          ((1 / 2 : ℝ) • v + (Real.sqrt 2 / 4 : ℝ) • (R0_4 v - (R0_4 ^ 3) v)) := by
        module

lemma p0_4_eq_self {v : RN 4}
    (hv : v ∈ U11V2.slotSpace R0_4 (Real.cos (U11V2.theta 4 0))) : p0_4 v = v := by
  rw [cos_theta_4_0, U11V2.mem_slot] at hv
  have hsq : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  have h2 : R0_4 (R0_4 v) = Real.sqrt 2 • R0_4 v - v := by
    have : 2 * (Real.sqrt 2 / 2) = Real.sqrt 2 := by ring
    rwa [this] at hv
  have h3 : (R0_4 ^ 3) v = R0_4 v - Real.sqrt 2 • v := by
    rw [R0_4_pow3_apply, h2, map_sub, map_smul, h2]
    have hc : Real.sqrt 2 * Real.sqrt 2 - 1 = 1 := by linarith
    calc Real.sqrt 2 • (Real.sqrt 2 • R0_4 v - v) - R0_4 v
        = (Real.sqrt 2 * Real.sqrt 2 - 1) • R0_4 v - Real.sqrt 2 • v := by module
      _ = R0_4 v - Real.sqrt 2 • v := by rw [hc, one_smul]
  have hc : (1 / 2 : ℝ) + (Real.sqrt 2 / 4) * Real.sqrt 2 = 1 := by nlinarith [hsq]
  rw [p0_4_apply, h3]
  calc (1 / 2 : ℝ) • v + (Real.sqrt 2 / 4 : ℝ) • (R0_4 v - (R0_4 v - Real.sqrt 2 • v))
      = ((1 / 2 : ℝ) + (Real.sqrt 2 / 4) * Real.sqrt 2) • v := by module
    _ = v := by rw [hc, one_smul]

/-- Powers of `R_0` on the first standard basis vector `pw 4 0`. -/
lemma R0_4_pw0_1 : R0_4 (MlweM.pw 4 0) = MlweM.pw 4 1 := by
  apply fin4_eq <;> simp [R0_4_zero, R0_4_one, R0_4_two, R0_4_three, MlweM.pw]

lemma R0_4_pw0_2 : (R0_4 ^ 2) (MlweM.pw 4 0) = MlweM.pw 4 2 := by
  rw [R0_4_pow2_apply, R0_4_pw0_1]
  apply fin4_eq <;> simp [R0_4_zero, R0_4_one, R0_4_two, R0_4_three, MlweM.pw]

lemma R0_4_pw0_3 : (R0_4 ^ 3) (MlweM.pw 4 0) = MlweM.pw 4 3 := by
  have h : (R0_4 ^ 3) (MlweM.pw 4 0) = R0_4 ((R0_4 ^ 2) (MlweM.pw 4 0)) :=
    LinearMap.congr_fun (pow_succ' R0_4 2) (MlweM.pw 4 0)
  rw [h, R0_4_pw0_2]
  apply fin4_eq <;> simp [R0_4_zero, R0_4_one, R0_4_two, R0_4_three, MlweM.pw]

/-- The slot-0 idempotent `e_0 = p_0 (1, 0, 0, 0)` in `ℝ^4`. -/
def e4 : RN 4 := p0_4 (MlweM.pw 4 0)

/-- The slot-1 idempotent `e_1 = p_1 (1, 0, 0, 0)` in `ℝ^4`. -/
def e1_4 : RN 4 := p1_4 (MlweM.pw 4 0)

lemma e4_eq : e4 = (1 / 2 : ℝ) • MlweM.pw 4 0 +
    (Real.sqrt 2 / 4 : ℝ) • (MlweM.pw 4 1 - MlweM.pw 4 3) := by
  simp only [e4, p0_4_apply, R0_4_pw0_1, R0_4_pw0_3]

lemma e4_0 : e4 0 = 1 / 2 := by simp [e4_eq, MlweM.pw]
lemma e4_1 : e4 1 = Real.sqrt 2 / 4 := by simp [e4_eq, MlweM.pw]
lemma e4_2 : e4 2 = 0 := by simp [e4_eq, MlweM.pw]
lemma e4_3 : e4 3 = -(Real.sqrt 2 / 4) := by simp [e4_eq, MlweM.pw]

lemma e1_4_eq : e1_4 = MlweM.pw 4 0 - e4 := rfl

lemma e1_4_0 : e1_4 0 = 1 / 2 := by
  rw [e1_4_eq, PiLp.sub_apply, pw4_apply, e4_0]
  norm_num

lemma e1_4_1 : e1_4 1 = -(Real.sqrt 2 / 4) := by
  rw [e1_4_eq, PiLp.sub_apply, pw4_apply, e4_1]
  simp

lemma e1_4_2 : e1_4 2 = 0 := by
  rw [e1_4_eq, PiLp.sub_apply, pw4_apply, e4_2]
  simp

lemma e1_4_3 : e1_4 3 = Real.sqrt 2 / 4 := by
  rw [e1_4_eq, PiLp.sub_apply, pw4_apply, e4_3]
  simp

lemma inner_e4_e4 : inner ℝ e4 e4 = 1 / 2 := by
  have hsq : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  rw [PiLp.inner_apply, Fin.sum_univ_four]
  simp only [Real.inner_apply, e4_0, e4_1, e4_2, e4_3]
  nlinarith [hsq]

lemma inner_e4_e1_4 : inner ℝ e4 e1_4 = 0 := by
  have hsq : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  rw [PiLp.inner_apply, Fin.sum_univ_four]
  simp only [Real.inner_apply, e4_0, e4_1, e4_2, e4_3, e1_4_0, e1_4_1, e1_4_2, e1_4_3]
  nlinarith [hsq]

lemma inner_e4_pw0 : inner ℝ e4 (MlweM.pw 4 0) = 1 / 2 := by
  rw [PiLp.inner_apply, Fin.sum_univ_four]
  simp [e4_0, MlweM.pw]

lemma e4_norm : Real.sqrt ((4 : ℕ) / 2 : ℝ) * ‖e4‖ = 1 := by
  have h1 : ‖e4‖ ^ 2 = 1 / 2 := by
    rw [← real_inner_self_eq_norm_sq, inner_e4_e4]
  have hsq : (Real.sqrt ((4 : ℕ) / 2 : ℝ) * ‖e4‖) ^ 2 = 1 ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by norm_num), h1]
    norm_num
  have hnn : 0 ≤ Real.sqrt ((4 : ℕ) / 2 : ℝ) * ‖e4‖ :=
    mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)
  nlinarith [hsq, hnn]

lemma e4_ne_zero : e4 ≠ 0 := by
  intro h
  have := congrArg (fun v : RN 4 => v 0) h
  rw [e4_0, PiLp.zero_apply] at this
  norm_num at this

lemma e1_4_ne_zero : e1_4 ≠ 0 := by
  intro h
  have := congrArg (fun v : RN 4 => v 0) h
  rw [e1_4_0, PiLp.zero_apply] at this
  norm_num at this

/-- Slot-0 projection on `VS 4` as a continuous linear map. -/
def Pi4 : VS 4 →L[ℝ] VS 4 := LinearMap.toContinuousLinearMap p0_4

lemma Pi4_sa : IsSelfAdjoint Pi4 :=
  ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.2 p0_4_isSymmetric

lemma Pi4_idem : Pi4 ∘L Pi4 = Pi4 := by
  apply ContinuousLinearMap.ext
  intro v
  exact p0_4_idem v

/-- Action of `moduleT R0_4 u` on `e4`, `e1_4`, and `pw 4 0`. -/
lemma moduleT_e4 (u : VS 4) : moduleT R0_4 u e4 = Pi4 u := by
  rw [moduleT_apply, Fin.sum_univ_four]
  have hv0 : (0 : Fin 4).val = 0 := rfl
  have hv1 : (1 : Fin 4).val = 1 := rfl
  have hv2 : (2 : Fin 4).val = 2 := rfl
  have hv3 : (3 : Fin 4).val = 3 := rfl
  rw [hv0, hv1, hv2, hv3, pow_zero, pow_one, Module.End.one_apply, e4_0, e4_1, e4_2, e4_3,
    zero_smul, add_zero]
  change (1 / 2 : ℝ) • u + (Real.sqrt 2 / 4 : ℝ) • R0_4 u +
      (-(Real.sqrt 2 / 4 : ℝ)) • (R0_4 ^ 3) u = p0_4 u
  rw [p0_4_apply]
  module

lemma moduleIp4_e4 (u w : VS 4) : inner ℝ (moduleIp R0_4 u w) e4 = inner ℝ w (Pi4 u) := by
  rw [moduleIp_inner, moduleT_e4]

lemma moduleT_e1_4 (u : VS 4) : moduleT R0_4 u e1_4 = p1_4 u := by
  rw [moduleT_apply, Fin.sum_univ_four]
  have hv0 : (0 : Fin 4).val = 0 := rfl
  have hv1 : (1 : Fin 4).val = 1 := rfl
  have hv2 : (2 : Fin 4).val = 2 := rfl
  have hv3 : (3 : Fin 4).val = 3 := rfl
  rw [hv0, hv1, hv2, hv3, pow_zero, pow_one, Module.End.one_apply, e1_4_0, e1_4_1, e1_4_2, e1_4_3,
    zero_smul, add_zero]
  change (1 / 2 : ℝ) • u + (-(Real.sqrt 2 / 4 : ℝ)) • R0_4 u +
      (Real.sqrt 2 / 4 : ℝ) • (R0_4 ^ 3) u = p1_4 u
  rw [p1_4_apply, p0_4_apply]
  module

lemma moduleT_pw0 (u : VS 4) : moduleT R0_4 u (MlweM.pw 4 0) = u := by
  rw [moduleT_apply, Fin.sum_univ_four]
  simp [pw4_apply]

/-- Block-diagonal rotation `R_4 = R_0 ⊕ R_0` on `ES 4 4`. -/
def R4 : ES 4 4 →ₗ[ℝ] ES 4 4 where
  toFun x := WithLp.toLp 2 (R0_4 (WithLp.ofLp x).1, R0_4 (WithLp.ofLp x).2)
  map_add' x y := by apply es_ext <;> simp
  map_smul' c x := by apply es_ext <;> simp

@[simp] lemma R4_apply (x : ES 4 4) :
    R4 x = WithLp.toLp 2 (R0_4 (WithLp.ofLp x).1, R0_4 (WithLp.ofLp x).2) := rfl

lemma R4_pow_apply (k : ℕ) (x : ES 4 4) :
    (R4 ^ k) x = WithLp.toLp 2 ((R0_4 ^ k) (WithLp.ofLp x).1, (R0_4 ^ k) (WithLp.ofLp x).2) := by
  induction k with
  | zero =>
    apply es_ext <;> simp
  | succ k ih =>
    rw [pow_succ', pow_succ', Module.End.mul_apply, ih, R4_apply]
    apply es_ext <;> simp [Module.End.mul_apply]

lemma R4_pow4 : R4 ^ 4 = -1 := by
  apply LinearMap.ext
  intro x
  rw [R4_pow_apply, R0_4_pow4_apply, R0_4_pow4_apply]
  apply es_ext <;> simp

lemma R4_orth (a b : ES 4 4) : inner ℝ (R4 a) (R4 b) = inner ℝ a b := by
  simp only [R4_apply, WithLp.prod_inner_apply, R0_4_orth]

lemma R4_split : Commute R4 (projR 4 4).toLinearMap := by
  apply LinearMap.ext
  intro x
  apply es_ext <;> simp [Module.End.mul_apply]

/-- The slot-0 projection `P_4 = p_0 ⊕ p_0` on `ES 4 4`. -/
def P4 : ES 4 4 →ₗ[ℝ] ES 4 4 where
  toFun x := WithLp.toLp 2 (p0_4 (WithLp.ofLp x).1, p0_4 (WithLp.ofLp x).2)
  map_add' x y := by apply es_ext <;> simp
  map_smul' c x := by apply es_ext <;> simp

@[simp] lemma P4_apply (x : ES 4 4) :
    P4 x = WithLp.toLp 2 (p0_4 (WithLp.ofLp x).1, p0_4 (WithLp.ofLp x).2) := rfl

lemma hP4 : U11V2.IsOrthProj P4 (U11V2.slotSpace R4 (Real.cos (U11V2.theta 4 0))) := by
  refine ⟨?_, ?_, ?_⟩
  · intro x
    rw [U11V2.mem_slot]
    have h1 := U11V2.mem_slot.1 (p0_4_mem_slot (WithLp.ofLp x).1)
    have h2 := U11V2.mem_slot.1 (p0_4_mem_slot (WithLp.ofLp x).2)
    apply es_ext
    · simpa only [P4_apply, R4_apply, WithLp.ofLp_sub, WithLp.ofLp_smul, WithLp.ofLp_toLp,
        Prod.fst_sub, Prod.smul_fst] using h1
    · simpa only [P4_apply, R4_apply, WithLp.ofLp_sub, WithLp.ofLp_smul, WithLp.ofLp_toLp,
        Prod.snd_sub, Prod.smul_snd] using h2
  · intro y hy
    rw [U11V2.mem_slot] at hy
    have h1 : (WithLp.ofLp y).1 ∈ U11V2.slotSpace R0_4 (Real.cos (U11V2.theta 4 0)) := by
      rw [U11V2.mem_slot]
      have := congrArg (fun z => (WithLp.ofLp z).1) hy
      simpa only [R4_apply, WithLp.ofLp_sub, WithLp.ofLp_smul, WithLp.ofLp_toLp,
        Prod.fst_sub, Prod.smul_fst] using this
    have h2 : (WithLp.ofLp y).2 ∈ U11V2.slotSpace R0_4 (Real.cos (U11V2.theta 4 0)) := by
      rw [U11V2.mem_slot]
      have := congrArg (fun z => (WithLp.ofLp z).2) hy
      simpa only [R4_apply, WithLp.ofLp_sub, WithLp.ofLp_smul, WithLp.ofLp_toLp,
        Prod.snd_sub, Prod.smul_snd] using this
    apply es_ext
    · exact p0_4_eq_self h1
    · exact p0_4_eq_self h2
  · intro a b
    simp only [P4_apply, WithLp.prod_inner_apply]
    rw [p0_4_isSymmetric (WithLp.ofLp a).1 (WithLp.ofLp b).1,
      p0_4_isSymmetric (WithLp.ofLp a).2 (WithLp.ofLp b).2]

/-- First standard coordinate vector `(0, (1, 0, 0, 0))` in `ES 4 4`. -/
def e_coord4 : ES 4 4 := WithLp.toLp 2 ((0 : VS 4), MlweM.pw 4 0)

lemma he_coord4 : (WithLp.ofLp e_coord4).1 = 0 := rfl

lemma hnoise4 (r : RN 4) : WithLp.toLp 2 ((0 : VS 4), r) ∈ U11V2.coordPart R4 e_coord4 := by
  have hiter : ∀ k : Fin 4, WithLp.toLp 2 ((0 : VS 4), MlweM.pw 4 k) = (⇑R4)^[k.val] e_coord4 := by
    intro k
    rw [← Module.End.pow_apply, R4_pow_apply]
    simp only [e_coord4, WithLp.ofLp_toLp, map_zero]
    apply es_ext
    · rfl
    · change MlweM.pw 4 k = (R0_4 ^ k.val) (MlweM.pw 4 0)
      rcases fin4_cases k with rfl | rfl | rfl | rfl
      · simp
      · simp [R0_4_pw0_1]
      · simp [R0_4_pw0_2]
      · simp [R0_4_pw0_3]
  have hr : r = ∑ k : Fin 4, r k • MlweM.pw 4 k := by
    apply fin4_eq <;> simp [Fin.sum_univ_four, pw4_apply]
  have hvec : WithLp.toLp 2 ((0 : VS 4), r) =
      ∑ k : Fin 4, r k • WithLp.toLp 2 ((0 : VS 4), MlweM.pw 4 k) := by
    rw [Fin.sum_univ_four]
    apply es_ext
    · simp
    · simp only [WithLp.ofLp_add, WithLp.ofLp_smul, Prod.snd_add, Prod.smul_snd]
      rw [Fin.sum_univ_four] at hr
      exact hr
  rw [hvec]
  refine Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ _ ?_
  rw [hiter k]
  exact Submodule.subset_span ⟨k.val, rfl⟩

/-- The slot-0 noise projection `E_0 = 0 ⊕ p_0` on `ES 4 4`. -/
def Ei4 : ES 4 4 →L[ℝ] ES 4 4 :=
  (toES 4 4).toContinuousLinearMap ∘L
    ((0 : ES 4 4 →L[ℝ] VS 4).prod (Pi4 ∘L WithLp.sndL 2 ℝ (VS 4) (RN 4)))

@[simp] lemma Ei4_apply (x : ES 4 4) :
    Ei4 x = WithLp.toLp 2 ((0 : VS 4), p0_4 (WithLp.ofLp x).2) := rfl

lemma hEi4 : U11V2.IsOrthProj Ei4.toLinearMap ((U11V2.coordPart R4 e_coord4).map P4) := by
  refine ⟨?_, ?_, ?_⟩
  · intro x
    refine Submodule.mem_map.2 ⟨WithLp.toLp 2 ((0 : VS 4), (WithLp.ofLp x).2), hnoise4 _, ?_⟩
    apply es_ext <;> simp
  · intro y hy
    obtain ⟨z, hz, rfl⟩ := Submodule.mem_map.1 hy
    have hz0 : (WithLp.ofLp z).1 = 0 := coordPart_fst_eq_zero R4_split he_coord4 hz
    apply es_ext
    · change (0 : VS 4) = p0_4 (WithLp.ofLp z).1
      rw [hz0, map_zero]
    · change p0_4 (p0_4 (WithLp.ofLp z).2) = p0_4 (WithLp.ofLp z).2
      exact p0_4_idem _
  · intro a b
    simp only [ContinuousLinearMap.coe_coe, Ei4_apply, WithLp.prod_inner_apply,
      inner_zero_left, inner_zero_right, zero_add]
    exact p0_4_isSymmetric _ _

lemma Ei4_e4 : Ei4 (WithLp.toLp 2 ((0 : VS 4), e4)) = WithLp.toLp 2 ((0 : VS 4), e4) := by
  apply es_ext
  · rfl
  · exact p0_4_idem (MlweM.pw 4 0)

lemma Ei4_idem : Ei4 ∘L Ei4 = Ei4 := by
  apply ContinuousLinearMap.ext
  intro x
  apply es_ext
  · rfl
  · exact p0_4_idem (WithLp.ofLp x).2

/-- Trace of an operator on `ES 4 4` expanded in the standard product orthonormal basis. -/
lemma trE_eq_sum4 (T : ES 4 4 →L[ℝ] ES 4 4) :
    trE T =
      (∑ i : Fin 4, inner ℝ (MlweM.pw 4 i)
        (WithLp.ofLp (T (WithLp.toLp 2 (MlweM.pw 4 i, (0 : RN 4))))).1) +
      (∑ j : Fin 4, inner ℝ (MlweM.pw 4 j)
        (WithLp.ofLp (T (WithLp.toLp 2 ((0 : VS 4), MlweM.pw 4 j)))).2) := by
  unfold trE
  let b := (EuclideanSpace.basisFun (Fin 4) ℝ).prod (EuclideanSpace.basisFun (Fin 4) ℝ)
  rw [LinearMap.trace_eq_sum_inner T.toLinearMap b, Fintype.sum_sum_type]
  congr 1
  · refine Finset.sum_congr rfl fun i _ => ?_
    simp [b, OrthonormalBasis.prod_apply, EuclideanSpace.basisFun_apply, MlweM.pw,
      WithLp.prod_inner_apply]
  · refine Finset.sum_congr rfl fun j _ => ?_
    simp [b, OrthonormalBasis.prod_apply, EuclideanSpace.basisFun_apply, MlweM.pw,
      WithLp.prod_inner_apply]

lemma inner_pw_p0_4 (j : Fin 4) : inner ℝ (MlweM.pw 4 j) (p0_4 (MlweM.pw 4 j)) = 1 / 2 := by
  have hinner : ∀ v : RN 4, inner ℝ (MlweM.pw 4 j) v = v j := by
    intro v
    rw [PiLp.inner_apply]
    simp [pw4_apply]
  rw [hinner, p0_4_apply]
  rcases fin4_cases j with rfl | rfl | rfl | rfl <;>
    simp [R0_4_zero, R0_4_one, R0_4_two, R0_4_three, R0_4_pow3_apply, pw4_apply]

lemma trE_Ei4 : trE Ei4 = 2 := by
  rw [trE_eq_sum4]
  simp only [Ei4_apply, WithLp.ofLp_toLp, inner_zero_right, Finset.sum_const_zero, zero_add,
    inner_pw_p0_4]
  rw [Fin.sum_univ_four]
  norm_num

/-! ### Three concrete self-adjoint operators on `ES 4 4` -/

/-- A self-adjoint operator commuting with `R_4`, defined by `(v, r) ↦ (p_0 r, p_0 v + p_0 r)`. -/
def Γ_good4 : ES 4 4 →L[ℝ] ES 4 4 :=
  (toES 4 4).toContinuousLinearMap ∘L
    ((Pi4 ∘L WithLp.sndL 2 ℝ (VS 4) (RN 4)).prod
      (Pi4 ∘L WithLp.fstL 2 ℝ (VS 4) (RN 4) + Pi4 ∘L WithLp.sndL 2 ℝ (VS 4) (RN 4)))

@[simp] lemma Γ_good4_apply (x : ES 4 4) :
    Γ_good4 x =
      WithLp.toLp 2 (p0_4 (WithLp.ofLp x).2, p0_4 (WithLp.ofLp x).1 + p0_4 (WithLp.ofLp x).2) :=
  rfl

lemma Γ_good4_sa : IsSelfAdjoint Γ_good4 := by
  apply ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.2
  intro a b
  simp only [ContinuousLinearMap.coe_coe, Γ_good4_apply, WithLp.prod_inner_apply,
    inner_add_left, inner_add_right]
  rw [p0_4_isSymmetric (WithLp.ofLp a).2 (WithLp.ofLp b).1,
    p0_4_isSymmetric (WithLp.ofLp a).1 (WithLp.ofLp b).2,
    p0_4_isSymmetric (WithLp.ofLp a).2 (WithLp.ofLp b).2]
  ring

lemma Γ_good4_comm : Commute Γ_good4.toLinearMap R4 := by
  apply LinearMap.ext
  intro x
  apply es_ext
  · change p0_4 (R0_4 (WithLp.ofLp x).2) = R0_4 (p0_4 (WithLp.ofLp x).2)
    exact p0_4_comm_R0_4 _
  · change p0_4 (R0_4 (WithLp.ofLp x).1) + p0_4 (R0_4 (WithLp.ofLp x).2) =
      R0_4 (p0_4 (WithLp.ofLp x).1 + p0_4 (WithLp.ofLp x).2)
    rw [map_add, p0_4_comm_R0_4, p0_4_comm_R0_4]

lemma trE_Ei4_Γ_good4 : trE (Ei4 ∘L Γ_good4) = 2 := by
  rw [trE_eq_sum4]
  simp only [ContinuousLinearMap.comp_apply, Γ_good4_apply, Ei4_apply, WithLp.ofLp_toLp,
    inner_zero_right, Finset.sum_const_zero, zero_add, map_zero, p0_4_idem, inner_pw_p0_4]
  rw [Fin.sum_univ_four]
  norm_num

lemma Γ_good4_e4 : Γ_good4 (WithLp.toLp 2 ((0 : VS 4), e4)) = WithLp.toLp 2 (e4, e4) := by
  apply es_ext
  · change p0_4 e4 = e4
    exact p0_4_idem (MlweM.pw 4 0)
  · change p0_4 0 + p0_4 e4 = e4
    rw [map_zero, zero_add]
    exact p0_4_idem (MlweM.pw 4 0)

/-- Self-adjoint swap operator on `ℝ^4` sending `e_0 ↦ e_1` and `e_1 ↦ e_0`. -/
def swap4_RN : RN 4 →L[ℝ] RN 4 :=
  LinearMap.toContinuousLinearMap
    { toFun := fun r => (2 * inner ℝ r e4) • e1_4 + (2 * inner ℝ r e1_4) • e4
      map_add' := fun a b => by
        simp only [inner_add_left, mul_add, add_smul]
        abel
      map_smul' := fun c a => by
        simp only [real_inner_smul_left, RingHom.id_apply, smul_add, smul_smul]
        have h1 : 2 * (c * inner ℝ a e4) = c * (2 * inner ℝ a e4) := by ring
        have h2 : 2 * (c * inner ℝ a e1_4) = c * (2 * inner ℝ a e1_4) := by ring
        rw [h1, h2] }

/-- A self-adjoint operator swapping `(0, e_0)` and `(0, e_1)`: it satisfies `E_0 Γ E_0 = 0`
and `tr(E_0 Γ) = 0`, yet fails to commute with `R_4`. -/
def Γ_swap4 : ES 4 4 →L[ℝ] ES 4 4 :=
  (toES 4 4).toContinuousLinearMap ∘L
    ((0 : ES 4 4 →L[ℝ] VS 4).prod (swap4_RN ∘L WithLp.sndL 2 ℝ (VS 4) (RN 4)))

@[simp] lemma Γ_swap4_apply (x : ES 4 4) :
    Γ_swap4 x =
      WithLp.toLp 2 ((0 : VS 4),
        (2 * inner ℝ (WithLp.ofLp x).2 e4) • e1_4 +
          (2 * inner ℝ (WithLp.ofLp x).2 e1_4) • e4) := rfl

lemma Γ_swap4_sa : IsSelfAdjoint Γ_swap4 := by
  apply ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.2
  intro a b
  simp only [ContinuousLinearMap.coe_coe, Γ_swap4_apply, WithLp.prod_inner_apply,
    inner_zero_left, inner_zero_right, zero_add, inner_add_left, inner_add_right,
    real_inner_smul_left, real_inner_smul_right]
  rw [real_inner_comm (WithLp.ofLp b).2 e1_4, real_inner_comm (WithLp.ofLp b).2 e4]
  ring

lemma Ei4_Γ_swap4_Ei4 : Ei4 ∘L Γ_swap4 ∘L Ei4 = 0 := by
  apply ContinuousLinearMap.ext
  intro x
  have h1 : p0_4 e1_4 = 0 := p0_4_p1_4 (MlweM.pw 4 0)
  have h2 : inner ℝ (p0_4 (WithLp.ofLp x).2) e1_4 = 0 := by
    rw [p0_4_isSymmetric, h1, inner_zero_right]
  apply es_ext
  · simp
  · change p0_4 ((2 * inner ℝ (p0_4 (WithLp.ofLp x).2) e4) • e1_4 +
        (2 * inner ℝ (p0_4 (WithLp.ofLp x).2) e1_4) • e4) = 0
    rw [map_add, map_smul, map_smul, h1, h2, mul_zero, zero_smul, smul_zero, add_zero]

lemma trE_Ei4_Γ_swap4 : trE (Ei4 ∘L Γ_swap4) = 0 := by
  have h1 : trE (Ei4 ∘L Γ_swap4) = trE (Ei4 ∘L Γ_swap4 ∘L Ei4) := by
    unfold trE
    calc LinearMap.trace ℝ (ES 4 4) (Ei4 ∘L Γ_swap4).toLinearMap
        = LinearMap.trace ℝ (ES 4 4) ((Ei4 ∘L Ei4) ∘L Γ_swap4).toLinearMap := by rw [Ei4_idem]
      _ = LinearMap.trace ℝ (ES 4 4) (Ei4.toLinearMap * (Ei4 ∘L Γ_swap4).toLinearMap) := by
          rw [Module.End.mul_eq_comp, ← ContinuousLinearMap.toLinearMap_comp,
            ContinuousLinearMap.comp_assoc]
      _ = LinearMap.trace ℝ (ES 4 4) ((Ei4 ∘L Γ_swap4).toLinearMap * Ei4.toLinearMap) := by
          rw [LinearMap.trace_mul_comm]
      _ = LinearMap.trace ℝ (ES 4 4) (Ei4 ∘L Γ_swap4 ∘L Ei4).toLinearMap := by
          rw [Module.End.mul_eq_comp, ← ContinuousLinearMap.toLinearMap_comp,
            ContinuousLinearMap.comp_assoc]
  rw [h1, Ei4_Γ_swap4_Ei4]
  unfold trE
  simp

lemma Γ_swap4_e4 : Γ_swap4 (WithLp.toLp 2 ((0 : VS 4), e4)) = WithLp.toLp 2 ((0 : VS 4), e1_4) := by
  apply es_ext
  · rfl
  · change (2 * inner ℝ e4 e4) • e1_4 + (2 * inner ℝ e4 e1_4) • e4 = e1_4
    rw [inner_e4_e4, inner_e4_e1_4, mul_zero, zero_smul, add_zero,
      show (2 : ℝ) * (1 / 2) = 1 by norm_num, one_smul]

/-- Orthogonal projection onto `ℝ ∙ (1, 0, 0, 0)` in `ℝ^4`. -/
def proj1_RN : RN 4 →L[ℝ] RN 4 :=
  LinearMap.toContinuousLinearMap
    { toFun := fun r => (inner ℝ r (MlweM.pw 4 0)) • MlweM.pw 4 0
      map_add' := fun a b => by simp only [inner_add_left, add_smul]
      map_smul' := fun c a => by simp only [real_inner_smul_left, RingHom.id_apply, smul_smul] }

/-- The orthogonal projection onto `ℝ ∙ (0, (1, 0, 0, 0))` in `ES 4 4`. -/
def Γ_proj1_4 : ES 4 4 →L[ℝ] ES 4 4 :=
  (toES 4 4).toContinuousLinearMap ∘L
    ((0 : ES 4 4 →L[ℝ] VS 4).prod (proj1_RN ∘L WithLp.sndL 2 ℝ (VS 4) (RN 4)))

@[simp] lemma Γ_proj1_4_apply (x : ES 4 4) :
    Γ_proj1_4 x =
      WithLp.toLp 2 ((0 : VS 4), (inner ℝ (WithLp.ofLp x).2 (MlweM.pw 4 0)) • MlweM.pw 4 0) := rfl

lemma Γ_proj1_4_sa : IsSelfAdjoint Γ_proj1_4 := by
  apply ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.2
  intro a b
  simp only [ContinuousLinearMap.coe_coe, Γ_proj1_4_apply, WithLp.prod_inner_apply,
    inner_zero_left, inner_zero_right, zero_add, real_inner_smul_left, real_inner_smul_right]
  rw [real_inner_comm (WithLp.ofLp b).2 (MlweM.pw 4 0)]
  ring

lemma Γ_proj1_4_idem : Γ_proj1_4 ∘L Γ_proj1_4 = Γ_proj1_4 := by
  have hp : inner ℝ (MlweM.pw 4 0) (MlweM.pw 4 0) = 1 := by
    rw [PiLp.inner_apply, Fin.sum_univ_four]
    simp [pw4_apply]
  apply ContinuousLinearMap.ext
  intro x
  apply es_ext
  · rfl
  · change (inner ℝ ((inner ℝ (WithLp.ofLp x).2 (MlweM.pw 4 0)) • MlweM.pw 4 0)
        (MlweM.pw 4 0)) • MlweM.pw 4 0 =
      (inner ℝ (WithLp.ofLp x).2 (MlweM.pw 4 0)) • MlweM.pw 4 0
    rw [real_inner_smul_left, hp, mul_one]

lemma Γ_proj1_4_e4 :
    Γ_proj1_4 (WithLp.toLp 2 ((0 : VS 4), e4)) =
      WithLp.toLp 2 ((0 : VS 4), (1 / 2 : ℝ) • MlweM.pw 4 0) := by
  apply es_ext
  · rfl
  · change (inner ℝ e4 (MlweM.pw 4 0)) • MlweM.pw 4 0 = (1 / 2 : ℝ) • MlweM.pw 4 0
    rw [inner_e4_pw0]

lemma trE_Ei4_Γ_proj1_4 : trE (Ei4 ∘L Γ_proj1_4) = 1 / 2 := by
  rw [trE_eq_sum4]
  simp only [ContinuousLinearMap.comp_apply, Ei4_apply, Γ_proj1_4_apply, WithLp.ofLp_toLp,
    inner_zero_right, Finset.sum_const_zero, zero_add, map_smul, real_inner_smul_right]
  rw [Fin.sum_univ_four]
  have hp0 : inner ℝ (MlweM.pw 4 0) (MlweM.pw 4 0) = 1 := by
    rw [PiLp.inner_apply, Fin.sum_univ_four]; simp [pw4_apply]
  have hp1 : inner ℝ (MlweM.pw 4 1) (MlweM.pw 4 0) = 0 := by
    rw [PiLp.inner_apply, Fin.sum_univ_four]; simp [pw4_apply]
  have hp2 : inner ℝ (MlweM.pw 4 2) (MlweM.pw 4 0) = 0 := by
    rw [PiLp.inner_apply, Fin.sum_univ_four]; simp [pw4_apply]
  have hp3 : inner ℝ (MlweM.pw 4 3) (MlweM.pw 4 0) = 0 := by
    rw [PiLp.inner_apply, Fin.sum_univ_four]; simp [pw4_apply]
  simp only [hp0, hp1, hp2, hp3, zero_mul, add_zero, one_mul]
  exact inner_pw_p0_4 0

end U11M6
