import U13X_Formula

open Real Filter
open scoped Topology

noncomputable section
namespace Weber512

/-- After three terms of the geometric expansion the remaining kernel
is exp(-11x/2) / sinh(x). -/
lemma arch_kernel_le (x : ℝ) (hx : 0 < x) :
    2 * exp (-(1/2) * x) / (1 - exp (-2 * x)) ≤
      2 * exp (-(1/2) * x) +
        (2 * exp (-(5/2) * x) + 2 * exp (-(9/2) * x) + exp (-(11/2) * x) / x) := by
  have hd : 0 < 1 - exp (-2 * x) := sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith))
  have hs := Real.self_le_sinh_iff.mpr hx.le
  rw [Real.sinh_eq] at hs
  have h := mul_le_mul_of_nonneg_left hs (Real.exp_pos (-(13/2) * x)).le
  rw [← mul_div_assoc, mul_sub, ← Real.exp_add, ← Real.exp_add,
    show -(13/2) * x + x = -(11/2) * x by ring,
    show -(13/2) * x + -x = -(11/2) * x + -2 * x by ring,
    Real.exp_add] at h
  have ht : 2 * exp (-(13/2) * x) ≤ exp (-(11/2) * x) / x * (1 - exp (-2 * x)) := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hx]
    linarith
  have he (a : ℝ) : exp (-a * x) * exp (-2 * x) = exp (-(a+2) * x) := by
    rw [← Real.exp_add]
    congr 1
    ring
  apply (div_le_iff₀ hd).mpr
  have h1 := he (1/2)
  have h2 := he (5/2)
  have h3 := he (9/2)
  rw [show (1:ℝ)/2 + 2 = 5/2 by norm_num] at h1
  rw [show (5:ℝ)/2 + 2 = 9/2 by norm_num] at h2
  rw [show (9:ℝ)/2 + 2 = 13/2 by norm_num] at h3
  linarith only [ht, h1, h2, h3]

/-- A polynomial times the Gaussian gives a nonnegative remainder of degree eight. -/
def archPrimitive (x : ℝ) : ℝ :=
  ((27350355828842028/7455244418812907) * x ^ 0 * exp (-(1/2) * x) +
    (-1235310923204800/7455244418812907) * x ^ 1 * exp (-(1/2) * x) +
    (52519287680000/7455244418812907) * x ^ 2 * exp (-(1/2) * x) +
    (-48302940416000000/169286235017984679249) * x ^ 3 * exp (-(1/2) * x) +
    (1840025600000000/169286235017984679249) * x ^ 4 * exp (-(1/2) * x) +
    (-539402240000000000/1281327512851126037235681) * x ^ 5 * exp (-(1/2) * x) +
    (16384000000000000/1281327512851126037235681) * x ^ 6 * exp (-(1/2) * x) +
    (-6553600000000000000/9698367944770172975836869489) * x ^ 7 * exp (-(1/2) * x)) * gaussian 8.7 x +
  ((-4) * x ^ 0 * exp (-(1/2) * x) +
    (-128/37845) * x ^ 0 * exp (-(5/2) * x) +
    (-64/7569) * x ^ 1 * exp (-(5/2) * x) +
    (-80/7569) * x ^ 2 * exp (-(5/2) * x) +
    (-3200/5517801) * x ^ 0 * exp (-(9/2) * x) +
    (-1600/613089) * x ^ 1 * exp (-(9/2) * x) +
    (-400/68121) * x ^ 2 * exp (-(9/2) * x) +
    (-400/915849) * x ^ 0 * exp (-(11/2) * x) +
    (-200/83259) * x ^ 1 * exp (-(11/2) * x))

def archError : ℝ := 1310720000000000000000/73406946973965439254109265162241

def archMajorant (x : ℝ) : ℝ :=
  (1 - gaussian 8.7 x) * (2 * exp (-(1/2) * x)) +
  (x / 8.7)^2 * (2 * exp (-(5/2) * x) + 2 * exp (-(9/2) * x)) +
  (100/7569) * x * exp (-(11/2) * x) +
  archError * x^8 * exp (-(1/2) * x) * gaussian 8.7 x

set_option maxHeartbeats 2400000 in
lemma archPrimitive_deriv (x : ℝ) :
    HasDerivAt archPrimitive (archMajorant x) x := by
  have hg := ((((hasDerivAt_id' x).div_const 8.7).fun_pow 2).neg).exp
  have p0 := (deriv_decay_monomial x (1/2) (27350355828842028/7455244418812907) 0)
  have p1 := p0.add (deriv_decay_monomial x (1/2) (-1235310923204800/7455244418812907) 1)
  have p2 := p1.add (deriv_decay_monomial x (1/2) (52519287680000/7455244418812907) 2)
  have p3 := p2.add (deriv_decay_monomial x (1/2) (-48302940416000000/169286235017984679249) 3)
  have p4 := p3.add (deriv_decay_monomial x (1/2) (1840025600000000/169286235017984679249) 4)
  have p5 := p4.add (deriv_decay_monomial x (1/2) (-539402240000000000/1281327512851126037235681) 5)
  have p6 := p5.add (deriv_decay_monomial x (1/2) (16384000000000000/1281327512851126037235681) 6)
  have p7 := p6.add (deriv_decay_monomial x (1/2) (-6553600000000000000/9698367944770172975836869489) 7)
  have q0 := (deriv_decay_monomial x (1/2) (-4) 0)
  have q1 := q0.add (deriv_decay_monomial x (5/2) (-128/37845) 0)
  have q2 := q1.add (deriv_decay_monomial x (5/2) (-64/7569) 1)
  have q3 := q2.add (deriv_decay_monomial x (5/2) (-80/7569) 2)
  have q4 := q3.add (deriv_decay_monomial x (9/2) (-3200/5517801) 0)
  have q5 := q4.add (deriv_decay_monomial x (9/2) (-1600/613089) 1)
  have q6 := q5.add (deriv_decay_monomial x (9/2) (-400/68121) 2)
  have q7 := q6.add (deriv_decay_monomial x (11/2) (-400/915849) 0)
  have q8 := q7.add (deriv_decay_monomial x (11/2) (-200/83259) 1)
  unfold archPrimitive archMajorant gaussian archError
  refine ((p7.mul hg).add q8).congr_deriv ?_
  norm_num [Pi.add_apply, Pi.neg_apply]
  ring

lemma archPrimitive_limit : Tendsto archPrimitive atTop (𝓝 0) := by
  have hg : Tendsto (gaussian 8.7) atTop (𝓝 0) :=
    Real.tendsto_exp_neg_atTop_nhds_zero.comp
      ((tendsto_pow_atTop (by decide : (2 : ℕ) ≠ 0)).comp
        (Tendsto.atTop_div_const (by norm_num : (0 : ℝ) < 8.7) tendsto_id))
  have p0 := (decay_monomial (1/2) (27350355828842028/7455244418812907) (by norm_num) 0)
  have p1 := p0.add (decay_monomial (1/2) (-1235310923204800/7455244418812907) (by norm_num) 1)
  have p2 := p1.add (decay_monomial (1/2) (52519287680000/7455244418812907) (by norm_num) 2)
  have p3 := p2.add (decay_monomial (1/2) (-48302940416000000/169286235017984679249) (by norm_num) 3)
  have p4 := p3.add (decay_monomial (1/2) (1840025600000000/169286235017984679249) (by norm_num) 4)
  have p5 := p4.add (decay_monomial (1/2) (-539402240000000000/1281327512851126037235681) (by norm_num) 5)
  have p6 := p5.add (decay_monomial (1/2) (16384000000000000/1281327512851126037235681) (by norm_num) 6)
  have p7 := p6.add (decay_monomial (1/2) (-6553600000000000000/9698367944770172975836869489) (by norm_num) 7)
  have q0 := (decay_monomial (1/2) (-4) (by norm_num) 0)
  have q1 := q0.add (decay_monomial (5/2) (-128/37845) (by norm_num) 0)
  have q2 := q1.add (decay_monomial (5/2) (-64/7569) (by norm_num) 1)
  have q3 := q2.add (decay_monomial (5/2) (-80/7569) (by norm_num) 2)
  have q4 := q3.add (decay_monomial (9/2) (-3200/5517801) (by norm_num) 0)
  have q5 := q4.add (decay_monomial (9/2) (-1600/613089) (by norm_num) 1)
  have q6 := q5.add (decay_monomial (9/2) (-400/68121) (by norm_num) 2)
  have q7 := q6.add (decay_monomial (11/2) (-400/915849) (by norm_num) 0)
  have q8 := q7.add (decay_monomial (11/2) (-200/83259) (by norm_num) 1)
  have h := (p7.mul hg).add q8
  simp only [zero_add, zero_mul] at h
  delta archPrimitive
  exact h

lemma archMajorant_bound (x : ℝ) (hx : 0 < x) :
    0 ≤ archIntegrand 8.7 x ∧ archIntegrand 8.7 x ≤ archMajorant x := by
  have hd : 0 < 1 - exp (-2 * x) := sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith))
  have hf : 0 ≤ 1 - gaussian 8.7 x := sub_nonneg.mpr
    (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (sq_nonneg _)))
  have hb : 1 - gaussian 8.7 x ≤ (x / 8.7)^2 := by
    unfold gaussian
    linarith only [Real.one_sub_le_exp_neg ((x / 8.7)^2)]
  unfold archIntegrand
  refine ⟨mul_nonneg hf (by positivity), ?_⟩
  apply (mul_le_mul_of_nonneg_left (arch_kernel_le x hx) hf).trans
  rw [mul_add]
  refine le_trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right hb (by positivity))) ?_
  have he : (x / 8.7)^2 * (exp (-(11/2) * x) / x) =
      (100 / 7569) * x * exp (-(11/2) * x) := by field_simp <;> ring
  unfold archMajorant
  refine le_trans ?_ (le_add_of_nonneg_right (by unfold archError gaussian; positivity))
  rw [mul_add ((x / 8.7)^2), he, ← add_assoc]

/-- The archimedean contribution for the parameter 87/10. -/
lemma archIntegral_lt : archIntegral 8.7 < 0.3358 := by
  apply lt_of_le_of_lt (integral_bound_by_primitive (archIntegrand 8.7)
    archPrimitive archMajorant archPrimitive_deriv archMajorant_bound archPrimitive_limit)
  norm_num [archPrimitive, gaussian]

end Weber512
