import Mathlib

/-!
The exponent function (natural logarithm normalisation) and its partial derivatives.
-/

namespace U01C5

open Real

/-- `t log t`. -/
noncomputable def ent (t : ℝ) : ℝ := t * Real.log t

lemma hasDerivAt_ent_comp {u : ℝ → ℝ} {u' t : ℝ} (hu : HasDerivAt u u' t) (h0 : u t ≠ 0) :
    HasDerivAt (fun s => ent (u s)) ((Real.log (u t) + 1) * u') t := by
  have h := (Real.hasDerivAt_mul_log h0).comp t hu
  exact h

/-- Exponent function in natural-log units (the bit version is this divided by `log 2`). -/
noncomputable def gfun (x y : ℝ) : ℝ :=
  (4 - 2 * x) * Real.log 2 - (2 * Real.log 2 + Real.log 6 / 2) * y
    + (ent x + ent y + ent (1 - x - y)) / 2
    - 2 * (ent ((x + 2 * y) / 4) + ent (1 - (x + 2 * y) / 4))

/-- Directional derivative along the line `(a1 + b1 s, a2 + b2 s)`. -/
lemma hasDerivAt_gfun_line (a1 b1 a2 b2 t : ℝ)
    (hx : 0 < a1 + b1 * t) (hy : 0 < a2 + b2 * t) (hz : 0 < 1 - (a1 + b1 * t) - (a2 + b2 * t))
    (hv0 : 0 < ((a1 + b1 * t) + 2 * (a2 + b2 * t)) / 4)
    (hv1 : ((a1 + b1 * t) + 2 * (a2 + b2 * t)) / 4 < 1) :
    HasDerivAt (fun s => gfun (a1 + b1 * s) (a2 + b2 * s))
      (b1 * (-2 * Real.log 2 + Real.log ((a1 + b1 * t) / (1 - (a1 + b1 * t) - (a2 + b2 * t))) / 2
          + Real.log ((1 - ((a1 + b1 * t) + 2 * (a2 + b2 * t)) / 4) / (((a1 + b1 * t) + 2 * (a2 + b2 * t)) / 4)) / 2)
       + b2 * (-(2 * Real.log 2 + Real.log 6 / 2)
          + Real.log ((a2 + b2 * t) / (1 - (a1 + b1 * t) - (a2 + b2 * t))) / 2
          + Real.log ((1 - ((a1 + b1 * t) + 2 * (a2 + b2 * t)) / 4) / (((a1 + b1 * t) + 2 * (a2 + b2 * t)) / 4)))) t := by
  set X := a1 + b1 * t with hX
  set Y := a2 + b2 * t with hY
  have dx : HasDerivAt (fun s => a1 + b1 * s) b1 t := by
    simpa using ((hasDerivAt_id t).const_mul b1).const_add a1
  have dy : HasDerivAt (fun s => a2 + b2 * s) b2 t := by
    simpa using ((hasDerivAt_id t).const_mul b2).const_add a2
  have dz : HasDerivAt (fun s => 1 - (a1 + b1 * s) - (a2 + b2 * s)) (-b1 - b2) t := by
    have := (dx.const_sub 1).sub dy
    convert this using 1
  have dv : HasDerivAt (fun s => ((a1 + b1 * s) + 2 * (a2 + b2 * s)) / 4) ((b1 + 2 * b2) / 4) t := by
    simpa using (dx.add (dy.const_mul 2)).div_const 4
  have dw : HasDerivAt (fun s => 1 - ((a1 + b1 * s) + 2 * (a2 + b2 * s)) / 4) (-((b1 + 2 * b2) / 4)) t := by
    simpa using dv.const_sub 1
  have e1 := hasDerivAt_ent_comp dx hx.ne'
  have e2 := hasDerivAt_ent_comp dy hy.ne'
  have e3 := hasDerivAt_ent_comp dz hz.ne'
  have e4 := hasDerivAt_ent_comp dv hv0.ne'
  have e5 := hasDerivAt_ent_comp dw (by linarith : (1 - (X + 2 * Y) / 4) ≠ 0)
  have l1 : HasDerivAt (fun s => (4 - 2 * (a1 + b1 * s)) * Real.log 2) (-2 * b1 * Real.log 2) t := by
    simpa [mul_comm, mul_assoc, mul_left_comm] using ((dx.const_mul 2).const_sub 4).mul_const (Real.log 2)
  have l2 : HasDerivAt (fun s => (2 * Real.log 2 + Real.log 6 / 2) * (a2 + b2 * s))
      ((2 * Real.log 2 + Real.log 6 / 2) * b2) t := dy.const_mul _
  have h := ((l1.sub l2).add (((e1.add e2).add e3).div_const 2)).sub ((e4.add e5).const_mul 2)
  convert h using 1
  · funext s
    simp only [gfun, Pi.add_apply, Pi.sub_apply]
  · have hz' : (1 - X - Y) ≠ 0 := hz.ne'
    have hw' : 1 - (X + 2 * Y) / 4 ≠ 0 := by linarith
    rw [Real.log_div hx.ne' hz', Real.log_div hy.ne' hz', Real.log_div hw' hv0.ne']
    ring
end U01C5
