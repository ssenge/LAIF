import Mathlib

/-! # Two orthogonal ReLU teacher units and a ReLU student of width `m` in the plane

The input is uniform on the circle of radius `√2`, so that `E |x|² = 2`. All integrands below are
positively homogeneous of degree two, so expectations are angular averages over the unit circle. -/

namespace ReluTwoTeacher

open Real

/-- The rectified linear unit. -/
noncomputable def relu (z : ℝ) : ℝ := max z 0

/-- The normalized average of a function that is positively homogeneous of degree two. -/
noncomputable def avg (G : ℝ → ℝ → ℝ) : ℝ :=
  (1 / π) * ∫ t in (0 : ℝ)..(2 * π), G (cos t) (sin t)

/-- The teacher with the two orthogonal unit weights. -/
noncomputable def teacher (x y : ℝ) : ℝ := relu x + relu y

/-- The student with rows `w i` and output weights one. -/
noncomputable def student {m : ℕ} (w : Fin m → ℝ × ℝ) (x y : ℝ) : ℝ :=
  ∑ i, relu ((w i).1 * x + (w i).2 * y)

/-- The residual. -/
noncomputable def residual {m : ℕ} (w : Fin m → ℝ × ℝ) (x y : ℝ) : ℝ :=
  teacher x y - student w x y

/-- The population squared loss. -/
noncomputable def loss {m : ℕ} (w : Fin m → ℝ × ℝ) : ℝ :=
  (1 / 2) * avg fun x y => residual w x y ^ 2

/-- First component of the test force `E[R 1{b·x > 0} x]`. -/
noncomputable def force₁ {m : ℕ} (w : Fin m → ℝ × ℝ) (b : ℝ × ℝ) : ℝ :=
  avg fun x y => if 0 < b.1 * x + b.2 * y then residual w x y * x else 0

/-- Second component of the test force `E[R 1{b·x > 0} x]`. -/
noncomputable def force₂ {m : ℕ} (w : Fin m → ℝ × ℝ) (b : ℝ × ℝ) : ℝ :=
  avg fun x y => if 0 < b.1 * x + b.2 * y then residual w x y * y else 0

/-- Critical points: the force vanishes at every nonzero row, and if there is a zero row the loss
does not decrease to first order in any direction of that row. -/
def Critical {m : ℕ} (w : Fin m → ℝ × ℝ) : Prop :=
  (∀ i, w i ≠ 0 → force₁ w (w i) = 0 ∧ force₂ w (w i) = 0) ∧
  ((∃ i, w i = 0) → ∀ u : ℝ × ℝ, u.1 ^ 2 + u.2 ^ 2 = 1 →
    u.1 * force₁ w u + u.2 * force₂ w u ≤ 0)

/-- The even part `R(v) + R(-v)` of the residual at the normal `v = (-sin t, cos t)`. -/
noncomputable def q {m : ℕ} (w : Fin m → ℝ × ℝ) (t : ℝ) : ℝ :=
  |cos t| + |sin t| - ∑ i, |-(w i).1 * sin t + (w i).2 * cos t|

end ReluTwoTeacher
