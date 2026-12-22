import NoiseGrowth.Step

/-!
# Structured population under multiplicative noise: definitions

A step of the linearized dynamics multiplies the population vector by `B ∘ exp (s z)`, with `B` the mean
projection matrix on the log scale, `s` the noise scale and `z` the noise on the entries.
-/

namespace NoiseGrowth

open MeasureTheory ProbabilityTheory

variable {n Ω : Type*} [Fintype n] [DecidableEq n] [MeasurableSpace Ω]

/-- Projection matrix of one step with noise `z` on the entries. -/
noncomputable def noisy (B : Matrix n n ℝ) (s : ℝ) (z : n × n → ℝ) : Matrix n n ℝ :=
  Matrix.of fun i j => B i j * Real.exp (s * z (i, j))

/-- Population vector after `t` steps from the all-ones vector. -/
noncomputable def pop (B : Matrix n n ℝ) (s : ℝ) (z : ℕ → n × n → ℝ) : ℕ → n → ℝ
  | 0 => fun _ => 1
  | t + 1 => (noisy B s (z t)).mulVec (pop B s z t)

/-- Total reproductive value of `x` for the weights `v`. -/
noncomputable def mass (v x : n → ℝ) : ℝ := ∑ i, v i * x i

/-- Share of the entry `e = (i, j)` in one step from the state `x`. -/
noncomputable def weight (B : Matrix n n ℝ) (lam : ℝ) (v x : n → ℝ) (e : n × n) : ℝ :=
  v e.1 * B e.1 e.2 * x e.2 / (lam * mass v x)

/-- `B` is nonnegative and some positive power of it is entrywise positive. -/
structure IsPrim (B : Matrix n n ℝ) : Prop where
  nonneg : ∀ i j, 0 ≤ B i j
  pow_pos : ∃ k : ℕ, 0 < k ∧ ∀ i j, 0 < (B ^ k) i j

/-- Bounded noise, independent and identically distributed in time, with mean zero on the positive entries. -/
structure IsNoise (P : Measure Ω) (B : Matrix n n ℝ) (Z : ℕ → Ω → n × n → ℝ) (M : ℝ) : Prop where
  meas : ∀ t, Measurable (Z t)
  indep : iIndepFun Z P
  ident : ∀ t, IdentDistrib (Z t) (Z 0) P P
  bound : ∀ t ω e, |Z t ω e| ≤ M
  mean_zero : ∀ e : n × n, 0 < B e.1 e.2 → ∫ ω, Z 0 ω e ∂P = 0

/-- `(1/t) E log` of the total population after `t` steps. -/
noncomputable def growthAvg (P : Measure Ω) (B : Matrix n n ℝ) (Z : ℕ → Ω → n × n → ℝ) (s : ℝ) (t : ℕ) : ℝ :=
  (∫ ω, Real.log (∑ i, pop B s (fun τ => Z τ ω) t i) ∂P) / t

/-- The noise takes one common value on all positive entries of `B`, almost surely. -/
def IsScalarNoise (P : Measure Ω) (B : Matrix n n ℝ) (Z : ℕ → Ω → n × n → ℝ) : Prop :=
  ∃ ζ : Ω → ℝ, ∀ᵐ ω ∂P, ∀ e : n × n, 0 < B e.1 e.2 → Z 0 ω e = ζ ω

end NoiseGrowth
