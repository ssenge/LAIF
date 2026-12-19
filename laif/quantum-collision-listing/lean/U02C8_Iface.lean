import CollList.SearchLoop
import CollListG.Good

/-!
# Level interface for the phase-estimation walk search

Interface definitions decoupling the derivation of the search-level specification `I_Level` from
the analytic tail bound `I_Fejer` and the modelling hypothesis `H_Level` on the walk search levels.
-/

namespace U02C8

open CollList CollListG
open scoped ENNReal

/-- Amplitude of outcome `y` in `2^i`-point quantum phase estimation applied to an eigenstate with
phase `2 pi omega`. -/
noncomputable def levelAmp (i : ℕ) (ω : ℝ) (y : ℕ) : ℂ :=
  (1 / ((2 : ℂ) ^ i)) * ∑ j ∈ Finset.range (2 ^ i),
    Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (j : ℂ) * ((ω : ℂ) - (y : ℂ) / (2 : ℂ) ^ i))

/-- Exact probability of obtaining `none` in the phase-estimation experiment with `M = 2^i` points
and angle `theta = arcsin (sqrt eps)`, `omega = theta / pi`, starting from the uniform
superposition decomposed into the two eigen-branches with eigenvalues `e^(+- 2 i theta)` [8,
Section 2 eqs. (4)-(6), Theorem 11, proof of Theorem 12]. -/
noncomputable def levelNone (ε : ℝ) (i : ℕ) : ℝ :=
  let ω : ℝ := Real.arcsin (Real.sqrt ε) / Real.pi
  1 - ∑ y ∈ (Finset.range (2 ^ i)).erase 0,
    ‖levelAmp i ω y - levelAmp i (1 - ω) y‖ ^ 2 / 4

/-- Numeric Fejer-sum bound on a level-failure function `ln`: whenever `0 < eps <= 1/2` and
`(1/2)^i < arcsin (sqrt eps) / 4`, the ideal failure probability satisfies `ln eps i <= 2/3 - 1/10`.
Adapted by taking `ln : ℝ → ℕ → ℝ` as an explicit parameter. -/
def I_Fejer (ln : ℝ → ℕ → ℝ) : Prop :=
  ∀ (ε : ℝ) (i : ℕ), 0 < ε → ε ≤ 1 / 2 →
    (1 / 2 : ℝ) ^ i < Real.arcsin (Real.sqrt ε) / 4 → ln ε i ≤ 2 / 3 - 1 / 10

/-- Combined level specification required by the search loop and correctness analysis: the phase
search failure bound `PhaseSearchSpec f aL` together with soundness of returned extractions
`LevelSound f aL`. Adapted with explicit `[DecidableEq α] [DecidableEq β]` over `α β : Type`. -/
def I_Level {α β : Type} [DecidableEq α] [DecidableEq β]
    (f : α → β) (aL : LQ α → PMF (Option (Finset α))) : Prop :=
  PhaseSearchSpec f aL ∧ LevelSound f aL

/-- Modelling hypothesis for the per-level answer law of the phase-estimation search on the walk
iterate, with additive approximation error `tau` relative to the ideal phase-estimation failure
function `ln`.

Sources and modelling scope:
1. [3, Section 3.1] describes the ideal search iterate:
   "Ideally, we would like to effect the rotation ref(pi)_d * ref(mu^perp)_d in S_d, where
   |mu^perp> is the state in S orthogonal to |mu> which makes an acute angle with |pi>. The angle
   phi between |pi> and |mu^perp> is given by sin phi = <mu|pi> = sqrt(p_M). The product of the
   two reflections above is a rotation by an angle of 2 phi within the space S."
2. [3, Theorem 6] gives the approximate reflection operator:
   "Let P be an ergodic Markov chain on a state space of size n >= 2, such that the phase gap of
   the quantum walk W(P) based on P is Delta(P). Then for any integer k there exists a quantum
   circuit R(P) that acts on 2 ceil(log_2 n) + ks qubits, where s in log_2(1/Delta(P)) + O(1),
   and satisfies the following properties:
   1. The circuit R(P) uses 2ks Hadamard gates, O(ks^2) controlled phase rotations, and makes at
      most k 2^(s+1) calls to the controlled quantum walk c-W(P) and its inverse c-W(P)^dagger.
   2. If |pi> is the unique 1-eigenvector of W(P) as defined above, then
      R(P)|pi>|0^(ks)> = |pi>|0^(ks)>.
   3. If |psi> lies in the subspace of A + B orthogonal to |pi>, then
      ||(R(P) + Id)|psi>|0^(ks)>|| <= 2^(1-k)."
3. [8, Section 2 eqs. (4)-(6), Theorem 11, proof of Theorem 12] gives the phase-estimation
   experiment on an iterate with eigenvalues `e^(+- i 2 theta_a)` where `sin^2(theta_a) = a`:
   "The corresponding eigenvalues are lambda_(+-) = e^(+- i 2 theta_a), where the angle theta_a
   is defined so that sin^2(theta_a) = a = <Psi_1|Psi_1> and 0 <= theta_a <= pi/2."
   "Let X be the discrete random variable corresponding to the classical result of measuring
   F_M^(-1)|S_M(omega)> in the computational basis. If M omega is an integer then
   Prob(X = M omega) = 1. Otherwise, letting Delta = d(omega, x/M),
   Prob(X = x) = sin^2(M Delta pi) / (M^2 sin^2(Delta pi)) <= 1 / (2 M Delta)^2."
   "Tracing out the second register in the eigenvector basis, we see that the first register is in
   an equally weighted mixture of F_M^(-1)|S_M(theta_a/pi)> and F_M^(-1)|S_M(1 - theta_a/pi)>."

Reference [3] establishes the iterate and approximate reflection error `2^(1-k)`, and carries out
search via randomized iteration (Section 3.3) and recursive amplitude amplification (Section 4)
rather than stating a per-level phase-estimation failure bound. Combining the iterate and
approximate reflection error of [3] with the per-level phase-estimation law of [8] via an additive
error `tau` is therefore kept explicitly as this labelled modelling hypothesis. Adapted by taking
`ln : ℝ → ℕ → ℝ` as an explicit parameter and qualifying `ENNReal.ofReal` over `α β : Type` with
`[DecidableEq α] [DecidableEq β]`. -/
def H_Level {α β : Type} [DecidableEq α] [DecidableEq β]
    (f : α → β) (aL : LQ α → PMF (Option (Finset α))) (τ : ℝ) (ln : ℝ → ℕ → ℝ) : Prop :=
  LevelSound f aL ∧
    ∀ (D : Finset α) (s i : ℕ),
      aL ⟨D, s, i⟩ none ≤ ENNReal.ofReal (ln (markedFrac f D s) i + τ)

end U02C8
