import Mathlib

/-!
# Quantum query algorithms and the spectral adversary bound

A quantum query algorithm with `T` queries on the state space `ℂ^(Q × Bool × W)` applies
`U_T O U_{T-1} O ⋯ O U_0` to a fixed unit vector, where `O_x` is the standard oracle
`|q, b, w⟩ ↦ |q, b ⊕ x_q, w⟩`, and then reads the output off the basis state.

The spectral adversary bound ([3]; [4, Theorem 2], in the
normalisation with the factor `(1 - 2 √(ε(1-ε)))/2`) and the form [5, Theorem 315] of
Hilbert's inequality are stated as propositions to be taken as hypotheses.
-/

namespace HalfGraph

open Matrix

/-- The spectral norm of a real square matrix indexed by a finite type. -/
noncomputable def specNorm {X : Type} [Fintype X] [DecidableEq X] (Γ : Matrix X X ℝ) : ℝ :=
  ‖Matrix.toEuclideanCLM (n := X) (𝕜 := ℝ) Γ‖

/-- A quantum query algorithm with `T` queries to an input `Q → Bool`, with workspace `W`
and outputs in `O`. -/
structure QAlg (Q O W : Type) [Fintype Q] [DecidableEq Q] [Fintype W] [DecidableEq W]
    (T : ℕ) where
  /-- the initial state -/
  init : Q × Bool × W → ℂ
  /-- the initial state is a unit vector -/
  init_norm : ∑ k, Complex.normSq (init k) = 1
  /-- the unitaries between queries -/
  U : ℕ → Matrix.unitaryGroup (Q × Bool × W) ℂ
  /-- the output read off a basis state -/
  out : Q × Bool × W → O

variable {Q O W : Type} [Fintype Q] [DecidableEq Q] [Fintype W] [DecidableEq W]

/-- The oracle `|q, b, w⟩ ↦ |q, b ⊕ x_q, w⟩` for the input `x`. -/
def oracleApply (x : Q → Bool) (ψ : Q × Bool × W → ℂ) : Q × Bool × W → ℂ :=
  fun k => ψ (k.1, xor k.2.1 (x k.1), k.2.2)

/-- The state after `t` queries. -/
noncomputable def QAlg.state {T : ℕ} (A : QAlg Q O W T) (x : Q → Bool) :
    ℕ → (Q × Bool × W → ℂ)
  | 0 => (A.U 0 : Matrix _ _ ℂ) *ᵥ A.init
  | t + 1 => (A.U (t + 1) : Matrix _ _ ℂ) *ᵥ oracleApply x (A.state x t)

/-- The probability that the algorithm outputs `o` on the input `x`. -/
noncomputable def QAlg.prob [DecidableEq O] {T : ℕ} (A : QAlg Q O W T) (x : Q → Bool) (o : O) : ℝ :=
  ∑ k ∈ Finset.univ.filter (fun k => A.out k = o), Complex.normSq (A.state x T k)

/-- The input `x_q` of the input `x`, restricted to the pairs on which two inputs differ. -/
noncomputable def advRestrict {X : Type} [Fintype X] [DecidableEq X] (inp : X → Q → Bool)
    (Γ : Matrix X X ℝ) (q : Q) : Matrix X X ℝ :=
  Matrix.of fun x y => if inp x q ≠ inp y q then Γ x y else 0

/-- Spectral adversary bound ([3]; [4, Theorem 2]). If a `T`-query quantum algorithm computes `f` on every input with error at most `ε < 1/2`,
and `Γ` is a nonnegative symmetric matrix with `Γ[x,y] = 0` whenever `f x = f y`, then
`(1 - 2 √(ε(1-ε)))/2 · ‖Γ‖ ≤ T · max_q ‖Γ_q‖`. -/
def SpectralAdversary : Prop :=
  ∀ (X Q O W : Type) [Fintype X] [DecidableEq X] [Fintype Q] [DecidableEq Q]
    [Fintype W] [DecidableEq W] [DecidableEq O]
    (inp : X → Q → Bool) (f : X → O) (ε : ℝ) (T : ℕ) (A : QAlg Q O W T),
    0 ≤ ε → ε < 1 / 2 → (∀ x, 1 - ε ≤ A.prob (inp x) (f x)) →
    ∀ Γ : Matrix X X ℝ, (∀ x y, 0 ≤ Γ x y) → Γ.IsSymm → (∀ x y, f x = f y → Γ x y = 0) →
      (1 - 2 * Real.sqrt (ε * (1 - ε))) / 2 * specNorm Γ ≤
        T * ⨆ q, specNorm (advRestrict inp Γ q)

/-- Hilbert's inequality with the sharp constant ([5, Theorem 315]), for nonnegative sequences supported on finite sets `S`, `T` of indices:
`∑_{s ∈ S, t ∈ T} u_s v_t / (s + t + 1) ≤ π ‖u‖ ‖v‖`. -/
def HilbertIneq : Prop :=
  ∀ (S T : Finset ℕ) (u v : ℕ → ℝ), (∀ s ∈ S, 0 ≤ u s) → (∀ t ∈ T, 0 ≤ v t) →
    ∑ s ∈ S, ∑ t ∈ T, u s * v t / ((s : ℝ) + t + 1) ≤
      Real.pi * Real.sqrt (∑ s ∈ S, u s ^ 2) * Real.sqrt (∑ t ∈ T, v t ^ 2)

end HalfGraph
