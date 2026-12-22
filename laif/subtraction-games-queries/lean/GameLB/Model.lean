import Mathlib

/-!
# The unitary query model

The basis states are `(o, b, w)`: a query index `o` (`none` means that nothing is queried), an answer bit `b` and a
workspace `w`. A query to the input `x` maps `(o, b, w)` to `(o, b xor x o, w)`. An algorithm starts in a basis
state, applies a unitary, then alternates queries and unitaries, and is measured in the computational basis.
-/

namespace GameLB

/-- A quantum query algorithm with query indices `I` and outputs `E`. -/
structure Algo (I E : Type) [Fintype I] where
  /-- Workspace. -/
  W : Type
  [finW : Fintype W]
  [decW : DecidableEq W]
  /-- Initial basis state. -/
  start : Option I × Bool × W
  /-- The unitary applied after `t` queries. -/
  U : ℕ → (letI := finW; EuclideanSpace ℂ (Option I × Bool × W) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Option I × Bool × W))
  /-- Output read from the measured basis state. -/
  out : Option I × Bool × W → E

attribute [instance] Algo.finW Algo.decW

namespace Algo

variable {I E : Type} [Fintype I] [DecidableEq I] (A : Algo I E)

/-- The query as a permutation of the basis states. -/
def flip {W : Type} (x : I → Bool) : Equiv.Perm (Option I × Bool × W) :=
  Function.Involutive.toPerm (fun p => (p.1, xor p.2.1 (p.1.elim false x), p.2.2))
    (fun p => by simp)

/-- The query unitary. -/
noncomputable def oracle (x : I → Bool) :
    EuclideanSpace ℂ (Option I × Bool × A.W) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Option I × Bool × A.W) :=
  LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ (flip x)

/-- The state after `t` queries. -/
noncomputable def state (x : I → Bool) : ℕ → EuclideanSpace ℂ (Option I × Bool × A.W)
  | 0 => A.U 0 (EuclideanSpace.single A.start 1)
  | t + 1 => A.U (t + 1) (A.oracle x (state x t))

/-- Probability of the output `e` after `T` queries. -/
noncomputable def prob [DecidableEq E] (x : I → Bool) (T : ℕ) (e : E) : ℝ :=
  ∑ b, if A.out b = e then ‖(A.state x T) b‖ ^ 2 else 0

/-- With `T` queries the algorithm computes `f` on the inputs `x d` with error at most `1/3`. -/
def Computes [DecidableEq E] {D : Type} (T : ℕ) (x : D → I → Bool) (f : D → E) : Prop :=
  ∀ d, 2 / 3 ≤ A.prob (x d) T (f d)

/-- Postprocessing of the output. -/
def map {F : Type} (g : E → F) : Algo I F :=
  { W := A.W, start := A.start, U := A.U, out := fun b => g (A.out b) }

theorem computes_map [DecidableEq E] {F D : Type} [DecidableEq F] (g : E → F) {T : ℕ} {x : D → I → Bool}
    {f : D → E} (h : A.Computes T x f) : (A.map g).Computes T x (fun d => g (f d)) := by
  intro d
  refine le_trans (h d) (Finset.sum_le_sum fun b _ => ?_)
  show (if A.out b = f d then ‖(A.state (x d) T) b‖ ^ 2 else 0) ≤
    (if g (A.out b) = g (f d) then ‖((A.map g).state (x d) T) b‖ ^ 2 else 0)
  have e : ∀ t, (A.map g).state (x d) t = A.state (x d) t := by
    intro t
    induction t with
    | zero => rfl
    | succ t ih => simp only [state, ih]; rfl
  rw [e]
  split_ifs with h1 h2
  · rfl
  · exact absurd (congrArg g h1) h2
  · positivity
  · rfl

end Algo

end GameLB
