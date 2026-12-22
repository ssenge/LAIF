import Mathlib.Tactic
import Mathlib.LinearAlgebra.UnitaryGroup

/-!
# An explicit unitary query model

A `T`-query algorithm over the index set `ι` with work space `W` and output set `O` is a start vector, unitaries
`U₀, …, U_T` on `ℂ^(ι × W)` and an output map on basis states. The query oracle for an input string
`s : ι → Bool` multiplies the basis state `|i, w⟩` by `(-1)^(s i)`.
-/

namespace Stock

open scoped BigOperators

/-- A `T`-query quantum algorithm. -/
structure QAlg (ι W : Type) [Fintype ι] [Fintype W] [DecidableEq ι] [DecidableEq W] (T : ℕ) (O : Type) where
  init : ι × W → ℂ
  norm_init : ∑ p, Complex.normSq (init p) = 1
  U : ℕ → Matrix.unitaryGroup (ι × W) ℂ
  out : ι × W → O

variable {ι W : Type} [Fintype ι] [Fintype W] [DecidableEq ι] [DecidableEq W] {T : ℕ} {O : Type}

/-- The phase oracle for the string `s`. -/
def oracle (s : ι → Bool) (ψ : ι × W → ℂ) : ι × W → ℂ :=
  fun p => (if s p.1 then (-1 : ℂ) else 1) * ψ p

/-- The state after `k` queries on the input string `s`. -/
noncomputable def QAlg.state (A : QAlg ι W T O) (s : ι → Bool) : ℕ → ι × W → ℂ
  | 0 => (A.U 0 : Matrix (ι × W) (ι × W) ℂ).mulVec A.init
  | k + 1 => (A.U (k + 1) : Matrix (ι × W) (ι × W) ℂ).mulVec (oracle s (A.state s k))

open Classical in
/-- Probability that the output lies in `S` after the `T` queries. -/
noncomputable def QAlg.probIn (A : QAlg ι W T O) (s : ι → Bool) (S : Set O) : ℝ :=
  ∑ p, if A.out p ∈ S then Complex.normSq (A.state s T p) else 0

lemma QAlg.probIn_mono (A : QAlg ι W T O) (s : ι → Bool) {S S' : Set O} (h : S ⊆ S') :
    A.probIn s S ≤ A.probIn s S' := by
  classical
  unfold QAlg.probIn
  refine Finset.sum_le_sum fun p _ => ?_
  by_cases hp : A.out p ∈ S
  · simp [hp, h hp]
  · simp only [hp, ite_false]; split_ifs <;> simp [Complex.normSq_nonneg]

/-- Relabel the output. -/
def QAlg.map {O' : Type} (A : QAlg ι W T O) (g : O → O') : QAlg ι W T O' :=
  ⟨A.init, A.norm_init, A.U, g ∘ A.out⟩

lemma QAlg.state_map {O' : Type} (A : QAlg ι W T O) (g : O → O') (s : ι → Bool) (k : ℕ) :
    (A.map g).state s k = A.state s k := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [QAlg.state, ih]; rfl

lemma QAlg.probIn_map {O' : Type} (A : QAlg ι W T O) (g : O → O') (s : ι → Bool) (S : Set O') :
    (A.map g).probIn s S = A.probIn s (g ⁻¹' S) := by
  classical
  unfold QAlg.probIn
  simp only [QAlg.state_map]
  rfl

end Stock
