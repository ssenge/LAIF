import Mathlib

/-!
# Unitary query model over the alphabet `ZMod 3`

A `T`-query algorithm on texts `x : Fin n → ZMod 3` acts on the Hilbert space with orthonormal basis
`Fin n × ZMod 3 × W` (position register, letter register, finite work register `W`); states are
coordinate vectors `Fin n × ZMod 3 × W → ℂ`. The oracle is the unitary
`O_x |j, a, w⟩ = |j, a + x_j, w⟩`. The algorithm applies `U_0`, then alternately `O_x` and `U_t`
(`t = 1, …, T`), and accepts with the squared norm of the component in the basis set `acc`.
-/

namespace DictMatch

open Matrix

/-- Basis index set of the algorithm space. -/
abbrev Idx (n : ℕ) (W : Type) := Fin n × ZMod 3 × W

/-- Coordinate vectors of the Hilbert space `ℂ^(Fin n × ZMod 3 × W)`. -/
abbrev Vec (n : ℕ) (W : Type) := Idx n W → ℂ

/-- The query oracle `O_x |j, a, w⟩ = |j, a + x_j, w⟩`, acting on coordinates. -/
def oracle {n : ℕ} {W : Type} (x : Fin n → ZMod 3) (ψ : Vec n W) : Vec n W :=
  fun p => ψ (p.1, p.2.1 - x p.1, p.2.2)

/-- A unitary algorithm: unitaries `U_0, U_1, …` (only `U_0..U_T` are used), a unit initial state,
and a basis set `acc` of accepting outcomes. -/
structure QAlg (n : ℕ) (W : Type) [Fintype W] [DecidableEq W] where
  U : ℕ → unitaryGroup (Idx n W) ℂ
  init : Vec n W
  init_norm : ∑ p, Complex.normSq (init p) = 1
  acc : Finset (Idx n W)

variable {n : ℕ} {W : Type} [Fintype W] [DecidableEq W]

/-- State after `t` queries: `ψ_0 = U_0 init`, `ψ_{t+1} = U_{t+1} O_x ψ_t`. -/
def QAlg.state (alg : QAlg n W) (x : Fin n → ZMod 3) : ℕ → Vec n W
  | 0 => (alg.U 0 : Matrix (Idx n W) (Idx n W) ℂ) *ᵥ alg.init
  | t + 1 => (alg.U (t + 1) : Matrix (Idx n W) (Idx n W) ℂ) *ᵥ oracle x (alg.state x t)

/-- Probability of accepting after `T` queries. -/
noncomputable def QAlg.accProb (alg : QAlg n W) (x : Fin n → ZMod 3) (T : ℕ) : ℝ :=
  ∑ p ∈ alg.acc, Complex.normSq (alg.state x T p)

/-- The `T`-query algorithm computes `f` on the input set `S` with error at most `ε`. -/
def Computes (alg : QAlg n W) (T : ℕ) (S : Finset (Fin n → ZMod 3))
    (f : (Fin n → ZMod 3) → Bool) (ε : ℝ) : Prop :=
  ∀ x ∈ S, (f x = true → 1 - ε ≤ alg.accProb x T) ∧ (f x = false → alg.accProb x T ≤ ε)

theorem Computes.mono {alg : QAlg n W} {T : ℕ} {S S' : Finset (Fin n → ZMod 3)}
    {f : (Fin n → ZMod 3) → Bool} {ε : ℝ} (h : Computes alg T S f ε) (hS : S' ⊆ S) :
    Computes alg T S' f ε := fun x hx => h x (hS hx)

/-- The oracle preserves the squared norm of a state. -/
theorem oracle_sum_normSq (x : Fin n → ZMod 3) (ψ : Vec n W) :
    ∑ p, Complex.normSq (oracle x ψ p) = ∑ p, Complex.normSq (ψ p) := by
  let e : Idx n W ≃ Idx n W :=
    { toFun := fun p => (p.1, p.2.1 - x p.1, p.2.2)
      invFun := fun p => (p.1, p.2.1 + x p.1, p.2.2)
      left_inv := fun p => by simp
      right_inv := fun p => by simp }
  exact Fintype.sum_equiv e _ _ (fun p => rfl)

end DictMatch
