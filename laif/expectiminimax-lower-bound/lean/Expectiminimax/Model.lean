import Mathlib

/-!
# Expectiminimax lower bound: definitions

The tree model, the explicit unitary query model, the general adversary bound for partial Boolean
functions, and the cited results stated as hypotheses.
-/

namespace Expectiminimax

open Finset Matrix
open scoped Matrix.Norms.L2Operator
open Classical

/-! ### Complete trees with layer kinds -/

/-- The kind of a layer of the tree: mean at a chance layer, maximum or minimum at a deterministic layer. -/
inductive Kind | chance | max | min
  deriving DecidableEq

/-- Leaves of a complete tree with branching `d` and one layer for each entry of the list: a leaf is a path. -/
def Idx (d : ℕ) {κ : Type} : List κ → Type
  | [] => Unit
  | _ :: l => Fin d × Idx d l

instance fintypeIdx (d : ℕ) {κ : Type} : (l : List κ) → Fintype (Idx d l)
  | [] => inferInstanceAs (Fintype Unit)
  | _ :: l => by haveI := fintypeIdx d l; exact inferInstanceAs (Fintype (Fin d × Idx d l))

/-- The value of the root of a complete tree with branching `d`, layers `ks` from the root down, and
leaf values `x`: the mean at a chance layer, the maximum or the minimum at a deterministic layer. -/
noncomputable def treeVal (d : ℕ) : (ks : List Kind) → (Idx d ks → ℝ) → ℝ
  | [], x => x ()
  | k :: ks, x =>
      let c : Fin d → ℝ := fun i => treeVal d ks (fun p => x (i, p))
      match k with
      | Kind.chance => (∑ i, c i) / d
      | Kind.max => ⨆ i, c i
      | Kind.min => ⨅ i, c i

/-- The layers of a tree of depth `2m` whose root is a chance node: chance layer, deterministic layer,
and so on; `σ j = true` means that the `j`-th deterministic layer is a maximum. -/
def treeKinds (σ : List Bool) : List Kind :=
  σ.flatMap (fun b => [Kind.chance, if b then Kind.max else Kind.min])

/-! ### The explicit unitary query model -/

/-- The state space of a query algorithm: a query register `ι`, a data register `W` on which the letter
acts, and a workspace `A`. -/
abbrev St (ι W A : Type) := ι × W × A

/-- The oracle of the input `x : ι → Al`: the query register is kept, and the data register is acted on by
the unitary `U (x v)` of the letter at the queried position `v`. -/
noncomputable def oracle {ι Al W A : Type} [Fintype W] (U : Al → Matrix W W ℂ) (x : ι → Al) :
    Matrix (St ι W A) (St ι W A) ℂ :=
  Matrix.of fun s s' => if s.1 = s'.1 ∧ s.2.2 = s'.2.2 then U (x s.1) s.2.1 s'.2.1 else 0

/-- A quantum query algorithm on inputs `ι → Al`: a unit initial state, unitaries between queries, a unitary
for each letter, and the oracle is applied between consecutive unitaries. -/
structure QAlg (ι Al W A : Type) [Fintype ι] [Fintype W] [Fintype A] where
  /-- the action of each letter -/
  U : Al → Matrix W W ℂ
  hU : ∀ σ, U σ ∈ Matrix.unitaryGroup W ℂ
  /-- the unitaries between the queries -/
  V : ℕ → Matrix (St ι W A) (St ι W A) ℂ
  hV : ∀ k, V k ∈ Matrix.unitaryGroup (St ι W A) ℂ
  /-- the initial state -/
  ψ0 : St ι W A → ℂ
  hψ0 : ∑ s, ‖ψ0 s‖ ^ 2 = 1

variable {ι Al W A : Type} [Fintype ι] [Fintype W] [Fintype A]

/-- The state after `k` queries on the input `x`. -/
noncomputable def QAlg.state (alg : QAlg ι Al W A) (x : ι → Al) : ℕ → (St ι W A → ℂ)
  | 0 => alg.V 0 *ᵥ alg.ψ0
  | k + 1 => alg.V (k + 1) *ᵥ (oracle alg.U x *ᵥ alg.state x k)

/-- The probability of the outcomes `P` after `T` queries on the input `x`. -/
noncomputable def QAlg.prob (alg : QAlg ι Al W A) (T : ℕ) (x : ι → Al) (P : St ι W A → Prop) : ℝ :=
  ∑ s ∈ univ.filter P, ‖alg.state x T s‖ ^ 2

/-- A letter-restricted copy of an algorithm: the same algorithm used on inputs over a subalphabet. -/
noncomputable def QAlg.comap {Al' : Type} (alg : QAlg ι Al W A) (e : Al' → Al) : QAlg ι Al' W A where
  U := fun σ => alg.U (e σ)
  hU := fun σ => alg.hU (e σ)
  V := alg.V
  hV := alg.hV
  ψ0 := alg.ψ0
  hψ0 := alg.hψ0

/-! ### Partial Boolean functions and the general adversary bound -/

/-- A partial Boolean function on `{0,1}^ι`: a finite domain and the function on it. -/
structure PFun (ι : Type) [Fintype ι] where
  dom : Finset (ι → Bool)
  f : (ι → Bool) → Bool

/-- The adversary matrices of `F`: real symmetric matrices indexed by the domain that vanish on pairs with
equal function value, and are nonzero. -/
def PFun.Valid {ι : Type} [Fintype ι] (F : PFun ι) (Γ : Matrix F.dom F.dom ℝ) : Prop :=
  Γ.transpose = Γ ∧ (∀ x y, F.f x.1 = F.f y.1 → Γ x y = 0) ∧ Γ ≠ 0

/-- The matrix `Γ ∘ D_i`, where `D_i` is the indicator of `x i ≠ y i`. -/
def PFun.maskAt {ι : Type} [Fintype ι] (F : PFun ι) (Γ : Matrix F.dom F.dom ℝ) (i : ι) :
    Matrix F.dom F.dom ℝ :=
  Matrix.of fun x y => if x.1 i ≠ y.1 i then Γ x y else 0

/-- `Adv±(F) ≥ r`: for every `r' < r` with `r' > 0` there is an adversary matrix `Γ` with
`‖Γ‖ ≥ r' · max_i ‖Γ ∘ D_i‖`; this says that the supremum over adversary matrices of
`‖Γ‖ / max_i ‖Γ ∘ D_i‖` is at least `r`. -/
def AdvAtLeast {ι : Type} [Fintype ι] (F : PFun ι) (r : ℝ) : Prop :=
  ∀ r' : ℝ, r' < r → 0 < r' → ∃ Γ : Matrix F.dom F.dom ℝ, F.Valid Γ ∧
    ∀ i, r' * ‖F.maskAt Γ i‖ ≤ ‖Γ‖

/-- Composition `F ∘ G^n` of partial Boolean functions: `n` blocks each in the domain of `G`, whose values lie
in the domain of `F`. -/
noncomputable def PFun.comp {n : ℕ} {κ : Type} [Fintype κ] (F : PFun (Fin n)) (G : PFun κ) : PFun (Fin n × κ) where
  dom := univ.filter fun x => (∀ i, (fun j => x (i, j)) ∈ G.dom) ∧ (fun i => G.f (fun j => x (i, j))) ∈ F.dom
  f := fun x => F.f (fun i => G.f (fun j => x (i, j)))

/-- Cited, [2, Lemma 6] (composition of the general adversary bound for partial Boolean functions):
`Adv±(F ∘ G^n) ≥ Adv±(F) · Adv±(G)`. -/
def CompositionLemma : Prop :=
  ∀ (n : ℕ) (κ : Type) [Fintype κ] (F : PFun (Fin n)) (G : PFun κ) (a b : ℝ), 0 < a → 0 < b →
    AdvAtLeast F a → AdvAtLeast G b → AdvAtLeast (F.comp G) (a * b)

/-- Cited, [3, Thm. 1.1] and [5] (the general adversary bound is a lower bound for bounded-error quantum query
complexity of a partial function, in the explicit unitary model; the constant `1/16` is below the
constant `(1 - 2 sqrt(ε(1-ε)))/2 = 0.067...` at error `ε = 1/4`): if an algorithm with `T` queries errs
(outputs a value other than `F x`) with probability at most `1/4` on every `x` in the domain, then `T ≥ Adv±(F)/16`. -/
def AdversaryLowerBound : Prop :=
  ∀ (ι W A : Type) [Fintype ι] [Fintype W] [Fintype A] (F : PFun ι) (alg : QAlg ι Bool W A)
    (out : St ι W A → Bool) (T : ℕ) (r : ℝ), 0 < r → AdvAtLeast F r →
    (∀ x ∈ F.dom, alg.prob T x (fun s => out s ≠ F.f x) ≤ 1 / 4) → r / 16 ≤ (T : ℝ)

end Expectiminimax
