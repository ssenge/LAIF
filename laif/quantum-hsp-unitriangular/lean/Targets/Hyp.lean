import Mathlib
import UnitriHSPMain
import Targets.QModel

/-!
# Cited results as machine-level hypotheses

Each cited result is a `def ... : Prop` for one prime `p` and label length `l`, with an explicit size
budget `Budget c p l = c (wid p + l)^c`. The circuits are in the gate model of `Targets.QModel`.
The subgroup solvers [2, Theorem 6] and [5] output up to six generators of the hidden subgroup.
The reduction [1, Proposition 2] outputs either the hidden subgroup or a residual instance given by
circuits for a residual oracle and a decoding map (a group homomorphism). Amplitude amplification with unknown success
probability [4, Theorem 3] is stated for circuits with a flag qubit.
-/

namespace Targets
open UnitriHSP
open scoped Classical

/-- The size budget for polylogarithmic circuits with constant `c`. -/
def Budget (c p l : ℕ) : ℕ := c * (wid p + l) ^ c

/-- Up to six generators decoded from a bit string, the subgroup they generate. -/
noncomputable def decodeGens (p : ℕ) [Fact p.Prime] (w : Bits (6 * (6 * wid p))) : Subgroup (U4 p) :=
  Subgroup.closure (Set.range fun i : Fin 6 => decodeU p (fun q => getBit w ((i : ℕ) * (6 * wid p) + q)))

/-- Probability that the measured generators generate `H`. -/
noncomputable def probSub {p : ℕ} [Fact p.Prime] {n m l : ℕ} (O : Bits m → Bits l) (C : Circ n m l)
    (out : Fin (6 * (6 * wid p)) → Fin n) (H : Subgroup (U4 p)) : ℝ :=
  ∑ w : Bits (6 * (6 * wid p)), if decodeGens p w = H then outProb O C out w else 0

/-- Probability mass of the event `flag = 1` and `res = ρ` before measurement. -/
noncomputable def goodMass {n m l k : ℕ} (O : Bits m → Bits l) (C : Circ n m l) (flag : Fin n)
    (res : Fin k → Fin n) (ρ : Bits k) : ℝ :=
  ∑ b : Bits n, if b flag = true ∧ readReg res b = ρ then ‖run O C (basis (fun _ => false)) b‖ ^ 2 else 0

/-- A well-formed circuit with injective output register within the budget. -/
def SmallCirc (c p l : ℕ) {n : ℕ} (C : Circ n (6 * wid p) l) : Prop :=
  n ≤ Budget c p l ∧ C.length ≤ Budget c p l ∧ queries C ≤ Budget c p l ∧ ∀ i ∈ C, i.WF

/-- A subgroup solver circuit for the group `A`: bounded error at confidence 9/10 on every
hiding function of a subgroup of `A`. -/
def SolverCirc (p : ℕ) [Fact p.Prime] (c l : ℕ) (A : Subgroup (U4 p)) : Prop :=
  ∃ (n : ℕ) (C : Circ n (6 * wid p) l) (out : Fin (6 * (6 * wid p)) → Fin n),
    SmallCirc c p l C ∧ Function.Injective out ∧
    ∀ (g : U4 p → Bits l) (H : Subgroup (U4 p)), HidesOn A (fun x : A => g x) H →
      9 / 10 ≤ probSub (bitOracle g) C out H

/-- [2, Theorem 6] for `F_p^4 ⋊ Z_p` with an arbitrary action. -/
def HSP_FpmZp_circ (p : ℕ) [Fact p.Prime] (c l : ℕ) : Prop :=
  ∀ A : Subgroup (U4 p), Split4 A → SolverCirc p c l A

/-- [5] for the Heisenberg group of order p^5. -/
def HSP_Heisenberg_circ (p : ℕ) [Fact p.Prime] (c l : ℕ) : Prop :=
  SolverCirc p c l (heisenberg p)

/-- Residual instance produced by the reduction: a known generator, a circuit with queries to `f`
computing a residual oracle, and a decoding map given by a classical circuit. -/
structure Residual (p : ℕ) [Fact p.Prime] (l : ℕ) where
  known : U4 p
  n : ℕ
  R : Circ n (6 * wid p) l
  rin : Fin (6 * wid p) → Fin n
  rout : Fin l → Fin n
  n' : ℕ
  D : Circ n' 0 0
  din : Fin (6 * wid p) → Fin n'
  dout : Fin (6 * wid p) → Fin n'
  dec : U4 p → U4 p

/-- Outcome of the reduction. -/
inductive RedOut (p : ℕ) [Fact p.Prime] (l : ℕ)
  | done (H : Subgroup (U4 p))
  | search (r : Residual p l)

/-- A residual instance is valid for `f` and `H` within budget `c`: the residual oracle is computed
by `R`, the decoding map by `D`, and the residual subgroup `T` lies in the remaining cases. -/
def ValidOut {p : ℕ} [Fact p.Prime] {l : ℕ} (c : ℕ) (f : U4 p → Bits l) (H : Subgroup (U4 p)) :
    RedOut p l → Prop
  | .done L => L = H
  | .search r => SmallCirc c p l r.R ∧ r.D.length ≤ Budget c p l ∧
      (∀ x y, r.dec (x * y) = r.dec x * r.dec y) ∧
      ∃ f' : U4 p → Bits l, Computes (bitOracle f) r.R r.rin r.rout (bitOracle f') ∧
        Computes (fun _ => fun i => i.elim0) r.D r.din r.dout
          (fun x => encodeU (r.dec (decodeU p (getBit x)))) ∧
        ∃ T, Hides f' T ∧ Remaining T (Subgroup.zpowers r.known) ∧
          Subgroup.closure (r.dec '' T) = H

/-- [1, Proposition 2]: given solvers for the axis and Heisenberg branches, a circuit outputs the
hidden subgroup or a valid residual instance with probability at least 9/10. -/
def HSPReduction_circ (p : ℕ) [Fact p.Prime] (c l : ℕ) : Prop :=
  HSP_FpmZp_circ p c l → HSP_Heisenberg_circ p c l →
  ∃ (d n : ℕ) (C : Circ n (6 * wid p) l) (out : Fin d → Fin n) (interp : Bits d → RedOut p l),
    SmallCirc c p l C ∧ Function.Injective out ∧
    ∀ (f : U4 p → Bits l) (H : Subgroup (U4 p)), Hides f H →
      9 / 10 ≤ ∑ w : Bits d, if ValidOut c f H (interp w) then outProb (bitOracle f) C out w else 0

/-- [4, Theorem 3]: amplitude amplification with unknown success probability, for circuits with a
flag qubit whose good outcomes are at most one value `ρ` of the result register, with the lower
bound `1/N` on the good mass. The amplified circuit never reports a find when there is no good mass. -/
def Amplification_circ (c : ℕ) : Prop :=
  ∀ {n m l k : ℕ} (O : Bits m → Bits l) (A : Circ n m l) (flag : Fin n) (res : Fin k → Fin n)
    (N : ℕ), 1 ≤ N → (∀ i ∈ A, i.WF) →
    ∃ (n' : ℕ) (B : Circ n' m l) (flag' : Fin n') (res' : Fin k → Fin n'),
      (∀ i ∈ B, i.WF) ∧ n' ≤ c * (n + 1) ∧
      queries B ≤ c * (Nat.sqrt N + 1) * queries A ∧
      gates B ≤ c * (Nat.sqrt N + 1) * (A.length + n + 1) ∧
      (∀ ρ : Bits k, (∀ σ, σ ≠ ρ → goodMass O A flag res σ = 0) →
        (1 : ℝ) / N ≤ goodMass O A flag res ρ → 9 / 10 ≤ goodMass O B flag' res' ρ) ∧
      ((∀ σ, goodMass O A flag res σ = 0) → ∀ σ, goodMass O B flag' res' σ = 0)

/-- A polynomial size bound in the circuit parameters. -/
def PolyB (c c₁ p l : ℕ) : ℕ := c₁ * (c + 1) * (wid p + l) ^ (c + c₁)

end Targets
