import Mathlib
import ShorB
import ShorC
import U10T1_Machine
import U10T1_Circuit
import U10T1_Prog
import U10T1_Reg
import U10T1_RP
import U10T1_FanOut
import U10C2_Main
import U10C4_Main
import U10C3a_Main

/-!
# Interface of the factoring gate counts: oblivious multitape machines and the statements passed between modules

A deterministic multitape machine is a `U10T1.Template`.  The cited multiplier of [1] is the named
hypothesis `Mult567`.  The other `def ... : Prop` below are statements proved in other modules and
used as explicit arguments, so that each module can be proved independently.
-/

namespace U10R
open U10T1

section
variable {d : ℕ} {Q Γ : Type}

/-- Configuration of the machine after `t` steps on the input bits `x`. -/
noncomputable def runCfg (T : Template d Q Γ) (n : ℕ) (x : ℕ → Bool) (t : ℕ) : Cfg d Q Γ :=
  (T.M.step)^[t] (T.init n x)

/-- The head positions of all tapes at every step `t ≤ τ` are the same for all inputs. -/
def Oblivious (T : Template d Q Γ) (n τ : ℕ) : Prop :=
  ∀ x y : ℕ → Bool, ∀ t ≤ τ, (runCfg T n x t).head = (runCfg T n y t).head

/-- After `τ` steps the output cell `k` holds the symbol of the bit `g n x k`, for `k < 2n`. -/
def Computes (T : Template d Q Γ) (g : ℕ → (ℕ → Bool) → ℕ → Bool) (n τ : ℕ) : Prop :=
  ∀ x : ℕ → Bool, ∀ k < 2 * n,
    T.dec ((runCfg T n x τ).tape (T.outLoc n k).1 (T.outLoc n k).2) = g n x k

/-- Standard layout: all heads start in cell `0`, input bit `k` is in cell `k` of tape number `0`,
and output bit `k` is in cell `k` of one fixed tape. -/
def StdLayout (T : Template d Q Γ) : Prop :=
  (∀ n, T.h0 n = fun _ => 0) ∧ (∀ n k, (T.inLoc n k).1.val = 0 ∧ (T.inLoc n k).2 = (k : ℤ)) ∧
    ∃ i0 : Fin d, ∀ n k, T.outLoc n k = (i0, (k : ℤ))

end

/-- A family of deterministic multitape machines (finitely many states and symbols), one for the
whole family, that computes `g` for all large `n` in at most `C * B n` steps with head positions that do
not depend on the input. -/
def OblMachine (g : ℕ → (ℕ → Bool) → ℕ → Bool) (B : ℕ → ℝ) : Prop :=
  ∃ (d : ℕ) (Q Γ : Type) (_ : Fintype Q) (_ : Fintype Γ) (_ : DecidableEq Q) (_ : DecidableEq Γ)
    (T : Template d Q Γ) (C : ℝ) (N : ℕ),
    ∀ n ≥ N, ∃ τ : ℕ, (τ : ℝ) ≤ C * B n ∧ Oblivious T n τ ∧ Computes T g n τ

/-- The multiplier of [1] (source: the multitape multiplier of the cited preprint, sections 2 to 6 and
the time bound of Theorem 5.1 with Section 6.3), in the oblivious form: for every `ε > 0` a deterministic
multitape machine in the standard layout multiplies two `n`-bit integers for all large `n` in at most
`C n (1 + log₂ n)^(1/2+ε)` steps, and its head positions depend only on `n`. -/
def Mult567 : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ (d : ℕ) (Q Γ : Type) (_ : Fintype Q) (_ : Fintype Γ) (_ : DecidableEq Q)
    (_ : DecidableEq Γ) (T : Template d Q Γ) (C : ℝ) (N : ℕ), StdLayout T ∧
    ∀ n ≥ N, ∃ τ : ℕ, (τ : ℝ) ≤ C * (n * (1 + Real.logb 2 n) ^ (1 / 2 + ε)) ∧
      Oblivious T n τ ∧ Computes T mulFn n τ

/-- Boolean circuits of fan-in and fan-out at most 2 for `n`-bit multiplication of size
`K n (log n)^(1/2+ε)`, in the gate-list model of `U10T1_Circuit`. -/
def T1Circ : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ (K : ℝ) (N : ℕ), ∀ n ≥ N, ∃ C : Circuit (2 * n),
    C.WF ∧ FanOut2 C ∧ ComputesFn n mulFn C ∧ (C.size : ℝ) ≤ K * n * Real.log n ^ (1 / 2 + ε)

/-- Size constant of the unrolled circuit of a machine with `q` states, `g` symbols and `d` tapes. -/
def unrollConst (q g d : ℕ) : ℕ := 1000 * (q + d * g + 2) * (d + 1) * (g + 1) * 2 ^ (q + d * g)

/-- Size constant of one step of the register program of a machine. -/
def stepConst (q g d : ℕ) : ℕ := 5 * (q + d * g) * 2 ^ (q + d * g)

section
variable {d : ℕ} {Q Γ : Type} [DecidableEq Q] [DecidableEq Γ] [Fintype Q] [Fintype Γ]

/-- The registers that carry the state and the cells of `Cells` (without the head marks). -/
def CellRegs (Cells : Finset (Fin d × ℤ)) : Reg d Q Γ → Prop :=
  fun r => (∃ i u a, r = Reg.cell i u a ∧ (i, u) ∈ Cells) ∨ ∃ q, r = Reg.st q

end

/-- Step simulation (proved in module R1): an oblivious machine is a register program with one local
step per machine step; the program does not depend on the input. -/
def I_StepSim : Prop :=
  ∀ {d : ℕ} {Q Γ : Type} [DecidableEq Q] [DecidableEq Γ] [Fintype Q] [Fintype Γ]
    (T : Template d Q Γ) (n τ : ℕ) (Cells : Finset (Fin d × ℤ)),
    Oblivious T n τ → (∀ x t, t ≤ τ → ∀ i, (i, (runCfg T n x t).head i) ∈ Cells) →
    ∃ P : List (Step (Reg d Q Γ)),
      progSize P ≤ stepConst (Fintype.card Q) (Fintype.card Γ) d * τ ∧
      (∀ s ∈ P, ∀ r ∈ s.Ωi ++ s.Ωo, CellRegs Cells r) ∧
      ∀ (x : ℕ → Bool) (V : Reg d Q Γ → Bool),
        AgreeOn (CellRegs Cells) V (encCfg (T.init n x) x) →
        AgreeOn (CellRegs Cells) (progSem P V) (encCfg (runCfg T n x τ) x)

/-- Unrolling (proved in module R2): an oblivious machine with time `τ` is a circuit of fan-in and
fan-out at most 2 with `O(τ + n)` gates, the constant depending only on the numbers of states, symbols
and tapes. -/
def I_Unroll : Prop :=
  ∀ {d : ℕ} {Q Γ : Type} [DecidableEq Q] [DecidableEq Γ] [Fintype Q] [Fintype Γ]
    (T : Template d Q Γ) (n τ : ℕ), Oblivious T n τ →
    ∃ C : Circuit (2 * n), C.WF ∧ FanOut2 C ∧ C.outs.length = 2 * n ∧
      C.size ≤ unrollConst (Fintype.card Q) (Fintype.card Γ) d * (τ + n + 1) ∧
      ∀ x : ℕ → Bool, C.eval ((List.range (2 * n)).map x) =
        (List.range (2 * n)).map
          (fun k => T.dec ((runCfg T n x τ).tape (T.outLoc n k).1 (T.outLoc n k).2))

end U10R
