import CollListG
import U02CM_Main
import Units.T07_Termination_Scans
import Units.T10_Adaptive_Stop

/-!
# Interface for the expected cost of the collision listing run

Shared query pricing (`Prm`, `gcost`), named hypotheses for published results (`H_Radix`, `H_BBHT`),
interface propositions (`I_Level`, `I_Finds`, `I_FindsP`), the promise-version program
(`listProgP`, obtained by replacing Grover recovery queries with pure extraction), and the output
statement (`I_Run`) for the whole run `CollListG.listProg`.
-/

namespace U02C6

open QueryModel QueryModel.Prog CollList CollListMain CollListG
open scoped ENNReal

/-- Unit prices for the queries of the algorithm: level step price `κ`, Grover recovery price `B`,
radix tree setup price `C₁`, and classical sampling price `T₁`. -/
structure Prm where
  κ : ℕ
  B : ℕ
  C₁ : ℕ
  T₁ : ℕ

section Queries

variable {α β : Type} [DecidableEq α] [DecidableEq β]

/-- Deterministic cost assigned to each query of `CollListG.GQ`. The Grover query cost charges the
expected bound of [6, Theorem 3] deterministically as a function of the queried domain and values. -/
noncomputable def gcost (f : α → β) (P : Prm) (mT mC : ℕ) (rr : ℕ → ℕ) : GQ α β → ℕ
  | .lvl q => levelCost P.κ q
  | .test _ i => mT * (P.T₁ * rr i)
  | .setup _ i => P.C₁ * rr i
  | .grover D U => P.B * (∑ u ∈ U, Nat.sqrt (D.card * (cls D f u).card) + Nat.sqrt D.card + 1)
  | .cert D s i => mC * levelCost P.κ ⟨D, s, i⟩
  | .read D => D.card

/-- Level-search specification: the phase estimation search guarantee and soundness of extracted
marked subsets. -/
def I_Level (f : α → β) (aL : LQ α → PMF (Option (Finset α))) : Prop :=
  PhaseSearchSpec f aL ∧ LevelSound f aL

/-- [1, Section 5, Appendix Theorems 7 and 8, Algorithm 5]: radix tree setup and index sampling
operations cost at most `R` units per element in the subset size. -/
def H_Radix (P : Prm) (R : ℕ) : Prop :=
  P.C₁ ≤ R ∧ P.T₁ ≤ R

/-- [6, Theorem 3]: "This algorithm finds a solution in expected time in O(sqrt(N/t))."
Searching for all preimages of each value in `U` within `D` succeeds except with probability at
most `δ`, with per-class cost factor bounded by `B₀`. -/
def H_BBHT (f : α → β) (aG : Finset α → Finset β → PMF (Finset (β × Finset α)))
    (P : Prm) (B₀ : ℕ) (δ : ℝ≥0∞) : Prop :=
  GroverSpec f aG δ ∧ P.B ≤ B₀

/-- Invariant recording that, before termination, every element removed from `D₀` belongs to a
collision class of `D₀`. -/
def RemInv (f : α → β) (D₀ : Finset α) (y : St α β) : Prop :=
  y.fin = false → ∀ x ∈ D₀, x ∉ y.D → f x ∈ classes D₀ f

/-- Sum of square roots of sizes of the classes still present in `y.D`. -/
noncomputable def remRoot (f : α → β) (y : St α β) : ℝ :=
  ∑ u ∈ classes y.D f, Real.sqrt ((cls y.D f u).card : ℝ)

/-- Total number of elements belonging to classes still present in `y.D`. -/
noncomputable def remMass (f : α → β) (y : St α β) : ℝ :=
  ∑ u ∈ classes y.D f, ((cls y.D f u).card : ℝ)

/-- Potential charging at most one domain-drop scan (`2 * |D'| < N`), active only when `N < 4 K`. -/
noncomputable def scanPot (f : α → β) (D₀ : Finset α) (N : ℕ) (y : St α β) : ℝ :=
  if y.fin = false ∧ N < 4 * Kc f D₀ then (N : ℝ) else 0

/-- Telescoping potential for the remaining Grover recovery cost (when `groverOn = true`),
remaining amortized walk-rebuild cost, and at most one domain-drop scan. -/
noncomputable def pot (f : α → β) (D₀ : Finset α) (N : ℕ) (P : Prm) (groverOn : Bool)
    (y : St α β) : ℝ :=
  (if groverOn then 3 * (P.B : ℝ) * Real.sqrt (N : ℝ) * remRoot f y else 0) +
    2 * (P.C₁ : ℝ) * remMass f y + scanPot f D₀ N y

/-- Find-loop cost bound for `CollListG.findLoop` within a stage whose test has passed.
Adapted to the real types of `CollListG` (`Ctx`, `LoopInv`, `RemInv`, `rN`, `Ist`, `ansG`, `gcost`)
and stated in potential-telescoping form with `pot` so that Grover recovery, amortized rebuilds,
and at most one domain-drop scan sum across all stages without an extra logarithmic factor, while
walk search costs are bounded by `C_F * walkBudget N (2^i) (2 * 2^i)` and bad-answer paths by
`W_F * δ`. -/
def I_Finds (f : α → β) (D₀ : Finset α)
    (aL : LQ α → PMF (Option (Finset α)))
    (aG : Finset α → Finset β → PMF (Finset (β × Finset α)))
    (P : Prm) (mT mC : ℕ) (δ : ℝ≥0∞) (C_F : ℝ) (W_F : ℕ) : Prop :=
  ∀ (i : ℕ) (y : St α β),
    (2 ^ i) ^ 3 < D₀.card ^ 2 →
    Ctx f D₀ D₀.card (rN D₀.card i) (Ist D₀.card (rN D₀.card i)) y.D →
    LoopInv f D₀ D₀.card (rN D₀.card i) (Ist D₀.card (rN D₀.card i)) y.D y (rN D₀.card i) →
    RemInv f D₀ y →
    expCost (ansG f aL aG (rN D₀.card) mT mC) (gcost f P mT mC (rN D₀.card))
        (findLoop f D₀.card i (rN D₀.card i) (Ist D₀.card (rN D₀.card i))
          (2 * 2 ^ i) y (rN D₀.card i)) +
      ∑' z, lawOut (ansG f aL aG (rN D₀.card) mT mC)
          (findLoop f D₀.card i (rN D₀.card i) (Ist D₀.card (rN D₀.card i))
            (2 * 2 ^ i) y (rN D₀.card i)) z *
          ENNReal.ofReal (pot f D₀ D₀.card P true z) ≤
      ENNReal.ofReal (pot f D₀ D₀.card P true y) +
        ENNReal.ofReal (C_F * walkBudget (D₀.card : ℝ) ((2 : ℝ) ^ i) (2 * 2 ^ i)) +
        (W_F : ℝ≥0∞) * δ

/-- Table of classes built directly from an extraction `X` without Grover queries. -/
def extractedTable (f : α → β) (X : Finset α) : Finset (β × Finset α) :=
  (X.image f).image fun u => (u, X.filter fun x => f x = u)

/-- Promise-version find loop: replaces each `GQ.grover` query by `Prog.pure (extractedTable f X)`. -/
def findLoopP (f : α → β) (N i r I : ℕ) : ℕ → St α β → ℕ → GProg α β (St α β)
  | 0, y, _ => Prog.pure y
  | fuel + 1, y, s =>
    (searchP y.D s I).bind fun o => match o with
    | none => Prog.pure { y with fin := true }
    | some X =>
      (Prog.pure (extractedTable f X) : GProg α β _).bind fun T =>
        if 2 * (y.D \ T.biUnion Prod.snd).card < N then
          scanP ⟨y.D \ T.biUnion Prod.snd, y.out ∪ T, false⟩
        else if s - X.card < 2 ∨ 2 * (s - X.card) < r then
          Prog.query (GQ.setup (y.D \ T.biUnion Prod.snd) i) fun _ =>
            findLoopP f N i r I fuel ⟨y.D \ T.biUnion Prod.snd, y.out ∪ T, false⟩ r
        else findLoopP f N i r I fuel ⟨y.D \ T.biUnion Prod.snd, y.out ∪ T, false⟩ (s - X.card)

/-- Promise-version stage, calling `findLoopP` instead of `findLoop`. -/
noncomputable def stageP (f : α → β) (N : ℕ) (i : ℕ) (y : St α β) : GProg α β (St α β) :=
  if y.fin then Prog.pure y
  else if N < 12 ∨ ¬ ((2 ^ i) ^ 3 < N ^ 2) then scanP y
  else Prog.query (GQ.test y.D i) fun (ok : Bool) =>
    if ok = true then Prog.query (GQ.setup y.D i) fun _ =>
      findLoopP f N i (rN N i) (Ist N (rN N i)) (2 * 2 ^ i) y (rN N i)
    else Prog.pure y

/-- Promise-version whole run, with `grover` queries replaced by `pure`. -/
noncomputable def listProgP (f : α → β) (D₀ : Finset α) : GProg α β (St α β) :=
  chain (fun i y => stageP f D₀.card i y) (St.init D₀) (Nat.clog 2 D₀.card + 1)

/-- Two-element class promise: every collision class of `D₀` has cardinality exactly `2`. -/
def AllTwo (f : α → β) (D₀ : Finset α) : Prop :=
  ∀ u ∈ classes D₀ f, (cls D₀ f u).card = 2

/-- Find-loop cost bound for `findLoopP` (promise version without Grover recovery). -/
def I_FindsP (f : α → β) (D₀ : Finset α)
    (aL : LQ α → PMF (Option (Finset α)))
    (aG : Finset α → Finset β → PMF (Finset (β × Finset α)))
    (P : Prm) (mT mC : ℕ) (δ : ℝ≥0∞) (C_F : ℝ) (W_F : ℕ) : Prop :=
  ∀ (i : ℕ) (y : St α β),
    (2 ^ i) ^ 3 < D₀.card ^ 2 →
    Ctx f D₀ D₀.card (rN D₀.card i) (Ist D₀.card (rN D₀.card i)) y.D →
    LoopInv f D₀ D₀.card (rN D₀.card i) (Ist D₀.card (rN D₀.card i)) y.D y (rN D₀.card i) →
    RemInv f D₀ y →
    expCost (ansG f aL aG (rN D₀.card) mT mC) (gcost f P mT mC (rN D₀.card))
        (findLoopP f D₀.card i (rN D₀.card i) (Ist D₀.card (rN D₀.card i))
          (2 * 2 ^ i) y (rN D₀.card i)) +
      ∑' z, lawOut (ansG f aL aG (rN D₀.card) mT mC)
          (findLoopP f D₀.card i (rN D₀.card i) (Ist D₀.card (rN D₀.card i))
            (2 * 2 ^ i) y (rN D₀.card i)) z *
          ENNReal.ofReal (pot f D₀ D₀.card P false z) ≤
      ENNReal.ofReal (pot f D₀ D₀.card P false y) +
        ENNReal.ofReal (C_F * walkBudget (D₀.card : ℝ) ((2 : ℝ) ^ i) (2 * 2 ^ i)) +
        (W_F : ℝ≥0∞) * δ

/-- Worst-case per-iteration cost bound inside `findLoop` for a domain of size `N`. -/
def stepWorst (P : Prm) (N mC : ℕ) : ℕ :=
  (4 + mC) * P.κ * (64 * N + 4) * (N + 1) + P.B * (N * N + N + 1) + (P.C₁ + 1) * N

/-- Worst-case expected cost bound for a single stage on any state with `y.D ⊆ D₀` (`|D₀| = N`). -/
def stageWorst (P : Prm) (N mT mC : ℕ) : ℕ :=
  mT * P.T₁ * N + P.C₁ * N + 4 * N * stepWorst P N mC + N

/-- Total bad-branch multiplier summed over all `numStages N` stages. -/
def badCoeff (P : Prm) (N mT mC W_F : ℕ) : ℕ :=
  numStages N * (W_F + (1 + numStages N * stageBound N) * stageWorst P N mT mC)

/-- Explicit per-stage constant multiplying `stageExpr N (2^i)`. -/
def stageConst (R mT : ℕ) (C_F : ℝ) : ℝ :=
  (mT : ℝ) * (R : ℝ) + (R : ℝ) + 5 * C_F

/-- Explicit constant multiplying the stage-sum expression in `I_Run`. -/
def runConst (R mT : ℕ) (C_F : ℝ) : ℝ :=
  56 * 96000 * stageConst R mT C_F + 4 * (R : ℝ) + 6003

/-- Output interface for the expected cost of the whole explicit run `CollListG.listProg`.
Adapted to the definitions `Kc f D₀`, `classes D₀ f`, `cls D₀ f u`, `rN D₀.card`,
`runConst R mT C_F`, and Grover coefficient `3 * B₀`. -/
def I_Run (f : α → β) (D₀ : Finset α)
    (aL : LQ α → PMF (Option (Finset α)))
    (aG : Finset α → Finset β → PMF (Finset (β × Finset α)))
    (P : Prm) (R B₀ mT mC : ℕ) (C_F : ℝ) : Prop :=
  expCost (ansG f aL aG (rN D₀.card) mT mC) (gcost f P mT mC (rN D₀.card)) (listProg f D₀) ≤
    ENNReal.ofReal
      (runConst R mT C_F *
          ((D₀.card : ℝ) ^ ((2 : ℝ) / 3) * ((Kc f D₀ : ℝ) + 1) ^ ((1 : ℝ) / 3) +
            Real.sqrt (D₀.card : ℝ) * ((Kc f D₀ : ℝ) + 1) ^ ((3 : ℝ) / 4)) +
        3 * (B₀ : ℝ) * Real.sqrt (D₀.card : ℝ) *
          ∑ u ∈ classes D₀ f, Real.sqrt ((cls D₀ f u).card : ℝ))

end Queries

end U02C6
