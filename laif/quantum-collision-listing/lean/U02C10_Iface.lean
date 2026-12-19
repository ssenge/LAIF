import CollListG
import U02CM_Main
import U02T1_Theorem1
import U02C2_Cor2

/-!
# Interfaces and named hypotheses for the main collision-listing theorem

This module defines, strictly over the existing base modules (`CollListG`, `U02CM_Main`,
`U02T1_Theorem1`, `U02C2_Cor2`):
1. The query pricing parameters `Prm` and deterministic query cost function `gcost` on `GQ`.
2. The exact phase-estimation failure law `levelAmp`, `levelNone` ([8]) and the named modelling
   hypothesis `H_Level` ([3], [8]), together with the analytic bound `I_Fejer20` and combined
   search-level specification `I_Level`.
3. Named hypotheses for published results: radix tree pricing `H_Radix` ([1]), preimage search
   `H_BBHT` ([6]), the disjoint collision lower bound `H_LZ` ([4]), and the stage-counter run-time
   bound `H_AlgB` for algorithm B.
4. The interface propositions `I_Search`, `I_Finds`, `I_FindsP`, `I_Run`, `I_RunP`, `I_Lower`, and
   `I_Lower_ex`, together with the promise-version program `listProgP` (replacing Grover preimage
   queries by pure extraction from two-element classes) and the program query model `ProgAdm`.
-/

namespace U02C10

open QueryModel QueryModel.Prog CollList CollListMain CollListG
open scoped ENNReal

/-- Unit prices for the queries of `CollListG.GQ`: level step price `κ`, Grover recovery price `B`,
radix tree setup price `C₁`, and classical sampling price `T₁`. -/
structure Prm where
  κ : ℕ
  B : ℕ
  C₁ : ℕ
  T₁ : ℕ

section Queries

variable {α β : Type} [DecidableEq α] [DecidableEq β]

/-- Deterministic cost assigned to each query of `CollListG.GQ` for price parameters `P`, test
sample count `mT`, certification repetition count `mC`, and stage subset-size schedule `rr`.
The Grover query charges the expected bound of [6, Theorem 3] deterministically as a function of
the queried domain and values. Adapted to explicit `[DecidableEq α] [DecidableEq β]` binders. -/
noncomputable def gcost (f : α → β) (P : Prm) (mT mC : ℕ) (rr : ℕ → ℕ) : GQ α β → ℕ
  | .lvl q      => levelCost P.κ q
  | .test _ i   => mT * (P.T₁ * rr i)
  | .setup _ i  => P.C₁ * rr i
  | .grover D U => P.B * (∑ u ∈ U, Nat.sqrt (D.card * (cls D f u).card) + Nat.sqrt D.card + 1)
  | .cert D s i => mC * levelCost P.κ ⟨D, s, i⟩
  | .read D     => D.card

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

/-- Exact-law Fejer-sum bound with margin `1/20`: whenever `0 < eps <= 1/2` and
`(1/2)^i < arcsin (sqrt eps) / 4`, the ideal phase-estimation failure probability satisfies
`ln eps i <= 2/3 - 1/20`. Adapted from the margin `1/10` threshold, which is false for the exact
finite-sum law `levelNone`, to the exact proved margin `1/20`. -/
def I_Fejer20 (ln : ℝ → ℕ → ℝ) : Prop :=
  ∀ (ε : ℝ) (i : ℕ), 0 < ε → ε ≤ 1 / 2 →
    (1 / 2 : ℝ) ^ i < Real.arcsin (Real.sqrt ε) / 4 → ln ε i ≤ 2 / 3 - 1 / 20

/-- Combined level specification required by the search loop and correctness analysis: the phase
search failure bound `PhaseSearchSpec f aL` together with soundness of returned extractions
`LevelSound f aL`. -/
def I_Level (f : α → β) (aL : LQ α → PMF (Option (Finset α))) : Prop :=
  PhaseSearchSpec f aL ∧ LevelSound f aL

/-- Modelling hypothesis for the per-level answer law of the phase-estimation search on the walk
iterate, with additive approximation error `tau` relative to the ideal phase-estimation failure
function `ln`.

Sources and modelling scope:
1. [3, Section 3.1]:
   "Ideally, we would like to effect the rotation ref(pi)_d * ref(mu^perp)_d in S_d, where
   |mu^perp> is the state in S orthogonal to |mu> which makes an acute angle with |pi>. The angle
   phi between |pi> and |mu^perp> is given by sin phi = <mu|pi> = sqrt(p_M). The product of the
   two reflections above is a rotation by an angle of 2 phi within the space S."
2. [3, Theorem 6]:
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
3. [8, Section 2 eqs. (4)-(6), Theorem 11, proof of Theorem 12]:
   "The corresponding eigenvalues are lambda_(+-) = e^(+- i 2 theta_a), where the angle theta_a
   is defined so that sin^2(theta_a) = a = <Psi_1|Psi_1> and 0 <= theta_a <= pi/2."
   "Let X be the discrete random variable corresponding to the classical result of measuring
   F_M^(-1)|S_M(omega)> in the computational basis. If M omega is an integer then
   Prob(X = M omega) = 1. Otherwise, letting Delta = d(omega, x/M),
   Prob(X = x) = sin^2(M Delta pi) / (M^2 sin^2(Delta pi)) <= 1 / (2 M Delta)^2."
   "Tracing out the second register in the eigenvector basis, we see that the first register is in
   an equally weighted mixture of F_M^(-1)|S_M(theta_a/pi)> and F_M^(-1)|S_M(1 - theta_a/pi)>."

Reference [3] establishes the iterate and approximate reflection error `2^(1-k)`; combining it
with the per-level phase-estimation law of [8] via an additive error `tau` is kept explicitly as
this labelled modelling hypothesis. Adapted by taking `ln : ℝ → ℕ → ℝ` as an explicit parameter. -/
def H_Level (f : α → β) (aL : LQ α → PMF (Option (Finset α))) (τ : ℝ) (ln : ℝ → ℕ → ℝ) : Prop :=
  LevelSound f aL ∧
    ∀ (D : Finset α) (s i : ℕ),
      aL ⟨D, s, i⟩ none ≤ ENNReal.ofReal (ln (markedFrac f D s) i + τ)

/-- [1, Section 5, Appendix Theorems 7 and 8, Algorithm 5]: radix tree setup and index sampling
operations cost at most `R` units per element in the subset size. -/
def H_Radix (P : Prm) (R : ℕ) : Prop :=
  P.C₁ ≤ R ∧ P.T₁ ≤ R

/-- [6, Theorem 3]: "This algorithm finds a solution in expected time in O(sqrt(N/t))."
For the empty case [6, Section 4]: "The case t = 0 is handled by an appropriate time-out in the
above algorithm, which allows to claim in a time in O(sqrt(N)) that there are no solutions when
this is the case, with an arbitrarily small probability of failure when in fact there is a
solution."
Searching for all preimages of each value in `U` within `D` succeeds except with probability at
most `δ`, with per-class cost factor bounded by `B₀`. -/
def H_BBHT (f : α → β) (aG : Finset α → Finset β → PMF (Finset (β × Finset α)))
    (P : Prm) (B₀ : ℕ) (δ : ℝ≥0∞) : Prop :=
  GroverSpec f aG δ ∧ P.B ≤ B₀

open Classical in
/-- The least level index `i` at which `2^{-i} < arcsin(√ε) / 4` for `ε = markedFrac f D s`,
or `0` when `ε ≤ 0`. -/
noncomputable def searchThreshold (f : α → β) (D : Finset α) (s : ℕ) : ℕ :=
  if h : 0 < markedFrac f D s then
    Nat.find (exists_pow_lt_of_lt_one
      (show (0 : ℝ) < Real.arcsin (Real.sqrt (markedFrac f D s)) / 4 by
        have hpos : 0 < Real.arcsin (Real.sqrt (markedFrac f D s)) :=
          Real.arcsin_pos.2 (Real.sqrt_pos.2 h)
        linarith)
      (by norm_num : (1 / 2 : ℝ) < 1))
  else 0

/-- Expected cost bound for one search `searchP D s I` under `ansG` and `gcost`.
Adapted to explicit `(D, s, I)` hypotheses and the exact certification exponent
`2 * (I + 1 - searchThreshold f D s)`. -/
def I_Search (f : α → β)
    (aL : LQ α → PMF (Option (Finset α)))
    (aG : Finset α → Finset β → PMF (Finset (β × Finset α)))
    (P : Prm) (rr : ℕ → ℕ) (mT mC : ℕ) : Prop :=
  ∀ (D : Finset α) (s I : ℕ),
    2 ≤ s → s ≤ D.card →
    0 < markedFrac f D s → markedFrac f D s ≤ 1 / 2 →
    expCost (ansG f aL aG rr mT mC) (gcost f P mT mC rr) (searchP D s I) ≤
      ENNReal.ofReal
        (136 * (P.κ : ℝ) * (Real.sqrt s + 1) / Real.sqrt (markedFrac f D s) +
          (2 / 3 : ℝ) ^ (2 * (I + 1 - searchThreshold f D s)) *
            (mC : ℝ) * (P.κ : ℝ) * (2 : ℝ) ^ I * (Real.sqrt s + 1))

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

/-- Telescoping potential for remaining Grover recovery cost (when `groverOn = true`),
remaining amortized walk-rebuild cost, and at most one domain-drop scan. -/
noncomputable def pot (f : α → β) (D₀ : Finset α) (N : ℕ) (P : Prm) (groverOn : Bool)
    (y : St α β) : ℝ :=
  (if groverOn then 3 * (P.B : ℝ) * Real.sqrt (N : ℝ) * remRoot f y else 0) +
    2 * (P.C₁ : ℝ) * remMass f y + scanPot f D₀ N y

/-- Find-loop cost bound for `CollListG.findLoop` within a stage whose test has passed.
Adapted to the potential-telescoping form with `pot` and `RemInv`. -/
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

/-- Promise-version whole run, with `GQ.grover` queries replaced by pure extraction. -/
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

/-- Expected-cost interface for the whole explicit run `CollListG.listProg`.
Adapted to `Kc f D₀`, `classes D₀ f`, `cls D₀ f u`, `rN D₀.card`, `runConst R mT C_F`, and
Grover coefficient `3 * B₀`. -/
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

/-- Expected-cost interface for the explicit promise-version run `listProgP`, where Grover queries
are omitted and the class-size sum vanishes. -/
def I_RunP (f : α → β) (D₀ : Finset α)
    (aL : LQ α → PMF (Option (Finset α)))
    (aG : Finset α → Finset β → PMF (Finset (β × Finset α)))
    (P : Prm) (R mT mC : ℕ) (C_F : ℝ) : Prop :=
  expCost (ansG f aL aG (rN D₀.card) mT mC) (gcost f P mT mC (rN D₀.card)) (listProgP f D₀) ≤
    ENNReal.ofReal
      (runConst R mT C_F *
          ((D₀.card : ℝ) ^ ((2 : ℝ) / 3) * ((Kc f D₀ : ℝ) + 1) ^ ((1 : ℝ) / 3) +
            Real.sqrt (D₀.card : ℝ) * ((Kc f D₀ : ℝ) + 1) ^ ((3 : ℝ) / 4)))

end Queries

section LowerModel

/-- An execution environment for the query interface `GQ (Fin N) (Fin M)`: for every domain size `N`
and range size `M`, `ans N M f q` is the answer law of query `q` on input `f : Fin N → Fin M`,
`cost N M q` is the number of queries to `f` charged to `q`, and zero-cost queries have
input-independent answer laws. -/
structure ProgEnv where
  ans : ∀ (N M : ℕ), (Fin N → Fin M) → (q : GQ (Fin N) (Fin M)) → PMF (GR (Fin N) (Fin M) q)
  cost : ∀ (N M : ℕ), GQ (Fin N) (Fin M) → ℕ
  zero_indep : ∀ N M q, cost N M q = 0 → ∀ f g, ans N M f q = ans N M g q

/-- The query model `U02C2.AlgModel` induced by `GProg` programs executed in environment `E`. -/
def ProgAdm (E : ProgEnv) : U02C2.AlgModel := fun N M T law =>
  ∃ p : GProg (Fin N) (Fin M) (U02C2.Out N),
    CostLE (E.cost N M) p T ∧ ∀ f, law f = lawOut (E.ans N M f) p

/-- Named hypothesis for `[4, Theorem 12]`.

Source statement (`[4, Theorem 12]`):
"For any quantum algorithm, given a random function f : X → Y where |Y| = N, it needs to make
Ω(j^(2/3) N^(1/3)) quantum queries to find j 2-collisions with constant probability."

Parameters and side conditions: `X = Fin N`, `Y = Fin M` (`[NeZero M]`, denoted `N` in `[4]`),
asymptotic threshold `M₀ ≤ M`, `1 ≤ j` pairwise disjoint 2-collisions measured by
`U02C2.succProb j law`, with no relation assumed between `N` and `M`. -/
def H_LZ (Adm : U02C2.AlgModel) : Prop :=
  ∀ p₀ : ℝ, 0 < p₀ →
    ∃ (c : ℝ) (M₀ : ℕ), 0 < c ∧
      ∀ (N M : ℕ) [NeZero M] (j T : ℕ) (law : (Fin N → Fin M) → PMF (U02C2.Out N)),
        M₀ ≤ M → 1 ≤ j → Adm N M T law → p₀ ≤ U02C2.succProb j law →
        c * ((j : ℝ) ^ ((2 : ℝ) / 3) * (M : ℝ) ^ ((1 : ℝ) / 3)) ≤ T

/-- Lower-bound interface for the program query model `ProgAdm E`.
Adapted by fixing the explicit query model `ProgAdm E`. -/
def I_Lower (E : ProgEnv) : Prop :=
  U02C2.ZeroQuery (ProgAdm E) ∧ U02C2.Cor2Lower (ProgAdm E)

/-- Existential form of the lower-bound interface over `U02C2.AlgModel`. -/
def I_Lower_ex : Prop :=
  ∃ Adm : U02C2.AlgModel, U02C2.ZeroQuery Adm ∧ U02C2.Cor2Lower Adm

end LowerModel

section AlgB

/-- Named hypothesis for the expected run time of algorithm B on an explicit stage-counter trace
`Y : Ξ → U02CM.Path f true`. Algorithm B is formalized at the stage-counter trace level (`Path f true`)
rather than as an explicit `GProg` program. -/
def H_AlgB {N M C d : ℕ} {f : Fin N → Fin M} {a : U02CM.Prices}
    {Ξ : Type*} [MeasurableSpace Ξ] [MeasurableSingletonClass Ξ] [Finite Ξ]
    (ν : MeasureTheory.Measure Ξ) [MeasureTheory.IsProbabilityMeasure ν]
    (Y : Ξ → U02CM.Path f true) (p : Bool) : Prop :=
  (∫ ξ, U02CM.time a p (Y ξ) ∂ν) ≤
    U02CM.overhead N M C d * U02T1.BB N (U02CM.count f) (U02CM.roots f p)

end AlgB

end U02C10
