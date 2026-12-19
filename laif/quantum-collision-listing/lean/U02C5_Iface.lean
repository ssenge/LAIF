import CollListG
import Units.T01_Link_Classes
import Units.T07_Termination_Scans
import U02L4_State
import U02T1_Findall

/-!
# Cost model and interfaces for the find loop of a stage

This module defines the query cost parameters `Prm`, the query cost function `gcost`,
the walk-only cost `walkCost`, the preimage-search hypothesis `H_BBHT` ([6, Theorem 3]),
the search-cost interface `I_Search`, and the stage find-loop cost interface `I_Finds`.
-/

namespace U02C5

open QueryModel QueryModel.Prog CollList CollListMain CollListG
open scoped ENNReal

/-- Unit prices for the query interface: walk step `κ`, preimage recovery `B`,
walk setup `C₁`, and classical sampling test `T₁`. -/
structure Prm where
  κ : ℕ
  B : ℕ
  C₁ : ℕ
  T₁ : ℕ

section Defs

variable {α β : Type} [DecidableEq α] [DecidableEq β]

/-- Query cost with an optional switch `scanOn` for the classical domain scan. -/
noncomputable def gcostGen (f : α → β) (P : Prm) (mT mC : ℕ) (rr : ℕ → ℕ)
    (scanOn : Bool) : GQ α β → ℕ
  | .lvl q      => levelCost P.κ q
  | .test _ i   => mT * (P.T₁ * rr i)
  | .setup _ i  => P.C₁ * rr i
  | .grover D U => P.B * (∑ u ∈ U, Nat.sqrt (D.card * (cls D f u).card) + Nat.sqrt D.card + 1)
  | .cert D s i => mC * levelCost P.κ ⟨D, s, i⟩
  | .read D     => if scanOn then D.card else 0

/-- Priced query cost on `GQ`: level queries pay `levelCost P.κ`, tests pay `mT * (P.T₁ * rr i)`,
walk setups pay `P.C₁ * rr i`, preimage recovery pays
`P.B * (∑ u ∈ U, ⌊√(|D| c_u)⌋ + ⌊√|D|⌋ + 1)`, certification pays `mC` times the highest level,
and reading the domain pays `|D|`. -/
noncomputable def gcost (f : α → β) (P : Prm) (mT mC : ℕ) (rr : ℕ → ℕ) : GQ α β → ℕ :=
  gcostGen f P mT mC rr true

/-- Walk-only query cost on `GQ`, charging only level queries and certification trials. -/
def walkCost (P : Prm) (mC : ℕ) : GQ α β → ℕ
  | .lvl q      => levelCost P.κ q
  | .cert D s i => mC * levelCost P.κ ⟨D, s, i⟩
  | _           => 0

/-- [6, Theorem 3]: "This algorithm finds a solution in expected time in O(sqrt(N/t))."
For the empty case [6, Section 4]: "The case t = 0 is handled by an appropriate time-out
in the above algorithm, which allows to claim in a time in O(sqrt(N)) that there are no
solutions when this is the case, with an arbitrarily small probability of failure when in
fact there is a solution."
For a set `U` of values in `D`, preimage recovery returns all preimages of every value in `U`
except with probability at most `δ` (`GroverSpec`), at deterministic charge at most
`P.B * (∑ u ∈ U, ⌊√(|D| c_u)⌋ + ⌊√|D|⌋ + 1)` per query. -/
def H_BBHT (f : α → β) (aG : Finset α → Finset β → PMF (Finset (β × Finset α)))
    (P : Prm) (mT mC : ℕ) (rr : ℕ → ℕ) (δ : ℝ≥0∞) : Prop :=
  GroverSpec f aG δ ∧
    ∀ (D : Finset α) (U : Finset β),
      gcost f P mT mC rr (GQ.grover D U) ≤
        P.B * (∑ u ∈ U, Nat.sqrt (D.card * (cls D f u).card) + Nat.sqrt D.card + 1)

/-- Expected-cost interface for one search `searchP D s I`.
Adapted to the concrete query type `GQ`, answer law `ansG`, cost function `gcost`,
and certification condition `CertApp f N D s I`: when at least one collision class remains
and `CertApp f N D s I` holds, `searchP D s I` has expected cost at most
`(136 + 4 mC) κ (⌊√s⌋ + 1) / √(markedFrac f D s)`. -/
def I_Search (f : α → β) (aL : LQ α → PMF (Option (Finset α)))
    (aG : Finset α → Finset β → PMF (Finset (β × Finset α)))
    (P : Prm) (rr : ℕ → ℕ) (mT mC N : ℕ) : Prop :=
  ∀ (D : Finset α) (s I : ℕ),
    CertApp f N D s I → 1 ≤ (classes D f).card →
    expCost (ansG f aL aG rr mT mC) (gcost f P mT mC rr) (searchP D s I) ≤
      ENNReal.ofReal ((136 + 4 * (mC : ℝ)) * ((P.κ * (Nat.sqrt s + 1) : ℕ) : ℝ) /
        Real.sqrt (markedFrac f D s))

/-- Total number of elements belonging to collision classes of `D`. -/
noncomputable def classElems (D : Finset α) (f : α → β) : ℕ :=
  ∑ u ∈ classes D f, (cls D f u).card

/-- Preimage-recovery potential on the remaining classes of `D`: `∑ u ∈ classes D f, √(N c_u)`. -/
noncomputable def groverPot (f : α → β) (N : ℕ) (D : Finset α) : ℝ :=
  ∑ u ∈ classes D f, Real.sqrt ((N : ℝ) * ((cls D f u).card : ℝ))

/-- Combined remaining potential for preimage recovery and amortized walk rebuilds on `D`. -/
noncomputable def remPot (f : α → β) (P : Prm) (N : ℕ) (D : Finset α) : ℝ :=
  3 * (P.B : ℝ) * groverPot f N D + 2 * (P.C₁ : ℝ) * (classElems D f : ℝ)

/-- Every element removed from the initial domain `D₀` belongs to a collision class of `D₀`. -/
def DomClean (f : α → β) (D₀ : Finset α) (y : St α β) : Prop :=
  ∀ x ∈ D₀, x ∉ y.D → f x ∈ classes D₀ f

/-- Good answers on all queries that occur inside `findLoop` (every query other than `test`). -/
def GoodLoopAnswers (ans : (q : GQ α β) → PMF (GR α β q))
    (good : (q : GQ α β) → GR α β q → Prop) (δ : ℝ≥0∞) : Prop :=
  ∀ q, (∀ D i, q ≠ GQ.test D i) → (ans q).toOuterMeasure {r | ¬ good q r} ≤ δ

/-- Worst-case cost of one call to `searchP D s I` when `s ≤ r`. -/
def searchMax (P : Prm) (mC r I : ℕ) : ℕ :=
  (mC + 4) * (P.κ * 2 ^ I * (Nat.sqrt r + 1))

/-- Worst-case cost of one preimage-recovery query on a domain of size at most `N`. -/
def groverMax (P : Prm) (N : ℕ) : ℕ :=
  P.B * (N * N + Nat.sqrt N + 1)

/-- Worst-case cost of one iteration of `findLoop` under `gcostGen`. -/
def stepMaxGen (P : Prm) (mC N r rri I : ℕ) (scanOn : Bool) : ℕ :=
  searchMax P mC r I + groverMax P N + max (if scanOn then N else 0) (P.C₁ * rri)

/-- Worst-case cost of one iteration of `findLoop` under `gcost`. -/
def stepMax (P : Prm) (mC N r rri I : ℕ) : ℕ :=
  stepMaxGen P mC N r rri I true

/-- Worst-case walk-only cost of one iteration of `findLoop`. -/
def walkStepMax (P : Prm) (mC r I : ℕ) : ℕ :=
  searchMax P mC r I

/-- Walk-search constant per find rate, reusing the constants `136` and `1088 = 8 * 136`. -/
def walkConst (P : Prm) (mC : ℕ) : ℝ :=
  (1088 + 136 * (mC : ℝ)) * (P.κ : ℝ)

/-- Expected-cost interface for `findLoop` in stage `i` with `(2^i)^3 < N^2`, state `y`
satisfying `StageInv` and `DomClean`, subset size `s ∈ [r/2, r]`, and `fuel ≤ 2 * 2^i`.
The bound splits into the walk search budget (`walkBudget`), the amortized setup/shrink
and preimage-recovery terms (`remPot`), the domain-shrink scan term, and the worst-case
cost multiplied by the bad-answer mass `fuel * (2 * Ist N r + 2) * δ`. -/
def I_Finds (f : α → β) (D₀ : Finset α)
    (aL : LQ α → PMF (Option (Finset α)))
    (aG : Finset α → Finset β → PMF (Finset (β × Finset α)))
    (P : Prm) (rr : ℕ → ℕ) (mT mC N : ℕ) (δ : ℝ≥0∞) : Prop :=
  ∀ (i r fuel : ℕ) (y : St α β) (s : ℕ),
    4 ≤ N → D₀.card = N →
    (2 ^ i) ^ 3 < N ^ 2 →
    2 ≤ r → 4 * r ≤ N → rr i = r → (r : ℝ) = rg (N : ℝ) ((2 : ℝ) ^ i) →
    StageInv f D₀ N i y → y.fin = false → DomClean f D₀ y →
    2 ≤ s → s ≤ r → r ≤ 2 * s →
    (∀ D ⊆ y.D, N ≤ 2 * D.card → ∀ s', 2 ≤ s' → s' ≤ r → markedFrac f D s' ≤ 1 / 2) →
    fuel ≤ 2 * 2 ^ i →
    expCost (ansG f aL aG rr mT mC) (gcost f P mT mC rr)
      (findLoop f N i r (Ist N r) fuel y s) ≤
      ENNReal.ofReal (
        walkConst P mC * walkBudget (N : ℝ) ((2 : ℝ) ^ i) (min fuel (2 * 2 ^ i)) +
        2 * (P.C₁ : ℝ) * ((r - s : ℕ) : ℝ) +
        remPot f P N y.D +
        2 * Real.sqrt (N : ℝ) * (Kc f D₀ : ℝ) ^ ((3 : ℝ) / 4)) +
      (((fuel * (2 * Ist N r + 2) : ℕ) : ℝ≥0∞) * δ) *
        ((fuel * stepMax P mC N r (rr i) (Ist N r) : ℕ) : ℝ≥0∞)

end Defs

end U02C5
