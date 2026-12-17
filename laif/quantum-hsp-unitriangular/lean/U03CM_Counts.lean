import U03CM_Search

/-!
Two counters for the reduction, the search over nonzero slopes and a fresh
subgroup computation. Shorter branches are padded to the same budget.
-/

namespace U03CM
open UnitriHSP UnitriHSP.QueryModel
noncomputable section

/-- Oracle instructions and all other gates, respectively. -/
structure Counts where
  queries : ℕ
  gates : ℕ

def Counts.Within (a : Counts) (B : ℝ) : Prop :=
  (a.queries : ℝ) ≤ B ∧ (a.gates : ℝ) ≤ B

/-- An operation with separate worst case resource counters. -/
structure Block (α : Type) where
  run : α
  count : Counts

/-- Gate prices for one reversible field operation, one label comparison,
direction preparation and one wire of a reflection. Width counts the wires
touched by one query. -/
structure LocalPrices where
  fieldOp : ℕ
  compareLabels : ℕ
  prepare : ℕ
  reflect : ℕ
  width : ℕ

/-- The reduction has separate charges for its core, a residual oracle
invocation and reconstruction. The subgroup solvers include coherent use
and return at most six generators in the rank four case. -/
structure Primitives (p : ℕ) [Fact p.Prime] (S : Type) where
  red : Block (Reduction p S)
  split : Block (Solver p S)
  heis : Block (Solver p S)
  search : Search p
  residual : Counts
  decode : ℕ
  prices : LocalPrices

variable {p : ℕ} [Fact p.Prime] {S : Type}

/-- [1, Proposition 2, Section 4.4]. The core covers the reduction apart
from two axis solves and one Heisenberg solve. Each invocation of the residual
oracle and the final classical decoding are charged separately. -/
def ReductionCost (d : Primitives p S) (B : ℝ) : Prop :=
  HSPReduction d.red.run B ∧ d.red.count.Within B ∧
  d.residual.Within B ∧ (d.decode : ℝ) ≤ B

/-- [2, Theorem 6]. The rank four semidirect product solver at confidence
9/10, with queries expressed in units of its input oracle. -/
def SplitCost (d : Primitives p S) (B : ℝ) : Prop :=
  HSP_FpmZp d.split.run B ∧ d.split.count.Within B

/-- [5, Theorem 1] with n = 2 gives the subgroup solver for the order p⁵
branch of [1, Proposition 2]. The confidence is fixed at 9/10. -/
def HeisenbergCost (d : Primitives p S) (B : ℝ) : Prop :=
  HSP_Heisenberg d.heis.run B ∧ d.heis.count.Within B

/-- Reversible operations and reflections [8, Sections 3.2.5, 4.3, 4.4],
residue arithmetic [9, Section 4.3.1], and polylogarithmic label width.
The reflection price includes the flag and classical control. -/
def LocalCost (w : LocalPrices) (B : ℝ) : Prop :=
  (w.fieldOp : ℝ) ≤ B ∧ (w.compareLabels : ℝ) ≤ B ∧
  (w.prepare : ℝ) ≤ B ∧ (w.reflect : ℝ) ≤ B ∧ (w.width : ℝ) ≤ B

def reductionStage (r a h : Counts) : Counts :=
  ⟨r.queries + 2 * a.queries + h.queries, r.gates + 2 * a.gates + h.gates⟩

/-- Computing Φ uses five products and two sums. A twisted oracle invocation
computes Φ, calls the residual oracle once, then uncomputes Φ. -/
def lineRun (a o : Counts) (w : LocalPrices) : Counts :=
  ⟨a.queries * o.queries, a.gates + a.queries * (o.gates + 2 * 7 * w.fieldOp)⟩

/-- Each of six slots pays for Φ, fifteen operations for the minors and
zero tests, two for line membership, two oracle evaluations, one label
comparison and three Boolean gates for the flag. -/
def testRun (l o : Counts) (w : LocalPrices) : Counts :=
  ⟨l.queries + 6 * (2 * o.queries),
   l.gates + 6 * (2 * o.gates + (7 + 15 + 2) * w.fieldOp + w.compareLabels + 3) + w.prepare⟩

/-- A forward or inverse application with reflections. A gate touches at
most three wires and a query touches at most width wires. -/
def searchStep (t : Counts) (w : LocalPrices) : Counts :=
  ⟨t.queries, t.gates + (1 + 3 * t.gates + t.queries * w.width) * w.reflect⟩

/-- One fresh solve, coordinate conversion of six generators and decoding. -/
def recovery (l : Counts) (w : LocalPrices) (decode : ℕ) : Counts :=
  ⟨l.queries, l.gates + 6 * 7 * w.fieldOp + decode⟩

def stages (r t f : Counts) (n : ℕ) : Counts :=
  ⟨r.queries + n * t.queries + f.queries, r.gates + n * t.gates + f.gates⟩

def total (d : Primitives p S) (C : ℝ) : Counts :=
  let l := lineRun d.split.count d.residual d.prices
  stages (reductionStage d.red.count d.split.count d.heis.count)
    (searchStep (testRun l d.residual d.prices) d.prices)
    (recovery l d.prices d.decode) (cutoff C (p - 1))

variable {B : ℝ} {a o l t : Counts} {w : LocalPrices}

theorem reduction_bound {r h : Counts} (hr : r.Within B) (ha : a.Within B)
    (hh : h.Within B) : (reductionStage r a h).Within (4 * B) := by
  simp only [Counts.Within, reductionStage, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
  constructor
  · linarith only [hr.1, ha.1, hh.1]
  · linarith only [hr.2, ha.2, hh.2]

theorem line_bound (hB : 1 ≤ B) (ha : a.Within B) (ho : o.Within B) (hw : LocalCost w B) :
    ((lineRun a o w).queries : ℝ) ≤ B ^ 2 ∧ ((lineRun a o w).gates : ℝ) ≤ 16 * B ^ 2 := by
  simp only [lineRun, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
  have hB0 : 0 ≤ B := by linarith
  constructor
  · rw [sq]
    exact mul_le_mul ha.1 ho.1 (by positivity) hB0
  · have hor : (o.gates : ℝ) + 2 * 7 * (w.fieldOp : ℝ) ≤ 15 * B := by
      linarith only [ho.2, hw.1]
    have hm := mul_le_mul ha.1 hor (by positivity) hB0
    linarith only [hm, ha.2, mul_le_mul_of_nonneg_right hB hB0]

theorem test_bound (hB : 1 ≤ B) (hq : (l.queries : ℝ) ≤ B ^ 2)
    (hg : (l.gates : ℝ) ≤ 16 * B ^ 2) (ho : o.Within B) (hw : LocalCost w B) :
    ((testRun l o w).queries : ℝ) ≤ 13 * B ^ 2 ∧
    ((testRun l o w).gates : ℝ) ≤ 197 * B ^ 2 := by
  simp only [testRun, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
  have hb : B ≤ B ^ 2 := by nlinarith
  constructor
  · linarith only [hq, ho.1, hb]
  · linarith only [hg, ho.2, hw.1, hw.2.1, hw.2.2.1, hB, hb]

theorem step_bound (hB : 1 ≤ B) (hq : (t.queries : ℝ) ≤ 13 * B ^ 2)
    (hg : (t.gates : ℝ) ≤ 197 * B ^ 2) (hw : LocalCost w B) :
    ((searchStep t w).queries : ℝ) ≤ 13 * B ^ 2 ∧
    ((searchStep t w).gates : ℝ) ≤ 802 * B ^ 4 := by
  refine ⟨hq, ?_⟩
  simp only [searchStep, Nat.cast_add, Nat.cast_mul, Nat.cast_one, Nat.cast_ofNat]
  have hB0 : 0 ≤ B := by linarith
  have hb2 : 1 ≤ B ^ 2 := one_le_pow₀ hB
  have hb3 : B ^ 2 ≤ B ^ 3 := pow_le_pow_right₀ hB (by decide)
  have hb4 : B ^ 2 ≤ B ^ 4 := pow_le_pow_right₀ hB (by decide)
  have hwires : 1 + 3 * (t.gates : ℝ) + (t.queries : ℝ) * w.width ≤ 605 * B ^ 3 := by
    have hq' := mul_le_mul hq hw.2.2.2.2 (by positivity) (by positivity)
    linarith only [hq', hg, hb2, hb3]
  have hstep := mul_le_mul hwires hw.2.2.2.1 (by positivity) (by positivity)
  linarith only [hstep, hg, hb4]

theorem recovery_bound {decode : ℕ} (hB : 1 ≤ B) (hq : (l.queries : ℝ) ≤ B ^ 2)
    (hg : (l.gates : ℝ) ≤ 16 * B ^ 2) (hw : LocalCost w B) (hd : (decode : ℝ) ≤ B) :
    ((recovery l w decode).queries : ℝ) ≤ B ^ 2 ∧
    ((recovery l w decode).gates : ℝ) ≤ 59 * B ^ 2 := by
  refine ⟨hq, ?_⟩
  simp only [recovery, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
  have hb : B ≤ B ^ 2 := by nlinarith
  linarith only [hg, hw.1, hd, hb]

end
end U03CM
