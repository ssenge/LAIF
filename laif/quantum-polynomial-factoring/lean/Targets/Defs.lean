import Mathlib
import PolyFactor
import PolyFactorMain
import PolyFactorFix

/-!
Shared definitions for the units of the polynomial-factoring row (Theorem 1 and Corollary 2).
Every definition here is a real object; the named hypotheses are `def ... : Prop` statements of results of other
papers, to be taken as arguments of theorems and never as axioms.

References.
[1] Toward an optimal quantum algorithm for polynomial factorization over finite fields (arXiv:1807.09675).
[2] A number-theoretic conjecture implying faster algorithms for polynomial factorization and integer
    factorization (arXiv:2511.10851).
[3] Fast polynomial factorization and modular composition (SIAM J. Comput. 40(6), 2011).
[4] Refuting a conjecture on arithmetic-progression divisor covers (arXiv:2608.06681).
-/

namespace Targets
open Polynomial PolyFactor

variable {K : Type*} [Field K] [Fintype K] [DecidableEq K]

/-! ## Degrees of the irreducible factors -/

/-- The list of the degrees of the monic irreducible factors of `f`, with multiplicity. -/
noncomputable def factorDegs (f : K[X]) : List ℕ :=
  ((UniqueFactorizationMonoid.normalizedFactors f).toList).map natDegree

/-- The product of the monic irreducible factors of `f` of degree exactly `d` (each taken once). -/
noncomputable def ddfPart (f : K[X]) (d : ℕ) : K[X] :=
  ∏ p ∈ (UniqueFactorizationMonoid.normalizedFactors f).toFinset.filter (fun p => p.natDegree = d), p

/-! ## The recursion tree of the distinct-degree factorization -/

/-- One splitting step of the recursion of the distinct-degree factorization: a rule that sends a monic squarefree
polynomial to a list of monic non-constant, pairwise coprime divisors whose product divides it. -/
def SplitSpec (split : K[X] → List K[X]) : Prop :=
  ∀ h : K[X], h.Monic → Squarefree h →
    (∀ c ∈ split h, c.Monic ∧ c ≠ 1) ∧ (split h).Pairwise IsCoprime ∧ (split h).prod ∣ h

/-- The nodes of the recursion tree at depth `k`: the root is `h`, the nodes of depth `k + 1` are the children of the
nodes of depth `k`. -/
def levelPolys (split : K[X] → List K[X]) (h : K[X]) : ℕ → List K[X]
  | 0 => [h]
  | k + 1 => (levelPolys split h k).flatMap split

/-- The degree lists of the nodes at depth `k`: one list of irreducible-factor degrees per node. -/
noncomputable def levelDegs (split : K[X] → List K[X]) (h : K[X]) (k : ℕ) : List (List ℕ) :=
  (levelPolys split h k).map factorDegs

/-- The first `D` levels of the recursion tree, in the form used by the cost model `algCostN`. -/
noncomputable def levelList (split : K[X] → List K[X]) (h : K[X]) (D : ℕ) : List (List (List ℕ)) :=
  (List.range D).map (levelDegs split h)

/-- Depth of the recursion of [1, Algorithm 3]: for every monic squarefree `h` the recursion tree has no node at
depth `c * (log₂ (deg h) + 1)` or more ([1, Lemma 7], depth `O(log n)` with the constant `c`). -/
def DepthBound (c : ℕ) (split : K[X] → List K[X]) : Prop :=
  ∀ h : K[X], h.Monic → Squarefree h → ∀ k : ℕ, c * (Nat.log 2 h.natDegree + 1) ≤ k →
    levelPolys split h k = []

/-- Specification of the small-degree extraction of Theorem 1: for monic squarefree `f` and `t`, the output `extract f t` is a
monic divisor of `f` containing every irreducible factor of `f` of degree at most `t`. -/
def ExtractSpec (extract : K[X] → ℕ → K[X]) : Prop :=
  ∀ (f : K[X]) (t : ℕ), f.Monic → Squarefree f →
    (extract f t).Monic ∧ extract f t ∣ f ∧
      ∀ p : K[X], Irreducible p → p ∣ f → p.natDegree ≤ t → p ∣ extract f t

/-! ## Divisor hypothesis D(α, β) -/

/-- An arithmetic progression of natural numbers: first term, difference, number of terms. -/
structure AP where
  first : ℕ
  diff : ℕ
  len : ℕ

/-- The set of terms of a progression. -/
def AP.terms (P : AP) : Finset ℕ := (Finset.range P.len).image fun i => P.first + i * P.diff

/-- The sumset `P₁ + ... + P_c` of a list of progressions (the empty list gives `{0}`). -/
def sumsetAP : List AP → Finset ℕ
  | [] => {0}
  | P :: Ps => Finset.image₂ (· + ·) P.terms (sumsetAP Ps)

/-- Divisor Hypothesis `D(α, β)` of the README (uniform form of [2, Conjecture 3.3]): for every `ε > 0` and every
sufficiently large `t` there are lists of progressions `S₁, ..., S_c` and `T₁, ..., T_{c'}` with `c, c' ≤ t^ε`,
`∏ |S_i|, ∏ |T_j| ≤ t^(β+ε)`, all elements of `S = ΣS_i` and `T = ΣT_j` positive and at most `exp (t^(α+ε))`, such that
every integer in `[1, t]` divides a nonzero difference `s - s'` with `s ∈ S`, `s' ∈ T`. The clause that the
progressions are computable in time `n^(1+o(1))` is not part of this definition (see `ProgressionTime`). -/
def DivisorHyp (α β : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ t₀ : ℕ, ∀ t : ℕ, t₀ ≤ t → ∃ Ss Ts : List AP,
    ((Ss.length : ℝ) ≤ (t : ℝ) ^ ε ∧ (Ts.length : ℝ) ≤ (t : ℝ) ^ ε) ∧
    ((∀ P ∈ Ss, 0 < P.len) ∧ (∀ P ∈ Ts, 0 < P.len)) ∧
    ((Ss.map fun P => (P.len : ℝ)).prod ≤ (t : ℝ) ^ (β + ε) ∧
      (Ts.map fun P => (P.len : ℝ)).prod ≤ (t : ℝ) ^ (β + ε)) ∧
    ((∀ s ∈ sumsetAP Ss, 0 < s ∧ (s : ℝ) ≤ Real.exp ((t : ℝ) ^ (α + ε))) ∧
      (∀ s ∈ sumsetAP Ts, 0 < s ∧ (s : ℝ) ≤ Real.exp ((t : ℝ) ^ (α + ε)))) ∧
    ∀ d : ℕ, 1 ≤ d → d ≤ t → ∃ s ∈ sumsetAP Ss, ∃ s' ∈ sumsetAP Ts, s ≠ s' ∧ (d : ℤ) ∣ (s : ℤ) - s'

/-! ## Named hypotheses: results of other papers -/

/-- Cost of the small-degree extraction from divisor sets ([2, Lemma 4.2, Lemma 4.3, Theorem 2.1, Theorem 4.8]):
given `S, T`, the classical algorithm that computes `gcd (f, ∏ (X^(q^s) - X^(q^s')))` and splits it costs at most
`C · lam n · n · (|S| + |T| + bits)`, where `bits` is the bit length of the largest element of `S ∪ T`; the cost
depends only on `|S|`, `|T|` and the magnitude (the polylog factors in `n` and `q` are in `lam` and in the
factor `Q` of the theorems). `extS n S T` is that cost. -/
def UWExtractionCost (C : ℝ) (lam : ℕ → ℝ) (extS : ℕ → Finset ℕ → Finset ℕ → ℝ) : Prop :=
  ∀ (n : ℕ) (S T : Finset ℕ), extS n S T ≤
    C * lam n * n * ((S.card : ℝ) + T.card + ((Nat.log 2 ((S ∪ T).sup id) : ℕ) : ℝ) + 1)

/-- The progressions of `D(α, β)` for range `t ≤ n` can be computed within `C · lam n · n` operations ([2, Section 4],
as used in the Algorithm section of the README). `progC n t` is the cost of computing them. -/
def ProgressionTime (C : ℝ) (lam : ℕ → ℝ) (progC : ℕ → ℕ → ℝ) : Prop :=
  ∀ n t : ℕ, t ≤ n → progC n t ≤ C * lam n * n

/-- Cost of a fast gcd of two polynomials of degree at most `n` over `F_q`, at most `C · lam n · n` ([3], half-gcd). -/
def GcdBound (C : ℝ) (lam : ℕ → ℝ) (gcdc : ℕ → ℝ) : Prop :=
  ∀ n : ℕ, gcdc n ≤ C * lam n * n

/-- Cost of equal-degree factorization of a polynomial of degree `m ≤ n` whose irreducible factors all have the same
degree: at most `C · lam n · m` (the n^(1+o(1)) poly(log q) bound of the Problem section of the README, [3]). -/
def EdfBound (C : ℝ) (lam : ℕ → ℝ) (edf : ℕ → ℕ → ℝ) : Prop :=
  ∀ n m : ℕ, m ≤ n → edf n m ≤ C * lam n * m

/-- Cost of squarefree factorization of a polynomial of degree `n`: at most `C · lam n · n` (README, Problem section,
[3]). -/
def SqfBound (C : ℝ) (lam : ℕ → ℝ) (sqfc : ℕ → ℝ) : Prop :=
  ∀ n : ℕ, sqfc n ≤ C * lam n * n

/-- Subpolynomial growth, `lam n = n^(o(1))`: for every `ε > 0` there is a constant `C` with `lam n ≤ C n^ε`. -/
def SubPoly (lam : ℕ → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, ∀ n : ℕ, 1 ≤ n → lam n ≤ C * (n : ℝ) ^ ε

/-- Success probability of one run of the quantum order finding of [1, Algorithm 1] with `ℓ` bits on a node whose
order is below `2^ℓ`: at least `p`. A run that fails is detected (the order candidate is checked classically). -/
def OrderFindingSuccess (p : ℝ) : Prop := 0 < p ∧ p ≤ 1

/-- The fraction of monic squarefree polynomials of degree `n` over `F_q` for which the order of the Frobenius map
exceeds `2^(log₂ n)^2`, i.e. for which the fast path of [1] fails, is at most `δ n` ([1], average-case analysis; the
function `δ` is negligible). `bad` is the set of such polynomials among the finite set `Ω` of inputs. -/
def FastPathFailsRarely {Ω : Type*} [Fintype Ω] (bad : Ω → Prop) [DecidablePred bad] (δ : ℝ) : Prop :=
  ((Finset.univ.filter bad).card : ℝ) ≤ δ * Fintype.card Ω

end Targets
