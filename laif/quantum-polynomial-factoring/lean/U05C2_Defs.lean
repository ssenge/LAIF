import Mathlib
import PolyFactorFix
import U05C2_Algebra
import U05C2_Cost
import U05C2_Levels
import U05C2_Asymp

/-!
# The model: divisor hypothesis, cited cost statements, algorithm cost

References:
[1] Toward an optimal quantum algorithm for polynomial factorization over finite fields, arXiv:1807.09675.
[2] A number-theoretic conjecture implying faster algorithms for polynomial factorization and
    integer factorization, arXiv:2511.10851.
[3] Fast polynomial factorization and modular composition, SIAM J. Comput. 40(6), 2011.

Costs are counted in bit operations; a cost function takes the size parameter and `L = log₂ q + 2`. A bound of
the form `d ^ (1 + o(1)) poly(log q)` is used in the weak form `d * U n L` for `1 ≤ d ≤ n`, where `U n L` is
`n ^ o(1) poly(L)` (`Bnd 0 U`). The cost functions are the named quantities of the cost model; the cited
statements below are hypotheses about them.
-/

namespace U05C2
open Polynomial Filter Topology
open scoped Pointwise

/-! ## Progressions and the divisor hypothesis -/

/-- A progression `(a, b, ℓ)`: first term `a`, difference `b`, length `ℓ`. -/
abbrev Tri := ℕ × ℕ × ℕ

/-- The progression `{a + j b : 0 ≤ j < ℓ}`. -/
def Prog (p : Tri) : Finset ℕ := (Finset.range p.2.2).image (fun j => p.1 + j * p.2.1)

/-- The sumset `S₁ + ⋯ + S_c` of a list of progressions. -/
def sumsetL : List Tri → Finset ℕ
  | [] => {0}
  | p :: r => Prog p + sumsetL r

/-- The product of the lengths of the progressions. -/
def lenProd (ts : List Tri) : ℕ := (ts.map fun p => p.2.2).prod

/-- Data for the divisor hypothesis `D(α, β)`, with the cost `prep n t` of computing the triples for `t ≤ n`.
For every `t ≥ t0` the sets `S = sumsetL (S t)` and `T = sumsetL (T t)` consist of positive integers; every
integer in `[1, t]` divides a nonzero difference `s - s'`; all elements are at most `exp (t ^ (α + η1 t))`;
there are at most `t ^ η2 t` progressions each, with positive difference and length; the products of the lengths
are at most `t ^ (β + η3 t)`; and the triples are computed in at most `n ^ (1 + η4 n)` bit operations. -/
structure DivisorData (α β : ℝ) (prep : ℕ → ℕ → ℝ) where
  η1 : ℕ → ℝ
  η2 : ℕ → ℝ
  η3 : ℕ → ℝ
  η4 : ℕ → ℝ
  t0 : ℕ
  S : ℕ → List Tri
  T : ℕ → List Tri
  tend1 : Tendsto η1 atTop (𝓝 0)
  tend2 : Tendsto η2 atTop (𝓝 0)
  tend3 : Tendsto η3 atTop (𝓝 0)
  tend4 : Tendsto η4 atTop (𝓝 0)
  pos : ∀ t, t0 ≤ t → (∀ s ∈ sumsetL (S t), 0 < s) ∧ (∀ s ∈ sumsetL (T t), 0 < s)
  cover : ∀ t, t0 ≤ t → ∀ e : ℕ, 1 ≤ e → e ≤ t →
    ∃ s ∈ sumsetL (S t), ∃ s' ∈ sumsetL (T t), s ≠ s' ∧ (e : ℤ) ∣ (s : ℤ) - (s' : ℤ)
  size : ∀ t, t0 ≤ t → (∀ s ∈ sumsetL (S t), (s : ℝ) ≤ Real.exp ((t : ℝ) ^ (α + η1 t))) ∧
    (∀ s ∈ sumsetL (T t), (s : ℝ) ≤ Real.exp ((t : ℝ) ^ (α + η1 t)))
  count : ∀ t, t0 ≤ t → ((S t).length : ℝ) ≤ (t : ℝ) ^ η2 t ∧ ((T t).length : ℝ) ≤ (t : ℝ) ^ η2 t
  shape : ∀ t, t0 ≤ t → ∀ p ∈ S t ++ T t, 1 ≤ p.2.1 ∧ 1 ≤ p.2.2
  lens : ∀ t, t0 ≤ t → (lenProd (S t) : ℝ) ≤ (t : ℝ) ^ (β + η3 t) ∧ (lenProd (T t) : ℝ) ≤ (t : ℝ) ^ (β + η3 t)
  compute : ∀ t n, t0 ≤ t → t ≤ n → 0 ≤ prep n t ∧ prep n t ≤ (n : ℝ) ^ (1 + η4 n)

/-- The divisor hypothesis `D(α, β)` (the Strong `(α, β)`-Divisor Conjecture of [2, Conjecture 3.3] in a form
required for all sufficiently large `t`, with sumsets of progressions). -/
def DivisorHyp (α β : ℝ) (prep : ℕ → ℕ → ℝ) : Prop := Nonempty (DivisorData α β prep)

/-! ## The cost functions of the model -/

/-- The cost functions of the subroutines (bit operations, in expectation where randomized). -/
structure Prims where
  /-- modular composition at degree `d` -/
  Cmc : ℕ → ℝ → ℝ
  /-- multiplication, division with remainder and gcd of polynomials of degree at most `d` -/
  Cmul : ℕ → ℝ → ℝ
  /-- `x ^ (q ^ a) mod h` for `deg h = d` and `a` with `B` bits -/
  Cfrob : ℕ → ℕ → ℝ → ℝ
  /-- number of ring operations of a subproduct tree and multipoint evaluation with `N` points -/
  Rops : ℕ → ℝ
  /-- distinct-degree factorization of a squarefree `w` of degree `d ≤ n` whose degrees divide `P < 2 ^ B` -/
  Cddf : ℕ → ℕ → ℕ → ℝ → ℝ
  /-- one call of quantum order finding at degree `m` with `ℓ` bits -/
  Cord : ℕ → ℕ → ℝ → ℝ
  /-- the remaining steps of a node of the recursion of [1, Algorithm 3] at degree `m` with `ℓ`-bit order -/
  Cstep : ℕ → ℕ → ℝ → ℝ
  /-- factorization of the order, an `n`-smooth integer with fewer than `n` bits -/
  Cfac : ℕ → ℝ → ℝ
  /-- squarefree factorization and equal-degree factorization of a polynomial of degree `n` -/
  Csq : ℕ → ℝ → ℝ
  /-- classical factorization of a polynomial of degree `n` -/
  Cfb : ℕ → ℝ → ℝ
  /-- success probability of one run of order finding -/
  pc1 : ℝ
  /-- success probability of one run of the distinct-degree algorithm of [2, Theorem 4.8] -/
  pc2 : ℝ

/-- [3, via [2, Section 1.1]]: modular composition, multiplication, division with remainder and gcd cost
`d ^ (1 + o(1)) poly(log q)`. -/
def ArithBound (P : Prims) : Prop :=
  ∃ U : ℕ → ℝ → ℝ, Bnd 0 U ∧ ∀ n d : ℕ, ∀ L : ℝ, 1 ≤ d → d ≤ n → 2 ≤ L →
    (0 ≤ P.Cmc d L ∧ P.Cmc d L ≤ d * U n L) ∧ (0 ≤ P.Cmul d L ∧ P.Cmul d L ≤ d * U n L)

/-- [2, Proposition 1.2]: `x ^ (q ^ a) mod h` costs `d ^ (1 + o(1)) (log q + log a) poly(log q)`; here
`log a` is at most the number `B` of bits of `a`. -/
def FrobPowerBound (P : Prims) : Prop :=
  ∃ U : ℕ → ℝ → ℝ, Bnd 0 U ∧ ∀ n d B : ℕ, ∀ L : ℝ, 1 ≤ d → d ≤ n → 2 ≤ L →
    0 ≤ P.Cfrob d B L ∧ P.Cfrob d B L ≤ d * U n L * ((B : ℝ) + 1)

/-- [2, proof of Lemma 4.3]: the subproduct tree and multipoint evaluation over a commutative ring with `N`
points take `Õ(N)` ring operations, that is `N ^ (1 + o(1))`. -/
def MultipointBound (P : Prims) : Prop := Bnd 1 (fun N _ => P.Rops N)

/-- [2, Theorem 4.8]: for a monic squarefree `w` of degree `d ≤ n` whose irreducible degrees divide an integer
`P < 2 ^ B`, the distinct-degree factorization is found in `Õ(d B) poly(log q)` (success probability at least
`pc2`; the algorithm does not depend on `B`). -/
def DdfBound (P : Prims) : Prop :=
  (∃ U : ℕ → ℝ → ℝ, Bnd 0 U ∧ ∀ n d B : ℕ, ∀ L : ℝ, 1 ≤ d → d ≤ n → 1 ≤ B → 2 ≤ L →
    0 ≤ P.Cddf d n B L ∧ P.Cddf d n B L ≤ d * B * U n L) ∧ 0 < P.pc2 ∧ P.pc2 ≤ 1

/-- [1, Algorithm 1 and Proposition 2]: order finding of an element of `⟨π⟩` modulo a squarefree `a` of
degree `m` with `ℓ` bits costs `ℓ m ^ (1 + o(1)) poly(log q)`; it succeeds with probability at least `pc1`
when the order is below `2 ^ ℓ`. -/
def OrderBound (P : Prims) : Prop :=
  (∃ U : ℕ → ℝ → ℝ, Bnd 0 U ∧ ∀ n m ℓ : ℕ, ∀ L : ℝ, 1 ≤ m → m ≤ n → 1 ≤ ℓ → 2 ≤ L →
    0 ≤ P.Cord m ℓ L ∧ P.Cord m ℓ L ≤ m * ℓ * U n L) ∧ 0 < P.pc1 ∧ P.pc1 ≤ 1

/-- [1, Algorithm 3, Proposition 8, proof of Theorem 10]: the steps of a node other than order finding and
the factorization of the order cost `m ^ (1 + o(1)) (log d) poly(log q)` where `d < 2 ^ ℓ` is the order. -/
def StepBound (P : Prims) : Prop :=
  ∃ U : ℕ → ℝ → ℝ, Bnd 0 U ∧ ∀ n m ℓ : ℕ, ∀ L : ℝ, 1 ≤ m → m ≤ n → 1 ≤ ℓ → 2 ≤ L →
    0 ≤ P.Cstep m ℓ L ∧ P.Cstep m ℓ L ≤ m * ℓ * U n L

/-- [1, Proposition 9]: an integer with fewer than `n` bits all of whose prime factors are at most `n` is
factored in `n ^ (1 + o(1))` bit operations. -/
def FactorOrderBound (P : Prims) : Prop :=
  ∃ U : ℕ → ℝ → ℝ, Bnd 0 U ∧ ∀ n : ℕ, ∀ L : ℝ, 1 ≤ n → 2 ≤ L → 0 ≤ P.Cfac n L ∧ P.Cfac n L ≤ n * U n L

/-- [1, proof of Theorem 1]: squarefree and equal-degree factorization cost `n ^ (1 + o(1)) poly(log q)`. -/
def SqEdfBound (P : Prims) : Prop :=
  ∃ U : ℕ → ℝ → ℝ, Bnd 0 U ∧ ∀ n : ℕ, ∀ L : ℝ, 1 ≤ n → 2 ≤ L → 0 ≤ P.Csq n L ∧ P.Csq n L ≤ n * U n L

/-- A classical polynomial-time factoring algorithm (any), used below a fixed degree. -/
def FallbackBound (P : Prims) : Prop :=
  ∃ k C : ℕ, ∀ n : ℕ, ∀ L : ℝ, 2 ≤ L → 0 ≤ P.Cfb n L ∧ P.Cfb n L ≤ ((n : ℝ) + 1) ^ k * L ^ C

/-- All cited cost statements. -/
structure Cited (P : Prims) : Prop where
  arith : ArithBound P
  frob : FrobPowerBound P
  multi : MultipointBound P
  ddf : DdfBound P
  order : OrderBound P
  step : StepBound P
  facord : FactorOrderBound P
  sqedf : SqEdfBound P
  fallback : FallbackBound P

/-! ## Algorithm cost -/

/-- Bit bound for the elements of `S`, `T`, from `exp (t ^ (α + η1 t))`. -/
noncomputable def bitB {α β : ℝ} {prep : ℕ → ℕ → ℝ} (D : DivisorData α β prep) (t : ℕ) : ℕ :=
  ⌈(t : ℝ) ^ (α + D.η1 t) / Real.log 2⌉₊ + 1

/-- Number `c + c'` of progressions. -/
def numProg {α β : ℝ} {prep : ℕ → ℕ → ℝ} (D : DivisorData α β prep) (t : ℕ) : ℕ :=
  (D.S t).length + (D.T t).length

/-- `N_S + N_T`. -/
def sizeProg {α β : ℝ} {prep : ℕ → ℕ → ℝ} (D : DivisorData α β prep) (t : ℕ) : ℕ :=
  lenProd (D.S t) + lenProd (D.T t)

variable (P : Prims) {α β : ℝ} {prep : ℕ → ℕ → ℝ} (D : DivisorData α β prep)

/-- Cost of the table of Frobenius powers and the interval product, and the gcd and division, for one call of the
splitting recursion on a polynomial of degree `d`: at most `2 c B + 2 c N` modular compositions and `2 c`
powers by repeated squaring, then `Õ(N)` ring operations. -/
noncomputable def callCost (t d : ℕ) (L : ℝ) : ℝ :=
  (2 * numProg D t * bitB D t + 2 * numProg D t * sizeProg D t) * P.Cmc d L
    + 2 * numProg D t * P.Cfrob d (bitB D t) L
    + (P.Rops (sizeProg D t) + 4 * sizeProg D t + 4) * P.Cmul d L + 2 * P.Cmul d L

/-- Cost of the leaf procedure at degree `d`: sieving and the smooth part of the difference, then repeated
runs of the distinct-degree algorithm with the check of its output until it passes. -/
noncomputable def leafCost (t n d : ℕ) (L : ℝ) : ℝ :=
  (1 / P.pc2) * (P.Cddf d n (bitB D t) L
      + ((Nat.log 2 d : ℝ) + 2) ^ 2 * (P.Cfrob d (Nat.log 2 d + 1) L + P.Cmul d L))
    + d * bitB D t * ((Nat.log 2 d : ℝ) + 1)

/-- Cost of one node of the large-degree recursion at degree `m`: order finding repeated until it succeeds,
the other steps, and the factorization of the order. -/
noncomputable def nodeCostL (n t m : ℕ) (L : ℝ) : ℝ :=
  repeatCost P.pc1 (P.Cord m (PolyFactor.ell n t) L) + P.Cstep m (PolyFactor.ell n t) L + P.Cfac n L

/-- The two recursions of a run, with the structure of their levels. -/
structure Run (K : Type*) [Field K] (n t G c7 : ℕ) where
  f : K[X]
  hf : f.Monic
  hdeg : f.natDegree ≤ n
  /-- the small parts `g_i` of the squarefree pieces, roots of the splitting recursion -/
  gs : List K[X]
  /-- the rests `f̃_i`, roots of the large-degree recursion -/
  rs : List K[X]
  hgs : gs.prod ∣ f
  hrs : rs.prod ∣ f
  hgmon : ∀ a ∈ gs, a.Monic ∧ a ≠ 1
  hrmon : ∀ a ∈ rs, a.Monic ∧ a ≠ 1
  hbig : ∀ π : K[X], Irreducible π → π ∣ rs.prod → t < π.natDegree
  lvsS : List (List K[X])
  lvsL : List (List K[X])
  chainS : ChainFrom gs lvsS
  chainL : ChainFrom rs lvsL
  monS : ∀ lv ∈ lvsS, ∀ a ∈ lv, a.Monic ∧ a ≠ 1
  monL : ∀ lv ∈ lvsL, ∀ a ∈ lv, a.Monic ∧ a ≠ 1
  /-- the splitting recursion halves an index interval of length `G`: depth at most `⌈log₂ G⌉ + 1`,
  which is at most `⌊log₂ G⌋ + 2` -/
  depthS : lvsS.length ≤ Nat.log 2 G + 2
  /-- [1, Lemma 7] -/
  depthL : lvsL.length ≤ c7 * (Nat.log 2 n + 1)

variable {K : Type*} [Field K] {n t G c7 : ℕ}

/-- Precomputation of the sorted lists of sums: `(N_S + N_T) c B log n` bit operations. -/
noncomputable def preCost (t n : ℕ) : ℝ :=
  (sizeProg D t : ℝ) * numProg D t * bitB D t * ((Nat.log 2 n : ℝ) + 1)

/-- Expected cost of the whole algorithm on a run (degree `n ≥ n0`): squarefree and equal-degree stages,
computation of the triples, precomputation, the first call of each piece, the splitting recursion with the leaf
procedure at each node (an upper bound for the leaves), and the large-degree recursion. -/
noncomputable def mainCost (run : Run K n t G c7) (L : ℝ) : ℝ :=
  P.Csq n L + prep n t + preCost D t n
    + (run.gs.map fun a => callCost P D t a.natDegree L).sum
    + (run.lvsS.map fun lv => (lv.map fun a => callCost P D t a.natDegree L + leafCost P D t n a.natDegree L).sum).sum
    + (run.lvsL.map fun lv => (lv.map fun a => nodeCostL P n t a.natDegree L).sum).sum

end U05C2
