import Mathlib
import QueryModel
import Colouring.Basic

/-!
# Quantum (Δ + 1)-colouring by palette sparsification: the algorithm and its specifications

Setting. `G` is a simple graph on `Fin n`; `Δ = maxDeg G` is its maximum degree; colours are the numbers
`0, …, Δ`.

The query interface `CQ` has four kinds of queries.
* `degs`: the `n` degree queries, one batch of cost `n`; the answer is the degree function of `G`.
* `lists Δ`: the random lists of step 2; the answer law is `listLaw`, cost `0`.
* `search nbr v L`: the search at the vertex `v` for the conflict edges of `v` with respect to the lists `L`.
  The answer is the set of conflict neighbours found and the number of oracle calls the search used.
  The cost of the query itself is `0`; the program charges the number of oracle calls with a `pay` query
  directly after the search.
* `pay u`: pays `u` oracle calls, cost `u`.

The hypotheses are the specifications of the answer laws (`ColSpec`) and two classical statements taken as
arguments: `PaletteSparsification` and `ChernoffUpper`.
-/

namespace Colouring

open QueryModel Finset
open scoped ENNReal Classical

/-! ## The graph and the lists -/

/-- The degree of `v` in `G`. -/
noncomputable def deg {n : ℕ} (G : SimpleGraph (Fin n)) (v : Fin n) : ℕ :=
  (univ.filter (fun u => G.Adj v u)).card

/-- The maximum degree `Δ` of `G`. -/
noncomputable def maxDeg {n : ℕ} (G : SimpleGraph (Fin n)) : ℕ := univ.sup (deg G)

/-- The list size `ℓ = ⌈c ln n⌉`. -/
noncomputable def lcard (c n : ℕ) : ℕ := ⌈(c : ℝ) * Real.log n⌉₊

/-- The list of colours (as a set of natural numbers) of every vertex, from a family of `ℓ` samples
for every vertex. -/
def listsOf {n ℓ D : ℕ} (ω : Fin n → Fin ℓ → Fin (D + 1)) : Fin n → Finset ℕ :=
  fun v => univ.image (fun i => ((ω v i : Fin (D + 1)) : ℕ))

/-- The uniform law on a finite nonempty type. -/
noncomputable def unifPMF (α : Type) [Fintype α] [Nonempty α] : PMF α :=
  PMF.ofFintype (fun _ => ((Fintype.card α : ℝ≥0∞))⁻¹) (by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    exact ENNReal.mul_inv_cancel (by simp) (by simp))

/-- Step 2. If `Δ + 1 ≤ ℓ` every vertex gets the full palette `{0, …, Δ}`; otherwise every vertex samples `ℓ`
colours independently and uniformly from `{0, …, Δ}` and its list is the set of the samples. -/
noncomputable def listLaw (n c Δ : ℕ) : PMF (Fin n → Finset ℕ) :=
  if Δ + 1 ≤ lcard c n then PMF.pure (fun _ => range (Δ + 1))
  else (unifPMF (Fin n → Fin (lcard c n) → Fin (Δ + 1))).map listsOf

/-- The conflict neighbours of `v`: the neighbours `u` of `v` with `L u ∩ L v ≠ ∅`. Its size is `t_v`. -/
noncomputable def confNbr {n : ℕ} (G : SimpleGraph (Fin n)) (L : Fin n → Finset ℕ) (v : Fin n) :
    Finset (Fin n) :=
  univ.filter (fun u => G.Adj v u ∧ (L u ∩ L v).Nonempty)

/-- The set `C_v = {u ≠ v : L u ∩ L v ≠ ∅}` of the vertices that could be conflict neighbours of `v`. -/
noncomputable def candSet {n : ℕ} (L : Fin n → Finset ℕ) (v : Fin n) : Finset (Fin n) :=
  univ.filter (fun u => u ≠ v ∧ (L u ∩ L v).Nonempty)

/-- A colouring with colours in `{0, …, k - 1}` that is proper on every edge. -/
def IsProperColouring {n : ℕ} (G : SimpleGraph (Fin n)) (k : ℕ) (χ : Fin n → ℕ) : Prop :=
  (∀ v, χ v < k) ∧ ∀ u v, G.Adj u v → χ u ≠ χ v

/-- Step 4: a colouring of the conflict graph `H` (the edge `u v` with `u ∈ acc v`) from the lists, if one
exists, and the zero colouring otherwise. -/
noncomputable def colourH {n : ℕ} (L : Fin n → Finset ℕ) (acc : Fin n → Finset (Fin n)) : Fin n → ℕ :=
  if h : ∃ χ : Fin n → ℕ, (∀ v, χ v ∈ L v) ∧ ∀ v, ∀ u ∈ acc v, χ u ≠ χ v then h.choose
  else fun _ => 0

/-! ## Hypotheses taken from the literature -/

/-- **Palette sparsification theorem** [2, Theorem 1]. For lists of size
`⌈c ln n⌉` as in `listLaw`, with `c` the constant of the theorem, every `n`-vertex graph `G` has with
probability at least `1 - 1/n` (the theorem gives `1 - 1/poly n`; `1/n` is the instance used here) a proper
colouring `χ` with `χ v ∈ L v` for all `v`, for `n ≥ n0`. -/
def PaletteSparsification (c n0 : ℕ) : Prop :=
  ∀ n : ℕ, n0 ≤ n → ∀ G : SimpleGraph (Fin n),
    (listLaw n c (maxDeg G)).toOuterMeasure
      {L | ¬ ∃ χ : Fin n → ℕ, (∀ v, χ v ∈ L v) ∧ ∀ u v, G.Adj u v → χ u ≠ χ v}
      ≤ ENNReal.ofReal (1 / n)

/-- **Chernoff–Bernstein bound for sums of independent indicators** (Bernstein's inequality, for example
[6], Theorem 2.10 with Corollary 2.11, for variables
`X_i ∈ {0, 1}`, whose centred versions are at most 1 and have second moment at most `E X_i`).
The coordinates `ω i`, `i ∈ ι`, are independent and uniform on `A`, the indicator `X_i` is `f i (ω i)`, and
`μ` is at least `E X = ∑ P[X_i = 1]`. Then `P[X ≥ μ + λ] ≤ exp (-λ² / (2 (μ + λ/3)))`. -/
def ChernoffUpper : Prop :=
  ∀ (ι A : Type) [Fintype ι] [DecidableEq ι] [Fintype A] [Nonempty A] (f : ι → A → Prop) (μ lam : ℝ),
    0 < lam →
    (∑ i, ((univ.filter (f i)).card : ℝ) / Fintype.card A) ≤ μ →
    ((univ.filter (fun ω : ι → A => μ + lam ≤ ((univ.filter (fun i => f i (ω i))).card : ℝ))).card : ℝ)
        / (Fintype.card A : ℝ) ^ Fintype.card ι ≤ Real.exp (-(lam ^ 2) / (2 * (μ + lam / 3)))

/-- **Quantum search, find all marked items** ([3, Theorem 3] for the
certification runs; [5, Section 3] for finding all `t` marked items among
`N`). A search over `N` items with marked set `F`, `|F| = t`, whose answer is the pair (set found, number of
oracle calls used) has the law `law` such that the set found is `F` except with probability `n⁻³`
(a reported item is verified by one query, so only missing items are possible), and the expected number
of oracle calls is at most `cs (√(N (t + 1)) + √N ln n)`. -/
def FindAllSpec {n : ℕ} (cs : ℝ) (N : ℕ) (F : Finset (Fin n)) (law : PMF (Finset (Fin n) × ℕ)) : Prop :=
  law.toOuterMeasure {r | r.1 ≠ F} ≤ ENNReal.ofReal (1 / (n : ℝ) ^ 3) ∧
  ∑' r, law r * (r.2 : ℝ≥0∞) ≤
    ENNReal.ofReal (cs * (Real.sqrt (N * (F.card + 1)) + Real.sqrt N * Real.log n))

/-! ## The query interface -/

/-- The queries. -/
inductive CQ (n : ℕ) : Type
  | degs : CQ n
  | lists : ℕ → CQ n
  | search : Bool → Fin n → (Fin n → Finset ℕ) → CQ n
  | pay : ℕ → CQ n

/-- The answers. -/
@[reducible] def CR (n : ℕ) : CQ n → Type
  | .degs => Fin n → ℕ
  | .lists _ => Fin n → Finset ℕ
  | .search _ _ _ => Finset (Fin n) × ℕ
  | .pay _ => Unit

/-- The costs: `n` for the degree queries, the number of oracle calls for `pay`, and nothing for the rest. -/
def ccost (n : ℕ) : CQ n → ℕ
  | .degs => n
  | .lists _ => 0
  | .search _ _ _ => 0
  | .pay u => u

/-- The specification of the answer laws on the input `G`:
the degree query answers the degrees, the lists query answers with `listLaw`, `pay` answers trivially, and
the searches satisfy `FindAllSpec` with the numbers of items `N = d(v)` (neighbourhood search over the
positions `j ≤ d(v)`) and `N = |C_v|` (adjacency search over `C_v`). -/
structure ColSpec {n : ℕ} (G : SimpleGraph (Fin n)) (cs : ℝ) (c : ℕ)
    (ans : (q : CQ n) → PMF (CR n q)) : Prop where
  degs : ans .degs = PMF.pure (deg G)
  lists : ∀ Δ, ans (.lists Δ) = listLaw n c Δ
  pay : ∀ u, ans (.pay u) = PMF.pure ()
  nbr : ∀ v L, FindAllSpec cs (deg G v) (confNbr G L v) (ans (.search true v L))
  adj : ∀ v L, FindAllSpec cs (candSet L v).card (confNbr G L v) (ans (.search false v L))

/-! ## The parameters of the algorithm -/

/-- The bound `T = 2ℓ² + 11 ln n` on `t_v`. -/
noncomputable def tBound (c n : ℕ) : ℝ := 2 * (lcard c n : ℝ) ^ 2 + 11 * Real.log n

/-- The bound `M = 2 ℓ² n / (Δ + 1) + 11 ln n` on `|C_v|`. -/
noncomputable def mBound (c n Δ : ℕ) : ℝ :=
  2 * (lcard c n : ℝ) ^ 2 * n / (Δ + 1) + 11 * Real.log n

/-- The search mode: the neighbourhood search iff its item bound `Δ` is at most the adjacency one `M`
(the smaller of the two expressions). -/
noncomputable def useNbr (c n Δ : ℕ) : Bool := decide ((Δ : ℝ) ≤ mBound c n Δ)

/-- The bound on the number of items: `min {Δ, M}`. -/
noncomputable def nBound (c n Δ : ℕ) : ℝ := min (Δ : ℝ) (mBound c n Δ)

/-- The bound on the expected number of oracle calls of one search, `cs √(min {Δ, M}) (√(T + 1) + ln n)`. -/
noncomputable def eBound (cs : ℝ) (c n Δ : ℕ) : ℝ :=
  cs * Real.sqrt (nBound c n Δ) * (Real.sqrt (tBound c n + 1) + Real.log n)

/-- The budget of the abort rule: six times the bound on the expected total, `6 n e`, plus one. -/
noncomputable def budget (cs : ℝ) (c n Δ : ℕ) : ℕ := ⌈6 * n * eBound cs c n Δ⌉₊ + 1

/-! ## The program -/

/-- Step 3 for the vertices of the list `vs`, with `s` oracle calls paid so far and the conflict neighbours
found so far in `acc`. A search whose usage would take the total above the budget `B` makes the program
stop with the output `none`; at the end step 4 computes the colouring. -/
noncomputable def loop {n : ℕ} (mode : Bool) (L : Fin n → Finset ℕ) (B : ℕ) :
    List (Fin n) → ℕ → (Fin n → Finset (Fin n)) → Prog (CQ n) (CR n) (Option (Fin n → ℕ))
  | [], _, acc => Prog.pure (some (colourH L acc))
  | v :: vs, s, acc =>
      Prog.query (CQ.search mode v L) fun r =>
        if s + r.2 ≤ B then
          Prog.query (CQ.pay r.2) fun _ => loop mode L B vs (s + r.2) (Function.update acc v r.1)
        else Prog.pure none

/-- **The algorithm.** Step 1 reads the degrees and sets `Δ` to their maximum; step 2 samples the lists; step 3
searches the conflict edges of every vertex, in the mode `useNbr`, with the abort rule of budget
`budget cs c n Δ`; step 4 colours the conflict graph. The output is `none` if the budget is exceeded. -/
noncomputable def algo (cs : ℝ) (c n : ℕ) : Prog (CQ n) (CR n) (Option (Fin n → ℕ)) :=
  Prog.query CQ.degs fun ds =>
    Prog.query (CQ.lists (univ.sup ds)) fun L =>
      loop (useNbr c n (univ.sup ds)) L (budget cs c n (univ.sup ds)) (List.finRange n) 0 (fun _ => ∅)

end Colouring
