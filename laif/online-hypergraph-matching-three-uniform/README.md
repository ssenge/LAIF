# An upper bound for online 3-uniform hypergraph matching with edge arrivals

Posted 2026-12-26.

**Result.** ρ₃ ≤ 999982/2542897 < 0.39325, from one explicit fixed edge sequence of which only the stopping time is unknown.
A finer version of the same construction gives ρ₃ ≤ 3333248/8809019 < 0.37840.
Previous best bound: (e−1)/(e+1) ≈ 0.4621, which carries over from one-sided vertex arrivals [2]. The lower bound is ρ₃ > 1/3 [1].

Note. A stronger bound for edge arrivals, ρ₃ ≤ 0.36421 (with a matching fractional algorithm), is shown in [3]; the construction on this page reaches 0.37840.

## 1. Model

An input σ = (e₁, …, e_n) is a finite sequence of nonempty vertex sets of size at most k. When a set arrives, the algorithm
accepts or rejects it irrevocably. Accepted sets must be pairwise disjoint. The adversary is oblivious: it fixes σ independently of the
algorithm's random bits. The length n is not announced. ALG(σ) is the number of accepted sets, OPT(σ) the maximum size of a
matching, and [1]

  ρ_k = sup_ALG inf_{σ: OPT(σ)>0} E[ALG(σ)] / OPT(σ).

All inputs below are 3-uniform with distinct edges. Hence the bounds also hold for that smaller class of inputs.

## 2. The price lemma

Let 0 = y₀ < y₁ < … < y_m be real numbers, the *levels*. Let σ be a fixed sequence, divided into consecutive blocks
B_m, B_{m−1}, …, B₁ (blocks may be empty). Give every vertex v a price z_v ≥ 0 and write z(e) = Σ_{v∈e} z_v. Assume

 (P) z(e) ≥ y_j for every edge e in block B_j.

For each j let ν_j be the size of some matching among the edges of B_m ∪ … ∪ B_j, not necessarily a maximum one.

**Lemma 1.** If Σ_j (y_j − y_{j−1}) ν_j > 0, then ρ_k ≤ Σ_v z_v / Σ_{j=1}^m (y_j − y_{j−1}) ν_j.

*Proof.* Take any algorithm with E[ALG(σ')] ≥ ρ·OPT(σ') on all inputs σ'. Let σ_j be the prefix of σ that ends after block B_j,
and let ALG_j be the number of edges the algorithm has accepted at that time. The decisions on σ_j do not depend on whether
the input continues. Since σ_j is itself an input, E[ALG_j] ≥ ρ·OPT(σ_j) ≥ ρ ν_j. (This is trivial if σ_j is empty. A lower bound ν_j on
OPT(σ_j) is enough here.)

Fix the random bits. Let A be the final set of accepted edges and let j(e) be the block of e. The edge e is counted in ALG_j exactly
for j ≤ j(e), so

 Σ_j (y_j − y_{j−1}) ALG_j = Σ_{e∈A} Σ_{j≤j(e)} (y_j − y_{j−1}) = Σ_{e∈A} y_{j(e)} ≤ Σ_{e∈A} z(e) ≤ Σ_v z_v.

The first inequality is (P). The second holds because the edges of A are disjoint and prices are nonnegative. Taking expectations,
ρ Σ_j (y_j − y_{j−1}) ν_j ≤ Σ_v z_v. This holds for every algorithm. ∎

The algorithm may know σ and all prices in advance; only the stopping time is hidden. The proof also covers fractional
algorithms: replace the indicator of acceptance by x_e ≥ 0 with Σ_{e∋v} x_e ≤ 1.

## 3. The construction and its linear program

Fix an integer L ≥ 1 and use the levels Y = 1, …, L. Let 𝒯 be the set of multisets T = {a,b,c} with entries in {0,…,L}, let
s(T) = a+b+c, and let m_v(T) be the multiplicity of v in T. For a vector i = (i₁,…,i_L) ≥ 0, the *multiplicity vector*, define

 μ_Y(i) = max { Σ_T p_T : p ≥ 0, p_T = 0 unless s(T) ≥ Y, Σ_T m_v(T) p_T ≤ i_v for v = 1,…,L }.

There is no constraint for price 0, since new vertices of price 0 are free. The maximum is finite because every T with s(T) ≥ 1
has a positive entry. Define

 Λ_L = max { Σ_{Y=1}^L μ_Y(i) : i ≥ 0, Σ_v v·i_v = 1 }.

This is one linear program in the variables i_v and p_{Y,T}. The levels interact only through i.

**Theorem 2.** For every L ≥ 1, ρ₃ ≤ 1/Λ_L. A finite fixed sequence of distinct 3-sets attains this bound in Lemma 1.

*Proof.* The program has integer data and is feasible and bounded, so it has a rational optimal solution (i, p). Let N be a positive
integer for which all N i_v and N p_{Y,T} are integers. Create N i_v *main* vertices of price v for each v ≥ 1. For
Y = L, L−1, …, 1 in this order, choose a matching M_Y as follows: for every T, take N p_{Y,T} triples of prices T, where all
main vertices used in this level are different and every price 0 is served by a new vertex of price 0. There are enough main vertices,
since level Y needs Σ_T m_v(T) N p_{Y,T} ≤ N i_v of price v. Main vertices are used again in other levels.

Block B_Y consists of the triples of M_Y that have not been presented before, in any order. Every one has price sum at least Y, so (P)
holds. All of M_Y has been presented by the end of block B_Y, and M_Y is a matching. So we may take ν_Y = |M_Y| = N Σ_T p_{Y,T}. The
total price is Σ_v v N i_v = N, and Σ_Y ν_Y = N Λ_L. Lemma 1 with all level differences equal to 1 gives ρ₃ ≤ 1/Λ_L. ∎

**Rounding.** From any approximate solution one gets a valid instance by rounding the numbers of triples down to integers and
creating as many main vertices as the levels need. Its exact bound is S/Σ_Y ν_Y, where S is the total price. No optimality of the solution
is needed. The bounds in Section 4 are of this kind.

**Unequal levels.** The same proof works for any integers 0 = y₀ < y₁ < … < y_m and any finite set of integer prices containing 0. The
objective becomes Σ_j (y_j − y_{j−1}) μ_{y_j}(i). This allows a fine grid at small levels with a moderate number of variables.

## 4. Explicit instances

`verify_instance.py` builds each sequence from a list of triple counts. In integer arithmetic it checks property (P), that the triples of
every level form a matching, and that the presented edges are distinct, and it prints the exact ratio.

| Data file | Levels | Vertices | Distinct edges | Total price S | Σ_j (y_j−y_{j−1}) ν_j | Bound on ρ₃ |
|---|---|---|---|---|---|---|
| `instance_L80.json` | 1,…,80 | 2315867 | 2542897 | 999982 | 2542897 | 999982/2542897 = 0.393245… |
| `instance_L240.json` | 1,…,240 | 3464546 | 5232858 | 1999909 | 5232858 | 1999909/5232858 = 0.382183… |
| `instance_grid1000.json` | 167 levels in 1,…,1000 | 15800371 | 17098486 | 9999744 | 26427057 | 3333248/8809019 = 0.378390… |

**Corollary 3.** ρ₃ ≤ 3333248/8809019 < 0.37840.

Numerical optima of the linear program (floating point; valid bounds are those in the table above):

| L | 10 | 20 | 30 | 40 | 50 | 80 | 120 | 160 | 200 | 240 |
|---|---|---|---|---|---|---|---|---|---|---|
| Λ_L | 2.18704 | 2.35129 | 2.42461 | 2.46729 | 2.49472 | 2.54349 | 2.57651 | 2.59548 | 2.60870 | 2.61839 |
| 1/Λ_L | 0.45724 | 0.42530 | 0.41244 | 0.40530 | 0.40085 | 0.39316 | 0.38812 | 0.38529 | 0.38333 | 0.38191 |

The programs with L ≥ 120 restrict prices to at most about 0.4 L, which can only weaken the bound. For L = 10 the optimum is
1181/540 and the instance has 941 edges. The exact value of sup_L Λ_L is not known to us.

## 5. Remark: random price splits

Prices may also change at random. Suppose that they stay nonnegative, that each change of a price has conditional mean zero given the whole
past including the algorithm's random bits, and that (P) holds with the prices at the arrival of e. Then Lemma 1 holds with Σ_v z_v the expected
initial total and ν_j replaced by its expectation, because the conditional mean of the final price of v, given the past, is its current price.

The corresponding linear program moves amounts of free vertices and of held edges between price types, using the steps "form an edge", "break an
edge" and "split": half of an even batch gets prices t+d, the other half t−d. Its feasible solutions are limits of finite instances. *Sketch:*
cut each level into M equal rounds. Add a seed stock of every type that covers the consumption of one round. A seed edge of type t
comes from an edge with prices (L,L,L), by a random halving of a batch into prices t and (2L,2L,2L)−t. In each round every step uses only items
present at its start. The main stock is linear in the round number and nonnegative at both ends of the level, so it never becomes negative.
Uniformly random halvings keep all counts deterministic. The seeds cost a factor 1+O(1/M).

With L = 16 this program gives ρ₃ ≤ 0.40798, compared with 1/Λ₁₆ ≈ 0.43369 without splits. The fixed sequences of Section 4 at larger L
give stronger bounds and are simpler.

## References

[1] Online Hypergraph Matching Beyond Greedy. Hexagon 2612.03492, 2026.
[2] Online Matching on 3-Uniform Hypergraphs. arXiv:2402.13227, 2024.
[3] The Exact Competitive Ratio for Fractional Online Hypergraph Matching. Hexagon 2612.10164, 2026.

## Files and checks

- `data/instance_L80.json`, `data/instance_L240.json`, `data/instance_grid1000.json`: the multiplicity of each price and the triples per level of three explicit fixed sequences.
- `sim/verify_instance.py [data file]` (numpy only) builds the sequence and checks in integer arithmetic every price sum, the matching property of each level and the distinctness of all edges, and prints the exact bound as a fraction:
  999982/2542897 (L = 80, 2,542,897 distinct edges), 1999909/5232858 (L = 240), 3333248/8809019 = 0.378390 (167 levels up to 1000, 17,098,486 distinct edges). Lowering one price or reusing a vertex within a level is rejected.
- `sim/lpfixed.py`, `sim/lpgrid.py`, `sim/make_data.py`: the linear programs that give the multiplicity vectors (HiGHS) and the conversion to data files.

Scope. As of v1 of the source, with Hexagon listings and the web searched; coverage of other preprint servers is pending. Upper bound for ρ₃ only; whether the order of ρ₃ − 1/3 is determined is not claimed. The value of the limit of the construction is not known to us.
