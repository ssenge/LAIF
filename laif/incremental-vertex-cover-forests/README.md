# Incremental vertex cover on forests: the ratio for whole vertices lies between 11/7 and 61/31

*26 December 2026*

**Problem.** The edges of a forest arrive one by one, in an order known in advance. After every edge we need a vertex cover of the edges so far, and a vertex that has been chosen stays chosen. So a solution is a chain C_1 ⊆ C_2 ⊆ ... in which C_t covers the first t edges. It has ratio ρ if |C_t| ≤ ρ·OPT_t for every t, where OPT_t is the size of a smallest vertex cover of the first t edges.

With fractional weights the best ratio is exactly 3/2 [1]. For whole vertices it was conjectured in [1] that 3/2 is possible too, and this was verified there for all instances with at most 10 vertices.

**Theorem 1.** There is a tree with 17 vertices and an order of its 16 edges for which every solution has |C_t| ≥ (11/7)·OPT_t at some time t. So no ratio below 11/7 = 1.5714... is possible for whole vertices, and the conjectured ratio 3/2 is not reached.

**Theorem 2.** For every forest and every order there is a solution with |C_t| ≤ (61/31)·OPT_t for all t. So the ratio 2 of the simple method, which takes both endpoints of every uncovered edge, can always be beaten; 61/31 = 1.9677....

**Theorem 3.** For every forest and every order there is a solution with |C_t| ≤ (3/2)·OPT_t + 30·OPT_t^(3/4) for all t. So the ratio 3/2 is right for large optima: a ratio bounded away from 3/2 can be forced only while OPT_t is bounded. The error term is not optimized: this bound is smaller than 2·OPT_t only when OPT_t is above about 10⁷.

**Proposition 4.** For every forest and every order there are two solutions A and B with |A_t| + |B_t| ≤ 3·OPT_t for all t. So choosing one of them by a fair coin at the start has expected size at most (3/2)·OPT_t at every time, and 3/2 is the exact ratio for randomized solutions.

| Whole vertices, forests, order known | before | here |
|---|---|---|
| Best ratio of a single solution | at least 3/2, conjectured to be 3/2 [1]; at most 2 | between 11/7 and 61/31 |
| Limit of the ratio as OPT_t grows | open | 3/2 |
| Best ratio in expectation, one random choice at the start | at least 3/2 [1] | exactly 3/2 |

## The instance

| time | edges in order of arrival |
|---|---|
| 1 to 2 | r-a, r-b |
| 3 to 8 | a-a1, b-b1, c-d, c-e, a-d, b-f |
| 9 to 12 | e-e1, d-d1, g-h, f-g |
| 13 to 16 | f-f1, h-h1, b1-b2, a1-a2 |

The graph is connected with 17 vertices and 16 edges, so it is a tree. These covers bound the optimum:

- OPT_2 ≤ 1 by {r};
- OPT_8 ≤ 3 by {a, b, c};
- OPT_12 ≤ 5 by {a, b, d, e, g};
- OPT_16 ≤ 7 by {r, a1, b1, d, e, f, h}.

## Proof of Theorem 1

Suppose |C_t| < (11/7)·OPT_t for all t. Then |C_2| ≤ 1, |C_8| ≤ 4, |C_12| ≤ 7 and |C_16| ≤ 10.

1. **C_2 = {r}**, since a single vertex covers r-a and r-b.
2. **C_8 = {r, a, b, c}.** The set C_8 contains r and at most three more vertices. The edges a-a1, b-b1, c-e are disjoint and avoid r, so C_8 consists of r and exactly one endpoint of each of them. So d and f are not in C_8. The edge a-d then forces a, b-f forces b, and c-d forces c.
3. **C_12 consists of r, a, b, c, g, one of e, e1 and one of d, d1.** At most three vertices are new. The edges e-e1, d-d1, g-h are disjoint and avoid C_8, so the new vertices are exactly one endpoint of each. So f is not in C_12, the edge f-g forces g, and h is not in C_12.
4. **Contradiction.** None of f, f1, h, h1, b1, b2, a1, a2 is in C_12. The edges f-f1, h-h1, b1-b2, a1-a2 are disjoint, so C_16 has at least four new vertices, and |C_16| ≥ 11. QED

For this instance 11/7 is attained: add r, a, b, c, e, d, g, f, h, b1, a1 at the times 1, 3, 4, 5, 9, 10, 11, 13, 14, 15, 16.

## Proof of Proposition 4

By Theorem 6 of [1] there are weights y_t(v) in {0, 1/2, 1} that never decrease, satisfy y_t(u) + y_t(v) ≥ 1 for every edge uv up to time t, and have total at most (3/2)·OPT_t. Colour the vertices of the forest with two colours, so that every edge joins the two colours.

Let A_t contain the vertices of the first colour with weight at least 1/2 and the vertices of the second colour with weight 1. Let B_t be the same with the colours exchanged. Both sets only grow. For an edge uv with u of the first colour, either y_t(u) ≥ 1/2 and u is in A_t, or y_t(u) = 0, so y_t(v) = 1 and v is in A_t. The same holds for B_t. So both are solutions. A vertex of weight 1 is in both sets, a vertex of weight 1/2 in exactly one and a vertex of weight 0 in neither, so |A_t| + |B_t| is twice the total weight, at most 3·OPT_t.

For any random choice of a solution, the probabilities that v is in C_t are fractional weights that never decrease and cover every edge. So the lower bound 3/2 for fractional weights, Theorem 9 of [1], also holds for expected sizes. QED

## Set-up for Theorems 2 and 3

The solutions below use the order known in advance. Randomness is only a proof tool: a random choice works with positive probability, so a fixed choice exists.

Adding edges at the end of the order does not change earlier constraints, so let G be a tree with m ≥ 2 edges (for
m = 1 take one endpoint). Let e_1 = r u, where r is the endpoint of e_1 that is the first to receive a further edge.
Root G at r. "Child" and "parent" refer to this rooting; the children of a vertex are ordered by arrival of their edges.
At time t only edges that have arrived count ("p has two children at t").

**Half-integral solution y** (a variant of the rule in [1]). Start with y = 0. When e_t = (p, c) arrives, p the parent:
1. if p now has at least two children: y(p) := 1;
2. else if c has no child yet and p will get its second child before c gets its first child: y(p) := 1;
3. else if y(c) = 1: nothing changes;
4. else: y(p) := y(c) := 1/2. Call (p, c) a *link*.

In case 4 both values were at most 1/2: a value 1 arises only in cases 1 and 2, at a vertex with a child, and here p
has only the child c. So y never decreases, and it covers every edge.

**Lemma 1.** The weight of y_t is at most (3/2) OPT_t.
Proof. Fix t and a minimum cover C* of G_t. Two facts at time t:
(a) If u has no child and y(u) > 0, then y(u) = 1/2, u is the only child of its parent p, and (p, u) is a link. Indeed
y(u) > 0 comes from case 4 on (p, u); case 2 did not apply, so if p had a second child now, u would have a child by now.
(b) If u has exactly one child c and y(u) = 1, then case 2 applied to (u, c), and since u still has one child, c has no
child and y(c) = 0.
Give each v in C* the budget 3/2. It keeps y(v) and sends: if y(v) = 1, 1/2 to its parent; if y(v) = 1/2, 1/2 to its
parent and 1/2 to its first child; if y(v) = 0, 1 to its parent and 1/2 to its first child. No budget is exceeded. Let
u be outside C*; its neighbours are in C*. If u has two or more children, it receives at least 1. If u has exactly one
child c, it receives at least 1/2, and if y(u) = 1 it receives 1 by (b). If u has no child and y(u) > 0, then by (a)
y(u) = 1/2 and it is the first child of p, where p has one child and y(p) = 1/2, so it receives 1/2. (y(p) = 1/2: after
the link y(p) = 1/2, and p can reach 1 only by case 1.) QED

**Paths, cuts and blocks.** A link joins a vertex to its first child, so at each time the links form vertex-disjoint
vertical paths. Each arriving link is declared *cut* or *uncut* by a cut rule, stated in the two proofs below. A *block* is a
maximal vertical path of uncut links; a vertex with no uncut link is a block of its own, called *trivial*. Blocks only
grow and merge.

**Weights z.** In cases 1 and 2 set z(p) := 1. At an uncut link raise z(p) and z(c) to at least 1/2. At a cut link set
z(p) := 1 and do not change z(c). Let Z_t be the weight of z_t, and c_t the number of links cut up to time t.
Then z_t ≤ y_t except at vertices p raised at a cut, where z = 1 and y ≥ 1/2. Hence **Z_t ≤ (3/2) OPT_t + c_t / 2.**

**Rounding.** Two-colour each final block alternately along its path and choose one colour per block. Let C_t consist of
all v with z_t(v) = 1 and all v with z_t(v) = 1/2 having the chosen colour of their block. Then:
* C_t increases, because z does and the colours are fixed.
* C_t covers G_t. An edge handled in case 1 or 2, or cut, has z(p) = 1. If an edge (p, c) is or later becomes the edge of
  a parent with two children, z(p) = 1. In case 3, y(c) = 1 came from case 1 or 2, so z(c) = 1. An uncut link has
  both z ≥ 1/2 and opposite colours, so one endpoint is chosen.

For a block B let d_B(t) be the number of its vertices with z_t = 1/2 of one colour minus the number of the other
colour, and sigma_B = +1 or -1 the choice, so that
**|C_t| = Z_t + (1/2) sum_B sigma_B d_B(t).** (1)
Here B runs over the final blocks. If the vertices of B with z_t = 1/2 lie in a subpath of B with at most L vertices, L
even, then |d_B(t)| ≤ L/2.
The numbers Z_t and d_B(t) do not depend on the choices sigma.

**Lemma 2 (one vertex is always saved).** For every choice of the signs and every t, |C_t| ≤ 2 OPT_t - 1.
Proof. Let C* be a minimum cover of G_t. Charge each u in C_t \ C* to one vertex of C*: to its first child if it has a
child at time t; otherwise to its parent. (All neighbours of u are in C*.)
In the second case u is a leaf, and z(u) > 0. As u has no child, this comes from an uncut link (p, u), so by (a) p has u
as its only child. Now z(p) = 1/2: p did not reach 1 by cases 1 or 2, and the only cut that could raise p is a cut of
(p, u). Since the link is uncut and u is chosen, p is not in C_t.
So a vertex w of C* gets at most one charge from its parent, and gets one from a leaf child only if w is not in C_t.
Count for w the number [w in C_t] + charges. It is at most 2, and the sum over C* is |C_t|. It remains to find one w with
count at most 1. Note z_t(r) = 1 for all t: until r gets its second child, u has no child (choice of r), so case 2
applied to e_1, and later case 1 applies too.
* If r is in C*: r is in C_t, has no parent, and gets no charge from a leaf child. Its count is 1.
* If r is not in C* and has at least two children at time t: its second child w is in C*. The parent r charges only its
  first child, so w gets no charge from its parent, and its count is at most 1.
* If r is not in C* and u is its only child at time t: u is in C* and has no child, so u gets only the charge from r.
  Also z(u) = 0, so u is not in C_t. Its count is 1. QED

**Lemma 3 (savings formula).** Let D = sum_B |d_B(t)|, let N- = sum of |d_B(t)| over the blocks with
sigma_B d_B(t) < 0, and let k = OPT_t. Then |C_t| = Z_t + D/2 - N-, and Z_t + D/2 ≤ 2k - 1. Hence D ≤ 2k, and
2k - |C_t| ≥ 1 + N-.
Proof. The first formula is (1). Lemma 2 for the choice with all sigma_B d_B(t) ≥ 0 gives the second. Z_t ≥ k because z
is a fractional cover and G_t is bipartite, so D ≤ 2k - 2. The last claim follows. QED

Choose the signs sigma_B independently and uniformly. For each k with 1 ≤ k ≤ OPT_m let t_k be the last time with
OPT = k (OPT grows by at most 1 per edge, so t_k exists). Since C_t increases, a bound on |C_t| in terms of OPT_t only
has to be checked at the times t_k.

## Proof of Theorem 2

Cut rule: cut an arriving link if the two blocks it joins have together more than 8 vertices. So every block has at most 8
vertices, and |d_B(t)| ≤ 4.

**Cut count: c_t ≤ 4k/9, k = OPT_t.** Consider a path of links at time t with n vertices and b ≥ 2 blocks, so b - 1
cuts. Two blocks separated by a cut had together at least 9 vertices when the cut was made, and still have. The path
has a matching of size floor(n/2), and paths are disjoint, so it is enough that b - 1 ≤ (4/9) floor(n/2).
If b = 2h + 1: n ≥ 9h + 1, so floor(n/2) ≥ 9h/2 and (4/9) floor(n/2) ≥ 2h.
If b = 2h: n ≥ 9h, so floor(n/2) ≥ (9h - 1)/2 and (4/9) floor(n/2) ≥ 2h - 2/9. The left side b - 1 = 2h - 1 is smaller.

So 2k - Z_t ≥ g := k/2 - floor(4k/9)/2.

**Failure probability.** Failure at k means |C_{t_k}| > (2 - 1/31) k, i.e. the saving 2k - |C_{t_k}| is at most
s := ceil(k/31) - 1. For k ≤ 31 we have s = 0 and failure is impossible by Lemma 2. Let k ≥ 32, so s ≥ 1. By Lemma 3
failure implies N- ≤ s - 1, and D/2 = (2k - Z) - (saving) + N- ≥ g - s, so D ≥ 2(g - s).
Put w = min(s - 1, 4). Let n1 be the number of blocks with 0 < |d_B| ≤ w and n2 the number with |d_B| > w; as
|d_B| ≤ 4, we have w n1 + 4 n2 ≥ D ≥ 2(g - s). Failure needs all n2 blocks to be favourable to the bad side
(sigma_B d_B > 0, since one negative block of that kind would give N- ≥ s; if w = 4 then n2 = 0), and at most s - 1 of
the n1 blocks negative. Therefore
P_k ≤ max over n1, n2 ≥ 0 with w n1 + 4 n2 ≥ 2(g - s) of 2^-(n1+n2) * sum_{i ≤ s-1} binom(n1, i). (2)
(n1, n2 are determined by the instance, not by the signs.) For fixed n1 the smallest n2 is worst, and for n2 = 0 the
expression decreases in n1, so the maximum is over finitely many pairs.

**Summation.** `sim/constant.py` evaluates (2) in exact rational arithmetic: the sum over 32 ≤ k ≤ 1000 is below 0.794.
For k > 1000 use Hoeffding's inequality in (1): failure needs (1/2) sum sigma_B d_B ≥ 2k - Z - s ≥ k/2 - 2k/9 - k/31 >
0.245 k, while sum d_B^2 ≤ 4D ≤ 8k. So P_k ≤ exp(-2 (0.245k)^2 / (8k)) < exp(-0.015 k), and the sum over k > 1000 is
below exp(-15)/(1 - exp(-0.015)) < 0.0001. The total is below 1, so some choice of signs never fails. QED

## Proof of Theorem 3

Time t is in *phase* j ≥ 1 if 2^(j-1) ≤ OPT_t < 2^j. Let L_j be the smallest even number that is at least
2^((j-1)/3); so L_1 ≤ L_2 ≤ ..., and in phase j, with k = OPT_t, L_j ≤ 2^((j-1)/3) + 2 ≤ 3 k^(1/3).

**Cut rule.** Every nontrivial block has a birth phase. When a link arrives in phase j and joins blocks A and A':
* if A or A' is trivial, put i = j; if both are nontrivial, put i = the larger of their two birth phases (so i ≤ j);
* cut the link if |A| + |A'| > L_i (a cut *of class i*); otherwise merge. The merged block gets the smallest birth phase
  among its nontrivial parts, or j if both parts are trivial.

**Block bound: |d_B(t)| ≤ L_j / 2 for every final block B and every t in phase j.** A vertex with z_t = 1/2 has an uncut
link at time t, so it lies in a block that is nontrivial at time t. Let A_1, ..., A_q be the nontrivial blocks at time t
that are contained in B. Each A_i was formed with a limit of index at most j, so if q = 1 its size is at most L_j. If
q ≥ 2, consider the last merge that joins two blocks both containing some A_i. Afterwards all A_i lie in one block. Both
merged blocks have birth phase at most j, because birth phases are minima. So the limit used had index at most j, and
the merged block, which contains all A_i, has at most L_j vertices.

**Cut count: c_t ≤ 50 k^(3/4), k = OPT_t.** At a time with OPT = k', the vertices on link paths number at most 3k', since
a path with n ≥ 2 vertices has a matching of size floor(n/2) ≥ n/3. Let N_i be the number of cuts of class i up to
time t; only classes i with 2^(i-1) ≤ k occur.
* N_i L_i ≤ 6k: each such cut separates two blocks with together more than L_i vertices, also at time t, and every
  block is next to at most two cuts. So N_i ≤ 6k / L_i ≤ 6k * 2^((1-i)/3).
* N_i ≤ 6 * 2^i. Cuts of class i with a trivial part are made in phase i, so their number is at most the number of links
  at the end of phase i (or at time t if earlier), which is at most 3 * 2^i. For a cut of class i with two nontrivial
  parts, both parts have birth phase at most i. Map the cut to the block at time t that contains its lower endpoint. This
  is injective, since a block has at most one cut at its top. That block has birth phase at most i, so it contains a
  block that was nontrivial at the end of phase i (or at time t if earlier). Those are disjoint and have at least two
  vertices each, so there are at most (3/2) 2^i of them.
Use the second bound for 2^i ≤ k^(3/4) and the first for the other i. The first group sums to at most 12 k^(3/4), the
second to at most 6k * 2^(1/3) * k^(-1/4) / (1 - 2^(-1/3)) < 37 k^(3/4). So c_t < 50 k^(3/4) and
Z_t ≤ (3/2) k + 25 k^(3/4).

**Deviation.** At time t_k, Lemma 3 and the block bound give sum d_B^2 ≤ (3 k^(1/3) / 2) D ≤ 3 k^(4/3). With
s_k = k^(2/3) sqrt(1.5 ln(2k^2)), Hoeffding gives
Pr[(1/2) sum sigma_B d_B(t_k) ≥ s_k] ≤ exp(-2 s_k^2 / (3 k^(4/3))) = 1/(2k^2).
The sum over all k ≥ 1 is at most pi^2/12 < 1. So some choice of signs has (1/2) sum sigma_B d_B(t_k) < s_k for all k.
Finally s_k ≤ 5 k^(3/4): with x = ln k, (s_k / k^(3/4))^2 = 1.5 (ln 2 + 2x) exp(-x/6), whose maximum over x ≥ 0 is
below 7.1. By (1), |C_t| ≤ (3/2) k + 25 k^(3/4) + 5 k^(3/4) at t_k, hence at every t with OPT_t = k. QED

## Files

`sim/check.py` works with whole numbers and exact fractions. It computes all OPT_t of the instance and shows by two separate methods that no solution has a ratio below 11/7.

`sim/constant.py` evaluates the finite sum in the proof of Theorem 2 with exact fractions. `sim/gap_test.py` tests Lemmas 1 to 3, both cut rules and the counts of cuts on random trees.

## Scope

Theorems 1 to 3 are proved above without results from [1]; the weights in the set-up are a variant of the rule given there. The proof of Theorem 2 contains a finite sum that is evaluated by a script in exact arithmetic. Proposition 4 uses Theorems 6 and 9 of [1]. The lower bound 3/2 for large optima in the table also follows from Theorem 9 of [1]: present N disjoint copies of an instance in aligned rounds; the average over the copies is a fractional solution of one copy, and the optimum is N times larger. Nothing here is formalized. The exact ratio between 11/7 and 61/31 is open, and so is the question whether an additive constant suffices in Theorem 3. As in [1], the ratio is taken at every time and without an additive constant.

## References

1. J. Baligács, B. Bosek, Y. Disser, A. E. Feldmann, G. Gutowski, K. Kępińska, P. Putra, A. Zych-Pawlewicz. Online and incremental fractional vertex cover on trees. ESA 2026, LIPIcs 388, 158. arXiv:2608.24630.
