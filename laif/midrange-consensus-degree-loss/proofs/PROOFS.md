# Proofs for p = infinity and for large p

Reference numbers are those of the [README](../README.md). Notation: p = infinity means that the chosen vertex takes the midrange (max + min)/2 of its neighbours. S f is the profile after one synchronous update of all vertices,
R = osc(f0), psi = ||S f0 - f0||_inf, Delta = maximum degree, n = |V|, and tau_p(eps; f0) is the number of updates until osc(f_t) <= eps. "(105)" is the bound of [1, Open question 9.1]:
E tau_p(eps; f0) >= c_p n R/psi with c_p > 0, for all finite connected graphs, all nonconstant f0 and 0 < eps <= R/2.

## Statements

**Theorem A (the answer is no for p = infinity).** For every large m there are a tree G with Delta = m+1 and a profile f0 with

  E tau_inf(R/2; f0) <= (250/k) n R/psi,  k = floor(c0 sqrt(log m) / (loglog m)^{3/2}),

c0 > 0 absolute (c0 = 5*10^{-4} works for all large m). The same bound holds at level R/4. So no c_inf > 0 satisfies (105): the best factor is at most
C (loglog Delta)^{3/2} / sqrt(log Delta). In the example log n ~ (log Delta)^3.

**Corollary A' (finite p, no uniform constant).** If c_p denotes the best constant in (105) (possibly 0), then c_p -> 0 as p -> infinity.

**Theorem B (p = infinity, square root instead of Delta).** For every connected graph, every nonconstant f0 and 0 < eps <= R/2,

  E tau_inf(eps; f0) >= n R / (16 e sqrt(Delta) psi).

## Conventions

Continuous time: each vertex rings at rate 1. The number of updates until a level is reached and the continuous time
satisfy E(updates) = n E(time), since the gaps between updates are iid Exp(n), independent of the labels.

## Proof of Theorem B

For each u let w(u) be a neighbour minimizing f0. Put N_0 = 0, and when u rings set
N(u) <- 1 + (1/2) max_{v~u} N(v) + (1/2) N(w(u)).

*Claim: f_t <= f0 + psi N_t.* Induction. At a ring of u, with the old values on the right,
new f(u) = (1/2) max f + (1/2) min f <= (1/2)(max_{v~u} f0(v) + psi max_{v~u} N(v)) + (1/2)(f0(w(u)) + psi N(w(u)))
= S f0(u) + psi[(1/2) max N + (1/2) N(w(u))] <= f0(u) + psi N_new(u).
(The min is bounded by its value at w(u), and f0(w(u)) = min_{v~u} f0(v).)

*Claim: E N_t(u) <= e sqrt(Delta) t.* Let B(t) = sup_u E exp(N_t(u)); this is finite, since N_t is at most the number of rings in [0,t],
a Poisson(nt) variable. At a ring, by Cauchy-Schwarz,
E exp(N_new(u)) <= e E[ max_v e^{N(v)/2} e^{N(w)/2} ] <= e (sum_{v~u} E e^{N(v)})^{1/2} (E e^{N(w)})^{1/2} <= e sqrt(Delta) B(t).
Rings of u after t are independent of the state at t, so (d/dt) E e^{N_t(u)} <= e sqrt(Delta) B(t), hence B(t) <= exp(e sqrt(Delta) t).
Jensen gives the claim.

The mirror image (w'(u) maximizing f0) gives f_t >= f0 - psi N'_t with the same bound on E N'_t. With a, b a maximum and a minimum
of f0, E osc(f_t) >= E f_t(a) - E f_t(b) >= R - 2 e sqrt(Delta) psi t. At t = R/(8 e sqrt(Delta) psi) this is >= 3R/4. As osc(f_t) <= R,
P(osc(f_t) > R/2) >= 1/2, and osc is nonincreasing, so the expected time is >= t/2. Multiply by n. QED

## Proof of Theorem A

### The example and the parameters

G is the tree of depth K in which each vertex of depth < K has m children. |x| is the depth; f0(x) = h(|x|),
h(i) = (1 - cos(pi i/K))/2. Then R = 1, and at every vertex, root and leaves included, S f0 - f0 = (1/2 - f0)(1 - cos(pi/K)). So
psi = (1 - cos(pi/K))/2 <= pi^2/(4K^2).

L = log m, K = ceil(L^2), k = floor(c0 sqrt(L)/(log L)^{3/2}), T = 100 K^2/k, g = 4 log T, B = ceil(10^4 g^2 k), a = 8L, lambda = L/4.
Here g = O(log L) and kB log(2k) = O(c0^2 L), so for small c0 and large L: k B log(2k) <= L/4. Blocks: [jB,(j+1)B), j = 0,1,...; at most
J = T/B + 1 of them meet [0,T].

**Goal:** with probability 1 - O(1/m) over the rings, f_T(x) >= 0.8 for all x. Since f_T <= 1, this gives osc(f_T) <= 1/5 < R/4.

### The game

Fix the rings. Read time backwards. From (y,s), let sigma < s be the last ring of y before s. If there is none, stop with payoff f0(y).
Otherwise toss a fair coin. Heads: move to (c,sigma), where c is any neighbour chosen by us. Tails: move to (w,sigma),
w a neighbour with the smallest value just before sigma. Since the new value at sigma is (1/2)max + (1/2)min >= (1/2) f(c) + (1/2) f(w), induction on the
number of rings gives: **f_s(y) >= E_coins[payoff], for every choice rule of ours.** Nothing is assumed about w: tails may lead to the parent or to any child.

Call the time s - sigma the *wait* of the visit to y. Let Z be the depth of the current vertex. We always answer heads with a child (at a leaf, with the parent).

Phase 1 lasts until Z = i* := ceil(0.97K). Phase 2 is the rest. Show: phase 1 reaches i* before time runs out with
probability >= 0.95; in phase 2 the depth stays >= 0.8K with probability >= 0.95. Then
f_T(x) >= 0.95 * 0.95 * h(0.8K) >= 0.9025 * 0.904 > 0.8.

### The good event for the rings

For a vertex y let X(y) be the sum of (gap - g)^+ over all gaps between rings of y that meet [0,T] (the first gap starts at 0, the last one is not truncated).
- F_j(y): y rings in each of the kB intervals of length 1/k of block j. P(F_j) = (1 - e^{-1/k})^{kB} >= (2k)^{-kB} >= m^{-1/4}.
- G(y): y rings in each grid interval of length g/2 meeting [0,T]. P(G) >= 1 - (2T/g + 1) e^{-g/2} >= 1/2. On G all waits that start at a time s <= T are <= g.
- H(y): for every finite set A of q >= 1 strict descendants of y such that A with y is connected, sum_{h in A} X(h) <= a q.

F_j and G are increasing in the set of rings, so P(F_j and G) >= m^{-1/4}/2 (Harris). H(y) does not involve rings of y.

*P(H(y)) >= 1/2.* The gaps are iid Exp(1) and E e^{(gap-g)^+/2} = 1 + e^{-g}. The number of gaps meeting [0,T] is N+1, N Poisson(T), a stopping
index. The product martingale and Cauchy-Schwarz give E e^{X/4} <= (E (1+e^{-g})^{N+1})^{1/2} <= 2, because T e^{-g} = T^{-3}. So
P(sum_A X > a q) <= (2 e^{-a/4})^q = (2 m^{-2})^q. There are at most (6m)^q sets A with q elements (subtrees of the m-ary tree with q+1 vertices).
The failure probability is at most sum_q (12/m)^q <= 24/m.

The good event E is the intersection of:
- E1: every non-leaf z has, for every block j, a child y with F_j(y), G(y), H(y). The children are independent and each works with probability >= m^{-1/4}/4, so
  P(not E1) <= 2 m^K J exp(-m^{3/4}/4), which tends to 0 faster than any power of m, as K and J are polynomial in log m.
- E2: every non-leaf z has, for every j with j lambda <= T, a child with no ring in [(j-1)lambda,(j+1)lambda) (intersected with time >= 0). One child works with probability
  >= e^{-2 lambda} = m^{-1/2}, so P(not E2) <= 2 m^K (T/lambda+1) exp(-sqrt m).
- E3: for every connected set A containing the root with q vertices, sum_{h in A} X(h) <= a q. As for H, P(not E3) <= 24/m.

So P(not E) = O(1/m). From here the rings are fixed in E, and probability and expectation refer to the coins only.

### Phase 1: reaching depth 0.97K

*Rule.* At heads at time sigma in block j, move to the child given by E1 for block j. Start at a depth less than i* (otherwise phase 1 is empty). The block of a move is the block of the time at which the visit starts.
The stack is the root path of the current vertex. Each of its entries is one of two kinds:
- *chosen*: entered by heads;
- *opposing*: an entry of the root path of the starting vertex, or a child entered by tails. Call each move to a child by tails a *c-move* (tails at the root is always one).

**Counts.** Let N be the number of moves and C the number of c-moves in phase 1. Compare Z with the coin walk (+1 heads, -1 tails): a c-move adds 2, nothing else
differs. So E Z_end - Z_0 = 2 E C and **E C <= K/2**. The mean increment of Z^2 is at least 1 at every move (1 without c-move, 2Z+1 with one), so **E N <= K^2**.

**Waits.** Each visit consumes a different gap of its vertex, because time strictly decreases.

(i) *Chosen entry, visited in the block in which it was entered.* By F_j the wait is at most 2/k unless the visit crosses the start of the block. In that case it is at most g, by G,
and this happens at most once per block. The number of visits is at most N + 1. Expected total: <= 2(K^2+1)/k + gJ.

(ii) *Old chosen entries*, i.e. entered in a block visited before the present one. The wait is <= g. Each visit (except possibly the last of the game) has a toss, and tails, which has
probability 1/2, either pops the entry or is a c-move. So the expected number of such visits is <= 2 E(sum_j P_j + C) + 1, where P_j is the number of old
chosen entries popped during block j. If z0 is the depth on entering block j, then P_j <= z0 - (minimum depth in the block) <= max_r (-S_r), S the coin walk since the entry. If block j has n_j moves,
Doob's inequality gives E P_j <= 2 (E n_j)^{1/2}, and Cauchy-Schwarz gives sum_j E P_j <= 2 (J E N)^{1/2} <= 2 K sqrt(J).
Expected total: <= g (4K sqrt(J) + K + 1).

(iii) *Opposing entries.* By the same argument the expected number of visits is <= 2 E(pops of opposing entries + C) + 1 <= 2(K + 2 E C) + 1 <= 4K + 1. Each wait is at most
g plus the excess of its gap over g. Excesses: group the opposing entries by the nearest chosen entry y that lies nearer to the root on the stack (one group per entry instance of y).
The vertices of one group form, together with y, a connected set of strict descendants of y, and their number is at most the number of c-moves in the group.
By H(y) the excess in the group is at most a times this number. The group with no such entry is a connected set containing the root, of size <= K + 1 + its number of c-moves, and E3 applies.
Expected total: <= g(4K+1) + a(K + 1 + E C) <= g(4K+1) + a(3K/2 + 1).

Sum, divided by T = 100K^2/k:
- 2K^2/(kT) = 0.02;
- gJ/T <= 2g/B = o(1);
- 4gK sqrt(J)/T <= 4 sqrt2 g K/sqrt(BT) = 4 sqrt2 g sqrt(k/(100B)) <= 4 sqrt2/1000 < 0.006;
- 2/(kT) = o(1);
- the rest is O((g + a) k/K) = O(L^{3/2}/L^2) = o(1).

So the expected time used before i* is reached or time runs out is <= 0.05 T. If i* is not reached, all of T is used. By Markov, **P(i* not reached) <= 0.05**.

### Phase 2: staying above 0.8K

*Rule.* At heads at time sigma in [j lambda,(j+1)lambda) at a non-leaf, move to the child of E2. Its wait is >= lambda, or the game ends there. So there are at most
U = T/lambda + 1 heads at non-leaves. Hence the expected number of moves at non-leaves is <= 2U. Visits to leaves are followed by moves to the parent, so they number at most one more than the moves at non-leaves:
the expected number of moves is <= 4U + 1.

Let Y = K - Z. The mean increment of Y^2 is at most 1 at a non-leaf (exactly 1 if tails goes to the parent, less if it goes to a child, as Y >= 1), and it is 1 at a leaf (0 -> 1).
Phase 2 starts with Y <= 0.03K. Stop when Y > 0.2K. Then
P(Y exceeds 0.2K) <= ((0.03K)^2 + 4U + 1)/(0.2K)^2 = 0.0225 + O(1/(k lambda)) <= 0.05 for large m, as U/K^2 = O(1/(k lambda)).
This proves the goal on E.

### Expectation

Let tau be the continuous time at which the level 1/4 is reached. On E we have tau <= T, so {tau > T} is contained in the complement of E, and {tau > T} depends only on the rings in [0,T].
By [2, Theorem 1.3(a)], quoted as (10) in [1], applied to the profile rescaled to [-1,1] (level 1/4 becomes 1/2), the expected time from any profile is at most (log n + 1)(2K+1)^2 log 8.
The Markov property at T gives

  E (tau - T)^+ <= P(tau > T) (log n + 1)(2K+1)^2 log 8 = O(polylog(m)/m).

Therefore E tau_inf(1/4; f0) <= n (100K^2/k + O(polylog(m)/m)), and with psi <= pi^2/(4K^2), R = 1,

  E tau_inf psi/(nR) <= 25 pi^2/k + O(polylog(m)/m) <= 250/k.  QED

## Proof of Corollary A'

Fix c > 0 and take G, f0 from Theorem A with E tau_inf(1/4; f0) psi_inf/n < c/2 (R = 1).

(1) m_p(y) is continuous in (p,y) on [2,infinity] x R^d: for fixed y the unique minimizer of ||y - x||_p converges to the unique minimizer of the limit norm, and all m_p are 1-Lipschitz in y.
So psi_p -> psi_inf, and for each fixed update sequence f_t^{(p)} -> f_t^{(inf)}. There are finitely many sequences of length M, so for p >= p(M),
min(tau_p(1/2), M) <= tau_inf(1/4).

(2) *Tails, uniformly in p in [2,infinity].* Let min f = 0, max f = 1, and r a vertex with f(r) = 0. Update all other vertices once in breadth-first order from r. Each then has a neighbour (its parent) with value < 1 when it is
updated, so its new value is < 1. In the end osc < 1. The minimum over r of the resulting oscillation is continuous in (p,f) on a compact set and < 1 everywhere, hence <= 1 - eta. So in any n - 1 updates the oscillation shrinks by the factor
1 - eta with probability >= n^{-(n-1)}, whatever the past. Thus E (tau_p(1/2) - M)^+ -> 0 as M -> infinity, uniformly in p.

So limsup_{p->inf} E tau_p(1/2; f0) psi_p/n <= E tau_inf(1/4; f0) psi_inf/n < c/2, and (105) with constant c fails for all large p. QED
