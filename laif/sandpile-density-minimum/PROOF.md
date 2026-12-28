# The abelian sandpile has the smallest stationary density among p-topplings
Marks: PROVED = complete proof in this file (standard facts are cited), CONJECTURED, NUMERICAL = exact or floating computation only.

## 1. Model and main results
G is a finite connected multigraph on V + {s}, no loops, s = sink, n = |V|. Edges are counted with multiplicity; several sink edges are allowed.
d_v = degree of v (sink edges included), s_v = number of sink edges at v, m = number of edges.
Lap = Laplacian restricted to V, g = Lap^(-1) (symmetric, entries >= 0), R_e = effective resistance of the edge e, S_v = sum of R_e over the edges at v.
For the edge e = vu put w_e = delta_u - delta_v, with delta_s = 0. Then R_e = w_e^T g w_e, and the sum of w_e over the edges at v is -Lap delta_v.

**Toppling law.** v is unstable when h_v >= d_v. A toppling at v draws a fresh random set B of edges at v and sends one particle along each e in B. Assumption (T): there are p_v in (0,1] and one theta in [0,1] with
P(e in B) = p_v for every edge e at v, and P(e, f in B) = theta p_v for all e != f at v.
- Independent p-topplings: p_v = p, theta = p. The abelian sandpile: p_v = theta = 1.
- Independent p-topplings conditioned to be non-empty have the same final states (empty topplings do nothing), again theta = p. For p = 1/2 this is the "uniform toppling" of arXiv 2603.16304.
- A uniform k-subset of the edges, G regular of degree d: p_v = k/d, theta = (k-1)/(d-1).

The chain adds a particle at a random vertex (every vertex has positive probability) and stabilises. mu = stationary law, rho = E_mu|eta|/n.
Deficit: def = E_mu sum_v (d_v - 1 - eta_v) = 2m - |s-edges| - n - n rho >= 0. Quantities of the abelian sandpile carry the index 1. rho(p), def(p): independent p-topplings.

**Theorem 1 (PROVED).** Under (T), def <= theta def_1. In particular, for all 0 < p <= 1

    rho(p) - rho(1) >= (1-p) (rho_max - rho(1)),   rho_max = (1/n) sum_v (d_v - 1).

**Corollary 2 (PROVED; Conjecture 5.2 of 2603.16304).** If G (sink included) is not a tree, then rho(p) > rho(1) for all 0 < p < 1. If G is a tree, then rho(p) = rho_max for all 0 < p <= 1.
So the conjectured inequality holds for every graph that is not a tree; on trees the density is constant (for trees this also follows from arXiv 1209.2038, Proposition 3.5: only the full state is recurrent). The same remark applies to the strict monotonicity in Conjecture 5.1. The value p = 0, which the paper includes, is left out here: nothing ever moves then and no stationary law exists.

**Theorem 3 (PROVED).** Under (T), for every vertex v: E_mu(d_v - 1 - eta_v) = (theta/2) sum_{e at v} (1 - R_e) - (Lap E)_v, with the vector E >= 0 of Section 3.
**Theorem 4 (PROVED).** If G minus the sink is a forest (no multiple edges inside V, any sink edges), then E = 0 and
E_mu(d_v - 1 - eta_v) = (theta/2) sum_{e at v} (1 - R_e). For independent p-topplings (theta = p) rho is therefore affine in p, and strictly decreasing unless G is a tree. If G minus the sink is not a forest and P(B = all edges at v) > 0 for every v, then E is not 0.

## 2. Standard facts
(a) *Termination.* If infinitely many topplings happen, some vertex topples infinitely often; since p_v > 0 it a.s. sends infinitely many particles along each of its edges; the total is bounded, so its neighbours topple infinitely often, and by connectedness the sink receives infinitely many particles, a contradiction.
Heights stay >= 0 and the total never grows, so the state space of a stabilisation (with a fixed order rule of finite memory) is finite and the number of topplings has an exponential tail. All sums below are integrable.
(b) *Abelian property.* Give v an i.i.d. stack of sets B_{v,1}, B_{v,2}, ...; its j-th toppling uses B_{v,j}. The usual argument for deterministic stacks gives: the number of topplings at each vertex and the final state do not depend on the legal order; no legal sequence is longer, at any vertex, than the full stabilisation; topplings increase with the initial state.
Instructions not used by a stabilisation are i.i.d. and independent of the past. Hence the operators A_x (add at x, stabilise) commute.
(c) *Stationary law.* From every stable state the full state (d_v - 1)_v is reached by additions without topplings. So the averaged operator has exactly one invariant law mu. A_x mu is invariant too, since A_x commutes with it; hence **A_x mu = mu for every x**, and mu does not depend on the law of the additions.
(d) (a) to (c) hold as well when V is not connected but every component is joined to the sink.
(e) *Number of topplings.* Start from mu, add at x, let N_v be the number of topplings at v. The function h -> (g h)_y changes in mean by -p_v 1[y = v] at a toppling of v. By stationarity 0 = g(y,x) - p_y E N_y, so **E N_v = g(x,v)/p_v**.

## 3. The quadratic identity (proof of Theorem 3)
For x in V let E_x = E [ sum over the topplings of p_v (h_v - d_v) ], where the start is mu plus a particle at x, v is the toppled vertex and h_v its height **just before** the toppling (all particles present are counted). E_x >= 0.
Let c = sum_{e in B} w_e be the change at a toppling of v. Then E c = -p_v Lap delta_v, so E (g h)^T c = -p_v h_v. By (T), writing the sum over all pairs (e,f) and correcting the diagonal,

    E c^T g c = theta p_v (Lap delta_v)^T g (Lap delta_v) + (p_v - theta p_v) sum_{e at v} R_e = p_v [ theta d_v + (1-theta) S_v ].

So f(h) = h^T g h changes in mean by p_v [ -2 h_v + theta d_v + (1-theta) S_v ]. The addition changes f by 2 (g eta)_x + g(x,x). Stationarity of f under A_x and fact (e) give

    2 E_mu (g eta)_x + g(x,x) = sum_v g(x,v) [ 2 d_v - theta d_v - (1-theta) S_v ] + 2 E_x .            (1)

This holds for every legal order rule (which may depend on the past and on independent extra randomness, but not on instructions that are not used yet; the numbers of topplings do not depend on it by (b), so everything stays integrable), so **E_x does not depend on the order**. Apply Lap to (1), as a vector in x. With r_x = g(x,x),
S_v = sum_{e = vu} (g(v,v) + g(u,u) - 2 g(u,v)) = d_v r_v + sum_u r_u - 2 (d_v r_v - 1) = 2 - (Lap r)_v (terms with u = s are 0; used: (Lap g)(v,v) = 1). Hence

    2 E_mu eta_v = 2 d_v - theta d_v - (1-theta) S_v - 2 + S_v + 2 (Lap E)_v = 2 (d_v - 1) - theta (d_v - S_v) + 2 (Lap E)_v .

This is Theorem 3. Summing over v, with sum_v (Lap E)_v = sum_x s_x E_x and C := sum_v (d_v - S_v) = sum_v sum_{e at v} (1 - R_e) >= 0:

    def = theta C/2 - sum_x s_x E_x .                                                                 (2)

*Remark (first bound).* Already E >= 0 gives def(p) <= p C/2, hence rho(p) > rho(1) for p < p* = 2 def_1 / C. Theorem 1 replaces C/2 by def_1.

## 4. Forests (proof of Theorem 4)
Let G minus s be a forest, k_v = h_v - (d_v - 1). Claim: starting from a stable state plus one particle, at all times

    sum_{v in S} k_v <= 1 for every connected S in V.                                                  (3)

At the start all k_v <= 0 except that one of them is raised by 1. Let v topple; by (3) for S = {v}, k_v = 1, so h_v = d_v. Let S be connected.
If v is in S, the sum over S does not grow. If v is not in S, then S contains at most one neighbour u of v, joined by a single edge (forest).
If there is none, nothing changes. If there is one, S + {v} is connected, so the old sum over S is <= 1 - k_v = 0 and the new one is <= 1. This proves (3).
So h_v = d_v at every toppling and E = 0. Theorem 3 gives the formula, (2) gives def = theta C/2. C = 0 means R_e = 1 for all edges, that is, all edges are bridges and G is a tree.

Converse. Let G minus s contain a cycle (a double edge is a cycle of length 2). All sets B are full with positive probability; use only such topplings. Start from the full state (positive mu-mass by fact (c)) plus a particle at a vertex x of a shortest cycle x, u_1, ..., u_r.
Length 2: the toppling of x gives u_1 at least 2 particles, so h = d + 1 or more there. Length >= 3: topple x, then u_1, ..., u_{r-1} in turn; each has received at least one particle and is legal. Then u_r has received one from x and one from u_{r-1}, so its height is at least d + 1; topple it. So E_x > 0. QED

**Example (interval, PROVED).** V = {1..n}, both ends joined to the sink. All R_e = n/(n+1), so E_mu(1 - eta_v) = p/(n+1). For 0 < p < 1 the recurrent states do not depend on p (same possible transitions) and are the full state and the states with one hole (arXiv 1209.2038, Theorem 3.2: the holes sum to at most (number of edges) - n = 1; classical for p = 1).
So each one-hole state has probability p/(n+1) and the full state 1 - np/(n+1). At p = 1/2 this is Theorem 1.1 of 2603.16304.

## 5. Removing a vertex
Fix a in V and I = V - {a}. The sandpile on I has the same thresholds and toppling laws, and a becomes part of the sink. g_I, mu^I, E^I are its Green function, stationary law and excess vector; A^I_w its operators. (I may be disconnected; fact (d).)
**Order O_a:** topple vertices of I as long as one is unstable; topple a only when I is stable. This is a legal order in G.

**Lemma 5 (PROVED).** Start from mu plus a particle at a and use O_a. For every function phi on stable states of I,
E [ sum over the topplings of a of phi(state of I just before) ] = (g(a,a)/p_a) mu^I(phi).

Proof. Let m_x(phi) be this expectation when the particle is added at x instead of a. Let w be in I. Start from eta ~ mu plus one particle at a **and** one at w and run O_a; let R(phi) be the expected sum. We compute R twice.
(i) Q-reading. First run O_a from eta + delta_w, storing the particle at a unused, until the rule stops; then release it and go on. The state of I never depends on the height at a, and the topplings of a made in the first phase are legal with the extra particle too. So this is the O_a run from eta + delta_a + delta_w. The state after the first phase has law mu. Hence R(phi) = m_w(phi) + m_a(phi).
(ii) P-reading. Compare with the run P from eta + delta_a on the same stacks, with N_1 topplings of a. Let I_j and I'_j be the states of I just before the j-th toppling of a in P and in the run with w.
In both runs I receives the same particles from a up to that time, plus the one at w in the second run. By the abelian property on I, I'_j is I_j plus a particle at w, stabilised with instructions not used in P so far.
Topplings in I only increase, so a has received at least as many particles as in P and has sent out the same number: its first N_1 topplings are legal in the second run as well. The event {N_1 >= j} is decided by used instructions, so given the past of P, I'_j has law A^I_w(I_j, .).
These N_1 topplings contribute m_a(A^I_w phi). The state after them, with I stabilised, is the final state of P (law mu) plus a particle at w, with I stabilised by fresh instructions. The rest contributes m_w(phi). Hence R(phi) = m_a(A^I_w phi) + m_w(phi).
All terms are finite, so m_a(A^I_w phi) = m_a(phi) for every w in I. By uniqueness in fact (c) for I, m_a is a multiple of mu^I; its mass is E N_a = g(a,a)/p_a. QED

**Proposition 6 (PROVED).** Let e_1, ..., e_r be the edges from a to I (with multiplicity), u_i the end of e_i in I. Then

    E_a = g(a,a) [ sum_i E^I_{u_i} + theta sum_{i<j} g_I(u_i, u_j) ] + V_a,                              (4)

where V_a = E sum over the topplings of a of p_a (h_a - d_a) >= 0 under order O_a, starting from mu plus a particle at a.

Proof. By Section 3 we may use O_a. The topplings of a give V_a. Consider one toppling of a with set B. The state of I before it is stable, and B is independent of it.
Process the particles sent into I one after the other: for i = 1, ..., r with e_i in B (stage i), stabilise I ignoring the particles of the later edges e_j in B, which wait at u_j. A toppling that is legal when waiting particles are ignored is legal, so this is an order of type O_a.
At a toppling of w in stage i the true height is the height without waiting particles plus the number of j > i with e_j in B and u_j = w.
By Lemma 5 (the total count over the topplings of a) the state of I before is distributed as mu^I with total mass g(a,a)/p_a. Given B, it stays mu^I at the start of each stage, since A^I_u mu^I = mu^I. So one toppling of a gives on average, under mu^I,
 - from the heights without waiting particles: sum_i P(e_i in B) E^I_{u_i} = p_a sum_i E^I_{u_i};
 - from the waiting particles: sum_{i<j} P(e_i, e_j in B) p_{u_j} g_I(u_i, u_j)/p_{u_j} = theta p_a sum_{i<j} g_I(u_i, u_j), by fact (e) in I.
Multiply by g(a,a)/p_a. QED

**Lemma 7 (PROVED; waves).** For the abelian sandpile V_a = 0.
Proof. Suppose I is stable and h_a = d_a. Topple a and stabilise I. No w in I topples twice: at the first second toppling, of w say, each neighbour of w (a included) has toppled at most once since, so the height of w is at most its old height <= d_w - 1, a contradiction.
So a, now empty, receives at most one particle per edge and its new height is <= d_a, while I is stable again. By induction h_a = d_a at every toppling of a under O_a. QED

## 6. Proof of Theorem 1 and Corollary 2
**Claim.** E_x >= theta E_{1,x} for every graph as in Section 1 (V possibly disconnected as in (d)) and every x in V.
Induction on |V|. For |V| = 1 take I empty: (4) reads E_a = V_a >= 0 and E_{1,a} = 0.
Step: apply (4) with a = x to both models on G. The Green functions g and g_I are the same in both. Using V_a >= 0, the induction hypothesis on I and Lemma 7,

    E_a >= g(a,a) [ sum_i theta E^I_{1,u_i} + theta sum_{i<j} g_I(u_i,u_j) ] = theta E_{1,a}.

By (2): def = theta C/2 - sum_x s_x E_x <= theta ( C/2 - sum_x s_x E_{1,x} ) = theta def_1. This is Theorem 1; the second form is n(rho_max - rho) = def with theta = p. QED

Corollary 2: rho(p) - rho(1) >= (1-p) def_1/n. def_1 = 0 exactly when the full state is the only recurrent state of the abelian sandpile. The number of recurrent states is the number of spanning trees of G (a classical fact), and this is 1 exactly when G is a tree.
If G is a tree, Theorem 1 gives def(p) <= p def_1 = 0, so rho(p) = rho_max. QED

## 7. Consequences
1. **Boxes in Z^d, d >= 2 (PROVED, given the cited density).** Let zeta_d be the limit density of the abelian sandpile on boxes with wired boundary. Then liminf rho_box(p) >= 2d-1 - p (2d-1 - zeta_d) > zeta_d for 0 < p < 1, a gap uniform in the size of the box.
   zeta_d = d + (xi_d - 1)/2 with the looping constant xi_d (arXiv 1106.2226); xi_2 = 5/4, zeta_2 = 17/8 (arXiv 1106.5453, there 25/8 with heights 1 to 4).
   Here zeta_d < 2d-1 is used. For d = 2 this is 17/8 < 3. For every d >= 2: let v be a site whose surrounding 3^d cube lies in the box (all but a vanishing share of the sites). The abelian recurrent states with eta_v = 0 are in bijection with the spanning trees in which v is a leaf on one prescribed edge.
   The cube without v is connected, so every spanning tree can be turned into such a tree by changing edges inside the cube only, and at most 2^(number of edges in the cube) trees have the same image. Hence P(eta_v = 0) >= c_d > 0, uniformly in the box, and zeta_d <= (2d-1)(1 - c_d).
   For d = 1 the statement is different: there zeta_1 = 1 = 2d-1 and the gap is (1-p)/(n+1).
   For d = 2: liminf rho_box(p) >= **3 - 7p/8**, and the expected fraction of sites of height <= 2 is at most 7p/8 + o(1).
2. **Intervals, wired trees, stars:** exact one-point means for every p (Theorem 4).
3. **Other rules:** on a d-regular graph with uniform k-subsets, def <= ((k-1)/(d-1)) def_1; for k = 1 the stationary state is full.
4. By iterating (4) with V_a = 0 and theta = 1, the excess vector E_1 of the abelian sandpile is a finite sum of products, with non-negative terms, of Green functions of the graphs with vertices removed. The density then follows from (2), where E_1 enters together with a term of the other sign.

## 8. Conjecture 5.1 (monotonicity): what is still open
**Proposition 8 (PROVED).** If, for every graph and every a, p -> V_a(p)/p is nonincreasing on (0,1] (independent p-topplings), then def(p)/p is nondecreasing. Moreover def is then strictly increasing when G is not a tree, that is, Conjecture 5.1 holds for G not a tree.
Proof. Divide (4) by p = theta: E_a/p = g(a,a)[ sum_i E^I_{u_i}/p + sum_{i<j} g_I(u_i,u_j) ] + V_a/p. By induction E_x/p is nonincreasing, and def/p = C/2 - sum_x s_x E_x/p. Also def(p)/p > 0 for p > 0 when G is not a tree:
the full toppling has probability p^{d_v} > 0, so all abelian recurrent states have positive mass, and there are at least two. QED
**CONJECTURED:** V_a(p)/p = E sum over topplings of a of (h_a - d_a) is nonincreasing. NUMERICAL: true in exact arithmetic for 47754 random cases (n <= 3, repeats possible, p = 1/5, ..., 1).
Lemma 7 is the case "p against 1"; for p < p' < 1 neither side vanishes and a comparison of two queues at a, fed by I, is missing.
**A tempting stronger statement is false (exact computation).** With one probability per vertex the density is not monotone in each of them: V = {0,1}, five edges 01, one sink edge at 0, p_1 = 9/10. The deficit is 1.48884... at p_0 = 9/10 and 1.45998... at p_0 = 1. So a proof of 5.1 cannot change the vertices one at a time.

## 9. Checks (sim/, exact fractions)
The proofs do not use a computer. All asserts of the following programs passed.
- verify_exact.py, ten graphs: Theorem 3, order and addition independence, Theorem 4 with converse, the example of Section 8.
- verify_recursion.py, 16138 random cases with n <= 4 (repeats possible): Lemma 5 (two states per case), (4), Lemma 7, E_x >= p E_{1,x}, Theorem 1.
- verify_subset_laws.py: Theorem 1 for k-subset laws on four regular graphs; monotonicity of V_a/p in 47754 random cases.
- check.py, written separately from the definition: all 151 connected multigraphs with at most 3 vertices besides the sink and multiplicities at most 2, up to relabelling, p = 1/4, 1/2, 3/4, 1: Theorems 1, 3, 4, Corollary 2, E_x >= p E_{1,x}, and def(p)/p nondecreasing on these values (observed only).
Theorem 1 with different p_v and a common theta was not tested by a program; the proof covers it.
