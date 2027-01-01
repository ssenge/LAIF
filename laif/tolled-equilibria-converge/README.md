# Queues in tolled traffic equilibria settle down

Posted 2026-12-27.

## Result

| Setting | Previous best bound | Our bound | Status |
|---|---|---|---|
| Traffic with point queues (Vickrey), any network with one origin and one destination, constant tolls, constant inflow u0, start with an empty network; every vehicle minimizes travel time plus tolls, given what all others do. ν_C is the capacity of a minimum cut | For u0 < ν_C the queues stay bounded [1, Theorem 5.1] and their distance to the set Q* of optimal dual queue vectors tends to 0 [1, Theorem 5.5]; they converge if Q* is a single point; a state without change need not be reached in finite time [1, Theorem B.1], and for u0 ≥ ν_C also not [2], as stated in [1]. Without tolls it is reached in finite time for every u0 ≤ ν_C [3]. Asked in [1, Section 6]: do they always converge, or can they drift along Q*, and what happens for u0 = ν_C? | For every u0 ≤ ν_C the queues stay bounded (Theorem A), and all queues and all delays converge to one fixed vector in Q*, whatever the dimension of Q* (Theorem B). There is no drift | Proof.paper, given the lemmas of [1] named below |

In words: if the network can carry the inflow at all, equilibrium traffic with fixed tolls always calms down. Each queue tends to a fixed length, also when many different
sets of queue lengths would be stable. The vehicles may keep switching between routes of equal cost; only queues and delays converge.

## Model

The model is that of [1, Section 2]. A finite directed graph has a source s and a sink t. Each arc e has a free-flow time τ_e > 0, a capacity ν_e > 0 and a toll p_e in {0, 1, 2, ...}, in units of time.
From time 0 on, traffic enters at s at the constant rate u0 > 0, into an empty network. If traffic enters arc e at a rate above ν_e, it waits in a point queue at the arc. A tolled dynamic equilibrium [1, Definition 2.1] is a feasible flow in which every particle uses only paths of
least cost, travel time plus tolls. Time is measured at the sink: r_v(φ) is the latest time at which a particle can leave v and reach t at cost φ, that is, with arrival time plus remaining tolls equal to φ, and q_e(φ) is the queue delay on e = vw seen at that time.
Every node reaches t (others are deleted), and arcs that leave t are deleted, since they carry no flow. ν_C is the least capacity of an s-t cut. (P) is the static flow problem of least cost (time plus tolls) for the value u0, (D) its dual, and Q* the set of queue vectors q that belong to optimal solutions (d, q) of (D).

**Theorem A (bounded queues).** *Let u0 ≤ ν_C. In every tolled dynamic equilibrium all queues q_e and all d_v(φ) := φ − r_v(φ) are bounded.*

**Theorem B (convergence).** *Let u0 ≤ ν_C. In every tolled dynamic equilibrium q(φ) converges, as φ → ∞, to one vector q^∞ in Q\*, and d(φ) converges to one d^∞ with (d^∞, q^∞) optimal for (D).*

**Idea.** Flow conservation gives a linear balance between three things: the movement of the delays d, the flow that is under way within the toll windows (amounts b_K), and the amounts m_e by which arcs miss their limits. Tested with the movement itself, its quadratic form is
½ Σ ν_e (k_v − k_w)² + ½ u0 k_s², which is positive. On the other side, a part of the network can only move down while its window flow is at its minimum, and only up while it is at its maximum (Lemma 6), and an arc misses its limit only when its queue or slack is zero. So in the limit all products vanish, the form is zero, and nothing moves.

## Facts from [1]

C denotes constants that depend on the network, on u0 and possibly on the equilibrium under consideration, but never on time or on the index n of a sequence. All statements for derivatives are a.e. φ\_0 := c̃\_s(0), the value at which the first particle that leaves s at time 0 reaches t.
The source states its Sections 4 and 5 for u0 < ν\_C; the facts below are what the proofs there give, with the place where the inequality enters.
- (F1) Lemma 3.3: c ≤ r'\_v ≤ C with c > 0. So |d'\_v| ≤ C. d\_v ≥ 0 and d\_t = 0.
- (F2) Lemma 3.9(a), which is A.11(c), and A.11(b) for the arcs with σ\_e > 0: with σ\_e(φ) := [r\_v(φ)+τ\_e-r\_w(φ-p\_e)]^+ we have, for e = vw,
  q\_e(φ) - σ\_e(φ) = d\_v(φ) - d\_w(φ-p\_e) - τ\_e - p\_e,  q\_e σ\_e = 0.                                   (1)
  Lemma 3.7, Cor. 3.8: 0 ≤ x'\_e(φ) ≤ ν\_e r'\_w(φ-p\_e); x'\_e = 0 if σ\_e > 0; x'\_e = ν\_e r'\_w(φ-p\_e) if q\_e > 0.
- (F3) Cor. 3.5: sum\_{out v} x'\_e(φ) - sum\_{in v} x'\_e(φ+p\_e) = u0 r'\_s(φ) 1\_{v=s} for v ≠ t, φ ≥ φ\_0.
- (F4) Φ\_D(φ) := u0 d\_s - sum ν\_e [d\_v(φ)-d\_w(φ)-τ\_e-p\_e]^+ ≥ -C for φ ≥ φ\_0.
  This is in the proof of Thm 5.1: Φ\_D = Ψ + B - (Φ-Φ\_D), Ψ non-decreasing (Thm 4.1), B ≥ -C (Lemma C.2), Φ-Φ\_D ≤ C (Lemma C.1).
  Ψ(φ\_0) ≥ -C, since all quantities at φ\_0 are bounded. None of these uses the strict inequality u0 < ν\_C.
- (F5) Cor. 4.5: the integral of Ψ' over [φ\_0,∞) is finite. It needs Ψ bounded above (Thm 4.3), which needs only that (P) is feasible, u0 ≤ ν\_C.
- (F6) If queues are bounded: Lemma 5.2 and Thm 5.4: every φ\_n → ∞ has a subsequence with q(φ\_n) → q̄, d(φ\_n) → d̄,
  (d̄,q̄) optimal for (D). The proofs use u0 < ν\_C only through the bound U of Thm 5.1 (and feasibility of (P), which they produce).
  So after Theorem A they hold for u0 ≤ ν\_C. (The convergence of d is (16) in [1].)

**Lemma 1.** d'\_v is in L^2([φ\_0+C,∞)) for every v.
Proof. By Cor. 4.2 and (F5) the integral of sum\_e x'\_e g(γ\_e) is finite, γ\_e = r'\_v(φ)/r'\_w(φ-p\_e) in a fixed compact subset of (0,∞), where
g(z) ≥ c(z-1)^2. If q\_e > 0 then x'\_e ≥ ν\_e c. Hence q'\_e = r'\_w(φ-p\_e)-r'\_v(φ) on {q\_e>0} is square integrable; q'\_e = 0 a.e. on {q\_e=0}.
For every φ some arc e = vw is active, r\_v(φ) = r\_w(φ-p\_e)-τ\_e-q\_e(φ). On the closed set where a fixed arc e is active, almost every point is an
accumulation point, so r'\_v(φ) = r'\_w(φ-p\_e) - q'\_e(φ) a.e. there. Iterating along active arcs (a simple path to t, where r'\_t = 1) gives
|d'\_v(φ)| ≤ sum\_e sum\_π |q'\_e(φ-π)|, π in a finite set of toll sums. ∎

So ω(φ) := integral of sum\_v |d'\_v| over [φ-L,φ+L] → 0 for each fixed L.
(Lemma 1 does not need bounded queues.) "Shifts" below are numbers from one finite set that depends only on the network.

## The bookkeeping identity

Data: a partition E = A+ ∪ A0 ∪ G and a static s-t flow y of value u0, 0 ≤ y ≤ ν, with y\_e = ν\_e on A+, y\_e = 0 on A0. Let
L := {k in R^V : k\_t = 0, k\_v = k\_w for every vw in G}. Components K are the components of the undirected graph (V,G); k in L is constant on each K,
written k\_K. Let K\_t be the component of t (k = 0 there). Put
- m'\_e := ν\_e r'\_w(φ-p\_e) - x'\_e(φ) on A+, m'\_e := x'\_e(φ) on A0. So m\_e is non-decreasing, m'\_e ≤ C, and m'\_e > 0 only when
  q\_e(φ) = 0 (on A+), σ\_e(φ) = 0 (on A0).
- s\_e = +1 on A+, -1 on A0; ζ\_e(k) := s\_e (k\_v - k\_w).
- D\_v(φ) := sum\_{out v, G} x'\_e(φ) - sum\_{in v, G} x'\_e(φ+p\_e); D°\_v := the same for the static y.
- b\_K(φ) := sum\_{e in G inside K} ∫\_φ^{φ+p\_e} x'\_e, 0 ≤ b\_K ≤ C. Then b'\_K = - sum\_{v in K} D\_v for K ≠ K\_t, and sum\_{v in K} D°\_v = 0.

Insert r' = 1-d' into (F3), use x'\_e(φ+p\_e) = ν\_e r'\_v(φ) - m'\_e(φ+p\_e) for in-arcs e = uv in A+, and subtract the equation for y:

D\_v(φ) - D°\_v = sum\_{out,A+} ν\_e d'\_w(φ-p\_e) - sum\_{in,A+} ν\_e d'\_v(φ) - u0 d'\_s(φ) 1\_{v=s}
                  + sum\_out s\_e m'\_e(φ) - sum\_in s\_e m'\_e(φ+p\_e).                                                    (2)

Multiply by k\_v, k in L, sum over v ≠ t and integrate over [α,β]. With Δf = f(β)-f(α) and

A(k,D) := sum\_{vw in A+} ν\_e D\_w (k\_w - k\_v) + u0 k\_s D\_s

we get

A(k, Δd) = sum\_K k\_K Δb\_K + sum\_e s\_e ( k\_v Δm\_e(.) - k\_w Δm\_e(.+p\_e) ) + R,  |R| ≤ C|k|(ω(α)+ω(β)).   (3)

(R comes from replacing d\_w(φ-p\_e) by d\_w(φ).) Since |m\_e(φ+p\_e)-m\_e(φ)| ≤ C, also
A(k, Δd) = sum\_K k\_K Δb\_K + sum\_e ζ\_e(k) Δm\_e + O(|k|).                                                 (3')

**Lemma 2.** For k in L: A(k,k) = (1/2) sum\_{vw in A+} ν\_e (k\_v-k\_w)^2 + (1/2) u0 k\_s^2.
Proof. k\_w(k\_w-k\_v) = (k\_w-k\_v)^2/2 + (k\_w^2-k\_v^2)/2. As y is an s-t flow and k\_t = 0, sum\_e y\_e (k\_v^2-k\_w^2) = u0 k\_s^2; arcs of G contribute 0 (k in L),
arcs of A0 contribute 0 (y = 0), arcs of A+ have y = ν. So sum\_{A+} ν\_e(k\_w^2-k\_v^2)/2 = -u0 k\_s^2/2. ∎

Call v non-idle if t is reachable from v by arcs of A+ ∪ G, else idle. L\_1 := {k in L : k = 0 on idle nodes}.

**Lemma 3.** (i) If A(k,k) = 0, k in L, then k = 0 on all non-idle nodes. In particular A is positive definite on L\_1.
(ii) s is non-idle and both ends of an A+ arc are non-idle, provided no feasible static flow vanishes on an arc of A+ or is positive on an arc of A0.
Then A(k,.) does not see the values at idle nodes, and every arc that leaves an idle node is in G ∪ A0.
Proof. (i) k\_v = k\_w on A+ and on G, follow the path to t. (ii) Remove cycles from y; the result y' is feasible, so y'\_e > 0 on A+ by the proviso. A+ arcs and s lie on a path
of the decomposition of y'; its arcs have y' > 0, so they are not in A0. If an idle node had an out-arc in A+, it would be the tail of an A+ arc. ∎
(In the proof of Theorem B the proviso is needed for optimal flows only: there y is optimal, hence acyclic because costs are positive, and no cycle removal is needed.)

## Proof of Theorem A

C\* := {k in R^V : k\_t = 0, u0 k\_s - sum\_e ν\_e [k\_v-k\_w]^+ ≥ 0}. This is a convex cone. For a feasible static flow y and k in C\*,
u0 k\_s = sum y\_e (k\_v-k\_w) ≤ sum ν\_e [k\_v-k\_w]^+ ≤ u0 k\_s, so equality holds and
k\_v > k\_w implies y\_e = ν\_e, k\_v < k\_w implies y\_e = 0, for every feasible y.                                            (4)
A+ := {e : k\_v > k\_w for some k in C\*}, A0 := {e : k\_v < k\_w for some k in C\*}, G := the rest. By (4) A+ and A0 are disjoint and the bookkeeping applies with any
feasible y (one exists, u0 ≤ ν\_C); the proviso of Lemma 3(ii) holds. C\* is contained in L, ζ\_e ≥ 0 on C\*, and the sum k\* of finitely many witnesses is in C\* with
ζ\_e(k\*) > 0 on A+ ∪ A0.

Suppose d is unbounded. Let R\_n → ∞ and φ\_n := the first time with max\_v d\_v = R\_n. On J\_n := [φ\_0,φ\_n] we have 0 ≤ d/R\_n ≤ 1 (+o(1)), and by (F4) and compactness
(every limit k of d/R\_n satisfies u0 k\_s ≥ sum ν\_e[k\_v-k\_w]^+), dist(d(φ)/R\_n, C\*) → 0 uniformly on J\_n.
Normalize m\_e(φ\_0) = 0. Bound on m: (3') with k = k\*, α = φ\_0: sum\_e ζ\_e(k\*) Δm\_e ≤ C(1+max|d|) ≤ C R\_n. So M := sum\_e m\_e ≤ C R\_n on J\_n.
Parametrize by S := M/R\_n in [0,S\_n], S\_n ≤ C. The functions m\_e/R\_n are 1-Lipschitz in S. For idle v: the Bellman equation d\_v(φ) = min\_{e=vw}(d\_w(φ-p\_e)+τ\_e+p\_e+q\_e(φ)),
the fact that all arcs leaving idle nodes are in G ∪ A0 (Lemma 3), and q\_e/R\_n → 0 on G ∪ A0 (as [k\_v-k\_w]^+ = 0 there on C\*) give
d\_v/R\_n = min over the non-idle nodes w reachable from v through idle nodes of d\_w/R\_n, + o(1).                              (min)
(A minimizing path ends at a non-idle node because t is non-idle.) So for two times φ, φ' in J\_n and Δ := (d(φ)-d(φ'))/R\_n we have |Δ\_idle| ≤ |Δ\_nonidle| + o(1) in the max norm.
For the non-idle nodes: Δis within o(1) of some k in L. (3') with this k, divided by R\_n, gives
A(k,k) = sum ζ\_e(k)(m\_e(φ)-m\_e(φ'))/R\_n + o(1) ≤ C|k| |S(φ)-S(φ')| + o(1). By Lemmas 2 and 3(i) the form A(k,k) on L is ≥ c|k\_nonidle|^2 (it is a non-negative quadratic form
with kernel {k : k\_nonidle = 0}), and |k| ≤ C|k\_nonidle|+o(1). Hence |k\_nonidle|^2 ≤ C|k\_nonidle||S-S'|+o(1), so |Δ| ≤ C|S(φ)-S(φ')| + o(1), uniformly on J\_n.
For each S choose one φ in J\_n with this parameter; since the estimate holds up to o(1), also between two times with the same S, the Arzela-Ascoli argument for moduli of continuity with a vanishing error applies. Along a subsequence we get Lipschitz limits d(S) in C\*, m\_e(S), S in [0,S\_oo], with d(0) = 0 (as d(φ\_0)/R\_n → 0) and max\_v d\_v(S\_oo) = 1. (If S\_oo = 0 this is already a contradiction.)
The limit of (3') is A(k, d(S)-d(S')) = sum\_e ζ\_e(k)(m\_e(S)-m\_e(S')) for k in L. At a.e. S take k = d-dot(S) in L:
  A(d-dot,d-dot) = sum\_e m-dot\_e z-dot\_e,  z\_e(S) := ζ\_e(d(S)) ≥ 0.
If m-dot\_e(S) > 0, then there are times φ, with parameters tending to S, with m'\_e(φ) > 0. For e in A+ then q\_e(φ) = 0, so d\_v(φ) ≤ d\_w(φ-p\_e)+τ\_e+p\_e; for e in A0 σ\_e(φ) = 0,
so d\_v(φ) ≥ d\_w(φ-p\_e)+τ\_e+p\_e. Divided by R\_n: z\_e(S) ≤ 0, so z\_e(S) = 0 is a minimum of z\_e ≥ 0 and z-dot\_e(S) = 0 (S interior). Hence A(d-dot,d-dot) = 0 a.e.;
by Lemma 3 d-dot = 0 at non-idle nodes, so d(S) = 0 there, and then at idle nodes by (min). This contradicts max d\_v(S\_oo) = 1.
So d is bounded, and q\_e(φ) ≤ d\_v(φ) is bounded. ∎

## Proof of Theorem B: set-up

d, q are bounded now, and (F6) holds. D\* := {d : (d,q) optimal for some q}, a polyhedron. If y is an optimal static flow and (d,q) is optimal, then q\_e > 0 implies y\_e = ν\_e > 0, and
σ\_e := τ\_e+p\_e+q\_e-(d\_v-d\_w) > 0 implies y\_e = 0; so q\_e = [d\_v-d\_w-τ\_e-p\_e]^+, σ\_e = [..]^- are functions of d.
A+ := {e : q\_e > 0 for some d in D\*}, A0 := {e : σ\_e > 0 for some d in D\*}, G := rest. Strict complementarity (Goldman-Tucker) gives an optimal y° and d\* in D\* with
q\*\_e > 0 on A+, σ\*\_e > 0 on A0, and 0 < y°\_e < ν\_e on G; every optimal y has y = ν on A+ and 0 on A0. the bookkeeping applies with y = y°. y° is acyclic (positive costs), so each node with an
incident arc of A+ ∪ G is on a y°-path to t whose arcs are in A+ ∪ G: it is non-idle. Idle nodes are singletons K without G arcs, all their arcs are in A0. s is non-idle.
D\* - D\* is contained in L: on G, d\_v-d\_w = τ\_e+p\_e. On D\* set z\_e := q\_e (A+), σ\_e (A0); z\_e is affine on D\* with linear part ζ\_e: z\_e(d)-z\_e(d') = ζ\_e(d-d').
Also write z\_e(φ) for q\_e(φ), σ\_e(φ). By (F6) and compactness dist(d(φ),D\*) → 0, and with (1) and ω → 0, for d(φ\_n) → d̄: z\_e(φ\_n) → z\_e(d̄), and q\_e, σ\_e → 0 on G.

Let Ω be the set of limit points of d(φ); it is compact, connected, contained in D\*. Suppose it is not a point. Fix d̄ in Ω and a small ρ > 0 such that
z\_e(φ) > 0 for all large φ with |d(φ)-d̄| ≤ 2ρ whenever z\_e(d̄) > 0, such that ρ is small against the least positive hi\_K-lo\_K defined below (a constant of the network), and such that d(φ) leaves the ρ-ball infinitely often. Choose φ\_1^n → ∞ with d(φ\_1^n) → d̄ and
φ\_2^n := the first later time with |d-d̄| = ρ. I\_n := [φ\_1^n,φ\_2^n]; its length tends to ∞. For a fixed Λ, I\_n^+ := I\_n enlarged by 4Λ on both sides lies in the
2ρ-ball for large n. o(1) means n → ∞ with everything else fixed, uniformly on I\_n^+.

**Lemma 4.** On I\_n^+ the total increase of sum\_e m\_e is at most C\_1, independent of n and of the length of I\_n.
Proof. m\_e is constant if z\_e(d̄) > 0. Use (3') with k = d\*-d̄ in L: if z\_e(d̄) = 0 then ζ\_e(k) = z\_e(d\*) > 0. The left side and the b-terms are bounded, so C\_1 does not depend on Λ. ∎

For K ≠ K\_t let Y\_K be the set of y on the G arcs in K with 0 ≤ y ≤ ν and static divergence D°\_v at each v in K; lo\_K, hi\_K := min, max over Y\_K of sum p\_e y\_e.
y° is interior in Y\_K. So lo\_K < hi\_K iff some undirected cycle in K has nonzero signed toll sum; call K nontrivial then. If K is trivial there are π\_v with p\_e = π\_v-π\_w on K.

**Lemma 5.** For all K ≠ K\_t and φ in I\_n: lo\_K - ε ≤ b\_K(φ) ≤ hi\_K + ε with ε = C(ω + increase of sum m over [φ-C,φ+C]).
If K is trivial, b\_K(φ) = lo\_K + sum\_{v in K} ∫\_φ^{φ+π\_v} (D\_v-D°\_v), exactly.
Proof. LP duality: lo\_K = sum\_v π\_v D°\_v + sum\_e ν\_e min(0,c\_e), c\_e := p\_e-π\_v+π\_w, for some π. Let B(φ) := sum\_e  ∫\_{φ+π\_v}^{φ+π\_w+p\_e} x'\_e (signed, length c\_e).
From 0 ≤ x'\_e ≤ ν\_e r'\_w(.-p\_e): B ≥ sum ν\_e min(0,c\_e) - C ω. And B - b\_K = sum\_v ∫\_φ^{φ+π\_v} ( sum\_in x'\_e(.+p\_e) - sum\_out x'\_e ) = - sum\_v ∫\_φ^{φ+π\_v} D\_v.
Use (2) for |D\_v-D°\_v| ≤ C(shifted |d'| + shifted m'). The maximum is the same with -p. In the trivial case all c\_e = 0, B = 0. ∎

## The key lemma

**Lemma 6.** Let K ≠ K\_t be nontrivial, η > 0, ε > 0. For n large and every [α,β] in I\_n:
(a) if b\_K ≥ lo\_K+η on [α,β], then d\_K(β) ≥ d\_K(α)-ε;  (b) if b\_K ≤ hi\_K-η on [α,β], then d\_K(β) ≤ d\_K(α)+ε.
(d\_K stands for d\_{v0}, v0 in K fixed; differences d\_v-d\_{v0} within K are constant up to o(1).)

Proof of (a). The constants are chosen in the order η, μ(η), T, Λ(T), ε\_1(T,η), n; Λ covers T, the toll sums of the tree paths, P, and all shifts used. Constants C, c below may depend on η, not on T, n, α, β. T is a large constant fixed later, Λ := T + (all shifts used). Cutting off pieces of bounded length at both ends changes d by o(1),
so we may assume that the hypothesis holds on [α-Λ,β+Λ]. By Lemma 4, among boundedly many disjoint windows of length 2Λ left of β one has an increase of sum m of at most ε\_1; so,
moving β by a bounded amount, assume increase(sum m; [β-Λ,β+Λ]) ≤ ε\_1. (If the interval is too short for this, d moves only by o(1) and (a) holds.)
Notation: J\_d(φ), J\_m(φ) := integrals over [φ-Λ,φ+Λ] of sum|d'\_v|, sum m'\_e; J := J\_d+J\_m. J\_d = o(1), J\_m ≤ C\_1,  ∫\_{I\_n} J\_m ≤ 2Λ C\_1, and by Lemma 1
 ∫\_{I\_n} J\_d^2 = o(1), ∫ sum|d'\_v| J\_d = o(1).                                                                          (5)
For f on R let f\~(φ) := (1/T)  ∫\_0^T f(φ+h) dh. For z on the G arcs of K let div\_v z(φ) := sum\_out z\_e(φ) - sum\_in z\_e(φ+p\_e), b^z(φ) := sum\_e ∫\_φ^{φ+p\_e} z\_e; (b^z)' = -sum\_v div\_v z.

*Step 1: a modified flow y.* Claim: for T large and n large there is z with, on [α,β], 0 ≤ x\~'\_e - z\_e ≤ ν\_e r\~'\_w(.-p\_e),
div\_v z = 0 for v ≠ v0, div\_{v0} z = H - (1/P) ∫\_φ^{φ+P} H with a constant P > 0 and |H| ≤ (C/T) J, |z| ≤ C, and b^z ≥ η\_1/2, η\_1 := 3 η/8.
Take ybar in Y\_K with cost b0 ≤ lo\_K+η/4 and margins μ ≤ ybar\_e ≤ ν\_e-μ, μ = μ(η) > 0 (mix a minimizer with y°). Let f\_e := x\~'\_e - ybar\_e and
β^ := b\~\_K - b0, so 3η/4 ≤ β^ ≤ C. Let θ(φ) := η\_1/β^(φ) in [c,1/2].
By (2), |D\~\_v-D°\_v| ≤ (C/T)J, so |β^'| ≤ (C/T)J and |θ'| ≤ (C/T)J (also at shifted arguments, with Λ large enough), and
div\_v(θ f) = θ (D\~\_v-D°\_v) - sum\_in (θ(.+p\_e)-θ) f\_e(.+p\_e) =: g\_v, |g\_v| ≤ (C/T)J.
Send -g\_v from (v,φ) along a spanning tree path of K to v0, where an arc vw is used forwards from (v,φ) to (w,φ-p\_e) and backwards from (w,φ) to (v,φ+p\_e) with negative sign.
This gives χ with |χ| ≤ (C/T)J such that z1 := θ f + χ has div = 0 except at v0, where div\_{v0} z1 = H, |H| ≤ (C/T)J. Moreover |b^{z1} - η\_1| ≤ (C/T)J, since
sum\_e ∫\_φ^{φ+p\_e} θ f\_e = θ(φ) β^(φ) + O((C/T)J) = η\_1 + O((C/T)J).
As K is nontrivial there is a closed walk W in K from v0 with net toll P > 0. Let a(φ) := (η\_1-b^{z1}(φ))/P, |a| ≤ (C/T)J, and send a(φ) along W from (v0,φ) to (v0,φ-P). This flow χ2 has div 0 off v0,
div\_{v0} χ2 = a(φ)-a(φ+P) = (1/P)(b^{z1}(φ+P)-b^{z1}(φ)) = -(1/P) ∫\_φ^{φ+P} H, and b^{χ2} = ∫\_φ^{φ+P} a = O((C/T)J). z := z1+χ2.
Bounds: x\~'-θ f = (1-θ)x\~'+θ ybar is ≥ c μ, and ≤ (1-θ) ν r\~'\_w + θ(ν-μ) ≤ ν r\~'\_w - c μ + C|1-r\~'\_w|, where |1-r\~'\_w| = o(1).
The corrections are ≤ (C/T)J ≤ (C/T)(C\_1+o(1)). (The constants C here do not depend on T.) So T large, then n large, gives the claim.

*Step 2: pointwise inequality.* Let S\_e := σ\_e-q\_e. By (F2) x'\_e S\_e = -ν\_e r'\_w(φ-p\_e) q\_e. With y := x\~'-z, 0 ≤ y\_e ≤ ν\_e r\~'\_w(.-p\_e):
(x'\_e-y\_e)S\_e = -(ν\_e r\~'\_w(φ-p\_e)-y\_e) q\_e - y\_e σ\_e - ν\_e (r'\_w-r\~'\_w)(φ-p\_e) q\_e ≤ ν\_e (d'\_w-d\~'\_w)(φ-p\_e) q\_e(φ).
Integrate over [α,β] and move the average to the other factor:
∫ (d'\_w-d\~'\_w)(φ-p\_e) q\_e(φ) = (1/T)  ∫\_0^T ∫ d'\_w(φ-p\_e)(q\_e(φ)-q\_e(φ-h)) dphi dh + o(1) ≤ ∫ sum|d'| C J\_d + o(1) = o(1) by (5)
(o(1): end windows of bounded length, on which ∫|d'| = o(1)). So   ∫\_alpha^β sum\_e (x'\_e-y\_e) S\_e ≤ o(1).            (6)

*Step 3: evaluation.* Let d° be the point of D\* nearest to d(α), and Th\_v(φ) := d\_v(φ)-d°\_v. Then Th\_v(α) = o(1), Th\_v(φ) = Th(φ)+o(1) for v in K with Th := Th\_{v0}, and on G arcs, by (1),
S\_e(φ) = -Th\_v(φ)+Th\_w(φ-p\_e). For any bounded z on the G arcs of K, shifting the variable in the second term,
 ∫\_alpha^β sum\_e z\_e S\_e = - ∫ sum\_v Th\_v div\_v z + W(α) - W(β),  W(φ) := sum\_e  ∫\_{φ-p\_e}^{φ} z\_e(ξ+p\_e) Th\_w(ξ) dxi = Th(φ) b^z(φ) + o(1).      (7)
W(α) = o(1).
- For z of Step 1: ∫ Th\_{v0}(H - avg\_P H) = ∫ H(φ)(Th\_{v0}(φ) - (1/P) ∫\_0^P Th\_{v0}(φ-h)dh) + O(end terms).
  The main part is ≤ (C/T) ∫ J J\_d ≤ C(∫ J\_d^2 + sup J\_d ∫ J\_m) = o(1).
  The end terms are |Th(β)| (C/T)(ε\_1+o(1)) + o(1): near β J is integrated over windows on which J\_m ≤ ε\_1 (take β's window of length 4Λ), near α Th = o(1).
  So ∫ sum z\_e S\_e = -Th(β) b^z(β) + O(ε\_1)|Th(β)| + o(1).
- For x'-x\~': div\_v = (D\_v-D°\_v) - (D\_v-D°\_v)\~. As before ∫ Th\_v div\_v = ∫ (D\_v-D°\_v)(Th\_v - avg\_T Th\_v) + end terms; main part ≤ C ∫ (sum|d'|+sum m', shifted) J\_d = o(1) by (5) and Lemma 4;
  end terms and W(β) are |Th(β)| O(ε\_1+o(1)) + o(1), because b\_K-b\~\_K and D\_v-D°\_v integrated over the window at β are O(ε\_1+o(1)).
Add up: x'-y = (x'-x\~')+z. With (6): -Th(β) b^z(β) ≤ C ε\_1 |Th(β)| + o(1), C = C(T). Choose ε\_1 (after T) with C ε\_1 ≤ η\_1/4. As b^z(β) ≥ η\_1/2, Th(β) < 0 implies |Th(β)| = o(1).
So d\_K(β) ≥ d\_K(α)-o(1).
(b): the same with ybar of cost ≥ hi\_K-η/4, β^ ≤ -3η/4, and η\_1 replaced by -η\_1 (θ is again in [c,1/2]); then b^z(β) ≤ -η\_1/2 and the conclusion is Th(β) ≤ o(1). ∎

## Finite variation and the limit curve

Let Π be the finite set of shifts 0, p\_e, π\_v, π\_v+p\_e, and X := (d, all m\_e(.+π), π in Π), all normalized by subtracting the one value m\_e(φ\_1^n), S := sum of all these m's; S increases by at most C on I\_n (Lemma 4).
**Lemma 7.** There is C\_2 such that for each γ > 0 and n ≥ n(γ): if t\_0 < ... < t\_j in I\_n and |X(t\_i)-X(t\_{i-1})| ≥ γ for all i, then sum\_i |X(t\_i)-X(t\_{i-1})| ≤ C\_2.
Proof. The m-part is monotone and bounded. *Nontrivial K.* Let g be the smallest hi\_K-lo\_K and η := g/4. By (3) with k the indicator of K (and (3) for the shifted m's), |Δb\_K| ≤ C(|Δd|+Δ S)+o(1).
With ρ small, C|Δd| ≤ g/8 on the ball, so between a time with b\_K < lo\_K+η and one with b\_K > hi\_K-η S grows by at least a constant. So I\_n splits into at most N\_0 consecutive intervals, none of which
contains times of both kinds. On an interval without times of the first kind d\_K falls by at most ε between any two times (Lemma 6a); without the second kind it rises by at most ε (6b). So d\_K contributes at most N\_0 C ρ + 2 j ε + (C ρ per dividing point).
*Trivial non-idle K.* By Lemma 5 and (2) b\_K is a constant plus a linear combination of increments of d over bounded windows (o(1)) and of components of X. (3) with k the part of Δd on the trivial non-idle components (A(k,.) ignores idle nodes, since no A+ arc enters one), on which A is positive definite,
gives |Δd\_trivial| ≤ C(|Δd\_nontrivial|+Δ S)+o(1) (idle nodes do not enter, K\_t contributes o(1)).
*Idle v.* q\_e = o(1) on A0-arcs that leave v (q\_e = 0 on D\* there), so by the Bellman equation d\_v = min over paths through idle nodes to non-idle w of (sum(τ+p)+d\_w) + o(1); this is Lipschitz in the non-idle d.
In total sum|Δ X| ≤ C + C j ε + j o(1). As j γ ≤ sum|Δ X|, ε := c γ with c small gives the bound. ∎

For γ > 0 let t\_0 = φ\_1^n and t\_i := the first time after t\_{i-1} with |X-X(t\_{i-1})| = γ. By Lemma 7 there are at most C\_2/γ+1 of them. Interpolate X(t\_i) linearly at parameters s = i γ; for φ in [t\_{i-1},t\_i] put s\_n(φ) := (i-1)γ.
s\_n is non-decreasing and X(φ) is within 2γ of the curve at s\_n(φ). Let γ = γ\_n → 0 slowly. By Arzela-Ascoli a subsequence of the curves converges uniformly to a Lipschitz curve X(s) = (d(s), m\_e^π(s)), s in [0,s\*], with
d(0) = d̄, |d(s\*)-d̄| = ρ, d(s) in D\*, and m\_e^π non-decreasing. By (3), b\_K converges in the same sense to an affine function b\_K(s) of X(s). For k in L
  A(k, d-dot) = sum\_K k\_K b-dot\_K + sum\_e s\_e (k\_v m-dot\_e^0 - k\_w m-dot\_e^{p\_e})  for a.e. s.                                   (8)

## End of the proof of Theorem B

Let Z be the set of interior s where X is differentiable and d-dot(s) ≠ 0. We show |Z| = 0.
(i) *No bursts at Z.* Let s in Z, s\_n(φ\_n) → s, Λ fixed. Then the increase of sum m on the part of [φ\_n-Λ,φ\_n+Λ] in I\_n tends to 0; and this part is the whole window for large n, or d is constant between s and an end of [0,s\*], which is excluded by d-dot(s) ≠ 0. Otherwise, along a subsequence, the parameters of the ends of this part tend to s\_-, s\_+ with s\_- ≤ s ≤ s\_+ and s\_- < s\_+ (X is a function of s and
its m-part differs). d changes only by o(1) on the window, so d is constant on [s\_-,s\_+], which contains s; then d-dot(s) = 0, a contradiction. (s\_n jumps only by γ\_n, so every s in [s\_-,s\_+] is a limit of s\_n(φ), φ in the window.)
Consequences for s in Z: m\_e^π(s) = m\_e^0(s) for all π in Π, and by Lemma 5 lo\_K ≤ b\_K(s) ≤ hi\_K.
(ii) Almost every s in Z is a two-sided accumulation point of Z. At such s: m-dot\_e^{p\_e} = m-dot\_e^0 =: m-dot\_e.
(iii) d-dot\_K(s) b-dot\_K(s) = 0 for such s and all K ≠ K\_t. If K is trivial (this includes idle nodes, b\_K = 0), b\_K is constant on Z, so b-dot\_K(s) = 0. If K is nontrivial and d-dot\_K(s) < 0, then b\_K(s) = lo\_K: otherwise b\_K > lo\_K+2η near s, so for large n
b\_K(φ) ≥ lo\_K+η for all φ with s\_n(φ) near s, and by Lemma 6(a) d\_K is non-decreasing near s, a contradiction. Since b\_K ≥ lo\_K on Z and s is a two-sided accumulation point of Z, b-dot\_K(s) = 0. The case d-dot\_K(s) > 0 is the same with hi\_K and 6(b).
(iv) m-dot\_e(s) z-dot\_e(s) = 0, where z\_e(s) := z\_e(d(s)) ≥ 0. If m-dot\_e(s) > 0, m\_e increases at times φ with s\_n(φ) arbitrarily near s, and there z\_e(φ) = 0. So z\_e(s) = 0 is a minimum and z-dot\_e(s) = 0.
Now put k := d-dot(s) in (8); k is in L because d(s) is in D\*. With ζ\_e(d-dot) = z-dot\_e:
  A(d-dot,d-dot) = sum\_K d-dot\_K b-dot\_K + sum\_e m-dot\_e z-dot\_e = 0.
By Lemma 3 d-dot(s) = 0 at all non-idle nodes for a.e. s in Z, and trivially for a.e. s not in Z. So d is constant at non-idle nodes on [0,s\*], and by the min formula at idle nodes. This contradicts |d(s\*)-d̄| = ρ.
Hence Ω is one point: d(φ) → d^∞ in D\*, and by (1) q\_e(φ) → [d^∞\_v-d^∞\_w-τ\_e-p\_e]^+, so q(φ) → q^∞ in Q\*. ∎

## Remarks
- Generic shortcut (independent of Lemmas 5 and 6): if no undirected cycle has signed sums sum(τ+p) = 0 and sum p ≠ 0, every K is trivial, and Lemma 6 is not needed. This holds for all τ outside finitely many hyperplanes.
- No rate is claimed. Theorem B.1 of [1] shows that finite time is impossible in general.
- u0 > ν\_C is not covered.
- With Theorem A, Theorems 5.3, 5.4 and 5.5 of [1] hold for u0 = ν\_C as well, since their proofs use u0 < ν\_C only through the bound of Theorem 5.1. Theorem B strengthens Theorem 5.5.

## Numerical checks

`sim/check.py` tests the balance (2) exactly on the example of [1, Theorem B.1], and Lemma 2 on random data. `sim/identities.py` tests exactly, on random data, the formula for b′_K, the trivial case of Lemma 5, the construction of Step 1 of Lemma 6 and identity (7).

## Scope and limits

- The proof builds on Lemmas 3.3, 3.7, 3.9, A.11, C.1, C.2 and 5.2, Corollaries 3.5, 3.8, 4.2 and 4.5 and Theorems 4.1, 4.3 and 5.4 of [1].
- No speed of convergence is given. By [1, Theorem B.1] a finite time cannot be promised.
- The flow itself need not converge. Example: two arcs from s to w with (time, toll) = (2, 0) and (1, 1) and large capacity, then one arc to t with capacity u0. Any split between the two arcs that is 1-periodic in φ is an equilibrium without queues.
- One origin, one destination, integer tolls, constant inflow. The case u0 > ν_C, where queues must grow, is not covered.
- The proofs are written, not machine-checked.

## Files

- `sim/check.py`, `sim/identities.py`: the checks above (Python, standard library only, a few seconds each).

## References

1. L. Graf, L. Ritter, L. Vargas Koch. Long-term behavior of Nash flows over time with tolls. arXiv:2611.36526, 2026.
2. S. Rosner, M. Schröder, L. Vargas Koch. Nash flows over time with tolls. arXiv:2510.13518, 2025.
3. R. Cominetti, J. Correa, N. Olver. Long-term behavior of dynamic equilibria in fluid queuing networks. Operations Research 70(1), 516-526, 2022.
