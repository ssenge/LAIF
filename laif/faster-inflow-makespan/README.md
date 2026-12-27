# When faster inflow never delays the last vehicle

Posted 2026-12-27.

## Result

| Setting | Previous best bound | Our bound | Status |
|---|---|---|---|
| Dynamic equilibria with point queues (Vickrey), one origin and one destination, a fixed amount of traffic sent at a constant rate u; is the time at which the last vehicle arrives (the makespan) non-increasing in u? Asked for series-parallel networks in [1, Section 6] and [2] | True on chains of bipolar pseudo-arborescences, blocks in which every inner node has one outgoing link [1, Corollary 8]; false on some networks that are not series-parallel [3]; open for series-parallel networks [1, 2] | True on every chain that consists of blocks of the known class, then one block P ∥ (e·Q), then bundles of parallel links (Corollary 1); and, for a constant rate u and any slower inflow, on P ∥ (e₁·Q₁) ∥ ... ∥ (e_k·Q_k), followed by bundles, for any k, if u is at least the total capacity of the links e_i (Theorem 2) | Proof.paper; Corollary 1 with a non-empty first part uses Theorem 5 of [1] |

Here P, Q and Q_i are bundles of parallel links, e and e_i are single links, · is series and ∥ is parallel composition. In these blocks an inner node has several outgoing links,
so traffic splits, joins and splits again. With links of at least two different lengths in Q they are not covered by the known class.

In words: if a fixed number of vehicles is sent faster, the last one never arrives later on these networks, although each vehicle chooses its own best route and some of them meet longer queues.
Theorem 1 is stronger: at every time at least as many vehicles have arrived, also if the rates change over time, as long as the faster inflow never falls.

## Model and state equations
Links have capacity ν > 0 and transit time τ ≥ 0. Inflow rates are right-continuous, piecewise constant with locally finitely many pieces, and
positive on [0, ∞). (For finite mass M extend the inflow by its last rate: labels of particles up to M do not depend on later ones.)
F(θ) = ∫\_0^θ f. The network is B = P ∥ A\_1 ∥ ... ∥ A\_k, A\_i = e\_i·Q\_i, with middle node a\_i; ν\_i, τ\_i belong to e\_i.
P may be empty.

Use the arrival time T at t as the clock, T ≥ T0 := l\_t(0) (the shortest s-t transit time, the same for every inflow). For the particle arriving
at T let θ(T) be its entry time at s and φ\_i(T) = l\_{a\_i}(θ(T)). Put

    D = T - θ,   E_i = T - φ_i,   y_P, y_i = outflow rates at T of P and of Q_i,   O(T) = F(θ(T)) = total outflow up to T.

l\_t is strictly increasing, since f > 0 and capacities are finite, so θ(T) is well defined.
The equilibrium conditions (thin flow with resetting) give, for a.e. T:

(E1) O' = y\_P + sum\_i y\_i = f(θ) θ'.

(E2) y\_P is a sum over links of P: a link gives ν if D > τ, 0 if D < τ, a value in [0, ν] if D = τ. The same for y\_i with Q\_i and E\_i.

(E3) E\_i ≤ D - τ\_i (since l\_{a\_i} ≥ θ + τ\_i). Call i *touching* at T if equality holds (no queue on e\_i). If i does not touch,

      e_i has a queue and works at rate ν_i, and what leaves e_i is what leaves Q_i in label time: ν_i φ_i' = y_i. In general
      ν_i φ_i' = y_i + ν_i r_i with r_i ≥ 0, and r_i = 0 a.e. where i does not touch.

 [Check: x\_e = ν\_i l\_a' on a queue; x\_e ≤ ν\_i l\_a' without one; divide by l\_t'. All flow into a\_i passes e\_i and leaves through Q\_i.]

(E4) θ and φ\_i are locally Lipschitz: θ' = O'/f(θ) is bounded, φ\_i' = y\_i/ν\_i or φ\_i' = θ' a.e.
At T0: θ = 0 and φ\_i = τ\_i.

Two inflows f (slow) and f^ (fast), f ≤ f^. A hat marks the fast system. Put

    X = θ^ - θ = D - D^,   ε_i = φ^_i - φ_i = E_i - E^_i,   p_i = max(-ε_i, 0),
    g(θ) = F^(θ) - F(θ)  (≥ 0, non-decreasing),   G(T) = O^(T) - O(T) = F^(θ^) - F(θ).

At T0 all of X, ε\_i, G are 0. Then

(1) G = g(θ^) + ∫\_θ^{θ^} f  if X ≥ 0, and G = g(θ) - ∫\_{θ^}^{θ} f^  if X ≤ 0. So X ≥ 0 implies G ≥ 0.

(2) ε\_i' = (y^\_i - y\_i)/ν\_i + r^\_i - r\_i a.e.

(3) Touch rules. If i touches in the fast system: ε\_i = E\_i - D^ + τ\_i ≤ D - D^ = X. If i touches in the slow system: -ε\_i ≤ -X.

(4) Order of rates: X < 0 ⇒ y^\_P ≥ y\_P; X > 0 ⇒ y^\_P ≤ y\_P; ε\_i < 0 ⇒ y^\_i ≥ y\_i; ε\_i > 0 ⇒ y^\_i ≤ y\_i (E2, strict order of delays).
 On a set where an absolutely continuous function is 0, its derivative is 0 a.e. This settles the ties:

(5) a.e. on {ε\_i = 0, X < 0}: r^\_i = 0 by (3), so y^\_i - y\_i = ν\_i r\_i ≥ 0. a.e. on {ε\_i = 0, X > 0}: r\_i = 0, so y^\_i - y\_i = -ν\_i r^\_i ≤ 0.

     a.e. on {X = 0}: θ^' = θ', so O^' = f^ θ' ≥ f θ' = O'.

**Goal.** G ≥ 0 for all T. This says O^ ≥ O, so particle number M arrives in the fast system no later than in the slow one; for constant
inflows this is l\_t^u(M/u) ≤ l\_t^w(M/w) for all M.

## Theorem 1
**Theorem 1.** k = 1. Let f, f^ be positive piecewise constant inflows with f ≤ f^ and f^ non-decreasing. Then G ≥ 0, that is, cumulative
arrivals at t under f^ are at every time at least those under f.

Write ν, τ, ε, p for branch 1. Let c^ := inf{θ : f^(θ) ≥ ν} (possibly infinite). For θ ≤ c^ no queue has ever formed on e in
either system, as f ≤ f^ < ν before c^.

**Lemma 1.** Let X(Tc) = 0 and p(Tc) > 0. Then there is S ≤ Tc with ν p(Tc) ≤ g(θ(Tc)) - G(S).
*Proof.* Let T1 be the last time ≤ Tc with p = 0 or e touching in the slow system (closed set, contains T0). On (T1, Tc] we have ε < 0 and
r = 0, so by (2) and (4) ε' ≥ 0 and p is non-increasing there; p(Tc) ≤ p(T1). So p(T1) > 0 and e touches at T1: φ(T1) = θ1 + τ, and by (3)
p(T1) ≤ θ1 - θ^1, where θ1 = θ(T1), θ^1 = θ^(T1). As p(T1) > 0, θ^1 < θ1, and T1 < Tc. Let θ\_c = θ(Tc) =
θ^(Tc) ≥ θ1.

Case a, f^(θ^1) ≥ ν. By (1), g(θ\_c) - G(T1) ≥ g(θ1) - G(T1) = ∫\_{θ^1}^{θ1} f^ ≥ ν (θ1 - θ^1) ≥ ν p(Tc). S = T1.

Case b, f^(θ^1) < ν, so θ^1 < c^. The slow system has a queue on e at all times of (T1, Tc], so f > ν at entry times arbitrarily close after
 θ1, and f^ ≥ f gives θ1 ≥ c^. As θ^(Tc) = θ\_c ≥ θ1 ≥ c^, there is T2 in (T1, Tc] with θ^(T2) = c^. The fast system has no
 queue at T2: φ^(T2) = c^ + τ. Let θ2 = θ(T2) ≥ θ1. The slow queue is busy on (T1, T2], so
 ν (φ(T2) - φ(T1)) = inflow into e during [θ1, θ2] ≤ ∫\_{θ1}^{θ2} f^. Also ν (θ1 - c^) ≤ ∫\_{c^}^{θ1} f^. Adding,
 ν p(T2) = ν (φ(T2) - τ - c^) ≤ ∫\_{c^}^{θ2} f^ = g(θ2) - G(T2) ≤ g(θ\_c) - G(T2)   by (1), as X(T2) = c^ - θ2 ≤ 0.

Finally p(Tc) ≤ p(T2). S = T2. ∎

**Lemma 2.** Let X(Tc) = 0 and X > 0 on (Tc, S]. Then X(T) ≤ p(Tc) on [Tc, S].
*Proof.* We show X' ≤ -p' a.e. on (Tc, S]; then X + p ≤ p(Tc). There θ < θ^, so f(θ) ≤ f^(θ) ≤ f^(θ^), and
 X' = O^'/f^(θ^) - O'/f(θ) ≤ (O^' - O')/f^(θ^) ≤ (y^\_1 - y\_1)/f^(θ^), using y^\_P ≤ y\_P.
 Where ε ≥ 0: y^\_1 ≤ y\_1 by (4), (5), so X' ≤ 0, and p' = 0 a.e. there.
 Where ε < 0: e does not touch in the slow system, since that would give -ε ≤ -X < 0. So r = 0, 0 ≤ y^\_1 - y\_1 ≤ ν ε' = -ν p'.
 If f^(θ^) ≥ ν, X' ≤ -p'. If f^(θ^) < ν, both systems never had a queue on e up to entry times θ < θ^, so ε = X > 0,
 a contradiction. ∎

**Lemma 3.** Let X(b) = 0 and ε(b) > 0. Then there is S < b with ν ε(b) ≤ g(θ(b)) - G(S).
*Proof.* Let a < b be the last time with ε(a) = 0. On (a, b] ε > 0, so y^\_1 ≤ y\_1 and ε' ≤ r^\_1, and r^\_1 > 0 only where e touches in the fast
 system. If there is no touch in (a, b], ε is non-increasing from 0, a contradiction. The touch times form a closed set, so there is a last one, c, in
 (a, b] (take the last one in [a + d, b] for a small d > 0). After c, ε is non-increasing. Then 0 < ε(b) ≤ ε(c) ≤ X(c) by (3), so c < b.
 Let Tc < c be the last zero of X before c. Lemma 2 gives X(c) ≤ p(Tc), so p(Tc) > 0, and Lemma 1 gives S ≤ Tc < b with
 ν p(Tc) ≤ g(θ(Tc)) - G(S) ≤ g(θ(b)) - G(S). ∎

*Proof of Theorem 1.* Suppose G < 0 somewhere on a compact interval [T0, Z]. Let T be the first time at which G attains its minimum over [T0, Z];
G(T) < 0. By (1), X(T) < 0. Let b < T be the last zero of X before T, and h := G - ν max(ε, 0).
 h is non-decreasing on [b, T]: where ε > 0, r^ = 0 by (3), so h' = (y^\_P - y\_P) + (y^\_1 - y\_1) - ν ε' = (y^\_P - y\_P) + ν r ≥ 0;
 where ε ≤ 0, h' = G' = (y^\_P - y\_P) + (y^\_1 - y\_1) ≥ 0 a.e. by (4), (5). Hence G(T) ≥ h(T) ≥ h(b).
 If ε(b) ≤ 0, h(b) = g(θ(b)) ≥ 0, a contradiction. If ε(b) > 0, Lemma 3 gives h(b) = g(θ(b)) - ν ε(b) ≥ G(S) with S < b < T.
 So G(S) ≤ G(T) with S < T, against the choice of T. ∎

**Lemma 4 (parallel links, any cumulative order).** For B = P (k = 0) and positive inflows f, f^ with F^ ≥ F, O^ ≥ O.
*Proof.* If G(T) < 0 then F(θ^) ≤ F^(θ^) < F(θ), so θ^ < θ, D^ > D and O^' = y^\_P ≥ y\_P = O'. So G is non-decreasing on every
interval where it is negative, and G = 0 at its left end, a contradiction. ∎ (No monotone rate is needed.)

**Corollary 1.** The makespan is non-increasing in the constant inflow rate on every series composition C · B · R with C a chain of BPAs (or empty), B = P ∥ (e·Q) as above,
and R a chain of parallel-link bundles (or empty).
*Proof.* A BPA (bipolar pseudo-arborescence) is a block in which every inner node has one outgoing link. For constant u > w the outflow rates of C are non-decreasing, piecewise constant and ordered pointwise by [1, Theorem 5 and eq. (3)],
starting at the same time, the shortest transit time through C (the shift of the time origin is harmless). This is the hypothesis of Theorem 1 for B. Its
outflows are positive and cumulatively ordered, so Lemma 4 applies to the bundles of R one after another. ∎
Two remarks on the use of [1, Theorem 5]. It is stated for a finite amount of flow; apply it for every amount M and let M grow. The source works with
inflows up to the capacity of the network. For a larger u add to every block of C a link from its source to its sink with a very large capacity and a transit time beyond the time considered: the block stays in the class, and nothing changes before that time.
(The corollary depends on the cited theorem only when C is non-empty. Lemma 4 uses only the a.e. label equations, so the outflow of B may be any positive bounded rate.)

## Theorem 2
**Theorem 2.** Any k ≥ 1. Let the fast inflow be a constant u ≥ N := ν\_1 + ... + ν\_k, and let the slow inflow f ≤ u be positive and piecewise constant, for example a constant w < u. Then G ≥ 0. The same holds for B · R, R a chain of bundles.
*Proof.* Define a potential L(T). With \|X\| = -X for X ≤ 0:
  X ≤ 0:  L = G - sum ν\_i max(ε\_i,0) - sum ν\_i max(p\_i - \|X\|, 0),
  X ≥ 0:  L = g(θ) - u X - sum ν\_i p\_i - sum ν\_i max(ε\_i - X, 0).
At X = 0 both equal g(θ) - sum ν\_i |ε\_i|, so L is continuous, locally Lipschitz, and L(T0) = 0. We show L' ≥ 0 a.e.

*X < 0.* Let H = G - sum ν\_i max(ε\_i,0). Where ε\_i > 0, r^\_i = 0, so (y^\_i - y\_i) - ν\_i ε\_i' = ν\_i r\_i ≥ 0. Hence, with (4), (5),
 H' ≥ (y^\_P - y\_P) + sum\_{ε\_i ≤ 0} (y^\_i - y\_i), all terms ≥ 0; and max(ε\_i,0) is non-increasing, so G' ≤ H'. Let J = {i : p\_i > \|X\|}. For i in J
 the slow system does not touch (3), so -ν\_i p\_i' = ν\_i ε\_i' ≥ y^\_i - y\_i ≥ 0. Further \|X\|' = θ' - θ^' = O'/f(θ) - O^'/u ≥ -(O^' - O')/u =
 -G'/u ≥ -H'/u. So L' ≥ H' + sum\_J ν\_i \|X\|' ≥ H' (1 - sum\_J ν\_i / u) ≥ 0 as sum\_J ν\_i ≤ N ≤ u.

*X > 0.* g(θ)' ≥ 0. y^\_P ≤ y\_P. X' = O^'/u - O'/f(θ) ≤ (O^' - O')/u, so -u X' ≥ sum\_i (y\_i - y^\_i). For p\_i > 0 the slow system does not touch,
 so -ν\_i p\_i' ≥ y^\_i - y\_i ≥ 0. For i in J = {ε\_i > X} the fast system does not touch, so -ν\_i ε\_i' ≥ y\_i - y^\_i ≥ 0.
 If X' ≥ 0: L' ≥ sum\_{all i} (y\_i - y^\_i) + sum\_{p\_i > 0} (y^\_i - y\_i) + sum\_J (ν\_i X' + y\_i - y^\_i) ≥ sum\_{ε\_i ≥ 0} (y\_i - y^\_i) ≥ 0.
 If X' < 0: L' ≥ -u X' + sum\_J ν\_i X' ≥ -(u - sum\_J ν\_i) X' ≥ 0.

*X = 0.* On this set X' = 0 a.e., so a.e. on it L' = (u - f(θ)) θ' - sum ν\_i |ε\_i|'. The first term is ≥ 0. If ε\_i > 0, the fast system does not
 touch, so -ν\_i ε\_i' ≥ y\_i - y^\_i ≥ 0; if ε\_i < 0, the slow system does not touch, so ν\_i ε\_i' ≥ y^\_i - y\_i ≥ 0; if ε\_i = 0, |ε\_i|' = 0 a.e.
 So L ≥ 0 for all T. For X ≤ 0 this gives G ≥ L ≥ 0, for X ≥ 0 G ≥ 0 by (1). R: Lemma 4. ∎

Remark. The invariant between rate order and cumulative order is: at X = 0, sum ν\_i |ε\_i| ≤ g(θ). The surplus of flow sent pays for the L1 distance of the
inner labels.

## Relation to the known class
In P ∥ (e·Q) with |P| ≥ 1 and two links of different transit times in Q, node a has out-degree 2 and the block has no cut vertex, so it is not a chain of BPAs. (Links of Q with equal transit times act as one link.) The smallest case is the
4-arc network e3 ∥ (e0·(e1 ∥ e2)). On it delay and output rate are not monotone in time even for constant inflow (u = 9,
P = (2,8), e = (8,4), Q = (3,1),(8,4) as (capacity, delay)), and for the inflows of Theorem 1 output rates need not be ordered pointwise (inputs 10 for 3 time units then 12,
against 1 then 12, on (10,2) ∥ (8,0)·((10,2) ∥ (1,0))); so Theorem 1 compares cumulative arrivals.

## Numerical checks

`sim/check.py` computes equilibria exactly (rational numbers) on random small networks with random inflows and asserts that cumulative arrivals are ordered as in Theorems 1 and 2, Corollary 1 and Lemma 4. As a control it also compares inflows that are only cumulatively
ordered, for which the order of arrivals can fail.

## Scope and limits

- Series-parallel networks in general remain open, also two blocks P ∥ (e·Q) in series and deeper nesting.
- Theorem 2 needs u ≥ ν(e₁) + ... + ν(e_k). The slower inflow is arbitrary.
- Corollary 1 with a non-empty first part depends on a theorem of the preprint [1].
- The proofs are written, not machine-checked.

## Files

- `sim/check.py`: the checks above (Python, standard library only; the argument is the time in seconds).

## References

[1] X. Chen, X. Deng, C. Wang, "Network Topology That Excludes Braess's Paradox and Maintains Monotonicity in Flows Over Time", arXiv:2609.32738, 2026.

[2] N. Dahlmeier, P. Paschmanns, L. Ritter, R. Skorupinski, "Optimizing the Steady-State Travel Time of Nash Flows over Time with Capacity Increases", arXiv:2611.12486, 2026.

[3] J. Correa, "A counterexample to the monotonicity conjecture for dynamic equilibria in flows over time", manuscript, 4 October 2026.
