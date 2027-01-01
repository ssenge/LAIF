# Proofs

[1] = arXiv:2504.19942. The sections follow the page.

## 0. Setting and results

G = (V,E) infinite, connected, degrees <= D. Each edge e = xy rings at rate 1; a ring applies A_e = I - q_e q_e^T/2, q_e = d_x - d_y.
f_0 i.i.d. with mean mu; f_t = M_t f_0, M_t a random symmetric-in-law (M_t^T =(law) M_t) doubly stochastic matrix, independent of f_0.
m_t = row o of M_t, Q_t = sum_v m_t(v)^2. de h = h(x)-h(y), En(h) = sum_e (de h)^2.
L h(x) = (1/2) sum_{y~x}(h(y)-h(x)), P_t = e^{tL} = E M_t, kernel p_t, and -<Lh,h> = En(h)/2.

**Theorem 1 (L^1, regular graphs).** Suppose for some d >= 1 and constants C,c: |B(x,r)| <= C r^d (r >= 1) and p_t(x,y) <= C t^{-d/2} exp(-c dist(x,y)/sqrt t)
(t >= 1), for all x,y. If E|f_0| < inf then f_t(o) -> mu a.s. for every o. This covers Z^d for every d >= 1, and Cayley graphs of finitely generated groups of polynomial growth
(the Gaussian upper bound is classical there).

**Theorem 2 (every bounded-degree graph).** If E f_0^2 (log^+|f_0|)^3 < inf, in particular if f_0 in L^p for some p > 2, then f_t(o) -> mu a.s. for every o.

**Theorem 3 (counterexample).** Let b >= 3 and p_b = (ln(b+1)+ln b)/(ln(b+1)+ln 2). There is an infinite connected graph of maximal degree <= b+2 and a vertex o such that for every
1 <= p < p_b there are i.i.d. f_0 >= 0 in L^p with limsup_t f_t(o) = +inf a.s. Here p_3 > 1.19 and p_b -> 2 as b -> inf.

So the conjecture for L^1 is true on Z^d and false for general bounded-degree graphs. Over the class of all bounded-degree graphs the threshold exponent is exactly 2:
L^p suffices for every p > 2 and does not suffice for any p < 2.

**Proposition 4.** If G is nonamenable and E|f_0| log^+|f_0| < inf, then f_t(o) -> mu a.s.

Known inputs: (K1) E Q_t <= C t^{-1/2} and P(Q_t >= 6 t^{-1/2}) <= e^{-t/30} on every infinite G (Lemma 2.2 of [1]); (K2) a.s. convergence for bounded f_0 (Theorem 1.4 there);
Bernstein's inequality; Freedman's inequality for martingales with bounded jumps; the local CLT on Z^2.

**From integer to real times (R).** Let I be a closed interval of length <= 1 with right end k and B a Borel set of row vectors or values (the paths are right-continuous step functions, so first hitting times exist). If t is the first time in I with m_t (or f_t(o)) in B, then with
conditional probability >= e^{-D} no edge at o rings in (t,k], and then m_k = m_t, f_k(o) = f_t(o). Hence P(exists t in I: in B) <= e^D P(in B at time k). The same holds for a union of such intervals,
using the first hitting time in the union.

## 1. L^2 tools on an arbitrary graph

**Lemma 1.** Let h_0 in l^2(V) with K := sup_{eps>0} <h_0,(eps-L)^{-1}h_0> < inf, and h_t = M_t h_0. Then int_0^inf E|h_u|^2 du <= (K+|h_0|^2)/2, so E|h_t|^2 <= (K+|h_0|^2)/(2t).

Proof. A ring of e lowers |h|^2 by (de h)^2/2, so (d/dt)E|h|^2 = -E En(h)/2 and int_0^inf E En(h)/2 <= |h_0|^2. Let G = (eps-L)^{-1}, a bounded positive operator, and phi = G h.
A ring changes h to h - a q_e, a = de h/2, so <h,Gh> changes by -(de h)(de phi) + (de h)^2 <q_e,Gq_e>/4.
(i) sum_e (de h)(de phi) = 2<h,-LGh> = 2|h|^2 - 2 eps <h,Gh>.
(ii) <q_e,Gq_e> <= 2: for psi = Gq_e, (de psi)^2/2 <= En(psi)/2 = <psi,-L psi> <= <psi,q_e> = de psi, so de psi <= 2.
Hence (d/dt)E<h,Gh> <= -2E|h|^2 + 2 eps E<h,Gh> + E En(h)/2. Multiply by e^{-2 eps t} and integrate:
2 int_0^t e^{-2 eps u} E|h_u|^2 du <= K + |h_0|^2. Let eps -> 0, then t -> inf. Since |h_u|^2 is nonincreasing, t E|h_t|^2 <= int_0^t E|h_u|^2 du.
For finitely supported h_0 only finitely many edges act in a bounded time and the drifts are at most C|h_0|^2, so Dynkin's formula holds. For general h_0 take finitely supported h_0^N -> h_0 in l^2:
|M_t h_0 - M_t h_0^N| <= |h_0 - h_0^N|, and |h|^2, En(h), <h,Gh> (eps fixed) are continuous in l^2, so the integrated inequalities pass to the limit before eps -> 0. []

Let f_0 be centred i.i.d. with variance s2.

**Lemma 2.** E(f_t(x)-f_t(y))^2 <= 2 s2/t for every edge xy.
Proof. The left side is s2 E|M_t q_e|^2. By (ii) K <= 2, and |q_e|^2 = 2. []

**Lemma 3.** E(f_{s+r}(o)-f_s(o))^2 <= s2 (r+2)/(2s) for s,r > 0.
Proof. Split f_{s+r}(o)-f_s(o) = [P_r f_s(o)-f_s(o)] + [f_{s+r}(o)-P_r f_s(o)]. The terms are orthogonal: the second has conditional mean 0 given F_s.
First term: it is <h_0,f_s> with h_0 = P_r d_o - d_o, and has variance s2 E|M_s h_0|^2 by symmetry in law. With nu the spectral measure of -L at d_o (mass 1),
K <= int (1-e^{-r l})^2/l dnu <= r, and |h_0|^2 <= 1. Lemma 1 gives <= s2 (r+1)/(2s).
Second term: u -> P_{s+r-u}f_u(o) is a martingale; a ring of e at time u changes it by -(de f_u)(de p_{s+r-u}(o,.))/2. By Lemma 2 its variance is at most
(1/4)(2 s2/s) int_0^r En(p_u(o,.))du = (s2/(2s))(1-p_{2r}(o,o)) <= s2/(2s). []

**Lemma 4.** For T = 2^k >= 2: E max_{0<=i<=T} f_{T+i}(o)^2 <= C (k+1)^2 s2, C absolute.
Proof. E f_T(o)^2 <= s2. Chain dyadically: every i is reached by at most one block of each length 2^j, j = 0..k. At level j there are 2^{k-j} blocks, each with second moment
<= s2(2^j+2)/(2T) <= (3/2)s2 2^j/T, so the squared maximum at that level has mean <= (3/2)s2. Add the k+2 L^2 norms. []

## 2. Proof of Theorem 2

Let mu = 0, s2 = E f_0^2, eps > 0, T = 2^k, R_k = eta T^{1/4}/k with eta > 0 small. Write f_0 = X' + X'' with X' = f_0 1(|f_0|<=R_k) - mean and X'' = f_0 1(|f_0|>R_k) - mean, both centred and i.i.d.

X'': Var X'' <= E[f_0^2;|f_0|>R_k]. By Lemma 4, P(max_{T<=n<=2T}|f''_n(o)|>eps) <= C eps^{-2}(k+1)^2 E[f_0^2;|f_0|>R_k].
The sum over k is at most C E[f_0^2 sum_k (k+1)^2 1(R_k<|f_0|)] <= C' E f_0^2(1+log^+|f_0|)^3 < inf.

X': fix an integer n in [T,2T]. Off an event of probability e^{-n/30}, Q_n <= 6n^{-1/2}, so max_v m_n(v) <= Q_n^{1/2} <= 3 n^{-1/4}. Given the clocks, Bernstein's inequality gives
P(|f'_n(o)|>eps) <= 2exp(-eps^2/(2(6 s2 T^{-1/2} + 2 R_k T^{-1/4} eps))) <= 2e^{-2k} for eta small (depending on eps) and k large.
This is not more than 2 T^{-2}, as e^{-2k} <= 2^{-2k}. The sum over n in [T,2T] and then over k is finite.

Borel-Cantelli gives limsup_n |f_n(o)| <= 2eps along integers. For real times apply (R) to the events {exists t in [T,2T]: |f'_t(o)|>eps} and the same for f'': their probabilities are at most e^D times
those of the integer maxima. Let eps -> 0. []

For p > 2, L^p is contained in L^2 (log L)^3.

## 3. Proof of Theorem 1

Constants C,c depend only on G. "Negligible" means smaller than every power of t. By (R) and Borel-Cantelli it suffices to treat integer t with negligible failure probability
(in (R) for the interval [t-1,t] use the bound below with the fixed parameter t).

**Claim.** With a(r) = min(1,r^{-(d+1)}), a.s. for all large t and all v: m_t(v) <= C t^{-d/2} a(dist(o,v)/sqrt t).

*Claim implies the theorem.* For i.i.d. X >= 0 in L^1, list V by distance from o. By the strong law and |B(o,r)| <= C r^d, sum_{B(o,r)}X_v <= 2C r^d EX for r >= r_0(omega). Hence, splitting into
shells 2^j sqrt t, limsup_t sum_v m_t(v)X_v <= C' sum_j 2^{-j(d+1)}2^{jd} EX <= C''EX a.s. Let H = f_0 1(|f_0|<=R). By (K2) sum_v m_t(v)H_v -> EH a.s., so
limsup|f_t(o)-mu| <= C''E|f_0-H| + |EH-mu|, which tends to 0 as R -> inf. []

*Step 1, Q_t.* The bound p_t <= C t^{-d/2} holds for all t > 0, as p_t <= 1. Nash: if h >= 0, |h|_1 = 1, then for all t > 0 |h|^2 <= t En(h) + |P_t h|^2 <= t En(h) + C t^{-d/2}; choosing C t^{-d/2} = |h|^2/2 gives En(h) >= c_0 |h|^{2+4/d}.
So En(m_t) >= c_0 Q_t^{1+b}, b = 2/d. Let F(Q) = exp(-Q^{-b}). If a ring lowers Q by x = l Q^{1+b}, then (Q-x)^{-b} >= Q^{-b}+b l, so F drops to at most e^{-b l}F.
Here l_e = (de m)^2/(2Q^{1+b}) and sum_e l_e >= c_0/2, hence sum_e(1-e^{-b l_e}) >= min(1/2, b c_0/4) =: g > 0. So E F(Q_t) <= e^{-g t} and
P(Q_t >= K t^{-d/2}) <= exp(-g t + K^{-b}t) <= e^{-g t/2} for K large. The same holds from every starting vertex.

*Step 2, sup norm.* M_t = M_late M_early (independent halves), so m_t(v) = sum_w a(w)b(w), where a is the fragmentation from o at time t/2 and b = M_early d_v has the law of the one from v.
By Cauchy-Schwarz and Step 1, m_t(v) <= C t^{-d/2} off an event of probability 2e^{-g t/4}. Take a union over the at most C t^{2d} vertices with dist(o,v) <= t^2.
For dist(o,v) > t^2, E m_t(v) = p_t(v) <= P(Poisson(Dt) >= dist(o,v)) <= e^{-dist(o,v)} for t large, so by Markov and a union bound the Claim's bound fails there with negligible probability.
Therefore max_v m_t(v) <= C t^{-d/2} off a negligible event.

*Step 3, mass far out.* Let tau = t/2 and A(r) = sum_{dist(o,w)>=r sqrt t} m_tau(w), with m the fragmentation process from o. Show: off a negligible event A(r) <= C r^{-(d+1)} for all r >= 1. By monotonicity take integer r.
Let r_1 = t^{1/(40(d+1))}. For r >= r_1: E A(r) <= Ce^{-cr} by the kernel bound and the volume bound, so by Markov P(A(r)>r^{-(d+1)}) <= C r^{d+1}e^{-cr}; the sum over r >= r_1 is negligible.
For r < r_1: let psi = 1(dist(o,.)>=r sqrt t), u_s = P_{tau-s}psi in [0,1], N_s = sum_w m_s(w)u_s(w). N is a martingale with N_tau = A(r). Put s_0 = tau^{1/4}.
 - N_{s_0} <= Ce^{-cr} + 1/t off a negligible event: if dist(o,w) <= sqrt t/2 then u_{s_0}(w) <= Ce^{-cr}; the mass of m_{s_0} beyond sqrt t/2 has negligible mean
   (the walk would need sqrt t/2 steps in time t^{1/4}), then Markov.
 - After s_0: a ring of e changes N by -(de m_s)(de u_s)/2. Since Q is nonincreasing, off a negligible event max m_s <= Q_{s_0}^{1/2} <= beta := C s_0^{-d/4} <= C t^{-1/16} for all s >= s_0
   (this event belongs to F_{s_0}). Jumps are at most beta, and
   d<N> <= (beta/4) sum_e (m(x)+m(y))(de u)^2 ds = (beta/4) sum_x m_s(x) Gam_s(x) ds, where Gam_s(x) = sum_{y~x}(u_s(y)-u_s(x))^2.
 - Z_s = sum_w m_s(w)u_s(w)^2 lies in [0,1] and has drift (1/2) sum_x m_s(x)Gam_s(x), because (d/ds+L)u^2 = Gam/2. So J = int_{s_0}^tau sum m Gam ds satisfies
   E[int_s^tau sum m Gam | F_s] <= 2 for all s. Hence E J^k <= k! 2^k, E e^{J/4} <= 2, and J <= (ln t)^2 off a negligible event.
 - Freedman with x = t^{-1/40}, <N> <= C t^{-1/16}(ln t)^2 and jumps <= C t^{-1/16}: P(N_tau-N_{s_0} > x) <= exp(-c t^{1/80}/(ln t)^2) + negligible.
So A(r) <= Ce^{-cr} + 2t^{-1/40} <= C r^{-(d+1)} for r < r_1.

*Step 4, conclusion.* By Step 2 only rho = dist(o,v)/sqrt t >= 2 is left, with dist(o,v) <= t^2. In m_t(v) = sum_w a(w)b(w) every w has dist(o,w) >= rho sqrt t/2 or dist(v,w) >= rho sqrt t/2.
Steps 2 and 3, for a (from o) and b (from v) at time t/2, give m_t(v) <= C t^{-d/2} rho^{-(d+1)} off a negligible event; union over at most C t^{2d} vertices v. []

## 4. Proof of Theorem 3

**Graph.** T_k = 2^{k^2}, L_k = max(1, floor(c ln T_k)), where 0 < c < 1/ln(b+1). Take a ray o = r_0, r_1, r_2, ... . For k >= 1 attach at r_k a b-ary tree of depth L_k with root r_k.
Identify each of its J = b^{L_k} leaves w with the origin of its own copy Z_w of Z^2. Degrees: leaves 5, inner tree vertices b+1, r_k b+2. Fix k, write T = T_k, L = L_k, n = L+k.
The path from a leaf w to o has n edges. Also (b+2)^k and 2^k are T^{o(1)}.

**Law.** P(f_0 > x) = x^{-p'} for x >= 1, with p < p' < p_b. So f_0 in L^p and f_0 >= 1.

**Idea.** A huge value placed in Z_w keeps f(w) large during about T time units. In that time the rare event "the path edges ring in the right order" happens, and it hands 2^{-n}f(w) to o. There are b^L
leaves but the loss is only 2^n.

**Step 1, the race.** Fix a leaf w and a time s. Let S be the event: the first ring after s at w is on the path edge; the first later ring at the next path vertex is on the next path edge; and so on up to o, all within time 2n.
Values stay >= 0, and a vertex keeps its value until one of its edges rings, so on S some t in (s,s+2n] has f_t(o) >= 2^{-n}f_s(w). Every sending vertex has degree between 4 and b+2; the winners of the races
are independent of the waiting times, whose sum has mean <= n/4. So P(S) >= sig := (1/2)(b+1)^{-L}(b+2)^{-k-1} = T^{-c ln(b+1)-o(1)}, since the L-1 inner tree vertices have degree b+1, the leaf 5 <= b+2 and the k ray vertices b+2. S depends only on the clocks in (s,s+2n].

**Step 2, lower bound at a leaf.** For v in Z_w let h be the process on Z_w with h_0 = d_v, averaging at rings inside Z_w, and h(w) -> h(w)/2 when the tree edge at w rings. By monotonicity f_s >= f_0(v) h_s on Z_w.
Let pk_s(w,v) = E h_s(w): the kernel of the walk on Z^2 (edge rate 1/2) killed at rate 1/2 at w. Then pk <= p (kernel on Z^2) <= C/s. Let Sv(s) = sum_v pk_s(w,v) be the survival probability.
 - Sv(s) >= c_1/ln s. Put rate-1/2 marks on the time the free walk spends at w and decompose at the last mark before 2s:
   1 = Sv(2s) + (1/2)int_0^{2s} p_u(0,0)Sv(2s-u)du <= Sv(s)(1+(1/2)int_0^s p_u(0,0)du) + (1/2)int_s^{2s}p_u(0,0)du.
   As p_u(0,0) ~ 1/(2 pi u), the last term tends to ln2/(4 pi) < 0.06 and the bracket is O(ln s).
 - E h_s(w)^2 <= C/s^2. Without the halvings h only grows, and then h_s(w) <= (Q Q')^{1/2} for two independent Z^2-fragmentations at time s/2, with E Q <= C/s (Nash on Z^2).
 - Let B be the ball of radius sqrt T ln T about w, |B| <= C T ln^2 T, and th = c_2/(T ln^3 T). For s in [T,2T]: the mass outside B is negligible, and vertices of B with pk_s < th carry at most th|B| <= C c_2/ln T.
   So for c_2 small at least c_3 T/ln T vertices v of B have pk_s(w,v) >= th.
 - Let s_i = T+2ni, 0 <= i < I = floor(T/(2n)). Averaging over i: with kap = c_4/ln^3 T, the set V* of v in B with pk_{s_i}(w,v) >= th for at least kap I indices i has |V*| >= c_5 T/ln T. V* is deterministic.
 - For v in V* and such i, Paley-Zygmund gives P(h_{s_i}(w) >= th/2) >= th^2/(4C T^{-2}) >= c/ln^6 T. So U = #{i: h_{s_i}(w) >= th/2} has E U >= c I/ln^9 T, and as U <= I,
   P(U >= n_0) >= c/ln^9 T with n_0 = c I/ln^9 T.

**Step 3, no good leaf is wasted.** For fixed (w,v), {h_{s_i}(w) >= th/2} is in F_{s_i}, and the race event S_i from w at s_i is independent of F_{s_i} and lies in F_{s_{i+1}}. So
P(U >= n_0 and no i has both h_{s_i}(w) >= th/2 and S_i) <= (1-sig)^{n_0} <= exp(-sig n_0), and sig n_0 = T^{1-c ln(b+1)-o(1)}. This beats the union over all at most J|B| pairs (w,v), which is polynomial in T.

**Step 4, good leaves exist.** Let lam = 2^{n+1}(ln T)/th = T^{1+c ln2+o(1)}. Call w good if some v in its V* has f_0(v) >= lam and, for the first such v, U >= n_0. Different leaves use different initial values and
different clocks (those inside Z_w and the tree edge at w), so the events are independent over w, each with probability
>= (c/ln^9 T) min(1,|V*|lam^{-p'})/2. The expected number of good leaves is at least the minimum of T^{c ln b-o(1)} and T^{c ln b+1-p'(1+c ln2)-o(1)}.
As c -> 1/ln(b+1), the second exponent is positive exactly when p' < p_b in the limit. So fix c = c(p') close enough to 1/ln(b+1). Then P(no good leaf) <= exp(-T^{del}) for some del > 0.

**Step 5.** Off an event whose probability is summable in k, there are a good w and an i with f_t(o) >= 2^{-n} lam th/2 = ln T_k for some t in [T_k,2T_k+2n]. By Borel-Cantelli limsup_t f_t(o) = inf a.s. []

Order of quantifiers: c depends on p'. One graph works for all p < p_b: attach at r_k the tree with c replaced by c_k, where c^(1) < c^(2) < ... tends to 1/ln(b+1) and (c_k) takes each value c^(j) infinitely often and no other value.
For given p' use only the k with a suitable value; unboundedness along that subsequence is enough.

## 5. Proof of Proposition 4

Nonamenability gives En(h) >= g|h|^2 with g > 0, so E Q_t <= e^{-gt/2}. Let mu = 0 and truncate at R_t = e^{gt/4} for integer t. The centred part below R_t has E f'_t(o)^2 <= E Q_t R_t E|f_0| <= e^{-gt/4}E|f_0|, summable.
The part above R_t has L^1 norm <= 2E[|f_0|;|f_0|>R_t], with sum over t at most C E|f_0|(1+log^+|f_0|) < inf. Markov, Borel-Cantelli and (R) finish the proof. []
