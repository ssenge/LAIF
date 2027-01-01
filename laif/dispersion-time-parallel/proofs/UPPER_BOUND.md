# The parallel dispersion time is O(t_seq log log n) on every graph

**Theorem A.** There is an absolute constant C such that for every connected graph G with n >= 16 vertices and every origin v,

    E τ_par^v <= C t_seq(G) log log n,      hence   t_par(G) <= C t_seq(G) log log n.

**Theorem B.** ρ(n) = max t_par/t_seq over connected n-vertex graphs satisfies ρ(n) = Θ(log log n).
(Upper bound: Theorem A. Lower bound: [LOWER_BOUND.md](LOWER_BOUND.md).)

[1] is arXiv:1808.09219. The bound t_par = O(t_seq log n) is [1, Theorem 1]; it holds there for each origin separately, while Theorem A has the maximum over the origins on the right.

## 0. Conventions

Simple random walk; log = log_2. T = t_seq(G) = max_v E τ_seq^v >= 1. For a nonempty set A, T_A is the hitting time (0 if the walk starts in A). Walkers 1,...,n start at v; walker 1 settles at v at time 0.
U_k (1<=k<=n-1) is the vacant set of the sequential process from v after n-k walkers have settled, so |U_k|=k and U_k decreases as k decreases. By Markov, P(τ_seq^x > t) <= 1/2 for all x and all t >= 2T.
Fix λ = 2^{-14}.

## 1. Labels: the parallel process contains all U_k

Give the particles the labels 1,...,n, and run the parallel process with this rule: if a particle with label i arrives at a vertex where a larger label i' is settled, then i settles there and i' becomes unsettled and moves from the next step on. If several unsettled labels meet at a vertex, the smallest one (the settled one included) stays. Ignoring labels, this is the ordinary parallel process: every unsettled particle makes an independent uniform step, and exactly one particle stays at each vertex once it is visited.

**Lemma 1.** For every m, the particles with labels <= m form a parallel process with m particles. Let A_m be the set of vertices on which they finally settle. Then (A_m)_m has the law of the sequence of occupied sets of the sequential process. In particular V\A_{n-k} has the law of U_k.

*Proof.* Labels <= m never notice larger labels, which gives the first claim. Attach to label m an independent infinite walk Y^m, and let label m use the next step of Y^m each time it moves. It pauses at a vertex y if no smaller label is settled there, and it leaves y again if and only if a smaller label arrives at y later, that is, iff y ∈ A_{m-1}. So its final vertex is the first vertex of Y^m outside A_{m-1}. The set A_{m-1} depends on Y^1,...,Y^{m-1} only. This is the recursion that defines the sequential process with walks Y^1, Y^2, .... ∎

## 2. From every start, a large set is hit quickly

**Lemma 2.** Let A be a nonempty vertex set, m = n-|A|, x any vertex, t >= 2T. Then P_x(T_A > t) <= (2m+4)/n.

*Proof.* Run the sequential process from the origin x with independent walks W_1,...,W_n. If τ_seq^x <= t, then each vertex of A is settled by a different walker, whose walk visits A by time t. So at most m of the walks miss A up to time t. This has probability >= 1/2. The number of walks that miss A is Bin(n,q), q = P_x(T_A>t). With y = nq, Chebyshev gives P(Bin <= y-2√y) <= 1/4 (y>0). So m > y-2√y >= y/2-2. ∎

This is the place where the maximum over all origins in t_seq is used.

## 3. Sequential vacant sets are hit quickly from every start

For a nonempty set W and 0<q<1 let θ_q(W) = min{integer t>=1 : P_x(T_W > 2t) <= q for all x}. If W ⊂ W' then θ_q(W') <= θ_q(W). By the Markov property,

    P_x(T_W > 2 l θ_q(W)) <= q^l   for all x and integers l>=0.                                  (1)

**Lemma 3.** Put q_k = 1/(8√k). There are absolute n_0, C_1 with E θ_{q_k}(U_k) <= C_1 T for all n>=n_0, every origin v and 1<=k<=√n.

*Proof.* Fix real t >= 2T.

(a) *From v.* Let p(U) = P_v(T_U>t). Then P(p(U_k) > λ/k) <= (2/λ) P(τ_seq^v>t). Indeed, given U_k with p(U_k)>λ/k, each of the k remaining walkers fails to hit U_k within t with probability >λ/k, independently, and a walker that fails has a length >t, since it settles in U_k. So the conditional probability of τ_seq^v>t is at least 1-(1-λ/k)^k >= 1-e^{-λ} >= λ/2.

(b) *The set of bad starts is small.* Put a = √(λ/k). For a set U of size k with p(U) <= λ/k let X(U) = {x : P_x(T_U>t) >= a}; it is disjoint from U. Let r = P_v(T_{X(U)} < T_U, T_{X(U)} <= t). By the strong Markov property at T_{X(U)}, λ/k >= p(U) >= a r, so r <= a.
Suppose τ_seq^v <= t and U_k = U. The first n-k walkers settle on V\U, and U is vacant during all their walks. For each x ∈ X(U) the walker that settles at x has therefore reached X(U) before U and by time t. These are |X(U)| different walkers out of n-k. For a fixed U the number of walks with this property is Bin(n-k,r), of mean <= na. By the Chernoff bound P(Bin >= R) <= 2^{-R} for R >= 6·mean, the event |X(U)| >= 6na has, for a fixed U with |X(U)| >= 6na, probability <= 2^{-6na}. As k<=√n, 6na = (6/128) n/√k >= (3/64) n^{3/4}, and there are at most 2^{√n log n} sets U. So for large n, outside an event of probability <= 2^{-n^{3/5}},

    τ_seq^v <= t and p(U_k) <= λ/k   imply   |X(U_k)| < 6na.

(c) *From every start.* In that case let Z = V\X(U_k) ⊃ U_k. From any x: by Lemma 2 the walk misses Z up to time t with probability <= (12na+4)/n; from the first vertex of Z it misses U_k for t more steps with probability <a. So, as 4/n <= a for large n,

    sup_x P_x(T_{U_k}>2t) <= 13a+4/n <= 14a = (14/128)/√k <= q_k.

Together: P(θ_{q_k}(U_k) > ⌈t⌉) <= (1+2/λ) P(τ_seq^v>t) + 2^{-n^{3/5}} for all t>=2T.
Since E_xT_u <= n³ always, θ_{q_k}(W) <= 5n⁴ for every W of size k. Integrating over t,

    E θ_{q_k}(U_k) <= 2T+1+(1+2/λ) E τ_seq^v + 5n⁴ 2^{-n^{3/5}} <= C_1 T. ∎

## 4. One stage, and the end of the proof of Theorem A

Let t(m) be the first time at which all labels <= m are settled. So t(1)=0 and t(n)=τ_par^v.

**Lemma 4.** Let n>=n_0, 1<=k'<=√n and k' < k <= n-1 with k < (k'+1)². Then E[t(n-k')-t(n-k)] <= 9 C_1 T. Also E[t(n)-t(n-1)] <= 3 C_1 T.

*Proof.* Let F be the history up to the stopping time t(n-k). Look only at labels <= n-k'. At time t(n-k) at most k-k' of them are unsettled. From then on ignore labels: we have a parallel process P with at most k-k' moving particles ("tokens") at some positions y_i, and given F the tokens have independent walks Z_i from y_i. If several tokens reach a vacant vertex together, the one with the smallest index settles. This does not change the law of the remaining time nor of the final vacant set V_f, which has the law of U_{k'} by Lemma 1.

For a token i let P^{-i} be the same process, with the same walks, without token i, and let V^{-i} be its final vacant set, |V^{-i}| = k'+1. Let ρ_i be the time (after t(n-k)) at which token i settles in P.

(a) *ρ_i <= T_{V^{-i}}(Z_i).* Up to ρ_i the other particles behave in P and P^{-i} in the same way. So before time ρ_i, Z_i sees only vertices that are occupied in P^{-i} at that time, and these are not in V^{-i}.

(b) *V_f ⊂ V^{-i}.* Each token keeps its own walk and uses it at the same times in both processes, and ties are broken by the same rule. At every time, P is P^{-i} plus either one extra moving particle or one extra occupied vertex. This holds at the start. If the extra moving particle settles at a vertex w, w becomes the extra occupied vertex. If particles reach w in P^{-i}, one of them settles there and it is the new extra moving particle in P. If the extra moving particle and others reach a vacant vertex together, w becomes occupied in both processes and one extra moving particle remains or, if the extra one is alone, the previous case applies. So the occupied set of P always contains that of P^{-i}.

(c) V^{-i} is a function of F and the walks Z_j, j≠i, so *given F it is independent of Z_i*. Write q=q_{k'}, θ=θ_q. By (a) and (1), given F and V^{-i}, P(ρ_i > 2lθ(V^{-i})) <= q^l, so

    E[(ρ_i - 8θ(V^{-i}))^+ | F, V^{-i}] <= 2θ(V^{-i}) Σ_{l>=4} q^l <= 4 q⁴ θ(V^{-i}),   so   E(ρ_i - 8θ(V^{-i}))^+ <= 4q⁴ E θ(V^{-i}) <= 4q⁴ E θ(V_f),

where θ(V^{-i}) <= θ(V_f) pointwise by (b). Since max_i ρ_i <= 8 max_i θ(V^{-i}) + Σ_i (ρ_i-8θ(V^{-i}))^+,

    E[t(n-k')-t(n-k)] <= E θ(V_f) · (8+4k q⁴),    4k q⁴ <= 16k'²/(4096 k'²) < 1.

With Lemma 3 this is <= 9C_1T. For the last claim, U = V\A_{n-1} is known at time t(n-1), at most one particle is unsettled, and it only has to hit U; by (1) with q=1/8 the mean time is <= 2θ(U)/(1-1/8) <= 3θ(U), and U has the law of U_1. ∎

**Proof of Theorem A.** For n >= n_0 put k_0 = n-1, k_{j+1} = ⌊√k_j⌋ until k_J = 1. Then k_1<=√n, k_j < (k_{j+1}+1)², and J <= log log n + 1 (stages with k_{j+1}=k_j do not occur before 1 is reached). As t(n-k_0)=t(1)=0,

    E τ_par^v = Σ_{j<J} E[t(n-k_{j+1})-t(n-k_j)] + E[t(n)-t(n-1)] <= 9C_1 T (log log n + 2).

For 16 <= n < n_0 there are finitely many graphs, and the ratio is finite. ∎

**Remarks.**
- Why no union bound is needed in Lemma 4: the final vacant set depends on the walks, but the one *without token i* does not depend on the walk of i and contains it. This also avoids any loss from heavy tails of τ_seq.
- The proof uses of the walk only the Markov property and E_xT_u <= poly(n). So it holds for lazy walks too.
- Lemma 3 gives a structural fact: with probability >= 1/2 the sequential vacant set of size k<=√n has P_x(T_{U_k} > C s T) <= k^{-s/2} for all x and all integers s>=1. It removes the hypothesis on H* in Theorem 3 of [PROOFS.md](PROOFS.md) by replacing "all sets" by "the sets that occur".

## 5. Lower bound for all large n

The proof that some graph has t_par >= c t_seq log log n, for every large n, is in [LOWER_BOUND.md](LOWER_BOUND.md). With Theorem A this gives Theorem B.
