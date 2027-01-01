# A graph with t_par/t_seq >= c log log n for every large n

[1] is arXiv:1808.09219. log = log_2, ln is natural.

**Theorem.** For every J >= 4 and every integer n with V_J + K_{J+1} <= n <= V_J + 2K_{J+2} (notation below) there is a connected n-vertex graph G with

    t_seq(G) <= 114 M²,   t_par(G) >= (J-3) M²/66,   M = n - V_J,

so t_par(G)/t_seq(G) >= (J-3)/7524, and log log n <= J+3. These ranges cover every n >= V_4 + K_5. Consequently ρ(n) = max_G t_par(G)/t_seq(G) >= (log log n)/15048 for all n >= 16.

**Process.** Simple random walk; n particles start at the origin o, and one settles at o at time 0. A particle settles at the first vacant vertex it meets; ties in the parallel process are broken by index. Every particle follows its own infinite walk, and these walks are independent. t_seq, t_par are the maxima over o of E τ_seq, E τ_par. F_t is the history of the parallel process up to time t. T_A is the hitting time of A.

## 5.1 The graph and the sizes

K_i = 2^{2^i}, so K_{i+1} = K_i². Let K_{J+1} <= M <= 2K_{J+2}. G is a chain of cliques Q_1,...,Q_{J+1} with |Q_i| = K_i for i <= J and |Q_{J+1}| = M. Write B = Q_{J+1}, V_j = Σ_{i<=j} K_i for j <= J, V_{J+1} = V_J + M = n. For 1 <= i <= J, *link i* is a matching of 2^i edges between U_i ⊂ Q_i and D_{i+1} ⊂ Q_{i+1}, with U_i ∩ D_i empty for 2 <= i <= J.

*The matchings fit.* For i = 1, |U_1| = 2 <= 4. For 2 <= i <= J, |D_i|+|U_i| = 2^{i-1}+2^i <= 2^{i+1} <= 2^{2^i} = K_i. In B, |D_{J+1}| = 2^J < K_{J+1} <= M, so B\D_{J+1} is not empty.

*Degrees.* A vertex of a clique of size K (K = K_i or M) has degree K if it lies in a link and K-1 otherwise. No vertex lies in two links.

*Sizes.* (S1) V_j <= 2K_j for j <= J, as K_{i-1} <= K_i/4. (S2) V_J <= 2K_J <= K_J² = K_{J+1} <= M, so V_{J+1} <= 2M. (S3) Σ_{l>=j} 1/|Q_l| <= (4/3)/|Q_j|, because each size is at least 4 times the previous one (M >= K_{J+1} >= 4K_J).

*Edges.* As Σ_{i<=J} K_i² = Σ_{i=2}^{J+1} K_i,

    2|E| = Σ_{i<=J} K_i(K_i-1) + M(M-1) + 2Σ_{i<=J} 2^i = M² - M + K_{J+1} - K_1 + 2^{J+2} - 4 <= M² + 2^{J+2} <= 2M².

*All n are covered.* For given J, n = V_J+M runs through all integers in I_J = [V_J+K_{J+1}, V_J+2K_{J+2}]. The next interval starts at V_{J+1}^*+K_{J+2} with V_{J+1}^* = V_J+K_{J+1}, and V_J+K_{J+1}+K_{J+2} <= V_J+2K_{J+2}. So consecutive intervals overlap. Also n <= V_J+2K_{J+2} <= 3K_{J+2} <= K_{J+2}² = 2^{2^{J+3}}, so log log n <= J+3.

*Symmetry.* For each link l, every permutation of its edges is induced by an automorphism that permutes U_l and D_{l+1} accordingly and fixes all other vertices: U_l is disjoint from D_l, and D_{l+1} from U_{l+1}, so no other link is disturbed. It maps every Q_i to itself.

## 5.2 Hitting times from above

**Lemma 2'.** For J >= 1: E_x T_u <= 16 M² 2^{-j} for every u in Q_j, 1 <= j <= J+1, and every x.

*Proof.* (a) Let x ∈ Q_i, i >= j. Construct a unit flow from x to u. It crosses each link l, j <= l < i, with 2^{-l} on every edge (energy 2^{-l}). Inside a clique of size K it has to move a probability distribution μ to another one ν. With d = μ-ν, put flow (d(y)-d(z))/K on each edge yz; the net flow out of y is d(y), as Σd = 0, and the energy is Σ_{y<z}(d(y)-d(z))²/K² = ||d||²/K <= 2/K. So the effective resistance is at most Σ_{l>=j} 2^{-l} + Σ_{l>=j} 2/|Q_l| <= 2·2^{-j} + 4/|Q_j| <= 4·2^{-j}, where 2^{j+1} <= 2^{2^j} <= |Q_j| was used. By the commute time identity E_xT_u <= 2|E|·4·2^{-j} <= 8M²2^{-j}.

(b) Let x ∈ Q_i, i < j. The time to reach Q_j only involves the graph formed by Q_1,...,Q_{j-1} and link j-1, with Q_j merged to one vertex. Its doubled number of edges is at most Σ_{l<j} K_l² - Σ_{l<j} K_l + 2Σ_{l<j} 2^l <= K_j + 2^{j+1} <= 2K_j, and the resistance between x and the merged vertex is at most Σ_{l>=1} 2^{-l} + Σ_{l>=1} 2/K_l < 2, by a flow as in (a). So the mean time is at most 4K_j. Here K_j <= K_{J+1} <= M for all j <= J+1, and M >= 2^{2^{J+1}} >= 2^{j}, so 4K_j <= 4M <= 8M²2^{-j}. From the first vertex of Q_j apply (a). ∎

## 5.3 t_seq <= 114 M² for J >= 3

Let o be any origin. When a particle is released, let j be the largest index for which Q_j has a vacant vertex, and let u be one such vertex. Both are determined by the earlier particles, so the walk of the new particle is independent of them. Its length is at most T_u. Put h = 32M²2^{-j}. By Lemma 2' and Markov's inequality P_x(T_u > h) <= 1/2 for every x, and, T_u being an integer, {T_u > h} = {T_u > ⌊h⌋}. So P(T_u > lh) <= 2^{-l} for integers l >= 0, and

    P(length > yM²) <= 2^{-⌊y2^j/32⌋} <= 2·2^{-y2^j/32}.

A particle with index j settles in Q_1 ∪ ... ∪ Q_j. So there are at most V_j <= 2·2^{2^j} of them if j <= J, and at most V_{J+1} <= 2M <= 4K_{J+2} = 4·2^{2·2^{J+1}} if j = J+1. This gives

    P(τ_seq > yM²) <= 4 Σ_{j<=J} 2^{2^j(1-y/32)} + 8·2^{2^{J+1}(2-y/32)}.

Bound the probability by 1 for y <= 64 and integrate:

    E τ_seq/M² <= 64 + (128/ln 2) Σ_{j>=1} 2^{-2^j}2^{-j} + (256/ln 2) 2^{-(J+1)} <= 64 + 26.1 + 23.1 < 114.

The last term is the only place where M may be much larger than K_{J+1}: the exponent 2 - y/32 in place of 1 - y/32 vanishes at y = 64, which is where the integration starts.

## 5.4 Reaching Q_j from B

**Lemma 3'.** Let J >= 3, 1 <= j <= J, s_j = ⌊M²/2^{j+3}⌋. For every b in B, P_b(T_{Q_j} <= s_j) <= 1/4.

*Proof.* Let D = D_{J+1}. For y ∈ B let e(y) be the probability that the walk from y hits Q_j before it returns to B. It vanishes on B\D and is a constant e on D by symmetry. Σ_{y∈D} deg(y)e(y) is the effective conductance between B and Q_j, which is at most the size 2^j of the cut formed by link j. As deg(y) = M and |D| = 2^J, e <= 2^{j-J}/M.

Let g be the expected number of visits to D at times < s_j. A visit at time t >= 1 comes either from B, which has conditional probability at most 2^J/(M-1) per step, or from U_J. A step from U_J to D is preceded by a step from D to U_J, different ones for different visits, since the walk starts in B. Each visit to D is followed by such a step with probability 1/M. So g <= 1 + s_j2^J/(M-1) + g/M, that is g <= (M/(M-1))(1+s_j2^J/(M-1)). If T_{Q_j} <= s_j, then some visit to D at a time < s_j is the start of an excursion that hits Q_j before it returns to B. By the Markov property and a union bound the probability is at most

    e g <= (1/(M-1)) (2^{j-J} + s_j2^j/(M-1)) <= 1/(M-1) + (1/8)(M/(M-1))² <= 1/4,

as s_j2^j <= M²/8 and M >= K_4 = 65536. ∎

**Lemma 4'.** Let 2 <= j < i <= J and x ∈ Q_i. Then P_x(hit B before Q_j) >= 1/3.

*Proof.* Let h(y) be this probability from y, so h = 1 on B, h = 0 on Q_j. It is the voltage in the network with unit conductances. Let I be the total current from B to Q_j. Then I <= 2^j (cut link j), and shorting every clique gives I <= 1/Σ_{l=j}^J 2^{-l} = 1/(2^{1-j}-2^{-J}). By symmetry every edge of link l, j <= l <= J, carries I/2^l, so h drops by I/2^l along it. For y,z in Q_l, j < l <= J, reciprocity gives |h(y)-h(z)| <= I·R(y,z), where R is the effective resistance with B and Q_j each shorted; R(y,z) <= 2/K_l, the value in the clique alone. Follow the links J, J-1, ..., i and the cliques Q_J,...,Q_i from B to x:

    1-h(x) <= I Σ_{l=j+1}^J 2^{-l} + I Σ_{l=j+1}^J 2/K_l <= (2^{-j}-2^{-J})/(2^{1-j}-2^{-J}) + 2^j·4/K_{j+1} <= 1/2 + 1/16.

The last step uses j >= 2: 2^j·4/2^{2^{j+1}} <= 16/256. So h(x) >= 7/16 > 1/3. (M does not enter.) ∎

**Lemma 5'.** Let J >= 3, 3 <= j <= J, t_j = 2^{j-3}s_j. For every x in Q_{j+1} ∪ ... ∪ Q_{J+1}, P_x(T_{Q_j} > t_j) >= (1/3)K_j^{-1/4}. Moreover t_j >= M²/65.

*Proof.* Let f_m = min_{b∈B} P_b(T_{Q_j} > m s_j), f_0 = 1. By Lemma 3' the walk from b has not hit Q_j at time s_j with probability >= 3/4. It is then in B or in some Q_i, j < i <= J, as it must pass Q_j to get further down. From there it reaches B before Q_j with probability >= 1/3 (Lemma 4', or trivially if it is in B, which is always the case for j = J up to that step), and from B it survives m s_j more steps with probability >= f_m. So f_{m+1} >= f_m/4 and f_m >= 4^{-m}. For m = 2^{j-3}, 4^{-m} = 2^{-2^j/4} = K_j^{-1/4}. For x outside B use Lemma 4' once more. Finally t_j >= 2^{j-3}(M²2^{-j-3}-1) = M²/64 - 2^{j-3} >= M²/65, since 4160·2^{J-3} <= 2^{2^{J+2}} <= M². ∎

## 5.5 The cliques fill in order

Parallel process from an origin o ∈ B\D_{J+1}. For 0 <= j <= J let η_j be the first time at which Q_{j+1} is fully occupied, and η_{J+1} = 0. For 1 <= j <= J let G_j be the event that no unsettled particle has entered Q_j by time η_j (equivalently, Q_j is vacant at time η_j), and A_j = G_j ∩ ... ∩ G_J; A_{J+1} is the sure event.

A particle reaches Q_i only through Q_{i+1},...,Q_J. So on A_j, for each i with j <= i <= J, all of Q_1,...,Q_i is vacant at time η_i, hence η_J < η_{J-1} < ... < η_{j-1}. At time η_j the cliques Q_{j+1},...,Q_{J+1} are full and Q_1,...,Q_j are vacant. So exactly V_j particles are unsettled, all of them in Q_{j+1} ∪ ... ∪ Q_{J+1}.

**Lemma 6'.** Let 1 <= j <= J and K = |Q_{j+1}| (so K = K_{j+1} if j < J, and K = M if j = J). Then P(A_{j+1}\G_j) <= 2.4·2^j(1+ln K)/(K-1).

*Proof.* Let Q = Q_{j+1}. At all times >= η_{j+1}, on A_{j+1}, at most V_{j+1} <= 2K particles are unsettled ((S1), (S2); for j = J this is n <= 2M). On A_{j+1}\G_j consider the first entrance to Q_j, in the step from t to t+1 <= η_j. Q is not full at time t, hence not at time t-1. At time t the entering particle, which is unsettled, is in D_{j+1}. So t >= 1: for j = J it started at o ∉ D_{J+1}, and for j < J no unsettled particle is in Q at any time <= η_{j+1}. At time t-1 it was in Q: the neighbours of D_{j+1} lie in Q and Q_j, and Q_j has not been entered. So t-1 >= η_{j+1} (for j < J even >).

Fix a time t-1 >= η_{j+1} at which Q has k >= 1 vacancies, and let R be the number of unsettled particles in Q then. Given F_{t-1}, the probability that one of them steps to D_{j+1} and then crosses to Q_j is at most R·(2^j/(K-1))·(1/K). On the other hand, all unsettled particles are on occupied vertices, and each one in Q steps to a given vacancy of Q with probability >= 1/K, independently. So each vacancy is filled at step t with probability >= 1-(1-1/K)^R >= 1-e^{-R/K}. Let Φ(k) = 1+1/2+...+1/k, Φ(0) = 0. Then Φ(k)-Φ(k-d) >= d/k, and the expected decrease of Φ(number of vacancies of Q) in step t is at least 1-e^{-R/K} >= (R/K)/2.4, by concavity and R/K <= 2, (1-e^{-2})/2 > 1/2.4. So the crossing probability is at most 2.4·2^j/(K-1) times the expected decrease. The event A_{j+1} is in F_{η_{j+1}}, so one can sum over all t-1 >= η_{j+1}. The total decrease is at most Φ(K) <= 1+ln K. ∎

The bound decreases in K, so for j = J it is at most its value at K = K_{J+1}. As A_3^c ⊂ ∪_{j=3}^J (A_{j+1}\G_j),

    P(A_3^c) <= Σ_{j>=3} 2.4·2^j(1+2^{j+1} ln 2)/(2^{2^{j+1}}-1) < 0.004.

## 5.6 t_par >= (J-3) M²/66 for J >= 4

Let 4 <= j <= J. Condition on F_{η_j}, on the event A_j. The V_j unsettled particles have independent walks from vertices of Q_{j+1} ∪ ... ∪ Q_{J+1}. If η_{j-1}-η_j <= t_j, then K_j different ones settle in Q_j within t_j steps. So the number Z of walks that do not hit Q_j within t_j steps is at most V_j-K_j = V_{j-1} <= 2K_{j-1} = 2K_j^{1/2}. But Z is a sum of V_j >= K_j independent indicators with probabilities >= K_j^{-1/4}/3 (Lemma 5'), so E Z >= K_j^{3/4}/3 >= 1365, and 2K_j^{1/2} <= K_j^{3/4}/6 <= E Z/2 because K_j^{1/4} >= 16. By Chebyshev P(Z <= E Z/2) <= 4/E Z < 0.003. So P(A_3, η_{j-1}-η_j <= t_j) < 0.003.

On A_3, τ_par >= η_3 - η_J = Σ_{j=4}^J (η_{j-1}-η_j) with all terms positive. Therefore

    E τ_par >= Σ_{j=4}^J t_j (P(A_3) - 0.003) >= 0.99 (J-3) M²/65 >= (J-3) M²/66.

## 5.7 Conclusion

With 5.3, t_par(G)/t_seq(G) >= (J-3)/(66·114) = (J-3)/7524 for every J >= 4 and every n ∈ I_J, and the I_J, J >= 4, cover all n >= V_4+K_5. If J >= 9, then J-3 >= (J+3)/2 >= (log log n)/2, and the ratio is at least (log log n)/15048. If 16 <= n < V_9+K_{10}, then n < 2K_{10}, log log n < 11, and ρ(n) >= 1, since τ_par stochastically dominates τ_seq [1, Theorem 4.1]. ∎
