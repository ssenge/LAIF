# Parallel against sequential dispersion time

[1] is arXiv:1808.09219.

**Conventions.** Simple random walk; n particles on a connected n-vertex graph G, all started at the origin v; the first settles at v at time 0; a particle settles at the first unoccupied vertex it meets; ties in the parallel process are broken by index. Attach to each particle an infinite walk (it is followed until the particle settles); these walks are independent. t_seq, t_par are the maxima over v of the expected dispersion times τ_seq, τ_par; t_cov is the worst expected cover time. ln is natural. C, C_1, ... are absolute constants. Always E τ = ∫_0^∞ P(τ>t) dt.

**Theorem 1 (path).** For the path P_n, as n -> infinity,

    t_seq = (8/π²) n² (ln n - ln ln n + O(1)),   t_par = (8/π²) n² (ln n + O(1)),
    t_par - t_seq = (8/π²) n² (ln ln n + O(1)),   t_cov <= (5/4) n².

So for every constant λ, t_par <= t_seq + λ t_cov fails on P_n for all large n (Conjecture 7.2 of [1] is λ = 1). The threshold n_0 is not computed.

**Theorem 2 (ratio of order log log n).** There are graphs G_J (J = 1, 2, ...), with n vertices and J+1 <= log_2 log_2 n <= J+2, and a number N = 2^(2^(J+1)) with

    t_seq(G_J) <= 100 N²   (J >= 3),      t_par(G_J) >= (J-3) N²/66   (J >= 4).

So t_par/t_seq >= (J-3)/6600 -> infinity: the answer to Open Problem 2 is no. The order is exact on this family: t_par(G_J) = Θ(t_seq(G_J) log log n).

**Theorem 3 (upper bound, every graph; a variant of [1, Theorem 3.3]).** Let H*(k) = max over vertex sets U with |U| >= k and over x of E_x[T_U]. With m_0 = n-1, m_{i+1} = floor(m_i/2), for every origin v

    E τ_par <= 24 Σ_{i: m_i >= 1} H*(ceil(m_i/2)).

Hence if H*(k) <= A t_seq/ln(k+1) for all k, then t_par <= C A t_seq ln ln n (n >= 16). The bound O(t_seq log log n) without such a hypothesis is in [UPPER_BOUND.md](UPPER_BOUND.md).

---

## 1. Proof of Theorem 1

Write c(b) = cos(π/(2b)), φ_b(x) = cos(πx/(2b)), ℓ(t) = π² t/(8n²).

**Lemma 1.** Let T_k be the first time the walk on Z hits {-k,k}, from any x in (-k,k). Then P_x(T_k>t) <= 4 exp(-π² floor(t)/(8k²)) for real t>=0, and P_0(T_k>t) >= c(k)^t for k>=2 and integer t.

*Proof.* Diagonalizing the walk on {1,...,2k-1} killed at 0 and 2k,

    P(T_k>t) = Σ_{j odd, j<2k} (1/k) sin(πjx'/2k) cot(πj/4k) cos^t(πj/2k),   x' = x+k,

and cot(u) <= 1/u gives |term| <= (4/(πj)) |cos(πj/2k)|^t. Pair j with 2k-j (equal |cos|; 1/(2k-j) <= 1/j for j<=k): P <= (8/π) Σ_{j odd <=k} (1/j)|cos(πj/2k)|^t. Since (ln cos)'' <= -1, we have cos(aj)/cos(a) <= exp(-a²(j²-1)/2) with a = π/2k. For t>=k² the sum is at most c(k)^t Σ_{j odd} exp(-π²(j²-1)/8) <= 1.001 c(k)^t, so P <= 3c(k)^t <= 3exp(-π²t/8k²). (For k=1, T_1=1 and there is nothing to prove.) For t<k² the claimed bound exceeds 4e^{-π²/8} > 1. Lower bound: E[φ_k(X_t);T_k>t] = c(k)^t, because φ_k vanishes at ±k and is an eigenfunction, and φ_k<=1. ∎

On the path, label vertices by offsets 0,...,n-1. The occupied set is always an interval I containing the origin. If I has k<n vertices and contains an end of the path, leaving I is, after reflection at that end, hitting {-k,k} from a point of (-k,k). If I contains no end, I is a set of k consecutive points, which lies inside a translate of (-k,k). In both cases the exit time has tail at most 4exp(-π² t/(8k²)) for every start (with floor(t)).

**Upper bound for t_seq, every origin.** Put t = 1+(8n²/π²)L, so floor(t) >= t-1. Since (1-j/n)^{-2} >= 1+2j/n,

    P(τ_seq>t) <= Σ_{k=1}^{n-1} 4exp(-L n²/k²) <= 4e^{-L} Σ_{j>=1} e^{-2Lj/n} <= 2n e^{-L}/L.

With L_0 = ln n - ln ln n: E τ_seq <= 1+(8n²/π²)(L_0 + 2n e^{-L_0}/L_0), and 2n e^{-L_0}/L_0 = 2ln n/(ln n - ln ln n) <= 2e/(e-1) < 3.2. So t_seq <= 1+(8n²/π²)(ln n - ln ln n + 3.2).

**Lower bound for t_seq.** Origin 0. The particles released when k >= n - n/ln n vertices are occupied number at least n/ln n - 2, have independent lengths, and the length with k occupied is distributed as T_k from 0. For ℓ <= ln n and t=(8n²/π²)ℓ, -ln c(k) <= π²/(8k²)+1.02/k⁴ and n²/k² <= 1+3/ln n (n large) give c(k)^t >= e^{-ℓ-4}. So P(τ_seq<=t) <= exp(-(n/ln n-2)e^{-ℓ-5}) (the extra factor covers rounding of t), and integrating over ℓ in [0, L_0] gives E τ_seq >= (8n²/π²)(L_0 - C).

**Upper bound for t_par, every origin.** If τ_par>t, some vacant vertex remains, so an end of the path is vacant, and some unsettled particle's walk has not hit that end. By Lemma 1 (k=n-1) and a union bound, P(τ_par>t) <= 8n exp(-π²(t-1)/(8n²)), so E τ_par <= (8n²/π²)(ln n + C).

**Lower bound for t_par.** Origin 0. Notation: a_t = number of occupied vertices at time t, so the occupied set is {0,...,a_t-1}; m_t = n-a_t, which is also the number of unsettled particles, at positions x_i <= a_t-1; τ=τ_par. In one step positions stay <= a_t, so at most one particle settles per step, at offset a_t. Fix β=1/400, B=ceil(βn), b_t=max(a_t,B), and

    M_t = Σ_{unsettled i} φ_{b_t}(x_i),   P_t = Π_{s<t} c(b_s)^{-1},   Y_t = P_t M_t.

*One step.* Let M'_{t+1} be the sum of φ_{b_t}(x_i') over all m_t moved particles, including one that settles now. Then E[M'_{t+1}|F_t] = c(b_t)M_t, including particles at 0, which step to 1. The conditional variance is at most Σ_i sin²(πx_i/2b_t) sin²(π/2b_t) <= m_t π²/(4b_t²). Moreover

    M_{t+1} >= M'_{t+1} - φ_B(a_t) 1[a particle settles and a_t<B],

since φ_b(x) is nondecreasing in b for 0<=x<=b, and the settling particle contributes φ_{b_t}(a_t), which is 0 if a_t>=B. Let σ = min{t: a_t>=B} <= τ. The total weighted loss is at most P_σ Σ_{y<B} φ_B(y), and the sum without y=0 (occupied from the start) is at most 2B/π. As M_0=n-1,

    Y_t >= n-1-(2B/π)P_σ+S_t  (t<=τ),   S_t = Σ_{s<t} P_{s+1}(M'_{s+1}-c(b_s)M_s), a martingale.   (1)

*Event E_1 = {σ <= σ*}, σ*=4B².* If a_{σ*}<B, offset B is vacant at time σ*, so every particle whose walk has hit B by then has settled below B: at most B particles. Each of the n-1 walks has hit B by σ* with probability >= 1-4e^{-π²/2} > 0.97, independently, so P(E_1^c) <= e^{-cn}. On E_1, ln P_σ <= 4B²(π²/(8B²)+1.02/B⁴) < 5 for large n, and the loss in (1) is at most 95B <= n/4 for large n.

*Event E_2 = {Σ_i T_i <= C_0 n³}*, T_i the time at which walk i hits offset n-1. By Lemma 1, E exp(T_i/n²) <= C, so P(E_2^c) <= e^{-n} for suitable C_0. If i is unsettled at time s<τ then offset n-1 is vacant, so T_i>s. Hence

    Σ_{s<τ} m_s <= Σ_i T_i,     E[m_s 1(s<τ)] <= 4n e^{-ℓ(s)}.                         (2)

*Size of P_t on E_2.* We have 1/b_s²-1/n² <= C m_s/n³: if m_s<=n/2 then b_s>=a_s>=n/2 and (n²-a_s²)/(a_s²n²) <= 8m_s/n³; otherwise use b_s>=βn and m_s/n>1/2. So by (2), for t<=τ and t<=n² ln n, on E_2: P_t <= C_1 e^{ℓ(t)}.

*Second moment.* P_{t+1} is F_t-measurable. Let ρ be the first t with P_{t+1}>C_1e^{ℓ(t+1)}. For the stopped martingale, by (2),

    E S²_{t∧ρ∧τ} <= Σ_{s<t} C e^{2ℓ(s)} E[m_s1(s<τ)]/n² <= Σ_{s<t} C e^{ℓ(s)}/n <= C_2 n e^{ℓ(t)}.

*Conclusion.* Let t <= (8n²/π²)ln n (< n² ln n). If τ<=t then Y_τ=0, and on E_1∩E_2 we have ρ>=τ and, by (1), S_τ <= -0.7n. Chebyshev: P(τ<=t) <= 2e^{-cn}+C_3e^{ℓ(t)}/n. So

    E τ >= (8n²/π²) ∫_0^{ln n} (1-2e^{-cn}-C_3e^{ℓ}/n) dℓ >= (8n²/π²)(ln n - C).

**Cover time.** From offset x with N=n-1: the walk reaches an end in mean time x(N-x) <= N²/4, then the other end in mean time N². So t_cov <= 5N²/4. This proves Theorem 1. ∎

---

## 2. Proof of Theorem 2

**The graph.** K_i = 2^(2^i), so K_{i+1}=K_i². G_J is a chain of cliques Q_1,...,Q_{J+1}, |Q_i|=K_i. For 1<=i<=J, *link i* is a matching of 2^i edges between U_i ⊂ Q_i and D_{i+1} ⊂ Q_{i+1}, with U_i ∩ D_i empty (possible: 2^i+2^{i-1}<=K_i). Write B=Q_{J+1}, N=K_{J+1}, V_j=Σ_{i<=j}K_i; then V_j<=2K_j, n=V_{J+1}<=2N. Vertices of Q_i have degree K_i-1 or K_i. Let E be the edge set: for J>=3, N(N-1) <= 2|E| <= 2N². The edges of each link are permuted by automorphisms that fix every Q_i as a set.

### 2.1 Hitting times

**Lemma 2.** E_x T_u <= 16 N² 2^{-j} for u in Q_j, 1<=j<=J+1, and every x.

*Proof.* (a) x in Q_i, i>=j. Build a unit flow from x to u: across link l it uses all 2^l edges equally (energy 2^{-l}); inside a clique of size K, to move a distribution μ to ν, put flow (d(y)-d(z))/K on the edge yz, d=μ-ν, with energy at most ||d||²/K <= 2/K. So the effective resistance is at most Σ_{l>=j}2^{-l}+Σ_{l>=j}2/K_l <= 2·2^{-j}+4/K_j <= 4·2^{-j}, and E_xT_u <= 2|E|R <= 8N²2^{-j}.
(b) x in Q_i, i<j. First reach Q_j. This only involves the graph on Q_1,...,Q_{j-1} and link j-1, with Q_j merged to one vertex. Its doubled edge number is at most Σ_{l<j}K_l²+2Σ_{l<j}2^l <= 4K_j, and the resistance is at most Σ2^{-l}+Σ2/K_l <= 2. So the mean time is at most 8K_j <= 8N <= 8N²2^{-j}. Add (a). ∎

### 2.2 t_seq <= 100N²

Any origin. Suppose a particle is released when j is the largest index such that Q_j has a vacant vertex u. Its length is at most T_u, and by Lemma 2 and Markov's inequality on blocks of length 32N²2^{-j}, P(length>yN²) <= 2·2^{-y2^j/32}. Such a particle settles in Q_1∪...∪Q_j, so there are at most V_j<=2K_j of them. Therefore

    P(τ_seq>yN²) <= 4 Σ_{j>=1} 2^{2^j} 2^{-y2^j/32} = 4 Σ_j 2^{-2^j(y/32-1)},
    E τ_seq/N² <= 64+4Σ_j 32·2^{-2^j}/(2^j ln 2) < 64+27 < 100.

### 2.3 Lower bounds for reaching Q_j

**Lemma 3.** Let J>=3, 1<=j<=J, s_j = floor(N²/2^{j+3}). For every b in B, P_b(T_{Q_j}<=s_j) <= 1/4.

*Proof.* For y in D=D_{J+1}, let e(y)=P_y(hit Q_j before returning to B); e vanishes on B\D and, by symmetry, is constant =e on D. Shorting B and Q_j, Σ_{y∈D}deg(y)e(y) is the effective conductance between B and Q_j, which is at most the size 2^j of the cut link j. Since deg(y)=N, e <= 2^{j-J}/N. Let g be the expected number of visits to D at times <s_j from b. A visit at time >=1 comes from B, with conditional probability at most 2^J/(N-1) per step, or from Q_J, and then it is preceded by its own crossing from D to Q_J; each visit to D is followed by such a crossing with probability 1/N. So g <= 1+s_j2^J/(N-1)+g/N. If T_{Q_j}<=s_j, some visit to D at a time <s_j starts an excursion that reaches Q_j before B. So the probability is at most

    e g <= (1/(N-1))(2^{j-J}+s_j2^j/(N-1)) <= 1/(N-1)+(N/(N-1))²/8 <= 1/4. ∎

**Lemma 4.** Let 2<=j<J and x in Q_i, j<i<=J. Then P_x(hit B before Q_j) >= 1/3.

*Proof.* Let h be this probability: the voltage with h=1 on B, h=0 on Q_j. Its total current I is at most 2^j and, by shorting all cliques, at most 1/Σ_{l=j}^J2^{-l} = 1/(2^{1-j}-2^{-J}). By symmetry each edge of link l carries I/2^l, so h drops by exactly I/2^l along it. Inside Q_l, |h(y)-h(z)| <= I·R(y,z) <= 2I/K_l (reciprocity). Following link edges and cliques from B to x,

    1-h(x) <= I Σ_{l=j+1}^J 2^{-l}+I Σ_{l>j}2/K_l <= (2^{-j}-2^{-J})/(2^{1-j}-2^{-J})+2^j·4/K_{j+1} <= 1/2+1/16. ∎

**Lemma 5.** For 3<=j<=J and every x in Q_{j+1}∪...∪Q_{J+1}: P_x(T_{Q_j} > 2^{j-3}s_j) >= (1/3) K_j^{-1/4}.

*Proof.* Let f_m = min_{b∈B}P_b(T_{Q_j}>m s_j). By Lemma 3, with probability >=3/4 the walk from b has not hit Q_j by time s_j; from where it is, it returns to B before Q_j with probability >=1/3 (Lemma 4; trivial in B); from there it survives m s_j more steps with probability >=f_m. So f_{m+1}>=f_m/4 and f_m>=4^{-m}. With m=2^{j-3}: 4^{-m}=2^{-2^j/4}=K_j^{-1/4}. For x outside B use Lemma 4 once more. ∎

Note 2^{j-3}s_j >= N²/64-2^{j-3} >= N²/65.

### 2.4 The cliques fill in order

Origin o in B\D. Parallel process. Let η_j be the first time Q_{j+1} is fully occupied (0<=j<=J), η_{J+1}=0, and G_j = {no particle is in Q_j at any time <=η_j}, A_j = G_j∩G_{j+1}∩...∩G_J, A_{J+1} the sure event. On A_j we have η_J<η_{J-1}<...<η_j, and at time η_j exactly Q_1,...,Q_j are vacant, so V_j particles are unsettled and all are in Q_{j+1}∪...∪B.

**Lemma 6.** P(A_{j+1}\G_j) <= 2.4·2^j(1+ln K)/(K-1), with K=K_{j+1}.

*Proof.* Let Q=Q_{j+1}. On A_{j+1} there is no particle in Q up to time η_{j+1} (for j=J: all start at o, not in D), and at all times from η_{j+1} on at most V_{j+1}<=2K particles are unsettled. Consider the first entrance to Q_j, at step t -> t+1 <= η_j. Then Q is not full at time t, hence not at time t-1. The entering particle was at D_{j+1} at time t, and in Q at time t-1 (it was not in Q_j, as this is the first entrance). Let R be the number of unsettled particles in Q at time t-1 and k>=1 the number of vacancies of Q then. Given F_{t-1}, the probability that one of them moves to D_{j+1} and then crosses is at most R·(2^j/(K-1))·(1/K). On the other hand each vacancy of Q is hit at step t with probability >=1-(1-1/K)^R >= 1-e^{-R/K} (all degrees in Q are <=K). With Φ(k)=1+1/2+...+1/k and Φ(k)-Φ(k-d)>=d/k, the expected decrease of Φ in step t is at least 1-e^{-R/K} >= (R/K)/2.4, as R/K<=2. So the crossing probability is at most 2.4·2^j/(K-1) times the expected decrease of Φ. Sum over t; the total decrease is at most Φ(K)<=1+ln K. ∎

Summing over j>=3: P(A_3^c) <= Σ_{j>=3}2.4·2^j(1+2^{j+1}ln 2)/(2^{2^{j+1}}-1) < 0.004.

### 2.5 t_par >= (J-3)N²/66

Let 4<=j<=J and t_j=2^{j-3}s_j>=N²/65. Condition on F_{η_j}, on A_j. If η_{j-1}-η_j<=t_j, then Q_j is filled by time η_j+t_j, so at least K_j of the V_j unsettled particles have walks that hit Q_j within t_j steps after η_j, and at most V_j-K_j=V_{j-1}<=2K_j^{1/2} do not. But the number Z that do not is a sum of V_j independent indicators, each of probability >=K_j^{-1/4}/3 (Lemma 5), so E Z >= K_j^{3/4}/3 >= 1365 and, as K_j^{1/4}>=16, V_{j-1}<=E Z/2. By Chebyshev this has probability at most 4/E Z<0.003. On A_3, τ_par>=Σ_{j=4}^J(η_{j-1}-η_j), hence

    E τ_par >= Σ_{j=4}^J t_j (P(A_3)-0.003) >= 0.99 (J-3)N²/65 >= (J-3)N²/66.

Since N<=n<=2N, log_2 log_2 n lies in [J+1,J+2]. With 2.2 this gives the ratio. ∎

### 2.6 Exact order on the family

*t_par(G_J) <= C J N².* A set U with |U|>V_{j-1} meets Q_j∪...∪Q_{J+1}, so H*(k)<=16N²2^{-j} for V_{j-1}<k<=V_j by Lemma 2 (V_0=0). In Theorem 3 at most log_2(V_j/V_{j-1})+2 <= 2^{j-1}+3 indices i fall in this range (for j=1, where V_1=4, at most 4), which contribute at most 24·16N²(2^{j-1}+3)2^{-j} <= 768N². Sum over j<=J+1.

*t_seq(G_J) >= cN², J>=3.* Lemma 6 and its sum hold for the sequential process from o with the same proof (R<=1 at each step; each particle starts at o, not in D). On A_3 the first particle released after Q_4 is full starts in B and must hit Q_3, and by Lemma 3 this takes more than s_3>=N²/65 steps with probability >=3/4. So E τ_seq >= (0.75-0.004)N²/65.

So t_par/t_seq = Θ(J) = Θ(log log n) on the family. ∎

---

## 3. Proof of Theorem 3

The argument is that of [1, Theorem 3.3], which treats lazy walks with t_mix + max t_hit(π,S) in place of H*.

Let m>=1 particles be unsettled at some time, U the vacant set, |U|=m, and H=H*(ceil(m/2)). For |U'|>=m/2 and every x, Markov's inequality on six blocks of length floor(2H) gives P_x(T_{U'}>12H)<=2^{-6}. If more than m/2 particles are still unsettled 12H steps later, let U' be the vacant set and W' the set of unsettled particles then, |U'|=|W'|=u>m/2. No walk of W' has hit U' in these steps, as U' was vacant throughout. Union bound over at most 4^m pairs (U',W') fixed in advance, with independence of the walks: the probability is at most 4^m 2^{-6m/2}=2^{-m}<=1/2. If the trial fails, repeat it: the number m' of unsettled particles then satisfies m/2<m'<=m, and the same union bound, now over pairs with u>m/2 inside sets of size m'<=m, again gives at most 1/2. So the mean time until at most floor(m/2) particles are unsettled is at most 24H. Since H* is nonincreasing, sum over m=m_0,m_1,... (skipped levels only help).

For the consequence, order the m_i>=1 from the last: the l-th from the end (l=0,1,...) is at least 2^l, so the bound is at most 24A t_seq Σ_{l<=log_2 n}1/ln(1+2^{l-1}) <= C A t_seq ln ln n. ∎

---

## Scope

- Theorem 1: n_0 and the O(1) terms are not computed.
- Theorem 2: the constant 1/6600 is not optimized. The family has one graph per J. The statement is for the simple walk; for the lazy walk it follows with other constants from [1, Theorem 4.3].
- Theorem 3 gives the log log n bound under its condition on H*. The bound t_par = O(t_seq log log n) without a condition, for every graph, is proved in [UPPER_BOUND.md](UPPER_BOUND.md).
