# Truthful randomised placement of an obnoxious facility on a segment

All proofs are complete and by hand; no proof uses a computation. Not peer reviewed.

## 0. Setting and notation
There are n agents with positions x = (x_1,...,x_n) in [0,1]^n. A mechanism M assigns to every x a probability law of a point Y in [0,1].
We write h_x(t) = E|t - Y| for the law M(x), t in [0,1]. Agent i at x_i has utility h_x(x_i).
M is truthful (in expectation) if for all x, i and all r in [0,1]:  h_x(x_i) >= h_{(r, x_{-i})}(x_i).   (T)
Deterministic truthful, universally truthful and group-strategyproof mechanisms satisfy (T), so every lower bound below covers them too. M need not be symmetric or treat the agents alike.
Welfare: SW(x) = sum_i h_x(x_i). Optimum: OPT(x) = max_y sum_i |x_i - y| = max( sum x_i , n - sum x_i ),
because y -> sum |x_i - y| is convex, so its maximum is at y = 0 or y = 1. M has ratio rho if OPT(x) <= rho SW(x) for every x.
rho_n = infimum of the ratios of truthful mechanisms for n agents, rho_* = sup_n rho_n (one mechanism per n, one ratio for all n).

Facts on h = h_x, used throughout:
(F1) h is convex and h(0) + h(1) = E Y + E(1 - Y) = 1.
(F2) h(1/2) = E|1/2 - Y| <= 1/2.

## 1. Lower bound 1 + max_y (1-y)^2 / (2 ln(1/y)) = 1.2036...

**Theorem 1.** Let 0 < q < 1 and N >= 2. Then
  rho_2 >= 1 + (1/(2(N-1))) * sum_{i=1}^{N-1} | q^i - q^{N-i} |.
Consequently rho_2 >= 1 + max_{0<y<1} (1-y)^2/(2 ln(1/y)) = 1 + y0(1-y0) > 1.2036, where y0 = 0.2847 is the only root of (1-y)/y = 2 ln(1/y) in (0,1).

**Proof.** Put a_i = q^i/2 and b_j = 1 - q^j/2 for i, j >= 0, so a_0 = b_0 = 1/2. Take any truthful mechanism for two agents, let the first agent
report a_i and the second b_j, let h_{ij} be the function h of this profile, and set u_{ij} = h_{ij}(a_i), w_{ij} = h_{ij}(b_j).
Step 1. For i, j >= 1:
  u_{ij} + w_{ij} <= (1-q) + q u_{i-1,j} + q w_{i,j-1}.   (1)
Indeed a_i = (1-q)*0 + q*a_{i-1}, so by convexity h_{ij}(a_i) <= (1-q) h_{ij}(0) + q h_{ij}(a_{i-1}), and by (T), for an agent whose position is
a_{i-1} and who could report a_i instead, h_{ij}(a_{i-1}) <= u_{i-1,j}. In the same way b_j = (1-q)*1 + q*b_{j-1} gives
w_{ij} <= (1-q) h_{ij}(1) + q w_{i,j-1}. Add the two inequalities and use h_{ij}(0) + h_{ij}(1) = 1.
Step 2. Let S_N = sum_{i=1}^{N-1} (u_{i,N-i} + w_{i,N-i}), S_1 = 0. Then S_N <= N - 1.
Sum (1) over the N-1 pairs (i, N-i). On the right-hand side the terms u_{i-1,N-i}, i = 1..N-1, are u_{0,N-1} and all the u-terms of S_{N-1};
the terms w_{i,N-i-1} are w_{N-1,0} and all the w-terms of S_{N-1}. By (F2), u_{0,N-1} <= 1/2 and w_{N-1,0} <= 1/2. So
  S_N <= (N-1)(1-q) + q (1 + S_{N-1}),
and S_{N-1} <= N-2 gives S_N <= (N-1)(1-q) + q(N-1) = N-1.
Step 3. OPT(a_i,b_j) = max(a_i + b_j, 2 - a_i - b_j) = 1 + |q^i - q^j|/2. If the ratio is rho, then
  N - 1 >= S_N >= (1/rho) sum_{i=1}^{N-1} (1 + |q^i - q^{N-i}|/2). This is the first claim.
Step 4. Fix y in (0,1), let q = y^{2/N} (so q changes with N) and N -> infinity. With s = i/N we have q^i = y^{2s} and q^{N-i} = y^{2-2s}, so the average of |q^i - q^{N-i}|/2 over
1 <= i <= N-1 is a Riemann sum of a continuous function of s in [0,1] and tends to the integral
  (1/2) int_0^1 |y^{2s} - y^{2-2s}| ds = int_0^{1/2} (y^{2s} - y^{2-2s}) ds = (1-y)^2/(2 ln(1/y)).
The derivative of the last expression has the sign of g(y) = 1/y - 1 + 2 ln y. Since g'(y) = (2y-1)/y^2, g falls on (0,1/2) and rises on (1/2,1); also g(y) -> infinity for y -> 0 and g(1) = 0.
So g has exactly one zero y0 in (0,1), y0 < 1/2, with g > 0 before it and g < 0 after it. Hence y0 is the maximum point. There (1-y)/y = 2 ln(1/y), and the value is y0(1-y0). Numerically y0 = 0.284668 and 1 + y0(1-y0) = 1.2036322. QED

**A finite certificate above 105/88.** For even N = 2K the sum in Theorem 1 is geometric:
  rho_2 >= 1 + q (1 - q^{K-1}) (1 - q^K) / ((N-1)(1-q)).
With q = 23/25 and N = 30 (positions q^i/2 and 1 - q^i/2, 0 <= i <= 29) this is 1.1949... > 105/88 = 1.19318...
(q^15 = 0.28630 to five places.) sim/check_bound.py confirms this case in exact fractions, without the induction of Step 2: add the inequalities (T) of all pairs i + j = n, 2 <= n <= N, with weight q^{N-n+1} to S_N;
the largest value over all laws on [0,1] is exactly N - 1. The proof above does not need this check.

## 2. The same bound for every number of agents

**Lemma 2 (blocks).** Let M be truthful, let k agents have the same position t in the profile x, and let y arise from x by moving all k of them to r.
Then h_x(t) >= h_y(t).
Proof. Move them one after another. Let z_l be the profile with l of them moved. In z_l (l < k) an agent of the block still sits at t, and the report r leads to z_{l+1};
by (T), h_{z_l}(t) >= h_{z_{l+1}}(t). Chain these inequalities for l = 0,...,k-1. QED

**Theorem 3.** Let D = max_{0<y<1} (1-y)^2/(2 ln(1/y)) > 0.2036. Then rho_n >= 1 + D for every even n, and rho_n >= 1 + (1 - 1/n) D for every odd n.
In particular rho_* >= 1 + D > 1.2036.
Proof. Even n = 2m: put m agents at a_i and m agents at b_j. By Lemma 2 the two uses of (T) in Step 1 of Theorem 1 hold for blocks, so (1) and S_N <= N-1 hold.
Welfare and optimum are both m times their values for two agents. Odd n = 2m+1: put one more agent at 1/2 in every profile. Again (1) and S_N <= N-1 hold. The extra agent adds
at most 1/2 to the welfare by (F2) and exactly 1/2 to OPT = max(sum x_i, n - sum x_i). With d = the average of |q^i - q^{N-i}|/2 over 1 <= i <= N-1,
a ratio rho satisfies rho (N-1)(m + 1/2) >= (N-1)(m(1+d) + 1/2), that is rho >= 1 + d * 2m/(2m+1) = 1 + d(1 - 1/n). Let d tend to D as in Step 4. QED

For odd n the bound is weaker: at least 1.1357 for n = 3, 1.1629 for n = 5, 1.1745 for n = 7. It exceeds 105/88 from n = 21 on. So the constant 1 + D holds for every even n and for rho_*, not for each single odd n.
