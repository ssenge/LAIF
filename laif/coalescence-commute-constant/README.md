# Coalescing random walks: the mean coalescence time is less than 0.5858 times the maximal commute time

*26 December 2026, updated 28 December 2026*

**Question.** Start a walk from every state of a finite irreducible reversible continuous-time Markov chain with n ≥ 2 states. The walks move independently, and walks that meet move together from then on. Let C be the time until one walk is left. It has the law of the consensus time of the voter model started with all opinions different. Let t_com be the largest commute time, that is, the maximum over x, y of the mean time from x to y plus the mean time from y to x. In [1] it was proved that EC ≤ (1 - (2/3) Σ π_x³)·t_com < t_com, where π is the stationary law, and it was asked whether EC ≤ ½(1 - 1/n)·t_com always holds, or at least EC ≤ ½·t_com. As noted there, the complete graph shows that no constant below ½ is possible.

## 1. Results

**Theorem 1.** For every finite irreducible reversible chain

EC ≤ t_com/ρ₁ < 0.6160·t_com, where ρ₁ = ∫₀^∞ e^(-s f(s)) (1 + 2f'(s)) ds and f(u) = 5/6 + u/6 + e^(2u)/6.

Here 1.6235181 < ρ₁ < 1.6235182, so 1/ρ₁ < 0.6159465. The same bound holds for the mean consensus time of the voter model from arbitrary initial opinions.

**Theorem 9 (computer-assisted).** For every finite irreducible reversible chain EC < 0.5858·t_com. More precisely EC ≤ 0.5857481·t_com, and the same bound holds for the voter model from arbitrary initial opinions.

Theorem 1 is proved in Section 3. Theorem 9 uses the same method with a polynomial in place of f; the proof, with inequalities verified in interval arithmetic or exact fractions, is in [`SHARPER_CONSTANT.md`](SHARPER_CONSTANT.md).

| Best constant K in EC ≤ K·t_com for all reversible chains | previous best bound [1] | here |
|---|---|---|
| upper bound | 1 | 0.5858 (Theorem 9); 0.6160 (Theorem 1) |
| lower bound | ½ | |

The bound of [1] with the sum Σ π_x³ is smaller than that of Theorem 9 when this sum exceeds 0.6214, which requires one state with more than three quarters of the stationary mass. In [1, Theorem 1.3] it was also proved that EC ≤ 50K_0 with K_0 = ½Σπ_xπ_yR(x,y), where R(x,y) is the commute time (K_0 is Kemeny's constant). This is smaller than the bound of Theorem 9 when K_0 < 0.0117·t_com.

Since t_com is at most twice the largest mean hitting time t_hit, Theorem 9 gives EC < 1.1715·t_hit. That EC is at most a universal constant times t_hit was proved in [2]; the constant 2 is from [1].

**Voter models on graphs.** The upper bounds of [1] for all connected simple graphs follow from EC < t_com, so by Theorem 9 they improve by the factor 0.5858. For connected simple graphs with N vertices and all types different at the start, the mean number of steps to consensus is at most (0.08678 + o(1))·N⁴ under death-birth updating (before: 4/27 + o(1)) and at most (0.14644 + o(1))·N⁴ under birth-death updating (before: 1/4 + o(1)). These are the bounds t_com ≤ (4/27 + o(1))·N³ and t_com ≤ (1/4 + o(1))·N³ of [1], multiplied by 0.5857481·N.

**Theorem 2.** For each n ≥ 3 the sharp inequality EC ≤ ½(1 - 1/n)·t_com asked for in [1] holds for all chains close to the complete graph with uniform stationary law, with equality only there.

**Theorem 3.** For birth-death chains with states 1, ..., n and any rates, EC ≤ E₁H_n·E_nH₁/t_com ≤ ¼·t_com.

**Theorem 4.** If every walk jumps at the same rate to a state chosen with a fixed law, independently of its present state, then EC ≤ ½(1 - 1/n)·t_com. The bound holds phase by phase: the mean time with exactly k walks is at most t_com/(2k(k-1)).

**Theorem 7.** If the stationary law is uniform and the conductances are products, c(x,y) = λ a_x a_y for x ≠ y with λ > 0 and any a_x > 0, then EC ≤ ½(1 - 1/n)·t_com, for n ≥ 3 with equality only if all a_x are equal. The same bound holds for star graphs with any conductances and uniform stationary law.

**Theorem G (trees).** If the conductances of the chain are positive exactly on the edges of a tree, then EC ≤ ½·t_com, whatever the stationary law. More generally this holds whenever the commute time is a tree metric, that is, the distance between the states in some tree with edges of positive length, for example for product conductances c(x,y) = a_x a_y (x ≠ y, any a_x > 0) with any stationary law. This includes the complete graph with equal conductances and one further state that is attached to all others with one common conductance. The constant ½ cannot be lowered, neither for trees nor for product conductances. The proof is in [`TREES.md`](TREES.md).

**Theorem R (a central state).** Let o be a state such that each connected part that remains when o is removed has at most 3 states, or is a tree together with o. Then EC is at most the largest commute time between o and another state, whatever the stationary law. This is ½·t_com if the largest value is attained in two different parts. The proof is in [`ROOTED.md`](ROOTED.md).

**Theorem E (four states).** Every reversible chain with 4 states satisfies EC ≤ ½·t_com, whatever its stationary law. The same bound holds, for every stationary law, for networks of any size whose conductances are all positive with ratio max c/min c ≤ 1 + 2/(n(n-1)). The proofs are in [`HALF.md`](HALF.md).

Theorems 3, 4 and 7, and bounds for single phases (Propositions 5, 6 and 8) are proved in [`SPECIAL_CHAINS.md`](SPECIAL_CHAINS.md).

**Theorem V (vertex-transitive networks).** Let the stationary law be uniform, and let K_0 be half the mean commute time of two independent uniform states, so K_0 ≤ ½(1 - 1/n)·t_com. A network is vertex-transitive if every state can be mapped to every other one by a permutation that preserves all rates. Then EC ≤ K_0 for all vertex-transitive networks with at most 7 states. It also holds for any number of blocks of any equal size with one rate α ≥ 0 inside all blocks and one rate β ≥ α, β > 0, between them, for example for all complete multipartite graphs with equal parts. For two blocks, and for blocks of two states, β > 0 can also be smaller than α. For every n ≥ 5, EC < K_0 for all networks with uniform stationary law and equal total jump rates that are close to the complete graph with equal conductances but different from it. The proofs, an exact formula for K_0 - EC (written K - EC there) and further results are in [`TRANSITIVE.md`](TRANSITIVE.md) and [`BLOCKS.md`](BLOCKS.md). For these networks [`CLUSTER.md`](CLUSTER.md) expresses K_0 - EC through a single cluster of the voter model and proves EC < K_0 for blocks inside blocks with n ≥ 5 states, if the rates grow fast enough towards the inner levels. In [`ISLANDS.md`](ISLANDS.md) EC < K_0 is proved for sufficiently many weakly joined copies of any vertex-transitive network with at least one positive rate.

**Theorem N (nearly equal commute times).** Let κ = 1 - 2K_0/t_com, with K_0 as above (written K on the page with the proof). Then EC ≤ (½ + 4κ^(1/3))·t_com for every chain. So the constant ½ holds in the limit for all sequences of networks in which the mean commute time of two independent stationary states, divided by the largest one, tends to 1. The bound is smaller than that of Theorem 9 only if κ < 10⁻⁵, which needs more than 100000 states. The proof is in [`NEARLY_EQUAL.md`](NEARLY_EQUAL.md).

**A stronger inequality that fails.** Let r be the largest value of ½ Σ μ_x μ_y R(x,y) over probability vectors μ, with R(x,y) the commute time of x and y. Then r ≤ ½(1 - 1/n)·t_com, so EC ≤ r would imply the sharp inequality. But for the stationary law (0.43, 0.43, 0.14) and conductances c₁₂ = 0.22, c₁₃ = c₂₃ = 1 one has EC/r = 1.0006 (exact rational computation). Two other strengthenings fail by examples in [1]: EC ≤ K_0 for a chain with 3 states, and EC ≤ ½(1-Σπ_x²)·t_com for a chain with 40 states [1, Proposition 7.4].

**The idea of the proof of Theorem 1.** Place the states in a Euclidean space so that the squared distance of two states is their commute time, and take the smallest ball around them. The scalar products from its centre, suitably shifted, give a kernel k(x,y) between 0 and 1. As in [1], the proof follows the set of states that hold one opinion in the voter model with a potential. Here the potential is an integral over s of exponentials of the stationary mass outside this set, weighted by a function of the kernel. It depends on more than the mean position of that mass. The function f is the solution of f'' = 2f' - 1/3 with f(0) = 1 and f'(0) = 1/2; this equation makes the potential concave in the mass of each single state.

## 2. Setting

The chain has generator Q on the set V with |V| = n ≥ 2 and stationary law pi. Conductances are c(x,y) = pi_x Q(x,y) = c(y,x), and
Lh(x) = Σ_y c(x,y)(h(x) - h(y)). For functions rho, sigma with sum 0 let E(rho, sigma) = Σ rho_x h_x, where Lh = sigma, and E(rho) = E(rho, rho). This is a positive definite bilinear form. By the commute time identity

R(x,y) = E(delta_x - delta_y) = E_x H_y + E_y H_x, and T = t_com = max R.

Here E_x H_y is the mean time from x to y; the potential H(beta) of Section 3 and the form E(.,.) are different objects. From Section 3 on, f is the function of Theorem 1.

## 3. Proof of Theorem 1

**The smallest ball.**

```text
For a probability vector mu put Phi(mu) = (1/2) sum mu_x mu_y R(x,y). Let mu maximize Phi, r = Phi(mu), S = supp mu.
The first-order conditions are: (R mu)(x) <= 2r for all x, with equality on S.
Put xi_x = delta_x - mu and <x,y> = E(xi_x, xi_y), |xi_x|^2 = <x,x>. Expanding E(rho) = -(1/2) sum rho rho R for sum rho = 0 gives

    |xi_x|^2 = (R mu)(x) - r <= r, equality on S;   <x,y> = (|xi_x|^2 + |xi_y|^2 - R(x,y))/2.

Also 0 < r <= (T/2)(1 - sum mu_x^2) <= (T/2)(1-1/n) < T/2, since R(x,x) = 0 and R <= T.

Lemma 1. <x,y> >= r - T/2 for all x, y in V.
Proof. Fix u and let g(x) = <x,u>. The function x -> E(delta_x - mu, delta_u - mu) satisfies Lg = delta_u - mu.
So Lg >= 0 off S. If g attains its minimum at a point x off S, then Lg(x) <= 0, hence Lg(x) = 0 and all neighbours of x are
minimizers too. By irreducibility the minimum over V is attained on S. Applying this in both arguments, the minimum of
<x,y> over V x V is attained at some z, z' in S. There <z,z'> = r - R(z,z')/2 >= r - T/2. QED
```

**The kernel and the potential.** For the rest of this section scale time so that T = 1 (all conductances are multiplied by T; pi and mu do not change). Let beta >= 0 be a measure on V with mass q.

```text
k(x,y) = 2( <x,y> + 1/2 - r ).
(K1) 0 <= k <= 1. The lower bound is Lemma 1. Next k(x,x) <= 1, since |xi_x|^2 <= r, and k is positive semidefinite, since r < 1/2;
     so k <= 1 by the Cauchy-Schwarz inequality. Also k(x,x) >= 1-2r > 0.
(K2) L k(.,y) = 2(delta_y - mu).

Let g(x) = sum_y k(x,y) beta_y, so 0 <= g <= q, and for s >= 0
    I_s(beta) = sum_x beta_x s f(s g(x)),   H(beta) = int_0^inf [ 1 - e^{-I_s(beta)} - s q 1{s<1} ] ds/s^2,   H(0) = 0.
We have f(0) = 1, f'(0) = 1/2, f'' = 2f' - 1/3, and f is increasing and convex, so f >= 1 and f' >= 1/2.
Since I_s = sq + O(s^2) for s < 1 and the integrand is at most 1/s^2 for s > 1, H is finite and continuous, also at beta = 0.
Write d_x for the derivative in beta_x. I_s(l beta) = I_{ls}(beta) gives H(l beta) = l H(beta) - l q ln l, hence
    sum_x beta_x d_xH(beta) = H(beta) - q.   (E)
Derivatives under the integral: let beta != 0 and beta_y > 0. As k(y,y) > 0, g(y) > 0 in a neighbourhood of beta, so
I_s >= s beta_y e^{2s g(y)}/6 there and e^{-I_s} is doubly exponentially small, while d_xI_s grows at most like s^2 e^{2s|beta|}.
For s < 1, e^{-I_s} d_xI_s - s = O(s^2). So the integral of the derivative converges locally uniformly on beta != 0, also at beta_x = 0.

Lemma 2. H is concave in each coordinate beta_x.
Proof. Fix x. It suffices that e^{-I_s} is convex in beta_x, that is (d_xI_s)^2 >= d_x^2 I_s. Replacing beta by s beta we may take s = 1.
Write k_y = k(x,y), g = g(x) = sum_y beta_y k_y, W = sum_y beta_y f'(g(y)) k_y. Then d_xI = f(g) + W and
    d_x^2 I = 2f'(g) k_x + sum_y beta_y f''(g(y)) k_y^2 <= 2f'(g) + 2W - g/3,
by k <= 1, k^2 <= k and f'' = 2f' - 1/3 >= 0. As W >= g/2 and f >= 1,
    (d_xI)^2 - d_x^2 I >= f^2 + 2(f-1)W + W^2 - 2f' + g/3 >= (f+g/2)^2 - 2g/3 - 2f'(g) =: D(g).
With a = e^{2g} and Y = f+g/2 = 5/6+2g/3+a/6 >= 1+g:  D(0) = 0 and D' = (2/3)Y(2+a) - 2/3 - 4a/3 >= (2/3)[1+2g+(g-1)a] >= 0,
since (g-1)e^{2g} = -1 - g + sum_{n>=2} 2^{n-1}(n-2) g^n/n!. QED
```

**The drift.** In the voter model the state x takes the opinion of y at rate Q(x,y). Let A be the set of holders of one opinion, A != V, and let G be its generator.

```text
Lemma 3. Let beta = pi restricted to V \ A, q = |beta|, nu = beta/q. Then G H(beta) <= -mu(A) rho(nu), where
    rho(nu) = int_0^inf e^{-s M f(s g)} (1 + 2 M f'(s g)) ds,
M is the mean over x with law nu, and g(x) = sum_y k(x,y) nu_y lies in [0,1].
Proof. If u in A leaves A, H changes by at most pi_u d_uH(beta); if v outside A joins A, by at most -pi_v d_vH(beta) (Lemma 2, and continuity
at the ends). The rates are sum_{v not in A} c(u,v)/pi_u and sum_{u in A} c(u,v)/pi_v. So
    G H <= sum_{u in A, v not in A} c(u,v)(d_uH - d_vH) = sum_{u in A} L(d.H)(u).
Here d_xH = int (e^{-I_s} d_xI_s - s 1{s<1}) ds/s^2 and, with g(x) = sum_y k(x,y) beta_y, d_xI_s = s f(s g(x)) + s^2 sum_y beta_y f'(s g(y)) k(x,y).
For u in A, (K2) and beta_u = 0 give Lk(.,y)(u) = -2mu_u for y outside A, and Lg(u) = -2 mu_u q. As f is convex and f' >= 1/2,
L f(s g)(u) <= s f'(s g(u)) Lg(u) <= -s mu_u q. So
    L(d.I_s)(u) <= -mu_u s^2 [ q + 2 sum_y beta_y f'(s g(y)) ].
Integrate and substitute s -> s/q. QED

Lemma 4. rho(nu) >= rho_1 = int_0^inf e^{-s f(s)} (1 + 2f'(s)) ds.
Proof. Let B(s) = 4/(1+2z), z = s coth s, B(0) = 4/3. With a = e^{2s}: 2f'(s)-1 = (2/3)(a-1) and f(s)+s f'(s)-1 = (a-1+2s(a+1))/6 >= 0,
so B(s) is their quotient. z is nondecreasing, so B is nonincreasing. So for 0 <= u <= s: 2f'(u)-1 >= B(s)( f(u)+u f'(u)-1 ), with equality at u = s.
Put u = s g and take the mean. With J(s) = s M f(s g) and J' = M[f(s g)+s g f'(s g)]:   1 + 2M f'(s g) >= 2 - B + B J'.
Integration by parts (J(0) = 0, J >= s, B bounded) gives rho(nu) >= B(0) + int e^{-J}(2 - B + B') ds.
Claim: 2 - B + B' >= 0. This is 4z^2 - 1 - 4z' >= 0. We have z >= max(1,s). With t = 2s, z' = (sinh t - t)/(cosh t - 1) >= 0,
z' <= 1 since sinh t - t <= cosh t - 1 is e^{-t} >= 1 - t, and z' <= 2s/3 since sinh t - t <= (t/3)(cosh t - 1) coefficient by coefficient.
If z' <= 3/4 then 4z^2-1 >= 3 >= 4z'. If z' > 3/4 then s > 9/8 and 4z^2-1 > 4 >= 4z'.
Since g <= 1, J(s) <= s f(s), so rho(nu) >= B(0) + int e^{-s f(s)}(2-B+B') ds = rho_1, by the same integration by parts with equality. QED
```

**Summation.**

```text
By duality C has the law of the consensus time of the voter model started with n different opinions. Let A_i be the set of holders of
opinion i, beta_i = pi restricted to V \ A_i, and F = sum_i H(beta_i). At time 0, by Lemma 2 and (E),
    F = sum_x H(pi - pi_x delta_x) <= n H(pi) - sum_x pi_x d_xH(pi) = (n-1)H(pi) + 1.
After consensus F = (n-1)H(pi) + H(0) = (n-1)H(pi).
Before consensus no A_i is V, an empty A_i stays empty, contributes drift 0 and has mu(A_i) = 0, and sum_i mu(A_i) = 1. So by Lemmas 3 and 4
the drift of F is <= -rho_1. The consensus time has finite mean and F is bounded, so Dynkin's formula gives rho_1 EC <= 1, that is EC <= t_com/rho_1 before scaling.

Arbitrary initial opinions: consensus is not later than from all different ones (merge the names of opinions in the same graphical construction).
The number rho_1: interval arithmetic gives 1.6235181 < rho_1 < 1.6235182 (sim/rho.py). QED
```

## 4. Proof of Theorem 2

```text
Theorem 2. For each n >= 3 there is a neighbourhood of (all conductances equal, pi uniform) in which EC <= (1/2)(1-1/n) t_com,
with equality only if all conductances are equal and pi is uniform.
Proof. Scale so that the mean conductance is 1; write c = 1 + a with sum a = 0, pi = 1/n + b with sum b = 0. EC is analytic and invariant under permutations.
Its derivative in a at (0,0) is a permutation-invariant linear form on {sum a = 0}, hence 0. So EC(a,b) <= EC(0,b) + K|a|(|a|+|b|).
Proposition 7.3 of [1] gives EC(0,b) <= (1/2)(1 - sum pi^2) T_0 = E_0 - (T_0/2)|b|^2, with T_0 = 2/n, E_0 = (1/2)(1-1/n)T_0.
R does not depend on pi. The map c -> R is a local diffeomorphism (R determines L), so its derivative R'(a) is nonzero for a != 0; its mean is an invariant linear form,
so 0. Hence max R'(a) >= k|a| with k > 0, and T >= T_0 + k|a| - K'|a|^2. So (1/2)(1-1/n)T - EC >= k_1|a| + k_2|b|^2 - K''|a|(|a|+|b|), which is
positive for small (a,b) != 0. QED
```

## 5. Files

- `TREES.md`: the proof of the constant ½ for trees and tree metrics.
- `ROOTED.md`: the proof of the bound by the commute times to a central state.
- `HALF.md`: the proofs of the constant ½ for four states and further classes.
- `TRANSITIVE.md`: the inequality EC ≤ K for classes of vertex-transitive networks; its programs are in `sim/transitive/`.
- `BLOCKS.md`: the inequality EC ≤ K for equal blocks with the smaller rate inside.
- `CLUSTER.md`: for vertex-transitive networks, K_0 - EC in terms of one cluster of the voter model, and EC < K_0 for networks with fast blocks, such as blocks inside blocks.
- `ISLANDS.md`: EC < K_0 for many weakly joined copies of a vertex-transitive network.
- `NEARLY_EQUAL.md`: EC ≤ (½ + o(1))·t_com for networks with nearly equal commute times, and mean hitting times of random targets.
- `sim/lib.py` computes EC, commute times and the smallest ball by linear algebra.
- `sim/sharper/` holds the programs for Theorem 9.
- `sim/rho.py` encloses ρ₁ by interval arithmetic. The constant 0.6160 needs ρ₁ > 1.623377.
- `sim/check_potential.py` tests Lemma 2 and the drift bound of Lemmas 3 and 4 on random chains with 2 to 5 states, for all sets A other than ∅ and V.
- `sim/stationary.py` computes the lower sums for Theorem N and tests the bound for random targets on small networks.
- `sim/check_n3.py` computes the example with EC > r in exact fractions.
- `sim/check_special.py` compares Theorems 3, 4 and 7 and the bound for the first phase with exact values for chains with up to 5 states.

The value of ρ₁ in Theorem 1 is computed by `sim/rho.py`, Theorem 9 rests on the programs in `sim/sharper/`, and Theorem V on `blocks.py`, `small.py`, `near_complete.py` and `block_ratio.py` in `sim/transitive/`. The statements on cycles in `CLUSTER.md` rest on `cycle_constant.py` in the same folder. Theorem N uses two lower sums from `sim/stationary.py`. The other scripts support the proofs; no proof depends on them.

## 6. Scope

The proofs are not formalized. The inequality EC ≤ ½·t_com is proved for n ≤ 4 (see [`HALF.md`](HALF.md), and [1] for n ≤ 3), for all chains on trees (see [`TREES.md`](TREES.md)), and for the further classes with this bound in Theorems 3, 4, 7, E, G, R and V. It is open for general reversible chains with n ≥ 5. The sharp form for general chains with n ≥ 4 is open; the sharp form for n ≤ 3, and for equal conductances between all states with any stationary law, is in [1], there even with Σ π_x² in place of 1/n.

## References

1. Z. Loevseth. The mean coalescence time of reversible random walks is less than the maximal commute time. Hexagon preprint 2612.06349, version 2, 2026.
2. R. I. Oliveira. On the coalescence time of reversible random walks. Transactions of the American Mathematical Society 364(4), 2109-2128, 2012. arXiv:1009.0664.
