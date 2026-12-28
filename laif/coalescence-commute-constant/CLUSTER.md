# One cluster of the voter model, and networks with fast blocks

This page continues [`TRANSITIVE.md`](TRANSITIVE.md). The network has a set V of n ≥ 2 states and symmetric jump rates q(x,y), it is connected and vertex-transitive, and π is the uniform law. C is the coalescence time of walks from all states, and K is half the mean commute time of two independent uniform states, so K ≤ ½(1 - 1/n)·T with the largest commute time T. We write D(q) = K - EC.

In the voter model every state x takes over the opinion of y at rate q(x,y). At the start all opinions are different. Fix a state x_0 and let B_t be the set of states that hold the opinion of x_0 at time t. This *cluster* is a Markov chain on subsets of V, absorbed at ∅ and at V. For a set B let cut(B) be the sum of q(x,y) over x in B and y not in B.

## 1. Results

**Theorem A.** For every connected vertex-transitive network

&emsp;K - EC = E ∫_0^∞ |B_t|(1 - 2|B_t|/n) 1{B_t ≠ V} dt. (1)

If a_k is the mean of 1/cut(B) over the visits of the cluster at size k, then

&emsp;K - EC = Σ_(1≤k<n/2) (k(n-k)(n-2k)/n²)·(a_k - a_(n-k)). (2)

So EC ≤ K says that, in a weighted mean over the sizes, the cluster has a larger boundary at the size n - k than at the size k. The walks from all states no longer appear.

**Theorem C (fast blocks).** Let V be divided into b ≥ 2 blocks of m ≥ 2 states, so that a group of permutations preserves the blocks and all rates and is transitive on V. Let q = s + p/ε, where p > 0 only occurs inside the blocks and connects each of them, and s only between different blocks. Suppose that for any two blocks v ≠ u all states of v have the same total rate σ(v,u) into u, and that the *quotient*, the network on the b blocks with the rates σ, is connected. Let K_in and EC_in be K and EC for one block with the rates p. Then, as ε → 0,

&emsp;D(q) = D(σ) + ε[c(σ)K_in + (K_in - EC_in)] + O(ε²), (3)

where the number c(σ) depends only on the quotient, see (4). Its values are

- c = (1 + 1/2 + ... + 1/b - 2 + 1/b)/2 for the complete quotient with b states and equal rates 1. This is 0 for b = 2 and positive for b ≥ 3.
- c = (1 - (α²+β²+γ²)/(α+β+γ)²)/4 > 0 for a quotient with 4 states and rates α, β, γ on its three perfect matchings.
- c > 0 for the cycle with b states and equal rates, 3 ≤ b ≤ 20 (exact computation, `sim/transitive/cycle_constant.py`).

**Theorem F (blocks inside blocks).** Let N ≥ 2, b_1, ..., b_N ≥ 2 and n = b_1···b_N ≥ 5. The states are the vectors (i_1,...,i_N) with 1 ≤ i_j ≤ b_j, and two states whose first different coordinate is the j-th have the rate r_j > 0. For given N and b_1, ..., b_N there are finite functions R_2(r_1), R_3(r_1,r_2), ..., R_N(r_1,...,r_(N-1)) such that EC < K whenever r_j ≥ R_j(r_1,...,r_(j-1)) for j = 2, ..., N.

**Corollary G (groups).** Let G be a finite group with a normal subgroup H, 1 < |H| < |G|, and let q(x,y) depend only on x⁻¹y. The network on H has the rates q(x,y) with x, y in H. In the quotient network on G/H the rate from uH to vH is the total rate from u into vH. Suppose that both networks are connected and that EC ≤ K holds for the network on H. If all rates q(x,y) with x⁻¹y in H are multiplied by a sufficiently large factor, then EC < K in each of these cases:

- EC < K for the quotient network on G/H (here EC ≤ K on H is not needed);
- |G/H| is 3 or 4;
- the quotient network has equal rates and is complete with at least 3 states, or a cycle with at most 20 states;
- |G/H| = 2, and EC < K on H.

In all these cases EC < ½(1 - 1/n)·T.

## 2. Proof of Theorem A

A state outside B joins the cluster at its total rate into B, and a state of B leaves at its total rate out of B. By symmetry of the rates |B_t| goes up by 1 and down by 1 at the same rate cut(B_t). So |B_t| is a simple random walk on {0,...,n} with a change of time, started at 1, and E|B_t| = 1.

*The time EC.* By the duality with coalescing walks P(C ≤ t) is the probability that all states hold the same opinion at time t. By transitivity this is n·P(B_t = V). So P(C > t) = E|B_t| - nP(B_t = V) = E|B_t|1{B_t ≠ V}, and EC = E∫|B_t|1{B_t ≠ V}dt.

*The number K.* Let ψ(B) be the sum of the commute times R(x,y) over x in B and y not in B. Two states never change their opinion at the same time. So for x ≠ y the generator of the voter model acts on 1{x ∈ B, y ∉ B} as the sum of the generators of the walks in x and in y. We write Q for the generator of one walk and H_y for its hitting time of y. As R(x,x) = 0 and Q is symmetric, we may let them act on R instead. In a vertex-transitive network R(x,y) = 2E_xH_y = 2E_yH_x, and Q applied to x ↦ E_xH_y gives -1 for x ≠ y. Hence ψ(B_t) has the drift -4|B_t|(n-|B_t|). It is 0 at ∅ and V, so

&emsp;E∫4|B_t|(n-|B_t|)dt = ψ({x_0}) = Σ_y R(x_0,y) = 2nK, that is, K = E∫2|B_t|(1-|B_t|/n)dt.

The difference of the two formulas is (1).

*The sizes.* The simple random walk from 1, absorbed at 0 and n, visits k on average 2(n-k)/n times. A visit with cluster B lasts 1/(2cut(B)) on average. So the mean total time at size k is (n-k)a_k/n. Inserting this in (1) and combining k with n - k gives (2). ∎

*Example.* If cut(B) at the visited sets depends only on |B| and has the same value for |B| = k and n - k, then EC = K. This holds for the complete graph with equal rates, where cut(B) = |B|(n-|B|), and for cycles with equal rates, where the cluster is always an arc.

For n ≤ 4 we also get EC = K, because only sets of 1 or n - 1 states count in (2) and their cut is the total jump rate of a state.

## 3. Proof of the expansion (3)

Let L_p and L_s be the generators of the cluster chain for the rates p and s, and w(k) = k(n-2k)/n. For a set J of blocks let F(J) be the integral as in (1) for the cluster chain of the quotient started from J, that is, the mean of ∫w_b(|J_t|)1{J_t ≠ all}dt with w_b(j) = j(b-2j)/b. So F(∅) = F(all) = 0 and F({u}) = D(σ) for one block u. For a block u and a set J of blocks without u let

&emsp;S_u(J) = Σ_(v≠u) σ(u,v)[F(J'+u+v) - F(J'+u) - F(J'+v) + F(J')], J' = J without v.

For u in J put S_u(J) = S_u(J without u). Let σ(u,opp) be the total rate of u to the blocks that are in J if u is not, and to those not in J if u is. Then

&emsp;c(σ) = -½[S_(u_0)(∅) + E∫Σ_u σ(u,opp)S_u(J_t)dt], (4)

where J_t is the cluster chain of the quotient from {u_0}, and the integral ends at its absorption. If all rates σ are multiplied by a > 0, then F is divided by a, so c(aσ) = c(σ).

Let f(B) be the mean of ∫w(|B_t|)1{B_t ≠ V}dt from B, so that (L_p/ε + L_s)f = -w for B ≠ ∅, V, and D(q) = f({x_0}). We expand f = f_0 + εf_1 + ε²f_2 + ... . Let z_v be the fraction of the block v that is in B. A *corner* is a set B that is a union of blocks; we identify it with the set J of these blocks.

*Order 0.* Let f_0 be the function of the numbers z_v that is affine in each of them and equals mF(J) at the corners. Under L_p the blocks are independent and z_v is a martingale, so L_pf_0 = 0. By the assumption on σ, L_sz_v = Σ_u σ(v,u)(z_u-z_v). Only one state changes at a time, so L_sf_0 = Σ_v (∂f_0/∂z_v)L_sz_v. At a corner J other than ∅ and the set of all blocks, this is m times the generator of the quotient applied to F, which is -mw_b(|J|) = -w(m|J|). So w + L_sf_0 = 0 at these corners.

*Order 1.* Let τ be the time at which the chain with generator L_p reaches a corner, P(B) = E_B∫_0^τ(w + L_sf_0)(B_t)dt, and f_1 = P + h, where h is affine in each z_v and 0 at ∅ and V. Then L_pf_1 = -(w + L_sf_0) for B ≠ ∅, V. We choose the values of h at the other corners so that L_sf_1 = 0 there. This is a linear equation for the quotient. At a corner J one state of the block u changes at the total rate mσ(u,opp), and with P(J;u) for the value of P after this change

&emsp;h({u_0}) = E∫Σ_u mσ(u,opp)P(J_t;u)dt.

*Remainder.* As L_sf_1 = 0 at the corners, f_2(B) = E_B∫_0^τ L_sf_1 dt solves L_pf_2 + L_sf_1 = 0. So f_0 + εf_1 + ε²f_2 solves the equation for f up to ε²L_sf_2. The mean time to absorption is bounded uniformly for ε ≤ 1, because the size makes a simple random walk and cut(B) is at least its value for ε = 1. So the error is O(ε²), and as h({x_0}) = h({u_0})/m,

&emsp;D(q) = D(σ) + ε[P({x_0}) + h({u_0})/m] + O(ε²).

*The function P.* Let the blocks of J be full, let the block u not in J contain a part of B with fraction z, and let the other blocks be empty. The coefficient of z² in w is -2m/b. In L_sf_0 the terms with z² come from the blocks v ≠ u: the drift of z_v contains zσ(v,u), and the slope of ∂f_0/∂z_v in z is m times the bracket in S_u(J). So

&emsp;w + L_sf_0 = m(S_u(J) - 2/b)(z² - z) + ℓ(z)

with an affine function ℓ that has the same values as the left side at z = 0 and z = 1. These are 0, except when J+u contains all blocks; then the value at z = 1 is w(n) = -n, so ℓ(z) = -nz.

By Section 2 for one block, E∫z(1-z)dt = K_in/(2m) if the block starts with one state. By exchanging the cluster with its complement the same holds if it starts with all states but one. Moreover E∫z·1{z<1}dt = EC_in/m from one state. So P = K_in(1/b - S_u(J)/2), minus bEC_in if J+u contains all blocks and the block u starts with one state. If u is in J and one state of u is removed, the formula holds with J without u; the last term does not occur there, because J is not the set of all blocks.

*The sum.* The mean of ∫Σ_u σ(u,opp)dt is the mean number of jumps of |J_t|, which is E|J_end|² - 1 = b - 1. The mean of ∫Σ σ(u,opp)1{J_t+u = all, u ∉ J_t}dt is the probability 1/b that J_t ends in all blocks. For b ≥ 2 the set {x_0} itself has J = ∅, and its block is not the only one. So

&emsp;P({x_0}) + h({u_0})/m = K_in/b + K_in(b-1)/b + c(σ)K_in - EC_in,

which is (3). ∎

## 4. The constant c(σ)

*Complete quotient, rates 1.* F depends only on j = |J|, F(0) = F(1) = F(b) = 0 by Section 2, and with F''(j) = F(j+1) - 2F(j) + F(j-1) the equation for F is j(b-j)F''(j) = -w_b(j), so F''(j) = -(b-2j)/(b(b-j)) for 1 ≤ j ≤ b-1. For a set J of i blocks without u we have S_u(J) = (b-1-i)F''(i+1) + iF''(i), where the first term is absent for i = b-1 and the second for i = 0. With l = b - i this is b/l - 2 + 2/b for 2 ≤ l ≤ b, and b - 3 + 2/b for l = 1.

By Section 2 the mean time at size j is 1/(bj). There the sum of σ(u,opp) is j(b-j) over the blocks outside J and j(b-j) over those in J. So the integral in (4) is Σ_(j=1..b-1) ((b-j)/b)[S(j) + S(j-1)], where S(i) is the value for i blocks. With l = b - j and h_b = 1 + 1/2 + ... + 1/b this is

&emsp;Σ_(l=1..b-1) (l/b)[b/l + b/(l+1) - 4 + 4/b] - 1/b = 3 - 3/b - h_b.

Here -1/b corrects the term S(b-1) for l = 1. As S(0) = -1 + 2/b, (4) gives c = (h_b - 2 + 1/b)/2. It is 0 for b = 2, and from b to b + 1 it grows by (2/(b+1) - 1/b)/2 > 0.

*Four states.* A transitive group on 4 states contains a 4-cycle or the Klein four-group acting regularly. In both cases the rates are constant on each of the three perfect matchings. Let these rates be α, β, γ ≥ 0, at least two of them positive, and Λ = α+β+γ. The cut of one state and of three states is Λ. Inserting F = 0, -1/(2Λ), -1/Λ, 0 for |J| = 1, 2, 3, 4 confirms the equation for F, since w_4 = 1/2, 0, -3/2. So S_u(∅) = -½. Now let u not be in J, and let σ(u,J) be its total rate into J. For |J| = 1, S_u(J) = -σ(u,J)/(2Λ). For |J| = 2, S_u(J) = 3σ(u,v)/(2Λ), where v is the other block outside J. For |J| = 3, S_u(J) = 3/2. Let ϱ = (α²+β²+γ²)/Λ². The contributions to the integral in (4) are

- |J| = 1, mean time 3/(4Λ): ¾(-ϱ/2 - ½);
- |J| = 3, mean time 1/(4Λ): ¼(3/2 + 3ϱ/2);
- |J| = 2: the pair is joined by the matching with rate α with probability α/Λ, the cluster makes one visit on average, of mean length 1/(4(β+γ)), and the sum over u is 2(β+γ)(3α-α)/(2Λ) = 2α(β+γ)/Λ. The three matchings together contribute ϱ/2.

The sum is ϱ/2, so c = (½ - ϱ/2)/2 = (1-ϱ)/4 > 0. ∎

*Cycles.* The cluster is an arc, and in (4) F is needed only on arcs and on sets of two arcs. `sim/transitive/cycle_constant.py` solves these linear equations in exact fractions and finds c = 1/12, 1/8, 49/300, 8/39, 2645/10556 for b = 3, ..., 7 and c > 0 for all b ≤ 20.

## 5. Proof of Theorem F and Corollary G

**Theorem F.** We use induction on N. View the network as fast blocks: a block consists of the b_N states with the same first N - 1 coordinates. It is a complete graph with the rate r_N, so K_in = EC_in for it. The quotient is the network with N - 1 levels and the rates b_Nr_1, ..., b_Nr_(N-1). A common factor of the rates does not change the sign of D, because D(aq) = D(q)/a for a > 0. Let r_N = 1/ε. All assumptions of Theorem C hold.

- *n/b_N ≥ 5 and N ≥ 3.* By induction there are R_2, ..., R_(N-1) such that D(σ) > 0 if r_j ≥ R_j for j ≤ N - 1. By (3) D(q) > 0 for all large r_N, and the bound R_N depends on r_1, ..., r_(N-1).
- *n/b_N = 4 and N = 3 (with any R_2), or N = 2 and b_1 ≥ 3.* The quotient has 4 states or is complete with equal rates. So D(σ) = 0 and c(σ) > 0, and D(q) = εc(σ)K_in + O(ε²) > 0 for large r_N.
- *N = 2 and b_1 = 2.* Here b_2 ≥ 3, and the network consists of two blocks. For r_2 > r_1 part 1 of Theorem V gives EC ≤ K. The proof in Section 3.3 of [`TRANSITIVE.md`](TRANSITIVE.md) gives strict inequalities in (4) there, by (i) and (ii). The term of (1) there with occupancy (0,2) is positive, because σD_0D_2 = 2n > n shows that ω_U takes different values, and m(S) > 0 for every nonempty S. So EC < K.

For n ≥ 5 and N ≥ 2 these are all cases. ∎

**Corollary G.** The blocks are the cosets xH. As H is normal, the total rate from a state of uH into vH is the same for all states of uH, so Theorem C applies. A connected transitive network with 3 states has equal rates. In the listed cases D(σ) > 0, or D(σ) = 0 and the bracket in (3) is positive. For |G/H| = 2 we have c(σ) = 0, and the bracket is K_in - EC_in. ∎

## 6. Scope

The proofs are not formalized. The bounds R_j and the factor in Corollary G are not explicit. Theorem F uses Theorem V of `TRANSITIVE.md` only for N = 2 and b_1 = 2 and in the induction from this case.
