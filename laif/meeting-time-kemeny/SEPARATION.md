# A bound by the separation time

*29 December 2026*

The notation is that of Theorem 4 in [README.md](README.md). For a state x let

&emsp;sep_x(t) = 1 - min_z p_t(x,z), s_x = ∫_0^∞sep_x(t)dt, σ = max_x s_x.

So sep_x(t) is the separation between π and the law at time t of the walk from x, and s_x is the mean time to stationarity in separation. For two states x and y let I = ∫_0^∞sep_x(t)sep_y(t)dt.

**Theorem 7.** For every finite irreducible reversible chain and all states x and y

- (a) m(x,y) ≤ I + max_zF(z),
- (b) F(x) ≤ M + s_x and m(x,y) ≤ M + s_x + s_y - I,
- (c) m(x,y) ≤ ½K + (3/2)σ.

## Proof

For one state all terms are 0 or trivial, so let there be at least two states. Put g_x(t) = 1 - sep_x(t) = min_z p_t(x,z). Then g_x(0) = 0. From P_x(X_t = z) ≥ g_x(t)π_z for all z and the stationarity of π it follows that P_x(X_(t+u) = z) ≥ g_x(t)π_z for u ≥ 0. So g_x does not decrease, and it tends to 1, exponentially fast. As a minimum of finitely many smooth functions it is locally Lipschitz. Let

&emsp;b_x(t,z) = P_x(X_t = z) - g_x(t)π_z ≥ 0.

This is a measure on the states with total mass sep_x(t), and b_x(0,.) = δ_x. As πQ = 0, for almost all t

&emsp;(d/dt)b_x(t,.) = b_x(t,.)Q - g_x'(t)π. (1)

By the definition of ν in Theorem 4 (Q_1+Q_2)m(u,v) = -1 + 1{u=v}ν_u/π_u² ≥ -1 for all u and v. Taking the mean over v with law π, where the mean of Q_2m is 0, gives QF ≥ -1. Write b_x(t)F = Σ_zb_x(t,z)F(z).

**(a)** Let J(t) = Σ_(u,v)b_x(t,u)b_y(t,v)m(u,v). Then J(0) = m(x,y) and J(t) → 0 for t → ∞. By (1), for almost all t,

&emsp;J'(t) ≥ -sep_x(t)sep_y(t) - g_x'(t)·b_y(t)F - g_y'(t)·b_x(t)F.

So

&emsp;m(x,y) ≤ I + ∫_0^∞[g_x'(t)·b_y(t)F + g_y'(t)·b_x(t)F]dt. (2)

Here b_y(t)F ≤ sep_y(t)·max F, and likewise for x. Since g_x' = -sep_x' and g_y' = -sep_y', the integral of g_x'·sep_y + g_y'·sep_x is sep_x(0)sep_y(0) = 1. This proves (a).

**(b)** By (1) and QF ≥ -1 we have (d/dt)(b_x(t)F) ≥ -sep_x(t) - g_x'(t)M. We integrate from t to ∞, where b_x(t)F tends to 0, and get

&emsp;b_x(t)F ≤ M·sep_x(t) + S_x(t), where S_x(t) = ∫_t^∞sep_x(u)du. (3)

For t = 0 this is F(x) ≤ M + s_x. We insert (3) for x and for y into (2). As in (a), the terms with M give M in total. Integration by parts gives

&emsp;∫_0^∞g_x'(t)S_y(t)dt = [-sep_x(t)S_y(t)]_0^∞ - ∫_0^∞sep_x(t)sep_y(t)dt = s_y - I,

and in the same way the other term is s_x - I. So m(x,y) ≤ I + M + s_x + s_y - 2I, which is (b).

**(c)** By (a) and (b) m(x,y) ≤ I + M + σ and m(x,y) ≤ M + 2σ - I. The mean of the two right sides is M + (3/2)σ, and M ≤ ½K by [1, Proposition 4.1]; a proof is also in Section 1 of [GENERAL.md](GENERAL.md). ∎

## Remarks

**Comparison with Theorem 5.** The bound (c) is smaller than 1.495·K exactly if σ < (0.995·2/3)·K, for example if σ ≤ 0.663·K. It is at most K if σ ≤ K/3, and it is close to ½K if σ is small compared with K.

**Examples.** If each walk jumps at rate 1 to a state chosen with law π, where it may also choose its present state, then sep_x(t) = e^(-t), so σ = 1, while K = n - 1 for n states. So (c) is better than 1.495·K for all n ≥ 3. If π is uniform, then I = ½, F = M = (n-1)/2 and m(x,y) = n/2 for x ≠ y, so there is equality in (a) for every n ≥ 2. For two states σ = K, and (c) only gives 2K.

If F is constant, for example for vertex-transitive chains, then (a) gives m(x,y) ≤ M + I ≤ ½K + σ.

## Scope

The proof is not formalized and does not use a computer. `sim/separation.py` tests the bounds in floating point on random chains with 2 to 6 states.

## Reference

1. Z. Loevseth. The mean coalescence time of reversible random walks is less than the maximal commute time. Hexagon preprint 2612.06349, version 2, 2026.
