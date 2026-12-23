# The k-cap process: activity settles in one place for longer connections, and does not settle without positions

23 December 2026

In a simple model of a brain area, n neurons are connected by a random directed graph, and in every step exactly those k neurons fire that have the most incoming edges from the neurons that fired in the step before (ties are broken at random). This is the *k-cap process*. In [1] it is studied without any change of the connections, for a graph in which every neuron has a position and close neurons are more likely to be connected.

**Model [1].** The n vertices are independent uniform points of the cube [0,1]^d. Every directed edge (y, x) is present with probability exp(−|x − y|²/(2σ²)), independently. A_0 is a uniformly random set of k vertices, chosen without looking at the edges. A_{t+1} consists of the k vertices x with the largest F_t(x) = number of edges from A_t to x.

In [1] it is shown for σ = Θ(k^{−1/d}) and n = k^β with β ≥ 2 + d that A_t lies in one small ball after polylog(k) steps. It is asked there whether k^{−1/d} is a true threshold, that is, whether the process behaves like one on a pure random graph, or in some weaker way, for σ = k^{−1/d−ε} or σ = k^{−1/d+ε}. We treat the case +ε. For the directed random graph G(n, p), in which all edges have the same probability, no convergence is expected in [1].

| | Previous best bound [1] | Here |
|---|---|---|
| σ = k^{−1/d+ε}, 0 < ε < 1/d | open; one ball for ε = 0 | almost all of A_t lies in one ball of radius O(σ), for all t from 2 to k^{1/9} (Theorem 1) |
| No positions, G(n, p) with constant p | no convergence expected | A_t is almost disjoint from all earlier sets for n/(k^{3/2} (ln n)³) steps (Theorem 2) |

So k^{−1/d} is not a threshold for longer connections: two steps are enough for the activity to settle in one place, for every range of the connections that is a fixed power of k below the size of the cube. To our knowledge both statements are new.

**Theorem 1.** *Let d ≥ 1, 0 < ε < 1/d and β ≥ 2 + d be constants, σ = k^{−1/d+ε} and n = ⌈k^β⌉. There are constants R (that depends on d) and c > 0 such that with probability 1 − o(1) as k → ∞ there is a point z\* for which, for all t with 2 ≤ t ≤ k^{1/9}, at least k − k^{1−c} vertices of A_t have distance at most Rσ from z\*.*

**Theorem 2.** *Let 0 < p < 1 be constant and let k → ∞ and n → ∞ with (ln n)^5 ≤ k and k^{3/2} (ln n)³ ≤ n. In the directed graph G(n, p) let T = ⌊n/(k^{3/2} (ln n)³)⌋. With probability 1 − o(1), for every t < T the set A_{t+1} has at most √k/ln n vertices in A_0 ∪ ... ∪ A_t.*

In Theorem 2 about Tk = n/(√k (ln n)³) different vertices fire in the first T steps, and no set of vertices is visited again.

Status: Proof.paper, with simulations. Not formalized in Lean.

## Idea

The first set A_0 is spread out evenly up to random fluctuations. For σ much larger than k^{−1/d} a vertex x sees about M = kσ^d vertices of A_0, and the fluctuation of this number between different places has the order √M. The number of edges to x has a further random part, also of order √M. So for every σ the place of a vertex has an influence of the same order as the choice of its edges. The k best out of n vertices are extreme cases, for which √(ln k) such deviations add up. So the number of selected vertices differs between places by factors, and we show that one place is better than all others that are not close to it by a factor of at least 1 + 1/ln k. From then on the randomness of the edges is negligible, and the process moves to the place with the largest weighted number of firing vertices.

## Notation

We measure lengths in units of σ. The cube is Q = [0, ℓ]^d with ℓ = 1/σ = k^{1/d−ε}, and the edge probability is g(x − y) with g(x) = e^{−|x|²/2}. Let L = ln k, M = kσ^d = k^{dε} (the expected number of vertices of A_0 per unit volume) and ν = nσ^d. Constants c, C > 0 depend on d, ε and β and may change. "With high probability" (whp) means with probability 1 − o(1). For a set S of vertices let μ_S(x) = Σ_{y∈S} g(x − y) and let F_S(x) be the number of edges from S to x. A single edge from x to itself changes F_S(x) by at most 1 and does not matter below. We take β = 2 + d for the estimates of exponents; for larger β they are better.

## Lemma 1: edges are almost deterministic for all sets at once

**Lemma 1.** *Let K ≥ 40. Whp for every set S of k vertices all but at most 16k/K vertices x satisfy |F_S(x) − μ_S(x)| ≤ K(√(μ_S(x) ln n) + ln n).*

*Proof.* Fix the positions and S. The numbers F_S(x) for different x are independent, since they use different edges. By Bernstein's inequality one x violates the inequality with probability at most 2n^{−K/4}. So q given vertices all violate it with probability at most (2n^{−K/4})^q, and some q vertices do so with probability at most n^q (2n^{−K/4})^q ≤ n^{−q(K/4−2)}. There are at most n^k sets S. For q = ⌈16k/K⌉ we have q(K/4 − 2) ≥ 4k − 32k/K ≥ 3k. So the lemma fails with probability at most n^{−2k}. ∎

The lemma holds for all sets, so it can be used in every step, although the edges stay the same.

**Lemma 2.** *Whp the following holds for every set S of k vertices. Let m = max_{z∈Q} μ_S(z), and let m ≥ k^{c_1} for a constant c_1 > 0. Let K = m^{1/4} and κ = m^{−1/4} L². Let S' be the set of the k vertices with the most edges from S. Then all but at most 16k/K vertices x of S' satisfy μ_S(x) ≥ (1 − 4κ)m.*

*Proof.* Let z be a point with μ_S(z) = m. For |x − z| ≤ κ/L and |z − y| ≤ C√L we have g(x − y) ≥ (1 − κ/2) g(z − y), and the y ∈ S with |z − y| > C√L contribute at most k^{−9} to μ_S(z). So μ_S(x) ≥ (1 − κ)m for all x ∈ Q with |x − z| ≤ κ/L. The expected number of vertices in this region is at least cν(κ/L)^d ≥ c k^{β−1+dε−d/4}, which is at least k^{1+d/2}, and whp every ball of radius at least k^{−1/4}L around a point of Q contains at least half and at most twice the expected number of vertices. So at least 2k vertices x have μ_S(x) ≥ (1 − κ)m. By Lemma 1 with this K at least 2k − 16k/K ≥ k of them have F_S(x) ≥ (1 − 2κ)m, since K(√(m ln n) + ln n) ≤ κm for large k. So every x ∈ S' has F_S(x) ≥ (1 − 2κ)m. If x is not one of the exceptions of Lemma 1, then μ_S(x) ≥ (1 − 4κ)m. (If μ_S(x) < (1 − 4κ)m, then F_S(x) < (1 − 4κ)m + κm.) It is enough to have Lemma 1 for the K that are powers of 2, which changes constants only. ∎

## The set A_1

Fix A_0. For a point x ∈ Q let F(x) be a sum of independent bits with the probabilities g(x − a), a ∈ A_0, let μ(x) and s²(x) be its mean and variance, and let p_C(x) = P(F(x) ≥ C). Let Π(C) = ν∫_Q p_C, the expected number of vertices with F_0 ≥ C up to the vertices of A_0 themselves. Let C\* be the smallest integer C with Π(C) ≤ k. Let

 Λ(z) = ν ∫_Q p_{C\*}(x) g(z − x) dx, X(z) = ln Λ(z), m = max_{z∈Q} Λ(z).

This is the expected value of μ_{A_1}(z) up to small errors, see Lemma 6.

**Typical sets A_0.** Whp every ball of radius 1 around a point of Q contains between cM and CM points of A_0, and |μ(x) − E μ(x)|, |∇(μ − E μ)(x)| and |s²(x) − E s²(x)| are at most C√(ML) for all x ∈ Q, by Bernstein's inequality on a fine net. We call such sets typical. If at most √M points are moved, this remains true with larger constants.

**Lemma 3.** *Let A_0 be typical. Then cM ≤ m ≤ k. Let z be a point with Λ(z) ≥ e^{−3}m, and let w_z be the probability density proportional to p_{C\*}(x)g(z − x) on Q.*
*(a) For every η > 0 there is a constant ρ = ρ(η, d) such that w_z gives at most η to the points at distance more than ρ from z.*
*(b) There is a number H\* with c√(L/M) ≤ H\* ≤ C√(L/M), the same for all such z, such that P(F(x) = C)/P(F(x) ≥ C) = (1 + o(1))H\* for |C − C\*| ≤ 2 and for all x outside a set of w_z-measure o(1). The integral of this ratio over the exceptional set is o(H\*).*

*Proof.* We prove the parts in the order in which they are needed.

*Tails.* Let F be a sum of independent bits with mean μ and variance s², where cM ≤ s² ≤ μ ≤ CM, and let k^{−C} ≤ P(F ≥ C') ≤ 1/4. Put t = (C' − μ − 1/2)/s, so t ≤ C√L. By Cramér's theorem on moderate deviations P(F ≥ C') = (1 + o(1))(1 − Φ(t)) with the normal distribution function Φ, since L^{3/2}/√M → 0. For the ratio let θ > 0 be the number for which the tilted law P_θ(F = j) ∝ e^{θj}P(F = j) has mean C'. It is a law of a sum of independent bits with variance s_θ² = (1 + o(1))s², and θ = (1 + o(1))t/s if t → ∞. The local limit theorem gives s_θP_θ(F = C' + j) = (2π)^{−1/2}e^{−j²/(2s_θ²)} + O(1/s_θ) for all j ≥ 0. So

 P(F ≥ C')/P(F = C') = Σ_{j≥0} e^{−θj} P_θ(F = C' + j)/P_θ(F = C') = (1 + o(1))/θ if t → ∞. (1)

In every case the ratio P(F = C')/P(F ≥ C') is at most C√(L/M).

*Upper bound for p.* Let x ∈ Q and P_0 = min(p_{C\*}(x), 1/4) ≥ k^{−β−1}. The mean E μ is constant up to the influence of the boundary of Q, and it does not decrease by more than k^{−9} if x moves away from the boundary. So on a part of the ball of radius L^{−2} around x of at least a fixed fraction, μ is at least μ(x) − C√(ML)L^{−2}, and s² changes by a factor 1 + O(L^{−2}). This changes t by O(L^{−3/2}) and t² by o(1). By Cramér's theorem p_{C\*} ≥ cP_0 on this part. Hence k ≥ Π(C\*) ≥ cνL^{−2d}P_0, that is, P_0 ≤ CL^{2d}k/ν ≤ k^{−c}. So p_{C\*}(x) ≤ k^{−c} for all x ∈ Q, in particular C\* > μ(x), and t is of order √L wherever p_{C\*}(x) ≥ k^{−β−1}. The points with p_{C\*}(x) < k^{−β−1} contribute o(1) to Π and to every Λ(z).

*The bounds for m.* We have p_{C\*−1} ≤ p_{C\*} + O(1/√M) ≤ 1/4. By (1) Π(C\*) ≥ (1 − C√(L/M))Π(C\* − 1) − o(1) ≥ (1 − o(1))k. The integral of Λ over Q is at least cΠ(C\*), and Q has volume k/M. So m ≥ cM. Clearly Λ ≤ Π(C\*) ≤ k.

*(a)* For every y ∈ Q the integral of νp_{C\*} over the unit ball around y is at most e^{1/2}Λ(y) ≤ e^{1/2}m ≤ e^{4}Λ(z). The shell of points at distance between r and r + 1 from z is covered by C(r + 1)^{d−1} such balls, and g(z − x) ≤ e^{−r²/2} there. So w_z gives at most C(r + 1)^{d−1}e^{−r²/2} to the shell. The sum over r ≥ ρ is small.

*(b)* The argument for the upper bound, applied to Λ(x) in place of Π, gives m ≥ Λ(x) ≥ cνL^{−2d}p_{C\*}(x) for every x ∈ Q with p_{C\*}(x) ≥ k^{−β−1}. So p_{C\*} ≤ CL^{2d}m/ν on Q. Let the exceptional set consist of all x with p_{C\*}(x) < L^{−1}m/ν. Its w_z-measure is at most CL^{−1}, since Λ(z) ≥ e^{−3}m. All other x have p_{C\*}(x) between L^{−1}m/ν and CL^{2d}m/ν, where m/ν lies between k^{−β} and k^{−c}. For these x the number t(x)²/2 is, by Cramér's theorem, ln(ν/m) + O(ln L), and ln(ν/m) has the order L. So t(x) is the same for all of them up to a factor 1 + o(1). They have μ(x) ≥ C\* − C√(ML). Since C\* > μ everywhere, also where E μ is largest, C\* ≥ max E μ − C√(ML). So E μ(x) ≥ max E μ − C√(ML): the loss of E μ(x) by the boundary is O(√(ML)), and so is the loss of E s²(x). Hence s²(x) = vM(1 + o(1)) with the constant v = ∫g(1 − g) > 0. By (1) the ratio for C' = C\* is (1 + o(1))t(x)/s(x), which is the same number H\* up to 1 + o(1). Changing C\* by at most 2 changes t by O(1/√M). On the exceptional set the ratio is at most C√(L/M) where p_{C\*} ≥ k^{−β−1}, and the rest has a w_z-measure of at most Cnk^{−β−1}/m = O(1/(kM)) = o(H\*). ∎

The number H\* depends on A_0, but it always lies between c√(L/M) and C√(L/M).

**Lemma 4 (one point moves).** *Let A_0 be typical, let one point move from a⁻ to a, and let φ(x) = g(x − a) − g(x − a⁻). Let z and z' be points with Λ(z), Λ(z') ≥ e^{−5/2}m before the move. Then X(z) − X(z') changes by H\*(∫φ w_z − ∫φ w_{z'}) + o(H\*).*

*Proof.* Let F' be the sum without the moving point. Then P(F ≥ C) = P(F' ≥ C) + g·P(F' = C − 1), with g(x − a⁻) before and g(x − a) after the move. So p_C(x) changes by φ(x)P(F' = C − 1), which is (1 + o(1))φ(x)H\*p_C(x) for x that are not exceptional. For fixed C the change of X(z) is (1 + o(1))H\*∫φw_z + o(H\*). The number C\* changes by at most 1, since F changes by at most 1. By Lemma 3 (b) a change of C\* by 1 changes X(z) and X(z') by the same amount up to o(H\*). ∎

For every z ∈ Q, also with small Λ(z), the same calculation with the upper bound C√(L/M) for the ratio shows that Λ(z) changes by at most CH\*Λ(z) + o(1). (Where p_{C\*}(x) < k^{−β−1}, also p_{C\*−1}(x) ≤ 2k^{−β−1}, since otherwise the ratio bound at C\* − 1 would give a larger p_{C\*}(x). So these points contribute o(1) before and after the move.)

**Lemma 5 (the best place is unique).** *There is a constant R_0 = R_0(d) such that for every δ = δ(k) → 0 with δ ≥ 1/L, whp there is a point z_0 with Λ(z) ≤ (1 − δ)m for all z ∈ Q with |z − z_0| > R_0.*

*Proof.* Let z_1, z_2, ... be a net of Q such that the balls U_i = Q ∩ B(z_i, 1) cover Q and every point lies in at most C of them. For each i let D_i be the maximum of X over U_i minus the maximum of X over Q \ B(z_i, R_0). Let E_i be the event that A_0 is typical, that U_i contains a point with Λ = m, and that D_i ≤ 2δ. (Then D_i ≥ 0.) If the lemma fails for a typical A_0, then some E_i happens, with z_0 = z_i.

*A chain of configurations.* Fix i. Let P⁺ ⊂ U_i be a ball of radius 1/(2√d), which exists also at the corners of Q, and let P⁻ = P⁺ + u ⊂ Q be a translate with |u| = R_1, where R_1 is a large constant. Condition on the positions of all points of A_0 up to the exchange of a ∈ P⁺ with a + u ∈ P⁻. So N points are paired positions, and whp N has the order M. Each of these points is in P⁺ or in P⁻ with probability 1/2, independently. This can be generated as follows: take a uniformly random order of the N points and an independent binomial number s with parameters N and 1/2, and let the first s points be in P⁺. Fix the order. Let D_i(s) be the value for s.

*Each step helps the place i.* Let the state s be typical with max_{U_i} X ≥ ln m − 1 and 0 ≤ D_i(s) ≤ 1. Let z ∈ U_i be a point where X is maximal in U_i in state s, and z' one where it is maximal in Q \ B(z_i, R_0) in state s + 1. Then Λ(z) ≥ e^{−1}m. In state s + 1 the value at z' is at least the value at a point where X is maximal in Q \ B(z_i, R_0) in state s. This value is at least e^{−2}m in state s, since D_i(s) ≤ 1. As one step changes Λ(z') by at most CH\*Λ(z') + o(1), and also the maximum in this way, Λ(z') ≥ e^{−2−o(1)}m holds in state s too. So z and z' satisfy the conditions of Lemmas 3 and 4. By Lemma 3 (a) with η = 1/2, w_z gives at least 1/2 to the points at distance at most ρ from z, where g(x − a) ≥ e^{−(ρ+2)²/2}. And ∫g(x − a⁻)w_z is as small as we like if R_1 is large. So ∫φw_z ≥ 2c_2 with a constant c_2 that does not depend on R_0. And ∫φw_{z'} ≤ ∫g(x − a)w_{z'} ≤ c_2 if R_0 is large, by Lemma 3 (a), since |z' − a| ≥ R_0 − 1. By Lemma 4 D_i(s + 1) ≥ D_i(s) + c_2H\*/2. Also |D_i(s + 1) − D_i(s)| ≤ CH\*. In the same way X(z) ≥ ln m − 1 remains true for z ∈ U_i for the next J = ⌊c_3√(M/L)⌋ states with a small constant c_3, if U_i contains a point with X = ln m in the first state, since all values change by at most CH\* relative to each other in a step.

*Counting.* Let S_i be the set of the s for which E_i holds and |s − N/2| ≤ C√(NL). For s ∈ S_i the values D_i(s + j) with 1 ≤ j ≤ J are positive: they increase by at least c_2H\*/2 in each step while they are at most 1, and they cannot get back from above 1/2 to 0. In the same way at most 4δ/(c_2H\*) + 1 of the numbers s, ..., s + J are in S_i. The binomial probabilities b(s + j) and b(s) for these s and j ≤ J differ by a factor of at most C, since b(s + 1)/b(s) = 1 + O(√(L/N)). Split S_i greedily into blocks: a block starts at the smallest s ∈ S_i that is left and contains all elements up to s + J. The probability of a block is at most C(4δ/(c_2H\*) + 1)b(s), and the probability of the states s + 1, ..., s + J is at least cJb(s). These sets are disjoint for different blocks. So

 P(E_i) ≤ C ((δ/H\* + 1)/J) P(E'_i) + k^{−9} ≤ C(δ + √(L/M)) P(E'_i) + k^{−9},

where E'_i is the event that A_0 is typical (with the larger constants), D_i > 0, and max_{U_i}X ≥ ln m − 1.

*Sum over i.* If D_i > 0 and D_{i'} > 0, then |z_i − z_{i'}| ≤ R_0 + 1, since otherwise U_{i'} lies in Q \ B(z_i, R_0) and U_i in Q \ B(z_{i'}, R_0), and each maximum would be larger than the other one. So at most C(R_0) of the events E'_i happen together, and Σ_i P(E'_i) ≤ C(R_0). Hence Σ_i P(E_i) ≤ C(δ + √(L/M)) + o(1) = o(1). ∎

**Lemma 6.** *Whp μ_{A_1}(z) = Λ(z) + O(k^{−c}m) for all z ∈ Q.*

*Proof.* Given A_0, the other n − k vertices x are independent, each with a uniform position and its own edges. So Π(C)(1 − k/n) is the expected number of them with F_0(x) ≥ C. By (1) the ratio P(F(x) = C)/P(F(x) ≥ C) is at least c√(L/M) for |C − C\*| ≤ 2 and all x with p_{C\*}(x) ≥ k^{−β−1}, and the other x do not matter for Π. So Π(C\* + 2) ≤ k(1 − cH\*) and Π(C\* − 2) ≥ k(1 + cH\*). The numbers of vertices with F_0 ≥ C\* ± 2 differ from their means by at most √k L whp, and H\*k ≥ c k√(L/M) is larger than √k L by a power of k, since M = k^{dε} with dε < 1. The vertices of A_0 change the number by at most Σ_{a∈A_0} p_{C\*−2}(a) + L² ≤ k^{1−c'}, where c' = β − 2 + dε − o(1) ≥ d, so this is o(1) + L². So A_1 contains all vertices with F_0 ≥ C\* + 2 and is contained in the set of those with F_0 ≥ C\* − 2. For C = C\* ± 2 the sum of g(z − x) over the vertices with F_0(x) ≥ C has the mean (1 + O(√(L/M)))Λ(z) + O(1) for every z ∈ Q, since the ratio is at most C√(L/M) wherever p_{C\*}(x) ≥ k^{−β−1}, and by Bernstein's inequality on a fine net it differs from it by at most C(√(mL) + L) for all z, whp. All these errors are at most k^{−c}m, since m ≥ cM. ∎

## Proof of Theorem 1

Take δ = 1/L. By Lemmas 5 and 6 whp there is a point z_0 with μ_{A_1}(z) ≤ (1 − δ/2)m_1 for all z with |z − z_0| > R_0, where m_1 = max μ_{A_1} ≥ cM. Lemma 2 with S = A_1 gives that all but k^{1−c} vertices of A_2 satisfy μ_{A_1}(x) ≥ (1 − 4κ)m_1 with κ = k^{−c}. Since 4κ < δ/2, they have distance at most R_0 from z_0.

*Later steps.* Let S be a set of k vertices of which all but q lie in the ball B(z_0, r) with R_0 ≤ r ≤ 2R_0 and q ≤ k^{1−c}. The ball is covered by a constant number of balls of radius 1, so m = max μ_S ≥ c_4k. Let S'' be the part of S in the ball. For x ∈ Q outside of the ball let x' be the nearest point of the ball. (If z_0 is close to the boundary, x' lies in Q too, since Q is convex and contains z_0.) Then |x − y|² ≥ |x' − y|² + |x − x'|² for all y in the ball. So μ_{S''}(x) ≤ e^{−|x−x'|²/2}m, and μ_S(x) ≤ e^{−|x−x'|²/2}m + q. By Lemma 2, with K = m^{1/4}, all but 16k/K ≤ Ck^{3/4} vertices x of the next set satisfy μ_S(x) ≥ (1 − 4κ)m, where κ ≤ Ck^{−1/4}L². For those with x outside the ball this gives |x − x'|² ≤ C(κ + q/k).

For A_2 this holds with q = k^{1−c}, and for all later sets with q ≤ Ck^{3/4}. We take c < 1/4. So the radius grows from A_2 to A_3 by at most k^{−c/2+o(1)}, and after that by at most Ck^{−1/8}L in each step. For t ≤ k^{1/9} the sum is o(1), so the radius remains below 2R_0. This proves the theorem with R = 2R_0. ∎

## Proof of Theorem 2

Let q = √k/ln n and h = ln n. We show by induction on t that whp A_{t+1} has at most q vertices in W_t = A_0 ∪ ... ∪ A_t, for all t < T. We look at the edges out of a vertex only when it fires for the first time. Suppose that A_t has o ≤ q vertices that fired before (o = 0 for t = 0). The edges out of the N = k − o other vertices are independent of everything up to now. So F_t(x) = a(x) + B(x) with 0 ≤ a(x) ≤ o, where the B(x) are independent and binomial with parameters N and p (N − 1 if x is one of these vertices).

Let u be the largest integer with n P(B ≥ u) ≥ 4k for the binomial variable B with parameters N − 1 and p. Whp (with probability 1 − e^{−ck}) at least k vertices have B(x) ≥ u, so all vertices of A_{t+1} have F_t(x) ≥ u and B(x) ≥ u − q. Since 1/n ≤ P(B ≥ u) and k ≥ h^5, u is at most Np + C√(kh). For the binomial distribution the ratio P(B = j)/P(B ≥ j) increases with j, and it is at most C√(h/k) for j ≤ u + 1: let j = Np + τ with |τ| ≤ C√(kh), and i = ⌊√(k/h)⌋. The quotients P(B = l + 1)/P(B = l) decrease in l, and at l = j + i they are at least 1 − C(|τ| + i + 1)/k ≥ 1 − C√(h/k). So P(B ≥ j) ≥ i(1 − C√(h/k))^i P(B = j) ≥ c√(k/h) P(B = j). (For smaller j the ratio is smaller.) So for one more step P(B ≥ u) ≤ 2P(B ≥ u + 1) ≤ 8k/n, and

 P(B ≥ u − q − 1) ≤ (1 + C√(h/k))^{q+1} P(B ≥ u) ≤ e^{C/√h + o(1)} · 8k/n ≤ 9k/n for large n.

The set W_t has at most (t + 1)k ≤ Tk vertices. So the number of x ∈ W_t with B(x) ≥ u − q is at most a sum of independent bits with mean at most 9Tk²/n ≤ 9√k/h³ (the additional −1 covers the case N − 1). By Chernoff's inequality it is larger than q = √k/h with probability at most e^{−q} ≤ e^{−h^{3/2}}. The sum of all failure probabilities over t < T ≤ n is o(1). ∎

## Scope

- Theorem 1 is about ε > 0 fixed. The case ε = 0 is the result of [1], which also gives a smaller radius of order σ√(ln k/k) after polylog(k) steps. Theorem 1 gives the radius O(σ). For ε < 0 no statement is made.
- The constants are not optimized, and the proof is asymptotic. Theorem 2 needs k of at least a power of ln n.
- The steps in both theorems are those of the process without a change of the connections (no plasticity) and without an outside stimulus, as in [1].

## Simulations

`sim/kcap.py` runs the process with n = 1000k vertices and fixed edges. The table shows the fraction of A_t in the best ball of radius σ around one of its vertices, as the mean over 5 runs.

| d | k | ε | σ | t = 0 | t = 1 | t = 2 | t = 3 | t = 8 |
|---|---|---|---|---|---|---|---|---|
| 1 | 100 | 1/4 | 0.032 | 0.13 | 0.74 | 0.91 | 1.00 | 1.00 |
| 1 | 100 | 1/2 | 0.100 | 0.28 | 0.94 | 1.00 | 1.00 | 1.00 |
| 1 | 400 | 1/4 | 0.011 | 0.05 | 0.71 | 1.00 | 1.00 | 1.00 |
| 1 | 400 | 1/2 | 0.050 | 0.14 | 0.81 | 1.00 | 1.00 | 1.00 |
| 1 | 400 | 3/4 | 0.224 | 0.51 | 1.00 | 1.00 | 1.00 | 1.00 |
| 2 | 100 | 1/8 | 0.178 | 0.15 | 0.78 | 1.00 | 1.00 | 1.00 |

For small k the best place holds only a part of A_1, and sometimes a third step is needed. In the same runs with ε = −1/(4d), which the theorem does not cover, the activity is in one ball from t = 3 on as well.

Without positions, one run of 60 steps for each case:

| k | n | p | Vertices that fired | Largest number of vertices of a set A_t that fired before |
|---|---|---|---|---|
| 100 | 100,000 | 0.1 | 5,815 | 11 |
| 100 | 100,000 | 0.5 | 5,804 | 11 |
| 400 | 400,000 | 0.1 | 23,270 | 27 |
| 400 | 400,000 | 0.5 | 23,251 | 28 |

In the last step a uniformly random set would contain about 6 and 23 such vertices. These sizes are far below those for which the theorems are proved: n is smaller than k^{2+d} in Theorem 1, and k is smaller than (ln n)^5 in Theorem 2.

Run: `python sim/kcap.py`

## References

[1] M. Reid, S. Vempala. The k-cap process on geometric random graphs. COLT 2023, PMLR 195. arXiv:2203.12680.
