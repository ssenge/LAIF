# Proofs: memoryless extinction in a spiking network with synaptic facilitation

## 0. Model and notation

N neurons, threshold θ ≥ 1, rates κ, λ > 0, all fixed; N → ∞. Neuron i has a potential U_i in {0, ..., θ} and a flag F_i in {0, 1}. Independent Poisson clocks: a spike clock of rate κ and a loss clock of rate λ for each neuron.

- Spike clock of i rings while U_i = θ: the neuron spikes. If F_i = 1 the spike is *efficient*: every j ≠ i with U_j < θ gets U_j + 1. In all cases then U_i = 0 and F_i = 1. If U_i < θ the ring does nothing.
- Loss clock of i rings: F_i = 0.

Write c0 = κ + λ, p = κ/c0, q = λ/c0, **v = 1 − p²** = q(1 + p).

For a state x: X = number of neurons with U = θ, F = 1; Y = number with U = θ, F = 0; F = number with F_i = 1; m = number with U < θ ("low"); ℓ and m0 = numbers of low neurons with flag 1 and 0. So F = X + ℓ, m = ℓ + m0, N = X + Y + m. For c > 0 let C_c = {x : X ≥ cN}.

τ is the hitting time of the absorbing region A_N of [1]: the states with Σ_{i≥k} s_{i,1} ≤ θ − k for some k in {1, ..., θ}, or s_{θ,0} + Σ_i s_{i,1} ≤ θ, where s_{i,f} counts neurons with potential i and flag f. We use only

(0.1) X = 0 implies x in A_N (take k = θ), and x in A_N implies X ≤ θ.

A_N is left never. Efficient spikes occur at rate κX.

## 1. Results

**Theorem 1 (upper bound, every initial state).** For N ≥ 2/v and every x, E_x τ ≤ (2/c0) e^{2/v} (log N) v^{−N}.

**Theorem 2 (growth rate).** For every c > 0, (1/N) log E_x τ → log(1/v) = log( (κ+λ)² / (λ(2κ+λ)) ), uniformly in x in C_c. Moreover, for every ε > 0, sup_{x in C_c} P_x( τ ≤ e^{−εN} v^{−N} ) → 0.

**Theorem 3 (memoryless extinction).** For every c > 0, uniformly in x in C_c and in t ≥ 0, P_x( τ > t E_x τ ) → e^{−t}.

**Theorem 4 (relaxation).** Let h_N = (log N)² and let μ_N be the quasi-stationary distribution. For every c > 0, sup over x in C_c and t ≥ 3h_N of the total variation distance between P_x( S(t) in · | τ > t ) and μ_N tends to 0. Since E τ grows exponentially, relaxation is negligible against extinction.

**Remark 5 (initial states near absorption).** Theorem 3 does not hold for all states outside A_N. If X ≤ J, then with probability at least (q/2)^J all these flags are lost before the neuron spikes and within the time u with e^{−c0 u} = 1/2; then X = 0. So P_x(τ ≤ u) ≥ (q/2)^J for every N. Let x have X = θ, one unflagged neuron at each level below θ, and all other neurons unflagged at θ. Then x is outside A_N and in M_N, and E_x τ → ∞: with a probability bounded below, the θ flagged neurons have no ring during a unit of time, after which a fixed fraction of the others has spiked exactly once and kept the flag; then the θ flagged neurons spike before any of them loses its flag and within a short time, which lifts these neurons to θ, and the state is in some C_c. So P_x(τ ≤ t E_x τ) ≥ (q/2)^θ for every t > 0 and N large, while an exponential law would give a limit that vanishes as t → 0. A condition such as x in C_c is needed.

## 2. Proof of Theorem 1

Fix x and u = (log N)/c0. The flags are dominated by independent two-state chains F̂_i with F̂_i(0) = 1, going up at every ring of the spike clock (whether or not U_i = θ) and down at every ring of the loss clock: F_i(t) ≤ F̂_i(t). At time u, P(F̂_i = 1) = p + q e^{−c0 u} = p + q/N.

Given the state at time u, let E be the event that each of the X(u) neurons with U = θ, F = 1 has a loss ring before its next spike ring, and within time u after time u. P(E | state) = (q(1 − 1/N))^{X(u)}. On E no efficient spike occurs in [u, 2u]: without efficient spikes no low neuron reaches θ, so a neuron counted in X during [u, 2u] was counted at time u and has not lost its flag. At time 2u, X = 0, so τ ≤ 2u. As X(u) ≤ Σ F̂_i(u),

P_x(τ ≤ 2u) ≥ E (q(1 − 1/N))^{Σ F̂_i(u)} = ( 1 − (p + q/N)(1 − q + q/N) )^N = ( 1 − (p + q/N)² )^N ≥ (v − 1/N)^N ≥ e^{−2/v} v^N,

using (p + q/N)² ≤ p² + (2pq + q²)/N ≤ p² + 1/N and 1 − y ≥ e^{−2y} for 0 ≤ y ≤ 1/2, with y = 1/(vN). The bound holds from every state, so τ is at most 2u times a geometric variable. ∎

## 3. Two product functions

For r in [0, 1] put a(r) = v − pq r and b(r) = v + p² r. Then

(3.1) q ≤ a(r) ≤ b(r) ≤ 1, b − a = pr, a − q b = p v (1 − r) ≥ 0, and p log a + q log b ≤ log(pa + qb) = log v.

(a(1) = q, b(1) = 1; the last inequality is concavity, pa + qb = v.) Define

A_r = a^F b^{N−F}, B_r = a^X b^{N−X}. Since F = X + ℓ: A_r ≤ B_r ≤ q^{−ℓ} A_r.

Both have logarithmic derivative in r bounded by c1 N with c1 = p/1 + p²/v (as pq/a ≤ p).

**Lemma 1 (many efficient spikes).** The generator L satisfies L A_r ≤ −c0 r ∂_r A_r + κ m0 A_r in every state. Hence, with r(s) = ρ e^{c0 s}, the process A_{r(s)}(S(s)) exp(−κ ∫_0^s m0) is a supermartingale as long as r(s) ≤ 1.

*Proof.* An efficient spike leaves F unchanged. A spike of an unflagged neuron changes F by +1, rate κY = κ(N − F − m0). A flag loss changes F by −1, rate λF. So L A_r / A_r = λF (b−a)/a − κ(N−F)(b−a)/b + κ m0 (b−a)/b. As c0 pq = λp and c0 p² = κp, the first two terms are −c0 r ∂_r A_r / A_r. Finally (b−a)/b = pr/(v + p² r) ≤ 1. ∎

**Lemma 2 (few efficient spikes).** For the process killed at its next efficient spike, B_r (r fixed) is a supermartingale. An efficient spike multiplies B_r by at most 1/q.

*Proof.* A spike of an unflagged neuron moves it from U = θ, F = 0 to a low state, both with factor b. A flag loss at a low neuron changes nothing. A flag loss at U = θ, rate λX, multiplies by b/a. Killing has rate κX. The killed generator gives B_r X (λ(b−a)/a − κ) = −(c0 X/a)(a − q b) B_r ≤ 0 by (3.1). An efficient spike turns one factor a into b, and lifted neurons turn factors b into a or b. ∎

At r = 1 the function B_1 = q^X is exactly harmonic for the killed process: it is the probability that no efficient spike ever happens.

## 4. The main estimate

For η > 0 let σ = σ_η be the first time with X ≤ ηN.

**Proposition 3.** Let T ≥ 1, S0 in [0, T], η in (0, 1) and ε > 0. Then there are a in (0, 1/2) and N0 such that for N ≥ N0 and every x,

P_x( σ ≤ T, G_σ ≥ S0 ) ≤ e^{εN} q^{−ηN} sup{ B_ρ(x) : 0 ≤ ρ ≤ e^{−c0 S0} } + v^{2N},

where G_σ is the good time in [0, σ], defined next.

*Phases.* Let b0 = a². On the path on [0, σ], a *bad excursion* is a maximal time interval on which m > b0 N and during which m > aN at some time. All other times are *good*. So m ≤ aN at good times. An excursion begins at time 0 or at a jump that takes m from at most b0 N to more than b0 N.

*Counting.* Let R be the number of clock rings up to T, a Poisson variable with mean c0 N T. With C = e² c0 + 2 log(1/v), P(R > CNT) ≤ e^{−CNT} ≤ v^{2N}. Assume R ≤ CNT. Each spike raises m by at most 1, so an excursion beginning after time 0 needs at least (a − a²)N − 1 ≥ aN/4 spikes before m exceeds aN (N large). So there are at most J = 1 + 4CT/a excursions. In an excursion, group the efficient spikes in blocks of θ. A neuron that does not spike from the first spike of a block to the last one gets θ increments or is already at θ, so after the block it is at θ. Hence at the end of a block m is at most the number of spikes in it, and if the excursion goes on, that number exceeds a²N. So the number of efficient spikes in all excursions is at most K = θ(CT/a² + J). J and K do not depend on N.

*Sum over patterns.* Number the rings 1, ..., R. The pattern consists of the ring numbers at which excursions begin and end, and those of the efficient spikes inside excursions, including the ring that ends an excursion, together with the integer g such that G_σ lies in [g/N, (g+1)/N). There are at most (CNT + 1)^{2J+K} (NT + 1) patterns, a polynomial in N. Fix a pattern. It assigns a phase to the time between any two consecutive rings, so along the path the phase is a function of the number of rings so far. The phase at a ring is the phase just before it; the bound K covers the efficient spikes at rings that end an excursion. Below, G_s is computed with these assigned phases.

Put ρ = e^{−c0 (g+1)/N}, and let r(s) = ρ e^{c0 G_s} with G_s the good time in [0, s]; it is adapted. Let Z be A_{r(s)} e^{−κaNG_s} in good phases and B_{r(s)} e^{−κaNG_s} in excursions, where r is constant during excursions. A path is killed as soon as one of these events happens: m > aN in a phase assigned good; m > a²N just before a ring listed as the start of an excursion; an efficient spike in an assigned excursion at a ring not listed; G_s ≥ (g+1)/N. All four are decided by the past, and a path that has the pattern is never killed before σ. Then r(s) ≤ 1 for surviving paths, and:

- in good phases Z is a supermartingale by Lemma 1;
- in excursions, between listed efficient spikes, by Lemma 2;
- at a listed efficient spike Z grows by a factor at most 1/q (Z is constant between rings in an excursion);
- at a change from excursion to good, A ≤ B, so Z does not grow;
- at a change from good to excursion, just before the ring ℓ ≤ m ≤ a²N, so after it B ≤ q^{−(a²N+1)} A. If an excursion begins at time 0, start with Z = B.

So for the stopped process, E Z_σ ≤ q^{−K − J(a²N+1)} B_ρ(x). At σ ≤ T, on the pattern, r(σ) in [e^{−c0/N}, 1], so A and B at r(σ) are at least e^{−c1 c0} times their value at r = 1 (1 − e^{−c0/N} ≤ c0/N). In an excursion B_1 = q^X ≥ q^{ηN}; in a good phase A_1 ≥ q^{ℓ} B_1 ≥ q^{aN + ηN}. Therefore

P_x(pattern, σ ≤ T) ≤ e^{c1 c0} e^{κaNT} q^{−ηN − aN − K − J(a²N+1)} B_ρ(x).

If G_σ ≥ S0 then ρ ≤ e^{−c0 S0}, because G_σ < (g+1)/N. Summing over patterns gives the claimed bound with the exponent N( κaT + (a + Ja²) log(1/q) ) + O(log N), and Ja² ≤ a² + 4CTa. Choose a small depending on T and ε, then N large. ∎

**Corollary 4.** (i) For every ε > 0 there is η1 > 0 such that for each η ≤ η1 there are T and N0 with, for N ≥ N0, all x and all t ≥ T: P_x( t ≤ σ_η ≤ t + 1 ) ≤ e^{εN} v^N.
(ii) For every c > 0 there are η in (0, c) (as small as wanted) and c' > 0 such that for every fixed T' and N large, sup_{x in C_c} P_x(σ_η ≤ T') ≤ e^{−c'N}.
(iii) For every c, ε > 0, for η small and N large, for all x in C_c and t ≥ 0: P_x(σ_η ≤ t) ≤ e^{−c'N} + (t + 1) e^{εN} v^N.

*Proof.* (i) Choose η with q^{−η} ≤ e^{ε/4}, S0 with v + p² e^{−c0 S0} ≤ v e^{ε/4}, and T = S0 + 4 log(1/v)/(κη) + 1. By the Markov property at time t − T it is enough to bound, from any x, P_x(T ≤ σ ≤ T + 1). Use Proposition 3 on [0, T + 1] with ε/4. If G_σ ≥ S0: B_ρ ≤ b(ρ)^N ≤ (v e^{ε/4})^N for ρ ≤ e^{−c0 S0}. If G_σ < S0, the excursions have total length at least T − S0 before σ, with X > ηN, so efficient spikes come at rate at least κηN there, while R ≤ CN(T+1) allows at most K of them. Fix a pattern as in the proof of Proposition 3; the assigned excursion time is then adapted, and by a time change the probability of the pattern together with this event is at most P(Poisson(κηN(T − S0)) ≤ K). The mean is at least 4 log(1/v) N, so this is at most v^{3N} for N large, and the sum over the polynomially many patterns, plus the event R > CN(T+1), is at most 2v^{2N}. Together at most e^{εN} v^N.

(ii) For x in C_c and any ρ, B_ρ(x) ≤ a(ρ)^{cN} b(ρ)^{(1−c)N} ≤ γ^N with γ = max over ρ in [0,1] of a^c b^{1−c} < 1, as a < 1 and b ≤ 1 for all ρ. Apply Proposition 3 with S0 = 0, and η, ε so small that e^{ε} q^{−η} γ < 1.

(iii) Combine (ii) for T' = T + 1 with (i) for the unit intervals covering [T, t]. ∎

**Proof of Theorem 2.** For N > θ/η, σ_η ≤ τ by (0.1). By (iii) with ε/2, P_x(τ ≤ e^{−εN} v^{−N}) → 0 uniformly on C_c, so E_x τ ≥ (1/2) e^{−εN} v^{−N} for N large. Theorem 1 gives the other side. ∎

## 5. Leaving the states with few facilitated neurons

**Lemma 5.** There are c* > 0, u* and δ* > 0 such that for N large and every x, with probability at least δ* the process hits A_N or C_{c*} within time u*. Hence from every x the probability of hitting neither within time h is at most (1 − δ*)^{⌊h/u*⌋}.

*Proof.* Let w > 0 be small and J0 large, chosen below. *Case X ≤ J0:* as in Remark 5, X = 0 is reached within a constant time with probability at least (q/2)^{J0}. *Case X = j > J0:* call the j neurons with U = θ, F = 1 at time 0 the set I. A neuron of I stays at θ until its first spike ring, which is efficient if its loss clock has not rung. Consider the intervals I1 = [0, w], I2 = (w, 2w], I3 = (2w, 3w]. The number of neurons of I whose first spike ring falls into a given one of them, with no loss ring in [0, 3w], is binomial with j trials and success probability at least κw e^{−3(κ+λ)w}. If J0 w is large enough this number is at least θ in I1 and in I3 with probability at least 3/4. Then: every neuron without a spike ring in I1 is at θ at time w. Take a neuron with no spike ring in I1, exactly one in I2, none in I3 and no loss ring in I2 or I3. It spikes in I2, so its flag is 1, and it gets θ increments in I3 or reaches θ before; at time 3w it has U = θ, F = 1. The number of such neurons is binomial with N trials and success probability κw e^{−(3κ+2λ)w}, so with probability at least 3/4 it is at least c* N with c* = κw e^{−(3κ+2λ)w}/2, for N large. Both events hold with probability at least 1/2. The last statement is the Markov property. ∎

## 6. Coupling

**Lemma 6.** Let c > 0 and h_N = (log N)². Run two copies from x, y in C_c with the same clocks. Then P(the copies differ at time h_N) → 0 uniformly in x, y in C_c.

*Proof.* Take η < c from Corollary 4. By part (iii), up to probability o(1), X > ηN in both copies during [0, h_N]. Let σ be the first time this fails in one of them.

*Low neurons.* Let one copy start from any state with m(0) low neurons. A neuron that is low at time s < σ has had fewer than θ efficient spikes since its last spike, or since time 0 if it has not spiked. Before σ efficient spikes come at rate at least κηN. With π(u) = P(Poisson(κηNu) < θ), so that ∫_0^∞ π = θ/(κηN),

(6.1) E[m(s); σ > s] ≤ m(0) π(s) + ∫_0^s κN π(s − u) du ≤ m(0) π(s) + θ/η.

The bound also holds conditionally on all loss clocks: these are independent of the spike clocks, and the rate bound before σ is not affected.

*Flags that differ.* Let D(s) be the set of neurons whose flags differ, and M = m + m' the sum over the two copies. A neuron at θ in both copies has flag 1 in both after a spike ring, and a neuron that is low in both keeps its flags. So a neuron can enter D only at a spike ring while it is low in at least one copy; call this a *bad ring*. It leaves D at its next loss ring at the latest. By (6.1) with m(0) ≤ N,

E[|D(s)|; σ > s] ≤ N e^{−λs} + ∫_0^s κ E[M(u); σ > u] e^{−λ(s−u)} du ≤ N e^{−λs} + 2θ/η + 2κθ/(ηλ).

*One attempt.* Start from any pair of states with X > ηN in both copies. Let s1 = (log N)/λ, K1 = 1 + 2θ/η + 2κθ/(ηλ), and d = η/(16κθ). By Markov's inequality, with probability at least 1/2 either σ ≤ s1, or |D(s1)| ≤ 4K1 and M(s1) ≤ 4K1 (E[M(s1); σ > s1] ≤ 2θ/η + o(1) ≤ K1, as N π(s1) → 0). In the second case let H be the event that every neuron of D(s1) has a loss ring in [s1, s1 + d/2]. Given the past, P(H) ≥ δ1 = (1 − e^{−λd/2})^{4K1}. Given the past and all loss clocks after s1, the expected number of bad rings in [s1, s1 + d] before σ is, by (6.1) from time s1, at most

κ ∫_0^d ( M(s1) π(u) + 2θ/η ) du ≤ 4K1 θ/(ηN) + 2κθd/η ≤ 1/8 + o(1).

So with probability at least δ1/2, given the past, H holds and there is no bad ring in [s1, s1 + d] before σ. Suppose also σ > s1 + d. Then D is empty from s1 + d/2 on. In [s1 + d/2, s1 + d] every ring of a spike clock is at a neuron that is at θ in both copies with equal flags, so the same spikes are efficient in both. With probability 1 − o(1) there are at least θ of them. After θ efficient spikes a neuron that has not spiked in this half is at θ in both copies; one that has spiked was reset to 0 in both at the same time and received the same increments since. So the copies agree, and they agree from then on.

Hence every attempt, of length s1 + d, ends with σ or with agreement with probability at least δ1/5 for N large, from every starting pair. In [0, h_N] there are at least (λ/2) log N attempts for N large, so P(no agreement at h_N, σ > h_N) ≤ (1 − δ1/5)^{(λ/2) log N − 1} → 0. ∎

## 7. Proof of Theorem 3

It suffices to treat small c, since C_c grows as c decreases; let c ≤ c* with c* from Lemma 5. Write h = h_N, o(1) for quantities that tend to 0 uniformly in the states and times mentioned, x0 for the state with all neurons at θ with flag 1, and G(t) = P_{x0}(τ > t).

(7.1) *P_x(τ > t) = G(t) + o(1) for x in C_c, t ≥ 0.* For t ≥ h by Lemma 6; for t < h both sides are 1 − o(1) by Corollary 4 (iii), as σ ≤ τ.

(7.2) *From every x, with probability 1 − o(1), the process hits A_N or C_c within time h.* Lemma 5.

(7.3) *P_x(s < τ ≤ s + h) = o(1) for every x and s ≥ h.* Start at time s − h. By (7.2) A_N or C_c is hit by time s with probability 1 − o(1). In the first case τ ≤ s. In the second, τ comes within 2h after a state of C_c, which has probability o(1) by Corollary 4 (iii).

(7.4) *G(s + t) = G(s) G(t) + o(1) for s, t ≥ 0.* Let R be the first time ≥ s in A_N or C_c; R ≤ s + h with probability 1 − o(1). By the strong Markov property and (7.1), P(τ > s + t) ≤ P(τ > s) (G((t − h)^+) + o(1)) + o(1) (trivial for t < h) and P(τ > s + t) ≥ P(τ > s + h) (G(t) + o(1)) − o(1). For the second, note that τ > s + h and R ≤ s + h imply that the state at R is in C_c. Use G(s) − G(s + h) = o(1) and G((t − h)^+) − G(t) = o(1): by (7.3) for times at least h, and by Corollary 4 (iii) for times below 2h.

The function G is continuous and decreases from 1 to 0. Let β = β_N be the time with G(β) = e^{−1}. By Theorem 2, β grows exponentially in N. By (7.4), G(β/n)^n → e^{−1} for every fixed n, so G(kβ/n) → e^{−k/n} for all k, n, and by monotonicity G(tβ) → e^{−t} uniformly in t ≥ 0. With (7.1) the same holds from every x in C_c.

*The mean.* From every x, by (7.2), P_x(τ > 2β) ≤ G(2β − h) + o(1) ≤ 1/2 for N large. So P_x(τ > 2kβ) ≤ 2^{−k}, the variables τ/β are uniformly integrable, and E_x τ/β → 1 uniformly in x in C_c. ∎

## 8. Proof of Theorem 4

The counts chain S on its irreducible class M_N is finite, so μ = μ_N exists (M_N is irreducible by [1]) and P_μ(τ > t) = e^{−χt} with χ = −lim (1/t) log P_x(τ > t) for x in M_N. As in Section 7 let c ≤ c*. For c small M_N contains a state x1 of C_c: the state x of Remark 5 lies in M_N and reaches some C_c with positive probability, at a state with X > θ, which is outside A_N and hence in M_N. From (7.2) and (7.1), for x in C_c, P_x( hit C_c at some time in [2β, 2β + h] ) ≥ e^{−2} − o(1). After k rounds the time is at least 2βk, so P_{x1}(τ > 2βk) ≥ (e^{−2} − o(1))^k, and χ ≤ (2 + o(1))/(2β) = (1 + o(1))/β, and χh → 0.

*Closeness.* Start from μ. By (7.2) the process hits A_N or C_c within time h up to o(1), and P_μ(τ ≤ h) = 1 − e^{−χh} = o(1). So up to o(1) it hits C_c at a time R ≤ h. Let x in C_c. By Corollary 4 (iii), for η small, X > ηN on [0, 3h] up to o(1), when starting from x. So for each value r ≤ h of R, the process from x is at time r in C_η up to o(1), and by Lemma 6 for C_η, applied to these two states for the remaining time (Lemma 6 holds for every time ≥ h, since copies that agree stay together), the laws at any time t in [2h, 3h] differ by o(1) in total variation. As P_μ(S(t) in ·, τ > t) = e^{−χt} μ and P_x(τ ≤ 3h) = o(1), the law P_x(S(t) in · | τ > t) is within o(1) of μ, uniformly in x in C_c and t in [2h, 3h].

*Later times.* Let w(t) = P_x(τ > t) and let e_N → 0 bound the probability in (7.2). For t ≥ h, on τ > t − h the process hits neither A_N nor C_c during [t − h, t] with probability at most e_N w(t − h). So

(8.1) P_x(C_c is hit in [t − h, t]) ≥ w(t) − e_N w(t − h),

and from a state of C_c the process survives another 4h with probability 1 − o(1). Hence w(t + h) ≥ (1 − o(1)) (w(t) − e_N w(t − h)). As w(2h) ≥ 1/2 for N large, induction over steps of h gives w(t) ≥ w(t − h)/2 for all t ≥ h and N large, and so w(t) ≥ w(t − 3h)/8 for t ≥ 3h.

Now let t ≥ 3h, and let R' be the first time in [t − 3h, t − 2h] with a state in C_c. By (7.2) from time t − 3h, P_x(τ > t, no R') ≤ e_N w(t − 3h) ≤ 8 e_N w(t). From R' the remaining time lies in [2h, 3h], so P_x(S(t) in ·, R' exists) = P_x(R' exists) (μ + o(1)) by the previous step. Dividing by w(t), which is P_x(R' exists)(1 − o(1)) + O(e_N) w(t), the law P_x(S(t) in · | τ > t) is within o(1) of μ. ∎
