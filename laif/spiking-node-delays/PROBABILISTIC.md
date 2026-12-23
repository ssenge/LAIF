# Networks with probabilistic gates

23 December 2026

A *probabilistic threshold gate* with potential s (weighted sum minus threshold) fires with probability σ(s) = 1/(1 + e^{−s}), independently of all other gates and rounds [1]. The synchronizers of this folder also work for networks of such gates, up to a small error. The number of seconds per phase does not change, and the neurons grow by a term that is logarithmic in the error.

## Theorem 7

*Let N have n probabilistic threshold gates with m edges and in-degree at most Δ, where Δ ≥ 2. Let the weights and thresholds be ηz with a common unit η > 0 and integers z of at most β ≥ 2 bits. Let r ≥ 1, 0 < ε < 1 and K = ⌈log₂(2rn/ε)⌉. There is a network N' with*

    O(T(T + L)² + T(T + L)n + (T + L) log(Δβ) + (m + n)(β + log Δ) + nK(β + log Δ))

*neurons and phases of O(T(T + L)³ + (T + L)² log(Δβ)) seconds, such that for all round lengths up to T and all latencies up to L the following holds. The firing pattern of u_1, ..., u_n in the phases 0, ..., r and the firing pattern of N in the rounds 0, ..., r have a joint distribution in which they agree with probability at least 1 − ε.*

*The adversary may choose the round lengths and latencies depending on everything that happened before.* For L = 1 this is the node-delay model of [1]. The network also contains probabilistic gates. In the same way the bounds of Corollary 6 hold with the additional term nK(β + log Δ).

**Comparison.** For node delays the previous bound is Õ(T⁸ · poly(Δ) · n) neurons and Õ(T¹⁰ log Δ) seconds, where Õ hides factors polylogarithmic in n and r [1]. Here the bounds are O(T³ + T² n + T log(Δβ) + (m + n)(β + log Δ) + nK(β + log Δ)) neurons and O(T⁴ + T² log(Δβ)) seconds.

## Step 1: a probabilistic gate from independent bits

**Lemma A.** *Let q = e^{−η} and let B ≥ 1. Let b_0, ..., b_{B−1} and b* be independent bits with P(b_i = 1) = σ(−2^i η) and P(b* = 1) = q^{2^B}. For every integer a with 0 ≤ a < 2^B the event "b* = 1 or Σ 2^i b_i ≥ a" has probability q^a = e^{−ηa}.*

*Proof.* Let X have the geometric distribution P(X = x) = (1 − q)q^x. Write X = Y + 2^B Z with 0 ≤ Y < 2^B. Then P(Y = y, Z = z) = (1 − q) q^y q^{2^B z}, so Y and Z are independent, P(Z ≥ 1) = q^{2^B}, and P(Y = y) is proportional to q^y, which is the product of q^{2^i} over the binary digits i of y that are 1. So the digits of Y are independent, and digit i is 1 with probability q^{2^i}/(1 + q^{2^i}) = σ(−2^i η).
So (b*, b_0, ..., b_{B−1}) has the distribution of (1[Z ≥ 1], digits of Y), the event is X ≥ a, and P(X ≥ a) = q^a. ∎

**Lemma B.** *Let p ∈ (0, 1]. Take independent bits f_1, g_1, f_2, g_2, ... with P(f_i = 1) = 1/2 and P(g_i = 1) = p. Let i be the first index with f_i = 1 or g_i = 1, and put y = 1 if f_i = 0, and y = 0 if f_i = 1. Then P(y = 1) = p/(1 + p), and i > K has probability at most 2^{−K}.*

*Proof.* For each index the process ends with y = 0 with probability 1/2, it ends with y = 1 with probability p/2, and otherwise it goes on. So P(y = 1) = (p/2)/(1/2 + p/2), and P(i > K) = ((1 − p)/2)^K ≤ 2^{−K}. ∎

**The circuit of a gate v.** Let the potential be s = ηa' with an integer a', and a = |a'|. Then a < 2^B for B = β + ⌈log₂(Δ + 1)⌉. Take K independent copies of the bits of Lemma A and of a fair bit f_i. Let g_i be the event of Lemma A in copy i, so P(g_i = 1) = p = e^{−|s|}. Lemma B gives y with P(y = 1) = e^{−|s|}/(1 + e^{−|s|}) = σ(−|s|), if we put y = 0 when no index up to K ends the process.
The new state of v is y if s < 0, and 1 − y if s ≥ 0. Its probability is σ(s), and the difference to the process without the bound K has probability at most 2^{−K}.

All K copies share one computation of the sign of a' and of a, with O((δ + 1)(β + log Δ)) NOR gates for in-degree δ. Each comparison takes O(B) gates. The bit y is the OR over i ≤ K of "f_i = 0, g_i = 1, and all f_j, g_j with j < i are 0". With prefix ORs from NOR gates of any fan-in this takes O(K) gates in O(1) layers.
Together there are S = O((m + n)(β + log Δ) + nK(β + log Δ)) gates in d = O(log(Δβ)) layers, and J = nK(B + 2) random bits.

## Step 2: random bits in the network

We take the network of Theorem 3 for a circuit whose gates may also read random bits. For every random bit with probability σ(λ) there are two neurons:

- a probabilistic neuron ρ with an edge of weight ω from c_0 and threshold ω − λ, where ω is a large number,
- a neuron x_ρ with threshold 1, a self-loop of weight 1, an edge of weight 1 from ρ, and an edge of weight −2 from k_2. The gates of the circuit read x_ρ.

The neurons ρ are excitatory. Every probability in (0, 1) is σ(λ) for some real λ.

**Claim.** *Suppose that up to some second s\* no ρ fires at the end of a round in which no spike of c_0 arrived. Then up to second s\*, in every turn each x_ρ is on from some second ≤ T(0) + 2A until the pulse of k_2, if ρ fired in this turn, and otherwise it is off during the whole turn. In both cases the proof of Theorem 3 holds, with the values of the x_ρ in turn p as additional inputs of the circuit.*

*Proof.* The argument goes forward in time and uses only what happened before. In each turn exactly one spike of c_0 arrives at ρ, so ρ fires at most once, up to second T(0) + A, and its spike makes x_ρ fire up to second T(0) + 2A. No inhibitory spike arrives at x_ρ before the pulse of k_2. If ρ does not fire, nothing switches x_ρ on. The gates of layer 1 have base 2G = 20A, and T(2G) ≥ T(0) + 20A.
So an x_ρ with value 1 is on from a second before T(a) for every base a of a gate that reads it, and one with value 0 sends no spikes in this turn. This is what the proof uses about inputs of gates. The pulse of k_2 switches off all x_ρ up to second T(H + G) + 2A, as it does for quick gates, and the consequences are over in second T(H + G) + 4A < T(D). ∎

**Independence.** Let ρ end its round in which the spike of c_0 of turn p arrives. Its potential is λ, and it fires with probability σ(λ), whatever happened before. This holds for every choice of the adversary, since round lengths and latencies depend on the past only. So, taking these decisions in the order of time, the bits of all ρ in all turns are independent with the right probabilities.
Two neurons that decide in the same second are independent by the definition of the model.

**Errors.** In a round without a spike of c_0 the potential of ρ is λ − ω, and it fires with probability less than e^{λ−ω}. The phases 0, ..., r have at most (r + 1)AD seconds, so all ρ together have at most J(r + 1)AD such rounds. Let ω be the largest λ plus ln(2J(r + 1)AD/ε). Then with probability at least 1 − ε/2 no ρ fires in such a round before the end of phase r, and the Claim applies up to this second. Neither D nor J depends on ω.
Within r rounds of n gates the bound K changes a state with probability at most rn2^{−K} ≤ ε/2.

**Proof of Theorem 7.** Couple the two networks as follows. Let the gate v of N in round p + 1 use the bits of turn p, and further independent bits if its process does not end within K steps; for ρ in a round without a spike of c_0 nothing is used. By Lemmas A and B and the independence this gives the right distribution for N. If none of the two errors occurs, Theorem 3 with the additional inputs shows that u_v fires in phase p if and only if v fires in round p, for p = 0, ..., r.
The network has 2J neurons more than the one of Theorem 3 with the values S and d above, and J = O(nK(β + log Δ)). ∎

For the bounds of Corollary 6 the bits are drawn in every turn of a phase, and only those of the last turn enter new states, since g1_v is the only gate behind h_v and has value 0 in the other turns. A phase of that network has at most kAD' seconds, where D' is the length of its ring, so there kD' takes the place of D in the choice of ω.

## Scope

- The number r of phases enters the size through K, and the weight ω through its logarithm.
- *Real weights.* Let the weights and thresholds be real with absolute values of at most U. Rounding them to multiples of η changes a potential by at most (Δ + 1)η/2, and a firing probability by at most (Δ + 1)η/8, since σ has slope at most 1/4. For η = ε/(rn(Δ + 1)) this adds at most ε/8 to the error, and β = O(log(UΔrn/ε)).
- In [1] a biased bit is made from uniformly random gates. Here the probabilistic neurons have different thresholds.

Not formalized: Theorem 7.

## Numerical check

`sim/probabilistic.py <seed> <seconds>` computes the probability of Lemmas A and B exactly for small parameters, runs the network of Step 2 for random circuits with random bits and compares each phase with the synchronous run that uses the same bits, and compares the frequency of the bits with their probabilities.

## References

1. Y. Hitron, M. Parter, G. Perri. The computational cost of asynchronous neural communication. ITCS 2020, LIPIcs 151, 48. doi:10.4230/LIPIcs.ITCS.2020.48.
