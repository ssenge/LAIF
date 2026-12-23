# Edge delays and node delays together

23 December 2026

In this variant, named in [1, Section 1.2], both kinds of delay occur at once. The construction of Theorem 1 in [README.md](README.md) also works here, with other constants.

## Model

The model is that of [README.md](README.md) with one change: a spike sent on the edge (u, v) in second s arrives in second s + ℓ(u, v, s), where 1 ≤ ℓ(u, v, s) ≤ L is chosen by the adversary for every edge and every second. Spikes that arrive in the same second add up, also if they come from the same neuron. Self-loops have latency 1, as in the edge-delay model of [1]. For T = 1 this is the edge-delay model of [1], and for L = 1 the node-delay model.

## Theorem 3

Let N, C, S and d be as in Theorem 1, let T, L ≥ 1, and put A = T + L − 1.

*There is a network N' with*

    20TA² + 10dA + 45A + 3 + 2S + (2TA + 6)n

*neurons, among them u_1, ..., u_n, and for all round lengths up to T and all latencies up to L there are seconds 0 = B_0 < B_1 < B_2 < ... with B_{p+1} − B_p ≤ A(20TA² + 10dA + 45A), such that u_v fires in one of the seconds B_p, ..., B_{p+1} − 1 if and only if v fires in round p of N.*

**Corollary 4.** *Let N have n threshold gates with m edges, in-degree at most Δ, where Δ ≥ 2, and integer weights and thresholds of at most β ≥ 2 bits. Then O(T(T + L)² + T(T + L)n + (T + L) log(Δβ) + (m + n)(β + log Δ)) neurons and O(T(T + L)³ + (T + L)² log(Δβ)) seconds per phase are enough.*

For T = 1 these are the bounds O(L² + L n + ...) and O(L³ + ...) of the [synchronizer for edge delays](../spiking-varying-latency-not/SYNCHRONIZER.md), and for L = 1 those of Corollary 2. To our knowledge no bound for both delays together was stated before.
Corollary 4 follows from Theorem 3 as Corollary 2 from Theorem 1.

## Construction

The network of Theorem 1 with these changes: G = 10A, K = 2TA, E = G(d + 2), H = E + GK + 5A, D = H + 2G; the threshold and the self-loop of every u_v have weight A + 1, and so have, with a minus sign, the edges from k_0 to the u_v.

**Size.** D = 10A(d + 2) + 20TA² + 5A + 20A = 20TA² + 10dA + 45A. There are 3 resets, 2(S + 2n) neurons in quick gates and K + 2 further neurons for every v.

## Proof

**Basic facts.** A spike sent in second s arrives at most L seconds later, in a round that ends at most T − 1 seconds after that. So a neuron that is made to fire by a single spike fires between 1 and A seconds after the sender. The token makes one step of the ring in 1 to A seconds. T(a) is the second in which c_a fires in the turn considered.
The words *on* and *off* are used as in Theorem 1. A neuron with a self-loop receives exactly one spike of its own in the round after a round in which it fired, since self-loops have latency 1. A neuron that is on fires at least once in any T consecutive seconds.

**Lemma.** *Let g be a quick gate, or a neuron w_{v,j} with r_v in place of r, with base q, and let g be off up to second T(q).*

*(a) If no spike of r or of a reset arrives at g from the beginning of the round in which the spike of the ring arrives up to second s, then g is on from some second ≤ T(q) + A up to second s.*
*(b) If an input fires in one of the seconds T(q) + L, ..., T(q) + A, then g fires in this turn at most in the seconds T(q) + 1, ..., T(q) + 3A. We say that g flickers.*

*Proof.* (a) is clear. In (b) the neuron r fires in some second s' with T(q) + L < s' ≤ T(q) + 2A, and its spike arrives at g in some second s'' with T(q) + L < s'' ≤ T(q) + 2A + L. The only spike of the ring arrives up to second T(q) + L. In the round of g that contains s'' at most one spike of g itself and one of the ring arrive, so the weight is at most 0 and g does not fire at its end.
After that no spike of the ring and no own spike arrives, and g stays off. This round ends up to second T(q) + 3A. ∎

*Consequences of a flicker.* The spikes of g make neurons r fire up to second T(q) + 4A. The spikes of these arrive in rounds that end up to second T(q) + 5A.

**Invariant.** As in Theorem 1, in second T(0) of every turn p: u_v is on if v fires in round p of N, and otherwise off; all quick gates and all w_{v,j} are off; no spike of a neuron that is off, of a neuron r caused by such a neuron, or of a reset is still to arrive or lies in a round that has not ended.

*Copies.* The u_v do not change before second T(E). If u_v is on, it fires in one of the seconds T(0) + L, ..., T(0) + A, since these are T consecutive seconds. So a_v flickers and stays off for the rest of the turn. The consequences are over in second T(0) + 5A, and the round of b_v in which the spike of c_G arrives begins after second T(G) + 1 − T ≥ T(0) + 10A + 1 − T. So b_v is on until k_2 acts.
If u_v is off, a_v is on from some second ≤ T(0) + A at least until second T(E + G), since u_v is not switched on before. So a_v fires in one of the seconds T(G) + L, ..., T(G) + A, and b_v flickers and stays off for the rest of the turn. So b_v has the value of the state of v.

*Circuit.* By induction over the layers every gate of C with base q and value 1 is on from some second ≤ T(q) + A until k_2 acts, and with value 0 it flickers. Its inputs have bases of at most q − G. An input with value 1 is on from some second ≤ T(q − G) + A < T(q), so (b) applies. If all inputs have value 0, the consequences of their flickers are over in second T(q − G) + 5A ≤ T(q) − 5A, before the round begins in which the spike of the ring arrives, and (a) applies.

*Old states.* The neuron k_0 fires up to second T(E) + A, and its spike arrives at u_v up to second T(E) + A + L. No spikes of neurons w_{v,j} arrive then. If u_v is on, the weight in this round is (A + 1) − (A + 1) = 0, so u_v is off after that. The round ends up to second T(E) + 2A, and all consequences of the old states are over in second T(E) + 4A.

*New states, h_v = 1.* The gate h_v is on during all bases E + G + Gj, so all w_{v,j} flicker. Their spikes arrive at u_v in the seconds T(E + G + Gj) + 2, ..., T(E + G + Gj) + 3A + L. For different j these ranges are more than T seconds apart, so a round of u_v contains spikes of at most one w_{v,j}.
The spikes that arrive in one round of u_v arrive in at most T consecutive seconds, so they were sent in at most T + L − 1 = A different seconds, and w_{v,j} sends at most one in each second. So at most A of them arrive, and u_v stays off.

*New states, h_v = 0.* The gate h_v has a base of at most E − G and flickers, so nothing of r_v arrives after second T(E − G) + 5A. By (a) all w_{v,j} are on from second Z = T(E + GK) + A until k_1 acts, which is after second T(H) ≥ T(E + GK) + 5A. Let M be the smallest multiple of T with M > L. Then L < M ≤ L + T = A + 1 ≤ 2A.
In the M seconds Z + 1, ..., Z + M each w_{v,j} fires at least M/T times. The at least KM/T = 2AM spikes arrive in the seconds Z + 2, ..., Z + M + L, which meet at most M + L − 1 < 2M rounds of u_v. So more than A of them arrive in one round. This round ends up to second Z + M + A ≤ Z + 3A, so u_v fires up to this second, or it has fired before. Its self-loop keeps it on.

*End of the turn.* No spike of k_1 arrives before second T(H) + 1 > Z + M, and it arrives at every w_{v,j} up to second T(H) + A + L. The w_{v,j} are off after second T(H) + 2A, and their last spikes lie in rounds of u_v that end up to second T(H) + 3A. The u_v that are on stay on, and the others stay off, since only flickering neurons sent spikes to them.
In the same way k_2 switches off all quick gates up to second T(H + G) + 2A, and all consequences are over in second T(H + G) + 4A < T(D). If u_v is off now, the consequences of its old state were over in second T(E) + 4A. So the invariant holds for turn p + 1.

**Phases.** As in Theorem 1, let B_p for p ≥ 1 be the second in which the token is at position E + G for the p-th time. Here u_v is off from second T(E) + 2A < T(E + G) on until it is switched on. The token makes D steps between B_p and B_{p+1}, and each takes at most A seconds. ∎

The remark on one starter in [README.md](README.md) holds here with A in place of T: then u_v and c_0 fire for the first time in some of the seconds 1, ..., A, and each such u_v fires in one of the seconds T(0) + L, ..., T(0) + A.

## Numerical check

`sim/node_synchronizer.py <seed> <seconds> <largest T> <largest L>` runs random networks with both kinds of delay, for ten ways to choose the round lengths and seven ways to choose the latencies. Runs with L = 1 use the network of Theorem 1.

Not formalized: Theorem 3 and Corollary 4.

## References

1. Y. Hitron, M. Parter, G. Perri. The computational cost of asynchronous neural communication. ITCS 2020, LIPIcs 151, 48. doi:10.4230/LIPIcs.ITCS.2020.48.
