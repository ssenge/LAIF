# A synchronizer for neurons with different round lengths

23 December 2026

Paper: [paper/main.pdf](paper/main.pdf) (LaTeX source in `paper/`), also hexagon:2612.06567.

In the node-delay model of [1] every neuron has its own clock: it adds up the spikes of a round and fires at the end of the round, and its rounds last between 1 and T seconds, chosen by an adversary. A synchronizer turns a synchronous network N into a network N' that shows the
same firing pattern phase by phase for all round lengths. The known construction goes through a model with edge latencies up to 5T² [1]. The network below works in the node-delay model directly.

| | Previous best bound [1, Theorem 5] | Here (Corollary 2) | Status |
|---|---|---|---|
| Neurons, for n threshold gates, m edges, in-degree at most Δ, integer weights of β bits | Õ(T⁸ · poly(Δ) · n) | O(T³ + T² n + T log(Δβ) + (m + n)(β + log Δ)) | Proof.paper |
| Seconds per simulated round | Õ(T¹⁰ log Δ) | O(T⁴ + T² log(Δβ)) | Proof.paper |

With edge latencies up to L in addition, O(T(T + L)² + T(T + L)n + (T + L) log(Δβ) + (m + n)(β + log Δ)) neurons and O(T(T + L)³ + (T + L)² log(Δβ)) seconds are enough ([BOTH_DELAYS.md](BOTH_DELAYS.md)). If k outputs take turns and share a pool of neurons, 1 ≤ k ≤ n, the terms T(T + L)² + T(T + L)n become T²(T + L)²(1 + n/k) for phases that are longer by a factor of O(k(1 + log k / log(T + L))); for bounded Δ, β and k = n this gives O(n + T²(T + L)²) neurons ([SHARED_POOL.md](SHARED_POOL.md)). For networks of probabilistic gates, n(β + log Δ) log(rn/ε) further neurons give the right joint distribution of r rounds up to an error ε ([PROBABILISTIC.md](PROBABILISTIC.md)). To our knowledge the bounds are new. The bound of [1] does not name β. Every threshold gate of in-degree Δ has equivalent integer weights of O(Δ log Δ) bits (classical), so β = O(Δ log Δ) can be assumed in the comparison.

## Model

Time runs in seconds 0, 1, 2, .... The rounds of a neuron v are consecutive intervals of seconds that start with second 1; round i has t(v, i) seconds, where 1 ≤ t(v, i) ≤ T is chosen by the adversary. In [1] the length t(v) of the rounds of v does not change; the variant with t(v, i) is mentioned there, and it contains the first one.
A spike sent in second s arrives in second s + 1, also on a self-loop. A neuron fires in the last second of a round if and only if the total weight that arrives in this round is at least its threshold. The neurons that fire in second 0 are given.
Every neuron is excitatory (outgoing weights ≥ 0) or inhibitory (≤ 0).

## Theorem 1

Let N have the neurons 1, ..., n, and let the state of v in round p + 1 be a Boolean function of the states in round p. Let C be a circuit of S NOR gates of any fan-in in d ≥ 1 layers, in which a gate h_v computes the complement of the next state of v; a gate reads states and gates of earlier layers. The gates h_v may lie in any layer, and different v may have the same h_v. The states in round 0 are given.

*For every T ≥ 1 there is a network N' with*

    10T³ + 10dT + 54T + 3 + 2S + (T² + 7)n

*neurons, among them u_1, ..., u_n, and for all round lengths there are seconds 0 = B_0 < B_1 < B_2 < ... with B_{p+1} − B_p ≤ T(10T³ + 10dT + 54T), such that u_v fires in one of the seconds B_p, ..., B_{p+1} − 1 if and only if v fires in round p of N.*

## Construction

Put G = 10T, K = T² + 1, d' = d + 2, E = Gd', H = E + GK + 4T and D = H + 2G. All weights that are not named are 0.

- **Ring.** Neurons c_0, ..., c_{D−1} with threshold 1 and edges c_a → c_{a+1} (indices modulo D) of weight 1.
- **Quick gate** with base q and some inputs: an excitatory neuron g with threshold 1, a self-loop of weight 1 and an edge of weight 1 from c_q, and an inhibitory neuron r with threshold 1, edges of weight 1 from the inputs and an edge of weight −2 to g. Its value is the NOR of the inputs.
- **Layers.** For every v a quick gate a_v with input u_v and base 0, and a quick gate b_v with input a_v and base G. The gates of layer i of C are quick gates with base G(i + 1), i = 1, ..., d, and read b_v in place of the state of v.
- **Outputs.** For every v an inhibitory neuron r_v with threshold 1 and an edge of weight 1 from h_v, and neurons w_{v,0}, ..., w_{v,K−1} with threshold 1, a self-loop of weight 1, an edge of weight 1 from c_{E+G+Gj} to w_{v,j}, an edge of weight −2 from r_v, and an edge of weight 1 to u_v.
  The neuron u_v has threshold T + 1 and a self-loop of weight T + 1.
- **Resets.** Inhibitory neurons with threshold 1: k_0 with an edge of weight 1 from c_E and edges of weight −(T + 1) to all u_v, k_1 with an edge of weight 1 from c_H and edges of weight −2 to all w_{v,j}, k_2 with an edge of weight 1 from c_{H+G} and edges of weight −2 to the neuron g of every quick gate.
- **Start.** In second 0 the neuron c_0 fires, u_v fires if v fires in round 0 of N, and no other neuron fires.

**Size.** D = 10T(d + 2) + 10T(T² + 1) + 4T + 20T = 10T³ + 10dT + 54T. There are 3 resets, 2(S + 2n) neurons in quick gates, and K + 2 further neurons for every v.

## Proof

**Basic facts.** A spike sent in second s arrives in second s + 1, which lies in one round of the target. This round ends in one of the seconds s + 1, ..., s + T. So a neuron that is made to fire by a single spike fires between 1 and T seconds after the sender. In particular one spike, the *token*, travels around the ring, with 1 to T seconds for each step.
T(a) is the second in which c_a fires in the turn considered.

A neuron with a self-loop receives exactly one spike of its own in the round after a round in which it fired. We say that g, w_{v,j} or u_v is *on* from second s to second s' if it fires in s and at the end of each of its rounds that end up to s'. Then it fires at least once in any T consecutive seconds of this time, since its rounds have at most T seconds. A neuron of this kind is *off* if it does not fire. A quick gate or a w_{v,j} that is off can be switched on only by the ring,
and a u_v that is off only by a round in which at least T + 1 spikes of neurons w_{v,j} arrive. No neuron fires more than once in a second.

**Lemma.** *Let g be a quick gate, or a neuron w_{v,j} with r_v in place of r, with base q, and let g be off up to second T(q).*

*(a) If from the round of g in which second T(q) + 1 lies up to second s no spike of r or of a reset arrives at g, then g is on from some second ≤ T(q) + T up to second s.*
*(b) If an input fires in one of the seconds T(q) + 1, ..., T(q) + T, then g fires in this turn at most in the seconds T(q) + 1, ..., T(q) + 2T. We say that g flickers.*

*Proof.* The spike of the ring arrives in second T(q) + 1, and (a) follows. In (b) let the input fire in second s. Then r fires in some second s' with s < s' ≤ s + T, and its spike arrives in second s' + 1, with T(q) + 3 ≤ s' + 1 ≤ T(q) + 2T + 1. In the round of g that contains this second at most one spike of g itself and one of the ring arrive, so the weight is at most 0 and g does not fire at its end. After that no spike of the ring and no own spike
arrives, and g stays off. The rounds before this round end in second s' ≤ T(q) + 2T at the latest. ∎

*Consequences of a flicker.* The spikes that g sends make neurons r fire up to second T(q) + 3T. These spikes arrive up to second T(q) + 3T + 1, in rounds that end up to second T(q) + 4T.

**Invariant.** At the beginning of turn p = 0, 1, 2, ..., in second T(0): u_v is on if v fires in round p of N, and otherwise off; all quick gates and all w_{v,j} are off; no spike of a neuron that is off, of a neuron r caused by such a neuron, or of a reset is still to arrive or lies in a round that has not ended.

It holds for p = 0. Let it hold for p.

*Copies.* The u_v do not change before k_0 fires, which is after second T(E). So a_v flickers if u_v is on. If u_v is off, a_v is on at least until u_v is switched on, and this can happen only after second T(E + G), when the first w_{v,j} may fire. In the first case a_v stays off for the rest of the turn, and by the consequences of the flicker and T(G) ≥ T(0) + 10T the gate b_v is on until k_2 acts.
In the second case a_v fires in one of the seconds T(G) + 1, ..., T(G) + T, so b_v flickers and then stays off for the rest of the turn, whatever a_v does later. So b_v has the value of the state of v.

*Circuit.* By induction over the layers every gate g of C with value 1 is on from second T(q) + T until k_2 acts, and with value 0 it flickers, where q is its base. All its inputs have bases of at most q − G. If one of them has value 1, it is on from second T(q − G) + T < T(q) on, fires in one of the seconds T(q) + 1, ..., T(q) + T, and (b) applies. If all have value 0, the consequences of their flickers are over in second T(q − G) + 4T.
The round of g in which second T(q) + 1 lies begins after second T(q) + 1 − T, which is later. So (a) applies.

*Old states.* The neuron k_0 fires once, up to second T(E) + T, and its spike arrives at u_v up to second T(E) + T + 1. No spikes of neurons w_{v,j} arrive then. If u_v is on, the weight in this round is (T + 1) − (T + 1) = 0, and u_v is off after that. This round ends up to second T(E) + 2T, and all consequences of the old states are over in second T(E) + 4T.

*New states, h_v = 1.* The next state of v is 0. The gate h_v is on during all bases E + G + Gj, so all w_{v,j} flicker. Their spikes arrive at u_v in the seconds T(E + G + Gj) + 2, ..., T(E + G + Gj) + 2T + 1. For different j these ranges are more than T seconds apart, so a round of u_v contains spikes of at most one w_{v,j}, and at most T of them. So u_v stays off.

*New states, h_v = 0.* The next state of v is 1. The gate h_v flickers with a base of at most E − G, so r_v sends nothing that matters after second T(E − G) + 4T. By (a) all w_{v,j} are on from second A = T(E + GK) + T until k_1 acts, which is after second T(H) ≥ T(E + GK) + 4T. In the T seconds A + 1, ..., A + T each of them fires at least once. These spikes arrive in the seconds A + 2, ..., A + T + 1, and
at most T rounds of u_v contain one of these seconds. So at least K > T² spikes arrive in at most T rounds, and in some round at least T + 1 of them. So u_v fires up to second A + 2T, or it has fired before. Its self-loop keeps it on.

*End of the turn.* The spike of k_1 arrives at every w_{v,j} up to second T(H) + T + 1. The w_{v,j} are off after second T(H) + 2T, and their last spikes lie in rounds of u_v that end up to second T(H) + 3T. The neurons u_v that are on stay on. The others stay off, since only flickering neurons sent spikes to them. After second T(H + G) the spike of k_2 switches off all quick gates up to second T(H + G) + 2T, since only their own spike arrives in the same round, and all consequences are over in second T(H + G) + 4T, which is before T(D).
The neuron r of a_v gets spikes from u_v only. If u_v is off now, the consequences of its old state were over in second T(E) + 4T. So the invariant holds for turn p + 1.

**Phases.** Let B_p for p ≥ 1 be the second in which the token is at position E + G for the p-th time, and B_0 = 0. In the seconds B_p, ..., B_{p+1} − 1 the neuron u_v fires if and only if it is switched on in turn p − 1 (for p = 0: if it fires in second 0), that is, if and only if v fires in round p of N. Here we use that u_v is off from second T(E) + 2T < T(E + G) on until it is switched on. The token makes D steps between B_p and B_{p+1}, and each takes at most T seconds. ∎

**Remark (one starter).** In [1] a single starter neuron begins the simulation. This needs one more neuron here: a starter that fires only in second 0, with an edge of weight 1 to c_0 and an edge of weight T + 1 to every u_v whose neuron v fires in round 0 of N; then no other neuron fires in second 0.
These u_v and c_0 fire for the first time in some of the seconds 1, ..., T. So each such u_v fires at least once in the seconds T(0) + 1, ..., T(0) + T, and a_v flickers as in the proof. The rest of the proof does not change, and the bound for the first phase grows by T.

## Corollary 2 (threshold gates)

*Let N have n threshold gates with m edges, in-degree at most Δ, where Δ ≥ 2, and integer weights and thresholds of at most β ≥ 2 bits. Then there is a synchronizer for node delays up to T with O(T³ + T² n + T log(Δβ) + (m + n)(β + log Δ)) neurons and O(T⁴ + T² log(Δβ)) seconds per phase.*

**Proof.** Such a gate has a circuit of O((δ + 1)(β + log Δ)) NOR gates in O(log(Δβ)) layers, where δ is its in-degree: carry-save adders and one parallel-prefix adder of linear size and logarithmic depth compute the sign of the weighted sum (classical). Summing over all gates gives S and d for Theorem 1. ∎

## Scope

- In Theorem 1 N is deterministic, and the simulation is exact for any number of rounds. Networks with probabilistic gates, which [1] covers up to a small error, are treated in [PROBABILISTIC.md](PROBABILISTIC.md). The Õ of [1] hides factors polylogarithmic in n and in the number of simulated rounds.
- In both constructions the network depends on N and on the bound T, and the round lengths are unknown.
- Edges have no further latency, as in the node-delay model of [1].
- The constant 10 is not optimized.
- As in Definition 47 of [1], similarity compares the neurons of N phase by phase.
- An input that is constant over time is a neuron of N that keeps its state.

Not formalized: Theorem 1 and Corollary 2.

## Numerical check

`sim/node_synchronizer.py <seed> <seconds>` builds N' for random Boolean networks with up to 3 neurons, circuits with up to 3 layers and T ≤ 3, checks the number of neurons, and compares three phases with the synchronous run, with and without the starter, for ten ways to choose the round lengths. Further runs used T = 4 and T = 5.
With `<largest T> <largest L> columns` (A + 1 neurons w for each output) or `... stagger` (all of them start together) as further arguments the outputs are wrong in a part of the runs.

## References

1. Y. Hitron, M. Parter, G. Perri. The computational cost of asynchronous neural communication. ITCS 2020, LIPIcs 151, 48. doi:10.4230/LIPIcs.ITCS.2020.48.
