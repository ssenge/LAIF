# A synchronizer for latencies that change in every round, with one shared ring

22 December 2026

The model is the one of [README.md](README.md): every spike needs between 1 and L rounds, chosen by an adversary for every edge and every round. A synchronizer turns a
synchronous network N into a network N' that shows the same firing pattern phase by phase under all latencies [1].

| | Previous best bound [1] | Here |
|---|---|---|
| Neurons, for n neurons, m edges, largest in-degree Δ, integer weights of β bits | Õ(L⁴ · poly(Δ) · n); the construction in the proof has O(L⁴ log Δ + n (L³ log Δ + poly(Δ) L²)) | O(L² + L n + L log(Δβ) + (m + n)(β + log Δ)) (Corollary 7) |
| Rounds per simulated round | Õ(L⁵ log Δ) | O(L³ + L² log(Δβ)) (Corollary 7) |

Every synchronizer needs more than L(L − 18)/256 neurons for some network with one gate (Corollary 2 in README.md), and N' contains the n neurons of N. So for networks with bounded in-degree and weights, Ω(L² + n) neurons are needed in general and O(L² + L n) are enough.
The number of rounds of the longest phase is then optimal up to a constant factor: for a network with one NOT gate, the first two phases together need Ω(L³) rounds for some latencies, implied by the time bound for NOT in [1, Lemma 3]. To our knowledge the bounds are new.

## Theorem 4

Let N have the neurons 1, ..., n, and let the state of v in round p + 1 be a Boolean function of the states in round p. For every v let the *complement* of this function be computed at a gate h_v of a common circuit C.
The circuit has S gates, all of them NOR gates of any fan-in, in d ≥ 1 layers; a gate of layer i reads states of N and gates of layers before i. States in round 0 are given.

*For every L ≥ 1 there is a network N' with*

    8(d + 1)L² + 10L + 3 + (L + 3)(S + n)

*neurons, among them u_1, ..., u_n, and for all latencies there are rounds 0 = B_0 < B_1 < B_2 < ... with B_{p+1} − B_p ≤ L(8(d + 1)L² + 10L), such that u_v fires in one of the rounds B_p, ..., B_{p+1} − 1 if and only if v fires in round p of N.*

Here B_p for p ≥ 1 is the round in which the spike on the ring of N' reaches the position E + 3L (see below) for the p-th time. This is the start of the modules that write the new states, and not the start of a turn of the ring.

A NOR gate without inputs is the constant 1. Every threshold gate and every Boolean gate has such circuits.

## Construction

Put K = 8L², E = dK and D = E + K + 10L. All weights that are not named are 0.

**Ring.** Neurons c_0, ..., c_{D−1} with threshold 1 and edges c_q → c_{q+1} (indices modulo D) of weight 1. The starter is c_0. So exactly one spike, the *token*, travels around the ring. We say that the token is at *position* q when c_q fires. From one position to the next it needs between 1 and L rounds.

**NOR module** with inputs a_1, ..., a_k, output y and base position q_0. It has L + 1 neurons w_0, ..., w_L with threshold 1 and a self-loop of weight 1, an inhibitory neuron r with threshold 1, and the output neuron y with threshold L + 1 and a self-loop of weight L + 1. The edges are a_i → r of weight 1, r → w_j of weight −2,
c_{q_0 + 5Lj} → w_j of weight 1, and w_j → y of weight 1.

**Assembly.**

- Every gate g in layer i of C (i = 1, ..., d) is a NOR module with output y_g and base (i − 1)K. Its inputs are the neurons u_v and y_{g'} for the states and gates that g reads.
- For every neuron v of N there is a *final* NOR module with the single input y_{h_v}, output u_v and base E + 3L.
- Three inhibitory neurons with threshold 1 give reset pulses: k_0 with an edge from c_E and edges of weight −(L + 1) to all u_v; k_1 with an edge from c_{E+K+3L} and edges of weight −2 to all w_j of all modules; k_2 with an edge from c_{E+K+6L} and edges of weight −(L + 1) to all y_g. The edges into k_0, k_1, k_2 have weight 1.
- In round 0 the neuron c_0 fires, u_v fires if v fires in round 0 of N, and no other neuron fires.

Each module without its output has L + 2 neurons. The S outputs y_g and the n outputs u_v give the stated number, together with D + 3 neurons of the ring and the resets. The outgoing weights of r, k_0, k_1, k_2 are ≤ 0, and all others are ≥ 0.

## Proof

For one turn of the token let T(q) be the round in which it is at position q. A neuron w_j, y_g or u_v is *on* in a round if it fires in it.

**Fact 1 (off means off).** An output neuron (y_g or u_v) that is off in round t can be on in round t + 1 only if at least L + 1 spikes of its neurons w_j arrive in round t + 1. An output neuron that is on stays on until a reset pulse arrives. A neuron w_j that is off in round t can be on in round t + 1 only if the spike from the ring arrives in round t + 1. If w_j is on in round t, no spike of r or k_1 arrives in round t + 1, then it is on in round t + 1. If such a spike arrives,
it is off, since at most two spikes of weight 1 arrive at w_j in one round.

**Fact 2 (reset).** The token at position E, E + K + 3L or E + K + 6L makes the neuron k_i fire once, within L rounds, and its spikes arrive within 2L rounds after the token was there. If no spike of a w_j arrives at an output neuron in the same round, a pulse of k_0 or k_2 switches the output neuron off: the weight is at most (L + 1) − (L + 1) = 0.

**Lemma (NOR module).** *Consider a NOR module and a turn in which the token is at the base position q_0 in round T_0 = T(q_0). Suppose that*

1. *in round T_0 all w_j and the output y are off, no spike from any w_j to y is under way, and from round T_0 + 1 on no pulse of k_1, and no pulse of the neuron that resets y, arrives before the token is at position q_0 + K;*
2. *every input a_i is either on in all rounds from T_0 to T(q_0 + 5L²) + 3L, or off in all rounds from T_0 to T(q_0 + K), and in the second case no earlier spike of it is under way in round T_0;*
3. *if all inputs are off, no spike of r arrives in a round after T_0 before the token is at position q_0 + K.*

*If all inputs are off, then y is on in some round before T(q_0 + K) and from then on until its next reset, and it is off before. If some input is on, then y is off in all rounds from T_0 to T(q_0 + K), all w_j are off from round T(q_0 + 5L²) + 4L on, and they stay off until the next turn.*

*Proof.* The spike from the ring arrives at w_j in a round P_j with T(q_0 + 5Lj) + 1 ≤ P_j ≤ T(q_0 + 5Lj) + L. So P_{j+1} > P_j + 4L.

*All inputs off.* By 1 and 3 nothing switches w_j off, so w_j is on from P_j on. All of them are on from round Q = T(q_0 + 5L²) + L on. If y were off up to round Q + L² + L − 1, then at most L spikes would arrive in each of the rounds Q + 1, ..., Q + L² + L − 1.
But the (L + 1)L² spikes that the w_j send in the rounds Q, ..., Q + L² − 1 arrive in these rounds, and L(L² + L − 1) < (L + 1)L². So y is on in some round up to T(q_0 + 5L²) + L² + 2L − 1 < T(q_0 + 5L²) + 3L² ≤ T(q_0 + K), because the token needs at least one round per position.
From then on y stays on until its next reset.

*Some input a on.* For every round p with T_0 + 1 ≤ p ≤ T(q_0 + 5L²) + L, a spike of r arrives at w_j in one of the rounds p, ..., p + 3L − 1: the spike that a sends in round p makes r fire in a round s' with p < s' ≤ p + L, and the spike of r from round s' arrives between p + 2 and p + 2L. For L = 1 these are the rounds up to p + 2.
With p = P_j and Fact 1, w_j is on only in rounds of P_j, ..., P_j + 3L − 2. Its spikes arrive at y in rounds of P_j + 1, ..., P_j + 4L − 2, and these ranges are disjoint for different j. The spikes of one w_j that arrive in the same round were sent in different rounds among the L rounds before. So at most L spikes arrive at y in every round, and y stays off by Fact 1. ∎

**One turn.** Suppose the following holds when the token is at position 0 in round T(0):

> (*) For every v, u_v is on if v fires in round p of N, and otherwise it is off; no spike of a u_v that is off is under way. All w_j of all modules and all y_g are off, none of their spikes is under way, no spike of a neuron r with only silent inputs is under way, and no reset pulse is under way.

For the first turn, p = 0, this holds by the choice of the round 0. (A u_v that is on fires in round 0 and stays on.)

*Layers.* The u_v do not change until the pulse of k_0, which comes after the token was at position E: the final modules do nothing before the token is at position E + 3L. We apply the Lemma to the layers i = 1, ..., d in this order, with q_0 = (i − 1)K. No reset pulse is sent before position E, which is (1) for resets. An input u_v is on during the whole layer or off during the whole layer. An input y_{g'} belongs to a layer before i. By the Lemma for that layer
it has its right value when the token is at position q_0, and it keeps this value: if it is on, until the pulse of k_2; if it is off, then since the w_j of its module stay off, and no further spikes of them are under way after round T(q_0' + 5L²) + 5L. If it is off now, it was never on in this turn, so none of its spikes is under way. The neuron r of a gate whose inputs are all off has received no spike in this turn, so by (*) condition 3 holds. By induction every y_g with g in layer i has the value of the gate g from position iK on.

*States off.* By Fact 2 all u_v are off from round T(E) + 2L on, since no spikes of the final w_j are under way. Their last spikes arrive before round T(E) + 3L ≤ T(E + 3L).

*Final modules.* Now q_0 = E + 3L. The input y_{h_v} has its value until the pulse of k_2, which is sent after position E + K + 6L. The outputs u_v are off and no pulse of k_0 is under way. The neuron r of the module has no other input than y_{h_v}, and if y_{h_v} is off, r has been silent in this turn. So by the Lemma, u_v is on in some round between T(E + 3L) + 1 and T(E + K + 3L), and from then on, if h_v has the value 0,
and it stays off if h_v has the value 1. The value of h_v is the complement of the state of v in round p + 1.

*Working neurons off.* After position E + K + 3L no spike from the ring to a neuron w_j is under way, and none is sent before the next turn. The pulse of k_1 arrives at every w_j within 2L rounds and switches it off by Fact 1. So all w_j are off from round T(E + K + 3L) + 2L on, and their last spikes arrive before round T(E + K + 3L) + 3L ≤ T(E + K + 6L). The u_v that are on stay on, since their self-loops suffice, and those that are off stay off: those w_j that are switched off by k_1 belong to a module whose output is on. For all other modules the w_j are already off.
Then the pulse of k_2 switches all y_g off within 2L rounds. Their last spikes reach the neurons r before round T(E + K + 6L) + 3L, and the last spikes of these r, caused by the y_g, arrive before round T(E + K + 6L) + 4L. These rounds are before the token is at position D = E + K + 10L, that is, at position 0 of the next turn. So (*) holds for p + 1. A neuron r that reads a state u_v with value 1 in round p and value 0 in round p + 1 has received the last spike of the old state before round T(E) + 3L, so its last spike for it has arrived long before.

**Phases.** Let B_p for p ≥ 1 be the round in which the token is at position E + 3L for the p-th time, and B_0 = 0. In round B_p all u_v are off. In the rounds B_p, ..., B_{p+1} − 1 the neuron u_v is on in some round if and only if it is switched on by its final module in the p-th turn, that is, if and only if v fires in round p of N. For p = 0, u_v is on in round 0 if v fires in round 0, and otherwise it is off up to round B_1.
Between B_p and B_{p+1} the token makes D steps, so B_{p+1} − B_p ≤ LD, and B_1 ≤ L(E + 3L). ∎

## Corollary 5 (networks of threshold gates)

*Let N have n threshold gates with m edges, largest in-degree Δ ≥ 2 and integer weights and thresholds of at most β ≥ 2 bits. Then there is a synchronizer with O(L² log(Δβ) + L (m + n)(β + log Δ)) neurons and O(L³ log(Δβ)) rounds per phase.*

**Proof.** The sum of δ + 1 integers of β bits is computed by a tree of carry-save adders and one carry-lookahead adder, and the sign of the result decides whether the gate fires (classical). This takes O((δ + 1)(β + log Δ)) Boolean gates of fan-in at most 2 in depth O(log Δ + log(β + log Δ)) = O(log(Δβ)), and each of them can be replaced by a constant number of NOR gates in a constant number of layers.
Summing over all gates gives S = O((m + n)(β + log Δ)) and d = O(log(Δβ)). ∎

Real weights can be replaced by integers with β = O(Δ log Δ) bits without changing the gate (classical), so the bounds hold for all threshold networks with this β.

## Theorem 6 (gates with two neurons)

*In the setting of Theorem 4 there is a network with*

    8L² + 6dL + 22L + 3 + 2S + (L + 7)n

*neurons that has the property of Theorem 4 with B_{p+1} − B_p ≤ L(8L² + 6dL + 22L).*

### Construction

**Copies.** Put two layers in front of the circuit C: a gate a_v = NOR(u_v) in layer 1 and a gate b_v = NOR(a_v) in layer 2 for every v. The gates of C, now in the layers 3, ..., d + 2, read b_v in place of u_v. Let d' = d + 2 and S' = S + 2n.

**Ring.** As in Theorem 4, with E = 6Ld', K = 8L² and D = E + K + 10L.

**Quick gate** with inputs a_1, ..., a_k and base position q: an excitatory neuron g with threshold 1 and a self-loop of weight 1, and an inhibitory neuron r with threshold 1. The edges are c_q → g of weight 1, a_i → r of weight 1 and r → g of weight −2. Every gate of layer i = 1, ..., d' is a quick gate with base 6L(i − 1); the neuron g is its output.

**The rest** is as in Theorem 4: for every v a final NOR module (L + 1 neurons w_j and one neuron r) with input h_v, output u_v and base E + 3L; the pulse of k_0, sent from position E, to all u_v with weight −(L + 1); the pulse of k_1, sent from E + K + 3L, to all w_j with weight −2; the pulse of k_2, sent from E + K + 6L, to the outputs g of all quick gates with weight −2.

In round 0 the neuron c_0 fires, u_v fires if v fires in round 0 of N, and no other neuron fires. The number of neurons is D + 3 + 2S' + (L + 3)n, as stated.

### Proof

T(q) is the round in which the token is at position q in the turn considered. At the start of a turn we assume (*) from the proof of Theorem 4, with quick gates in place of the modules of the gates.

**Lemma (quick gate).** *Let g be a quick gate with base q, and let P be the round in which the spike of the ring arrives at g, so T(q) + 1 ≤ P ≤ T(q) + L. Let g be off before P.*

*(a) If no spike of r and no reset pulse arrives at g in the rounds P, ..., t, then g is on in the rounds P, ..., t.*

*(b) If some input is on in all rounds from T(q) to T(q) + L, then g is on at most in the rounds P, ..., P + 2L − 1, and it is off from then on until the next turn.*

*Proof.* (a) The self-loop keeps g on. (b) The spike that the input sends in round P makes r fire in one of the rounds P + 1, ..., P + L, and this spike of r arrives at g in one of the rounds P + 2, ..., P + 2L. In a round t > P at most one spike of weight 1 arrives at g, the one of the self-loop. So g is off when the spike of r arrives, and stays off, since the ring sends no further spike to g in this turn. ∎

**Layers.** Claim: a gate g with base q and value 1 is on from round T(q) + L until the pulse of k_2, except that a gate a_v with value 1 is only claimed to be on until round T(E + 3L). A gate with value 0 is on at most in rounds before T(q) + 3L, and no spike of a neuron r that it causes arrives in round T(q) + 5L or later.

The last part follows from the second: a last spike sent in round T(q) + 3L − 1 reaches a neuron r by round T(q) + 4L − 1, and the spike of that r arrives by round T(q) + 5L − 1.

*Gates a_v* (q = 0). The state u_v does not change before the pulse of k_0, which is sent after position E. If u_v is on, (b) applies. If u_v is off at the start of the turn, then by (*) no spike of the neuron r of a_v arrives from the start of the turn until u_v is switched on for the first time. The neuron u_v can be switched on only by its final module, after position E + 3L. From that time on a_v may be switched off. This is after round T(E + 3L), and what a_v does later has no effect, as we see next.

*Gates b_v* (q = 6L). If a_v has the value 1, it is on from T(L) to T(E + 3L), so (b) applies to b_v. Then b_v is off until the next turn, whatever a_v does later. If a_v has the value 0, it is off from T(0) + 3L on until the next turn, because only the ring can switch it on. All spikes of r that it causes arrive before round T(0) + 5L < T(6L) + 1. So (a) applies to b_v, and b_v is on until the pulse of k_2.

*Gates of C*, by induction over the layers. The inputs are gates b_v or gates of C with bases ≤ q − 6L. An input with value 1 is on from round T(q − 6L) + L ≤ T(q) until the pulse of k_2, so (b) applies if there is one. If all inputs have the value 0, then all spikes of r arrive before round T(q − 6L) + 5L < T(q) + 1, and (a) applies. ∎ (Claim)

So the outputs of all gates except a_v do not depend on what the u_v do after position E.

**States, final modules, resets.** At position E, all gates have their values: the last base is E − 6L, and by the claim the spikes of neurons r that are caused by a gate h_v with value 0 have arrived. The rest is as in the proof of Theorem 4: the pulse of k_0 switches all u_v off, and their last spikes arrive before T(E + 3L). The Lemma for NOR modules applies to the final modules, since h_v is a gate of C and keeps its value until the pulse of k_2. The pulse of k_1 switches off all w_j, and their last spikes arrive before position E + K + 6L.

The pulse of k_2 arrives at every output g within 2L rounds and switches it off, since no other spike than the one of the self-loop arrives. The last spikes of the outputs g and of the neurons r that they cause arrive before round T(E + K + 6L) + 4L. The neuron r of a_v is driven by u_v only. If v fires in round p + 1 of N, its spikes are those of the correct new input. Otherwise u_v is off since round T(E) + 2L, and the spikes of r caused by it have arrived before round T(E) + 4L. So (*) holds at the start of the next turn.

The phases are defined as in Theorem 4, and the token makes D steps in each. ∎

## Corollary 7

*In the setting of Corollary 5 there is a synchronizer with O(L² + L n + L log(Δβ) + (m + n)(β + log Δ)) neurons and O(L³ + L² log(Δβ)) rounds per phase.*

**Proof.** Theorem 6 with S = O((m + n)(β + log Δ)) and d = O(log(Δβ)). ∎

## Scope

- N is deterministic. An input that is constant over time is a neuron of N that keeps its state.
- The neuron u_v takes the place of v in N'. It is excitatory. If v is inhibitory in N, its sign is part of the circuit.
- The constants 8, 10 and 5 are not optimized. The network does not depend on the latencies; it depends on L.
- [1] also treats delays of the neurons themselves, which are not covered here.

Not formalized: Theorems 4 and 6, Corollaries 5 and 7.

## Numerical check

`sim/synchronizer.py <seed> <seconds>` builds N' for random Boolean networks with up to 4 neurons, circuits with up to 3 layers and L ≤ 4, checks the number of neurons and the length of the phases, and compares five phases with the synchronous run, for eight latency functions, among them random ones and ones that bunch or spread the spikes.

`sim/synchronizer2.py <seed> <seconds>` does the same for the network of Theorem 6, for L ≤ 5 and circuits with up to 4 layers.

## References

1. Y. Hitron, M. Parter, G. Perri. The computational cost of asynchronous neural communication. ITCS 2020, LIPIcs 151, 48. doi:10.4230/LIPIcs.ITCS.2020.48.
