# Shared pools for node delays: fewer neurons for more time

23 December 2026

The model is that of [BOTH_DELAYS.md](BOTH_DELAYS.md): round lengths from 1 to T seconds and edge latencies from 1 to L seconds, both chosen by an adversary. For L = 1 it is the node-delay model of [1]. We put A = T + L − 1. The network of Theorem 3 needs about 2TA neurons for every simulated neuron. Here k outputs take turns and share one pool of neurons, as in the [shared pools for edge delays](../spiking-varying-latency-not/SHARED_POOL.md).

## Theorem 5

*In the setting of Theorem 1 let T, L ≥ 1 and 1 ≤ k ≤ n. There is a network with the property of Theorem 3 that has*

    O(T²A²(1 + n/k) + n + S + Ad) neurons and phases of O(k(RTA³ + A²d)) seconds,

*where R = O(1 + log k / log(T + L)).*

Here the states of round 0 are given by neurons st_v, and u_v fires in one of the seconds B_p, ..., B_{p+1} − 1 if and only if v fires in round p of N.

## Corollary 6

*Let N have n threshold gates with m edges, in-degree at most Δ, where Δ ≥ 2, and integer weights and thresholds of at most β ≥ 2 bits. For every k with 1 ≤ k ≤ n there is a synchronizer with*

    O(T²(T + L)²(1 + n/k) + (T + L) log(Δβ) + (m + n)(β + log Δ)) neurons and O(k(RT(T + L)³ + (T + L)² log(Δβ))) seconds per phase.

*For bounded Δ and β and k = n these are O(n + T²(T + L)²) neurons, and O(n + T⁴) for node delays alone.*

**Comparison.** For bounded Δ and β, Corollary 4 has O(T(T + L)² + T(T + L)n) neurons and O(T(T + L)³) seconds. Corollary 6 has phases that are longer by a factor of O(kR), and it saves neurons in order only if k and n are both larger than T(T + L) in order. For n ≥ T²(T + L)² and k = n it has O(n) neurons, which is the optimal order, since a synchronizer contains the n neurons of N.

## Construction

Quick gates are those of Theorem 1, with their base in the ring. Put G = 10A.

**Slots, groups, code.** Number the neurons of N by v = 0, ..., n − 1. The *slot* of v is v mod k, and its *group* is ⌊v/k⌋. For an integer R ≥ 2 let Q = 2RTA. Take the smallest R ≥ 2 for which there is a prime p with Q ≤ p < 2Q and p^R ≥ k. Such a prime exists for every Q ≥ 2.
A pool has the neurons w_{c,y} with 0 ≤ c < Q (column) and 0 ≤ y < p. Assign to every slot j a different polynomial f_j of degree less than R over the field with p elements, and let P_j = {(c, f_j(c)) : 0 ≤ c < Q}. So P_j has one neuron in each column, and |P_i ∩ P_j| ≤ R − 1 for i ≠ j. Every group has its own pool. If v has slot j, let P(v) be the copy of P_j in the pool of its group.

**Ring.** Let e = d + 2, X = G(e + 2), H = G(Q + 4) + 5A, Y = max(H, X + G) + G and D = Y + G. The ring has D neurons with threshold 1 and edges c_a → c_{a+1} (indices modulo D) of weight 1. One round trip of the token is a *turn*.

**Gates.** The circuit C with layers 1, ..., d reads c1_v in place of the state of v.

| Gate | Inputs | Base | Value in a turn with slot j, last turn of the phase if j = k − 1 |
|---|---|---|---|
| t0_i, t1_i, t2_i (0 ≤ i < k) | s_i, t0_i, t1_i | 0, G, 2G | t1_i: i = j; t0_i, t2_i: i ≠ j |
| c0_v, c1_v, c2_v | st_v, c0_v, c1_v | 0, G, 2G | c1_v: state of v; c0_v, c2_v: its complement |
| gates of C in layer i | c1_v and gates of C | G(1 + i) | as in C |
| a_v | t2_i with i the slot of v, c2_v | 3G | slot of v is j, and the state of v is 1 |
| o_b for every pool neuron b | all a_v with b ∈ P(v) | 4G | complement of the value of w_b |
| w_b, b in column c | o_b | 5G + Gc | some v of the group has slot j, state 1 and b ∈ P(v) |
| g1_v | t2_{k−1}, h_v | Ge | last turn, and the next state is 1 |
| g2_v | t1_{k−1}, c2_v | Ge | not the last turn, and the state is 1 |
| g3_v | g1_v, g2_v | G(e + 1) | complement of the new content of st_v |
| s_i | t2_{i−1} (indices modulo k) | X + G | i = j + 1 modulo k |
| st_v | g3_v | X + G | new content |

**Outputs.** u_v has threshold RA + 1 and edges of weight 1 from the Q neurons of P(v). It has no self-loop.

**Resets.** Inhibitory neurons with threshold 1, an edge of weight 1 from the named ring neuron, and edges of weight −2 to the outputs of the named quick gates: k_0 (from c_X) to all s_i and st_v, k_1 (from c_H) to all w_b, k_2 (from c_Y) to all other gates in the table.

**Start.** In second 0 the neurons c_0, s_0 and the st_v with v firing in round 0 of N fire, and no others.

**Size.** D + 3 + 8k + 17n + 2S + 4pQ⌈n/k⌉. If R = 2, then Q = 4TA. If R ≥ 3, then R − 1 was not enough: for Q' = 2(R − 1)TA there is a prime p' with Q' ≤ p' < 2Q', and k > p'^{R−1} ≥ Q'² ≥ (4/9)Q². So Q² = O(k + T²A²) in all cases, and the pools have O((k + T²A²)(1 + n/k)) = O(n + T²A²(1 + n/k)) neurons, since k ≤ n.
The ring has D = O(AQ + Ad) neurons, and AQ ≤ Q². The sum is the stated bound. For R ≥ 3 we also have (4TA)^{R−1} < k, and 4TA ≥ T + L, so R = O(1 + log k / log(T + L)).

## Proof

T(a) is the second in which c_a fires in the turn considered. The basic facts and the Lemma of Theorem 3 hold for all quick gates here. A quick gate with base a that is off up to second T(a)

- (F1) *flickers* if some input fires in one of the seconds T(a) + L, ..., T(a) + A: it fires in this turn at most in the seconds T(a) + 1, ..., T(a) + 3A, and all spikes of neurons r that it causes lie in rounds that end up to second T(a) + 5A;
- (F2) is on from some second ≤ T(a) + A up to second t, if from the beginning of the round in which the spike of the ring arrives up to second t no spike of its r and no reset pulse arrives.

Only the ring can switch a quick gate on, and its spike arrives up to second T(a) + L. So a gate that is off after that and has had no other spike of the ring stays off for the rest of the turn.

**Invariant.** In second T(0) of turn τ = 0, 1, 2, ..., with j = τ mod k and p = ⌊τ/k⌋: s_j is on and the other s_i are off; st_v is on if v fires in round p of N, and otherwise off; all other gates are off; no spike of a gate that is off, of a neuron r caused by such a gate, or of a reset is still to arrive or lies in a round that has not ended.

It holds for τ = 0. Let it hold for τ.

*First gates.* The s_i and st_v that are on stay on at least until second T(2G): a spike that switches off s_i comes from t2_{i−1} (base 2G) or k_0 (after T(X)), and one that switches off st_v comes from g3_v (base G(e + 1)) or k_0. So they fire in one of the seconds T(0) + L, ..., T(0) + A. The s_i and st_v that are off stay off until second T(X + G).
So by (F1) and (F2) t0_i flickers for i = j and is on for i ≠ j, at least up to second T(X + G), and c0_v flickers if the state is 1 and is on, at least up to this second, if it is 0.

*Stable gates.* We claim that every other gate reset by k_2 has its value from the table: with value 1 it is on from some second ≤ T(a) + A until the pulse of k_2, and with value 0 it flickers, where a is its base. We go through the bases in increasing order. The inputs of each of these gates have bases a' ≤ a − G. For g1_v and g2_v this holds since t2, c2 and the gates of C have bases at most G(e − 1), and 2G ≤ G(e − 1).
If an input has the value 1, it is on from some second ≤ T(a') + A < T(a) at least up to second T(a) + A, and (F1) applies. This includes the inputs t0_i and c0_v of t1_i and c1_v, since T(G) + A < T(X + G). If all inputs have the value 0, the spikes of r that they cause lie in rounds that end up to second T(a') + 5A ≤ T(a) − 5A, before the round begins in which the spike of the ring arrives. Later they send no spikes, since they stay off, so (F2) applies up to the pulse of k_2.
In particular t1_i and c1_v do not depend on what t0_i, c0_v, s_i and st_v do after second T(G) + A.

*Pool.* The same argument for the bases 4G and 5G + Gc gives: w_b is on from some second ≤ T(5G + Gc) + A until the pulse of k_1 if it has the value 1, and otherwise it flickers. In the group of v at most one neuron v' has slot j. So the w_b with value 1 in this pool are those of P(v') if v' exists and has state 1, and there are none otherwise.

*Outputs that fire.* Let v have slot j and state 1. All Q neurons of P(v) are on from second Z = T(G(Q + 4)) + A until the pulse of k_1, which is sent after second T(H) ≥ T(G(Q + 4)) + 5A. Let M be the smallest multiple of T with M > L, so M ≤ A + 1 ≤ 2A. In the seconds Z + 1, ..., Z + M each of them fires at least M/T times.
These at least QM/T = 2RAM spikes arrive in the seconds Z + 2, ..., Z + M + L, which meet at most M + L − 1 < 2M rounds of u_v. So more than RA of them arrive in one round, and u_v fires at its end, up to second Z + M + A ≤ Z + 3A.

*Outputs that do not fire.* Let v have another slot, or slot j and state 0. In P(v) at most R − 1 neurons have the value 1, and none in the second case. The spikes that arrive in one round of u_v from one neuron were sent in at most T + L − 1 = A different seconds, so there are at most A of them. The spikes of a flickering w_b in column c arrive in the seconds T(5G + Gc) + 2, ..., T(5G + Gc) + 3A + L.
For different columns these ranges are more than T seconds apart, so a round of u_v contains spikes of at most one flickering neuron of P(v). So at most (R − 1)A + A = RA spikes arrive in one round, and u_v does not fire in turn τ.

*New contents.* The spikes of k_0 arrive up to second T(X) + A + L. After second T(X) + 2A all s_i and st_v are off, and all consequences of their old values are over in second T(X) + 4A. The gates s_i and st_v with base X + G read t2_{i−1} and g3_v, which have bases of at most X − G and keep their values until the pulse of k_2, which is sent after second T(Y) ≥ T(X + 2G).
So by (F1) and (F2) s_i is on from some second ≤ T(X + G) + A if i = j + 1 modulo k, and st_v if its new content is 1, and both stay on until the end of the turn, since inputs with value 0 cause no further spikes. The other s_i and st_v flicker, and all consequences are over in second T(X + G) + 5A < T(Y).
The new content of st_v is the next state if j = k − 1, and the old state otherwise. This is the state in round ⌊(τ + 1)/k⌋.

*End of the turn.* The w_b are off after second T(H) + 2A, and their last spikes lie in rounds of u_v that end up to second T(H) + 3A < T(Y). So the outputs of turn τ fire in turn τ. The pulse of k_2 switches off all gates it reaches up to second T(Y) + 2A, and the last consequences are over in second T(Y) + 4A < T(D). The spikes that s_{j+1} and the st_v that are on send to neurons r belong to gates that are on, as the invariant allows. So it holds for turn τ + 1.

**Phases.** Let B_p be the second in which turn pk starts. The states do not change in the turns pk, ..., pk + k − 1, and every slot occurs once in them. So u_v fires in phase p if and only if v fires in round p of N. A phase has kD steps of the token, each of at most A seconds, so B_{p+1} − B_p ≤ kAD = O(k(RTA³ + A²d)). ∎

**Remark (one starter).** As for Theorem 1, one more neuron can start the network: it fires only in second 0 and has edges of weight 1 to c_0, s_0 and the st_v with v firing in round 0 of N. These fire for the first time in some of the seconds 1, ..., A. Since T(0) ≥ 1, each of the named s_0 and st_v fires in one of the seconds T(0) + L, ..., T(0) + A, which are T consecutive seconds that end after second A.
This is what the part *First gates* uses in the first turn, and the rest of the proof does not change.

**Proof of Corollary 6.** Take the circuit of Corollary 2, with S = O((m + n)(β + log Δ)) and d = O(log(Δβ)). For bounded Δ and β we have m ≤ Δn, and k = n gives O(n + T²(T + L)²) neurons. ∎

## Numerical check

`sim/shared_pool.py <seed> <seconds>` builds the network for random Boolean networks with up to 4 neurons, R = 2, (T, L) = (1, 2), (2, 1), (2, 2) and random k, checks the number of neurons, and compares three phases with the synchronous run, for many ways to choose round lengths and latencies.
With the option `code` (all slots use the same pool neurons) or `stagger` (all columns start together) the outputs can be wrong.

Not formalized: Theorem 5 and Corollary 6.

## References

1. Y. Hitron, M. Parter, G. Perri. The computational cost of asynchronous neural communication. ITCS 2020, LIPIcs 151, 48. doi:10.4230/LIPIcs.ITCS.2020.48.
