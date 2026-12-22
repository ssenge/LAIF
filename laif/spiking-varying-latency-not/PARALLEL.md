# n NOT gates in parallel: Θ(n + L²) neurons

Setting: the model of [README.md](README.md). Inputs x_1, ..., x_n, outputs z_1, ..., z_n. An input that is on fires in round 0 and possibly in further rounds; an input that is off never fires. For all latencies, z_i has to fire in some round if x_i is off, and must never fire if x_i is on.

## Theorem 8

*For all n, L ≥ 1 there is a network with O(n + L²) neurons that solves this task. Every network for it has at least n and more than L(L − 18)/256 neurons besides the inputs. So the smallest size is Θ(n + L²).*

The lower bound: the outputs are n different neurons, since for i ≠ k the outputs z_i and z_k behave differently if x_i is on and x_k is off, and they are not inputs. If the inputs x_2, ..., x_n are off, they never fire, and the rest of the network computes NOT of x_1, so Theorem 1 applies.

## Construction

We number the inputs and outputs by i = 0, ..., n − 1.

**Code.** Let R ≥ 2 be the smallest integer for which there is a prime p with q ≤ p < 2q and p^R ≥ n, where q = RL + 1. The *pool* has the neurons w_{c,y} with 0 ≤ c < q (column) and 0 ≤ y < p. Assign to every i a different polynomial f_i of degree less than R over the field with p elements, and let P_i = {(c, f_i(c)) : 0 ≤ c < q}. So P_i has one neuron in each column, and |P_i ∩ P_k| ≤ R − 1 for i ≠ k.

**Quick gates** are those of Theorem 6 in [SYNCHRONIZER.md](SYNCHRONIZER.md): an output g with threshold 1 and self-loop 1, started by a ring neuron (the base), and an inhibitory neuron r with threshold 1, driven by the inputs of the gate, with weight −2 to g. The value is the NOR of the inputs.

**Ring.** Let W = 30L, H = W + 5L(q − 1) + RL² + 2L and D = H + 10L. The ring has D neurons with threshold 1, and c_0 is the starter. One round trip of the token is a *turn*.

**Gates**, with their bases:

| Gate | Inputs | Base |
|---|---|---|
| t0_i | s_i | 0 |
| t1_i | t0_i | 6L |
| t2_i | t1_i | 12L |
| a_i | t2_i, X_i | 18L |
| o_j for every pool neuron j | all a_i with j ∈ P_i | 24L |
| w_j for j = (c, y) | o_j | W + 5Lc |
| s_i | t2_{i−1} (indices modulo n) | 36L |

**Inputs and outputs.** X_i has threshold 1, a self-loop of weight 1 and an edge of weight 1 from x_i. The output z_i has threshold q and edges of weight 1 from w_j for all j ∈ P_i.

**Resets.** Three inhibitory neurons with threshold 1 and edges of weight −2: k_0 (from c_W) to all s_i, k_1 (from c_H) to all w_j, k_2 (from c_{H+3L}) to all t0_i, t1_i, t2_i, a_i, o_j.

**Start.** In round 0 the neurons c_0 and s_0 fire, and the inputs that are on.

**Size.** D + 3 + 12n + 4pq neurons. Since D = O(RL²) and p < 2q, this is O(n + R²L²). If R = 2, it is O(n + L²). If R ≥ 3, then R − 1 was not enough: for q' = (R − 1)L + 1 there is a prime p' with q' ≤ p' < 2q', and n > p'^{R−1} ≥ ((R − 1)L)² ≥ (4/9)R²L². So the size is O(n) + O(L²) in all cases.

## Proof

T(a) is the round in which the token is at position a in the turn considered. We use the Lemma for quick gates of Theorem 6 (base a, P = arrival of the spike of the ring, T(a) + 1 ≤ P ≤ T(a) + L):
(a) if no spike of r and no reset pulse arrives at g in the rounds P, ..., t, then g is on in these rounds;
(b) if some input is on in all rounds from T(a) to T(a) + L, then g is on at most in the rounds P, ..., P + 2L − 1 of this turn.
In case (b) we say that g *flickers*. Its last spike is sent before T(a) + 3L, and the spikes of neurons r that it causes arrive before T(a) + 5L.

**Invariant.** At the start of turn k = 0, 1, 2, ..., the neuron s_{k mod n} is on, all other s_i and all other gates are off, and no spike of a gate that is off, of a neuron r caused by such a gate, or of a reset neuron is under way.

It holds for k = 0. Let it hold for turn k, and write k for k mod n.

*Selection.* The neuron s_k stays on at least until round T(12L), since the spikes that can switch it off come from t2_{k−1} (base 12L) or k_0. The other s_i stay off until the token is at position 36L. By the Lemma t0_i flickers for i = k and is on for i ≠ k, at least until s_i is switched on by its gate after position 36L. The gates t1 with base 6L and t2 with base 12L take their values in the same way: t1_k is on and the other t1_i flicker, t2_k flickers and the other t2_i are on.
What s_i and t0_i do after position 12L has no effect on the other gates: if t0_i was on, then t1_i is off and stays off, since only the ring switches it on; if t0_i was off, it stays off. So t1_i and t2_i keep their values until the pulse of k_2.

*Gate a_i.* X_i is on from round L at the latest if x_i is on, and it never fires if x_i is off. So a_i, with base 18L ≥ L, is on until the pulse of k_2 if i = k and x_k is off, and flickers otherwise.

*Gate o_j.* If x_k is off and j ∈ P_k, then o_j flickers. Otherwise all its inputs flicker, and the spikes of r that they cause arrive before round T(18L) + 5L < T(24L) + 1. So o_j is on until the pulse of k_2.

*Pool.* By the same argument (24L + 5L < W), w_j with j = (c, y) is on from round T(W + 5Lc) + L until the pulse of k_1 if x_k is off and j ∈ P_k, and otherwise it flickers.

*Outputs, x_k off.* Let us consider z_k. All q neurons of P_k are on in the rounds from T(W + 5L(q − 1)) + L to T(H), which are at least M = RL² + L rounds. Their qM spikes to z_k arrive in M + L − 1 rounds. If at most q − 1 = RL spikes arrived in each of them, then (RL + 1)M ≤ RL(M + L − 1), so M ≤ RL(L − 1), a contradiction. So z_k fires in this turn.

*Outputs that must not fire.* Let i ≠ k, or i = k and x_k on. The neurons of P_i that do not flicker lie in P_i ∩ P_k, and there are at most R − 1 of them, and none if x_k is on. In each round at most L spikes of one neuron arrive at z_i, since they were sent in different rounds among the L rounds before. The spikes of a flickering w_j in column c arrive in the rounds P + 1, ..., P + 3L − 1 with T(W + 5Lc) + 1 ≤ P ≤ T(W + 5Lc) + L. These ranges are disjoint for different columns, and P_i has one neuron in each column. So at most (R − 1)L + L = RL < q spikes arrive at z_i in one round, and z_i does not fire in turn k.

*Next turn.* The pulse of k_0 arrives before round T(W) + 2L + 1, so all s_i are off then, and their last spikes, and those of the neurons r that they cause, arrive before round T(W) + 5L < T(36L). The gate s_i has the input t2_{i−1}, which has its value since position 18L. So s_{k+1} is on from round T(36L) + L and still at the start of the next turn, and all other s_i flicker, with all consequences over before round T(36L) + 5L ≤ T(41L) < T(D).
The pulse of k_1 switches off all w_j by round T(H) + 2L, and their last spikes arrive before T(H + 3L) + 1. The pulse of k_2 switches off all t0, t1, t2, a and o by round T(H + 3L) + 2L, and all consequences are over before round T(H + 3L) + 5L < T(D). So the invariant holds for turn k + 1.

If x_i is off, z_i fires in turn i. If x_i is on, z_i fires in no turn. ∎

## Remarks

- The threshold q = RL + 1 of the outputs fits the bound RL in the proof. For R = 2 and L = 2, 3, 4 it cannot be lowered: `sim/pool_threshold.py` gives latencies for which RL spikes reach an output with its input on in one round.
- The pulse of k_2 gives every turn the same start, which keeps the invariant short. It is not claimed to be necessary.

## Time

All outputs that have to fire do so within n turns, that is, within O(nRL³) rounds.

## Numerical check

`sim/parallel_not.py <seed> <seconds>` builds the network for R = 2, L = 2 and 3 and up to 7 inputs, with the lines of a plane as code, and compares the outputs that fire within n + 1 turns with the inputs, for nine latency functions.
With the option `code` (all outputs read the same neurons) or `stagger` (all columns start together) the outputs are wrong in a part of the runs.

Not formalized: Theorem 8.
