# A synchronizer whose outputs share pools: fewer neurons for more rounds

23 December 2026

The model is the one of [README.md](README.md). The synchronizer of Corollary 7 needs order L neurons for every simulated neuron. Here k outputs take turns and share one pool of neurons, as in Theorem 8. This replaces the term L n by L² n/k and multiplies the number of rounds by about k.

## Theorem 9 (outputs that share a pool)

*In the setting of Theorem 4 in [SYNCHRONIZER.md](SYNCHRONIZER.md) let 1 ≤ k ≤ n. There is a network with the property of Theorem 4 that has*

    O(L² (1 + n/k) + n + S + L d) neurons and phases of O(k (R L³ + L² d)) rounds,

*where R = O(1 + log k / log(L + 1)). For k = 1 a phase is one turn of the ring, and k is the factor by which the number of turns grows.*

Here the states of round 0 are given by neurons st_v, and u_v fires in the phase p, that is, in one of the rounds B_p, ..., B_{p+1} − 1, if and only if v fires in round p of N.

## Corollary 10

*In the setting of Corollary 5, for every k with 1 ≤ k ≤ n there is a synchronizer with*

    O(L² (1 + n/k) + L log(Δβ) + (m + n)(β + log Δ)) neurons and O(k (R L³ + L² log(Δβ))) rounds per phase.

*For bounded Δ and β and k = n these are O(n + L²) neurons, and for some networks N of this kind every synchronizer needs this order.*

**Comparison with Corollary 7.** Write Z = L log(Δβ) + (m + n)(β + log Δ) for the part that both bounds share. Corollary 7 has O(L² + L n + Z) neurons and O(L³ + L² log(Δβ)) rounds. Corollary 10 replaces the term L n by L² n/k and multiplies the rounds by at most O(k R).

- The number of neurons gets smaller in order only if k is larger than L in order and L n is larger than L² + Z in order. The second condition means that n is larger than L, and L is larger than (m/n + 1)(β + log Δ), in order; the term L log(Δβ) is then smaller than L n as well.
- The gain is then a factor of order min(k/L, L n/(L² + Z)). A k larger than L² n/(L² + Z) in order gives no further gain.
- If k ≤ L, or m (β + log Δ) ≥ L n, Corollary 7 is at least as good in both quantities, up to constant factors.

## Construction

Quick gates are those of Theorem 6: output g with threshold 1 and self-loop 1, started by the ring at its base, and an inhibitory neuron r, driven by the inputs, with weight −2 to g. The value is the NOR of the inputs.

**Slots, groups, code.** Number the neurons of N by v = 0, ..., n − 1. The *slot* of v is v mod k, and its *group* is ⌊v/k⌋. Let R, q = RL + 1, p and the sets P_0, ..., P_{k−1} be those of the code in Theorem 8 ([PARALLEL.md](PARALLEL.md)) for k in place of n. Every group has its own pool of pq neurons w. If v has slot j, let P(v) be the copy of P_j in the pool of its group.

**Ring.** Let e = d + 2, X = 6L(e + 2), W = 30L, H = W + 5L(q − 1) + RL² + 2L, Y = max(H, X + 9L) + 3L and D = Y + 7L. The ring has D neurons with threshold 1 and edges c_a → c_{a+1} (indices modulo D) of weight 1, and c_0 is the starter.

**Gates.** The circuit C with layers 1, ..., d reads c1_v in place of the state of v. The value of h_v is the complement of the next state of v.

| Gate | Inputs | Base | Value in a turn with slot j, last turn of the phase if j = k − 1 |
|---|---|---|---|
| t0_i, t1_i, t2_i (0 ≤ i < k) | s_i, t0_i, t1_i | 0, 6L, 12L | t1_i: i = j; t0_i, t2_i: i ≠ j |
| c0_v, c1_v, c2_v | st_v, c0_v, c1_v | 0, 6L, 12L | c1_v: state of v; c0_v, c2_v: its complement |
| gates of C in layer i | c1_v and gates of C | 6L(1 + i) | as in C |
| a_v | t2_i with i the slot of v, c2_v | 18L | slot of v is j, and the state of v is 1 |
| o_b for every pool neuron b | all a_v with b ∈ P(v) | 24L | complement of the value of w_b |
| w_b, b in column c | o_b | W + 5Lc | some v of the group has slot j, state 1 and b ∈ P(v) |
| g1_v | t2_{k−1}, h_v | 6Le | last turn, and the next state is 1 |
| g2_v | t1_{k−1}, c2_v | 6Le | not the last turn, and the state is 1 |
| g3_v | g1_v, g2_v | 6L(e + 1) | complement of the new content of st_v |
| s_i | t2_{i−1} (indices modulo k) | X + 6L | i = j + 1 modulo k |
| st_v | g3_v | X + 6L | new content |

**Outputs.** u_v has threshold q and edges of weight 1 from the q neurons of P(v). It has no self-loop.

**Resets.** Inhibitory neurons with threshold 1 and edges of weight −2: k_0 (from c_X) to all s_i and st_v, k_1 (from c_H) to all w_b, k_2 (from c_Y) to all other gates in the table.

**Start.** In round 0 the neurons c_0, s_0 and the st_v with v firing in round 0 of N fire, and no others.

**Size.** D + 3 + 8k + 17n + 2S + 4pq⌈n/k⌉. As in Theorem 8, R²L² = O(k + L²), so the pools have O((k + L²)(1 + n/k)) = O(n + L²(1 + n/k)) neurons, since k ≤ n. The ring has D = O(Ld + RL²) neurons, and RL² ≤ R²L² = O(n + L²). The sum is the stated bound. If R ≥ 3, then p'^{R−1} < k for a prime p' > (R − 1)L ≥ L, so R − 1 < log k / log(L + 1).

## Proof

T(a) is the round in which the token is at position a in the turn considered. We use two facts from the proofs of Theorems 6 and 8 for a quick gate with base a that is off until the spike of the ring arrives at it.

(F1) If some input is on in all rounds from T(a) to T(a) + L, the gate *flickers*: it is on at most in rounds before T(a) + 3L of this turn, and all spikes of neurons r caused by it arrive before T(a) + 5L.
(F2) If no spike of its r and no reset pulse arrives from round T(a) + 1 on up to round t ≥ T(a) + L, the gate is on from round T(a) + L up to round t.

Only the ring can switch a quick gate on. So a gate that is off in a round after the arrival of this spike stays off for the rest of the turn.

**Invariant.** At the start of turn τ = 0, 1, 2, ..., with j = τ mod k and p = ⌊τ/k⌋: s_j is on and the other s_i are off; st_v is on if v fires in round p of N, and otherwise off; all other gates are off; no spike of a gate that is off, of a neuron r caused by such a gate, or of a reset neuron is under way.

It holds for τ = 0. Let it hold for τ.

*First gates.* The neurons s_i and st_v that are on stay on at least until round T(12L): a spike that switches off s_i comes from t2_{i−1} (base 12L) or k_0 (after X), and one that switches off st_v comes from g3_v (base 6L(e + 1)) or k_0. The s_i and st_v that are off stay off until position X + 6L. So by (F1) and (F2) t0_i flickers for i = j and is on for i ≠ j, at least up to position X + 6L, and c0_v flickers if the state is 1 and is on, at least up to this position, if it is 0.

*Stable gates.* We claim that every other gate reset by k_2 has its value from the table: with value 1 it is on from round T(a) + L until the pulse of k_2, and with value 0 it flickers; a is its base. We go through the bases in increasing order. The inputs of each of these gates have bases that are smaller by at least 6L: for g1_v and g2_v, since t2, c2 and the gates of C have bases at most 6L(e − 1), and 12L ≤ 6L(e − 1). Let a' ≤ a − 6L be the base of an input.
If an input has the value 1, it is on from round T(a') + L to T(a) + L, and (F1) applies. This includes the inputs t0_i and c0_v of t1_i and c1_v, since a = 6L there. If all inputs have the value 0, the spikes of r that they cause arrive before round T(a') + 5L < T(a) + 1. Later they send no spikes, since they stay off, so (F2) applies up to the pulse of k_2. This proves the claim.
In particular, t1_i and c1_v do not depend on what t0_i, c0_v, s_i and st_v do after round T(7L).

*Pool.* The same argument with bases 24L and W + 5Lc gives: w_b is on from round T(W + 5Lc) + L until the pulse of k_1 if it has the value 1, and otherwise it flickers. In the group of v at most one neuron v' has slot j. So the w_b with value 1 in this pool are those of P(v') if v' exists and has state 1, and there are none otherwise.

*Outputs.* Let v have slot j and state 1. As in Theorem 8, all q neurons of P(v) are on in at least RL² + L consecutive rounds, and so in some round at least q of their spikes arrive at u_v. So u_v fires in turn τ.
Let v have another slot, or slot j and state 0. In P(v) at most R − 1 neurons have the value 1, and none in the second case. The flickering neurons of P(v) lie in different columns, and their spikes arrive in disjoint ranges of rounds. So at most (R − 1)L + L = RL < q spikes arrive in one round, and u_v does not fire in turn τ.
The last spikes of the w_b arrive before round T(H) + 3L + 1 ≤ T(Y) + 1, so they belong to turn τ.

*New contents.* The pulse of k_0 arrives before round T(X) + 2L + 1. After that all s_i and st_v are off, and all consequences of their old values are over before round T(X) + 5L < T(X + 6L). The gates s_i and st_v with base X + 6L read t2_{i−1} and g3_v, which have their values before this position and keep them until the pulse of k_2, which is sent after position Y ≥ X + 12L. So s_i is on from round T(X + 6L) + L if i = j + 1 modulo k, st_v is on from this round if its new content is 1, and both stay on until the end of the turn, since the inputs with value 0 cause no further spikes. The other s_i and st_v flicker, and all consequences are over before round T(X + 11L) < T(Y).
The new content of st_v is the next state if j = k − 1, and the old state otherwise. This is the state in round ⌊(τ + 1)/k⌋.

*End of the turn.* The w_b are off from round T(H) + 2L + 1 on, and the pulse of k_2 switches off all gates it reaches before round T(Y) + 2L + 1. The last consequences are over before round T(Y) + 5L + 1 ≤ T(D). The spikes that s_{j+1} and the st_v that are on send to neurons r belong to gates that are on, as the invariant allows. So it holds for turn τ + 1.

**Phases.** Let B_p be the round in which turn pk starts. The states do not change in the turns pk, ..., pk + k − 1, and every slot occurs once in them. So u_v fires in phase p if and only if v fires in round p of N, and then it does so in the turn of its slot. A phase has kD steps of the token, so B_{p+1} − B_p ≤ kLD = O(k(RL³ + L²d)). ∎

**Proof of Corollary 10.** Take the circuit of Corollary 5, with S = O((m + n)(β + log Δ)) and d = O(log(Δβ)). For bounded Δ and β we have m ≤ Δn, so k = n gives O(n + L²) neurons. A synchronizer contains the n neurons of N. If N consists of the network in Corollary 2 of README.md and further neurons without edges, the synchronizer has more than L(L − 18)/256 neurons. This also holds if the states of round 0 are given by neurons with incoming edges, such as the st_v (README.md, "Inputs with incoming edges"). ∎

## Numerical check

`sim/synchronizer3.py <seed> <seconds>` builds the network for random Boolean networks with up to 5 neurons, L = 2 and 3, R = 2 and random k (with the option `large` also R = 3 and L ≤ 5), checks the number of neurons, and compares four phases with the synchronous run, for nine latency functions.
With the option `code` (all slots use the same pool neurons) or `stagger` (all columns start together) the outputs are wrong in a part of the runs.

Not formalized: Theorem 9 and Corollary 10.
