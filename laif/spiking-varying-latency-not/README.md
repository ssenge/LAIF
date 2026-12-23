# NOT with latencies that change over time takes Θ(L²) spiking neurons

22 December 2026

In the asynchronous spiking model of [1] every spike needs between 1 and L rounds to arrive, and an adversary picks this latency anew for
every edge and every round. The NOT gate is the building block of the synchronizer of [1]. It can be built with O(L²)
neurons, and Ω(L) neurons are necessary [1]. The quadratic size is optimal up to a constant factor: more than L(L − 18)/256 neurons are necessary, and 5L² + L + 5 are enough.

| Result | Previous best bound | Here | Status |
|---|---|---|---|
| Neurons for NOT when latencies up to L may change in every round | Ω(L); O(L²) [1] | more than L(L − 18)/256 (Theorem 1) and at most 5L² + L + 5 (Theorem 3), so Θ(L²) | Proof.paper, both bounds also in Lean |
| Neurons of a synchronizer in this model | Ω(L) [1] | more than L(L − 18)/256, already for a network with one gate (Corollary 2) | Proof.paper |
| Synchronizer for n threshold gates with m edges, in-degree at most Δ and weights of β bits | Õ(L⁴ · poly(Δ) · n) neurons, Õ(L⁵ log Δ) rounds per simulated round [1] | O(L² + L n + L log(Δβ) + (m + n)(β + log Δ)) neurons, O(L³ + L² log(Δβ)) rounds per simulated round ([SYNCHRONIZER.md](SYNCHRONIZER.md)) | Proof.paper |
| The same, with k outputs for each pool, 1 ≤ k ≤ n | as above | O(L² (1 + n/k) + L log(Δβ) + (m + n)(β + log Δ)) neurons, O(k (R L³ + L² log(Δβ))) rounds with R = O(1 + log k / log(L + 1)). For bounded Δ, β and k = n this is O(n + L²) neurons, the optimal order ([SHARED_POOL.md](SHARED_POOL.md)) | Proof.paper |
| Neurons for n NOT gates in parallel | O(n L²) and Ω(n + L), implied by [1] | Θ(n + L²) ([PARALLEL.md](PARALLEL.md)) | Proof.paper |

To our knowledge the lower bounds, the synchronizers and the bound for parallel gates are new.

## Model

This is the edge-delay model of [1] with nice latency functions. A network has threshold gates with real weights w(u, v) and thresholds b(v). Every neuron is
excitatory (all outgoing weights ≥ 0) or inhibitory (all ≤ 0). If u fires in round s, its spike on the edge (u, v) arrives in round s + ℓ(u, v, s), where
ℓ(u, v, s) ∈ {1, ..., L} is chosen by the adversary for every edge and every round. Self-loops have latency 1. Spikes that arrive in
the same round add up. Neuron v fires in round t ≥ 1 if and only if the total weight that arrives in round t is at least b(v). The states in round 0 are fixed, and a starter
neuron fires in round 0. The input x has no incoming edges.

A network *computes NOT* if for all latencies the output z ≠ x fires in at least one round when x = 0, and in no round when x = 1. With x = 0
the input never fires. With x = 1 it fires in round 0, and it may fire in any later rounds.

## Theorem 1

*A network that computes NOT has more than L(L − 18)/256 neurons besides x.*

The idea: with x = 0, a self-sustaining neuron stays on for ever, but the adversary can spread its spikes, so a gate has to collect about L times its threshold
in every L rounds before it must fire. With x = 1, the inhibition switches such a neuron off after about L rounds, but the adversary can bunch its spikes. The two cases can be told apart only if the
self-sustaining neurons are started at times spread over about L² rounds. New neurons extend this time span by at most 8 rounds each.

**Proof.** For L ≤ 18 there is nothing to show. Let L > 18 and suppose that there are n neurons besides x with 8n ≤ L(L − 18)/32. Put H = ⌈L/2⌉ and h = ⌊L/2⌋.
Call v *strong* if w(v, v) ≥ b(v), and *weak* otherwise. An excitatory neuron with b(v) ≤ 0 is strong. For a set F of neurons and u ∉ F, the *load* is

    Λ_F(u) = Σ w(v, u) · c(v)   over all excitatory v ∈ F,   with c(v) = L for strong v and c(v) = 1 for weak v.

**A set F with planned times.** Start with all neurons except x that fire in round 0, with t_v = 0, and all other neurons except x with b(v) ≤ 0, with t_v = 1.
As long as possible, add a neuron u ∉ F, u ≠ x, for which one of the following holds. Here T is the largest planned time so far.

- (A) Some excitatory v ∈ F has w(v, u) ≥ b(u). Put t_u = t_v + 1.
- (B) Not (A), and Λ_F(u) ≥ (L − 1) b(u)/4. Let W_j be the set of all v ∈ F with jH ≤ t_v < (j + 1)H.
  - (B1) If Λ_{W_j}(u) ≥ 2 b(u) for some j ≥ 0 with jH + L ≤ T + 8, put t_u = jH + L.
  - (B2) Otherwise put t_u = T + 8.

Each step raises T by at most 8, and the first set has T ≤ 1. So T ≤ 8n ≤ L(L − 18)/32, and hence T/H ≤ (L − 18)/16 at all times.

**Case x = 1: every u ∈ F fires in round t_u.** The latencies are as follows. For u ∉ F put t_u = 1; nothing is claimed about these neurons.

- An inhibitory spike to u from another neuron arrives in the next round that is congruent to t_u − 1 modulo L.
- An excitatory spike to u ∈ F from another neuron, sent in one of the rounds t_u − L, ..., t_u − 1, arrives in round t_u.
- All other spikes have latency 1.

We show by induction in the order of the construction: u fires in round t_u, and if u is strong and excitatory, it fires in all rounds t_u, ..., t_u + L − 2.
The second part follows from the first, since no inhibitory spike arrives in the rounds t_u, ..., t_u + L − 2, and the self-loop alone reaches the threshold.

If t_u = 0, u fires by definition. If b(u) ≤ 0 and t_u = 1, then u did not fire in round 0 and no inhibitory spike arrives in round 1, so u fires. Now let b(u) > 0, so that t_u ≥ 1 is given by (A) or (B).
No inhibitory spike from another neuron arrives in round t_u. A negative self-loop does not matter either, because an inhibitory u does not fire in round t_u − 1: if t_u = 1, it is not among the neurons that fire in round 0, and if t_u ≥ 2, no
excitatory spike arrives in round t_u − 1, since spikes sent before round t_u − L arrive by round t_u − L, and later ones arrive in round t_u or after it.
So it is enough to count the excitatory weight that arrives in round t_u.

- (A) The spike that v sends in round t_v arrives in round t_v + 1 and suffices.
- (B1) Let t_u = jH + L. Every weak v ∈ W_j sends a spike in round t_v ≥ jH = t_u − L. Every strong v ∈ W_j sends spikes in all rounds from t_v to min(t_v + L − 2, jH + L − 1), and these are at least L/2 rounds.
  So the arriving weight is at least Λ_{W_j}(u)/2 ≥ b(u).
- (B2) Let R be the set of all v ∈ F that lie in no W_j with jH + L ≤ T + 8. Then t_v > T + 8 − L for v ∈ R. In round T + 8 at least one spike arrives from every weak v ∈ R and at least 8 from
  every strong v ∈ R. If their weight were below b(u), then Λ_R(u) < L b(u)/8. The other neurons of F lie in at most T/H + 1 sets W_j, each with a load below 2 b(u). In total

      Λ_F(u) < L b(u)/8 + 2 b(u) (T/H + 1) ≤ L b(u)/8 + 2 b(u) (L − 2)/16 = (L − 1) b(u)/4,

  against (B).

Since z never fires when x = 1, it follows that z ∉ F.

**Case x = 0: no neuron outside F ever fires.** Every u ∉ F, u ≠ x, has b(u) > 0, w(v, u) < b(u) for all excitatory v ∈ F, and Λ_F(u) < (L − 1) b(u)/4. Divide the rounds into blocks iL, ..., iL + L − 1.

- A spike to a neuron of F from another neuron, sent in block i, arrives in round (i + 1)L.
- Let u ∉ F. Spikes that an excitatory v ∈ F sends to u in block i arrive in one of the rounds iL + 1, ..., iL + L:
  - If v is strong, a spike sent in round iL + o arrives in round iL + o + h + 1 for o < h, and in round iL + o + 1 for o ≥ h. These are rounds iL + r with h < r ≤ L, and at most two spikes of v arrive in one round.
  - If v is weak, its spike sent in round iL arrives in round iL + r(v, u) with 1 ≤ r(v, u) ≤ h. The numbers r(v, u) are chosen so that the total weight for each value r is below b(u). This is possible: put the weights one after the other into the first bin r with enough room.
    If h bins were not enough, then the h + 1 bins could be paired so that each pair holds a weight of at least b(u), and the load would be at least ⌊(h + 1)/2⌋ b(u) ≥ (L − 1) b(u)/4.
- All other latencies are 1, except that inhibitory ones are arbitrary.

By induction on the rounds, no neuron outside F fires. Suppose this holds before round t. A weak excitatory v ∈ F has fired only in rounds iL, since in all other rounds it receives no excitatory spikes from other neurons, and its self-loop alone is too weak.
So the excitatory weight that arrives at u ∉ F in round t = iL + r is below b(u) for r ≤ h, and for r > h it is at most twice the weight of the strong neurons, so at most 2 Λ_F(u)/L < b(u). Inhibitory spikes only lower it, and x sends nothing. So u does not fire in round t.

Hence z ∉ F never fires when x = 0, and the network does not compute NOT. ∎

## Corollary 2 (synchronizers)

*For this model, a synchronizer in the sense of [1, Definition 9] uses more than L(L − 18)/256 neurons for some network with one gate.*

**Proof.** Let N have a starter with an edge of weight 1 to the gate z, an inhibitory input x with an edge of weight −1 to z, and b(z) = 1, where the starter fires in round 0 only. In the synchronous model z fires in round 1 if x = 0, and never if x = 1.
In a network with a similar execution, z fires in the first phase if x = 0 and in no phase if x = 1, for all latencies. The states of N in round 0 are given to this network by one neuron each, so its two starts differ only in the neuron of x. If this neuron only fires as an input, Theorem 1 applies, and otherwise the version below. ∎

**Inputs with incoming edges.** In a synchronizer the state of x in round 0 may be held by a neuron that has incoming edges, for example a self-loop. We call this neuron x as well. In round 0 it fires if and only if the input is on, and the states of all other neurons in round 0 are the same in both cases. In later rounds x follows the rule of the model like every other neuron.
*If an output z ≠ x fires in some round when the input is off, and in no round when it is on, for all latencies, then the network has more than L(L − 18)/256 neurons, x included.*

**Proof.** The proof of Theorem 1 changes as follows. Now n counts all neurons.

- *x is inhibitory.* Leave x out of F as before. With the input on, spikes of x follow the rule for inhibitory spikes, so all u ∈ F fire in round t_u. With the input off, x may fire, but its spikes only lower the weight that arrives at other neurons. So no u ∉ F with u ≠ x fires.
- *x is excitatory.* Treat x like the other neurons in the construction of F, where it does not count as a neuron that fires in round 0: put t_x = 1 if b(x) ≤ 0, and otherwise x may be added by (A) or (B). With the input off, the proof holds for all u ∉ F, now also for u = x, and x sends spikes only if it is in F. With the input on, x also fires in round 0.
  The spikes that it sends then are excitatory, so they do not lower any weight, and they follow the rule for excitatory spikes. The step for b(x) ≤ 0 and t_x = 1 holds, since no inhibitory spike arrives in round 1 and the self-loop of x is not negative. The remark on negative self-loops concerns inhibitory neurons only, and these are different from x.

In both cases z ∉ F follows from the case of the input that is on, and then z does not fire when the input is off. ∎

## Theorem 3 (construction)

*For every L ≥ 1 there is a network with 5L² + L + 5 neurons besides x that computes NOT, for every way in which the input fires when it is on.*

**Network.** All thresholds are 1, except b(z) = L + 1.

- A chain c_0, ..., c_{5L²} with edges c_i → c_{i+1} of weight 1. The starter is c_0; no other neuron fires in round 0, except x if it is on.
- Neurons v_0, ..., v_L, each with a self-loop of weight 1, an edge c_{5Lj} → v_j of weight 1, and an edge v_j → z of weight 1.
- A memory neuron m with a self-loop of weight 1 and an edge x → m of weight 1; a neuron r with an edge m → r of weight 1.
- Edges r → v_j of weight −2. Only r is inhibitory.

**Times.** The neuron c_0 has no incoming edges, so it fires only in round 0. By induction every c_i fires exactly once, in a round T_i, and T_i + 1 ≤ T_{i+1} ≤ T_i + L. The spike of c_{5Lj} arrives at v_j in a round P_j with
T_{5Lj} + 1 ≤ P_j ≤ T_{5Lj} + L. For j < k this gives P_k ≥ T_{5Lj} + 5L + 1 > P_j + 4L.

**Input off.** Neither m nor r ever fires, so v_j fires in all rounds from P_j on. Let Q be the largest P_j. The N = L² spikes that v_j sends in the rounds Q, ..., Q + N − 1 arrive at z in the rounds Q + 1, ..., Q + N + L − 1.
If z never fired, at most L spikes would arrive in each of these N + L − 1 rounds. So (L + 1)L² ≤ L(L² + L − 1) = (L + 1)L² − L, a contradiction.

**Input on.** The spike that x sends in round 0 reaches m by round L, so m fires in all rounds from L on.

*Inhibition arrives often.* For every p ≥ 1 a spike of r arrives at v_j in one of the rounds p + 1, ..., p + 3L − 1. Put s = max(p, L) ≤ p + L − 1. The spike that m sends in round s makes r fire in a round s' with s < s' ≤ s + L, and the spike of r from
round s' arrives at v_j in a round between s' + 1 and s' + L ≤ p + 3L − 1.

*A round with inhibition stops v_j.* At most one spike of c_{5Lj} and one spike of v_j itself arrive at v_j in one round. Together with a spike of r the weight is at most 0, so v_j does not fire. A neuron v_j that does not fire in round t can fire in round t + 1 only if t + 1 = P_j.
So v_j fires only in rounds of P_j, ..., P_j + 3L − 2.

*z stays silent.* Spikes of v_j arrive at z only in the rounds P_j + 1, ..., P_j + 4L − 2. These ranges are disjoint for different j. The spikes of one v_j that arrive in one round were sent in L different rounds at most. So z receives at most L < b(z) spikes in every round. ∎

The gap between Theorem 1 and Theorem 3 is a constant factor. A construction with O(L²) neurons was given in [1, Lemma 14].

## Scope

- The bound counts all neurons except x, also the output and the starter. It holds for real weights and does not depend on the number of rounds the network uses.
- The constant 1/256 is not optimized. The bound is positive for L > 18.
- The latencies have to change over time: for latencies that are fixed, a NOT gate with Θ(L) neurons exists ([spiking-neural-synchronizer](../spiking-neural-synchronizer/)).
- The theorems are for threshold gates. The count 5L² + L + 5 leaves out x, as in Theorem 1.

## Lean

`lean/VaryingLatencyNot` (Lean 4 with Mathlib) checks Theorem 1, Theorem 3 and the version of Theorem 1 for inputs with incoming edges, with only the standard axioms (`lean/axioms.txt`) and no assumed results.

- `not_needs_quadratic`: Theorem 1, for real weights and thresholds and for each fixed set of rounds in which the input fires when it is on.
- `network_computes_not`: the network of Theorem 3 computes NOT, for every way in which the input fires when it is on, as long as it fires in round 0.
- `not_quadratic`: both bounds together, with the count 5L² + L + 5 of the neurons besides x. The first part shows that the hypotheses of `not_needs_quadratic` can be met for every L ≥ 1.
- `not_needs_quadratic_incoming`, `not_quadratic_incoming`: the bound for a neuron x that holds the input in round 0 and may have incoming edges and a self-loop, and a network with 5L² + L + 6 neurons that meets its hypotheses.

Not formalized: Corollary 2 (the step from the gate to synchronizers), and Theorems 4, 6, 8 and 9 with their corollaries in [SYNCHRONIZER.md](SYNCHRONIZER.md), [PARALLEL.md](PARALLEL.md) and [SHARED_POOL.md](SHARED_POOL.md).

## Numerical checks

`sim/two_schedules.py <seed> <networks>` draws random networks with L ∈ {64, 81, 100, 128} and at most L(L − 18)/256 neurons, builds F with the planned times and both latency functions, and runs the model with exact integers. For x = 1 every neuron of F
fires in its planned round, and for x = 0 no neuron outside F fires.

`sim/not_network.py` runs the network of Theorem 3 for L = 1, ..., 7 with seven latency functions, among them random ones and ones that bunch the spikes, and with an input that fires once, always or at random. The output fires if x is off. If x is on, z
never receives more than L spikes in one round.

## References

1. Y. Hitron, M. Parter, G. Perri. The computational cost of asynchronous neural communication. ITCS 2020, LIPIcs 151, 48. doi:10.4230/LIPIcs.ITCS.2020.48.
