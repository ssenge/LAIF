# NOT with latencies that change over time takes Θ(L²) spiking neurons

22 December 2026

In the asynchronous spiking model of [1] every spike needs between 1 and L rounds to arrive, and an adversary picks this latency anew for
every edge and every round. The NOT gate is the building block of the synchronizer of [1]. It can be built with O(L²)
neurons, and Ω(L) neurons are necessary [1]. The quadratic construction is optimal up to a constant factor.

| Result | Previous best bound | Here | Status |
|---|---|---|---|
| Neurons for NOT when latencies up to L may change in every round | Ω(L); O(L²) [1] | more than L(L − 18)/256 (Theorem 1), so Θ(L²) with the construction of [1] | Proof.paper |
| Neurons of a synchronizer in this model | Ω(L) [1] | more than L(L − 18)/256, already for a network with one gate (Corollary 2) | Proof.paper |

To our knowledge both lower bounds are new.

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

With the network of O(L²) neurons for NOT from [1, Lemma 14] this gives Θ(L²).

## Corollary 2 (synchronizers)

*For this model, a synchronizer in the sense of [1, Definition 9] uses more than L(L − 18)/256 neurons for some network with one gate.*

**Proof.** Let N have a starter with an edge of weight 1 to the gate z, an inhibitory input x with an edge of weight −1 to z, and b(z) = 1, where the starter fires in round 0 only. In the synchronous model z fires in round 1 if x = 0, and never if x = 1.
In a network with a similar execution, z fires in the first phase if x = 0 and in no phase if x = 1, for all latencies. So this network computes NOT, and Theorem 1 applies. ∎

## Scope

- The bound counts all neurons except x, also the output and the starter. It holds for real weights and does not depend on the number of rounds the network uses.
- The constant 1/256 is not optimized. The bound is positive for L > 18.
- The latencies have to change over time: for latencies that are fixed, a NOT gate with Θ(L) neurons exists ([spiking-neural-synchronizer](../spiking-neural-synchronizer/)).
- The theorem is for threshold gates. The upper bound O(L²) is the one of [1].

Not formalized: all statements are written proofs.

## Numerical checks

`sim/two_schedules.py <seed> <networks>` draws random networks with L ∈ {64, 81, 100, 128} and at most L(L − 18)/256 neurons, builds F with the planned times and both latency functions, and runs the model with exact integers. For x = 1 every neuron of F
fires in its planned round, and for x = 0 no neuron outside F fires.

## References

1. Y. Hitron, M. Parter, G. Perri. The computational cost of asynchronous neural communication. ITCS 2020, LIPIcs 151, 48. doi:10.4230/LIPIcs.ITCS.2020.48.
