# Synchronizing spiking networks with fixed edge latencies takes Θ(n + L) neurons

22 December 2026

A spiking network can be run on synapses with different delays if extra neurons keep it in step. How many
neurons are needed when the longest delay is L? In [1] a construction with O(n + L log L) neurons was given for a
network of n neurons, together with a lower bound of Ω(log L), and closing this gap was stated as an open problem.
The answer is Θ(n + L): a synchronizer with 4n + 16L + 2 neurons exists for every network, and
already the network with a single NOT gate needs L gates.

| Result | Previous best bound | Here | Status |
|---|---|---|---|
| Neurons for NOT, and so for every synchronizer, with fixed latencies up to L | Ω(log L) [1]; Ω(L) if latencies may change in every round [2] | at least L (Theorem 1, Corollary 1) | Lean |
| Synchronizer for a network of n neurons | O(n + L log L) neurons, O(L³) rounds per simulated round [1] | at most 4n + 16L + 2 neurons, at most 16L² rounds per simulated round (Theorem 2) | Lean for networks without inputs; Proof.paper with inputs |
| Timer with delay between t and O(L t) | O(L log t) neurons [1] | Θ(min(t, L) + log t) neurons (Corollary 2) | Proof.paper; Lean: n ≥ min(t, L) |

To our knowledge the three bounds are new.

## Model

This is the asynchronous model of [1]. A network has threshold gates with integer or real weights w(u, v) and
thresholds b(v) ≥ 0. Every neuron is excitatory (all outgoing weights ≥ 0) or inhibitory (all ≤ 0). Each edge (u, v) has a
latency ℓ(u, v) ∈ {1, ..., L} that is fixed over time and unknown to the designer; self-loops have latency 1. Gate v fires in
round τ ≥ 1 if and only if

    Σ_u w(u, v) · [u fires in round τ − ℓ(u, v)] ≥ b(v).

No neuron fires before round 0. The neurons that fire in round 0 are given, and are called *start neurons*. A network is correct for a
task if it is correct for every choice of the latencies. The designer knows L.

Randomized networks are covered in the sense of [1]: the random bits of each simulated neuron are fixed first, and the lower bound is for
threshold gates.

## Theorem 1 (n gates cannot wait longer than n rounds)

*Take a network with a set S of start neurons, and n further gates, one of which is the output gate y, and let L ≥ n + 1. Either y never fires,
whatever the latencies are, or there are latencies in {1, ..., n + 1} for which y fires in one of the rounds 1, ..., n.*

**Proof.** Write w⁺ = max(w, 0). Define sets of neurons in layers: F_0 = S, and F_{k+1} consists of F_k and all gates v with

    Σ_{u ∈ F_k} w⁺(u, v) ≥ b(v).

Let F be the union of all F_k, and for v ∈ F let f(v) be the smallest k with v ∈ F_k. If F_{k+1} = F_k, then all later layers are the same. So the layers grow strictly
until they stop, and f(v) ≤ n for all v ∈ F.

*Case y ∉ F.* For every v ∉ F we have Σ_{u ∈ F} w⁺(u, v) < b(v). Then no gate outside F ever fires, for any latencies: in the first round in which one of them would fire, its
potential comes only from neurons in F and is at most Σ_{u ∈ F} w⁺(u, v) < b(v).

*Case y ∈ F.* For u ≠ v choose

    ℓ(u, v) = f(v) − f(u)        if u, v ∈ F, f(u) < f(v) and w(u, v) ≥ 0,
    ℓ(u, v) = f(v) − f(u) + 1    if u, v ∈ F, f(u) < f(v) and w(u, v) < 0,
    ℓ(u, v) = n + 1              otherwise.

These latencies lie in {1, ..., n + 1}. We show by induction on τ ≤ n that a neuron v ∈ F is silent in round τ if τ < f(v) and fires if τ = f(v), and that a gate v ∉ F is silent in round τ.
For τ = 0 this is the choice of the start neurons. Let 1 ≤ τ ≤ n. Edges with latency n + 1 have delivered nothing up to round τ.

- Let v ∈ F and τ < f(v). An edge with f(u) < f(v) shows v the state of u in round τ − f(v) + f(u) < f(u) or in an earlier round, and u was silent then. The self-loop shows round τ − 1 < f(v), when v was silent.
  So the potential of v is 0. Since f(v) ≥ 2, the gate v is not in F_1, so b(v) > 0, and v is silent.
- Let v ∈ F and τ = f(v). An edge with f(u) < f(v) and w(u, v) ≥ 0 shows the state of u in round f(u), when u fires. An edge with w(u, v) < 0 shows round f(u) − 1, when u was silent. The self-loop shows round
  f(v) − 1, when v was silent. So the potential of v is the sum of w⁺(u, v) over all u ∈ F with f(u) < f(v), that is, over F_{f(v)−1}. This is at least b(v), and v fires.
- Let v ∉ F. All edges into v except the self-loop have latency n + 1, and v was silent before, so its potential is 0. Since v ∉ F_1, we have b(v) > 0, and v is silent.

So y fires in round f(y), and 1 ≤ f(y) ≤ n. ∎

A chain of n gates fires after at least n rounds for all latencies, so the bound n is attained by the simplest network.
With latencies all equal to 1 the situation is different: O(log t) gates can wait for t rounds [1].

## Corollary 1 (NOT needs L gates)

*Let a network have an input x, which either fires in every round or never fires, a set of start neurons, n further gates and an output y among them. Suppose
that for all latencies in {1, ..., L} the output fires in at least one round ≥ 1 if x is silent, and in no round ≥ 1 if x fires. Then n ≥ L.*

**Proof.** Suppose n + 1 ≤ L. Apply Theorem 1 to the network with x silent. Since y fires, there are latencies for which y fires in some round
r ≤ n. Give all edges that leave x latency n + 1. This changes nothing while x is silent. If x fires, its first spike arrives in round n + 1, so all gates
behave in rounds 0, ..., n as if x were silent, and y fires in round r. This contradicts the assumption. ∎

The proof only uses that no spike of x arrives before round n + 1. So it also covers an input that fires in some rounds of each phase only.

A synchronizer has to simulate the synchronous network with one gate z with threshold 0 and one inhibitory input x. In this network z fires in every
round if x is silent and never if x fires. So the simulating network satisfies the assumption of Corollary 1, and it has at least L gates.

## Theorem 2 (a synchronizer with 4n + 16L + 2 neurons)

*For every synchronous network N with n neurons and every L there is a network N' with at most 4n + 16L + 2 neurons which contains the
neurons of N, such that for all latencies in {1, ..., L}: the execution of N' splits into phases 0, 1, 2, ..., each at most 16L² rounds
long, and a neuron v of N fires in phase p of N' if and only if it fires in round p of N.*

**Construction.** All edges not mentioned are absent.

- *Ring.* 16L gates c_0, ..., c_{16L−1} with threshold 1 and edges c_i → c_{i+1} (cyclic) of weight 1. One spike travels around the ring. The gates
  P_j = c_{4Lj}, j = 0, 1, 2, 3, are the *taps*.
- *Two inhibitors.* R_A with threshold 1 and input P_1, and R_C with threshold 1 and input P_3, each with weight 1.
- *For each neuron v of N*, with threshold b(v) and W(v) = 1 + Σ_u |w(u, v)|:
  - the gate v itself, with threshold b(v) + W(v), an edge of weight W(v) from P_0, and an edge of weight w(u, v) from the representative rep(u) of each
    in-neighbour u in N;
  - a gate m_v with threshold 1, a self-loop of weight 1, and edges of weight 1 from v and −2 from R_C;
  - a gate s_v with threshold 2, a self-loop of weight 2, and edges of weight 1 from m_v, 1 from P_2 and −4 from R_A;
  - if v is inhibitory in N, an inhibitory gate s'_v with threshold 1 and an edge of weight 1 from s_v.

  Here rep(u) = s_u if u is excitatory and rep(u) = s'_u if u is inhibitory.
- *Start.* In round 0 the gate c_1 fires, and those neurons v that fire in round 0 of N.

An input neuron v of N has the gates m_v, s_v and s'_v, but v itself has no gate rule; in phase p it fires, according to its input in round p, in one or more of the first L + 1 rounds of the phase.
An input that has the same value in all rounds may also fire in every round or never.

**Proof.** The spike on the ring moves forward by one gate in at least 1 and at most L rounds. So it needs at least 4L and at most 4L² rounds from one tap to
the next (at least 4L − 1 from the start to P_1). Phase p ≥ 1 begins in the round in which P_0 fires for the p-th time, and phase 0 begins in round 0. A phase lasts at most 16L² rounds.

Inputs that fire in every round are treated at the end. For all other neurons v we show by induction on p that (i) v fires in phase p if and only if it fires in round p of N, and only in the first L + 1 rounds of the phase, and
(ii) at the start of phase p ≥ 1 all m_v are silent and are seen as silent by s_v, and rep(v) has been seen by all gates, constantly for at least L rounds, as
firing if v fired in round p − 1 of N and as silent otherwise; this stays so until P_1 fires in phase p. Phase 0 satisfies (i) by the choice of the
start and the convention for inputs, and at its start all gates m_v, s_v, s'_v are silent.

Let p ≥ 0 and let T_0 be the first round of phase p.

1. *Compute, p ≥ 1.* Without the spike of P_0 the potential of v is at most W(v) − 1 < b(v) + W(v), so v is silent. The spike of P_0 reaches v in one of the rounds
   T_0 + 1, ..., T_0 + L. In this round the potential is W(v) plus the potential of v in round p of N, by (ii). So (i) holds for p.
2. *Store.* The spike of v reaches m_v by round T_0 + 2L, and m_v then fires in every round until the spike of R_C arrives, because of its self-loop. The gate s_v sees this from round
   T_0 + 3L at the latest. If v does not fire, m_v stays silent.
3. *Clear the old values.* P_1 fires in round T_1 ≥ T_0 + 4L (or 4L − 1 if p = 0). The spike of R_A reaches s_v by round T_1 + 2L, when the spike of P_2 has not been sent yet and the potential of s_v is at most
   2 + 1 − 4 < 2. So s_v becomes silent. It stays silent, because m_v alone contributes 1 < 2. All gates see rep(v) as silent from round T_1 + 4L at the latest.
4. *Copy.* P_2 fires in round T_2 ≥ T_1 + 4L. Its spike reaches s_v in one of the rounds T_2 + 1, ..., T_2 + L. The gate s_v is silent then, and its potential is 1 + 1 = 2 if m_v fires and 1
   otherwise. So s_v starts to fire if and only if v fired in phase p, and its self-loop keeps it firing. All gates see the new value of rep(v) constantly from
   round T_2 + 3L on.
5. *Clear the store.* P_3 fires in round T_3 ≥ T_2 + 4L, so after step 4. The spike of R_C reaches m_v by round T_3 + 2L. No spike of v arrives in that round, so the potential of m_v is at most 1 − 2 < 1, so m_v becomes silent, and s_v sees
   this by round T_3 + 3L. The next phase begins in round T_3 + 4L or later, and no gate s_v changes before the next spike of P_1. This is (ii) for p + 1.

The network has 16L ring gates, two inhibitors and at most four gates for each neuron of N.

For an input v that fires in every round, the spike of R_C silences m_v for one round, and m_v fires again in the next round, long before the next spike of P_2. So s_v is set in every phase, and rep(v) behaves as in (ii). ∎

## Corollary 2 (timers)

A *timer* with parameter t is a network with one start neuron whose output gate first fires in round t or later, and in round O(L t) at the latest, for all latencies in {1, ..., L}.

*The smallest number of gates of a timer is Θ(min(t, L) + log t).*

**Proof.** *Lower bound.* Let the timer have n gates. If n + 1 ≤ L, then Theorem 1 gives latencies for which the output fires in a round ≤ n, so t ≤ n. Hence n ≥ min(t, L). If all latencies are 1, the
firing pattern of the n gates and the start neuron in a round determines the next one. As the output fires, no pattern repeats before it does, so t ≤ 2^{n+1}.

*Upper bound.* If t ≤ L, a chain of t gates fires after at least t and at most L t rounds. Let t > L and r = ⌈t/L⌉ ≤ 2t/L. The synchronous timer of [1] has O(log r) gates, an input x and an output y. If x fires only in
round 0, then y fires exactly in the rounds 1, ..., r. Add an inhibitory gate i and an excitatory gate d, both with threshold 1 and an edge of weight 1 from y, an excitatory gate d' with threshold 1 and an edge of weight 1 from d, and an output gate o with
threshold 1, weight 1 from d' and weight −1 from i. Then d and i fire in the rounds 2, ..., r + 1 and d' in the rounds 3, ..., r + 2, so o fires only in round r + 3. Apply Theorem 2 to this network. The gate c_1 of the ring
need not be a start neuron: an edge of weight 1 from x to c_2 has the same effect, so x is the only start neuron; it fires in round 0 and never again. The result has O(L + log r) gates, and o first fires in phase r + 3. This phase begins in round
16L(r + 3) − 1 ≥ t or later, and ends by round 16L²(r + 4) ≤ 96 L t. ∎

## Lean

`lean/NeuralSynchronizer` (Lean 4 with Mathlib) checks both lower bounds and the synchronizer, with only the standard axioms (`lean/axioms.txt`) and no assumed results.

- `fires_early_or_never`: Theorem 1, for all real weights, without the sign constraint on the outgoing edges of a neuron.
- `not_lower_bound`: Corollary 1.
- `timer_lower_bound`: the bound n ≥ min(t, L) of Corollary 2.
- `chain_attains`: the chain of n gates is a timer with parameter n, so the hypotheses of `timer_lower_bound` can be met and its bound is attained.
- `not_example`: one gate computes NOT for L = 1, so the hypotheses of `not_lower_bound` can be met. For larger L no instance is constructed in Lean.
- `synchronizer`: Theorem 2 for networks without input neurons, for all real weights and thresholds b(v) ≥ 0. The network has exactly 4n + 16L + 2 neurons, since the
  gate s'_v is there for every v. It is fixed before the latencies, each phase has at most 16L² rounds, v fires only in the first L + 1 rounds of a phase, and
  the new network keeps the sign constraint if N satisfies it.
- `blink_synchronized`: for two neurons that fire in turn, the synchronizer has 16L + 10 neurons, and one of them fires in the even phases only, for all latencies. So the
  hypotheses of `synchronizer` can be met, and its conclusion tells phases with a spike from phases without one.

Not formalized: input neurons in Theorem 2, the bound t ≤ 2^(n+1), and the upper bound of Corollary 2.

## Scope

- Latencies are fixed over time. If they may change in every round, the lower bound still holds, since fixed latencies are a special case; it was shown for that model in [2]. The construction of Theorem 2 is for
  fixed latencies: it uses that a neuron which fires in every round is seen as firing in every round.
- Theorem 1 is about threshold gates that are at rest before round 0.
- The factor 16 is not optimized.

## Numerical checks

`sim/check.py lower <seed> <seconds>` draws random networks, computes the latencies of Theorem 1 and runs the network: the first firing rounds are those of the proof, and
no output fires when the construction says so. `sim/check.py sync <seed> <seconds>` builds the network of Theorem 2 for random networks with up to 6 neurons and L ≤ 5, runs it with random and extreme
latencies, and compares nine phases with the synchronous execution. `sim/search.c` looks for networks with 2 to 5 gates that wait as long as possible.

## References

1. Y. Hitron, M. Parter. Counting to ten with two fingers: compressed counting with spiking neurons. arXiv:1902.10369, 2019.
2. Y. Hitron, M. Parter, G. Perri. The computational cost of asynchronous neural communication. ITCS 2020, LIPIcs 151, 48. doi:10.4230/LIPIcs.ITCS.2020.48.
