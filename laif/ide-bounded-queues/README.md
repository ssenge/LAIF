# Bounded queues of instantaneous dynamic equilibria under constant inflow

Posted 2026-11-30.

## Result

| Setting | Previous result | Our result | Status |
|---|---|---|---|
| Instantaneous dynamic equilibria (reactive routing on current shortest paths), Vickrey queues, single sink, constant inflow lasting for ever | A steady state need not be reached; whether queue lengths stay bounded when the inflow is at most the minimum cut capacity is stated as open in [2] | Bounded: if the inflow is strictly below the minimum cut capacity, there is a constant B such that every such equilibrium holds at most B volume at all times, on every single-sink network, with cycles and several sources allowed (Theorem 1). At the minimum cut capacity the volume grows sublinearly and the sink receives the full inflow in the long run (Theorem 2), and it stays bounded, with an explicit bound, on every network of parallel paths, which includes the cycling instance of [2] (Theorem 3), and on every chain of such blocks in series, where blocks with a larger minimum cut may be arbitrary (Theorem 4) | Claim |

## Model

The flow-over-time model of [1]. A directed graph has a sink t; edge e has a transit time τ_e > 0 and a
capacity ν_e > 0, and a point queue at its tail that is served at rate ν_e. Constant inflow rates u_v enter at
the nodes for ever. The current travel time of e is c_e = τ_e + q_e/ν_e, where q_e is its queue, and the labels
ℓ_t = 0, ℓ_v = min_{e = vw} (c_e + ℓ_w) are the current shortest travel times to t. A flow is an instantaneous
dynamic equilibrium (IDE) if, at every time, flow enters an edge only when the edge lies on a currently
shortest path, i.e. ℓ_v = c_e + ℓ_w. Particles thus react to the queues they see now, as a distributed router
that measures current delays does, instead of anticipating future queues as in a dynamic (Nash) equilibrium.

For one source s with rate u and minimum s-t cut capacity κ, the strict cut condition is u < κ and the weak one
is u ≤ κ; with several sources the conditions ask that every cut separating some inflow from t have capacity
above (strict) or at least (weak) the inflow on its far side.

For dynamic equilibria, queues stay bounded and a steady state is reached in finite time when u ≤ κ [3]. For
IDE, a steady state need not be reached: [2] gives a network with u = κ in which the flow cycles for ever,
with queues that grow in every cycle but stay below 3, and asks whether queue lengths stay bounded in general.

## Theorems

**Theorem 1 (bounded queues below the minimum cut).** On every single-sink network with constant inflow rates
that satisfy the strict cut condition (one source: u < κ) there is a constant B, depending only on the network
and the rates, such that every IDE flow holds total volume at most B at every time. In particular all queues of
all IDE flows are bounded by B.

**Theorem 2 (at the minimum cut).** Under the weak cut condition (one source: u ≤ κ) every IDE flow holds volume
o(θ) at time θ: queues grow sublinearly, and the long-run rate into the sink equals the total inflow.

**Theorem 3 (parallel paths at the minimum cut).** If the network consists of m internally disjoint s-t paths
and u = κ, every IDE flow holds volume at most an explicit constant B(m, τ, ν) at all times, and the volume is
non-decreasing, so it converges. The network of Theorem 4.5 of [2], whose IDE never becomes periodic, is of this
kind (B = 94 there; in the exact simulation the volume stays below 8).

**Theorem 4 (chains at the minimum cut).** Let the network be a chain of blocks in series, s = w_0, w_1, …,
w_r = t, where every s-t path passes w_1, …, w_{r−1} in order and block i lies between w_{i−1} and w_i. Let u = κ
and let every block whose own minimum cut equals κ be a network of parallel paths; the other blocks are arbitrary
(cycles allowed). Then every IDE flow holds bounded volume at all times. The bound is explicit when every block has
minimum cut κ. The proof extends Theorems 1 and 3 to inflows that stay within a bounded distance of a constant rate
(Theorems 1a and 3a in [PROOFS.md](PROOFS.md)) and feeds each block the outflow of the one before.

The bound B of Theorem 1 is not explicit. For general networks with u = κ, Theorem 2 gives sublinear growth.

## Proof sketch

1. **Fluid limit.** If volumes were unbounded, rescale time and volume by a factor M around the first time the
   volume reaches M. All rates are bounded, so by the Arzelà-Ascoli theorem a subsequence converges as M → ∞.
   The limit is a *fluid IDE*: the same model with all transit times zero, in which an edge that is strictly
   longer than a shortest path receives no flow. Being inactive is an open condition, so it survives the limit.
2. **Drift.** In a fluid IDE let Z be the set of nodes with fluid label 0. For almost every time the rate into
   the sink equals the inflow inside Z plus the capacities of all queued edges that end in Z. Every edge that
   enters Z from outside carries a queue, so these edges contain a cut. Under the strict cut condition the
   volume therefore falls at rate at least min(κ − u, ν_min) whenever it is positive.
3. **Contradiction.** The rescaled volume equals 1 at time 0 and is at most 1 just before, yet it falls at a
   positive rate on that window.

Theorem 2 follows from the same drift bound with the weak cut condition: the fluid limit of V(θ)/θ is a
non-negative function that starts at 0 and never increases while positive. Full proofs: [PROOFS.md](PROOFS.md).

## Checks

- `sim/ide_sim.py` is an exact event-driven simulator in rational arithmetic. In every phase it distributes the
  inflow of each node over the currently shortest edges by water-filling and asserts all IDE conditions. It
  reproduces Figure 4 and Table 1 of [2] for k = 0 to 13, with all queues below 3 (`python ide_sim.py`).
- `sim/check_fluid.py` checks the drift of Lemma 2 at finite scale. From large random initial queues with u < κ,
  on acyclic and cyclic random networks, the volume falls at rate δ = min(κ − u, ν_min) up to a start-up
  constant; the smallest observed ratio of rate to δ on 300 instances is 0.97 (`python check_fluid.py 1 300`).
  The script also asserts that from the empty network the largest queue volume on [200, 400] is at most 5% above
  that on [0, 200].
- `sim/check_bounded_lt.py` runs 347 random networks (acyclic and cyclic) from the empty network with u equal to
  1/2, 3/4, 9/10 and 99/100 of κ and asserts that the largest queue on [960, 1920] is at most 5/4 of the largest
  queue on [0, 960] (`python check_bounded_lt.py 1 400`).
- `sim/check_parallel.py` asserts every step of the proof of Theorem 3 at all phase boundaries of exact
  simulations: the instance of [2] and 300 random networks of 2 to 4 parallel paths, with three tie-breaking rules
  (`python check_parallel.py 1 300`; the largest ratio of volume to B is 0.21).
- **Lean** (`lean/`, Lean 4 with Mathlib, standard axioms only, `lean/axioms.txt`): the pointwise core of Lemma 2.
  `IdeDrift.sink_rate` takes the rate facts of a fluid IDE at one time point (flow conservation, a queued edge
  departs at capacity, an edge without queue passes its inflow on, edges leaving the label-0 set Z other than
  unqueued edges inside Z receive nothing, edges entering Z are queued) and proves that the rate into the sink is
  the inflow inside Z plus the capacities of the queued edges ending in Z. `drift_eq` and `drift_le` give the
  volume drift and the bound by minus the cut slack. `drift_le_nonvacuous` shows that all hypotheses of
  `drift_le` hold together on a two-node network with a strictly negative drift.
- `sim/check_chain.py` simulates 300 random chains of 2 to 4 blocks (parallel-path blocks and Wheatstone blocks)
  exactly from the empty network. At every phase boundary it asserts that the labels split block by block as in
  the proof of Theorem 4 and that block inflow rates obey their bound, and it asserts the bound of Theorem 3a for
  every block with minimum cut κ (`python check_chain.py 1 300 400`; the largest ratio of block volume to bound is
  0.33, and the peak volume on [200, 400] is at most 1.4% above that on [0, 200]).
- **Not formalized:** the fluid limit (Lemma 1), the derivation of the pointwise rate facts for a fluid IDE, and
  Theorems 1 to 4 are written proofs.
- A remark in [PROOFS.md](PROOFS.md) notes one entry of Table 1 of [2] that appears to differ from the value
  forced by the neighbouring rows.

## Files

- `PROOFS.md`: model, fluid limit (Lemma 1), drift (Lemma 2), proofs of Theorems 1 to 4 (with Theorems 1a and 3a).
- `lean/IdeDrift/Drift.lean`: the drift identity and bound of Lemma 2; `lean/IdeDrift/Axioms.lean`, `lean/axioms.txt`.
- `sim/ide_sim.py`, `sim/instances.py`, `sim/check_fluid.py`, `sim/check_bounded_lt.py`, `sim/check_parallel.py`, `sim/check_chain.py` (Python 3, networkx).

## References

1. L. Graf, T. Harks, L. Sering. Dynamic flows with adaptive route choice. Mathematical Programming.
   arXiv:1811.07381.
2. L. Graf, T. Harks. A finite time combinatorial algorithm for instantaneous dynamic equilibrium flows.
   Mathematical Programming. arXiv:2007.07808.
3. R. Cominetti, J. Correa, N. Olver. Long term behavior of dynamic equilibria in fluid queuing networks.
   Operations Research, 2022. arXiv:2112.10412.

## Use of AI

Claude Opus 5.5 and Claude Fable 5.2 were used to develop the proofs, write the code, and draft this text.
