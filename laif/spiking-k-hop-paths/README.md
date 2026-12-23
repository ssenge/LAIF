# Shortest paths with at most k edges on spiking networks in time O(n + m + L)

23 December 2026

Given a directed graph with positive integer edge lengths, a source s, a target z and a number k, the k-hop shortest path problem asks for the least length of a path from s to z with at most k edges. In [1, 2] it is solved by a network of leaky integrate-and-fire neurons in which edge lengths become synaptic delays. This page gives a network for the same neuron model without the factor log k.

Let the graph have n vertices and m edges, and let L be the length that is asked for. As in [1, 2] the time includes the set-up of the network, which is proportional to its size, and the costs of moving data are left out.

| | Previous best bound [1, 2] | Here |
|---|---|---|
| Total time | O((m + L) log k) [1, Thm. 4.2] | O(n + m + L) |
| Neurons | O(m log k) | n + m + 2 |
| Time steps after the set-up | O(L log k); O(L) with many more neurons | 8L |
| Total time without the bound k on the edges | O(m + L) [1, 2] | |

The earlier numbers of neurons and time steps are from [1, Section 4.1]. It is also noted there that O(L) steps are enough if O(m(Δ² + poly(n))) neurons are used, where Δ is the largest degree. The set-up time of that network is proportional to this larger size. Here O(L) steps are reached with n + m + 2 neurons, so the total time is linear in n + m + L.

So up to a constant factor the bound on the number of edges costs no time, compared with the bound for ordinary shortest paths in [1, 2]. For edge lengths up to U a second network of [1, 2] takes time O(m log(nU)), which is faster if L is larger than about m log(nU). A conventional algorithm for this problem takes O(km) steps [2], and this is optimal up to subpolynomial factors under common hypotheses of fine-grained complexity [3]. This does not conflict with the bound here, which depends on L. To our knowledge the bound is new.

Status: Proof.Lean.main. The theorem below, with all firing times, and the numbers of neurons and synapses are proved in Lean 4 with the standard axioms only. There is also a simulation of the network.

## Model

This is the model of [2, Section 2]. Time is discrete. A neuron has a voltage that starts at 0, a threshold and a decay rate τ ∈ [0, 1]. In every step the voltage loses the fraction τ of its value, and the weights of the arriving spikes are added. If the voltage is then above the threshold, the neuron fires and the voltage is reset to 0. A synapse has a weight and a positive integer delay d. A spike at time t acts at time t + d. (All delays below are at least 2, so the network also exists in the variant where a spike with delay d acts at time t + d + 1.) Some input neurons are made to fire at time 0. The computation ends when the neuron of the target fires for the first time, and this time is the running time.

A neuron with τ = 1 has no memory. A neuron with τ = 0 adds up its inputs.

Edges into s are deleted, since no shortest path uses them. Edge lengths are integers ≥ 1. We assume k ≤ n − 1, since a shortest path has at most n − 1 edges, and that the target can be reached with at most k edges. (Otherwise its neuron never fires.)

## The network

The network keeps the number of edges that may still be used as a number of spikes. The neuron of a vertex v fires at most k + 1 times. Its spike number ρ, counted from 0, says: v can be reached now with at least ρ edges left.

- **Vertex neurons.** For each vertex v one neuron v with threshold 1/2 and τ = 1.
- **Edge neurons.** For each edge e = (u, v) of length ℓ one neuron e with threshold 1/2 and τ = 0, and the synapses
  u → e (weight 1, delay 8ℓ − 6), e → v (weight 1, delay 2), v → e (weight −1, delay 2), e → e (weight 1, delay 4).
- **Start.** An input neuron I with a synapse to every edge neuron (weight −1, delay 2). At time 0 the neurons I and s are made to fire.
- **Source.** The synapse s → s (weight 1, delay 4) makes s fire every four steps. A neuron Y with threshold k + 1/2 and τ = 0 counts these spikes: s → Y (weight 1, delay 2), Y → s (weight −1, delay 2).

These are n + m + 2 neurons and 5m + 3 synapses. All weights are 1 or −1. The edge neuron e compares the spikes that came from u with the spikes that v has already sent. It lets v fire once more when u is ahead by two spikes, one for the edge e itself and one for the new spike.

## Theorem

For h ≥ 0 let D_h(v) be the least length of a walk from s to v with at most h edges, and ∞ if there is none. Since all lengths are positive, a shortest walk of this kind is a path.

**Theorem.** *The neuron of a vertex v fires exactly at the times 4ρ + 8·D_{k−ρ}(v), for all ρ = 0, ..., k with D_{k−ρ}(v) < ∞. In particular its first spike is at time 8·D_k(v).*

So the network finds the length for the target z after 8L steps, with L = D_k(z), and the lengths for all vertices that can be reached with at most k edges after 8 times the largest of these lengths. If the network runs on, the later spikes also give the lengths for all smaller bounds on the number of edges.

*Proof.* D_h(v) does not increase with h. So the claimed times T_v(ρ) = 4ρ + 8·D_{k−ρ}(v) belong to an initial segment of the numbers ρ, and they increase by at least 4 from one ρ to the next.

*The source.* The neuron s fires at time 0 and then every four steps by its own synapse. Y gets spike number ρ of s at time 4ρ + 2 and fires at time 4k + 2, after k + 1 spikes. Its spike reaches s at time 4k + 4 together with the last spike of the synapse s → s, and the sum is 0. So s fires exactly at the times 4ρ with ρ = 0, ..., k. This is the claim for v = s, since D_h(s) = 0. Y gets no further spikes.

*Edge neurons.* All spikes of vertex neurons are at multiples of 4, and all inputs and spikes of edge neurons are at times 4a + 2. This holds for s, and it is passed on by the delays: 8ℓ − 6 is 2 modulo 4, and the other delays are 2, 2 and 4. Let e = (u, v), let A(a) be the number of spikes that have come from u up to time 4a + 2, and let S(a) be the number of spikes of v up to time 4a. We show by induction on a that before a possible spike the voltage of e at time 4a + 2 is

 V(a) = A(a) − S(a) − 1 ≤ 1.  (1)

The first spike of u reaches e at time 2 or later, so the voltage is 0 before time 2. The −1 comes from I at time 2. Every spike of u adds 1, and every spike of v at time 4a takes away 1 at time 4a + 2. If e fires at time 4a + 2, then V(a) = 1 by the bound in (1) and since voltages are integers. The reset takes away this 1, and the synapse e → e gives it back at time 4a + 6. So at the times 4a + 2 the formula holds. For the bound: A grows by at most 1 per period, since the spikes of u have distance at least 4. If V(a) = 1, then e fires, v fires at time 4a + 4, and S grows by 1, so V(a + 1) ≤ 1. If V(a) ≤ 0, then V(a + 1) ≤ 1. And V(0) ≤ 1 − S(0) − 1 ≤ 0.

*Vertex neurons.* Let v ≠ s. By (1), v fires at time 4a + 4 if and only if A(a) ≥ S(a) + 2 for some edge e = (u, v). If v has fired ρ times up to time 4a, this says that spike number ρ + 1 of u has reached e up to time 4a + 2. So, with ∞ for a spike that does not exist, the time of spike number ρ of v is

 max( t_v(ρ − 1) + 4, min_{e=(u,v)} ( t_u(ρ + 1) + 8ℓ_e − 6 + 2 ) ),  (2)

without the first term for ρ = 0. (The minimum is over the edges into v. For ρ = 0 the time is at least 4, since every term of the minimum is at least 4 + 8 − 4.) In (2) the times t_v(ρ − 1) and t_u(ρ + 1) are smaller than the time of spike number ρ of v by at least 4. So (2) determines all spike times in the order of time, and it is enough that the claimed times fulfil it. For ρ < k,

 min_e ( T_u(ρ + 1) + 8ℓ_e − 4 ) = min_e ( 4ρ + 8·D_{k−ρ−1}(u) + 8ℓ_e ) = 4ρ + 8·D_{k−ρ}(v),

by the recursion D_h(v) = min_{e=(u,v)} (D_{h−1}(u) + ℓ_e) for h ≥ 1 and v ≠ s. For ρ ≥ k no vertex has a spike number ρ + 1, so v has no spike number ρ. This is the claim, since D_0(v) = ∞. For ρ ≥ 1 the first term in (2) is T_v(ρ − 1) + 4 = 4ρ + 8·D_{k−ρ+1}(v) ≤ 4ρ + 8·D_{k−ρ}(v). So the maximum in (2) is T_v(ρ). ∎

**Number of spikes.** Every vertex neuron fires at most k + 1 times. If an edge neuron fires at time 4a + 2, its head v fires at time 4a + 4, so every edge neuron fires at most k + 1 times too. I and Y fire once. Together these are at most (k + 1)(n + m) + 2 spikes. The time does not count spikes.

**Voltages.** The voltages of the edge neurons are integers between −k − 2 and 1, by (1). The threshold of Y is k + 1/2. All other thresholds are 1/2. The largest delay is 8U − 6 for edge lengths up to U.

## Scope

The time counts the set-up (one step per neuron and synapse) and the steps until the target fires, as in [1, 2] without the costs of moving data. Synapses with long delays and neurons without leak (τ = 0) are part of the model of [2]. The delays are proportional to the edge lengths, so the time depends on L, as for the bound O((m + L) log k).

## Lean

`lean/KHop/Main.lean` holds the proof in Lean 4 with Mathlib. `Net` and `Net.Run` are the neuron model above for general networks, and `net g k` is the network of this page for a directed graph `g` with positive integer edge lengths and a source that no edge enters.

- `fires_iff`: in every run the neuron of a vertex v fires exactly at the times 4ρ + 8d, where ρ ≤ k and d is the least length of a walk from the source to v with at most k − ρ edges.
- `first_spike`: the first spike is at time 8·D_k(v). `never_fires`: without such a walk the neuron never fires.
- `exists_run`: the network has a run. `Net.Run.unique`: a network with positive delays has at most one.
- `card_neuron`, `card_syn`: n + m + 2 neurons and 5m + 3 synapses.
- `demo`: a graph with three vertices in which the bound on the number of edges changes the answer, so the statement has content.

`lean/axioms.txt` lists the axioms: `propext`, `Classical.choice` and `Quot.sound`.

Not formalized: the total time O(n + m + L), which adds the size of the network to the 8L steps as in [1, 2], the bounds for the number of spikes and the voltages, and the earlier bounds in the table.

## Numerical check

`sim/khop.py` runs the network in a general simulator of the neuron model and compares all firing times of all vertex neurons with the recursion for D_h. They agree in 1,500 random graphs with up to 9 vertices, in 341 cases for a vertex whose shortest path has more than k edges, and in a graph with 60 vertices for k = 1, 7, 30 and 59. The script also checks the numbers of neurons, synapses and spikes and the smallest voltage.

Run: `python sim/khop.py`

## References

[1] J. B. Aimone, Y. Ho, O. Parekh, C. A. Phillips, A. Pinar, W. Severa. Provable advantages for graph algorithms in spiking neural networks. SPAA 2021. doi:10.1145/3409964.3461813

[2] O. Parekh, Y. Wang, Y. Ho, C. A. Phillips, A. Pinar, J. B. Aimone, W. Severa. Neuromorphic graph algorithms. Report SAND2021-14142, 2021. doi:10.2172/1829422

[3] T. Kociumaka, A. Polak. Bellman-Ford is optimal for shortest hop-bounded paths. ESA 2023. doi:10.4230/LIPIcs.ESA.2023.72
