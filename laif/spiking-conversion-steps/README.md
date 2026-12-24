# Converting deep networks to spiking neurons: the number of time steps can grow exponentially with the depth

24 December 2026

A trained ReLU network can be run with spiking neurons: each activation becomes the firing rate of an integrate-and-fire neuron over T time steps. More steps give a smaller error. Spikes that arrive unevenly in time are a known source of error [2]. This page shows how large this error can become in deep networks when all layers run at the same time, and that it vanishes in the same networks when each layer waits for the one before.

| Steps for output error ε < 1 | Previous best bound | Here |
|---|---|---|
| Lower bound, all layers run at the same time | none stated | there is a network with 3L + 1 neurons and weights of size at most w whose ReLU version has output 0 for every input, and at input 1/2 it needs T ≥ w^L/(2^{L+1}ε) steps, for L ≥ 2 and w = 4, 8, 12, ... (Theorem 1) |
| The same network and input, each layer waits for its complete input | none stated | T = w/2 steps for each layer give the output 0 without any error, at every depth (Theorem 2) |
| Upper bound, all feed-forward networks, all layers at the same time | none stated for this error; related: a bound for the effect of a changed input, for neurons with spikes of both signs and any integer size, through the absolute values of the weights [1, Theorem 4] | T = e/ε with e_v = 1 + Σ_u \|w_uv\| e_u (Theorem 3) |

With w = 4 the first bound is 2^{L−1}/ε, so constant weights are enough for exponential growth. To our knowledge Theorem 1 is new. Theorems 2 and 3 are elementary.

## Model

**Spiking neuron.** The threshold is 1 and there is no leak. Let U_v(t) be the sum of all inputs of v up to step t (currents that are constant in time, and weighted spikes) and N_v(t) the number of its spikes up to t, with N_v(0) = 0. In step t the neuron fires if U_v(t) ≥ N_v(t − 1) + 1. This is the reset by subtraction, with at most one spike per step and no negative spikes. Spikes pass through all layers within the same step.

**ReLU network.** The same graph and weights, with the activations a_v = clip(b_v + Σ_u w_uv a_u), where clip(z) = min(max(z, 0), 1) and b_v is the current of v. The spiking network represents a_v by the rate N_v(T)/T.

**The network F_L.** The input is a number a in [0, 1], given as a constant current. A neuron p has the current a. Let x_0 = a − p. Block l = 1, ..., L consists of three neurons:

 u⁺ = clip(w x), u⁻ = clip(−w x), o_l = clip(w x − u⁺ + u⁻), with x = x_{l−1} and x_l = o_l.

The ReLU network has p = a, and all other neurons have the value 0, for every input a in [0, 1]. A small error in x does no harm: for |x| ≤ 1/w we have clip(wx) − clip(−wx) = wx, so o_l = 0.

The edges into o_l from o_{l−1}, or from p in block 1, skip the layer of u⁺ and u⁻. A relay neuron with a single input of weight 1 repeats every spike of its input in the same step, so these edges can be replaced by relays without a change of any other spike. The network then has 4L + 1 neurons.

## Results

**Theorem 1.** *Let L ≥ 2, let w be a multiple of 4 and M_l = w^l/2^{l+1}. If all layers run at the same time and the input is a = 1/2, then for l ≥ 2 the neuron o_l of F_L fires exactly in the steps 1, ..., M_l. So its rate after T steps is min(1, M_l/T), while its value in the ReLU network is 0. An output error of at most ε < 1 needs T ≥ M_L/ε steps.*

**Theorem 2.** *In a feed-forward network let no neuron fire before its input is complete, and give it T steps after that, so that a neuron v with the complete input sum U_v ends with min(max(⌊U_v⌋, 0), T) spikes. Then the rates solve the equations of the ReLU network with every current lowered by less than 1/T. For F_L with the input 1/2 the output is exactly 0 for every T ≥ w/2 and every L. For every input a in [0, 1] the rate of o_L is at most 3/T for every T ≥ 3w and every L.*

Waiting has a price: with T steps for each layer the output is complete only after (2L + 1)T steps. A schedule must hold each layer back until its input is complete.

**Theorem 3.** *In every feed-forward network, with skip connections and currents of any sign, |N_v(t) − t·a_v| ≤ e_v for all t, where e_v = 1 + Σ_u |w_uv| e_u, if all layers run at the same time.*

So the error of the rate after T steps is at most e_v/T. For F_L the numbers e_v grow about like (3w)^L. Both bounds are exponential in L, with different bases.

Status: Proof.paper, with simulations. Not formalized in Lean.

## Why the error grows

The input of a neuron can be too large for a short time because the spikes of other neurons come late. A neuron without negative spikes cannot take back the spikes it fires in this time. In block l the neuron u⁺ should cancel the input wx of o_l. It fires at most once per step, so it lags behind, and in the meantime o_l fires w/2 times as often as o_{l−1}.

## Proofs

**Theorem 1.** *Block 1.* The sum X(t) of x_0 up to step t is t/2 − ⌊t/2⌋, which is 1/2 for odd t and 0 for even t. The sum of u⁻ is never positive, so u⁻ never fires. The sum of u⁺ is w/2 at odd t and 0 at even t, so u⁺ fires at the first w/2 odd steps. At the j-th odd step, j ≤ w/2, the sum of o_1 is w/2 − j. If o_1 has fired at all odd steps before, it has j − 1 spikes, so it fires if and only if w/2 − j ≥ j, that is j ≤ w/4. Later its sum at odd steps is at most w/4 − 1, and at even steps it is at most 0. So o_1 fires M_1 = w/4 times, at the steps 1, 3, 5, ...

*Block l ≥ 2.* Let X(t) be the number of spikes of o_{l−1} and M = M_{l−1}. By the first part or by induction, X(t) ≥ t/2 as long as X(t) < M, and then X stays at M. Again u⁻ never fires. The neuron u⁺ fires in step t, after t − 1 spikes, if wX(t) ≥ t. This holds while X(t) < M since w ≥ 2, and after that for t ≤ wM. So u⁺ has t spikes at every t ≤ wM and wM spikes later. The sum of o_l is wX(t) − t for t ≤ wM and 0 later. After t − 1 spikes o_l fires in step t if and only if wX(t) ≥ 2t. This holds while X(t) < M since w ≥ 4, and after that exactly for t ≤ wM/2. After step wM/2 the sum is less than wM/2, so no spike follows. Hence o_l fires exactly in the steps 1, ..., wM/2 = M_l. This is an integer, since w²/8 is one.

For T ≤ M_L the rate of o_L is 1 > ε, and for T > M_L it is M_L/T. ∎

**Theorem 2.** Let r_v = min(max(⌊U_v⌋, 0), T)/T and θ_v = U_v − ⌊U_v⌋. Then U_v/T = b_v + Σ_u w_uv r_u, and r_v = clip(U_v/T − θ_v/T). This is the equation of the ReLU network with the current b_v − θ_v/T. 

For the input 1/2 the neuron p has ⌊T/2⌋ spikes. If T is even, the sum of x_0 is 0, and no other neuron fires. If T is odd, it is 1/2. Then u⁺ has the sum w/2 and fires w/2 ≤ T times, u⁻ does not fire, and o_1 has the sum w/2 − w/2 = 0. So all later neurons are silent.

For every input a in [0, 1] the rate of p lies in (a − 1/T, a], so with rates x_0 = a − p satisfies 0 ≤ x_0 < 1/T. If 0 ≤ x ≤ 3/T ≤ 1/w, then u⁺ and u⁻ differ from clip(wx) and clip(−wx) by at most 1/T each, and o_l is at most 1/T + 1/T + 1/T = 3/T. ∎

**Theorem 3.** The rule for a spike says N_v(t) = med(N_v(t − 1), N_v(t − 1) + 1, ⌊U_v(t)⌋), where med is the middle one of three numbers. Let z_v be the input of v in the ReLU network. Then m(t) = t·clip(z_v) satisfies m(t) = med(m(t − 1), m(t − 1) + 1, t·z_v). The map (n, u) → med(n, n + 1, u) is monotone in both arguments, and it adds c to its value if c is added to both. So two of its values differ by at most the larger one of the differences of n and of u. Here |⌊U_v(t)⌋ − t·z_v| ≤ 1 + Σ_u |w_uv| e_u = e_v by induction over the layers, and induction over t gives the claim. ∎

## Simulations

`sim/gap.py` counts all spikes with exact arithmetic. It confirms the numbers M_l for w = 4, 8, 12, 16, with skip connections and with relays, the exact spike steps, Theorem 2 for F_L, and Theorem 3 in 300 random networks. For w = 8, three blocks and 40 random inputs a in (0, 1) the median number of spikes also grows by a factor of about 4 per block, with the start potential 0 and with 1/2, which is common in converted networks.

`sim/trained.py` trains small ReLU networks on 8 × 8 images of digits (5 seeds, 48 neurons per layer) and converts them, with currents scaled by the largest training activation of each layer and start potential 0. Here all layers at the same time and waiting layers give nearly the same accuracy:

| Hidden layers | ReLU network | T = 16, same time | T = 16, waiting | T = 64, same time | T = 64, waiting |
|---|---|---|---|---|---|
| 2 | 97.3 % | 97.3 % | 97.1 % | 97.4 % | 97.4 % |
| 6 | 96.8 % | 94.4 % | 93.6 % | 96.7 % | 96.6 % |
| 10 | 94.3 % | 59.0 % | 56.1 % | 94.0 % | 94.1 % |

With start potential 1/2 and all layers at the same time, the network with 10 hidden layers reaches 85.9 % for T = 16 and 93.5 % for T = 64.

## Scope

- Theorem 1 is a worst case for a network built for this purpose. The trained networks above do not show the exponential growth.
- The theorems hold for neurons without leak, with currents that are constant in time, start potential 0 and with spikes that pass all layers in the same step.
- The bounds of Theorems 1 and 3 have different bases, about w/2 and 3w for F_L.

## References

[1] B. A. Moser, M. Lunglmayr. Spiking neural networks in the Alexiewicz topology: a new perspective on analysis and error bounds. arXiv:2305.05772

[2] T. Bu, W. Fang, J. Ding, P. Dai, Z. Yu, T. Huang. Optimal ANN-SNN conversion for high-accuracy and ultra-low-latency spiking neural networks. ICLR 2022. arXiv:2303.04347

## Use of AI

The results, proofs and simulations were produced with Claude Opus 5.6.
