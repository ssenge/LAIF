# Leaky spiking networks solve quadratic programs with an error proportional to the spike size

24 December 2026

A network of leaky integrate-and-fire neurons can follow the gradient of a quadratic function, while each neuron guards one linear constraint: it spikes when the constraint is reached, and the spike pushes the state back. In [1] this network is derived for the objective (λ/2)‖y‖² + bᵀy with general linear constraints, and it is stated that its output approximates the solution up to an error that depends on the size of the spikes. For the same dynamics with projection steps of a fixed size, the documentation of a solver package states an error of the order of the step size as an informal theorem with a proof sketch [3]. We give a full proof with an explicit form of the bound. The output approaches the solution exponentially fast, up to an error of at most a constant times the spike size. The constant depends only on the directions of the constraints. It is the same for all inputs, all offsets of the constraints and all leaks. Neurons may excite each other.

The result needs a strictly feasible point and spikes that are small enough. Inputs are constant or piecewise constant, spikes act without delay, and the constant is not explicit.

| | Previous best bound | Here |
|---|---|---|
| Distance of the output y(t) to the solution y*, spike size α | an error that depends on the spike size, not quantified [1]; order α stated as an informal theorem with a proof sketch, for steps of a fixed size [3] | at most e^(−λt)‖y(0) − y*‖ + 4Mα, where M depends only on the constraint directions (Theorem) |
| Weights between neurons | no excitation, as a sufficient condition for a spike to lead back to the feasible set, and assumed for the approximation of the solution [1] | any sign |

To our knowledge the full proof is new, and so is the fact that one constant M serves all inputs, offsets and leaks.

## Problem and network

Let G_1, ..., G_N be nonzero vectors in ℝ^m, h ∈ ℝ^N, b ∈ ℝ^m and λ > 0. The problem is

 minimize (λ/2)‖y‖² + bᵀy subject to G_iᵀy ≥ h_i for all i.

We assume that there is a strictly feasible point p, that is, G_iᵀp ≥ h_i + s for all i with some s > 0. The solution y* is unique.

This is the network of [1] for a constant input. The state is y ∈ ℝ^m, and y(0) is arbitrary. Neuron i has the potential −G_iᵀy and the threshold −h_i. While G_iᵀy > h_i for all i, the state follows y′ = −λy − b. If G_iᵀy ≤ h_i for some i, one such neuron spikes, and y jumps to y + αG_i. Several spikes can follow at the same moment, one after the other and in any order. The potentials have the leak λ, and a spike of j changes the potential of i by −αG_iᵀG_j. In [1] the numbers h_i are linear functions of an input, minus the thresholds.

## Result

**Theorem.** *Let g = max ‖G_i‖ and α < 2s/g². Then the network is well defined for all times. There is a number M that depends only on the vectors G_1, ..., G_N, such that for all t ≥ 0, before and after every spike,*

 ‖y(t) − y*‖ ≤ e^(−λt)‖y(0) − y*‖ + 4Mα.

The order α is best possible as long as neurons spike: a spike of neuron i moves y by α‖G_i‖, so just before or just after it the error is at least α‖G_i‖/2.

**Consequences.**

- *Silent neurons.* Neuron i can spike only if ‖y − y*‖ ≥ (G_iᵀy* − h_i)/‖G_i‖. So a neuron whose constraint is not tight at y* stops spiking after some time, if 4Mα‖G_i‖ < G_iᵀy* − h_i.
- *Different spike sizes.* If neuron i has its own spike size α_i < 2s/‖G_i‖², the bound holds with α = max α_i and the same M.
- *Changing inputs.* Let b and h change at some times, finitely often in bounded time. If each input has a strictly feasible point and α satisfies its condition, then from a change at the time t_k until the next one the bound holds with the new solution, with t − t_k in place of t and y(t_k) in place of y(0).
- *Linear programs.* For λ = 0 the same proof gives ‖y(t) − y*‖ ≤ ‖y(0) − y*‖ + Mα for every solution y*, if there is one. This is a bound on the state and gives no convergence.

Status: Proof.paper, with numerical tests. Not formalized in Lean.

## Proof

**Lemma.** *Let V be a finite set of vectors and K ≥ 0. There is a number M such that every sequence w_{k+1} = w_k + c_k v_k with v_k ∈ V, 0 ≤ c_k ≤ 1 and v_kᵀw_k ≤ K satisfies ‖w_k‖ ≤ ‖w_0‖ + M for all k.*

This is close to the perceptron cycling theorem [2]. The proof is on the page [spiking-lasso-rate](../spiking-lasso-rate/).

**The network is well defined.** At a spike of i we have G_iᵀ(y − p) ≤ −s. So ‖y − p‖² falls by at least α(2s − αg²) > 0. Between spikes ‖y − p‖ grows at most at the rate ‖λp + b‖. So there are only finitely many spikes in bounded time, and after the last spike of a moment all constraints hold strictly.

**Signs.** There are numbers r_i ≥ 0 with λy* + b = Σ r_i G_i, where r_i > 0 only if G_iᵀy* = h_i. Let e = y − y*. Between spikes

 e′ = −λe − Σ r_i G_i, and G_iᵀe = G_iᵀy − h_i ≥ 0 if r_i > 0.

So all directions −G_i in the drift have a product of at most 0 with e. At a spike of any neuron i we have G_iᵀe ≤ h_i − G_iᵀy* ≤ 0. So the direction G_i of the jump also has a product of at most 0 with e.

**Removing the leak.** Fix a time t_0, let T = (ln 2)/λ, and for 0 ≤ u ≤ T let

 w(u) = e^(λu) e(t_0 + u)/(2α).

Between spikes w′ = −(e^(λu)/(2α)) Σ r_i G_i. A spike of i adds cG_i with c = e^(λu)/2 ≤ 1. The products of these directions with w are at most 0. We cut the drift into pieces that are made for one i after the other. If the pieces are short enough, all products stay at most 1. So w is a sequence as in the lemma, with V = {G_1, ..., G_N, −G_1, ..., −G_N} and K = 1. Let M be the number of the lemma for this V and K. Then ‖w(u)‖ ≤ ‖w(0)‖ + M, that is,

 ‖e(t_0 + u)‖ ≤ e^(−λu)(‖e(t_0)‖ + 2Mα).

**Conclusion.** Use this for t_0 = nT, starting before the spikes of the time nT. For e_n, the value before the spikes of this time, it gives ‖e_{n+1}‖ ≤ ‖e_n‖/2 + Mα, so ‖e_n‖ ≤ 2^(−n)‖e(0)‖ + 2Mα. For t = nT + u we get ‖e(t)‖ ≤ e^(−λt)‖e(0)‖ + 2Mα + 2Mα. ∎

## Numerical tests

`sim/qp.py` computes the spike times in closed form for 12 random problems with 2 to 4 variables, 3 to 9 neurons, vectors G_i of length 1 and λ = 1. All of these networks have some excitation. The spike size takes four values from 0.2 down to 0.003125. In two problems no constraint is tight at the solution, and the network is silent. In the other ten the largest error at the spikes between the times 7 and 14 lies between 1.0α and 2.2α for all four spike sizes.

## Scope

- The number M is not explicit. It can be large if constraints are nearly opposed: for two constraints with the directions (1, δ) and (−1, δ) the error can be of order α/δ.
- The condition α < 2s/g² only serves to exclude endlessly many spikes in bounded time. The bound holds whenever the network is well defined.
- The spike of neuron i acts along G_i, and spikes act at once. Delays, noise and other directions of the spikes are not covered.
- The quadratic part of the objective is (λ/2)‖y‖². Inputs that change continuously are not covered.

## References

[1] A. Mancoo, S. W. Keemink, C. K. Machens. Understanding spiking networks through convex optimization. NeurIPS 2020

[2] H. D. Block, S. A. Levin. On the boundedness of an iterative procedure for solving a system of linear inequalities. Proceedings of the American Mathematical Society 26, 1970

[3] snn_opt, a spiking neural network solver for constrained convex optimization. Documentation, docs/theory.md, Sections 2.3 to 2.5. https://github.com/ahkhan03/SNN_opt

Related: the firing rates of such networks are predicted with quadratic programs in D. G. T. Barrett, S. Denève, C. K. Machens. Firing rate predictions in optimal balanced networks. NeurIPS 2013. For a network that computes with populations of neurons, a bound in the number of neurons is given in arXiv:2612.06517. Gradient flow with projection spikes is used for portfolio problems in A. H. Khan, M. A. Mirza, S. Li. Portfolio optimization: a neurodynamic approach based on spiking neural networks. Biomimetics 10(12), 808, 2025.

## Use of AI

The results, proofs and tests were produced with Claude Opus 5.6.
