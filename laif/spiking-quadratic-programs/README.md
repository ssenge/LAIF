# Leaky spiking networks solve quadratic programs with an error proportional to the spike size

24 December 2026

A network of leaky integrate-and-fire neurons can follow the gradient of a quadratic function, while each neuron guards one linear constraint: it spikes when the constraint is reached, and the spike pushes the state back. In [1] this network is derived for the objective (λ/2)‖y‖² + bᵀy with general linear constraints, and it is stated that its output approximates the solution up to an error that depends on the size of the spikes. For the same dynamics with projection steps of a fixed size, the documentation of a solver package states an error of the order of the step size as an informal theorem with a proof sketch [3]. We give a full proof with an explicit form of the bound. The output approaches the solution exponentially fast, up to an error of at most a constant times the spike size. The constant depends only on the constraint vectors. It is the same for all inputs, all offsets of the constraints and all leaks. Neurons may excite each other. For inputs that change with time, the network stays as close to its limit without spikes, a continuous flow inside the moving constraints. If the solution moves with bounded speed, the network follows it with a lag (Theorem 2). A bound of the same form, a term of the order of one spike plus a lag, is proved in [5] for leaky networks in discrete time that follow the output of a rate network. It needs weights that are a contraction, and at most one spike per neuron and time step. Theorem 2 is for the network of [1] in continuous time and has no condition on the size of the weights.

The results need strictly feasible points and spikes that are small enough. Spikes act without delay, and the constant is not explicit.

| | Previous best bound | Here |
|---|---|---|
| Distance of the output y(t) to the solution y*, spike size α | an error that depends on the spike size, not quantified [1]; order α stated as an informal theorem with a proof sketch, for steps of a fixed size [3] | at most e^(−λt)‖y(0) − y*‖ + 4Mα, where M depends only on the vectors G_i (Theorem 1) |
| Distance of the output y(t) to the limit without spikes, inputs that change with time | none known to us for this network; for contractive weights in discrete time, the order of one spike plus a lag [5] | the same bound with the same M (Theorem 2) |
| Weights between neurons | no excitation, as a sufficient condition for a spike to lead back to the feasible set, and assumed for the approximation of the solution [1] | any sign |

To our knowledge the full proof is new, and so are the fact that one constant M serves all inputs, offsets and leaks, and the bound for this network with inputs that change with time.

## Problem and network

Let G_1, ..., G_N be nonzero vectors in ℝ^m, h ∈ ℝ^N, b ∈ ℝ^m and λ > 0. The problem is

 minimize (λ/2)‖y‖² + bᵀy subject to G_iᵀy ≥ h_i for all i.

We assume that there is a strictly feasible point p, that is, G_iᵀp ≥ h_i + s for all i with some s > 0. The solution y* is unique.

This is the network of [1] for a constant input. The state is y ∈ ℝ^m, and y(0) is arbitrary. Neuron i has the potential −G_iᵀy and the threshold −h_i. While G_iᵀy > h_i for all i, the state follows y′ = −λy − b. If G_iᵀy ≤ h_i for some i, one such neuron spikes, and y jumps to y + αG_i. Several spikes can follow at the same moment, one after the other and in any order. The potentials have the leak λ, and a spike of j changes the potential of i by −αG_iᵀG_j. In [1] the numbers h_i are linear functions of an input, minus the thresholds.

## Result

**Theorem 1.** *Let g = max ‖G_i‖ and α < 2s/g². Then the network is well defined for all times. There is a number M that depends only on the vectors G_1, ..., G_N, such that for all t ≥ 0, before and after every spike,*

 ‖y(t) − y*‖ ≤ e^(−λt)‖y(0) − y*‖ + 4Mα.

The order α is best possible as long as neurons spike: a spike of neuron i moves y by α‖G_i‖, so just before or just after it the error is at least α‖G_i‖/2.

**Consequences.**

- *Silent neurons.* Neuron i can spike only if ‖y − y*‖ ≥ (G_iᵀy* − h_i)/‖G_i‖. So a neuron whose constraint is not tight at y* stops spiking after some time, if 4Mα‖G_i‖ < G_iᵀy* − h_i.
- *Different spike sizes.* If neuron i has its own spike size α_i < 2s/‖G_i‖², the bound holds with α = max α_i and the same M.
- *Changing inputs.* Let b and h change at some times, finitely often in bounded time. If each input has a strictly feasible point and α satisfies its condition, then from a change at the time t_k until the next one the bound holds with the new solution, with t − t_k in place of t and y(t_k) in place of y(0).
- *Linear programs.* For λ = 0 the same proof gives ‖y(t) − y*‖ ≤ ‖y(0) − y*‖ + Mα for every solution y*, if there is one. This is a bound on the state and gives no convergence.

### Inputs that change with time

Now let b(t) and h(t) depend on time. We assume that h is Lipschitz and b is bounded and piecewise continuous on every bounded time interval, and that for some s > 0 every time t has a point p with G_iᵀp ≥ h_i(t) + s for all i. The rule of the network is the same, with b(t) and h_i(t).

Without spikes, the counterpart of the network is a flow that is pushed back exactly at the constraints. It is the function z(t), absolutely continuous on bounded time intervals, with G_iᵀz(t) ≥ h_i(t) for all i and

 z′ = −λz − b(t) + Σ r_i(t) G_i, with r_i(t) ≥ 0, and r_i(t) > 0 only if G_iᵀz(t) = h_i(t),

for almost every t. For every feasible z(0) there is exactly one such z. This is a sweeping process [4]: Z(t) = e^(λt)z(t) + ∫₀ᵗ e^(λτ)b(τ)dτ moves only when it is pushed by the boundary of a polyhedron with the fixed directions G_i and with offsets that are Lipschitz on bounded time intervals. This polyhedron is never empty, so by the bound of Hoffman it moves with bounded speed, as [4] requires.

**Theorem 2.** *Let g = max ‖G_i‖ and α < 2s/g², and let M be the number of Theorem 1. Then the network is well defined for all times. For every feasible z(0) and all t ≥ 0, before and after every spike,*

 ‖y(t) − z(t)‖ ≤ e^(−λt)‖y(0) − z(0)‖ + 4Mα.

*Let y\*(t) be the solution of the quadratic program with b(t) and h(t), and let it be Lipschitz with the constant L. (This holds for some L if b and h are Lipschitz, since the solution is a piecewise linear function of b and h.) Then*

 ‖y(t) − y\*(t)‖ ≤ e^(−λt)‖y(0) − y\*(0)‖ + 4Mα + (L/λ)(1 − e^(−λt)).

For constant inputs L = 0 and z(t) = y\* is a solution of the flow, so Theorem 2 contains Theorem 1. If h is constant and b is Lipschitz with the constant β, then L ≤ β/λ. The lag L/λ belongs to the flow and not to the spikes: without active constraints the flow is z′ = −λz − b(t), which follows a slowly changing −b(t)/λ with a delay of about 1/λ.

Status: Proof.paper, with numerical tests. Not formalized in Lean.

## Proof of Theorem 1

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

## Proof of Theorem 2

**The network is well defined.** Fix a time t_1 and a point p for t_1. Since h is continuous and α < 2s/g², there are s′ > αg²/2 and an interval around t_1 on which G_iᵀp ≥ h_i(t) + s′ for all i. As before, each spike in this interval lowers ‖y − p‖² by at least α(2s′ − αg²) > 0, and between spikes ‖y − p‖ grows at most at the rate ‖λp + b(t)‖, which is bounded. So there are finitely many spikes in this interval. Finitely many such intervals cover a bounded time interval.

**Signs.** Let e = y − z. Between spikes e′ = −λe − Σ r_i(t) G_i. If r_i(t) > 0, then G_iᵀz = h_i(t) and G_iᵀy ≥ h_i(t), so G_iᵀe ≥ 0. At a spike of i we have G_iᵀy ≤ h_i(t) ≤ G_iᵀz, so G_iᵀe ≤ 0. These are the two facts used in the proof of Theorem 1.

**The walk.** The numbers r_i(t) can be chosen measurable, and positive only for linearly independent G_i, so they are bounded on bounded time intervals, because Σ r_i G_i = z′ + λz + b is bounded there. Define w as before, with e = y − z. Cut the time between spikes into short pieces. In one piece w changes by −Σ R_i G_i, where R_i is the integral of e^(λu)r_i/(2α) over the piece. If R_i > 0, then G_iᵀw ≥ 0 at some time in the piece. For short pieces all R_i are at most 1, and w changes so little within the piece, also when the steps −R_i G_i are made one after the other, that the products of −G_i with w stay at most 1. A spike adds cG_i with c ≤ 1 and has a product of at most 0. So the lemma applies with the same V and the same K = 1, and the rest of the proof of Theorem 1 gives the first bound.

**The moving solution.** Let z start at y\*(0), and let d = z − y\*. There are r\*_i(t) ≥ 0 with λy\* + b = Σ r\*_i G_i, where r\*_i(t) > 0 only if G_iᵀy\* = h_i(t). For almost every t

 dᵀd′ = −λ‖d‖² + Σ r_i G_iᵀd − Σ r\*_i G_iᵀd − dᵀ(y\*)′ ≤ −λ‖d‖² + L‖d‖,

since G_iᵀd ≤ 0 if r_i > 0, and G_iᵀd ≥ 0 if r\*_i > 0. With d(0) = 0 this gives ‖d(t)‖ ≤ (L/λ)(1 − e^(−λt)). Add the first bound for this z. ∎

**The constant L.** Let h be constant, and let y* and ŷ* be the solutions for b and b̂, with multipliers r* and r̂*. Then λ‖y* − ŷ*‖² = −(b − b̂)ᵀ(y* − ŷ*) + Σ (r*_i − r̂*_i)G_iᵀ(y* − ŷ*), and the sum is at most 0 by the same signs. So ‖y* − ŷ*‖ ≤ ‖b − b̂‖/λ.

## Numerical tests

`sim/qp.py` computes the spike times in closed form for 12 random problems with 2 to 4 variables, 3 to 9 neurons, vectors G_i of length 1 and λ = 1. All of these networks have some excitation. The spike size takes four values from 0.2 down to 0.003125. In two problems no constraint is tight at the solution, and the network is silent. In the other ten the largest error at the spikes between the times 7 and 14 lies between 1.0α and 2.2α for all four spike sizes.

`sim/track.py` compares the network with the flow z for 6 random problems with 2 or 3 variables, 4 to 6 neurons and inputs b(t) and h(t) made of sine waves, with time steps of 0.0005 up to the time 8. For the spike sizes 0.2, 0.1, 0.05 and 0.025 the largest distance lies between 1.2α and 2.4α. Both start at the same point, and the lag behind a moving solution is not tested.

## Scope

- The number M is not explicit. It can be large if constraints are nearly opposed: for two constraints with the directions (1, δ) and (−1, δ) the error can be of order α/δ.
- The condition α < 2s/g² only serves to exclude endlessly many spikes in bounded time. The bound holds whenever the network is well defined.
- The spike of neuron i acts along G_i, and spikes act at once. Delays, noise and other directions of the spikes are not covered.
- The quadratic part of the objective is (λ/2)‖y‖². In Theorem 2 the offsets h may not jump. If they jump finitely often in bounded time, the bounds hold from each jump until the next one, with the time since the jump in place of t and with a new feasible start of z, for example the new solution.

## References

[1] A. Mancoo, S. W. Keemink, C. K. Machens. Understanding spiking networks through convex optimization. NeurIPS 2020

[2] H. D. Block, S. A. Levin. On the boundedness of an iterative procedure for solving a system of linear inequalities. Proceedings of the American Mathematical Society 26, 1970

[3] snn_opt, a spiking neural network solver for constrained convex optimization. Documentation, docs/theory.md, Sections 2.3 to 2.5. https://github.com/ahkhan03/SNN_opt

[4] J. J. Moreau. Evolution problem associated with a moving convex set in a Hilbert space. Journal of Differential Equations 26, 1977

[5] H. Oh, Y. Lee. Spiking neural networks incrementally track firing-rate networks. arXiv:2611.27322, 2026, Theorem 2.2 and Corollary 2.4

Related: the firing rates of such networks are predicted with quadratic programs in D. G. T. Barrett, S. Denève, C. K. Machens. Firing rate predictions in optimal balanced networks. NeurIPS 2013. For a network that computes with populations of neurons, a bound in the number of neurons is given in arXiv:2612.06517. Gradient flow with projection spikes is used for portfolio problems in A. H. Khan, M. A. Mirza, S. Li. Portfolio optimization: a neurodynamic approach based on spiking neural networks. Biomimetics 10(12), 808, 2025.

## Use of AI

The results, proofs and tests were produced with Claude Opus 5.6.
