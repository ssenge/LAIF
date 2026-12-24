# ℓ1 minimization with spiking neurons in time 1/ε

24 December 2026

If the strength of a single spike is chosen proportional to the target error ε, a network of integrate-and-fire neurons finds an ε-approximate solution of min ‖x‖₁ subject to Ax = b in time proportional to 1/ε, for every matrix A of full row rank. Time is the time of the network itself, which runs continuously. The previous best bound for the same network grows like 1/ε², for a spike strength that does not depend on ε and under a condition on A [1]. Finding the best possible dependencies was posed as an open problem in [1].

A vector x is ε-approximate if ‖Ax − b‖₂ ≤ ε‖b‖₂ and ‖x‖₁ ≤ (1 + ε) OPT, where OPT is the smallest ℓ1 norm of a solution [1, Definition 2].

| | Previous best bound | Here |
|---|---|---|
| Time until x(t) is ε-approximate | Ω(m²n‖b‖²/(ε² λ_min OPT)) is enough, with threshold 1, rows of length 1, a niceness condition γ(A) > 0 and a spike strength of at most a polynomial in γ(A)/(nλ_max) [1, Theorem 5] | η√n/(σε‖b‖) is enough for 0 < ε ≤ 1 and every A of full row rank, with spike strength εη/L (Theorem 1) |
| The same in discrete time steps | expected in [1] for a step length independent of ε, not proved | the same time with steps of length εη/(a‖b‖), so a√n/(σε²) steps up to rounding (Theorem 1) |
| Error ‖Ax(t) − b‖ | O(1/t), constant not stated, for columns of length 1 and spike strength equal to the threshold [2, Theorem 2] | η√n/(σt), attained for A = I up to a lower-order term (Theorems 1 and 2) |
| ‖x(t)‖₁ for a small fixed spike strength | O(1/√t) distance to OPT, under the conditions of the first row and a spike strength that depends on A (implied by [1]) | O(1/t) distance to OPT if the dual solution is unique, for a spike strength that depends on A, b and η (Theorem 3) |
| ‖x(t)‖₁ for a spike strength equal to the threshold | sparse solutions seen in simulations [2] | at most 2 OPT for columns of length 1, and in an example with 4 neurons it converges to (56/43) OPT (Theorem 1, Example) |

To our knowledge the bounds on ‖x(t)‖₁ and the time 1/ε are new. The 1/t decay of the error ‖Ax(t) − b‖ is known from [2].

## Model

A is a real m × n matrix of rank m with columns A_i, b ≠ 0, and σ, λ_max are the smallest singular value of A and the largest eigenvalue of AᵀA. Neuron i has the constant input current A_iᵀb. Spikes have a sign, which stands for a pair of neurons. If k(t) counts the spikes of each neuron with their signs, the potentials are

 u(t) = Aᵀy(t), y(t) = bt − αAk(t).

A neuron spikes with sign s when s·u_i is about to exceed the threshold η. If several neurons can spike at one moment, they do so one after the other in any order, or in rounds in which all of them spike at once. This goes on until |u_i| ≤ η for all i, and all quantities are read after that. The output is the scaled firing rate x(t) = αk(t)/t. The bound of [1] is read with this scaling, for which Ax(t) tends to b.

Let a be the largest ‖A_i‖. Let L = a² if the neurons spike one after the other and L = λ_max if they spike in rounds. The spike strength satisfies 0 < α < 2η/L.

The dual problem is max bᵀv subject to |A_iᵀv| ≤ 1 for all i. Its value is OPT, and v* denotes a solution.

## Results

**Theorem 1.** *For all t > 0:*

1. *‖Ax(t) − b‖ ≤ η√n/(σt),*
2. *‖x(t)‖₁ ≤ OPT/(1 − αL/(2η)), and the same bound holds for α/t times the number of all spikes,*
3. *‖x(t)‖₁ ≥ OPT − ‖v\*‖η√n/(σt).*

*For 0 < ε ≤ 1 and α = εη/L the output is ε-approximate at all times t ≥ η√n/(σε‖b‖).*

*Time steps: let the input arrive in portions bh, each followed by spikes, one after the other or in rounds, until |u_i| ≤ η for all i. Then 1 and 3 hold at the end of every step, and OPT in 2 is replaced by OPT + h‖b‖²/(2η). With α = εη/(2L) and h = εη/(a‖b‖) the output is ε-approximate at the end of every step from the same time on.*

**Theorem 2.** *Let A be the n × n identity matrix, b = ‖b‖n^{−1/2}(1, ..., 1) and 0 < ε < 1. If ‖Ax(t) − b‖ ≤ ε‖b‖ for all t > T, then T ≥ η√n/(ε‖b‖) − α√n/‖b‖.*

**Theorem 3.** *Let the dual solution v\* be unique. There is α₀ > 0, depending on A, b and η, such that for every fixed α < α₀ there is a constant C with |‖x(t)‖₁ − OPT| ≤ C/t for all large t. So the output is ε-approximate after a time O(1/ε) and O(1/ε) spikes, with constants that depend on A, b, η and α.*

**Example.** Let α = η = 1, let the columns of A be (3, 2, −6)/7, (−6, −2, 3)/7, (−2, −2, −1)/3, (2, 3, 6)/7, which have length 1, and b = (−1/56, −3/28, −9/56). From a certain time on the network repeats the same state with period 8, and in each period neurons 1 and 2 spike once and neuron 4 twice, all with negative sign. So ‖x(t)‖₁ converges to 4/8 = 1/2. But OPT = 43/112, with the solution (0, −33, 45, −8)/224 and the dual solution (5/2, −4, 0). The network ends 30 % above the optimum, so a spike strength equal to the threshold is too large in general.

Status: Proof.paper, with simulations and an exact computation of the example. Not formalized in Lean.

## Proofs

**Theorem 1.** After the spikes of each moment |u_i| ≤ η for all i.

*Part 1.* σ‖y‖ ≤ ‖Aᵀy‖ ≤ η√n, and Ax − b = −y/t.

*Part 2.* Let E = ‖y‖²/2 and let x* be a solution with ‖x*‖₁ = OPT. Between spikes dE/dt = bᵀy = x*ᵀ(Aᵀy) ≤ η OPT. If the neurons in a set S spike at once with signs s_i, then E changes by −αΣ s_i u_i + α²‖Σ s_i A_i‖²/2 ≤ −|S|(αη − α²L/2), since s_i u_i ≥ η. So only finitely many spikes fall into a bounded time. With K(t) the number of all spikes, 0 ≤ E(t) ≤ η OPT t − K(t)(αη − α²L/2). This is part 2, since ‖x(t)‖₁ ≤ αK(t)/t.

*Part 3.* ‖x‖₁ ≥ v*ᵀAx = v*ᵀb − v*ᵀy/t = OPT − v*ᵀy/t, and ‖y‖ ≤ η√n/σ.

For α = εη/L part 2 gives ‖x(t)‖₁ ≤ OPT/(1 − ε/2) ≤ (1 + ε) OPT, since ε ≤ 1.

*Time steps.* The input of one step raises E by h bᵀy + h²‖b‖²/2 ≤ hη OPT + h²‖b‖²/2, where y is the state at the end of the step before. The rest is unchanged. From ‖b‖ = ‖Ax*‖ ≤ a OPT it follows that h‖b‖²/(2η) = ε‖b‖/(2a) ≤ ε OPT/2 for the stated h, and (1 + ε/2)/(1 − ε/4) ≤ 1 + ε for ε ≤ 1. ∎

**Theorem 2.** All neurons receive the same current ‖b‖n^{−1/2} and have the same potential. Their j-th spikes come at the time t_j = (η + (j − 1)α)√n/‖b‖. Just before, y = η(1, ..., 1), so ‖Ax − b‖ is arbitrarily close to η√n/t_j. If T is smaller than the stated bound, the interval from max(T, 0) to η√n/(ε‖b‖) is longer than the distance α√n/‖b‖ of two such times, or T < t_1. As t_1 < η√n/(ε‖b‖), there is a j with T < t_j < η√n/(ε‖b‖), and the error before t_j is larger than ε‖b‖. ∎

**Theorem 3.** Let g > 0 be the smallest value of 1 − s A_iᵀv* over all pairs (i, s) with s = ±1 and s A_iᵀv* < 1. A linear program with a unique solution has a c > 0 with OPT − bᵀv ≥ c‖v − v*‖ for all feasible v. Let d = ‖y − ηv*‖, E = ‖y‖²/2, θ = αL/(2η − αL) and F = d²/2 + θE.

*Spikes.* If a set S spikes with signs s_i, then d²/2 changes by −αΣ(s_i u_i − η s_i A_iᵀv*) + α²‖Σ s_i A_i‖²/2 ≤ |S|α²L/2, since s_i u_i ≥ η ≥ η s_i A_iᵀv*. E changes by at most −|S|α(2η − αL)/2. So F does not increase.

*Between spikes* y/η is feasible for the dual problem, so the derivative of d²/2 is bᵀy − η OPT ≤ −cd, and dE/dt ≤ η OPT. Let ρ = 2θη OPT/c. As long as d ≥ ρ, the derivative of F is at most −θη OPT.

So d < ρ holds at some time T₀ ≤ M²/(2θη OPT), where M = η‖v*‖ and F(0) = M²/2. After that F is at most its maximum over d ≤ ρ, which is at most ρ²/2 + θ(M + ρ)²/2. With ‖y‖ ≥ max(M − d, 0) this gives d² − ρ² ≤ θ(d + ρ)(2M + ρ) if d > ρ. Hence d ≤ d₀ := ρ + θ(2M + ρ) at all times after T₀, also between the spikes of one moment. For α → 0 both θ and ρ go to 0, so there is an α₀ such that a·d₀ < ηg for all α < α₀.

If s A_iᵀv* < 1, then after T₀ we have s u_i ≤ η(1 − g) + a·d₀ < η, so neuron i does not spike with sign s. Hence all spikes after T₀ satisfy s A_iᵀv* = 1. No neuron spikes with both signs after T₀, and with k' = k(t) − k(T₀) we get v*ᵀAk' = ‖k'‖₁. Multiplying bt = y + αAk(t) by v* gives

 OPT t = v*ᵀy + α v*ᵀAk(T₀) + α‖k'‖₁.

So |α‖k(t)‖₁ − OPT t| ≤ ‖v*‖η√n/σ + 2α‖k(T₀)‖₁, which does not depend on t. ∎

**Example.** `sim/example.py` follows the network in rational arithmetic until a state repeats and checks the primal and the dual solution. Before every spike exactly one neuron has a potential of size at least 1, so the order of spikes plays no role.

## Simulations

`sim/check.py` follows all spikes for random matrices and confirms the bounds of Theorem 1, in continuous time (30 problems, α = 0.5 and 0.1) and in time steps (ε = 0.2).

`sim/fixed.py` keeps α fixed, with η = 1 and 8 × 20 matrices with columns of length 1. It measures the largest distance |‖x(t)‖₁/OPT − 1| for t between 5000 and 10000, in 15 problems for each α and each kind of b.

| b | Dual solution | α | Problems | Distance above 0.2 % | Largest distance |
|---|---|---|---|---|---|
| random | unique | 0.5 | 15 | 8 | 0.77 % |
| random | unique | 0.1 | 15 | 0 | 0.15 % |
| from an x with 3 nonzero entries | unique | 0.5 | 7 | 4 | 9.0 % |
| from an x with 3 nonzero entries | unique | 0.1 | 5 | 0 | 0.07 % |
| from an x with 3 nonzero entries | several | 0.5 | 8 | 0 | 0.03 % |
| from an x with 3 nonzero entries | several | 0.1 | 10 | 0 | 0.08 % |

So α = 0.5 is too large for several of these problems, even with a unique dual solution. The cases with several dual solutions are outside Theorem 3.

## Scope

- In Theorem 1 the spike strength depends on ε, and in [1] it does not. The number of spikes until the stated time is still of order 1/ε² in Theorem 1: at most (1 + ε) L OPT √n/(σε²‖b‖), up to rounding. Only Theorem 3 gives order 1/ε.
- The comparison with [1] is about the growth in ε and the condition on A. The bounds depend on b in different ways.
- The gain is in the time of the network. A simulation in time steps still needs of order 1/ε² steps, since the step length in Theorem 1 is proportional to ε.
- Theorem 3 does not replace the result of [1]: the conditions differ, and neither contains the other in general.
- Theorem 2 is about this network, not about other methods.
- Theorem 3 needs a unique dual solution. This fails if the solution x has fewer than m nonzero entries and is the only one, which is the usual case in sparse recovery. There Theorem 1 applies.
- Neurons have no leak, and spikes act without delay.

## References

[1] C.-N. Chou, K.-M. Chung, C.-J. Lu. On the algorithmic power of spiking neural networks. ITCS 2019. arXiv:1803.10375

[2] T. Hu, A. Genkin, D. B. Chklovskii. A network of spiking neurons for computing sparse representations in an energy-efficient way. Neural Computation 24(11), 2012. arXiv:1210.1530

## Use of AI

The results, proofs and simulations were produced with Claude Opus 5.6.
