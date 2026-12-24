# ℓ1 minimization with spiking neurons in time 1/ε

24 December 2026

If the strength of a single spike is chosen proportional to the target error ε, a network of integrate-and-fire neurons finds an ε-approximate solution of min ‖x‖₁ subject to Ax = b in time proportional to 1/ε, for every matrix A of full row rank. Time is the time of the network itself, which runs continuously. The previous best bound for the same network grows like 1/ε², for a spike strength that does not depend on ε and under a condition on A [1]. Finding the best possible dependencies was posed as an open problem in [1]. For a fixed spike strength below a limit that depends on A, b and the threshold, both the time and the number of spikes are of order 1/ε.

A vector x is ε-approximate if ‖Ax − b‖₂ ≤ ε‖b‖₂ and ‖x‖₁ ≤ (1 + ε) OPT, where OPT is the smallest ℓ1 norm of a solution [1, Definition 2].

| | Previous best bound | Here |
|---|---|---|
| Time until x(t) is ε-approximate | Ω(m²n‖b‖²/(ε² λ_min OPT)) is enough, with threshold 1, rows of length 1, a niceness condition γ(A) > 0, λ_min the smallest nonzero eigenvalue of AᵀA, and a spike strength of at most a polynomial in γ(A)/(nλ_max) [1, Theorem 5] | η√n/(σε‖b‖) is enough for 0 < ε ≤ 1 and every A of full row rank, with spike strength εη/L (Theorem 1) |
| The same in discrete time steps | expected in [1] for a step length independent of ε, not proved | the same time with spike strength εη/(2L) and steps of length εη/(a‖b‖), so a√n/(σε²) steps up to rounding (Theorem 1) |
| Error ‖Ax(t) − b‖ | O(1/t), constant not stated, for columns of length 1 and spike strength equal to the threshold [2, Theorem 2] | η√n/(σt), attained for A = I and b with equal entries up to a lower-order term (Theorems 1 and 2) |
| ‖x(t)‖₁ for a small fixed spike strength | O(1/√t) distance to OPT, under the conditions of the first row and a spike strength that depends on A (implied by [1]) | O(1/t) distance to OPT for every A of full row rank, for a spike strength below a limit that depends on A, b and η (Theorem 3) |
| ‖x(t)‖₁ for a spike strength equal to the threshold | sparse solutions seen in simulations [2] | at most 2 OPT for columns of length 1 and spikes one after the other, and in an example with 4 neurons it converges to (56/43) OPT (Theorem 1, Example) |

To our knowledge the bounds on ‖x(t)‖₁ and the time 1/ε are new. The 1/t decay of the error ‖Ax(t) − b‖ is known from [2]. For the related non-negative least squares problem with an ℓ1 term, [3] derives an equation for the firing rates in the long run, under the conditions that the rates have a limit and that the potentials of active neurons stay bounded, and observes an error of about 1/t in simulations.

## Model

A is a real m × n matrix of rank m with columns A_i, b ≠ 0, and σ, λ_max are the smallest singular value of A and the largest eigenvalue of AᵀA. Neuron i has the constant input current A_iᵀb. Spikes have a sign, which stands for a pair of neurons. If k(t) counts the spikes of each neuron with their signs, the potentials are

 u(t) = Aᵀy(t), y(t) = bt − αAk(t).

A neuron spikes with sign s when s·u_i is about to exceed the threshold η. If several neurons can spike at one moment, they do so one after the other in any order, or in rounds in which all of them spike at once. This goes on until |u_i| ≤ η for all i, and all quantities are read after that. The output is the scaled firing rate x(t) = αk(t)/t. The bound of [1] is read with this scaling, for which Ax(t) tends to b.

Let a be the largest ‖A_i‖. Let L = a² if the neurons spike one after the other and L = λ_max if they spike in rounds. The spike strength satisfies 0 < α < 2η/L.

The dual problem is max bᵀv subject to |A_iᵀv| ≤ 1 for all i. Its value is OPT, and v* denotes a solution. The set V of all solutions is bounded, since A has rank m.

## Results

**Theorem 1.** *For all t > 0:*

1. *‖Ax(t) − b‖ ≤ η√n/(σt),*
2. *‖x(t)‖₁ ≤ OPT/(1 − αL/(2η)), and the same bound holds for α/t times the number of all spikes,*
3. *‖x(t)‖₁ ≥ OPT − ‖v\*‖η√n/(σt).*

*For 0 < ε ≤ 1 and α = εη/L the output is ε-approximate at all times t ≥ η√n/(σε‖b‖).*

*Time steps: let the input arrive in portions bh, each followed by spikes, one after the other or in rounds, until |u_i| ≤ η for all i. Then 1 and 3 hold at the end of every step, and OPT in 2 is replaced by OPT + h‖b‖²/(2η). With α = εη/(2L) and h = εη/(a‖b‖) the output is ε-approximate at the end of every step from the same time on.*

**Theorem 2.** *Let A be the n × n identity matrix, b = ‖b‖n^{−1/2}(1, ..., 1) and 0 < ε < 1. If ‖Ax(t) − b‖ ≤ ε‖b‖ for all t > T, then T ≥ η√n/(ε‖b‖) − α√n/‖b‖.*

**Theorem 3.** *There is α₀ > 0, depending on A, b and η, such that for every fixed α < α₀ there is a constant C with |‖x(t)‖₁ − OPT| ≤ C/t for all large t. The same holds for α/t times the number of all spikes. So the output is ε-approximate after a time O(1/ε) and O(1/ε) spikes, with constants that depend on A, b, η and α.*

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

**Theorem 3.** The proof first shows that y stays close to the set ηV, and then that only finitely many spikes have the wrong sign or come from the wrong neurons.

*Notation.* There is a c > 0 such that OPT − bᵀv ≥ c·dist(v, V) for all feasible v: the feasible set is a polytope and OPT − bᵀv − c·dist(v, V) is concave in v, so it is enough to choose c such that the inequality holds at the finitely many vertices. At vertices in V both sides are 0, and at all others OPT − bᵀv > 0. Let M be the largest η‖v‖ for v in V, p the point of ηV closest to y, d = ‖y − p‖, θ = αL/(2η − αL) and F = d²/2 + θ‖y‖²/2.

*F at spikes.* If a set S spikes with signs s_i, then d²/2 grows by at most −αΣ s_i A_iᵀ(y − p) + α²‖Σ s_i A_i‖²/2 ≤ |S|α²L/2, since s_i u_i ≥ η ≥ s_i A_iᵀp. As in Theorem 1, ‖y‖²/2 changes by at most −|S|α(2η − αL)/2. So F does not increase.

*F between spikes.* y/η is feasible for the dual problem and bᵀp = η OPT, so the derivative of d²/2 is bᵀ(y − p) = bᵀy − η OPT ≤ −cd. The derivative of ‖y‖²/2 is at most η OPT. Let ρ = 2θη OPT/c. As long as d ≥ ρ, the derivative of F is at most −θη OPT. Since F(0) ≤ M²/2, there is a time T₀ ≤ M²/(2θη OPT) with d ≤ ρ. After that F is at most ρ²/2 + θ(M + ρ)²/2, so

 d ≤ d₁ := (ρ² + θ(M + ρ)²)^{1/2} at all times after T₀, also between the spikes of one moment.

For α → 0 the numbers θ, ρ and d₁ go to 0.

*Tight pairs.* Let v₀ be a point in the relative interior of V. Call a pair (i, s) with s = ±1 tight if s A_iᵀv₀ = 1. Then s A_iᵀv = 1 for all v in V, since a linear function on V with its maximum at v₀ is constant. Let W be the linear space spanned by all differences of points of V. It is orthogonal to b and to A_i for every tight pair (i, s). Let g > 0 be the smallest value of 1 − s A_iᵀv₀ over all pairs that are not tight.

*Pairs that are not tight spike only finitely often.* Let P be the orthogonal projection onto W and G = ‖P(y − ηv₀)‖²/2. The input and the spikes of tight pairs do not change G. Suppose that a pair (i, s) that is not tight spikes after T₀. Then s A_iᵀ(y − ηv₀) ≥ η − η(1 − g) = ηg. Since p − ηv₀ lies in W, the part of y − ηv₀ orthogonal to W has at most the length d ≤ d₁. Hence s A_iᵀP(y − ηv₀) ≥ ηg − a·d₁. If N of the pairs that spike at once are not tight, G changes by at most −Nα(ηg − a·d₁ − αL/2). Choose α₀ such that a·d₁ + αL/2 ≤ ηg/2 for all α < α₀. Then each such spike costs at least αηg/2, and G ≤ (d₁ + 2M)²/2 at the time T₀. So there are at most N₁ = (d₁ + 2M)²/(αηg) of them after T₀.

*Conclusion.* Multiplying bt = y + αAk(t) by v₀ gives OPT t = v₀ᵀy + αv₀ᵀAk(t). Each spike of a tight pair adds exactly 1 to v₀ᵀAk(t), and every other spike changes it by at most 1. A neuron is tight for at most one sign. With q the number of spikes up to T₀ plus N₁, both α‖k(t)‖₁ and α times the number of all spikes differ from OPT t by at most ‖v₀‖η√n/σ + 2αq, which does not depend on t. ∎

**Example.** `sim/example.py` follows the network in rational arithmetic until a state repeats and checks the primal and the dual solution. Before every spike exactly one neuron has a potential of size at least 1, so the order of spikes plays no role.

## Simulations

`sim/check.py` follows all spikes for random matrices and confirms parts 1, 2 and 3 of Theorem 1 in continuous time (30 problems with columns of length 1, α = 0.5 and 0.1, spikes one after the other, at six times between 1 and 300), and the ε-approximate output in time steps (30 problems, ε = 0.2, spikes in rounds).

`sim/fixed.py` keeps α fixed, with η = 1 and 8 × 20 matrices with columns of length 1. It measures the largest distance |‖x(t)‖₁/OPT − 1| for t between 5000 and 10000, in 15 problems for each α and each kind of b.

| b | Dual solution | α | Problems | Distance above 0.2 % | Largest distance |
|---|---|---|---|---|---|
| random | unique | 0.5 | 15 | 8 | 0.77 % |
| random | unique | 0.1 | 15 | 0 | 0.15 % |
| from an x with 3 nonzero entries | unique | 0.5 | 7 | 4 | 9.0 % |
| from an x with 3 nonzero entries | unique | 0.1 | 5 | 0 | 0.07 % |
| from an x with 3 nonzero entries | several | 0.5 | 8 | 0 | 0.03 % |
| from an x with 3 nonzero entries | several | 0.1 | 10 | 0 | 0.08 % |

So α = 0.5 is too large for several of these problems.

`sim/several.py` tests the step of the proof that deals with several dual solutions: 15 problems whose solution x has 3 nonzero entries and is optimal, with g ≥ 0.02, with α = 0.5, 0.1 and 0.02. Tight pairs never change P(y − ηv₀). The spikes of all other pairs stop before t = 34, and in the second half of the time (up to t = 4000, or 1000 for α = 0.02) the number |αK(t)/OPT − t| is at most 3.1, where K(t) counts all spikes.

## Scope

- In Theorem 1 the spike strength depends on ε, and in [1] it does not. The number of spikes until the stated time is still of order 1/ε² in Theorem 1: at most (1 + ε) L OPT √n/(σε²‖b‖), up to rounding. Theorem 3 gives order 1/ε, with a constant that depends on the problem.
- The comparison with [1] is about the growth in ε and the condition on A. The bounds depend on b in different ways.
- In Theorem 1 the gain is in the time of the network. Its version in time steps still takes of order 1/ε² steps, since the step length is proportional to ε.
- In [1] the limit for the spike strength depends only on A and η. In Theorem 3 it also depends on b.
- Theorem 2 is about this network, not about other methods.
- The limit α₀ in Theorem 3 depends on A, b and η. The proof gives a sufficient value in terms of the constants c and g, which can be very small: for A = (1, 1 − δ), b = 1 and η = 1 it is about δ²/2, so about 2·10⁻⁷ for δ = 6.3·10⁻⁴. In this example every α < 2 works, since neuron 2 never spikes.
- Theorem 3 is proved for continuous time, not for time steps. The constant C can be very large: the bound from the proof grows like 1/α for α → 0.
- Neurons have no leak, and spikes act without delay.

## References

[1] C.-N. Chou, K.-M. Chung, C.-J. Lu. On the algorithmic power of spiking neural networks. ITCS 2019. arXiv:1803.10375

[2] T. Hu, A. Genkin, D. B. Chklovskii. A network of spiking neurons for computing sparse representations in an energy-efficient way. Neural Computation 24(11), 2012. arXiv:1210.1530

[3] R. Moreno-Bote, J. Drugowitsch. Causal inference and explaining away in a spiking network. Scientific Reports 5, 17531, 2015. doi:10.1038/srep17531

## Use of AI

The results, proofs and simulations were produced with Claude Opus 5.6.
