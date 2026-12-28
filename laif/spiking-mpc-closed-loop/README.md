# How fast a spiking model predictive controller must compute

28 December 2026

In [1] a network of spiking neurons solves the optimization problem of model predictive control (MPC) while the plant is already moving. The plant is driven by the current state of the solver, not by the finished optimum. For a frozen plant state [1] proves that the solver converges, and it names a guarantee for the closed loop as future work. This page gives such a guarantee for regulation to a fixed target, with an explicit solver speed and an explicit error bound.

Previous results on this kind of loop:

- A matrix inequality that certifies the coupling of an MPC solver with a linear plant is in [2], for a solver with two added damping parameters. A version for sampled plants is in [7].
- That a sufficiently fast solver stabilizes the loop was shown in [3] and [4], and for sampled nonlinear plants in [8], without a value for the speed.
- An explicit sampling period that keeps the loop stable is in [9]. It covers solvers whose iteration is a contraction; the primal-dual solver of [1], which has multipliers for hard constraints, is not of this kind.
- An explicit time-scale bound for a stable linear plant and a regularized primal-dual controller is in [5]. That controller steers the plant to an optimal steady state and has no prediction horizon.
- For a spiking regulator without constraints, [6] gives a stability condition in terms of the decoding error.

Our contribution is an explicit speed for the solver of [1], an explicit bound with its decoding errors, and numbers for its two plants.

## Setting

- Plant: x' = Ax + B(EM + e_u), where EM is the input read from the current iterate M and |e_u| ≤ Δ_u.
- Optimization problem: minimize ½ MᵀHM + (Fx)ᵀM subject to CM ≤ b, with H positive definite and b > 0.
- Solver, equation (23) of [1] with M = D diag(S) w and D = H^(−1/2):

      M'   = −k_p H⁻¹(HM + Fx + Cᵀλ) + D diag(S) e_w
      λ_i' = [ k_i (CM − b)_i + e_i ]⁺,    k_i = k_d/ρ_i,

  where [·]⁺ keeps λ_i ≥ 0. The errors satisfy |e_w| ≤ Δ and |e_i| ≤ Δ; this is the error model (28) of [1].

Write F̂ = DF, B̂ = BED, and let A_K = A − B̂F̂ be the loop with the unconstrained MPC law.

## Results

**1. An explicit speed.** Let A_K be stable and let P solve A_KᵀP + PA_K = −I. If

    k_p > max(0, λ_max((F̂B̂ + B̂ᵀF̂ᵀ)/2)) + 2 |PB̂| |F̂A_K|,

then without errors the closed loop is exponentially stable on an explicit region {W < r}, for every k_d > 0. Inside this region constraints may become active for a while.

**2. An explicit error bound.** Let e_i be at most a fixed fraction of k_i b_i, and let the bound ω below be smaller than r. Then every solution that starts in {W < r} stays there, and |x|² ends up at most ω/λ_min(P). The number ω is explicit and of order (Δ + Δ_u)², so the final state error is proportional to the decoding error.

**3. No speed limit for some designs.** Let A be stable. If I + ½(Q(iω) + Q(iω)*) is positive definite for all real ω, with Q(s) = F̂(sI − A)⁻¹B̂, then the closed loop is globally asymptotically stable for all k_p, k_d > 0, also when constraints become active. Result 2 then holds from every initial state.

**4. A speed limit is needed in general.** For the two plants of [1] with the weights used there, near the target:

| | spring-mass-damper | 3-DOF hover |
|---|---|---|
| unstable exactly for | 0.0457 < k_p < 1.711 | 0 < k_p < 1.872 |
| speed from result 1 (weighted norm) | 88.5 | 100.8 |
| k_p used in [1] | 100 | 100 |
| certified at k_p = 100, k_d = 200 | yes | yes, by the matrix test |
| half axes of the certified region, cold start | 0.029 to 0.069 | 0.012 to 0.055 |
| largest Δ allowed by result 2 (Δ_u = 0) | 0.067 | 0.069 |

The matrix test is the inequality N > 0 in the proofs, of which result 1 is a simple special case.

Proofs, with all constants: [`proofs/PROOFS.md`](proofs/PROOFS.md).

## Checks

`python sim/check.py` (NumPy, SciPy, a few seconds) rebuilds the optimization problems of [1], evaluates the conditions above, and compares the derivative of the Lyapunov function, computed from the raw equations, with the proven bound at 3000 random states for each of three designs. It also checks result 1 on random plants and the ends of the instability intervals.

## Scope

- The target is a fixed state at which no constraint is active. Moving references are not covered.
- The certified region is small. The experiments in [1] start further away or follow moving references, so they are outside it.
- The certified speeds are sufficient. They lie well above the exact limits of 1.71 and 1.87.
- The error bound (28) is an assumption, as in [1]. Spikes and synapses are not modelled.
- The allowed Δ is small. Judging from Figure 4 of [1], 300 neurons per population do not reach it, so result 2 does not certify that network size. This is a limit of the bound and says nothing against the stability of the network.
- State constraints and constant offsets are treated in the proofs. The plant is updated in continuous time.
- The proofs are written proofs, not machine-checked.

## References

[1] G. Damberger, C. Eliasmith. Fully Spiking Model Predictive Control: Solving Constrained QPs with Primal-Dual Neural Dynamics. arXiv:2612.06517.

[2] K. Yoshida, M. Inoue, T. Hatanaka. Instant MPC for Linear Systems and Dissipativity-Based Stability Analysis. arXiv:1903.00680.

[3] M. M. Nicotra, D. Liao-McPherson, I. V. Kolmanovsky. Embedding Constrained Model Predictive Control in a Continuous-Time Dynamic Feedback. arXiv:1709.06499.

[4] T. Preuster, H. Gernandt, M. Schaller. Optimization-based control by interconnection of nonlinear port-Hamiltonian systems. arXiv:2602.06670.

[5] G. Bianchin, J. Cortés, J. I. Poveda, E. Dall'Anese. Time-Varying Optimization of LTI Systems via Projected Primal-Dual Gradient Flows. arXiv:2101.01799.

[6] G. Damberger, O. A. Garcia Alcantara, E. S. Espinoza, et al. Fully Spiking Linear Quadratic Regulator Control via a Neuromorphic Solver for the Continuous Algebraic Riccati Equation. 2026.

[7] R. Moriyasu, S. Kawaguchi, K. Kashima. Sampled-Data Primal-Dual Gradient Dynamics in Model Predictive Control. Automatica, 2025. arXiv:2401.05100.

[8] S. Di Gregorio, G. Carnevale, G. Notarstefano. Suboptimal and Reduced-Order MPC via Timescale Separation. arXiv:2606.24641.

[9] Y. Chen, F. Bullo, E. Dall'Anese. Sampled-data Systems: Stability, Contractivity and Single-iteration Suboptimal MPC. arXiv:2505.18336.

## Use of AI

The results, proofs and tests were produced with Claude Opus 5.6.
