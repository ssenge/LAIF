# How much inhibitory input keeps an excitatory network from blowing up?

28 December 2026

In a large network of noisy integrate-and-fire neurons that excite each other, the firing rate can become infinite in finite time: many neurons fire at the same moment. This page asks which external input, fixed in advance, prevents this, and how strong it has to be.

## Model

The density p(t, v) of the membrane potential v < 1 and the firing rate N(t) satisfy

∂_t p + ∂_v[(h(t) − v + bN(t)) p] = a ∂_vv p + N(t) δ_0, p(t, 1) = 0, N(t) = −a ∂_v p(t, 1−).

A neuron fires when its potential reaches 1 and is then reset to 0. The noise strength is a > 0, and b > 0 is the strength of the excitatory coupling. The external input is h(t); negative values are inhibitory. Blow-up means that N becomes unbounded in finite time. The input is bounded and piecewise continuous; it may depend on the initial density but does not react to the activity. "Every initial density" means every continuous probability density with p(0, 1) = 0 that is continuously differentiable on (−∞, 0] and on [0, 1] and tends to 0 with its derivative at −∞.

Known for constant h: for every b > 0 the solution blows up if the initial density is concentrated near the threshold [3]. If b is large enough, no fast-decaying solution is global [4]. In the form quoted in [2, Theorem 1.13] this holds for b ≥ 1 if h ≥ 1, and for b above a critical value if h < 1; no number is given there for this critical value. If no stationary state exists, every solution is expected to blow up [5]. For 0 < b < 1 and h ≤ 1 − b the solution is global if b ∫_v^1 p(0, w) dw ≤ 1 − v for 0 < v < 1 [1]. In [6], suppressing blow-up by shaping the external input is named as a direction for such models.

## Results

**1. A condition under which nothing helps (Theorem 1).** Let b > 1 and

∫_0^1 exp( (v + K)_+² / (2a) ) dv < b.

Then every solution blows up under every input that satisfies h(t) ≥ −K from some time on. An early inhibitory pulse of any strength does not change this. For h = 0 the condition reads b > ∫_0^1 e^{v²/2a} dv.

**2. A level that works for every initial density (Theorem 2).** Let K_stat be the least K for which the network with constant input −K has a stationary state (for b > 1), and let K > K_stat, K ≥ 0. For every initial density with finite first moment there is an input for a first phase after which the constant input −K keeps the solution global for ever, and the solution converges to a stationary state. The level K does not depend on the initial density. The first phase does.

**3. The size of this level (Theorem 3).** Call K the permanent level if the input equals −K from some time on. Let K_perm be the infimum of the permanent levels that are enough for every initial density with finite first moment, each after a suitable first phase of its own. For b > ∫_0^1 e^{v²/2a} dv it lies between the solution K_L of the equation "integral in 1 = b" and K_stat. For fixed a and b → ∞ the two bounds meet, and

K_perm = √(2a log b) − 1 + o(1).

So the inhibition that is needed in the long run grows only like the square root of log b. Values for a = 1:

| b | K_L | K_stat | √(2a log b) − 1 |
|---|---|---|---|
| 3 | 0.896 | 1.280 | 0.482 |
| 10² | 2.406 | 2.796 | 2.035 |
| 10⁴ | 3.628 | 3.981 | 3.292 |
| 10⁸ | 5.364 | 5.669 | 5.070 |
| 10¹⁶ | 7.833 | 8.089 | 7.584 |

**4. Constant inhibition from the start (Theorems 5 and 6).** For every b > 0 and every initial density, h(t) ≤ −K for all t gives a global solution with an explicit bound on N if K is large enough. The level needed is at most about abΛ for large Λ, where Λ measures the steepness of the initial density at the threshold, and this is sharp for a family of initial densities with Λ → ∞. So without a first phase no level works for all initial densities.

**5. Short pulses for moderate coupling, 0 < b < 1 (Theorems 8 and 9).** For every initial density and every final input h_0 ≤ 1 − b, a strong enough inhibitory pulse, as short as we like, followed by h_0 gives a global solution that converges to the stationary state (for finite first moment). This follows from the theorem of [1] and an estimate during the pulse. For pulses that are strong and short enough, depending on the initial density, the impulse (strength times duration) b is always enough. An impulse below b/e is not enough for all initial densities if a > b(1 − h_0)/e, however strong and short the pulse is.

**6. Input to a part of the network (Proposition 10).** If a fixed fraction of the neurons keeps a constant input, there are initial densities that blow up whatever the other neurons receive.

## Idea

For 1, a weight function f ≥ 1 is chosen such that noise, leak and the input −K together increase the weighted mean potential at a positive rate. A spike raises the potential of all neurons by b in the mean, weighted at least with 1, and the reset costs the integral of f over (0, 1). If this cost is less than b, every spike increases the weighted mean as well, but this mean is bounded from above.

For 2, the first phase uses an input that cancels the coupling, so the network behaves like a linear one and approaches its stationary density, whose firing rate is below a chosen reference rate. After the switch to −K, a comparison argument with the relaxed flux integral of [1] shows that the firing rate stays below a decreasing reference rate.

## Scope

- Classical solutions of the mean-field equation without synaptic delay and without refractory period. Finite networks and weak solutions are not covered.
- The first phase in 2 needs knowledge of the initial density and of a and b. It is a construction for the proof: if the initial density is steep at the threshold, small errors in this input led to blow-up in simulations. An input that cancels the coupling for ever would prevent blow-up for every b; the point of 2 and 3 is the constant level that is enough afterwards.
- Whether K_perm equals K_stat for finite b is open. In simulations a level 0.05 below K_stat led to blow-up in all tested cases, with the first phase of the proof. If K_stat < 0, only K ≥ 0 is covered in 2.
- The limit in 3 is not uniform in a.
- The theorem of [4] is used in the form stated in [2]; other statements of [4] are not covered by this comparison. Its case b = 1, h ≥ 1 is not covered by result 1, which needs b > 1.
- The proofs are written proofs; none of the statements is formalized in Lean.
- To our knowledge the results are new, apart from the parts credited above.

## Files

- [`proofs/PROOFS.md`](proofs/PROOFS.md): all statements with proofs.
- `sim/check.py`: `levels` computes the table; `weight` checks the weight function of Theorem 1 for nine parameter pairs; `switch` runs a finite-volume solver for four pairs (a, b) and three initial densities each: first phase, then K_stat + 0.05 (no blow-up up to t = 40, and N below the bound of the proof), K_stat − 0.05 after the same first phase, and K_L − 0.1 from the start (blow-up). The first phase is computed as the linear equation, and "blow-up" means N > 300 (N > 1000 in `errors`) or no convergence of the implicit step. For (a, b) = (0.1, 3) the level K_stat + 0.05 is negative and lies outside Theorem 2. `errors` adds a constant error to the input of the first phase for a = 1, b = 3 and two initial densities: with slope 4 at the threshold an error of 10⁻² causes no blow-up up to t = 0.5; with slope 8 an error of 10⁻³ leads to blow-up at t = 0.05, while the run without error follows the linear equation. The script needs numpy and scipy.

## References

1. X. Dou, Q. He, B. Perthame, D. Salort. Convergence to equilibrium in the nonlinear noisy leaky integrate-and-fire model: relaxed flux integrals. 2026. [arXiv:2612.25111](https://arxiv.org/abs/2612.25111)
2. J. A. Carrillo, P. Roux. Nonlinear partial differential equations in neuroscience: from modelling to mathematical theory. Mathematical Models and Methods in Applied Sciences, 2025. [arXiv:2501.06015](https://arxiv.org/abs/2501.06015)
3. M. J. Cáceres, J. A. Carrillo, B. Perthame. Analysis of nonlinear noisy integrate and fire neuron models: blow-up and steady states. Journal of Mathematical Neuroscience 1, 2011. [Paper](https://mathematical-neuroscience.springeropen.com/articles/10.1186/2190-8567-1-7)
4. P. Roux, D. Salort. Towards a further understanding of the dynamics in the excitatory NNLIF neuron model: blow-up and global existence. Kinetic and Related Models 14, 2021, 819-846. [doi:10.3934/krm.2021025](https://doi.org/10.3934/krm.2021025)
5. M. J. Cáceres, J. A. Cañizo, A. Ramos-Lora. On the asymptotic behavior of the NNLIF neuron model for general connectivity strength. Communications in Mathematical Physics, 2025. [arXiv:2401.13534](https://arxiv.org/abs/2401.13534)
6. C. Çetin, J. R. C. Piqueira, B. İzgi, A. Peker Dobie, S. Ahmetolan, M. Özkaya. Deterministic, stochastic, and mean-field PDE models in neuroscience. Frontiers in Computational Neuroscience, 2026. [doi:10.3389/fncom.2026.1762692](https://doi.org/10.3389/fncom.2026.1762692)
