# How fast is alternating gradient descent-ascent?

For equal constants the exponent was anticipated numerically: a computer-aided fit gave k^{1.26}, without a proof [2]. New here are the proof of k^{5/4}, its validity for all
condition numbers, the separate dependence on k_x, k_y and k_xy, and a lower bound which shows that the exponent is exact if k_x = k_y <= k_xy.

## Problem
We look for the saddle point of a smooth function f(x,y) that is strongly convex in x and strongly concave in y. Alternating gradient descent-ascent (Alt-GDA) takes a gradient
step in x and then a gradient step in y that already uses the new x, with constant step sizes. How many steps are needed for accuracy eps?
Condition numbers: k_x = L_x/mu_x, k_y = L_y/mu_y, and k_xy = L_xy/sqrt(mu_x mu_y) for the coupling. If all constants are equal, there is one condition number k.

## Previous best
- Simultaneous steps need order k_x + k_y + k_xy^2, and this is optimal for that method [1, Corollary 3.2 and Theorem 3.3].
- Alt-GDA: order k_x + k_y + k_xy (sqrt k_x + sqrt k_y) steps suffice, so k^{3/2} for equal constants [1, Corollary 4.2].
- Conjecture 8.1 of [1]: some non-quadratic function needs k_x + k_y + k_xy (k_x+k_y)^p steps for every constant step size, for a p between 0 and 1/2.
- Numerical estimates without proof: exponent 1.385 [1, Appendix H] and exponent 1.26 [2, Section 5.1].
- Order k is known near the solution [3], and for alternating steps with negative momentum, which is a different method [4, Theorem 3.2].

## Result
- Upper bound: k_x + k_y + k_xy (k_x+k_y)^{1/4} steps suffice, up to a constant and the factor log(1/eps), with the error
  measured as mu_x|x|^2 + mu_y|y|^2. For |x|^2 + |y|^2, log(1/eps) becomes log(1/eps) + log(max(mu_x,mu_y)/min(mu_x,mu_y)). For equal constants this is k^{5/4}.
- Lower bound: for given constants with k_x, k_y >= 4 and k_xy > 0 there is one infinitely differentiable, non-quadratic function on which every choice of constant steps needs at least order
  k_x + k_y + k_xy min(k_x,k_y,k_xy)^{1/4} steps, times log(1/eps). With one start for all steps, this is a statement for eps -> 0 with fixed constants: the constant inside the logarithm is not
  controlled in k. If the start may depend on the steps, the error is at least (1/2)(1-r*)^n times the starting error after n steps, where 1/r* has the order above.
- Together: if 4 <= k_x = k_y <= k_xy, the exponent 1/4 is exact. This includes equal constants, where the exact order is k^{5/4} log(1/eps). In this range Conjecture 8.1 of [1]
  holds for every p up to 1/4 (with a function that may depend on p) and for no larger p. For other ranges the conjecture is not settled.
- For equal constants, k >= 1296 and any two steps between 12/(L k^{1/4}) and 2/L, there is a function in the class, depending on the steps, for which Alt-GDA has a periodic orbit that attracts
  nearby starts, although the function has a unique saddle point.

## Proof
The complete proof is in PROOF.md: upper bound in sections 1 to 8, lower bound in sections 10 to 14.
Upper bound: a potential function made of distances, one function value and a mixed second difference of f. The error terms of two consecutive steps cancel, and what is
left is of fourth order in the step size.
Lower bound: a smooth convex-concave function is built from prescribed values and gradients at finitely many points, chosen so that Alt-GDA runs around a regular polygon.
This is possible as soon as mu is below a constant times s^4 L^5, for equal constants and step size s <= 2/L. The orbit is stable, so it survives small changes of the step sizes, and finitely many
such functions, together with a few quadratic ones for the remaining steps, cover all steps. Cycles of this kind are known for the heavy-ball method [5], and periodic orbits also for
two-block ADMM [6].
Checks of the upper bound: sim/check_identity.py (exact arithmetic) and sim/check_traj.py (floating point), both passed. Checks of the lower bound:
sim/cond8.py (exact and interval arithmetic), sim/cycle.py and sim/cases.py (floating point), all passed.

## Scope and limits
- If k_x and k_y are of different order, the upper bound has their maximum and the lower bound their minimum. This gap is open.
- If k_xy is smaller than k_x and k_y, the bounds can also differ.
- For equal constants the lower bound exceeds the one from quadratic functions only for k > 1296.
- The lower bound holds for a ball of starting points, not for all starts. The dimension of the function depends on the condition numbers.
- To our knowledge the results are new.
- Constants are not optimised. Step sizes that change during the run are not covered.

## References
[1] Fundamental Benefit of Alternating Updates in Minimax Optimization. ICML 2024, arXiv 2402.10475.
[2] Strengthening the finite characterizations of smooth min-max games. arXiv 2603.17053v3, 2026.
[3] Near-optimal Local Convergence of Alternating Gradient Descent-Ascent for Minimax Optimization. AISTATS 2022, arXiv 2102.09468.
[4] Negative Momentum for Convex-Concave Optimization. arXiv 2604.17145v1, 2026.
[5] Provable non-accelerations of the heavy-ball method. Mathematical Programming 2025, arXiv 2307.11291.
[6] The multiplier step size in classical two-block ADMM: convergence and counterexamples. arXiv 2611.09169, 2026.
