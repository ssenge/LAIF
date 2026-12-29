# The mean maximum of fractional Brownian motion: an exact identity, and where a proposed formula is slightly too large

## Problem
**Fractional Brownian motion** B_H is the standard model of a random path with memory: a Gaussian process (all joint laws are normal) with B_H(0) = 0 and mean squared displacement E (B_H(t) - B_H(s))^2 = |t-s|^(2H). The **Hurst exponent** H, between 0 and 1, sets the roughness; H = 1/2 is ordinary Brownian motion.
How large is the mean of its maximum, E max_{0<=t<=1} B_H(t)? Exact values were known only for H = 1/2, namely sqrt(2/pi), and in the degenerate case H = 1, namely 1/sqrt(2 pi).

In October 2026 the formula

    E max B_H = 1/(H sqrt(2 pi)),  0 < H <= 1,

was put forward as a conjecture [1]. It is exact at H = 1/2 and H = 1, has the right first-order term at H = 1/2, and fits simulations very well.

## Previous best
- Upper bounds of order H^(-1/2) are known for small H, while the formula grows like 1/H. The authors point this out themselves; they recommend the formula for H >= 1/4 only, the range of their simulations [2].
- An unrefereed preprint [5] states E max <= sqrt(3 ln 2/H) for all H and the limit sqrt(H) E max -> sqrt(2) as H -> 0. Its bound would put the formula above the true value for H < 0.0765.
- The derivative in H at H = 1 is given in [3] through a constant, estimated there by simulation as about 0.95. We have not compared its definition with our formulas.
- An explicit lower bound for all H is proved in [9, Corollary 2]: the mean height of the path at the time when a coupled Brownian motion has its maximum. Near H = 1/2, H = 1/2 + eps, it equals (1 - 0.911 eps^2 + ...)/(H sqrt(2 pi)), so it lies below the formula and is compatible with result 2 below.
- For 1/4 <= H < 1 we found no published statement that the formula fails.

## Result
The **bridge** is fractional Brownian motion conditioned to return to 0 at time 1. Its **argmax** tau is the time at which it takes its maximum.
1. **Identity (proved).** For all 0 < H < 1,

       E max_{[0,1]} B_H = sqrt(2/pi) E[ tau^(2H-1) ].

   So the formula of [1] holds at H exactly if E tau^(2H-1) = 1/(2H), the value for a uniformly distributed time. For H = 1/2 the argmax is uniform; for other H it is close to uniform, which explains why the formula is so accurate.
2. **Second order at H = 1/2.** As eps -> 0, H = 1/2 + eps,

       sqrt(2 pi) H E max B_H = 1 - c eps^2 + o(eps^2),

   with c an explicit double integral (proved) and 0.226 < c < 0.257 (computer-assisted). Hence E max B_H < 1/(H sqrt(2 pi)) for all H different from 1/2 and close enough to it, on both sides. How close is not explicit, so no particular H is covered.
3. **Small H.** E max B_H < 1/(H sqrt(2 pi)) for 0 < H <= 0.0794 (proved by hand) and for 0 < H <= 0.1438 (computer-assisted). This range lies below the range H >= 1/4 recommended in [2].

The formula remains a very good approximation: by the expansion it is off by about 0.24 per cent at |H - 1/2| = 0.1, and by less than one per cent in our simulations (numerical, not included here) for 0.4 <= H <= 0.95.

## Idea of the proof
*Identity.* Let a window of length T slide along a path with stationary increments (their law does not depend on the starting time). Its maximum can only rise while the end point is higher than the starting point, and only fall while it is lower. Averaging this over the Gaussian law, with one integration by parts, leaves only windows whose two ends have equal height: the bridge. The memory of the process enters through the time of its maximum alone. The formula is first proved for smoothed paths, and a bound on the chance of a maximum near the ends allows the smoothing to be removed.

*Second order.* By the identity one needs the law of tau only to first order in eps. For Brownian motion the bridge seen from its maximum is an excursion (a path that stays on one side of its end level), and a small change of H moves the maximum from one near-tie to another. Counting these jumps gives the integral for c. Its sign is certified with ball arithmetic (every number carries a rigorous error bound).

*Small H.* The path is compared with a branching random walk on a binary tree (independent random steps are added along the branches), whose maximum can be bounded by hand or followed rigorously on a computer.

## Scope and limits
- **Open:** the inequality E max B_H <= 1/(H sqrt(2 pi)) for all H. All our numerical values support it. Also open: the strict inequality at any named H between 0.1438 and 1 other than 1/2, and the exact value of c.
- Numerically c = 0.2404014, which agrees with pi^2/2 - 4 ln 2 - 4 (ln 2)^2. This closed form follows from the identity and the formal (not rigorously proved) first-order law of the bridge argmax in [4, eq. (80)]; we have not proved that law in closed form.
- **Relation to perturbation theory.** Second-order results exist for the law of the time of the maximum of the free process (not conditioned to return) [6], [7]. They do not contain the law or the mean of the maximum itself, and we know no relation that would give the mean from them. For the bridge, a formal first-order law of the argmax is published [4]; together with the identity above it yields the eps^2 term formally. New here, to our knowledge: the identity, the proof of the second-order limit and of its sign, and the ranges in 3. Not new: the first-order law of the bridge argmax [4], the first-order term at H = 1/2 ([1]; rigorous formulas for derivatives at H = 1/2 are in [8] and [9], published before [1], and the first-order law of the maximum of the free process was known from perturbation theory, see the references in [2]), and the limit for small H [5].
- How far the sources were read: [2] in the introduction, the first-order comparison and the numerics; [4] in the section on the argmax; [6] in the main text and [7] in the results on the time of the maximum, both also searched for any mean of the maximum. [9] in the introduction and the main results. Related work known from abstracts only: [1], [3], [5] and [8]. So we cannot exclude that [1] discusses second order, although its abstract names only first order, or that [3] contains a related representation at H = 1.
- Not peer reviewed. The hand proofs are complete in PROOF.md; results 2 (sign of c) and 3 (up to 0.1438) also need the two certificate programs.

## Files
- PROOF.md: complete proofs, constants and tail bounds.
- sim/sign_certificate.py: the enclosure of c (python-flint, about 70 seconds).
- sim/small_H_certificate.py: the range up to H = 0.1438, exact integers and ball arithmetic (python-flint, about 25 seconds).
- sim/check.py: floating-point checks of the identity at H = 0.75 and of the closed form used in the certificate (numpy, mpmath, a few seconds).

## References
[1] Mean maximum of fractional Brownian motion. Phys. Rev. E, October 2026. doi:10.1103/wdr5-gczg.
[2] On the second moment of the maximum of fractional Brownian motion. arXiv 2611.38827.
[3] Derivative of the expected supremum of fractional Brownian motion at H = 1. Queueing Systems 102, 53 (2022). doi:10.1007/s11134-022-09859-3.
[4] Extreme-value statistics of fractional Brownian motion bridges. Phys. Rev. E 94, 052105 (2016). arXiv 1605.04132.
[5] The small-Hurst limit of the expected maximum of fractional Brownian motion. Zenodo 23910434 (2026), not refereed.
[6] Generalized arcsine laws for fractional Brownian motion. Phys. Rev. Lett. 120, 040603 (2018). arXiv 1706.01675.
[7] Functionals of fractional Brownian motion and the three arcsine laws. Phys. Rev. E 104, 054112 (2021). arXiv 2103.09032.
[8] Derivatives of sup-functionals of fractional Brownian motion evaluated at H = 1/2. Electron. J. Probab. (2022). doi:10.1214/22-ejp848.
[9] Lower bound for the expected supremum of fractional Brownian motion using coupling. J. Appl. Probab. (2023). arXiv 2201.00706.
