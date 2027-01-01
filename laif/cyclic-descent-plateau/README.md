# Cyclic coordinate descent on smooth convex functions: long plateaus when only the start distance is known

1 January 2027. Status: written proofs, with a numerical check.

## Question

Cyclic coordinate descent minimizes a convex function f of p blocks of variables. It goes through the blocks in a fixed order and takes a gradient step of length 1/L_i in block i, where L_i is a Lipschitz constant of the gradient of f in this block. Let R be the distance of the start from a minimizer, in the norm with the weights L_i. How large can f(x_K) - f* be after K cycles?

The classical bounds [2, 5] use the radius of the level set of the start, and not only R. For bounds from R alone, numerical worst-case computations for two and three blocks and few cycles are given in [1], together with a lower bound of order pR²/K. They suggest a rate 1/K, and for 1 to 3 cycles a growth that is linear in p. To the knowledge of the authors of [1] no analytical upper bound was available in this setting.

## Results

Write S(p, K) for the largest possible value of f(x_K) - f*.

1. **Long plateaus.** For p ≥ 600 and every K ≥ 1,

   S(p, K) ≥ 5·10⁻⁵ · pR² · min(1, (e^(√p/26) - 1)/K).

   So for about e^(√p/26) cycles the error can stay of the order pR², which is the order of its largest possible value at the start. No bound of the form C·p^a·R²/K^b with b > 0 and constants that do not depend on p holds for all p and K. The same is true for exact minimization over each coordinate.
2. **An upper bound from the start distance.** For all p and K ≥ 1,

   S(p, K) ≤ (pR²/2) · (1 + K)^(-1/(4p+1)).

   So the error tends to 0 at a rate that depends only on p and R, and the order pR² in result 1 cannot persist beyond a number of cycles that is exponential in p.
3. **Bounded distances.** If the start and all iterates have distance at most D from a minimizer, then f(x_K) - f* ≤ 2p²D²/(K + 4p), for blocks of any size. For single variables a bound of this order, with the radius of the level set of the start for D, is known from [5, Theorem 3.1]; the proof here is short, and it needs no second derivatives. For p ≥ 20 and K ≥ p² the order is correct, already for quadratic functions. The example is of the type used in [6].

## Idea

*Plateau.* The function has one fast variable u and two slow variables v. In each cycle the coordinate directions turn once, and the net movement of v is the gradient of a convex function ψ of two variables, turned by a right angle. So v moves along a level curve of ψ, and the energy lost per unit of movement is only of order 1/p. The level curves of ψ open like a wide cone. The iterate runs away along such a curve, and the gradient falls like 1/distance, so the loss up to distance e^q is only of order q²/p.

*Upper bound.* When an iterate moves away from the minimizer, the function value must fall: the product of the error and the power 1/(2p) of the distance never increases.

## Simulation

The construction with other constants (η = 1, start at height 6), iterated in double precision with [sim/iterate.c](sim/iterate.c), with the parameter q = 4.9 for p = 600 and q = 5.66 for p = 800:

| p | cycles K | f(x_K)/f(x_0) | K·f(x_K)/(p²R²) |
|---|---|---|---|
| 600 | 32768 | 0.570 | 1.17 |
| 600 | 131072 | 0.517 | 4.26 |
| 800 | 32768 | 0.604 | 0.93 |
| 800 | 262144 | 0.564 | 6.96 |

With a rate p²R²/K the last column would stay bounded. The value falls below half of its start after about 80, 800 and 17000 cycles for p = 100, 200 and 400 (q = 2, 3 and 4.25).

## Related work

For convex quadratic functions the order is min(p, p^(5/2)/K)·R² for single variables [3]. Results 1 and 2 concern general convex functions, for which the error can be larger by more than any power of p. For two blocks, with about log₂K variables each, it is proved in [4] that K times the largest error is unbounded, so that no bound of order R²/K holds from the start distance alone: the lower bound is of order log(K)·R²/K, and it is also shown there that the iterates can move arbitrarily far away from the minimizer. The upper bound of [4] is of order R²/K^(2√2/3), and the exact worst case for quadratic functions of two blocks is given. That upper bound is much better than result 2 for p = 2. Result 1 treats many blocks and is of a different kind: the number p of blocks grows, and the error does not decrease at all for a long time.

## Scope

- The constant 1/26 in the exponent is not optimized: at p = 600 the theorem gives a plateau of one cycle only. Simulated plateaus are much longer, see the simulation above.
- For K above about e^(√p/26) the bounds of results 1 and 2 do not meet. For fixed p the correct rate in K is open.
- Result 2 is for gradient steps, not for exact minimization.
- For bounded distances and K < p² no matching lower bound is given.
- The script check.py checks the lemmas of the construction for p = 600 and 100 cycles, and results 2 and 3 on families of functions. Nothing on this page is formalized in Lean.

To our knowledge results 1 and 2 are new.

## Use of AI

Claude Opus 5.6 was used to find and write the proofs and scripts.

## Files

- [proofs/PROOFS.md](proofs/PROOFS.md): all statements with proofs
- [sim/check.py](sim/check.py): numerical checks
- [sim/iterate.c](sim/iterate.c): iteration of the construction

## References

1. Y. Kamri, F. Glineur, J. M. Hendrickx, I. Necoara. On the Worst-Case Analysis of Cyclic Block Coordinate Descent type Algorithms. 2025. arXiv:2507.16675
2. A. Beck, L. Tetruashvili. On the convergence of block coordinate descent type methods. SIAM Journal on Optimization 23, 2013
3. The worst case of the cyclic Kaczmarz method and of cyclic coordinate descent: [cyclic-kaczmarz-forgetting](../cyclic-kaczmarz-forgetting)
4. Y. Fang. Worst-case rates for two-block cyclic coordinate descent under an initial distance bound. 2026. doi:10.5281/zenodo.25782455
5. R. Sun, M. Hong. Improved Iteration Complexity Bounds of Cyclic Block Coordinate Descent for Convex Problems. NIPS 2015. arXiv:1512.04680
6. R. Sun, Y. Ye. Worst-case complexity of cyclic coordinate descent: O(n²) gap with randomized version. Mathematical Programming 185, 2021. arXiv:1604.07130
