# Cyclic methods with extrapolation: which power of log K is needed

1 January 2027. Status: written proofs, with a numerical check.

## Question

Two cyclic block coordinate methods with an extrapolation step, one for monotone operators [1] and one accelerated method for convex functions [2], have error bounds of order log K·L·R²/r and log K·L·R²/r² after r cycles [3]. Here K is the number of blocks, L the Lipschitz constant of the operator or gradient, and R the distance of the start from the solution (or comparison point). Each method has one parameter. Is the factor log K needed if the parameter is chosen in the best way, depending on K? (With the parameters used in [3] it is attained already by quadratic functions of one variable.)

## Results

| Method | Class | Power of log K for the best parameter |
|---|---|---|
| [1] | monotone operators, already linear ones | exactly 1 |
| [1] | convex quadratic functions | exactly 2/3 |
| [1] | convex functions | between 2/3 and 1 |
| [2] | convex quadratic functions | at least 2/3, and at most 2/3 up to a factor (log log K)^(1/3) |
| [2] | convex functions | between 2/3 and 1 |

1. **Monotone operators.** For K ≥ 303, every parameter and every r there are a linear monotone operator and a start such that after r or r + 1 cycles the gap is at least 7·10⁻⁴·L·R²·min(1, ln K/r). So the order log K of [3] is correct for the method of [1].
2. **Quadratic functions.** With the parameter 4·max(2, ⌈log₂K⌉^(2/3))·L the method of [1] has error at most C·(log K)^(2/3)·L·R²/r for convex quadratic functions, which is better than for monotone operators. No parameter gives a smaller power.
3. **The accelerated method.** For every parameter, a bound φ·L·R²/r² that holds for all r and all convex quadratic functions needs φ ≥ 3·10⁻⁴·(ln K)^(2/3). In the other direction, φ of order (log K)^(2/3)·(log log K)^(1/3) is enough for quadratic functions with a suitable parameter.
4. **Methods that repeat the same cycle.** Consider all cyclic methods with fixed coefficients and any fixed memory that evaluate block k of the operator once per cycle, at the current point. If ln K ≥ 42, each of them needs a factor of at least (ln K - 2.7)/1010 in a bound φ·L·R²/r for monotone operators, for the average of the iterates as output. For the last iterate the same holds if the bound is also required for the function values of convex quadratic functions. If the coefficients may alternate between two kinds of cycles, there is a method without the logarithm.

## Idea

The error of a cycle is the triangular part of the operator, applied to the last step. For a quadratic function this part is almost skew, with norm of order log K, so it turns the iterate and hardly pushes it. The turning becomes a growth only through its interplay with the step size, at third order: the product of the third power of the step size and the square of log K has to stay bounded. This gives the power 2/3. A monotone operator can itself be skew. Then the triangular part can have a large real eigenvalue, and the growth starts at first order.

## Scope

- For convex functions that are not quadratic the power is open between 2/3 and 1, for both methods.
- Result 1 holds for one of the cycles r and r + 1. The lower bounds in results 2 to 4 are for bounds that hold for all r.
- The lower bound in result 2 is for large K without an explicit threshold. The constants in the upper bounds are large: in result 3 the bound improves on the one of [3] only for log₂K above about 10⁷.
- The methods of [1, 2] are not in the class of result 4, since they also use the full operator at the end of a cycle. Whether a method of the class has a bound of order log K is not shown.
- The logarithms grow slowly, so the differences between the powers are asymptotic statements.
- Nothing on this page is formalized in Lean.

To our knowledge the results are new.

## Use of AI

Claude Opus 5.6 was used to find and write the proofs and scripts.

## Files

- [proofs/PROOFS.md](proofs/PROOFS.md): all statements with proofs
- [sim/check.py](sim/check.py): numerical checks

## References

1. C. Song, J. Diakonikolas. Cyclic Coordinate Dual Averaging with Extrapolation. SIAM Journal on Optimization, 2023. arXiv:2102.13244
2. C. Y. Lin, C. Song, J. Diakonikolas. Accelerated Cyclic Coordinate Dual Averaging with Extrapolation for Composite Convex Optimization. ICML 2023. arXiv:2303.16279
3. Cyclic block coordinate methods, the price of the cycle is logarithmic: [cyclic-descent-log-squared](../cyclic-descent-log-squared)
