# Stability of the discrete-time Hawkes process with memory three: classification up to a null set

28 December 2026

A Hawkes process models events that make later events more or less likely, for example the spikes of a neuron. In the discrete-time version of [1, 2] the number of events in step n is a Poisson variable whose mean depends on the last few counts, and negative coefficients model inhibition. The long-term behaviour is known for memory two except on a boundary curve [2]. For memory three, [1] gives sufficient conditions and leaves a full classification open. The case c < 0 is treated in [3], up to one surface. This page treats the remaining sign patterns. Together with [1, 2, 3] this decides, for all coefficients (a, b, c) outside a set of volume zero, whether the process is stable or grows without bound, to our knowledge for the first time.

## Model

X_n given the past is Poisson with mean (a X_{n−1} + b X_{n−2} + c X_{n−3} + λ)₊, where a, b, c are real, λ > 0 and x₊ = max(x, 0). Let P(x) = x³ − ax² − bx − c and let r be its largest real root.

- Geometrically ergodic: there is a stationary law and the chain converges to it exponentially fast.
- Transient: from the state with three zeros, with positive probability the chain never returns to it.

The deterministic map is F(x₁, x₂, x₃) = ((ax₁ + bx₂ + cx₃)₊, x₁, x₂). It describes the process when the counts are large.

## Result

For every λ > 0 the chain is geometrically ergodic or transient as follows. The answer does not depend on λ.

| Coefficients | geometrically ergodic | transient | source |
|---|---|---|---|
| c < 0 | b < 1 and P has no real root ≥ 1 | b > 1, or P has a real root > 1 | [3] |
| c = 0 | memory two, see [2] | see [2] | [2] |
| c > 0, a ≥ 0, b ≥ 0 | a + b + c < 1 | a + b + c > 1 | [1] |
| c > 0, a ≤ 0, b ≤ 0, not both 0 | c < 1 | c > 1 | [1]; one coefficient 0 and c > 1: here |
| c > 0, a < 0 < b, ab + c ≤ 0 | b < 1 | b > 1 | [3] for b < 1, [1] and here for b > 1 |
| c > 0, a and b of opposite sign, c ≤ r³ (and ab + c > 0 if a < 0) | r < 1 | r > 1 | here |
| c > 0, a and b of opposite sign, c > r³ (and ab + c > 0 if a < 0) | χ < 0 | χ > 0 | here |

In the last row χ is the growth rate per step of the deterministic map in its attracting long-term pattern (Theorem D in the proofs): the orbit settles into a periodic or quasi-periodic pattern of zero and positive values, and its size changes like e^(χn). If there is only one pattern, χ is its growth rate; if several patterns attract, χ is the largest of their growth rates; if all patterns have the same growth rate, χ is that rate. If the map has a flat piece (see Idea), the orbit of (1, 0, 0) for a > 0, or of (0, 1, 0) for a < 0, always leads to this pattern. Not decided are a few special parameters of this row at which some pattern is on the border between attracting and repelling, or passes a point where the expression inside the positive part is 0, and the growth rates do not all have the same sign. They have volume zero, and it is not known whether there are any.

**Explicit boundaries.** Let c > 0. For many patterns the condition χ = 0 is a formula. "1 1 0 0" means that two positive values and two zeros alternate.

| Pattern | Where | Boundary |
|---|---|---|
| 1 1 0 0 | a > 0, a² + b < 0, ab + c < 0 | ac = 1, already in [3] |
| 1 1 1 0 0 | a > 0, a² + b > 0, a³ + 2ab + c < 0, b(a² + b) + ac < 0 | c(a² + b) = 1 |
| 0 1 0 1 1 | a < 0 < b, d = ab + c > 0, ad + b² < 0, ab(d + c) + cd < 0 | b(ab + 2c) = 1 |

The formula for k positive values and two zeros, for every k ≥ 2, is in Theorem C.

**Shape of the boundary.** Take any (a, b, c) with c > 0 and a, b of opposite sign, and follow the curve (sa, s²b, s³c) for s > 0. For all (a, b, c) outside a set of volume zero there is exactly one critical value s*: the chain is geometrically ergodic for s < s* and transient for s > s*.

**Idea.** The deterministic map turns the set of directions of the state into itself. In the last row of the table the directions that matter in the long run lie on a closed convex curve, on which the map acts like a rotation of a circle that may be constant on one piece (a flat piece). Such a map has a single long-term pattern, or periodic patterns that attract or repel; with a flat piece there is at most one of each kind, up to patterns with equal growth. A pattern that repels cannot be followed by the random process, since the Poisson noise pushes it away after a number of steps of the order of the logarithm of its size. So the attracting pattern decides.

Proofs: [`proofs/PROOFS.md`](proofs/PROOFS.md).

## Checks

`python sim/check.py verdict`, `table`, `chain` (NumPy, one core, under two minutes each), and `growth a b c`, which prints χ (or log r, or (log b)/2 for ab + c ≤ 0 with a < 0) and the critical value s* for given coefficients.

- `verdict`: 300 random triples with c > 0 and a, b of opposite sign, 30 starts each. The largest growth rate of the deterministic map is (log b)/2 for ab + c ≤ 0 and log r for c ≤ r³. For c > r³ it is above log r and the same from all starts, within 0.005. Three triples with c within 3 % of r³ were left out.
- `table`: for 114 random triples with one of these patterns or k positive values and two zeros (k up to 19), the growth rate has the predicted sign at 0.99 and 1.01 times the predicted critical s*.
- `chain`: five parameter curves, λ = 1, 300 runs of 1500 steps from (300, 0, 0). The sum of the last three counts exceeds 100 000 in no run at 0.97 s* and in all runs at 1.03 s*.

## Scope

- Memory three, Poisson counts, λ > 0 inside the positive part.
- The undecided parameters form a set of volume zero without interior points. They are the critical surfaces between the two regimes and the special parameters of the last row; the proofs list them. On some critical surfaces the behaviour is known and depends on λ, see [3].
- χ is defined by the long-term pattern and can be computed by iterating the map. Outside the patterns with a formula it is not given in closed form.
- Statements about [1] refer to version 1 of the arXiv paper. The comparison with earlier work also includes the thesis [4]. The journal version of [1] and the habilitation thesis HAL tel-04910664 (2025) are not included.
- The proofs are written proofs, not machine-checked. The classical theorems they use are listed in Section 7 of the proofs of [3]; in addition, this page uses the theory of rotation numbers of circle maps, the variational formula for the growth rate (Section 0 of the proofs), Kendall's theorem on geometric return times and the central limit theorem for Poisson variables.

## References

[1] M. Costa, P. Maillard, A. Muraro, Stability of discrete-time Hawkes process with inhibition: towards a general condition, arXiv:2409.01660v1, 2024.

[2] M. Costa, P. Maillard, A. Muraro, (Almost) complete characterization of the stability of a discrete-time Hawkes process with inhibition and memory of length two, Journal of Applied Probability 61 (2024), 1463–1484, arXiv:2305.08498.

[3] The page [Stability of a discrete-time Hawkes process with inhibition and memory three](../hawkes-inhibition-memory-three/).

[4] A. Muraro, Processus de Hawkes en temps discret avec inhibition, PhD thesis, Université de Toulouse, 2024.

## Use of AI

The results, proofs and tests were produced with Claude Opus 5.6.
