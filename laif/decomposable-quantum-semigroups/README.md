# Quantum semigroups of decomposable maps: when no smoothness assumption is needed

## Problem
The state of an open quantum system changes in time by a family of linear maps e^(tL), t >= 0, a semigroup with generator L. We describe it by its action on observables. Usually each map is assumed **completely positive** (CP): it keeps positive operators positive even if the system is entangled with an untouched second system. The generators of such semigroups are known (the Lindblad form).

A wider class allows the transposition. A map is **completely copositive** (coCP) if it is a completely positive map followed by a transposition, and **decomposable** if it is a sum CP + coCP. (Some authors use "decomposable" for a different notion, linear combinations of CP maps.) What are the generators of semigroups of decomposable maps?

The difficulty is that the splitting e^(tL) = phi_t + psi_t into a CP part phi_t and a coCP part psi_t is far from unique. A recent paper [1] finds the generators under the assumption that the two parts can be chosen smooth in t. It conjectures that the assumption is not necessary, or can be weakened, and that a smooth splitting exists for every smooth curve of such maps.

Two kinds of operator algebras matter here. A **C\*-algebra** is a norm-closed algebra of operators that contains the adjoint of each element. A **von Neumann algebra** is one that is also closed under weak limits. All matrices of size d, and all bounded operators B(H) on a Hilbert space H, are von Neumann algebras. The continuous matrix-valued functions on an interval form a C\*-algebra that is not a von Neumann algebra.

## Previous best
- [1]: form of the generator on C\*-algebras and von Neumann algebras for smoothly decomposable semigroups; the converse, that such generators give decomposable maps, without a smoothness assumption.
- [2]: the case of matrices of any size, for trace-preserving evolutions, with parts assumed continuous but not smooth, also for time-dependent generators. The proof uses that the coCP part divided by t has a limit as t goes to 0; the existence of this limit is asserted there in an appendix lemma. Point 2 below supplies a bound from which it follows along a sequence of times. According to [2], an equivalent matrix formula is in [3].

## Result
"Uniformly continuous" means that L is a bounded operator.
1. **On von Neumann algebras the assumption is not needed.** Let e^(tL) be a uniformly continuous semigroup on any von Neumann algebra, for example B(H) with H of any dimension. If e^(tL) is decomposable for all t, or only for some sequence of times tending to 0, then L = l + k, where l generates a CP semigroup and k is coCP. An explicit splitting, analytic in t, is
   phi_t = (e^(t(l+k)) + e^(t(l-k)))/2 and psi_t = (e^(t(l+k)) - e^(t(l-k)))/2.
   So such a semigroup is always smoothly decomposable, and the conjecture holds in this setting.
2. **Explicit bound.** One can choose k with norm at most 5 times the norm of L, and 5/2 times if e^(tL) maps 1 to 1. On B(H) with dim H >= 2, every splitting, however chosen, satisfies ||psi_t|| <= 5 (e^(t||L||) - 1), again with 5/2 instead of 5 if 1 is preserved. The constants are sharp only in the following sense: for 2x2 matrices there are examples whose worst splitting reaches them to first order in t. For a fixed t > 0, or for the best splitting, smaller constants may be possible.
3. **General C\*-algebras are different.** On the algebra of continuous 4x4-matrix functions on [-1,1] there is a uniformly continuous semigroup of decomposable maps, preserving 1, whose generator is not of the form l + k inside the algebra. So there the assumption cannot simply be dropped.
4. **Arbitrary smooth curves are different.** There is an infinitely differentiable curve of decomposable maps on 2x2 matrices, not a semigroup, for which no splitting is even continuous. It lies in the boundary of the cone of decomposable maps; for smooth curves in the interior (matrices of any size) a smooth splitting always exists.
5. **The cone need not be closed.** On the continuous 2x2-matrix functions on [-1,1], a norm limit of decomposable maps need not be decomposable. On von Neumann algebras the cone is closed.
6. **Further results.** On B(H), dim H >= 2, the statements in 1 and the bound on k hold for sums of an m-positive and an m-copositive map (positivity only with an m-level second system), for every m >= 2. A semigroup on 2x2 matrices can be decomposable for all t >= 3 without being positive for small t. For matrices, time-dependent evolutions with continuous generator and decomposable propagators have splittings that are Lipschitz continuous in time.

## Idea of the proof
- For 1 and 2: take a projection p. In the quantity (1-p) e^(tL)(p) (1-p) the zeroth order in t vanishes, so it is of order t. It bounds the same quantity for psi_t, since phi_t only adds something positive. A coCP map that is small on all such orthogonal pairs is small altogether: combining four projections in a two-dimensional corner makes the other terms cancel. This gives the constant 5 = 4 + 1. For CP maps this fails, as the identity shows.
- Then psi_t/t is bounded and has a limit point k, which is coCP; the rest is the generator l.
- For the splitting in 1: expand e^(tL) in the number of times k acts. An even number gives a CP term, an odd number a coCP term.
- For 4: before time 0 the curve consists of maps with only a coCP part, after time 0 of maps with only a CP part, and at 0 the map is both. So the splitting must jump.
- For 3: put such a jump into the generator, at one point of the interval, and add noise so that e^(tL) is in the interior of the cone for every t > 0. Then each map has a continuous splitting, but the generator has none.

## Scope and limits
- Open: a structure theorem for unbounded generators (we show only that the norm bound in 2 has no analogue there, and that a weaker statement survives); curves that are real analytic; whether 4x4 in point 3 can be replaced by 3x3 or 2x2; the best constant for the best splitting.
- On [1]: its theorem on the converse also states that the maps do not increase 1. Decomposability holds as stated; that the maps do not increase 1 needs the additional condition L(1) <= 0, for example not satisfied by L = transposition.
- Taken from earlier work: the form of l [4], [5]; the even/odd expansion for a purely coCP generator [1]; the converse direction in 1 [1], [2], for matrices already in [7] (Theorem 6), where it is also noted that a positive semigroup can become decomposable only after some time; the criterion for generators of positive semigroups [6]; that positive maps on 2x2 matrices are decomposable (to our knowledge first in [9], see also [8]); compactness arguments, which for matrices give the bound in 2 without a constant. Closed cones of weakly continuous (normal) maps between algebras B(H), among them the decomposable ones, are studied in [10], of which we read only the abstract; for B(H) the closedness in 5 may be contained there.
- How far the sources were read: [1] in full; [2] main theorem with proof, the section on semigroups and the appendix lemmas used; [7] the section on decomposable semigroups; [3] to [6], [8] and [9] were not read and are cited as standard sources or from summaries. The six works listed in OpenAlex as citing [2] were checked by title, four of them (among them [1]) also in the text; for matrices two of them restate the theorem of [2] without naming a condition on the two parts; none treats B(H) in infinite dimension or general von Neumann algebras without the smoothness assumption, as far as this shows. Zenodo records are covered only as far as OpenAlex lists them.
- To our knowledge the results are new, apart from the credited parts. The proofs do not rely on computation; the program only checks examples. Not peer reviewed.

## Files
- PROOF.md: complete proofs, examples, open points.
- sim/check_decomp.py: numerical check of the bound, of the sharp example and of the example in 3 (numpy, scipy; a few seconds).

## References
- [1] Decomposable semigroups on C\*-algebras and D-divisible dynamical maps. J. Phys. A: Math. Theor. 59, 295205 (2026), doi 10.1088/1751-8121/ae785b. arXiv 2512.08525.
- [2] D-divisible quantum evolution families. J. Phys. A: Math. Theor. 56, 485202 (2023), doi 10.1088/1751-8121/ad07c8. arXiv 2303.04260.
- [3] On the general form of the dynamical transformation of density matrices. Theor. Math. Phys. 27, 406 (1976).
- [4] On the generators of quantum dynamical semigroups. Commun. Math. Phys. 48, 119 (1976).
- [5] Cohomology of operator algebras and quantum dynamical semigroups. J. London Math. Soc. 20, 358 (1979).
- [6] The generators of positive semigroups. J. Funct. Anal. 32, 207 (1979).
- [7] Quantum dynamical semigroups and non-decomposable positive maps. Phys. Lett. A 326, 187 (2004). arXiv quant-ph/0401146.
- [8] Positive maps of low dimensional matrix algebras. Rep. Math. Phys. 10, 165 (1976).
- [9] Positive linear maps of operator algebras. Acta Math. 110, 233 (1963).
- [10] Finite-corner reconstruction and separation for cones of normal maps. Preprint (2026), arXiv 2609.04889.
