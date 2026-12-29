# Chains with few states

This page proves Theorem 8 of [README.md](README.md), whose notation we use.

**Theorem 8.** We have m(x,y) ≤ K for all states x and y of an irreducible reversible chain in each of the following cases.

- (a) The chain has 4 states.
- (b) The chain has 5 states and its stationary law is uniform.
- (c) The chain has 5 states, and the pairs of states between which it jumps form a tree.
- (d) The chain is a star with 5 leaves, that is, it jumps only between a centre and one of 5 other states.

There is no condition on the rates, and in (a), (c) and (d) none on the stationary law.

## 1. The claim as an inequality between polynomials

Let n be the number of states. We write the rates as q_ij = c_ij/p_i with conductances c_ij = c_ji ≥ 0 and masses p_i > 0, whose sum P need not be 1. So π_i = p_i/P. Let x ≠ y; for x = y there is nothing to prove.

**Kemeny's constant.** For a reversible chain K = Σ1/λ, where λ runs over the n - 1 nonzero eigenvalues of -Q [1]. Let L be the Laplacian of the conductances, so L_ij = -c_ij for i ≠ j, and the rows of L have the sum 0. Then -Q = D_p^(-1)L with the diagonal matrix D_p of the masses. We compare the coefficients of u and u² in the polynomial det(uD_p - L). The minor of L without row and column i is the same number T for every i, and T is the sum over all spanning trees of the product of the conductances of their edges. For i < j let T_ij be the minor of L without the rows and columns i and j. Up to the sign, which alternates, the coefficients of u and u² are ΣT p_i = TP and N_K = Σ_(i<j)p_ip_jT_ij. The sum of the inverses of the nonzero eigenvalues is the ratio of these two numbers, so K = N_K/(PT).

**The meeting time.** The numbers m(i,j) = m(j,i) of the unordered pairs i ≠ j are the solution of a linear system. We multiply the equation of the pair {i,j} by p_ip_j:

&emsp;Σ_(k≠i) p_jc_ik(m(i,j) - m(k,j)) + Σ_(k≠j) p_ic_jk(m(i,j) - m(i,k)) = p_ip_j, with m(k,k) = 0.

The matrix A of this system is symmetric. It is the Laplacian of a graph on the unordered pairs, with additional nonnegative terms on the diagonal for the jumps with which the walks meet. By the matrix-tree theorem its determinant D is a polynomial in the c_ij and p_i with nonnegative coefficients. For an irreducible chain the walks meet from every pair, so A is invertible and D > 0. By Cramer's rule m(x,y) = N_m/D with a polynomial N_m.

**The polynomial R.** Let R = N_KD - N_mPT. Then

&emsp;K - m(x,y) = R/(PTD),

and P, T and D are positive for every irreducible chain. So m(x,y) ≤ K holds exactly if R ≥ 0.

## 2. The certificates

The programs compute R exactly, with integer coefficients, from the determinants above. They use only the standard library of Python and no rounding. A certificate is a list of terms w(Σ_as_az^(a/2))² with rational weights w > 0 and integers s_a, where z stands for all variables c_ij and p_i. The exponents a in one term agree modulo 2, so each term is a polynomial, and it is at least 0 for nonnegative variables. The program subtracts the terms from R, averaged over the relabellings of the states that preserve the graph of possible jumps and the pair {x,y}, and checks that no negative coefficient is left. Hence R ≥ 0.

| Case | Pairs {x,y} up to relabelling | Monomials of R | Negative coefficients of R | Squares | Program |
|---|---|---|---|---|---|
| (a) | 1 | 27439 | 1057 | 411 | `sim/check4.py` with `sim/cert4.txt` |
| (b) | 1 | 322224 | 0 | none needed | `sim/check5u.py` |
| (c) | 15, for the 3 trees with 5 vertices | at most 9000 each | in 5 of the 15 | 42, 57, 72, 94, 119 | `sim/check_trees.py` with `sim/cert_trees.txt` |
| (d) | 2: centre and leaf, two leaves | 152149 and 140035 | 569 and 1104 | 91 and 297 | `sim/check_trees.py` with `sim/cert_trees.txt` |

In (a) and (b) all pairs {x,y} are equivalent by relabelling, because the conductances and masses are free or the masses are all equal. In (a) and (b) some conductances may be 0, as long as the chain is irreducible. In (c) the program checks that each of the 125 labelled trees with 5 vertices, with the pair {x,y} = {0,1}, is a relabelling of one of the 15 listed cases, and it does the same for (d). ∎

## 3. The constant 1 cannot be lowered

In each of the four classes there are chains for which m(x,y)/K is as close to 1 as we like. Divide the states into two connected groups, and multiply the conductances between the groups by a small number ε > 0. As ε → 0, the chain seen in time units of 1/ε converges to a chain with two states, the two groups. For all small ε and all starting states the walks meet within one such time unit with a probability that is bounded below. So the tails of the meeting time are uniformly geometric, and the mean times converge. One nonzero eigenvalue of -Q is of order ε and the others stay bounded below, so K converges in these units too. For two different states of such a chain m = K. Let x and y be in different groups. Then m(x,y)/K → 1.

## 4. Scope

The proof uses a computer: the polynomials have too many terms for a calculation by hand. The programs and certificates are in the folder `sim/`. All arithmetic is exact, that is, in integers or rational numbers. The programs run for a few seconds each and need about 0.5 GB of memory.

## Reference

1. Z. Loevseth. The mean coalescence time of reversible random walks is less than the maximal commute time. Hexagon preprint 2612.06349, version 2, 2026.
