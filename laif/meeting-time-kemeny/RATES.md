# Stars with at most three different rates

*29 December 2026*

The notation is that of [STARS.md](STARS.md): the states are a centre 0 and leaves 1, ..., N, τ_i = 1/Q(i,0) is the mean time that a walk stays at the leaf i, u_i = m(0,i), and K = Σ_i(1-π_i)τ_i. The equations (1), (2) and (5) are those of that page.

**Theorem 9.** If the numbers Q(i,0) of a star take at most three different values, then m(x,y) ≤ K for all states x and y. The masses of the centre and of the leaves and the number of leaves may be arbitrary.

For N = 1 the star is a birth-death chain, and Theorem 1 of [README.md](README.md) applies. Let N ≥ 2. Section 1 shows that m is largest at two leaves. Section 2 shows that we may take equal masses within each class of leaves with the same rate, up to the two leaves of the pair. This leaves 28 inequalities between polynomials in at most 12 nonnegative variables (Sections 3 and 4), which are proved in exact integer arithmetic (Section 5).

## 1. The maximal pair consists of two leaves

With τ_0 = u_0 = 0 and x_il = τ_i/(τ_i+τ_l) for a leaf i, equation (5) reads

&emsp;π_iu_i + Σ_(l≠i) π_lx_il(u_i-u_l-τ_i) = 0, where l = 0 is included.

It is (2) multiplied by π_0τ_i, and it holds in every unit of time. Suppose that the largest mean meeting time is u_i for a leaf i. For a leaf l ≠ i the inequality m(i,l) ≤ u_i says by (1) that τ_iτ_l + τ_lu_l ≤ τ_lu_i, that is, u_i - u_l - τ_i ≥ 0. Since N ≥ 2 there is such a leaf l, so also u_i - τ_i ≥ u_l ≥ 0, which is the bracket for l = 0. So all terms of the sum are at least 0. But π_iu_i > 0, a contradiction. Hence the maximum is attained at two different leaves, and it is enough to show that m(i,j) ≤ K for all leaves i ≠ j.

## 2. Equal masses within a class

In this section the number of different rates is arbitrary. A *class* is the set of all leaves with the same value of τ. Let class r have the time t_r, N_r leaves and the total mass G_r. Let x_rs = t_r/(t_r+t_s), so x_rr = ½, and

&emsp;W_r = π_0 + Σ_s x_rsG_s, L_r = Σ_(i in class r) π_i/(W_r+π_i), C_r = (3/2)t_rW_r + Σ_s x_rs Σ_(l in class s) π_lu_l.

**Lemma 10.** Fix π_0, all t_r, N_r and G_r, and a pair of leaves i ≠ j. Then K is fixed, and m(i,j) does not decrease in each of the following two changes.

(a) The masses of the leaves other than i and j are replaced, in each class, by their mean.

(b) If i and j are in the same class, π_i and π_j are replaced by their mean.

**Proof.** We have K = Σ_r t_r(N_r-G_r), which is fixed.

*The equations of the classes.* Let i be a leaf of class r. We allow l = i in the sum in (5), which adds π_i·½·(-t_r) on both sides, and get u_i(W_r+π_i) = t_rW_r + Σ_l π_lx_ilu_l - ½π_it_r. So

&emsp;u_i + ½t_r = C_r/(W_r+π_i). (7)

We multiply by π_i and add over the class. This gives Σ_(l in class r)π_lu_l = L_rC_r - ½t_rG_r, and therefore

&emsp;C_r = f_r + Σ_s x_rsL_sC_s, f_r = (3/2)t_rW_r - ½Σ_s x_rst_sG_s. (8)

The numbers W_r and f_r do not change in (a) and (b), and C_r > 0.

*A comparison.* If numbers z_r satisfy z_r ≥ Σ_s x_rsL_sz_s for all r, then z_r ≥ 0 for all r. To see this, note that L_sW_s ≤ G_s, so Σ_s x_rsL_sW_s ≤ W_r - π_0 < W_r. Let -θ be the smallest of the numbers z_r/W_r, attained at r, and suppose that θ > 0. Then z_r ≥ -θΣ_s x_rsL_sW_s > -θW_r, a contradiction. This holds for the numbers L_s of any masses with the given π_0 and G_s.

Let L_r, C_r belong to the masses before a change and L'_r, C'_r to those after it. The function π/(W_r+π) is concave in π, so L'_r ≥ L_r in both cases. By (8) the differences z_r = C'_r - C_r satisfy

&emsp;z_r = Σ_s x_rsL'_sz_s + Σ_s x_rs(L'_s-L_s)C_s. (9)

As the last sum is at least 0, the comparison gives z_r ≥ 0, that is, C'_r ≥ C_r for all r.

*Case (a).* The masses π_i and π_j do not change. By (7) u_i and u_j do not decrease, and by (1) m(i,j) does not decrease.

*Case (b).* Let r be the class of i and j, and let λ = π_i/(W_r+π_i) + π_j/(W_r+π_j). By (1) and (7)

&emsp;m(i,j) = ½(u_i+½t_r) + ½(u_j+½t_r) = C_r(2-λ)/(2W_r),

because 1/(W_r+π) = (1-π/(W_r+π))/W_r. Let λ' be the value of λ after the change. Then L'_r - L_r = λ' - λ ≥ 0, while L'_s = L_s for s ≠ r, and L'_r ≥ λ'. As z ≥ 0 and x_rr = ½, we get z_r ≥ ½λ'z_r + ½(λ'-λ)C_r from (9). So

&emsp;C'_r(2-λ') = C_r(2-λ') + z_r(2-λ') ≥ C_r(2-λ') + (λ'-λ)C_r = C_r(2-λ). ∎

## 3. The 28 cases

Let J ≤ 3 be the number of classes. By Section 1 and Lemma 10, applied first with (b) and then with (a), it is enough to prove m(i,j) ≤ K for the pairs of leaves i ≠ j with the following properties: the leaves other than i and j have equal masses within each class, and π_i = π_j if i and j are in the same class. Such a star with its pair is described as follows.

- *Where the pair lies.* Either i and j are in the same class, which we call class 1, or they are in two classes, which we call class 1 and class 2.
- *The other leaves.* A class that contains i or j has either no other leaves or at least one. Every other class has at least one leaf, and all its leaves are other leaves.
- *The order of the times.* The classes are ordered by their times t_r. If i and j are in class 1, the remaining classes play the same role, so we number them such that their times increase. If i and j are in classes 1 and 2, we exchange the names of i and j if necessary and assume t_1 < t_2.

If the pair is in class 1, there are J orders, given by the position of class 1, and 2 choices for the other leaves. These are 2 + 4 + 6 = 12 cases for J = 1, 2, 3. If the pair is in classes 1 and 2, there is 1 order for J = 2, there are 3 orders for J = 3, given by the position of class 3, and there are 4 choices for the other leaves. These are 4 + 12 = 16 cases. So the list has 28 cases, and it is complete. In each case we prove the inequality also for equal times, that is, with ≤ in place of <.

The tables show the 28 cases. Each entry gives the number of the case in the program, the number of terms of the polynomial R of Section 4, and the number of its negative terms. The columns say which of the classes of the pair have other leaves.

| Pair in class 1, times | no others in class 1 | others in class 1 |
|---|---|---|
| t_1 | 1: 1, 0 | 2: 28, 0 |
| t_1 ≤ t_2 | 3: 106, 0 | 4: 1133, 20 |
| t_2 ≤ t_1 | 5: 84, 0 | 6: 1137, 28 |
| t_1 ≤ t_2 ≤ t_3 | 11: 7745, 105 | 12: 98025, 2316 |
| t_2 ≤ t_1 ≤ t_3 | 13: 7310, 155 | 14: 97735, 2884 |
| t_2 ≤ t_3 ≤ t_1 | 15: see Section 5 | 16: 105014, 3733 |

| Pair in classes 1 and 2, times | no others in 1, 2 | others in 2 only | others in 1 only | others in 1 and 2 |
|---|---|---|---|---|
| t_1 ≤ t_2 | 7: 12, 0 | 8: 585, 0 | 9: 486, 3 | 10: 6115, 85 |
| t_1 ≤ t_2 ≤ t_3 | 17: 3720, 0 | 18: 49533, 526 | 19: 47387, 562 | 20: 588300, 9639 |
| t_1 ≤ t_3 ≤ t_2 | 21: 3748, 8 | 22: 56895, 715 | 23: 48699, 840 | 24: 668394, 12180 |
| t_3 ≤ t_1 ≤ t_2 | 25: see Section 5 | 26: 54074, 897 | 27: 48776, 1076 | 28: 668787, 13710 |

## 4. The inequality as a polynomial

**Variables.** The masses need not have the sum 1. Let w be the mass of the centre. If the pair is in class 1, let h_1 be the sum of the masses of i and j. If it is in classes 1 and 2, let h_1 and h_2 be the masses of i and j. Let P_r be the total mass of the other leaves of class r, and 1 + ν_r with ν_r ≥ 0 their number. The times in increasing order are a_1, a_1+a_2, a_1+a_2+a_3 with a_k ≥ 0. These are at most 12 variables, all nonnegative. The integers ν_r = 0, 1, 2, ... are the ones that occur, but we prove the final inequality for all real ν_r ≥ 0. So the number of leaves is not bounded.

**Blocks.** The leaves fall into at most 5 blocks of leaves with equal times and equal masses: the pair, as one block of 2 leaves or as two blocks of 1 leaf, and the other leaves of each class. Let the block b have n_b leaves, the time T_b and the total mass M_b, and let s = w + Σ_bM_b be the sum of all masses. The system (5) has a unique solution, as shown below. So u_i has the same value v_b for all leaves of a block. Let y_bc = T_b/(T_b+T_c) and V_b = w + Σ_cy_bcM_c. As in the proof of (7), equation (5) for a leaf of the block b, multiplied by s and n_b, is

&emsp;(n_bV_b+M_b)v_b - n_bΣ_c y_bcM_cv_c = T_b(n_bV_b - ½M_b). (10)

Let A be the matrix of this system, after the row b has been multiplied by 2Π_l(t_r+t_l), where r is the class of the block b and l runs over the other classes. Let g be the vector of the right sides after the same multiplication. All entries are polynomials with integer coefficients.

**The denominator is positive.** Off the diagonal the entries of A are at most 0. By (10) the sum of the row b is the positive factor of the row times n_bw + M_b, so it is positive. Hence A is strictly diagonally dominant with a positive diagonal, and det A > 0. For the same reason the system (5) for the single leaves, with n_b = 1 in (10), has a unique solution.

**The numerator.** Let Y = sK = Σ_bT_b(n_bs-M_b). By (1)

&emsp;δ(K-m(i,j)) = (δY-ε)/s - ℓ·v,

where δ = 2, ε = st_1 and ℓ = (2, 0, ..., 0) if the pair is one block, and δ = t_1+t_2, ε = st_1t_2 and ℓ = (t_1, t_2, 0, ..., 0) if it is two blocks. Here ℓ·v is the scalar product with the vector v of the numbers v_b. Let R be the determinant of the matrix A with the additional column sg on the right, the additional row ℓ below, and δY - ε in the corner. Since Av = g, we have R = det A·(δY - ε - sℓ·v), so

&emsp;R = δ·s·det A·(K-m(i,j)). (11)

Hence m(i,j) ≤ K if R ≥ 0. The determinant R has size at most 6.

## 5. The certificates

**The rule.** Let R = Σ_α c_αX^α, where X^α is the monomial with the vector α of exponents in the variables of Section 4. For each negative term c_μX^μ the program lists pairs (α,β) of vectors of exponents with α + β = 2μ and c_α, c_β > 0, and for each pair an integer e and a weight ω > 0. The sum of the weights in the list is at least 1. For nonnegative variables X^μ is the geometric mean of X^α and X^β, so

&emsp;ω|c_μ|X^μ ≤ ½ω|c_μ|·(2^e·X^α + 2^(-e)·X^β).

For each α with c_α > 0 let U_α be the sum of all the coefficients with which X^α occurs on the right sides, over all negative terms. If U_α ≤ c_α for all these α, then the negative terms add up to at least -ΣU_αX^α ≥ -Σc_αX^α, where α runs over the vectors with c_α > 0. So R ≥ 0. The weights are multiples of 2^(-40) and |e| ≤ 20, so after multiplication by a power of 2 all conditions are inequalities between integers.

**Two cases with other variables.** In two cases the program first changes variables. The polynomials then have no negative coefficients at all, so R ≥ 0 is clear.

- *Case 15:* the pair is in class 1, which has no other leaves, and t_2 ≤ t_3 ≤ t_1. In each block we write the total mass as M_b = n_bT_bϱ_b, so ϱ_b ≥ 0 is the mass of a leaf divided by its time. All times of a star are positive, so every star has this form. Then either ϱ_2 = ϱ_3 + ϱ or ϱ_3 = ϱ_2 + ϱ with ϱ ≥ 0, where ϱ_2 and ϱ_3 belong to the other leaves of classes 2 and 3. The two polynomials have 22695 and 24897 terms.
- *Case 25:* the pair is in classes 1 and 2, which have no other leaves, and t_3 ≤ t_1 ≤ t_2. Either h_1 = h_2 + h or h_2 = h_1 + h with h ≥ 0. The two polynomials have 3336 and 3292 terms.

**The program.** `sim/check_rates.py` generates the list of the 28 cases by the rule of Section 3, computes R as the determinant of Section 4 with integer coefficients, and checks the conditions of this section in integers. For all cases they hold. So R ≥ 0, and by (11) m(i,j) ≤ K. ∎

The program finds the pairs, the exponents e and the weights by a search in floating point. The proof does not depend on how they are found, since the check is exact.

## 6. The constant 1 cannot be lowered

For N = 1 we have m(0,1) = K. For every N ≥ 2 there are stars as in Theorem 9 for which m(0,1)/K is as close to 1 as we like. To see this, fix π_1 and τ_1, and let the leaves 2, ..., N have equal masses and equal times that both tend to 0. Then π_0 → 1 - π_1 and K → (1-π_1)τ_1. The mean meeting times stay bounded, because m ≤ K. So (5) for i = 1 gives π_1u_1 + (1-π_1)(u_1-τ_1) → 0, that is, u_1 → (1-π_1)τ_1.

## Scope

The proof is not formalized. It uses a computer: `sim/check_rates.py` needs Python with numpy and python-flint, and it runs for about 20 seconds with about 1 GB of memory. The exact part rests on the polynomial arithmetic of python-flint and on the integers of Python. As a test, which the proof does not need, the program compares each polynomial with the right side of (11) on two random stars in rational numbers, where m and K are computed from their definitions. For stars with four or more different rates and no further condition, m(x,y) ≤ K is not proved here; the cases that are covered are in [STARS.md](STARS.md) and [SMALL.md](SMALL.md).
