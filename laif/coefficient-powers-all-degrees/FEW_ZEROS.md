# Two distinct zeros, and the multiplicities of a first exception

Notation as in the [README](README.md): f = Σ a_j X^j of degree n, all a_j > 0, zeros -r_i with multiplicities m_i, d of them distinct. "First exception" means f, p₊ and the least degree n of Theorem 6.

## Theorem 11: two distinct zeros

**Theorem 11.** Let f have at most two distinct zeros and degree n ≤ 14. Then T_p f has n distinct real zeros for every real p ≥ 2.

Proof. For n ≤ 8 this is Theorem 5. If f has one distinct zero, or if one of the two zeros is simple, it is known in every degree (Theorem E and Lemma 0 in the files [`PROOFS.md`](../coefficient-powers-families/PROOFS.md) and [`FACTOR_THREE.md`](../coefficient-powers-families/FACTOR_THREE.md) of the families page). After scaling, f = (X+1)^m (X+c)^k with 0 < c < 1. The reversal X → 1/X exchanges m and k, so we may take m ≥ k ≥ 2.

*What is already covered.* The cases c ≥ 1/3 and c(m+1) ≥ k are Theorems 3 and 4 of `FACTOR_THREE.md`. For n = 9, 10, 11 the exponents p ≥ 2.2441, 2.5076, 2.7362 are covered by Theorem 5. For p ≥ 3 write p = p'+M with an integer M ≥ 1 and 2 ≤ p' < 3, and a_j = binom(n,j)q_j. Multiplying the coefficients of a polynomial of degree n with only real zeros by binom(n,j) or by q_j keeps all zeros real, by the classical theorem on such products, and the zeros stay distinct by Lemma 0 of `FACTOR_THREE.md`. So p follows from p'.

*What remains* is the set of (c,p) with 0 < c < min(1/3, k/(m+1)) and 2 ≤ p ≤ p1, where p1 = 2.2442, 2.5077, 2.7363 for n = 9, 10, 11 and p1 = 3 for n = 12, 13, 14. It is enough to find ρ_1 < ... < ρ_(n-1) with (-1)^j T_p f(-ρ_j^p) > 0. Together with the signs at 0 and at -∞ this gives n sign changes. The condition is

&emsp;Σ_i (-1)^(i-j) (a_i ρ_j^i/(a_j ρ_j^j))^p > 0 for j = 1, ..., n-1.

*Boxes.* [`sim/two_zeros.py`](sim/two_zeros.py) divides the rectangle of the (log c, p) with c ≥ cmax into boxes. For each box it fixes numbers ρ_j; how they are found plays no role for the proof. It checks their order and bounds the sums from below on the whole box in ball arithmetic: value at the centre, plus the enclosures of the two partial derivatives over the box times the distances from the centre.

*Small c.* For 0 < c ≤ cmax ≤ 3·10^(-4) the zeros have two separate scales. At ρ of order 1 the coefficients with i < k tend to 0 for c → 0. Normalize the sums by the value a_j(0) > 0 instead of a_j(c), which does not change signs. With u ≤ U the bounds of a term for c in [0,cmax], |U^p-u^p| ≤ 4 max(1,U)^3 (U-u) for 2 ≤ p ≤ 3 bounds the effect of c uniformly. This gives the indices j = k, ..., n-1 with ρ_j ≥ e^(-4). The same with m and k exchanged gives, after the reversal, the indices j = 1, ..., k with ρ_j ≤ c e^4 < e^(-4), so the order is right (one of the two points for j = k is used).

All 27 pairs (m,k) with 9 ≤ m+k ≤ 14 are finished, with 198637 boxes in total for c ≥ cmax. `python two_zeros_all.py 9 10 11 12 13 14` runs them; a call stops after a minute, and the next call continues from there. It needs python-flint and numpy. ∎

## Theorem 12: multiplicities of a first exception

**Theorem 12.** In Theorem 6, f has a zero of multiplicity at least 3, or all its zeros are double except one simple zero (n odd) or two simple zeros (n even). In particular f is not the square of a polynomial with simple zeros.

Proof. Suppose that all m_i ≤ 2. Scale X so that T_p f, p = p₊, has the zero -1 of multiplicity μ ≥ 2, and put L(h) = Σ_j (-1)^j a_j^(p-1) h_j. By (3.1) in [`EXTREMAL.md`](EXTREMAL.md)

&emsp;a_k^(p-1) = e(k) = Σ κ_i r_i^k for k = 0, ..., n,

with the sum over the double zeros and real κ_i.

*μ ≥ 3.* Split one double zero: f_ε = f-ε²f/(X+r_i)² has the zeros -r_i±ε instead. If L(f/(X+r_i)²) ≠ 0, the zeros of T_p f_ε near -1 satisfy x^μ = c0 ε²(1+o(1)) with c0 ≠ 0, x the distance from -1, so at least one of them is not real. But p is the largest failing exponent and T_q f_ε has only real zeros for q > p, so T_p f_ε has only real zeros. Hence L(f/(X+r_i)²) = 0, that is κ_i = 0, for every i. This contradicts e(k) > 0.

*μ = 2.* By Proposition 5 (i) of `EXTREMAL.md` there is a fixed sign sg with sg·κ_i(-1)^(M_i) ≥ 0, where M_i is the sum of the m_j over all r_j ≤ r_i. The parity of M_i is that of the number of simple zeros with r_j < r_i. If all M_i had the same parity, all κ_i would have the same sign, and it would be positive as e(k) > 0. Then e(k)² ≤ e(k-1)e(k+1) by the Cauchy-Schwarz inequality. But a_k² > a_(k-1)a_(k+1) by Newton's inequalities, a contradiction. So the parity changes, and f has at least one simple zero.

*Counting.* Let S and D be the numbers of simple and double zeros. Then n = S+2D, and S+D ≤ floor(n/2)+1 by Theorem 6. So S ≤ 1 if n is odd and S ≤ 2 if n is even. As S ≥ 1 and S has the parity of n, S = 1 or S = 2. ∎
