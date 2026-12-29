# Prefix signing of ℓ1-bounded vectors in two coordinates: the exact constant is 3/2

## Result

| Problem | Previous best bound | Our bound | Status |
|---|---|---|---|
| Prefix Beck-Fiala problem with sparsity two, restricted to vectors with two coordinates: the smallest D such that for every finite sequence of vectors v_1, ..., v_n in R² with ℓ1 norm at most 1 there are signs ε_i with every prefix sum Σ_{i≤k} ε_i v_i of ℓ∞ norm at most D | The general question, whether the discrepancy of sparsity-two vectors is bounded by a constant, is open [1]; lower bounds of 2 are known for many coordinates [2]. For two coordinates, the planar sign-sequence bound of [3] (constant at most 2 in any normed plane) gives D(2) ≤ 2 | D = 3/2 exactly: an upper bound of 3/2 for every finite sequence, and for every c < 3/2 a sequence for which every choice of signs has a prefix of ℓ∞ norm above c | Proof.paper |
| The same constant D(3) for vectors in R³ | D(3) ≥ D(2) = 3/2 (below) | D(3) ≥ 49/32 = 1.53125, as a supremum, so D(3) > D(2); no upper bound is claimed | Proof.paper |

The question for an unbounded number of coordinates stays open. The exact value is determined for two coordinates only; for three coordinates a lower bound is shown below.

## Setting

For vectors v_1, ..., v_n ∈ R^m with ‖v_i‖_1 ≤ 1, the prefix Beck-Fiala problem asks for signs ε_i ∈ {+1, −1} that keep all prefix sums small in ℓ∞ norm. A conjecture of [1] says that the best bound is a constant when every vector has at most two nonzero entries. For m = 2 every vector of ℓ1 norm at most 1 has at most two nonzero entries, so this is the sparsity-two problem with two coordinates. Write |u| for the ℓ1 norm, and let D(2) be the smallest D that works for all n and all sequences.

**Theorem.** D(2) = 3/2.

For comparison, the sign-sequence constant of a normed plane is at most 2, and this is attained for the ℓ1 and the max norm [3]. In that setting the vectors and the prefix sums are measured in the same norm. Here the vectors have ℓ1 norm at most 1 and the prefix sums are measured in ℓ∞ norm, which in the plane is a different norm (a rotated and scaled copy of the ℓ1 norm); this is what lowers the constant from 2 to 3/2. Applying [3] to the max norm gives D(2) ≤ 2, since the ℓ1 ball lies in the ℓ∞ ball. The invariant used below is in the spirit of the trapping families of [3].

## Lower bound

Let 0 < g < 1 and s = (1 − g)/2. Take v_1 = (s, 0), and after it the vectors w_k = (1 − g, (−1)^k g) for k = 1, ..., K, where K g ≥ 3s. All have ℓ1 norm at most 1.

Suppose some choice of signs keeps all prefixes at ℓ∞ norm at most C < 3s. We claim that after v_1, w_1, ..., w_k the prefix sum is, up to a global sign, ((−1)^k s, k g).

For k = 0 the sum is ±(s, 0). Assume it is ±((−1)^k s, k g), and by the global symmetry take the + sign. Adding ε w_{k+1}, whose first coordinate is 1 − g = 2s, gives first coordinate (−1)^k s + 2εs. For ε = (−1)^k this has absolute value 3s > C, which is not allowed. For ε = −(−1)^k it equals (−1)^{k+1} s, and the second coordinate becomes k g − (−1)^k (−1)^{k+1} g = (k + 1) g. This proves the claim.

At k = K the second coordinate is K g ≥ 3s > C, a contradiction. So every choice of signs has a prefix of ℓ∞ norm at least 3s = 3(1 − g)/2. Given c < 3/2, choose g with 3(1 − g)/2 > c. Hence D(2) ≥ 3/2.

## Upper bound

Let Q = [−3/2, 3/2]². Define R_0 = {0} and R_{k+1} = {p ± v_{k+1} : p ∈ R_k} ∩ Q. Then R_k is the set of signed sums of v_1, ..., v_k all of whose prefixes lie in Q. It suffices to show R_n ≠ ∅ for every sequence.

Call a pair (a, b) of vectors in R² **good** if |a|, |b| ≤ 1 and |a_c| + |b_c| ≤ 3/2 for c = 1, 2. For a good pair all four points ±a ± b lie in Q, since the largest absolute value of coordinate c among them is |a_c| + |b_c|.

**Claim.** For every k there is a good pair (a, b) with all four points ±a ± b in R_k.

For k = 0 take a = b = 0. Assume (a, b) serves k and let v = v_{k+1}, |v| ≤ 1. Every point of (±a ± b ± v) ∩ Q lies in R_{k+1}. So it suffices to find a good pair (a', b') such that each of the four points ±a' ± b' has the form ±a ± b ± v. Then these points are in Q because the pair is good, hence in R_{k+1}. The choice b' = 0 is allowed.

The three vectors a, b, v in R² are linearly dependent. Divide a nontrivial relation by a coefficient of largest absolute value, then rename and flip signs. This does not change the set of points ±a ± b ± v. We get {x, y, z} = {a, b, v} up to signs, all of ℓ1 norm at most 1, with

  x = A y + B z, 0 ≤ B ≤ A ≤ 1.

Zero vectors, parallel vectors and ties cause no exception. In every case below each of a, b, v is used exactly once with coefficient ±1, so the four points of the new pair are among ±a ± b ± v.

**Case 1: A + B ≥ 1.** Take a' = x − y − z = −(1 − A) y − (1 − B) z and b' = 0. Then |a'| ≤ 2 − A − B ≤ 1, so both loads are at most 1 and the pair is good.

**Case 2: A + B < 1.** Then B < 1/2, and x − y = −(1 − A) y + B z has norm at most 1 − A + B ≤ 1. If the pair (x − y, z) is good, take it. Otherwise one coordinate, say the first (swapping the coordinates is a symmetry; if both fail, either may be chosen, since every subcase below bounds both loads of the new pair), has |x_1 − y_1| + |z_1| > 3/2. Put Y = |y_1|, Z = |z_1| and m = min(Y, Z). Since the norms are at most 1, |y_2| ≤ 1 − Y and |z_2| ≤ 1 − Z.

*Case 2a: y_1 z_1 ≥ 0.* Then |x_1 − y_1| ≤ max((1 − A) Y, B Z). As B Z + Z < 3/2 we get (1 − A) Y + Z > 3/2. Hence Y > 1/2, Z > 1/2, A < 1/2 and A Y < Y + Z − 3/2 ≤ m − 1/2. Take the pair (x, y − z).
- Norm: |y − z| ≤ |Y − Z| + (1 − Y) + (1 − Z) = 2 − 2m < 1.
- Load 1: at most A Y + B Z + |Y − Z| < (m − 1/2) + 1/2 + |Y − Z| = max(Y, Z) ≤ 1.
- Load 2: at most A(1 − Y) + B(1 − Z) + (2 − Y − Z) < 1/4 + 1/4 + 1/2 = 1.

Otherwise y_1 z_1 < 0, so |x_1 − y_1| = (1 − A) Y + B Z and

  (∗) (1 − A) Y + (1 + B) Z > 3/2.

*Case 2b: m ≥ 1/2.* Take the pair (x, y + z).
- Norm: |y + z| ≤ |Y − Z| + 2 − Y − Z = 2 − 2m ≤ 1.
- Load 1: |A Y − B Z| + |Y − Z| ≤ 1 + 1/2.
- Load 2: at most A(1 − Y) + B(1 − Z) + (2 − Y − Z) ≤ (A + B)/2 + 1 < 3/2.

*Case 2c: Z < 1/2.* By (∗), (1 − A) Y > 3/2 − (1 + B)/2 = 1 − B/2 ≥ 1 − A/2 ≥ 1 − A, and 1 − A > 0, so Y > 1. This is impossible.

*Case 2d: Y < 1/2 ≤ Z.* Take a' = x − y − z and b' = 0. The first coordinates of (1 − A) y and (1 − B) z have opposite signs, so |a'| ≤ (2 − A − B) − 2 min((1 − A) Y, (1 − B) Z). By (∗) and Z ≤ 1, (1 − A) Y > 3/2 − (1 + B) = 1/2 − B ≥ (1 − A − B)/2, using B ≤ A. As Z ≥ 1/2, (1 − B) Z ≥ (1 − B)/2 ≥ (1 − A − B)/2. So |a'| ≤ 1, both loads are at most 1, and the pair is good.

The cases are exhaustive: y_1 z_1 ≥ 0 is 2a, and y_1 z_1 < 0 splits into m ≥ 1/2 (2b), Z < 1/2 (2c) and Y < 1/2 ≤ Z (2d). This proves the claim. Since R_n contains the four points ±a ± b, it is nonempty, so some choice of signs has all prefixes in Q. Hence D(2) ≤ 3/2. ∎

## Three coordinates: D(3) ≥ 49/32

Let D(3) be the same constant for vectors in R³. Then D(3) ≥ 49/32 = 1.53125, so D(3) > D(2).

Take 1/2 < u < 1, 0 < g < 1, 0 < c < 1, s = (1 − g)/2, and
- v = (s, 0, 0) and w_k = (1 − g, 0, (−1)^k g) for k = 1, ..., K with K g ≥ 49/32,
- d = (1 − u, −u, 0) and the block B = d, (1 − c) d, d, (1 − c) d, ... (the inner scalar sequence is 1, 1 − c, 1, 1 − c, ...) with L pairs, L c ≥ 2.

The sequence is v, B, w_1, B, w_2, B, ..., w_K, B. All ℓ1 norms are at most 1, and every vector has at most two nonzero entries.

**Claim.** Every choice of signs has a prefix of ℓ∞ norm at least M = 3us + u(1 − u)(2 − c). Note that M ≤ 3u/2 + 2u(1 − u) ≤ 49/32.

*Proof.* Suppose all prefixes have ℓ∞ norm at most C < M. Put H(x, y, z) = u x + (1 − u) y. Then H(d) = 0, and v, w_k have y = 0. So H is constant on each block, and there H = u X, where X is the signed sum of the first coordinates of v and of the w's used so far.

(i) *Range inside a block.* Inside a block the prefix sums are (start) + t d. If the two signs of some pair agree, t changes by 2 − c over that pair. If all pairs have opposite signs but two neighbouring signs from different pairs agree, t changes by 2 − c over those two steps. Otherwise the signs alternate along the whole block and t changes by L c ≥ 2 in total. In every case t, and hence y = (start) − u t, has range at least u (2 − c). Since |y| ≤ C, some prefix in the block has y ≤ C − u (2 − c), and some has y ≥ −(C − u (2 − c)); there |x| ≤ C. Hence |H| ≤ u C + (1 − u)(C − u (2 − c)) = C − u (1 − u)(2 − c) < 3us, that is |X| < 3s.

(ii) *Lock.* X starts at ±s and each w_k changes it by ±2s, so X is an odd multiple of s. By (i), X = ±s after every w_k. So the sign of each w_k is forced, and up to a global sign the third coordinate after w_k equals k g (the computation of the two-coordinate lower bound; the blocks do not change it).

(iii) After w_K the third coordinate has absolute value K g ≥ 49/32 ≥ M > C, a contradiction. ∎

As g, c → 0 the bound M tends to 3u/2 + 2u(1 − u) = 7u/2 − 2u², which is largest at u = 7/8 and equals 49/32. So for every η > 0 there is a sequence in R³ for which every choice of signs has a prefix of ℓ∞ norm at least 49/32 − η; the value 49/32 is a supremum and is not claimed to be attained. This is the composition of two sequences with the two ℓ1-preserving maps of [2], with ratio λ = 1/7 (u = 7/8). The outer sequence is the two-coordinate sequence above, which forces a prefix of norm arbitrarily close to 3/2 when started at 0; only its lock coordinate is split in two, and since K can be taken as large as needed the third coordinate needs no further pairing, so three coordinates suffice.

Exact checks (exact dynamic programming over all signs): with unit 1/16 (u = 3/4, g = 1/4, c = 1/2, L = 4, K = 8) the value of the sequence is exactly 9/8, equal to M (`sim/three_coordinates_dp.py`, which also treats unit 1/32). With unit 1/12800 and u = 7/8, g = 1/80, c = 1/10, L = 22, K = 124 (5625 vectors, K g = 1.55) the value is exactly 19280/12800 = 241/160 = 1.50625, above 3/2 (`sim/three_coordinates_certificate.py`: the box 19279/12800 is left empty after step 5463, the box 19280/12800 is not).

## Checks

All checks use exact rational arithmetic; the scripts are in `sim/`.
- `sim/lower.py`: the lower-bound family for g = 1/2, 1/3, 1/4, 1/5, 1/10, 1/25, 1/50, by exact dynamic programming over all signs. The value is exactly 3(1 − g)/2 each time, for example 27/20 at g = 1/10 (n = 15) and 147/100 at g = 1/50 (n = 75).
- `sim/lemma.py`: the induction step of the upper bound, coded case by case with every inequality asserted, on all triples up to sign on the grids with denominators 1 to 4 and on over 600,000 random rational triples. Cases 1, 2, 2a, 2b and 2d occur; 2c never does.
- `sim/game.py`: the complete reachable-set search on the grids with denominators 1 to 4: the set of states closes, so no sequence of any length on these grids has value above 3/2. The worst value on the grid with denominator 4 is exactly 5/4.

## Scope and limits

- The exact value is for two coordinates and ℓ1 norm at most 1 (equivalently, sparsity at most two in R²). For three coordinates only the lower bound 49/32 is shown; the exact value of D(3) is not determined. The question for many coordinates is not touched.
- Whether some finite sequence has value exactly 3/2 is not determined; the lower bound approaches 3/2 from below.
- The signs may depend on the whole sequence; the result says nothing about online sign choices.

## References

[1] N. Bansal, L. Rohwedder, O. Svensson. Flow time scheduling and prefix Beck-Fiala. STOC 2022, arXiv:2202.02217; SIAM Journal on Computing, 2024.
[2] B. Cookson, N. Shah. The ℓ1 prefix Beck-Fiala conjecture is false. arXiv:2612.08645.
[3] B. Lund, A. Magazinov. The sign-sequence constant of the plane. Acta Mathematica Hungarica 151, 2017, arXiv:1510.04536.
