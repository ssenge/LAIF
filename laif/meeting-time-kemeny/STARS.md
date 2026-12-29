# Stars

*29 December 2026*

The notation is that of [README.md](README.md). The states are a centre 0 and leaves 1, ..., N, and jumps only occur between the centre and a leaf. Let τ_i = 1/Q(i,0) be the mean time that a walk stays at the leaf i.

**Theorem 6.** We have m(x,y) ≤ K for all states x and y of a star in each of the following cases.

(a) 2π_0 + min_(i≥1) π_i ≥ 1, in particular if π_0 ≥ ½. The leaves may have any masses and any rates.

(b) All leaves have the same rate Q(i,0). The centre and the leaves may have any masses.

Case (a) contains the walk with unit jump rates on every star with edge weights, since π_0 = ½ there. For N = 1 and x ≠ y there is equality, so the constant 1 cannot be lowered. If in (b) the mass of the centre tends to 0, one gets the chains of Theorem 3.

## 1. The equations

Let i, j, k be leaves, u_i = m(0,i) and κ_i = (1-π_i)τ_i. The mean time for a round trip between 0 and i is τ_i/π_i, so by K = ½Σπ_xπ_y(E_xH_y+E_yH_x) and additivity along the edges K = Σ_iκ_i.

From the leaves i ≠ j the first jump goes to the centre, so

&emsp;m(i,j) = (τ_iτ_j + τ_iu_i + τ_ju_j)/(τ_i+τ_j). (1)

The centre jumps to j at rate π_j/(π_0τ_j). With m(i,i) = 0 this gives

&emsp;u_i/τ_i + Σ_j π_j/(π_0τ_j)·(u_i - m(i,j)) = 1. (2)

## 2. Proof of (a)

Let b_ij = 1 - π_i - π_j ≥ 0 and u_i = κ_i + D_i. For j ≠ i (1) gives (u_i - m(i,j))/τ_j = (u_i-u_j-τ_i)/(τ_i+τ_j). We multiply (2) by π_0 and use π_0 = 1 - π_i - Σ_(j≠i)π_j and π_iτ_i + (1-π_j)τ_j - π_i(τ_i+τ_j) = b_ijτ_j. The result is

&emsp;(AD)_i := (π_0+π_i)D_i/τ_i + Σ_(j≠i) π_j(D_i-D_j)/(τ_i+τ_j) = Σ_(j≠i) π_jb_ijτ_j/(τ_i+τ_j). (3)

Let s_ik = τ_iτ_k/(τ_i+τ_k) and E_i = Σ_(k≠i) b_iks_ik.

**Step 1. If D_i ≤ E_i for all i, then m ≤ K.** We have b_iks_ik ≤ (1-π_k)τ_k = κ_k. So m(0,p) = κ_p + D_p ≤ κ_p + Σ_(k≠p)κ_k = K. For leaves p ≠ q (1) gives

&emsp;(τ_p+τ_q)(K-m(p,q)) = τ_pτ_qb_pq + (τ_p+τ_q)Σ_(k≠p,q)κ_k - τ_pD_p - τ_qD_q.

In τ_pE_p + τ_qE_q the two terms with the pair {p,q} add up to (τ_p+τ_q)b_pqs_pq = τ_pτ_qb_pq, and the other terms are at most (τ_p+τ_q)Σ_(k≠p,q)κ_k. So m(p,q) ≤ K.

**Step 2. D ≤ E.** The matrix A is strictly diagonally dominant with nonpositive entries off the diagonal, so A^(-1) has nonnegative entries, and it is enough that AE ≥ AD. Fix i and let x_k = τ_k/(τ_i+τ_k). Then E_i/τ_i = Σ_(k≠i)b_ikx_k, and the right side of (3) is Σ_(k≠i)π_kb_ikx_k. For j ≠ i

&emsp;E_i - E_j = Σ_(k≠i,j) [b_ik(s_ik-s_jk) - (π_i-π_j)s_jk].

Here (s_ik-s_jk)/(τ_i+τ_j) = τ_k²(τ_i-τ_j)/((τ_i+τ_k)(τ_j+τ_k)(τ_i+τ_j)) ≥ -x_k, and s_jk/(τ_i+τ_j) ≤ x_k because (τ_j+τ_k)(τ_i+τ_j) - τ_j(τ_i+τ_k) = τ_j² + τ_iτ_k ≥ 0. So (E_i-E_j)/(τ_i+τ_j) ≥ -Σ_(k≠i,j)(b_ik+π_i)x_k. For fixed k the sum of π_j over the leaves j ≠ i, k is b_ik - π_0. Therefore (AE-AD)_i ≥ Σ_(k≠i)c_ikx_k with

&emsp;c_ik = b_ik(π_0+π_i) - (b_ik-π_0)(b_ik+π_i) - π_kb_ik = b_ik(2π_0-1+π_i) + π_0π_i ≥ 0,

where we used π_k = 1 - π_i - b_ik. ∎

## 3. Proof of (b)

We scale time so that τ_i = 1. Let w = π_0 > 0 and q = 1 + w. For N ≤ 2 the star is a birth-death chain, and Theorem 1 applies. Let N ≥ 3. Now K = Σ(1-π_i) = N - 1 + w.

**The solution.** Let F = Σπ_ju_j. By (1) m(i,j) = ½(1+u_i+u_j) for i ≠ j, and (2) becomes (q+2π_i)u_i = q - π_i + F. Put h_i = q/(q+2π_i), H = Σh_i and S = Σπ_i²/(q+2π_i). Since Σπ_i/(q+2π_i) = (1-w-2S)/q, multiplying by π_i/(q+2π_i) and summing gives F = q(1-w-3S)/(2(w+S)). With π_i/(q+2π_i) = ½(1-h_i) we get

&emsp;u_i = ch_i - ½, m(i,j) = ½c(h_i+h_j), c = (1+2w)/(2(w+S)). (4)

From 4π_i²/(q+2π_i) = 2π_i - q + qh_i it follows that 4(w+S) = q(H+2-N).

**N ≥ 4.** As h_i ≤ 1, all mean meeting times are at most c. By the Cauchy-Schwarz inequality S ≥ (1-w)²/(Nq+2(1-w)), so w + S ≥ (1+w)(1+(N-1)w)/(N+2+(N-2)w). So c ≤ K follows from

&emsp;2(N-1+w)(1+w)(1+(N-1)w) ≥ (1+2w)(N+2+(N-2)w).

The left side is 2(N-1) + 2(N²-N+1)w + 2(N²-N+1)w² + 2(N-1)w³ and the right side is N+2 + (3N+2)w + (2N-4)w². For N ≥ 4 each coefficient on the left is at least the one on the right.

**N = 3, two leaves p and r.** Let t be the mass of the third leaf, h = q/(q+2t) and s = h_p + h_r. By (4) the claim m(p,r) ≤ 2 + w is (1+2w)s ≤ (1+w)(2+w)(s+h-1), that is, (1+w+w²)s ≥ (1+w)(2+w)(1-h). By convexity s ≥ 2q/(q+1-w-t) = 2q/(2-t), and 1 - h = 2t/(q+2t). So (1+w+w²)(1+w+2t) ≥ (2+w)t(2-t) is enough. The difference of the two sides is (1+w)(1+w+w²) - 2(1-w²)t + (2+w)t² ≥ 1 - 2t + 2t² > 0.

**N = 3, centre and leaf p.** Let a = π_p, and let e be the sum of the other two h_i minus 1. By convexity e ≥ 2q/(2-a) - 1 = (2w+a)/(2-a) ≥ 0. By (4) the claim u_p ≤ 2 + w is 2(1+2w)h_p ≤ (5/2+w)(1+w)(h_p+e). It holds because (5/2+w)(1+w) - 2(1+2w) = ½ - ½w + w² > 0. ∎

## Scope

The proofs are not formalized. `sim/stars.py` compares (4) with the linear equations and tests Theorem 6 on random stars; the proofs do not depend on it. For other stars with at least 3 leaves m(x,y) ≤ K is not proved here.
