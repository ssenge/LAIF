# Stars

*29 December 2026*

The notation is that of [README.md](README.md). The states are a centre 0 and leaves 1, ..., N, and jumps only occur between the centre and a leaf. Let τ_i = 1/Q(i,0) be the mean time that a walk stays at the leaf i.

**Theorem 6.** We have m(x,y) ≤ K for all states x and y of a star in each of the following cases.

(a) 2π_0 + min_(i≥1) π_i ≥ 1, in particular if π_0 ≥ ½. The leaves may have any masses and any rates.

(b) All leaves have the same rate Q(i,0). The centre and the leaves may have any masses.

(c) No τ_i is larger than K/4. The centre and the leaves may have any masses.

Case (a) contains the walk with unit jump rates on every star with edge weights, since π_0 = ½ there. For N = 1 and x ≠ y there is equality, so the constant 1 cannot be lowered in (a) and (b). In (c) it is not claimed to be the best constant. If in (b) the mass of the centre tends to 0, one gets the chains of Theorem 3. Case (c) contains every star in which max τ_i ≤ r·min τ_i and N ≥ 4r + 1, because K ≥ (N-1)·min τ_i.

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

## 4. Proof of (c)

We scale time so that max τ_i = 1, so K ≥ 4. Put τ_0 = 0 and u_0 = 0. In this section all sums over l include the centre l = 0, and the letters c and w have a new meaning. Let

&emsp;F = Σ_lπ_lu_l, β = Σ_lπ_lτ_l, γ = Σ_lπ_l²τ_l, c = (1-β/2)², d_l = u_l - F,

let η be the largest mass of a leaf and V the largest mean meeting time. As 0 ≤ β ≤ 1, we have c = 1 - β + β²/4 ≤ 1 - ¾β ≤ 1. For a leaf i let x_il = τ_i/(τ_i+τ_l), so x_i0 = 1 and x_ii = ½. By (1), (u_i-m(i,j))/τ_j = (u_i-u_j-τ_i)/(τ_i+τ_j) for leaves j ≠ i. So (2), multiplied by π_0τ_i, is

&emsp;π_iu_i + Σ_(l≠i) π_lx_il(u_i-u_l-τ_i) = 0. (5)

**Step 1. We have 2F ≤ K + γ.** Let z_i = u_i - ½τ_i for the leaves i. We divide (5) by τ_i and get

&emsp;(π_0+π_i)z_i/τ_i + Σ_j π_j(z_i-z_j)/(τ_i+τ_j) = ½ - π_i,

where j runs over the leaves other than i. We multiply by π_iz_i and add over i. The double sum becomes ½Σπ_iπ_j(z_i-z_j)²/(τ_i+τ_j) ≥ 0. So the numbers q_i = π_iz_i satisfy Σq_i²/τ_i ≤ Σ(½-π_i)q_i. Since q_i²/τ_i ≥ (1-π_i)q_i - ¼(1-π_i)²τ_i, it follows that Σq_i ≤ ½Σ(1-π_i)²τ_i. Hence F = Σq_i + ½β ≤ ½Σ(1-π_i+π_i²)τ_i = ½(K+γ).

**Step 2. We have d_l ≤ 1 - β + τ_l for all l.** Fix a leaf i, and let a = τ_i, W = Σ_lπ_lx_il and w = a/(1+a). We add ½π_iu_i to both sides of (5) and get u_i(W+π_i) = a(W-½π_i) + Σ_lπ_lx_ilu_l, so u_i ≤ a + Σ_lπ_lx_ilu_l/W. As Σ_lπ_ld_l = 0,

&emsp;d_i ≤ a + (1/W)Σ_lπ_l(x_il-w)d_l, where x_il - w = x_il(1-τ_l)/(1+a) ≥ 0. (6)

Let μ be the maximum of d_l - τ_l over the leaves, attained at i. If μ < 0, the claim is clear for the leaves. If μ ≥ 0, then d_l ≤ μ + τ_l also for l = 0, since d_0 = -F ≤ 0. By (6) μW ≤ μ(W-w) + Σ_lπ_l(x_il-w)τ_l, and (x_il-w)τ_l = w(1-τ_l)τ_l/(a+τ_l) ≤ w(1-τ_l). So μ ≤ Σ_lπ_l(1-τ_l) = 1 - β. For l = 0 the claim is clear, since d_0 ≤ 0.

**Step 3. We have V ≤ F + ½(3+c).** By Step 2 (1-τ_l)d_l ≤ (1-τ_l)(1-β+τ_l) ≤ c. So (6) gives d_i ≤ a + c/(1+a) for each leaf i with a = τ_i. The right side is convex in a, so it is at most max(c, 1+½c) ≤ ½(3+c). This settles the pairs (0,i). For two leaves i and j with a = τ_i and a' = τ_j, (1) gives m(i,j) - F = (aa' + ad_i + a'd_j)/(a+a'). So it is enough that

&emsp;aa' + a² + a'² + ca/(1+a) + ca'/(1+a') - ½(3+c)(a+a') ≤ 0 for a, a' ∈ [0,1].

The left side is convex in a and in a', because 2 - 2c/(1+a)³ ≥ 0. So its maximum is attained at a corner. The values are 0 at (0,0) and (1,1), and -½ at (1,0) and (0,1).

**Step 4. The end.** If η ≤ ¾, then γ ≤ ¾β, and Steps 1 and 3 give

&emsp;V ≤ ½(K+¾β) + ½(4-¾β) = ½K + 2 ≤ K.

Let η > ¾, let k be the leaf with π_k = η, and let e = 1 - η. Let S = Σ_(l≠k)π_lx_kl ≤ e. As u_l ≤ V and τ_k ≤ 1, (5) gives u_k(η+S) ≤ S(1+V), so u_k ≤ e(1+V). Hence F ≤ ηu_k + eV ≤ eη + (1-η²)V. With Step 3 and c ≤ 1 we get V ≤ 2 + eη + (1-η²)V, that is, V ≤ 2/η² + 1/η - 1 < 35/9 < 4 ≤ K. ∎

## Scope

The proofs are not formalized. `sim/stars.py` compares (4) with the linear equations and tests the three cases of Theorem 6 on random stars; the proofs do not depend on it. Stars with at most 5 leaves are treated without any condition in [SMALL.md](SMALL.md), and stars whose leaves have at most three different rates in [RATES.md](RATES.md). For other stars m(x,y) ≤ K is not proved here.
