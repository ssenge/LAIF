# Noise on a subset of the sites: decay at a rate independent of the system size

Labels: PROVED (all steps below), NUMERICAL, OPEN. Numbers in brackets refer to the list at the end.

**Taken from earlier work.** From [1]: the splitting into an undamped part g and a damped part y, the averaged observation operator, the use of sectors of "active" quiet regions, a compensator for the inner motion, and the layer-removal argument on chains. In [1] the full Hamiltonian is bounded by its norm (order N) and the compensator term by a product of norms (order √N); this is where the factor N² comes from. Here both corrections are written with the *number operator of non-trivial cells* on the whole operator space, noisy cells included. Then only commutators of local superoperators appear, and Lemma 2 bounds them independently of N. The general method of a modified norm is older, see [2], [3]. For the graph rule in Proposition 4 see the credit there.

## 0. Setting
Finite set of sites, finite local dimensions. The sites are partitioned into **cells**: noisy cells j ∈ S, and noise-free ("quiet") **regions** r ∈ R. There is at least one of each. (Without quiet regions 𝒟 ≥ γ̂ on traceless operators and the decay rate is trivially γ̂.) Operators x with inner product <x,y> = tr(x†y)/dim, norm ||.||; ||.||_op is the operator norm. For a cell c let E_c x = (tr_c x)/d_c ⊗ 1, n_c = 1 - E_c. The n_c are commuting orthogonal projections. Put

    𝒩 = Σ_{c ∈ S∪R} n_c,      P = Π_{j∈S} E_j,   Q = 1-P.

𝒩 counts the cells on which an operator is non-trivial; 𝒩 ≥ 1 on traceless operators. Ran P = operators supported on the quiet regions.

**Hamiltonian.** H = H_R + H_∂ + H_S:
- H_R = Σ_r H_r, H_r on region r, arbitrary;
- H_S = Σ_e h_e, e = one noisy cell or a pair of noisy cells;
- H_∂ = Σ_{(j,r)} h_{jr}, h_{jr} = Σ_α s_{jα} V^r_{jα}, where (s_{jα})_α are Hermitian traceless operators on cell j, orthonormal in <.,.>, and V^r_{jα} are Hermitian and traceless on region r.

There is no term that contains two regions, or a noisy cell and two regions at once. (One-cell terms belong to H_R or H_S. For qubits with pair interactions: noisy cell = one noisy site, regions = connected components of the quiet sites, s = Pauli matrices.) Call j and r adjacent if h_{jr} ≠ 0; N(j) = set of regions adjacent to j, N(r) = set of noisy cells adjacent to r. V_{jα} = Σ_r V^r_{jα}.

**Noise.** 𝒟 = Σ_j 𝒟_j, 𝒟_j acts on cell j, is self-adjoint, and γ̂ n_j ≤ 𝒟_j ≤ Γ̂ n_j with 0 < γ̂ ≤ Γ̂. Depolarising noise γ_j Σ_a(x - σ_a x σ_a): 𝒟_j = 4γ_j n_j.

    L x = i[H,x] - 𝒟x.   (States: H replaced by -H. The two generators are adjoint to each other, so ||e^{tL}|| on traceless operators is the same for both, and every norm bound below holds for both.)

L preserves the traceless operators; from now on x is traceless. ad_A x = [A,x]; ad_A is self-adjoint for Hermitian A.

**Basic fact (0.1).** If A is supported on a set Y of cells and n_Y := 1 - Π_{c∈Y}E_c, then ad_A = n_Y ad_A = ad_A n_Y (ad_A annihilates operators trivial on Y; the partial trace over Y of a commutator with A is 0). For one cell: ad_A commutes with every n_c. For Y = {c,c'}: ad_A commutes with n_{c''}, c'' ∉ Y, and maps the range of n_Y, on which n_c+n_{c'} ∈ {1,2}, to itself; so it changes 𝒩 by -1, 0 or 1.

Consequences. ad_{H_R} commutes with all n_c and with P, 𝒩, 𝒟. ad_{H_S}P = P ad_{H_S} = 0. P ad_{H_∂} P = 0, since tr s_{jα} = 0. Let C := ad_{H_∂} on Ran P:

    C u = Σ_{jα} s_{jα} ⊗ [V_{jα},u],   ||Cu||² = Σ_{jα} ||[V_{jα},u]||² = <u,𝒜u>,   𝒜 := Σ_j 𝒜_j,  𝒜_j := Σ_α (ad V_{jα})².     (0.2)

𝒜_j is defined on all operators; it acts on the regions in N(j) only. By (0.1) each ad V^r_{jα} commutes with all n_c; so 𝒜_j commutes with all n_c, hence with P, 𝒩, 𝒟.

**Averages.** For T > 0 let 𝒜_{j,s} = e^{-is ad_{H_R}} 𝒜_j e^{is ad_{H_R}} (also acting on N(j) only, because e^{is ad_{H_R}} is a product over regions), 𝒜_s = Σ_j 𝒜_{j,s},

    𝒜̄ = (1/T)∫_0^T 𝒜_s ds,    K = Σ_j K_j,  K_j = -(1/T)∫_0^T (T-s) 𝒜_{j,s} ds ≤ 0.

All commute with all n_c, with P, 𝒩 and 𝒟. From d𝒜_s/ds = [𝒜_s, i ad_{H_R}], by integration by parts,

    [K, i ad_{H_R}] = -(1/T)∫_0^T (T-s) (d𝒜_s/ds) ds = 𝒜 - 𝒜̄.      (0.3)

**Observability hypothesis (O).** There are T, κ > 0 with 𝒜̄ ≥ κ𝒩 on the traceless part of Ran P, that is

    (1/T)∫_0^T Σ_{jα} ||[V_{jα}, e^{is ad_{H_R}}u]||² ds ≥ κ <u,𝒩u>.

**Local constants.** p_j = |N(j)|; β_e = ||ad_{h_e}|| = difference of the largest and smallest eigenvalue of h_e;
- Λ = max_r Σ_{j∈N(r)} p_j ||Σ_α (ad V^r_{jα})²||;  Λ₁ = the same with [H_r,V^r_{jα}] (times i) in place of V^r_{jα};
- h = max_j ||Σ_r h_{jr}||_op;  b_S = max_{j} Σ_{e ⊂ S, e∋j} β_e;  b = max_c Σ_{e∋c} β_e over the terms of H_∂ and H_S;
- b₂ = max_c Σ 2||K_j||β_e over pairs (j,e), e = (j',r) a term of H_∂ with r ∈ N(j), c ∈ N(j)∪{j'};
- k̂ = TΛ/2;  θ = (2+√2) b₂ + (1+√2) k̂ b;
- M = √Λ₁ + √2 Λ + (2h + √2 b_S + Γ̂)√Λ + 2θ;   B = 2k̂ + ( M²/(2κ) + 2Λ + θ )/γ̂.

If every cell interacts with at most Δ others and all ||h_e||_op, ||H_r||_op ≤ J₀, all of these are bounded in terms of Δ, J₀, T (and Γ̂ for M).

## 1. Three lemmas
**Lemma 1 (PROVED).** On all operators 0 ≤ 𝒜_s ≤ Λ𝒩, so 0 ≤ 𝒜̄ ≤ Λ𝒩 and 0 ≤ -K ≤ k̂𝒩. Also Σ_{jα}||[[H_R,V_{jα}],x]||² ≤ Λ₁<x,𝒩x>. In particular κ ≤ Λ.
*Proof.* By Cauchy-Schwarz <x,𝒜x> ≤ Σ_j p_j Σ_{r∈N(j)} Σ_α ||[V^r_{jα},x]||² = Σ_r Σ_{j∈N(r)} p_j <n_r x, Σ_α(ad V^r_{jα})² n_r x> ≤ Λ Σ_r||n_r x||² ≤ Λ<x,𝒩x>. Conjugation by e^{is ad_{H_R}} preserves this since it commutes with 𝒩. Integrate with weights 1/T and (T-s)/T. Second claim: [H_R,V_{jα}] = Σ_r[H_r,V^r_{jα}], and i times it is Hermitian on single regions; same proof. ∎

**Lemma 2 (local sums) (PROVED).** Let b_i be superoperators, Y_i sets of cells, b_i = n_{Y_i} b_i = b_i n_{Y_i}, and β = max_c Σ_{i: c∈Y_i} ||b_i||. Then |<w,Σ_i b_i x>| ≤ β <w,𝒩w>^{1/2}<x,𝒩x>^{1/2}. So the part of Σ b_i that maps 𝒩 = n to 𝒩 = n' has norm ≤ β√(nn').
*Proof.* |<w,b_i x>| ≤ ||b_i|| ||n_{Y_i}w|| ||n_{Y_i}x||. Sum with Cauchy-Schwarz, and use Σ_i ||b_i|| n_{Y_i} ≤ Σ_i ||b_i|| Σ_{c∈Y_i} n_c ≤ β𝒩. ∎

**Lemma 3 (PROVED).** Let a = ad_{H_∂}+ad_{H_S}. On traceless operators:
(i) ||[K𝒩^{-1}, a]|| ≤ θ;
(ii) for traceless u ∈ Ran P, with v = C𝒩^{-1}u: ||v|| ≤ √Λ||u||; ||𝒟v|| ≤ Γ̂√Λ||u||; ||ad_{H_S}v|| ≤ √2 b_S√Λ||u||; ||ad_{[H_R,H_∂]}𝒩^{-1}u|| ≤ √Λ₁||u||; ||Q ad_{H_∂}v|| ≤ (√2Λ + 2h√Λ)||u||.

*Proof of (i).* By (0.1) a = a₊+a₀+a₋, where a_k raises 𝒩 by k. K and 𝒩 commute, so [K𝒩^{-1},a_k] = [K,a_k]𝒩^{-1} + K[𝒩^{-1},a_k].
First term. K_j commutes with ad_{h_e} unless e = (j',r) with r ∈ N(j). [K_j,ad_{h_e}] satisfies the hypothesis of Lemma 2 with Y = N(j)∪{j'} (both factors annihilate operators trivial on Y and have range in Ran n_Y), norm ≤ 2||K_j||β_e. So [K,a] obeys Lemma 2 with β = b₂, and since K preserves 𝒩, [K,a_k] is its part of shift k. From 𝒩 = n to n+k the norm of [K,a_k]𝒩^{-1} is ≤ b₂√((n+k)/n) ≤ √2 b₂ for k = 1, ≤ b₂ for k = 0,-1. Different n are mapped to different n+k, so this bounds the whole norm. Sum: (2+√2)b₂.
Second term. On 𝒩 = n, [𝒩^{-1},a_k] = (1/(n+k) - 1/n)a_k = -k a_k/(n(n+k)). By Lemma 2, ||a_k|| ≤ b√(n(n+k)) there, and ||K|| ≤ k̂(n+k) on 𝒩 = n+k. Product ≤ k̂b√((n+k)/n) for k = ±1, 0 for k = 0. Sum ≤ (1+√2)k̂b.

*Proof of (ii).* ||C𝒩^{-1}u||² = <𝒩^{-1}u,𝒜𝒩^{-1}u> ≤ Λ<u,𝒩^{-1}u> ≤ Λ||u||².
v = Σ_j v_j, v_j = Σ_α s_{jα}⊗[V_{jα},𝒩^{-1}u] is non-trivial on the noisy cell j and on no other noisy cell; the v_j are orthogonal and 𝒟v = Σ𝒟_jv_j.
ad_{H_S}v: Lemma 2 with 𝒩_S = Σ_{j∈S}n_j instead of 𝒩 (same proof) and β = b_S; on v 𝒩_S = 1, on the image 𝒩_S ≤ 2.
[H_R,H_∂] = Σ s_{jα}[H_R,V_{jα}]; orthogonality of the s_{jα} and Lemma 1.
Last bound. H_∂ = Σ_k h_k, h_k = Σ_β s_{kβ}V_{kβ}. Put u' = 𝒩^{-1}u, w_{jα} = [V_{jα},u'].
 Part k ≠ j: Σ_{j<k,αβ} s_{jα}s_{kβ} ([V_{kβ},w_{jα}]+[V_{jα},w_{kβ}]), orthogonal terms; norm² ≤ 2Σ_{jα}Σ_{kβ}||[V_{kβ},w_{jα}]||² ≤ 2ΛΣ_{jα}<w_{jα},𝒩w_{jα}> = 2ΛΣ_{jα}||[V_{jα},𝒩^{1/2}u']||² ≤ 2Λ²||𝒩u'||² = 2Λ²||u||². (ad V_{jα} commutes with 𝒩.)
 Part k = j: Σ_j Q ad_{h_j}v_j. The j-th term is non-trivial on the noisy cell j only, so the terms are orthogonal: norm² ≤ Σ_j(2h)²||v_j||² ≤ 4h²Λ||u||². ∎

## 2. Main theorem
**Theorem 1 (PROVED).** Under (O), for every traceless x and t ≥ 0

    ||e^{tL}x|| ≤ √5 e^{-νt}||x||,     ν = κ/(5B).

So gap(L) ≥ ν, and ν depends on local data only, not on N.

*Proof.* x(t) = g+y, g = Px, y = Qx, q² = <y,𝒟y> ≥ γ̂||y||². Using section 0,

    g' = i ad_{H_R}g + iP ad_{H_∂}y,     y' = iCg + iQ ad_H y - 𝒟y,     (½||x||²)' = -q².

*First corrector.* F = Re<iC𝒩^{-1}g, y>. In F' the terms are:
 1. <iC𝒩^{-1}g, iCg> = <g,𝒜𝒩^{-1}g>.
 2. Re<iC𝒩^{-1}g, iQ ad_H y> + Re<iC𝒩^{-1} i ad_{H_R}g, y> = Re<(Q ad_H C - C ad_{H_R})𝒩^{-1}g, y>, and (Q ad_H C - C ad_{H_R}) = ad_{[H_R,H_∂]} + ad_{H_S}C + Q ad_{H_∂}C on Ran P. By Lemma 3 (ii) at most (√Λ₁+√2b_S√Λ+√2Λ+2h√Λ)||g|| ||y||.
 3. |<C𝒩^{-1}g,𝒟y>| ≤ Γ̂√Λ||g|| ||y||.
 4. <iC𝒩^{-1}iP ad_{H_∂}y, y> = -<𝒩^{-1}P ad_{H_∂}y, P ad_{H_∂}y> = -||𝒩^{-1/2}P ad_{H_∂}y||², of modulus ≤ Λ||y||², because 𝒩^{-1/2}P ad_{H_∂}Q is the adjoint of C𝒩^{-1/2}, and ||C𝒩^{-1/2}||² ≤ Λ by Lemma 1.

With M₁ = M - 2θ:  -F' ≤ -<g,𝒜𝒩^{-1}g> + M₁||g|| ||y|| + Λ||y||².      (2.1)

*Second corrector.* G = <x,K𝒩^{-1}x> ≤ 0. Since i ad_H is skew, G' = <x,[K𝒩^{-1}, i ad_H]x> - 2<x,𝒟K𝒩^{-1}x>.
 - By (0.3) the H_R part is <x,(𝒜-𝒜̄)𝒩^{-1}x>. It commutes with P, so it splits; on y it is ≤ Λ||y||² (Lemma 1, 𝒜̄ ≥ 0).
 - The part with a = ad_{H_∂}+ad_{H_S}: PaP = 0 and P commutes with K𝒩^{-1}, so the P-P block vanishes, and by Lemma 3 (i) it is ≤ 2θ||g|| ||y|| + θ||y||².
 - 𝒟 commutes with -K𝒩^{-1} ∈ [0,k̂], so the last term is ≤ 2k̂q².

So G' ≤ <g,(𝒜-𝒜̄)𝒩^{-1}g> + 2θ||g|| ||y|| + (Λ+θ)||y||² + 2k̂q².      (2.2)

*Sum.* Let 𝓔 = ½||x||² - εF + εG, ε = 1/(2B). Adding (2.1), (2.2) the terms with 𝒜 cancel, and by (O) -<g,𝒜̄𝒩^{-1}g> ≤ -κ||g||²:

    𝓔' ≤ -q² + ε( -κ||g||² + M||g|| ||y|| + (2Λ+θ)||y||² + 2k̂q² ) ≤ -q² - ½εκ||g||² + εB q² = -½q² - ½εκ||g||²,

by M||g|| ||y|| ≤ ½κ||g||² + M²||y||²/(2κ) and ||y||² ≤ q²/γ̂. As B ≥ 2Λ/γ̂ and κ ≤ Λ, εκ ≤ γ̂/4, so 𝓔' ≤ -½εκ||x||².
*Equivalence.* |F| ≤ √Λ||g|| ||y|| ≤ ½√Λ||x||². M ≥ Γ̂√Λ ≥ γ̂√Λ and κ ≤ Λ give B ≥ 2Λ/γ̂ + γ̂/2 ≥ 2√Λ, so ε√Λ ≤ ¼. B ≥ 2k̂ gives εk̂ ≤ ¼. Hence ⅛||x||² ≤ 𝓔 ≤ ⅝||x||².
So 𝓔' ≤ -(4/5)εκ𝓔 and ||x(t)||² ≤ 5e^{-(4/5)εκt}||x||², that is ν = (2/5)εκ = κ/(5B). ∎

**Corollary 1 (mixing) (PROVED).** For N qubits and t_mix(η) = inf{t : ½||ρ_t - 1/2^N||₁ ≤ η for all ρ₀}:

    t_mix(η) ≤ ν^{-1}( ½N log 2 + log(√5/(2η)) ) = O(N + log 1/η).

*Proof.* z = 2^Nρ₀-1 has ||z||² = 2^N tr ρ₀² - 1 ≤ 2^N, and ||ρ_t-1/2^N||₁ ≤ ||e^{tL*}z||. ∎

**Corollary 2 (dependence on the noise rate) (PROVED).** Fix the Hamiltonian data and Γ̂ ≤ 𝑐γ̂. There are c₁,c₂ > 0, independent of N, with ν ≥ c₁γ̂ for γ̂ ≤ 1 and ν ≥ c₂/γ̂ for γ̂ ≥ 1.
*Proof.* M is affine in Γ̂. For γ̂ ≤ 1, γ̂B is bounded; for γ̂ ≥ 1, B = O(γ̂). ∎

## 3. When does (O) hold?
**(a) Every noisy cell touches at most one region (p_j ≤ 1).** Then 𝒜̄ = Σ_r 𝒜̄^{(r)}, 𝒜̄^{(r)} acting on region r. Let Com_r be the set of u ∈ B(r) with [V^r_{jα}, e^{is ad_{H_r}}u] = 0 for all j∈N(r), α and all real s. (It is a *-algebra invariant under e^{is ad_{H_r}}.)

**Proposition 2 (PROVED).** Let p_j ≤ 1.
(i) (O) holds with κ = min_r κ_r, κ_r = smallest eigenvalue of 𝒜̄^{(r)} on traceless operators of region r; and κ_r > 0 (for one, equivalently every, T) iff Com_r = C·1.
(ii) If Com_r ≠ C·1 for some r, then L has traceless x with ||e^{tL}x|| = ||x|| for all t.
(iii) For a family of systems with uniformly bounded local constants (Δ, J₀, γ̂ ≥ const > 0, Γ̂ ≤ const) the following are equivalent: there are C₀, ν > 0 with ||e^{tL}x|| ≤ C₀e^{-νt}||x|| for all systems and traceless x; there are T, κ > 0 with κ_r(T) ≥ κ for all regions of all systems.
*Proof.* (i) 𝒜̄^{(r)} = 𝒜̄^{(r)}n_r ≥ κ_r n_r; sum over r, and Σ_r n_r = 𝒩 on Ran P. <u,𝒜̄^{(r)}u> = 0 iff the continuous integrand vanishes on [0,T], and it is analytic in s, so iff it vanishes for all s. (ii) Take a traceless u ∈ Com_r. u_t = e^{it ad_{H_r}}u satisfies 𝒟u_t = 0, ad_{H_S}u_t = 0, Cu_t = 0, so it solves x' = Lx, with constant norm. (iii) ⇐ Theorem 1. ⇒ is Proposition 3 on operators of one region, where 𝒩 = 1. ∎
(iii) is about decay with a uniform prefactor C₀. That a uniform spectral gap alone, with C₀ growing with N, already forces κ_r(T) ≥ κ is not proved.

*Credit for Proposition 2.* For one system, "every traceless operator relaxes iff all Com_r = C·1", that is (i) and (ii), follows from [7, Theorem 3]: if noise on a part A relaxes A by itself to a unique positive state, a stationary state commuting with H is the only one iff no traceless Hermitian operator on the rest commutes with H. Here A = all noisy cells and the state is 1/dim. The conditions agree: if Com_r ≠ C·1, take u ∈ Com_r, not a multiple of 1, with [H_r,u] = ωu. For ω = 0 the traceless part of u commutes with H_r. For ω ≠ 0, u†u ∈ Com_r commutes with H_r and is not a scalar c: otherwise u†H_ru = c(H_r+ω), and the trace would give cω = 0. Hermitian and anti-Hermitian parts then give a Hermitian operator, and elements of Com_r commute with H_∂ and H_S. Conversely, if all Com_r = C·1, a traceless X on the quiet regions with [H,X] = 0 has 𝒜̄X = 0 and hence X = 0. New is part (iii).

**Proposition 3 (necessary condition, any p_j) (PROVED).** If ||e^{TL}x|| ≤ ½||x|| for all traceless x, then 𝒜̄_T ≥ 1/(4T²) on the traceless part of Ran P. If ||e^{tL}x|| ≤ C₀e^{-νt}||x||, this applies with T = log(2C₀)/ν.
*Proof.* Let u ∈ Ran P, W_t = e^{it ad_{H_R}}. (L - i ad_{H_R})W_su = iCW_su, so ||e^{TL}u - W_Tu|| ≤ ∫_0^T||CW_su||ds ≤ (T∫_0^T||CW_su||²ds)^{1/2} = T<u,𝒜̄_Tu>^{1/2}. The left side is ≥ ||u|| - ½||u||. ∎

*Credit for Proposition 4.* The spreading rule is known: first for local control of spin networks with conserved excitation number [5], then for general couplings in control theory [8], where the criterion depends only on the topology of the couplings; see also [9]. In graph theory it is called zero forcing. [6] uses it for cooling through some of the spins, where it gives a unique final state (no rate uniform in N). New here, to our knowledge, is only its use for a decay rate uniform in N.

**Proposition 4 (qubit graphs) (PROVED; the graph rule is not new).** Qubits on a graph, h_{ik} = Σ_{ab}M^{ik}_{ab}σ_i^aσ_k^b with M^{ik} real of rank ≥ 2 on every edge (Heisenberg, XXZ, XY, XYZ with two non-zero couplings), any one-site fields. Let p_j ≤ 1. If the noisy neighbours of r force r in the sense of zero forcing (start with F = noisy sites adjacent to r; if a site of F has exactly one neighbour in r\F, add it to F; repeat; in the end r ⊂ F), then Com_r = C·1.
Hence: for bounded degree, bounded region size, couplings and fields in a compact set on which the ranks stay ≥ 2, and noise rates in a fixed interval [γ̂,Γ̂] with γ̂ > 0, Theorem 1 holds with constants independent of N. The lower bound on the couplings is needed: for three spins noisy-quiet-quiet, Heisenberg, noise strength 1 and first coupling 1, an inner coupling 1, 0.1, 0.01 gives t_rel = 1.57, 13.5, 1161 (NUMERICAL).
For a chain, under these conditions: every region of bounded size that has a noisy neighbour (not shared with another region) at one end or at both.
*Proof.* Let u ∈ Com_r. Claim: u is trivial on every forced quiet site. Suppose it holds for all elements of Com_r on the current F, and i ∈ F has exactly one neighbour l in r\F. Case i noisy: [V^r_{ia},u] = 0, and V^r_{ia} = Σ_bM^{il}_{ab}σ_l^b + terms on sites of F, which commute with u. Case i quiet: u' = [H_r,u] ∈ Com_r (derivative of the flow), so u' is trivial at i. Terms of H_r inside F commute with u. The part of u' non-trivial at i is Σ_aσ_i^a⊗[Σ_bM^{il}_{ab}σ_l^b,u], so each commutator vanishes. In both cases u commutes with Σ_bM_{ab}σ_l^b, a = 1,2,3, which span at least two dimensions; two independent real combinations of Pauli matrices generate the full matrix algebra. So u is trivial at l. Uniformity: κ_r(T=1) is continuous and positive in the couplings and fields, on a compact set, and there are finitely many region graphs. ∎

**(b) Noisy sites shared by regions.** Then (O) can fail although each region alone is observable: for o•o with isotropic exchange σ₁·σ₃ is conserved. Two criteria.

*Cluster criterion (PROVED).* Suppose for every region r there is a set S_r of noisy cells with Σ_{j∈S_r}𝒜̄_j ≥ κ₀n_r on Ran P, and every j lies in at most m of the sets S_r. Then (O) holds with κ = κ₀/m. (Sum over r.) For one cluster κ₀ > 0 iff every u on the regions touching S_r with 𝒜̄_ju = 0 for all j ∈ S_r is trivial on r (the 𝒜̄_j commute with n_r; finite dimension).

**Proposition 5 (alternating chain) (PROVED).** Isotropic chain J Σσ_i·σ_{i+1}, J ≠ 0, noisy and quiet sites alternating, at least 4 sites or a noisy end. (O) holds with K = 0 (no inner motion; 𝒜̄ = 𝒜, T → 0) and κ = 4J² if at least one end site is noisy, κ = 2J² if both ends are quiet and there are at least 3 quiet sites. Here Λ₁ = b_S = k̂ = θ = 0, Λ ≤ 32J², h ≤ 4|J|; with rate γ at each noisy site Γ̂ = γ̂ = 4γ and

    ν = 4κγ / ( 5[ M²/(2κ) + 64J² ] ),   M = 32√2 J² + (8|J|+4γ)√32 |J|.

*Proof.* On span{1} ⊕ span{σ^a} of quiet site i, ad σ_i^a = 2L_i^a, L_i = spin 0 ⊕ spin 1. So 𝒜 = 4J²Σ_jΣ_a(Σ_{i∈N(j)}L_i^a)². A sector is a set X of quiet sites on which the operator is traceless; L_i = 0 for i ∉ X. X splits into runs of consecutive quiet sites, and 𝒜 is a sum over runs, since a noisy site between a member and a non-member of X sees one spin only. A run of ℓ spins 1 with e ∈ {0,1,2} further noisy neighbours at its ends gives
  Σ_{i<ℓ}(L_i+L_{i+1})² + 2e = 4(ℓ-1) + 2Σ_{i<ℓ}L_i·L_{i+1} + 2e.
One bond is ≥ -2. Two neighbouring bonds: L_2·(L_1+L_3) ≥ -3 (total spin 1, L_1+L_3 of spin 2: ½(2-6-2)). Group the ℓ-1 bonds in pairs: the sum of bonds is ≥ -3(ℓ-1)/2 for odd ℓ, ≥ -3(ℓ-2)/2 - 2 for even ℓ. So the run gives ≥ ℓ-1+2e (odd), ≥ ℓ-2+2e (even). For e ≥ 1 this is ≥ ℓ. e = 0 happens only if the run is the whole set of quiet sites and both ends are quiet; for ℓ ≥ 3 the value is ≥ ℓ/2. Λ: per region at most 2 noisy neighbours, p_j ≤ 2, Σ_a(ad Jσ^a)² = 8J² on traceless. h: σ·σ'+σ·σ'' has eigenvalues 2, 0, -4. With K = 0 the second corrector is absent. ∎

## 4. Lower bounds, and what sparse noise costs at fixed total rate
Qubits, any Hermitian H, depolarising noise with arbitrary rates γ_j ≥ 0 on arbitrary sites, 𝒟 = 4Σγ_jn_j. Total channel rate Γ = 3Σ_jγ_j > 0; S = {γ_j > 0}, k = |S|. Let t_rel = inf{t : ||e^{tL}x|| ≤ ½||x|| for all traceless x}.

**Theorem 2 (PROVED).** Let X ≠ 0 be Hermitian and traceless with [H,X] = 0 (for example X = H - tr H/2^N). For every placement and every distribution of the rates

    (i)  t_rel ≥ 3||X||² / (8Γ max_{j∈S} ||n_jX||²),        (ii)  t_mix(η) ≥ 3(1-2η)||X||_op / (4Γ max_{j∈S} ||n_jX||_op).

(If the maximum over j ∈ S is 0, X is conserved and both times are infinite.)
*Proof.* (i) x(t) = e^{tL}X, φ = <X,x(t)>/||X||², real, φ(0) = 1. ad_HX = 0, so -||X||²φ' = <𝒟X,x> = 4Σγ_j<n_jX,n_jx> ≤ 4(Σγ_j||n_jX||²)^{1/2}(Σγ_j||n_jx||²)^{1/2} ≤ 4(aΓ/3)^{1/2}·½q, with a = max_{j∈S}||n_jX||² and q² = <x,𝒟x> = 4Σγ_j||n_jx||². As ∫_0^tq² = ½(||X||²-||x(t)||²) ≤ ½||X||², Cauchy-Schwarz gives ||X||²(1-φ(t)) ≤ 2(aΓ/3)^{1/2}√t||X||/√2, that is 1-φ(t) ≤ (2aΓt/(3||X||²))^{1/2}. At t_rel |φ| ≤ ½.
(ii) Start in an eigenstate of X whose eigenvalue has modulus ||X||_op. |(tr ρ_tX)'| = |tr ρ_t𝒟X| ≤ 4Σγ_j||n_jX||_op ≤ (4Γ/3)max_{j∈S}||n_jX||_op, and at t_mix |tr ρ_tX| ≤ ||X||_op||ρ_t-1/2^N||₁ ≤ 2η||X||_op. ∎

**Corollary 4 (local two-body H, no symmetry) (PROVED).** H = Σ_i f_i·σ_i + Σ_e h_e on a graph of degree ≤ Δ, with h_e traceless in each of its two sites, |f_i| ≤ f, ||h_e|| ≤ J, and ||H||² ≥ cN, c > 0. Then for every placement and all rates

    t_rel ≥ 3cN / (8(f²+ΔJ²)Γ),
    t_mix(η) ≥ (1-2η) c₃N/Γ,     c₃ = (3c/4) min{ 1/(2f), 1/(4√3 Δ²J) } / (f+√3ΔJ)     (1/(2f) is left out if f = 0, the other if J = 0).

*Proof.* The terms are orthogonal, so ||H||² = Σ|f_i|²+Σ||h_e||², and n_jH is the sum of the terms at j: ||n_jH||² ≤ f²+ΔJ². This gives the first bound.
For the second, a traceless 4×4 Hermitian h with largest eigenvalue λ has ||h||² ≤ 3λ² (the extreme case is λ,λ,λ,-3λ); also for -h. So λ_max(h_e) ≥ ||h_e||/√3 and ||h_e||_op ≤ √3||h_e||, hence ||n_jH||_op ≤ f+√3ΔJ. Lower bounds for ||H||_op:
 (a) ||H||_op ≥ Σ|f_i|: let ρ be the product state with every spin along its field, and ρ' its copy with all Bloch vectors reversed (all σ → -σ, an antiunitary map, so ρ' is a state). Two-body energies agree, field energies are ±Σ|f_i|, so one of the two energies has modulus ≥ Σ|f_i|.
 (b) ||H||_op ≥ Σ_e||h_e||/(2√3Δ²): choose edges greedily by decreasing ||h_e||, each time discarding all edges that share a site with the chosen edge or are joined to it by an edge. Each such edge touches one of the ≤ 2(Δ-1) neighbours of the chosen edge, so at most 2Δ(Δ-1)+1 ≤ 2Δ² edges go per step, and the chosen set M has Σ_M||h_e|| ≥ Σ_e||h_e||/(2Δ²). Take the top eigenstate of h_e on each e ∈ M and the maximally mixed state elsewhere. A term with one maximally mixed site has energy 0, and no term joins two edges of M; so the two-body energy is Σ_Mλ_max(h_e) ≥ Σ_M||h_e||/√3. The copy with σ → -σ has the same two-body energy and opposite field energy; one of the two has total energy at least the two-body one.

Now cN ≤ Σ|f_i|²+Σ||h_e||² ≤ fΣ|f_i|+JΣ||h_e||, so Σ|f_i| ≥ cN/(2f) or Σ||h_e|| ≥ cN/(2J). Insert in Theorem 2 (ii). ∎

*Conserved magnetisation.* X = m = Σ_iZ_i, if m is conserved (XXZ couplings with a common axis, fields along Z): max||n_jm|| = 1 in both norms, ||m||² = ||m||_op = N, so

    t_rel ≥ 3N/(8Γ),      t_mix(η) ≥ 3(1-2η)N/(4Γ).      (4.1)

The constant 3/8 in (4.1) uses the conservation of m; it is not claimed for general H.

**Proposition 6 (current bound; m conserved) (PROVED).** H = Σ_e[J_e(X_iX_k+Y_iY_k)+J^z_eZ_iZ_k] plus Z-fields. Then, whatever the rates,

    t_mix(η) ≥ (1-2η)(N-k)/(4Σ_{e∈∂S}|J_e|),     ∂S = edges between S and its complement.

For noise at one end of the uniform chain: t_mix(η) ≥ (1-2η)(N-1)/(4|J|).
*Proof.* m' = Σ_{i∉S}Z_i, start with all spins up. Only the terms h_e, e ∈ ∂S, fail to commute with m', and 𝒟m' = 0. ||[h_e,Z_i]||_op = |J_e| ||2X_iY_k-2Y_iX_k||_op = 4|J_e|. So |(tr ρ_tm')'| ≤ 4Σ_{∂S}|J_e|; the start value is N-k, and |tr ρ_tm'| ≤ 2η(N-k) at t_mix. ∎
This bounds the flow of magnetisation out of the quiet sites. That the gap cannot exceed order 1/N for noise at the boundary only was argued before in [4].

**Remark (fixed total rate: noise on all sites is the easy optimum) (PROVED).** Put equal noise γ = Γ/(3N) on every site. Then 𝒟 ≥ 4γ on traceless operators, so for every H

    t_rel ≤ 3N log 2/(4Γ) < 0.520 N/Γ,      t_mix(η) ≤ (3N/(4Γ)) log( N log 2/(2η²) ).

*Proof of the second bound.* D(ρ) = relative entropy to 1/2^N, natural logarithm. D' ≤ -4γΣ_j(D(ρ)-D(E_jρ)) by convexity of D, and Σ_j(D(ρ)-D(E_jρ)) ≥ D(ρ) by strong subadditivity; H does not change D. So D(ρ_t) ≤ e^{-4γt}N log 2, and ½||ρ-1/2^N||₁ ≤ (D/2)^{1/2}. ∎
With (4.1): for conserved m the smallest t_rel over all placements lies between 0.375 N/Γ and 0.520 N/Γ, and the smallest t_mix between order N/Γ and (N/Γ)log N. By Corollary 4 the same orders hold for two-body H without symmetry, with other constants. This needs no theory of placement. What Theorem 1 adds is the next statement.

**Corollary 3 (sparse patterns lose at most a constant factor in t_rel) (PROVED).** Let a family of systems have uniformly bounded local constants and (O) with uniform T, κ, and k ≥ N/m₀ noisy sites, all with the same rate γ = Γ/(3k), where Γ ≤ g₀N. Then t_rel ≤ C N/Γ and t_mix(η) ≤ C(N/Γ)(N + log 1/η), C independent of N, Γ, η.
*Proof.* γ ≤ g₀m₀/3, so ν ≥ cγ ≥ cΓ/(3N) as in Corollary 2, and t_rel ≤ log(2√5)/ν; Corollary 1. ∎
For t_mix a factor up to order N remains between this and the lower bounds. A condition like Γ ≤ g₀N is needed: for H as in section 0 (no term joins two regions), as soon as there is a quiet region,

    t_rel ≥ 1/(2√Λ),      (4.2)

and Λ does not contain the rates. *Proof of (4.2).* Let T = t_rel < ∞. By Proposition 3, 𝒜̄_T ≥ 1/(4T²) on traceless operators of one region, where 𝒩 = 1 and 𝒜̄_T ≤ Λ by Lemma 1. ∎ So t_rel does not tend to 0 as Γ → ∞ at fixed N, while N/Γ does.

Comparison with [1]: at fixed local rate O(N²(N+log 1/η)) → O(N+log 1/η); for sparse patterns at fixed total rate O(N³(N+log 1/η)) (in [1] for three-spin intervals) → O(N(N+log 1/η)).

## 5. Checks (NUMERICAL)
- sim/check.py 5: dense superoperators, N = 2..5; Heisenberg patterns, a star, and random graphs with full 3×3 couplings over 2.5 decades, random fields, rates and T, shared noisy sites included. Each identity and inequality of Lemmas 1-3, the equivalence of 𝓔, gap ≥ ν and ||e^{tL}|| ≤ √5e^{-νt} (t = 1..16) hold. 𝓔' ≤ -½εκ||x||² was resolved above rounding in 33 of 35 cases and holds there; in 2 cases εκ is too small to test.
- ν is far below the true gap: in the uniform Heisenberg cases by 10² to 3·10⁶, in the random cases up to 2·10¹². The theorem is about uniformity in N, not about size.
- sim/placement_check.py: Prop. 5 for runs up to 6 by diagonalisation; (4.1), (4.2) and Prop. 6 for five patterns with N = 4, 5; Theorem 2 with X = H and (a), (b) of Corollary 4 for ten random systems without symmetry; the uniform-noise remark in five of them.

## 6. OPEN
- log N instead of N in t_mix at fixed local rate; for sparse patterns at fixed total rate, the true size of t_mix between orders N and N².
- Shared noisy sites: is the necessary condition of Prop. 3 also sufficient, or is (O) necessary? The factor 𝒩 separates them.
- Is (O) necessary for a uniform spectral gap when the prefactor may grow with N?
- Regions whose length grows with N (noise at one end: lower bound of order N, upper bound of [1] exp(O(N log N))).
- Stationary states other than 1; noise with a larger kernel on the noisy cells (dephasing) combined with inner motion.

## References
- [1] Noise placement and global mixing in open quantum systems. Preprint, 2026. arXiv 2612.13133.
- [2] Mixing time of open quantum systems via hypocoercivity. Phys. Rev. Lett. 134, 140405 (2025). arXiv 2404.11503.
- [3] Speeding up quantum Markov processes through lifting. arXiv 2505.12187.
- [4] Relaxation times of dissipative many-body quantum systems. Phys. Rev. E 92, 042143 (2015). arXiv 1507.07773.
- [5] Full control by locally induced relaxation. Phys. Rev. Lett. 99, 100501 (2007). arXiv 0704.3027.
- [6] Global zero-excitation state preparation through subsystem cooling. Preprint, 2026. arXiv 2609.23960.
- [7] Stationary states of boundary-driven quantum systems: Some exact results. Phys. Rev. A 111, 012210 (2025). arXiv 2408.06887.
- [8] Local controllability of quantum networks. Phys. Rev. A 79, 060305 (2009). Known to us from its abstract.
- [9] Zero forcing, linear and quantum controllability for systems evolving on networks. IEEE Trans. Automat. Contr. 58, 2349 (2013). arXiv 1111.1475. Cited through [6].
