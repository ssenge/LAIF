# Relaxation of dephased interacting spin systems: gap and decay uniform in N

Labels: PROVED (all steps below), NUMERICAL, OPEN. Numbers in brackets refer to the list at the end.

**What is taken from earlier work.** The abstract scheme "a bound like Lemma 1 implies decay with a bounded prefactor" is [3, Theorem 2.17], and the inequality of Lemma 1 for a single n-level system is [3, (4.19)]; Theorem 1 is a self-contained version with explicit constants for a local dissipator. The bound a ≥ 4h² is in [1]. The strong-noise limit (written there as a Heisenberg matrix, equal to the exclusion generator) and the leading gap 2π²/(γL²) of the dephased XXZ chain are in [4] (perturbation theory) and, in leading order, attributed there to [5]. The expression in Theorem 2 is, for the XX chain, [4, (8)]. The gap of the exclusion process is [6].

## 0. Setting and definitions
Finite vertex set Λ, |Λ| = N, configurations σ in {-1,1}^Λ, operators are matrices x(σ,τ), inner product <x,y> = tr x*y, norm ||.|| (Hilbert-Schmidt).

    L x = -i[H,x] - 𝒟x,   𝒟x = Σ_i γ_i (x - Z_i x Z_i),   0 < γ := min γ_i,  Γ := max γ_i.

𝒟 is diagonal on matrix units: (𝒟x)(σ,τ) = 2 Σ_{i: σ_i≠τ_i} γ_i · x(σ,τ). ad x = [H,x] is self-adjoint.
Π = projection onto diagonal matrices (functions f(σ)); Q = 1-Π. Then 𝒟Π = 0, 𝒟 ≥ 2γ on Ran Q, Π ad Π = 0.
L* = i ad - 𝒟 is of the same form (H replaced by -H).

**Flips.** σ^S = σ with the spins in S reversed. Write H = V + off-diagonal part, V(σ) = H(σ,σ), t_S(σ) = H(σ,σ^S) for S ≠ ∅; 𝓕 = {S : t_S not identically 0}.
Hermiticity gives |t_S(σ^S)| = |t_S(σ)|. Put P_S f(σ) = f(σ^S), ∇_S = P_S - 1.
Two different S,S' in 𝓕 are *independent* if S∩S' = ∅, t_S(σ^{S'}) = t_S(σ) and t_{S'}(σ^S) = t_{S'}(σ) for all σ; otherwise *dependent*.

Constants, all local:
- s = max |S|;  t = max |t_S(σ)|;  v = max |V(σ)-V(σ^S)| over S and σ with t_S(σ) ≠ 0;
- D = max over S of the number of S' ≠ S dependent on S;
- κ = max over R of the number of unordered independent pairs {S,S'} with S△S' = R;
- κ' = max over R of the number of ordered dependent pairs (S,S'), S ≠ S', with S△S' = R.

**Classical operator.** A = Π ad² Π. Since Π ad f = 0, <f,Af> = ||ad f||². From (ad f)(σ,σ^S) = t_S(σ)∇_S f(σ):

    A = Σ_S A_S,   A_S = 2|t_S|²(1-P_S) ≥ 0,   E_S := <f,A_S f> = Σ_σ |t_S|²|∇_S f|².      (0.1)

Different S occupy different matrix positions, so there are no cross terms, also for XX and YY on one edge (they are one flip with t = Jx - Jy σ_iσ_j). −A is the generator of a classical reversible jump process with rate 2|t_S(σ)|² for σ → σ^S.
a = smallest non-zero eigenvalue of A (on the invariant block considered).

**Kernel.** Lx = 0 ⟹ 0 = Re<x,Lx> = -<x,𝒟x> ⟹ x diagonal ⟹ ad x = 0 ⟹ Ax = 0; conversely Af = 0 ⟹ ||ad f||² = 0 ⟹ Lf = 0. So ker L = ker L* = ker A = functions constant on the classes of configurations joined by flips. Hence 𝓚 := (ker A)^⊥ is invariant under e^{tL}.

**Gap.** gap(L) := min{ Re λ : λ ≠ 0 eigenvalue of -L }. If only blocks are meant, L is restricted to them. The decay statement below is stronger: a bound on ||e^{tL}|| on 𝓚 with explicit prefactor. It allows complex eigenvalues and Jordan blocks.

## 1. The lemma
**Lemma 1 (PROVED).** For every diagonal f

    ||Q ad² f|| ≤ K1 ||Af|| + K2 ||A^{1/2} f||,
    K1 = sqrt(2κ),   K2 = t sqrt(8κ (D-1)_+) + 2t sqrt(κ' D) + v.

*Proof.* (ad² f)(σ,τ) = Σ_ρ H(σ,ρ)H(ρ,τ)[f(σ)+f(τ)-2f(ρ)]. For τ ≠ σ split the paths σ→ρ→τ into three parts.

(i) ρ = σ or ρ = τ. With τ = σ^S the sum is (V(σ)-V(σ^S)) t_S(σ)∇_S f(σ). Norm ≤ v ||A^{1/2}f||. This is the whole influence of Z-fields and ZZ terms.

(ii) ρ = σ^S, τ = σ^{S△S'}, {S,S'} independent. The two orders have the same product t_S(σ)t_{S'}(σ) and add up to 2 t_S t_{S'} ∇_S∇_{S'} f(σ) (up to sign). On the four points σ, σ^S, σ^{S'}, σ^{S∪S'} the moduli |t_S|, |t_{S'}| are constant, so A_S and A_{S'} commute, and with (1-P)² = 2(1-P)

    <A_S f, A_{S'} f> = 4 <|t_S|²|t_{S'}|² (1-P_S)f,(1-P_{S'})f> = Σ_σ |t_S|²|t_{S'}|² |∇_S∇_{S'}f|² ≥ 0.   (1.1)

So one pair contributes a matrix of squared norm 4<A_S f,A_{S'}f>. At a position (σ,σ^R) at most κ pairs meet; by Cauchy-Schwarz the squared norm of part (ii) is at most

    4κ Σ_{unordered indep.} <A_S f,A_{S'}f> = 2κ Σ_{ordered indep.} <A_S f,A_{S'}f>.

Expand ||Af||² = Σ_S ||A_S f||² + ordered independent + ordered dependent terms. The dependent terms are at least -Σ ½(||A_S f||²+||A_{S'}f||²) ≥ -D Σ_S||A_S f||². Hence the independent sum is ≤ ||Af||² + (D-1)_+ Σ_S||A_S f||², and ||A_S f||² = Σ_σ 4|t_S|⁴|∇_S f|² ≤ 4t² E_S. Part (ii) has norm ≤ sqrt(2κ)||Af|| + sqrt(8κ(D-1)_+) t ||A^{1/2}f||.

(iii) (S,S') dependent, S ≠ S'. The entry is t_S(σ)t_{S'}(σ^S)[∇_{S'}f(σ^S) - ∇_S f(σ)]. At one position at most κ' such entries meet. So the squared norm is ≤ κ' Σ_{(S,S')} 2t²(E_{S'}+E_S) ≤ 4κ'D t² ||A^{1/2}f||².

S = S' gives ρ = σ^S, τ = σ, which is diagonal and removed by Q. Add the three norms. ∎

*Remark.* The constants see neither N nor a sector: f may be supported on any invariant block. When all flips have one size and all γ_i are equal, 𝒟 is a number on ad f and Lemma 1 is the hypothesis (2.35) of [3, Theorem 2.17]; with mixed flip sizes that hypothesis carries weights 1/|S| and does not follow directly from Lemma 1.

## 2. Decay and gap
Work on 𝓚, or on its part in one block that H and 𝒟 leave invariant (for example a magnetisation sector); a = smallest non-zero eigenvalue of A there, and

    M := (K1 + K2 a^{-1/2})/sqrt(2γ) + sqrt(2Γ s/a).

**Theorem 1 (PROVED).** For x ∈ 𝓚 and t ≥ 0

    ||e^{tL}x|| ≤ C0 e^{-νt} ||x||,   ν = 1/( 2(1+δ)(M²+1/γ) ),   δ = 1/(2√2),   C0 = ((1+δ)/(1-δ))^{1/2} < 1.448;
    gap(L) ≥ 1/( M² + 3/(2γ) + 2/√a ).

The same holds for L*, i.e. for observables.

*Proof.* x(t) = g + y, g = Πx ∈ (ker A)^⊥, y = Qx. Then g' = -iΠ ad y, which is again orthogonal to ker A (<c,ad y> = <ad c,y> = 0 for c in ker A), and y' = -i ad g - iQ ad y - 𝒟y. Let u = A^{-1}g, q = ||𝒟^{1/2}y||, so ||y|| ≤ q/sqrt(2γ), and F = Re<i ad u, y>.
Since ||ad u||² = <u,Au> = ||A^{-1/2}g||²,

    |F| ≤ a^{-1/2}||g|| ||y|| ≤ ||x||²/(2√a).      (2.1)

Derivative of F, using ad u = Q ad u:
- <i ad u, -i ad g> = -<u,Ag> = -||g||².
- |<ad u, Q ad y>| = |<Q ad² u, y>| ≤ (K1||g|| + K2||A^{-1/2}g||)||y|| ≤ (K1+K2 a^{-1/2})(2γ)^{-1/2}||g|| q (Lemma 1).
- |<ad u, 𝒟y>| ≤ ||𝒟^{1/2} ad u|| q ≤ sqrt(2Γs)||ad u|| q ≤ sqrt(2Γs/a)||g|| q, because ad u lives on flips of size ≤ s. (Here the norm of 𝒟, which is of order N, is avoided.)
- <i ad A^{-1}g', y> = <A^{-1}Π ad y, Π ad y> = ||A^{-1/2}Π ad y||² ≤ ||y||² ≤ q²/(2γ), because A^{-1/2}Π ad is the adjoint of the partial isometry ad A^{-1/2}.

So F' ≤ -||g||² + M||g||q + q²/(2γ) ≤ -½||g||² + ½(M²+1/γ)q².      (2.2)

*Decay.* (½||x||²)' = -q². Put ε = 1/(M²+1/γ), 𝓔 = ½||x||² + εF. Then 𝓔' ≤ -½q² - ½ε||g||² ≤ -½ε||x||², using q² ≥ 2γ||y||² and ε ≤ γ. By M² ≥ 2γs/a ≥ 2γ/a and the arithmetic-geometric mean, M²+1/γ ≥ 2√2/√a, so ε/√a ≤ δ, and (2.1) gives ½(1-δ)||x||² ≤ 𝓔 ≤ ½(1+δ)||x||². Hence 𝓔' ≤ -ε/(1+δ) 𝓔, which is the claim.

*Gap.* Let -Lx = λx, x ∈ 𝓚. Then Re λ ||x||² = q². Along e^{tL}x we have F' = -2Re λ F ≥ -Re λ||x||²/√a = -q²/√a. With the first form of (2.2): ||g||² ≤ M||g||q + (1/(2γ)+1/√a)q², so ||g||² ≤ (M²+1/γ+2/√a)q². Add ||y||² ≤ q²/(2γ) and divide. (g = 0 is included; q = 0 forces x = 0.) Generalised eigenvectors need no separate treatment. L* is L with -H, which has the same constants. ∎

## 3. Upper bound on the gap, H real
**Theorem 2 (PROVED).** Let H be a real matrix, and let all flips have the same size s. Let Af0 = a f0, f0 ≠ 0. If a < s²γ², and for s ≥ 3 also sγ - sqrt(s²γ²-a) < 2γ, then -L has a *real* eigenvalue λ, with eigenvector in 𝓚, such that

    0 < λ ≤ sγ - sqrt(s²γ² - a) ≤ a/(sγ).

So gap(L) ≤ a/(sγ). Without condition on a: ||(L|_𝓚)^{-1}|| ≥ 2sγ/a (for γ_i = γ).

*Proof.* As H is real, ad maps symmetric real matrices to antisymmetric real ones and back. Look for x = p + i r, p symmetric real in 𝓚, r antisymmetric real. For λ < 2γ, 𝒟-λ is positive on antisymmetric matrices (they have no diagonal), and -Lx = λx becomes r = -(𝒟-λ)^{-1}ad p together with S(λ)p = 0,

    S(λ) = 𝒟 - λ + ad(𝒟-λ)^{-1}ad   on symmetric matrices.

S(λ) is a real symmetric matrix, continuous in λ on [0,2γ). It is -λ on ker A, hence leaves the orthogonal complement 𝓚_sym invariant. S(0) ≥ 0, and <p,S(0)p> = 0 forces p diagonal with ad p = 0, i.e. p ∈ ker A; so S(0) > 0 on 𝓚_sym.
For the real vector f0, normalised, ad f0 lives on flips of size s, where 𝒟 ≥ 2sγ. So <f0,S(λ)f0> ≤ -λ + a/(2sγ-λ), which is ≤ 0 iff λ(2sγ-λ) ≥ a. The smaller root is λ* = sγ - sqrt(s²γ²-a).
If λ* < 2γ (true for s = 1, 2 since a < s²γ²), the smallest eigenvalue of S on 𝓚_sym is positive at 0 and ≤ 0 at λ*, so it vanishes at some λ in (0,λ*]. The last inequality is 1-sqrt(1-z) ≤ z.
For s ≥ 3 this is the extra assumption.
Last claim: the symmetric block of (-L)^{-1} is S(0)^{-1} by the Schur complement, and <f0,S(0)^{-1}f0> ≥ 1/<f0,S(0)f0> = 2sγ/a. ∎

*Comparison.* For the open XX chain with J = 1 the right side is 2γ - sqrt(4γ²-a) with a = 32 sin²(π/(2L)). This is exactly formula (8) of [4]. There it comes from cutting the one-particle block of L down to the diagonal and the first off-diagonals, (λ²+4γλ)y = CCᵀy in the notation of [4]. It is an approximation of the gap at finite L, stated to become exact as L → ∞. Theorem 2 shows that it is an upper bound at every L, and with any ZZ couplings, Z-fields, graphs and sectors. NUMERICAL (γ = 1): exact gap / formula = 0.949, 0.963, 0.971 for L = 5, 6, 7 and 0.988 for L = 12.

**Theorem 3 (PROVED; for large a).** Let H be real, γ_i = γ, all flips of size s. Take an invariant block of configurations on which ker A is the constants, any two different configurations of the block differ in at least s spins, and H is not diagonal. Let h = H - mean of V on the block, and η = ||H - V||²/||h||² ∈ (0,1]. Then -L has a real eigenvalue λ in (0, 2sγη], with eigenvector in 𝓚. So gap(L) ≤ 2sγη ≤ 2sγ.

*Proof.* On the block 𝒟 ≥ 2sγ off the diagonal, so S(λ) is defined and continuous on [0,2sγ). h is real symmetric, orthogonal to the constants, ad h = 0, and <h,𝒟h> = 2sγ||H-V||². Hence <h,S(λ)h> = (2sγη-λ)||h||². If η < 1, this is 0 at λ = 2sγη < 2sγ, and the crossing argument of Theorem 2 applies. If η = 1, h has no diagonal part and -Lh = 2sγh. ∎
(For the XX chain the value 4γ is already the gap in the weak-noise phase described in [4, Sect. III].)

## 4. Consequences for spin models
Graph G on Λ, connected, maximal degree d. H = Σ_e (Jx_e XX + Jy_e YY + Jz_e ZZ) + Σ_i (h_i X_i + h'_i Y_i + w_i Z_i). Bounds: |Jz_e| ≤ Jz, |w_i| ≤ w, γ_i = γ for simplicity.

Counting (PROVED). Flips are edges, t_e = Jx_e - Jy_e σ_iσ_j, and sites, t_i = h_i - iσ_i h'_i (up to orientation). t_S depends only on spins in S, so dependent means S∩S' ≠ ∅.
- κ ≤ 3: a 4-set has at most 3 perfect matchings, a 3-set at most 3 splittings site+edge, a 2-set one splitting into sites. κ = 1 for sites only, and for edges only on a path.
- κ' ≤ 2d: R = {i,j} from edges ik, kj (at most d values of k, 2 orders); R = {j} from {i},{i,j} (at most d values of i, 2 orders).
- D ≤ 2d (edge: at most 2(d-1) edges and 2 sites; site: at most d edges); D ≤ 2(d-1) without site flips; D = κ' = 0 without edge flips.
- v ≤ 4w + 4d Jz.

**Corollary A (transverse field, any XYZ couplings) (PROVED).** Let h² := min_i (h_i²+h'_i²) > 0. Then ker L = span(1) and a ≥ 4h². So gap(L) and ν are bounded below by Theorem 1 with

    a = 4h², s = 2, K1 = √6, K2 = (4 sqrt(3d) + 4d) t + 4w + 4dJz,  t = max(max|t_i|, max(|Jx_e|+|Jy_e|)),

independent of N and of the graph except for d. (The right side of Theorem 1 increases with a, so a lower bound for a may be inserted.)
*Proof.* A ≥ Σ_i 2(h_i²+h'_i²)(1-P_i) ≥ 2h² Σ_i(1-P_i), whose eigenfunctions are the products Z_B, B ⊂ Λ, with eigenvalue 4h²|B|. ∎
For Ising couplings only (Jx = Jy = 0): s = 1, K1 = √2, K2 = v = 2(w+dJz), so

    gap(L) ≥ 1/( [ (√2 + (w+dJz)/h)/sqrt(2γ) + sqrt(γ/(2h²)) ]² + 3/(2γ) + 1/h ).

If h'_i = 0, h_i = h and 2h < γ, Theorem 2 gives gap(L) ≤ γ - sqrt(γ²-4h²) ≤ 4h²/γ.

**Corollary B (conserved magnetisation) (PROVED, using [6]).** Jx_e = Jy_e = J_e, h_i = h'_i = 0, arbitrary Jz_e, w_i. Let G_w be the weighted graph with weights 8J_e², connected, λ1 its Laplacian gap. In the sector of k up spins, 1 ≤ k ≤ N-1:

    a = λ1 (independent of k);      gap ≥ 1/(M²+3/(2γ)+2/√a);      gap ≤ 2γ - sqrt(4γ²-a) ≤ a/(2γ)  if a < 4γ²;
    gap ≤ 4γη ≤ 4γ  for equal γ_i and every a.

s = 2, K1 = √(2κ) ≤ √6, K2 ≤ 2J_max( sqrt(8κ(2d-3)_+) + 4 sqrt(d(d-1)) ) + v, v ≤ 4w + 4dJz. Equivalently

    gap ≥ a / ( [ (K1√a + K2)/sqrt(2γ) + 2√γ ]² + 3a/(2γ) + 2√a ).

If J_e = J on all edges, a = 8J² λ1(G).
For equal γ_i the last line gives gap ≤ a/(2γ) also for a ≥ 8γ², and gap ≤ a/γ for all a. So the gap is of order λ1 on both sides without condition on a; the constants depend on d, γ and the bounds on J, Jz, w. In the window 4γ² ≤ a < 8γ² the bound gap ≤ a/(2γ) is false in general (PROVED, example): N = 2, one edge, k = 1, γ = 1, 16J² = a = 24/5, 2(w₁-w₂) = √(3/5). The non-zero eigenvalues of -L on the sector are 3 and 5/2 ± i√0.15, so gap = 5/2 > 12/5 = a/(2γ).
(With δ = 2(w₁-w₂) and z = λ - 4γ, the characteristic equation is λ(z² + δ²) + a z = 0, that is λ³ - 8λ² + (16+δ²+a)λ - 4a = 0 at γ = 1; here λ³ - 8λ² + 21.4λ - 19.2 = (λ-3)(λ²-5λ+6.4).)
*Proof.* t_e = J_e(1-σ_iσ_j) is 2J_e on antiparallel pairs and 0 otherwise, so A = Σ_e 8J_e²(1-P_e), with P_e the exchange of σ_i and σ_j. −A is the symmetric exclusion generator with edge rates 8J_e². By [6, Theorem 1.1] ("For all weighted graphs G, the interchange process and the random walk have the same spectral gap") and its corollary [6, (4.1)], the gap of the k-particle exclusion process equals the one-particle gap for k = 1..N-1 and every weighted graph with connected skeleton. The one-particle generator with rates 8J_e² has gap λ1. H is real, all flips have size 2, and two configurations of one sector differ in at least 2 spins, so Theorems 2 and 3 apply. ∎
Open chain, uniform J: a = 16J²(1-cos(π/N)), 32J²/N² ≤ a ≤ 8π²J²/N², K1 = √2, K2 = (4√2+8)J + v. So the gap is of order 1/N², with gap ≤ 4π²J²/(γN²) as soon as N² > 2π²J²/γ².

**Corollary C (XYZ without transverse field) (PROVED).** h_i = h'_i = 0, G connected, m := min_e ||Jx_e|-|Jy_e|| > 0. Then ker L = span(1, Z_Λ) (two parity sectors), a ≥ 4m² in each, and Theorem 1 with s = 2, K1 = √6, K2 = t( sqrt(24(2d-3)_+) + 4 sqrt(d(d-1)) ) + v, t = max(|Jx_e|+|Jy_e|), v ≤ 4w+4dJz, gives a gap bounded below independently of N for bounded d. The N^{-2} law of Corollary B is thus special to |Jx| = |Jy|.
*Proof.* |t_e|² ≥ m², so A ≥ 2m² Σ_e(1-P_iP_j). Z_B is an eigenfunction of the sum with eigenvalue 2|∂B| ≥ 2 unless B = ∅ or Λ. ∎

**Off-diagonal sector blocks.** Operators between two different sectors have no diagonal part, so there ||e^{tL}x|| ≤ e^{-2γt}||x||. As ν ≤ γ/(2(1+δ)), Theorem 1 holds for the whole space.

**Corollary D (strong noise, uniform in N) (PROVED).** Fix the bounds on couplings, d, and suppose γ → ∞. In Corollary B, gap = (a/(4γ))(1+O(1/γ)); for Ising couplings with uniform field h X_i, gap = (2h²/γ)(1+O(1/γ)). The O is uniform in N.
*Proof.* In B: a ≤ 16dJ_max² is bounded, so the denominator of the lower bound is 4γ+O(1), and the upper bound is a/(4γ)(1+O(a/γ²)). Ising: a = 4h²; the lower bound times (M²+...) has M² = γ/(2h²)+O(1), the upper bound is 2h²/γ(1+O(h²/γ²)). ∎

The leading term for the XXZ chain is known from perturbation theory [4], [5]; new is the error term with a constant independent of N, for all graphs of bounded degree and all sectors.

## 5. Mixing in trace norm (PROVED)
ρ∞ = projection of ρ0 onto ker L; ||ρ0-ρ∞|| ≤ ||ρ0|| ≤ 1. On a block of Hilbert dimension 𝑑: ||.||_1 ≤ 𝑑^{1/2}||.||. So

    ||ρ_t-ρ∞||_1 ≤ C0 𝑑^{1/2} e^{-νt},     t_mix(ε) ≤ ν^{-1}( ½ log 𝑑 + log(1.448/ε) ).

- Corollaries A and C: 𝑑 ≤ 2^N, t_mix = O(N + log 1/ε). Published for A: O(N²(N+log 1/ε)) at fixed h, γ [1].
- Corollary B, sector k: t_mix = O(N²( k log(eN/k) + log 1/ε)) on the chain (k ≤ N/2).
- Lower bound in B: t_mix(ε) ≥ λ^{-1} log(1/ε), λ the real eigenvalue of Theorem 2 or 3 (not necessarily the gap); so at least (2γ/a) log(1/ε) when a < 4γ², and at least (γ/a) log(1/ε) always (equal γ_i). Proof: L* has the same real eigenvalue λ with a Hermitian eigenvector X in 𝓚 (x = p+ir is Hermitian); choose ρ0 with |tr ρ0X| = ||X||_op; tr ρ∞X = 0, so ||ρ_t-ρ∞||_1 ≥ |tr ρ_tX|/||X||_op = e^{-λt}.

Observables: Theorem 1 for L* gives 2^{-N} tr|O(t)-O∞|² ≤ C0² e^{-2νt} 2^{-N} tr|O|² without any loss in N.

## 6. Checks (NUMERICAL)
- sim/check.py: dense matrices, N = 2..5 (full space or parity sector), N = 3..7 (magnetisation sectors); 47 instances. κ, κ', D, t, v are read off the matrix by brute force; Lemma 1 as implied matrix inequalities; lower bound ≤ gap ≤ upper bound; ||e^{tL}|| at six times for block dimension ≤ 16. In these instances the lower bound is 3 to 12 times below the exact gap for Ising+field and 9 to 210 times for the other models. Special couplings (strong fields, couplings of very different size) give factors above 10⁴.
- sim/sector_check.py: written separately, random graphs, couplings, fields and sectors, N = 2..6, with the constants of Corollary B as printed; also Theorem 3, [6, (4.1)], the off-diagonal blocks, and the comparison with [4, (8)].

## 7. OPEN
- log N instead of N in t_mix (A, C), and the factor k log(N/k) in B.
- The best constant C in gap ≤ C a/γ for 4γ² ≤ a < 8γ² in B (it lies above 1/2 and is at most 1).
- Higher spins and general local dissipators. For flips in Z_q the independent-pair identity must be redone with P_S not an involution; for undamped algebras with internal motion (Π ad Π ≠ 0) the proof does not apply.
- Realistic constants at intermediate γ.

## References
[1] Mixing time of open quantum systems via hypocoercivity. Phys. Rev. Lett. 134, 140405 (2025). arXiv 2404.11503.
[2] Quantum space-time Poincaré inequality for Lindblad dynamics. arXiv 2406.09115.
[3] Speeding up quantum Markov processes through lifting. arXiv 2505.12187.
[4] Relaxation times of dissipative many-body quantum systems. Phys. Rev. E 92, 042143 (2015). arXiv 1507.07773.
[5] Algebraic versus exponential decoherence in dissipative many-particle systems. Phys. Rev. Lett. 111, 150403 (2013). arXiv 1304.6890.
[6] Proof of Aldous' spectral gap conjecture. J. Amer. Math. Soc. 23, 831 (2010). arXiv 0906.1238.
