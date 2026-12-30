# Gap-maximising potentials on trees: when is the second eigenvalue multiple?

Numbers in square brackets refer to the list at the end.
Labels: PROVED (written proof here), COMPUTED (floating point, no error bounds), OPEN. "Computer-assisted (interval arithmetic)" marks steps of a proof that use numerical values enclosed with rigorous rounding by sim/certificate.py.
"The source" is [1].

## 0. Setting and the question
T is a compact metric tree, H_q = -d²/dx² + q, continuity and Kirchhoff conditions at all vertices (Neumann at leaves). Eigenvalues λ1 < λ2 ≤ λ3 ≤ ...; gap Γ(q) = λ2 - λ1. Three classes, with M > 0:

- F_M: all measurable q with 0 ≤ q ≤ M.
- SW_M (Def. 2.11, p. 6): q in F_M that, for some point a, is non-increasing on every path from a leaf to a.
- C_M (Def. 2.9, p. 6): q in F_M convex on every leaf-to-leaf path.

Maximisers exist in SW_M and C_M (Thm 3.5, p. 9) and in F_M (weak-star compactness; λ1, λ2 are weak-star continuous because H¹ embeds compactly in C).

**Earlier expectation.** For Schroedinger operators on domains in R^n with Dirichlet conditions and 0 ≤ V ≤ M, [2] (1991) proves that at a gap maximiser either E2 is degenerate, or V is bang-bang with {V = 0} connected (Theorem II.4), and states on p. 6: "in cases of highly symmetric Ω, we believe that E2 is indeed degenerate at maximum in a nontrivial way (symmetry is broken). For the minimizer, however, this does not happen." The idea that the second eigenvalue can be degenerate at a maximiser is therefore due to [2]. What follows is, to our knowledge, the first proof for potentials on a fixed graph. Without a potential, equal stars maximise the gap among all trees of fixed total length and number of edges n ≥ 2: a tree whose longest path has length D has λ2 ≤ π²/D², and D is at least twice the mean edge length, because any two edges lie on a common path. There the second level is multiple when the star has at least three edges. (In [6] this is stated, with reference to [5], for all graphs; with loops allowed it fails, since a circle of two edges has a larger gap than an interval of the same length.) This concerns the best tree; here the tree is fixed and the potential varies. In the symmetric cases of Theorem 6 the maximiser keeps the symmetry of the star.

The questions in the source (we write q̂ for the optimal potential, also in quotations):

- Remark 4.4, p. 13: "We leave it as an open problem to investigate whether λ2(T, q̂) is necessarily simple if q̂ is a maximizer." The step form of a single-well maximiser is shown there only "if λ2(T, q̂) is simple".
- Remark 4.6(2), p. 14, convex class: "We do not go into details, and also again leave it as an open problem to investigate the simplicity of λ2(G, q̂)."
- Theorem 4.3, p. 11 (single-well minimisers): "λ2(q̂) is simple". Theorem 4.5, p. 13 (convex minimisers): the proof says "we do not assume that λ2(G, q̂) is simple".

We treat trees and the three classes above. The source also poses the questions for graphs with a spanning tree or a family of paths; those are not treated.

**Notation.** Cut T at p. A branch B at p starts with one edge; the pieces at p are its branches B_j. d_j is the lowest eigenvalue on B_j with Dirichlet at p, ψ_j > 0 its normalised eigenfunction, v_j = ψ_j'(p) > 0 (outward). N_j is the lowest eigenvalue on B_j with Neumann at p. F_j(λ) = u'(p)/u(p) (outward) for the solution u on B_j satisfying all conditions except at p. F_j is increasing between poles, F_j(N_j) = 0, and
F_j(λ) - F_j(λ') = Σ_i r_i [1/(e_i-λ) - 1/(e_i-λ')], where e_1 = d_j < e_2 ≤ ... is the Dirichlet-at-p spectrum of B_j, r_i ≥ 0, r_1 = v_j².
At λ outside all these spectra, λ is an eigenvalue of T iff Σ F_j(λ) = 0.

**(W)** If u1 is the ground state and ψ > 0 solves -ψ''+qψ = μψ on a branch B at p (same leaf and vertex conditions inside B) with μ > λ1, then at x in B: u1ψ' - ψu1' = (μ-λ1)∫ over the part beyond x of u1ψ > 0. So ψ/u1 is strictly increasing away from p. The same holds with u1 replaced by any positive solution for a value below μ.

## 1. Structure of the second eigenspace (PROVED; standard in spirit)

**Lemma 1.** For every tree and bounded q there is a point p with λ2 = min_j d_j. With I = {j : d_j = λ2}, the multiplicity of λ2 is m = |I| - 1, and the eigenspace is
E = { Σ_{I} x_j ψ_j : Σ_{I} x_j v_j = 0 }.
Hence m ≤ (largest degree, at least 2) - 1, and all second eigenfunctions vanish at p. The closures of {u2 > 0} and {u2 < 0} are unions of branches at p, so both are connected and meet only at p. The zero set is connected too. This gives what the proof of Corollary 5.3 of the source needs, also when λ2 is multiple; G₊ and G₋ there are these closures (the open sets can be disconnected when λ2 is multiple).

Proof. A second eigenfunction u is orthogonal to u1, so it changes sign. Let p be a boundary point of a component of {u > 0} at which u is not identically zero nearby. By Kirchhoff there are branches B, B' at p, each starting with an edge on which u is not zero and u' ≠ 0 at p. So λ2 is a Dirichlet eigenvalue on both. Suppose some d_0 < λ2 on a branch B_0. One of B, B', say B', is different from B_0; let w be u on B' and 0 elsewhere. Take η in H¹(T) with η(p) = 1. For the form b = a_q - λ2: b(ψ_0,ψ_0) < 0, b(ψ_0,w) = 0, b(w,w) = 0, b(w,η) = ∓w'(p) ≠ 0. After removing the ψ_0 part of η the pair (w,η) still has an indefinite form. So b is negative on a two-dimensional space, i.e. two eigenvalues lie below λ2. Contradiction. So all d_j ≥ λ2, with equality on B and B'. If u is any second eigenfunction, Green's identity with ψ_j on B_j, j in I, gives u(p)v_j = 0. So u(p) = 0, u restricted to B_j is a multiple of ψ_j for j in I and is 0 otherwise. Kirchhoff gives the condition. ∎

**Interlacing at any point p** (rank-one restriction): if e_(1) ≤ e_(2) are the two lowest Dirichlet-at-p eigenvalues over all branches, λ1 < e_(1) ≤ λ2 ≤ e_(2). If e_(1) < e_(2), λ2 is the unique zero of ΣF_j in (e_(1), e_(2)), provided the Dirichlet eigenfunctions of both have a nonzero slope at p. This holds for lowest branch eigenvalues; a second eigenvalue of one branch may have slope zero. Below, strictness is used only when e_(2) is a lowest branch eigenvalue; otherwise only λ2 ≤ e_(2) is used.

**Simplicity for trivial reasons.** If M < λ3(0) - λ2(0), λ2(q) is simple for every q in F_M, since λ3(q) ≥ λ3(0) > λ2(0)+M ≥ λ2(q).

## 2. First-order condition and form of every maximiser (PROVED)

**Theorem 2.** Let T be any compact metric tree, M > 0, q̂ a maximiser of Γ over F_M; p, I as in Lemma 1.

(a) There are weights y_j ≥ 0 (j in I), Σ y_j² = 1, with the polygon rule
  y_j v_j ≤ Σ_{i in I, i≠j} y_i v_i for every j in I,
and q̂ = M where ρ > u1², q̂ = 0 where ρ < u1², with ρ = y_j²ψ_j² on B_j (j in I) and ρ = 0 on the other branches.

(b) q̂ takes only the values 0 and M, and it jumps at most once, from 0 to M, on every path starting at p. So q̂ is single-well with centre p.

(c) max over F_M = max over SW_M, and the maximisers in the two classes are the same. In particular (b) holds for every maximiser in SW_M, **with no assumption that λ2 is simple** (Remark 4.4 of the source shows the step form under that assumption).

Proof. For q in F_M the right derivative of Γ at q̂ towards q is min over density matrices ρ on E of ∫(q-q̂)(ρ(x,x)-u1²). It is ≤ 0 for all q. F_M is convex and weak-star compact, the set of ρ is convex and compact, and the expression is affine in each. The minimax theorem gives one ρ that works for all q. That is the bang-bang rule. By Lemma 1, ρ(x,x) = R_jjψ_j² on B_j with R ≥ 0 on span{e_j : j in I}, Rv = 0, tr R = 1. Put y_j² = R_jj. The matrix (v_iR_ijv_j) is the Gram matrix of vectors that sum to zero and have lengths y_jv_j; such vectors exist iff the polygon rule holds.

(b) By (W), y_jψ_j/u1 is strictly increasing away from p on B_j if y_j > 0. So {ρ > u1²} is reached once along each path, and {ρ = u1²} is a null set.

(c) follows from (b) and SW_M ⊂ F_M. ∎

Remarks.

- m = 1: |I| = 2 and y_1v_1 = y_2v_2, the usual condition.
- Converse: any y with the polygon rule comes from some R, so (a) is the complete first-order condition. Strict inequalities with all y_j > 0 mean that some admissible R has full rank |I|-1; equality for one j forces rank 1. Equality is therefore the natural boundary between multiple and simple λ2 (heuristic, not used below).
- For any convex class K the same argument gives ρ with ∫(q-q̂)(ρ-u1²) ≤ 0 for q in K, for instance K = C_M.
- Standard: the derivative formula and the bang-bang rule, which for domains is in [2], together with the connectedness of {V = 0} when E2 is simple. Added here: the combination with Lemma 1, which gives (b), (c) and the polygon rule.

## 3. The one-edge problem
On [0,1] (0 = hub, 1 = leaf, Neumann at 1) let d(q), N(q) be the lowest eigenvalues with Dirichlet, Neumann at 0; ψ, φ > 0 normalised. Let g(M) = max{d-N : 0 ≤ q ≤ M}, and g_c(M) the same over convex q.

**Lemma 3 (PROVED).** (i) Every maximiser for g is σ_c = M·1_{(c,1]}, 0 < c < 1. (ii) Every maximiser for g_c is a hinge h_s = M (x-s)₊/(1-s), 0 < s < 1. (iii) c ↦ N(σ_c) and s ↦ N(h_s) are strictly decreasing.

Proof. The derivative of d-N is f = ψ²-φ². By (W) f changes sign once, from - to +, at some c, and ∫f = 0. This gives (i), and (iii) is monotonicity in q.

(ii) A maximiser q maximises Q ↦ ∫Qf over the convex class. First, q is non-decreasing. Otherwise let x_0 > 0 be the point where q is smallest, k = q(x_0)-q on [0,x_0] and k = 0 beyond. k is non-decreasing and not constant, so ∫kf = ∫(k-k(c))f > 0, and q+k is convex and admissible. So q = q(0) + ∫(x-s)₊dν(s), ν ≥ 0. Let A(s) = ∫(x-s)₊f dx/(1-s). Then ∫qf is q(0)·0 + ∫(1-s)A(s)dν(s) with ∫(1-s)dν = q(1)-q(0) ≤ M-q(0). Let b(s) = ∫ₛ¹(x-s)f, so A = b/(1-s), A' = K/(1-s)² with K = b'(1-s)+b, K' = f(s)(1-s), K(1) = 0, K(0) = ∫xf > 0. Since f is - then +, K falls on [0,c], rises to 0 on [c,1]; so K has exactly one zero s in (0,c) and A one maximum there, A(s) > A(0) = ∫xf > 0. So q(0) = 0 and ν sits at s with full mass. ∎

**Lemma 4 (PROVED, one value computer-assisted (interval arithmetic)).** For 0 < M ≤ 0.4 the cut c = c_M is unique; c_M → 1/2 as M → 0.

Proof. Let h(c) = (d-N)(σ_c); h' = -M e(c), e(c) = ψ(c)²-φ(c)². At a zero of e with common value U, second-order perturbation gives e' = 2U[(ψ'/ψ-φ'/φ)(c) + M(S_D-S_N)], S = Σ' u_i(c)²/(λ_i-λ_1) over the higher eigenfunctions. S_D ≥ 0. With m = √M:

- S_N ≤ π²/(π²-M): S_N is the largest value of w(c)²/(∫w'²+(q-N)w²) for w ⊥ φ. Such w has a zero, so w(c)² ≤ ∫w'²; the form is ≥ (π²-M)||w||², hence ∫w'² ≤ π²/(π²-M) times the form.
- (ψ'/ψ-φ'/φ)(c) = (d-N)∫ over [c,1] of ψφ, divided by (ψφ)(c), ≥ (π²/4-M)(1-c)/cosh m, since ψ is increasing (M < π²/4) and φ(x)/φ(c) ≥ 1/cosh m.
- With k± = √(π²/4±M): φ(c)² ≤ cosh²m, and ψ(c)² ≥ 2cos²(k₊(1-c))/(1+sin(2k₋)/(2k₋)). So at a zero of e, 1-c ≥ β := arccos(√Q)/k₊, Q = cosh²m (1+sin(2k₋)/(2k₋))/2.

Hence e' > 0 if (π²/4-M)β/cosh m > Mπ²/(π²-M). The left side decreases and the right side increases in M; at M = 0.4 the difference is at least 0.05889 (computer-assisted, interval arithmetic). So every critical point of h is a strict maximum, and there is only one. At M = 0, e = -cos πx. ∎

COMPUTED: for M = 0.5, 3, 10, 40, 200 the function h has one critical point on a grid of 200 cuts. Uniqueness of c for all M: OPEN (not needed for multiplicity).

## 4. The equal star: λ2 need not be simple (PROVED)
T = star with n ≥ 3 edges of length 1. For length a use a²M in place of M and eigenvalues times a^{-2}.

**Theorem 5 (every M > 0).** If λ2(q) is multiple, q in F_M, then Γ(q) ≤ g(M). Equality holds iff q is radial with the same σ_c on every edge, c optimal; then λ2 has multiplicity n-1. In C_M the same is true with g_c(M) and hinges h_s.

Hence for every M, in each of the classes F_M, SW_M, C_M: either max Γ = g(M) (resp. g_c(M)), attained at a radial potential with multiplicity n-1, or max Γ is larger and λ2 is simple at **every** maximiser.

Proof. By Lemma 1, p is the hub (it needs ≥ 3 branches), and λ2 ≤ d_j for all j. Neumann decoupling gives λ1 ≥ min N_j = N_k. So Γ ≤ d_k-N_k ≤ g(M). Equality in decoupling forces u1 to be the Neumann ground state on each edge, so N_j = λ1 for all j; then d_j-N_j ≥ λ2-λ1 = g for all j, so all edges are optimal and all d_j = λ2. By Lemma 3(iii) equal N_j means equal cut. The radial potentials lie in SW_M, resp. C_M (outward slopes at the hub are ≥ 0), and λ2 = min d_j there (choose x orthogonal to v: eigenvalue d, and λ2 ≥ e_(1) = d). ∎

**Theorem 6 (small M; constants computer-assisted (interval arithmetic)).** Let M₀(n) be the root of
 ℛ(M) := (s₊/s₋)(r₊/r₋)(π²/4+M)/(π²/4-M) = (n-1)²,
s₊ = ∫₀¹cos²(√M y)dy/cos²√M, s₋ = ∫₀¹cosh²(√M y)dy/cosh²√M, 1/r₊ = ∫₀¹(sin k₊x/k₊)²dx, 1/r₋ = ∫₀¹(sin k₋x/k₋)²dx.
For 0 < M < M₀(n) every maximiser of Γ, in F_M, in SW_M and in C_M, is radial (σ_c, resp. h_s on each edge), and λ2 has multiplicity n-1 there. Certified lower bounds: M₀(3) ≥ 0.53516, M₀(4) ≥ 0.82852, M₀(5) ≥ 1.02240, M₀(10) ≥ 1.49043 (the first two are 0.535169... and 0.828522...); ℛ(0.5) ≤ 3.642 < 4, so M ≤ 1/2 works for every n ≥ 3. For M ≤ 0.4 the maximiser in F_M and SW_M is unique (Lemma 4).

Proof. Let g be g(M) or g_c(M). Radial potentials reach g. Suppose Γ(q) ≥ g; put λ = λ1, μ = λ+g ≤ λ2, and order d_1 ≤ d_2 ≤ ... . Always d_j-N_j ≤ g. (Second Dirichlet eigenvalues are ≥ 9π²/4 and play no role.)

Case (a): μ ≤ d_1. Then N_j ≥ d_j-g ≥ λ, so F_j(λ) ≤ 0 for all j; the sum is 0, so N_j = λ, d_j-N_j ≥ g, and every edge is optimal with the same N: q is radial.

Case (b): μ ≥ d_2. Then λ2 = d_2 = μ. If d_1 < d_2, λ2 would lie strictly below d_2; so d_1 = d_2 = μ, case (a).

Case (c): d_1 < μ < d_2. Since μ ≤ λ2 and ΣF_j increases on (d_1,d_2), ΣF_j(μ) ≤ 0. We show ΣF_j(μ) > 0. For j ≥ 2, δ_j := N_j-λ ≥ d_j-g-λ > 0, and d_j-μ ≤ δ_j. So F_j(λ) < 0 for j ≥ 2, F_1(λ) > 0, η := λ-N_1 > 0 and μ-d_1 ≥ η. Now
 F_j(μ)-F_j(λ) ≥ v_j² g/((d_j-μ)(d_j-λ)) ≥ r₋g/(δ_j(π²/4+M)) (j ≥ 2),
 F_1(μ)-F_1(λ) ≥ -v_1² g/((μ-d_1)(d_1-λ)) ≥ -r₊g/(η(π²/4-M)),
because π²/4 ≤ d_j ≤ π²/4+M, 0 ≤ λ ≤ M, and r₋ ≤ v_j² ≤ r₊ (compare the solution with φ(0)=0, φ'(0)=1 with sin(k±x)/k±; k₊ ≤ π). Next F_j' = ∫u²/u(0)². For spectral values in [0,M] the Riccati equation from the leaf gives cosh(my)/cosh m ≤ u(y)/u(hub) ≤ cos(my)/cos m, y the distance from the leaf, so s₋ ≤ F_j' ≤ s₊. From ΣF_j(λ) = 0: s₋Σ_{j≥2}δ_j ≤ F_1(λ) ≤ s₊η, and Σ_{j≥2}1/δ_j ≥ (n-1)²/Σδ_j ≥ (n-1)²s₋/(s₊η). Adding up,
 ΣF_j(μ) ≥ (g/η)[ (n-1)² r₋s₋/(s₊(π²/4+M)) - r₊/(π²/4-M) ] > 0 for ℛ(M) < (n-1)². ∎

(ℛ(0) = 1 and ℛ increases on (0,π²/4): with m = √M and 0 ≤ y ≤ 1, cos(my)/cos m increases and cosh(my)/cosh m decreases in m, so s₊ increases and s₋ decreases; sin(kx)/k decreases in k for kx ≤ π, and k₊ increases, k₋ decreases in M, so r₊ increases and r₋ decreases; the last factor increases. As ℛ → ∞ for M → π²/4, the root M₀(n) exists and is unique.)

**Theorem 7 (large M: not true for every M; three values computer-assisted (interval arithmetic)).** On the equal star, n ≥ 3, M ≥ 30: λ2 is simple at every maximiser in F_M and SW_M.

Proof. By Theorem 5 it is enough to find q in SW_M with Γ(q) > g(M). Take q = 0 at distance < w = π/√M from one leaf and M elsewhere. Decouple the edge from the rest with Neumann conditions: the rest has spectrum ≥ M; on the edge, values k² < M solve k tan(kw) = κtanh(κ(1-w)) with kw < π, κ² = M-k², which has one solution. So λ2(q) ≥ M. Also λ1(q) < d_1. For M = 30, 1-d_1/M ≥ 0.8562, and this quotient increases with M (in scaled variables only the length √M-π changes).

Upper bound for g(M) = max_c (d-N)(σ_c), θ = c√M. If θ ≤ 2.2: d ≤ π²/4+M and N(σ_c) ≥ N at θ = 2.2, so (d-N)/M ≤ 1+π²/(4M)-N/M, which is ≤ 0.8486 at M = 30 and decreases in M: in scaled variables at fixed θ, N/M = k² with k tan(kθ) = √(1-k²) tanh(√(1-k²)(√M-θ)), whose right side increases with M, so N/M increases. If θ ≥ 2.2: d/M ≤ k² with 2.2k = π-arcsin k (the half-line problem lies above, as tanh < 1), so (d-N)/M ≤ 0.8267. The three values are certified by interval arithmetic. Both upper bounds are < 0.8562. ∎

So the symmetric potential is **not** the maximiser for every M.

COMPUTED, n = 3, F_M = SW_M: gap of the best radial step / best well inside one edge:
M = 3: 3.5588 / 2.913; M = 5: 4.4290 / 4.2642; M = 6: 4.9017 / 5.0483; M = 10: 6.9924 / 8.4265; M = 30: 19.450 / 25.720. The two families cross at M ≈ 5.54. The search for M ≤ 5 over three independent cuts from the hub returned the radial step. At the tested values M = 6, 10, 30 the well inside one edge is better, so by Theorem 5 λ2 is simple at every maximiser there (computed, for M = 30 proved).

COMPUTED, convex class, n = 3: radial hinge / hinge rising from one leaf: M = 1: 2.705 / 2.471; M = 10: 5.361 / 5.546; M = 100: 28.77 / 31.57. So the convex class also changes to simple λ2, below M = 10.
These comparisons do not prove where the change happens; a local search can miss the best potential, since the radial step is still a local maximum at M = 10.

OPEN: that the set of M with a multiple λ2 is one interval (0, M_c]; a proof of which case holds for M₀(n) ≤ M < 30.

## 5. No symmetry is needed (PROVED)

**Theorem 8 (any branch).** Let B be any compact metric tree with a root of degree one, not necessarily symmetric, and T = n ≥ 3 copies of B joined at the root. There is M₀(B,n) > 0, not explicit, such that for 0 < M < M₀ every maximiser of Γ in F_M (equivalently SW_M) has λ2 of multiplicity n-1.

Proof. Replace "edge" by B in the proof of Theorem 6, with g_B(M) = max_{0≤q≤M on B}(d-N). It used only d_j-N_j ≤ g_B, that g_B is reached by equal copies, interlacing, and two-sided bounds of F_j' on [0,M], of v_j², and of d_j-λ. As M → 0 these bounds tend to |B|, v(0)², d(0), the same from both sides and uniformly in q; v(0) > 0; the second Dirichlet eigenvalue of B stays above μ. So the bracket tends to a positive multiple of (n-1)²-1 > 0. In case (a) all d_j equal λ+g, so the multiplicity is n-1. ∎

**Theorem 9 (stability under independent changes of all lengths).** Let T be as in Theorem 8 and M < M₀, M₀ reduced if necessary; or let T be the equal star and M any value for which max Γ = g(M) and it is attained only at multiple λ2 (proved for M < M₀(n)). There is ε = ε(T,M) > 0, not explicit (it comes from a compactness argument), such that if every edge length of T is changed independently by less than ε, every maximiser in F_M (equivalently SW_M) still has λ2 of multiplicity exactly n-1.

Proof. Suppose T_l → T and maximisers q_l on T_l contradict this. Rescale edges linearly. A subsequence has q_l → q̂ weak-star, eigenvalues converge, eigenfunctions converge uniformly, max Γ converges, and q̂ is a maximiser on T. The matrices ρ_l of Theorem 2 (on second eigenspaces E_l) converge to ρ on E, and ∫(q-q_l)(ρ_l-u1²) ≤ 0 passes to the limit. At q̂, all d_j are equal and each q̂_j maximises d-N on B, so (Lemma 3(i) on B, by (W)) q̂_j = M·1{ψ_j > φ_j}, φ_j the normalised Neumann ground state. u1 = κ_jφ_j on B_j, κ_j > 0. The limit condition says q̂_j = M·1{√R_jj ψ_j > κ_jφ_j}. ψ_j/φ_j is continuous and strictly increasing away from the hub and takes values on both sides of 1. So √R_jj = κ_j > 0 for **every** j.

On T_l there are two cases (interlacing at the hub).

- λ2 = e_(1) = e_(2). All second eigenfunctions vanish at the hub and live on I_l = {j : d_j = λ2}. For a fixed I along a subsequence R_jj = 0 for j outside I. So I is everything. Each d_j is a simple lowest eigenvalue of its branch, so the second eigenspace is {Σx_jψ_j : Σx_jv_j = 0}, of dimension exactly n-1, also when B has inner vertices of larger degree.
- e_(1) < λ2 < e_(2). λ2 is simple, u2 ≠ 0 at the hub, and u2 has the sign of u2(hub) on all branches but one, B_1. In the limit u2 = Σx_jψ_j, x_j ≥ 0 for j ≥ 2, |x_j| = κ_j, Σx_jv_j = 0, so κ_1v_1 = Σ_{j≥2}κ_jv_j. On the equal star all κ_jv_j are equal: 1 = n-1, false. For general B all κ_jv_j tend to one positive number as M → 0: false for small M. ∎

So multiple λ2 at the maximiser occurs on open sets of edge lengths, on trees without any symmetry. **Largest multiplicity:** at most (largest degree, at least 2) - 1 by Lemma 1, attained for every degree ≥ 3 by Theorem 6.

The order of limits matters: for fixed unequal lengths with λ2(0) simple and M < λ3(0)-λ2(0), λ2 is simple. For nearly equal lengths the multiple regime is roughly |length differences| ≪ M < M_c.

COMPUTED (M = 2, stars; candidate: choose cuts with all d_j equal, best common value; then compare with a direct search over all cuts from the hub). Agreement to 7 digits, trace condition Σy_j² = 1 and polygon rule satisfied:
lengths (1,1.02,1.05): cuts (.5395,.5061,.4457), y² = (.289,.317,.394); (1,1.03,1.05,1.08): multiplicity 3; (1,1,1.1), (1,1,1.2), (1,1.1,1.1), (.9,1,1): multiplicity 2. A finite-difference matrix (200 cells per edge) gives λ2 = 3.9914, λ3 = 3.9937, λ4 = 10.50 for the first one (grid error in the cut positions). At M = 2 the first-order condition can be met at least up to lengths (1,1,1.4), the end of the tested range; global optimality there was not tested.

OPEN: an explicit ε; an exact description of the multiple region; stability for the convex class.

## 6. Minimisers
Single-well minimisers have simple λ2 by Theorem 4.3 of the source. For domains without shape constraint the same is Theorem II.3 of [2]. The source has no simplicity statement for convex minimisers.

**Theorem 10 (PROVED).** On a star with n ≥ 3 edges of arbitrary lengths, λ2 is simple at every minimiser of Γ in C_M, for every M > 0.

Proof. Let q be a minimiser with multiplicity m ≥ 2. Then p is the hub and |I| ≥ 3. At a minimiser, ∫P(u²-u1²) ≥ 0 for **every** normalised u in E and every P with q+tP in C_M for small t > 0.
On each edge e some u in E, u ≠ 0, vanishes (|I| ≥ 3). So ∫ₑ P u1² ≤ 0 for P supported in e: no admissible P ≥ 0, P ≠ 0 is supported in e.

(1) q → M at each leaf; otherwise P = (ε-dist(x,leaf))₊ is admissible. (2) q is linear on each edge; otherwise P = chord - q on that edge is admissible (the outward slope at the hub does not decrease). So q goes linearly from h at the hub to M on every edge. If h = M, q is constant; then q = 0 is also a minimiser and violates (1). So h < M and all outward slopes are positive.

On I the lengths are equal (for profiles h+(M-h)x/a, d is strictly decreasing in a), so ψ_j = ψ and u1² = wχ² are the same on these edges, χ the normalised restriction of u1 (not the φ of Sections 3 to 5), 3w ≤ 1. Take e in I, x the distance from the hub, P = -x on e: admissible, since the slope on e is positive. Take u = √(2/3)ψ on e and -√(1/6)ψ on two other edges of I. By (W) ψ²/χ² increases, so ∫xψ² ≥ ∫xχ², and
 ∫P(u²-u1²) = -∫x((2/3)ψ²-wχ²) ≤ -(1/3)∫xχ² < 0. Contradiction. ∎

OPEN: convex minimisers on other trees.

Conjecture 5.1 of the source (constants rarely minimise in C_M) is a different question; the preprint [3] reports a disproof. It does not treat maximisers or simplicity at optimisers.

## 7. What follows for the two questions

- Remarks 4.4 and 4.6(2): λ2 is not necessarily simple at a maximiser. For single-well potentials this happens on open sets of edge lengths, for convex potentials it is proved on equal stars, in both cases for small M. It is no classification: on the equal star with a²M ≥ 30 λ2 is simple at every single-well maximiser.
- The step form of single-well maximisers holds without simplicity (Theorem 2). The jumps are at zeros of ρ-u1², where ρ may belong to several second eigenfunctions.
- For convex maximisers on the equal star with multiple λ2 there is one kink per edge (Lemma 3(ii)). For convex maximisers OPEN: the form on general trees, stability under changes of lengths, and simplicity for large M.

## 8. What is standard

- From [2]: the expectation of degeneracy at the maximum, and the alternative "degenerate, or bang-bang with {V = 0} connected" for domains.
- Standard tools: derivatives of clusters of eigenvalues, the minimax theorem, interlacing, Neumann decoupling, partial fractions of F_j, the Wronskian argument (W). Lemma 1 is the analogue of the known characteristic vertex of a tree.
- To our knowledge new: Theorem 2(b),(c) without simplicity, the polygon rule, Theorems 5 to 10.

## References

- [1] Optimizing the fundamental eigenvalue gap of quantum graphs. J. Phys. A: Math. Theor. 57, 385205 (2024), doi 10.1088/1751-8121/ad6410.
- [2] On minimal and maximal eigenvalue gaps and their causes. Pacific J. Math. 147, 1-24 (1991), doi 10.2140/pjm.1991.147.1.
- [3] An open family of counterexamples to the fundamental gap conjecture for metric trees. Preprint (2026), Zenodo 24540666.
- [4] Stable minimization of the fundamental gap by constant potentials on branching metric trees. Preprint (2026), Zenodo 25704047.
- [5] On the spectral gap of a quantum graph. Ann. Henri Poincaré 17, 2439 (2016), quoted here from [6].
- [6] Bounds on eigenvalue ratios of quantum graph Laplacians. Preprint (2026), arXiv 2603.26172.
