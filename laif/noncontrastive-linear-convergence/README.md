# Convergence of the linear stop-gradient flow of non-contrastive learning

2026-12-10

Non-contrastive methods such as BYOL and SimSiam train an encoder and a predictor so that the prediction from one view
matches the embedding of the other view, with a stop-gradient or an exponential moving average (EMA) on the target
branch. In [1] these procedures are studied as dynamical systems in the linear case: encoder x ↦ Ax, target
y ↦ Cy, predictor z ↦ Bz, with x, y ∈ R^m, A, C ∈ R^{n×m}, n > m, B ∈ R^{n×n}, weight decay λ > 0, and the flow

    A' = −(Bᵀ R + λA),   B' = −(R Aᵀ + λB),   C' = κ(A − C),   R = B A Σ − C Σ_yx,

with Σ = E[xxᵀ], Σ_yx = E[yxᵀ] and κ = 1 − α > 0. The stop-gradient flow (SG) is the case C = A. In [1] the equilibria are
characterized as finitely many algebraic varieties, they are shown to be asymptotically stable in general
(Proposition 4.10 of [1]), and for a scalar input (m = 1) they are two spheres S₁, S₂ of radii

    r_{1,2} = (|τ| ∓ √Δ)/(2ρ),   Δ = τ² − 4ρλ,   ρ = Σ, τ = Σ_yx,

with S₂ attracting and S₁ of saddle type. The convergence of the SG and EMA flows is left open in [1] (Section 4.3),
where every one of 10,000 random trials with m = 1 converged. A per-mode analysis for isotropic data is in [2], under the
assumption of a symmetric predictor; there the fixed points are symmetric, the asymmetric part is observed to vanish in
simulations, and the non-symmetric case is left open. When the predictor is set from the statistics of its input
instead of trained, a linear network provably learns a desirable projection [7], and the eigenmode dynamics of such
closed-form predictors under Euclidean and cosine losses are in [8].

This folder proves global convergence for m = 1 and for isotropic data in every dimension, shows that the predictor
becomes symmetric, and describes the structure of the equilibrium sets.

- **Theorem 1 (any m, SG and EMA).** The matrix D = BᵀB − AAᵀ satisfies D(t) = e^{−2λt} D(0) exactly. On the invariant
  set {D = 0}, the column space of A is constant in time.
- **Theorem 2 (SG, m = 1).** For every initial condition the SG flow converges to a single equilibrium: the origin, a
  point of S₂ or a point of S₁. The starts that converge to S₁ lie in a set of measure zero, the basins of the origin and
  of S₂ are open, and S₂ exists exactly when Δ > 0.
- **Proposition 3 (EMA, m = 1).** The same holds for the EMA flow, with C → A in the limit.
- **Proposition 4 (any m).** No nonzero equilibrium of either flow is isolated: each lies on an orbit of equilibria of
  dimension at least k(2n − k − 1)/2 with k = rank A ≥ 1 (m(2n − m − 1)/2 if A has rank m), and every direction along the orbit is a zero eigenvector of the Jacobian. This hints at a possible gap in the
  asymptotic stability of Proposition 4.10 of [1]. Its conclusion holds in the form of a normally attracting set of
  equilibria: when the other eigenvalues have negative real part, every solution that starts near such an
  equilibrium stays near it and converges to an equilibrium close to it.
- **Proposition 5 (any m, isotropic data).** For Σ = ρI and Σ_yx = τI with τ > 0 and A of full column rank, the trace of the polar factor of B on
  the column space of A, Φ = tr(B (AAᵀ)^{+1/2}), is nondecreasing on {D = 0}: its derivative is an explicit sum of
  squares, which vanishes only where that polar factor is orthogonal and symmetric. For m = 1, Φ = u.
- **Theorem 6 (symmetry of the predictor, any m).** For Σ = ρI and any symmetric Σ_yx, the SG flow satisfies
  ‖B − Bᵀ‖ ≤ (‖B₀ − B₀ᵀ‖ + ct) e^{−λt} from every initial condition, with c determined by the start.
- **Theorem 7 (isotropic data, any m).** For Σ = ρI, Σ_yx = τI with τ > 0 and Δ ≠ 0, the SG flow converges from every
  initial condition to an equilibrium with B symmetric positive semidefinite, eigenvalues in {0, r₁, r₂}, and AAᵀ = B².
  Limits with an eigenvalue r₁ arise only from a set of starts of measure zero. (For τ < 0 replace B by −B.)

## Results

### Theorem 1

For both flows, B'ᵀB + BᵀB' − A'Aᵀ − AA'ᵀ = −2λ(BᵀB − AAᵀ), since the terms with R cancel (C enters only through R).
Hence D(t) = e^{−2λt} D(0), and {D = 0} is invariant. On it, the range of Bᵀ equals the range of BᵀB = AAᵀ, which is the
column space of A, and A' = −BᵀR − λA has its columns in that space. For a fixed vector v put y = Aᵀv. Then |Bv| = |y|, so |y'| ≤ c|y| on every
bounded time interval, and y vanishes at all times or at none. So the orthogonal complement of the column space, and with it the space, does not move.

### Theorem 2

Let m = 1, ρ > 0, τ ≠ 0, Δ ≠ 0, and write a = A ∈ Rⁿ. Replacing B by −B changes the sign of τ, so let τ > 0.

On {D = 0}, BᵀB = aaᵀ forces B = w âᵀ with |w| = r = |a| and â = a/r constant (Theorem 1). With u = (w · â)/r ∈ [−1, 1]
the flow reduces to the planar system

    r' = r(τ u r − ρ r² − λ),   u' = τ r (1 − u²),

so u is nondecreasing along every solution: a Lyapunov function. Its equilibria with r > 0 are u = 1 and
ρr² − τr + λ = 0, that is, the spheres S₁ and S₂.

Proof. Solutions are bounded: |Ba|² = |a|⁴ + aᵀDa gives a' · a ≤ −ρ|a|⁴ + τ|a|³ + c(1 + |a|²), and
‖B‖² = |a|² + tr D. Let K be the omega-limit set of a solution. It is compact, invariant and internally chain
transitive, and it lies in {D = 0}. The origin attracts every nearby solution (the linearization there is −λ), so if K
contains the origin the solution converges to it. Otherwise r is bounded below on K, the map (a, B) ↦ (r, u) is
continuous on K and carries the flow to the planar system, and the image of K is internally chain transitive. The
function −u decreases strictly off the set {|u| = 1}, on which it takes only the two values ±1, so the image lies in
{|u| = 1} with u constant [3, Proposition 6.4]. On u = −1, r decreases strictly, which leaves no such set; on u = 1 the
flow is the scalar equation r' = r(τr − ρr² − λ), whose internally chain transitive sets are its zeros r₁, r₂. So
(r, u) → (rᵢ, 1) for i = 1 or 2. The direction â also converges: writing B = w âᵀ + B_⊥ with B_⊥ = B(I − ââᵀ), one has
B_⊥ᵀB_⊥ = (I − ââᵀ) D (I − ââᵀ), so the component of a' orthogonal to a is at most ρ‖D‖ r + τ‖D‖^{1/2} r, and
|â'| ≤ c e^{−λt} is integrable. Then w → rᵢ â_∞ and B → rᵢ â_∞ â_∞ᵀ, a single point of Sᵢ. Every point of S₁ has
an eigenvalue (√Δ/(2ρ))(|τ| − √Δ) > 0 of the Jacobian (the computation of [1]), so a solution that converges to S₁
eventually lies in the local center-stable manifold, of codimension one, of a point of S₁ [5]. Covering S₁ by
countably many such neighbourhoods and pulling back by the flow at integer times shows that these starts lie in a
countable union of C¹ submanifolds of codimension one. When Δ < 0 the origin is the only equilibrium and every solution
converges to it.

The basins are open. The origin is a sink. At a point (râ, rââᵀ) of Sᵢ the Jacobian splits in coordinates adapted
to â. The (n − 1)² entries of B orthogonal to â in both indices give the eigenvalue −λ. For each direction orthogonal
to â, the encoder component and the two predictor components give 0 (the rotation of â), −2λ and −(ρr² + λ). The
radial part gives −2λ (the decay of D) and r(τ − 2ρr). So the kernel is the tangent space of Sᵢ, of dimension n − 1.
On S₂, where τ − 2ρr₂ = −√Δ, every other eigenvalue is negative, so S₂ is normally attracting and its basin is open
[4]. On S₁ the only positive eigenvalue is r₁√Δ.

### Proposition 3

For the EMA flow with m = 1 the target c follows c' = κ(a − c), κ > 0, and R = ρBa − τc. Replacing (B, τ) by
(−B, −τ) maps solutions to solutions, so let τ > 0.

Proof. Solutions are bounded. With x = |a|, y = |c| and ‖D‖ ≤ d₀, the identities |Ba|² = x⁴ + aᵀDa and
a' · a = −ρ|Ba|² + τ (Ba) · c − λx² give xx' ≤ −ρx⁴ + ρd₀x² + τx(x² + d₀)^{1/2} y, and yy' ≤ κy(x − y). While
y ≤ x the first bound is at most x² h(x²) with h(s) = −ρs + ρd₀ + τ(s + d₀)^{1/2}, which is concave with h(0) ≥ 0, so
h < 0 beyond its positive zero. For R² beyond that zero the quantity max(x, y) cannot grow while it is at least R,
and ‖B‖² = x² + tr D.

Let K be the omega-limit set. It is compact, invariant, internally chain transitive and contained in {D = 0}. On
{D = 0} the set {a = 0} forces B = 0 and is invariant with c' = −κc, so if K meets it, K contains the origin. The
linearization at the origin has the eigenvalues −λ and −κ, so the solution then converges to the origin.

Otherwise r = |a| is bounded below on K. On {D = 0} with a ≠ 0 one has B = w âᵀ, so a' = −â wᵀR − λa is parallel
to a and â is constant along every orbit in K. The component c_⊥ of c orthogonal to â then satisfies c_⊥' = −κc_⊥.
Since K is invariant and bounded, c_⊥ grows without bound along the backward orbit of any point with c_⊥ ≠ 0, which
is impossible, so c_⊥ = 0 on K. With p = c · â and u = (w · a)/r², the flow on K becomes

    r' = r(τ u p − ρ r² − λ),   p' = κ(r − p),   u' = τ p (1 − u²),

and the image K′ of K under (r, p, u) is compact, invariant and internally chain transitive for this system (the
map is uniformly continuous on K and carries orbits to orbits). On K′
one has p > 0, since backwards in time p' = κ(r − p) drives any p ≤ 0 to −∞. So u increases strictly off {|u| = 1}
and, as in Theorem 2, K′ lies in {u = 1} or in {u = −1} [3, Proposition 6.4]. On u = −1, r decreases strictly, which
no compact invariant set allows. On u = 1 the planar system

    r' = r(τ p − ρ r² − λ),   p' = κ(r − p)

is cooperative (∂r'/∂p = τr > 0, ∂p'/∂r = κ > 0), so along each orbit both coordinates are eventually monotone, in
forward and in backward time, where the system is competitive [6]. Every orbit in K′ therefore tends to equilibria at both ends. The equilibria are
(rᵢ, rᵢ) with ρrᵢ² − τrᵢ + λ = 0, and the Jacobian there has determinant κrᵢ(2ρrᵢ − τ): negative at r₁ (a saddle),
positive at r₂ with trace −2ρr₂² − κ < 0 (an attractor). If some orbit in K′ tends to (r₂, r₂), then K′ meets
the basin of this attractor, and an internally chain transitive set that does so lies in the attractor [3]. Otherwise
every orbit in K′ starts and ends at (r₁, r₁), since no orbit other than the attractor itself tends to (r₂, r₂) in
backward time. A nonconstant orbit leaves the saddle along its unstable eigenvector,
which is positive since the Jacobian is cooperative, so its velocity lies in {r' ≥ 0, p' ≥ 0} or in
{r' ≤ 0, p' ≤ 0}. Both sets are forward invariant for a cooperative system, so the coordinates stay monotone and
the orbit cannot return to (r₁, r₁). So K′ = {(r₁, r₁)}. When Δ < 0 there is no
equilibrium with r > 0, and K meets {a = 0}.

The direction â converges as in Theorem 2: the component of a' orthogonal to a is −B_⊥ᵀR with
‖B_⊥‖² ≤ ‖D‖, so |â'| ≤ c e^{−λt} once r is bounded below. Hence (a, B, c) → (rᵢ â_∞, rᵢ â_∞ â_∞ᵀ, rᵢ â_∞). The Jacobian at a point of Sᵢ splits as
for the SG flow, with an extra eigenvalue −κ for each direction orthogonal to â (the target component), and with the
radial eigenvalue r(τ − 2ρr) replaced by the two eigenvalues of the planar Jacobian above. So the kernel is again the
tangent space of Sᵢ, S₂ is normally attracting with an open basin [4], and S₁ has exactly one positive eigenvalue.
The center-stable manifold argument of Theorem 2 then shows that the starts converging to S₁ lie in a countable
union of C¹ submanifolds of codimension one.

### Proposition 4

The flows are equivariant under the orthogonal group: (A, B, C) ↦ (QA, QBQᵀ, QC) maps solutions to solutions. At a
nonzero equilibrium A ≠ 0, since A = 0 forces B = 0 and C = 0. If A has rank k, the orbit has dimension at least
dim O(n) − dim O(n − k) = k(2n − k − 1)/2, which for k = m equals the dimension of the varieties {U√S : UᵀU = I} of [1]. The tangent vectors (KA, KB − BK, KC), with K skew-symmetric, lie in
the kernel of the Jacobian. They give a skew-symmetric M = DAᵀ − BᵀE, the case with eigenvalue 0 in the proof of
Proposition 4.10 of [1] (with P = AAᵀ = BᵀB, M = KP + PK − BᵀKB). Nearby equilibria on the orbit do not
converge to each other, so asymptotic stability holds for the set of equilibria and not for a single point. The
normally attracting form above follows from [4] when the kernel of the Jacobian equals the tangent space of the
equilibrium set and the other eigenvalues have negative real part. For m = 1 the spectra computed for Theorem 2 and Proposition 3 have this form.

### Proposition 5

On {D = 0}, with A of rank m, write B = OY on the column space of A, with Y = (AAᵀ)^{1/2} and O an isometry, and let Ō be the compression
of O to the column space of A, written in an eigenbasis of Y with eigenvalues y₁, ..., y_m > 0. Along the SG flow with
Σ = ρI and Σ_yx = τI,

    Φ' = τ [ Σ_ij (y_i² + y_j²)(Ō_ij − Ō_ji)² / (4(y_i + y_j)) + ½ Σ_i y_i (1 − ‖row_i Ō‖²) + ½ Σ_j y_j (1 − ‖col_j Ō‖²) ].

Proof sketch. Differentiating Φ = tr(B Y^{−1}) with Y' from the Sylvester equation YY' + Y'Y = (AAᵀ)' gives terms from
Σ, from Σ_yx and from λ. The λ terms cancel, and the Σ terms vanish because AΣAᵀ = ρY² commutes with Y. The Σ_yx
terms are τ tr Y − (τ/2) Σ_ij [y_i y_j (Ō_ij² + Ō_ji²) + (y_i² + y_j²) Ō_ij Ō_ji]/(y_i + y_j). Since the rows and columns
of Ō have norm at most 1, tr Y = ½ Σ_ij (y_i + y_j) Ō_ij² plus the two defect sums, and
(y_i + y_j)²/4 − y_i y_j/2 = (y_i² + y_j²)/4 completes the square. For m = 1 the formula is u' = τr(1 − u²) of Theorem 2.
With a general Σ the Σ terms equal ½ Σ_ij (AΣAᵀ)_ij (Ō_ji − Ō_ij)(y_j − y_i)/(y_i + y_j), which can be negative.

### Theorem 6

The Σ_yx term of B' is AΣ_yxAᵀ, which is symmetric, so K = B − Bᵀ satisfies K' = −λK − ρ(BP − PBᵀ) with P = AAᵀ. Then

    (‖K‖²/2)' = −λ‖K‖² − ρ⟨K, BP − PBᵀ⟩,   ⟨K, BP − PBᵀ⟩ = −2 tr(PKB).

On {D = 0}, P = BᵀB and −tr(BᵀB K B) = ‖BᵀB‖² − ⟨BᵀB, B²⟩ ≥ 0, since ‖B²‖ ≤ ‖BᵀB‖ (Frobenius norms; ‖B²‖² = ⟨BBᵀ, BᵀB⟩).
Off it, P = BᵀB − D adds at most 2ρ‖D‖‖K‖‖B‖, and D decays like e^{−2λt} (Theorem 1). With bounded trajectories,
(‖K‖²/2)' ≤ −λ‖K‖² + c e^{−2λt}‖K‖, which gives the bound.

### Theorem 7

With S = (B + Bᵀ)/2, Theorem 6 and Theorem 1 give S' = −f'(S) + g(t), with f(b) = λb²/2 − τb³/3 + ρb⁴/4 applied to the
spectrum and ‖g(t)‖ ≤ C(1 + t)e^{−λt}. On the limit set, where D = 0 and B = Bᵀ, the flow is B' = −∇F(B) with
F(B) = tr f(B), a gradient flow whose equilibria are the symmetric matrices with eigenvalues among the zeros 0, r₁, r₂ of
f'. F takes finitely many values on them, so the omega-limit set, which is internally chain transitive, consists of
equilibria with one spectrum [3, Proposition 6.4]. The matrix f'(S) commutes with S, so the spectral projector of each
group of eigenvalues with a common limit moves only through g, at speed at most C‖g‖ divided by the spectral gap:
the projectors converge, and so does S. Since A' = (−ρBᵀB + τBᵀ − λ)A and the bracket tends to 0 on the range of the
limit of B and to −λ on its kernel, exponentially fast, A converges as well. At an equilibrium with an eigenvector v
for r₁, the family A = A₀ + x vqᵀ, B = B₀ + y vvᵀ (A₀, B₀ orthogonal to v) is invariant and follows the m = 1 system
x' = −(ρy − τ)xy − λx, y' = −(ρy − τ)x² − λy, whose Jacobian at (r₁, r₁) has negative determinant
−2r₁²(2ρr₁ − τ)(ρr₁ − τ). So the full Jacobian has a positive eigenvalue there, and the center-stable manifold argument
of Theorem 2 applies. The Hessian of f at the zeros is f''(0) = λ and f''(r) = τr − 2λ, positive at r₂ and negative at r₁.

## Scope

Theorem 1 and Proposition 4 hold for every m; Theorems 6 and 7 hold for every m and n under the stated isotropy, for
the SG flow with equal learning rates for encoder and predictor (as in [1]; [2] allows a different rate for the
predictor). Theorem 2 and Proposition 3 concern a scalar input (m = 1), any n ≥ 2,
the continuous-time flow with constant κ, ρ > 0, τ ≠ 0 and λ > 0; Δ = 0, where S₁ and S₂ merge, is excluded. For m ≥ 2 the
convergence for a non-isotropic Σ, and of the EMA flow, is not covered here; in random trials with m = 2 (n = 3, random Σ, Σ_yx and λ) all
trajectories converged as well (numerical only). The stable-manifold statement uses the classical theory of normally
hyperbolic manifolds of equilibria [4], the center-stable manifold theorem [5] and the Lyapunov criterion for chain
transitive sets [3].

## Lean

The folder [`lean/`](lean/) holds the library `NcConv` (Lean 4.36.0-rc1, Mathlib revision `d875a8de5222f62cf1c2fafc7984588adadc990a`), with derivatives of matrix-valued curves taken entrywise (`HasMatDeriv`, from `SelfPred/Flow.lean`, included unchanged). It uses only the standard axioms; [`lean/axioms.txt`](lean/axioms.txt) lists the output of `#print axioms` for every named theorem.

- `NcConv/DLaw.lean`: Theorem 1. For every residual R the derivative of D = BᵀB − AAᵀ along the field is −2λD (`gap_field`), and along every solution of the flow on ℝ, for any trajectory of the target C (stop-gradient or moving average), D(t) = e^{−2λt} D(0) (`gap_law`). `gap_law_nonvacuous` gives a solution with D(0) ≠ 0.
- `NcConv/Lyap.lean`: the Lyapunov function of Theorem 2. On {D = 0} with m = 1, written with B = w âᵀ, the function u = (w · a)/|a|² satisfies u' = τ r (1 − u²) (`lyap_deriv`), lies in [−1, 1] (`abs_u_le`), and is nondecreasing for τ ≥ 0 (`lyap_mono`). `lyap_nonvacuous` gives a solution with τ > 0 and shows that the rate is positive off |u| = 1.
- `NcConv/Reduce.lean`: the reduction behind Theorem 2. For m = 1 (Σ = ρ, Σ_yx = τ, stop-gradient target), BᵀB = aaᵀ with a ≠ 0 forces B = |a|⁻²(Ba)aᵀ (`rank_one`), and every solution of the full flow on {D = 0} gives a solution of the reduced flow in a and w = Ba/|a| (`reduce`), with |w| = |a| (`wOf_bal`). By `gap_law` a balanced start suffices (`reduce_of_start`), so u is nondecreasing along every solution of the full flow from a balanced start with a ≠ 0 and τ ≥ 0 (`full_mono`). `reduce_nonvacuous` gives such a solution with τ > 0.
- `NcConv/Ema.lean`: the reduction behind Proposition 3. For the moving-average flow (C' = κ(A − C)) with m = 1 on {D = 0} and a ≠ 0, the encoder velocity is parallel to a for every target, so â is constant (`ema_par`); if the target is parallel to a, then r = |a|, p = c · a/r and u satisfy r' = r(τup − ρr² − λ), p' = κ(r − p) and u' = τp(1 − u²) (`ema_reduce`). `ema_reduce_nonvacuous` gives a solution of the moving-average flow with all hypotheses and τ > 0.
- `NcConv/Sym.lean`: Theorem 6 on the balanced set. With Σ = ρI and symmetric Σ_yx, K = B − Bᵀ satisfies K' = −λK − ρ(BP − PBᵀ) (`skew_field`); for P = BᵀB the pairing ⟨K, BP − PBᵀ⟩ is nonnegative (`pair_nonneg`, via `pair_eq` and the Cauchy-Schwarz inequality `frob_cs`) and can be positive (`pair_pos_example`); if BᵀB = AAᵀ at time 0 and ρ ≥ 0, then ‖K(t)‖² ≤ e^{−2λt}‖K(0)‖² for t ≥ 0 (`sym_decay`). `sym_decay_nonvacuous` gives a solution with a balanced start and K(0) ≠ 0.

- `NcConv/Scalar.lean`: the convergence in Theorem 2. For m = 1, ρ, λ > 0 and τ ≠ 0, a solution on [0, ∞) exists from every start (`exists_sol`), every solution is bounded (`bounded`), and it converges to the origin or to a point (r e, sign(τ) r e eᵀ) with |e| = 1 and ρr² − |τ|r + λ = 0 (`converges`). The case Δ = 0 is included. For Δ < 0 the limit is the origin (`zero_iff`), and the basin of the origin is open (`basin_open`). The proof is direct, without limit sets. `converges_nonvacuous` gives a solution that does not tend to 0.
- `NcConv/IsoConv.lean`: Theorem 6 and the convergence in Theorem 7. For Σ = ρI and symmetric Σ_yx every solution is bounded (`bounded_iso`) and ‖B − Bᵀ‖ ≤ (‖B₀ − B₀ᵀ‖ + ct)e^{−λt} from every start (`sym_decay_full`). For Σ_yx = τI, τ > 0 and Δ ≠ 0 every solution converges to an equilibrium with B positive semidefinite, eigenvalues in {0, r₁, r₂} and AAᵀ = B² (`converges_iso`). `iso_nonvacuous_skew` and `iso_nonvacuous_nonzero` give a non-symmetric solution and one with a nonzero limit.
- `NcConv/NullSet.lean`: the null sets and Proposition 4. The Jacobian at a point of S₁ has the eigenvalue r₁√Δ > 0 (`jac_positive_S1`); at a point of S₂ its eigenvalues are 0 or negative, and its kernel is the tangent space of S₂ (`jac_negative_S2`). The starts that converge to S₁ form a Lebesgue null set (`null_S1`), and so do, for isotropic data and any m, the starts whose limit has the predictor eigenvalue r₁ (`null_iso_r1`). The orthogonal group maps solutions on ℝ to solutions (`orbit_sol`), the orbit directions lie in the kernel of the Jacobian (`orbit_jac`), and for m < n no equilibrium with A ≠ 0 is isolated (`orbit_not_isolated_sg`, `orbit_not_isolated_ema`). `null_S1_nonvacuous` shows that the null set is not empty.

- `NcConv/Rest.lean`: for m = 1 the basin of S₂ is open (`basin_S2_open`), and `thm2_full` states Theorem 2 as a whole. `thm7_full` states Theorem 7 as a whole, for both signs of τ. The column space of A is constant on {D = 0} for every m and both flows (`colspace_const`). The orbit directions at an equilibrium span a space of dimension at least k(2n − k − 1)/2, k = rank A, in the kernel of the Jacobian, for both flows (`orbit_dim`, `orbit_dim_sg`). `thm2_nonvacuous`, `thm7_nonvacuous`, `colspace_nonvacuous` and `orbit_dim_nonvacuous` give examples.
- `NcConv/EmaConv.lean`: the convergence in Proposition 3 and Proposition 5. For m = 1, ρ, λ, κ > 0 and τ ≠ 0 the moving-average flow has a solution from every start (`ema_exists`), every solution is bounded (`ema_bounded`), and it converges to the origin or to a point (r e, sign(τ) r e eᵀ, r e) with ρr² − |τ|r + λ = 0 (`ema_converges`), also for Δ = 0. The proof uses the function ρr³/3 + λr + τp²/2 − τrp, which decreases along the planar system, in place of limit sets (`ema_planar`). For A of full column rank the derivative of Φ in Proposition 5 is the stated sum of squares (`prop5`), nonnegative for τ ≥ 0, and for τ > 0 zero only at a symmetric orthogonal polar factor (`prop5_mono`).

Assuming: for the null sets, that the starts of a C¹ flow that converge to an equilibrium with an unstable eigenvalue form a null set (`CenterStableNull`, from the center-stable manifold theorem [5]). It is a `Prop` that these theorems take as a hypothesis; all other theorems have no such hypothesis.

Not formalized: the open basin of S₂ and the null set of S₁ for the moving-average flow in Proposition 3, and the normally attracting form in Proposition 4.

## Simulations

`sim/` (NumPy, SciPy; each script asserts its claims):

- `sg_m1.py`: D(t) = e^{−2λt}D(0) to 10⁻⁶; constant direction of a and the reduced system on {D = 0}; 400 random runs in
  the setting of Section 4.3 of [1] (ρ ~ U[0, 3], τ ~ U[−1, 1], λ ~ U[0.01, 0.1], n = 2, normal starts), all
  converged by t = 2000, 264 to the origin and 136 to S₂ (80 % of the runs with Δ ≥ 0; 82.0 % in [1]); the Jacobian
  at points of S₂ and S₁ for n = 3: two zero eigenvalues, the rest negative on S₂, one positive eigenvalue on S₁ equal
  to the predicted value.
- `ema_m1.py`: the D law for the EMA flow; u nondecreasing along a solution on {D = 0} with p ≥ 0; 150 random runs
  (κ ~ U[0.05, 1]), all converged by t = 3000, 91 to the origin and 59 to S₂ with C = A.
- `ema_planar.py`: Proposition 3. The Jacobian of the planar system on u = 1 has determinant κr(2ρr − τ), negative at r₁ and positive with negative trace at r₂ (200 random parameter sets); on 30 random runs of the full EMA flow (n = 2 to 4, both signs of τ) max(|a|, |c|) stays below the box bound and the flow comes to rest; on S₁ and S₂
  the Jacobian spectra of the SG and EMA flows match the block formulas of Theorem 2 and Proposition 3.
- `iso_general.py`: Theorem 6 (the identity and its sign on {D = 0} in 500 states; ‖K(t)‖e^{λt}/√(1 + t) bounded
  along full trajectories with indefinite symmetric Σ_yx) and Theorem 7 (40 random isotropic runs with n = 2 to 5,
  m = 1 to n and τ of both signs: all converge, sign(τ)B symmetric positive semidefinite with eigenvalues in
  {0, r₁, r₂}, never r₁; the positive Jacobian eigenvalue at an equilibrium with an r₁ eigenvalue).
- `lyapunov_iso.py`: Proposition 5 against finite differences of the flow in 300 random states (m = 1 to 4,
  n = m to m + 2), relative error below 10⁻⁷; the case m = 1; a state with Φ' < 0 for a general Σ.

## References

1. J. Ponce, B. Terver, M. Hebert, M. Arbel. Dual perspectives on non-contrastive self-supervised learning. ICLR 2026,
   arXiv:2507.01028.
2. Y. Tian, X. Chen, S. Ganguli. Understanding self-supervised learning dynamics without contrastive pairs. ICML 2021,
   arXiv:2102.06810.
3. M. Benaïm. Dynamics of stochastic approximation algorithms. Séminaire de Probabilités XXXIII, Lecture Notes in
   Mathematics 1709, Springer, 1999.
4. B. Aulbach. Continuous and discrete dynamics near manifolds of equilibria. Lecture Notes in Mathematics 1058,
   Springer, 1984.
5. M. Shub. Global stability of dynamical systems. Springer, 1987.
6. H. L. Smith. Monotone dynamical systems: an introduction to the theory of competitive and cooperative systems.
   Mathematical Surveys and Monographs 41, American Mathematical Society, 1995.
7. X. Wang, X. Chen, S. S. Du, Y. Tian. Towards demystifying representation learning with non-contrastive
   self-supervision. arXiv:2110.04947.
8. M. S. Halvagal, A. Laborieux, F. Zenke. Implicit variance regularization in non-contrastive SSL. arXiv:2212.04858.
