# Harmless life histories: statements and proofs

## 0. Model
Species i = 1..n. b_i(t) = recruits per unit time, n_i(t,a) = b_i(t-a) l_i(a) for a > 0 (survivorship after recruitment). Potential offspring
  B_i(t) = R_i ∫ φ_i(da) b_i(t-a) exp Λ_i(t,a),   φ_i a probability measure on (0,∞) (net fertility schedule), R_i = e^{r_i} > 0,
  Λ_i(t,a) = Σ_j ∫ b_j(t-σ) [p_ij k⁺_ij(a,dσ) - m_ij k⁻_ij(a,dσ)],   p_ij, m_ij ≥ 0, k^±_ij(a,·) probability measures on (0,∞).
Λ_i(t,a) is the log change of lifetime output of a mother aged a: density of any classes of j, acting with any lags on the fertility of i, on survival of its offspring before recruitment, or on survival of i at ages after the last age at which i itself exerts pressure.
Mortality of classes that go on to exert pressure makes Λ nonlinear in recruits and is treated in Theorem E. Being eaten by j counts as exerting pressure on j. Gains from prey removed before recruitment are not linear in recruits and are not covered.
p_ij, m_ij = total gain and total burden that one unit of recruits of j brings to the log output of i. The timing k^± (which classes act, which classes suffer) is free.
Contest inside a cohort: recruits b solve  b e^{Q_i(b)} = B.
**Lemma 0.** Let g:(0,∞)→(0,∞) be continuous, increasing, with g(B)/B decreasing (compensatory recruitment, no overcompensation, no Allee effect) and g(B)/B → 1 at 0. Then g is given by
b e^{Q(b)} = B with Q(b) = log(g^{-1}(b)/b) continuous, nondecreasing, Q(0+) = 0; and conversely (strictly increasing/decreasing versions correspond). Proof: b = g(B), Q(b) = log(B/g(B)), increasing in B, hence in b.
For the converse b e^{Q(b)} is strictly increasing, and g(B)/B = e^{-Q(g(B))} decreases. ∎  (Beverton-Holt g = B/(1+B/K): Q = -log(1-b/K).)
Standard case: Q_i(b) = q_i b ("Lotka-Volterra renewal", LVR). General case: Q_i:[0,K_i)→[0,∞), K_i ≤ ∞, continuous, Q_i(0)=0, unbounded, and
  (Q)  Q_i(x)-Q_i(y) ≥ q_i (x-y) for x ≥ y.   (Beverton-Holt: q_i = 1/K_i.)

C = P - M (net), G = P + M (gross; G = |C| if no pair mixes signs). The diagonal of C is the effect of a species on ITSELF BETWEEN cohorts; q_i is limitation WITHIN the cohort.
  **H = diag(q) - G.**
"M-matrix" includes singular ones (all principal minors ≥ 0); H is a nonsingular M-matrix iff H d > 0 for some d > 0.
A saturated equilibrium is b* ≥ 0 with r_i + (Cb*)_i = Q_i(b_i*) if b_i* > 0, ≤ 0 if b_i* = 0.
A solution: b_i:[0,∞)→(0,∞), bounded and bounded away from 0 on compact intervals, satisfying the equation with the integrals over a ≤ t, σ ≤ t, plus the contribution of individuals present at t = 0:
a term f_i(t) with 0 ≤ f_i(t) ≤ h_i(t) exp(Σ_j p_ij sup_{[0,t]} b_j) added to ∫φ_i b_i e^{Λ_i}, and ε_i(t,a) added to Λ_i, with h_i and ε_i bounded, h_i → 0 and ε_i(t,a) → 0 for each a. This covers bounded life spans, and stage models with exponential stages if density acts on fertility or on survival before recruitment.
If the total burden depends on the mother's age, let k^± have mass at most 1 (p, m the suprema over a) and replace r_i + (Cb)_i by r_i + log∫φ_i(da)e^{Λ_i[b]\(a)}; (a) holds with the same proof. In this case the criterion with the suprema is sufficient; (b) applies with the totals at the age T_i.

## 1. Theorem A (exact, global)
**(a)** If H is a nonsingular M-matrix, then for every r ∈ R^n there is exactly one saturated equilibrium b*, and for every life history of the class of Section 0 (all φ, k^±) every solution converges to b*.
If all delays are ≥ τ > 0, all b_i* > 0 and f = ε = 0 (full history given), then with H d > 0 every box |b_i - b_i*| ≤ δ d_i (δ d_i< b_i*), imposed on the history, is forward invariant, so b* is also Lyapunov stable.
**(b)** (LVR, Q_i = q_i b) If H is not an M-matrix, then for EVERY b* > 0 (with r = diag(q) b* - C b*) and for EVERY semelparous life history whose ages (reproduction at exactly age T_i; for each pair with p_ij > 0
one lag σ_ij, for each pair with m_ij > 0 one lag σ'_ij) are linearly independent over Q, b* is unstable. With T_i = 1, σ_ij = 1, σ'_ij = 1/2 for all pairs it is unstable too, with a growing oscillation of period one generation.
Hence for each such generic semelparous life history the criterion is exact by itself, except on the boundary where H is a singular M-matrix. Instability persists for smooth φ, k close enough to these atoms and for finite-stage ODE models with enough classes in which density acts on fertility.
The criterion does not involve r, b*, the fertility schedules or the lags; survival enters only through the totals p_ij, m_ij per recruit.

**Proof of (a). Equilibrium.** Let S_i(y) = 0 for y ≤ 0, Q_i^{-1}(y) for y > 0; S_i is Lipschitz with constant 1/q_i by (Q) (q_i > 0 since (Hd)_i > 0). Saturated equilibria are the fixed points of
b ↦ (S_i(r_i + (Cb)_i)). In the norm max|b_i|/d_i its Lipschitz constant is ≤ max (Gd)_i/(q_i d_i) < 1. Banach.
*Boundedness.* Let β_i(t) = max(1, sup_{[0,t]} b_i). For s ≤ t: log b_i(s) + q_i b_i(s) ≤ log b_i(s) + Q_i(b_i(s)) ≤ const + log β_i(t) + Σ_j g_ij β_j(t) (h and ε are bounded and β ≥ 1, so the initial individuals change only the constant). Taking the sup over s
(or trivially if β_i(t) = 1): (Hβ(t))_i ≤ const. H^{-1} ≥ 0, so β is bounded. Hence f_i → 0.
*Convergence.* Let H d > 0, V = max_j limsup|b_j - b_j*|/d_j < ∞, and suppose V > 0. For each fixed A, uniformly in a ≤ A outside a set of small φ_i-measure (Egorov's theorem): limsup_t |Λ_i(t,a) - (Cb*)_i| ≤ Σ_j g_ij limsup|b_j - b_j*| ≤ (Gd)_i V. (*)
(the kernels are probability measures and b is bounded, so for each a the integral over σ > A' is small for large A'.) Some i attains V.
 - Upper: limsup b_i = b̄ = b_i* + d_i V > 0. Along b_i(t_n) → b̄, by (*) and small tails in a, Q_i(b̄) + log b̄ ≤ r_i + (Cb*)_i + (Gd)_i V + log b̄. (If K_i<∞, b̄<K_i, because B is bounded.) **log b̄ cancels**: the renewal mass is 1.
   Since r_i + (Cb*)_i ≤ Q_i(b_i*), (Q) gives q_i d_i V ≤ (Gd)_i V, a contradiction.
 - Lower: b_i* > 0 and liminf b_i = ℓ = b_i* - d_i V ≥ 0. If ℓ > 0: dropping f_i and ages > A, Q_i(ℓ) + log ℓ ≥ Q_i(b_i*) - (Gd)_iV + log ℓ; same contradiction.
   If ℓ = 0: m(t) = inf_{[0,t]} b_i ↓ 0 and there are t_n → ∞ with b_i(t_n) ≤ (1+1/n) m(t_n). The integral over a ≤ A is ≥ φ_i((0,A]) m(t_n) e^{(Cb*)_i-(Gd)_iV-o(1)}, so
   Q_i(b_i(t_n)) ≥ Q_i(b_i*) - (Gd)_iV - o(1) + log φ_i((0,A]). In the limit 0 = Q_i(0) ≥ q_i b_i* - (Gd)_i V, i.e. q_i d_i V ≤ (Gd)_i V, contradiction. So persistence is a by-product.
*Box.* If |b_j - b_j*| ≤ δ d_j on the history and x = b_i(t) > b_i* + δd_i, then log x + Q_i(x) > log(b_i*+δd_i) + Q_i(b_i*) + q_i δ d_i > log(b_i*+δd_i) + Q_i(b_i*) + δ(Gd)_i ≥ log B_i(t): contradiction; below likewise. By steps of length τ the box is invariant. ∎

**Proof of (b).** With b_i = b_i*(1+v_i), s_i = q_i b_i*, the linearization is (1+s_i) v_i = φ_i*v_i + Σ_j b_j*(p_ij k⁺_ij - m_ij k⁻_ij)*v_j, so exponents z solve F(z) = 0,
  F(z) = det[ diag(1+s_i - e^{-zT_i}) - ( b_j*(p_ij e^{-zσ_ij} - m_ij e^{-zσ'_ij}) ) ].
Put N(x) = diag(e^{-xT_i}) + ( b_j*(p_ij e^{-xσ_ij} + m_ij e^{-xσ'_ij}) ) ≥ 0 and F₀(ζ) = det[diag(1+s) - N(ζ)]. At x = 0, diag(1+s) - N(0) = diag(s) - G diag(b*) = H diag(b*), not an M-matrix, so ρ(diag(1+s)^{-1}N(0)) > 1.
This radius is continuous in x and → 0 as x → ∞, so it equals 1 at some x₀ > 0, and F₀(x₀) = 0. F₀ is not constant zero (F₀(∞) = Π(1+s_i)).
By Kronecker's theorem there are ω_m → ∞ with e^{-iω_mT_i} → 1, e^{-iω_mσ_ij} → 1, e^{-iω_mσ'_ij} → -1. Then F(iω_m + ζ) → F₀(ζ) uniformly for ζ in compact sets; by Hurwitz F has zeros near iω_m + x₀. For T = σ = 1, σ' = 1/2, F(2πi+ζ) = F₀(ζ) exactly.
Nonlinear instability: the time-h map (h below all delays) on L^∞ histories near b* is C^{1,1}, and its derivative has the eigenvalue e^{zh} of modulus > 1; so the spectral radius exceeds 1 and b* is unstable by the classical theorem on nonlinear instability of fixed points [8].
Smooth or Erlang schedules: their transforms converge to those of the atoms uniformly on compact sets, and Hurwitz applies again. ∎

**(c) Boundary.** LVR, b* > 0, H a singular M-matrix. If all φ_i have densities, no z ≠ 0 with Re z ≥ 0 is a characteristic root, roots cannot approach the imaginary axis, and z = 0 is a root iff det(diag(q) - C) = 0.
So, if lags are bounded and the k^± have no singular continuous part, the linearization is exponentially stable iff det(diag(q)-C) ≠ 0. Proof: for Re z ≥ 0, z ≠ 0, |φ̂_i(z)| < 1, so |1+s_i-φ̂_i(z)| > s_i. If F(z)u = 0, then s_i|u_i| ≤ Σ g_ij b_j*|u_j|, strict where u_i ≠ 0.
In Frobenius normal form take the last diagonal block (in the order of dependence) on which u ≠ 0: there H_block y ≤ 0, y = (b_j*|u_j|) ≥ 0, y ≠ 0, strict where y_i ≠ 0. H_block is an irreducible M-matrix, so it has a left vector ℓ > 0 with ℓH_block ≥ 0; then 0 ≤ ℓH_block y < 0. Contradiction.
At |z| → ∞ in Re z ≥ 0, φ̂_i(z) → 0 (Riemann-Lebesgue), so the same estimate holds with a uniform gap 1+s_i > s_i. F(0) = det((diag q - C)diag b*). ∎

## 2. Theorem B (overcompensation; local; exact)
General recruitment b = g_i(B) with elasticity e_i = g_i'(B)B/g_i ≠ 0 at b* > 0, any sign. Linearization: v_i = e_i[φ_i*v_i + Σ_j b_j*(p_ij k⁺_ij - m_ij k⁻_ij)*v_j]. Define **s_i^eff = 1/|e_i| - 1** and H_e = diag(s^eff) - G diag(b*).
If H_e is a nonsingular M-matrix, b* is linearly stable for every life history. If H_e is not an M-matrix, it is unstable for every semelparous life history with rationally independent ages.
In terms of total strength of cohort limitation S = 1 - e (loss of log recruits per log offspring): reserve |e| s^eff = 1-|1-S|, that is S for compensatory (S ≤ 1), 2 - S for overcompensation (1 < S < 2), none from S ≥ 2. Ricker b = Be^{-B/K}: S = B*/K.
Proof. Stability: for Re z ≥ 0 the matrix of moduli of the right-hand side is ≤ diag|e|(I + G diag b*), of spectral radius < 1, so I - (that operator) is invertible, uniformly. (For bounded life spans also for Re z ≥ -ε.) Instability: as in 1(b), Kronecker phases chosen so that
e_i e^{-iωT_i} → |e_i| and each interaction term → its modulus (rational independence permits any choice). ∎
More generally, one species with net signed kernel v = ψ*v, total ψ = 1-S, negative mass o (extra births now that reduce births later): reserve is exactly S - 2o over all timings.
(|1-ψ̂| ≥ 1-‖ψ‖ = 1-(1-S+2o); attained with positive mass in phase, negative mass in antiphase.) So limitation between cohorts counts against, limitation within the cohort counts for.

## 3. Theorem C (fertility schedules fixed, only the timing of interactions free)
LVR, q_i > 0, b* > 0, φ_1..φ_n FIXED. All interaction timings k^± give no root in Re z > 0 iff
  sup_{ω real} ρ( diag(1/|1+s_i-φ̂_i(iω)|) G diag(b*) ) ≤ 1.   (1)
Since the value at ω = 0 is ρ(diag(s)^{-1}G diag(b*)) and |1+s_i-φ̂_i| ≥ s_i, (1) is equivalent to "H is an M-matrix", **whatever the φ_i are**. So the criterion is exact for each fixed set of fertility schedules, not only in the worst case over them.
If lags are limited to σ ≤ A, a violation of (1) at some ω ≥ 5π/(2A) still gives instability. If the net matrix is similar to G by a diagonal matrix of signs (mutualism, two competitors), H is the exact limit for all lags, through a real root.
For other webs lags of the order of a generation may allow more than H. The timings in the proof can be much longer than a generation, longer than age classes alone produce.
Proof. "If": |1+s_i-φ̂_i(z)| ≥ s_i in Re z ≥ 0, strictly in Re z > 0 (|φ̂_i(z)|<1 there); argue as in 1(c). "Only if": let ρ > 1 in (1) at ω > 0 (exists near 0 by continuity). For x ≥ 0, θ_i(x) = arg(1+s_i-φ̂_i(x+iω)) ∈ (-π/2,π/2) is continuous.
Put σ_ij(x) = (2π-θ_i)/ω for gains, σ'_ij(x) = (π-θ_i)/ω for burdens, in (0, 5π/2ω). At z = x+iω row i of the interaction matrix then has phase θ_i. The radius of diag(1/|1+s_i-φ̂_i(z)|)(b_j*(p_ij e^{-xσ_ij}+m_ij e^{-xσ'_ij}))
is continuous in x, > 1 at 0, → 0 as x → ∞; where it is 1, z = x+iω is a characteristic root with x > 0 for the timing σ(x), σ'(x). ∎

## 4. Theorem D (limitation that acts on all ages alike cannot replace cohort limitation)
Add to LVR an extra mortality μ_i(N_i(t)), the same for all ages of species i, N_i = ∫w_i n_i(t,a)da, with any strength κ_i = μ_i'(N_i*)N_i* ≥ 0. Let b* > 0 be an equilibrium, q and G as before (effects on log output per unit of recruits at b*).
If H is not an M-matrix, b* is linearly unstable for every semelparous life history with rationally independent ages, for all κ, however large.
In particular with q = 0 (no limitation within cohorts) this happens as soon as the interaction digraph has a cycle (e.g. one predator-prey pair), however weak the interactions.
Proof. Write n_i = e^{-y_i(t)}p_i, y_i' = μ_i(N_i)-μ_i*. With v_i the relative deviation of p_i(t,0): deviation of N_i is ŵ_i v_i - y_i (ŵ_i the transform of an integrable probability density, as N_i sums over ages), so y_i = κ_i/(z+κ_i) ŵ_i v_i; deviation of the class of age σ is e^{-zσ}v_i - y_i.
New recruits deviate by v_i - y_i, offspring by φ̂_iv_i - y_i + interactions. The exponents solve det[diag(1+s_i-φ̂_i) - (interaction terms of 1(b)) + E(z)] = 0, where E(z) is a polynomial without constant term in the κ_i/(z+κ_i), with coefficients bounded in vertical strips, so E(z) → 0 as |Im z| → ∞, locally uniformly in Re z.
Along the ω_m → ∞ of 1(b) the function converges to the same F₀. Hurwitz. For q = 0, H = -G is an M-matrix iff G is nilpotent (no cycle). ∎
The same proof covers any extra feedback whose transform vanishes at high frequency, i.e. absolutely continuous in time: harvest rules driven by total counts or by averages over several ages do not enlarge the harmless range at given q and G (G taken at the equilibrium, including its mean mortality). (They can stabilize a given spread-out life history.)

## 5. Theorem E (mortality of classes that themselves exert pressure; global, sufficient)
n_j(t,α) = b_j(t-α)l_j(α)exp(-D_j(t,α)), D_j(t,α) = Σ_k∫_0^α δ_jk(α')E_k(t-α+α')dα', E_k(t) = Σ_j∫c_kj(α)n_j(t,α)dα, all kernels ≥ 0 and bounded, f bounded, bounded life spans; offspring B_i = R_i∫φ_i(da)b_i(t-a)exp(-D_i(t,a)+Σ_k f_ik(a)E_k(t)), f of any sign; b_ie^{Q_i(b_i)} = B_i, (Q).
Let b* > 0 be an equilibrium, δ̄_ik(a) = ∫_0^aδ_ik, γ_kj = ∫c_kj l_j, Z_kl = Σ_j b_j*∫c_kj l_j δ̄_jl, a_ik = sup_{a∈supp φ_i}(δ̄_ik(a)+|f_ik(a)|).
If ρ(Z) < 1 and diag(q) - a(I-Z)^{-1}γ is a nonsingular M-matrix, every positive solution converges to b*.
Proof. Only (*) and boundedness are needed in 1(a). For D, D* ≥ 0: |b e^{-D}-b*e^{-D*}| ≤ |b-b*| + b*|D-D*|, so with X_j = limsup|b_j-b_j*| and Y_k = limsup|E_k-E_k*|: Y ≤ γX + ZY, Y ≤ (I-Z)^{-1}γX, and |Λ_i-Λ_i*| has limsup ≤ (a(I-Z)^{-1}γX)_i, which is (*) with G = a(I-Z)^{-1}γ.
Boundedness: Λ_i ≤ Σ_k|f_ik|E_k and E ≤ γ sup b, and |f|γ ≤ G entrywise. The mother's-age dependence of Λ_i* is absorbed in the probability weights φ_i(da)e^{Λ_i*(a)}/norm. ∎
Loss: the bound uses the survival l without the pressures and the largest effect over the mothers' ages. With survival at the equilibrium and effects averaged over mothers the same form is the exact local limit at fixed totals and free timing ([class-mortality.md](class-mortality.md), Theorem 1) (Z = 0: exact by Theorem A if burdens do not depend on the mother's age).
Example: both species breed at age 10, predators aged 7 kill prey aged 2, the survivors are eaten at age 10, q = b* = 1. Theorem E gives stability for g_12 g_21 < 1/2, and the linearization becomes unstable at 1/2.
Remark (general Q, b* > 0): convergence to b* uses only |Q_i(x)-Q_i(b_i*)| ≥ q_i|x-b_i*|. For convex Q_i with Q_i(0)=0 (Beverton-Holt) one may take q_i = Q_i(b_i*)/b_i*, while the exact local bound (Theorem B) has Q_i'(b_i*), which is larger. For one species with Beverton-Holt contest and losses between cohorts the local bound is also the global one ([class-mortality.md](class-mortality.md), Theorem 6 (iii)). In general the gap is open.

## 6. Corollaries (LVR; "harmless" = H an M-matrix, up to the boundary)
In 1, 3 and 4 the diagonal of G is zero; otherwise replace q_i by q_i - g_ii > 0. These hold for pressures of the class of Section 0; for mortality of classes that go on to exert pressure use Theorem E.
1. *Pair.* Predator-prey: harmless iff burden × gain ≤ q_1 q_2 (g_12 g_21 ≤ q_1q_2). In continuous time with exponentially distributed ages and no delays, such a pair with self-limitation is locally stable for every strength.
2. *Every species on an interaction cycle needs its own cohort limitation* (an irreducible M-matrix of size ≥ 2 has positive diagonal). A predator limited only by its food is never harmless.
3. *Food chain* with x_k = g_{k,k+1}g_{k+1,k}/(q_kq_{k+1}): (x_k > 0) leading minors D_k = D_{k-1} - x_{k-1}D_{k-2} ≥ 0. Tree-browser-predator: x_1 + x_2 ≤ 1. Equal links: x ≤ 1/(4cos²(π/(n+1))) = 1, 1/2, 0.381..., ... ↓ 1/4. If every x_k ≤ 1/4, a chain of any length is harmless.
   *One consumer with m foods*: Σ_k x_k ≤ 1.
4. *Large random webs* (off-diagonal entries iid, bounded, mean zero, connectance C, mean modulus m of the nonzero entries, equal s=q, b*=1): ρ(G)/n → Cm, so harmless needs q ≥ (1+o(1)) nCm, against q ≥ σ√n (σ² = variance of an entry, zeros included) for the unstructured community matrix. The sign pattern (predation, competition, mutualism) does not matter.
5. *Subwebs*: deleting species keeps harmlessness (principal submatrices); by Theorem A(a) extinctions caused by changed r also lead to a globally attracting state.
6. *Culling.* Constant extra mortality before the contest or reduced fertility changes only r: neither creates nor destroys harmlessness. Constant extra mortality after recruitment lowers l_i, hence can only lower the pressures (column i of G) while q is unchanged: it keeps harmlessness and can create it
   (if the extra mortality leaves the burdens per unit pressure unchanged). Culling at a rate that follows total numbers has, beyond the effect of its mean rate, no stabilizing effect on the linearization that holds for all life histories (Theorem D); removal that is density dependent within a cohort at recruitment does.

## 7. Scope and relation to known results
- "Every life history" means every life history of the class of Section 0. Not covered by the exact criterion: density-dependent mortality of classes that go on to exert pressure (Theorem E gives a sufficient condition, [class-mortality.md](class-mortality.md) an exact local criterion), Allee effects, and global convergence with overcompensation (Theorem B is local).
- "Not harmless" does not say that a typical web cycles. In the examples 2 to 25 % outside the bound, 128 to 4096 classes per generation were needed for the timing studied (up to 16384 with overcompensation).
- Theorems B, C and D and the boundary case are statements on the linearization.
- Related known results: weak diagonal dominance and M-matrices for Lotka-Volterra equations with instantaneous self-limitation and delays between species [1, 2, 3]; a sufficient condition for local stability, free of the delays except through survival, for multispecies difference equations with maturation delays [4], and the transfer of stability from undelayed to delayed systems in [5]; independent delays in linear difference equations [6]; competition within against between classes for one semelparous species [7]. The limsup and liminf argument, the M-matrix form and the choice of phases follow this line.
- To our knowledge new: global convergence, extinctions included, for all r, all fertility schedules and all timings of the class, with an exact converse; the split of self-limitation into within cohorts (+) and between cohorts (-) for webs; exactness for each fixed set of fertility schedules (Theorem C); Theorem D.

References are listed in [README.md](README.md).
