# A best cull attracts the population

This page continues [holding-the-cull.md](holding-the-cull.md) (HC below), [all-webs.md](all-webs.md) (AW) and [culling.md](culling.md) (CU), and uses their model and notation: Φ, V, Y\*, the shares E and condition (B) are those of AW. Overview: [README.md](README.md). Numbers in brackets refer to its reference list.

## Results in words

A cull is planned as a target: births that are constant, or alternate between two years, and the share of each year class that is left to breed. Suppose that the manager repeats these shares and never reacts to the state of the community. On [holding-the-cull.md](holding-the-cull.md) it is proved that a best pulse then gives its full yield on average. This page asks whether the community itself approaches the target. The setting is yearly time, n species that each breed at one age, linear contest within a year class, exponential effects between year classes and species, and gains that are not too strong (condition (B)). A *parity timing* is one in which breeding ages and the lags of gains are even and the lags of burdens odd; this includes the timing for which the two-year bound V is exact. A *good start* is one in which all year classes used by the target are present. Year classes that the target does not use are culled completely.

- **A best pulse attracts (Theorems 1 to 3, Corollary 1).** Let the target attain the largest value V of the two-year function, with shares of at most one, for a parity timing. Unless the target lies inside a segment of equally good pulses with the same shares, the births converge to it from every good start, and the sum over all years of the distances to it has an explicit bound. In the exceptional case the births converge to equally good pulses with the same shares, one for each of finitely many groups of year classes that do not interact. If V > 0 and some best pulse has shares of at most one, there is always a best pulse that attracts every good start.
- **Stability does not depend on the parity timing (Theorem 2).** A matrix built from the interactions and the classes in use decides whether a pulse, best or not, is stable, and it does not contain the timing. So, if this matrix is not singular, the pulse is stable for all parity timings or unstable for all of them. For a best pulse with a singular matrix all multipliers lie in the closed unit disc, and Theorem 3 describes the limits.
- **Errors (Theorem 4).** With random births or errors in the shares, the average distance to an attracting pulse is in the long run at most a fixed matrix times the average size of the errors.
- **Constant culls (Theorem 6).** If constant culling is optimal for every timing, in the sense that no two-year pulse has a larger value, the best constant cull is not unstable for any timing. The converse fails: in one pair of species the best constant cull attracts every positive start for every timing, and a pulse yields 13 % more. The equivalence that holds is this: if the matrix H = Q-P-M of the web (self-limitation minus gains and burdens) is nonsingular, all constant culls with all species present are stable for every timing exactly if there are prices and growth rates for which a constant cull with all species present and partly culled is optimal for every timing.

Convergence can be very slow. The births can fall on the way to values at which a real population would be lost, and such a loss is not in the model.

Status: Proof.paper; the numbers of the examples: Empirical.computed. Script: `sim/attracting_culls.py`.

Relation to known results. For one species without effects between year classes, local stability at the maximum sustainable yield is elementary: there the recruitment curve F has slope 1 at the parents, so under a constant share E < 1 the births follow b ↦ F(Eb), with slope E at the equilibrium. Stability of a harvested stock-recruitment model is the subject of [37]. Convergence under constant culls for every timing, when H is a nonsingular M-matrix, is Theorem A of [proof.md](proof.md), and sums of |log(b/x)| are a standard tool for Lotka-Volterra type equations. In optimal control, the approach of optimal solutions to an optimal steady or periodic operation is studied under the name turnpike property; here the cull does not react to the state, and the statement is about the community. The contribution here is, to our knowledge, the step from optimality of a pulse to its attraction of all good starts, and the comparison of stability and optimality for webs.

## 0. Setting

Yearly time, lags and breeding ages in {1,...,A} with A ≥ 3, x ≥ 0 of period 2, e(t) = (-1)^t. A *class* is c = (i,τ), species i, parity τ ∈ {0,1}; x_c = x_i(τ). U = {c: x_c > 0} (classes used), X = diag(x_c)\_{c∈U}. A matrix with subscript U is restricted to U × U.

  𝐇 = [[Q-P, -M], [-M, Q-P]] (blocks by parity), H_U = its restriction to U, 𝐍 = diag(q) - 𝐇 ≥ 0, C = I + H_U X.

So 𝐍\_{(i,τ),(j,τ)} = P_ij, 𝐍\_{(i,τ),(j,τ+1)} = M_ij. H_U is a Z-matrix (off-diagonal entries ≤ 0; if P_ii > 0 it is in the diagonal). "M-matrix" includes singular ones: H_U is an M-matrix iff the spectral radius of diag(q)⁻¹𝐍_U is ≤ 1, nonsingular iff < 1.

**Parity timing**: every T_i even, gains at even lags, burdens at odd lags, any spread, T_i and kernels may differ between species and links. It contains the timing for which V is exact (T = 2, lags 2 and 1).

**Fixed shares**: s_i(t) = E_i(t) b_i(t-T_i) if x_i(t) > 0, and s_i(t) = 0 (all culled) if x_i(t) = 0, where E_i(t) = E_i(x)(t) is formula (2) of AW. For parity timing x is a solution. The shares can be applied if E ≤ 1 on U; the dynamics below make sense and the theorems hold for all E > 0. **Good start**: b_i(s) > 0 for s ∈ [-T_i,0) with (i,s) used; the history is otherwise arbitrary (≥ 0). Then b_i(t) > 0 for t ≥ 0 exactly at used classes.

Put d = b - x, ν = log(b/x) at used classes (same sign as d). The logarithm of the model for b minus that for x is, for t ≥ 0 and (i,t) used, *exactly*

  ν_i(t) + q_i d_i(t) = ν_i(t-T_i) + Σ_j P_ij (k⁺_ij\*d_j)(t) - Σ_j M_ij (k⁻_ij\*d_j)(t).  (1)

No E and no r is left in (1). For parity timing ν_i(t-T_i) belongs to the same class as ν_i(t), gains come from the same parity, burdens from the other.

## 1. What maximality gives

**Theorem 1.** Assume (B) and let x be a maximizer of Φ (global; E > 1 allowed), U ≠ ∅, D = diag(p_i x_c E_c)\_{c∈U}.
(a) CᵀDC ≽ D, and C is a nonsingular M-matrix.
(b) H_U is an M-matrix.
(c) If H_U is singular, U splits into disjoint sets R, W_1,...,W_m (m ≥ 1, R may be empty) with no interaction between different sets (𝐍\_{cc'} = 0), H_R nonsingular and each H\_{W_k} irreducible and singular. There are u, g > 0 on W_k with H\_{W_k}u = 0 and gᵀH\_{W_k} = 0, and W_k contains classes of both parities.
(d) In (c) let v_c = e(τ)u_c for c = (i,τ) ∈ W_k. Then x + sv has the same shares E on U and the same Φ = V for all s in the bounded interval [s₋,s₊] ∋ 0, s₋ < 0 < s₊, on which x + sv ≥ 0. At both ends at least one class is absent.
(e) If V > 0, Φ has a maximizer whose matrix H_U is nonsingular. If E ≤ 1 on U for x, it can be chosen with E ≤ 1 on its used classes.

*Proof.* (a) Let θ ∈ [0,1]. Consider the timing with gains at lags 2, 4, 6 with masses (1-θ)/3, (1-θ)/3, θ+(1-θ)/3 and burdens at lags 1, 5, 3 with the same masses. For bounded periodic b ≥ 0 let 𝒴(b) be the average of Σ_i[p_ib_i(t) - p_ie^{-r_i}h_i(b_i(t))e^{L_i(t)}]; the subtracted terms are called costs. Then 𝒴(b) ≤ V. This is (a) of the Theorem in AW: its Step 1 bounds exactly this average by sup F (for periodic b directly on the circle, without a boundary term), and Steps 2 to 7 treat F, which contains no condition s_i(t) ≤ b_i(t-T_i). So no admissibility of b is needed, which matters where E = 1 or E > 1. V does not depend on the kernels or on A. Also 𝒴(x) = Φ(x) = V, since the parities are right.

*Identity.* Let b = xe^ν, with b = 0 where x = 0, and S_i(t) = p_ix_i(t)E_i(t). The new costs are S_ie^{σ_i} with σ_i = ν_i + q_id_i + M-terms - P-terms, as in (1). Stationarity 2∂Φ/∂x_c = 0 on U reads: p_i - S_i(t)(1/x_i(t)+q_i) + Σ_kP_kiS_k(t) - Σ_kM_kiS_k(t+1) = 0. Multiply by d_i(t), average, and shift the lags: avg Σ S_iσ_i = avg Σ[S_iν_i + p_id_i - S_i(e^{ν_i}-1)]. So avg Σp_id_i = avg ΣS_i[σ_i + φ(ν_i)] with φ(a) = e^a-1-a, and

  0 ≥ 𝒴(b) - V = avg Σ S_i[φ(ν_i) - φ(σ_i)].  (2)

*Test functions.* Take y ∈ R^U, γ(t) = 1, -1, 0 for t ≡ 0, 1, 2 mod 3, and ν_i(t) = ε e(t)γ(t)y\_{i,t mod 2}. This is real, bounded, of period 6. Modulo 3 the lags 2, 4, 6 are 2, 1, 0 and 1, 5, 3 are 1, 2, 0. As γ has sum 0 over a period, averaging γ over the three residues gives 0, so both kernels act on γ as multiplication by θ. A burden comes from the other parity, where e has the other sign. Hence σ_i(t) = ε e(t)γ(t)(C_θy)\_{i,t mod 2} + O(ε²), C_θ = I + diag(q)X - θ𝐍_UX. Insert this into (2), divide by ε² and let ε → 0 (finitely many terms, so the remainder O(ε³) is uniform): |C_θy|\_D ≥ |y|\_D for all y, with |y|\_D² = yᵀDy.

θ = 1 is the first claim. D is positive definite, so C_θ is nonsingular for all θ ∈ [0,1]. Let ρ be the spectral radius of (I+diag(q)X)⁻¹𝐍_UX. If ρ ≥ 1, C\_{1/ρ} would be singular. So ρ < 1, and C = C_1 is a nonsingular M-matrix.

(b) C⁻¹ ≥ 0, and by (a) 𝐁 = D^{1/2}C⁻¹D^{-1/2} ≥ 0 has Euclidean norm ≤ 1. So the spectral radius of C⁻¹ is ≤ 1, that is, the smallest real eigenvalue of the M-matrix C is ≥ 1. So C - I = H_UX is an M-matrix, and so is H_U (positive scaling of columns).

(c) If H_U is singular, C has the eigenvalue 1, so 𝐁 has spectral radius 1 and a vector w ≥ 0, w ≠ 0, with 𝐁w = w. Choose w with minimal support W. As |𝐁| ≤ 1: |𝐁ᵀw-w|² = |𝐁ᵀw|² - 2w·𝐁w + |w|² ≤ 0, so 𝐁ᵀw = w. For c ∉ W, Σ\_{c'∈W}𝐁\_{cc'}w\_{c'} = 0 gives 𝐁\_{cc'} = 0 for c' ∈ W, and 𝐁ᵀw = w gives 𝐁\_{c'c} = 0. So 𝐁, hence C⁻¹, C and H_U, are block diagonal for W and U\W. 𝐁_W is irreducible: if 𝐁\_{cc'} = 0 for all c ∈ W\W', c' ∈ W' with ∅ ≠ W' ≠ W, then 𝐁ᵀw = w on W' says that the block 𝐁\_{W'} has the positive left fixed vector w|\_{W'}, so its spectral radius is 1 and it has a fixed vector f ≥ 0, which is also fixed by 𝐁 and has smaller support. So C_W and H_W are irreducible, H_W is a singular M-matrix, and u, g exist by Perron-Frobenius. Repeat on U\W. If W_k had one parity only, H\_{W_k} would be a principal submatrix of Q-P, which is nonsingular by (B).

(d) H_Wu = 0 written by parity is (Q-P)v(τ) + Mv(τ+1) = 0 in the rows of W_k; the other rows of U do not see v. So the exponent of E_c, c ∈ U, does not change. So Φ(x+sv) = ½Σ\_{c∈U}p_i(1-E_c)(x+sv)\_c is affine in s, and it is maximal at the interior point s = 0, hence constant. v has both signs, so the interval is bounded, and some component vanishes at each end.
(e) Go to an end of the interval. This is a maximizer with fewer used classes and the same shares on them. Repeat; this stops, since U is finite, and U = ∅ is impossible as V > 0. ∎

*Remark.* Part (a) with θ = 1 is the second-order condition for Φ itself (ν = εe(t)y has period 2), so it holds at every local maximum with E > 0. That C is an M-matrix uses that x is a global maximizer, and it can fail otherwise: Example 1 in Section 6.

## 2. Stability of a pulse does not depend on the parity timing

**Theorem 2.** Let x ≥ 0, U ≠ ∅, be *any* 2-periodic vector, held by its shares E(x), and let the timing be *any* parity timing. (B) and optimality are not needed. Multipliers are those of the two-year map.
(a) H_U a nonsingular M-matrix ⇒ all multipliers are strictly inside the unit circle, and **every good start converges to x**, exponentially in the end. With 𝒞_c := Σ|ν_i(s)| over -T_i ≤ s < 0 in the class c = (i,τ), plus Σ_jΣ_a P_ijk⁺_ij(a)Σ|d_j(s)| + the same with M, k⁻, over -a ≤ s < 0 with s+a ≡ τ, 

  Σ\_{t≥0, t≡τ}|b_i(t) - x_i(t)| ≤ (H_U⁻¹𝒞)\_{(i,τ)}.  (3)

(b) H_U a singular M-matrix ⇒ all multipliers are in the closed disc and 1 is one of them.
(c) H_U not an M-matrix ⇒ there is a real multiplier > 1, and x is unstable.

*Proof.* *(3).* Take absolute values in (1). ν and d have the same sign, so
|ν_i(t)| + q_i|d_i(t)| ≤ |ν_i(t-T_i)| + Σ_jP_ij(k⁺_ij\*|d_j|)(t) + Σ_jM_ij(k⁻_ij\*|d_j|)(t).  (4)
Sum over 0 ≤ t ≤ N, t ≡ τ. The ν-terms telescope within the class. With 𝒰_c(N) = Σ|d_i(t)| over these t: diag(q)𝒰 ≤ 𝒞 + 𝐍_U𝒰 (sources outside U have births 0 for t ≥ 0, their history is in 𝒞). So H_U𝒰(N) ≤ 𝒞, and H_U⁻¹ ≥ 0 gives (3). So d → 0.
*Multipliers.* Absent classes contribute only zeros. A multiplier z² ≠ 0 corresponds to a solution ν_i(t) = Z_i(t)z^t of the linearized equation, Z ≠ 0 of period 2 on U. If |z| ≥ 1, absolute values give (1+q_ix_c)|Z_c| ≤ |z|^{-T_i}|Z_c| + (𝐍_UX|Z|)\_c, i.e. H_UX|Z| ≤ -(1-|z|^{-T_i})|Z| ≤ 0. In (a) H_U⁻¹ ≥ 0 gives X|Z| ≤ 0, Z = 0, a contradiction. So all multipliers are inside, and convergence is exponential once b is near x. In (b), if |z| > 1, put δ = 1-1/|z| > 0: (H_U+δX⁻¹)X|Z| ≤ 0 with a nonsingular M-matrix in brackets, so again Z = 0. For the multiplier 1 take u ≥ 0, u ≠ 0, H_Uu = 0 (Perron-Frobenius) and ν_i(t) = e(t)u_c/x_c.
(c) For z ≥ 1 real let 𝐍(z) be 𝐍_U with P_ij replaced by P_ijΣ_ak⁺_ij(a)z^{-a} and M_ij by M_ijΣ_ak⁻_ij(a)z^{-a}, and let ρ(z) be the spectral radius of diag(1+q_ix_c-z^{-T_i})⁻¹𝐍(z)X. It is continuous, ρ(1) = spectral radius of diag(q)⁻¹𝐍_U > 1 and ρ(∞) = 0. Take z > 1 with ρ(z) = 1 and a Perron vector w ≥ 0. Then ν_i(t) = e(t)w_cz^t solves the linearized equation. ∎

So, if H_U is nonsingular, the answer for one pulse is the same for all parity timings. The reason is an order: with births counted positively in even years and negatively in odd years, (1) is a cooperative system.

## 3. The degenerate case

**Theorem 3.** Assume (B), x a maximizer of Φ, H_U singular, parity timing, W = W_k from Theorem 1(c). Let 𝒢 be the graph on the nodes {(i,t): t ∈ Z, (i,t) of a class in W}, with (i,t) joined to (i,t-T_i), to (j,t-a) if P_ijk⁺_ij(a) > 0, and to (j,t-a) if M_ijk⁻_ij(a) > 0 (only nodes of W). 𝒢 has finitely many components, at most Σ_iT_i. From every good start there is for each component Γ a number s_Γ in the open interval (s₋,s₊) such that b - (x+s_Γv) → 0 on Γ. The classes of R converge to x. The convergence is exponential in the end. In particular, if for every W_k this graph, called 𝒢_k, is connected (for example T_i = 2, gains at lag 2, burdens at lag 1), **every good start converges to a maximizer of Φ** with the same used classes and the same shares. If not, the limit is a periodic solution that consists of maximizers, one on each of finitely many parts that do not interact.

*Proof.* R does not interact with the rest, so Theorem 2(a) applies to it. The sets W_k do not interact either, so each can be treated alone; 𝒢_k is the graph for W_k. For s_k in the open intervals x + Σ_k s_kv_k is a maximizer: moving along v_1, then v_2, ... leaves U, H_U and the shares unchanged, so Theorem 1(d) applies at each step. Consider W = W_k. Absent classes have no births from year 0 on, and after A years their history no longer acts; t ≥ A from here on. Let T = lcm(T_i); shifts by T map each node into its own component, which gives the finite number.

*A distance that never grows.* Let b, b' be two solutions, positive on W, and δ_i = |log(b_i/b'_i)|, Δ_i = |b_i-b'_i|. (1) holds for the pair, so (4) holds for δ, Δ in place of |ν|, |d|. With g from Theorem 1(c), g_i(t) := g\_{(i,t mod 2)}, put
Λ(t) = Σ_iΣ\_{s=t-T_i+1}^t g_i(s)δ_i(s) + Σ\_{i,j,a}Σ\_{s=t-a+1}^t g_i(s+a)[P_ijk⁺_ij(a) + M_ijk⁻_ij(a)]Δ_j(s).
gᵀH_W = 0 says Σ_ig_i(t)P_ij + Σ_ig_i(t+1)M_ij = q_jg_j(t), so Λ(t) - Λ(t-1) = Σ_ig_i(t)·(left side minus right side of (4)) ≤ 0, with equality iff (4) is an equality for all i at t.

*Limit points.* With b' = x, Λ bounds ν on W for all time, as g > 0. So b stays in a compact set of positive births: no class dies out. Let b\* (t ∈ Z) be a full orbit through a point of the ω-limit set. For each s in (s₋,s₊), Λ(b\*, x+sv) is constant in t. So (4) is an equality for d = b\*-(x+sv): the nonzero terms on the right of (1), including their signs, all have the sign of ν_i(t). In d̃_i(t) = e(t)d_i(t) all these signs become +: T_i and the lags of gains are even, those of burdens odd. Hence: if d̃ > 0 at a node, then d̃ > 0 at each node that receives from it, and the same for < 0.

*One sign on each component.* Any edge n' → n of 𝒢 (n receives from n') can be walked back up to a shift: H_W is irreducible, so there is a directed walk of classes from n to the class of n'; together with the edge it is a closed walk of some duration ℓ, and going round T times and leaving out the last edge leads from n to n' + Tℓ. From n' one also reaches n' + Tℓ in steps T_i. So for nodes m, m' in Γ, some shift m' + κT, κ ≥ 0, is reached by directed walks from m and from m' (concatenate along the path). So d̃ cannot be > 0 at m and < 0 at m'.

*The parameter.* So for each s, d̃(s) = e·(b\*-x) - su on Γ is ≥ 0 everywhere or ≤ 0 everywhere. It decreases strictly in s, so the first case holds on an initial interval of (s₋,s₊) and the second on a final one. The first cannot hold for all s: at s₊ some class c, necessarily of odd parity, has (x+s₊v)\_c = 0. All classes occur in Γ (directed walks), and d̃ ≥ 0 means b\* ≤ x+sv at c, so b\* = 0 there for s → s₊, but b\* is bounded away from 0. The same holds at s₋. So both cases occur, and at the common boundary s_Γ, by continuity, d̃ = 0 on Γ.

*Convergence.* So b\* is an interleaving of points x+s_Γv, of period T, and a positive solution. Λ(b,b\*) (with the phase of the subsequence) is nonincreasing and tends to 0 along a subsequence, hence tends to 0.

*Rate.* The limits b\* form a manifold of fixed points of the T-year map, of dimension equal to the number of components. The linearization at b\* does not increase the linear version of Λ, a norm on histories, so its spectrum is in the closed disc and semisimple on the circle. Let ν(t+T) = ζν(t), |ζ| = 1, be an eigenfunction. Then |ν| is periodic, Λ is constant, and all nonzero terms in the linearized (1) have the same argument, so as above e(t)ν has one constant argument on each Γ; since Γ is invariant under the shift by T, ζ = 1 or ν = 0 on Γ. Let e·ν ≥ 0 on Γ. Subtract the largest multiple κ of u/b\* with e·ν - κu/b\* ≥ 0; u/b\* also belongs to a solution. The difference is a nonnegative T-periodic solution with a zero on Γ, for it equality holds in the linearized (4), a zero forces zeros at the nodes it receives from, and by the walks and periodicity it is 0 on Γ. So the eigenspace on the circle is the tangent space of the manifold, all other multipliers are strictly inside, and convergence is exponential. ∎

**Corollary 1 (best pulses under fixed shares).** Assume (B), x a maximizer of Φ with E ≤ 1 on U, parity timing, fixed shares, absent classes culled.
(i) No multiplier has modulus above 1.
(ii) All multipliers are strictly inside the unit circle ⇔ det H_U ≠ 0 ⇔ x is not an interior point of a segment of maximizers with the same shares. This does not depend on the timing.
(iii) If det H_U ≠ 0, *every* good start converges to x, with (3). There is no other attractor among the good starts, and no used class dies out.
(iv) If det H_U = 0, every good start converges to maximizers as in Theorem 3.
(v) If V > 0 and some maximizer has E ≤ 1, then some maximizer has E ≤ 1 and is globally attracting in the sense of (iii).
*Proof.* Theorems 1 to 3. In (ii), if det H_U = 0 use Theorem 1(d). Conversely, if x + sv has the same shares on U for small |s|, v ≠ 0 supported in U, then H_U(ev) = 0. ∎

This sharpens Theorem 3(i) of HC: there the average is V, here the births converge.

## 4. Errors and random births under fixed shares

**Theorem 4.** In the setting of Theorem 2(a) let the right side of the model be multiplied by e^{ξ_i(t)} (random births, or errors in applying the shares, or both). From every good start, for all N, with Ξ_c(N) = Σ|ξ_i(t)| over 0 ≤ t ≤ N in class c,

  Σ\_{0≤t≤N, t≡τ}|b_i(t)-x_i(t)| ≤ [H_U⁻¹(𝒞 + Ξ(N))]\_c.

So the average distance to the pulse x is in the long run at most H_U⁻¹ times the average error, class by class. No slack in the shares and no smallness are needed (an error in the shares must leave them ≤ 1). *Proof.* (1) has the extra term ξ_i(t), (4) the extra term |ξ_i(t)|; sum as before. ∎

## 5. Other timings

**Theorem 5 (odd breeding ages).** Let gains have even and burdens odd lags, but T_i arbitrary. Let x be any pulse such that species with odd T_i are used in both years or in none, and let the shares be E'_i(t) = E_i(t)x_i(t)/x_i(t-T_i). If there is g > 0 on U with gᵀH_U > 0 and g\_{(i,0)} = g\_{(i,1)} for each used species with odd T_i, then every good start converges to x and all multipliers are strictly inside the circle. Such g exists if H_U is a nonsingular M-matrix and every species used is used in both years.
*Proof.* (1) holds unchanged. Multiply (4) by g_i(t) and sum over i and t. The ν-terms telescope along t, t-T_i, ..., since g_i(t) = g_i(t-T_i). So Σ_t Σ_i(gᵀH_U)\_{(i,t)}|d_i(t)| is bounded by a constant of the start. For multipliers with |z| ≥ 1 the same sum over one period gives gᵀH_UX|Z| ≤ 0 with |Z| evaluated class by class. For the last claim: a nonsingular M-matrix has g > 0 with gᵀH_U > 0; if U is invariant under the exchange of the years, so is H_U, and g can be averaged with its exchanged copy. ∎

If x is a maximizer of Φ and E' ≤ 1, x keeps the average V also for odd T_i, since the average of x_i(t-T_i) over the two years is that of x_i(t). If some species are used in one year only, stability of a maximizer for odd T_i is covered only if a vector g as in Theorem 5 exists.

**Theorem 6 (constant culls, every timing).** Let x ≥ 0 be constant, U₀ its support, H = Q-P-M, H₀ = H restricted to U₀, shares E_i(x), species outside U₀ culled. In this theorem *stable* means that all multipliers are in the closed unit disc, and *unstable* that one is outside.
(a) The following are equivalent: (i) for every timing all multipliers are in the closed unit disc; (ii) this holds for one parity timing, for example T = 2, gains at lag 2, burdens at lag 1; (iii) H₀ is an M-matrix. If H₀ is a nonsingular M-matrix, then for every timing (all T_i, all lags) every good start converges to x, exponentially in the end, and Σ\_{t≥0}|b_i-x_i| ≤ (H₀⁻¹𝒞)\_i, where 𝒞_i is defined as in Theorem 2(a) without the restrictions to a parity. If H₀ is not an M-matrix, x is unstable for *every* parity timing.
(b) *Optimal implies stable.* Assume (B). If constant culling with x is optimal for every timing in the sense Φ ≤ Y\* = Y(x), then H₀ is an M-matrix. So if a best constant cull is unstable for one timing, then V > Y\*.
(c) *The same for small pulses.* Let x be a best constant cull with 0 < E_i < 1 on U₀, and all prices positive. If for no timing a small pulse of the species in U₀ yields more than x (which implies condition (N) of CU for the web U₀), H₀ is an M-matrix. For one species with q > P-M and r > 0 the converse holds at the best constant cull, so there "stable for every timing" ⇔ "no small pulse yields more" ⇔ "no cull yields more, for any timing" ⇔ q ≥ P+M. For two species the converse fails (Example 2).
(d) *The equivalence that holds for webs.* Let H be nonsingular. Then H is an M-matrix (all constant culls with all species present are stable, for all timings) ⇔ there are prices p > 0 and growth rates r for which a constant cull with all species present and 0 < E < 1 is optimal for every timing.

*Proof.* (a) Constant shares only change r_i to r_i + log E_i. So convergence for nonsingular H₀ is Theorem A(a) of [proof.md](proof.md), and for x > 0 instability with T = 2, gains at lag 2, burdens at lag 1 is a case of its part (b). The bound on the sum, the statement for every parity timing and the case of singular H₀ are added here. For convergence, (4) is summed over all t, without parities, exactly as in Theorem 2: H₀𝒰 ≤ 𝒞. The bound on multipliers for general lags is that of Theorem 2(a), (b) with ν_i(t) = Z_iz^t and H₀ in place of H_U, since |z|^{-a} ≤ 1. So (iii) ⇒ (i) ⇒ (ii). For a parity timing regard x as a pulse with U = U₀ × {0,1}. Its H_U commutes with the exchange of the years, so diag(q)⁻¹𝐍_U ≥ 0 has a Perron vector invariant under the exchange, hence the same spectral radius as Q⁻¹(P+M) on U₀. So H_U is an M-matrix iff H₀ is, and Theorem 2(c) gives (ii) ⇒ (iii) and the last claim.
(b) Then the constant x is a maximizer of Φ; apply Theorem 1(b) and the last argument. Here x is also stable in the sense of Lyapunov for every timing, for starts with b_i(s) > 0 for i ∈ U₀: by Theorem 1(c) there is g > 0 on U with gᵀH_U ≥ 0, and the average of g with its exchanged copy gives g₀ > 0 on U₀ with g₀ᵀH₀ ≥ 0. With the weights g₀, which do not depend on the year, the sum Λ of the proof of Theorem 3 does not grow, by (4), for any lags and breeding ages; species outside U₀ add only a finite term that is small with the start. (c) is Theorem 2(a), (c) of CU, and Theorem 3 of CU for one species. (d) ⇐: optimality for every timing excludes small pulses that yield more; use (c). ⇒: a nonsingular M-matrix has w > 0 with diag(w)H + Hᵀdiag(w) positive definite. Q-P = H+M is a Z-matrix ≥ H, so it is a nonsingular M-matrix and there is y > 0 with (Q-P)ᵀy > 0. Put x_i = y_i/w_i, M̂ = Q-P+M, p = w + M̂ᵀy, E_i = w_i/p_i, r_i = (M̂x)\_i - log E_i. As M̂ᵀy ≥ (Q-P)ᵀy > 0, 0 < E_i < 1. Then E_i = exp((M̂x)\_i-r_i) and p_k - w_k = Σ_iw_ix_iM̂_ik, so (F) and (D) of Theorem 1 of CU hold with α = κ = p, and no cull yields more, for any timing. ∎

In words: stability for every timing is a property of the web, H. Optimality for every timing needs more, a matching of prices and growth rates. Optimal implies stable (multipliers in the closed disc) if optimal means Φ ≤ Y\*, or if every species present is partly culled, 0 < E_i < 1. The case of a species that is present and unculled, with optimality only among admissible culls, is not covered. Stable implies optimal only for suitable prices.

## 6. Examples (numbers computed)

1. *A local maximum of Φ can be unstable.* One species, q = 0.5, burden M = 2.5, P = 0, r = 5, p = 1. The best constant x = 1.16555, value 0.90635, is a strict local maximum of Φ: H₀ = -2 and 1+H₀x < -1. By Theorem 2(c) it is unstable for every parity timing (two-year multiplier 4.565 for T = 2, lag 1). The maximizer is births 0, 6.993 with V = 2.71905.
2. *Stable for every timing, not optimal.* The harmless pair of CU, Section 6: q = (1,1), P₁₂ = 1.2, M₂₁ = 0.6, p = (1,3), r = (4,2). H is a nonsingular M-matrix (0.72 < 1), so the best constant cull x = (2.4269,0.3596), E = (0.135,0.832), yield 2.28151, attracts every positive start for every timing. (N) fails, so small pulses yield more for some timing, and V = 2.57577 (+13 %). That pulse (one year class of both species) attracts every start in which its classes are present.
3. *Segment.* One species with M = q, P = 0, r > 0, x the best constant births: all pulses (x+s, x-s), |s| ≤ x, are maximizers. For T = 2, lag 1, the limit depends on the start. For T = 6, burden at lag 3, the years split into three parts mod 3 and the limit has period 6, in general with three different values of s.

## 7. Not covered

- Yearly time, one breeding age per species, linear contest, exact shares (except Theorem 4), kernels with lags ≥ 1, (B) where stated.
- Starts in which a class used by x is missing are not covered (the limit, and which average it has).
- Convergence can be very slow and pass through extremely small births: starts far above x can depress a class so far that its recovery takes thousands of years. Loss of a population at small numbers is not in the model.
- Pulses with odd T_i when H_U is singular, or when some species is used in one year only and no g as in Theorem 5 is known: unproved whether a maximizer can be unstable.
- For gains at odd or burdens at even lags a nonconstant maximizer of Φ is in general not a solution with these shares, and nothing is said.
- Singular H₀ with a constant cull and a timing without parity: only multipliers in the closed disc are shown.
- That no species has costs, and that prices are positive, is used through AW.
