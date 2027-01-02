# Sequences fixed in advance: consensus time n/φ up to a logarithm for all degrees (Δ = 1)

PROOFS.md is the other file in this folder. Oblivious means fixed in advance. log is the natural logarithm; C, c are absolute constants whose value may change from line to line.

## 1. Setting and statements

Connected simple graph, n ≥ 2 vertices, m edges. c(u,v) = 1/2m on edges, π(v) = d(v)/2m = Σ_u c(u,v), so π_min ≥ 1/n².
c(∂S) is the mass of the edges between S and S^c. φ is a number in (0,1] with c(∂S) ≥ φ min(π(S), π(S^c)) for all S.
Q = simple walk, P = (I+Q)/2 = lazy walk. E(f) = Σ_{edges} c_e(∇_e f)² = <f,(I-Q)f>_π.
K_Q = Σ_{i≥2} 1/(1-λ_i(Q)), the Kemeny constant (mean hitting time of a π-random target). For P it is K_P = 2K_Q.

**Theorem 1 (static spectral sum).** K_Q ≤ 68 (n/φ) log(68/φ), for any degrees.

**Theorem 2 (main).** Let G_0, G_1, ... be fixed in advance, with the same degrees, each of conductance at least φ. Then for the lazy synchronous voter model, any start and any number of opinions,

  E[T] ≤ C ( (n/φ) log(68/φ) + (log n)/φ² ).

More generally E[T] ≤ C(κ + (log n)/φ²) for every κ with κ ≥ K_P(G_t) for all t.

For φ ≥ 1/n the second term is at most the first one, because nφ log(68/φ) increases in φ on (0,1] and equals log(68n) at φ = 1/n. So **E[T] ≤ C (n/φ) log(68/φ) for all φ ≥ 1/n.** For φ < 1/n the bound is at most C(log n)/φ².
Adaptive sequences do reach c·n/φ² (Theorem 3 of PROOFS.md, φ from 1/(5n) to 1/4000). Hence for Δ = 1, φ on that grid and the n of that theorem, the worst adaptive sequence is slower than every oblivious one by a factor of at least c/(φ log(68/φ)).

**Theorem 3 (static, every φ).** For one static graph, E[T] ≤ 34 K_Q (log_2 n + 2) ≤ 2312 (n/φ) log(68/φ) (log_2 n + 2).

**Theorem 4 (lower bound).** For arbitrarily large N and every L ≥ 1 there is a static graph with n of order NL, φ ≥ c/L, and P(T > c n/φ) ≥ 1/2 from distinct opinions. So n/φ cannot be improved for φ ≥ C/n.

**Remark (√log n, uses a cited theorem).** K_Q = ½ Σ_{x,y} π(x)π(y)R(x,y), and the effective resistance R is a metric of negative type with Σ_e c_e R_e = n-1. The Arora-Rao-Vazirani bound for uniform sparsest cut (each x replaced by d(x) copies at distance 0 that are joined by edges of very large capacity) gives K_Q ≤ C(n/φ)√(log n). So log(68/φ) can be replaced by min(log(68/φ), √log n) in Theorems 1 and 2.

## 2. Potential theory used

Let G(x,y) be the symmetric kernel with (I-Q)G(·,y) = δ_y/π(y) - 1 and Σ_x π(x)G(x,y) = 0. It is positive semidefinite. Write p_y = G(·,y) and T_y = G(y,y); this is the mean hitting time of y from π. Then
- K_Q = Σ_y π(y)T_y, and R(x,y) = T_x + T_y - 2G(x,y) is the effective resistance, a metric.
- p_y is maximal at y. So R(x,y) ≥ p_y(y) - p_y(x).
- T_y = energy of the unit flow from δ_y to π ≤ Σ_x π(x)R(x,y), by convexity.
- Foster: Σ_e c_e R_e = n-1.
- For every f with f(y) = 0: (Σπf)² ≤ T_y E(f), since -Σπf = f(y)-Σπf = <p_y,f>_E and E(p_y) = T_y.

For a set R let G_R be the Green function killed on R, so G_R(y,y) = R_eff(y,R).

**Lemma 1 (flow lemma).** If π(R) ≥ 1/2, then Σ_{y∉R} π(y) R_eff(y,R) ≤ |R^c|/φ.

*Proof.* Every S ⊂ R^c has π(S) ≤ 1/2, hence c(∂S) ≥ φπ(S). By max-flow min-cut there is a flow θ that sends φπ(y) from each y ∉ R into R with |θ_e| ≤ c_e. Remove cycles, so θ is acyclic, and stop it on R.
Let out(u) be the outflow of u ∉ R; it is positive. From y follow the flow: leave u by e with probability θ_e/out(u). Let P_y(u) be the probability to visit u. This gives a unit flow from y to R with value P_y(u)θ_e/out(u) on the edge e leaving u. By Thomson's principle and c_e ≥ θ_e,

  R_eff(y,R) ≤ Σ_u Σ_{e from u} P_y(u)²θ_e/out(u)² = Σ_u P_y(u)²/out(u) ≤ Σ_u P_y(u)/out(u).

By acyclicity Σ_y φπ(y)P_y(u) = out(u). Multiply by π(y) and sum: each u ∉ R contributes 1/φ. ∎

**Lemma 2.** If π(R) ≥ 1/2 and T_z ≤ τ for all z ∈ R, then K_Q ≤ τ + n/φ.

*Proof.* For y ∉ R let ω be the hitting distribution on R from y. The potential u = G(δ_y - ω) equals G_R(·,y) plus a constant k. Its π-mean is 0, so k ≤ 0, and u = k on R. Hence T_y = <δ_y-ω,G(δ_y-ω)> + 2<ω,u> + <ω,Gω> ≤ R_eff(y,R) + <ω,Gω>. By Cauchy-Schwarz for G, <ω,Gω> ≤ (Σ ω(z)√T_z)² ≤ τ. Average over y and use Lemma 1. ∎

**Lemma 3 (large scales).** If π{x : R(x,y) ≤ r} ≥ v with v ≤ 1/2, then T_y ≤ r + 6/(φ²v) + 2/φ².

*Proof.* Let p = p_y, S_t = {p ≥ t}, V(t) = π(S_t). The flux out of S_t is 1-V(t) for t ≤ T_y. At t_0 = T_y - r we have V ≥ v.
*While V(t) ≤ 1/2:* the cut has capacity C_t ≥ φV(t) and carries flux at most 1. So edges of capacity at least C_t/2 have drop at most 2/C_t. Their lower ends have mass at least C_t/2, so V(t - 2/(φV(t))) ≥ (1+φ/2)V(t). Summing the geometric series, a level t_1 with V(t_1) ≥ 1/2 and t_1 ≥ t_0 - (2/(φv))(1+2/φ) ≥ t_0 - 6/(φ²v) exists. Take t_1 as the highest level with V(t_1) ≥ 1/2.
*Below t_1:* U(t) = π{p<t} ≤ 1/2 for t ≤ t_1, the cut has capacity at least φU(t) and flux at most U(t). So half the capacity has drop at most 2/φ, and U(t-2/φ) ≤ (1-φ/2)U(t). Thus E_π(t_1-p)_+ = ∫_{-∞}^{t_1}U ≤ (2/φ)(1/2)(2/φ) = 2/φ². As E_π p = 0, t_1 ≤ 2/φ². ∎

## 3. Proof of Theorem 1

Put a = 33n/φ, ρ = a·log(68/φ), B(y,r) = {x : R(x,y) ≤ r}, and v = min(1/(φn), 1/2). Let Z = {y : π(B(y,2ρ)) < v}.

**Claim: π(Z) ≤ 1/2.** Suppose π(Z) > 1/2. Let Vol(y) be the sum of c_eR_e over the edges that meet B(y,ρ).
- If u is an endpoint of e, any two points of Z∩B(u,ρ) are within 2ρ, so π(Z∩B(u,ρ)) < v. By Foster, Σ_{y∈Z}π(y)Vol(y) ≤ 2v(n-1).
- If φ ≥ 2/n, this is at most 2/φ. Keep y ∈ Z with π(y) ≥ 1/(4n) (loses mass at most 1/4) and Vol(y) ≤ 16/φ (loses at most 1/8). The kept set Z' has π(Z') > 1/8. For y ∈ Z', nπ(B(y,ρ)) + Vol(y) ≤ 17/φ.
- If φ < 2/n, keep only π(y) ≥ 1/(4n). Then π(Z') > 1/8 and nπ(B(y,ρ)) + Vol(y) < n/2 + n < 3/φ.

Carve: let U be the remaining vertex set, first all of V. While Z'∩U is not empty take y in it. For 0 ≤ r < ρ put B_r = B(y,r)∩U and

  W(r) = nπ(B_r) + Σ_{e inside B_r} c_eR_e + Σ_{e=uw, u∈B_r, w∈U∖B_r} c_e(r - R(y,u)).

By the triangle inequality r - R(y,u) < R(y,w) - R(y,u) ≤ R_e. So W is non-decreasing, its jumps are upward, W(r) ≤ 17/φ, W(0) ≥ 1/4, and W' = c(B_r,U∖B_r) for almost all r. If c(B_r,U∖B_r) > W(r)/a for almost all r < ρ, then sup W > (1/4)e^{ρ/a} = 17/φ, a contradiction. So some r has c(B_r,U∖B_r) ≤ W(r)/a. Remove this B_r from U.
The pieces are disjoint, cover Z', and have mass less than 1/2. Every edge is charged in at most one W, so ΣW ≤ n + (n-1) < 2n. Hence φ/8 < φΣπ(piece) ≤ Σc(∂piece) ≤ 2·2n/a = 4φ/33 < φ/8, a contradiction. ∎(Claim)

So R = Z^c has π(R) ≥ 1/2. For y ∈ R:
- φ ≥ 2/n: Lemma 3 with r = 2ρ, v = 1/(φn) gives T_y ≤ 2ρ + 6n/φ + 2/φ² ≤ 2ρ + 7n/φ.
- φ < 2/n: h = (R(y,·)-2ρ)_+ vanishes on mass at least 1/2. By the co-area formula φΣπh ≤ Σc_e|∇_eh| ≤ Σc_eR_e < n. So T_y ≤ ΣπR(·,y) ≤ 2ρ + n/φ.

Lemma 2 gives K_Q ≤ 2ρ + 8n/φ ≤ (66 + 2) (n/φ) log(68/φ), since log 68 > 4. ∎

## 4. Proof of Theorem 2

**Notation.** P_t is the lazy walk of G_t, self-adjoint on L²(π), with eigenvalues in [0,1]. By Cheeger its gap is at least φ²/4. So put τ = 4/φ² and the spectral gap is at least 1/τ for every t. κ ≥ K_P(G_t), so 1/gap ≤ κ also holds. T_z^{(t)} is the quantity T_z for P_t (twice that of Q_t), and Σ_zπ(z)T_z^{(t)} ≤ κ. Put A_t = {z : T_z^{(t)} ≤ 2κ}, so π(A_t) ≥ 1/2.

**Duality.** Fix a horizon S. The opinions at time S are found by tracing coalescing lazy walks back through the graphs in reversed order. Reversal keeps all assumptions; index the reversed graphs again by t = 1, 2, .... If all n walks have coalesced, there is consensus. We find S = C(κ + τ log n) for which this fails with probability at most 1/2, for every sequence and start. Repeating over blocks gives E[T] ≤ 2S. Obliviousness is used here: the walks are independent of the choice of graphs.

**Lemma 4 (one killed vertex).** Let D_z multiply by 1_{x≠z}, and β_z^{(t)} be the top eigenvalue of D_zP_tD_z. Then 1/(1-β_z^{(t)}) ≤ T_z^{(t)} + 1/gap(P_t). For z ∈ A_t this is at most 3κ.

*Proof.* If f(z) = 0, then ‖f‖² = (Σπf)² + Var f ≤ (T_z + 1/gap)·<f,(I-P_t)f>. ∎

**Lemma 5 (avoiding a given path).** Let X start from π and let h_0,...,h_s be fixed. Put N = #{1 ≤ t ≤ s-1 : h_t ∈ A_t}. Then P(X_t ≠ h_t for all t ≤ s) ≤ e^{-N/(6κ)}.

*Proof.* The probability is <1, D_{h_0}P_1D_{h_1}P_2···P_sD_{h_s}1>. Write P_t = √P_t√P_t and group into s-1 factors √P_tD_{h_t}√P_{t+1}. The norm of each is at most ‖√P_tD_{h_t}‖ = √β_{h_t}^{(t)}. The end vectors have norm at most 1. For h_t ∈ A_t, √β ≤ 1 - 1/(6κ). ∎

**Lemma 6 (occupation).** If X starts from π and r = s-1, then P(#{1≤t≤r : X_t ∈ A_t} ≤ r/200) ≤ e^{-r/(200τ)}.

*Proof.* Let η = 1/(2τ) and E_t multiply by 1-η on A_t and 1 elsewhere. As in Lemma 5, E[(1-η)^{#}] ≤ Π_t √μ_t, with μ_t the top eigenvalue of √E_tP_t√E_t: the norm in the product is ‖√P_tE_t‖, and ‖√P_tE_t‖² = ‖√P_tE_t²√P_t‖ ≤ ‖√P_tE_t√P_t‖ = μ_t, as E_t² ≤ E_t. Claim: μ_t ≤ 1 - 1/(50τ).
Let ‖f‖ = 1, g = √E_t f. Then 1 - <g,P_tg> ≥ η‖f1_{A_t}‖² + Var(g)/τ. If ‖f1_{A_t}‖² ≥ 1/16, this is at least 1/(32τ). Otherwise |Σπg| ≤ 1/4 + √(1/2) < 0.958 and ‖g‖² ≥ 1-η/16 ≥ 0.968, so Var g ≥ 0.05. This proves the claim.
So E[(1-η)^{#}] ≤ e^{-r/(100τ)}. Since (1-η)^{-r/200} ≤ e^{2ηr/200} = e^{r/(200τ)}, Markov's inequality gives the lemma. ∎

**Burn-in.** From L² contraction, |P(X_t=y | X_0=x)/π(y) - 1| ≤ e^{-t/τ}/√(π(x)π(y)) ≤ n²e^{-t/τ}. After t_0 = ⌈τ(3 log n + 1)⌉ steps each walk has law at most (1+1/n)π, and this persists.

**Restricted coalescence.** Number the walks 1..n. Choose sets {1,...,n} ⊃ J_I ⊃ ... ⊃ J_0 = {1}, where J_i = {1,...,min(2^i,n)} and 2^I is the least power of 2 that is at least 3 + 3 log n. There are stages: after burn-in, stage "I" lets only the walks outside J_I coalesce with walks in J_I; then stage i = I-1,...,0 lets only the walks in J_{i+1}∖J_i coalesce with walks in J_i. No other coalescence is allowed; walks at the same place otherwise move independently.
*This is slower than the true coalescence.* Couple so that the true occupied set is contained in the restricted one: at each occupied site of the true system let one of the restricted walks there carry the true walk. The representatives move independently, as the true walks do, and a restricted merger does not change the occupied set. So one walk left in the restricted system implies one left in the true system.
Walks of J_i have not been involved in any merger that removes them before stage i-1, so in each stage the walks concerned may be replaced by n independent, never coalescing walks. A stage succeeds if each walk b to be removed meets some walk of J_i in the stage.

**One stage.** Let it have s = r+1 steps, at most k walks to remove and j = |J_i| references. The laws at its start are at most (1+1/n)π, and the walks are independent. By Lemma 6, b has fewer than r/200 visits to the sets A_t with probability at most 2e^{-r/(200τ)}. Otherwise, given the path of b, Lemma 5 is applied to each of the j reference walks. They are conditionally independent, so all avoid b with probability at most ((1+1/n)e^{-r/(1200κ)})^j ≤ e·e^{-jr/(1200κ)}. The stage fails with probability at most

  k ( 2e^{-r/(200τ)} + e·e^{-jr/(1200κ)} ).

- First stage (k ≤ n, j ≥ 3+3 log n; void if J_I is everything): r = ⌈200τ(log n+6) + 1200κ⌉ gives failure at most 2e^{-6} + n·e·e^{-3-3 log n} < 0.15.
- Stage i < I (k ≤ 2^i, j = 2^i): r = ⌈200τ(2i+8) + 1200κ(2i+6)2^{-i}⌉ gives failure at most 2^i(2e^{-2i-8} + e^{-2i-5}), with sum over i below 0.02.

(If 2^{i+1} > n the same bounds hold with fewer walks to remove and the same j, or the stage is void.)
The total failure probability is below 1/2. Since I ≤ C + C log log n, the total time is at most t_0 + C(κ + τ log n) + Cτ(I+1)² + Cκ Σ(2i+6)2^{-i} ≤ C(κ + τ log n). With κ = 136(n/φ)log(68/φ) from Theorem 1 this is Theorem 2. ∎

## 5. Proof of Theorem 3

Write K = K_P = 2K_Q ≥ 1 (n ≥ 2 and 1-λ_i(P) ≤ 1).
*Mixing.* For a lazy reversible chain P^u(z,z) ≥ π(z). Splitting at the hitting time H_z of z, P^t(x,z) ≥ π(z)P_x(H_z ≤ t). So TV(P^t(x,·),π) ≤ Σ_zπ(z)P_x(H_z > t) ≤ K/t, as Σ_zπ(z)E_xH_z = K for every x.
*Meeting from π×π.* For the product chain E_{π×π}[T_meet] = sup (Σππf)²/<f,(I-P⊗P)f> over f = 0 on the diagonal. Since 1-λμ ≥ ½(1-λ)+½(1-μ) for λ,μ ∈ [0,1], the denominator is at least ½Σ_yπ(y)<f_y,(I-P)f_y> with f_y = f(·,y) plus the same term for the other coordinate. Drop the other term. By Section 2 and Cauchy-Schwarz, E_{π×π}[T_meet] ≤ 2Σ_yπ(y)T_y = 2K, with T_y taken for P.
*Any start.* After ⌈8K⌉ steps the pair is within total variation 1/4 of π×π, and then P(no meeting in 8K steps) ≤ 1/4. So two walks from any start have not met after 16K+2 steps with probability at most 1/2. A union bound over the n-1 pairs (1,b) gives P(T > j(16K+2)) ≤ n2^{-j}, so E[T] ≤ (16K+2)(log_2 n + 2).
Since tr Q = 0, Σ_{i≥2}(1-λ_i(Q)) = n, so K_Q ≥ (n-1)²/n by Cauchy-Schwarz. For K ≥ 2 this is at most 17K. For n ≥ 3, K = 2K_Q ≥ 8/3 > 2. For n = 2, T is geometric with success probability 1/2 and E[T] = 2. So E[T] ≤ 17K(log_2 n+2) = 34K_Q(log_2 n+2). ∎

## 6. Proof of Theorem 4

Let H be a cubic expander on N vertices, with e(B,B^c) ≥ h min(|B|,N-|B|), and replace each edge by a path of L edges. Degrees are 2 and 3, and n is of order NL.
*Conductance.* Let π(S) ≤ 1/2 and B = the branch vertices in S. Each half-edge at a branch vertex is counted with its path, so a path has volume 2L. A path that is neither inside S nor disjoint from S has a cut edge. Let k be the number of such paths. Their volume is at most 4kL. The paths inside S have both ends in B and volume at most 6|B|L. At least (3N/2)-3(N-|B|) paths have both ends in B; those outside the k cut ones lie in S, so 2L(3|B| - 3N/2 - k) ≤ Vol(S) ≤ 3NL/2, and N-|B| ≥ N/4 - k/3. Every H-edge leaving B is a cut path. If k ≥ 3N/8, then Vol(S) ≤ 3NL/2 ≤ 4kL. Otherwise N-|B| ≥ N/8 ≥ |B|/8, k ≥ (h/8)|B|, and Vol(S) ≤ 4kL + (48/h)kL. So φ ≥ c/L.
*Returns.* Claim: there are constants C', c > 0 such that two independent walks from one vertex x agree at least cL times on average within C'L² steps. For L < 4 the agreement at time 0 is enough. Let L ≥ 4 and ρ = ⌊L/4⌋. The ball of radius ρ about x contains at most one branch vertex, so at each distance it is left by at most 3 edges, and the effective resistance (unit conductances) from x to the outside is at least ρ/3. So the lazy walk visits x at least cL times on average before it leaves the ball. The mean exit time is at most CL² from every point, and the mean number of visits to x before the exit is at most CL from every point. So for C' large the visits up to time C'L² are still at least cL on average. Let p_u be the u-step kernel. For a lazy walk p_u(x,x) does not increase in u, so Σ_{2u ≤ C'L²} p_{2u}(x,x) ≥ cL with a smaller c. Two independent walks agree at time u with probability Σ_y p_u(x,y)² ≥ (2/3) p_{2u}(x,x), by reversibility and since the degrees are 2 and 3.
*Meeting.* Two stationary walks agree at most C s/n times on average up to time 2s. For s ≥ C'L² a meeting by time s is followed by at least cL agreements on average up to time 2s. So P(meeting by s) ≤ C s/(nL). Take s = c nL (at least C'L² if N is large). By duality T > s with probability at least 1/2 from distinct opinions. Finally n/φ ≤ C nL, as φ ≥ c/L. ∎

## 7. What check_fixed.py covers

Exact computations on 150 graphs with 4 to 8 vertices, with φ over all subsets: Foster's identity, the triangle inequality for R, Lemma 1 and the step T_y ≤ R_eff(y,R) + max_R T for all R with π(R) ≥ 1/2, Theorem 1, Lemma 4, the operator bound in Lemma 6 for all sets, the mixing bound K/t, E_{π×π}[T_meet] ≤ 2K, and the product bound of Lemma 5 on 60 random time-varying sequences. Lemma 3, the carving step, the stages of Section 4 and Theorem 4 are not covered by the script.
