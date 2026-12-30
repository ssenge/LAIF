# Semigroups of decomposable maps without a smoothness assumption

Numbers in square brackets refer to the list at the end. Labels: PROVED (written proof here, using cited standard theorems where named), NUMERICAL, OPEN.

## 0. Words and setting

- A **C\*-algebra** is a norm-closed algebra of bounded operators that contains the adjoint a† of each element a; here it always contains 1. A **von Neumann algebra** is one that is also closed under weak limits. Examples: all matrices M_d, all bounded operators B(H) on a Hilbert space H. Continuous matrix-valued functions, C([−1,1], M_d), form a C\*-algebra that is not a von Neumann algebra.
- A linear map φ is **completely positive** (CP) if it stays positive when the system is extended by any untouched n-level system: id_n ⊗ φ is positive for all n. It is **completely copositive** (coCP) if τ_n ⊗ φ is positive for all n, with τ_n the transposition. It is **decomposable** if it is a sum CP + coCP.
- CP(A), coCP(A), D(A) are the cones of such maps from the algebra A into itself.
- A **uniformly continuous semigroup** is e^{tL}, t ≥ 0, with a bounded generator L (Heisenberg picture).

**The question.** [1] determines the generators of semigroups of decomposable maps under the assumption that e^{tL} = φ_t + ψ_t can be chosen smooth in t (right derivatives at t = 0 are enough); it calls this smoothly decomposable. On p. 4 it conjectures "that it is possible, in principle, to show rigorously that such smooth decomposition can be shown to exist independently of the dimension, for any smooth curve in B(A)". On p. 14, about the need for the assumption in its theorems: "we conjecture that it might not be the case, or that this requirement can be at least weakened". We separate

- (C1) every smooth curve of decomposable maps has a smooth decomposition;
- (C2) the theorems of [1] hold without the assumption.

**Matrices.** [2] gives the generator for matrix algebras, for trace-preserving semigroups and evolutions with time-dependent generators, without assuming the two parts smooth. Its definition of D-divisibility (Definition 3) requires the two parts to be continuous in (t,s); its appendix Lemma 2 states that the limit of the copositive part divided by ε is well defined and computes it as a derivative at ε = 0, whose existence is used there. Lemma 1 below supplies this existence along subsequences, which is enough. [2] adds that an equivalent formula is in [3].

## Results at a glance

| | Setting | Answer |
|---|---|---|
| (C2) | any von Neumann algebra, so B(H) for every dim H and every finite-dimensional A | true (Theorem A) |
| (C1) for semigroups | same | true, with an explicit analytic decomposition (Theorem B) |
| (C2) as in Theorems 1(1), 6(1) of [1] | general unital C\*-algebra | fails without the assumption, example A = C([-1,1], M_4) (Theorem D) |
| (C1) for curves that are not semigroups | already A = M_2 | fails at the boundary of the cone (Theorem C), holds in its interior (Remark after C) |

The wording on p. 14 is an alternative: the assumption is not needed, **or** can be weakened. Theorem D concerns only the first alternative, and only algebras that are not von Neumann algebras. The context of the sentence on p. 4 is e^{tL}, where the answer is positive on von Neumann algebras.

## Conventions

- coCP: τ_n ⊗ ψ is positive for all n. Equivalently ψ is CP as a map from the opposite algebra A^op. So ψ(x) = V†π(x)V with π a unital \*-antihomomorphism on some Hilbert space (Stinespring for A^op).
- A″ denotes the bidual (second dual) of A, which is a von Neumann algebra; it does not denote the bicommutant. T″: A″ → A″ is the second adjoint of a bounded map T: A → A.
- CP∘CP and coCP∘coCP are CP. CP∘coCP and coCP∘CP are coCP.
- "Decomposable" always means CP + coCP. In part of the operator algebra literature the word means a linear combination of CP maps; that is a different notion.
- For a bounded \*-map l and X in M_n(A), with l_n = id_n ⊗ l, put
  E_l(X) = l_n(X†X) − l_n(X†)X − X†l_n(X) + X†l_n(1)X.
  **ccp** means E_l(X) ≥ 0 for all n and X. This is (3.27) of [1]. If also l(1) ≤ 0, then l has the complete dissipation property, l ∈ Dis∞, because D_l(X) = E_l(X) − X†l_n(1)X.
- E is linear in l, and E_id = 0. For CP φ = V†π(·)V one has E_φ(X) = |π_n(X)V_n − V_nX|² ≥ 0. (E)

## 1. The estimate

**Lemma 1 (PROVED).** Let M be a von Neumann algebra without abelian direct summand and ψ: M → M coCP. Put δ = sup{ ‖(1−p)ψ(p)(1−p)‖ : p ∈ M a projection }. Then ‖ψ‖ = ‖ψ(1)‖ ≤ 5δ. No normality of ψ is needed.

*Proof.* Write ψ = V†π(·)V as above. For every projection p, ‖π(p)V(1−p)‖² = ‖(1−p)ψ(p)(1−p)‖ ≤ δ.

*Corner estimate.* Let w ∈ M be a partial isometry with w†w = e and ww† = f ≤ 1−e. Use the matrix units e11 = e, e22 = f, e21 = w, e12 = w†. For ω ∈ {1, −1, i, −i} let
p_ω = ½(e + f + ω̄e12 + ωe21), q_ω = e + f − p_ω ≤ 1 − p_ω.
Then p_ωe = ½(e + ωe21) and q_ωe = ½(e − ωe21). Since π reverses products, π(e)π(p_ω) = π(p_ωe). Hence
T_ω := π(e)π(p_ω)·V·q_ωe = ¼(π(e) + ωπ(e21)) V (e − ωe21).
The averages of ω and of ω² over the four values vanish, so Σ_ω T_ω = π(e)Ve.
Also T_ω = π(e)π(p_ω)·[π(p_ω)Vq_ω]·q_ωe, where the outer factors have norm at most 2^{-1/2} (since e p_ω e = ½e and e q_ω e = ½e) and the bracket has norm at most √δ. So ‖T_ω‖ ≤ ½√δ and ‖π(e)Ve‖ ≤ 2√δ, that is
‖eψ(e)e‖ ≤ 4δ. (1)
With p = 1−e, ‖eψ(1−e)e‖ ≤ δ. Together ‖eψ(1)e‖ ≤ 5δ.

*Choice of e.* Let η > 0 and let r ≠ 0 be the spectral projection of ψ(1) for [‖ψ(1)‖−η, ‖ψ(1)‖]. We need a projection 0 ≠ e ≤ r equivalent to a subprojection of 1−e.
- If rMr is not abelian, it contains nonzero orthogonal equivalent projections e, f. Done.
- If rMr is abelian, let z be the central support of r. Then z ≠ r, since otherwise Mz = rMr would be an abelian summand. By comparability there is a central z1 ≤ z with z1r ≾ z1(z−r) and (z−z1)(z−r) ≾ (z−z1)r. If z1r ≠ 0, take e = z1r. Otherwise z1 = 0, because z is the central support of r; then 0 ≠ z−r is equivalent to some e ≤ r, and z−r ≤ 1−e.

Then ‖ψ(1)‖ − η ≤ ‖eψ(1)e‖ ≤ 5δ. Let η → 0. ∎

**Lemma 2 (PROVED).** Let M be any von Neumann algebra and S = φ + ψ with φ CP, ψ coCP, all M → M. Then S = φ' + ψ' with φ' CP, ψ' coCP and ‖ψ'‖ ≤ 5‖S − id‖. If S(1) = 1, the constant 5 may be replaced by 5/2. If M has no abelian summand, this holds for **every** decomposition (φ' = φ, ψ' = ψ).

*Proof.* Let z be the largest central projection with Mz abelian, and N = M(1−z). Split
ψ(x) = ψ(zx) + zψ((1−z)x) + (1−z)ψ((1−z)x).
The first term factors through the abelian algebra Mz, the second takes values in Mz. Positive maps from or into an abelian C\*-algebra are CP, so both terms are CP. Move them to φ and keep ψ' = the last term, a coCP map of N extended by 0. For a projection p ∈ N and p' = 1−z−p, positivity of φ' gives
p'ψ'(p)p' ≤ p'S(p)p' = p'(S−id)(p)p',
so δ(ψ') ≤ ‖S−id‖ and Lemma 1 applies. If S(1) = 1, then (S−id)(p) = ½(S−id)(2p−1) with ‖2p−1‖ = 1, so δ(ψ') ≤ ½‖S−id‖. ∎

## 2. The generator on von Neumann algebras

**Theorem A (PROVED).** Let M be any von Neumann algebra, L ∈ B(M), and t_j → 0+ a sequence. Let S_j be decomposable maps on M with ‖S_j − id − t_jL‖ = o(t_j). Then L = l + k with l ccp, k coCP and ‖k‖ ≤ 5‖L‖.
1. If S_j(1) = 1, then ‖k‖ ≤ (5/2)‖L‖, L(1) = 0 and l ∈ Dis∞(M).
2. If L is weak-\* continuous, so are l and k, for every such pair (l, k).

*Proof.* Take S_j = φ_j + ψ_j as in Lemma 2. Then ‖ψ_j/t_j‖ ≤ 5‖S_j−id‖/t_j → 5‖L‖ (resp. 5/2).
- *Topology.* Bounded balls of B(M) are compact in the point-weak-\* topology (T_α → T iff ω(T_α x) → ω(Tx) for x ∈ M, ω ∈ M_\*). So a subnet of ψ_j/t_j converges to some k in this topology, with the stated norm bound. For M acting on an infinite-dimensional or non-separable H a subsequence need not exist; a subnet suffices. No measurability in t is used anywhere.
- *k is coCP.* For fixed n and fixed positive X ∈ M_n(M), the elements (τ_n⊗ψ_j/t_j)(X) are positive, and the positive cone of M_n(M) is weak-\* closed.
- *l is ccp.* (φ_j − id)/t_j = (S_j − id)/t_j − ψ_j/t_j → l := L − k along the subnet. By (E) and linearity, E_{(φ_j−id)/t_j}(X) = E_{φ_j}(X)/t_j ≥ 0. For fixed X every term of E is linear in the map, multiplied by fixed elements. So E passes to the point-weak-\* limit. (The Kadison-Schwarz inequality, which is quadratic in φ, is not needed.)
- *(1)* φ_j(1) ≤ 1 gives l(1) ≤ 0.
- *(2)* Let l̂, k̂, L̂: M″ → M be the weak-\* continuous extensions, κ: M″ → M that of the identity, and z0 the central projection with ker κ = (1−z0)M″. By Kaplansky density (bounded ultrastrong-\* approximation; products of an ultraweakly and an ultrastrongly convergent bounded net converge ultraweakly) for Y ∈ M″
  l̂(Y†Y) − l̂(Y†)κ(Y) − κ(Y)†l̂(Y) + κ(Y)†l̂(1)κ(Y) ≥ 0.
  For 0 ≤ y ∈ (1−z0)M″ put Y = y^{1/2}; then κ(Y) = 0 and l̂(y) ≥ 0. Also k̂(y) ≥ 0. If L is normal, L̂ = L∘κ, so l̂(y) + k̂(y) = 0. Hence both vanish on (1−z0)M″, i.e. they factor through κ, and l, k are weak-\* continuous. ∎

**Consequences (PROVED).** For uniformly continuous semigroups:
- Theorems 1(1), 2(1), 5(1), 6(1), 7(2) of [1] hold without smooth decomposability whenever A is a von Neumann algebra. For the finite-dimensional A and for B(H), dim H ≤ ∞, this is (C2). On B(H): L(A) = i[H,A] + Σ(V_n†AV_n + W_n†A^τW_n) − ½{Σ(V_n†V_n + W_n†W_n), A} for unital weak-\* continuous semigroups. The step from (l,k) to this form uses [4], [5] and the Kraus form, as in [1]. (For normal l the CP part l − K· − ·K† is normal. The index sets are countable for separable H, arbitrary otherwise.)
- Theorem 8(1): if V_{t+h,t} (Heisenberg picture) is decomposable for small h > 0 and ‖V_{t+h,t} − id − hL_t‖ = o(h), then L_t has the claimed form. Only the uniform right derivative of the propagator itself is used.
- If e^{tL} is decomposable for **some sequence** t_j → 0, it is decomposable for all t ≥ 0 (with Theorem B).

**Remark (normality).** A uniformly continuous semigroup on a von Neumann algebra need not have a weak-\* continuous generator, so this is a hypothesis in item 2. The argument of item 2 also shows: if a normal map is decomposable, both parts of every decomposition are normal.

**Proposition A' (PROVED).** Theorem A without item 2 also holds on every unital C\*-algebra A that is injective (more generally, if there is a unital CP map P: A″ → A fixing A). The constants stay the same.
*Proof.* Apply Theorem A to L″ and S_j″ on A″. Put k' = P∘k\|\_A and l' = P∘l\|\_A. Since P fixes A, it is an A-bimodule map, so P_n(E_l(X)) = E_{l'}(X) for X ∈ M_n(A). And L = P∘L″\|\_A = l' + k'. ∎

For **every** unital C\*-algebra the same argument without P gives L = l + k with l, k: A → A″. Theorem D shows that A″ cannot be replaced by A.

## 3. The explicit decomposition

**Theorem B (PROVED).** Let A be any unital C\*-algebra, l ∈ B(A) ccp, k ∈ coCP(A), L = l + k. Then for t ≥ 0
φ_t = ½(e^{t(l+k)} + e^{t(l−k)}) is CP, ψ_t = ½(e^{t(l+k)} − e^{t(l−k)}) is coCP, e^{tL} = φ_t + ψ_t.
Both are restrictions of entire functions of t, with φ_0 = id, ψ_0 = 0, φ'_0 = l, ψ'_0 = k. They are weak-\* continuous if l, k are.

*Proof.* In norm, e^{t(l±k)} = Σ_n (±1)^n D_n(t), where
D_n(t) = ∫ e^{s_0l} k e^{s_1l} k … k e^{s_nl} over s_i ≥ 0, Σs_i = t.
Each e^{sl} is CP ([1], Theorem 6(2) with L_2 = 0; [4]). So each integrand is CP for n even and coCP for n odd. The integrals are norm limits of Riemann sums and both cones CP(A), coCP(A) are norm closed. φ_t is the sum over even n and ψ_t the sum over odd n. ∎

**Structure theorem (PROVED, A + B).** For a uniformly continuous semigroup on a von Neumann algebra M the following are equivalent:
(i) e^{tL} is decomposable for all t ≥ 0; (ii) for some sequence t_j → 0+; (iii) e^{tL} is smoothly decomposable; (iv) L = l + k with l ccp and k coCP. In (iv) one can take ‖k‖ ≤ 5‖L‖, and ≤ (5/2)‖L‖ in the unital case.

**Bound for all times (PROVED).** If M has no abelian summand (e.g. B(H), dim H ≥ 2), every decomposition satisfies ‖ψ_t‖ ≤ 5(e^{t‖L‖} − 1) for all t ≥ 0, and with 5/2 in the unital case. (Lemma 2 and ‖e^{tL} − id‖ ≤ e^{t‖L‖} − 1.)

**Sharpness to first order in t, for the worst decomposition (PROVED, by example on M_2).** Let L(X) = tr(X)1 − X = σ_yX^Tσ_y, so ‖L‖ = 1. Let
k(X) = 4x_11 e_11 + σ_xX^Tσ_x = [[4x_11 + x_22, x_12],[x_21, x_11]], l(X) = KX + XK with K = −2e_11.
Then k is coCP, l is ccp, l + k = L, and k(1) = diag(5,1). With Theorem B, ‖ψ_t‖/(t‖L‖) → 5. So the constant 5 cannot be lowered as t → 0. For L' = L − id (unital, L'(X) = tr(X)1 − 2X, ‖L'‖ = 2, attained at σ_z) the same k gives 5/2, so 5/2 cannot be lowered either.
- For fixed t > 0 the bound is not attained in this example: at t = 0.1, ‖ψ_t‖/t = 3.61, while the bound divided by t is 5.26.
- The same L is itself coCP, so it also has the decomposition l = 0, k = L with ‖k‖ = 1. The constant 5 bounds the **worst** decomposition. The best constant for the **smallest** possible k is OPEN.
- In Lemma 1 the constant 5 is attained for M_2. For M_d, d ≥ 3, the best constant lies in [4, 5]; the lower bound is ψ(X) = 4x_11e_11, δ = sup_s 4s(1−s) = 1. Exact value OPEN.

## 4. What fails

**Theorem C (PROVED; curves that are not semigroups, already on M_2).** There is a C^∞ curve c: R → B(M_2) of decomposable maps such that no decomposition c(x) = φ_x + ψ_x has x ↦ ψ_x continuous at x = 0.

*Proof.* Let h(0) = 0, h(x) = e^{−1/x²}, V_x = diag(1, h(x)), and
c(x)(X) = V_xXV_x for x ≥ 0, c(x)(X) = V_xX^TV_x for x < 0.
The entries of c(x)(X) are x_11, h²x_22, and h·x_12, h·x_21 (interchanged for x < 0). All derivatives of h vanish at 0, so c is C^∞. At x = 0 both formulas give X ↦ x_11e_11.
- *Uniqueness for x ≠ 0.* Put V = V_x, invertible, and let 0 ≤ ρ ≤ (X ↦ VXV) in the order of positive maps. Then ρ' = V^{-1}ρ(·)V^{-1} satisfies ρ'(aa†) ≤ aa†, so ρ'(aa†) = λ(a)aa†. Linearity makes λ constant (compare a, b, a±b, a±ib for independent a, b). So ρ is a multiple of X ↦ VXV. That map is not coCP, because the identity of M_2 is not. Hence ψ_x = 0 for x > 0. For x < 0 the same argument, after composing with transposition, gives φ_x = 0 and ψ_x = c(x).
- As x → 0−, ψ_x = c(x) → c(0) ≠ 0. As x → 0+, ψ_x = 0. ∎

**Remark (PROVED).** This is a boundary effect. If a curve in D(M) passes through the identity at x0 and has a right derivative there, Theorem A splits this derivative as l + k. And a C^∞ curve x ↦ S_x in the interior of D(M_d) (relative to the real space of \*-maps, here and in Theorem D) has a C^∞ decomposition: near x0 write S_x = (φ0 + εΩ + S_x − S_{x0}) + ψ0 with S_{x0} − εΩ = φ0 + ψ0, Ω(X) = tr(X)1; the bracket is CP near x0 because the Choi matrix of Ω is the identity. Glue with a smooth partition of unity.

**Corollary C' (PROVED).** For A = C([−1,1], M_2) the cone D(A) of decomposable maps A → A is **not norm closed**.
*Proof.* (C f)(x) = c(x)(f(x)) defines a bounded map C on A.
- *C is a norm limit of D(A).* Given ε, choose for each x0 a decomposition of c(x0) and a neighbourhood where ‖c(x) − c(x0)‖ < ε. A partition of unity gives continuous φ_x, ψ_x with ‖c(x) − φ_x − ψ_x‖ < ε for all x.
- *C is not in D(A).* Let C = φ + ψ in A. If 0 ≤ f ∈ A and f(x) = 0, then φ(f)(x) + ψ(f)(x) = 0 with both terms ≥ 0, so ψ(f)(x) = 0. Such f span the ideal of functions vanishing at x. So ψ(f)(x) = ψ_x(f(x)) with ψ_x coCP on M_2 and continuous in x (apply ψ to constant functions). This contradicts Theorem C. ∎

[1] uses "D(A) is norm closed" in the proof of Theorem 1(2), p. 6, and takes the same kind of limit in Theorems 6(2) and 7(1). For general C\*-algebras this step needs another argument, and Theorem B is one: decomposability holds, and unitality if L(1) = 0. Theorem 1(2) also says "subunital". Subunitality needs L(1) ≤ 0 in addition, and is equivalent to it:
- if L(1) ≤ 0, then (d/ds)e^{sL}(1) = e^{sL}(L(1)) ≤ 0, so e^{tL}(1) ≤ 1; conversely differentiate at 0;
- example without it: L_1 = 0, L_2 = transposition on M_2 gives e^{tL}(1) = e^t 1.

For von Neumann algebras D(M) is norm closed, by the compactness argument of Theorem A, and limits of normal decomposable maps have normal decompositions by the remark on normality. So Theorem 8(2) of [1] is not affected.

**Theorem D (PROVED; the assumption is needed on general C\*-algebras).** Let A = C([−1,1], M_4), a unital C\*-algebra. There is a uniformly continuous semigroup (e^{tL}) of unital decomposable maps on A such that L is **not** of the form l + k with k ∈ coCP(A) and l ∈ B(A) ccp (nor with l ∈ Dis∞(A)). In particular e^{tL} is not smoothly decomposable, even in the weak sense of Remark 1 of [1].

*Proof.* Let P1, P2 be the projections of C^4 = C² ⊕ C² and X_11, X_22 the diagonal blocks of X. With c(x) from Theorem C (h(x) = |x| would do as well), put
Φ_x(X) = 0 ⊕ c(x)(X_11), G(X) = tr(X_11)P1 + tr(X_22)P1 + tr(X_22)P2, F_x = Φ_x + G,
L_x(X) = F_x(X) − ½{F_x(1), X}, (Lf)(x) = L_x(f(x)).
x ↦ L_x is norm continuous, so L ∈ B(A); L is a \*-map and L(1) = 0. Note (e^{tL}f)(x) = e^{tL_x}(f(x)).

*Step 1: L is not l + k.* Suppose L = l + k as excluded.
- Let 0 ≤ g ∈ C([−1,1]) with g(x) = 0, and a ∈ A. The element X = √g·a vanishes at x, so E_l(X)(x) = l(g a†a)(x) ≥ 0 (the same with D_l). Also k(g a†a)(x) ≥ 0. Their sum is L_x(0) = 0, so k(g a†a)(x) = 0.
- If 0 ≤ f ∈ A with f(x) = 0, then f ≤ g·1 with g = ‖f(·)‖, so k(f)(x) = 0. Hence k acts fibrewise, k(f)(x) = k_x(f(x)), with k_x coCP on M_4 and continuous in x. So l = L − k acts fibrewise too, with l_x = L_x − k_x.
- Let X = Y(1_n⊗P1) with Y in the P1 corner of M_n(M_4). Then XP2 = 0, so P2E_{l_x}(X)P2 = P2 l_x(X†X)P2 ≥ 0. So φ_x := P2l_x(·)P2 on P1M_4P1 = M_2 is CP, and ψ_x := P2k_x(·)P2 there is coCP.
- P2L_x(X_11 ⊕ 0)P2 = c(x)(X_11), since F_x(1) is block diagonal and G maps X_11 into the P1 block. So c(x) = φ_x + ψ_x with ψ_x continuous. This contradicts Theorem C.

*Step 2: e^{tL_x} is in the interior of D(M_4), for t > 0 and every x.* Let Ω(X) = tr(X)1. Its Choi matrix is the identity, so Ω is interior to CP(M_4) and hence to D(M_4). It is enough to find ε > 0 with e^{tL_x} − εΩ ∈ D(M_4).
Let U_s(X) = e^{−sg}Xe^{−sg}, g = ½F_x(1), a CP flow, block diagonal and invertible. By Dyson expansion e^{tL_x} is a sum of integrals of words U_{s_0}F_xU_{s_1}F_x…, each decomposable because D(M_4) is a closed cone that is stable under composition. Split F_x into its summands and keep:
- the one-jump words with G. They sum to maps tr(X_11·)P1, tr(X_22·)P1, tr(X_22·)P2 with strictly positive weights on the blocks;
- the three-jump words T2∘Φ_x∘T1, where T1(X) = tr(X_11)P1 and T2(X) = tr(X_22)P2. Without flows this is X ↦ tr(X_11) tr(c(x)(1)) P2, and tr c(x)(1) ≥ 1. With flows it stays X ↦ tr(X_11B)B' with B, B' positive definite on their blocks.

A map X ↦ tr(B X)B' has Choi matrix B^T⊗B'. So the kept part has Choi matrix positive definite on each of the four sectors P_iC^4 ⊗ P_jC^4, i.e. ≥ ε1. The kept part minus εΩ is CP; all other words are decomposable.

*Step 3: e^{tL} ∈ D(A).* Fix t > 0 and put S_x = e^{tL_x}, continuous in x. By Step 2 and compactness of [−1,1] there is one ε > 0 with S_x − εΩ ∈ D(M_4) for all x. By the partition of unity argument of Corollary C' there are continuous φ_x CP, ψ_x coCP with R_x := S_x − εΩ − φ_x − ψ_x so small that the Choi matrix of R_x (Hermitian, continuous in x) is ≥ −ε/2. Then S_x = (φ_x + εΩ + R_x) + ψ_x, the bracket is CP, and both parts are continuous in x. They define elements of CP(A) and coCP(A) with sum e^{tL}. For t = 0 there is nothing to show. ∎

Remarks.
- The ε in Step 3 tends to 0 as t → 0. That is why the limit k_x can jump although each e^{tL} has a continuous decomposition.
- On A″ the generator does split (Section 2). On A the bound ‖ψ_t‖ ≤ 5(e^{t‖L‖} − 1) still holds, because A″ = C([−1,1])″⊗M_4 has no abelian summand. What is lost is compactness inside A.
- Whether M_4 can be replaced by M_3 or M_2: OPEN.

**Weak-\* continuous semigroups with unbounded generator, on von Neumann algebras.**
- *No norm estimate (PROVED).* On M = ⊕_{n≥1} M_2 (ℓ^∞ sum) let S_t = ⊕ e^{tn(T−id)}, T the transposition. S_t is decomposable, normal, and point-weak-\* continuous. Every decomposition has ‖ψ_t‖ ≥ 1/4 for every t > 0. *Proof:* the n-th block tends in norm to ½(id + T) as n → ∞, whose Choi matrix has eigenvalue −½ on the antisymmetric unit vector a. For the n-th blocks, ⟨a, C(ψ)a⟩ ≤ −½ + o(1), as C(φ) ≥ 0. And |⟨a,C(ψ)a⟩| ≤ ‖C(ψ)‖_2 = ‖C(ψ)^Γ‖_2 ≤ tr C(ψ)^Γ = tr ψ(1) ≤ 2‖ψ‖. ∎ So ‖ψ_t‖ → 0 fails, and Theorem A's argument stops there. (This S_t still has L = l + k fibrewise. It is a counterexample to the estimate, not to a structure theorem.)
- *What survives (PROVED).* For orthonormal b, f in H let b_ω = (b−ωf)/√2, a_ω = (b+ωf)/√2. The corner estimate in Lemma 1 at the vector b gives, for every decomposition S = φ + ψ on B(H),
  ⟨b,ψ(1)b⟩ ≤ ⟨b,S(1−|b⟩⟨b|)b⟩ + ¼(Σ_ω ⟨b_ω,S(|a_ω⟩⟨a_ω|)b_ω⟩^{1/2})².
  So if S_t(x) → x weakly for each x, then ψ_t(1) → 0 weakly. If in addition the five matrix elements on the right are O(t) for all b, f in a dense subspace, then ⟨b,ψ_t(1)b⟩ = O(t) there. By |⟨c,ψ_t(x)b⟩|² ≤ ‖x‖²⟨c,ψ_t(1)c⟩⟨b,ψ_t(1)b⟩, a subnet of ψ_t/t converges to a form-valued coCP map on that subspace.
- *Gap (OPEN).* Under which domain conditions the form-valued k and L − k determine the semigroup (a minimal-solution theory), and whether such a dense subspace always exists. 

**Real-analytic curves.** Theorem C uses a flat function. Whether every real-analytic curve in D(M_d) has a continuous decomposition: OPEN.

## 5. Further consequences

**Theorem E (PROVED; m-positive + m-copositive).** Let dim H ≥ 2, m ≥ 2, and e^{tL} a uniformly continuous semigroup on B(H). The following are equivalent:
(i) each e^{tL}, or e^{t_jL} for some sequence t_j → 0+, is a sum of an m-positive and an m-copositive map; (ii) L = l + k with k m-copositive and l a bounded \*-map generating m-positive maps. Then ‖k‖ ≤ 5‖L‖ is possible, and the formulas of Theorem B give an analytic decomposition.

*Proof.*
- *Estimate.* The proof of (1) for a unit vector b and f ⊥ b uses only the compression of ψ to B(span{b,f}) = M_2. That compression is 2-copositive, hence coCP by Choi's theorem, and has a dilation V. So ⟨b,ψ(|b⟩⟨b|)b⟩ ≤ 4δ, and ⟨b,ψ(1)b⟩ ≤ 5δ as before.
- *Limit.* As in Theorem A, k is m-copositive. For X ≥ 0 in M_m(B(H)) = B(H^m) and Xη = 0, ⟨η,(φ_t)_m(X)η⟩ ≥ 0 gives ⟨η,l_m(X)η⟩ ≥ 0. (2)
- *(2) implies e^{tl_m} ≥ 0.* This is the known criterion for generators of positive semigroups ([6]: a bounded \*-map L generates a positive semigroup iff b†L(a†a)b ≥ 0 whenever ab = 0). For completeness, a direct proof for B(H^m). Let X ≥ 0, ‖η‖ = 1 and q = |η⟩⟨η|. For X' = (1−q)X(1−q), X'η = 0 and ‖X − X'‖ ≤ 3‖Xη‖ ≤ 3(‖X‖⟨η,Xη⟩)^{1/2}. So ⟨η,l_m(X)η⟩ ≥ −3‖l_m‖(‖X‖⟨η,Xη⟩)^{1/2}. Let x = x† with y = x − εl_m(x) ≥ 0, ε‖l_m‖ < 1, and suppose μ = min spec x < 0. For unit η with ⟨η,(x−μ)η⟩ ≤ κ,
  ⟨η,yη⟩ ≤ μ + κ + 3ε‖l_m‖(‖x−μ‖κ)^{1/2} − εμ⟨η,l_m(1)η⟩, which tends to μ(1 − ε⟨η,l_m(1)η⟩) up to o(1) as κ → 0 and is < 0. Contradiction. So (1 − εl_m)^{-1} ≥ 0 for small ε, and e^{tl_m} = lim(1 − tl_m/n)^{-n} ≥ 0.
- *(ii) ⇒ (i).* The Dyson words of Theorem B are m-positive for n even and m-copositive for n odd. ∎

For m = 1 the statement has no content.

**Proposition F (PROVED; eventually decomposable semigroups).** Decomposability for all t ≥ t_0 > 0 does not give the generator form. On M_2 let L(1) = 0 and let L act on the Bloch vector by [[−1,3],[0,−1]] ⊕ (−1). Then e^{tL} is not positive for small t > 0, but decomposable for all t ≥ 3. *Proof:* a unital Hermitian map without translation part is positive iff its Bloch matrix has norm ≤ 1, and positive maps on M_2 are decomposable (to our knowledge first in [9], see also [8]). The norm of the 2×2 block is e^{−t}‖[[1,3t],[0,1]]‖. This is ≤ e^{−t}(1+3t) < 1 for t ≥ 3, and it is > 1 for small t, since the symmetric part of the block has eigenvalue 1/2 > 0. ∎

**Proposition G (PROVED; time-dependent generators, dim H < ∞).** Let t ↦ L_t be norm continuous on [0,T], and let the propagators V_{t,s} (dV_{t,s}/dt = V_{t,s}L_t, Heisenberg picture) be decomposable for all s ≤ t. Then V_{t,s} = φ_{t,s} + ψ_{t,s} with φ CP, ψ coCP, both Lipschitz in (t,s).
*Proof.* Theorem A gives for each t the nonempty compact convex set K_t = {k coCP: ‖k‖ ≤ 5‖L_t‖, L_t − k ccp}. The graph of t ↦ K_t is closed, so the element k_t of least Hilbert-Schmidt norm is a Borel function of t (K_t is upper semicontinuous with compact values, so its minimal norm is lower semicontinuous, and the minimiser is unique). Let V^± solve the equation with l_t ± k_t, l_t = L_t − k_t. Then V^+ = V, and ½(V^+ ± V^−) are the even and odd parts of the Dyson series. The coefficients are bounded and Borel, so the solutions are Lipschitz. ∎

## 6. What is taken from elsewhere

- Structure of ccp maps, and e^{tl} CP for ccp l: [4] and, for general von Neumann algebras, [5]. The explicit form of L uses this as in [1].
- The even/odd splitting: [1], Lemma 2, for e^{tk} alone. Theorem B extends it.
- The converse direction (iv) ⇒ (i) of the structure theorem: [1], [2]. For matrices it is also in [7], Theorem 6.
- Closed cones of normal maps between algebras B(H), among them the decomposable ones, are studied in [10] (only the abstract was read); for B(H) the closedness of D(M) in Section 4 may be contained there.
- The criterion for generators of positive semigroups in Theorem E: [6].
- Compactness of bounded sets of maps in the point-weak-\* topology is standard. On M_d, d ≥ 2, a bound ψ_t = O(t) without explicit constant also follows from compactness, since a coCP ψ with δ(ψ) = 0 is a multiple of id and hence 0; for B(H) one compresses to M_2.

## 7. Numerical support (sim/check_decomp.py, a few seconds)

- Lemma 1 on M_2: 3000 random coCP maps, largest ‖ψ(1)‖/δ = 4.04; the extremal example gives 5.0000.
- Sharpness: ‖ψ_t‖/(t‖L‖) = 4.9982 at t = 10^{-4} (bound 5), and 2.4989 in the unital case (bound 5/2); Choi matrices nonnegative.
- Theorem D: for x = ±1, ±0.5, ±0.2, 0 and t = 0.1, 1 the CP part of the explicit decomposition has a strictly positive Choi matrix (smallest eigenvalue 6.8·10^{-8} at x = −0.2, t = 0.1), which confirms Step 2 at these points.
- Proposition F: Bloch norms 1.025 (t = 0.05), 1.215 (t = 1), 0.834 (t = 2), 0.454 (t = 3).

## References

- [1] Decomposable semigroups on C\*-algebras and D-divisible dynamical maps. J. Phys. A: Math. Theor. 59, 295205 (2026), doi 10.1088/1751-8121/ae785b.
- [2] D-divisible quantum evolution families. J. Phys. A: Math. Theor. 56, 485202 (2023), doi 10.1088/1751-8121/ad07c8.
- [3] On the general form of the dynamical transformation of density matrices. Theor. Math. Phys. 27, 406 (1976).
- [4] On the generators of quantum dynamical semigroups. Commun. Math. Phys. 48, 119 (1976).
- [5] Cohomology of operator algebras and quantum dynamical semigroups. J. London Math. Soc. 20, 358 (1979).
- [6] The generators of positive semigroups. J. Funct. Anal. 32, 207 (1979).
- [7] Quantum dynamical semigroups and non-decomposable positive maps. Phys. Lett. A 326, 187 (2004), arXiv quant-ph/0401146.
- [8] Positive maps of low dimensional matrix algebras. Rep. Math. Phys. 10, 165 (1976).
- [9] Positive linear maps of operator algebras. Acta Math. 110, 233 (1963).
- [10] Finite-corner reconstruction and separation for cones of normal maps. Preprint (2026), arXiv 2609.04889.
