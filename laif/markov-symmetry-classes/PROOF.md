# Symmetry classes of classical Markov generators: examples in all fifteen classes

Ten classes occur with strictly positive rates; the five with antisymmetric R+ occur only as chains with at least two closed groups of states.
Numbers in square brackets refer to the list at the end. Labels: PROVED (written proof here), PROVED, computer-assisted (exact arithmetic is part of the proof), OPEN.
Exact checks: `sim/check.py`; one exact generator with its symmetry matrices per class: `sim/generators.json`.

## 0. The question of [1]
L is a real n x n matrix, L_ij >= 0 for i != j, zero column sums; e = (1,...,1)^T; A = L' = L - (tr L/n) 1. A closed group is a set of states that the process cannot leave and in which every state can be reached from every other; states in no closed group are transient. The zero column sums give **e^T A = c e^T with c = -tr L/n**, the mean escape rate; c > 0 for L != 0, assumed from now on.

Symmetries ([1], eqs. 7 to 14): S A S^-1 = -A, R+ A^T R+^-1 = A, R- A^T R-^-1 = -A, "where S and R± are invertible real matrices only constrained by" S^2 = eta_S, R+ R+^-T = eta_+, R- R-^-T = eta_-, R+ R-^-T = eps R- R+^-T, all signs ±1. None, one, or all three are present; with three, S = R+ R-^-T and eta_S = eps eta_+ eta_-.

On commuting matrices [1] says two different things.
- Without restriction (its eq. 5 and p. 4): "If no further commuting symmetries exist, we call such a block an irreducible block." Its derivation of the sign rules and of the uniqueness of each symmetry uses this: every real matrix commuting with L, such as S^2 or a product of two symmetries, is taken to be a multiple of 1.
- With "unitary" (p. 4, p. 7): "the classification we develop below is strictly valid only in the cases where no commuting unitary symmetries exist"; "By irreducible we again mean that no additional unitary symmetries exist."
- It then proceeds "assuming that either L has no commuting symmetries or, if it has, that we restrict attention to the steady-state block" (p. 4). We do not use this restriction.

Taken without restriction, no generator with n >= 2 qualifies, since L commutes with itself. Taken with "unitary", the derivation of the sign rules does not go through, since S^2 or a product of symmetries need not be unitary: S and R± are only real and invertible ("there is, a priori, no reason to constrain the symmetries to be unitary or antiunitary"). This is why one matrix can carry several labels (Section 1). We use the unitary condition as condition (U) and add a condition (F) on families. (F) is our definition, not that of [1].

The class names are the usual labels of random-matrix theory; here they only stand for a triple of signs.
Signs (eta_+, eta_-, eta_S), 0 = absent: AI (0,0,0); AI± (0,0,±); BDI† (+,0,0); DIII† (-,0,0); **BDI (0,+,0)**; CI (0,-,0); BDI++ (+,+,+); CI+- (+,-,+); **BDI+- (-,+,+)**; CI++ (-,-,+); **BDI-+ (+,+,-)**; CI-- (+,-,-); **BDI-- (-,+,-)**; CI-+ (-,-,-).

Open problem ([1], Section 6): "we leave proving no-go theorems for these classes or explicitly building examples in them as an open problem", for the four classes in bold.

## 1. Two readings
**(U) Condition of [1] on one generator.** L is Markov, the relations hold with real invertible matrices of the stated signs, and every complex unitary matrix commuting with L is scalar. Since L is real, a unitary commuting with L also commutes with L^T; so (U) follows if the commutant of {L, L^T} has dimension one (commutant = all matrices that commute with the given ones).

**(F) Condition on the family (our definition).** A datum Sigma is a set of fixed matrices S, R+, R- (none, one or all three). M(Sigma) is the set of ALL Markov generators with these symmetries. Sigma is **faithful** if no real invertible matrix, normalised as above, is a common symmetry of all of M(Sigma) with a type absent from Sigma or with the other sign.

**Why (F) is needed: a clarification that makes the class a property of the family (PROVED).** "Datum" and "faithful" are our words. Under (U) alone one matrix can carry several labels.
1. *Two states, rates 1 and 2*: L = [[-1,2],[1,-2]], c = 3/2. The right null vector pi = (2/3,1/3) and the left one e are neither orthogonal nor parallel, and the eigenvalues are distinct, so only scalar unitaries commute. Let V = [pi, q] with q = (1,-1); A = V diag(c,-c) V^-1. For g, s in {1,-1} take R+ = V diag(1,g) V^T, R- = V [[0,1],[s,0]] V^T, S = R+ R-^-T. The four choices are complete, correctly normalised triples of BDI++, BDI-+, CI+- and CI--; R- alone gives BDI (s = 1) and CI (s = -1).
2. *A public six-state matrix.* Two repositories with machine-checked proofs, dated 16 December 2026 ([2] for BDI+-, [3] for BDI--), state the existence of a generator with (U). Both use the same matrix, with the same R+ and different R-, S. It satisfies (U) and the stated relations, so it answers the literal question for these two classes; that is not our result. It admits R+ and R- of both signs (exact computation, sim/check.py). It satisfies A^3 = 4A and its commutant has dimension 12.
3. In general every real square matrix A satisfies R A^T R^-1 = A with a real symmetric invertible R [4]. So (R+, sign +) is present for every single generator.

[1] argues with families in the same way: its Section 3 gives parametric families for fixed S, R±, and its Section 3.6 discards a family because it "induces additional symmetries". So the label belongs to (S, R+, R-), not to one generator. [1] adds: "We do not consider the existence of more than one symmetry of each type". (F) does allow several common symmetries of one type, all of the same sign: if R+ is fixed, the part V0 of Section 3.2 forced by probability conservation is the same for the whole family, the projector onto it commutes with every member, and a scalar commutant is impossible for the family. What is proved in addition (not part of the definition) is that the commutant is scalar on the decaying modes left after the part forced by probability conservation.

## 2. Main theorem
**Theorem 1 (PROVED).** Each of the fifteen classes occurs: for each n in the table there is a datum on R^n that satisfies (F), and generic members of an explicit linear family of generators in M(Sigma) satisfy (U).
- Ten classes (R+ absent or symmetric): all rates can be taken strictly positive, so the chain is ergodic.
- Five classes (R+ antisymmetric: DIII†, BDI+-, CI++, BDI--, CI-+): two closed groups linked by transient states. By Corollary 2' this cannot be avoided.

| class | n | class | n |
|---|---|---|---|
| AI | n >= 3 | BDI++ | n >= 5 |
| AI+ | n >= 4 | CI+- | even n >= 4 |
| AI- | even n >= 6 | CI-- | even n >= 4 |
| BDI† | n >= 3 | CI++ | even n >= 8 |
| DIII† | **exactly even n >= 6** | CI-+ | n in 4Z, n >= 8 |
| CI | even n >= 4 | **BDI-+** | **exactly even n >= 6** |
| **BDI** | **exactly n >= 3** | **BDI+-**, **BDI--** | **exactly even n >= 10** |

"Exactly": for other n no datum of the class satisfies (F), with or without (U). For the other ten classes smaller n were not examined (OPEN).
"Generic": outside a proper algebraic subset of the linear family.

**The four classes left open in [1], under each reading.**
| | (U) only | (F), and (F) with (U) |
|---|---|---|
| BDI | occurs at n = 2 (Section 1) | exactly n >= 3 |
| BDI-+ | occurs at n = 2 (Section 1) | exactly even n >= 6 |
| BDI+- | occurs at n = 6 [2] | exactly even n >= 10 |
| BDI-- | occurs at n = 6 [3] | exactly even n >= 10 |

The sizes 3, 6, 10, 10 are statements about families, not about the wording of [1].

## 3. Proof of Theorem 1

### 3.1 Constraints from e
**Lemma 2 (PROVED).** Let L be in M(Sigma).
(a) R- present: q = R- e satisfies Aq = -cq and **e^T R- e = 0**. A symmetric R- is therefore indefinite.
(b) R+ present: p = R+ e satisfies Lp = 0.
(c) R+ antisymmetric: p != 0, e^T p = 0, and L has at least two closed groups of states.
*Proof.* (a) A R- e = -R- A^T e = -c R- e; then c e^T R- e = e^T A R- e = -c e^T R- e. (b) A R+ e = R+ A^T e = c R+ e. (c) e^T R+ e = 0 by antisymmetry, p != 0 by invertibility; the positive and negative parts of a stationary vector are stationary, here both non-zero with disjoint supports. QED

**Corollary 2' (PROVED).** The five classes with antisymmetric R+ never have a unique stationary state. A generator in one of them that satisfies (U) has transient states.
*Proof.* Two closed groups carry two stationary distributions. Without transient states L is a direct sum over its closed groups, and the matrix that is 1 on one group and -1 on the others is a non-scalar unitary commuting with L. QED
[1] assumes a unique stationary state when R+ is present, "which should be the case for a generic Markov process" (its Section 5.4); under this extra assumption the corollary is a no-go theorem for the five classes, two of which (BDI+-, BDI--) are among the four left open. For DIII†, [5] notes that the antisymmetric symmetry makes the whole spectrum twofold degenerate and therefore puts the class outside ergodic systems. [1], Section 5.3, proves this twofold degeneracy for every antisymmetric R+; applied to the eigenvalue 0 it already gives at least two closed groups in all five classes (the eigenvalue 0 of a generator is always semisimple). The proof above is a direct one; [1] does not draw this conclusion.

### 3.2 Splitting and faithfulness
Write V0 for the forced part and V1 for the bulk, R^n = V0 + V1, with a basis matrix T whose columns are adapted. All data are given abstractly in these coordinates: S -> T S T^-1, R -> T R T^T. This keeps all relations and signs. d = dim V0, m = n - d.
- d = 1 (AI, BDI†): A0 = 1 on V0, -1/m on V1; R+ = 1 on V0.
- d = 2 (classes with S or R-, called chiral below, without antisymmetric R+): A0 = diag(1,-1) on V0, 0 on V1. With X = [[0,1],[1,0]], J = [[0,1],[-1,0]], Z = diag(1,-1): S = X or J for eta_S = ±1; R+ = 1 (eps = 1) or Z (eps = -1); R- = eta_- S^-1 R+; R- alone = X or J.
- d = 4 (BDI+-, CI++, BDI--, CI-+): A0 = diag(1,1,-1,-1) on V0, 0 on V1. S = X x 1 or J x 1; R+ = 1 x J (eps = 1) or Z x J (eps = -1); R- = eta_- S^-1 R+.
- DIII†: d = 2, A0 = 1 on V0, -2/m on V1; R+ = J on V0.
On V1 take orthogonal or signature matrices with the signs of the class. Sign check for triples: S R+ S^T = eps R+ and S^2 = eta_S give R- R-^-T = eps eta_+ eta_S = eta_-.
𝔅 denotes the space of real m x m matrices with the bulk datum.

**Lemma 3 (PROVED).** Let 𝔅' be a linear subspace of 𝔅 (containing 1 if d = 1 or DIII†) such that only real scalars commute with 𝔅', and for types absent from Sigma only X = 0 satisfies the relation for all of 𝔅'. Suppose all c(A0 + B), B in a subset of 𝔅' (traceless for d = 1, DIII†) that spans it and has B = 0 as limit point or member, come from Markov generators. Let m >= 2 for d = 1 and m >= 4 for DIII†. Then Sigma is faithful.
*Proof.* Relations are linear in A, so a common symmetry X holds for A0 and for every B. For d = 2, 4: A0 is invertible on V0 and 0 on V1, so X has no mixed blocks, X = X0 + X1. X1 is a symmetry of its type for 𝔅'. If the type is absent, X1 = 0 and X is singular. If present, X1 times the inverse of the given symmetry commutes with 𝔅', so X1 is a multiple of it and has its sign. For d = 1 and DIII† the eigenvalues 1 and -d/m of A0 are different and not opposite, so mixed blocks vanish and S, R- types are zero; adding multiples of 1 to B does not matter for C and R+. QED

### 3.3 The bulk families
Each line shows that the commutant is R and absent types vanish. X commutes with 𝔅 unless said otherwise. PROVED.
Fact (P): if X maps every vector (or every plane, dimension >= 3) into itself, X is scalar.
- **AI**, m >= 2, 𝔅 = M_m: commutant R. S, R- are excluded since 1 is in 𝔅. XB^T = BX for all B gives X = 0 (B = uw^T: Xw u^T = u (X^T w)^T for all u, so Xw = 0).
- **BDI†**, m >= 2: B = K G^-1, K symmetric, G = R+. K = uu^T gives Xu parallel to u. (P).
- **DIII†**, m even >= 4: B = K G^-1, K antisymmetric; images are all planes. (P).
- **AI±** (AI+ with four states: 3.4). S = diag(1_p,-1_q): B = [[0,b],[b',0]], b, b' arbitrary, max(p,q) >= 2, min >= 1. bb' and b'b span the diagonal blocks, so the algebra generated is M_m. Let YB^T = BY, blocks Y_pp etc., p >= 2. The blocks read b Y_qq = Y_pp b'^T, b' Y_pp = Y_qq b^T, b Y_qp = Y_pq b^T, b' Y_pq = Y_qp b'^T. In the first b and b' are independent, so (b' = 0) Y_qq = 0 and (b = 0) Y_pp = 0. In the third take b = uw^T: u (Y_qp^T w)^T = (Y_pq w) u^T for all u; as p >= 2 both sides vanish, so Y_qp = Y_pq = 0. R- type = S times R+ type, so also zero. S = J x 1_j, j >= 2: 𝔅 = {X x y + Z x x} generates M_2 x M_j. If YB^T = BY, then BB'Y = B Y B'^T = Y B^T B'^T = Y (B'B)^T. With B = X x y, B' = X x 1: (1 x y)Y = Y(1 x y^T) for all y in M_j, so every j x j block of Y vanishes as in AI (j >= 2). R- type = S times R+ type, also zero.
- **BDI, CI**: 𝔅 is the Lie algebra so(G) with m >= 3, or sp(m) with m >= 2 even; the defining representation is absolutely irreducible, so the commutant is R. If X anticommutes with 𝔅 it commutes with all commutators, which span 𝔅; so XB = 0 for all B and X = 0. R+ type = (S type) times R-, so zero. (BDI with smaller m: 3.5.)
- Three symmetries: only the commutant is needed.
  - **BDI++, CI++**: S = diag(1_p,-1_q), R+ = G1 + G2 (symmetric, p+q >= 3; or antisymmetric, p, q even >= 2). B = [[0,b],[c(b),0]], b arbitrary, c(b) = G2 b^T G1^-1. Say p >= 2 (else exchange). X = [[x,g],[h,y]]: xb = by for all b gives x = y = scalar. g c(b) = b h: for b = uw^T, c(b) = (G2 w)(G1^-T u)^T up to sign; if g G2 w != 0 it would be parallel to every u, impossible; so g = 0, then h = 0.
  - **CI+-, BDI+-**: R+ = [[0,1],[±1,0]], b and c independent symmetric j x j (j >= 1), or independent antisymmetric (j >= 3). Off-diagonal blocks: gc = bh for independent b, c; c = 0 gives h = 0, b = 0 gives g = 0 (images span). Diagonal blocks: xb = by, with (P), gives x = y scalar (images are all lines, respectively all planes).
  - **BDI-+, CI--, BDI--, CI-+**: S is a complex structure, R^m = C^j, B = M K with K complex conjugation and M in, respectively: Hermitian matrices (j >= 2); complex symmetric times signature (j >= 1); complex antisymmetric times signature (j >= 3); quaternionic-type {M : conj(M) = J^-1 M^T J} (j even >= 2). In the second and third case iB is also in 𝔅, so X commutes with S on the images, which span: X is complex linear, preserves all images (lines or planes), so it is a complex number z, and zB = Bz forces z real. In the first case 𝔅 contains K; products of two members contain Herm, products of Herm contain i·Herm; so the algebra is M_2j(R). In the fourth case write M in 2 x 2 blocks M_ab, a, b = 1..j/2; the condition is conj(M_ab) = J^-1 M_ba^T J. One diagonal block: M_aa lies in the real span of 1, iZ, iE12, iE21; it contains 1 (so K is in the algebra), and iE12·iE21 = -E11, then iE11, iE12·E22 = iE12, E12 = -(iE11)(iE12) and so on: the family with only M_aa non-zero generates all real-linear maps of block a, extended by zero. So X commutes with the block projections and is a real scalar x_a on each block. The member with M_12 = 1, M_21 = J^-1 1 J = 1 maps block 2 onto block 1, so x_1 = x_2, and likewise for all pairs. QED

`sim/check.py` confirms the commutant dimension 1, the present types 1 and the absent types 0 exactly at the smallest m of each row (BDI at m = 3, DIII† with the subfamily of 3.6); larger m rest on the proof.

### 3.4 Ten ergodic classes: positivity and condition (U)
**Start.** Orthonormal basis o = e/sqrt(n), v = (sqrt((n-1)/n), -1/sqrt(n(n-1)), ...), bulk = the rest. For d = 2: A0 = oo^T - vv^T has off-diagonal entries 2/n (state 1 with the others) and (n-2)/(n(n-1)); for d = 1: A0 = oo^T - (1-oo^T)/(n-1), off-diagonal 1/(n-1). Strictly positive for n >= 3. So L0 = A0 + B - 1 is a Markov generator with strictly positive rates for all small B in 𝔅 (traceless if d = 1), and e^T A = e^T.
At this stage L0 e = 0, so the unitary 1 - 2oo^T commutes with L0: (U) fails. This is repaired as follows.

**Lemma 4 (PROVED).** Let z be a real vector with e^T z = 0 and T = 1 + z e^T/n, T^-1 = 1 - z e^T/n. Then e^T T = e^T and
**L = T L0 T^-1 = L0 - (L0 z) e^T/n**, that is L_ij = (L0)_ij - (L0 z)_i/n.
Column sums stay zero; for small z all rates stay positive. The symmetries become T S T^-1, T R± T^T with the same signs, and faithfulness is unchanged. If L0 has n distinct eigenvalues, then for all z outside finitely many proper subspaces of e^perp only scalar unitaries commute with L.
*Proof.* e^T L0 = 0 gives T L0 = L0 + z(e^T L0)/n = L0, hence the formula. e^T T = e^T gives column sums zero. Conjugation maps the open cone of generators found above to generators with the new datum (z fixed, B small), and maps common symmetries to common symmetries of the same type and sign. For (U): the right eigenvectors of L0 are e/n (eigenvalue 0) and r_2, ..., r_n in the complexified e^perp. Those of L are pi = (e+z)/n and T r_k = r_k. A unitary U commuting with L maps each one-dimensional eigenspace to itself: U pi = mu pi, U r_k = mu_k r_k. Eigenvectors of a unitary matrix with different eigenvalues are orthogonal, and pi^T r_k = z^T r_k/n != 0 for z outside the proper subspaces {z real, z^T r_k = 0}. So mu_k = mu for all k; the eigenvectors span, U = mu. QED

**Distinct eigenvalues.** A0 + B has the eigenvalues of A0 on V0 and those of B on V1. In each class 𝔅 contains arbitrarily small B with m distinct eigenvalues, different from those of A0: AI, BDI† diagonal matrices (shifted to the right trace); CI diag(a,-a); BDI rotations or boosts in coordinate pairs, plus one 0 if m is odd; AI+ and BDI++ with |p-q| <= 1 (allowed for every m >= 3): "diagonal" b, b' with eigenvalues ±sqrt(b_i b_i') and at most one 0; AI-: X x diag(y); CI+-: diagonal b, c; BDI-+ and CI--: M = diag(z_i), eigenvalues ±z_i. The set of members with a commutant of {L, L^T} larger than scalar is algebraic; one member outside it makes it proper. QED for the ten classes, with BDI from n = 3 by 3.5 and AI+ at n = 4 by the next lemma.

**Lemma 5 (PROVED): AI+ with four states.** S = diag(1,1,-1,-1). The generators with this symmetry have A = [[0,a],[b,0]], a and b non-negative 2 x 2 matrices with all column sums c. The datum is faithful. After a change of basis the class also occurs at n = 4 with strictly positive rates and (U).
*Proof.* The linear family contains, at c = 0, all a = h x^T and b = h w^T with h = (1,-1), x and w free. Let YA^T = AY for the whole family, blocks Y_pp, Y_pq, Y_qp, Y_qq. b = 0: h x^T Y_qq = 0 for all x, so Y_qq = 0; in the same way Y_pp = 0. Further h (Y_qp^T x)^T = (Y_pq x) h^T for all x, so Y_pq and Y_qp have rank at most one and Y is singular: no R+ type; R- types are S times R+ types. If X = [[x,g],[g',y]] commutes with the family, then ag' = gb and bg = g'a with a, b independent; b = 0 gives h x^T g' = 0 and g' h x^T = 0 for all x, so g' = 0, and a = 0 gives g = 0. xa = ay for a = h w^T gives that y is scalar, yb = bx for b = h w^T that x is scalar, and xa = ay that they agree. So S is unique up to a factor.
Strictly positive rates: take the datum of 3.2 with d = 2, m = 2, bulk S = diag(1,-1), and L0 of the start of 3.4. A pair (S, e) with S^2 = 1, two eigenvalues of each sign and e^T non-zero on both eigenspaces is unique up to a change of basis, so this datum is faithful as well (its generators contain an open part of the linear family). Bulk eigenvalues ±sqrt(b b') are distinct and Lemma 4 gives (U). QED

### 3.5 BDI from three states on
**Proposition 6 (PROVED).** Let R- be symmetric invertible, n >= 3, e^T R- e = 0. The linear family F = {A : A R- = -R- A^T, e^T A in R e^T} has dimension 1 + (n-2) + (n-2)(n-3)/2; only scalars commute with it, and every X of type S or R+ is singular. If R- = (ov^T + vo^T) + G, with o = e/sqrt(n) and v, V1 as at the start of 3.4 (or the image of this under an orthogonal map that fixes e, for which the rates stay positive), G any invertible symmetric matrix on V1, the datum is faithful. Every signature with at least one + and one - arises in this way. For n = 2 no datum is faithful.
*Proof.* A preserves the form g = R-^-1 infinitesimally and fixes the isotropic line spanned by q = R- e: F is the stabiliser of an isotropic line in so(g). Choose q, a complement E of dimension n-2 orthogonal to q and q', with g(q,q') = 1. Then Aq = -cq, Ax = Dx - g(u,x) q, Aq' = cq' + u, with c real, u in E, D in so(E) free. Let X commute or anticommute (s = ±1: XA = sAX) with all A. The element c = 1, u = D = 0 is diag(-1,0,1).
s = 1: X = diag(x, sigma, y). For u: sigma u = X A q' = A X q' = y u, so sigma = y; and XAx' = -g(u,x') x q = A sigma x' = -y g(u,x') q, so x = y. Scalar.
s = -1: Xq = a q', Xq' = b q, X maps E to E by sigma. X A q' = sigma u and -A X q' = -b A q = 0 at c = 0. So sigma = 0, X singular.
R+ type is (S type) times R-, singular too. A second R- is a commutant element times R-, so the same matrix up to scale. Faithful: for the stated R-, A0 is in F and has strictly positive off-diagonal entries, so A0 + small members of F are Markov generators, and they span F. For other R- with e^T R- e = 0, F need not contain an open set of Markov generators; nothing is claimed for them.
n = 2: q is proportional to (1,-1), A has eigenvalue c on a fixed left vector and -c on a fixed right vector, F is one-dimensional, A = cA1 with A1^2 = 1, trace 0; a common S with S^2 = 1 exists. QED

Condition (U): Lemma 4 applies to every n >= 3 (for m = 1 the eigenvalues of A0 + B are 1, -1, 0).

**Smallest example (exact).** v = (2,-1,-1), w = (0,1,-1), R- = ev^T + ve^T + (3/2) ww^T,
A = c(ee^T/3 - vv^T/6) + t(we^T - vw^T). At c = 1, t = 1/12:
A = [[-1/3, 1/2, 5/6], [3/4, 1/3, 1/6], [7/12, 1/6, 0]], L = A - 1. Eigenvalues of L: 0, -1, -2. Stationary vector e/3 + w/12 - v/144. The commutant of {L, L^T} has dimension 1 (exact computation; also from Lemma 4's argument, since e/3 + w/12 - v/144 is not orthogonal to the two other eigenvectors), so (U) holds.

### 3.6 DIII† for every even n >= 6
Let r = n/2 - 1 >= 2. States: F1 with r+1 states, F2 = {f}, transient states t_1, ..., t_r.
pi1 = uniform distribution on F1, pi2 = e_f. W = zero-sum vectors on F1 with an orthogonal basis w_1, ..., w_r. For each j choose rho_j = (1-alpha_j) pi1 + alpha_j pi2 + v_j, 0 < alpha_j < 1 with alpha_1 != alpha_2, v_1 = delta(w_2 + ... + w_r), v_j = delta w_1 for j >= 2, delta small so that rho_j > 0 on F1 and f. Put f_j = e_{t_j} - rho_j. V0 = span(pi1, pi2), V1 = span(w_i, f_i).
Datum: R+ = J on V0 and, on V1 in the basis (w; f), R+ = [[0,1],[-1,0]].
Family: L = 0 on V0 and L = [[a, k],[0, a^T]] on V1, a any r x r matrix, k any antisymmetric r x r matrix.
- *Relation.* With A = L + c: [[a,k],[0,a^T]] R+ = [[-k, a],[-a^T, 0]] is antisymmetric, so A R+ = R+ A^T. e^T vanishes on w_i, f_j and is 1 on pi1, pi2, so column sums are zero. Trace of A is zero by the choice of c.
- *Rates.* Write a = -s + a', s > 0, a' and k small. On F1: L = s(pi1 1^T - 1) + small, off-diagonal rates s/(r+1) + small > 0. State f is absorbing. Column t_j: L e_{t_j} = sum_i a_ji (e_{t_i} - rho_i) + sum_i k_ij w_i + L rho_j. The rate t_j -> t_i is a'_ji, required >= 0. The part on F1 and f is s rho_j - s v_j + small = s((1-alpha_j) pi1 + alpha_j pi2) + small > 0. So the generators in the family include all small (a', k) with a'_ij >= 0 for i != j, which span all (a, k).
- *Faithful.* Lemma 3 with 𝔅' = {[[a,k],[0,a^T]]}, m = 2r >= 4. Let X = [[x,y],[y',x']] commute. k = 0: x and x' commute with all a, so they are scalars; a y = y a^T and y' a = a^T y' for all a give y = y' = 0 (r >= 2). a = 0, k != 0: xk = kx', so x = x'. Every R+ type symmetry is a commuting matrix times R+. S and R- types: excluded as in Lemma 3.
- *Condition (U).* Take the member k = 0, a = diag(-s_1, ..., -s_r), s_i > 0 distinct and close to s. The eigenspaces of L are K = span(pi1, e_f) and E_i = span(w_i, f_i). U commutes with the orthogonal projections P_K and P_i onto E_i. By construction w_i is orthogonal to K and to rho_i, hence to f_i. So P_K P_i P_K is a positive multiple of the projection onto the line of P_K f_i, that is of q_i = ((1-alpha_i)|pi1|, alpha_i) in the orthonormal basis pi1/|pi1|, e_f of K. U|K preserves the lines q_1 and q_2, which are not parallel (alpha_1 != alpha_2) and not orthogonal (positive entries), so U = mu on K. Then U = mu on P_i K, which is the line of f_i. In E_i the orthogonal vector w_i is an eigenvector too; w_i · f_j = -w_i · v_j != 0 for some j != i (j = 2 for i = 1, j = 1 for i >= 2), so its eigenvalue is mu as well. All these vectors span: U = mu. The bad set is algebraic, so generic members satisfy (U). QED
So n = 6 is settled for DIII†: it occurs under both conditions.

### 3.7 BDI+-, BDI--, CI++, CI-+ with two transient states
n = m + 4. States: F1 with m+1 states, F2 = {f}, transient t_1, t_2.
pi1 = a strictly positive, non-uniform distribution on F1, pi2 = e_f; x_k (k = 1, 2) distributions strictly positive on F1 and f, x_k = (1-alpha_k) pi1 + alpha_k pi2 + v_k with v_k zero-sum on F1, alpha_1 != alpha_2; w_k = e_{t_k} - x_k; V0 = span(pi1, pi2, w_1, w_2), V1 = zero-sum vectors on F1. A = c(A0 + B) with the datum of 3.2.
- *Rates (c = 1).* On F1: A = pi1 1^T + B, off-diagonal positive for small B. f is absorbing. A e_{t_k} = A(w_k + x_k) = -e_{t_k} + x_k + (1-alpha_k) pi1 + alpha_k pi2 + B v_k: no rate between t_1 and t_2, L_{t_k t_k} = -2, and all rates into F1 and f are positive for small B. e^T A = e^T.
- *Faithful.* Lemma 3 and 3.3: m even >= 6 for BDI+-, BDI--; even m >= 4 for CI++; m in 4Z for CI-+.
- *Condition (U).* Choose B small, diagonalisable, with all eigenspaces of dimension at most 2: BDI+-: b, c block diagonal with blocks beta_i J, gamma_i J (and one zero if j is odd), beta_i gamma_i distinct and non-zero; CI++: blocks b_i 1_2, |p-q| <= 2; BDI--: N with blocks n_i J (and one zero if j is odd), G = 1, eigenvalues ±i n_i; CI-+: M = diag(a_i 1_2), eigenvalues ±a_i. Each eigenvalue is exactly double. Let U be unitary and commute with L, hence with L^T.
 Null space of L: K = span(pi1, e_f). Null space of L^T: H = span(h1, h2), h1 = 1 on F1 and 1-alpha_k on t_k, h2 = 1 on f and alpha_k on t_k. Eigenvalue -2c of L^T: Theta = span(e_{t_1}, e_{t_2}) (a left vector vanishing on pi1, pi2 and V1 vanishes on F1 and f). Eigenvalue -2c of L: Y = span(w_1, w_2). U preserves all four, so it commutes with the projections P_K, P_Theta and P_F = 1 - P_Theta.
 P_K maps h1 to pi1/|pi1|^2 and h2 to e_f. Let psi be the inverse map K -> H; it commutes with U. In the orthonormal basis pi1/|pi1|, e_f of K: psi^T P_F psi = diag(|pi1|^2 (m+1), 1), not a multiple of 1 because pi1 is not uniform; so U|K is diagonal. psi^T P_Theta psi has off-diagonal entry |pi1| sum_k (1-alpha_k) alpha_k > 0; so U|K = mu. Hence U = mu on H = psi(K), and on Theta = P_Theta H (alpha_1 != alpha_2). P_Theta is injective on Y and P_Theta U w = U P_Theta w = mu P_Theta w, so U = mu on Y, thus on x_k = e_{t_k} - w_k and on y_k = the F1 part of x_k.
 Let E be an eigenspace of L in V1 (complexified, dimension 2). The projection P_E commutes with U, so U = mu on P_E y_1, P_E y_2. For generic y_1, y_2 these span E: the determinant is a polynomial in the real entries of y_1, y_2, not identically zero because real vectors span C^F1 and P_E is onto. The eigenspaces are finitely many. So U = mu on V1, K, Theta: everywhere. QED

Theorem 1 follows, except for the lower bounds.

### 3.8 Lower bounds
**Proposition 7 (PROVED).** For BDI-+, BDI+-, BDI--, DIII† no datum is faithful for n outside the table (BDI: Proposition 6).
*Proof.* S^2 = -1 or an antisymmetric invertible matrix forces n even. Let g(x,y) = x^T R+^-1 y; A is g-self-adjoint, so eigenspaces for different eigenvalues are g-orthogonal.

*BDI+-, BDI--.* Let p = R+ e and pi_1, pi_2 its normalised positive and negative parts, p = a(pi_1 - pi_2). E = span(pi_1, pi_2) is fixed by the datum and A = c on E. g(p, pi_1) = ± e^T pi_1 != 0, so g(pi_1, pi_2) != 0 and E is non-degenerate. A = -c on SE, which is non-degenerate because S scales g by eps, and orthogonal to E. So V0 = E + SE has dimension 4, V1 = V0^perp is invariant under A and the datum, n = 4 + m, and every member is c(1 on E, -1 on SE) + B with B in the full bulk space of the datum on V1. For m = 0, 2, 4 there is a common symmetric R+, a second sign:
on V0 take the sum of e_i e_i^T over bases of E and SE. On V1 the data have normal forms. BDI+-: the eigenspaces of S are g-isotropic and dual, m = 2j, B = [[0,b],[c,0]] with b, c antisymmetric j x j; j = 1: B = 0, take the identity; j = 2: b, c multiples of J, take [[0,J],[-J,0]], symmetric. BDI--: g(x,Sy) is a Hermitian form of some signature, B = N G K with N complex antisymmetric; j = 1: B = 0; j = 2: 𝔅 is spanned by A1 and SA1 with A1^2 = -det G = ±1, anticommuting with S. In a basis where S and A1 are orthogonal: A1^2 = +1 makes A1, SA1 symmetric, take 1; A1^2 = -1 makes them antisymmetric and gives a quaternion algebra on R^4, take S U with U an antisymmetric imaginary unit of its commutant: SU is symmetric and anticommutes with A1 and SA1. (All three j = 2 cases are also checked in sim/check.py.) So n >= 10.

*DIII†.* Same with V0 = E, m = n - 2; for m = 0, 2 antisymmetric K on R^m gives B scalar, and the identity is a symmetric R+. So n >= 6.

*BDI-+.* p = R+ e. If e^T p = 0, then E as above is two-dimensional, A = c on E and -c on SE, so for n = 4 M(Sigma) consists of multiples of one matrix A1 with A1^2 = 1 and S' with S'^2 = +1 exists; n = 2 is impossible here. If e^T p != 0, then p, Sp span a non-degenerate V0 with A = diag(c,-c). For n = 2 a swap is S'. For n = 4, V1 = C with g the real part of a multiple of xy, and B = zK, z real: a swap of the two eigenlines on V0 and on V1 gives S' with S'^2 = +1. In every case the sign of S is not determined. So n >= 6. QED

Consequence (PROVED): at n = 8, the size in Figure 1 of [1], BDI+- and BDI-- have no faithful datum. Markov generators with BDI+- or BDI-- relations do exist below n = 10. For n = 6 the argument gives B = 0 on V1, so every member has A^3 = c^2 A, as the public six-state matrix does with c = 2.

## 4. Why a random search stops
[1] minimises f = (1/n) sum_{j != k} (|L_jk| - L_jk)/2 over solutions of the linear equations with coefficient vector of norm one. Assumption: the kernel basis is orthonormal ([1] says only "a basis"), so ||L||_F = 1.

**Proposition 8 (PROVED; (b) computer-assisted).**
(a) If R- is symmetric with e^T R- e != 0, every solution has c = 0 and f >= 1/(4n). These are exactly the classes with eta_- = +1: BDI, BDI++, BDI+-, BDI-+, BDI--, the five for which [1] reports a plateau. f does not become small when R- approaches the admissible set e^T R- e = 0, which has measure zero.
(b) If R+ is antisymmetric, the R+ admitting any generator L != 0 have measure zero among antisymmetric matrices for n = 4, 6, 8, and also within the smaller set sampled by [1] for CI-+ (Table 2: R+ = W (s_1 Y x 1 + ...) W^T, W orthogonal, equal pairs of singular values) for n = 4, 8. So f = 0 is met with probability zero. DIII†, CI++, CI-+ are the three classes for which [1] reports f -> 0 without reaching 0.
*Proof.* (a) c = 0 by the proof of Lemma 2(a), which uses only linear equations. Then tr L = 0 and off-diagonal entries sum to 0; let N be the sum of the negative parts, half of their l1 norm. Diagonal entries are minus off-diagonal column sums, so 1 = `||L||_F <= ||L||_1 <= 4N` and f = N/n.
(b) Let p = R+ e have no zero entry and `h = R+^-1 p_+`. L R+ = R+ L^T gives L^T h = 0. |p| is a positive stationary vector, so all states are recurrent and h is constant on each closed group; if the entries of h are distinct, every group is a single state and L = 0. For a fixed set of positive entries of p, h_i - h_j is a rational function of R+, and an analytic function (after clearing denominators) of (W, s). The exact computation in sim/check.py gives, for each n stated and each number of positive entries, an exact R+ with all differences and all p_i non-zero, in the full set and in the CI-+ set. Zero sets of non-zero analytic functions have measure zero. The orthogonal group has two components: exchanging two states with the same sign of p_i maps a witness in one component to one in the other (n >= 3), so both are covered. For DIII† and CI++ the sampled set is all antisymmetric matrices. QED
Not proved: that f tends to 0 along the algorithm of [1] for these three classes (OPEN); other even n in (b) (OPEN).

## 5. The families of [1]
**Proposition 9 (PROVED).** With the S, R± of [1], Section 3 (2N states; 4N for BDI++), condition (F) returns the label of [1]: AI for n >= 3; AI+, BDI†, CI+-, BDI++ for N >= 2.
*Proof.* The uniform matrix on all entries not forced to vanish is a member (trace adjusted for BDI†), so M(Sigma) spans the full linear family, which contains c A0 + 𝔅(V1) for V1 = ker(e^T, e^T S) or V0^perp. The bulk datum has p = q = N-1 (AI+), signature (N, N-1) (BDI†), j = N-1 (CI+-), p = q = 2N-1 (BDI++). Lemma 3 and 3.3 apply; AI+ with N = 2 is Lemma 5. QED
Boundary case: BDI++ with N = 1 (four states) also admits an antisymmetric R-.
Remark (PROVED). In the families of [1] for BDI†, CI+- and BDI++ one has R+ e = e, so Le = 0 and the unitary 1 - 2ee^T/n commutes with every member. Lemma 4 removes this at no cost. In the same way the printed eight-state examples of [1] for CI++ and CI-+ have one state decoupled from the rest, to the printed precision, as Corollary 2' leads one to expect.

## 6. What a physicist can use
**Theorem 10 (PROVED): two independent two-state units are a natural BDI family.** Four states, R- = J x J (symmetric, e^T R- e = 0). The Markov generators with this symmetry are exactly L = L1 x 1 + 1 x L2 with two-state generators L1, L2 (four free rates). The datum is faithful, and for generic rates (U) holds.
*Proof.* For traceless 2 x 2 matrices M J = -J M^T. So M1 x 1 + 1 x M2 has the symmetry; these form a six-dimensional space, and so does {K R-^-1 : K antisymmetric}. Hence they are equal, and non-negativity means non-negative rates. The four rates span F of Proposition 6 (dimension 4). (U): let s1 != s2 be the rate sums. The eigenvalues 0, -s1, -s2, -(s1+s2) are distinct, with right eigenvectors pi x pi', h x pi', pi x h, h x h, h = (1,-1). The scalar products of pi x pi' with the others are products of |pi|^2, |pi'|^2, pi·h, pi'·h and are non-zero if in neither unit the two rates are equal. As in Lemma 4 a commuting unitary is scalar. QED
Generic is needed: for two equal units the exchange, and for a unit with equal rates its flip, are commuting unitaries. L1 x 1 always commutes with L but is in general not unitary. The smallest BDI family is the three-state one of 3.5; this one has a direct reading (two independent ion-channel gates, two uncoupled spins with unequal flip rates). N independent units have R- = J^(x N) of sign (-1)^N.

**Proposition 11 (PROVED): spectrum.** Let L have an S or R- symmetry.
1. (Known: [1], Section 5.2.) The eigenvalues are symmetric about -c: a mode with rate Delta has a partner with rate 2c - Delta.
2. -2c is always an eigenvalue and Re lambda lies in [-2c, 0]: the fastest relaxation rate is exactly twice the mean escape rate, with right eigenvector R- e when R- exists.
3. e^{ct} sum_i P_ii(t) is even in t (P_ii = return probabilities); equivalently tr (L + c)^k = 0 for all odd k, a test on the rates without diagonalisation.
*Proof.* A is similar to -A; 0 is an eigenvalue of L and Re lambda <= 0; tr e^{At} = tr e^{-At}. QED
Two units, s_i = sum of the two rates: eigenvalues 0, -s1, -s2, -(s1+s2), c = (s1+s2)/2, e^{ct} sum P_ii = 4 cosh(s1 t/2) cosh(s2 t/2).

**Proposition 12 (PROVED): correlation functions with R-** (the R- counterpart of Section 5.6 of [1], which treats S). For C_ab(t) = e^{ct} a^T e^{Lt} R- b one has C_ab(-t) = eta_- C_ba(t). For eta_- = +1, C_aa is even, so a^T e^{Lt} R- a starts to change at relative rate exactly c (if its initial value is not 0). For eta_- = -1, C_aa is odd.
*Proof.* e^{At} R- = R- e^{-A^T t}; transpose. QED

**Proposition 13 (PROVED): Kramers pairs in an ergodic chain.** An antisymmetric R+ forces two closed groups for the whole chain. But the chain on m+1 states with A = pi1 1^T + B (chiral classes) or L = s(pi1 1^T - 1) + B (DIII†), B small in 𝔅, is ergodic with positive rates, and every decaying mode is at least doubly degenerate. Smallest sizes from this construction: 5 states (DIII†, CI++, CI-+), 7 (BDI+-, BDI--).

## 7. Open
- Smallest n for the ten classes without "exactly".
- Smallest n under (U) alone (for BDI+- and BDI--: at most 6).
- Proposition 8(b) for general even n; whether the search of [1] converges to f = 0 for DIII†, CI++, CI-+.
- Natural physical models for BDI-+ and for the five classes with antisymmetric R+; our examples for them are existence examples.

## References
- [1] Symmetry classes of classical stochastic processes. J. Stat. Phys. 192, 41 (2025), doi 10.1007/s10955-025-03423-y. arXiv 2406.17955.
- [2] Markov realization of the BDI plus minus symmetry class. Machine-checked proof, 16 December 2026, github.com/lean4human/L4H-20261211-182734-F429-MarkovRealizationOfTheBdiPlusMinusSymmetryClass.
- [3] Markov generator for the double minus BDI class. Machine-checked proof, 16 December 2026, github.com/lean4human/L4H-20261211-182803-6C7B-MarkovGeneratorForTheDoubleMinusBdiClass.
- [4] On the similarity transformation between a matrix and its transpose. Pacific J. Math. 9, 893 (1959).
- [5] Classification of topological phases of matter in stochastic systems. Preprint (2026). arXiv 2609.38171.
- [6] The many faces of random Markov generators. Preprint (2026). arXiv 2612.42745.
