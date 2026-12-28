# Gradient flow with few singular layers

## 1. Statements

Let $n\ge1$, $N\ge3$ and let $M$ be an invertible real $n\times n$ matrix. No separation of singular values is assumed. The variable $W=(W_1,\ldots,W_N)$ consists of real $n\times n$ matrices. Use the Frobenius inner product $\langle A,B\rangle=\operatorname{tr}(A^T B)$ and its sum on tuples, with norm $|\cdot|$. Write $\|\cdot\|$ for operator norm. We study
$$
 F(W)=W_N\cdots W_1,\qquad L(W)=\tfrac12|F(W)-M|^2,\qquad
 W'(t)=-\nabla L(W(t)).
$$
A start is $W(0)$ and nullity means Lebesgue measure zero in the space of starts. Every trajectory has a limit $q$ by [3, Theorem 1]. Call it bad if $F(q)\ne M$, equivalently if it is not a global minimizer, since $M$ is attainable. All ranks below are evaluated at $q$. Put $r=\operatorname{rank}F(q)$, $m=n-r$, $r_i=\operatorname{rank}W_i(q)$, where $W_i(q)$ denotes layer $i$ of $q$, and $p=\#\{i:r_i<n\}$.

We write $D^k$ for the $k$-th differential and identify symmetric bilinear forms with self-adjoint matrices in the indicated Euclidean coordinates. A radical of a cubic is the kernel of its polarized trilinear form in one argument. Unless a different splitting is specified, projections are orthogonal. Constants in estimates are local, and $C$ in inequalities may increase from line to line except where fixed in a hypothesis. The notation $a\asymp b$ for positive quantities means that their ratio stays between two positive constants, and $a\sim b$ means that the ratio tends to one. All trajectory asymptotics are as $t\to\infty$. Some letters are reused with a local meaning: $J$ is a matrix in Section 2, an identification in Section 7, a block of $Y_5$ in 8.1 and a Jacobian in 8.3; $D$ is a symmetric matrix in Section 2 and a residence quantity or Riesz vector in Section 8; $S$ is a Schur complement in Section 3, a maximum of two lengths in Section 7 and a slope matrix in 8.3; $\mathcal S$ is the slice of Section 6. The meaning is fixed in each place where the letter is introduced.

**Theorem A.** The starts with a bad limit and $p\le4$ are null.

**Theorem B.** The starts with a bad limit satisfying the following two-cut condition are null. Define the compressed arrows by the quotient construction of Section 3, using the zero retained spaces when $r=0$. There is one $m\times m$ arrow per singular layer, of rank $r_j-r$ at the corresponding index $j$. For $p<3$ use Theorem A directly. For $p\ge3$ let $c$ be the first positive degree with nonzero coefficient polynomial in
$$
 \Phi(Q+\xi)=\operatorname{tr}((Q_p+\xi_p)\cdots(Q_1+\xi_1)).
$$
The test requires $c\ge2$ and a deletion of two distinct slots for which one open arc has length $p-c$ and nonzero ordered product and the other consists of $c-2$ zero matrices. The empty product is the identity. After the preliminary exclusions in Section 3 one automatically has $c\ge3$, and the quotient arrows agree up to vertex changes with the residual chart arrows. Section 5 gives sufficient rank and product tests.

**Theorem C (comparison and application).** The two-trajectory assertion is stated with its quantitative hypotheses in Section 2. Its network consequence can be used as follows. For starts outside a null set, if the limit is bad and $p=5$, then
$$
 1\le r\le n-2,\qquad Q_{i+1}Q_i=0\quad(i\bmod 5),\qquad c=3.
$$
Here and below cyclic subscripts are read in the direction in which the matrices act. For a test using only physical coordinates, take
$$
 E=\ker D^2L(q),\qquad
 X=\{v\in E:D^3L(q)[v,E,E]=0\},\qquad
 y_{\rm phys}(t)=\operatorname{proj}_{E\cap X^\perp}(W(t)-q).
$$
The tensor equation means vanishing for every pair of arguments in $E$. Set $s(t)=|W(t)-q|$. Then
$$
 \left(\frac{s^2}{s^2+|y|},\frac{y}{s^2+|y|}\right)                 \tag{1}
$$
**does not converge**, with $y=y_{\rm phys}$ or with the corrected cubic coordinate of Section 7. We include stationary starts in the exceptional set, so $s>0$. Equivalently, $y/s^2$ has no finite limit and cannot diverge in norm with a limiting direction. For $p\ge5$ the same conclusion holds outside a null set if the bad limit has a nonzero product of $p-4$ consecutive compressed arrows. Under this arc hypothesis the starts with $c=4$ are themselves null. Indeed the cubic then vanishes, $X=E$, the corrected $y$ space is zero-dimensional and (1) is identically $(1,0)$. We make no general $c=4$ assertion for longer cycles without the arc hypothesis.

**Additional rank conclusion.** At $N=5$ assume the $r$-th largest singular value of $M$ strictly exceeds the next one ($1\le r<n$). The starts with a bad limit of product rank $r$ satisfying
$$
 r_1=r_5=r,\qquad \max(r_2,r_4)\ge n-1
$$
are null. Under the same gap condition this also holds for $r_1=r_3=r_5=r$ without a bound on $r_2,r_4$. Section 8 proves both assertions.

In particular for $N\le4$ almost every start converges to a global minimizer. At $N=5$ any remaining bad limit has all five layers singular. Further rank constraints are given in Sections 5 and 8. No general exclusion of all bad limits at depth five is asserted.

## 2. Comparing two trajectories

In this section consider any analytic Euclidean gradient flow in local analytic coordinates $(b,u)$ with potential
$$
 L_0+\tfrac12|b|^2+f(u).
$$
The fast variable $b$ may have dimension zero. The base is a subset of $\{(0,u):Df(u)=D^2f(u)=0\}$. If $\phi$ is the coordinate map from physical space, put $G=D\phi\,D\phi^T$ evaluated at the inverse image. The coordinate field is the negative coordinate gradient multiplied by $G$. Set
$$
 \Gamma(u)=(G_{ub}G_{bb}^{-1})(0,u),\quad w=u-\Gamma(u)b,\quad
 H(w)=(G_{uu}-G_{ub}G_{bb}^{-1}G_{bu})(0,w).
$$
The change has triangular differential with identity diagonal at $b=0$, so is locally invertible. The Schur complement $H$ is positive definite, by minimizing the positive quadratic form of $G$ over its first argument.

**Theorem C, comparison statement.** Fix a base point $(0,w_0)$, write $H_0=H(w_0)$, and choose a symmetric matrix $D$ such that $J=H_0^{1/2}DH_0^{1/2}$ has least eigenvalue $-\mu<0$. Let $\Pi$ project orthogonally onto that eigenspace. For each fixed $C\ge1$ there are $a,\delta,\epsilon>0$ with the following property.

Take any family of solutions on a common interval $[T,\infty)$ staying in $|b|+|w-w_0|<\delta$ and converging to base points $(0,w_*)$. For each pair use differences first minus second and set
$$
 h=H_0^{-1/2}\Delta w,\qquad l=\Delta b,\qquad
 P=|\Pi h|,\qquad Z=|(I-\Pi)h|.
$$
Require that $h_\infty=H_0^{-1/2}\Delta w_*$ be zero or satisfy $|\Pi h_\infty|<|(I-\Pi)h_\infty|$. It suffices that $D\Delta w_*=0$, since then $Jh_\infty=0$.

At each time when $P>0,\ Z\le P,\ |l|\le aP$, require that there exist a number $\rho>0$, allowed to depend on the pair and time, such that
$$
 \|\overline{D^2 f}-\rho D\|\le\epsilon\rho,\qquad
 \overline{\|D^2 f\|}\le C\rho,\qquad
 \overline{|Df|+|b|}\le\epsilon\rho.                              \tag{2}
$$
Bars integrate over the straight chord in $(b,w)$ with affine parameter from zero to one. The derivatives of $f$ are evaluated at the chord's $w$ coordinate, that is, on $b=0$.

Then the points at time $T$ lie on a Lipschitz graph over a subset of a space of codimension $\operatorname{rank}\Pi$. Their starts are null.

**Proof.** Denote the field in $(b,w)$ by $(\mathcal F,\mathcal Q)$ and the transformed potential and matrix by $\widetilde L,\widetilde G$. At $b=0$ the lower row of the coordinate differential is $(-\Gamma,I)$, so $\widetilde G_{wb}=G_{ub}-\Gamma G_{bb}=0$, $\widetilde G_{ww}=H$. There $u_w=I$, $u_b=\Gamma$, hence the two partial gradients are $\Gamma^T\nabla f$ and $\nabla f$. Thus
$$
 \mathcal F(0,w)=-G_{bb}\Gamma^T\nabla f,\qquad
 \mathcal Q(0,w)=-H(w)\nabla f(w).
$$
Fix a convex box about $(0,w_0)$ whose closure is in the domain of the analytic inverse chart and contains the projection $(0,w)$ of each of its points. The transformed field is analytic on a neighbourhood of this closure, so its derivatives through order two are bounded there independently of subsequent shrinking. At $b=0$ differentiate the two displayed identities in $w$. For $\mathcal Q_b$ the differentiated coefficients multiply partial gradients of size $O(|Df|)$. The pure fast Hessian is multiplied by $\widetilde G_{wb}=0$, and the remaining mixed derivative is the transpose of the $w$ derivative of $\Gamma^T\nabla f$, of size $O(|Df|+\|D^2f\|)$. Integrating the second derivatives of the field along the fast segment from $(0,w)$ to $(b,w)$ now gives
$$
 \begin{split}
 \mathcal Q_w&=-H(w)D^2f(w)+O(|Df(w)|+|b|),\\
 \|\mathcal F_w\|+\|\mathcal Q_b\|&\le C_0(\|D^2 f(w)\|+|Df(w)|+|b|).
 \end{split}                                                     \tag{3}
$$
At the centre the transformed Hessian is $\operatorname{diag}(I,0)$ by criticality and the unchanged first coordinate. Thus $\mathcal F_b=-G_{bb}$ there. Its symmetric part is bounded above by $-\kappa I$ for some $\kappa>0$ on a small box.

Integrate the field derivatives along the chord. For example $h'=H_0^{-1/2}(\overline{\mathcal Q_w}H_0^{1/2}h+\overline{\mathcal Q_b}l)$. Replacing $H(w)$ by $H_0$ costs at most a constant times $\delta\overline{\|D^2 f\|}$. Consequently (2) implies
$$
 |h'+\rho Jh|\le\rho(\gamma |h|+C_1|l|),\qquad
 (|l|)'\le-\kappa|l|+C_1\rho|h|\quad(l\ne0),
 \qquad \gamma\le C_1(\epsilon+\delta).                             \tag{4}
$$
Here $C_1\ge1$ can be fixed using the original box and $C$ for $\epsilon\le1$. Also $(\|D\|-\epsilon)\rho\le\|\overline{D^2 f}\|=O(\delta)$ since $D^2f(w_0)=0$. Take $\epsilon<\|D\|/2$.

Let $\nu$ be the largest eigenvalue of $-J$ on the complement of the bottom space, or zero for an empty complement. Then $\nu<\mu$. Choose $a$ small and next shrink $\epsilon,\delta$ until
$$
 \eta=2\gamma+C_1a<\min(\mu/2,(\mu-\nu)/3),\qquad 2C_1\rho<\kappa a.
$$
In the indicated cone $|h|\le2P$. Taking inner products with the unit projection directions in (4) gives
$$
 P'\ge(\mu-\eta)\rho P>0,\qquad Z'\le(\nu+\eta)\rho P<P'\quad(Z=P).
$$
On $|l|=aP$ the derivative of $|l|-aP$ is at most $(-\kappa a+2C_1\rho)P-aP'<0$. These strict inequalities point inward also at intersections of faces. A first exit is impossible by continuity and differentiability at the active faces, and $P$ cannot reach zero from inside. Entry at any time would therefore imply a positive lower bound for $P$ thereafter and $Z_\infty\le P_\infty$, contradicting the limit hypothesis.

It follows that $P\le\max(Z,|l|/a)$ on all differences. Projection onto $(b,(I-\Pi)H_0^{-1/2}w)$ is injective and its omitted component is a Lipschitz function of this projection. A Lipschitz image from lower dimension is null, as follows by covering bounded pieces by cubes of side tending to zero. Smooth coordinate changes and finite-time flow maps preserve nullity under pullback since they are local diffeomorphisms. This proves the theorem. No lower bound on the time integral of $\rho$ is needed.

### Two consequences

Suppose $w=(z,x_1,\ldots,x_k)$ with base $x=0$. Fix weights $d_i>0$, a common positive function $R(t)\to0$ and $d>0$. Assume uniformly on compact sets of $(z,v)$ that at $x_i=R^{d_i}v_i$,
$$
 D^2 f=R^d(B(z,v)+o(1)),\qquad Df=o(R^d),
$$
with $B$ continuous and annihilating the $z$ directions. These are derivatives before scaling. Each differentiation of a monomial in block $i$ lowers its weight by $d_i$ if it survives. Taylor expansion through ordinary degree $k_0>2+d/\min_i d_i$ suffices because the differentiated remainder is $O(|x|^{k_0-1})$. Among solutions converging to the base with $v(t)\to v_*$ and $b=o(R^d)$, those with $B(z_*,v_*)$ having a negative eigenvalue have null starts.

Indeed use this matrix at a reference datum as $D$. Congruence preserves a negative direction. Choose $C>\|D\|+1$ and the comparison constants. Take an open data ball so small that throughout twice the ball $B$ differs from $D$ by less than $\epsilon/3$. Shrink further to fit the comparison box for late times. Group tails by an integer $T$ after which $(z,v)$ stays in twice the ball, $|b|\le\epsilon R^d/3$ and the uniform expansion errors after division by $R^d$ are below $\epsilon/3$. At fixed time scaling is linear so these bounds hold on chords, giving (2) with $\rho=R^d$. Limit differences are base vectors. The data balls admit a countable subcover by second countability and there are countably many $T$. The argument works for fixed multiple scales with the same uniform expansions and linear scaling. Only countably many choices of common functions may be combined by this null-union argument.

For the second consequence write $w=(z,x,y)$, base $x=y=0$, and suppose
$$
 D^2 f=A_z(y)+B_z(x,x)+o(|y|+|x|^2),\qquad |Df|=o(|y|+|x|^2).       \tag{5}
$$
The coefficients are continuous in $z$, linear and bilinear respectively, with values in symmetric forms killing base directions. Both remainders are bounded locally by $\omega(|x|+|y|)(|y|+|x|^2)$ with $\omega(\alpha)\to0$ as $\alpha\to0$. Consider solutions converging to the base with $y\ne0$ eventually,
$$
 y/|y|\to e_*,\qquad |x|^2+|b|=o(|y|).
$$
If $A_{z_*}(e_*)$ has a negative eigenvalue these starts are null.

Fix reference data $(z_0,e_0)$ and $D=A_{z_0}(e_0)$. For a tolerance $\alpha>0$ restrict to tails after an integer time with directions within $\alpha$ of $e_0$, $z$ sufficiently close to $z_0$ that $\|A_z-A_{z_0}\|\le\alpha$, remainders with modulus at most $\alpha$, and $|x|^2+|b|\le\alpha |y|$. Use convex neighbourhoods and impose smallness of $|x|+|y|$ to ensure the modulus bound throughout chords. Put $\rho=(|y_1|+|y_2|)/2$. On the chord $|y|\le2\rho$, $|x|^2+|b|\le2\alpha\rho$ by convexity and $|\bar y-\rho e_0|\le\alpha\rho$ by the endpoint bounds. Thus the average linear term is $\rho D+O(\alpha\rho)$ and all other terms cost $O(\alpha\rho)$. The average Hessian norm is at most $C\rho$ with $C$ fixed locally for $\alpha\le1$. Choose the comparison constants first for this $C$, then $\alpha$ sufficiently small. As before the limit differences are killed by $D$, and taking countably many smaller open data neighbourhoods and integer times proves the assertion.

## 3. From layers to a cyclic trace

By [3, Theorem 1(a)–(c)] we may discard width one and limits of product ranks zero and $n-1$ up to null sets. At a full-rank limit all factors are invertible, so the first gradient equation gives $F=M$. By Lemma 3.3 of [2], in the general form quoted in [3, Section 2.1] for smooth Euclidean gradient flows on the whole space with global forward existence (global existence for our flow is [3, Theorem 1]), limits with a negative Hessian eigenvalue also cost a null set. Stationary starts lie in the zeros of a nonzero polynomial component of the gradient since the loss is nonconstant. We henceforth consider nonconstant trajectories with bad limits of positive semidefinite Hessian and $1\le r\le n-2$.

### Product coordinates

We specify the coordinates to make the tests reproducible. At a critical point let $P_{\rm out}$ project orthogonally onto the image of $W_N\cdots W_2$ and $P_{\rm in}$ onto the row space of $W_{N-1}\cdots W_1$. The first and last gradient equations give $P_{\rm out}(F-M)=0$ and $(F-M)P_{\rm in}=0$. Thus $F=P_{\rm out}M=MP_{\rm in}$ and both projections have rank $r$. In orthonormal singular bases of the two restrictions of $M$,
$$
 M=\operatorname{diag}(\Lambda,T_0),\qquad F(q)=\operatorname{diag}(\Lambda,0),
$$
with positive diagonal blocks of sizes $r,m$ respectively, as in [3, §6.1].

Use [3, Propositions 6.1 and 6.2, equation (6.1)]. In hidden spaces take the first $r$ basis vectors to span the images of the retained input space under successive prefixes at the centre. For a matrix $B$ partitioned at $r$ with invertible leading block set
$$
 \beta_B=B_{11}^{-1}B_{12},\quad \gamma_B=B_{21}B_{11}^{-1},\quad
 S_B=B_{22}-B_{21}B_{11}^{-1}B_{12}.
$$
Write $\mathcal W_j=W_j\cdots W_1$. The residual matrices are
$$
 X_1=S_{W_1},\qquad X_i=S_{W_i}(I+\gamma_{\mathcal W_{i-1}}\beta_{W_i})^{-1}
 \quad(i\ge2),\qquad \Psi=X_N\cdots X_1 .
$$
Indeed block elimination gives $S_{BC}=S_B(I+\gamma_C\beta_B)^{-1}S_C$ by the identity $I-\gamma_C(I+\beta_B\gamma_C)^{-1}\beta_B=(I+\gamma_C\beta_B)^{-1}$. All prefix slopes vanish at the centre. Put $v_f=(F_{11}-\Lambda,F_{12},F_{21})$. For tied entries of $\Lambda,T_0$ evaluate these formulas on the representative with $((v_f)_{21})_{ki}+((v_f)_{12})_{ik}=0$ at every tied pair $(i,k)$. The simultaneous input and output rotations in the tied planes supply free coordinates by [3, Proposition 6.2]. They preserve the loss. We use the induced Euclidean norm on this linear slice.

The cited propositions give analytic coordinates $(v_f,z,X_1,\ldots,X_N)$, where $z$ collects the remaining variables, with
$$
 \operatorname{rank}W_i=r+\operatorname{rank}X_i,\quad
 L=\tfrac12|v_f|^2+\tfrac12|\Psi+\chi(v_f)-T_0|^2,\quad
 \chi(v_f)=(v_f)_{21}(\Lambda+(v_f)_{11})^{-1}(v_f)_{12}.
$$
At the centre $v_f=0,\Psi=0$. Every discarded value is at most every retained one by positive semidefiniteness and [3, Proposition 6.2]. The partial Hessian in $v_f$ is positive definite nearby, also on the indicated slice in the tied case. The residual problem at $v_f=0$ has zero product, invertible target $T_0$ and positive semidefinite Hessian, since it is a restriction at a critical point. Thus [3, Proposition 4.1] gives $D\Psi=0$ at the centre.

Define
$$
 \begin{split}
 g_0(v_f,\Psi)&=\tfrac12|v_f|^2+\langle\Psi-T_0,\chi(v_f)\rangle+\tfrac12|\chi(v_f)|^2,\\
 b&=\left(\int_0^1 2(1-\tau)D_{v_f}^2g_0(\tau v_f,\Psi)\,d\tau\right)^{1/2}v_f,\\
 \widehat a_1&=X_1(T_0-\Psi/2)^T,\qquad \widehat a_i=X_i\quad(i>1).
 \end{split}
$$
The value and first $v_f$ derivative of $g_0$ vanish at $v_f=0$, so Taylor integration gives $g_0=|b|^2/2$. The positive square root is analytic locally, since the derivative of squaring at a positive definite matrix multiplies entries in an eigenbasis by positive sums of eigenvalues. The differential of the change at the centre has invertible diagonal blocks, in particular right multiplication by $T_0^T$ in slot one because $D\Psi=0$. The inverse function theorem applies. Since $\operatorname{tr}(\widehat a_N\cdots\widehat a_1)=\langle\Psi,T_0-\Psi/2\rangle$, the remaining loss is exactly minus this trace plus $L(q)$.

### Compression and derivatives

There is at least one singular layer. For each singular slot $j$ replace $\widehat a_j$ by $\widehat a_j\widehat a_{j-1}\cdots\widehat a_{j-k}$ where the last $k$ factors are the maximal run of invertible slots immediately preceding $j$ cyclically. Keep the invertibles among $z$. Right division recovers the original arrows. Number the new arrows $a_i$ in cyclic order, $1\le i\le p$, and put $Q=a(q)$. The rank statement of Theorem B follows from the Schur rank identity and invertibility of $T_0-\Psi/2$ nearby. Cyclic invariance gives
$$
 L-L(q)=\tfrac12|b|^2-\Phi(a),\qquad \Phi(a)=\operatorname{tr}(a_p\cdots a_1). \tag{6}
$$
For $p=1$ the derivative is nonzero and for $p=2$ the form $-\operatorname{tr}(\xi_2\xi_1)$ has both signs, impossible here. For $p\ge3$, criticality gives $b=0$, $D\Phi(Q)=0$ and $\Phi(Q)=0$ by linearity in any slot. A symmetric form with zero diagonal slot blocks takes both signs if nonzero, by evaluating on the sum and difference of vectors from two slots with a nonzero pairing. Hence $D^2\Phi(Q)=0$. These conclusions apply throughout any such chart at positive semidefinite critical points.

View $a_i$ as a map from a copy $V_{i-1}$ of $\mathbb R^m$ to $V_i$, with $V_p=V_0$. Write $P_I(a)$ for the product on a consecutive arc $I$, first arrow on the right. For distinct slots $i,k$ let $I=(i,k)$ and $J=(k,i)$ be the open arcs in forward order. On matrix units $E_{\alpha\beta}$ in slot $i$ and $E_{\gamma\delta}$ in slot $k$ the mixed derivative is
$$
 \operatorname{tr}(P_J E_{\gamma\delta} P_I E_{\alpha\beta})
 =(P_I)_{\delta\alpha}(P_J)_{\beta\gamma}.                           \tag{7}
$$
Thus the block is a rearranged tensor product, of Frobenius norm $|P_I||P_J|$. The slot gradient is the transpose of the path of length $p-1$ omitting that slot, by the same trace pairing.

### How to compute the limit arrows without a chart

The residual spaces also have a quotient description. Put $\mathcal U_0=\operatorname{row}F(q)$ and $\mathcal U_j=\mathcal W_j(q)\mathcal U_0$ for $1\le j\le N$. They have dimension $r$ by injectivity of $F(q)$ on $\mathcal U_0$. Each layer induces a map on the quotients by the corresponding $\mathcal U_j$. Close the cycle by the isomorphism induced by $M^T$ from the output quotient to the input quotient, composing it into the first layer. Indeed $M^T \mathcal U_N=\mathcal U_0$ by the singular bases. Use the same compression of invertible factors.

To verify the description even at a nearby critical point in a fixed chart, take its rotated representative. Its product is $\operatorname{diag}(\Lambda,0)$ by [3, Proposition 6.2]. Before layer $i$ the retained space is the graph of $\gamma=\gamma_{\mathcal W_{i-1}}$ (use zero at the input). Identify the quotient by this graph by sending a column with blocks $u_1,u_2$ to $u_2-\gamma u_1$. With $\gamma'$ the next slope, the induced matrix is $(W_i)_{22}-\gamma'(W_i)_{12}$, by applying the layer to $(0,u_2)$. This matrix times $I+\gamma\beta_{W_i}$ equals $S_{W_i}$, since
$$
 \gamma'((W_i)_{11}+(W_i)_{12}\gamma)=(W_i)_{21}+(W_i)_{22}\gamma.
$$
Thus the induced matrix is $X_i$. The closing map is $T_0^T$ and $\Psi=0$, so these are precisely the arrows used in (6). The rotations preserve $M$ and transport the quotients. Changes of quotient bases act by invertible left and right changes cancelling at each intermediate vertex. They preserve vanishing of every arc product, the trace and the Taylor degree (by invertible linear substitution). Consequently these tests are independent of all the chart choices.

## 4. Energy, secants and vanishing products

Let $g=|\nabla L(W)|$, $e=L(W)-L(q)$ and $\ell(t)=\int_t^\infty g(u)\,du$. These are positive on a nonconstant trajectory by uniqueness and strict descent. Bounded inverse coordinate differentials in (6) give $|b|+|D\Phi|\le Cg$. On $\bigoplus_{i=0}^{p-1} V_i$ form the block operator $\mathcal A$ acting by $a_i$ from $V_{i-1}$ to $V_i$. Then $\operatorname{tr}\mathcal A^p=p\Phi$ and $\|\mathcal A^{p-1}\|\le |D\Phi|$ by the path formula. Each complex eigenvalue has modulus at most $|D\Phi|^{1/(p-1)}$. Summing powers with multiplicity and using $g^2\le g^{p/(p-1)}$ for small $g$ gives
$$
 e\le Cg^{p/(p-1)}.
$$
Since $e'=-g^2$ and $\ell'=-g$, differentiation gives $d(e^{1/p})/d\ell\ge c_0>0$. Integration from zero yields $e\ge c_0^p\ell^p$. In particular
$$
 e=o(sg)\quad\text{on an entire tail is impossible}.                \tag{8}
$$
Indeed $s\le\ell$ would give $d\log e/d\ell=g/e\ge(p+1)/\ell$ eventually. Integration up to a fixed small length gives $e\le C\ell^{p+1}$, a contradiction.

### The leading Hessian

Use countably many open product charts for each pattern of singular slots, covering the limit set in its relative topology. The prescribed invertible runs remain invertible in each chart. By [3, Proposition 6.2] the product rank is constant at nearby critical points. For a fixed $c$ with $3\le c\le p$, impose on the slow variables $(z,a)$ the equations $D^j\Phi=0$ for $0\le j<c$ and the open condition $D^c\Phi\ne0$. These cases exhaust the possibilities by the degree-$p$ term. By [2, Lemma 5.2] the equations give countably many embedded analytic submanifolds contained in their zero set, which we intersect with the open condition. None has full slow dimension since $\Phi$ is a nonzero polynomial. With $b=0$ each patch consists of critical points of constant positive semidefinite Hessian rank $\dim b$ and kernel dimension strictly larger than its dimension.

Apply [1, §3.1 and Theorem 3.6] on physical space to each such patch. Outside a null set,
$$
 (W-q)/s\to V,\quad |V|=1,\quad \ell/s\to1,\qquad V\in E=\ker Db(q).
$$
The last equality follows from (6). In particular $b=o(s)$, $g=o(s)$ by Taylor expansion of the physical gradient, and $a=Q+sY+o(s)$ with $Y=Da(q)V$. Put $p_j$ equal to the homogeneous part of degree $j$ of $-\Phi(Q+\xi)$ in $\xi$. Then outside a further null set
$$
 D^2p_c(Y)=0,\qquad D^2p_3(Y)=0.                                  \tag{9}
$$
To prove this, straighten a patch by slow coordinates $(z',\xi')$ in which it is $\xi'=0$. The first possible nonzero transverse term is degree $c$, the pullback of $-D^c\Phi/c!$ by the transverse differential of $a$. Lower derivatives vanish, and the remainder is $O(|\xi'|^{c+1})$ locally uniformly in $z'$ by analyticity. Differentiating $D^{c-1}\Phi=0$ along the patch shows that the tensor kills each patch tangent in any argument. Thus its Hessian at the transverse secant is the transverse restriction of
$$
 -D^c\Phi(Q)[Y^{c-2},\cdot,\cdot]/(c-2)!=D^2p_c(Y),
$$
where repeated arguments are indicated by an exponent. Any free variables have zero contribution. If the full form were nonzero it would take both signs by the slot test, and both signs persist on the transverse complement since patch tangents are killed. The transverse secant would be nonzero since $c\ge3$. The fast dependence is exactly the required positive square, so [2, Theorem 2.1 and Corollary 2.2] exclude these starts. This proves (9), since $p_3=0$ for $c>3$.

The order and vanishing test are intrinsic under other choices in (6). Here are details for use with arbitrary charts. Write the slow coordinates as $u$, and compare a second splitting $(\bar b,\bar u)$ at the same point. Both fast differentials have kernel $E$, so $\partial_b\bar b$ and $\partial_u\bar u$ at the point are invertible. On $b=0$ differentiate the equality of potentials in $b$. It gives $\bar b=O(|D\bar f(\bar u)|)$, where $\bar f$ is the second slow potential. If its order is $\bar c\ge3$, the fast square there has order at least $2\bar c-2>\bar c$. Hence $c=\bar c$ and the leading forms correspond by the invertible slow differential. This also transfers (9) since $V\in E$. In particular the cubic on $E$ is intrinsic, as is also seen by the chain rule since the Hessian terms pair with a kernel vector.

### Weighted tests on a patch

This subsection is not used in the proofs of Theorems A, B, C or of Section 8; it records a sufficient condition for applying the first consequence of Section 2 directly to the arrows. In straightened slow coordinates $(z',\xi')$ write the arrows as $a(z',\xi')$, with $\xi'=0$ on the patch. Suppose that after the corrected change of Section 2 the transverse blocks have $\xi'_i=R(t)^{d_i}(v_i+o(1))$ on a prescribed common scale, with fixed limiting vectors $v_i$ for each trajectory, and $b=o(R^d)$. Suppose at the level of Taylor coefficients on a neighbourhood that the full arrow Hessian of $-\Phi$ at $a(z',(R^{d_i}v_i)_i)$ has no weights below $d>0$ and has coefficient $B_{\rm arr}(z',v)$ at weight $d$, while the arrow gradient has only weights strictly higher than $d$. These conditions concern the polynomial or analytic expansion for freely varying $v$, before restricting to a trajectory. Then the starts with $B_{\rm arr}$ nonzero at their limiting data are null.

Indeed differentiating the gradient expansion in $z'$ preserves the strict weight bound, since the lower coefficient functions vanish identically. By the chain rule this gives $B_{\rm arr}D_{z'}a(z',0)=0$. The slow Hessian has leading coefficient the pullback of $B_{\rm arr}$ by the slow differential of $a$ at the base, as the second derivatives of $a$ multiply the higher-weight gradient. The differential is onto by (6) and slow straightening. Thus both signs of the nonzero arrow form survive by (7) and the zero diagonal blocks, and the coefficient kills all base directions. Uniformity follows by finite Taylor truncation as in Section 2. That section gives the assertion.

### A projection lemma

On any proper consecutive segment of zero limit arrows the product of the corresponding $Y_i$ is nonzero. Rotate the indices so the segment is $1,\ldots,j$ with $1\le j\le p-1$. Suppose the product vanishes. Put $I_0=V_0$ and $I_k=Y_k I_{k-1}$, so $I_j=0$. Choose $\mathcal C_j=V_j$. Going backwards let $\mathcal N_k=Y_{k+1}^{-1}(\mathcal C_{k+1})$ and choose $\mathcal C_k$ complementary to $\mathcal N_k\cap I_k$ in $\mathcal N_k$. For any $v\in V_k$ the component of $Y_{k+1}v$ in $I_{k+1}$ is $Y_{k+1}i$ for some $i\in I_k$, so $v-i\in \mathcal N_k$. Hence $V_k=I_k\oplus \mathcal C_k$ and $Y_{k+1}\mathcal C_k\subset \mathcal C_{k+1}$. Take $\mathcal C_0=0$ and let $\Pi_k$ project onto $I_k$ along $\mathcal C_k$. Then
$$
 \Pi_0=I,\quad \Pi_j=0,\quad \Pi_kY_k=Y_k\Pi_{k-1}.
$$
Use variations $a_k\Pi_{k-1}-\Pi_ka_k$ on the segment and zero elsewhere. They are $o(s)$ by the intertwining identity. In the product rule consecutive insertions cancel, leaving the original product from $\Pi_0$ and zero from $\Pi_j$. Thus $|\Phi|\le o(s)|D\Phi|$. Since $|b|^2=o(sg)$, (6) contradicts (8). This proves the lemma, including $Q_i=0\Rightarrow Y_i\ne0$.

### A symmetry obstruction

For vertex endomorphisms $B_i$ write $(B\cdot a)_i=B_i a_i-a_iB_{i-1}$. This is the infinitesimal action of the vertex changes $a_i\mapsto G_i a_iG_{i-1}^{-1}$. They preserve the trace by telescoping. Call a fixed arrow vector $Z$ negligible along the trajectory if $D\Phi(a)[Z]=o(g)$. These vectors form a linear subspace. The identity $D\Phi(a)[B\cdot a]=0$ and $|D\Phi|\le Cg$ imply that $B\cdot Q$ is negligible. When $B\cdot Q=0$, dividing the identity by $s$ shows that $B\cdot Y$ is negligible too.

In contrast $Y$ cannot be negligible. By (6), $Db(q)V=0$ and smoothness,
$$
 \langle V,\nabla L(W)\rangle=-D\Phi(a)[Y]+O(sg).
$$
Negligibility would imply $\langle V,W-q\rangle=o(\ell)$ by integrating to infinity, whereas this inner product is asymptotic to $s\sim\ell$. In particular $Y$ is not in the orbit tangent space $\mathcal T_Q=\{B\cdot Q\}$. If $B\cdot Q=0$ then $B\cdot(B'\cdot Q)=[B,B']\cdot Q$, with the vertexwise commutator. It follows that
$$
 B\cdot Q=0,\quad B\cdot(Y-B'\cdot Q)=Y-B'\cdot Q                   \tag{10}
$$
are impossible together. All these assertions persist under constant vertex changes by applying the chain rule and conjugating the endomorphisms.

## 5. The cuts and rank consequences

In (7) take the coefficient of $\tau^{c-2}$ at $a=Q+\tau Y$. Up to sign this is the block of $D^2p_c(Y)$. Under the two-cut condition the arc $J$ of zero arrows uses all $c-2$ powers, so the block is, up to sign and rearrangement,
$$
 P_I(Q)\otimes P_J(Y).
$$
The first factor is nonzero by hypothesis and the second by the projection lemma. This contradicts (9), proving Theorem B.

For clarity, the degree can be computed without differentiation. Fix a proper subset of slots at their $Q_i$ and vary the rest. The corresponding multihomogeneous term is nonzero exactly when each maximal consecutive run of fixed slots has nonzero product. Necessity follows by multiplication. For sufficiency, between variable slots select a nonzero entry of each fixed product, using a diagonal entry of the identity on empty runs. Choose each variable to be the matrix unit joining the selected output and the next selected input. The trace is the product of the selected entries. Different variable subsets have different multidegrees and cannot cancel. Thus $p-c$ is the maximum number of slots that can be kept fixed this way.

If $c=p$, all arrows vanish since any nonzero arrow could be kept alone. Deleting adjacent slots then gives the test. If $c=p-1$, choose a nonzero arrow. Every non-neighbour is zero since otherwise two separated nonzero slots could be kept. Delete the two neighbours of the chosen arrow to get the required arcs. As $c\ge3$, this proves Theorem A.

For example, the following rank patterns suffice at arbitrary depth, with adjacency taken among the singular layers cyclically.

* All singular layers have rank $r$, or only one has larger rank.
* Exactly two have larger rank, they are neighbours and the product of their two residual arrows vanishes. Here $c=p-1$.
* All singular layers of rank larger than $r$ form a single run of length $k$ with nonzero residual product and at least three remaining slots. Then $c=p-k$ by the fixed-slot test. Delete the slots bordering the run. The nonzero product is automatic if the sum of $n-r_i$ over that run is less than $m$, since the nullity of a composition is at most the sum of the nullities.

There is another useful rank restriction. No product of $p-3$ consecutive arrows can be nonzero for $p\ge4$. Indeed in (7) the other arc then has length one. The constant and linear coefficients vanish by the Hessian equation and (9), forcing that single arrow and its variation both to vanish. This contradicts the projection lemma. In particular with five singular layers all consecutive products vanish. If their physical indices in cyclic order are $j_1,\ldots,j_5$, then
$$
 r_{j_i}+r_{j_{i+1}}\le n+r
$$
because image lies in kernel on the residual spaces. Also $c=3$ by the preceding exclusions and at least two non-neighbouring arrows must be nonzero by the fixed-slot test.

By [3, Lemmas 2.1 and 5.1] the matrices $W_{j+1}^T W_{j+1}-W_jW_j^T$ are constant and almost surely invertible. Their ranks are bounded by $r_j+r_{j+1}$ at the limit. Consequently for $N=5$ every remaining bad limit satisfies
$$
 n\le r_j+r_{j+1}\le n+r\quad(1\le j<5),\qquad r_5+r_1\le n+r .
$$
The lower bound concerns only ordinary neighbours. In particular if all five layers have rank $n-1$, then $r=n-2$. More generally a nonzero product of $p-3$ arrows would be forced by $\sum(n-r_i)<m$ on such a compressed run, giving a rank-only exclusion at every $p\ge4$.

## 6. Orbit coordinates and the five-arrow calculation

### Local coordinates for a fixed orbit

The operator $\mathcal Q_0$ built from $Q$ as $\mathcal A$ was built from $a$ satisfies $\mathcal Q_0^{p-1}=0$ by the gradient equations. We give details of the orbit construction for any $p$. Set $K_j=\ker\mathcal Q_0^j$, including $K_0=0$ and the whole space for $j\ge p-1$. All these spaces split by vertices because each power shifts the vertex by a fixed amount. In $K_j$ choose representatives supported at single vertices for a basis modulo $K_{j-1}+\mathcal Q_0 K_{j+1}$. Each representative generates a chain of length $j$ by repeated application of $\mathcal Q_0$. To see that the chains form a basis, observe that $\mathcal Q_0$ maps $K_{j+1}/K_j$ injectively into $K_j/K_{j-1}$, since $\mathcal Q_0 v\in K_{j-1}$ implies $v\in K_j$. Descending from $j=p-1$, the images of the basis one level higher therefore give a basis of the image there and the chosen representatives complete it. The resulting bases of all successive quotients together give a basis of the whole space.

There are finitely many possible vertex dimensions of these kernels. For fixed dimensions the above construction can be made analytic locally on that set. Solve for each kernel by a fixed nonzero maximal minor, then select independent columns for the sums and extend by columns of the kernel bases. The ranks of the sums are fixed by the quotient injections vertex by vertex. All choices remain valid close to the given point on the set. Thus the chain counts by starting vertex and length are fixed, and the basis changes carrying the original chains to nearby ones are vertex changes near identity. Conversely vertex changes preserve the dimensions. This proves local transitivity.

Fix a representative $Q^0$. In the vertex endomorphisms choose a complement to the kernel of $B\mapsto B\cdot Q^0$ and let $G(\theta)$ be the action of exponentials from that complement. The full group near identity factors into such exponentials followed by exponentials from the kernel, by the inverse function theorem on multiplication at zero. The latter exponentials fix $Q^0$. Choose a linear complement $\mathcal S$ to $\mathcal T_{Q^0}$ in arrow space. Then
$$
 a=G(\theta)(Q^0+\xi),\qquad \xi\in\mathcal S                         \tag{11}
$$
is a local analytic chart by the invertible differential, and the fixed orbit locally is $\xi=0$ by the preceding basis construction. Countably many such charts cover each type. Include $\theta$ in $z$. The slow potential in (6) becomes $f(\xi)=-\Phi(Q^0+\xi)$ exactly. Denote its homogeneous terms by $P_j=p_j|_{\mathcal S}$, now expanding at $Q^0$.

### Noncancellation lemma

Let $p=5$ and some $Q_i\ne0$. For the secants surviving Sections 3–5, on **all** arrow directions,
$$
 D^2p_3(Z)+D^2p_4(Y)\ne0\qquad\text{for every } Z.                   \tag{12}
$$
The assertions used about $Y$ are (9), nonvanishing at zero slots and the obstruction (10). This is not a claim about arbitrary directions at a square-zero system.

Suppose cancellation held. By expansion and (9) the Hessian of $\Phi$ along $Q+\tau Y+\tau^2 Z$ would be $O(\tau^3)$. For the block with arcs $(j,j+1)$ and the single slot $j+3$ let $d^{(k)}$ be the coefficient of $\tau^k$ in the double product. We know $d^{(0)}=0$ by Section 5. The next two tensor coefficients give
$$
 Q_{j+3}\otimes d^{(1)}=0,\qquad
 Q_{j+3}\otimes d^{(2)}+Y_{j+3}\otimes d^{(1)}=0 .
$$
For $Q_{j+3}\ne0$ these force both coefficients to vanish. Otherwise $Y_{j+3}\ne0$ and the second equation forces $d^{(1)}=0$. Hence
$$
 Q_{j+1}Y_j+Y_{j+1}Q_j=0\quad\text{for all }j.                      \tag{13}
$$

Split $V_i=R_i\oplus F_i\oplus C_i$ where $R_i=\operatorname{im}Q_i$, $R_i\oplus F_i=\ker Q_{i+1}$. Then $Q_i:C_{i-1}\to R_i$ is an isomorphism, denoted by $T_i$. By (13), $Y_i$ sends $F_{i-1}$ into $R_i\oplus F_i$ and sends $Q_{i-1}v$ to $-Q_iY_{i-1}v$. Define
$$
 B_i|_{R_i}=Y_i|_{C_{i-1}}T_i^{-1},\qquad
 B_{i-1}|_{F_{i-1}}=-T_i^{-1}\operatorname{proj}_{R_i}Y_i|_{F_{i-1}},
 \qquad B_i|_{C_i}=0,
$$
where block projections are along the displayed splitting. On $C_{i-1}$ the first term of $(B\cdot Q)_i$ equals $Y_i$ and the second is zero. On $R_{i-1}$ the second term with its minus sign equals $Y_i$ by (13) on preimages in $C_{i-2}$. On $F_{i-1}$ it removes exactly the $R_i$ component. Thus $U_i=(Y-B\cdot Q)_i$ is supported only from $F_{i-1}$ to $F_i$.

Apply the vertex change $\exp(-\tau B)$ to the curve. It becomes $Q+\tau U+\tau^2 Z'+O(\tau^3)$ for some $Z'$. At each parameter the change is linear on arrows and preserves $\Phi$, so the Hessian transforms by congruence with bounded invertible matrices and remains $O(\tau^3)$. Pick $j$ with $Q_{j+3}\ne0$. The new second coefficient of the double product is zero, giving
$$
 Q_{j+1}Z'_j+U_{j+1}U_j+Z'_{j+1}Q_j=0.
$$
Restrict to $F_{j-1}$ and project to $F_{j+1}$. The first term has image in $R_{j+1}$ and the last kills $F_{j-1}$, so $U_{j+1}U_j=0$.

Define a vertex operator by assigning weight zero on every $R_i,C_i$ and on $F_{j-1}$, weight one on $\operatorname{im}U_j$, weight $-4$ on a complement in $F_j$, and weights $-3,-2,-1$ on $F_{j+1},F_{j+2},F_{j+3}$. It acts by each weight times the identity there. It fixes $Q$ infinitesimally. The map $U_j$ goes from weight zero to one. The map $U_{j+1}$ kills the weight-one subspace and goes from $-4$ to $-3$ on its complement. The three remaining maps go successively from $-3$ to $-2$ to $-1$ to zero. Thus the infinitesimal action sends $U$ to itself, contradicting (10). This proves (12).

### Passing to the complement

For every $p$, differentiate $D\Phi(a)[B\cdot a]=0$ in direction $\delta a$:
$$
 D^2\Phi(a)[B\cdot a,\delta a]+D\Phi(a)[B\cdot\delta a]=0.          \tag{14}
$$
At $a=Q^0+\tau Z$ the gradient is $O(\tau^2)$ and the coefficient of $\tau$ shows that the cubic kills every orbit tangent in any slot. Consequently a slice radical vector lies in the full radical, by splitting each of the other arguments into slice and tangent. The same calculation holds at $Q$.

Write $Q=G_*Q^0$ with $G_*=G(\theta_*)$ and let $g_i(\theta)$ be the underlying vertex matrices. Put $B_{V,i}=Dg_i(\theta_*)[D\theta(q)V]g_i(\theta_*)^{-1}$. Differentiating (11) gives $Y=G_*Y_0+B_V\cdot Q$, $Y_0=D\xi(q)V$. By (9), tangent annihilation and invariance under $G_*$, $Y_0$ lies in the full cubic radical at $Q^0$. It is nonzero by the symmetry obstruction of Section 4.

Now take $p=5$ as in (12). Suppose $D^2p_3(Z_0)+D^2p_4(Y_0)=0$ on full arrow space at $Q^0$. Then along $a_0=Q^0+\tau Y_0+\tau^2Z_0$ the Hessian is $O(\tau^3)$. Set $R(\tau)=\exp(\tau B_V)G_*$ in the vertex action. At each fixed $\tau$,
$$
 D^2\Phi(R(\tau)a_0)=R(\tau)^{-T}D^2\Phi(a_0)R(\tau)^{-1}.
$$
The inverses are bounded. The transformed curve equals $Q+\tau Y+\tau^2 Z''+O(\tau^3)$ with
$$
 Z''=G_*Z_0+B_V\cdot(G_*Y_0)+\tfrac12 B_V\cdot(B_V\cdot Q).
$$
Hence its order-two Hessian coefficient gives $D^2p_3(Z'')+D^2p_4(Y)=0$ at $Q$, contrary to (12).

For every $p$ under consideration, at $a=Q^0+\tau Y_0+\tau^2 Z$ the gradient is $O(\tau^3)$ and the Hessian is $O(\tau^2)$ by the radical condition. Thus (14) at order two says that
$$
 D^2p_3(Z)+D^2p_4(Y_0)
$$
kills the tangent space. Whenever this form is nonzero, its zero diagonal slot blocks give both signs. Decomposing test vectors into tangent and slice preserves the two values on the slice. The same holds for any nonzero $D^2p_3(Z)$ by the order-one calculation.

## 7. The normalized pair

In (11) split $\mathcal S$ into the radical $\{x:D^2P_3(x)=0\}$ and any linear complement, writing $\xi=x+y$. Use orthonormal coordinates within each space and the resulting product coordinates. By polarization $P_3(x+y)=P_3(y)$. Apply the change of Section 2 to $u=(z,x,y)$ and henceforth write $w=(z,x,y)$ for the corrected components. The function evaluated on $b=0$ is
$$
 f(w)=P_3(y)+\sum_{j=4}^p P_j(x+y).
$$
Derivatives of a polynomial on the slice are understood as derivatives on slow coordinates, independent of $z$. Formula (5) holds with
$$
 A(y)=D^2P_3(y),\qquad B(x,x)=D^2P_4(x).
$$
Indeed the omitted Hessian terms are $O(|x||y|+|y|^2+|\xi|^3)$, while $|Df|=O(|y|^2+|\xi|^3)$. The map $A$ is injective on the chosen complement.

Since $b=o(s)$, the correction does not change the first secant. Thus $w-w_*=sU+o(s)$ with $U=(U_z,U_x,0)$ and $U_x=Y_0\ne0$. In fact
$$
 b=o(s^2).                                                       \tag{15}
$$
By (3) and negativity of the symmetric fast derivative,
$(|b|)'\le-\kappa|b|+C|Df(w)|$ at positive length, with the corresponding upper right inequality at zero. Here $|Df|=o(s^2)$ and $|s'|\le g=o(s)$. For any $\eta>0$ and sufficiently late $u\le t$ we have $s(u)\le s(t)e^{\eta(t-u)}$ by integration of the logarithmic derivative. If the forcing is bounded by $\alpha s^k$ after time $T$, integration gives
$$
 |b(t)|\le e^{-\kappa(t-T)}|b(T)|+\alpha s(t)^k/(\kappa-k\eta)
$$
for $k\eta<\kappa$. The first term is $o(s(t)^k)$ by the same comparison. Take $k=2$ and arbitrarily small $\alpha$ to prove (15).

For five arrows with some nonzero $Q_i$, every candidate limit $(d_0,d_1)$ of (1) gives a form
$$
 A(d_1)+d_0 B(U_x,U_x),\qquad d_0\ge0,\quad d_0+|d_1|=1,             \tag{16}
$$
with both signs. For $d_0>0$ divide by $d_0$ and use (12) on the slice. For $d_0=0$ use injectivity of $A$ and (14). These forms are the limits of $D^2f/(s^2+|y|)$ by (5). By continuity on the compact parameter set their least eigenvalues after congruence by $H(w_*)^{1/2}$ are bounded above by a strictly negative constant for the given datum. The all-zero case has already been excluded by Theorem B.

### A longer cycle

For $p\ge5$ suppose an arc of length $p-4$ has nonzero product at the limit. We only need both signs for a **converging** pair. The case $d_0=0$ follows as before. If $d_0>0$, set $k=\lim y/s^2=d_1/d_0$. By (15) the uncorrected slice coordinates have the same limits $x/s\to U_x$, $y/s^2\to k$. In the moving vertex bases the full Hessian of $-\Phi$ divided by $s^2$ therefore tends to
$$
 D^2p_3(k)+D^2p_4(U_x).
$$
Use uncorrected slice variables $\tilde x,\tilde y$ here. The full cubic kills $\tilde x$ by (14). Its Hessian at $\tilde y$ is $s^2D^2p_3(k)+o(s^2)$. In the quartic Hessian the terms involving $\tilde y$ are $O(s^3)$, while $D^2p_4(\tilde x)=s^2D^2p_4(U_x)+o(s^2)$. Higher degrees contribute $O(s^3)$. If the displayed limiting form vanished, bounded congruence by the moving vertex changes would give $D^2\Phi(a)=o(s^2)$ in the original arrows. The product on the specified arc stays bounded away from zero in norm. Thus (7) for its two bordering slots gives $|P|=o(s^2)$ for the product on the opposite arc of length two.

Start a full turn $T_a$ with this pair. In $T_a^2$ the remaining $2p-2$ factors split into two consecutive strings of length $p-1$, each a transposed slot gradient. Hence $\|T_a^2\|\le |P|\,|D\Phi|^2$. Bounding each eigenvalue using its square gives $|\Phi|=|\operatorname{tr}T_a|\le m|P|^{1/2}|D\Phi|=o(sg)$. Together with $|b|^2=o(sg)$ this contradicts (8).

In particular, when $c=4$, (9) gives $D^2p_4(Y)=0$ at the original $Q$. On the actual tail $a=Q+sY+o(s)$ there is no cubic term, so $D^2\Phi(a)=o(s^2)$ directly. The preceding contradiction excludes this case under the arc hypothesis, independently of any comparison of tails. For the other cases the nonzero limiting form kills orbit tangents by (14), and its zero diagonal slot blocks give both signs, retained on the slice.

### Comparing the tails

Suppose (1) converges. If $d_0=0$, then $s^2=o(|y|)$, $y\ne0$ eventually, $y/|y|\to d_1$, and $|x|^2+|b|=o(|y|)$. The second consequence of Theorem C in Section 2 applies.

For $d_0>0$ use $k=\lim y/s^2$. Now $|Df|=O(s^3)$, so the exponential estimate gives $b=O(s^3)$. By (3), $\mathcal Q(b,w)-\mathcal Q(0,w)=O(|b|(s^2+|b|))$. The cubic gradient is $O(s^4)$ and replacing $x+y$ by $x$ in the quartic gradient costs $O(s^4)$. Hence
$$
 w'=-s^3(v_*+o(1)),\qquad v_*=H(w_*)\nabla P_4(U).
$$
Here $P_4$ is extended to the full slow space as above. If $v_*\ne0$, integration of the component along $v_*/|v_*|$ first gives $\int_t^\infty s^3=O(s(t))$. Integration of the vector equation then gives
$$
 sU+o(s)=(v_*+o(1))\int_t^\infty s^3.
$$
Taking norms gives a positive limit for the ratio of the integral to $s$. Thus $v_*=\lambda U$ for $\lambda>0$. If $v_*=0$ take $\lambda=0$. For $\lambda>0$ a linear functional taking value one on $U$ applied to $w-w_*$ gives a scalar asymptotic to $s$ whose inverse square has derivative tending to $2\lambda$. In that case $s\sim(2\lambda t)^{-1/2}$.

Put $D=A(k)+B(U_x,U_x)$, $H_*=H(w_*)$. Since $A(k)U=0$ and $D^2P_4(U)U=3\nabla P_4(U)$ by homogeneity,
$$
 H_*^{1/2}DH_*^{1/2}H_*^{-1/2}U=3\lambda H_*^{-1/2}U.
$$
Thus the transformed secant is perpendicular to the bottom eigenspace even for $\lambda=0$. The transformed base directions are in the kernel.

Fix realized reference data $(w_0,U_0,k_0)$ and use their $D,H_0,\Pi$ in Theorem C. Choose $C$ larger than $1+\|D\|$ and take the comparison constants. Group starts with limiting data within $\alpha$ of the reference and with the following bounds after an integer time $T$:
$$
 |w-w_*-sU|\le\alpha s,\quad |y-s^2k|\le\alpha s^2,\quad
 |b|\le\alpha s^2,\quad s\le\alpha ,
$$
also requiring the comparison box. For two members set $S=\max(s_1,s_2)$. Both the base difference and $U_0$ have zero bottom projection after applying $H_0^{-1/2}$. Subtracting the secant estimates gives $|\Pi h|\le C_2\alpha S$. For a pair in the cone, $|h|\le2|\Pi h|$, so $|x_1-x_2|\le C_3\alpha S$. Since $x_i=s_i(U_{0,x}+O(\alpha))$ and $U_{0,x}\ne0$, this implies $|s_1-s_2|\le C_4\alpha S$. At both endpoints and therefore throughout the chord,
$$
 x/S=U_{0,x}+O(\alpha),\qquad y/S^2=k_0+O(\alpha),\qquad |b|\le\alpha S^2.
$$
By the polynomial estimates preceding (15), $D^2f/S^2=D+O(\alpha)$ and $|Df|/S^2=O(\alpha)$ there. Thus for small enough $\alpha$ condition (2) holds with $\rho=S^2$ on every required chord. Base differences are killed by $D$. A countable subcover of the open reference neighbourhoods, integer times and the countable charts prove the null assertion.

### Physical form of the test

On $E$, $Dw(q)$ is an isomorphism since $(b,w)$ are coordinates. The cubic on $E$ is the pullback of the slow cubic, so the differential of the corrected $y$ restricted to $E$ has kernel precisely $X$ of Section 1 and maps onto the $y$ space. The physical projection in Section 1 has the same kernel there. Hence the two differentials agree on $E$ after an invertible linear identification $J_0$ of their ranges. Their difference on the whole space factors through $Db(q)$, say as $K_0 Db(q)$. Taylor expansion of $y-K_0 b$ at $q$, using (15) and $(W-q)/s\to V$, gives
$$
 y=J_0 y_{\rm phys}+s^2 c_V+o(s^2)
$$
for a fixed vector $c_V$. Dividing by $s^2$ proves equivalence for finite ratio limits. When the ratio diverges in norm, the limiting direction is transformed by $J_0$ followed by normalization, with inverse given by the same operation for $J_0^{-1}$. These two alternatives exhaust convergence of (1), proving Theorem C in physical coordinates.

## 8. Two end layers of minimal rank at depth five

Assume a strict gap between the retained and discarded singular values, $N=5$ and $r_1=r_5=r$. We consider the union of the two rank families in Section 1. After Theorem A all five layers are singular. If $r_3>r$, only the first family can apply, with hypothesis $\max(r_2,r_4)\ge n-1$; the case $r_3=r$ is treated in 8.6 and uses no bound on $r_2,r_4$. Reversal and transposition of all layers, with target $M^T$, is a linear isometry intertwining the two flows and preserving the strict gap. Thus, if $r_3>r$, we may take $r_2=n-1$. We work throughout with the surviving secants of Sections 3–6.

### 8.1. The blocks forced by the secant

Use (6) centred at the actual limit, with hidden orthonormal bases chosen there. No compression is needed. Then $Q_1=Q_5=0$. Since $c=3$ we need two separated nonzero slots, so $Q_2,Q_4\ne0$. All adjacent products vanish. The only possible fixed pair in the cubic is therefore 2 and 4, giving
$$
 p_3(Z)=-\operatorname{tr}(Z_5Q_4Z_3Q_2Z_1).
$$
Its radical equations are
$$
 Q_2Y_1=0,\qquad Y_5Q_4=0,\qquad Q_4Y_3Q_2=0.                       \tag{17}
$$
Indeed varying slots 3 and 5 tests $Q_4$ against $Q_2Y_1$ by (7), varying 1 and 3 tests $Q_2$ against $Y_5Q_4$, and varying 1 and 5 tests the last product against the identity. Conversely these equations kill all three mixed blocks.

For the rest of this subsection assume $Q_3\ne0$. Then $\operatorname{rank}Q_2=m-1$ and $\operatorname{rank}Q_3=1$ since $Q_3Q_2=0$. Use the splitting $R_i,F_i,C_i$ of Section 6. Here $V_0=F_0$, $\dim F_1=1$, and $V_2/R_2$ is a line. Let $A=Y_1:F_0\to F_1$ and $J_5=Y_5|_{F_4}$, both nonzero by the projection lemma and (17). Identify the two lines $F_1,V_2/R_2$ with $\mathbb R$. Write $d$ for the scalar induced by $Y_2|_{F_1}$ modulo $R_2$. It is nonzero. Otherwise, with $P$ the projection onto $F_1$ along $C_1$, choose $B$ such that $Q_2B=Y_2P$. Put $P_s=P-sB$. The variations $(I-P_s)a_1,a_2P_s$ in slots 1 and 2 differentiate $\Phi$ to itself by the product rule and both are $o(s)$ since $PY_1=Y_1$, $Q_2P=0$ and $Y_2P=Q_2B$. This contradicts (8).

Identify $C_{i-1}$ with $R_i$ by $Q_i$, calling the pair $S_i$ in weight assignments. Now $F_2=0$ and $C_2,R_3$ are lines with the chosen scalar coordinate transported by $Q_3$. Write $f_4$ for the $F_4$ component of $Y_4|_{R_3}$ evaluated at one. We claim $f_4\ne0$.

Indeed suppose it vanishes. We simplify $Y$ modulo orbit tangents. A map at vertex 2 from $R_2$ to $C_2$ removes the $R_3$ component of $Y_3|_{R_2}$ through $-Q_3B_2$, changing only the $C_1\to C_2$ block in slot 2. A vertex 1 tangent into $C_1$ removes the whole $R_2$ output of $Y_2$ through $-Q_2B_1$ without changing slot 1. Now a constant shear at vertex 1 adding a map $C_1\to F_1$ fixes $Q$ and removes the $C_1\to C_2$ block by precomposition with its inverse, since $d\ne0$. It fixes $Y_1$. As a constant stabilizer action it preserves the possibility of (10) by conjugation.

A vertex 3 map on $R_3$ into $R_3\oplus F_3$ removes those outputs of $Y_3|_{C_2}$ without affecting $Q_4$ on the left of the map. A vertex 4 map on $R_4$ removes the $C_3$ input of $Y_4$, invisible to slot 5. A vertex 3 map from $F_3$ to $C_3$ removes the $R_4$ output on $F_3$ without changing slot 3. By (17), $Y_3|_{R_2}$ has no $C_3$ output. The only possible remaining blocks therefore go along
$$
 S_2\longrightarrow F_3\longrightarrow F_4\longrightarrow F_0
 \longrightarrow F_1\longrightarrow S_3\longrightarrow S_4.
$$
The last edge represents $C_2\to C_3$ or $R_3\to R_4$. Consecutive integer weights along this list fix $Q$ infinitesimally and raise every remaining block by one, contradicting (10).

### 8.2. Slow equations and the trace at an endpoint limit

We distinguish a fixed chart used for comparing starts from coordinates centred at an individual $q$. In the latter use (6) before orbit straightening, and then apply the correction of Section 2 to the slow coordinates of that chart. Write $\widehat u,\widehat b$ for the centred slow and fast coordinates, $\widehat w$ for the corrected slow coordinate and $\widehat H$ for its Schur complement. In the rest of this subsection $w$, $H$ and $Dw(q)|_E$ stand for $\widehat w$, $\widehat H$ and $D\widehat w(q)|_E$. In Section 8.3 the fixed chart, with its own corrected coordinate $w$ and matrix $H$, is used again; the centred coordinates enter there only through $\widehat u$ on the surface $b=0$. Identify corrected slow displacements with $E$ by the inverse of $Dw(q)|_E$. This makes the slow matrix at $q$ the identity. Indeed $Dw(q)Db(q)^T=0$ by the correction, hence $Dw(q)|_E$ times its transpose is $H(w_*)$. Write the resulting displacement as $v=x_E+y_E$, the orthogonal decomposition into $X$ and $E\cap X^\perp$. In these coordinates the slow polynomial is
$$
 \mathcal P(v)=\mathcal P_3(y_E)+\mathcal P_4(v)+\mathcal P_5(v),
 \qquad \mathcal P_j(v)=p_j(Da(q)v).
$$
This follows because $\widehat w=\widehat u$ on $\widehat b=0$ and the final identification is linear. We have $v=sV+o(s)$ and $y_E=o(s)$. By the convolution proof of (15), $\widehat b=o(s^2)$. Put $h_E=|y_E|+s^2$. The Hessian at $v$ is $O(h_E)$ and $|\nabla\mathcal P(v)|=O(|y_E|^2+s^3)$. Integrate the $\mathcal Q_b$ estimate of (3) from $0$ to $\widehat b$ at fixed corrected slow coordinate. The identified metric at zero fast coordinate is $I+O(s)$, so
$$
 v'=-\nabla\mathcal P(v)+O\big(s|\nabla\mathcal P(v)|+|\widehat b|(h_E+|\widehat b|)\big). \tag{18}
$$
This error is $o(s^3)$. It is also $O(sg)$ because $|\widehat b|$ and the gradient at the uncorrected displacement are $O(g)$ by the inverse coordinate differential, and changing to $v$ costs $O(|\widehat b|)$ in the gradient by the bounded Hessian. As in Section 7 the two transverse differentials on $E$ have the same kernel $X$ and are onto, and both annihilate $E^\perp$ by correction. Thus after an invertible linear identification the transverse coordinates differ by $O(s^2)$, proving $h_E\asymp h=|y|+s^2$ along the tail.

Here the strict gap matters. The coordinate functionals on $E$ of the two endpoint arrows are mutually orthogonal between groups and orthogonal to the interior arrow functionals. Indeed $W_1$ kills the discarded inputs since it has the same rank and kernel as the product, and $W_5$ has image equal to the retained output space. The linear conditions defining $E$ are the vanishing variations of $F_{12},F_{21},F_{11}$, respectively involving only the discarded columns of layer 1, only the discarded rows of layer 5, and neither of these two groups. Thus $E$ splits orthogonally into the corresponding three groups. The first arrow differential is the lower block of the discarded columns times $T_0^T$ since $\beta_{W_1}=0$. The last is $\delta(W_5)_{22}-\delta(W_5)_{21}\beta_{W_5}$ since $S_{W_5}=0$ and the prefix slope vanishes. The interior formulas involve neither group since prefix slopes use only the retained input columns. This proves the orthogonality.

The cubic Hessian has trace zero on $E$ at every argument since each mixed block in the cubic uses two different groups. For the quartic at $V$, both endpoints must vary in every monomial. The terms keeping $Q_2$ or $Q_4$ vanish on $X$ by (17), even after differentiation at $V$ in any direction with zero endpoint variations. Their Hessians at $V$ have zero trace. Each term differentiated in an endpoint pairs different groups, and the interior pair leaves the vanishing endpoint product $Q_2Y_1$ or $Y_5Q_4$. If $Q_3=0$ we obtain
$$
 \mathcal P_4|_X=0,\qquad \operatorname{tr}D^2\mathcal P_4(V)=0 .
$$
If $Q_3\ne0$, use $d,A,J_5,f_4$ also as linear functions of the arrow variations induced from $E$, taking the indicated block projections. On $X$ the remaining term is
$$
 \mathcal P_4=-d\,A J_5 f_4 .
$$
Indeed $Q_3$ kills $R_2$, sends the quotient line to $R_3$, and $Y_5$ kills $R_4$. The same expression computes derivatives at $V$ in directions with both endpoints fixed. Freeze $A,J_5$ at $V$ and define the scalar functional $u_4=-A(V)J_5(V) f_4$ on $E$. Let $D_d,D_u$ be the Riesz vectors in $E$ of $d,u_4$ respectively. The only possible trace comes from differentiating in slots 2 and 4, giving
$$
 \operatorname{tr}D^2\mathcal P_4(V)=2\langle D_d,D_u\rangle.         \tag{19}
$$

Projecting (18) onto $X$ kills the cubic gradient, giving $x_E'=-s^3(\operatorname{proj}_X\nabla\mathcal P_4(V)+o(1))$. When $Q_3\ne0$ this leading vector is nonzero: varying $J_5$ alone on $X$ gives $-d A(\delta J_5)f_4$, nonzero for a suitable variation since $d,A,f_4$ are nonzero and $Da(q)|_E$ is onto. Integration as in Section 7, now using $x_E/s\to V$, gives
$$
 \operatorname{proj}_X\nabla\mathcal P_4(V)=\lambda V,\quad
 \lambda=4\mathcal P_4(V)>0,\qquad s\sim(2\lambda t)^{-1/2}.          \tag{20}
$$

### 8.3. Projected volume and time spent near a given Hessian

Use one fixed orbit chart of Section 7 and fixed small convex boxes therein, with countably many choices covering all relevant limits. We give details because the full physical volume contracts rapidly in the fast directions. Start at an integer time, reset the time origin there, and consider only trajectories staying in the box. On each initial slice of constant $b$, projection onto $w$ at any later time is injective with transported fast slope bounded by a fixed small number $\alpha$. Indeed on the box $\mathcal F_b$ has symmetric part at most $-\kappa I$ and the other three derivative blocks in (3) and $\mathcal Q_w$ can be made arbitrarily small. For differences on $|\Delta b|=\alpha|\Delta w|>0$ the derivative of $|\Delta b|-\alpha|\Delta w|$ is at most
$$
 (-\kappa\alpha+\varepsilon(1+\alpha+\alpha^2))|\Delta w|<0
$$
if all three small blocks have norm at most $\varepsilon$. The same calculation holds for variational vectors. This proves both properties by first exit and uniqueness. Use open boxes for finite-time maps, shrinking to smaller closed boxes for the tails if needed.

Write $S$ for the derivative of $b$ with respect to the transported $w$ on this graph. The variational equations give
$$
 S'=\mathcal F_b S+\mathcal F_w-S(\mathcal Q_w+\mathcal Q_b S).
$$
For detail, let $B_t,W_t^{\rm slow}$ denote the derivatives of the two coordinate components at time $t$ with respect to the initial slow variables on the slice. The cone estimate gives $|B_t u|\le\alpha|W_t^{\rm slow}u|$ for each vector $u$. If the right side is zero then the full variational vector vanishes, so $u=0$ by invertibility of the flow differential. Thus $W_t^{\rm slow}$ is invertible, $S=B_t(W_t^{\rm slow})^{-1}$ and
$$
 (W_t^{\rm slow})'=(\mathcal Q_w+\mathcal Q_b S)W_t^{\rm slow}.
$$
Differentiating the expression for $S$ gives the displayed equation. The initial slow derivative is the identity, so its determinant remains positive.

Along a surviving tail $D^2f(w)=O(h)$, $Df(w)=O(h^2+s^3)$ and $h=|y|+s^2=o(s)$. By (15) and $u-w=O(|b|)$ the fixed chart gives $g=O(|b|+|Df(w)|)=o(s^2)$ and $|b|\le Cg$. By (3) all three small derivative blocks are $O(h)$. The graph slope bounds the operator norm of $S$, hence also bounds its Frobenius norm up to a dimension factor. In the Riccati equation the terms other than $\mathcal F_b S$ thus have Frobenius norm $O(h)=o(s)$. Taking the Frobenius inner product with $S/|S|$ gives $(|S|)'\le-\kappa|S|+o(s)$ with the upper right version at zero. Section 7's exponential comparison with $k=1$ gives $S=o(s)$.

Differentiation of the positive determinant gives
$$
 (\log J_t)'=\operatorname{tr}(\mathcal Q_w+\mathcal Q_bS)
 =-\operatorname{tr}(H(w_*)D^2f(w))+O(sh+g).
$$
Indeed $H(w)-H(w_*)=O(s)$, $\mathcal Q_b S=O(sh)$ and $h^2+s^3=O(sh)$. We next show
$$
 \operatorname{tr}(H(w_*)D^2f(w))=\operatorname{tr}D^2\mathcal P(v)+O(sh+g).
$$
Both errors are $o(s^2)$.

Let $(\widehat b,\widehat u)$ be the coordinates (6) centred at $q$, before orbit straightening and before correction, so that $\widehat u$ contains the arrows as linear coordinates and the slow potential is the exact polynomial $\mathcal P$ of Section 8.2. Let $\widehat v=(D\widehat u(q)|_E)^{-1}(\widehat u-\widehat u_*)$. On the fixed surface $b=0$ of the fixed chart put $\widehat b(w)=\widehat b(0,w)$ and $\widehat v(w)=\widehat v(0,w)$. The surface $b=0$ is tangent to $E$ at $q$ and $w$ restricted to it has differential $Dw(q)|_E$, so $L_0:=D\widehat v(q)=(Dw(q)|_E)^{-1}$, where $w$ is the corrected coordinate of the fixed chart. By $Dw(q)Db(q)^T=0$ we have $Dw(q)|_E\,(Dw(q)|_E)^T=H(w_*)$, hence $L_0H(w_*)L_0^T=I_E$.

Differentiate $\tfrac12|b|^2+f(u)=\tfrac12|\widehat b|^2+\mathcal P(\widehat v)$ at $b=0$ holding the uncorrected $u$ fixed. The left derivative vanishes. Since the two fast differentials have kernel $E$ at $q$, $\partial_b\widehat b$ is invertible there and nearby. Thus on this surface, where $w=u$,
$$
 \widehat b(w)=M(w)\nabla\mathcal P(\widehat v(w)),\quad
 M=-(\partial_b\widehat b)^{-T}(\partial_b\widehat v)^T,\qquad
 f(w)=\tfrac12|\widehat b(w)|^2+\mathcal P(\widehat v(w)).
$$
All the surface maps here are smooth with bounded derivatives through order two locally. At the actual trajectory point, the uncorrected gradients in both charts are bounded by $Cg$ by the inverse coordinate differentials. In particular both fast coordinates are $O(g)$. Moving to $(0,w)$ costs $O(|b|)$ in physical space, and removing the centred correction at the trajectory point costs $O(g)$. Thus $\widehat v(w)-v=O(g)$ and $|\widehat b(w)|+|\nabla\mathcal P(\widehat v(w))|=O(g)$. Here $g=o(s^2)$ follows directly in the fixed chart from (15), $|Df(w)|=o(s^2)$ and $u-w=O(|b|)$.

The cubic radical and $h_E\asymp h$ give $\|D^2\mathcal P(v)\|=O(h)$. Its change at $\widehat v(w)$ is $O(g)$ by bounded third derivatives. Differentiating the multiplier formula therefore gives $D\widehat b=O(g+h)$. Differentiating the surface identity twice gives
$$
 D^2f=D\widehat b^TD\widehat b+\sum_i\widehat b_iD^2\widehat b_i+
 D\widehat v^T D^2\mathcal P(\widehat v)D\widehat v+
 \nabla\mathcal P(\widehat v)\cdot D^2\widehat v .
$$
The first term costs $O(h^2+g^2)=O(sh+g)$ since $h=o(s)$, and the second and fourth cost $O(g)$. Using $D\widehat v=L_0+O(s)$ in the third gives
$$
 D^2f=L_0^TD^2\mathcal P(v)L_0+O(sh+g).
$$
Multiplying by $H(w_*)$, taking traces and using $L_0H(w_*)L_0^T=I_E$ gives the asserted trace formula.

We require a sharper error when $Q_3=0$. In the preceding estimates each $o(s^2)$ error is bounded by
$$
 C(s h+|b|+g).
$$
Indeed $D^2f$ and $D^2\mathcal P$ are $O(h)$, gradients are $O(h^2+s^3)$, $S=O(s)$, and the argument change between corrected and uncorrected coordinates costs $O(|b|+g)$ since each fast coordinate is $O(g)$. The squared derivative of $\widehat b$ costs $O(h^2+g^2)$ by the same differentiated equation. Since the trace of the quartic Hessian vanishes on the **whole** radical when $Q_3=0$ by (17), its value at $v$ is $O(s|y_E|)$ and the quintic Hessian costs $O(s^3)$. We have proved
$$
 \begin{array}{ll}
 -(\log J_t)'=2s^2\langle D_d,D_u\rangle+o(s^2) & (Q_3\ne0),\\
 |(\log J_t)'|\le C(sh+g)&(Q_3=0).
 \end{array}                                                     \tag{21}
$$

We next prove a residence estimate. Put
$$
 D_*(t)=1+\log(2+t)+\int_0^t |(\log J_u)'|\,du .
$$
Outside a null set there is a constant $C$ along each surviving trajectory with the following property at every sufficiently large integer $j$. For any interval beginning at $j$ on which
$$
 |y(t)-y(j)|\le\eta h(j),\qquad |w(t)-w(j)|\le\eta\sqrt{h(j)},
 \qquad |b(t)|\le\eta h(j),                                      \tag{22}
$$
its duration is at most $CD_*(j)/h(j)$, for some fixed small $\eta>0$ along the trajectory.

Here is the proof. In the fixed chart (12), (14) and compactness in (16) show that the symmetric matrix
$$
 -H(w_*)^{1/2}D^2 f(w(j))H(w_*)^{1/2}/h(j)
$$
is bounded and has largest eigenvalue bounded below by a positive constant. Fix upper and lower bounds from a countable list. There is also a fixed bound $|x(j)|\le C\sqrt{h(j)}$ since $x=O(s)$. By (5) with constant coefficients, the Hessian changes on (22) by at most $C\eta h(j)+o(h(j))$. Indeed the linear term changes by $O(\eta h(j))$ and the quadratic one by $O(\eta\sqrt{h(j)}\sqrt{h(j)})$. Also $|Df|=o(h(j))$ there since $|y|=O(h(j))$, $|x|=O(\sqrt{h(j)})$. The same bounds hold with any fixed multiple of the tolerances. The positive definite matrices and their inverses are uniformly bounded on the box.

Work first on a fixed relatively compact convex parent box on which (3), the fast bound $-\kappa I$, the polynomial estimates and the bounds on $H,H^{-1},DH$ hold uniformly. Fix $K\ge1$ bounding $\|H^{\pm1/2}\|$. Fix rational $\beta,c_1>0$ and integer $M\ge1$. At an eligible centre $(b_c,w_c)$ allow a scale $h_c$ with
$$
 |x_c|\le M\sqrt{h_c},\quad |y_c|\le h_c,\quad |b_c|\le\eta h_c,\qquad
 A_c=-H_c^{1/2}D^2f(w_c)H_c^{1/2}/h_c,\quad
 \lambda_{\max}(A_c)\ge\beta,\quad \|A_c\|\le M ,
$$
where $H_c=H(w_c)$. Every tail in question eventually meets these bounds with $h_c=h(j)$ for suitable $\beta,M$ and any fixed $\eta>0$, by (15), (16) and continuity. Also $g=O(s^2)$ implies $|(1/s)'|\le C$, hence $s(j)\ge c_1/j$ eventually with a sufficiently small $c_1$, even after any fixed integer time shift.

For $\sigma\le h_c<2\sigma$, $\eta,\sigma\le1$, consider the convex region about the centre with radii $4\eta\sigma$ in $y,b$ separately and $4\eta\sqrt{2\sigma}$ in $w$, intersected with our box. In this region $x=O(\sqrt\sigma)$, $y=O(\sigma)$, $b=O(\eta\sigma)$. By (5) and the polynomial remainder, $Df=O(\sigma^{3/2})$ and
$$
 \|D^2f(w)-D^2f(w_c)\|\le C(\eta+\sqrt\sigma)\sigma .
$$
The linear term uses the $y$ radius and the quadratic one uses $(|x|+|x_c|)|x-x_c|$. The change of $H$ is $O(\sqrt\sigma)$. Thus for two solutions in the region, writing $d=H_c^{-1/2}\Delta w$, $l=\Delta b$, $A=(h_c/\sigma)A_c$, integration of (3) on chords gives
$$
 |d'-\sigma A d|\le\sigma(C(\eta+\sqrt\sigma)|d|+C|l|),\qquad
 (|l|)'\le-\kappa|l|+C\sigma|d|\quad(l\ne0).
$$
Fix one $C\ge1$ for these bounds on the parent box before reducing any tolerances.

Let $d_w=\dim w$ and $\Delta=\beta/(2d_w+2)$. Between $\beta/2$ and $\beta$ the at most $d_w$ eigenvalues of $A$ leave a gap $(L,U)$ of length at least $\Delta$. Project onto eigenvalues $\ge U$ and write $P,Z$ for the projected and complementary lengths. The projection has positive rank since $\lambda_{\max}(A)\ge\beta$. Choose $a>0$, then $\varepsilon_1>0$, with $E_1=2\varepsilon_1+Ca<\min(\Delta/3,\beta/4)$. Choose $\eta>0$ and then $\sigma_0>0$ so $C(\eta+\sqrt{\sigma_0})\le\varepsilon_1$ and $2C\sigma_0<\kappa a$. For $\sigma\le\sigma_0$ in $Z\le P$, $|l|\le aP$, $P>0$, one has
$$
 P'\ge(U-E_1)\sigma P\ge\beta\sigma P/4,\qquad
 Z'\le(L+E_1)\sigma P<P'\quad(Z=P).
$$
At $|l|=aP$ we have $(|l|)'\le(-\kappa a+2C\sigma)P<0$. These inequalities give forward invariance while both solutions stay in the region.

Now fix $\alpha>0$ with $K\alpha\le a$ and $\varepsilon$ with $\varepsilon(1+\alpha+\alpha^2)<\kappa\alpha$. Use countably many smaller open convex boxes where the three small blocks have norm at most $\varepsilon$, covering the base since these blocks vanish there. Fix one box and one integer reset time and use the graph and $J$ constructed from that time onward. The estimates on the parent box persist. All these choices can be made once per countable set of bounds. No time origin is changed during the following sum.

For each integer $j\ge2$ subdivide this box into cubes of side $j^{-4}$ and take dyadic $\sigma\le\sigma_0$ with $2\sigma>c_1^2/j^2$. There are at most $Cj^{4(\dim b+d_w)}(1+\log j)\le Cj^k$ pairs, with $k=4(\dim b+d_w)+1$. For each pair admitting an eligible centre in the cube with $\sigma\le h_c<2\sigma$, choose one once for all initial fast slices, and fix its region and gap. The cube diameter is $o(\eta\sigma)$ uniformly. Thus any stay (22) starting in that cube at such a scale lies in this region for large $j$. For $b$ use $|b(t)|+|b_c|\le4\eta\sigma$.

For each pair and integer $v_0\ge0$ set $T=C'(1+\log j+v_0)/\sigma$. Use the enlarged event of staying in the open box through $j+T$, in the fixed closed radius constraints throughout $[j,j+T]$, with
$$
 v_0\le\int_0^j|(\log J_u)'|\,du<v_0+1 .
$$
There is no test on the limit or on $h$ in this event. Staying in the open box on a compact time interval is open by continuous dependence. On this domain the Jacobian integral is continuous by smooth dependence and positivity, and the closed constraints can be tested at rational times and endpoints. These are Borel events jointly in the initial $(b,w)$.

Fix the initial $b$. On the open domain of stays through $j$ the map from initial $w$ to $w(j)$ is injective with positive determinant, hence a diffeomorphism onto its open image. Images of our slice events are therefore Borel. In $H_c^{-1/2}w(j)$ fix the complementary projection. For distinct points of this fibre in the image we have $Z(j)=0$, $P(j)>0$ and $|l(j)|\le\alpha K P(j)\le aP(j)$ by the transported graph bound. Thus
$$
 P(j)\le P(j+T)e^{-\beta\sigma T/4}\le C e^{-\beta\sigma T/4}. \tag{23}
$$
This bounds the fibre diameter. Its volume is bounded by the same order since the projection rank is at least one. The complementary range is bounded and the linear coordinate change costs a bounded factor. Fubini gives projected volume at most $Ce^{-\beta\sigma T/4}$. Since $J_0=1$, the inverse change costs at most $e^{v_0+1}$. Integrate also over the bounded initial $b$ range and sum over the pairs to get
$$
 Cj^{k-A_0} e^{(1-A_0)v_0},\qquad A_0=\beta C'/4 ,
$$
absorbing the constant exponential factor. Fix $C'$ with $A_0>k+2$. Both sums converge, so the limsup is null. A surviving tail eventually avoids all these events. A stay of duration at least $T$ would be included in one, using its own integral bin. Thus its duration is at most $2C'D_*(j)/h(j)$ since $h(j)<2\sigma$. Countably many boxes, bounds and integer reset times suffice, and pulling back by the finite-time maps preserves nullity.

### 8.4. An integral consequence

On a time interval $I$ where $s$ is comparable to a small number $R$, write $D_I=\sup_I D_*$.

Discard initial and final fractions of a unit interval, costing $O(R^2)$. On a unit interval the coordinate displacement is $o(h)$ relative to its starting value. Indeed $g\le C(|b|+|y|^2+s^3)=o(h)$, and $|h'|\le Cg$ almost everywhere, so integration of $|(\log h)'|=o(1)$ gives uniform comparability and the displacement assertion. At an integer start $j$ stop at the first subsequent integer where either slow bound in (22) with half the tolerance fails, or at the last available integer. Throughout this piece (22) holds for late times: before the last step $h(t)\le C h(j)$ from the $y$ bound and $s(t)\asymp R$, and the unit-step estimate covers that step. The fast bound follows from (15). Thus the duration is at most $CD_I/h(j)$ and the integral costs at most $CD_I h(j)$. Charge $h(j)$ on a failed bound to $C\int|y'|$ or $C\sqrt{\sup_I h}\int |w'|$ over that piece, respectively. Restart at the stopping integer. Summing gives
$$
 \int_I h^2\,dt\le C D_I\left(\int_I |y'|\,dt+
                 \sqrt{\sup_I h}\int_I |w'|\,dt+\sup_I h\right)+O(R^2). \tag{24}
$$
Only the last unfinished piece needs the $\sup_I h$ term. In particular $\ell\sim s$ gives $\int_I h^2=o(R)D_I+O(R^2)$, because $\sup_I h=o(R)$ and $\int_I|y'|=o(R)$. For the latter, $\int_I g\le C R$ and
$$
 \int_I |W'+gV|^2/g=2\int_I(g+\langle W',V\rangle)=o(R)
$$
by subtracting endpoint values of $\ell-\langle W-q,V\rangle=o(s)$. Cauchy–Schwarz and $Dy(q)V=0$ give the assertion.

### 8.5. Nonzero middle arrow

Assume $Q_3\ne0$. Equations (20) and (21) give $D_*(t)=O(\log t)$. On $[T/2,4T]$ put $R=T^{-1/2}$. Then $s\asymp R$ and (24) gives $\int h_E^2=O(R\log T)$ there. Select endpoints in $[T/2,T]$ and $[2T,4T]$ with $h_E=O(R^{3/2}\sqrt{\log T})$ by averaging. On the intervening interval consider
$$
 \mathcal B=\mathcal P(x_E+y_E)-\mathcal P(x_E).
$$
At the endpoints $|\mathcal B|\le C(|y_E|^3+R^3|y_E|)=O(R^{9/2}(\log T)^{3/2})$. Its $x_E$ derivative is $O(R^2|y_E|)$ since the cubic is independent of $x_E$. Its $y_E$ gradient equals $-y_E'$ plus the projected error in (18), of size $O(R^2 h_E+R^4)$ since $|y_E|\le CR$ and $b=o(R^2)$. Also $|x_E'|=O(R^3)$. Differentiation and $ab\le(a^2+b^2)/2$ give
$$
 \mathcal B'\le-\tfrac12|y_E'|^2+C(R^4 h_E^2+R^8+R^5 h_E).
$$
Write $I'$ for the intervening interval and $L_T=\log T$. Its duration is $O(R^{-2})$, so $\int_{I'}h_E=O(R^{-1/2}\sqrt{L_T})$. The integrated errors are respectively $O(R^5L_T)$, $O(R^6)$ and $O(R^{9/2}\sqrt{L_T})$. Including both endpoint values of $\mathcal B$ gives
$$
 \int_{I'}|y_E'|^2=O(R^{9/2}L_T^{3/2}),\qquad
 \int_{I'}|y_E'|=O(R^{5/4}L_T^{3/4}).
$$
The second bound plus the first endpoint estimate gives the same order for $\sup_{I'}h_E$. On $I=[T,2T]$ the corrected transverse differentials at $q$ agree up to an isomorphism on $E$ and kill $E^\perp$, hence $|y'|\le C(|y_E'|+sg)$. Since $\int_I g=O(R)$ the extra cost is $O(R^2)$. Also $\int_I|w'|=O(R)$. By (24) and $h_E\asymp h$,
$$
 \int_I h_E^2\le C L_T(R^{5/4}L_T^{3/4}+R^{13/8}L_T^{3/8}+R^2)+O(R^2)=o(R).
$$

Integrate (18) on $I$. The cubic gradient costs $O(\int_I h_E^2)=o(R)$, the quintic costs $O(R^2)$ and the error costs $o(R)$ by $o(s^3)$ uniformly on late tails. Thus
$$
 v(T)-v(2T)=\nabla\mathcal P_4(V)\int_I s^3+o(R).
$$
Its projection on $X$ has right side $\lambda V\int_I s^3+o(R)$ by (20), while the difference of the two left sides is $o(R)$ by $y_E=o(s)$. Since $\int_I s^3\asymp R$ is positive, division gives
$$
 \nabla\mathcal P_4(V)=\lambda V
$$
on the entire kernel. By endpoint orthogonality the directions $D_d,D_u$ have both endpoint variations zero. Pairing with them gives, with $d,u_4$ evaluated at $V$,
$$
 \lambda d=|D_d|^2u_4+\langle D_d,D_u\rangle d,\qquad
 \lambda u_4=\langle D_d,D_u\rangle u_4+|D_u|^2d.
$$
Both scalars are nonzero since their product is $\lambda/4$. The vectors are independent by surjectivity onto the different slots. Solving and using strict Cauchy–Schwarz gives
$$
 \lambda=\langle D_d,D_u\rangle+|D_d||D_u|>2\langle D_d,D_u\rangle
$$
since the other root is negative. By (20) and (21),
$\lim(-\log J_t)/\log t=\langle D_d,D_u\rangle/\lambda<1/2$.

At times $t=2^j$ the corrected slice coordinate $\xi=x+y$ is $O(t^{-1/2})$ by (20), and $\dim\mathcal S\ge1$. Group by integer bounds on this constant and by rational $\gamma<1/2$ with $J_t\ge t^{-\gamma}$ eventually. The projected volume in the bounded box with this restriction on $\xi$ is at most $C t^{-1/2}$ by integration in one transverse coordinate. Its initial volume on each fast slice is at most $Ct^{\gamma-1/2}$ by injectivity and the Jacobian bound. These bounds are summable at the indicated times. Fubini, countable unions and time pullbacks exclude the case.

### 8.6. Zero middle arrow

Now $Q_3=0$. We prove this case separately. Only the vanishing of the quartic on the radical and the trace bounds will be needed.

Use consecutive intervals $I_R$ defined by $R/2\le\ell(t)\le R$ for $R=2^{-j}$ tending to zero. Then $s\asymp R$. Their durations are at most $CR^{-3}$, since $g\ge c_2 e^{4/5}\ge c_3\ell^4$ by Section 4. In particular the end times are $O(R^{-3})$ by summing a geometric progression. Write $D_R=\sup_{I_R}D_*$. From (21), $h\ge s^2$, and (24),
$$
 D_R-D_{2R}\le \log\frac{2+\sup I_R}{2+\inf I_R}
                + C R+C R^{-1}\int_{I_R} h^2
 \le \log\frac{2+\sup I_R}{2+\inf I_R}+O(R)+o(1)D_R .
$$
Thus for every $\epsilon>0$, $D_R=O(R^{-\epsilon})$. Indeed absorb the last term with a multiplier at most $2^{\epsilon/2}$ for sufficiently small $R$, iterate, and bound the sum of the nonnegative logarithmic increments by $O(1+|\log R|)$. In particular
$$
 \int_{I_R} h_E^2\le C_\epsilon R^{1-\epsilon}.                      \tag{25}
$$
In this subsection constants may depend on the given trajectory. Fix $\epsilon=1/100$.

Since $\mathcal P_4$ vanishes on $X$, its projected gradient there vanishes. Equation (18) therefore gives $|x_E'|\le C R^2 h_E$ on the interval. The change in $x_E$ between the endpoints has norm asymptotic to $R/2$ since $x_E/\ell\to V$. Cauchy–Schwarz with (25) shows that the duration is at least $c_4 R^{-3+\epsilon}$. In each such interval choose a point at which simultaneously
$$
 h_E\le C R^{2-\epsilon},\qquad g\le C R^{4-\epsilon}.               \tag{26}
$$
This follows from (25) and $\int g=R/2$ by choosing each threshold large enough that its failure occupies less than one third of the interval.

Let $G_4(x_E)=\operatorname{proj}_{E\cap X^\perp}\nabla\mathcal P_4(x_E)$, a cubic vector polynomial on $X$. Since the slow gradient in uncorrected coordinates is bounded by $Cg$, the same holds for $\nabla\mathcal P(v)$ by the $O(g)$ correction and bounded Hessian. Hence
$$
 |G_4(x_E)|\le C(g+h_E^2)
$$
by expanding the remaining terms, including $R^2|y_E|\le C h_E^2$. The excess $e=L-L(q)$ differs from $\mathcal P(v)$ by $O(g^2)$. Indeed the uncorrected centred slow displacement differs from $v$ by $O(g)$, its gradient is $O(g)$, the Hessian is bounded and the fast square is $O(g^2)$. At a point of (26), $G_4(x_E)=O(R^{4-2\epsilon})$, hence
$$
 e=\mathcal P_5(x_E)+O(R^{6-3\epsilon}).
$$
The cubic costs $O(R^{6-3\epsilon})$, the quartic costs $O(|G_4(x_E)||y_E|+R^2|y_E|^2)=O(R^{6-3\epsilon})$, the quintic change costs $O(R^{6-\epsilon})$, and $g^2=O(R^{8-2\epsilon})$. Since $\ell\asymp R$ and $x_E/\ell\to V$, divide the energy estimate by $\ell^5$ and the $G_4$ bound by $\ell^3$. Their errors tend to zero and $e/\ell^5$ is bounded below by a positive constant. This gives
$$
 \mathcal P_5(V)>0,\qquad G_4(V)=0.                                \tag{27}
$$

We now estimate the length in the transverse variables. Use the points of (26) in the preceding and following intervals $I_{2R},I_{R/2}$ as endpoints $t_-,t_+$, so that the intervening interval contains $I_R$. Set
$$
 \tau=R^3(t-t_-),\quad \zeta(\tau)=x_E(t)/R,\quad \upsilon(\tau)=y_E(t)/R,\quad
 z_R(\tau)=\upsilon(\tau)/R,\qquad T_R=R^3(t_+-t_-).
$$
In this calculation dots denote $\tau$ derivatives and $L^2$ norms are on $[0,T_R]$. We have $c_6 R^\epsilon\le T_R\le C$. The energy identity and the two endpoint estimates give
$$
 \int_0^{T_R}(|\dot \zeta|^2+|\dot \upsilon|^2)\,d\tau
 \le \mathcal P_5(\zeta(0))-\mathcal P_5(\zeta(T_R))+O(R^{1-3\epsilon}).     \tag{28}
$$
Indeed $Dv(q)$ is an isometry on $E$ and kills $E^\perp$, so $|v'|\le(1+CR)g$ throughout, and the change of scale divides $\int g^2$ by $R^5$. Thus both derivative norms are bounded. Equation (25) gives $\|z_R\|_{L^2}\le C R^{-\epsilon/2}$. Integrating $\frac{d}{d\tau}|\upsilon|^2=2\langle \upsilon,\dot \upsilon\rangle$ from the first endpoint gives $\sup|\upsilon|\le C R^{1/2-\epsilon/4}$.

The bound for $G_4$ and homogeneity give
$$
 \int_0^{T_R}|G_4(\zeta)|\,d\tau\le C\int_{t_-}^{t_+}(g+h_E^2)\,dt
 \le C R^{1-\epsilon}.
$$
The functions $\zeta$ are bounded and uniformly Hölder continuous with exponent $1/2$ by (28), hence so is $G_4(\zeta)$. Averaging on a one-sided interval of length $R^{2/3}$ at each point gives $\sup|G_4(\zeta)|\le C R^{1/3-\epsilon}$, since $T_R\ge2R^{2/3}$ for small $R$.

The $X$ component of (18) in these variables is
$$
 \dot \zeta=-\nabla_X\mathcal P_5(\zeta)-DG_4(\zeta)^T z_R+e_R,\qquad
 \|e_R\|_{L^2}\le C R^{1/3}.                                      \tag{29}
$$
Here $\nabla_X$ is the gradient of the restriction to $X$. To verify the error, expand the projected quartic gradient from $x_E$ in $y_E$. Its constant term is zero and its linear term is $DG_4(x_E)^T y_E$ by symmetry. The remainder is $O(R|y_E|^2)$. The quintic error is $O(R^3|y_E|)$. For the metric error in (18) use the sharper bound $O(Rg)$ from (3), $|\nabla\mathcal P(v)|\le Cg$, $|b|\le Cg$ and $h_E=O(R)$. After division by $R^4$ the three errors are bounded by $C(|\upsilon||z_R|+|\upsilon|+R g/R^4)$. Their $L^2$ norms have the claimed bound by the estimates above and $\int g^2\,dt=O(R^5)$.

To control the second term in (29) we use secants on short intervals. Partition $[0,T_R]$ into equal lengths $\delta$ between $R^{1/6}/2$ and $R^{1/6}$ by rounding the number of intervals upwards. On each interval let $b_R$ be its mean velocity $\Delta \zeta/\delta$, where $\Delta \zeta$ is final minus initial. Then $\int|b_R|^2\le\int|\dot \zeta|^2$. The oscillation of $\zeta$ on each interval is at most $C\sqrt\delta$. At any point of the interval, replace $DG_4(\zeta)$ inside the integral of $DG_4(\zeta)\dot\zeta$ by its value there. The change in the matrix is at most $C\sqrt\delta$ by bounded second derivatives. The original integral is the increment of $G_4$, so
$$
 |DG_4(\zeta)b_R|\le 2\sup|G_4(\zeta)|/\delta+
 C\sqrt\delta\,\delta^{-1}\int_{\text{interval}}|\dot \zeta|\,d\tau .
$$
The piecewise averages in this bound have bounded $L^2$ norm by Cauchy–Schwarz. Therefore
$$
 \left|\int\langle z_R,DG_4(\zeta)b_R\rangle\,d\tau\right|
 \le C R^{-\epsilon/2}(R^{1/3-\epsilon}/\delta+\sqrt\delta)
 =O(R^{1/20}).
$$
Also $\int\langle\nabla_X\mathcal P_5(\zeta),b_R-\dot \zeta\rangle=O(\sqrt\delta)$ by subtracting the gradient at the start of each interval and using zero mean of the difference. Pairing (29) with $b_R$ and integrating now gives
$$
 \int|\dot \zeta|^2\ge\int|b_R|^2
 =\mathcal P_5(\zeta(0))-\mathcal P_5(\zeta(T_R))+O(R^{1/20}).
$$
Subtract from (28). This yields $\int|\dot \upsilon|^2=O(R^{1/20})$, hence $\int_{I_R}|y_E'|\,dt=O(R^{1+1/40})$ by Cauchy–Schwarz. As in Section 8.5 the fixed $y$ satisfies the same length bound, and $\sup_{I_R} h=O(R^{3/2-\epsilon/4})$ by comparability and the bound on $\upsilon$.

Finally (24) with $D_R=O(R^{-\epsilon})$ gives $\int_{I_R}h^2=O(R^{1+1/40-\epsilon})$. But $h\ge s^2\ge c_7 R^2$ and the duration is at least $c_4 R^{-3+\epsilon}$. This forces $\int_{I_R}h^2\ge c_8 R^{1+\epsilon}$, impossible since $1/40>2\epsilon$. This completes the proof of the additional rank conclusion.

In particular, at depth five with a strict cutoff gap and $r_1=r_5=r$, any remaining bad limit must have $r_2,r_4\le n-2$. Since $r+r_2\ge n$, this is impossible for $r=1$. It is also impossible for $m=2$, since $Q_2,Q_4$ must both be nonzero. These are exclusions of starts up to null sets.

## References

[1] *Gradient flow of a three-layer linear network: almost every start converges to a global minimizer.* [PROOF.md](../linear-networks-three-layers/PROOF.md), 27 Dec 2026.

[2] *Gradient flow of a four-layer linear network with arbitrary widths: almost every start converges to a global minimizer outside the regime (E).* [PROOF.md](../linear-networks-four-layers/PROOF.md), 27 Dec 2026.

[3] *Gradient flow of square linear networks.* [PROOF.md](../linear-networks-any-depth/PROOF.md), 27 Dec 2026.
