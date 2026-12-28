# Gradient flow for deep linear networks

## 1. Statements and reduction of the data

Let $N\ge3$, let $d_0,\ldots,d_N$ and $m_0$ be positive integers and let
$$
 W_i\in\mathbb R^{d_i\times d_{i-1}},\qquad
 X\in\mathbb R^{d_0\times m_0},\qquad Y\in\mathbb R^{d_N\times m_0}.
$$
Give the weight space the sum of the Frobenius inner products $\langle A,B\rangle=\operatorname{tr}(A^TB)$. Write $|\cdot|$ for the resulting norm, also for vectors and single matrices, and $\|\cdot\|$ for the operator norm. Consider
$$
 L(W)=\tfrac12|W_N\cdots W_1 X-Y|^2,\qquad \dot W=-\nabla L(W).
$$
A start is the tuple $W(0)$. Nullity and almost every refer to Lebesgue measure in the indicated spaces. All times are forward times.

**Theorem 1.** For arbitrary $X,Y$, every solution exists for all $t\ge0$, is bounded, has finite length and converges to a critical point.

**Theorem 2.** For all widths and depths as above, if
$$
 \operatorname{rank}(YX^T)=\min(\operatorname{rank}X,d_N),
$$
almost every start converges to a global minimizer. In particular, for each $X$ this holds for almost every $Y$.

**Theorem 3.** For $N=3,4,5$, all widths and arbitrary $X,Y$, almost every start converges to a global minimizer.

The three-layer assertion is [1, Corollary 1]. For four layers [2, Theorem 1(c)] treats the matrix loss with target of rank $\rho$ outside regime (E). Theorem 3 includes (E), where $\rho\ge2$, both outer widths are at least $\rho+1$ and the hidden widths dominate $(2,3,3)$ or $(3,3,2)$ componentwise. It also treats the data metric below.

### Active variables and minimum value

Set $d=\operatorname{rank}X$. If $d=0$ the loss is constant, equal to $|Y|^2/2$, and the three conclusions hold. Otherwise take an orthogonal matrix $[U\ U']$ with the $d$ columns of $U$ spanning $\operatorname{im}X$. In the orthogonal coordinates $V=W_1U$, $V'=W_1U'$, the variable $V'$ is absent from the loss and remains constant. Define
$$
 Z=U^TX,\quad S=ZZ^T,\quad Q_X=Z^TS^{-1/2},\quad M=YQ_X,\quad
 G=W_N\cdots W_2V .
$$
Here $Z$ has full row rank, $S>0$, $Q_X^TQ_X=I$ and $Z=S^{1/2}Q_X^T$. The orthogonal splitting of the columns on the right by $Q_X Q_X^T$ and its complement gives
$$
 L=c_X+\tfrac12|F-M|^2,\qquad F=GS^{1/2},\qquad
 c_X=\tfrac12|Y(I-Q_XQ_X^T)|^2=\tfrac12(|Y|^2-|M|^2).
$$
Since $YX^T=MS^{1/2}U^T$ and $M=YX^TUS^{-1/2}$, the two ranks agree. Thus the hypothesis of Theorem 2 is precisely full row or full column rank of the $d_N\times d$ effective target. For fixed $X$, the map $Y\mapsto M$ is onto by taking $Y=M Q_X^T$. Failure of maximal rank lies in the zero set of a nonzero maximal minor polynomial in $Y$, hence is null.

Write $\rho=\operatorname{rank}M$ and $R=\min(\rho,d_1,\ldots,d_{N-1})$. Then
$$
 \min L=c_X+\tfrac12\sum_{j>R}\sigma_j(M)^2,
$$
with singular values in decreasing order. Indeed the attainable products $F$ are exactly the matrices of rank at most $\min(d,d_1,\ldots,d_N)$. The upper bound on rank follows by composition, and a rank-$k$ singular value decomposition factors through the first $k$ coordinates of each hidden space, with zeros on the other coordinates. Right multiplication of the first factor by $S^{-1/2}$ recovers $V$. The rank approximation formula [1, Section 2, T5] gives the stated minimum, including the positive additional error when a hidden width is below $\rho$.

The physical active variables are $B=(V,W_2,\ldots,W_N)$, with Euclidean metric. In algebraic variables $C_1=VS^{1/2}$, $C_i=W_i$ for $i>1$, the product is $F=C_N\cdots C_1$ and the squared line element is
$$
 |dC_1 S^{-1/2}|^2+\sum_{i=2}^N |dC_i|^2 .
$$
In any further coordinates $x$ with physical parametrization $B=\chi(x)$ the metric is $(D\chi)^TD\chi$ and the coordinate velocity is minus its inverse times $\nabla_x(L\circ\chi)$. This follows by the chain rule. In particular criticality is unchanged and at critical points Hessians transform by congruence. A null set of active starts lifts to a null set of all starts by Fubini's theorem and orthogonality.

### Proof of Theorem 1

In physical variables the replacement $(B_i,B_{i+1})\mapsto (D B_i,B_{i+1}D^{-1})$ preserves the product for every invertible $D$. Differentiation at $I$ in an arbitrary direction $A$ gives
$$
 0=\operatorname{tr}\big((B_i(\nabla_i L)^T-(\nabla_{i+1} L)^T B_{i+1})A\big).
$$
The coefficient of $A$ vanishes. Adding its transpose and substituting the flow shows that
$$
 B_{i+1}^TB_{i+1}-B_i B_i^T
$$
is constant for each $i$. Also $\dot L=-|\nabla L|^2$, so $F$ and $G=FS^{-1/2}$ remain bounded.

If $|B|$ were unbounded on the maximal forward interval, take times with $|B|\to\infty$ and a subsequence with $B/|B|\to A$ of norm one. Division of the conserved matrices by $|B|^2$ and of $G$ by $|B|^N$ gives
$$
 A_{i+1}^TA_{i+1}=A_iA_i^T,\qquad A_N\cdots A_1=0.
$$
Taking traces gives equal, positive layer norms. For a unit right singular vector $v_0$ of $A_1$ with singular value $b>0$, $v_1=A_1v_0/b$ is unit and $A_2^TA_2v_1=b^2v_1$. Repetition gives $A_N\cdots A_1v_0=b^Nv_N$ with $|v_N|=1$, a contradiction. Boundedness gives continuation for all forward time by local existence on a neighbourhood of the compact orbit closure. The loss is analytic on the whole physical space, so the compact-trajectory assertion of [1, Section 2, T1] gives convergence to a critical point and finite length. Reinstating $V'$ preserves both. $\square$

### Flow and measure

From now on $W$ denotes the active physical tuple and the active input width is $d$. Constants $c,C>0$ in local estimates may change from line to line. A critical point above the minimum is called bad. A strict saddle is a critical point with a negative Hessian eigenvalue. The active loss is a nonconstant polynomial, since products of arbitrarily large norm occur. Stationary starts lie in the zero set of a nonzero partial derivative and are null.

Each time map $\Phi_t$ is a smooth diffeomorphism onto an open image by uniqueness, smooth dependence and local backward solution along each finite orbit segment. Its inverse, like a smooth change of coordinates, is Lipschitz on a countable cover by small balls. Thus null sets have null preimages. At a strict saddle $q$, $D\Phi_1(q)=\exp(-D^2L(q))$ has an eigenvalue greater than one. By [1, Section 2, T3] for this smooth diffeomorphism onto its image, in some ball about $q$ all starts whose nonnegative integer iterates stay in the ball lie on an embedded $C^1$ manifold of positive codimension. Take a countable subcover of the strict saddles by the corresponding half-radius balls. Convergence puts an integer tail in a larger ball, so the integer-time preimages of these null manifolds suffice.

We use [5, Theorem 1.1] in the form quoted in [4, Section 6]. Let $U\subset\mathbb R^k$ be open, and let $f\in C^1(U,\mathbb R)$ and $A\subset U$ be definable in an o-minimal structure. If $I$ is an interval with nonempty interior and $\theta\in C^1(I,U)$ solves $\theta'=\nabla f(\theta)$, then $\theta^{-1}(A)$ is a finite union of intervals and points. Here $U$ is the entire physical space, the potential is the polynomial $-L$, the structure is semialgebraic with real parameters and the interval is $[0,\infty)$. Thus membership in every semialgebraic set eventually stabilizes. We call this property tameness. An eventually defined semialgebraic scalar observable has an extended limit, since otherwise a rational level strictly between its lower and upper limits would violate stabilization. This applies also to derivatives along the field wherever the observable is smooth and semialgebraic, by the difference quotient definition and quantifier elimination.

## 2. Coordinates near a bad critical point

### Retained singular values

Work first in algebraic variables. Let $\Pi$ project orthogonally onto the image of $C_N\cdots C_2$ and $\Theta$ onto the row space of $C_{N-1}\cdots C_1$. The first and last partial derivatives at a critical point give
$$
 (C_N\cdots C_2)^T(F-M)=0,\qquad
 (F-M)(C_{N-1}\cdots C_1)^T=0.
$$
Since $\Pi F=F=F\Theta$, these equations yield $F=\Pi M=M\Theta$. In particular $M=0$ implies that every critical point minimizes. Also $\Pi MM^T=M\Theta M^T$ is symmetric, so $\Pi$ commutes with $MM^T$. On each positive eigenspace of $MM^T$ choose an orthonormal basis diagonalizing $\Pi$. Pair each vector $u$ there with $M^Tu/\sigma$ for eigenvalue $\sigma^2$, and complete on the null spaces. In these bases at the point in question
$$
 F_*=\operatorname{diag}(\Lambda,0),\qquad
 M=\operatorname{diag}(\Lambda,T),\qquad T=\operatorname{diag}(D,0).
$$
Here $\Lambda=\operatorname{diag}(s_1,\ldots,s_r)$ lists the retained positive singular values, $r=\operatorname{rank}F_*$, and $D=\operatorname{diag}(t_1,\ldots,t_m)$ lists the omitted positive values, $m=\rho-r$. Zero blocks may be rectangular. At a bad point $m>0$.

### Product coordinates

The following construction gives the rectangular, arbitrary-depth version of [2, Propositions 4.4 and 4.6] and [3, Propositions 6.1 and 6.2]. Write $b_0=d-r$ and $b_i=d_i-r$ for $i\ge1$. Suppose first $r>0$. Each prefix $P_i=C_i\cdots C_1$ is injective on the retained input space at the centre, since the final product is injective there. At each hidden vertex choose an orthonormal basis starting with a basis of its image under the prefix. Each layer then takes the first $r$ coordinates isomorphically to the next first $r$ coordinates. All layer and prefix leading blocks are invertible and their lower left blocks vanish at the centre.

For any of these matrices $B$ write
$$
 B=\begin{pmatrix}I&0\\ \gamma_B&I\end{pmatrix}
 \begin{pmatrix}A_B&0\\0&\Delta_B\end{pmatrix}
 \begin{pmatrix}I&\beta_B\\0&I\end{pmatrix}.
$$
The coordinates are $A_B=B_{11}$, $\gamma_B=B_{21}A_B^{-1}$, $\beta_B=A_B^{-1}B_{12}$ and $\Delta_B=B_{22}-B_{21}A_B^{-1}B_{12}$. Use subscript $i$ for a layer. In multiplying layer $i$ by $P_{i-1}$ the inner triangular factors give
$$
 \begin{pmatrix}I+\beta_i\gamma&\beta_i\\ \gamma&I\end{pmatrix},
 \qquad \gamma=\gamma_{P_{i-1}} .
$$
Its lower Schur complement is $I-\gamma(I+\beta_i\gamma)^{-1}\beta_i=(I+\gamma\beta_i)^{-1}$ by multiplication. All inverses exist near the centre since $\gamma=0$ there. Outer lower and upper unit triangular factors leave the complement unchanged, and the block diagonals multiply it on the left and right by their lower blocks, as follows by substitution in the formula for $\Delta_B$. Thus
$$
 X_1=\Delta_1,\qquad X_i=\Delta_i(I+\gamma_{P_{i-1}}\beta_i)^{-1}\quad(i>1),
 \qquad \Delta_F=\Psi=X_N\cdots X_1.
$$
The $X_i$ are independent matrix coordinates of sizes $b_i\times b_{i-1}$. In detail, retain as $z$ all $A_i,\beta_i,\gamma_i$ except $A_N,\beta_1,\gamma_N$, replacing those three by
$$
 u=(u_{11},u_{12},u_{21})=(F_{11}-\Lambda,F_{12},F_{21}).
$$
Starting with $\Delta_1=X_1$, recover $\Delta_i=X_i(I+\gamma_{P_{i-1}}\beta_i)$ in order. The rightmost upper triangular factor containing $\beta_1$ leaves the first $r$ columns unchanged, so the prefix slopes used here are known without it. Neither $A_N$ nor $\gamma_N$ occurs in them. Now
$$
 F_{11}=A_N(I+\beta_N\gamma_{P_{N-1}})A_{P_{N-1}}
$$
determines $A_N$. With the two outer triangular factors removed let the resulting product be $F^0$. Then $F^0_{11}=F_{11}$ and
$$
 F_{12}=F^0_{12}+F_{11}\beta_1,\qquad
 F_{21}=F^0_{21}+\gamma_N F_{11}
$$
determine the remaining coordinates. This proves rational local invertibility. It gives the identity
$$
 L-c_X=\tfrac12|u|^2+\tfrac12|\Psi+w(u)-T|^2,\qquad
 w(u)=u_{21}(\Lambda+u_{11})^{-1}u_{12}.
$$
For $r=0$ take $X_i=C_i$ in the chosen bases and omit $u,z,w$.

### The slice at tied singular values

At the centre $u=0$, $\Psi=0$. Since $Dw(0)=0$, the $u$ Hessian consists of individual squares and the forms
$$
 x^2+y^2-2(t_j/s_i)xy,\qquad x=(u_{21})_{ji},\quad y=(u_{12})_{ij}.
$$
Indeed the quadratic contribution from the target is $-\langle T,u_{21}\Lambda^{-1}u_{12}\rangle$ in the loss. A pair with $t_j>s_i$ gives a strict saddle. At a bad point with positive semidefinite Hessian, therefore, all retained values dominate all omitted ones. If $r=R$ the minimum formula would give equality with the minimum. Thus $r<R$ and every $b_i$ is positive.

From here on the centre is a bad critical point with positive semidefinite Hessian. For each tie $t_j=s_i$ impose $x+y=0$ and use the induced Euclidean structure on this subspace of $u$. Introduce one parameter $\theta_{ji}$ for each such pair. On the input and output spaces separately form skew matrices $B_{\rm in},B_{\rm out}$ with entries $(r+j,i)$ equal to $\theta_{ji}$, opposite entries $-\theta_{ji}$ and all others zero. Put
$$
 O(B)=(I+B/2)(I-B/2)^{-1}.
$$
These matrices are orthogonal, with differential $B$ at zero in direction $B$. Since $B_{\rm out}M=MB_{\rm in}$, the corresponding $O_{\rm out},O_{\rm in}$ satisfy $O_{\rm out}MO_{\rm in}^T=M$. From a point of the slice form the tuple with last factor $O_{\rm out}C_N$ and first factor $C_1 O_{\rm in}^T$, leaving the others unchanged. This preserves the algebraic loss. Its product variation at the centre is $B_{\rm out}F_*-F_*B_{\rm in}$, giving $s_i\theta_{ji}$ in both entries of each tied pair. Thus the missing half-sums have an invertible diagonal derivative in the new parameters. The slice tangent space is exactly the kernel of their differential. The inverse function theorem now gives coordinates with $\theta$ adjoined to $z$. The loss formula uses the slice representative.

These charts are Nash, meaning analytic with semialgebraic graph. The parametrizations are rational on small boxes, and the graph of a local inverse is obtained by interchanging coordinates on such a graph. The resulting metric is the one in Section 1 with all basis changes, rotations and the first-layer transformation included in $\chi$. No invariance of this metric under the slice rotations is required.

The restricted $u$ Hessian is positive definite at the centre and uniformly so after shrinking. Since $L_u(0,z,X_1,\ldots,X_N)=0$ identically, integration of $L_{uu}$ on the segment from $0$ to $u$ gives $\langle L_u,u\rangle\ge c|u|^2$ for some $c>0$. Every nearby critical point has $u=0$, and its residual tuple is critical for $\tfrac12|\Psi-T|^2$. The endpoint argument above with $T$ in place of $M$ gives either $\Psi=0$ or $|\Psi|\ge\min_j t_j$. Shrinking excludes the latter. In particular all these critical points have the same loss.

### Residual Hessian

Use the block notation
$$
 X_1=[A\ P],\qquad X_N=\begin{pmatrix}J\\H\end{pmatrix},\qquad
 K=X_{N-1}\cdots X_2,\qquad
 f_0=\tfrac12|X_N K X_1|^2-\operatorname{tr}(ADJK).
$$
Here $A$ has $m$ columns and $J$ has $m$ rows. The remaining columns and rows correspond to null spaces of $T$. At $u=0$ the excess over the central value is $f_0$. Write
$$
 L_i=X_{N-1}\cdots X_{i+1},\qquad R_i=X_{i-1}\cdots X_2,\qquad
 K_i[B]=L_i B R_i,\quad 2\le i\le N-1,
$$
using identity empty products. Write $K_{ij}$ for replacement of two distinct slots by their variations.

**Lemma 1.** In this chart the positive semidefinite critical points are given by $u=0$ and
$$
 K=0,\qquad J K_i=0,\qquad K_i A=0,\qquad
 \operatorname{tr}(ADJ K_{ij})=0
$$
for all variations. At such points the quadratic form of $D^2 f_0$ is $|H\,dK\,P|^2$.

**Proof.** At a critical point $\Psi=0$. In variations $j$ of $J$ and $a_1$ of $A$ the Hessian is
$$
 |jKX_1|^2+|X_N K a_1|^2-2\langle D,jK a_1\rangle .
$$
Indeed the endpoint equations $(X_NK)^TT=0$ and $T(KX_1)^T=0$ give $JK=0$ and $KA=0$ by invertibility of $D$. Thus the two first product variations vanish on the leading rectangle, the only block where their supports could intersect.

In a positive semidefinite form every vector of zero quadratic value pairs to zero with every vector, by testing all scalar multiples. Thus $jKX_1=0$ implies $\langle D,jK a_1\rangle=0$ for every $a_1$, hence $jK=0$. Testing individual rows gives $\operatorname{im}(KX_1)=\operatorname{im}K$. Since $\Psi=0$, this yields $X_NK=0$. Now every $a_1$ has zero pure value, so the mixed pairing vanishes identically, forcing $K=0$.

All endpoint variations now have zero pure value. Pairing them with middle variations gives $JK_i=0$ and $K_iA=0$, since the Gram terms vanish and $D$ is invertible. For $i<j$, if either slot differential is identically zero, that slot has zero pure value and zero Gram pairing, forcing the mixed trace to vanish. Otherwise $L_i\ne0$, so $L_i B R_i A=0$ for every $B$ implies $R_iA=0$ by mapping any nonzero column to a vector outside $\ker L_i$. This kills $K_{ij}A$ as well.

Conversely the identities give zero product, zero trace differential and zero trace Hessian. Only the squared norm of the product differential remains, supported on the lower right block $H\,dK\,P$. The $u$ block is positive definite with zero mixed derivatives on $u=0$, and $z$ is passive. This proves the assertion. $\square$

## 3. A nullity criterion in local coordinates

Here is the form of the argument of [4, Sections 3 to 6] used below. Write the physical potential, up to a constant, in local Nash coordinates $(\xi,b)$ as $U(\xi,b)$. The centre is $(0,b_*)$. Use the following hypotheses.

* The potential $U$ is Nash and the metric is Nash and positive definite. The fast block $\xi$ may be empty. Otherwise $U_\xi(0,b)=0$ identically and $U_{\xi\xi}$ is positive definite near the centre.
* The reduced function $f(b)=U(0,b)$ is Nash and nonconstant on a connected box. Put $g=\nabla f$, $\mathcal H=D^2 f$, $h=|\mathcal H|$. At the centre $g=\mathcal H=0$.
* Consider nonstationary solutions converging to points in the box with $\xi=0$ and $g=\mathcal H=0$. The physical flow has the tameness, time maps and continuous dependence of Section 1.

**Lemma 2.** In a sufficiently small box there are Nash coordinates $(v,s)$ agreeing with $(0,b)$ on the zero section such that, outside a null set of starts, every such solution satisfies on a tail
$$
 |v|\le C_0 |g(s)|,\quad 0<|g(s)|=o(h(s)),\quad
 |(\log |g(s)|)'|\le C h(s),\quad \int^\infty h(s(t))\,dt=\infty,
$$
and
$$
 \lim_{t\to\infty}\frac{\mathcal H(s(t))}{h(s(t))}\ \text{is positive semidefinite}. \tag{1}
$$
This limit has Frobenius norm one. If $q$ is the physical limit and $a=|\nabla L(W)|$, then $a\asymp |g(s)|$, $a=o(|W-q|)$ and the physical point represented by $(0,s)$ is within $O(a)$ of $W$. Here $\asymp$ means two-sided comparison by positive constants.

The square case in [4] uses the following properties. Its polynomial reduced loss gives semialgebraic gradient estimates and a null critical set. Its stable block and metric give contraction and a slow derivative controlled by $h$. Its Hessian rank assertion gives $h\to0$. Its trace bound supplies an expanding eigenvalue. Finally the comparison, scale and measure arguments use bounded semialgebraic chart data, stabilization and smooth time maps. In the present criterion the first two properties follow below from the Nash and positivity hypotheses, and the third is imposed at the selected limits. For the fourth it suffices to treat the failure of (1). The last properties follow from Section 1 and restriction to boxes with closure in larger chart domains. We give the details, including the comparison used for pairs of solutions.

### Gradient estimate and equations

**Proof of Lemma 2.** All boxes below have closure in larger coordinate neighbourhoods. We use the standard semialgebraic facts of projection, cell decomposition, curve selection, one-variable monotonicity and dimension drop on the frontier. Derivatives of Nash functions are semialgebraic by the limit definition.

The set $h=0$ has finitely many semialgebraic connected components in a box, each connected by piecewise $C^1$ paths. On each, $Dg=0$ gives constant $g$. Shrinking excludes the components whose closures miss the centre, so $g=0$ on $h=0$. At each such zero $s_*$ one has $|g|=o(h)$ as $s\to s_*$ with $h>0$. Otherwise semialgebraic curve selection gives an arc $\gamma$ from $s_*$ with $|g|\ge\epsilon h>0$, smooth away from its initial point. On a short interval $h\circ\gamma$ is increasing and each coordinate is monotone by one-variable semialgebraic monotonicity. Hence
$$
 |g(\gamma(t))|\le h(\gamma(t))\operatorname{length}(\gamma|_{[0,t]}),
$$
by integrating $Dg$. The length tends to zero since it is bounded by the sum of the coordinate variations. This is a contradiction. Shrink so $|g|\le h$. Also $\{g=0\}$ is null. It is semialgebraic and has empty interior by analyticity and nonconstancy, hence has lower dimension by cell decomposition.

Let $G$ denote the inverse metric in $(\xi,b)$. Define
$$
 J_0=G_{\xi\xi}(0,b_*)^{1/2},\qquad
 D_0(b)=G_{b\xi}(0,b)G_{\xi\xi}(0,b)^{-1},\qquad
 v=J_0^{-1}\xi,\qquad s=b-D_0(b)\xi .
$$
The differential on the section has rows $(J_0^{-1},0)$ and $(-D_0,I)$, so this is a local Nash diffeomorphism. The new inverse metric is the congruence by this differential. Its mixed block is zero there, its fast block is the identity at the centre, and its slow block on the section is
$$
 R(s)=G_{bb}-G_{b\xi}G_{\xi\xi}^{-1}G_{\xi b}>0
$$
at $(0,s)$. For empty $\xi$ take $s=b$, $R=G_{bb}$ throughout. In the new coordinates the potential on the section has partial derivatives $(D_0 J_0)^Tg$ and $g$, since $b_v=D_0J_0$. Thus the mixed second derivative there is $O(h+|g|)$. At the centre its fast Hessian is $A_0=J_0^TU_{\xi\xi}J_0>0$ because $U_{\xi b}=0$ on the section and $g=\mathcal H=0$ at the centre.

Write the new velocity as $\mathcal V=(P_f,Y_f)$. Its differential at the centre is $A_*=\operatorname{diag}(-A_0,0)$. Choose $\kappa>0$ with $A_0\ge2\kappa I$, or $\kappa=1$ for an empty fast block. On a smaller convex box,
$$
 \begin{aligned}
 \operatorname{sym}(P_f)_v&\le-\kappa I,& P_f(0,s)&=O(|g|),&
 (P_f)_s&=O(h+|v|),\\
 Y_f(0,s)&=-R(s)g,& (Y_f)_s&=-R(s)\mathcal H+O(|g|+|v|),&
 (Y_f)_v&=O(h+|v|).
 \end{aligned}
$$
Indeed $P_f(0,s)$ is a smooth matrix times $g$. Differentiating both velocities on the section in $s$ gives the stated $s$ bounds. In $(Y_f)_v$, derivatives of metric coefficients multiply gradients of order $|g|$, the fast Hessian multiplies the zero mixed metric block, and the mixed Hessian is $O(h)$. Bounded second derivatives of the velocity give the $O(|v|)$ errors. The symmetric part estimate follows by continuity.

For a fixed $C\ge1$ it follows by integration along fast segments and the chain rule that
$$
 (|v|)'\le-\kappa |v|+C|g|\quad(v\ne0),\qquad
 |\mathcal V|\le C(|v|+|g|),\qquad
 |\dot g|\le C h(|v|+|g|).
$$
Choose $C_0>2C/\kappa$ and shrink until $C_0C(1+C_0)h<\kappa C_0-C$. At equality $|v|=C_0|g|$ on a nonstationary solution both norms are positive by uniqueness. The derivative of $|v|-C_0|g|$ is at most
$$
 (-\kappa C_0+C+C_0C(1+C_0)h)|g|<0.
$$
Thus the cone $|v|\le C_0|g|$ is invariant while the solution stays in the box. Inside it, $g\ne0$, $h>0$ and the logarithmic derivative bound follows by division. Its integration gives $\int^\infty h\,dt=\infty$ because $g\to0$. With no fast coordinates every nonstationary tail is inside.

Inside the cone the physical speed is $O(|g|)$ by bounded coordinate derivatives. Conversely $U_b(\xi,b)=g(b)+O(|\xi|^2)$ since $U_{b\xi}(0,b)=0$. As $b-s=O(|v|)$ and $Dg$ vanishes at the limit, $g(b)-g(s)=o(|v|)$ in the sense of a bound by a factor tending to zero times $|v|$. Thus $|U_b|\ge |g(s)|/2$ eventually and $a\asymp |g(s)|$. Also $g(s)=o(|W-q|)$ by differentiability at the limit and local Lipschitz continuity of the chart. The distance to the point $(0,s)$ in physical space is $O(|v|)=O(a)$.

### Tails outside the cone

If the solution never enters the cone on a tail, then $|v|$ decays at rate at least $\kappa/2$ and $|\mathcal V|\le C(1+1/C_0)|v|$. Reset time to zero at an integer on this tail. For $x=(v,s)$ write $\mathcal V(x)=A_*x+E_*(x)$. Bound $\|D^2E_*\|\le C_2$ on a larger box and shrink the working box $\mathcal B$ so
$$
 \varepsilon=\sup_{\mathcal B}\|DE_*\|+C_2\operatorname{diam}\mathcal B<\kappa/12
$$
using $DE_*=0$ at the centre. Two such tails have $a_i(t)=x_i(t)-x_i^\infty$ bounded by $C_1e^{-\kappa t/2}$ uniformly, by integrating the speed. Set $d(t)=a_1(t)-a_2(t)$, $q_0=x_1^\infty-x_2^\infty$. Subtraction of the two stationary equations gives
$$
 \dot d=A_*d+E_*(x_1)-E_*(x_2)-E_*(x_1^\infty)+E_*(x_2^\infty).
$$
The two segments used to integrate the differences of $E_*$ have vectors $q_0+d$ and $q_0$, and corresponding points differ by $a_2+\theta d$ for $0\le\theta\le1$. Hence the forcing is bounded by $\varepsilon |d|+C_2 C_1e^{-\kappa t/2}|q_0|$. Put $D_{\rm sup}=\sup_{t\ge0}e^{\kappa t/4}|d(t)|<\infty$. Integrate the fast part forward with kernel bounded by $e^{-\kappa(t-s)}$ and the slow part backwards from zero at infinity. After weighting, the kernel integrals are at most $4/(3\kappa)$ and $4/\kappa$, respectively. Thus
$$
 D_{\rm sup}\le |d_v(0)|+(6/\kappa)(\varepsilon D_{\rm sup}+C_2C_1|q_0|).
$$
After absorption, since $(q_0)_v=0$, the initial point is a single-valued Lipschitz function of $(v(0),s^\infty)$ on the realized parameter set. This set lies in the product of the fast space and $\{g=0\}$, which is null. A Lipschitz map in equal dimensions takes null sets to null sets by ball coverings, even on a subset. This proves nullity after taking integer-time preimages.

### Comparison at a common scale

**Lemma 3 (comparison, [4, Section 4]).** Let $\mathcal B$ be a bounded open box, $\Omega\subset\mathcal B$ open semialgebraic, $h$ continuous semialgebraic on a neighbourhood of $\overline{\mathcal B}$, and $Y_f$ a $C^1$ semialgebraic vector map there. Suppose $h>0$ and $|DY_f|\le B_0h$ on $\Omega$, $B_0\ge1$. For every $\eta>0$ there are $\delta,\sigma_0>0$ such that for each matrix $D$ of the shape of $DY_f$ with $|D|\le2B_0+1$ there is a finite-valued semialgebraic label $\mathcal L(x,\sigma)$ on $\Omega\times(0,\infty)$ with the following property. If $0<\sigma<\sigma_0$ and $x,y$ have equal labels at $\sigma$ and both satisfy
$$
 |h/\sigma-1|<\delta,\qquad |DY_f/\sigma-D|<\delta,
$$
then
$$
 |Y_f(x)-Y_f(y)-\sigma D(x-y)|\le\eta\sigma|x-y|.
$$

**Proof.** We include the path argument giving uniformity in $D$. A bounded semialgebraic set $Z$ admits a finite semialgebraic partition such that points in one piece can be joined in $\overline Z$ by a path of length at most $K_0$ times their distance. To prove this, induct on dimension, using singletons in dimension zero. Up to lower dimensional pieces a set of dimension $k$ splits into $C^1$ graphs over bounded open coordinate domains in $\mathbb R^k$ with bounded derivative. Indeed on smooth cells choose the coordinate projection maximizing the absolute $k$-minor of an orthonormal tangent frame, breaking ties in a fixed order. The choice is semialgebraic and frame independent. The sum of squared minors is one, so the chosen minor is uniformly bounded away from zero. Since all singular values of the projection on the tangent space are at most one, the smallest is bounded below. For each choice the fibres are discrete by local invertibility and hence finite. A cylindrical $C^1$ cell decomposition over the projected coordinates makes the projection injective on each piece. Each piece of dimension $k$ is then the graph of a $C^1$ semialgebraic function over a bounded open subset of $\mathbb R^k$. Its derivative is bounded by the reciprocal of the lower bound for the smallest singular value of the projection on the tangent space.

For a graph over $U$ lift the segment from each $x\in U$ to a nearest boundary point, choosing the lexicographically first minimizer on the compact boundary. Up to its endpoint the segment is in $U$. Its lift has length at most $C'\operatorname{dist}(x,\partial U)$ for a fixed slope factor $C'$, hence has an endpoint in the graph frontier, semialgebraically dependent on $x$ by the limit formula. Partition according to the inductive partition of this lower dimensional frontier. For two lifts in one piece, if $|x-y|<\operatorname{dist}(x,\partial U)$ use the direct lifted segment. Otherwise the two distances to the boundary are at most $|x-y|$ and $2|x-y|$. The two lifts to the frontier then have total length at most $3C'|x-y|$, and their endpoints are separated by at most $1+3C'$ times the distance of the original lifts. Joining the endpoints by induction proves the path assertion.

Now take the auxiliary set of tuples $z=(x,b,c,U)$ satisfying
$$
 x\in\Omega,\quad b,c>1,\quad |U/b|<2B_0+2,\quad
 |bh(x)-1|<1/c,\quad |bDY_f(x)-U/b|<1/c.
$$
Invert by $\mathcal I(z)=z/|z|^2$ and use the path assertion on the bounded image, with $K_0\ge1$. Put $K_0'=8K_0$, $L_0=\operatorname{diam}\mathcal B$. Fix an integer
$$
 c>\max(2,2K_0'L_0,4K_0'/\eta),\qquad \delta=1/c,
$$
and choose $\sigma_0$ so $b=1/\sigma$ exceeds
$$
 \max(2,2K_0L_0,2K_0'L_0,K_0'L_0 c(5B_0+3))
$$
when $0<\sigma<\sigma_0$. Label by the partition piece of $\mathcal I(x,b,c,bD)$, with a dummy label outside the auxiliary set.

Under the hypotheses the two tuples $z,z'$ belong to the auxiliary set and differ only in $x,y$. The connecting path after inversion has length at most $K_0|x-y|/(|z||z'|)$ by the identity $|\mathcal I(z)-\mathcal I(z')|=|z-z'|/(|z||z'|)$, obtained by squaring. Its norm stays at least $1/(2|z|)$ since $|z'|\ge b>2K_0 L_0$. Inverting back increases length by at most $4|z|^2$ by the same identity. Since $|z|/|z'|\le1+L_0/b\le2$, the new path has length at most $K_0'|x-y|$ and lies in the closure of the auxiliary set. Along it write $(x_s,b_s,c_s,U_s)$ for the coordinates. Each changes by at most $K_0'L_0$, so $b_s\ge b/2$, $c_s\ge c/2$. By continuity the defining bounds and $|DY_f|\le B_0 h$ hold weakly there. Consequently
$$
 \begin{aligned}
 |bDY_f(x_s)-D|
 &\le 2/c+|b-b_s||DY_f(x_s)|+|U_s/b_s-U/b|\\
 &\le 2/c+\frac{K_0'L_0}{b_s}\big[B_0(1+2/c)+1+2B_0+2\big]\le4/c.
 \end{aligned}
$$
Integration of $DY_f-\sigma D$ on the projected rectifiable path gives the result since $4K_0'/c<\eta$. $\square$

### Expansion when (1) fails

Continue the proof of Lemma 2. Take
$$
 \Omega=\{x\in\mathcal B\mid h>0,\ |v|<2C_0|g|\}
$$
using just $h>0$ if $v$ is absent. The differential estimates and $|g|\le h$ give $|DY_f|\le B_0h$ for an integer $B_0\ge1$. All functions used in Lemma 3 extend as required by the choice of box. On an inside tail, $h\to0$, $|v|=o(h)$ and tameness gives limits
$$
 \mathcal H/h\to H_*,\qquad DY_f/h\to D_*,\qquad
 D_*^s=-R_\infty H_*,\quad R_\infty=\lim R(s)>0,
$$
where superscripts denote column blocks. The last identity follows from the slow derivative estimate. If the norm-one symmetric matrix $H_*$ has a negative eigenvalue, $D_*^s$ is similar to $-R_\infty^{1/2}H_*R_\infty^{1/2}$, a symmetric matrix with a positive eigenvalue by congruence. Hence for an invertible $S_*$,
$$
 S_*^{-1}D_*^sS_*=\operatorname{diag}(\lambda_* I_j,A_1),\qquad
 \lambda_*>0,\quad A_1=A_1^T\le\mu I,\quad \mu<\lambda_*,
$$
where $j$ is the multiplicity of the largest eigenvalue. If $j=\dim s$ omit the complement and take any $\mu<\lambda_*$.

The following choices give a countable cover of these tails. Choose rationals $\max(0,\mu)<\alpha<\lambda_*$, $\mu<\beta<\alpha$, and an integer $H_0>\max(2B_0+1,\|S_*\|,\|S_*^{-1}\|)$. Put $\epsilon=\min(\alpha,\alpha-\beta)/20$. Choose rationals $0<\omega,\eta<1$ with $H_0^2\omega<\epsilon$, $3H_0^2\eta<\epsilon$. Fix Lemma 3's constants for $\eta$ before choosing rational matrices $D,S$ with
$$
 |D|\le2B_0+1,\quad |D-D_*|<\delta/4,\quad
 \|S\|,\|S^{-1}\|\le H_0,\quad
 \|S^{-1}D^sS-\operatorname{diag}(\lambda_*I_j,A_1)\|<\epsilon.
$$
These exist by approximation since $|D_*|\le B_0$. To form the countable list keep all norm-bounded rational choices for which the last approximation holds with some $\lambda_0\ge\alpha$ and symmetric $A_2\le\beta I$ in place of $\lambda_*,A_1$. The witnesses need not be recorded. Fix an open rational subbox $\mathcal B'$ about the limit with closure in $\mathcal B$ and $\sup_{\mathcal B'}\|(P_f)_s\|<\kappa\omega/(2H_0)$ if there is a fast block. This is possible since $(P_f)_s$ vanishes at the limit.

Write $(p,z')=S^{-1}s$, with $p$ of dimension $j$. For two distinct solutions in $\mathcal B'\cap\Omega$ write $V_1,P_1,Q_1$ for their differences in $v,p,z'$. Suppose the tests of Lemma 3 and label agreement hold throughout an interval at a common continuous scale $\sigma(t)$. In the cone
$$
 |Q_1|\le |P_1|,\qquad |V_1|\le\omega |P_1|
$$
we have $P_1\ne0$ by uniqueness. The derivative of $(P_1,Q_1)$ divided by $\sigma$ differs from $\operatorname{diag}(\lambda_0 I_j,A_2)(P_1,Q_1)$ by at most
$$
 (H_0^2\omega+\sqrt2\epsilon+3H_0^2\eta)|P_1|<4\epsilon |P_1|.
$$
The terms bound $S^{-1}D^v V_1$, the slow matrix approximation and the comparison error, using $|x_1-x_2|\le3H_0|P_1|$. Hence
$$
 (|P_1|)'\ge(\alpha-4\epsilon)\sigma |P_1|\ge(\alpha/2)\sigma |P_1|.
$$
On the first boundary $(|Q_1|)'\le(\beta+4\epsilon)\sigma|P_1|$, strictly below the first lower bound. On the second boundary integration along the straight segment in $\mathcal B'$ gives
$$
 (|V_1|)'\le(-\kappa\omega+\sqrt2 H_0\sup_{\mathcal B'}\|(P_f)_s\|)|P_1|<0.
$$
Thus the cone is forward invariant on the interval. An absent block requires no boundary test.

### Common scales and null fibres

Fix the labelling for each listed $\eta,D$. Choose rational $0<r_0<1/2$ with
$$
 r_0/(1-r_0)<\delta,\qquad
 \frac{\delta/2+(2B_0+1)r_0}{1-r_0}<\delta .
$$
Eventually $|DY_f/h-D|<\delta/2$, so both comparison tests hold for $\sigma=r'h$ whenever $|r'-1|<r_0$. Take a cylindrical semialgebraic cell decomposition compatible with the values of $\mathcal L(x,r'h(x))$ on $\Omega\times(1-r_0,1+r_0)$, with $r'$ last. The base cell eventually stabilizes. Over it the finitely many ordered strip endpoints have limits by tameness, including the two distinct constant outer endpoints. Some consecutive limits have positive separation. Choose rationals $l<u$ strictly between them. On a tail one label holds throughout $[lh,uh]$, and $uh<\sigma_0$. Include all such rational bands and labels in the list. For two tails with the same data and $l/u\le h_1/h_2\le u/l$, the scale $\sigma=l\max(h_1,h_2)$ lies in both bands.

By tameness $h'<0$ eventually since $h>0$ tends to zero. We cannot have $h=o(1/t)$, since the logarithmic derivative estimate would give $|g|\ge c t^{-1/2}$ eventually, contrary to $|g|=o(h)$. The derivative $(1/h)'$ has an extended limit by tameness, equal by integration and averaging to the limit of $1/(th)$. Infinity is excluded. Thus either $th$ tends to a finite positive limit or $th\to\infty$. In the latter case set $d_h=-h/h'>0$. Again $d_h'$ and $d_h/t$ have the same extended limit. This limit is nonnegative, and if zero then $d_h\le t/2$ eventually, so $(\log h)'\le-2/t$, which is impossible. Thus $t|h'|/h$ is eventually bounded.

For each listed choice and each positive integer $T$ take points at time $T$ whose future, indexed by $t\ge T$, stays in $\mathcal B'\cap\Omega$ with $h'<0$, $|DY_f/h-D|<\delta/2$, $uh<\sigma_0$ and the specified label throughout $[lh,uh]$. Impose one of the following additional sets of conditions.

1. Require $\beta_1<th<\beta_2$ for positive rationals $\beta_1<\beta_2$ with $\beta_2/\beta_1<u/l$.
2. Choose an integer $J_1\ge1$, rational $\tau>0$ with $3J_1\tau<\log(u/l)$, then an integer $K_1$ with $\alpha l K_1\tau/2>\log 2$. Require $t|h'|/h\le J_1$, $th\ge K_1$ and fix the integer $\lfloor\log h(T)/(J_1\tau)\rfloor$.

These choices cover all the tails under consideration by taking $T$ sufficiently large. They define Borel sets of points at time $T$. Indeed the band condition is semialgebraic by quantifier elimination. All pointwise failure sets in $(t,W)$, including departure from the chart, are semialgebraic, hence countable unions of closed sets by finite decomposition into locally closed sets. Hitting a closed set during $[T,T+n]$ is closed in the point at time $T$, by continuity of $(t,W)\mapsto(t,\Phi_{t-T}(W))$ and compactness of the time interval. Union over the closed sets and integers $n$ gives all failures. The separate integer condition is Borel.

Fix $(v,z')$ at time $T$. Any distinct pair in the fibre starts in the cone. As long as the ratios stay in the required interval from $T$ to $t$, integration gives
$$
 |P_1(T)|\le C'\exp\left(-\tfrac\alpha2\int_T^t\sigma(s)\,ds\right)
$$
with $C'$ the diameter bound for $p$ in $\mathcal B'$. In the first case the ratios qualify forever and $\sigma\ge l\beta_1/t$, so the fibre has at most one point. In the second case record the integers
$$
 \left\lfloor\frac{\log h(T e^{i\tau})}{J_1\tau}\right\rfloor,\quad 0\le i\le n .
$$
Each step decreases $\log h$ by at most $J_1\tau$, so there are at most $2^n$ records for fixed first integer. Equal records imply logarithms differing by less than $3J_1\tau$ between samples, by bounding both changes from the preceding sample. Thus the ratios qualify through $Te^{n\tau}$ and $\sigma\ge lK_1/t$. Each record has fibre diameter at most $C'\exp(-\alpha lK_1 n\tau/2)$. The sum of the $j$th powers of these diameters tends to zero since $j\ge1$. Ball coverings give zero $j$-dimensional outer measure. Fubini's theorem, coordinate changes and integer-time pullback now give nullity for the countable union. This completes Lemma 2. $\square$

## 4. Proof of Theorem 2

Assume $d>0$ and $\rho=\min(d,d_N)$. In each chart of Section 2 either $P$ has no columns or $H$ has no rows. By Lemma 1 the whole residual Hessian vanishes at every positive semidefinite critical point there. Apply Lemma 2 with $\xi=u$, $b=(z,X_1,\ldots,X_N)$ and $f=f_0$. The metric and fast hypotheses follow from Section 2. The reduced polynomial is nonconstant since all residual widths are positive and $\Psi$ can have arbitrarily large norm. Hence it is nonconstant on every box. Starts converging to the other bad critical points, which are strict saddles, form a null set by Section 1. Take a countable subcover of the bad positive semidefinite points by the resulting open boxes. By Section 1 and Lemma 2 it suffices to exclude (1) on an inside tail in one box.

Evaluate at the corrected $s$ on the zero section. In this case $h$ is the norm of the entire residual Hessian, with passive zeros. For a product $\Psi$ the second derivative of $\tfrac12|\Psi|^2$ in directions $U,V$ is
$$
 \langle d\Psi[U],d\Psi[V]\rangle+\langle\Psi,d^2\Psi[U,V]\rangle .
$$
For unit variations $j,a_1$ of $J,A$, both first derivatives, the mixed product derivative and $\Psi$ are $O(|K|)$ on the bounded box. Thus
$$
 |\langle D,jK a_1\rangle|\le h+C|K|^2.
$$
For a leading singular pair $Kv=\|K\|w$ take $a_1=v e_1^T$, $j=e_1w^T$ with $e_1$ the first signal coordinate. The left side is $t_1\|K\|\ge c|K|$. Since $K\to0$, absorption gives $|K|=O(h)$.

For a unit variation $B$ of a middle slot the first product derivative is $X_N K_i[B]X_1$, and the derivative mixed with either endpoint replaces that endpoint as well. Both are $O(|K_i[B]|)$. The squared product contribution to either mixed Hessian block is therefore $O(|K|\,|K_i[B]|)=O(h)$. The two trace contributions are $-\langle D,jK_i[B]A\rangle$ and $-\langle D,JK_i[B]a_1\rangle$. Taking the supremum over the respective unit endpoint variations bounds $|K_i[B]AD|$ and $|DJK_i[B]|$ by $Ch$. Invertibility of $D$ gives
$$
 |K_i[B]A|+|JK_i[B]|\le Ch .
$$
If $P$ is absent, $X_1=A$ and the first bound controls the middle product derivative. If $H$ is absent, $X_N=J$ and the second bound does so. Endpoint product derivatives are $O(|K|)=O(h)$. Since $\Psi$ is affine in each slot separately, every pure slot Hessian is the Gram form of that slot derivative. Thus every diagonal entry is $O(h^2)$, including the passive zeros. A positive semidefinite limit in (1) would have trace zero and hence vanish, contradicting its norm one. The countable union of the excluded sets is null. The generic assertion for $Y$ follows from Section 1. $\square$

## 5. Consequences for the two conjectures

**Corollary.** Let $XX^T$ be invertible. The conclusion of Conjecture 41(a) of [6], that almost every start converges to a global minimizer for all widths, holds for $N=3,4,5$ and every $Y$. It also holds for every $N>2$ when $\operatorname{rank}(YX^T)=\min(d_0,d_N)$ or $YX^T=0$, in particular for almost every $Y$. For $N\ge6$ the remaining targets, with $YX^T$ nonzero and of smaller rank, are not covered. Conjecture 1 of [7] holds under its Assumptions 1 to 3 for every positive number of hidden layers.

**Proof.** Conjecture 41(a) asks for [6, Theorem 39(b)] at $N>2$, with no rank requirement on $YX^T$. Equations (2) and (5) of [6] give exactly $L$ and the physical Euclidean factor flow here. The assertion concerns global minimization over all tuples, including bottlenecks, with almost every initialization in the full weight space. Theorem 2 supplies the maximal-rank assertion, Section 2 the zero case and Theorem 3 below the stated all-target assertion. Invertibility of $XX^T$ alone does not force the extra rank condition of Theorem 2.

For [7] write $\ell$ for the number of hidden layers and $N=\ell+1$. Its dimension and rank hypotheses are $m_0\ge d_x\ge d_y$, all hidden widths at least $d_y$, and $X,Y$ of full row ranks $d_x,d_y$. Write
$$
 X=U_X[S_X\ 0][V_X^1\ V_X^2]^T,\qquad
 \bar Y=YV_X^1=U_Y\Sigma_Y V_Y^T .
$$
Here $S_X$ is positive diagonal, $V_X^1$ has $d_x$ columns and the singular bases are orthogonal. Assumption 3 says $\bar Y\bar Y^T$ has distinct positive eigenvalues. In particular $\Sigma_Y=[S_Y\ 0]$ has full row rank. This last rank conclusion uses positivity, which need not follow from the separate row ranks of $X,Y$.

By [7, equations (2) to (4) and Definition 2.1], the state has
$$
 \bar W_1=W_1 U_X S_X V_Y,\qquad
 \bar W_N=U_Y^T W_N,\qquad \bar W_i=W_i\quad(1<i<N).
$$
The original loss equals $\tfrac12|YV_X^2|^2+\tfrac12|\bar W_N\cdots\bar W_1-\Sigma_Y|^2$. The dynamics of [7, equation (6)] use the sum of Frobenius metrics on the **barred** weights. Pulled back to the original weights the first squared line element is $|dW_1 U_X S_X|^2$, generally different from $|dW_1|^2$. Equivalently the first original velocity under this flow is $-\nabla_{W_1}L\,(XX^T)^{-1}$. Theorem 2 with identity input $I_{d_x}$ and target $\Sigma_Y$ gives exactly the barred flow for $\ell\ge2$. Equivalently one can take whitened data $(X',Y')=(V_Y^T(V_X^1)^T,U_Y^TY)$, for which $X'(X')^T=I$ and $Y'(X')^T=\Sigma_Y$. The effective minimum is zero because every hidden width is at least $d_y$. Undoing the transformations gives product $U_Y\Sigma_Y V_Y^T S_X^{-1}U_X^T=YX^T(XX^T)^{-1}$ in original variables. The linear state transformation preserves nullity in both directions.

For $\ell=1$ the depth is two. This case follows from [6, Theorem 39(b)] with identity input and target $\Sigma_Y$. It also follows directly. The boundedness, convergence and strict saddle arguments in Section 1 apply unchanged to two factors. Write the product as $BA$ and its error as $E=BA-\Sigma_Y$. At a bad critical point $E\ne0$, $B^TE=0$, so $B$ has rank below $d_y$ and has a unit kernel vector $v$ by the hidden width bound. Choose $x,y$ with $y^TEx\ne0$. The variation $\delta A=v x^T$ has zero pure Hessian value, but pairs with $\delta B=yv^T$ to give $y^TEx$, since $B\delta A=0$. Thus the Hessian is indefinite. This gives the full assertion for [7] without an additional condition on critical values.

For the almost-every-data formulation in [7, Section 1], at the stated dimensions the rank failures are polynomial null sets. For each full row rank $X$ the map $Y\mapsto YV_X^1$ is onto, and a zero determinant or repeated eigenvalue of $\bar Y\bar Y^T$ is detected by its determinant or characteristic discriminant, nonzero for a rectangular diagonal example with distinct positive entries. The Gram matrix equals $YX^T(XX^T)^{-1}XY^T$, so these tests are measurable jointly. Fubini's theorem gives the assertion for almost every data pair. $\square$

## 6. Reduction for arbitrary targets

Consider a chart at a bad positive semidefinite point. In the Euclidean direct sum of the middle slots take $y$ along the orthogonal complement of the kernel of
$$
 (\delta X_i)_{2\le i<N}\longmapsto H\sum_i K_i[\delta X_i]P
$$
at the centre, using translated orthonormal coordinates. Let $b$ consist of the remaining middle coordinates, both endpoints and $z$. By Lemma 1 the $yy$ block of $D^2 f_0$ is positive definite, and the $bb$ and mixed blocks are zero at the centre. If the complement is empty omit $y$ and all terms involving it. Otherwise the implicit function theorem gives a unique nearby solution $y=y_*(b)$ of $(f_0)_y=0$. Its graph in a small product box is defined by this polynomial equation and the box inequalities. Thus $y_*$ is Nash. Write the blocks of the raw Hessian of $f_0$ in $(b,y)$ on this graph as
$$
 \begin{pmatrix}B_0&C_0\\C_0^T&A_0\end{pmatrix},\qquad A_0\ge cI .
$$
Here and below the raw Hessian includes passive zero rows when needed. For $f(b)=f_0(b,y_*(b))$ differentiation gives
$$
 Dy_*=-A_0^{-1}C_0^T,\quad g=(f_0)_b,\qquad
 \mathcal H=B_0-C_0 A_0^{-1}C_0^T.
$$
In particular for variations $(w,l)$ the raw quadratic form is
$$
 \mathcal H[w,w]+\langle A_0(l-Dy_*w),l-Dy_*w\rangle .
$$
At the centre $Dy_*=0$ and $\mathcal H=0$.

Use fast variables $\xi=(u,y-y_*(b))$. On $\xi=0$ the two fast partials vanish, by Section 2 and the graph equation. The fast Hessian there has positive definite diagonal blocks $L_{uu},A_0$ and zero cross block, hence remains positive definite nearby. The reduced function is exactly $f$ after subtracting the central value. The coordinate map and its inverse are Nash and the physical metric pulls back as in Section 1. Every nearby critical point lies on this section. Its full Hessian rank equals $\dim\xi+\operatorname{rank}\mathcal H$, since mixed fast and slow derivatives vanish there. Accordingly every such point of the central full Hessian rank has $g=\mathcal H=0$.

The reduced function cannot be constant on the box. Otherwise the entire section would consist of critical points with positive semidefinite Hessian. If $y$ is absent, Lemma 1 would give $K=0$ on an open set, impossible since the middle product can map a first coordinate to a first coordinate. If $y$ is present, some $K_i$ is nonzero as a linear map at the centre. Then both $L_i,R_i$ stay nonzero nearby. By Lemma 1, $L_i B R_i A=0$ for every $B$ on the section, hence $R_i A=0$. Differentiation at the centre in an arbitrary $A$ direction gives $R_i\delta A=0$, since the middle variables have zero derivative in this direction by $Dy_*=0$. This forces $R_i=0$ there because $m>0$, a contradiction.

For each possible full Hessian rank take a countable subcover of the bad positive semidefinite points of that rank by the boxes of Lemma 2 centred at points of that rank. For a solution with such limit $q$, use a box from its rank cover containing $q$. The preceding rank identity verifies the limit hypothesis even when $q$ differs from the centre. Thus outside a null set only tails satisfying Lemma 2, including (1), need be considered. In particular the physical Hessian at $q$ has a kernel, since the nonconstant reduced function has at least one variable.

## 7. Energy and curvature estimates

### Energy, distance and time

Put $s_0=|W(t)-q|$, $a=|\nabla L(W(t))|$ and $e=L(W(t))-L(q)$. They are positive on a nonstationary tail by uniqueness and strict descent. Then for some $p>2$,
$$
 e\asymp s_0 a,\qquad e\asymp s_0^p,\qquad t\asymp s_0^{2-p}. \tag{2}
$$
Indeed the unit velocity is semialgebraic as a function of $W$ away from critical points, so it tends to a unit vector $u_\infty$ by tameness. Write $\ell(t)=\int_t^\infty a(\tau)\,d\tau$. Integrating the velocity gives $(q-W(t))/\ell(t)\to u_\infty$, since the norm of the error is bounded by the supremum of the unit velocity error after $t$. Thus $s_0\sim\ell(t)$ and $s_0'=\langle (W-q)/s_0,\dot W\rangle\sim-a$. Here $\sim$ denotes a ratio tending to one.

The ratio $s_0a/e$ has an extended limit by tameness. On the eventual interval where $s_0$ decreases, regard $e$ as a function of $s_0$. Then
$$
 \frac{de}{ds_0}=\frac{a^2}{-s_0'}\ge a,\qquad
 \frac{d\log e}{d\log s_0}\sim\frac{s_0 a}{e}.
$$
By [1, Section 2, T1] at the critical point of the analytic physical loss, $a\ge c e^\theta$ locally for some $\theta<1$. Integrating the derivative of $e^{1-\theta}$ from zero gives $e^{1-\theta}\ge c(1-\theta)s_0$. An infinite logarithmic derivative limit would give $e\le C_k s_0^k$ for every $k>0$ by integration up to a fixed small radius, contradicting this lower bound. A zero limit would give $e\ge c' s_0$ by using the upper bound one on the derivative, contrary to $e=O(s_0^2)$ by Taylor expansion at $q$. This proves the first comparison.

For the second comparison take $C$ large enough that the tail belongs in polar coordinates to the semialgebraic set
$$
 0<r<r_*,\quad |u|=1,\quad E(r,u)=L(q+ru)-L(q)>0,\quad
 r|\nabla L(q+ru)|\le C E(r,u).
$$
Take a finite cylindrical cell decomposition with $r$ first and the other coordinates in a bounded cube. For each cell the fibres over $r$ admit paths within the fibre of uniformly bounded length joining any two points. To see this, construct a semialgebraic family of paths with parameters $r$ and the endpoints by induction on the number of fibre coordinates. Start with a point in zero dimensions. For a graph lift the path in the base by its continuous defining function. For an interval lift it by the midpoint of the two continuous bounds, adding vertical segments at both ends. The bounds are finite by the cube restriction. Parametrize the pieces on fixed subdivisions of $[0,1]$. Each coordinate is bounded and has a uniformly bounded number of monotonicity intervals by semialgebraic cell decomposition in the parameters and path variable, splitting at derivative sign changes and nonsmooth points. Its total variation is uniformly bounded, hence so is the length.

Along such a path the absolute change of $\log E$ is bounded by $C$ times its length, by the gradient condition and piecewise differentiation. By tameness applied to $(s_0,(W-q)/s_0)$ the tail eventually occupies one cell. Its base contains an interval $(0,r_1)$ since $s_0$ decreases continuously to zero. Choose a semialgebraic section there by the same graph and midpoint construction. Write $E_1(r)$ for its energy, which is positive and tends to zero by continuity of $L$.

For completeness, $E_1(r)\asymp r^p$ for some rational $p$. Its graph has empty interior and is described by a Boolean combination of sign tests on finitely many nonzero polynomials. At every graph point some test polynomial must vanish, since otherwise the signs would persist on an open neighbourhood. Their product therefore gives a nonzero polynomial relation
$$
 \sum_{i,j} c_{ij}r^i E_1(r)^j=0 .
$$
Combine like terms and omit zero coefficients. Among the finitely many terms the largest absolute value is at most the sum of all the others. Thus the two largest absolute values are comparable, with ratio at most the number of terms minus one. Their indices can be fixed for all sufficiently small $r>0$ by breaking ties in a fixed order and using that semialgebraic subsets of the line are finite unions of intervals and points. The indices have distinct exponents of $E_1$, since distinct powers of $r$ alone cannot be comparable at zero. Dividing the two monomials now gives the claimed power comparison.

The bounded logarithmic variation gives $e\asymp s_0^p$ on the tail. Since $a=o(s_0)$ by Lemma 2, $e=o(s_0^2)$, so $p>2$. Finally $-s_0'\asymp s_0^{p-1}$ gives upper and positive lower bounds on $(s_0^{2-p})'$, proving the last comparison.

### Values on the section

In all residual expressions evaluate the variables at $b=s$, $y=y_*(s)$, $u=0$, where $s$ is the corrected coordinate of Lemma 2. Denote the physical point there by $\widetilde W$. Then $|\widetilde W-W|=O(a)$ and $|\widetilde W-q|=O(s_0)$. Taylor expansion with bounded Hessian and the chain rule give
$$
 f_0=e+O(a^2),\qquad |\nabla f_0|=O(a).
$$
The gradient here is in all residual layers, since the raw section with $u=0$ realizes $f_0$ in those variables before elimination and the eliminated partials vanish. Put
$$
 E=\Psi-T,\qquad I=\langle E,\Psi\rangle=f_0+\tfrac12|\Psi|^2 .
$$
Since $a^2=o(s_0a)$, (2) gives $I\ge c s_0 a$. Write
$$
 \nu=\max(0,\lambda_{\max}(-D^2 f_0)),\qquad
 \lambda=\lambda_{\max}(-D^2 L(W(t))).
$$
Then
$$
 \nu=o(h),\qquad \nu\le C(\max(0,\lambda)+a). \tag{3}
$$
Indeed (1) gives $\mathcal H[w,w]\ge-o(h)|w|^2$ uniformly, and the completed square of Section 6 gives the same lower bound for the raw form on unit vectors. For the other estimate, the physical Hessian at $\widetilde W$ differs from that at $W$ by $O(a)$ by bounded third derivatives. For the raw parametrization $\chi$ with $u=0$ and a unit residual vector $w$, the Hessian is
$$
 D^2L(\widetilde W)[D\chi\,w,D\chi\,w]
 +\langle\nabla L(\widetilde W),D^2\chi[w,w]\rangle .
$$
The derivatives of $\chi$ are bounded, and $|\nabla L(\widetilde W)|=O(a)$, giving (3). Also $\lambda\to0$ since $D^2L(q)$ is positive semidefinite with kernel.

### Mixed derivatives

We claim
$$
 |K|\le C\nu. \tag{4}
$$
Take the unit variations $j,a_1$ from the singular pair test in Section 4, with both signs chosen to give $\langle D,jK a_1\rangle=t_1\|K\|$. If $K=0$ the bound already holds. Otherwise the Hessian on their sum has value $-2t_1\|K\|+O(|K|^2)$ by the product derivative formula there. It is at least $-2\nu$. Since $|K|\le\sqrt{\min(b_1,b_{N-1})}\|K\|$ and $K\to0$, absorption proves (4).

For each unit middle variation $B$,
$$
 |K_i[B]A|+|JK_i[B]|
 \le C\sqrt{\nu}\big(\sqrt{\nu}+|K_i[B]|\big). \tag{5}
$$
To prove this, the positive semidefinite form $D^2f_0+\nu\,\mathrm{Id}$ has pure value at most $C|K|^2+\nu=O(\nu)$ on either unit endpoint variation. On $B$ its value is $|X_N K_i[B]X_1|^2+\nu\le C|K_i[B]|^2+\nu$. Cauchy-Schwarz for this form bounds either mixed pairing by the right side of (5). The identity contributes zero to this pairing. As in Section 4, the squared product part is $O(|K|\,|K_i[B]|)$, which is absorbed using (4) and $\nu\to0$. Taking the supremum of the remaining trace pairings and multiplying by the fixed inverse of $D$ proves (5), including $\nu=0$.

### Size of the reduced Hessian

We have
$$
 h=O(s_0^2),\qquad \nu=o(s_0^2). \tag{6}
$$
At $q$ the lift $w\mapsto (w,Dy_*(s^\infty)w)$ maps the slow space isomorphically to the kernel of the raw Hessian by the square completion and $\mathcal H(s^\infty)=0$. Here $s^\infty$ is the slow coordinate of $q$. By Lemma 1 this kernel is the direct sum of the passive space, the two endpoint spaces and the middle kernel
$$
 \mathcal K=\ker\big(B\mapsto H\,dK[B]\,P\big)\big|_q .
$$
Let $l_i=|L_i||R_i|$. Each slot with $l_i(q)=0$ is entirely in $\mathcal K$. Split off each such slot separately, and take as one further summand the kernel restricted to all remaining slots. This is a direct sum since the slots split off contribute zero to the defining map.

Consider the section parametrization $b\mapsto\Psi(b,y_*(b))$. Its differential at $s^\infty$ is zero, since every lift there is in the raw kernel and the raw Hessian there is exactly the Gram form of $d\Psi$. The section value at $s^\infty$ is zero as well. Taylor expansion and $|s-s^\infty|=O(s_0)$ therefore give $|\Psi|=O(s_0^2)$.

Take a fixed basis in each summand. We bound the raw quadratic value at the current section point on each fixed basis vector. All variables there differ from their limiting values by $O(s_0)$ by smoothness. The passive values vanish and each pure endpoint value is $O(|K|^2)=O(s_0^2)$ since $K(q)=0$. For middle kernel vectors $B$, $d\Psi[B]$ vanishes at $q$ by Lemma 1 and its proof, so the Gram value is $O(s_0^2)$. The other part is $\langle\Psi-T,d^2\Psi[B,B]\rangle$. For a single slot this is zero. On the remaining summand the term with $\Psi$ is $O(s_0^2)$ by the section estimate and boundedness of $d^2\Psi$. For the target part a pair $i<j$ in this summand contributes, up to a constant factor,
$$
 -\operatorname{tr}\big(D J L_j B_j (X_{j-1}\cdots X_{i+1}) B_i R_i A\big).
$$
At $q$ both $R_i A=0$ and $J L_j=0$, since $L_i,R_j$ are nonzero and Lemma 1 holds for arbitrary slot variations. Each vanishing factor is $O(s_0)$, giving $O(s_0^2)$ for the trace.

For a fixed lifted basis vector $k=(w,Dy_*(s^\infty)w)$ the current lift differs by $\Delta k=O(s_0)$. Writing $B_{\rm raw}$ for the current Hessian, $B_{\rm raw}k=O(s_0)$ since the limiting Hessian kills $k$. The change of quadratic value is
$$
 2\langle B_{\rm raw}k,\Delta k\rangle+\langle B_{\rm raw}\Delta k,\Delta k\rangle=O(s_0^2).
$$
The value on the current lift equals $\mathcal H[w,w]$. Thus on a fixed basis of slow vectors all quadratic values are $O(s_0^2)$. If $h/s_0^2$ were unbounded, take a subsequence on which it tends to infinity. The positive semidefinite limit in (1) would have zero value on every basis vector and hence annihilate each of them. This contradicts norm one. The second assertion of (6) now follows from (3).

### A lower bound on the middle product

Let $n=N-2$ and $Z_0=X_1E^T X_N$. The transpose of the gradient in slot $i$ is $R_i Z_0 L_i$ by pairing $E$ with $X_N L_i B R_i X_1$. Since $R_2=L_{N-1}=\mathrm{Id}$ and $L_i R_{i+1}=K$,
$$
 K(R_2Z_0L_2)(R_3Z_0L_3)\cdots(R_{N-1}Z_0L_{N-1})=(KZ_0)^n .
$$
For $n=1$ the left side has just one parenthesis. The square matrix $KZ_0$ of size $b_{N-1}$ has trace $I$ by cyclicity. Some complex eigenvalue therefore has modulus at least $|I|/b_{N-1}$. The gradient estimate and the operator norm bound on spectral radius give
$$
 C|K|a^n\ge\|(KZ_0)^n\|\ge (|I|/b_{N-1})^n,\qquad
 |K|\ge c s_0^{N-2}.
$$
For $N=3,4$ this contradicts (4) and (6). This proves Theorem 3 in these two cases.

## 8. A second nullity test

**Lemma 4.** In physical active weight space put $V=-\nabla L$ and $\lambda=\lambda_{\max}(DV)$. The starts of bounded converging trajectories with $\lambda\to0$ and
$$
 \lambda(t)\ge t^{-1+\epsilon}
$$
eventually for some $\epsilon>0$ form a null set.

**Proof.** Write $D_w$ for the physical dimension. Decrease $\epsilon$ to a rational in $(0,1)$ and fix it. On a tail $\lambda>0$. The ordered eigenvalues $\lambda_1=\lambda\ge\cdots\ge\lambda_{D_w}$ of the symmetric matrix $DV$ are semialgebraic, for example by quantifying an ordered orthogonal diagonalization. Thus $\lambda_i/\lambda$ have extended limits by tameness. Let $j\ge1$ count the limits equal to one. Choose rationals $0<\alpha<1$, $\beta<\alpha$ with $\beta$ above the next limit if there is one, so eventually
$$
 \lambda_j\ge\alpha\lambda,\qquad \lambda_{j+1}\le\beta\lambda
$$
with the second condition omitted for $j=D_w$. In that case put $P=I$. Otherwise let $P$ be the orthogonal projector onto the span of the first $j$ vectors of an ordered orthonormal eigenbasis, defined on $\lambda_j>\lambda_{j+1}$. It is semialgebraic by the same diagonalization. To see smoothness, in the orthogonal splitting at a fixed gap point write the nearby matrix as $\begin{pmatrix}A&B^T\\ B&C\end{pmatrix}$. An invariant graph of slope $Z$ satisfies
$$
 B+CZ-ZA-ZB^TZ=0.
$$
At the given point $B=Z=0$ and the derivative $U\mapsto CU-UA$ is invertible by diagonalizing the two blocks with disjoint spectra. The implicit graph is smooth, and by continuity its eigenvalues stay above those of the orthogonal complement. Its projector is obtained from the column matrix $Q=(I,Z^T)^T$ by $Q(Q^TQ)^{-1}Q^T$.

The entries of $P$ have limits by boundedness and tameness. Their first and second time derivatives are semialgebraic observables on the gap set. Thus every first derivative eventually has constant weak sign and monotone absolute value. If its absolute value is nondecreasing it vanishes eventually by convergence of the entry. Otherwise for an entry $p$,
$$
 (t/2)|p'(t)|\le |p(t)-p(t/2)|\to0 .
$$
Consequently $|\dot P|=o(1/t)$.

### Uniform choices

Fix an integer $R_0\ge1$ bounding the physical norm on the tail. Set
$$
 \delta=\frac{\min(\alpha,\alpha-\beta)}{16\sqrt2},\qquad
 C_R=1+\tfrac12\sup_{|W|\le R_0}\|D^2 V(W)\| .
$$
Choose a rank-$j$ orthogonal projector $P_0$ from a fixed countable dense subset with $|P-P_0|<1/10$ eventually, using the limiting projector. Also $|\dot P|\le\delta\lambda$ eventually by the preceding estimate and the lower bound on $\lambda$. Require $T\ge1$ so large that $C_R t^{-2}\le\delta t^{-1+\epsilon}$ for $t\ge T$.

Choose an integer $k$ with $k\epsilon/2>3$. We give bounds independent of the trajectory after a trajectory-dependent starting time. Set $M_0=R_0$ and $M_i=2^{i+1}M_{i-1}$ for $1\le i\le k$. For any coordinate $w$ of the trajectory,
$$
 |w^{(i)}(t)|\le M_i t^{-i}\quad(0\le i\le k)
$$
eventually. All time derivatives are polynomials in the state by induction using $V$. Tameness applied to the signs of derivatives through order $k+1$ makes each $w^{(i)}$ of constant weak sign and monotone in absolute value on a tail. For the induction step, if $|w^{(i)}|$ is nonincreasing, integrate on $[t/2,t]$ to get
$$
 (t/2)|w^{(i)}(t)|\le |w^{(i-1)}(t)-w^{(i-1)}(t/2)|
 \le 2 M_{i-1}(t/2)^{1-i}.
$$
If nondecreasing, integration on $[t,2t]$ gives $t|w^{(i)}(t)|\le2 M_{i-1}t^{1-i}$. Both give the stated constants, after increasing the starting time at each step. There are finitely many coordinates and steps.

Finally take any integer $T$ late enough for all these bounds and with
$$
 T\ge 4\sqrt{D_w}\,(k+2M_k/k!).
$$
For each choice of the rational and integer data and $P_0$, take points at time $T$ satisfying throughout $t\ge T$ the ball bound, $\lambda\ge t^{-1+\epsilon}$, the two eigenvalue inequalities where applicable, the projector and derivative bounds $|P-P_0|<1/10$, $|\dot P|\le\delta\lambda$, and the coordinate derivative bounds through $k$. These conditions do not require convergence of points in the set. They are semialgebraic in $(t,W)$, since $t>0$, $\epsilon$ is rational and the gap is enforced when needed. The failure set is a countable union of closed sets. For each closed set and integer $n\ge1$ the initial states hitting it during $[T,T+n]$ form a closed set by continuous dependence and compactness of the interval. The union gives all failures, so the sets of points at time $T$ are Borel. The choices are countable and cover all trajectories of the lemma on some tail.

### Expansion of close pairs

For two distinct trajectories in such a set write $w=W^{(2)}-W^{(1)}$, evaluating $P,\lambda,DV$ along the first. On any interval with $|w|\le t^{-2}$ Taylor expansion on the convex ball gives
$$
 w'=DV\,w+e_1,\qquad |e_1|\le C_R t^{-2}|w|\le\delta\lambda |w|.
$$
Put $p=Pw$, $z=(I-P)w$. Since $P$ commutes with $DV$, the equations for $p,z$ have linear parts $DV\,p,DV\,z$, with errors bounded by $2\delta\lambda|w|$ from $\dot P$ and $e_1$. In $|z|\le|p|$, $p\ne0$ and $|w|\le\sqrt2|p|$. Hence
$$
 (|p|)'\ge(\alpha-2\sqrt2\delta)\lambda|p|\ge(\alpha/2)\lambda |p|.
$$
At equality $|z|=|p|$ we have $(|z|)'\le(\beta+2\sqrt2\delta)\lambda |p|$, strictly below the first lower bound. Thus the cone is forward invariant while the distance bound holds. If the complement is empty the growth estimate holds everywhere under that bound. For $w(T)\in\operatorname{im}P_0$ we have $|z(T)|\le |w(T)|/10$ and $|p(T)|\ge9|w(T)|/10$.

### Counting records

Fix $B=2^n T$, $n\ge1$. On each $[b,2b]$ with $b=2^i T$, $0\le i<n$, use $m_b=\lceil b^{\epsilon/2}\rceil$ equal parts of length $\Delta=b/m_b$. At each left endpoint $t_0$ record for each coordinate $w$ the coefficients
$$
 c_l=w^{(l)}(t_0)\Delta^l/l!,\qquad 0\le l<k,
$$
rounded to the nearest multiple of $b^{-3}$ with a fixed tie rule. They are the Taylor coefficients in $(t-t_0)/\Delta$ and satisfy $|c_l|\le M_l/l!$. The remainder on the part is at most $(M_k/k!) b^{-k\epsilon/2}$ by the derivative bound. Equal records therefore give distance at most
$$
 \sqrt{D_w}\big(k b^{-3}+2(M_k/k!)b^{-k\epsilon/2}\big)
 \le (2b)^{-2}\le t^{-2}
$$
by the choice of $T$. With $M_*=\max_{l<k}M_l/l!$, each coefficient has at most $(2M_*+3)b^3$ possible recorded values. Thus the logarithm of the number of records is at most
$$
 D_w k\sum_{i=0}^{n-1}2(2^i T)^{\epsilon/2}
 \log\big((2M_*+3)B^3\big)
 \le \frac{2D_w k}{2^{\epsilon/2}-1} B^{\epsilon/2}\log\big((2M_*+3)B^3\big).
$$

Fix $(I-P_0)W(T)$ in the orthogonal splitting at time $T$. Equal records in this fibre give initial differences in $\operatorname{im}P_0$ and ensure the distance bound throughout $[T,B]$. Integrating the growth estimate with $|p(B)|\le2R_0$ gives diameter at time $T$ at most
$$
 \frac{20R_0}{9}\exp\left(-\frac{\alpha}{2\epsilon}(B^\epsilon-T^\epsilon)\right)
$$
per record. The logarithm of the record count is $o(B^\epsilon)$, so the sum of the $j$th powers of the diameter bounds tends to zero. This proves nullity of each fibre by ball coverings. Fubini's theorem on the Borel sets, integer-time pullback and the countable choices prove Lemma 4. $\square$

## 9. Five layers

Suppose $N=5$. Exclude the null sets of Section 1 and Lemmas 2 and 4, using the rank covers of Section 6. Assume a remaining start has a bad limit $q$. All estimates of Section 7 then hold.

### Squared product and endpoint estimates

For every $0<\eta<1$ we eventually have $\max(0,\lambda)\le t^{-1+\eta}$. Indeed if this failed along an unbounded sequence, choose a rational $\gamma$ with
$$
 (p-2)(1-\eta)<\gamma<(p-2)(1-\eta/2).
$$
By (2), $\lambda/s_0^\gamma$ would tend to positive infinity along that sequence. It is a semialgebraic observable of the physical state for the fixed $q$, so the same limit holds on the tail. Then $\lambda\ge s_0^\gamma\ge t^{-1+\eta/2}$ eventually, since $s_0^\gamma\asymp t^{-\gamma/(p-2)}$. This contradicts the exclusion in Lemma 4, as $\lambda\to0$. This argument uses no stabilization of tests involving time.

We obtain
$$
 |K|^2=o(e). \tag{7}
$$
For $2<p\le4$, (4) and (6) give $|K|^2=o(s_0^4)=o(e)$ by (2). For $p>4$ choose $0<\eta<1$ so $2(p-2)(1-\eta)>p$. Since $a\asymp s_0^{p-1}$, (2) to (4) give
$$
 |K|\le C(t^{-1+\eta}+a)=O(s_0^{(p-2)(1-\eta)}),
$$
which again proves (7).

As $|\Psi|\le C|K|$ and $f_0=e+O(a^2)$, it follows that $-\operatorname{tr}(ADJK)\sim e$. Scaling $A$ alone gives
$$
 \langle\nabla_A f_0,A\rangle
 =-\operatorname{tr}(ADJK)+\langle\Psi,X_N K[A\ 0]\rangle
 =-\operatorname{tr}(ADJK)+O(|K|^2).
$$
Scaling $J$ gives the same estimate with product derivative $\binom{J}{0}KX_1$. Both pairings are asymptotic to $e$. Since both gradients are $O(a)$, (2) implies $|A|,|J|\ge c s_0$.

Write $B=X_2$, $C'=X_3$, $D'=X_4$, so $K=D'C'B$. In slot 2 take a unit rank-one variation $xy^T$ maximizing $|D'C'x|$ and $|y^TA|$ separately. Their product is at least $c|D'C'||A|$ by equivalence of matrix norms in fixed dimensions. In slot 4 maximize $|Jx|$ and $|y^TC'B|$ in the same way. Equation (5) gives
$$
 \begin{aligned}
 |D'C'||A|&\le C\sqrt{\nu}(\sqrt{\nu}+|D'C'|),\\
 |J||C'B|&\le C\sqrt{\nu}(\sqrt{\nu}+|C'B|).
 \end{aligned}
$$
Since $\sqrt{\nu}=o(s_0)$ the terms linear in the two products on the right can be absorbed. Thus
$$
 |D'C'|+|C'B|\le C\nu/s_0=o(s_0),\qquad
 |D'C'|+|C'B|=o(\sqrt{\nu}).
$$
Here $\nu>0$ on the tail by (4) and $|K|\ge c s_0^3$.

### A nonzero outer middle layer

Suppose first $D'(q)\ne0$. At each time take a singular value decomposition of $B$ with pairs $Bv=bw$, $B^Tw=bv$ of unit vectors and $b\ge0$. For $b>0$ choose a unit vector $x$ with $|D'x|=\|D'\|$, bounded below uniformly. The slot 3 variation $xw^T$ gives $K_3[xw^T]=b D'x v^T$, so (5) implies
$$
 b|v^T A|\le C\sqrt{\nu}(\sqrt{\nu}+b).
$$
Decompose $I$ as the sum of
$$
 I_b=\langle E,X_N D'C'(bwv^T)X_1\rangle
     =\langle E,X_N Kvv^TX_1\rangle
$$
over the singular pairs, counting multiplicities. Take any sequence of times tending to infinity and a subsequence on which every ordered $b/s_0$ has an extended limit. The number of terms is fixed and all estimates are independent of the choices of singular vectors.

* If $b/s_0\to0$, then $I_b=\langle\nabla_B f_0,bwv^T\rangle=O(ab)=o(s_0a)$, including zero singular values.
* If $b/s_0$ tends to a finite positive number, then $|v^TA|\le C(\nu/b+\sqrt\nu)=o(s_0)$. The pairing $\langle\nabla_A f_0,vv^TA\rangle$ equals $\langle E,X_N Kvv^T[A\ 0]\rangle$. Subtracting it from $I_b$ leaves $\langle E,X_N Kvv^T[0\ P]\rangle$. The target part of this difference vanishes because $T$ has zero columns on the $P$ block. Its remaining part is bounded by $C|\Psi||K|=O(|K|^2)$. Consequently $|I_b|\le Ca|v^TA|+C|K|^2=o(s_0a)$ by (7) and (2).
* If $b/s_0\to\infty$, the limiting ordered singular value is positive. Indeed ordered singular values change by at most $\|B-B(q)\|=O(s_0)$ by their variational characterization. Thus $b$ stays bounded below and $b|C'w|=|C'Bv|\le |C'B|=o(s_0)$. Since $ww^TB=bwv^T$, the identity $I_b=\langle\nabla_{C'}f_0,C'ww^T\rangle$ gives $I_b=o(s_0a)$.

The sum contradicts $I\ge c s_0a$. This rules out $D'(q)\ne0$ regardless of $B(q)$.

If $B(q)\ne0$, replace $(X_1,\ldots,X_5)$ by $(X_5^T,\ldots,X_1^T)$ and $T$ by $T^T$. The new $D'$ is $B^T$, the new $B$ is $(D')^T$, and the new $A,J$ are $J^T,A^T$. The product and error transpose, preserving $I$, and the raw gradient and Hessian transform by an orthogonal permutation and transposition of entries. Hence $\nu$ and the gradient bound are unchanged. The two middle product estimates interchange, (5) interchanges its two summands in reversed slots and (7) is unchanged. The preceding argument applies with these values and the same $s_0,a,e$. This use of reversal concerns only pointwise residual estimates.

### Both outer middle layers zero at the limit

It remains to consider $B(q)=D'(q)=0$. Then $B,D'=O(s_0)$, so $l_3=|D'||B|=O(s_0^2)$. Also $l_2=|D'C'||I_{b_1}|$ and $l_4=|I_{b_4}||C'B|$ are $o(\sqrt\nu)$. Thus all three slot differentials of $K$ vanish at $q$. By Lemma 1 the raw residual Hessian there is zero. Since its $yy$ block would be positive definite if present, there is no $y$ in this chart. The reduced Hessian is the raw residual Hessian with passive zeros.

For each middle slot the pure value on a unit vector is at most $C l_i^2$ by the Gram formula. For slots 2 and 4 this is $o(\nu)=o(h)$ by (3). For slot 3 it is $O(s_0^4)=o(h)$ because
$$
 c s_0^3\le |K|\le C\nu=o(h).
$$
Each endpoint pure value is $O(|K|^2)=o(h)$ as well. The normalized Hessian therefore has limiting trace zero, impossible for the positive semidefinite norm-one limit in (1). This completes the five-layer case and the proof of Theorem 3. $\square$

## References

[1] [Three-layer linear networks](../linear-networks-three-layers/PROOF.md).

[2] [Four-layer linear networks](../linear-networks-four-layers/PROOF.md).

[3] [Square linear networks of any depth](../linear-networks-any-depth/PROOF.md).

[4] [Square linear networks of every depth and width](../linear-networks-every-depth/PROOF.md).

[5] T. Do, A. Jentzen, B. Kuckuck. *Non-oscillation of gradient trajectories for definable potentials.* arXiv:2612.33902, 2026. Theorem 1.1, quoted in [4, Section 6].

[6] B. Bah, H. Rauhut, U. Terstiege, M. Westdickenberg. *Learning deep linear neural networks: Riemannian gradient flows and convergence to global minimizers.* Information and Inference 11, 2022. arXiv:1910.05505.

[7] Y. Chitour, Z. Liao, R. Couillet. *A geometric approach of gradient descent algorithms in linear neural networks.* arXiv:1811.03568.
