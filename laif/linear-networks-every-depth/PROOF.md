# Gradient flow of square linear networks of every depth and width

## 1. Statements

Fix integers $N\ge3$, $n\ge1$ and an invertible real $n\times n$ matrix $M$. Give $\mathcal W=(\mathbb R^{n\times n})^N$ the sum of the Frobenius inner products $\langle A,B\rangle=\operatorname{tr}(A^TB)$. Write $|\cdot|$ for Euclidean and Frobenius norms and $\|\cdot\|$ for operator norms. Put
$$
 F(W)=W_N\cdots W_1,\qquad L(W)=\tfrac12|F(W)-M|^2,\qquad
 \dot W=-\nabla L(W).
$$
A start is $W(0)$ and nullity refers to Lebesgue measure. The minimum is zero, attained with $W_N=M$ and all earlier factors equal to the identity. A critical point is **bad** if $F\ne M$, a **strict saddle** if its Hessian has a negative eigenvalue, and **non-strict** if its Hessian is positive semidefinite.

A set $A\subset\mathcal W$ **stabilizes** along a solution if for some finite $T_A$ either $W(t)\in A$ for every $t\ge T_A$ or $W(t)\notin A$ for every $t\ge T_A$. A solution is **tame** if every semialgebraic subset of $\mathcal W$, with real coefficients allowed, stabilizes along it.

**Theorem 1.** Fix the charts and countable cover from Sections 2 and 3 and the partitions and cell decompositions from Section 4 before choosing a start. They define a countable family $\mathcal A$ of semialgebraic sets. The starts whose solution converges to a bad critical point and along which every member of $\mathcal A$ stabilizes form a null set.

**Corollary 1.** The starts with a tame solution converging to a bad critical point form a null set.

**Corollary 2.** For all $N\ge3$, $n\ge1$ and invertible $M$, almost every start converges to a global minimizer. This uses the non-oscillation theorem [6, Theorem 1.1], quoted in Section 6. Theorem 1, Corollary 1 and Theorem 2 do not use it.

**Theorem 2.** Let $q$ be a non-strict bad critical point and let $k$ count all its singular layers. Then $3\le k\le N$. There are a neighbourhood of $q$ and $c>0$ depending on $q$ and the fixed problem such that throughout this neighbourhood
$$
 |\nabla L(W)|\ge c\,|L(W)-L(q)|^{1-1/k}.
$$
The exponent cannot in general be decreased for fixed $k$, even on the side $L>L(q)$. For any solution converging to $q$, put $e(t)=L(W(t))-L(q)$. On a tail,
$$
 e(t)=O(t^{-k/(k-2)}),\qquad
 |W(t)-q|\le\int_t^\infty |\dot W(s)|\,ds
 \le C e(t)^{1/k}=O(t^{-1/(k-2)}).
$$
One may replace $k$ by $N$ in these bounds. The tail and the constants in the time estimates may depend on the solution.

## 2. Flow and local coordinates

By [3, Theorem 1], for precisely these square widths, depth and invertible target, every solution exists for all forward time, is bounded, has finite length and converges to a critical point. Denote the time maps by $\Phi_t$. Uniqueness, smooth dependence and the local backward flow give smooth diffeomorphisms onto open images for fixed $t\ge0$. Null sets have null preimages by a countable cover on which the inverse is Lipschitz. The same applies to coordinate changes.

Stationary starts form a null set since some partial derivative of the nonconstant polynomial $L$ is a nonzero polynomial. For strict saddles the argument of [3, Section 2.1], the general form of [2, Lemma 3.3], applies as follows. The map $\Phi_1$ is a smooth diffeomorphism of $\mathcal W$ onto an open set, and at such a point $q$ its differential $\exp(-D^2L(q))$ has an eigenvalue greater than one. The centre-stable manifold theorem in [1, Section 2, T3] applies to $\Phi_1$. In a ball about $q$ all points whose non-negative integer iterates stay in the ball lie on a $C^1$ submanifold of positive codimension. Cover the strict saddles by countably many corresponding half-radius balls. Every solution converging to a strict saddle has an integer tail in one of the larger balls, so the countable union of the integer-time preimages of these submanifolds suffices.

### The residual loss

At a critical point let $r=\operatorname{rank}F$. As in [3, Section 6.1], take the orthogonal projections $P,Q$ onto the column space of $W_N\cdots W_2$ and the row space of $W_{N-1}\cdots W_1$, respectively. The two outer gradient equations give $P(F-M)=(F-M)Q=0$, so $F=PM=MQ$. Both projections have rank $r$ by invertibility. Thus $r=n$ implies $F=M$. In orthonormal singular bases of the restrictions of $M$ to the image and kernel of $Q$, with corresponding output bases,
$$
 M=\operatorname{diag}(\Lambda,T),\qquad F=\operatorname{diag}(\Lambda,0),
$$
where $\Lambda=\operatorname{diag}(s_i)$ and $T=\operatorname{diag}(t_j)$ are positive diagonal of sizes $r$ and $m=n-r$.

Centre a chart at a non-strict bad point $q_*$. If $0<r<n$, [3, Propositions 6.1 and 6.2] give $t_j\le s_i$ for all pairs and coordinates $(u,b)$, $b=(z,X_1,\ldots,X_N)$, with $X_i$ real $m\times m$ matrices. In these coordinates
$$
 \begin{aligned}
 \Psi&=X_N\cdots X_1,\qquad w(u)=u_{21}(\Lambda+u_{11})^{-1}u_{12},\\
 U(u,b)&=L(W)=\tfrac12|u|^2+\tfrac12|\Psi+w(u)-T|^2,\\
 f(b)&=U(0,b)=\tfrac12|\Psi-T|^2,\qquad
 \operatorname{rank} W_i=r+\operatorname{rank} X_i .
 \end{aligned}
$$
Here $u=(u_{11},u_{12},u_{21})$ uses the block sizes of $M$ and the induced Euclidean structure on the subspace $(u_{21})_{ji}+(u_{12})_{ij}=0$ for every tied pair $s_i=t_j$. The coordinates $z$ include the rotations removed by this restriction.

The chart can be taken Nash, meaning analytic and semialgebraic. The unsliced coordinates and inverse in the proof of [3, Proposition 6.1] are rational in the chosen bases. For the slice take a skew matrix $B$ with entries $B_{r+j,i}=-B_{i,r+j}=\theta_{ji}$ for tied pairs and all other entries zero. Use $O=(I+B/2)(I-B/2)^{-1}$ and send the outer factors of a slice representative to $O W_N$ and $W_1 O^T$. This orthogonal rotation commutes with $M$, hence preserves the loss and all ranks. Its differential at zero is $B$ in the indicated direction. At the centre the product variation is $BF-FB$, giving $s_i\theta_{ji}$ in both cross entries of each tied pair. Thus the missing half-sums have an invertible derivative in the rotation parameters, and the slice directions span the kernel of their differential. The inverse function theorem gives a chart, with semialgebraic inverse by restricting the graph to a small open box and interchanging coordinates. This change preserves the displayed formula.

At the centre $u=0$, $\Psi=0$. The block $U_{uu}$ is positive definite nearby by [3, Proposition 6.2]. Indeed the cross terms at the centre give forms $x^2+y^2-2(t_j/s_i)xy$, restricted to $y=-x$ at equality. Since $Dw(0)=0$, $U_u(0,b)=0$ identically, so $U_{ub}(0,b)=0$ and all nearby critical points have $u=0$. Their remaining equation is $\nabla f=0$. Since $\Psi-T$ stays invertible, the first residual gradient block $(X_N\cdots X_2)^T(\Psi-T)$ forces $\Psi=0$. For $r=0$ take $X=W$ in the chosen outer bases, $T=M$ in those bases, and omit $u,z$. The first gradient equation gives the same conclusion near the centre.

Put $g=\nabla f$, $H=Dg$, $h=|H|$. At every non-strict critical point in the chart, congruence of Hessians at critical points and the block decomposition $\operatorname{diag}(U_{uu},H)$ give $H\ge0$. The residual problem has depth $N$, width $m\ge1$, invertible target $T$ and zero product there. By [3, Proposition 4.1] its Hessian vanishes and $X_N\cdots X_2=0$. The passive $z$ rows and columns vanish identically. Thus the full Hessian at such a point has exactly the rank of the $u$ block. At the centre the vanishing suffix and invertible residual error are the hypotheses of [3, Lemma 4.2], giving locally
$$
 0\le\operatorname{tr}H\le C h^2.                                      \tag{1}
$$
The operator norm in that bound is at most $h$. The lower bound follows because $\Psi$ is affine in each slot separately, so each diagonal second derivative of $f$ is a squared norm.

## 3. Equations near a non-strict bad point

All local bounds in this section are fixed per chart. We use open boxes with closure inside larger coordinate neighbourhoods on which the indicated derivatives are bounded. Constants denoted by $C$ may increase between estimates. We use the standard semialgebraic facts of projection, cell decomposition with $C^1$ cells, curve selection, one-variable monotonicity and the dimension drop of the frontier.

### Smallness of the residual gradient

Locally $g=0$ on $\{h=0\}$. Indeed this semialgebraic set in an initial box has finitely many connected components, each connected by piecewise $C^1$ paths. On each component $Dg=0$, so $g$ is constant. Exclude by shrinking all components whose closure misses the centre. On those remaining the constant is zero by continuity at the centre.

At every remaining zero $s_0$ of $h$,
$$
 |g|=o(h)\quad\text{as }s\to s_0,\quad h(s)>0.                         \tag{2}
$$
Otherwise for some $\epsilon>0$ the set $\{h>0,\ |g|\ge\epsilon h\}$ has $s_0$ in its closure. Select a continuous semialgebraic arc $\gamma$ from $s_0$ in this set for positive parameter, $C^1$ away from zero. Near zero, $h\circ\gamma$ is nondecreasing since it is positive and tends to zero. The length from zero to parameter $a$ tends to zero by monotonicity of each coordinate on a short interval. Thus
$$
 |g(\gamma(a))|\le\int_0^a h(\gamma(y))|\gamma'(y)|\,dy
 \le h(\gamma(a))\operatorname{length}(\gamma|_{[0,a]}),
$$
a contradiction. In a smaller closed box the zeros are compact, so for each $\epsilon>0$ there is a neighbourhood of them on which $|g|\le\epsilon h$. We first arrange $|g|\le h$ near the centre. Smaller ratios will only be needed on tails tending to such zeros.

### A change of variables

Write $G$ for the inverse metric in $(u,b)$, so the velocity there is $-G\nabla U$. With $b_*$ the centre value, put
$$
 J=G_{uu}(0,b_*)^{1/2},\qquad D(b)=G_{bu}(0,b)G_{uu}(0,b)^{-1},
 \qquad v=J^{-1}u,\qquad s=b-D(b)u .
$$
This Nash change has invertible triangular differential on $u=0$ and has a local Nash inverse. Write $x=(v,s)$, $\dot x=\mathcal V(x)=(P,Y)$, and evaluate $g,H,h$ at $s$. If $u$ is absent take $s=b$, omit $v,P$ and use the identity metric. The new inverse metric $\widehat G$ is the congruence of $G$ by the coordinate differential. At $v=0$ the two block rows of the differential are $(J^{-1},0)$ and $(-D,I)$, so $\widehat G_{vs}=0$ and
$$
 \widehat G_{ss}=R(s)=G_{bb}-G_{bu}G_{uu}^{-1}G_{ub}>0
$$
with the right side evaluated at $(0,s)$. Also $\widehat G_{vv}=I$ at the centre.

Let $\widehat U$ be the new potential. At $v=0$ its $s$ gradient is $g$, and its $v$ gradient is $(D(s)J)^Tg$ since the inverse differential gives $b_v=D(s)J$. Hence $\widehat U_{vs}=O(h+|g|)$ there. At the centre $g=H=0$ and the $v$ Hessian is $A_0=J^TU_{uu}J>0$. Consequently the field has derivative $A=\operatorname{diag}(-A_0,0)$ there. Choose $a>0$ with $A_0\ge 2aI$, or $a=1$ in the absence of this block. On a sufficiently small box,
$$
 \begin{aligned}
 \operatorname{sym}P_v&\le-aI, &P(0,s)&=O(|g|), &P_s&=O(h+|v|),\\
 Y(0,s)&=-R(s)g, &Y_s&=-R(s)H+O(|g|+|v|), &Y_v&=O(h+|v|).
 \end{aligned}                                                         \tag{3}
$$
Here $\operatorname{sym}B=(B+B^T)/2$. At $v=0$ the $P_s$ estimate follows by differentiation of the smooth coefficient of $g$ in $P(0,s)$. For $Y_v$, derivatives of metric coefficients multiply gradients of size $O(|g|)$, the $vv$ Hessian is multiplied by the zero mixed block, and the remaining term uses $\widehat U_{sv}$. Differentiation of $-Rg$ gives the $Y_s$ formula there. Bounded second derivatives of the field give the errors away from $v=0$.

### Two kinds of tails

Fix $C\ge1$ from (3) and bounded first derivatives so that
$$
 (|v|)'\le-a|v|+C|g|\quad(v\ne0),\qquad
 |\mathcal V|\le C(|v|+|g|),\qquad |\dot g|\le C h(|v|+|g|).
$$
The first bound uses integration of $P_v$ along the segment from $(0,s)$ to $(v,s)$. Choose $C_0>2C/a$ and shrink until $C_0 C(1+C_0)h<a C_0-C$. For nonstationary solutions the cone $|v|\le C_0|g|$ is forward invariant while in the box. At equality both norms are positive, since $v=g=0$ would imply stationarity by uniqueness, and
$$
 (|v|-C_0|g|)'\le[-aC_0+C+C_0 C(1+C_0)h]|g|<0 .
$$
For a nonstationary tail staying in the box and converging to a non-strict bad point there, either it stays outside or it enters and remains inside. Outside, $|v|$ decays at least at rate $a/2$ and the speed is bounded by $C(1+1/C_0)|v|$. Inside, $g\ne0$, hence $h>0$, and
$$
 |v|\le C_0|g|,\qquad |(\log |g|)'|\le C(1+C_0)h,\qquad
 \int^\infty h\,dt=\infty .                                          \tag{4}
$$
The integral diverges because $g\to0$. In the absence of $v$ only the inside case occurs.

### Nullity outside the cone

Write $\mathcal V(x)=Ax+E(x)$. Fix a bound $C_2$ for $\|D^2E\|$ on a larger convex box, then shrink the working box $B$ until
$$
 \epsilon=\sup_B\|DE\|+C_2\operatorname{diam} B<a/12 ,
$$
which is possible since $DE$ vanishes at the centre. Consider two outside tails with time reset to zero, staying in $B$ and tending to non-strict bad points $x_i^\infty$ in $B$. Set $a_i=x_i-x_i^\infty$, $d=a_1-a_2$, $q=x_1^\infty-x_2^\infty$. Integrating the speed estimate gives $|a_i(t)|\le C_1 e^{-at/2}$ with $C_1$ uniform by boundedness of the initial $v$. Subtracting the stationary equations gives
$$
 d'=Ad+E(x_1)-E(x_2)-E(x_1^\infty)+E(x_2^\infty).
$$
Integrate the two differences along the segments from the second point to the first, at time $t$ and at the limit. The segment vectors are $q+d$ and $q$, and corresponding points differ by $a_2+\theta d$ for $0\le\theta\le1$. The forcing has norm at most
$$
 \sup_B\|DE\|\,|d|+C_2(|a_2|+|d|)|q|
 \le \epsilon |d|+C_2 C_1 e^{-at/2}|q|.
$$
Put $D_0=\sup_{t\ge0}e^{at/4}|d(t)|<\infty$. Integrate the $v$ part forward with kernel bounded by $e^{-a(t-s)}$, and the $s$ part backwards from its zero limit. After weighting, the two kernel integrals are at most $4/(3a)$ and $4/a$, so
$$
 D_0\le |d_v(0)|+(6/a)(\epsilon D_0+C_2 C_1|q|).
$$
Absorption and $q_v=0$ show that the initial point is a single-valued Lipschitz function of $(v(0),s^\infty)$ on the set of realized parameters. Indeed $|x_1(0)-x_2(0)|\le |q|+D_0$. This domain is null in the full coordinate dimension since $g(s^\infty)=0$ and $f$ is a nonconstant polynomial. A Lipschitz image of a null set in the same dimension is null by the ball covering criterion. This proves nullity for the whole box at once.

Fix these boxes at all non-strict bad centres and choose a countable subcover by their interiors in weight space. All subsequent constructions use just this cover. Taking inverse images at all non-negative integer times accounts for every outside tail.

## 4. Comparison and the family of sets

### A path bound

For a bounded semialgebraic set $Z$ there are a finite semialgebraic partition and a constant $K_0\ge1$ such that two points of one piece can be joined in $\overline Z$ by a rectifiable path of length at most $K_0$ times their distance.

Here is a proof of this closure version of bounded turning. Induct on dimension, using singletons in dimension zero. Up to pieces of smaller dimension we can partition a set of dimension $d$ into graphs of $C^1$ semialgebraic functions $f$ on bounded open subsets $U$ of coordinate $d$-planes with $\|Df\|\le C$. Indeed first decompose into smooth cells. On a $d$-cell choose at each point a coordinate projection maximizing the absolute $d$-minor of an orthonormal tangent frame, breaking ties in a fixed order. This choice is semialgebraic and independent of the frame. The sum of squares of the minors is one, so the chosen projection on the tangent space has least singular value bounded below by the reciprocal square root of the number of minors, since the other singular values are at most one. For each choice the fibres are discrete by local invertibility on the cell, hence finite by semialgebraicity. Cylindrical $C^1$ cell decomposition over the projected coordinates gives graphs, and those of dimension $d$ have open bases and the asserted derivative bound by the tangent estimate. Pieces of smaller dimension satisfy the assertion by induction.

For one such graph $G$, choose semialgebraically a nearest boundary point $b(x)\in\partial U$ for $x\in U$, for instance the lexicographically first minimizer on the compact boundary in the base plane. Write $a(x)=|x-b(x)|$. The segment up to but excluding $b(x)$ lies in $U$. Its lift has length at most $C' a(x)$, $C'=\sqrt{1+C^2}$, so it ends at a well-defined point $e(x)\in\overline G\setminus G$. This endpoint is semialgebraic as a function of $x$ by the limit formula and quantifier elimination. Partition the graph by the piece containing $e(x)$ in the inductive partition of $\overline G\setminus G$, which has smaller dimension.

Let $\widehat x,\widehat y$ be lifts in one piece. If $|x-y|<a(x)$ the direct segment lifts to a path of length at most $C'|\widehat x-\widehat y|$. Otherwise $a(x)\le |x-y|$ and $a(y)\le2|x-y|$ by the distance inequality. The two lifted segments to the boundary then have total length at most $3C'|x-y|$, so $|e(x)-e(y)|\le(1+3C')|\widehat x-\widehat y|$. Join these endpoints by induction in $\overline{\overline G\setminus G}\subset\overline G$. This proves the bound, taking the maximum over finitely many pieces.

### Comparison at a common scale

In each box $B$ of Section 3 fix the open set
$$
 \Omega=\{x\in B\mid h>0,\ |v|<2C_0|g|\},
$$
using just $h>0$ when $v$ is absent. Fix an integer $B_0\ge1$ with $|DY|\le B_0h$ on $\Omega$, possible by (2), (3) and $|g|\le h$. Here $DY$ includes both columns of blocks, and matrix distances in this construction use Frobenius norms.

**Comparison lemma.** For every $\eta>0$ there are $\delta,\sigma_0>0$ independent of $D$ such that for each matrix $|D|\le2B_0+1$ of the shape of $DY$ there is a finite semialgebraic labelling $\mathcal L_{\eta,D}(x,\sigma)$ for $\sigma>0$ with the following property. If $0<\sigma<\sigma_0$, $x,y\in\Omega$ have the same label at $\sigma$ and both satisfy
$$
 |h/\sigma-1|<\delta,\qquad |DY/\sigma-D|<\delta,                       \tag{5}
$$
then
$$
 |Y(x)-Y(y)-\sigma D(x-y)|\le\eta\sigma|x-y|.                          \tag{6}
$$

**Proof.** Form one semialgebraic set $Z$ of $z=(x,b,c,U)$ with $x\in\Omega$, $b,c>1$ and
$$
 |U/b|<2B_0+2,\qquad |bh(x)-1|<1/c,\qquad |bDY(x)-U/b|<1/c .
$$
Apply the path bound to the bounded set $I(Z)$, $I(z)=z/|z|^2$. Fix its partition and $K_0$ once per chart, independently of $\eta,D$. Put $K=8K_0$, $L_0=\operatorname{diam} B$. Choose an integer $c>\max(2,2KL_0,4K/\eta)$ and $\delta=1/c$. Choose $\sigma_0$ so small that $b=1/\sigma$ for $0<\sigma<\sigma_0$ satisfies
$$
 b>\max(2,2K_0 L_0,2KL_0,KL_0 c(5B_0+3)).
$$
Use the partition index of $I(x,b,c,bD)$ as label when $(x,b,c,bD)\in Z$ and a dummy value otherwise.

Under (5) both tuples $z,z'$ belong to $Z$ and differ only in $x,y$. The joining path in $\overline{I(Z)}$ has length at most
$$
 K_0|I(z)-I(z')|=K_0|x-y|/(|z||z'|).
$$
Every point of the path has norm at least $|z|^{-1}(1-K_0L_0/|z'|)\ge1/(2|z|)$, because $|z'|\ge b>2K_0 L_0$. Inversion is therefore Lipschitz on the path with constant at most $4|z|^2$ and gives a path in $\overline Z$ of length at most $4|z|^2$ times this bound, hence at most $K|x-y|$ since $|z|/|z'|\le1+L_0/b\le2$. Parametrize by arc length with coordinates $(x_s,b_s,c_s,U_s)$. Each auxiliary coordinate changes by at most $KL_0$, so $b_s\ge b/2$, $c_s\ge c/2$. All defining inequalities hold weakly on the path by continuity on $\overline B$, including $|DY(x_s)|\le B_0h(x_s)$. With $U=bD$,
$$
 \begin{aligned}
 |bDY(x_s)-D|
 &\le 2/c+|b-b_s||DY(x_s)|+|U_s/b_s-U/b|\\
 &\le 2/c+\frac{KL_0}{b_s}\big[B_0(1+2/c)+1+2B_0+2\big]\le4/c .
 \end{aligned}
$$
Integrating $DY-\sigma D$ on the projected path from $y$ to $x$ proves (6) since $4K/c<\eta$. $\square$

### Explicit tests in weight space

Fix the above choices for every chart and every rational $0<\eta<1$, using for instance the least admissible integer $c$ and the reciprocal of an integer satisfying the strict lower bounds for $b$ as $\sigma_0$. For every rational matrix $D$ with $|D|\le 2B_0+1$, choose a rational $0<r_0<1/2$ so small that
$$
 \frac{r_0}{1-r_0}<\delta,\qquad
 \frac{\delta/2+(2B_0+1)r_0}{1-r_0}<\delta .
$$
Then $|DY/h-D|<\delta/2$ gives (5) for $\sigma=rh$ whenever $|r-1|<r_0$. On $\Omega\times(1-r_0,1+r_0)$ take a finite cylindrical semialgebraic cell decomposition compatible with the values of
$$
 (x,r)\longmapsto\mathcal L_{\eta,D}(x,rh(x))
$$
with $r$ last. Over each base cell $C$ it gives ordered endpoint functions $\zeta_0=1-r_0<\zeta_1<\cdots<\zeta_j=1+r_0$ and a fixed label on each open strip between consecutive graphs. Fix one such decomposition for each datum.

Write $\mathcal D a=Da\,\mathcal V$ for differentiation along the field. Define $d=-h/(\mathcal D h)$ where $h>0$ and $\mathcal D h<0$. The family $\mathcal A$ consists of the following sets transported from each box to $\mathcal W$ by the inverse chart, with points outside the chart excluded. In each formula restrict to the indicated domain of definition. Take all rational $a$, all matrix entries and all the decompositions just fixed.

* On $h>0$ take $\{\mathcal D h<0\}$, $\{(DY/h)_{ij}>a\}$ and $\{\mathcal D(1/h)>a\}$.
* On $h>0$, $\mathcal D h<0$ take $\{\mathcal D d>a\}$.
* Take every base cell $C$ and every $\{x\in C\mid\zeta_i(x)>a\}$ for its interior endpoints.

These are countably many semialgebraic sets. Differentiation on the displayed open domains preserves semialgebraicity, by the difference quotient definition and quantifier elimination. No time, auxiliary scale or second solution is a variable of a test. For a real function defined along a tail, stabilization of all its rational upper level tests gives a limit in $[-\infty,\infty]$, since a rational strictly between the lower and upper limits would contradict stabilization.

## 5. Expansion on the inside tails

Consider a nonstationary solution converging to a non-strict bad point inside a fixed chart, satisfying (4) on a tail and stabilizing the sets of Section 4. Thus $h\to0$, $|v|\le C_0|g|=o(h)$ and the tail lies in $\Omega$. The bounded matrix $DY/h$ has a limit $D_*$ by the entry tests. Denote the $v$ and $s$ column blocks by superscripts. By (3) and invertibility of $R_\infty=\lim R(s(t))$,
$$
 H/h\longrightarrow H_*=-R_\infty^{-1}D_*^s .
$$
This symmetric matrix has Frobenius norm one and trace zero by (1). It has eigenvalues of both signs. The matrix $-R_\infty^{1/2}H_*R_\infty^{1/2}$ is congruent to $-H_*$ and similar to $D_*^s$, so both signs occur in its spectrum. Choose an orthogonal diagonalizer $O$ for it, with the largest eigenvalue $\lambda>0$ first, of multiplicity $j\ge1$. With $S_*=R_\infty^{1/2}O$ we have
$$
 S_*^{-1}D_*^s S_*=\operatorname{diag}(\lambda I_j,A_1),\qquad
 A_1=A_1^T\le\mu I,\quad \mu<\lambda .
$$
Here $\mu$ is the largest eigenvalue on the nonempty complement.

### Countable choices for comparison

The following data range over a fixed countable list. Include all integers $1\le j<\dim s$, all rational $\alpha>0$, $\beta<\alpha$ and all integers $H_0>2B_0+1$. The limiting real matrices serve only to show that some item of the list works.

1. For the given limit take its multiplicity $j$, then $\max(0,\mu)<\alpha<\lambda$, $\mu<\beta<\alpha$ and $H_0$ larger than $\|S_*\|,\|S_*^{-1}\|,2B_0+1$. Set $\epsilon=\min(\alpha,\alpha-\beta)/20$.
2. Choose rational $0<\rho,\eta<1$ with $H_0^2\rho<\epsilon$ and $3H_0^2\eta<\epsilon$. Use $\delta,\sigma_0$ already fixed for $\eta$ in the original coordinates.
3. Choose an invertible rational $S$ and rational $D$ such that $\|S\|,\|S^{-1}\|\le H_0$, $|D|\le2B_0+1$, $|D-D_*|<\delta/4$ and
$$
 \|S^{-1}D^s S-\operatorname{diag}(\lambda I_j,A_1)\|<\epsilon.
$$
This is possible by continuity and $|D_*|\le B_0$. To specify the list without any limit, retain all such norm-bounded rational $S,D$ for which $S^{-1}D^s S$ is within $\epsilon$ in operator norm of some $\operatorname{diag}(\lambda_0 I_j,A_2)$ with $\lambda_0\ge\alpha$, $A_2=A_2^T\le\beta I$. No choice of witness enters the list.
4. Use open subboxes $B'$ with rational endpoints and $\overline{B'}\subset B$ satisfying $\sup_{B'}\|P_s\|<a\rho/(2H_0)$ when $v$ is present. One contains the limit by (3). Use coordinates $(p,q)=S^{-1}s$, where $p$ has dimension $j$.

Consider two different solutions staying in this subbox in $\Omega$. Suppose that throughout an interval they satisfy (5) with common continuous $0<\sigma(t)<\sigma_0$ and have equal labels at that scale. Write $V,P_1,Q_1$ for their differences in $v,p,q$. The cone
$$
 |Q_1|\le |P_1|,\qquad |V|\le\rho |P_1|                                \tag{7}
$$
is forward invariant on this interval, and within it
$$
 (|P_1|)'\ge (\alpha/2)\sigma |P_1| .                                  \tag{8}
$$
Indeed $P_1\ne0$ in the cone by uniqueness. After applying $S^{-1}$ to (6), the derivative of $(P_1,Q_1)$ divided by $\sigma$ differs from $\operatorname{diag}(\lambda_0 I_j,A_2)(P_1,Q_1)$ by at most
$$
 (H_0^2\rho+\sqrt2\epsilon+3H_0^2\eta)|P_1|<4\epsilon |P_1|.
$$
The three terms come from $S^{-1}D^v V$, the approximation of the $s$ block and the chord error, using $|x_1-x_2|\le3H_0|P_1|$. Thus the lower derivative bound is $(\alpha-4\epsilon)\sigma|P_1|$. At $|Q_1|=|P_1|$ the upper bound for $(|Q_1|)'$ is $(\beta+4\epsilon)\sigma|P_1|$, strictly smaller. At $|V|=\rho|P_1|$, integration of the derivative of $P$ along the straight segment in the convex subbox gives
$$
 (|V|)'\le(-a\rho+\sqrt2 H_0\sup_{B'}\|P_s\|)|P_1|<0 .
$$
Both boundary inequalities point strictly into (7), proving invariance and (8).

### A common interval of scales

For the data selected above, eventually $|DY/h-D|<\delta/2$. The base cell of the decomposition for $\eta,D$ is eventually fixed, since the finite partition covers $\Omega$ and each cell stabilizes. Its bounded endpoints have limits by the level tests. As the two outer endpoints are distinct, some consecutive limits have a positive gap. Choose rational $l<u$ strictly within this gap. On a tail there is one label $\ell$ for every
$$
 lh(t)\le\sigma\le uh(t),
$$
because the entire closed interval of ratios lies in the same open strip. Increase the starting time until $uh<\sigma_0$. Include $l,u,\ell$ and the base cell in the list of data, using all rational bands strictly within $(1-r_0,1+r_0)$ and all allowed cells and labels.

Two tails with these same data and $l/u\le h_1/h_2\le u/l$ throughout an interval admit the continuous common choice
$$
 \sigma=l\max(h_1,h_2).
$$
It belongs to both bands, so (5) and the label agreement hold there. In particular (8) applies to any such pair starting in (7).

## 6. Time estimates and nullity

### The two possibilities for the scale

Along the tail under consideration, $h'<0$ eventually by the sign test, since $h>0$ and $h\to0$ exclude eventual nondecrease. We cannot have $h=o(1/t)$. In that case, with $C_1=C(1+C_0)$ from (4), eventually $C_1 h\le1/(2t)$, giving $|g(t)|\ge c t^{-1/2}$ by integration for a trajectory-dependent $c>0$. This contradicts $|g|=o(h)$.

The tests give $(1/h)'\to b\in[0,\infty]$. Integration gives $1/(th)\to b$ by averaging, also for an infinite limit by using arbitrary finite lower bounds. Thus $b=\infty$ is impossible. If $b>0$, then $th\to 1/b\in(0,\infty)$. If $b=0$, then $th\to\infty$. In the latter case $d=-h/h'>0$ has $d'$ tending to an extended limit by the last derivative tests. Averaging gives the same limit for $d/t$, which excludes negative limits. A zero limit would give $d\le t/2$ eventually and $(\log h)'\le-2/t$, hence $h=O(t^{-2})$, already excluded. Thus $t|h'|/h=t/d$ has a finite non-negative limit, including zero when $d/t\to\infty$.

### Borel sets fixed by the data

For every item in the countable list of Section 5, use the following two types of additional data.

* In case (a) take positive rationals $\beta_1<\beta_2$ with $\beta_2/\beta_1<u/l$.
* In case (b) take an integer $J\ge1$, a positive rational $\tau$ with $3J\tau<\log(u/l)$, then an integer $K\ge1$ with $(\alpha/2)lK\tau>\log 2$, and an integer $c_0$.

For either case take every integer $T\ge1$. Form a set $S_G$ of points at time $T$, where $G$ denotes all these data. Follow the solution from such a point for elapsed time $t-T$. For every $t\ge T$ impose membership in $B'\cap\Omega$ and in the chosen base cell, and require
$$
 |v|\le C_0|g|,\quad \mathcal D h<0,\quad |DY/h-D|<\delta/2,
 \quad uh<\sigma_0,\quad
 \mathcal L_{\eta,D}(x,\sigma)=\ell\quad(lh\le\sigma\le uh).
$$
Omit the $v$ condition if absent. In case (a) require $\beta_1<th<\beta_2$ throughout. In case (b) require $t|h'|/h\le J$ and $th\ge K$ throughout, and require
$$
 \left\lfloor\frac{\log h(T)}{J\tau}\right\rfloor=c_0 .
$$
These sets impose neither convergence nor tameness. Every inside tail in question belongs at some integer time to one of them. In (a) trap the positive limit in an interval of the required ratio. In (b) choose $J$ above the eventual bound, then $\tau,K$ as specified, then $T$ late enough for all requirements, using $th\to\infty$, and take the observed first integer. All possible first integers were included.

The sets are Borel. The universal condition on the scale is semialgebraic by quantifier elimination. The pointwise requirements, including those involving $t$, are semialgebraic in $(t,W)$ using the chart and excluding points outside it. Their failure set is a countable union of closed sets, since semialgebraic sets are finite unions of locally closed sets. For a closed set the condition of hitting it in space and time during $[T,T+i]$ is closed in the point at time $T$, by continuous dependence and compactness of the interval. Taking countable unions over closed sets and integers $i\ge1$ accounts for every failure. The first integer condition is Borel by continuity of the logarithm on its domain.

### Fibres at time $T$

Fix $(v,q)$ at time $T$ in the coordinates of Section 5. Any two points in the fibre of $S_G$ start in (7). Whenever the scale ratios stay in $[l/u,u/l]$ from $T$ to $t$, (8) gives
$$
 |P_1(T)|\le C_G\exp\left(-\tfrac\alpha2\int_T^t\sigma(s)\,ds\right),    \tag{9}
$$
where $C_G$ bounds the diameter of the $p$ projection of the subbox.

In (a) the ratios stay in this range forever, and $\sigma\ge l\beta_1/t$ has divergent integral. Thus the fibre has at most one point.

In (b) let $t_i=T e^{i\tau}$ and assign integers
$$
 c_i=\left\lfloor\frac{\log h(t_i)}{J\tau}\right\rfloor .
$$
The decrease in $\log h$ over one interval is between zero and $J\tau$ by the derivative bound, so the next integer is unchanged or smaller by one. With $c_0$ fixed there are at most $2^m$ words through $t_m$. For two solutions with equal words the logarithms differ by less than $J\tau$ at sample times, hence by less than $3J\tau<\log(u/l)$ throughout $[T,t_m]$. The common scale satisfies $\sigma\ge lK/t$. By (9) each word gives a set in the fibre of diameter at most $C_G\exp(-\alpha lK m\tau/2)$. The $j$-dimensional outer measure of the fibre is therefore at most
$$
 C'_G\,2^m\exp(-j\alpha lK m\tau/2)\longrightarrow0
$$
by $j\ge1$ and the choice of $K$.

Fubini's theorem in $(v,p,q)$ gives nullity of each $S_G$. Returning to weight space and taking $\Phi_T^{-1}$ preserves nullity. The countable union over the fixed data, together with the outside sets of Section 3 and the stationary and strict saddle sets of Section 2, proves Theorem 1.

### Consequences

Corollary 1 follows from the definition of tame.

For Corollary 2 we use [6, Theorem 1.1]. It answers the finiteness question in [5, Section 2] for the polynomial and semialgebraic sets used here. The general subanalytic case follows from [6, Corollary 1.2] at both ends of the trajectory.

**Non-oscillation [6, Theorem 1.1].** Let $U\subset\mathbb R^d$ be open, let $f\in C^1(U,\mathbb R)$ and $A\subset U$ be definable in an o-minimal structure, let $I\subset\mathbb R$ be an interval with nonempty interior, and let $\theta\in C^1(I,U)$ satisfy $\theta'=\nabla f(\theta)$. Then $\theta^{-1}(A)$ is a finite union of intervals and points.

The semialgebraic sets form an o-minimal structure by the Tarski-Seidenberg theorem. Identify $\mathcal W$ with $\mathbb R^{Nn^2}$ by the matrix entries, so that the Frobenius inner product is the Euclidean one. Apply the theorem with $U=\mathcal W$, with the polynomial $f=-L$, with $I=[0,\infty)$, with $\theta=W$ a solution, and with any semialgebraic set $A$. The set of times $t\ge0$ with $W(t)\in A$ is a finite union of intervals and points, so $A$ stabilizes along $W$. Hence every solution is tame. For subanalytic sets and trajectories of analytic functions with a single limit point, the same conclusion is given in [7, Corollary 1.3]. It applies here as well, since every solution converges by [3, Theorem 1].

By [3, Theorem 1] every solution converges to a critical point, and by Corollary 1 this point is not bad for almost every start. A critical point that is not bad has $F=M$ and is a global minimizer. This proves Corollary 2. $\square$

## 7. Proof of Theorem 2

### Reduction to the singular layers

Use the chart of Section 2 centred at $q$. All constants in the local estimates below depend only on this chart and the fixed problem. By the rank formula exactly $k$ of the residual factors $X_i$ are singular at $q$. There is at least one since $\Psi(q)=0$. Cut the ordered chain immediately after each singular factor except the last, giving $k$ consecutive groups each containing one such factor. In group $j$ replace this factor by the group product $A_j$, retaining the other factors as passive variables. If $A_j=B_jX_{i_j}C_j$, both surrounding products are invertible near $q$ and the inverse is $X_{i_j}=B_j^{-1}A_jC_j^{-1}$. Empty products are identities. This is a smooth coordinate change with bounded derivative and inverse derivative on a smaller neighbourhood. It leaves $u$ fixed and gives $\Psi=A_k\cdots A_1$.

If $k=1$ the gradient in $A_1$ at zero product is $-T\ne0$. If $k=2$ the two gradient blocks $A_2^T(\Psi-T)$ and $(\Psi-T)A_1^T$ force $A_1=A_2=0$ at $q$. The quadratic part on those variables is then $-\langle T,B_2B_1\rangle$ in variations $B_1,B_2$. Taking $B_1=I$ and $B_2=\pm T$ gives both signs, contrary to non-strictness. Thus $k\ge3$, as in [4].

### A cyclic trace estimate

For arbitrary $m\times m$ real matrices $A_i$, $k\ge2$, put $P_0=\operatorname{tr}(A_k\cdots A_1)$. On $k$ copies of $\mathbb R^m$ let $C$ carry vertex $i-1$ to vertex $i$ by $A_i$, with indices modulo $k$. The diagonal blocks of $C^k$ are cyclic rotations of the product, each with trace $P_0$. Since the modulus of a trace is at most $m$ times the spectral radius, $\rho(C)^k\ge |P_0|/m$. In $C^{k-1}$ the block from $i$ to $i-1$ is the product omitting $A_i$ in cyclic order. By differentiating the trace this is the transpose of the $i$th gradient block. These positions account for the whole matrix. Hence
$$
 |\nabla P_0|=|C^{k-1}|\ge\|C^{k-1}\|\ge\rho(C)^{k-1}
 \ge (|P_0|/m)^{1-1/k}.
$$
Replacing $A_1$ by $-A_1 T^T$ is an invertible linear change with bounded inverse, giving by cyclicity and the chain rule
$$
 |P|^{1-1/k}\le C_T |\nabla_A P|,\qquad P=-\langle T,\Psi\rangle .
$$

### The full gradient

Put $\theta=1-1/k$, $g_A=\nabla_A f$, $e_f=f-f(q)=P+|\Psi|^2/2$, writing $f(q)$ for the residual value at the centre. The first gradient block is $(A_k\cdots A_2)^T(\Psi-T)$. The inverse of $\Psi-T$ is locally bounded, so
$$
 |A_k\cdots A_2|\le C|g_A|,\qquad |\Psi|\le C|g_A|,\qquad
 |\nabla_A P|=|g_A-(D_A\Psi)^T\Psi|\le C|g_A|.
$$
The last estimate uses local boundedness of the product derivative. Since $2\theta\ge1$ and $g_A$ vanishes at $q$, shrinking gives
$$
 |e_f|^\theta\le |P|^\theta+C|g_A|^{2\theta}\le C|g_A|\le C|g|.
$$
For the final inequality use $g_A=(D_A X)^T\nabla_X f$ with the passive variables fixed.

In the original $(u,b)$ coordinates, uniform positive definiteness of $U_{uu}$ and $U_u(0,b)=0$ give $|U_u|\ge c_0|u|$ by integrating in the direction $u$ and pairing with $u$. Also $U_b=g+O(|u|^2)$ and $U=f+O(|u|^2)$ since $U_{bu}(0,b)=0$. Thus
$$
 |U-U(q)|^\theta\le C(|g|+|u|^{2\theta})
 \le C(|U_b|+|U_u|)\le C|\nabla L|.
$$
The last inequality uses bounded coordinate derivatives. With $u$ absent the residual bound already gives the conclusion.

### Time and distance

For a nonstationary solution converging to $q$, $e>0$ and on a sufficiently late tail
$$
 -e'=|\nabla L|^2\ge c^2 e^{2\theta},\qquad
 -(e^{1-\theta})'=(1-\theta)e^{-\theta}|\nabla L|^2
 \ge c(1-\theta)|\dot W|.
$$
Integrating the first inequality from a tail time $t_0$ gives
$$
 e(t)^{-(2\theta-1)}\ge e(t_0)^{-(2\theta-1)}
                  +(2\theta-1)c^2(t-t_0).
$$
Here $2\theta-1=(k-2)/k>0$. Integrating the second to infinity bounds the remaining length by $(k/c)e(t)^{1/k}$, which also bounds the distance. These give the asserted rates. For a stationary solution both quantities vanish. Restricting to $|L-L(q)|\le1$ permits the larger exponent $1-1/N$ and the same integrations with $N$.

### Sharpness

For any fixed $M$ use orthonormal outer bases in which $M=T$ is positive diagonal. Take the first $k$ factors zero at $q$ and the others identity. Every term in the first two product derivatives still has a zero factor, so $q$ is a bad critical point with zero Hessian. For $s>0$ put $W_1=-sI$, $W_i=sI$ for $2\le i\le k$, and keep the other factors equal to $I$. Then
$$
 L(W)-L(q)=s^k\operatorname{tr}T+\tfrac n2s^{2k},\qquad
 |\nabla L(W)|^2=|T+s^k I|^2\big(k s^{2k-2}+(N-k)s^{2k}\big).
$$
Indeed the product variation in each slot is the slot variation times the signed product of all other scalars. The gradient therefore has order $s^{k-1}$ and the positive excess order $s^k$. For any smaller exponent the ratio of the gradient norm to that power of the excess tends to zero. This proves sharpness for each $k$ in the stated range. $\square$

## References

[1] *Gradient flow of a three-layer linear network: almost every start converges to a global minimizer.* [PROOF.md](../linear-networks-three-layers/PROOF.md)

[2] *Gradient flow of a four-layer linear network with arbitrary widths: almost every start converges to a global minimizer outside the regime (E).* [PROOF.md](../linear-networks-four-layers/PROOF.md)

[3] *Gradient flow of square linear networks.* [PROOF.md](../linear-networks-any-depth/PROOF.md)

[4] *Gradient flow with few singular layers.* [PROOF.md](../linear-networks-few-singular-layers/PROOF.md)

[5] K. Kurdyka, T. Mostowski and A. Parusiński. *Proof of the gradient conjecture of R. Thom.* Annals of Mathematics **152** (2000), 763-792.

[6] T. Do, A. Jentzen and B. Kuckuck. *Non-oscillation of gradient trajectories for definable potentials.* arXiv:2612.33902, 2026.

[7] Y. Ding. *Non-oscillation of real analytic gradient trajectories.* arXiv:2612.21513, 2026.
