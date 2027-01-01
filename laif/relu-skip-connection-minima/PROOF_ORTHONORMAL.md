# Local minima for orthonormal teachers

Let $1\le k\le d$, $m\ge k$ and $X\sim N(0,I_d)$. By orthogonal invariance the teacher rows may be taken to be the first $k$ coordinate vectors. Write $T=\operatorname{span}(e_1,\ldots,e_k)$ and
$$
 f_V(X)=\sum_{j=1}^k|X_j|,\qquad
 f_W(X)=\sum_{i=1}^m|w_i^T X|,\qquad
 F(W)=\tfrac12\mathbb E[(f_W-f_V)^2].
$$
A minimum means a local minimum in all $md$ real coordinates. Each nonzero row determines a line through the origin, with either orientation allowed. Merging a line means choosing a unit direction on it and giving that direction the sum of the row lengths on the line.

**Theorem 1 (rank).** At every minimum the student rows span exactly $T$. In particular there are at least $k$ distinct student lines. More generally, at a stationary point with all rows nonzero and in $T$, the Hessian has a negative direction if $\operatorname{rank}W<k$ and $m>\operatorname{rank}W$. This assertion about stationary points does not require $m\ge k$.

**Theorem 2 (three lines).** For $k=3$ every minimum with at most three distinct nonzero student lines has zero loss. In particular every minimum for $k=m=3$ is exact, for every $d\ge3$.

**Theorem 3 (permutation symmetry).** Let $3\le k\le8$. A minimum with $k$ distinct student lines is exact if, after choices of signs and order, its merged rows in the teacher basis form a matrix with equal diagonal entries and equal entries off the diagonal. In this plane of $k$ by $k$ matrices there are exactly four nonzero critical points up to overall sign. One is exact and the other three have strictly negative curvature in the full space.

The finite parts of the proofs use only the Python standard library. Run the following commands in order with assertions enabled.

```sh
cd sim
python3 -B certify_orthonormal.py
python3 -B certify_symmetric.py
```

## Kernel and reductions

The kernel and reduction arguments are those of `PROOF.md`, sections “Kernel, stationarity and splitting” and “Confinement”. The details needed here follow.

Put $P=\pi/2$, $\gamma=P-1$, $s(c)=\sqrt{1-c^2}$, $\alpha(c)=\arcsin c$,
$\kappa(c)=s(c)+c\alpha(c)$, $\phi=\kappa-1$, and $b(c)=\alpha(c)/c-1$ with $b(0)=0$.
For $a=ru$, $a'=tv$ with positive lengths and unit directions, put $c=u^Tv$. Then
$$
 K(a,a')=P\mathbb E[|a^TX|\,|{a'}^TX|]=rt\kappa(c).
$$
Indeed, for independent directions and $\theta=\arccos c$, polar integration in their plane gives $K/(rt)=\frac12\int_0^{2\pi}|\cos z\cos(z-\theta)|\,dz$. On $[-\pi/2,\pi/2]$ the product changes from negative to positive at $\theta-\pi/2$. Integrating $(\cos\theta+\cos(2z-\theta))/2$ with these signs gives $\sin\theta+(\pi/2-\theta)\cos\theta$. For collinear arguments both sides equal $Prt$.

With $p=v-cu$, $q=u-cv$, differentiation gives
$$
 K_a=t(s(c)u+\alpha(c)v),\qquad
 K_{aa}=\tfrac tr\left[s(c)(I-uu^T)+pp^T/s(c)\right],\qquad
 K_{aa'}=\alpha(c)I+s(c)uv^T+pq^T/s(c).
$$
The quotients extend by zero at parallelism since $\|p\|=\|q\|=s(c)$. The second derivatives exist and are continuous at every pair of nonzero arguments, including parallel ones. To see this, let $\mathcal N$ be the open set of pairs $(a,a')$ of nonzero arguments. *Step 1: pairs with $|c|<1$.* Here the formulas hold by direct differentiation.

*Step 2: an expansion of $\kappa$ at $c=1$.* Put $w=1-c\in[0,2)$. For $0<w<2$ we have
$\alpha(1-w)=P-\arccos(1-w)$ and $\arccos(1-w)=2\arcsin\sqrt{w/2}=\sqrt{2w}\,\psi(w)$, where
$\psi(w)=\sum_{l\ge0}c_l(w/2)^l$ is the power series of $\arcsin(z)/z$ in $z^2=w/2$ (the $c_l$ of
the series $\arcsin z/z=\sum_l c_lz^{2l}$); it converges for $|w|<2$. The function $w\mapsto\kappa(1-w)$ is continuous on $[0,2)$ with
$\kappa(1)=P$, and its derivative for $0<w<2$ is $-\alpha(1-w)=-P+\sqrt{2w}\,\psi(w)$. Integrating from $0$,
$$
\kappa(1-w)=P-Pw+w^{3/2}\,\Psi(w),\qquad
\Psi(w)=\sqrt2\int_0^1\tau^{1/2}\psi(w\tau)\,d\tau=\sqrt2\sum_{l\ge0}\frac{c_l\,(w/2)^l}{l+3/2},
$$
and $\Psi$ is real analytic on $(-2,2)$.

*Step 3: $C^2$ at collinear points with $c=1$.* Let $y=u-v$. Then $2w=|u-v|^2=|y|^2$, so
$w^{3/2}=2^{-3/2}|y|^3$ and, on $\mathcal N_+=\{c>-1\}$,
$$
K=|a||a'|\Big[P-\tfrac P2|y|^2+2^{-3/2}\,|y|^3\,\Psi\big(\tfrac12|y|^2\big)\Big].
$$
The function $\Theta(y)=|y|^3$ is $C^2$ on $\mathbb R^d$: $\nabla\Theta=3|y|\,y$ and $\nabla^2\Theta=3|y|I+3\,yy^T/|y|$ for $y\ne0$,
both are continuous, $|\nabla\Theta(y)|=3|y|^2$ and $\|\nabla^2\Theta(y)\|\le6|y|$, so $\nabla\Theta(0)=0$ and $\nabla^2\Theta(0)=0$ exist
and are the limits. All other factors are $C^\infty$ on $\mathcal N_+$ ($y$ is a smooth function of $(a,a')$). Hence $K$ is $C^2$
on $\mathcal N_+$, including the points with $c=1$.

*Step 4: $c=-1$, and the formulas at collinear pairs.* Since $\kappa$ is even, $K(a,-a')=K(a,a')$. The pair
$(a,a')$ lies in $\mathcal N_-=\{c<1\}$ if and only if $(a,-a')\in\mathcal N_+$, so $K$ is $C^2$ on $\mathcal N_-$ as well. As
$\mathcal N=\mathcal N_+\cup\mathcal N_-$, $K$ is $C^2$ on $\mathcal N$. If $d\ge2$, the set $\{|c|<1\}$ is dense in $\mathcal N$, and the
continuous second derivatives of $K$ agree there with these formulas. The right sides of these formulas have limits at
a collinear pair (the terms $pp^T/s$, $pq^T/s$ have norm $s\to0$, and $s\,u$, $s(I-uu^T)\to0$), namely $K_a=t\,\alpha(c)v$,
$K_{aa}=0$, $K_{aa'}=\alpha(c)I=\pm PI$, which are the values given by the convention that quotients with $s=0$ mean
zero. Since a continuous function equals the limit of its values on a dense set, these formulas hold on all of $\mathcal N$.
For $d=1$ every pair is collinear and $K=P\,|a||a'|$, for which the three formulas are immediate.

At a minimum, scaling each nonzero row gives $h(w_i)=0$ for $h(a)=\mathbb E[(f_V-f_W)|a^TX|]$. Hence $\sum_j h(e_j)=2F$. At positive loss a zero row could be replaced by $\tau e_j$ with $h(e_j)>0$, changing the loss by $-\tau h(e_j)+\tau^2/2$ for $\tau>0$. Thus all rows at a minimum of positive loss are nonzero. Merging preserves minimality since a perturbation of a merged row lifts continuously in the original positive length proportions with the original signs restored. The lifted and merged outputs agree.

For confinement at positive loss, suppose $n=d-k>0$, write $X=(x,y)\in T\oplus T^\perp$ and substitute $(1+t)y+Bx$ for $y$ in the student. Denote the loss by $J(t,B)$, and put $U=\|y\|^2$, $\ell=(f_W-f_V)^2/2$ at the original rows. The changed density in $y$ is proportional to
$(1+t)^{-n}\exp(-\|y-Bx\|^2/(2(1+t)^2))$.
Near zero the differentiated integrands through order two are dominated by a polynomial times a decaying Gaussian. At zero this gives
$$
 J_t=\mathbb E[\ell(U-n)],\qquad
 J_{tt}+\sum_{ij}J_{B_{ij}B_{ij}}
 =\mathbb E[\ell((U-n)^2+n-3U+\|x\|^2(U-n))]=(k+1)J_t .
$$
The last equality uses $\mathbb E[\|X\|^2 g]=(d+j)\mathbb E[g]$ for homogeneous $g$ of degree $j$, by radial integration for $g=\ell,\ell U$. At a minimum $J_t=0$, so $J_{tt}=0$ by nonnegativity of each second derivative. The Hessian in row coordinates is positive semidefinite, so the mixed derivative with uniform row scaling also vanishes. Writing the student output under this variation as $f_t$, differentiating $\tfrac12\mathbb E[(\lambda f_t-f_V)^2]$ at $\lambda=1,t=0$ gives this mixed derivative as $J_t+\tfrac12\partial_t\mathbb E[f_t^2]$. Thus the latter moment has zero derivative.

Write $w_i=r_i u_i$, $\|u_i\|=1$, $G_{ij}=u_i^Tu_j$ and let $q_i$ be the projection of $w_i$ on $T^\perp$. By $K_a$, half the moment derivative multiplied by $P$ is
$$
 \sum_{ij}(r_j/r_i)s(G_{ij})\|q_i\|^2+
 \sum_{ij}\alpha(G_{ij})q_i^Tq_j .
$$
The second sum is nonnegative since the arcsine series has positive coefficients and entrywise powers of $G$ are Gram matrices of tensor powers. The first is positive if some $q_i\ne0$ and there are two distinct lines. For a single line the second sum equals $P(\sum_i\|q_i\|)^2$. Hence all rows lie in $T$.

## Stationarity and curvature

Consider a stationary point with nonzero rows in $T$. Use coordinates in $T$ and put
$$
 R=\sum_i r_i,\quad \delta=k-R,\quad
 A_i=\sum_l\phi(u_{il}),\quad D_i=\sum_l u_{il}^2 b(u_{il}),\quad
 Z_{il}=u_{il}(b(u_{il})-D_i).
$$
The radial derivative of $PF$ gives $\sum_j r_j\kappa(G_{ij})=k+A_i$. The tangential projection of the teacher gradient has entries $\alpha(u_{il})-(1+D_i)u_{il}$. Thus stationarity gives
$$
 \sum_j r_j\phi(G_{ij})=\delta+A_i,\qquad
 Z_i=\sum_{j\ne i}r_j\alpha(G_{ij})(u_j-G_{ij}u_i).
 \tag{1}
$$
Integrating the binomial series for $\alpha'$ and then $\phi'=\alpha$ gives even series with nonnegative coefficients for $b$ and $\phi(t)/t^2$. The leading terms are $t^2/6$ and $1/2$ respectively, and each series sums to $\gamma$ at $1$ by monotone convergence. Consequently
$$
 t^2/6\le b(t)\le\gamma t^2,\quad
 t^2/2\le\phi(t)\le\gamma t^2,\quad
 1/2\le A_i\le\gamma,\quad 0\le D_i\le\gamma .
$$
Separating the $s$ terms of the radial equation gives
$$
 B_i:=\sum_j r_j s(G_{ij})-\sum_l s(u_{il})
 =1+D_i-\sum_j r_jG_{ij}\alpha(G_{ij}). \tag{2}
$$

For a unit $z\in T$ write $H_{ij}=z^T(\nabla^2 PF)_{ij}z$ and $t_i=u_i^Tz$. For $c=G_{ij}$ the two terms beyond $\alpha(c)$ in the mixed derivative contract to $s(c)t_it_j+(t_j-ct_i)(t_i-ct_j)/s(c)$. The diagonal has self contribution $P$ from $K(w_i,w_i)/2$. The kernel formulas yield
$$
\begin{aligned}
 H_{ij}&=\alpha(c)+\frac{2t_it_j-c(t_i^2+t_j^2)}{s(c)}\qquad(i\ne j),\\
 r_iH_{ii}&=P r_i+B_i(1-t_i^2)
 +\sum_{j\ne i}r_j\frac{(t_j-G_{ij}t_i)^2}{s(G_{ij})}
 -\sum_l\frac{(z_l-u_{il}t_i)^2}{s(u_{il})}.
\end{aligned}\tag{3}
$$
All quotients with vanishing denominator have value zero by the continuous extensions above. The last sum before subtraction is at least $\|z-t_i u_i\|^2=1-t_i^2$, since each denominator is at most one and a vanishing denominator has zero numerator.

## Proof of Theorem 1

At zero loss the outputs agree everywhere by continuity and full Gaussian support. Their zero sets are the orthogonal complements of their respective row spans, proving equality of the spans.

For nonzero stationary rows in $T$, put $M=\sum_i r_i u_i u_i^T$. Weighting the radial equations by $r_i$ and summing gives
$$
 R(k+\gamma)\ge R^2+\tfrac12\operatorname{tr}(M^2)
 \ge R^2(1+1/(2k)),
$$
since $\operatorname{tr}M=R$ and $(\sum_j\lambda_j)^2\le k\sum_j\lambda_j^2$ for the eigenvalues of $M$. Hence $R-k\le k(\gamma-1/2)/(k+1/2)$ and
$\sum_j r_jG_{ij}^2\ge(\delta+A_i)/\gamma\ge(1-\gamma)/\gamma$.
For $0\le x\le1$,
$$
 x\alpha(x)-(\alpha(x)-x)=x^2-x(1-x)b(x)\ge(1-\gamma/4)x^2 .
$$
By (2) and $0.57079<\gamma<0.57080$,
$$
 B_i-1+\sum_j r_j|\alpha(G_{ij})-G_{ij}|
 \le\gamma-(1-\gamma/4)(1-\gamma)/\gamma<-0.07 . \tag{4}
$$
The upper endpoint for $\gamma$ suffices in this increasing expression.

If the rank is below $k$ and below $m$, choose a unit $z\in T$ perpendicular to all rows and $a\ne0$ with $\sum_i a_i u_i=0$. All $t_i$ vanish, and $a^TGa=0$. Using (3) and writing $\alpha(G)$ entrywise gives
$$
 a^THa\le a^T(\alpha(G)-G)a+\sum_i(B_i-1)a_i^2/r_i
 <-0.07\sum_i a_i^2/r_i .
$$
Indeed $2|a_i a_j|\le a_i^2r_j/r_i+a_j^2r_i/r_j$ and symmetry give (4) as the bound on each coefficient, including the diagonal. The variation of row $i$ is $a_i z$. At a minimum of positive loss all rows are nonzero and confined, and $m\ge k$ supplies the dependence whenever the span is proper. This proves Theorem 1 before any merging.

## Proof of Theorem 2

Suppose there is a minimum of positive loss with at most three lines. By Theorem 1 and merging there are exactly three independent rows in $T$. If a row lies off the axes, the rotation test below forces some such row to have a large coordinate. Bounds on the three correlations will then contradict stationarity.

### Scalar bounds

The following three estimates will be used.
$$
\begin{aligned}
 &\|Z_i\|<0.098,\\
 &b(y)-D_i+1.18\|Z_i\|<0.033
   &&\text{for a coordinate }y\text{ of }u_i\text{ with }|y|\le0.610,\\
 &x^2(b(x)-b(s(x)))>0.132 &&(0.875\le x\le1).
\end{aligned}\tag{5}
$$
With $p_l=u_{il}^2$ and $b_l=b(\sqrt{p_l})$, the mean of $b_l$ with weights $p_l$ is $D_i$ and its variance is $\|Z_i\|^2$. For $x=\max_l|u_{il}|$ and $M=b(x)$, the inequality $b_l^2\le Mb_l$ bounds this variance by $D_i(M-D_i)$. When $x^2\le1/2$ the standard deviation is at most $b(1/\sqrt2)/2=(P/\sqrt2-1)/2<0.056$. Otherwise $D_i\ge x^2M\ge M/2$, so the standard deviation is at most $x s(x)M=s(x)(\alpha(x)-x)$. The last line of (5) follows from its left endpoint because $b$ increases on $[0,1]$ and $x>s(x)$ there for $x\ge0.875$.

### Integer arithmetic

The common scale is $S=10^9$. An integer encoding a real quantity represents its value divided by $S$. For stored $x,y$ the lower product and quotient are $\lfloor xy/S\rfloor$ and $\lfloor xS/y\rfloor$. Negating the numerator and then negating the floor gives an upper bound even for a negative divisor. The lower square root is $\lfloor\sqrt{xS}\rfloor$, computed by integer square root, and its successor gives the upper bound. Integer sums are exact. All decimal constants denote exact rationals.

Both checkers use
$$
 1.570796326<P<1.570796327 .
$$
The identity $P=8\arctan(1/5)-2\arctan(1/239)$ follows since $\tan(4\arctan(1/5))=120/119$ and subtracting $\arctan(1/239)$ gives tangent one in the first quadrant. The function `check_pi` takes 20 terms in each alternating series using integer fractions. The error is at most $8/(41\cdot5^{41})+2/(41\cdot239^{41})<10^{-24}$.

For $0\le x\le1.571$, `sinel` starts with the linear term and takes 15 recurrences through degree 31. Each signed term is rounded down once, and the error multiplier at each recurrence is at most $1.571^2/6<0.412$. The summed rounding error is below $15/(1-0.412)$ units. The remainder is at most $1.571^{33}/33!<1/S$. Thus 30 units suffice.

For each interior mesh point $i/10000$, `table` bisects to propose consecutive integers $l,l+1$. It checks that $l-5000$ and $l+5001$ in scaled units lie strictly between zero and the lower bound on $P$. The computed sines there, respectively increased and decreased by 30 units, strictly bracket the mesh point. Monotonicity certifies the arcsine bracket. The stored centres at zero and one are zero and the lower endpoint for $P$. The functions `al` and `ah` apply the same padding to the lower and upper mesh neighbours and clamp the lower result at zero. For $\phi$ on nonnegative arguments, `pl` and `ph` evaluate $s(x)+x\alpha(x)-1$ outwards at the respective endpoints by monotonicity, also using $\phi\ge0$. The checker verifies $\alpha(0.14)<0.141$.

### Finite scalar tests

For each of the 10000 closed mesh cells $[x,y]$, `scalars` checks $s(x)(\overline{\alpha}(y)-x)<0.098$ with upward rounding. This proves the first line of (5). For $x=0.875$, let $y$ be the upper root bound on $s(x)$, so $y-1/S\le s(x)\le y<1/2$. The lower bound
$x^2(\underline{\alpha}(x)/x-\overline{\alpha}(y)/y)$ exceeds $0.132$, proving the third line.

For the second line take $p_1=y^2$ and exchange the other entries so $p_2\le p_3$. Start with $[0,0.610^2]\times[0,1/2]$. On $[a,b]\times[c,d]$ enclose $p_3$ by $[\max(0,1-b-d),1-a-c]$. Skip only if $a+c>1$ or $c>1-a-c$. Bound $b(\sqrt p)$ by monotonicity at each endpoint, using zero at zero, $p/6$ and $\gamma p$ for $p<0.01$, and otherwise the rounded root and arcsine ratio with the upper root capped at one.

Suppress the row index in $D,Z$. For $p_i\in[l_i,h_i]$ and $b_i\in[L_i,U_i]$, use
$$
 D\ge\sum_j l_j L_j,\qquad
 \|Z\|^2=\sum_{i<j}p_ip_j(b_i-b_j)^2
 \le\sum_{i<j}h_i h_j\max(U_i-L_j,U_j-L_i)^2 ,
$$
where even a negative lower estimate in the first sum is valid since $p_j b_j\ge0$. Check the second line of (5) using $U_1$, the lower mean and the upper square root. If inconclusive, bisect the wider interval, choosing the second on ties. In all subdivisions the midpoint is rounded down in integer units and belongs to both children. A required split with sum of widths at most 1000 units fails. There are 170 certified boxes and 3 infeasible boxes.

### Rotations and the choice of a row

Under a common rotation $u_i\exp(tL)$, with vectors written as rows and $L$ skew symmetric, the student interactions are constant. The attraction $\sum_{il}r_i\phi(u_{il})$ enters $PF$ with a minus sign, so its second derivative must be nonpositive. Subtracting the constant $\sum_{il}r_i u_{il}^2/2$ gives the attraction curvature
$$
 \sum_{il}r_i\left[
 (1/s(u_{il})-1)(u_iL)_l^2+
 (\alpha(u_{il})-u_{il})(u_iL^2)_l
 \right].\tag{6}
$$
This formula applies in any teacher dimension. Since $Le_l\perp e_l$, the velocity is bounded by $\|Le_l\|s(u_{il})$. The first term therefore extends by zero at a coordinate of magnitude one. At such an endpoint the coordinate increment $\Delta$ is $O(t^2)$ and the remainder after the linear term of $\phi$ is $O(|\Delta|^{3/2})$ by integration of $\alpha$. The acceleration term in (6) remains.

In dimension three sum over the three elementary coordinate rotations. At a coordinate $v$ the squared velocities sum to $1-v^2$ and the accelerations to $-2v$. The contribution of row $i$ divided by $r_i$ is
$$
 C_i=\sum_l s(u_{il})(1-s(u_{il}))-2D_i . \tag{7}
$$
If every coordinate has magnitude at most $0.875$, then $C_i>0$. Indeed $\sqrt{1-p}-1+p$ is concave and $p b(\sqrt p)$ is convex by its series. The minimum of their indicated concave combination on the capped simplex is attained at a vertex. Two coordinates strictly between the bounds could be varied oppositely, so the vertices are permutations of $(x^2,1-x^2,0)$ with $x=0.875$. With $y$ as in the endpoint test above, `scalars` verifies the positive lower bound
$$
 x(1-x)+(y-1/S)(1-y)-2(x\overline{\alpha}(x)+y\overline{\alpha}(y)-1)>0 .
$$

An axis row has $D_i=\gamma$ and $C_i=-2\gamma$. If there are no axis rows, $\sum_i r_i C_i\le0$ forces a row with largest magnitude above $0.875$. If $u_i$ is an axis, $Z_i=0$. The other two rows have independent projections onto $u_i^\perp$ by independence of the three rows. Thus (1) forces both correlations with $u_i$ to vanish. Two axes then force the third. With exactly one axis, use just the rotation in the remaining coordinate plane. It fixes the axis. For each of the two remaining rows, the velocities squared in that plane are $1-v^2$ and the accelerations are $-v$. The unused coordinate contributes zero. The resulting curvature divided by length is $C_i+D_i$, strictly positive for a capped row. The two rows therefore cannot both be capped.

Consequently, if any row is off the axes, one such row has largest magnitude $x$ with $0.875<x<1$.

### Gram matrix exclusion

The next step proves
$$
 \max_{i\ne j}|G_{ij}|<0.14 . \tag{8}
$$
Choose the common vertex of the two largest edges in magnitude as vertex 1, order their other ends and orient the rows so that
$$
 G_{12}=a,\quad G_{13}=b_0,\quad G_{23}=\epsilon c,\qquad
 1\ge a\ge b_0\ge c\ge0,\quad \epsilon\in\{-1,1\}.
$$
Ties allow either order. When all correlations are nonzero, $\epsilon$ is the sign of their product. With a zero edge the remaining nonzero edges form a forest and can be signed independently.

At a minimum $H$ is positive semidefinite for every unit $z\in T$. Put $h_i=r_iH_{ii}$. In (3) use the teacher lower bound, then (2), $D_i\le\gamma$ and $G_{ii}\alpha(G_{ii})=P$ to obtain
$$
 h_i\le P r_i t_i^2+\gamma(1-t_i^2)
 +\sum_{j\ne i}r_j\left[
 \frac{(t_j-G_{ij}t_i)^2}{s(G_{ij})}
 -G_{ij}\alpha(G_{ij})(1-t_i^2)\right].\tag{9}
$$

The function `reject` in `certify_orthonormal.py` tests the following six exclusions in order. Underlines and overlines indicate lower and upper enclosures. Products subtracted in an upper bound are rounded down.

**Code 1. Gram determinant.** Independence requires
$d_G=1-a^2-b_0^2-c^2+2\epsilon a b_0 c>0$.
Exclude a box if its determinant upper bound is strictly negative. Use the lower endpoints for the squares and the upper product for positive sign or the lower product for negative sign. Reverse endpoints for the lower determinant bound.

**Code 2. Lengths and projections.** Summing (1) gives
$$
 (3+\gamma)\delta=3\gamma-\sum_i A_i+\sum_{i\ne j}r_j\phi(G_{ij})\ge0 .
$$
Thus the three radial equations give both sets of constraints
$$
 3.5\le\sum_j r_j\kappa(G_{ij})\le3+\gamma,\qquad
 0.5\le\sum_j r_j\phi(G_{ij})\le3+\gamma .
$$
In particular $r_i\le(3+\gamma)/P<2.3$ and $R\ge3.5/P$ since $\kappa\le P$.

For each ordered triple of distinct indices $i,j,h$ set $x=|G_{ij}|$, $y=|G_{ih}|$, $v=|G_{jh}|$. Orient the two edges at $i$ nonnegatively and the remaining edge with sign $\epsilon$. Project (1) onto $u_j$ and onto a unit normal to $u_i,u_h$, respectively. Since $Z_i\perp u_i$ and the normal component of $u_j$ has magnitude $\sqrt{d_G}/s(y)$ by the volume formula, (5) gives
$$
\begin{aligned}
 |r_j\alpha(x)(1-x^2)+r_h\alpha(y)(\epsilon v-xy)|&\le0.098s(x),\\
 r_j\alpha(x)\sqrt{d_G}&\le0.098s(y).
\end{aligned}\tag{10}
$$
If an edge vanishes, either choice of $\epsilon$ is possible by signing the nonzero edges independently.

For these lookups the program numbers vertices from zero and stores edges in order $(01,02,12)$. Edge $ij$ has index $i+j-1$, whereas the remaining vertex is $h=3-i-j$. Thus $y,v$ use indices $i+h-1,j+h-1$. The edge opposite vertex $j$ has index $2-j$, used for $s(y)$ in the normal test.

Start each length in $[0,2.3]$. Alternate the $\kappa$ and $\phi$ constraints by row, then use the first inequality of (10) in both orders of each edge. Enclose $\epsilon v-xy$ before multiplying by the nonnegative arcsine interval, allowing either sign. Three additional linear combinations of the $\kappa$ rows are inserted immediately after the six radial constraints, each at the same position, in order of increasing vertex $i$. For cyclic $i,j,h$ let $X,Y,Z$ be the rounded down midpoints of the $\kappa$ intervals on $ij,ih,jh$, and $P_0=1+\underline\gamma$. The multipliers in the order $i,j,h$ are
$$
 (P_0^2-Z^2,\ YZ-XP_0,\ XZ-YP_0),
$$
with each product floored separately. These approximate cofactors are fixed numbers on the box. Any such linear combination is valid when coefficients and right sides both use the endpoints selected by the multiplier signs and outward rounding. No inversion is needed.

For interval coefficients $[L_j,U_j]$ and a required sum in $[l,h]$, let $m_j,M_j$ bound the individual terms below and above, using nonnegative length intervals. Reject if $\sum m_j>h$ or $\sum M_j<l$. Otherwise
$$
 L_i r_i\le h-\sum_{j\ne i}m_j,\qquad
 U_i r_i\ge l-\sum_{j\ne i}M_j .
$$
Divide for each nonzero coefficient, reversing the inequality for negative divisors, and intersect with the current interval. Earlier bounds within a pass remain valid after tightening. An empty interval excludes the box. Use at most five passes, stopping if unchanged. Finally, when $\underline d_G>0$, exclude if the lower left side of the second inequality of (10) exceeds the upper right side for any order.

**Code 3. Difference of two rows.** Choose $z$ normal to $u_3$ and $u_1+u_2$. Then $t_1=-t_2$, $t_3=0$, and $t_1^2\le\|u_1-u_2\|^2/4=w=(1-a)/2$. For every edge,
$$
 t_1^2/s(G_{ij})\le w/s(a)=g=\tfrac12\sqrt{(1-a)/(1+a)}\qquad(i\ne j).
$$
Independence gives $a<1$, and the last expression extends to boxes touching one. Put
$$
\begin{aligned}
 K&=(1+a)^2g-a\alpha(a)(1-w),\\
 J&=Pw-\alpha(a)+2(1+a)g,\\
 L&=\max_{v\in\{b_0,c\}}\{v^2g-v\alpha(v)(1-w)\}.
\end{aligned}
$$
By (9), $h_1\le\gamma+Pr_1w+r_2K+r_3L$, with the analogous bound exchanging 1 and 2. Also $H_{12}=\alpha(a)-2(1+a)t_1^2/s(a)$, so $Pw-H_{12}\le J$. Test $H$ on $(1,-1,0)$ and multiply the quadratic form by $2r_1r_2/(r_1+r_2)$. The terms involving $K,J$ in the resulting upper bound are
$$
 2(r_1+r_2)K+\frac{4r_1r_2}{r_1+r_2}(J-K).
$$
The fraction lies in $[0,r_1+r_2]$. Thus the scaled curvature is bounded above by
$$
 2\gamma+(r_1+r_2)[K+\max(K,J)]+2r_3L . \tag{11}
$$
Compute upper bounds for $w,g$ from $\underline a$ and for the two length coefficients by outward products. If both coefficients are below $-0.52$, then $2\gamma-0.52(3.5/P)<0$ suffices. Otherwise use the upper length endpoint for a nonnegative upper coefficient and the lower endpoint for a negative one. For the latter case the first radial $\phi$ inequality gives
$$
 0.5\le\gamma r_1+\phi(a)r_2+\phi(b_0)r_3
 \le\overline\gamma(r_1+r_2)+\overline{\phi(b_0)}\,\overline r_3 .
$$
Accordingly use
$$
 r_1+r_2\ge
 \max\left(\underline r_1+\underline r_2,\,
 \frac{0.5-\overline r_3\,\overline{\phi(b_0)}}{\overline\gamma}\right), \tag{12}
$$
rounding the product up and the quotient down. A strictly negative upper bound in (11) excludes the box.

**Second normal for codes 4, 5 and 6.** These tests require strictly positive lower bounds on all three $s$ values. Choose $z$ normal to $u_2,u_3$. Then $t_2=t_3=0$ and $q=t_1^2=d_G/(1-c^2)\le1-a^2$ by projection away from $u_2$. Use
$$
 \bar q=\min\{1-\underline a^2,\ \overline d_G/(1-\overline c^2)\}
$$
with outward rounding. For the first two terms of (9) start the three upper bounds at
$$
 \overline\gamma+\max(0,\bar q(\overline P\,\overline r_1-\overline\gamma)),
 \qquad\overline\gamma,\qquad\overline\gamma .
$$
The first bound uses $1-q\ge0$ before maximizing the affine expression over $[0,\bar q]$.

For $x=G_{1j}$ with $j=2,3$, increase the bounds for rows 1 and $j$ by upper enclosures of
$$
 r_j[x^2q/s(x)-x\alpha(x)(1-q)],\qquad
 r_1[q/s(x)-x\alpha(x)]
$$
respectively. Use $\bar q/\underline{s(x)}$ for the quotient and choose length endpoints by the signs of the upper coefficients. The mixed entry $H_{1j}=\alpha(x)-xq/s(x)$ is bounded below. For edge $23$ subtract lower bounds on $r_3 c\alpha(c)$ and $r_2 c\alpha(c)$ from the second and third bounds. Here $\epsilon H_{23}=\alpha(c)$. Denote the resulting diagonal upper bounds by $\bar h_i$ and the lower bounds for $H_{12},H_{13},\epsilon H_{23}$ by $m_{12},m_{13},m_{23}$.

* **Code 4.** Exclude if any $\bar h_i<0$.
* **Code 5.** The remaining upper bounds are nonnegative. For $m_{ij}>0$ exclude if $\bar h_i\bar h_j<\underline r_i\underline r_j m_{ij}^2$, contradicting the corresponding principal minor condition.
* **Code 6.** For $\epsilon=-1$ and all $m_{ij}>0$, test $(\sqrt{r_1},-\sqrt{r_2},-\sqrt{r_3})$. All mixed terms are negative. Exclude if $\sum_i\bar h_i<2\sum_{i<j}m_{ij}\sqrt{\underline r_i\underline r_j}$, rounding the right side down.

**Coverage.** For each sign start at $[0.14,1]\times[0,1]^2$. Replace lower bounds by suffix maxima and upper bounds by prefix minima to retain all ordered triples. Skip only strictly empty intersections. If no code excludes the box, bisect a widest edge, choosing the largest index on ties. Both halves are closed. A required split at width at most 2000 integer units fails. The cumulative terminal counts in order of codes 1 through 6 are
$$
\begin{aligned}
 \epsilon=-1 &\quad (39,147,18,64,83,67) &&\text{total }418,\\
 \text{both signs} &\quad (48,200,40,90,83,67) &&\text{total }528 .
\end{aligned}
$$
Every ordered triple in the starting domain is excluded. This proves (8).

### Contradiction at a large coordinate

By (8), the summed radial identity and $R\le3$,
$$
 0\le\delta\le\frac{3(\gamma-0.5)+6\gamma(0.14)^2}{3+\gamma}<0.079 .
$$
Indeed the off diagonal sum is at most $2R\gamma(0.14)^2$. From (1) first $r_i\le1+\delta/\gamma<1.17$, then $r_i\ge0.5/\gamma-2(1.17)(0.14)^2>0.82$.

If there is a row off the axes, the rotation argument permits relabeling and signing so that $u_{11}=x$ with $0.875<x<1$. Write
$$
 s=s(x),\quad y_j=u_{j1},\quad c_j=G_{1j}\quad(j=2,3),\quad
 d_0=G_{23},\quad Q=\sum_{j=2,3}r_j c_j^2,\quad Y=\sum_{j=2,3}r_j y_j^2 .
$$
Since $y_j=xc_j+u_j^T(e_1-xu_1)$ and the residual vector has norm $s$,
$$
 |y_j|\le0.14x+s<0.610,\qquad
 Y\le2x^2Q+2(1.17)(1.14)s^2 .
$$
The first bound uses that $0.14x+s(x)$ decreases from its value at $0.875$. The second uses $(v+w)^2\le2(v^2+w^2)$ and the largest eigenvalue $1+|d_0|\le1.14$ of the Gram matrix of rows 2 and 3.

For $\{j,h\}=\{2,3\}$ the projection of $u_h$ on the normal to $u_1,u_j$ has magnitude at least
$$
 \eta=\sqrt{1-0.14^2-(0.14+0.14^2)^2/(1-0.14^2)} .
$$
Indeed the components along $u_j$ and $(u_1-c_j u_j)/s(c_j)$ are $d_0$ and $(c_h-c_jd_0)/s(c_j)$. Projecting (1) for $Z_j$ on this normal and using $1.14/\eta<1.18$ yields
$$
 r_h|\alpha(d_0)|(1+|d_0|)\le1.18\|Z_j\|.
$$

Multiply the first coordinate of (1) for $Z_j$ by $r_j y_j$ and sum for $j=2,3$. The terms with $r_1x$ sum to $r_1x\sum_{j=2,3}r_j y_j\alpha(c_j)$. Expressing this sum by the first row of (1) and moving the remaining interactions gives
$$
\begin{aligned}
 r_1xZ_{11}+r_1x^2\sum_{j=2,3}r_j c_j\alpha(c_j)
 &=\sum_{j=2,3}r_j y_j^2[b(y_j)-D_j+r_1c_j\alpha(c_j)]\\
 &\quad+r_2r_3\alpha(d_0)[d_0(y_2^2+y_3^2)-2y_2y_3].
\end{aligned}
$$
By $2|y_2y_3|\le y_2^2+y_3^2$, the last line is at most $\sum_{j=2,3}r_j y_j^2\,1.18\|Z_j\|$. Thus (5) bounds the right side by $0.033Y+r_1(0.610)^2\sum_{j=2,3}r_j c_j\alpha(c_j)$. On the left,
$$
 xZ_{11}=x^2\sum_{l\ne1}u_{1l}^2[b(x)-b(u_{1l})]
 \ge x^2s^2[b(x)-b(s)]>0.132s^2 .
$$
Using $c_j\alpha(c_j)\ge c_j^2$ now gives
$$
 0.82[0.132s^2+(x^2-0.610^2)Q]
 <0.033[2x^2Q+2(1.17)(1.14)s^2] .
$$
The coefficient of $s^2$ on the left exceeds that on the right by $0.0202092$. For $Q$ the difference is $(0.82-0.066)x^2-0.82(0.610)^2\ge0.27215925$. This is impossible since $s>0$ and $Q\ge0$.

All three rows are therefore axes and independence makes the axes distinct. Now $\gamma r_i=\gamma+\delta$ for each $i$. Summing gives $(3+\gamma)\delta=0$, so all lengths equal one. This contradicts positive loss and proves Theorem 2.

## Proof of Theorem 3

By Theorem 1 and merging it suffices to classify minima among the merged $k$ rows. The classification of critical points below includes matrices of deficient rank. The simultaneous permutations of rows and teacher coordinates have two entry orbits, the diagonal and its complement. At a fixed matrix the gradient in teacher coordinates is fixed by the same action, so vanishing on the fixed plane is equivalent to stationarity in all teacher coordinates. The remaining gradient components vanish by reflection. These assertions apply away from the origin, where all rows are nonzero. The origin admits descent by scaling toward the identity.

Put $l=k-1$. Each fixed direction has a unique positive stationary scale, since along a ray the loss is a strictly convex quadratic with negative initial slope. A matrix with all entries equal gives one direction up to sign, with rank one and hence negative curvature at its stationary scale by Theorem 1. A diagonal matrix gives just the identity up to sign at stationarity. With zero diagonal and positive entries elsewhere the common correlation is $(l-1)/l>0$, and the diagonal coordinate of (1) for $Z_i$ has zero left side and positive right side. For unequal entries of the same sign take both positive. The common correlation $c$ satisfies $0<c<1$. At a smallest entry of a row the left side in (1) is nonpositive because $D_i$ is a weighted mean. Each other row contributes strictly positively there since its entry is at least that smallest entry.

For opposite signs write the common diagonal entry and the common entry elsewhere in the unit directions as $a=p/N$ and $-b_0=-q/N$, where $p,q>0$ and $N=\sqrt{p^2+lq^2}$. The pair correlation, common length and remaining equation are
$$
\begin{aligned}
 c&=\frac{(l-1)q^2-2pq}{N^2},\qquad
 r=\frac{\kappa(a)+l\kappa(b_0)}{P+l\kappa(c)},\\
 E&=\frac{N(q\alpha(a)-p\alpha(b_0))}{p+q}
       -r\alpha(c)(p-lq)=0 .
\end{aligned}\tag{13}
$$
The length comes from radial stationarity. The tangent $(lq,p,\ldots,p)$ is perpendicular to row 1 and has dot product $(p+q)(p-lq)/N$ with every other unit row. Its dot product with $Z_1$ is $l(q\alpha(a)-p\alpha(b_0))$. Equation (1) therefore gives (13). The corresponding simultaneous tangent and the radial direction span the fixed plane, so these conditions suffice. The first term of $E$ has the sign of $p-q$ by strict increase of $b$ on positive arguments. When $q/p\le1/l$, this term is positive, $c<0$ and $p-lq\ge0$, so no root occurs.

### Counting roots and testing curvature

The function `count` in `certify_symmetric.py` uses the forward chart $(p,q)=(1,t)$ on $[1/l,1]$ and the reverse chart $(p,q)=(t,1)$ on $[0,1]$. The forward lower endpoint is rounded down to $\lfloor S/l\rfloor/S$. At ratio one, $c=(l-3)/(l+1)$, so (13) can vanish there only for $k=4$. For $k=4$ the upper endpoints are $1.05$ and $0.96$ respectively. Since $1/0.96<1.05$, these charts cover all required ratios, with ratio one interior to the forward chart.

The checker evaluates (13) with intervals for both the value and the derivative, starting with derivative one for $t$ and zero for constants. Multiplication encloses all four endpoint products, reciprocals reverse positive endpoints, and square roots use integer bounds. Arcsine on negative arguments uses oddness with reversed endpoints. Differentiation uses the sum and product rules and
$$
 (1/v)'=-v'/v^2,\qquad (\sqrt v)'=v'/(2\sqrt v),\qquad
 \alpha(v)'=v'/s(v).
$$
A reciprocal or differentiated square root requires a positive lower endpoint and an arcsine requires the interval to lie strictly inside $(-1,1)$. Inconclusive domains require subdivision.

If the value interval excludes zero, discard the box. If the derivative has strict sign, equal strict signs of endpoint values exclude a root, while opposite strict signs prove existence and uniqueness. Record such a root only if `rotation` also verifies strict positivity of (6) divided by $r$ on the entire box. The skew map used there sends a row $u$ to
$$
 \left(\sum_{j>1}u_j,-u_1,\ldots,-u_1\right).
$$
Applying it twice gives the acceleration. All undecided boxes are bisected with both endpoints of each half included. A required split at width at most one integer unit fails.

Across the twelve chart runs, 81 boxes are excluded by value, 50 by monotonicity and endpoint signs, and 12 certify unique roots with positive attraction curvature, for 143 terminal boxes. For $k=3$ each chart contains one root. For each of $k=4,5,6,7,8$ both roots are forward and the reverse chart has none. In particular no root is counted twice in the overlap. The checker prints the isolating endpoints in units of $1/S$ and verifies that the forward isolators lie above $1/l$ and the reverse isolator is interior to $(0,1)$.

Thus each dimension has two stationary directions of opposite entry signs. At their unique stationary scales, (6) gives strictly negative loss curvature along a common rotation, since the gradient vanishes and $P,r>0$. Together with the constant matrix and the identity this gives exactly four nonzero critical points up to sign. Only the identity class can minimize. Lifting changes of the merged rows in fixed proportions proves the assertion for arbitrary multiplicities.

