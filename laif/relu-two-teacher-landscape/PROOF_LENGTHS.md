# Two ReLU teacher neurons of any lengths and any angle

## Results

Use $`u(t)=(\cos t,\sin t)`$, $`v(t)=u'(t)`$, teachers $`e=u(0)`$ and $`\rho u(\alpha)`$, $`0<\rho\le1`$, and $`0<\alpha\le\pi`$. For a rotation-invariant planar input with $`\mathbb E|x|^2=2`$, put

```math
s(t)=\max(t,0),\quad f^*(x)=s(e\cdot x)+\rho s(u(\alpha)\cdot x),\quad
f_W(x)=\sum_{i=1}^m s(w_i\cdot x),\qquad L=\tfrac12\mathbb E(f^*-f_W)^2.
```

We take integer $`m\ge1`$. A stationary configuration here has all rows nonzero and vanishing Cartesian gradient. Spurious means locally minimizing with loss above the global minimum. Local minima include non-strict ones. For $`m\ge2`$ the global minima have total mass (sum of lengths) $`1,\rho`$ on the two respective teacher rays, with any remaining rows zero.

* **A.** For each fixed $`0<\alpha<\pi`$, width two has a positive-loss strict local minimum with positive definite Hessian for all sufficiently small positive $`\rho`$. Its rows are $`e+\rho a_*+o(\rho)`$ and $`\rho r_*u(-t_*)+o(\rho)`$, where $`0<t_*<\pi-\alpha`$ and

  ```math
  \cot t_*+\frac1{2\pi-t_*}=\frac1\alpha-\cot\alpha.
  ```

  Formulas for $`a_*,r_*`$ are below. The same point remains a strict local minimum in every ambient dimension with rotationally invariant input normalized by $`\mathbb E|x|^2=d`$. At $`\alpha=\pi/2`$ the conclusion holds for $`0<\rho\le 10^{-16}`$. The smallness condition in general can depend on $`\alpha`$.
* **B for distinct lines.** For all $`0<\alpha<\pi`$, $`0<\rho\le1`$ and $`m\ge3`$, every local minimum is global. Every nonglobal stationary point with nonzero rows has at most three rays, and for $`m\ge3`$ has strictly negative curvature. Three rays already give negative curvature at width three.
* **C for $`\alpha=\pi`$.** For each $`m\ge2`$, spurious local minima exist at the antipodal angle **if and only if $`\rho<2/m`$**. They use the strong ray alone, with positive masses summing to one. Equal masses always work in that range. For example $`m=3,\rho=1/2,w_i=e/3`$ is such a minimum. These minima have flat directions and a positive semidefinite Hessian. The test below classifies every split, including equality cases. At width one the two teacher rays with their own masses are the only local minima. Both are strict, and the ray at $`\pi`$ is spurious exactly when $`\rho<1`$.

Here is the exact single-ray split test at $`\pi`$ for $`m\ge2`$. Normalize the occupied teacher's mass to one and call the other mass $`\beta`$ (thus $`\rho`$ or $`1/\rho`$). For positive fractions $`p_i`$ summing to one take vectors $`z`$ with $`\sum p_i z_i=0,\ \max |z_i|=1`$. Define

```math
G_\pm(t)=\sum_i p_i(\pm z_i-t)_+,\qquad
\Theta(p)=\min_z\frac{\sum_\pm\int_0^\infty G_\pm^2\,dt}
{\sum_\pm\int_0^\infty tG_\pm\,dt}.
```

The corresponding rows are $`p_i`$ times the occupied teacher vector. The split is a local minimum exactly for $`\beta<\Theta(p)`$. Otherwise it is a saddle, including at equality. This is a compact test with piecewise cubic integrals. In particular for two masses $`p,q`$ it gives $`2(1/p+1/q)/(1/p^2+1/q^2)`$.

**Higher dimensions.** Under the same rotational symmetry and $`\mathbb E|x|^2=d`$, the global description and the local-minimum classifications in B and C hold for $`d\ge3`$, using the span lemma of Section 7. The planar curvature statements concern planar stationary configurations. In C the scalar test above suffices in all dimensions.

## 1. Basic facts

For a degree-two positively homogeneous integrand the expectation is $`1/\pi`$ times its unit-circle integral, by averaging rotations. In higher dimension the same averaging makes these expectations identical to the standard Gaussian ones. Nonzero rows admit differentiation by domination by a constant times $`|x|^2`$ (any atom at the origin contributes zero). With $`R=f^*-f_W`$, $`D=e+\rho u(\alpha)-\sum w_i`$, $`w_i=r_i u(t_i)`$, we get

```math
F(t)=\frac1\pi\int_{t-\pi/2}^{t+\pi/2}R(u(y))u(y)\,dy,\quad
F(t)+F(t+\pi)=D/2,\qquad F'(t)=q(t)v(t)/\pi,
```

```math
q(t)=R(v(t))+R(-v(t))=|\sin t|+\rho|\sin(t-\alpha)|-\sum_i r_i|\sin(t-t_i)|.
```

The sum identity follows from $`R(x)-R(-x)=D\cdot x`$, and differentiation uses the endpoints. On the circle modulo $`\pi`$, $`q''+q=2(\delta_0+\rho\delta_\alpha-\sum r_i\delta_{t_i})`$ by the derivative jumps.

For nonzero $`d,b`$ let $`g`$ be their unsigned angle. Integrating $`2|d|\cos(y-g)u(y)`$ from $`g-\pi/2`$ to $`\pi/2`$ in a frame with $`b`$ first and $`d`$ at angle $`g`$ gives

```math
2\pi\mathbb E[s(d\cdot x)\mathbf1_{b\cdot x>0}x]=|d|\sin g\, b/|b|+(\pi-g)d.
```

This also holds in higher dimension by the Gaussian reduction. Twice the unit feature inner product is

```math
K(g)=(\sin g+(\pi-g)\cos g)/\pi,\qquad K'(g)=-(\pi-g)\sin g/\pi.
```

The even periodic extension is $`C^2`$ by matching derivatives. In higher dimensions the same regularity away from zero vectors follows also from the expansion near parallel or antiparallel unit vectors, where after removing the smooth linear inner product term at parallelism the remainder is $`\sin g-g\cos g`$ divided by $`\pi`$ in the small angle to the nearer line. This is the cube of the chord length times a smooth function of its square (use $`g=2\arcsin(\mathrm{chord}/2)`$).

Radial stationarity gives $`\mathbb E[R f_W]=0`$. At a zero row the one-sided derivative along $`b`$ is $`-\mathbb E[R s(b\cdot x)]`$, so the teacher directions force $`\mathbb E[R f^*]\le0`$ at a minimum and hence $`R=0`$. Zero loss gives pointwise equality by continuity on the circle. The jumps of $`q'`$ then fix the unsigned masses, and $`D=0`$ fixes the orientations, also for antipodal teachers by total and signed mass.

For later use the planar Cartesian Hessian on variations $`h_i`$ at nonzero rows is

```math
\mathbb E\left(\sum_i\mathbf1_{w_i\cdot x>0}h_i\cdot x\right)^2-
\sum_i\frac{q(t_i)}{\pi r_i}(h_i\cdot v(t_i))^2. \tag{1}
```

Indeed $`\nabla_{w_i}L=-F(t_i)`$, so the residual variation gives the square, and the test-direction variation uses $`F'`$. Opposite transverse variations of two rows on a common ray give negative curvature whenever $`q>0`$ there. For a group of rows on one ray with fractions $`\lambda_i>0`$ of its mass, replace the merged row $`w`$ by $`\lambda_i w`$. This linear embedding preserves the loss identically by homogeneity. It takes variations $`h`$ to $`\lambda_i h`$ and hence preserves their second variations. The gradient for each member equals the merged gradient because the gates coincide.

## 2. Small second teacher

Write $`S_b=s(b\cdot x)`$, $`V=u(\alpha)`$, $`A_a=\mathbf1_{e\cdot x>0}a\cdot x`$. In the coordinates $`w_1=e+\rho a,w_2=\rho b`$, the loss divided by $`\rho^2`$ is

```math
J_\rho=\tfrac12\|(S_{e+\rho a}-S_e)/\rho+S_b-S_V\|_2^2
\longrightarrow J_0=\tfrac12\|A_a+S_b-S_V\|_2^2.
```

This convergence is locally $`C^2`$ in $`(a,b)`$ for $`b`$ off the line of $`e`$. Indeed the first difference quotient converges in $`L^2`$ by dominated convergence, uniformly for bounded $`a`$ since the error is bounded by $`2|a||x|`$ on $`|e\cdot x|\le \rho |a||x|`$ and zero elsewhere. The same strip estimate applies to the change of gate in the first derivatives. In (1) the scaling cancels. The gate blocks converge uniformly on compact sets by the same estimate, the first diagonal correction tends to zero since $`|q(t_1)|\le \rho(|a|+1+|b|)`$, and

```math
q(t_b)/\rho=
|V\cdot v(t_b)|+
\big(|e\cdot v(t_b)|-|(e+\rho a)\cdot v(t_b)|\big)/\rho.
```

On a compact set off the line of $`e`$, $`|e\cdot v(t_b)|`$ has a positive lower bound. The second term is then exactly $`-\operatorname{sgn}(e\cdot v(t_b))a\cdot v(t_b)`$ for small $`\rho`$, proving the needed convergence. The domain restriction matters. At $`a=u(\pi/2)`$ the limiting correction has different one-sided limits as $`t_b`$ crosses zero.

### Projection and angular maximization

Use twice the expectation as inner product in the following projection. The columns of $`a\mapsto A_a`$ are orthonormal. The projection coefficients of $`S_{u(t)}`$ are

```math
p(t)=\big(\sin |t|\,e+(\pi-|t|)u(t)\big)/\pi,\qquad |t|\le\pi.
```

Take $`b=r u(-t)`$ with $`0<t<\pi-\alpha`$. Completing the square gives the optimizer $`a=p(\alpha)-rp(-t)`$ and the minimized loss

```math
\frac{N(\alpha)-2rM+r^2N(t)}{4\pi^2},
```

where, with $`A(t)=t\sin t`$, $`B(t)=\sin t-t\cos t`$,

```math
\begin{aligned}
N(t)&=\pi^2(1-|p(t)|^2)=\pi^2-(\pi-t)^2-\sin^2 t-2(\pi-t)\sin t\cos t,\\
M&=\pi^2(K(\alpha+t)-p(\alpha)\cdot p(-t))=A(\alpha)A(t)-B(\alpha)B(t).
\end{aligned}
```

For example $`\pi^2 p(\alpha)\cdot p(-t)`$ expands to

```math
\sin\alpha\sin t+(\pi-t)\sin\alpha\cos t+(\pi-\alpha)\sin t\cos\alpha+
(\pi-\alpha)(\pi-t)\cos(\alpha+t).
```

Subtract this from $`\pi^2 K(\alpha+t)`$ and use the addition formulas. $`N(t)>0`$ for $`0<t<\pi`$ by $`N(0)=0,\ N'=4(\pi-t)\sin^2 t`$. Put $`\Delta=t^2-\sin^2t,\ k=2\pi-t`$. Multiplying out with $`N=\Delta+2(\pi-t)(t-\sin t\cos t)`$ gives

```math
NB'-N'B/2=k\sin t\,\Delta,\qquad NA'-N'A/2=(\sin t+k\cos t)\Delta.
```

Consequently

```math
\left(\frac M{\sqrt N}\right)'=
\frac{A(\alpha)k\sin t\,\Delta}{N^{3/2}}\left(H(t)-B(\alpha)/A(\alpha)\right),
\quad H(t)=\cot t+1/k.
```

$`H'=1/k^2-\csc^2t<0`$. It starts at infinity and at $`\pi-\alpha`$ is $`-\cot\alpha+1/(\pi+\alpha)<B(\alpha)/A(\alpha)`$. At the unique root $`t_*`$ the quotient has strictly negative second derivative and positive value, since $`M>0`$ for small $`t>0`$ by its expansion $`A(\alpha)t^2+O(t^3)`$. Set $`r_*=M/N`$ there, $`b_*=r_*u(-t_*)`$ and $`a_*=p(\alpha)-r_*p(-t_*)`$.

Minimizing over $`r`$ subtracts $`(M/\sqrt N)^2/(4\pi^2)`$ from a constant. The remaining second derivative is strictly positive, and the two eliminated blocks are positive definite ($`I/2`$ and $`N/(2\pi^2)`$). This proves positive definiteness in Cartesian coordinates too. The limiting loss is positive since on $`x_1<0,x_2>0`$ near the vertical axis only the target term is active. The implicit function theorem applied to the gradient gives a nearby minimum for small positive $`\rho`$. Only continuity in the parameter and continuity of the unknown-variable Jacobian are needed, as follows also by contracting with the inverse limiting Hessian on a small ball. Positive loss persists, and width two realizes zero loss.

### Transverse directions

Each extra coordinate gives the same block, with no mixed terms by reflection. For $`g_{ij}`$ the angle between students, $`g_{ij}^*`$ that between student $`i`$ and teacher $`j`$, the block and its stationary identity are

```math
C_{ij}=\frac{\pi-g_{ij}}{2\pi}-\delta_{ij}\frac{q(t_i)}{2\pi r_i},
\qquad C W=B_* V_*,\quad (B_*)_{ij}=\frac{\pi-g_{ij}^*}{2\pi}.
```

Here $`W,V_*`$ are the two-by-two planar row matrices of students and teachers. The Hessian in $`(a,b)`$ of $`J_\rho`$ equals that in $`(w_1,w_2)`$ of $`L`$, also for these variations. The gate intersection gives the first term by Gaussian independence. For the test-direction derivative the vector kernel above gives the second term, since differentiating in a normal direction changes the direction vector and has zero first variation of the angle for nonparallel pairs. At parallel pairs the sine coefficient is zero and the same transverse formula follows by continuity. The identity follows by setting the two planar forces to zero.

Order students by angles near $`-t_*,0`$ and teachers by $`0,\alpha`$. Both row matrices have positive determinant. In the limit $`(2\pi)^2\det B_*\to(\pi-t_*)(\pi-\alpha)-\pi(\pi-\alpha-t_*)=\alpha t_*>0`$. Thus $`\det C>0`$, and its large-row diagonal tends to $`1/2`$. This proves the assertion for all dimensions.

### A conservative explicit radius for $`\alpha=\pi/2`$

Section 5 gives $`1.15<t_*<1.16`$ and $`.3<r_*<.4`$. At $`t=t_*`$ it also yields

```math
\det J_0''=\frac{A(\alpha)k\sin t\,\Delta(-H')}{16\pi^4 r_*}>1/200.
```

Indeed multiply the eliminated determinants by the reduced second derivative above and divide by $`r_*^2`$ for the polar Jacobian. Also $`|a_*|\le1+r_*`$. The trace is at most $`2+(1+1.4)/(.3\pi)<5`$ by the limit of (1). The other three eigenvalues each lie below 5, so the least eigenvalue exceeds $`1/(200\cdot5^3)=1/25000`$.

On the closed Euclidean ball of radius $`\epsilon=10^{-8}`$ about $`(a_*,b_*)`$, and $`0\le\rho\le10^{-16}`$, the Hessian differs from the central limiting one by at most $`1000(\epsilon+\rho)`$ in operator norm. We have $`|a|\le2`$, $`.29<|b|<.41`$. The angle changes from $`0,-t_*`$ are at most $`4\rho,4\epsilon`$ by integrating the angular derivative on the segments. The first correction has norm at most $`4\rho`$ and the cross gate block changes by at most $`8(\rho+\epsilon)`$ by the angular measure of the changed gates (unit-circle integral). In the second correction the numerator after division by $`\rho`$ has magnitude at most 3 and changes by at most $`13\epsilon`$ by the displayed formula with fixed sign. The normal projector changes by at most $`8\epsilon`$, and the reciprocal length by at most $`13\epsilon`$. Indeed $`|e\cdot v(t_b)|`$ stays above $`2\rho`$ since the angle remains between $`-\pi/2`$ and $`-1`$. The numerator bound on its change is $`(1+2)4\epsilon+\epsilon`$, and $`1/.29^2<13`$. Summing the block estimates costs at most

```math
\left[4+8+\frac{(13+3\cdot8)/.29+3\cdot13}{\pi}\right](\epsilon+\rho)<1000(\epsilon+\rho),
```

where a symmetric off-diagonal pair has the norm of its cross block. Thus $`J_\rho''\succeq I/50000`$. At the center the gradient norm is at most $`100\rho`$, since at $`a=0`$ both gradients agree exactly and integrating the first block column difference along the $`a`$ segment costs at most $`(4+8)|a_*|\rho`$. As $`100\rho<\epsilon/50000`$, the gradient points outward on the boundary, so minimization on the ball gives an interior strict minimum. Its negative-angle row precludes zero loss. The transverse test also holds throughout this range at the minimum, since the four unscaled angle entries change by at most $`4(\rho+\epsilon)`$ from their limiting values (determinant change at most $`16\pi(\rho+\epsilon)`$), which is smaller than $`\alpha t_*`$, and the large-row diagonal differs from $`1/2`$ by at most $`4\rho`$.

## 3. Geometry of stationary rows

Assume stationarity, at least two distinct lines, and positive loss. Merge equal rays. Work modulo $`\pi`$. On intervals shorter than $`\pi`$ centered at $`c`$, plot $`q(t)/\cos(t-c)`$ against $`\tan(t-c)`$. Sinusoids become affine, and the jumps have their original signs. Thus the plot is convex between consecutive row lines (a gap), concave between teacher lines. If $`\int qv=0`$ on an interval, either $`q=0`$ there or there are at least two sign alternations. A centered cosine rules out one sign and a sine vanishing between the signs rules out one change. Hence a zero-moment gap either vanishes or has positive endpoints with an interior teacher line.

Use sectors $`\mathcal B=[\alpha-\pi,0]`$, $`\mathcal A=(0,\alpha)`$, assigning all teacher lines to the closed sector. At $`\alpha=\pi`$ the closed sector consists of just the teacher line. On the displayed lift of $`\mathcal B`$ both teacher projections on $`v(t)`$ are nonnegative, so

```math
q(t)\le D\cdot v(t). \tag{2}
```

If $`D=0`$, both lifts of every row line have zero force, hence all gaps have zero moment. One vanishing gap propagates by continuity and yields zero loss since $`2R(v)=q+D\cdot v`$. Otherwise two gaps would need distinct interior teacher lines, forcing a row line in $`\mathcal B`$, impossible by (2). Thus $`D\ne0`$, and opposite rows cannot coexist.

Mark the lifted lines $`+`$ when occupied on that lift and $`-`$ otherwise. The respective forces are $`0,D/2`$. Marks reverse after $`\pi`$, so the number of changes (switches) per period is odd. Equal marks give equal forces and zero moment. On a switch of length $`g`$ start at the occupied end and choose coordinates $`U,V`$ with $`U`$ that ray and $`V`$ pointing into the gap. Then $`D=(2/\pi)\int_0^g qv`$ in these coordinates. Either endpoint works by reversing and negating the traversal, since $`-u(g-t)`$ has derivative $`v(g-t)`$ in the local frame. Put $`s=\sin g,c=\cos g,\Delta=g^2-s^2`$, and

```math
(A,B,L,J)=\pi(s^2,g-sc,gs,s-gc)/\Delta,\qquad d=D\cdot U,\quad p=D\cdot V.
```

The endpoint inequalities are

```math
q(0)\ge Ad+Bp,\qquad q(g)\ge-Ld-Jp. \tag{3}
```

Indeed subtract the sinusoid $`v^\top M^{-1}D`$ with $`\pi M=2\int_0^g vv^\top=\left(\begin{smallmatrix}g-sc&-s^2\\-s^2&g+sc\end{smallmatrix}\right)`$. The remainder has zero moment and is still convex in the plot. This gives (3) by inversion, with equality if the gap has no interior teacher line.

All four coefficients are positive, $`B>1`$ by the eigenvalues $`(g\pm s)/\pi`$ of $`M`$, $`L>s`$, and $`J>|c|`$. For $`g\le\pi/2`$, $`s-gc=\int_0^g t\sin t\,dt\ge2g^3/(3\pi)`$ and $`\Delta\le g^4/3`$ by $`\sin g\ge g-g^3/6`$. Hence $`J\ge2/g>1`$. For larger $`g`$, $`\Delta(J+c)=\pi s-c(g(\pi-g)+s^2)>0`$.

At a row between two switches with $`q(0)\le |p|`$, first choose the side with $`p\ge0`$. Then $`Ad\le -(B-1)p`$ by (3), so $`d<0`$ since $`D\ne0`$. On either side the far value exceeds $`|cp-sd|`$. For $`p\le0`$ this follows directly from $`L>s,J>|c|`$. For $`p>0`$ use $`-Ad\ge(B-1)p`$ in (3) and the two positive expressions obtained by expansion

```math
\begin{aligned}
(L-s)(B-1)-A(J+c)&=s((\pi-g)^2-s^2)/\Delta,\\
(L+s)(B-1)-A(J-c)&=s(2\pi(\pi-g)-(\pi-g)^2+s^2)/\Delta .
\end{aligned}
```

In particular negative values force two switches and positive neighbors. A row in $`\mathcal B`$ between two switches cannot have another row in that sector. Otherwise at least one of its neighbors is in the sector, where (2) gives $`q\le |D\cdot v|`$ on either lift.

Within one sector a nonswitch gap vanishes. In a consecutive triple there, such a gap forces the third value negative by the downward slope jump at the middle (strictly inside the sector), violating the positive-neighbor conclusion. Hence the triple alternates. Its outer marks agree, so the concave plot on their interval has negative outer and positive middle values by the moment test applied to $`-q`$ and the single downward corner. Overlapping triples are impossible. There are at most three lines in $`\mathcal A`$, at most two in $`\mathcal B`$, and a switching pair within $`\mathcal B`$ has nonswitching outside edges.

Suppose there are at least three switches.

* For three lines in $`\mathcal A`$ and any in $`\mathcal B`$, negativity at both outer lines forces both outside edges to switch, giving four switches with no possible fifth because the outside edges of a switching pair in $`\mathcal B`$ cannot switch. This violates odd parity. If $`\mathcal B`$ is empty, start at the middle occupied ray $`U`$. Its positive value and (3) with equality on the side $`p\le0`$ imply $`D\cdot U>0`$. The gap opposite $`U`$ has negative endpoints and convex plot, so $`q<0`$. On a lift starting at $`U`$ the opposite gap has marks $`-,+`$, so its switch integral for $`D`$ uses $`-v(t)`$ whose projection on $`U`$ is positive, a contradiction.
* With at most two lines in $`\mathcal A`$, a switching pair in $`\mathcal B`$ allows at most two switches in total. With just one in $`\mathcal B`$ there must be two in $`\mathcal A`$ and all edges switch. Start at the occupied $`\mathcal B`$ ray $`U`$. Now $`D\cdot U<0`$ and the other values are positive. Their gap is a sinusoid with positive endpoints, and the same opposite integral gives $`D\cdot U>0`$.
* With no $`\mathcal B`$ lines and at most two $`\mathcal A`$ lines there are too few edges. With a nonswitching $`\mathcal B`$ pair, three switches require two further lines. This leaves $`a_1<a_2\le0<b_1<b_2`$ with the $`a_i`$ in $`\mathcal B`$ bearing common mark $`\sigma=\pm1`$ and all other edges switching. On their vanishing gap $`D\cdot v\ge0`$ by (2), so $`D\cdot u(a_1)\le D\cdot u(a_2)`$. For $`\sigma=1`$ start forward at $`a_2`$, for $`\sigma=-1`$ backward at $`-u(a_1)`$. In both cases $`p=D\cdot v(a_i)\ge0`$, so (3) at the zero value gives $`D\cdot\sigma u(a_i)<0`$, hence this holds at both by the ordering. The far-end comparison above on each outward switch (using $`q=0,d<0`$) gives positive values at both $`b_i`$. Their gap is positive and its switch integral uses $`-\sigma v(t)`$ with positive projection on $`\sigma u(a_2)`$, impossible.

Thus there is one switch. Cutting there and choosing the occupied lift puts all rays on $`[0,h]`$ in local angles, with both endpoints occupied and $`h<\pi`$. Write $`E=[h,\pi]`$, $`n=v(t)`$ and $`F_*(t)=f^*(n)`$. Every student projection is nonpositive on $`E`$, so

```math
q=2F_*-D\cdot n,\quad D=\frac2\pi\int_E qn,\quad
(I+M_E)D=\frac4\pi\int_E F_*n,\qquad M_E=\frac2\pi\int_E nn^\top. \tag{4}
```

Every inner gap has zero moment. If any vanishes all inner gaps vanish. Then $`q\le0`$ on $`E`$ by the convex plot and zero endpoints, giving $`|D|^2=(2/\pi)\int_E q(2F_*-q)\le0`$, impossible. **Every occupied value is positive and there are at most three rays**, since each inner gap needs an interior teacher line.

## 4. A curvature test with independent intervals

We treat configurations where all teacher lines are strictly inside the occupied arc. This covers three rays and also the antipodal nonparallel case. A teacher is forward if its ray is inside, reversed if the opposite ray is inside. Both forward would give $`D=0`$ by (4). Both reversed would give $`D=2(I+M_E)^{-1}M_E T`$ for teacher sum $`T`$. The central normal $`n_0=v((h+\pi)/2)`$ is an eigenvector of $`M_E`$ with eigenvalue $`(\pi-h+\sin h)/\pi<1`$ by integration. Since $`T\cdot n_0>0`$ this gives $`D\cdot n_0<T\cdot n_0`$, whereas every student projects strictly negatively. Thus exactly one teacher is reversed.

Order the $`N`$ distinct rays by angles $`\theta_1<\cdots<\theta_N`$ in a fixed frame. In this paragraph the endpoints can move near their initial values $`0,h`$. On gap $`j`$ the even residual is

```math
q_j(t)=\sum_{\rm teachers}|v_k\cdot v(t)|-c_j\cdot v(t),\qquad
c_j=\sum_{i>j}w_i-\sum_{i\le j}w_i,
```

where $`v_k`$ denotes the teacher vector. On $`E=[\theta_N,\theta_1+\pi]`$ use $`q_E=2F_*-D\cdot v`$. Treat all $`c_j,D`$ as independent variables $`C`$ and the endpoints as independent variables $`\theta`$. Define

```math
\Phi(C,\theta)=\frac{|D|^2}{8}+\frac1{4\pi}\left(\sum_j\int_{\theta_j}^{\theta_{j+1}}q_j^2+\int_E q_E^2\right). \tag{5}
```

On actual weights this equals the loss by pairing antipodes. The two residuals at $`\pm v`$ are $`(q\pm D\cdot v)/2`$, and $`\int_0^\pi vv^\top=\pi I/2`$. The affine map from the $`N`$ Cartesian rows to $`C`$ is invertible, since their sum is $`T-D`$ and the $`c_j`$ recover the partial sums.

At a stationary configuration $`\Phi_C=0`$ by the inner moments and (4). Also $`4\pi\Phi_{\theta_i}=q_{\rm left}^2-q_{\rm right}^2`$ at the moving boundary, evaluating the exterior at $`\theta_1+\pi`$ for the first left value. Hence $`\Phi_\theta=0`$ by continuity. The $`CC`$ Hessian block is positive definite since a nonzero sinusoid has positive square integral on any open gap, and the $`D`$ term controls $`D`$. The $`\theta\theta`$ block is diagonal with entries $`r_i q(\theta_i)/\pi>0`$ by the slope jump $`-2r_i`$. All functions here are smooth locally because no endpoint crosses a teacher line.

It follows that **negative curvature of $`\Psi(\theta)=\min_C\Phi(C,\theta)`$ implies negative curvature of the actual loss**. In detail the Hessian of $`\Psi`$ is the Schur complement of the $`CC`$ block by implicit differentiation. A negative direction gives one for the full Hessian. Completing the square in the positive $`\theta\theta`$ block then gives a negative direction for its Schur complement too. The latter is exactly the Hessian of the actual loss in $`C`$ coordinates, since the actual row angles always give $`\Phi_\theta=0`$ by continuity and are the unique nearby solution for fixed $`C`$. This last step is essential because the independently optimized pieces need not meet away from stationarity.

For use in $`\Psi`$, a unit teacher line with distances $`x,y`$ to the left and right ends of an inner gap of length $`g=x+y`$ contributes the following optimized endpoint values, by linearity of the zero-moment fit,

```math
e(x,y)=\frac{2(g y\sin x-\sin g\,x\sin y)}{g^2-\sin^2g},\qquad e(y,x). \tag{6}
```

Indeed the functional $`g f(0)+\sin g\,f(g)-2\int_0^g f(t)\cos t\,dt`$ annihilates sinusoids and equals $`2y\sin x`$ for $`|\sin(t-x)|`$, by integrating the correction $`2\sin(x-t)`$ on $`[0,x]`$. Thus the optimized endpoints $`l,r`$ obey $`gl+\sin(g)r=2y\sin x`$ and, by reflection, $`gr+\sin(g)l=2x\sin y`$. Both cosine tests vanish for the optimized gap by its two moments. For $`x,y>0`$ the two values are positive by the convex plot, and in particular $`g e(x,y)\le 2y\sin x`$.

If the reversed teacher has unit mass and its line is at distances $`z,y`$ from the extremes, $`h=z+y`$, write $`S=\sin h`$, $`k=2\pi-h`$. The optimized exterior values at the right and left extremes respectively are

```math
E(z,y)=\frac{2\pi(k\sin y-S\sin z)}{k^2-S^2},\qquad E(y,z). \tag{7}
```

Indeed $`q_E`$ is sinusoidal. Its endpoint equations from the same functional and (4) are $`kR+SL=2\pi\sin y`$, $`kL+SR=2\pi\sin z`$, since $`2\int_E q_E v=\pi D`$ and $`D\cdot v=2F_*-q_E`$. These equations concern the independently fitted exterior and use only its own minimizing equation. For each inner gap sum (6) over its interior teacher lines with coefficients $`1`$ or $`\rho`$ as appropriate. Teachers outside the gap contribute only sinusoids and fit exactly. Multiply (7) by the reversed mass alone because the forward teacher is inactive on $`E`$.

## 5. Three rays have negative curvature

Reflect if needed so the reversed teacher line is in the right gap. Normalize all masses by the reversed mass and $`\Phi,\Psi`$ by its square. This preserves the curvature sign. Let $`a,y`$ be its distances from the middle and right rays, $`b=a+y`$, and $`z`$ its distance from the left ray. Thus $`b<h=z+y<\pi`$. Continuity gives

```math
e(y,a)=E(z,y)>0.
```

We have $`y<h/2`$. Otherwise $`\sin y\ge\sin z`$, whence $`E(z,y)\ge2\pi\sin y/(k+S)>\sin y`$, contradicting $`e(y,a)\le2(1-y/b)\sin y`$.

Move the right endpoint alone, increasing $`y`$ with $`a,z`$ fixed. At this matching point the derivative of $`E(z,y)/\sin y`$ is positive. Its numerator $`k-S\sin z/\sin y`$ after removing $`2\pi`$ is positive with derivative $`-1+\sin^2 z/\sin^2 y>0`$, and the denominator has derivative $`-2(k+S\cos h)<0`$. We prove just below that

```math
\partial_y\big(e(y,a)/\sin y\big)<0. \tag{8}
```

Consequently the inner value has strictly smaller derivative than the exterior one at equality. Differentiating $`4\pi\Psi_{\theta_N}=q_{\rm left}^2-q_{\rm right}^2`$ gives $`\Psi_{\theta_N\theta_N}=q(\theta_N)(\partial_y e-\partial_y E)/(2\pi)<0`$ since the common value is positive. Section 4 transfers this to the actual loss.

### Exact check of (8)

Put $`f=y/b`$, $`d=1-f`$. Two rectangles can be discarded,

```math
\{b\ge2,\ f\ge49/100\},\qquad \{b\ge3/2,\ f\ge3/4\}.
```

There $`49/50\le y<\pi/2`$, so $`\sin y>4/5`$ by $`y_0-y_0^3/6>4/5`$ at $`y_0=49/50`$. Then $`E(z,y)/\sin y\ge 2\pi(k-5/4)/k^2`$. This bound decreases for $`k\ge\pi`$. At $`k=2\pi-2,2\pi-3/2`$ respectively it exceeds $`51/50,1/2`$ by the rational bounds below, contradicting the inner upper bound $`2(1-f)`$.

Use continuous extensions and write

```math
s(t)=\sin t/t,\quad j(t)=(s(t)-\cos t)/t^2,\quad
U(t)=(t-\sin t\cos t)/t^3,\quad D_0(t)=(t^2-\sin^2 t)/t^4.
```

For $`n=ba\sin y-y\sin a\sin b`$ one has

```math
\begin{aligned}
N_0&=n/(a^2 y b^2)=f^2 j(y)+d^2D_0(a)\cos y+df U(a)s(y),\\
P_0&=(n'\sin y-n\cos y)/(a^2y^2 b)
=dU(a)s(y)^2+f s(a)^2 U(y).
\end{aligned}
```

Indeed expand $`\sin b`$ by addition. The second numerator is $`(a-\sin a\cos a)\sin^2 y+\sin^2a(y-\sin y\cos y)`$ with the derivative at fixed $`a`$. Differentiating $`2n/((b^2-\sin^2 b)\sin y)`$ using $`(b^2-\sin^2b)'=2b^3 U(b)`$ now reduces (8) to

```math
2U(b)N_0 s(y)-P_0D_0(b)>0.
```

### Rational verification

Here are the full enclosure rules for (8) and Section 2. They specify the finite computation reproduced by `triple` and `unequal_constants` in [sim/angle_certify.py](sim/angle_certify.py).

Use closed intervals of integers divided by $`M=10^{48}`$. Round each operation outward. For products take the minimum and maximum of the four endpoint products and divide by $`M`$ with floor and ceiling. For reciprocals of positive intervals divide $`M^2`$ by the integer endpoints in reverse order with floor and ceiling. Use repeated multiplication for powers.

Use $`3.141592653589793238<\pi<3.141592653589793239`$. Indeed the tangent addition formula gives $`\pi=16\arctan(1/5)-4\arctan(1/239)`$ since the quarter expression has tangent one and lies in $`(0,\pi/2)`$. Substituting

```math
a_n=\sum_{i=0}^{15}\frac{(-1)^i}{(2i+1)n^{2i+1}},\qquad
a_n<\arctan(1/n)<a_n+\frac{1}{33n^{33}}
```

gives the stated rational bounds.

For $`\cos t,s(t),C(t)=(1-s(t))/t^2,j(t)`$ the coefficients of $`t^{2i}`$ are $`(-1)^i`$ times

```math
1/(2i)!,\quad 1/(2i+1)!,\quad 1/(2i+3)!,\quad (2i+2)/(2i+3)!.
```

At an endpoint evaluate by Horner in $`t^2`$ from $`i=32`$ down to zero, then add $`[-1/M,1/M]`$. The alternating tails on $`[0,4]`$ are bounded by $`70\cdot4^{66}/66!<1/M`$. Use the upper argument endpoint for the lower bound and vice versa. For cosine use lower bound $`-1`$ whenever the upper endpoint reaches the lower bound for $`\pi`$. All true arguments lie in $`[0,\pi]`$. The other three functions decrease through 4 by

```math
s'=-tj,\qquad j(t)=\int_0^1 r^2s(rt)\,dr,\qquad C(t)=\int_0^1 rj(rt)\,dr.
```

Indeed $`\sin t-t\cos t`$ increases from zero through $`\pi`$, then decreases to a positive value at 4 since $`4-\pi<1`$ and $`4\cos(4-\pi)>2`$. Compute $`\sin t=t s(t)`$, $`U=C+s(t)s(t/2)^2/2`$, $`D_0=C(1+s)`$.

For the two discarded regions, evaluation of $`2\pi(k-5/4)/k^2`$ at the indicated $`k`$ gives lower bounds $`51/50`$ and $`1/2`$, strictly. For Section 2 the interval for $`H(t)-2/\pi`$ is positive at $`1.15`$ and negative at $`1.16`$. On $`[1.15,1.16]`$ evaluate $`N`$ in its first expanded form and $`M_{\rm cross}=(\pi/2)t\sin t-\sin t+t\cos t`$ for the cross term of Section 2. The quotient $`M_{\rm cross}/N`$ lies in $`(.320,.350)`$ and substitution in the determinant formula with $`-H'=1/\sin^2t-1/k^2`$ gives $`(.0072,.0091)`$ as an enclosing interval.

For (8) start with $`[0,\pi_{\rm upper}]\times[0,1]`$ in $`(b,f)`$. The following algorithm accepts the domain after **1269** box visits including subdivisions. Here constants in box tests denote exact rationals, and expressions use the preceding interval rules.

```text
visit(b,f):
    if lower(b)>=2 and lower(f)>=49/100: return
    if lower(b)>=3/2 and lower(f)>=3/4: return
    d=1-f, a=b*d, y=b*f
    N=f*f*j(y)+d*d*D0(a)*cos(y)+d*f*U(a)*s(y)
    P=d*U(a)*s(y)*s(y)+f*s(a)*s(a)*U(y)
    if lower(2*U(b)*N*s(y)-P*D0(b))>0: return
    choose the coordinate maximizing floor(M*width/initial_width), ties to b
    split it at the floor of its integer midpoint, retaining the cut on both sides
    require a strictly interior cut and visit both children
```

The two closed children cover their parent. Thus the strict sign holds at every required point, including arbitrarily near a vanishing gap or a vanishing fraction.

### Conclusion for distinct lines

Consider positive loss at a stationary point. On a single student line, $`q`$ there equals $`|\sin t|+\rho|\sin(t-\alpha)|>0`$, including when the line coincides with one teacher line. There can be one occupied ray or both opposite rays. For two distinct student lines Section 3 instead gives $`q>0`$ at **each** occupied ray and excludes opposite pairs. Thus with one or two rays and $`m\ge3`$ some ray contains two rows, say $`i,j`$, whatever the distribution. Take $`h_i=v(t)`$, $`h_j=-v(t)`$, and all other variations zero. The gates coincide, and (1) gives

```math
-\frac{q(t)}{\pi}\left(\frac1{r_i}+\frac1{r_j}\right)<0.
```

In general this direction has zero curvature for $`q=0`$ and positive curvature for $`q<0`$. The preceding sign proof excludes both cases here. Three rays have negative curvature after merging by Sections 4–5, and the proportional lift in Section 1 gives that same negative value at every split. Together with the zero-row argument this proves B, including non-strict local minima.

## 6. Antipodal teachers

### Excluding other minima

Assume stationarity. For nonparallel rows the single teacher line must be strictly inside by Section 3, and there are two rays after merging. With forward and reversed masses $`P,Q`$, let the line be at $`x=H+c`$, $`H=h/2`$, and $`y=H-c`$. From (6),(7) the inner and exterior right-minus-left differences are respectively

```math
(P+Q)\frac{2(2c\sin H\cos c-h\cos H\sin c)}{h-\sin h},
\qquad -Q\frac{4\pi\cos H\sin c}{2\pi-h-\sin h}.
```

For $`c>0`$ the first is positive since $`\tan c/c<\tan H/H`$ by differentiation, and the second negative. Both are odd. Their respective slopes at zero are

```math
\frac{4(P+Q)(\sin H-H\cos H)}{h-\sin h}>0,\qquad
-\frac{4\pi Q\cos H}{2\pi-h-\sin h}<0.
```

Endpoint matching therefore forces $`c=0`$. A common increase of both endpoint angles decreases $`c`$ at unit speed with $`h`$ fixed. The derivative of $`4\pi\Psi`$ along this motion is the inner right square minus left square, less the analogous exterior difference. Writing $`s_1,s_2`$ for the two slopes, at $`c=0`$ the second derivative of $`4\pi\Psi`$ in the motion parameter is $`-2q(0)(s_1-s_2)`$, hence strictly negative. Section 4 proves negative curvature.

The nonparallel stationary set is parametrized by $`0<h<\pi`$ satisfying

```math
\frac QP=\frac{h(2\pi-h+\sin h)}{2\pi(h+\sin h)-h(2\pi-h+\sin h)},\qquad
r_L=r_R=\frac{(P+Q)\sin H}{h+\sin h}.
```

Equate $`(P+Q)h\sin H/(h+\sin h)`$ and $`2\pi Q\sin H/(2\pi-h+\sin h)`$, then evaluate the actual endpoint values to obtain the masses. Conversely matching endpoint values matches each fitted piece since differences are sinusoids on intervals shorter than $`\pi`$. The two moments then give equal occupied forces whose sum vanishes by the force sum identity. The denominator equals $`h^2+(2\pi-h)\sin h>0`$ and the ratio exceeds one because numerator minus denominator is $`2(\pi-h)(h-\sin h)>0`$, so only the weaker ray can be forward. Splittings and permutations are allowed.

For collinear rows put $`P(t)=K(t)+\rho K(\pi-t)`$ for $`0\le t\le\pi`$. Each occupied ray has mass $`P(t)`$ and requires $`P'(t)=0`$, since opposite rows give zero force there. Here

```math
\pi P'(t)=((1+\rho)t-\pi)\sin t.
```

The interior root is a strict angular minimum of the correlation. For a single occupied ray of mass $`r`$, the loss is a constant plus $`r^2/4-rP(t)/2`$, hence this interior root has negative curvature. Two opposite interior roots are possible only at $`\rho=1,t=\pi/2`$. Then both ray masses are $`2/\pi`$ and $`q=2`$, so a single unit transverse variation gives $`1/2-2/(\pi r_i)\le-1/2`$ by (1). Both teacher rays occupied gives a global minimum. At width one the origin admits descent along $`e`$, and the endpoint maxima of $`P`$ are strict and their values are $`1,\rho`$, giving exactly the width-one conclusions.

### The cubic test for a single teacher ray

Rescale by the occupied teacher mass and rotate to make the teacher $`S_e+\beta S_{-e}`$. Scaling all weights and teachers scales the loss by the squared factor. At the single-ray stationary split $`w_i=p_i e`$, (1) is $`\tfrac12|\sum h_i|^2`$. First hold the vector sum at $`e`$ and write perturbed rows as $`p_i(1,\epsilon z_i)`$ with the normalized $`z`$ of the statement, allowing the positive $`p_i`$ also to vary with sum one. For $`\epsilon>0`$ the student change $`g`$ from $`S_e`$ is even by the sum constraint. On $`x_1\ge0`$ it equals $`|x_2|\sum_i p_i(-\operatorname{sgn}(x_2)\epsilon z_i-x_1/|x_2|)_+`$ by the ReLU identity. Thus the loss change is $`\tfrac12\mathbb E[g^2-\beta |x_1|g]`$. Substituting $`x_1/|x_2|=\epsilon t`$ on the two right quadrants gives exactly

```math
\frac{\epsilon^3}{\pi}\sum_\pm\int_0^1
\frac{G_\pm(t)^2-\beta tG_\pm(t)}{(1+\epsilon^2t^2)^2}\,dt. \tag{9}
```

Replacing the denominator by one costs $`O(\epsilon^5)`$ uniformly because $`0\le G_\pm\le1`$. The quotient defining $`\Theta`$ is continuous on a nonempty compact set with positive denominator $`\sum p_i|z_i|^3/6`$. A negative leading coefficient proves descent.

For $`\beta<\Theta(p)`$ the leading coefficient stays uniformly positive for nearby normalized masses and all admissible $`z`$ by compactness, taking subsequences otherwise. To allow arbitrary nearby rows, subtract their total error $`\delta=\sum w_i-e`$ equally from all rows. The corrected configuration has sum $`e`$, positive first coordinates and the above form with $`\epsilon`$ the maximum absolute slope, possibly zero. Its gradient is $`O(\epsilon^2)`$ uniformly. Indeed its residual is $`\beta S_{-e}-g`$. Each gate sees $`S_{-e}`$ only in an angular strip of width $`O(\epsilon)`$ near the vertical, where $`S_{-e}=O(\epsilon)`$ on the circle. The same support and size bounds hold for $`g`$. Along the direction adding $`\delta/m`$ to every row the Hessian is at least $`|\delta|^2/4`$ nearby by continuity and its value at the original split. Taylor's inequality thus bounds the change from the original split below by

```math
c\epsilon^3-C\epsilon^2|\delta|+|\delta|^2/8\ \ge\ c\epsilon^3-2C^2\epsilon^4
```

for some $`c>0`$. This proves genuine local minimality.

Suppose $`\beta=\Theta(p)`$ and fix a minimizing $`z`$. Keep the products $`p_i z_i`$ fixed while varying the masses. Normalization of $`\max |z_i|`$ is immaterial by cubic homogeneity, using the integrals to infinity. Let the positive and negative velocity groups have total masses $`a,b>0`$, holding the masses of zero-velocity entries fixed. Vary $`a,b`$ with fixed sum, scaling masses proportionally within each group. In the positive group each summand becomes $`(p_i z_i-\lambda p_i t)_+`$ for the common mass multiplier $`\lambda`$, and likewise with the sign reversed for the negative group. Thus each $`G`$ is horizontally rescaled, so the signed leading integral takes the form

```math
F(a,b)=C_1/a+C_2/b-B_1/a^2-B_2/b^2
```

with all constants positive. At the original point $`F=0`$. A nonzero constrained derivative gives nearby negative values. Otherwise $`F_a=F_b=\mu`$, and $`(a+b)\mu=aF_a+bF_b=C_1/a+C_2/b>0`$. Thus $`2B_1>C_1a`$ and $`2B_2>C_2b`$, giving $`F_{aa}=2(C_1a-3B_1)/a^4<0`$ and likewise $`F_{bb}<0`$, with $`F_{ab}=0`$. Again there are arbitrarily close negative values. Varying the masses at constant loss first and then using (9) gives descent arbitrarily close to the original split. Radial changes give ascent in all saddle cases.

Finally $`\Theta(p)\ge2\min p_i`$ by keeping just the diagonal squares in $`G_\pm^2`$ and integrating. For two smallest masses $`p,q`$ take the only nonzero velocities proportional to $`1/p,-1/q`$. This gives

```math
\Theta(p_1,\ldots,p_m)\le\frac{2(1/p+1/q)}{1/p^2+1/q^2}\le p+q\le 2/m.
```

The middle bound uses $`2pq\le p^2+q^2`$. At width two the first bound here is exact by centering. Equal masses attain $`2/m`$ for every $`m\ge2`$. Conversely equality requires $`p=q`$ and $`p+q=2/m`$, hence all masses equal. In particular $`\beta\ge1`$ always gives a saddle. Thus spurious minima exist precisely for $`\rho<2/m`$. At $`\rho=2/m`$ every stationary split on just one teacher ray is a saddle.

## 7. Higher dimensions

**Span lemma.** For rotationally invariant inputs with the specified normalization in dimension $`d\ge2`$, any teacher $`f^*`$ that is a finite sum of ReLU units, and any width, every nonzero student row at a local minimum belongs to the linear span of the teachers.

This is contained in Proposition 8 of reference [2] in [README.md](README.md). Here is a short proof for output weights 1. It concerns local minima, not all stationary points.

Take a unit normal to the teacher span and write the Gaussian input as $`(Y,X)`$ with $`X`$ along that normal. Write the student rows as $`(v_i,z_i)`$. Let

```math
H(y,s)=\tfrac12\left(f^*(y)-\sum_i(v_i\cdot y+z_i s)_+\right)^2,\qquad
U(b,a)=\mathbb E H(Y,b\cdot Y+aX),\quad a>0.
```

This varies the rows to $`(v_i+z_i b,az_i)`$. A local minimum in the weights gives a local minimum of $`U`$ at $`(0,1)`$, including at zero or coincident rows.

Set $`Y=r\omega`$, $`X=rt`$. The volume element contributes $`r^{d-1}`$, and homogeneity adds $`r^2`$. Integrating $`r`$ against $`\exp(-r^2(1+t^2)/2)`$ gives a constant times $`(1+t^2)^{-(d+2)/2}`$. Changing from $`t`$ to $`s=b\cdot\omega+at`$ therefore gives

```math
U(b,a)=c_d\int_{S^{d-2}}\int_{\mathbb R}
 H(\omega,s)K(a,s-b\cdot\omega)\,ds\,d\omega,\quad
 K(a,u)=\frac{a^{d+1}}{(a^2+u^2)^{(d+2)/2}} .
```

On compact parameter sets with $`a>0`$, the kernel and its first two derivatives are $`O((1+|s|)^{-d-2})`$ at infinity, while $`H=O(1+s^2)`$. Differentiating the kernel is legitimate even at student degeneracies. With $`u=s-b\cdot\omega`$ direct differentiation gives

```math
K_{aa}+K_{uu}=(d/a)K_a,\qquad
\Delta_b U+U_{aa}-(d/a)U_a=0
```

since $`|\omega|=1`$. The strong minimum principle on a small ball about $`(0,1)`$ forces constancy there. Moreover $`a\mapsto U(0,a)`$ is real analytic for $`a>0`$. Around each $`a_0>0`$ expand the denominator by the binomial series in $`(a^2-a_0^2)/(a_0^2+s^2)`$, uniformly bounded in absolute value by a number below one for $`a`$ close enough. The same integrable majorant permits termwise integration. Thus $`U(0,a)`$ is constant for all positive $`a`$.

But dominated convergence after division by $`a^2`$ gives

```math
\lim_{a\to\infty} U(0,a)/a^2
=\tfrac12\mathbb E\left(\sum_i(z_iX)_+\right)^2 ,
```

strictly positive if any $`z_i\ne0`$. The bound for $`a\ge1`$ is a constant times $`|Y|^2+X^2`$. This contradiction shows that every $`z_i`$ is zero. $`\square`$
 Restriction to any two-plane containing the teachers gives exactly the planar loss by Gaussian reduction. Hence the planar classification is necessary for every local minimum, and every listed zero-loss configuration remains global. In particular B holds for $`m\ge3`$ and $`0<\alpha<\pi`$. Section 2 proves the higher-dimensional assertion of A directly.

For C, width one follows by rotation around the teacher axis. At greater width, planar descent still gives descent. It remains to show sufficiency when $`\beta<\Theta(p)`$. Use independent standard Gaussians $`X\in\mathbb R`$, $`Y\in\mathbb R^{d-1}`$, with density $`\phi`$ for $`X`$. For corrected rows of sum $`e`$ write

```math
w_i=p_i(1,\epsilon Z_i),\qquad \sum p_i Z_i=0,\qquad \max_i |Z_i|=1
```

when $`\epsilon>0`$. As in Section 6 allow nearby masses. Put $`G_Y(t)=\sum p_i(-Z_i\cdot Y-t)_+`$. The change $`g`$ of the student output is even under simultaneous negation, and at $`X=\epsilon t\ge0`$ is $`\epsilon G_Y(t)`$. Pairing the two half-spaces gives the exact fixed-sum loss change

```math
\epsilon^3\mathbb E_Y\int_0^\infty \phi(\epsilon t)
\big(G_Y(t)^2-\beta t G_Y(t)\big)\,dt.
```

Replacing $`\phi(\epsilon t)`$ by $`\phi(0)`$ costs $`O(\epsilon^5)`$ uniformly since $`G_Y\le |Y|`$, its support lies in $`[0,|Y|]`$, and $`\mathbb E|Y|^5<\infty`$. Average $`Y`$ with $`-Y`$. By the scalar test and cubic homogeneity the resulting leading coefficient is bounded below by

```math
\frac{\phi(0)\eta}{2}\,\mathbb E \max_i |Z_i\cdot Y|^3
\ \ge\ \frac{\phi(0)\eta}{2}\,\mathbb E |X|^3>0,
```

where $`\eta`$ is a uniform positive lower bound for the signed sum of the two scalar integrals at normalized velocities and nearby masses. The last inequality uses an index with $`|Z_i|=1`$.

The full gradient at corrected rows is $`O(\epsilon^2)`$. On a student gate the residual terms are bounded by $`(1+\beta)\epsilon |Y|`$ and supported on $`|X|\le\epsilon |Y|`$, so integrating against $`|(X,Y)|`$ costs $`O(\epsilon^2\mathbb E|Y|^3)`$. At the split the Hessian is again $`\tfrac12|\sum h_i|^2`$ by the gate contribution and the cubic kernel remainder at parallelism and antiparallelism. Continuity and the common correction $`\delta/m`$ now give exactly the lower bound of Section 6. This proves sufficiency for arbitrary nearby rows.
