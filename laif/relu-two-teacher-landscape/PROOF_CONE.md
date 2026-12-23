# Local minima for ReLU teachers in a narrow cone

Let $`e(t)=(\cos t,\sin t)`$ in a fixed plane of $`\mathbb R^D`$, $`D\ge2`$, and let $`v=e'`$. The input $`X`$ is rotationally invariant with $`\mathbb E|X|^2=D`$. Any finite positive second radial moment gives the same minima by rescaling. Write $`\sigma(s)=s_+`$ and fix $`k\ge2`$, $`x_1<\cdots<x_k`$ and $`p_j>0`$. Set
```math
 f^*(X)=\sum_j p_j\sigma(e(ax_j)\cdot X),\qquad
 f_W(X)=\sum_{i=1}^m\sigma(w_i\cdot X),\qquad
 L=\tfrac12\mathbb E(f^*-f_W)^2 .
```
At widths $`m\ge k`$ an exact fit is possible, so a local minimum of positive loss is spurious. All smallness assertions for $`a>0`$ are uniform in the indicated widths for fixed data.

For $`\mu=\sum p_j\delta_{x_j}`$ and $`\nu=\sum_{i=1}^n s_i\delta_{y_i}`$ with $`s_i>0`$ and $`y_1<\cdots<y_n`$, put
```math
 f_\nu(x)=\int(x-t)_+\,d\nu(t),\quad u=f_\nu-f_\mu,\quad
 J=\tfrac12\int_{\mathbb R}u^2,\quad h(z)=-6\int_{\mathbb R}|z-t|u(t)\,dt .
```
Require equal masses and first moments, equivalently equal outer lines. Criticality means that $`u`$ is orthogonal to affine functions on each open knot gap. Call a nonexact critical spline eligible if the constrained Hessian of $`J`$ at fixed $`n`$ is positive semidefinite. The empty Hessian counts as positive definite.

**H1.** Suppose every eligible spline has positive definite Hessian and has no common zero of $`h'`$ and $`u`$. If some eligible spline has a strict local maximum of $`h`$, there are spurious minima at every $`m\ge k`$. Otherwise every local minimum at every $`m\ge k+1`$ is global.

**H2.** For three teachers normalize the middle mass to one. Write $`P,R`$ for the other masses and $`t=(x_2-x_1)/(x_3-x_1)`$. Besides the one-knot centroid, the nonexact critical splines correspond to roots $`0<\tau<1`$ of
```math
 g(\tau)=\tau-t+(1-t)\tau A-tw B,\qquad
 w=1-\tau,\quad A=w^2/P,\quad B=\tau^2/R,\quad d=A-B .
```
The Hessian is positive definite exactly when $`1+(w-\tau)d-AB>0`$. The function $`h`$ has a strict local maximum exactly when $`-2/(1+2\tau)<d<2/(1+2w)`$.

**H3.** For masses $`1,\rho,1`$ at angles $`-a,0,a`$ put $`\rho_*=(2+4\sqrt7)/3`$. If $`0<\rho<\rho_*`$ there are spurious minima at all widths at least three. If $`\rho\ge\rho_*`$ every local minimum at every width at least four is global.

**H4.** For all sufficiently large fixed $`\rho`$ there is a spurious minimum at width three.

**H5.** Eligible splines cannot be replaced by nonexact local minima of $`J`$ at fixed $`n`$ in H1.

- If the replacement is made in the hypothesis and in the maximum test, the statement is false for $`P=32/75`$, $`R=21/475`$, $`t=21/85`$.
- If it is made in the hypothesis only, the statement is false for $`P=64/75`$, $`R=27/725`$, $`t=27/155`$.

## Lemma 1. Reduction and curvature

Every row of a local minimum lies in the teacher plane. At positive loss all rows are nonzero.

**Proof.** Angular integration of degree-two homogeneous functions permits standard Gaussian input. We give the span argument of PROOF_LENGTHS.md §7. Take a normal coordinate $`Z`$ and write the other coordinates as $`Y`$. Write rows as $`(v_i,z_i)`$ and the pointwise half squared residual as $`H(Y,Z)`$. Replacing the rows by $`(v_i+z_i b,s z_i)`$ gives loss $`U(b,s)=\mathbb E H(Y,b\cdot Y+sZ)`$. Writing $`Y=r\omega,Z=rt`$, integrating $`r`$ with weight $`r^{D+1}\exp(-r^2(1+t^2)/2)`$ and changing variable to $`x=b\cdot\omega+st`$ gives
```math
 U=c_D\int_{S^{D-2}}\int_{\mathbb R}H(\omega,x)
 \frac{s^{D+1}}{(s^2+(x-b\cdot\omega)^2)^{(D+2)/2}}\,dx\,d\omega .
```
The kernel and its first two derivatives decay locally uniformly as $`O(|x|^{-D-2})`$ for $`s>0`$, against at most quadratic growth. Differentiation gives $`\Delta_bU+U_{ss}-(D/s)U_s=0`$. A local minimum at $`(0,1)`$ forces local constancy by the strong minimum principle. The binomial series in $`(s^2-s_0^2)/(s_0^2+x^2)`$, uniformly absolutely convergent near each $`s_0>0`$, gives analyticity of $`U(0,s)`$. Constancy contradicts the limit of $`U(0,s)/s^2`$, which by dominated convergence is $`\tfrac12\mathbb E(\sum_i(z_i Z)_+)^2>0`$ if any $`z_i\ne0`$. This applies to every normal.

Let $`\mathcal R=f^*-f_W`$. Radial stationarity gives $`\mathbb E\mathcal R f_W=0`$. Thus at positive loss some teacher feature has positive correlation with $`\mathcal R`$, providing descent from a zero row even if all rows vanish.

Write $`w_i=r_i e(t_i)`$. Use $`D_0=\sum p_j e(ax_j)-\sum w_i`$ and
```math
 q(t)=\sum p_j|\sin(t-ax_j)|-\sum r_i|\sin(t-t_i)|,\qquad
 F(t)=\mathbb E[\mathcal R X\,1_{e(t)\cdot X>0}] .
```
Then $`2\mathcal R(\pm v)=q\pm D_0\cdot v`$. Integrating over the plane with angular weight $`1/\pi`$ and differentiating the semicircle endpoints gives
```math
 F(t_i)=0,\quad F(t)+F(t+\pi)=D_0/2,\quad \pi F'=qv,\quad
 4\pi L=\pi|D_0|^2/2+\int_l^{l+\pi}q^2 .
```
The first identity is stationarity. As in PROOF_THREE.md §1, integration over the intersection of two active semicircles at angular distance $`g\in[0,\pi]`$ gives twice the unit feature inner product
```math
 K(g)=\frac{\sin g+(\pi-g)\cos g}{\pi}
 =\cos g+B_0(g)/\pi,\qquad
 K(\pi-g)=B_0(g)/\pi,\quad B_0(g)=g^3/3-g^5/30+O(g^7).
```
Indeed the integrand before angular weighting is $`2\cos t\cos(t-g)`$ on $`[g-\pi/2,\pi/2]`$. The remainder at either end is the cube of the chord to the nearer signed direction times a smooth function of its squared length. Thus the loss is $`C^2`$ at all configurations with nonzero rows.

For planar variations $`h_i`$, the form of $`2\pi\nabla^2L`$ is
```math
 2\pi\mathbb E\left(\sum_i1_{w_i\cdot X>0}h_i\cdot X\right)^2
 -2\sum_i q(t_i)(h_i\cdot v(t_i))^2/r_i .
```
The terms come from varying the residual and differentiating the frozen force. In each normal coordinate the matrix is
```math
 C_{ij}=\pi-\operatorname{dist}(t_i,t_j)-\delta_{ij}q(t_i)/r_i .
```
The gate term follows by Gaussian independence. For the frozen term, tilting one row by a normal displacement $`s`$ changes its length to $`r_i+s^2/(2r_i)+o(s^2)`$ and multiplies each angle cosine by $`1-s^2/(2r_i^2)+o(s^2)`$. Using $`K-\cos g\,\partial_{\cos g}K=\sin g/\pi`$ yields the stated diagonal. Mixed blocks vanish by reflection. The sum of the planar forms on $`h_i=c_i e(0)`$ and $`h_i=c_i v(0)`$ is $`2c^TCc`$, since the planar gate overlap has trace $`2(\pi-g)`$. Thus planar positive definiteness implies full positive definiteness. A single tangent test gives $`q(t_i)\le\pi r_i/2`$.

Merging coincident rays preserves minimality by embedding changes at fixed proportions. A repeated ray with positive $`q`$ has a negative direction by opposite tangent variations. For negative $`q`$ any positive split preserves minimality, as in PROOF_THREE.md §5. Indeed write nearby parts as $`p_i y+z_i`$ with sum $`y`$, $`p_i`$ the ratios of projections onto the original direction, and $`z_i`$ perpendicular to it with zero sum. At $`z=0`$ the loss is the merged loss and the first variation in $`z`$ vanishes identically. The gate square cancels and the frozen terms give positive definite curvature in $`z`$ at the split. Continuity and integration twice give the assertion locally for each fixed split. For a strict merged minimum only the proportions remain free. $`\square`$

From here on, statements on stationary points and their rays are about planar configurations with nonzero rows. Lemmas 3, 5, 6 and 8 are about sequences of local minima with positive loss as $`a\downarrow0`$, with coincident rays merged, and limits are taken along subsequences. Lemma 4 needs only planar stationarity and its stated separation.

## Lemma 2. A uniform bound on distinct rays

A planar stationary configuration with nonzero rows and positive loss has at most $`4k`$ distinct rays, for a narrow teacher arc. If there are at least two student lines and one of them lies in the closed sector complementary to the open teacher arc, then $`D_0\ne0`$ and no antipodal pair occurs.

**Proof.** Count lines modulo $`\pi`$. On an interval of length below $`\pi`$ centred at $`c`$, plotting $`q/\cos(t-c)`$ against $`\tan(t-c)`$ makes sinusoids affine. Teacher corners jump upwards and student corners downwards. Equal forces at endpoints imply $`\int qv=0`$. A positive centred cosine excludes one sign and a sine through a single sign transition excludes just one change. Consequently a gap between consecutive student lines with equal forces vanishes or has positive endpoints and an interior teacher line, by convexity.

In the closed sector complementary to the open teacher arc, $`q\le |D_0\cdot v|`$ since one lift has all teacher projections nonnegative. A single line has at most two rays.

Suppose there are at least two lines and $`D_0=0`$. Then both lifts of every line have zero force. A vanishing gap propagates by continuity and gives exactness. Otherwise every gap contains an interior teacher line, distinct gaps contain distinct ones, and $`q`$ is positive at every student line. Hence there are at most $`k`$ lines and at most $`2k`$ rays. No student line lies in the closed complementary sector, where $`q\le0`$. This settles the case $`D_0=0`$. In the rest of the proof there are at least two lines and $`D_0\ne0`$. Then no antipodal pair occurs, since it would give $`D_0=0`$.

Mark the lifts occupied or vacant. Their forces are respectively zero and $`D_0/2`$. Marks reverse after $`\pi`$, so there are oddly many switches per period. We derive the local comparison of PROOF_LENGTHS.md §3. Start a switching gap at the occupied lift of its initial line, with orthonormal axes pointing along that ray and towards the gap. This works in either sense of rotation by reflection. Write $`(d_0,p_0)`$ for the components of $`D_0`$. For gap length $`g`$ set $`s=\sin g,c=\cos g,\Delta=g^2-s^2`$. Subtract the sinusoid $`v^TM^{-1}D_0`$, where
```math
 \pi M=2\int_0^g vv^T=
 \begin{pmatrix}g-sc&-s^2\\-s^2&g+sc\end{pmatrix}.
```
The remainder has zero moments by the force difference and is convex in the plot. Inverting gives
```math
 q(0)\ge A_0d_0+B_1p_0,\qquad q(g)\ge-L_1d_0-J_1p_0,\qquad
 (A_0,B_1,L_1,J_1)=\pi(s^2,g-sc,gs,s-gc)/\Delta .
```
Here $`B_1>1`$ since $`M`$ has eigenvalues $`(g\pm s)/\pi<1`$, and $`L_1>s`$. Also $`J_1>|c|`$ since for $`g\le\pi/2`$ one has $`s-gc=\int_0^g t\sin t\,dt\ge2g^3/(3\pi)`$ and $`\Delta\le g^4/3`$, while otherwise $`\Delta(J_1+c)=\pi s-c(g(\pi-g)+s^2)>0`$.

If a line between two switches has $`q(0)\le |p_0|`$, choose the side $`p_0\ge0`$. Then $`-A_0d_0\ge(B_1-1)p_0`$ and $`d_0<0`$ since $`D_0\ne0`$. On the side $`p_0\le0`$ the far bound directly exceeds $`|cp_0-sd_0|`$. For $`p_0>0`$ the same follows by substitution since multiplication gives
```math
 (L_1-s)(B_1-1)-A_0(J_1+c)=s((\pi-g)^2-s^2)/\Delta>0,
 \qquad
 (L_1+s)(B_1-1)-A_0(J_1-c)=s(\pi^2-g^2+s^2)/\Delta>0 .
```
In particular a negative value requires two switches and strictly positive neighbours.

In a consecutive triple in a teacher-free sector, a nonswitch gap would vanish. The strict downward corner at the middle line would make the third value negative, adjacent to zero, which is impossible. Thus the marks alternate. The outer forces agree, so the concave plot with one strict corner has negative outer values and positive middle by the two sign changes. Overlapping triples contradict each other. There are at most three lines per open teacher gap, plus at most $`k`$ teacher lines. In the closed complementary sector a triple is impossible since its middle line would force its neighbours strictly above $`|D_0\cdot v|`$. The same comparison forbids switches on either outside edge of a switching pair in that sector. $`\square`$

## Lemma 3. The unscaled limit

Along any sequence of positive-loss minima with $`a\downarrow0`$, the limiting positive mass is exactly the total teacher mass at angle zero.

**Proof.** Suppose there are at least two lines, $`D_0\ne0`$ and just one switch. Cut at it and choose the occupied lift $`[l,r]`$ of length below $`\pi`$. On $`E=[r,l+\pi]`$ all student gates at $`v(t)`$ are inactive, so
```math
 q=2f^*(v)-D_0\cdot v,\qquad D_0=(2/\pi)\int_E qv .
```
An inner zero gap propagates through the occupied arc. Convexity on $`E`$ then gives $`q\le0`$ there and $`|D_0|^2=(2/\pi)\int_E q(2f^*(v)-q)\le0`$, impossible. All occupied values are therefore positive. Also the arc cannot contain all teacher rays, since then $`f^*(v)=0`$ on $`E`$, again forcing $`D_0=0`$.

Merge copies. By radial stationarity $`\|f_W\|_2\le\|f^*\|_2`$, and the Gaussian mean $`\sum r_i/\sqrt{2\pi}`$ bounds total length. Lemma 2 permits subsequences of fixed merged size with convergent lengths and directions. Positive limiting rows are stationary for a single teacher $`T=(\sum p_j)e(0)`$ by continuity of force. Suppose these rows are nonempty and the limiting fit is nonexact. One ray is excluded by $`K'<0`$ on $`(0,\pi)`$ and radial stationarity at either endpoint. Antipodal rays alone would give $`D_0=0`$, hence collinearity with $`T`$ and zero length on the backward ray by radial stationarity.

For several lines $`D_0\ne0`$, since by the proof of Lemma 2 zero mismatch would need two distinct teacher lines. The complementary sector now covers the entire line circle. If a line is at the teacher, include that endpoint just once, so the extreme lines still span less than $`\pi`$. Lemma 2 gives at most two lines, hence one switch. The inner gap must contain the teacher line, with the teacher reversed. Consequently $`f^*(v)=T\cdot v`$ on $`E`$, so with $`M_E=(2/\pi)\int_E vv^T`$ one has
```math
 D_0=2(I+M_E)^{-1}M_E T .
```
At the midpoint of $`E`$ the vector $`v`$ is an eigenvector of $`M_E`$ by symmetry, with eigenvalue below one because the omitted arc has positive length. The displayed formula makes the projection of $`D_0`$ smaller than that of $`T`$ there, whereas all rows project strictly negatively and $`T`$ positively. Thus the limit is exact. Equality of functions fixes the mass on each line by the jumps of the absolute-sine sum, and the vector sum fixes the orientation for a single teacher.

If all lengths tend to zero, radial stationarity and positivity of $`K`$ except at $`\pi`$ imply every direction tends to the opposite ray. Let $`b`$ be the largest distance of a student direction from a teacher antipode. Each length is $`O(b^3)`$ by the radial equation and nonnegative student correlations. At a row attaining this distance the teacher contribution to $`q`$ is at least $`c b`$ and the whole student deduction is $`O(b^3)`$ by bounded count. This violates Lemma 1. $`\square`$

## Lemma 4. Localization at a variable scale

Take $`b\to0`$ with $`a=O(b)`$ and a nonempty core consisting of all rays at angles $`O(b)`$ about zero. By subsequences assume each remaining angle $`t_i\in[-\pi,\pi]`$ has $`g_i=|t_i|`$ with $`g_i/b\to\infty`$. Write $`m_i`$ for its length. Put $`I=[l,r]`$ between the core extremes, $`E=[r,l+\pi]`$ and $`\delta`$ equal to the largest distance from a teacher to its nearest core angle. Then
```math
 S=\sum_{\rm outside}m_i g_i^2,\qquad S+|D_0|+\int_I|q|=O(\delta^2). \tag{1}
```

**Proof.** On each core gap the core contribution is sinusoidal and $`q`$ has zero sinusoidal moments. Thus $`q`$ is the projection residual of the teacher absolute sines less the outside absolute sines. On $`E`$ write $`H_i(t)=(e(t_i)\cdot v(t))_+`$ and $`G=f^*(v)-\sum m_iH_i`$. Core inactivity and endpoint forces give
```math
 q=2G-D_0\cdot v,\qquad (I_2+M_E)D_0=(4/\pi)\int_E Gv .
```
These equations include a single core ray. The resulting operator $`Q:G\mapsto q|_E`$ is self-adjoint. On the sinusoids its eigenvalues are $`2/(1+\lambda)`$ for eigenvalues $`\lambda`$ of $`M_E`$ in $`[0,1]`$, and on their orthogonal complement it acts by two.

Vary an outside length and compensate by changing one core vector to keep $`D_0`$ fixed. In the derivative of Lemma 1's integral the core changes on inner gaps pair to zero, and boundary terms cancel by continuity and periodicity. This gives
```math
 2\int_E qH_i+\int_I q|\sin(t-t_i)|=0 . \tag{2}
```
An angular variation with the same compensation gives the identity with both tests differentiated in $`t_i`$, after division by the positive length. There is no lower bound required on this length.

On a gap $`[0,h_0]`$ of size $`O(b)`$ the basis $`\cos t,\sin t/h_0`$ has Gram matrix divided by $`h_0`$ tending to the positive affine Gram matrix. Thus the projection kernel is $`O(1/h_0)`$. For a corner at $`x`$ with $`y=h_0-x`$ and $`d_1=\min(x,y)`$, subtract the continuation from the longer side, leaving a function bounded by $`2d_1`$ on length $`d_1`$. The residual has integral norm $`O(d_1^2)`$, supremum $`O(d_1)`$ and far endpoint value $`O(d_1^2/h_0)`$. For the near endpoint a uniform lower bound follows from the same projection as in PROOF_LENGTHS.md §4. In fact the moments of $`2\sin(x-t)1_{t<x}`$ against cosine and sine are $`x\sin x,\sin x-x\cos x`$. Inverting the Gram matrix gives left endpoint residual
```math
 \frac{2(h_0 y\sin x-x\sin h_0\sin y)}{h_0^2-\sin^2 h_0}
 =2h_0\xi(1-\xi)^2(1+O(h_0^2)),\qquad \xi=x/h_0 .
```
The numerator vanishes at $`\xi=0`$ and twice at $`\xi=1`$, so division by these factors in its analytic expansion is uniform. Reflection gives the right endpoint. Both values are nonnegative and the nearer one is at least $`c d_1`$.

An outside corner in $`I`$ requires $`g_i\to\pi`$. The teacher tails on $`E`$ have integral $`O(\delta^2)`$ since only teachers beyond the extremes contribute and their triangular supports have length at most $`\delta`$. Also $`\int_E H_i=O(g_i^2)`$ by the same estimate for small angles and boundedness otherwise. Hence
```math
 \int_I|q|\le C(\delta^2+b^2 S),\qquad |D_0|\le C(\delta^2+S).
```
Separate $`S_s`$ from angles tending to zero and $`S_f`$ from the others. In the first group the inner test in (2) is sinusoidal. On $`E`$ the feature has height $`O(g_i)`$ and squared integral at least $`c g_i^3`$ since $`b=o(g_i)`$. Keeping its self term and dropping all other nonnegative feature products gives
```math
 m_i g_i^3\le C\{g_i\delta^2+g_i^2(\delta^2+S)\}.
```
Division by $`g_i`$ and bounded count give $`S_s\le C\delta^2+o(1)S`$.

For $`H_f=\sum_f m_iH_i`$, nonnegativity, bounded count and positive limiting individual squared norms imply $`\langle QH_f,H_f\rangle\ge c S_f^2`$. Sum (2) weighted by these masses. The other exterior terms are bounded by $`C S_f(\delta^2+S_s)`$ since $`QH_f`$ has supremum $`O(S_f)`$ by the exterior formula. Each inner test differs by $`O(b)`$ from its value at $`l`$ times $`\cos(t-l)`$, whose pairing vanishes. Thus
```math
 S_f^2\le C S_f\{\delta^2+S_s+b(\delta^2+b^2 S)\}.
```
Dividing for $`S_f>0`$ and substituting the small-angle bound gives $`S\le C'\delta^2+o(1)S`$, also when $`S_f=0`$. Absorption proves (1). $`\square`$

## Lemma 5. The cone scale and exclusion of exact limits

There is a core at scale $`a`$. Its limiting rescaled measure matches both teacher moments, is critical and cannot be exact along a positive-loss sequence.

**Proof.** At any scale of Lemma 4, $`\delta=O(b)`$ gives $`\sum m_i=o(1)`$ and $`\sum m_i|\sin t_i|=o(b)`$ by division by the minimum outside $`g_i^2`$ and $`g_i`$ respectively. Horizontal and vertical components of the vector sum, the latter divided by $`b`$, therefore give matched limiting moments in coordinates $`t/b`$. Using these moments to cancel the linear parts of the absolute values gives $`q(bx)/b\to-2u(x)`$ uniformly on compact sets, with $`u`$ formed from the limiting measures at this scale. The moment tests $`\cos t,\sin t/b`$ on gaps pass to the two affine moments between distinct limiting locations. Removing zero masses adds adjacent moments.

If there were no core at $`a`$ on a subsequence, take $`b`$ the least absolute angle, tending to zero by Lemma 3, with $`a/b\to0`$. The teacher collapses to zero. Jensen's inequality gives $`u\ge0`$, so gap moments give equality inside the student hull and the matched moments give equality outside. A single positive atom would itself have to be at zero. In either case equality of second distributional derivatives requires mass at zero, impossible since the scaled angles avoid $`(-1,1)`$.

Now take $`b=a`$. Suppose the smallest positive outside angle $`g`$ tends to zero. The force difference between $`r`$ and $`g`$ gives zero moments on $`[r,g]`$ against $`\cos(t-r),\sin(t-r)`$. Put $`T=\int_r^g f^*(v)`$. The teacher term is supported within $`O(a)`$ of $`r`$. Small negative outside angles contribute nothing there. Each small positive outside feature equals $`\sin(g_i-t)`$ there. Its sine moment is at least $`cg`$ times its cosine moment, since $`g-r\sim g`$ and the mean of $`t-r`$ against the linear weight $`g_i-t`$ is at least $`(g-r)/3`$. The sine and linear weights are uniformly comparable. The other rows and $`D_0`$ cost $`O(g\delta^2)`$ and $`O(g^2\delta^2)`$ in the two moments by (1). Thus the sum of small positive feature cosine moments weighted by length is comparable to $`T`$ up to $`O(g\delta^2)`$, and at most $`C(aT+g^2\delta^2)/g`$. Hence
```math
 T\le C\{(a/g)T+g\delta^2\}. \tag{3}
```
Reflection gives the left version.

Exact limiting measures would give $`\delta=o(a)`$. If $`\delta=0`$, (1) removes all outside rows and the vector mismatch. The projections and exterior formula give $`q=0`$ throughout, hence zero loss. Otherwise choose a teacher attaining $`\delta`$ and a nearest core ray. Compute $`q`$ there from each incident side. In an inner gap containing this teacher its contribution is at least $`c\delta`$ by Lemma 4. The other teachers contribute nonnegatively and outside corners cost at most $`O(a S_f)`$. If the teacher lies beyond an extreme, the exterior formula gives the same lower bound up to $`O(\delta^2)`$. Indeed a small outside row on that side is impossible by (3), since then $`T\ge c\delta^2`$. Small outside rows on the other side are inactive at this endpoint.

On the opposite incident side any contributing teacher in an inner gap is at distance at least $`ca`$ from the chosen ray by teacher separation, and within $`\delta`$ of the far endpoint. Its contribution is $`O(\delta^2/a)`$ and outside corners only decrease the value. If this side is exterior no teacher lies beyond that extreme, again by separation and the definition of $`\delta`$. Its value is at most $`O(\delta^2)`$. These upper bounds are $`o(\delta)`$, contradicting continuity. $`\square`$

## Lemma 6. Spline geometry and the second variation

The core has exactly $`n\le k-1`$ distinct limiting knots, each with positive limiting mass and one row. The limiting spline is eligible. No outside angle tends to zero.

**Proof.** On each nonvanishing inner gap, concavity and orthogonality give two sign changes, strictly negative endpoints and a positive middle. A vanishing interval propagates, and zero extreme values force zero outer errors since the left error is minus the left teacher hinge sum and the right error is minus the reflected right sum. This would give exactness. With a single knot the centroid lies strictly inside the teacher hull and has negative error there. Thus each inner gap needs an interior teacher and there must be teachers strictly beyond both ends. This proves the bound.

These signs apply even with zero limiting masses retained at distinct positions. At an interior zero mass $`u`$ would be concave across the joint interval, incompatible with positive values on either side of a negative value. At an extreme zero mass the adjoining gap still follows the outer student line, contradicting positivity somewhere in it. Two different core rays cannot coalesce after scaling, since a shrinking gap with zero cosine moment forces a zero of $`q`$ tending in scaled coordinates to that knot. This contradicts uniform convergence to $`-2u`$ after division by $`a`$. Hence every core ray has $`q>0`$ and cannot be repeated. The two exterior tails have integrals comparable to $`a^2`$, contradicting (3) or its reflection for any small outside angle.

Use the $`n-1`$ affine pieces between knots as local coordinates, with outer lines fixed. Positive slope jumps ensure smooth intersections and the inverse is obtained by reading off the lines. For variations by affine functions $`b_i`$ with $`b_0=b_n=0`$, the moving boundaries cancel in the first derivative. The intersection velocity is $`(b_{i-1}(y_i)-b_i(y_i))/s_i`$. Therefore
```math
 J'=\sum_{i=1}^{n-1}\int_{y_i}^{y_{i+1}}u b_i,\qquad
 J''=\sum_{i=1}^{n-1}\int_{y_i}^{y_{i+1}} b_i^2+
 \sum_{i=1}^n\frac{u(y_i)}{s_i}(b_{i-1}(y_i)-b_i(y_i))^2 . \tag{4}
```

Hold the actual core vector sum fixed. The constraints on masses and scaled angles, using vertical component divided by $`a`$, converge smoothly to mass and first moment. The two columns for one row limit to $`(1,y_i)^T,(0,s_i)^T`$, giving smooth local coordinates by solving for that row. The cosine part of the core and teacher loss is constant on these coordinates. For the remaining part, the kernel expansion gives, after division by $`a^3`$, convergence with two derivatives to
```math
 \frac1{12\pi}\iint|x-y|^3\,du''(x)\,du''(y)=\frac{2J}{\pi}.
```
The identity follows by integrating twice in each variable, since the fourth derivative of $`|x|^3`$ is $`12\delta_0`$ and $`u`$ is compactly supported. The scaled cubic is $`C^2`$ even at coincidence. For each outside interaction subtract the sinusoid matching the kernel value and derivative at core angle zero. Its sum is fixed, and the remainder is $`O(a^2)`$ with two scaled derivatives by bounded second derivatives. Total outside length is $`O(a^2)`$ by (1), so these terms disappear in the scaled Hessian. Semidefiniteness passes to (4). $`\square`$

## Lemma 7. The function controlling opposite rays

Write
```math
 L_0=\sum_{x_j<y_1}p_j(y_1-x_j)^2,\quad
 R_0=\sum_{x_j>y_n}p_j(x_j-y_n)^2,\quad H_0=L_0+R_0 .
```
For any nonexact critical spline, $`L_0,R_0>0`$, $`h>0`$ and strict local maxima are exactly the points with $`h'=0,u>0`$.

**Proof.** Integrating the outer hinges and using the gap moments gives $`\int u=-H_0/2`$. Integrating twice by parts gives
```math
 h(z)=\sum p_j|z-x_j|^3-\sum s_i|z-y_i|^3,\quad
 h''=-12u,\qquad \sum p_j x_j^2-\sum s_i y_i^2=H_0 .
```
On each gap subtract from $`|z-t|`$ its affine interpolant at the two crossings of $`u`$. By convexity the difference is nonpositive between them and nonnegative outside, so the integral against $`u`$ is nonpositive. The tails give strictly negative integral. This proves positivity. The only internal zeros of $`u`$ in the teacher hull are strict crossings, with both one-sided slopes of the same strict sign by concavity. A stationary point of $`h`$ there cannot be an extremum since $`h''`$ changes sign. Outside the hull $`|h'|=3H_0`$. The second derivative now gives the assertion. $`\square`$

## Lemma 8. Finite and opposite angles

There is at most one outside ray whose limiting angle differs from both zero and $`\pi`$. Such a finite ray has positive $`q`$ and excludes all other outside rays. Otherwise all outside rays are at $`\pi+a z_i`$ with bounded $`z_i`$, and for a nonempty group the limits satisfy
```math
 h'(z_i)=0,\qquad u(z_i)\ge0,\qquad
 h(z_i)=3\pi\lim a^{-3}\sum_{\rm outside} m_j .
```
Their scaled limits are distinct, at most one per inner gap.

**Proof.** Let $`C_*(t)`$ be twice the correlation of the unit feature at $`t`$ with the teacher minus the core. The core vector mismatch is $`O(a^2)`$ by (1) and Lemma 6. Thus mass and angular first moment errors are $`O(a^2)`$ by expanding cosine and sine. At a direction tending to $`\pi`$, Taylor expansion in the core angle through degree two gives $`C_*=o(a^2)`$, since $`K,K',K''`$ all vanish at $`\pi`$ and the second derivative is uniformly continuous. Radial stationarity equates this to the sum of nonnegative outside correlations. All limiting outside directions have strictly positive correlation with this direction, so all outside lengths are $`o(a^2)`$.

In that case the exterior formula gives
```math
 a^{-2}D_0\longrightarrow (R_0-L_0)v(0)/\pi .
```
Indeed the right and left teacher tails have areas $`a^2 R_0/2+o(a^2)`$ and $`a^2 L_0/2+o(a^2)`$ with opposite vertical normals and $`M_E\to I_2`$. A finite right ray at limiting $`g\in(0,\pi)`$ would therefore have
```math
 \lim a^{-2} C_*(g)=
 \tfrac12 H_0(K+K'')(g)-K'(g)(R_0-L_0)/\pi
 =c(g)=\frac{\sin g}{\pi^2}[(2\pi-g)R_0+gL_0]>0 . \tag{5}
```
Here the horizontal mismatch adds $`a^2H_0/2`$ when converted into a mass mismatch, and the second angular moment difference is $`a^2H_0+o(a^2)`$. The expansion holds locally uniformly, contradicting radial stationarity. Reflection handles a left ray.

If only finite rays occur outside, their lines lie in the complementary sector and differ from the core lines, so $`D_0\ne0`$ and at most two of them occur by Lemma 2. On the lift from $`r`$ to $`l+\pi`$ the endpoint marks are occupied and vacant. Two equal intermediate marks would give one switch and a teacher-free nonswitch gap, impossible by Lemma 3. Two differing marks must have nonswitching outside edges by Lemma 2. The actual rays then flank the core on an occupied arc shorter than $`\pi`$ containing all teachers, again impossible. With one intermediate mark there is one switch, so the finite ray has $`q>0`$ by Lemma 3. These arguments include a single core ray, with its two lifts as endpoints.

For opposite angles $`\pi+\eta`$ suppose $`|\eta|/a\to\infty`$. In the derivative of $`C_*`$, expand $`\operatorname{sgn}(\eta-t)B_0'(|\eta-t|)/\pi`$ in the forward angle $`t`$. The constant and linear coefficients tend to zero and the quadratic coefficient tends to $`\operatorname{sgn}(\eta)/\pi`$ along a fixed side, since $`B_0'(x)=x\sin x`$. The Taylor remainder is $`O(a^3)`$ on that side. Thus the derivative divided by $`a^2`$ tends to $`\operatorname{sgn}(\eta)H_0/\pi`$, contradicting angular stationarity since the outside lengths are $`o(a^2)`$. For bounded $`z`$, $`C_*(\pi+az)/a^3\to h(z)/(3\pi)`$ with two scaled derivatives by the cubic expansion. Outside mutual kernels tend to one. The radial equations give the claimed common level and total length of order $`a^3`$. Their scaled angular derivatives contribute $`O(a^2)`$ times total length, giving $`h'=0`$. Lemma 1 gives $`q/a\le O(a^2)`$ there, hence $`u\ge0`$ by periodicity.

Two distinct rays approaching the same positive point of $`u`$ have strictly negative $`q`$ between them, impossible by equal forces. At a crossing, $`q`$ is strictly monotone locally for small $`a`$. Indeed the derivatives of the absolute sines on either side tend to the corresponding slopes of $`-2u`$, with any coincident teacher jump fixed at its scaled location and all outside jumps together $`O(a^3)`$. There is no core knot there. Both slopes have the same strict sign, precluding two sign changes. Finally $`h'`$ decreases strictly across each closed positive portion of $`u`$. Under H1 the crossing case is excluded altogether, so every opposite row has strictly negative $`q`$, including before merging. $`\square`$

## Lemma 9. Continuation and H1

A nonexact critical spline with positive definite Hessian and a strict local maximum of $`h`$ gives a strict merged spurious minimum at width $`n+1`$ whenever that width allows exact fitting, and a positive-loss local minimum at every larger width.

**Proof.** Use the coordinates of Lemma 6, now allowing the teacher minus core vector to be $`a^2 B`$. Denote the free shape variables by $`\xi`$. The solved row depends smoothly on $`\xi,a,a^2B_x,aB_y`$. The loss without an outside row is
```math
 a^4|B|^2/4+a^3 U(\xi,a,a^2B_x,aB_y),\qquad
 U(\xi,0,0,0)=2J/\pi ,
```
with $`U`$ of class $`C^2`$ by the kernel expansion. One opposite row of length $`a^3 b`$ at $`\pi+a z`$ adds
```math
 a^6\{b^2/4-b h_\xi(z)/(6\pi)+o(1)\} . \tag{6}
```
Here $`h_\xi`$ is computed at the limiting matched shape. Convergence holds with two variable derivatives by the antipodal kernel expansion. The stationary equations for shape, vector mismatch and outside variables divided respectively by $`a^3,a^4,a^6`$ extend continuously with continuous variable derivatives. The first is independent of later variables at zero. The second limits to $`B/2+(0,U_4)`$ where $`U_4`$ is the derivative in the last scalar argument at zero. The final equations limit to the gradient of (6) after removing $`a^6`$.

At a strict maximum the solution $`b=h(z)/(3\pi)>0`$ has diagonal outside Hessian entries $`1/2,-b h''/(6\pi)>0`$ and zero cross term. The limiting system has triangular derivative with positive definite diagonal blocks, so the parameter implicit function theorem supplies a branch for all small positive $`a`$. The actual Hessian is positive definite since scaling each block of coordinates by the inverse square root of its indicated power makes the mixed blocks tend to zero by symmetry and the bounded scaled equations. Lemma 1 gives full positive definiteness. The leading loss is $`2a^3J/\pi>0`$. The opposite value satisfies $`q/a\to-2u(z)<0`$, so splitting that row gives all larger widths with only proportions free locally.

Since $`n+1\le k`$, this proves existence in H1. Conversely if no eligible spline has such a maximum, a sequence violating H1 with widths at least $`k+1`$ would have no opposite row by Lemmas 7 and 8. There are at most $`k-1`$ core rays and one finite ray, all with positive $`q`$ and hence unrepeated. This contradicts the widths. The sequence argument permits arbitrary varying widths. In the existence direction the same merged branch works for all splits, although the neighbourhood of minimality may depend on the proportions. $`\square`$

## Lemma 10. The three-teacher equations

H2 holds, and a double root of the cubic is not a spline minimum.

**Proof.** By Lemma 6 the only nonexact possibility beyond the centroid is two knots. Translate and dilate to put them at $`0,1`$. The middle teacher is at $`\tau`$. Such changes multiply the energy and $`h`$ by positive factors in the corresponding coordinates. The moments of $`(x-\tau)_+`$ on the unit interval are $`w^2/2`$ and $`\tau w^2/2+w^3/3`$. Multiplication by the inverse Gram matrix with rows $`(4,-6),(-6,12)`$ gives fitted intercept $`-w^2\tau`$ and slope $`w^2(1+2\tau)`$. Matching the two outer lines therefore gives
```math
 e_1=-u(0)=\tau w^2,\quad e_2=-u(1)=w\tau^2,\quad
 x_1=-e_1/P,\quad x_3=1+e_2/R,\qquad
 s_1=P+w^2(1+2\tau),\quad s_2=R+\tau^2(1+2w).
```
Thus $`t=\tau(1+A)/(1+\tau A+wB)`$, equivalent to $`g=0`$, and conversely these formulae construct the critical spline.

In endpoint values of the varying line the diagonal entries in (4) are $`1/3-e_i/s_i`$ and the off-diagonal is $`1/6`$. Write $`U_1=1+(1+2\tau)A,U_2=1+(1+2w)B`$. The diagonals simplify to $`(1+wA)/(3U_1),(1+\tau B)/(3U_2)`$. Consequently
```math
 36 U_1U_2\det J''=4(1+wA)(1+\tau B)-U_1U_2
 =3[1+(w-\tau)d-AB].
```
Differentiating $`\tau(1+A)-t(1+\tau A+wB)`$ and substituting the root relation gives $`(1+\tau A+wB)g'=1+(w-\tau)d-AB`$ at a root.

The left affine error starts at $`-e_1`$ with slope $`w^2(1+2\tau)`$ and the right ends at $`-e_2`$ with slope $`-\tau^2(1+2w)`$. Thus the crossings are $`z_-=\tau/(1+2\tau)`$ and $`z_+=1-w/(1+2w)`$. At both knots $`h'=3(L_0-R_0)=3\tau^2w^2d`$. Integrating $`-12u`$ over the two end triangles adds $`6e_1z_-`$ on the left and subtracts $`6e_2(1-z_+)`$ on the right. Dividing by $`3\tau^2w^2`$ gives $`d+2/(1+2\tau)`$ and $`d-2/(1+2w)`$. Strict decrease between the crossings proves H2.

For the type of a multiple root, return to full scaled span $`H=x_3-x_1`$ and let the two knots be $`x_2-\lambda\tau,x_2+\lambda w`$. Allow the inner line to vary independently of the endpoints, with the two exterior student lines fixed. The resulting half integrated squared error has a positive definite line block. For a fixed line its endpoint derivatives are differences of adjacent half squared errors. At continuity both endpoint second derivatives are $`s_i e_i\lambda>0`$ and the cross derivative is zero, by the slope jumps. Thus eliminating endpoints recovers the continuous problem by local minimization. Eliminating the line by projection instead preserves the same local minimum test, since in either case the full function is bounded below locally by its minimized value with equality at the candidate.

Put $`d_1=tH/\lambda-\tau,d_2=(1-t)H/\lambda-w`$. After projection the exterior error magnitudes less the inner ones in gap units are
```math
 U=P d_1-e_1,\qquad V=R d_2-e_2 .
```
Factoring the differences of squares, the derivatives in $`\lambda,\tau`$ are a common positive factor times
```math
 -\tau c_1 U-w c_2 V,\qquad \lambda(-c_1 U+c_2 V), \tag{7}
```
where $`c_i`$ are the positive sums of the two error magnitudes in gap units. Both $`U,V`$ decrease strictly in $`\lambda`$. Thus the first equation eliminates $`\lambda`$ with positive curvature at a root, where $`\lambda=H/(1+\tau A+wB)`$. Along this equation $`V=-\tau c_1 U/(w c_2)`$. The second expression in (7), giving the derivative in $`\tau`$, is therefore a positive smooth multiple of
```math
 -(1-t)U/P+t V/R=g(\tau).
```
A double root gives no minimum and a triple root gives a strict one since the cubic leading coefficient is $`(1-t)/P+t/R>0`$. $`\square`$

## Lemma 11. The first angular correction

With two core rays and one opposite ray, set
```math
 l=a(x_2-\lambda\tau),\quad r=l+\epsilon,\quad
 \epsilon=a\lambda,\qquad \theta=\pi+l+\epsilon z,\qquad m_{\rm opp}=a^3 b .
```
Near a limiting cubic root with an interior opposite point, stationarity implies
```math
 0=g(\tau)+\epsilon C_0 d\left(\frac{1-t}{P}+\frac{t}{R}\right)+O(\epsilon^2),
 \qquad C_0=\frac{\tau^2w^2}{2\pi}. \tag{8}
```
At a strict maximum of $`h`$, after local minimization in the other variables the first derivative in $`\tau`$ is a positive factor times the right side of (8) with an additional $`O(\epsilon|g|)`$ error. The error terms may be differentiated as specified below.

**Proof.** Use the frame at $`l`$. With $`d_i`$ as in Lemma 10 the two exterior teacher tails have widths $`\epsilon d_i`$. In the exterior equation of Lemma 4, $`M_{yy}=1-2\epsilon/\pi+O(\epsilon^3)`$ and $`M_{xy}=O(\epsilon^2)`$. Integrating the tails gives vertical moment $`\epsilon^2(Rd_2^2-Pd_1^2)/2+O(\epsilon^4)`$ and horizontal moment $`O(\epsilon^3)`$. The opposite feature on the exterior, in local angle $`s\in[\epsilon,\pi]`$, is $`\sin(s-\epsilon z)`$. Its vertical moment is $`O(\epsilon)`$ before multiplication by length. Consequently
```math
 (D_0)_y=\frac{\epsilon^2}{\pi}(Rd_2^2-Pd_1^2)(1+\epsilon/\pi)+O(\epsilon^4),
 \qquad (D_0)_x=O(\epsilon^3). \tag{9}
```
The exterior values at $`l+\pi,r`$ are $`2P\sin(\epsilon d_1)+(D_0)_y+O(\epsilon^4)`$ and $`2R\sin(\epsilon d_2)-D_0\cdot v(r)+O(\epsilon^4)`$. The inner residual divided by $`2\epsilon`$ is the negative of the fitted unit-gap error of Lemma 10 up to $`O(\epsilon^2)`$ uniformly. Indeed the outer teachers give sinusoids, the middle absolute sine divided by $`\epsilon`$ differs from $`|x-\tau|`$ by $`O(\epsilon^2)`$, and the scaled projection basis differs from $`1,x`$ by that order. The opposite contribution after division is $`O(a^3)`$. Thus the two exterior minus interior differences divided by $`2\epsilon`$ are
```math
 \widehat U=U-\epsilon W+O(\epsilon^2),\qquad
 \widehat V=V+\epsilon W+O(\epsilon^2),\qquad
 W=(Pd_1^2-Rd_2^2)/(2\pi). \tag{10}
```
Continuity makes both zero, so $`W=C_0d+O(\epsilon)`$. Taking the combination in Lemma 10 proves (8).

For the minimum assertion we justify the elimination independently of continuity. Use the independent intervals of PROOF_LENGTHS.md §4, with the opposite row retained. For arbitrary vectors $`C,D_0`$ define
```math
 4\pi\Phi=\pi|D_0|^2/2+\int_l^r q_I^2+\int_r^{l+\pi}q_E^2,\qquad
 q_I=\sum p_j|\sin(s-ax_j)|-a^3 b|\sin(s-\theta)|-C\cdot v(s),
 \quad q_E=2G-D_0\cdot v .
```
For actual core vectors $`C`$ is right minus left and $`D_0`$ fixes their sum. This is an invertible affine change at fixed opposite row. For fixed coefficients and fixed physical opposite row the endpoint derivatives of $`4\pi\Phi`$ are differences of adjacent squares. At continuity the endpoint block is diagonal with entries $`4r_i q(t_i)>0`$ by the downward jumps $`-2r_i`$. Locally minimizing in endpoints therefore recovers actual loss. Conversely a stationary pair of endpoints with both adjacent values positive gives continuity, hence the reconstructed vectors lie along the prescribed lines by subtracting the expressions for $`q`$. Their orientations and positive lengths follow from the limiting jumps. More explicitly, on the left the derivative of $`q_I`$ less that of $`q_E`$ at the matching lifts is minus twice the reconstructed left vector projected on $`e(l)`$, and likewise on the right with the pieces exchanged. The scaled residuals converge piecewise with their slopes at the endpoints to the fitted and exterior pieces, so these projections tend to $`s_i>0`$ at the root.

Minimizing instead in $`C,D_0`$ gives a positive definite quadratic block and the two projections already used. Call the minimized value $`\Psi`$. The equivalence of the two local minimum tests follows as in Lemma 10. At fixed physical opposite row the endpoint derivatives are unchanged by this minimization. Hence (7) holds with hats and with $`c_i`$ now the sums of the adjacent $`q`$ values divided by $`2\epsilon`$, up to a common positive factor of order $`a^3`$. This also holds after stationary elimination of $`b,z`$, since their derivatives then vanish.

Here are the regularity and scale details of that elimination. The inner Gram matrix in the variable $`x=(s-l)/\epsilon`$ for $`\cos(\epsilon x),\sin(\epsilon x)/\epsilon`$ is nonsingular through zero. The exterior matrix $`I_2+M_E`$ is uniformly invertible. After projection the terms involving $`b`$ are quadratic. Their linear coefficient is $`O(a^6)`$ since inner height, test height and width are $`O(a)`$, and the same bounds hold on the exterior teacher tails. The exterior correction pairs (9) with an opposite test having vertical moment $`O(a)`$ and bounded horizontal moment. The quadratic coefficient divided by $`a^6`$ tends to $`1/4`$ since the inner contribution vanishes and the minimized exterior numerator for the limiting test $`H(s)=\sin s`$ is
```math
 4\int_0^\pi H^2-(4/\pi)\left|\int_0^\pi Hv\right|^2=\pi .
```
These expansions have two continuous variable derivatives after rescaling. Indeed on the tails one substitutes the distance divided by $`\epsilon`$, and in the inner projection all integrals of one absolute sine split smoothly at its interior corner. For the product of two absolute sines the change from using the same sign on both factors is an integral between the corners. Substitution $`x=\tau+(z-\tau)y`$ gives $`|z-\tau|^3`$ times a smooth factor after the two sine factors are divided by $`\epsilon`$. This is $`C^2`$ through coincidence. Endpoint values involve only single-corner projections, so (10) holds with bounded first derivatives of the scaled remainders.

At the limiting root the linear coefficient divided by $`a^6`$ tends to $`-\lambda^3 h(z)/(6\pi)`$ with $`h`$ in unit-gap coordinates. To see this, set $`b=0`$ at the root and its limiting $`\lambda`$. The endpoint mismatches are $`O(a^2)`$ by (10), and the reconstructed vector projections tend to $`s_i`$ as above. Thus their directions differ from the endpoints by $`O(a^2)`$. With these vectors fixed, the true absolute-sine expression differs from the independent one only in strips of width $`O(a^2)`$ by $`O(a^2)`$ there. Differentiating in physical opposite length with the core fixed pairs this error against a bounded test, costing $`O(a^4)`$. The coefficient derivatives from changing $`D_0`$ vanish by minimization. The true correlation has the cubic limit of (6), proving the claim.

Thus the $`b,z`$ equations divided by $`a^6`$ at a strict maximum have a positive definite limiting derivative as in Lemma 9. They eliminate these variables with bounded first derivatives near the root. The remaining $`\lambda`$ equation divided by $`a^3`$ has positive derivative at the limiting root by (7), so eliminates $`\lambda`$ with positive curvature. Along it $`\widehat V=-\tau c_1\widehat U/(w c_2)`$. The remaining derivative is a positive factor times
```math
 -(1-t)\widehat U/P+t\widehat V/R
 =g+\epsilon W((1-t)/P+t/R)+O(\epsilon^2). \tag{11}
```
The relation and (10) give $`U,V=O(|g|+a)`$, with derivatives $`O(|g'|+|g|+a)`$ by solving the two linear combinations with smooth bounded weights and determinant bounded away from zero. Therefore replacing $`W`$ by $`C_0d`$ costs $`O(a|g|+a^2)`$ in (11), with derivative $`O(a|g'|+a|g|+a^2)`$. This proves the claimed control. $`\square`$

## Lemma 12. The symmetric triple and H3

For the symmetric triple the threshold is $`\rho_*`$, with equality on the global side.

**Proof.** Divide all lengths by $`\rho`$, which rescales the loss under an invertible linear change of student variables. Then $`P=R=1/\rho,t=1/2,H=2`$ and
```math
 g=(\tau-1/2)(1-\rho\tau w).
```
Below four the central root has positive derivative and $`d=0`$, so Lemma 9 applies. At four this root still has a strict maximum of $`h`$. Write $`\delta=\tau-1/2`$. Then $`g=4\delta^3,d=-8\delta,C_0(1/2)=1/(32\pi)`$ and the limiting gap length is one. The eliminated length is $`1+O(|\delta|+a)`$ by (10), (11) and the length equation. Hence the derivative up to a positive factor is
```math
 4\delta^3-a\delta/\pi+O(a\delta^2+a^2).
```
By Lemma 11, substituting $`\delta=\sqrt a\,v`$ and dividing by $`a^{3/2}`$ gives convergence with one derivative on bounded intervals to $`4v^3-v/\pi`$. Its outer roots have strictly positive derivative. Thus two strict minima occur at
```math
 \tau=\tfrac12\pm\sqrt{a/(4\pi)}+o(\sqrt a).
```
The eliminated blocks are positive definite, so the positive curvature in the final variable gives positive definiteness of the full independent Hessian by completing squares, and hence of the actual planar Hessian by endpoint elimination. Lemma 1 extends this to all dimensions and permits splitting because $`q<0`$ at the opposite row. The loss is positive by the nonexact limiting spline.

Above four the central root has negative derivative. The two asymmetric roots satisfy $`\tau w=1/\rho`$ and have positive derivatives. For the smaller one put $`v_0=w-\tau=\sqrt{1-4/\rho}`$. Then $`A=w/\tau,B=\tau/w,d=\rho v_0`$, and the active maximum test reduces to
```math
 \frac{4v_0}{1-v_0^2}<\frac2{2+v_0}
 \quad\Longleftrightarrow\quad 3v_0^2+4v_0-1<0 .
```
The endpoint $`v_0=(\sqrt7-2)/3`$ gives $`\rho_*`$. Reflection gives the other root. Lemma 9 therefore covers $`4<\rho<\rho_*`$. Above the threshold Lemma 8 excludes all opposite rays because the strict failure leaves no stationary point with $`u\ge0`$. The centroid has $`u<0`$ inside the teacher hull. The width count of H1 applies.

At equality the only remaining candidate up to reflection is $`z_+=1-w/(1+2w)`$ at the smaller root $`\tau_0`$. By Lemma 8 there is just one opposite direction after merging, regardless of its original multiplicity. For the actual residual let $`C_{\mathcal R}`$ be twice its correlation with a variable unit feature. For $`s=l+\epsilon z`$,
```math
 C_{\mathcal R}'(\pi+s)=-D_0\cdot v(s)-(2/\pi)\int_s^r q(t)\cos(t-s)\,dt .
```
Indeed $`C_{\mathcal R}'(t)=2F(t)\cdot v(t)`$ and $`F(r)=0`$. Stationarity requires this derivative to vanish at the opposite row. The minimum over a fixed small neighbourhood of the crossing, after multiplication by $`\pi/(\epsilon^2\tau^2w^2)`$, is
```math
 d-\frac{2}{1+2w}+\frac{\epsilon}{\pi}d(1+\tau A+wB)+O(\epsilon^2). \tag{12}
```
To verify this, (10) at continuity gives $`Pd_1=e_1+\epsilon C_0d+O(\epsilon^2)`$ and $`Rd_2=e_2-\epsilon C_0d+O(\epsilon^2)`$. Squaring yields
```math
 Pd_1^2-Rd_2^2=\tau^2w^2d\{1+\epsilon(\tau A+wB)/\pi\}+O(\epsilon^2).
```
In (9) the horizontal component contributes only $`O(\epsilon^4)`$ before normalization. The integral term after normalization equals $`4\int_z^1 u(x)\,dx/(\tau^2 w^2)+O(\epsilon^2)`$ uniformly, using the unit-gap fitted error at the current $`\tau`$. The main term is minimized at the current right crossing and equals $`-2/(1+2w)`$ there. Uniform error controls the minimum even if its location moves. This proves (12).

By (8),
```math
 \tau-\tau_0=-\epsilon\,\rho_* C_0(\tau_0)d(\tau_0)/g'(\tau_0)+O(\epsilon^2).
```
The leading coefficient is negative. The derivative of $`d-2/(1+2w)`$ is $`-2\rho_*-4/(1+2w)^2<0`$. Thus the shift raises the minimum by a strictly positive multiple of $`\epsilon`$, and the explicit correction in (12) also raises it. So no opposite ray near this crossing is stationary, which excludes the remaining candidate. This argument also excludes a repeated ray with zero $`q`$. With at most two unrepeated core rays and one unrepeated finite ray, widths at least four are excluded along every positive-loss sequence. $`\square`$

## Lemma 13. A finite-angle minimum and H4

A positive definite critical spline with a nondegenerate local maximum on $`0<g<\pi`$ of
```math
 M_f(g)=c(g)/\sqrt{D_f(g)},\qquad
 D_f=1-K(g)^2-K'(g)^2
```
gives a strict positive-loss minimum with one additional finite ray.

**Proof.** Use Lemma 9's core coordinates. At a fixed limiting matched shape put $`H_\xi=\sum p_j x_j^2-\sum s_i y_i^2`$. Taylor expansion in the core angle, expressing the mass and first moment differences by the two components of $`a^2 B`$, gives
```math
 a^{-2}C_*(g)=p(g)\cdot B+\tfrac12 (K+K'')(g)H_\xi+o(1),
 \qquad p(g)=(K(g),-K'(g)).
```
This holds with two variable derivatives locally since the finite angle stays away from both ends. A ray of length $`a^2 b`$ adds $`a^4 b^2/4-a^2 b C_*(g)/2`$. At fixed shape the order-four polynomial in $`B`$ from the core alone is $`|B|^2/4+B_y U_4`$, up to constants, by Lemma 9. At the critical shape its minimizer is $`(0,(R_0-L_0)/\pi)`$. Indeed the core-only equations in Lemma 9 give a stationary branch, and the exterior equation of Lemma 4 gives exactly this limit. Hence (5) gives the coefficient at the minimizing $`B`$. Completing the square in $`B`$ shifts its minimizer by $`b p(g)`$ and leaves, up to constants,
```math
 b^2D_f/4-b c/2 .
```
Here $`\pi^2 D_f=N=\pi^2-(\pi-g)^2-\sin^2g-2(\pi-g)\sin g\cos g`$ is positive because $`N(0)=0`$ and $`N'=4(\pi-g)\sin^2 g`$. Eliminating $`b=c/D_f>0`$ gives $`-M_f^2/4`$. Thus at the indicated maximum the whole order-four block is positive definite. The shape equation has order three and the remaining equations order four, with a triangular limiting derivative and positive definite diagonal blocks as in Lemma 9. This gives a strict minimum in every dimension.

For the smaller asymmetric root in Lemma 12 the ratio $`L_0/R_0=A/B=w^2/\tau^2`$ tends to infinity as $`\rho\to\infty`$. After multiplication by $`\pi/L_0`$ the function $`M_f`$ tends locally with two derivatives to $`g\sin g/\sqrt N`$. Differentiating and using $`N'`$ gives
```math
 N^{3/2}(g\sin g/\sqrt N)'=(g^2-\sin^2g)\{\sin g+(2\pi-g)\cos g\}.
```
The bracket decreases from $`2\pi`$ to $`-\pi`$ with derivative $`-(2\pi-g)\sin g<0`$. Its simple zero gives a nondegenerate maximum continuing to sufficiently large fixed $`\rho`$. The two core rays and the finite ray give a width-three spurious minimum, proving H4. $`\square`$

## Lemma 14. The double root and H5

For both data in H5 every nonexact spline minimum satisfies the regularity conditions and gives no maximum of $`h`$. The first data admit spurious minima at every width $`m\ge3`$. For the second the double root is eligible and gives a strict maximum of $`h`$, but every local minimum at every width $`m\ge4`$ is global.

**Proof.** For the first data substitution gives
```math
 g(\tau)=\left((1-t)/P+t/R\right)(\tau-1/5)^2(\tau-21/25).
```
At $`21/25`$ the derivative is positive and $`d=-159/10`$ fails the crossing test strictly. The centroid has no common zero of $`h',u`$ by Lemma 7 and its strict negative error inside the teacher hull. These are all the nonexact minima, since the double root is excluded by Lemma 10. Neither gives a maximum of $`h`$.

At $`\tau_0=1/5`$ one has $`A=3/2,B=19/21,d=25/42`$, strictly between the two bounds in H2. Thus Lemma 11 applies. Write $`\lambda_0=H/(1+\tau_0 A+wB)`$ at this root. Substitution $`\tau=\tau_0+\sqrt a\,v`$ in (11) and division by $`a`$ gives convergence with one derivative on bounded intervals to
```math
 \tfrac12g''(\tau_0)v^2+
 \lambda_0 C_0(\tau_0)d(\tau_0)((1-t)/P+t/R).
```
The quadratic coefficient is negative and the constant is positive. The negative zero is simple with positive derivative. The resulting minimum has positive definite planar Hessian by the two eliminations of Lemma 11, positive loss by its limiting spline and strictly negative $`q`$ at the opposite ray. Lemma 1 gives a strict width-three minimum in every dimension and a minimum at each larger width by splitting.

For the second data
```math
 g(\tau)=\tfrac{175}{31}(\tau-1/5)^2(\tau-27/35).
```
At $`27/35`$ one has $`d=-780/49`$ and the crossing test fails strictly. As before, the centroid and this root are all the nonexact minima. At $`1/5`$ one has $`A=3/4,B=29/27,d=-35/108`$, strictly between the two bounds in H2. Consider a sequence of positive-loss minima at widths at least four. By Lemmas 6 and 8 it has an opposite ray, since the core rays and a finite ray are unrepeated. The ray can only occur at the double root, and it is unique after merging. Near this root $`g\le0`$, while the second term in (8) is at most $`-c\epsilon`$ with $`c>0`$. Thus (8) fails for small $`a`$. This proves H5. $`\square`$

