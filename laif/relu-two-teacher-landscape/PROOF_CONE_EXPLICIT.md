# Explicit bounds for three symmetric ReLU teachers

## Theorem

Let $`D\ge2`$ and let $`X`$ in $`\mathbb R^D`$ have a rotationally invariant distribution with $`0<\mathbb E|X|^2<\infty`$.
In a fixed orthonormal plane write $`e(t)=(\cos t,\sin t)`$ and $`v(t)=e'(t)`$. Angles are in radians.
For $`a,\rho>0`$ let the teacher pairs of lengths and angles be
$`\mathcal T=\{(1,-a),(\rho,0),(1,a)\}`$.
With $`\sigma(u)=u_+`$, set
```math
 f^*(X)=\sum_{(p,b)\in\mathcal T}p\sigma(e(b)\cdot X),\qquad
 f_W(X)=\sum_{i=1}^m\sigma(w_i\cdot X),\qquad
 \mathcal L(W)=\tfrac12\mathbb E(f^*(X)-f_W(X))^2 .
```
All output weights are one. Local minimality is in $`(\mathbb R^D)^m`$ with no constraints on the rows.

For every integer $`m\ge3`$ a local minimum of positive loss exists in each of the following ranges.

| Angle | Middle mass |
|---|---|
| $`0<a\le .01`$ | $`.1\le\rho\le4.16`$ |
| $`0<a\le .001`$ | $`.1\le\rho\le4.19`$ |
| $`0<a\le .00001`$ | $`.1\le\rho\le4.194`$ |

For every integer $`m\ge4`$ every local minimum is global when
```math
 0<a\le .00002,\qquad 4.195\le\rho\le4.8 .
```
At every width considered the global loss is zero, by copying the three teachers and splitting any row into positive multiples with the same sum.

## Existence

### Identities at a fixed angle

Normalize $`\mathbb E|X|^2=D`$. This multiplies the loss by a positive constant since its integrand is homogeneous of degree two. The same angular integration permits standard Gaussian input.
By [PROOF_CONE.md, Lemma 1](PROOF_CONE.md#lemma-1-reduction-and-curvature), every local minimum lies in the teacher plane and at positive loss has no zero row.
For planar nonzero rows $`w_i=s_i e(t_i)`$ write
```math
\begin{aligned}
 T_*&=\sum_{\mathcal T}p e(b),\qquad D_0=T_*-\sum_i w_i,\\
 q(t)&=\sum_{\mathcal T}p|\sin(t-b)|-\sum_i s_i|\sin(t-t_i)|,\\
 F(t)&=\mathbb E[(f^*-f_W)X1_{\{e(t)\cdot X>0\}}].
\end{aligned}
```
The identities of [PROOF_CONE.md, Lemma 1](PROOF_CONE.md#lemma-1-reduction-and-curvature) are
```math
 2(f^*-f_W)(v(t))=q(t)+D_0\cdot v(t),\qquad
 4\pi\mathcal L=\pi|D_0|^2/2+\int_l^{l+\pi}q^2,
 \qquad \pi F'=qv,\qquad F(t)+F(t+\pi)=D_0/2 .
```
At stationarity $`F(t_i)=0`$. Taking the radial component equates the sums of length times $`K(g)`$ for teachers and students, where $`g\in[0,\pi]`$ is angular distance from $`t_i`$ and twice the unit feature inner product is
```math
 K(g)=\frac{\sin g+(\pi-g)\cos g}{\pi}.
```
Throughout, $`3.14<\pi<22/7`$.

### Projection on a short interval

On an interval of length $`0<h<\pi`$ with equal endpoint forces, $`q`$ is orthogonal to the span of cosine and sine. Each corner therefore contributes its signed weight times the residual of its absolute sine after orthogonal projection off this span. Terms without interior corners are sinusoids and disappear.

Take $`0<h\le .41`$, write the interval as $`[0,h]`$ and set $`x=t/h`$. For a unit corner at $`b=h\xi`$, $`0\le\xi\le1`$, write $`R_\xi(x)`$ for the residual divided by $`2h`$, suppressing $`h`$. Put $`w=1-\xi`$. The corresponding affine projection residual of $`(x-\xi)_+`$ is
```math
 P_\xi(x)=\xi w^2-w^2(1+2\xi)x+(x-\xi)_+ .
```
Direct integration gives zero moments against $`1,x`$. The values at $`0,\xi,1`$ are $`\xi w^2,-2\xi^2w^2,w\xi^2`$, so $`\|P_\xi\|_\infty\le4/27`$.

For the exact projection use the Gram inversion in [PROOF_CONE.md, Lemma 4](PROOF_CONE.md#lemma-4-localization-at-a-variable-scale).
Subtract the continuation from the right, leaving $`2\sin(b-t)1_{t<b}`$ with moments $`b\sin b,\sin b-b\cos b`$. The Gram matrix is
```math
 \frac12\begin{pmatrix}h+\sin h\cos h&\sin^2 h\\ \sin^2 h&h-\sin h\cos h\end{pmatrix}.
```
Subtracting the fitted cosine coefficient at zero and dividing by $`2h`$ gives, with $`\operatorname{sinc}(t)=\sin(t)/t`$ extended by one,
```math
 R_\xi(0)=\frac{h(h-b)\sin b-b\sin h\sin(h-b)}{h(h^2-\sin^2 h)}
 =\xi w\,\frac{\operatorname{sinc}(\xi h)-\operatorname{sinc}(h)\operatorname{sinc}(wh)}
 {1-\operatorname{sinc}^2(h)} .
```
For independent uniforms $`U,V`$ on $`[-1,1]`$ put $`f(s,t)=\cos(h(s-wt))`$.
The numerator of the last fraction is $`\mathbb E[f(U,U)-f(U,V)]`$. Symmetrizing gives
```math
 \frac{wh^2}{2}\mathbb E\int_U^V\int_U^V\cos(h(s-wt))\,ds\,dt .
```
The expected area of the square is $`2/3`$. For the integrand $`(s-wt)^2`$ the expected integral is
```math
 (1+w^2)\mathbb E[(V-U)(V^3-U^3)]/3-w\mathbb E[(V^2-U^2)^2]/2
 =2(1+w^2)/15-4w/45 .
```
Thus the numerator lies between $`wh^2/3`$ times $`1-h^2(1/10-w/15+w^2/10)`$ and $`wh^2/3`$. The denominator is the numerator for $`w=1`$. The quadratic coefficient is at most $`2/15`$ and $`(2/15)/(1-2(.41)^2/15)<.137`$. Hence
```math
 R_\xi(0)=\xi w^2(1+\theta),\qquad |\theta|\le .16h^2 .
```
Reflection gives the other endpoint. At endpoint corners both residuals vanish identically.

The difference $`R_\xi-P_\xi`$ has continuous derivative since both jumps are one at an interior corner. Off it the second derivative of the difference is $`-h^2R_\xi`$. Linear interpolation, whose error for bounded second derivative is at most one eighth of its bound on the unit interval, gives for $`M_h=\|R_\xi\|_\infty`$
```math
 \|R_\xi-P_\xi\|_\infty\le h^2(.16(4/27)+M_h/8),\qquad
 M_h\le\frac{(4/27)(1+.16h^2)}{1-h^2/8}<.17 .
```
For $`h\le .021`$ this gives $`M_h<.16`$ and $`\|R_\xi-P_\xi\|_\infty\le .07h^2`$. The derivative error is at most $`(.32(4/27)+.16)h^2<.21h^2`$ by bounding its mean by the endpoint errors and its oscillation by the integral of the absolute second derivative.

We also use the convexity argument of [PROOF_CONE.md, Lemma 2](PROOF_CONE.md#lemma-2-a-uniform-bound-on-distinct-rays). On a gap of length below $`\pi`$ centred at $`c`$, divide by $`\cos(t-c)>0`$ and use $`\tan(t-c)`$ as abscissa. Sinusoids become affine and absolute sines and positive parts of sinusoids become convex. A nonzero continuous function with both sinusoidal moments zero must change sign at least twice. Otherwise a constant or an affine function through the transition in these coordinates gives a sinusoidal test with strictly positive pairing after choosing its sign. For a convex plot this implies positive endpoints with two crossings.

Pairing such a residual with any test convex in this plot gives a nonnegative integral. Subtract the sinusoid interpolating the test at the crossings. The test lies below its chord between them and above its continuation outside, and the sinusoid pairs to zero.

### Minimization in two vector variables

Take forward angles $`l=-\epsilon\tau`$, $`r=\epsilon w`$ with $`w=1-\tau`$, and a third row of length $`s`$ at $`\pi+n`$, $`n=l+\epsilon z`$. Suppose $`-a<l<0<r<a`$, $`0<z<1`$, $`s\ge0`$. Use the independent intervals of [PROOF_CONE.md, Lemma 11](PROOF_CONE.md#lemma-11-the-first-angular-correction).
For free planar vectors $`C,D_0`$ set $`I=[l,r]`$, $`E=[r,l+\pi]`$ and
```math
\begin{aligned}
 \mathcal A&=\pi|D_0|^2/2+\int_I q_I^2+\int_E q_E^2,\\
 q_I(t)&=\sum_{\mathcal T}p|\sin(t-b)|-s|\sin(t-n)|-C\cdot v(t),\\
 q_E(t)&=2(f^*(v(t))-s\sin(t-n))-D_0\cdot v(t).
\end{aligned}
```
For actual forward vectors $`C`$ is right minus left and $`D_0`$ is the mismatch. Then $`\mathcal A=4\pi\mathcal L`$ by the identities above and inactivity of the forward gates on $`E`$.

Minimize $`\mathcal A`$ in $`C,D_0`$ and call the value $`\Psi`$. The first block has a nonsingular Gram matrix and the second has the extra positive term $`\pi|D_0|^2/2`$. The solutions depend continuously on the parameters and give
```math
 \int_I q_Iv=0,\qquad \int_E q_Ev=\pi D_0/2,\qquad
 R(x)=q_I(l+\epsilon x)/(2\epsilon)=\rho R_\tau(x)-sR_z(x).
```
Indeed the outer teachers have no corner in $`I`$. Put
```math
 J=\pi^{-1}\int_I vv^T,\quad T_0=2\epsilon^{-2}\int_E f^*(v)v,\quad
 B_0=\pi D_0/\epsilon^2,\quad N=B_0-4\int_0^z R(x)v(l+\epsilon x)\,dx .
```
Writing $`\mathbf1`$ for the identity, $`\int_E vv^T=\pi(\mathbf1/2-J)`$ and $`\sin(t-n)=-e(n)\cdot v(t)`$ give
```math
 B_0=(\mathbf1-J)^{-1}\{T_0+(\pi s/\epsilon^2)(\mathbf1-2J)e(n)\}.
```

Let $`I_i,E_i`$ be the inner and exterior endpoint values divided by $`2\epsilon`$, in left and right order, using $`l+\pi`$ on the exterior. Write $`c_i=E_i+I_i`$, $`U_i=E_i-I_i`$. Then
```math
 \frac{d\Psi}{4\epsilon^2}=c_1U_1\,dl-c_2U_2\,dr+
 \tfrac12(N\cdot e(n)\,ds+sN\cdot v(n)\,dn).                 \tag{1}
```
The coefficient derivatives vanish by minimization. At fixed physical $`s,n`$ the moving endpoints give $`q_E(l+\pi)^2-q_I(l)^2`$ and $`q_I(r)^2-q_E(r)^2`$. For $`d(se(n))=e(n)\,ds+sv(n)\,dn`$ the exterior differential is $`4\int_E q_Ev\cdot d(se(n))`$. On $`I`$ the sign of $`e(n)\cdot v(t)`$ changes at $`n`$, giving $`-4\int_l^n q_Iv\cdot d(se(n))`$ by the zero moment. These differentiations follow by splitting at the corners, where the moving boundary terms cancel by continuity. At zero mass use the right derivative.

### The compact sets and rational inequalities

Put $`p=\tau w`$, $`\eta=w-\tau`$, $`B=a/\epsilon=(1+\rho p)/2+u`$, $`d_1=B-\tau`$, $`d_2=B-w`$.
Subdivide each mass band in the table into consecutive closed intervals $`[L,H]`$ of width $`.001`$ from its left endpoint. For $`\rho\in[L,H]`$ and $`0<a\le\alpha`$ use the box
```math
 |\eta|\le v_b,\qquad |u|\le b,\qquad 1-Z\le z\le Z,\qquad 0\le s\le2\rho a^3 .
```

| $`\alpha`$ | Mass band | $`v_b`$ | $`b`$ | $`Z`$ | Intervals |
|---|---|---|---|---|---|
| .01 | .1 to 3.8 | $`.01L`$ | $`.013L`$ | .71 | 3700 |
| .01 | 3.8 to 4.1 | .19 | .02 | .72 | 300 |
| .01 | 4.1 to 4.16 | .212 | .02 | .724 | 60 |
| .001 | 4.16 to 4.19 | .2145 | .02 | .725 | 30 |
| .00001 | 4.19 to 4.194 | .21515 | .005 | .7255 | 4 |

The following finite rational inequalities are given with their uses. The finite inequalities are verified by the function **certify** in [cone_explicit.py](cone_explicit.py), with one evaluation of **check_box** for each of the $`4094`$ intervals. All decimal constants in the inequalities denote rationals.

Write $`P=3.14`$, $`j=(1-v_b)/2`$, $`k=1-j`$, $`t=jk`$ and
```math
 B_-=(1+Lt)/2-b,\quad B_+=(1+H/4)/2+b,\quad
 h=\alpha/B_-,\quad m_0=2H\alpha^3,\quad d=B_+-j,\quad d_-=B_--k .
```
The first tests are
```math
 0<d_-\le d<1,\quad 0<h<.021,\quad 0<v_b<.216,\quad t>.238,\quad
 k<Z<1-k/(1+2k),\quad 1-Z\le .29 .
```
Thus $`j\le\tau,w\le k`$, $`t\le p\le1/4`$, $`B_-\le B\le B_+`$, $`d_-\le d_i\le d`$.
This proves the required strict angle order. We have $`\epsilon\le h`$ and
```math
 0\le s/\epsilon^i\le 2H\alpha^{3-i}B_+^i\qquad (0\le i\le3)
```
by $`s\le2\rho a^3`$ and $`\epsilon=a/B`$. The continuous function $`\Psi`$ attains a minimum on the box.

Define
```math
\begin{aligned}
 T&=2d^2,\quad Y=1/(1-h/P),\quad W=v_b(H/4+2b),\\
 V_0&=Th^2((1+d)^2/2+d^2/12+.1),\quad V=V_0+4m_0B_+/\alpha,\\
 E_0&=.07Hh^2+.16m_0,\quad A=d^3h^2/6+E_0+hV/(2P)+m_0,\\
 F_0&=V_0+2m_0+4(E_0+.08Hh^2),\quad G=(WY+.64H+F_0)m_0/2 .
\end{aligned}
```
Projection gives $`\|R-\rho P_\tau\|_\infty\le E_0`$. To estimate $`B_0`$ put
```math
 M=\frac{d_2^2-d_1^2}{1-\epsilon/\pi}=\frac{-\eta(\rho p+2u)}{1-\epsilon/\pi},\qquad |M|\le WY .
```
For $`t'\in I`$ we have
```math
 |B_0\cdot v(t')-M|\le V,\qquad |B_0\cdot v(n)-M|\le V_0+2m_0 .
```
Indeed the two tails in $`T_0`$ have unsigned integrated weights $`2(1-\cos(\epsilon d_i))/\epsilon^2`$ between $`d_i^2-d_i^4\epsilon^2/12`$ and $`d_i^2`$ by the cosine bounds. Reverse the left normals and use a minus sign.

In the Neumann series for $`(\mathbf1-J)^{-1}`$ the term with $`i`$ insertions of $`J`$ has weight $`\gamma^i`$, $`\gamma=\epsilon/\pi<.007`$, times an average of products of cosines. The separation of the tail normal from the first inner normal is at most $`(1+d)\epsilon`$, and each of the other $`i`$ separations is at most $`\epsilon`$. Telescoping costs at most $`\epsilon^2((1+d)^2+i)/2`$. Replacing all products by one and the weights by $`d_i^2`$ gives $`M`$. With $`C_0=(1+d)^2/2+d^2/12\le25/12`$, the error is at most
```math
 Th^2\left(\frac{C_0}{1-\gamma}+\frac{\gamma}{2(1-\gamma)^2}\right)
 \le Th^2(C_0+.1)=V_0 .
```
The mass matrix is $`(\mathbf1-J)^{-1}(\mathbf1-2J)=\mathbf1-(\mathbf1-J)^{-1}J`$. Since $`\|Je(n)\|\le\epsilon^2/\pi`$, projection of the mass term costs at most $`\pi s/\epsilon+Ys\le4m_0B_+/\alpha`$ using $`Yh<4-22/7`$. At $`n`$ only $`Ys\le2m_0`$ remains. Thus
```math
 \left|N\cdot v(n)-\left(M-4\rho\int_0^z P_\tau\right)\right|\le F_0,\qquad
 |H_s|\le G,\qquad H_s=sN\cdot v(n)/2 .
```
Here replacing the cosine in the inner integral by one costs at most $`.08Hh^2`$ before multiplication by four, since $`|P_\tau|<.16`$.

For $`t_1=l,t_2=r`$, using the upper sign on the left,
```math
 E_i=\frac{\sin(\epsilon d_i)}{\epsilon}
 \ \pm\frac{\epsilon}{2\pi}B_0\cdot v(t_i)-s\frac{\sin|t_i-n|}{\epsilon}.
```
Subtracting $`\rho P_\tau(i-1)`$ from $`d_i`$ gives $`u\pm\eta(1-\rho p)/2`$. Hence with $`D'=\eta(1-\rho p)/2+\epsilon M/(2\pi)`$,
```math
 |U_i-(u\pm D')|\le A,\qquad
 |c_i-(2\rho P_\tau(i-1)+u\pm D')|\le A .
```
The costs are $`d^3h^2/6`$ for sine, $`E_0`$ for the inner projection, $`hV/(2P)`$ for the mismatch and $`m_0`$ for the third row.

The rational tests
```math
\begin{aligned}
 C_*&=\min(d_--h(YW+V)/6-d^3h^2/6-m_0,\ Lt j-E_0)>0,\\
 Lt(1+2k)(1-k/(1+2k)-Z)/2&> E_0
\end{aligned}
```
give $`E_i,I_i\ge C_*`$ and $`R(z)<0`$. Indeed $`2\pi>6`$ and $`P_\tau(i-1)\ge tj`$. The zeros of $`P_\tau`$ are $`\tau/(1+2\tau)`$ and $`1-w/(1+2w)`$. Each allowed $`z`$ is between them at distance at least $`1-k/(1+2k)-Z`$ from both. The slope magnitudes are $`w^2(1+2\tau)`$ and $`\tau^2(1+2w)`$. Both are at least $`j^2(1+2k)\ge t(1+2k)/2`$ since $`x^2(3-2x)`$ increases on $`[0,1]`$ and $`2j\ge k`$.

### The four coordinates at a box minimum

**Mass.** At $`s=0`$ each tail in $`T_0`$ pairs negatively with $`e(n)`$, with magnitude per unit weight at least $`\sin((1-Z)\epsilon)>.27\epsilon`$. The inverse correction costs at most $`Y\epsilon^2/\pi<.01\epsilon`$ by symmetry of $`J`$. The rational tests here are $`1-Z-(1-Z)^3h^2/6>.27`$ and $`Yh/P<.01`$. The inner pairing subtracted in $`N\cdot e(n)`$ is nonnegative by the convexity argument above applied to the middle residual and $`(\sin(n-t))_+`$ on $`I`$. Thus $`N\cdot e(n)<0`$.

At $`s=2\rho a^3`$ use the test
```math
 .99P\,2LB_-^3>T(1+d+.01)+2(.16H+E_0).
```
In $`N\cdot e(n)/\epsilon`$ the mass term is at least $`.99\pi s/\epsilon^3`$ since $`Y\epsilon^2/\pi<.01`$. The tails cost at most $`T(1+d+.01)`$ by the angular separations and inverse correction. The inner term costs at most $`2(.16H+E_0)`$ by integrating $`4(z-x)`$ on $`[0,z]`$. This proves positivity. By (1) both faces admit descent, so $`0<s<2\rho a^3`$.

**Scale.** Define
```math
 D_b=v_b\max(|1-Lt|,|1-H/4|)/2+hYW/(2P),\qquad
 \beta=\frac{b+D_b+A}{4Lt^2-b-D_b-A}.
```
The denominator is positive and the rational bound is
```math
 U_b=\min(1,\beta)D_b+A+G/(2C_*)<b .
```
We have $`|D'|\le D_b`$. In $`\tau c_1,w c_2`$ the leading terms are both $`2\rho p^2`$ and the remaining absolute errors sum to at most $`b+D_b+A`$. Thus $`|\tau c_1-w c_2|/(\tau c_1+w c_2)\le\min(1,\beta)`$.
Vary $`\epsilon`$ at fixed $`\tau,z,s`$. The derivative from (1) is
```math
 -\tau c_1U_1-wc_2U_2+(z-\tau)H_s
```
in the units of (1). After division by $`\tau c_1+w c_2\ge2C_*`$ it differs from $`-u`$ by at most $`U_b`$. If $`|u|>U_b`$, changing $`\epsilon`$ in the direction of the sign of $`u`$ gives descent and decreases $`|u|`$ since $`du/d\epsilon=-a/\epsilon^2`$. Therefore $`|u|\le U_b<b`$ and this derivative vanishes.

**Asymmetry.** On $`\eta=v_b`$ we have $`p=t`$ and
```math
 D'\ge v_b(1-Ht)/2-hYv_b(Ht+2U_b)/(2P)>A+G/(2C_*),
```
where the strict inequality is the rational test. Put
```math
 X_1=c_1U_1+(1-z)H_s,\qquad X_2=c_2U_2-zH_s .
```
Stationarity in $`\epsilon`$ gives $`\tau X_1+wX_2=0`$. On the other hand
```math
 \frac{X_1}{c_1}-\frac{X_2}{c_2}
 =U_1-U_2+H_s\left(\frac{1-z}{c_1}+\frac z{c_2}\right)
 \ge2D'-2A-\frac G{2C_*}>0 .
```
All weights and both $`c_i`$ are positive. Hence $`X_1>0>X_2`$. Increasing $`\tau`$ at fixed $`\epsilon,z,s`$ changes $`l,r,n`$ each at rate $`-\epsilon`$, so (1) gives derivative $`\epsilon(X_2-X_1)<0`$ in its units. This moves $`\eta`$ inwards. Since $`|u|<b`$, the induced change of $`u`$ is feasible for every sufficiently short step. Reflection takes $`(\eta,z)`$ to $`(-\eta,1-z)`$ and excludes the opposite face.

**Position of the third row.** Put $`y=1-Z`$. The last face test is
```math
 L[4j^2(ky-(1+2k)y^2/2)-v_b t]>
 v_b[2U_bY+(Y-1)H/4]+F_0 .
```
At $`z=Z`$, zero mean and $`Z>k`$ give
```math
 -4\int_0^Z P_\tau=4(1-w)^2[wy(1-y)-y^2/2].
```
The derivative in $`w`$ has sign given by $`(1-3w)y(1-y)+y^2`$, decreasing through at most one zero. The minimum occurs at an endpoint. Subtracting the value at $`j`$ from the value at $`k`$ gives $`4v_b[y^2/2-ty(1-y)]<0`$ since $`y\le .29`$, $`t>.238`$. Also $`|\eta|p\le v_b t`$ since $`x(1-x^2)`$ increases up to $`.216`$. Thus
```math
 M\ge-\rho v_b t-v_b[2U_bY+(Y-1)H/4].
```
The bracket multiplying $`L`$ in the test is positive, so we may replace $`L`$ by $`\rho`$. The estimate with $`F_0`$ gives $`N\cdot v(n)>0`$. As $`dn/dz=\epsilon`$ and $`s>0`$, decreasing $`z`$ gives descent. Reflection excludes $`1-Z`$.

### Reconstruction and arbitrary width

At this interior minimum $`l,r,n,s`$ are free local coordinates since $`\epsilon=r-l`$, $`\tau=-l/\epsilon`$, $`z=(n-l)/\epsilon`$. By (1) and $`c_i>0`$ both $`U_i`$ vanish. Put
```math
 A_s=T_*+se(n)-D_0,\qquad u_l=(A_s-C)/2,\qquad u_r=(A_s+C)/2 .
```
Near $`l`$ the inner expression minus the exterior continued at $`t+\pi`$ equals $`2u_l\cdot v(t)`$ by substitution. Near $`r`$ the exterior minus the inner equals $`2u_r\cdot v(t)`$. Continuity gives the prescribed lines, and $`v'=-e`$ gives derivative jumps $`-2u_i\cdot e(i)`$ for $`i=l,r`$.

At $`l`$ the inner derivative differs from $`-2\rho w^2(1+2\tau)`$ by at most
```math
 2H(.21)h^2+2m_0(1+.21h^2)<.01
```
by the derivative estimate and $`|P_z'|\le1`$. The exterior derivative differs from $`2\cos(\epsilon d_1)`$ by at most
```math
 2s+|D_0|\le 2m_0+Y(Th^2/P+m_0)<.002
```
by the formula for $`B_0`$ and $`\|\mathbf1-2J\|\le1`$. Both strict bounds are rational tests. Reflection gives the estimates at $`r`$ with $`\tau,w`$ exchanged. Taking negative half jumps and using $`\cos(\epsilon d_i)\ge1-h^2/2`$ gives positive lengths at least
```math
 .98+\rho w^2(1+2\tau),\qquad .98+\rho\tau^2(1+2w)
```
respectively. The reconstructed configuration attains $`\Psi=4\pi\mathcal L`$. Every sufficiently close actual planar configuration has its four coordinates in the box and its numerator dominates the corresponding projected value. Thus we have planar local minimality. The continuous residual has $`q(n)=2\epsilon R(z)<0`$, so the loss is positive.

By [PROOF_CONE.md, Lemma 1](PROOF_CONE.md#lemma-1-reduction-and-curvature), the loss is $`C^2`$ here and the normal blocks of $`2\pi\nabla^2\mathcal L`$ are
```math
 C_{ij}=\pi-\operatorname{dist}(t_i,t_j)-\delta_{ij}q(t_i)/s_i
```
with angular distance on the circle. At the left row the deduction divided by $`\epsilon`$ is at most $`2\tau/(1+2\tau)+2E_0/.98`$, and at the right interchange $`\tau,w`$. The tests $`2k/(1+2k)<.55`$ and $`2E_0/.98<.001`$ make both less than $`.6`$. Before deduction the forward block has least eigenvalue $`\epsilon`$, so at least $`.4\epsilon`$ remains. The third diagonal exceeds $`\pi`$ and both couplings are at most $`\epsilon`$. Its Schur complement exceeds $`\pi-2\epsilon^2/(.4\epsilon)>0`$. Normal derivatives vanish at all planar configurations by reflection. Continuity and integration twice along normal segments give full local minimality.

Finally use the splitting argument of [PROOF_CONE.md, Lemma 1](PROOF_CONE.md#lemma-1-reduction-and-curvature). Split the third row in any positive proportions. Write nearby parts as $`p_i y+z_i`$ where $`y`$ is their sum, the $`p_i`$ are the proportions of their projections on the original direction, and the $`z_i`$ are perpendicular to that direction and sum to zero. At $`z_i=0`$ the first variation in these variables vanishes for every nearby merged configuration since the gates agree.

At the split the squared gate variation cancels and the remaining planar tangent and normal coefficients in the Hessian are $`-q(n)/(\pi s_i)`$ and $`-q(n)/(2\pi s_i)`$, both positive. Integration twice gives minimality for each fixed split. This proves existence for every stated width.

## Converse

Assume a local minimum of positive loss with $`m\ge4`$, $`4.195\le\rho\le4.8`$ and $`0<a\le2\cdot10^{-5}`$. The reduction above gives nonzero planar rows.
By [PROOF_CONE.md, Lemma 1](PROOF_CONE.md#lemma-1-reduction-and-curvature) the planar Hessian satisfies
```math
 2\pi\mathbb E\left(\sum_i1_{\{w_i\cdot X>0\}}h_i\cdot X\right)^2
 -2\sum_i q(t_i)(h_i\cdot v(t_i))^2/s_i\ge0 .
```
A single unit tangent gives $`q(t_i)\le\pi s_i/2`$. Opposite tangent changes in two copies exclude repetition wherever $`q>0`$. Merge equal rays, recording their multiplicities. Minimality persists since a change of a merged row can be embedded at the original proportions.

### Step 1. There is a reverse ray

Call angles in $`(-a,a)`$ central and angles $`\pi+n`$ with $`|n|<a`$ reverse. Count lines modulo $`\pi`$. One line is impossible. Its teacher value in $`q`$ is positive and its student deduction zero, so at most two rows could lie on it.

**1.1. At zero mismatch all occupied values are positive and all lines are interior.**

We use the following fixed angle conclusions of [PROOF_CONE.md, Lemma 2](PROOF_CONE.md#lemma-2-a-uniform-bound-on-distinct-rays). If $`D_0=0`$ both lifts of each line have zero force. Every consecutive gap has a convex plot and two zero moments, so it vanishes or has positive endpoints and an interior teacher line. A zero gap propagates and gives zero loss. Hence all occupied values are positive and all lines lie inside the open teacher arc modulo $`\pi`$, since on the complementary closed sector $`q\le|D_0\cdot v|`$.

**1.2. At nonzero mismatch there are at most two complementary lines, and a switch between them forces nonswitches on both outer edges.**

For $`D_0\ne0`$ an antipodal pair is impossible by the force sum. Mark a lift occupied or vacant. The forces are zero and $`D_0/2`$ respectively. Switches are changes of mark between consecutive lines, odd in number per period since marks reverse after $`\pi`$.

We detail the comparison of [PROOF_CONE.md, Lemma 2](PROOF_CONE.md#lemma-2-a-uniform-bound-on-distinct-rays) on a switching gap of length $`0<g<\pi`$. Start at the occupied lift of one end and take axes along that ray and towards the gap. This allows either sense of rotation. Write $`(d_0,p_0)`$ for $`D_0`$ in these axes, $`s=\sin g`$, $`c=\cos g`$ and $`\Delta=g^2-s^2`$. The force change gives $`\int_0^g qv=\pi D_0/2`$ in these coordinates. Subtract $`v^TM^{-1}D_0`$ with
```math
 M=\frac2\pi\int_0^g vv^T
 =\frac1\pi\begin{pmatrix}g-sc&-s^2\\-s^2&g+sc\end{pmatrix}.
```
The remainder has a convex plot and zero moments, hence nonnegative endpoints. Inversion gives
```math
 q(0)\ge A d_0+B p_0,\qquad q(g)\ge -L d_0-J_1p_0,\qquad
 (A,B,L,J_1)=\frac{\pi}{\Delta}(s^2,g-sc,gs,s-gc).
```
Here $`B>1`$ since the eigenvalues $`(g\pm s)/\pi`$ of $`M`$ are below one, and $`L>s`$ since $`\Delta<\pi g`$. Also $`J_1>|c|`$. For $`g\le\pi/2`$ use $`s-gc=\int_0^g t\sin t\,dt\ge2g^3/(3\pi)`$ and $`\Delta\le g^4/3`$ by the cubic sine bound. For $`g>\pi/2`$ use $`\Delta(J_1+c)=\pi s-c(g(\pi-g)+s^2)>0`$.

At a line between two switches suppose $`q(0)\le |p_0|`$. Choose first the side with $`p_0\ge0`$. Then $`-A d_0\ge(B-1)p_0`$ and $`d_0<0`$ since $`D_0\ne0`$. On a side with $`p_0\le0`$ the far bound exceeds $`|cp_0-sd_0|`$ directly. On a side with $`p_0>0`$ substitute the bound on $`-d_0`$ and use
```math
\begin{aligned}
 (L-s)(B-1)-A(J_1+c)&=s((\pi-g)^2-s^2)/\Delta>0,\\
 (L+s)(B-1)-A(J_1-c)&=s(\pi^2-g^2+s^2)/\Delta>0 .
\end{aligned}
```
Thus both neighbours have $`q>|D_0\cdot v|`$. In particular a negative value has strictly positive neighbours since it cannot abut a nonswitch by the convexity and moment argument.

On the closed complementary sector $`[a,\pi-a]`$ all lines satisfy $`q\le|D_0\cdot v|`$ since all teacher projections on $`v`$ have one sign. In a consecutive triple there, a nonswitch gap would vanish by its zero moments and absence of interior teachers. The strictly downward middle corner would give a negative neighbour of zero, impossible. Two switches violate the comparison at the middle line. Thus there are at most two lines in this sector. If the gap between them is switching, both adjacent gaps are nonswitching by the comparison at either end. This includes lines at the sector endpoints.

**1.3. With one switch all occupied values are positive and the occupied arc omits a teacher ray.**

For exactly one switch, cut at that gap and take the short occupied lift $`[b,c]`$. As in the first proof paragraph of [PROOF_CONE.md, Lemma 3](PROOF_CONE.md#lemma-3-the-unscaled-limit), on $`E'=[c,b+\pi]`$ all student gates at $`v(t)`$ are inactive and $`\int_{E'}qv=\pi D_0/2`$. Hence
```math
 |D_0|^2=(2/\pi)\int_{E'}q(2f^*(v)-q).
```
A vanishing inner gap would propagate through the lift and give $`q\le0`$ on $`E'`$ by convexity, a contradiction. Thus occupied values are positive and every inner gap needs an interior teacher. The lift cannot contain all teacher rays since $`f^*(v)`$ would vanish on $`E'`$.

**1.4. In the absence of a reverse ray at most three rows are possible.**

Suppose now that no reverse ray occurs. At zero mismatch only central rays remain and only the middle teacher can separate them, so at most two rows occur. At nonzero mismatch, if there are no central rays there are at most two lines and hence one switch, again with no repetitions.

Otherwise go from the last central ray to the antipode of the first. All switches of a period occur on this path, whose end marks are occupied and vacant. Zero or one intermediate line gives one switch. Two intermediate lines with equal marks also give one switch but their gap would need an interior teacher.

With different marks the outside edges are nonswitching. The pattern is occupied, occupied, vacant, vacant. If the intermediate angles are $`b_1<b_2`$, the occupied lift then extends from $`b_2-\pi\le-a`$ to $`b_1\ge a`$. This contains all teachers.

Thus the only possible cases have one switch and at most one complementary line. There are at most two central rays since each intervening gap needs a teacher. Positivity forbids repetitions, contradicting $`m\ge4`$.

### Step 2. A nonempty forward group carries all but at most $`1650a^3`$ of the length

Fix a reverse ray $`\pi+n`$. Take as forward group all rays with principal angle of magnitude at most $`.2`$. Its noncentral rays are called extensions. Write $`S`$ for the total length outside the group. Then
```math
 S\le1650a^3\le .033a^2 .                                      \tag{2}
```
In fact
```math
 K(\pi-x)=\pi^{-1}\int_0^x t\sin t\,dt
 \le x^3/(3\pi),\qquad K(\pi-x)\ge (x^3/3-x^5/30)/\pi .
```
The teacher cubic sum at the fixed ray is $`(a+n)^3+(a-n)^3+\rho|n|^3\le12.8a^3`$. Every outside ray has distance at most $`\pi-(.2-a)`$ from it, by the triangle inequality about $`\pi`$. At $`x=.19998`$ the lower bound exceeds $`.00083`$. The radial equation and $`12.8/(3(3.14)(.00083))<1650`$ give (2). If the group were empty then $`q(n)\ge2\sin a\cos n-S\ge\sin(2a)-S>\pi S/2`$, contrary to the tangent test.

### Step 3. The exterior moment determines the mismatch

For group extremes $`l,r`$ take $`I=[l,r]`$, $`E=[r,l+\pi]`$, $`J=\pi^{-1}\int_I vv^T`$. For outside rows write $`H_i(t)=(e(t_i)\cdot v(t))_+`$ and $`G=f^*(v)-\sum_{\rm out}s_iH_i`$. The exact exterior identities of [PROOF_CONE.md, Lemma 4](PROOF_CONE.md#lemma-4-localization-at-a-variable-scale) are
```math
 q|_E=QG=2G-D_0\cdot v,\qquad
 D_0=(2/\pi)(\mathbf1-J)^{-1}\int_E Gv .
```
Indeed the forward gates are inactive and $`\int_E qv=\pi(F(l+\pi)-F(r))=\pi D_0/2`$, also when $`l=r`$. Substitution gives the formula and shows that $`Q`$ is self-adjoint by symmetry of the inverse. If $`T_e`$ is the sum of teacher masses times squared distances to $`I`$, then
```math
 |D_0|\le .64T_e+3S .                                           \tag{3}
```
Each teacher outside $`I`$ contributes a sine tail with integral per unit mass $`1-\cos u\le u^2/2`$ for its distance $`u`$, and $`\int_E H_i\le2`$. Thus the bound is $`(T_e+4S)/(\pi-.4)`$ or smaller. Here and below these formulas hold also for an enlarged group of span at most $`.4`$ in $`[-.36,.36]`$ containing the original group, with the corresponding outside sum.

### Step 4. Each forward gap gives a signed endpoint estimate

On a gap of length $`h`$ between consecutive forward rays the forces agree. The projection formula gives the contribution to $`q/2`$ at an endpoint from a teacher of mass $`p'`$ at distance $`x`$ inside the gap as
```math
 p'x(1-x/h)^2(1+\theta),\qquad |\theta|\le .16h^2 .             \tag{4}
```
There is no contribution from teachers at the endpoints. Outside student corners enter with a minus sign and deduct between zero and $`.4(.17)S\le S`$ in total by the endpoint and supremum bounds. No exclusion of intervening antipodal lifts is required.

### Step 5. There is a central ray

Otherwise extensions on both sides use both complementary lines, so both endpoints of the gap across zero are extreme. Here $`T_e=0`$ and $`q/2\le1.5S`$ at each by the exterior formula. At the nearer endpoint the middle teacher gives at least $`(1-.16(.4)^2)\rho a/4>.24\rho a`$ by (4), exceeding $`2.5S`$.

If all extensions are on one side reflect to the right and put $`g=l\ge a`$. Now $`T_e=(2+\rho)g^2+2a^2\le8.8g^2`$, so $`|D_0|\le(.64(8.8)+.099)g^2<5.8g^2`$. Horizontal balance gives forward length at least $`\rho+2\cos a-5.8(.2)^2-S>5`$. Vertical balance then gives $`|D_0|\ge5\sin g-S>5.8g^2`$, using $`g\le .2`$, $`\sin g\ge g-g^3/6`$ and $`S\le .033g^2`$. This is impossible.

### Step 6. The compensated equation bounds an exterior pairing

Let $`\delta`$ be the greatest distance of a teacher from its nearest forward ray. We have $`\delta\le2a`$ and $`T_e\le6.8\delta^2`$. Write $`H=(\sin(t-n))_+`$ for the fixed reverse gate at $`v(t)`$. Then
```math
 2\sum_{\rm out}s_i\int_E H_i QH
 =2\int_E f^*(v)QH+\int_I q|\sin(t-n)|
 \le 6.8\delta^2\left(\sup_{\rm tails}|QH|+.136\right),
```
taking the supremum to be zero for empty tails.

For the identity use the compensated variation of [PROOF_CONE.md, Lemma 4, equation (2)](PROOF_CONE.md#lemma-4-localization-at-a-variable-scale). Increase the fixed reverse length at unit speed and change one forward vector by the opposite vector increment, fixing $`D_0`$. Its inner variation is sinusoidal on each forward gap and pairs to zero. The reverse row contributes $`-|\sin(t-n)|`$ there. On $`E`$ the total variation of $`q`$ is $`-2H`$ by inactivity and fixed mismatch. The differentiated integral of $`q^2`$ has cancelling boundary terms by continuity and periodicity. Stationarity gives $`2\int_E qH+\int_I q|\sin(t-n)|=0`$. Substitute $`QG`$ and use self-adjointness.

On each gap the outside corners contribute nonpositively to the inner pairing by the convexity test for absolute sines.

For a teacher move the orthogonal projection residual operator to the test. Its residual has supremum at most $`2(.4)(.17)=.136`$, also when the test is sinusoidal. Subtract the sinusoidal continuation from the longer side of the teacher corner. The remainder on the shorter side of width $`b`$ has area $`2(1-\cos b)\le b^2\le\delta^2`$ since the endpoints are consecutive. Sum over teachers and use the tail area estimate of Step 3. This proves the bound, also for the enlarged groups of Step 3 with $`\delta`$ recomputed.

### Step 7. The reverse test after applying $`Q`$ is close to sine

For the original group,
```math
 |QH-\sin t|<.015\quad(t\in E),\qquad |QH|<.016\quad\text{on the teacher tails}.
```
Indeed $`\|Q\|_{\infty\to\infty}\le2+2/(1-.4/\pi)<5`$ by the exterior formula and $`|E|\le\pi`$. Replacing $`H`$ by $`\sin(t-n)`$ costs at most $`2a`$ before applying $`Q`$ since $`r\ge-a`$, $`l\le a`$. On a sinusoid $`c\cdot v`$ the output coefficient is $`(\mathbf1-J)^{-1}c`$, by $`\int_E vv^T=\pi(\mathbf1/2-J)`$. Thus for $`c=-e(n)`$ the change has norm at most $`\int_I|t-n|\,dt/(\pi-.4)`$. Replacing $`\sin(t-n)`$ by $`\sin t`$ costs another $`a`$. The total is bounded by
```math
 11a+(.04+.4a)/(\pi-.4)<.015
```
since $`\int_{-.2}^{.2}|t|\,dt=.04`$. Tail angles lie within $`a`$ of zero or $`\pi`$ since there is a central ray.

More generally if $`|QH-\sin t|\le b`$ with $`b\le .025`$, the negative part of $`H_i QH`$ has integral at most $`b^2/.99+2a`$. On $`[0,\pi]`$ only distances below $`.03`$ from the ends can contribute. There $`\sin t`$ is at least $`.99`$ times the distance, so the two triangles have total area $`b^2/.99`$. Outside this interval the excess length is at most $`2a`$ and $`|QH|\le a+b<1`$ there.

### Step 8. The total outside length satisfies the relative estimate
```math
 S\le4000\delta^2 .                                             \tag{5}
```

For each outside angle reflect the picture if necessary so that its principal angle is $`g\in[.2,\pi]`$. Reflection sends the exterior parameter to $`\pi-t`$, preserving the pairings by the vector formula for $`Q`$. Use $`l,r`$ in that orientation.

If $`r\le .04`$, then $`[.04,.16]\subset E`$. On it $`H_i=\sin(g-t)\ge\sin(.04)>.0399`$ and $`\sin t\ge .99t`$. Step 7 gives
```math
 \int_E H_iQH\ge .0399(.12)(.099-.015)-.015^2/.99-2a>.00013 .
```
If $`g\ge .36`$, then $`[.24,.32]\subset E`$ for every $`r\le .2`$. On it $`H_i>.039`$ and $`\sin t>.237`$, giving
```math
 \int_E H_iQH\ge .039(.08)(.237-.015)-.015^2/.99-2a>.00042 .
```
If these cases cover all outside angles, Step 6 gives (5) since $`.152(6.8)/.00026<4000`$.

Otherwise fix an orientation with $`.04<r\le .2<g<.36`$. The two distinct complementary lines $`r,g`$ exhaust the allowance of Step 1 and force $`D_0\ne0`$. There are no antipodal copies. Thus $`l`$ is central and adjoining $`g`$ to the forward group leaves only reverse rays outside. Denote their length by $`S'`$ and use $`I',E',Q'`$ for the enlarged group. Its span is below $`.36002`$ and $`\delta`$ is unchanged since a central ray is closer than $`g`$ to each teacher. In Step 7 we may now use
```math
 \int_{I'}|t-n|\,dt\le(.36^2+a^2)/2+.4a,\qquad
 11a+\frac{(.36^2+a^2)/2+.4a}{\pi-.4}<.025 .
```
Thus $`|Q'H|<.026`$ on the tails. On $`[.5,1.5]\subset E'`$ each remaining gate is at least $`\sin(.5-a)>.479`$ and $`Q'H>.454`$. Every remaining pairing exceeds $`.479(.454)-.025^2/.99-2a>.18`$. Step 6 yields
```math
 S'\le (.136+.026)6.8\delta^2/.36\le3.1\delta^2 .
```
Since $`S'>0`$, $`\delta>0`$ in this case. On $`[r,g]`$ the residual has zero moments and no interior corner, hence is identically zero. At $`g`$ there is no teacher or antipodal student. The right derivative has absolute value at most $`2S'+|D_0|`$ by the enlarged exterior formula since no teacher is active immediately to the right.

The derivative jump is $`-2s_g`$, where $`s_g`$ is the entire length at $`g`$. Using (3) for the enlarged group gives
```math
 S=S'+s_g\le2S'+|D_0|/2\le3.5S'+.32(6.8)\delta^2<14\delta^2 .
```
This proves (5) in all cases.

### Step 9. The greatest nearest distance exceeds $`.04a`$

The fixed reverse row and (5) exclude $`\delta=0`$. Suppose $`0<\delta\le .04a`$. By (3) and (5),
```math
 S/\delta\le4000(.04)a\le .0032,\qquad
 |D_0|/\delta\le(.64(6.8)+12000)(.04)a<.01 .
```
Choose a teacher attaining $`\delta`$ and a nearest forward ray. On the incident side containing that teacher, an inner gap gives $`q/2\ge .24\delta-S`$ at the ray by (4), since $`\delta/h\le1/2`$ and $`(1-.16(.4)^2)/4>.24`$. An exterior side gives $`q/2\ge\sin\delta-S-|D_0|/2`$.

On the opposite side every other teacher is at least $`.96a`$ from this ray. An inner gap there can have only teachers within $`\delta`$ of its far end, hence at most one. If present, the gap has length at least $`.96a`$ and (4) gives
```math
 q/2\le 1.026(4.8)\delta^2/(.96a)\le .2052\delta .
```
An exterior side there has no teacher tail at the ray since any such teacher would be farther than $`\delta`$ from all forward rays. It gives $`q/2\le |D_0|/2`$. Both upper bounds contradict the lower bounds by continuity.

### Step 10. Some central value satisfies $`q/(2a)>.0095`$

Take a nearest ray as in Step 9. Now $`T_e\le27.2a^2`$ and $`S/a\le .033a\le6.6\cdot10^{-7}`$. In an inner gap the lower bound divided by $`a`$ exceeds $`.24(.04)-S/a>.0095`$. On the exterior the corresponding lower bound is
```math
 \sin(.04a)/a-.32(27.2)a-2.5S/a>.0095 .
```
An extreme extension has only the upper bound $`|D_0|/(2a)\le .32(27.2)a+1.5S/a<.0095`$ since the teacher gates vanish on that side. Between two extensions on the same side there is no interior corner by the complementary line count, so zero moments give zero throughout. These exhaust the extensions because there is a central ray.

### Step 11. There are at most two central rays

Write $`Q_i=q(t_i)/(2a)`$ at forward rays. A gap between central rays with a positive endpoint must contain zero strictly by (4). If there are several central rays, the one from Step 10 must therefore abut the unique such gap. Denote the endpoint angles by $`-ax,ay`$, $`0<x,y<1`$, and put
```math
 \lambda=x+y,\quad \tau=x/\lambda,\quad w=y/\lambda,\quad
 A_1=\rho xw^2,\quad A_2=\rho y\tau^2,\quad \kappa=3\cdot10^{-10}.
```
By (4), since $`.16(2a)^2<\kappa`$,
```math
 (1-\kappa)A_i-S/a\le Q_i\le(1+\kappa)A_i .
```
Now $`A_1^2/A_2=\rho y w^2\le4.8`$ and $`A_2^2/A_1=\rho x\tau^2\le4.8`$. The other endpoint thus has
```math
 Q_i\ge(1-\kappa)(.0095/(1+\kappa))^2/4.8-6.6\cdot10^{-7}>.000018 .
```
Both endpoints are positive, so neither admits another central gap.

### Step 12. An extension bounds the teacher contributions at its end of the gap

On a side with extensions take the gap of length $`h`$ from the outermost central ray to the nearest extension. Its extension endpoint is extreme or lies against a gap with zero residual by Step 10. By (3) its $`Q_i`$ is at most $`.32T_e/a+1.5S/a`$. Thus the sum of teacher contributions at that endpoint in units of $`q/(2a)`$ is at most
```math
 .32T_e/a+2.5S/a\le a(.32T_e/a^2+.0825) .                    \tag{6}
```
This includes any outside deduction from (4). If a teacher is at distance $`ad`$ from the central end, put $`b=ad/h`$. At $`b=0,1`$ there is no contribution. For $`0<b<1`$ the ratio of its extension contribution to its central contribution is at least $`.98 b/(1-b)`$, since $`h\le .20002`$ and
```math
 1-.16h^2>.993,\qquad 1+.16h^2<1.007,\qquad
 (1-.16h^2)/(1+.16h^2)>.98 .
```

### Step 13. With two central rays the outer distances satisfy two approximate equations

In this case put $`d_1=1-x,d_2=1-y`$, in units of $`a`$. We claim
```math
 |1-\lambda\tau(1+\rho w^2)|<.0081,\qquad
 |1-\lambda w(1+\rho\tau^2)|<.0081 .
```
On an unextended side $`T_e\le2a^2`$ and the exterior gives
```math
 |Q_i-d_i|\le .64a+2.5S/a+a^2/6<.00002 .
```
On an extended side $`T_e\le a^2 d_{\rm other}^2`$ and (6) is at most $`.403a`$. Only the outer teacher contributes. Since $`Q_i>.000018`$, its fraction $`b=ad_i/h`$ is strictly between zero and one, and
```math
 b/(1-b)\le .403(2\cdot10^{-5})/(.98\cdot .000018)<.457,\qquad b<.32 .
```
Thus $`Q_i\ge .45d_i-S/a`$ by $`.993(.68)^2>.45`$. Combining both types of side with Step 11 gives
```math
 4.801x\ge .45(1-x)-.00002,\qquad
 4.801y\ge .45(1-y)-.00002 .
```
Consequently $`x,y\ge .44998/5.251>.085`$. The function $`x(y/(x+y))^2`$ increases in $`y`$, and for fixed $`y`$ its only interior extremum in $`x`$ is a maximum at $`x=y`$. The smaller endpoint value for $`y=.085`$ occurs at $`x=1`$. Both $`A_i`$ are therefore at least $`4.195(.085/1.085)^2>.025`$, so $`Q_i>.024`$.

For an extended side the ratio estimate now gives $`b<.403(2\cdot10^{-5})/(.98(.024))<.00042`$. Hence
```math
 .992d_i-S/a\le Q_i\le1.007d_i
```
since $`.993(.99958)^2>.992`$. Combining with Step 11 gives $`|d_i-A_i|\le .008+2S/a+4.8\kappa<.0081`$, also valid on an unextended side by its tighter bound. Substitution proves the claim.

### Step 14. With two central rays neither side is extended

Set $`\eta=w-\tau`$, $`p=\tau w=(1-\eta^2)/4`$. Adding and subtracting the expressions in Step 13 gives
```math
 |2-\lambda(1+\rho p)|<.0162,\qquad
 \lambda|\eta|\,|1-\rho p|<.0162 .
```
Thus $`\lambda>1.9838/2.2>.9`$. If $`|\eta|\ge .46`$ then $`p\le .1971`$ and the second left side is at least $`.9(.46)(1-4.8(.1971))>.022`$. Hence $`\tau,w>.27`$ and $`p>.197`$. Both $`A_i`$ exceed $`4.195(.9)(.197)(.27)>.2`$ and each is at least $`27/73`$ times the other.

The side estimates in Step 13 and Step 11 imply
```math
 \frac{(1-\kappa)A_i-S/a-.00002}{1.007}
 \le d_i\le
 \frac{(1+\kappa)A_i+S/a+.00002}{.992}.
```
Using $`S/a+.00002<.000021`$ and $`A_i>.2`$ gives $`d_i>.195`$ and
```math
 \frac{d_i}{d_{\rm other}}\ge
 \frac{.992}{1.007}\frac{1-\kappa-.000105}{1+\kappa+.000105}\frac{27}{73}>.36 .
```
On an extended side (4) gives at the extension at least
```math
 .993\,a d_i^2(1-b)/h\ge .993(.99958)a d_i^2/.20002>4.9a d_i^2 .
```
But (6) is at most $`a(.32d_{\rm other}^2+.0825)`$ and $`(4.9-.32/.36^2)(.195)^2>.0825`$. This is a contradiction.

### Step 15. A single central ray has no left extension after reflection to a nonnegative angle

Write the angle as $`pa`$, $`0\le p<1`$. Suppose a left extension is present. Only a right tail of width at most $`a`$ can remain, so (6) bounds the sum from the leftmost and middle teachers by $`.403a`$. If $`h\ge3a`$ the leftmost teacher gives at least
```math
 .993(1+p)^2(a/h)/3>.403a
```
since $`a(1+p)/h\le2/3`$ and $`h\le .20002`$. Thus $`h<3a`$. The middle teacher gives at least $`.993\rho p^2/6`$ because $`ap/h\le p/(1+p)\le1/2`$. This includes $`p=0`$. Hence $`p^2\le6(.403)(2\cdot10^{-5})/(.993(4.195))`$ and $`p<.0035`$.

Put $`b=a(1+p)/h`$. The leftmost contribution at the extension is at least $`.993(1+p)^2(a/h)(1-b)`$, also at $`b=1`$. It follows that
```math
 1-b\le3(.403)(2\cdot10^{-5})/.993<.000025,\qquad
 h/a\le1.0035/.999975<1.005 .
```
Now the middle contribution there is at least $`.993\rho p^2(.996)/1.005`$, so $`p<.0015`$ since $`.993(4.195)(.0015)^2(.996)/1.005>.403(2\cdot10^{-5})`$.

At the central end the middle contributes at most $`1.007(4.8)(.0015)`$ and the leftmost at most $`1.007(1.0015)(.000025)^2`$. Their sum is below $`.0095`$, contradicting Step 10.

### Step 16. A single central ray is the entire forward group and satisfies $`|p|<.0001`$

Keep the reflection of Step 15. On the left exterior the two teachers give
```math
 |Q_i-1-(1+\rho)p|
 \le .32(27.2)a+2.5S/a+6.8(8)a^2/6<.0002 .
```
This uses (3), $`T_e\le27.2a^2`$, widths at most $`2a`$ and the cubic sine error. A right extension would imply $`Q_i\le1.007(1-p)`$, so $`p\le .0072/(2.007+\rho)<.002`$. Its teacher contribution at the extension is at most
```math
 a[.32((1+p)^2+\rho p^2)+.0825]<.404a
```
by (6). The central value is at least $`.9998`$, so $`b=a(1-p)/h<.404(2\cdot10^{-5})/(.98(.9998))<.00042`$. Just as in Step 14, the extension receives at least $`4.9a(1-p)^2`$, a contradiction. With neither extension, the right exterior value differs from $`1-p`$ by less than $`.0002`$ by the same exterior estimate. Thus $`(2+\rho)p<.0004`$, proving the claim.

### Step 17. The outside gates have small total weighted area

The forward group now consists of one or two central rays, each unrepeated by positivity. For an outside ray reflect to principal angle $`g\in[.2,\pi]`$. Then
```math
 \int_E H_i\le\min(2,(g+a)^2/2)\le31K(\pi-(g-a)).
```
The integral over any period of the positive sine is two. When $`g+a<\pi`$ integrate $`(\sin(g-t))_+`$ from $`-a`$ up to $`g`$, since the next positive interval starts at $`g+\pi>l+\pi`$. This gives the quadratic bound, which exceeds two for $`g+a\ge\pi`$. For $`g\le1`$ use $`t\sin t\ge .8t^2`$ up to $`g-a`$ in Step 2. The ratio is at most
```math
 \frac{3\pi(g+a)^2}{1.6(g-a)^3}
 \le\frac{3(22/7)(.20002)^2}{1.6(.19998)^3}<29.5
```
by monotonicity in $`g`$. For $`g\ge1`$ the lower kernel bound at $`.99998`$ exceeds $`.095`$. Since the distance to the fixed reverse ray is at most $`\pi-(g-a)`$, the radial equation gives
```math
 \sum_{\rm out}s_i\int_E H_i\le31(12.8)a^3/(3\pi)<43a^3 .
```

### Step 18. The two tail sums determine $`D_0`$ up to $`.001a^2`$

Let $`L_0,R_0`$ be the sums of teacher masses times squared distances to $`I`$, divided by $`a^2`$, on the left and right respectively. Both lie in $`[.038,1.01]`$. For two rays use $`.195^2>.038`$ from Step 14. For one ray the sums up to reflection are $`(1+p)^2+\rho p^2`$ and $`(1-p)^2`$ by Step 16. We claim
```math
 \left|D_0/a^2-(R_0-L_0)v(0)/\pi\right|<.001 .                \tag{7}
```
In the exterior moment of Step 3 each tail normal differs from its signed vertical by at most $`a`$, since its parameter is within $`a`$ of zero on the right or of $`\pi`$ on the left. For a singleton at $`pa`$ with $`p>0`$, the leftmost teacher gives width $`(1+p)a`$, the middle teacher gives width $`pa`$ and the rightmost gives width $`(1-p)a`$. Thus the common bound on a width $`u`$ is $`2a`$. For each positive width the integrated weight satisfies
```math
 0\le 1-\frac{2(1-\cos u)}{u^2}\le u^2/12\le a^2/3 .
```
Thus the teacher error before the inverse and the factor $`1/\pi`$ is at most $`2.02(a+a^2/3)`$ and the outside term costs at most $`86a`$ by Step 17. With $`j_0=2a/\pi`$ we have $`\|J\|\le j_0`$ and $`|R_0-L_0|<1`$. The total error in (7) is at most
```math
 \frac{2.02(a+a^2/3)+86a+j_0}{\pi(1-j_0)}<.00057 .
```
In particular $`|D_0|<.33a^2`$.

### Step 19. No occupied ray lies in the complementary sector modulo $`\pi`$

Reflect such a ray to $`g\in[a,\pi-a]`$. Then $`[r,g]\subset E`$. In the exterior formula integrate against $`\cos t`$ to get
```math
 a^{-2}\int_r^g q(t)\cos t\,dt
 =R_0-\frac{R_0-L_0}{\pi}\int_r^g\cos^2t\,dt+\mathcal E,
 \qquad |\mathcal E|<.005 .                                  \tag{8}
```
The right tail is included in full and the left tail is absent up to endpoints. The integrated sine and cosine errors cost at most $`(1/3+1/2)a^2R_0`$ after scaling. The other errors cost at most $`.001\pi+86a`$ by (7) and Step 17, giving a total below $`.00487`$. The main term is a convex combination of $`L_0,R_0`$ since $`g-r\le\pi`$. It is at least $`.038`$. But the integral vanishes by equality of the endpoint forces, a contradiction.

### Step 20. Every reverse line lies strictly between two forward rays

Suppose a reverse ray has $`g=\pi+n_i`$ with $`n_i\le l`$. At $`g\in E`$ the leftmost teacher gives $`q(g)\ge2\sin(n_i+a)-2S-|D_0|`$. The individual tangent test gives $`q(g)\le\pi S/2`$. Consequently
```math
 2\sin(n_i+a)\le[(\pi/2+2).033+.33]a^2<.45a^2 .
```
Since $`0\le n_i+a\le2a`$, the sine lower bound gives $`n_i+a\le2a^2`$. The computation in (8) now includes part of the left tail from $`\pi-a`$ to $`g`$, of width at most $`2a^2`$. Each active teacher there contributes at most its mass times $`(2a^2)^2/a^2`$ in absolute value after scaling, by integrating twice the sine from its own starting point. The extra cost is at most $`27.2a^2`$, keeping the total below $`.005`$. Again the forces cannot agree. Reflection excludes $`n_i\ge r`$ as well. Since a reverse ray exists, this excludes a singleton and leaves two forward rays with every other ray reverse and $`l<n_i<r`$.

### Step 21. The two endpoint equations have error below $`4\cdot10^{-6}`$ in gap units

All outside rays are within $`2a`$ of the fixed reverse direction. Since $`K(2a)\ge\cos(2a)>.99`$, the radial equation gives $`S\le12.8a^3/(3\pi(.99))<6a^3`$.
Use $`l=-\epsilon\tau`$, $`r=\epsilon w`$, $`\epsilon=\lambda a`$ and $`B=1/\lambda`$. From now on measure tail widths in gap units, so $`d_1=B-\tau`$, $`d_2=B-w`$. Keep $`p=\tau w`$ and reflect so $`\eta=w-\tau\ge0`$. Step 14 gives $`.9<\lambda\le2`$, $`p>.197`$, $`\eta<.46`$. We have
```math
 |d_1-\rho\tau w^2|,\quad |d_2-\rho w\tau^2|<4\cdot10^{-6}.     \tag{9}
```
After division by $`2\epsilon`$ the inner errors are bounded by $`.07\rho\epsilon^2+.16S`$ by projection. On the exterior the errors are at most $`(S+|D_0|/2+a^3/6)/\epsilon`$ since each tail has width at most $`a`$. By (7) the sum of these bounds is at most
```math
 .07(4.8)(2a)^2+.16(6a^3)+(6a^2+.165a+a^2/6)/.9<3.68\cdot10^{-6}.
```
Adding and subtracting in (9) yields
```math
 |2B-1-\rho p|<8\cdot10^{-6},\qquad |\eta(1-\rho p)|<8\cdot10^{-6}.
```

### Step 22. The planar curvature test excludes $`\eta\le .001`$

Let $`s_1,s_2`$ be the two forward lengths. In the planar Hessian above use increments $`e((l+r)/2),-e((l+r)/2)`$ on those two rows and zero elsewhere. The difference of gates is supported on two wedges of width $`\epsilon`$ about the perpendiculars to the midpoint direction. In angular coordinates from each wedge centre the squared projection is the squared radius times $`\sin^2 t`$. Integrating with angular weight $`1/\pi`$ after radial integration, the first term of the Hessian form is $`4\int_{-\epsilon/2}^{\epsilon/2}\sin^2t\,dt`$. The two tangent projections have squared magnitude $`\sin^2(\epsilon/2)`$. Thus
```math
 \frac{\int_{-\epsilon/2}^{\epsilon/2}\sin^2t\,dt}{\epsilon\sin^2(\epsilon/2)}
 \ge \frac{q(l)}{2\epsilon s_1}+\frac{q(r)}{2\epsilon s_2}.
```
The left side is at most $`1/[3(1-\epsilon^2/24)^2]<.334`$ by the linear upper and cubic lower sine bounds. If $`\eta\le .001`$ then each $`q(t_i)/(2\epsilon)`$ on the right is at least
```math
 \rho(.24999975)(.4995)-.07\rho\epsilon^2-.16S>.1248\rho
```
by $`p=(1-\eta^2)/4`$ and the inner estimate. Horizontal balance gives
```math
 s_1+s_2\le(\rho+2+.33a^2+6a^3)/\cos a<\rho+2.00001 .
```
The reciprocal sum is at least $`4/(s_1+s_2)`$, so the right side exceeds $`4(.1248)(4.195)/6.19501>.338`$. This is impossible.

### Step 23. The asymmetry exceeds $`.2155`$

By Steps 21 and 22, $`|1-\rho p|<.008`$. This first gives $`\eta>.19`$, since $`4.195(1-.19^2)/4>1.008`$. Hence $`|1-\rho p|<.000043`$. In particular $`\eta>.20`$ since $`4.195(.24)=1.0068`$. Applying Step 21 again gives
```math
 |1-\rho p|<.00004,\qquad \eta>.2155
```
because $`4.195(1-.2155^2)/4=1.0000457878125`$.

### Step 24. The reverse force gives an incompatible upper bound

Write $`n=l+\epsilon z`$ for the fixed reverse row, $`0<z<1`$. Since $`F(\pi+n)=F(l)=0`$, $`F(n)=D_0/2`$. Integrate $`\pi F'=qv`$ from $`l`$ and project on $`v(n)`$ to obtain
```math
 \pi D_0\cdot v(n)/\epsilon^2
 =4\int_0^z \frac{q(l+\epsilon x)}{2\epsilon}\cos(\epsilon(x-z))\,dx .
```
The left side differs from $`d_2^2-d_1^2`$ by less than $`.000032`$. Indeed on $`E`$ each reverse gate is $`\sin(t-n_i)`$, so the vector formula for $`B_0`$ in the existence proof applies with $`se(n)`$ replaced by $`\sum_{\rm out}s_i e(n_i)`$. For each such unit vector the direct projection on $`v(n)`$ costs at most $`\epsilon`$ and the inverse correction at most $`2\epsilon^2/\pi`$ since $`\|Je(n_i)\|\le\epsilon^2/\pi`$.

The teacher term has total weight at most $`2/.9^2`$. Its inverse correction has relative norm bound $`\epsilon/(\pi-\epsilon)`$. Each width is at most $`a`$ and each signed normal has angular separation at most $`2a`$ from $`v(n)`$ after reversing the left normals. The combined absolute error is at most
```math
 \frac{6\pi a^2}{.9}+12a^3+
 \frac2{.9^2}\left(\frac{2a}{\pi-2a}+\frac{a^2}{12}+2a^2\right)<.000032 .
```
On the right the projection estimate and $`1-\cos t\le t^2/2`$ bound the error from $`4\rho\int_0^zP_\tau`$ by
```math
 4[.15(4.8)(2a)^2+.16(6a^3)]<5\cdot10^{-9}.
```
Here $`.15=.07+.08`$ covers the projection and the cosine error using $`\|P_\tau\|_\infty<.16`$. The primitive starts and ends at zero. Its minimum is at the right crossing since the signs of $`P_\tau`$ are successively positive, negative and positive. The last triangle has base $`w/(1+2w)`$ and height $`w\tau^2`$. Therefore
```math
 4\rho\int_0^z P_\tau\ge -2\rho p^2/(1+2w).
```
Using $`d_2^2-d_1^2=-\eta(2B-1)`$ gives
```math
 \eta(2B-1)\le 2\rho p^2/(1+2w)+.000033 .
```
Replacing $`2B-1`$ by $`\rho p`$ costs at most $`.46(8\cdot10^{-6})`$ by Step 21. Divide by $`\rho p^2>4.195(.197)^2>.16`$ to get
```math
 \frac{\eta}{p}\le\frac2{2+\eta}+.00023 .
```
But Step 23 gives
```math
 \frac{\eta}{p}>\frac{4.195(.2155)}{1.00004}>\frac2{2.2155}+.001 .
```
This contradiction proves the converse. $`\square`$

## Scope

The assertions give no classification in the open mass interval $`(4.194,4.195)`$ or outside the stated ranges of mass and angle. They do not establish a single transition mass as a function of angle, a rule at such a transition or a quadratic bound on its displacement. The converse gives no conclusion at width three. The existence assertion gives neither uniqueness nor strictness nor positive definiteness of the planar Hessian.
