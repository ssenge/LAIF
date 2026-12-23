# Critical points for two unit ReLU teachers at any angle

## Theorem (proved, with finite rational inequality checks)

Let $`m\ge2`$, $`s(t)=\max(t,0)`$ and $`u(t)=(\cos t,\sin t)`$, $`v=u'`$. Take two unit teachers $`u(\pm a)`$ with $`2a=\alpha\in(0,\pi]`$, in a frame with first axis the bisector. At $`\alpha=\pi`$ choose either perpendicular to the teacher line as first axis. Write

```math
f^*(x)=\sum_{\pm}s(u(\pm a)\cdot x),\quad
f_W(x)=\sum_i s(w_i\cdot x),\quad R=f^*-f_W,\quad
L=\tfrac12\mathbb E R^2 .
```

The input law is rotation invariant with $`\mathbb E|x|^2=2`$. Criticality means zero gradient at every nonzero row and nonnegative one-sided loss derivative in every direction at each zero row. Define the even $`2\pi`$-periodic kernel and correlation

```math
K(g)=\frac{\sin g+(\pi-g)\cos g}{\pi}\quad(0\le g\le\pi),\qquad
P(t)=K(t-a)+K(t+a),\qquad C=L(0)=\frac{1+K(2a)}2 .
```

A mass on a ray is the sum of the lengths there. Every listed positive mass can be split arbitrarily into positive rows, subject to the given width. Permutations are arbitrary. For every critical configuration with occupied angles $`t_j`$ and masses $`r_j`$, its relative loss is

```math
\frac{L}{C}=1-\frac{\sum_j r_j P(t_j)}{4C}
=1-\frac{\sum_{i,j}r_i r_j K(t_i-t_j)}{4C}.
\tag{1}
```

The global minima have unit mass on each teacher ray and may have zero rows. These are the only critical points with a zero row. All other critical points use every row and are as follows.

* For $`0<\alpha<\pi`$ there are always the three choices of a nonempty subset of angles $`0,\pi`$, with mass $`P(t)`$ on each selected ray.
* Define $`\alpha_c=2a_c`$ by the unique root
  ```math
  \tan a_c=\pi-a_c,\qquad 0<a_c<\pi/2.
  ```
  For $`\alpha_c<\alpha<\pi`$ there are also two single-ray choices $`t=\pm d`$ with mass $`P(d)`$, where
  ```math
  0<d<a,\qquad \frac{\tan d}{d}=\frac{\tan a}{\pi-a}.
  ```
* Exactly for $`\alpha_c<\alpha<\pi`$ there is one further pair of configurations related by reflection about the bisector, specified below. Each has two nonparallel rays and is asymmetric.
* At $`\alpha=\pi`$ the three nonempty choices on the perpendicular line $`0,\pi`$ still occur, each occupied mass being $`2/\pi`$. The remaining nonglobal configurations use just one teacher ray with mass one.

All nonglobal critical points have a straight direction of strictly negative second derivative except for the single teacher ray at $`\alpha=\pi`$. That exception is a saddle with positive semidefinite Hessian. In particular **every local minimum is global**, including at $`\alpha=\pi`$.

### The two nonparallel rays

For $`\alpha_c<\alpha<\pi`$ set $`z=(\pi-\alpha)/2`$ and use the following functions of $`0<h<\pi`$.

```math
H=h/2,\quad \ell=\pi-h,\quad S=\sin h,\quad T=\tan H,\quad
p_\pm=\pi+\ell\pm S,\quad A=\frac{\pi(h+S)}{p_+},\quad B=\frac{\pi(h-S)}{p_-}.
```

For each such $`\alpha`$ there is exactly one solution with $`0<c<z`$, $`c+z<H`$ to

```math
\begin{aligned}
(h-A)T &= 2c\tan c+2z\tan z+AT\tan c\tan z,\\
2c-(h-B)\tan c/T &= (2z\tan c+B/T)\tan z .
\end{aligned}
\tag{2}
```

Equivalently the first equation determines $`c`$ by strict monotonicity whenever its root lies in the indicated interval, leaving one equation for $`h`$. The ray angles in increasing order and their masses are

```math
\begin{aligned}
t_L&=-\pi/2-c-H,\qquad t_R=-\pi/2-c+H,\\
x&=H+c-z,\qquad Z=H+c+z,\qquad k=\pi+\ell,\\
L_e&=\frac{2\pi(k\sin x-S\sin(h-x))}{k^2-S^2},\qquad
R_e=\frac{2\pi(k\sin(h-x)-S\sin x)}{k^2-S^2},\\
r_L&=\frac{\sin(h-x)+\sin(h-Z)-R_e}{S},\qquad
r_R=\frac{\sin x+\sin Z-L_e}{S}.
\end{aligned}
\tag{3}
```

The other choice negates both angles. Unequal masses on distinct nonparallel rays rule out reflection symmetry. The common loss is given by (1). As $`\alpha\downarrow\alpha_c`$ the configuration tends to the two opposite bisector rays with their stationary masses. As $`\alpha\uparrow\pi`$ it tends to two half masses on a single teacher ray. For width two the least Hessian eigenvalue tends to zero at this latter end.

## 1. Forces and loss (proved)

For a degree-two positively homogeneous integrand $`G`$, averaging rotations gives $`\mathbb E G(x)=\pi^{-1}\int_0^{2\pi}G(u(t))\,dt`$. In particular $`\mathbb E xx^\top=I`$, and zero loss implies pointwise equality by continuity and homogeneity. At a nonzero row $`-\nabla_i L=F(t_i)`$, where $`w_i=r_i u(t_i)`$ and

```math
F(t)=\mathbb E[R(x)\mathbf1_{\{u(t)\cdot x>0\}}x]
=\pi^{-1}\int_{t-\pi/2}^{t+\pi/2}R(u(y))u(y)\,dy .
```

Indeed the activation boundary away from zero has probability zero and difference quotients are dominated locally by a constant times $`|x|^2`$. The force at a fixed residual depends only on direction. Zero rows are omitted from angular sums. The right loss derivative at a zero row in direction $`u(t)`$ is $`-u(t)\cdot F(t)`$. With $`D=u(a)+u(-a)-\sum_i w_i`$ we have

```math
\begin{aligned}
R(x)-R(-x)&=D\cdot x,\\
q(t)=R(v(t))+R(-v(t))&=\sum_{\pm}|\sin(t\pm a)|-\sum_i r_i|\sin(t-t_i)|,\\
F(t+\pi)+F(t)&=D/2,\qquad F'(t)=q(t)v(t)/\pi,\\
q''+q&=2\sum_\pm\delta_{\pm a}-2\sum_i r_i\delta_{t_i}\quad\bmod\pi .
\end{aligned}
```

The force sum follows by antisymmetrizing $`\mathbb E[Rx]`$, its derivative by the integral endpoints, and the last identity by derivative jumps of the absolute sine. For vectors $`b,d\ne0`$ take $`b/|b|=u(0)`$ and $`d/|d|=u(g)`$ in a suitable frame, $`0\le g\le\pi`$. Product-to-sum integration gives

```math
2\pi\mathbb E[s(d\cdot x)\mathbf1_{\{b\cdot x>0\}}x]
=2|d|\int_{g-\pi/2}^{\pi/2}\cos(t-g)u(t)\,dt
=|d|\sin g\, b/|b|+(\pi-g)d .
```

Taking the component along $`b/|b|`$ proves the kernel formula for twice the unit feature inner product. The even periodic extension of $`K`$ is $`C^2`$ since $`K'(g)=-(\pi-g)\sin g/\pi`$ on $`[0,\pi]`$ with matching one-sided second derivatives at the seams. Hence the loss is $`C^2`$ away from zero rows, including at coincidences and opposites.

At stationarity $`\mathbb E[Rf_W]=0`$ by the radial equations, giving (1). If there is a zero row, its derivative tests in the teacher directions give $`\mathbb E[Rf^*]\le0`$, so $`\mathbb E R^2=0`$. This also rules out the all-zero configuration, for which $`L=C>0`$. At zero loss $`q=D=0`$. The jump identity fixes the unsigned masses on the teacher lines. For independent teachers the vector identity fixes both signed masses to one. For opposite teachers the total mass is two and the signed mass zero. These conditions give exactly the stated minima, which conversely realize the teacher.

## 2. A single arc of occupied rays (proved)

Assume henceforth nonzero rows and at least two distinct row lines. Merge equal rays. A gap is the interval between consecutive row lines on the circle modulo $`\pi`$. Each gap has length in $`(0,\pi)`$. On any interval of length less than $`\pi`$ with midpoint $`t_0`$, use abscissa $`\tan(t-t_0)`$ and divide ordinates by $`\cos(t-t_0)>0`$. Sinusoids become affine. Thus $`q`$ becomes convex on a gap and concave on an interval without interior teacher lines.

Equal endpoint forces imply $`\int qv=0`$ on the interval. Any continuous function with this zero moment either vanishes identically or has at least two sign alternations. A centered cosine tests a single sign, and a signed sine vanishing between the signs tests one alternation, including a separating zero interval. For a transformed convex function the nonzero case therefore has signs $`+,-,+`$ with strictly positive endpoints. On a gap with zero moment this case occurs precisely when there is an interior teacher line, by the jumps.

Temporarily put the teachers at $`0,\alpha`$. Partition the lines into $`\mathcal B=[\alpha-\pi,0]`$ and $`\mathcal A=(0,\alpha)`$, with $`\mathcal B`$ a singleton at $`\alpha=\pi`$. These sets represent every line exactly once, with both teacher lines assigned to $`\mathcal B`$ even when occupied. The ordering uses only $`0<\alpha\le\pi`$. On the indicated lift of $`\mathcal B`$ both teacher projections on $`v(t)`$ are nonnegative, so
```math
q(t)\le D\cdot v(t). \tag{4}
```
If $`D=0`$, both lifts of each row line have zero force, so all gaps have zero moment. A vanishing gap propagates around the circle by endpoint positivity. If none vanishes, the open gaps must contain distinct teacher lines, so no teacher line is a row line. With at least two gaps this last possibility requires two distinct teacher lines separated by two row lines, one in $`\mathcal B`$, contradicting (4) at its positive endpoint value. Thus $`q=D=0`$ and $`2R(v)=q+D\cdot v=0`$.

Let $`D\ne0`$. Opposite rays cannot both occur. Indeed their forces would sum to zero. Hence each line has just one occupied orientation. Mark each lifted row line $`+`$ if occupied on this lift, $`-`$ otherwise. Its force is respectively zero or $`D/2`$. Marks reverse after $`\pi`$, so the number of mark changes, called switches, is odd. On a switch choose the occupied start $`U`$ and the perpendicular $`V`$ pointing into the traversal. In that basis the path is $`u(t)`$, its derivative $`v(t)`$, and for length $`g`$,
```math
D=\frac2\pi\int_0^g q(t)v(t)\,dt.
```
Here and below local angles also reparametrize $`q`$. Reversing the traversal uses $`-u(g-t)`$ with derivative $`v(g-t)`$, so either endpoint can be used.

Write $`s_g=\sin g`$, $`k_g=\cos g`$, $`\Delta=g^2-s_g^2`$. The matrix $`M=(2/\pi)\int_0^g vv^\top`$ and four coefficients are

```math
\pi M=\begin{pmatrix}g-s_g k_g&-s_g^2\\-s_g^2&g+s_g k_g\end{pmatrix},\qquad
(A_g,B_g,L_g,J_g)=\frac\pi\Delta(s_g^2,g-s_g k_g,g s_g,s_g-g k_g).
```

All four are positive by integration or $`\sin g-g\cos g=\int_0^g t\sin t\,dt`$. The eigenvalues $`(g\pm s_g)/\pi`$ are in $`(0,1)`$, hence $`B_g>1`$. Subtracting $`v^\top M^{-1}D`$ leaves zero moment without changing convexity. For $`d=D\cdot U,p=D\cdot V`$ the endpoint bounds are therefore

```math
q(0)\ge A_g d+B_g p,\qquad q(g)\ge-L_g d-J_g p ,
\tag{5}
```

with equality on teacher-free interiors.

At any row with two incident switches and $`q(0)\le |p|`$, choose first the side with $`p\ge0`$. Then $`d<0`$ by (5) and $`D\ne0`$. On **either** side one now has
```math
q(g)>|D\cdot v(g)|=|k_g p-s_g d|.
```
Indeed $`L_g>s_g`$, and $`J_g>|k_g|`$. For $`g\le\pi/2`$ the latter follows from $`J_g\ge2/g`$ by $`\sin t\ge2t/\pi`$ on $`[0,g]`$ and $`\Delta\le g^4/3`$ by $`\sin g\ge g-g^3/6`$. For larger $`g`$, $`J_g+k_g=(\pi s_g-k_g(g(\pi-g)+s_g^2))/\Delta>0`$. This proves the claim for $`p\le0`$. For $`p>0`$ substitute $`-A_g d\ge(B_g-1)p`$ in both comparisons. Dropping subscripts, the needed determinants simplify to

```math
\begin{aligned}
(L-s_g)(B-1)-A(J+k_g)&=s_g((\pi-g)^2-s_g^2)/\Delta,\\
(L+s_g)(B-1)-A(J-k_g)&=s_g(2\pi(\pi-g)-(\pi-g)^2+s_g^2)/\Delta .
\end{aligned}
```

Both are strictly positive. Consequently a negative row value forces switches on both sides and positive neighbors. A row in $`\mathcal B`$ with two switches has no other row line in $`\mathcal B`$, by (4) and the neighbor bound.

Here is the counting argument. Within either sector a nonswitching pair has a vanishing gap. In any consecutive triple within one sector such a pair would force the third value negative by strict transformed concavity at the middle row (its slope jumps down). This contradicts the positive-neighbor rule. Thus the triple alternates in marks, and the union has zero moment. Applying the convex test to $`-q`$ gives negative outer values and a positive middle value, since the two pieces are affine after transformation. Overlapping triples are impossible. Hence $`\mathcal A`$ has at most three rows and $`\mathcal B`$ at most two. If a pair in $`\mathcal B`$ switches, its outside edges cannot switch. In detail, the middle of a triple in $`\mathcal B`$ would have two switches and a neighbor in $`\mathcal B`$, as would an endpoint of such a pair with a switching outside edge. These conclusions use $`q\le |D\cdot v|`$ on either lift of $`\mathcal B`$.

Suppose there are at least three switches.

* With three rows in $`\mathcal A`$ and any in $`\mathcal B`$, the negative outer values force both outside edges to switch, giving four switches. A switching pair within $`\mathcal B`$ is then impossible, so the count would be even. With $`\mathcal B`$ empty start at the middle occupied row $`U`$. Its positive value and (5) with equality on the side $`p\le0`$ imply $`D\cdot U>0`$. On the opposite gap both values are negative, so $`q<0`$ by transformed convexity. On a lift starting at $`U`$ the other marks are $`-,+`$, hence the opposite moment uses $`-v(t)`$ with positive dot product against $`U`$ for $`0<t<\pi`$ in this frame. This gives $`D\cdot U<0`$.
* With at most two in $`\mathcal A`$, a switching pair in $`\mathcal B`$ allows at most two switches in total. With a single row in $`\mathcal B`$ there must be two in $`\mathcal A`$ and all edges switch. Starting at the occupied $`\mathcal B`$ row gives $`D\cdot U<0`$ and both other values positive. Their connecting gap is a sinusoid with positive endpoints, hence positive. The opposite moment now gives $`D\cdot U>0`$.
* The remaining possibility has two rows in each sector with only the $`\mathcal B`$ edge unchanged. Write $`a_1<a_2\le0<b_1<b_2`$ with common $`\mathcal B`$ mark $`\sigma=\pm1`$. On the vanishing gap $`D\cdot v\ge0`$ by (4), so $`D\cdot u(a_1)\le D\cdot u(a_2)`$. For $`\sigma=1`$ start forward at $`a_2`$, for $`\sigma=-1`$ backward from $`-u(a_1)`$. The starting normal in either case is $`v(a_i)`$, so $`p\ge0`$ and (5) forces $`D\cdot\sigma u(a_i)<0`$. By the ordering this holds at both. Applying the far-end bound to both outward switches gives positive values at $`b_1,b_2`$. On their gap $`q>0`$ and the moment uses $`-\sigma v(t)`$ with positive projection on $`\sigma u(a_2)`$, a contradiction.

Thus there is exactly one switch. List the lines starting just after that gap on a lift of length $`\pi`$. The marks are constant through the last line before the gap. If negative, shift the whole list by $`\pi`$. This gives exactly the occupied rays on an arc of length $`h=\pi-g<\pi`$, where $`g`$ is the switch length. Both extremes are occupied.

## 3. Endpoint equations (proved)

Use local angles $`[0,h]`$ for the occupied arc. On the exterior $`E=[h,\pi]`$ every student projection on $`n=v(t)`$ is nonpositive. Write $`F_*=f^*(n)`$ there. Then

```math
q=2F_*-D\cdot n,\quad D=\frac2\pi\int_E qn,\quad
(I+M_E)D=\frac4\pi\int_E F_*n,\qquad M_E=\frac2\pi\int_E nn^\top .
\tag{6}
```

Every inner gap has zero moment. If any vanishes, all vanish by continuity. The exterior then has zero endpoints, hence $`q\le0`$ by transformed convexity. Dotting the moment with $`D`$ gives $`|D|^2=(2/\pi)\int_E q(2F_*-q)\le0`$, impossible. Thus all inner gaps have positive endpoints and each contains an interior teacher line. There are two or three occupied rays.

For a gap of length $`g`$ and function $`f`$ define its left defect by

```math
g f(0)+\sin g\,f(g)-2\int_0^g f(t)\cos t\,dt.
```

The right defect uses $`f(g-t)`$. A sinusoid has zero defects by direct integration. A corner $`|\sin(t-x)|`$, $`x+y=g`$, has defects $`2y\sin x,2x\sin y`$. Indeed apply the sinusoid formula up to $`x`$ and subtract the rest using the sign reversal at $`x`$. Equivalently, the correction $`2\sin(x-t)`$ to $`\sin(t-x)`$ on $`[0,x]`$ contributes $`2g\sin x-4\int_0^x\sin(x-t)\cos t\,dt=2(g-x)\sin x`$ to the left defect. Therefore a zero-moment gap has endpoint values given by summing the following pair over interior teacher lines, with multiplicity.

```math
e(x,y)=\frac{2(g y\sin x-\sin g\,x\sin y)}{g^2-\sin^2 g},\qquad e(y,x).
\tag{7}
```

These are the solution of $`g e(x,y)+\sin g\, e(y,x)=2y\sin x`$ and its reflection. Both are positive for interior corners by the convex test applied after subtracting the sinusoid matching the moment.

Let $`L_e=q(0)=q(\pi), R_e=q(h)`$. On $`E`$, using (6) in the two defect identities gives

```math
kL_e+S R_e=2\pi F_*(\pi)+\text{right defect},\qquad
kR_e+S L_e=2\pi F_*(h)+\text{left defect}.
\tag{8}
```

Here $`F_*(t)=f^*(v(t))`$, $`k=\pi+\ell`$, and the defects of $`q`$ on $`E`$ come only from interior teacher lines there. For example the integral term subtracted in the right defect is $`\pi D\cdot v(\pi)=\pi(2F_*(\pi)-L_e)`$. A teacher line at a gap endpoint contributes no defect on that gap, as its absolute sine there is a sinusoid. Formula (7) extends to either endpoint by zero. Conversely, for two rays the inner equations (7) and exterior equations (8) suffice when the masses give the prescribed endpoint values. Indeed the two endpoint cosine tests are independent on each arc, so these equations restore both moments. The forces at the two rays agree and the force at the opposite of the first differs from the second by $`D/2`$, forcing both occupied forces to vanish.

We will use the estimates, with $`U=e(x,y)`$ and $`V=e(y,x)`$,

```math
U\le 2xy/g\le g/2,\qquad V\ge U^2/(2g),\qquad
U+V\le\frac{g}{g+\sin g}(\sin x+\sin y).
\tag{9}
```

The first follows from the endpoint equation. The last follows by adding the equations and using $`(y-x)(\sin x-\sin y)\le0`$. For the middle estimate write $`s_0(t)=\sin(t)/t`$ with value one at zero. From (7),

```math
V=\frac{2xy}g\,\frac{s_0(y)-s_0(g)s_0(x)}{1-s_0(g)^2}.
```

Since $`-s_0'(t)/t=\int_0^1 r^2 s_0(rt)\,dr`$ decreases on $`(0,\pi)`$,

```math
s_0(y)-s_0(g)\ge\frac{g^2-y^2}{2g^2}(s_0(g)-\cos g)
\ge\frac{xy}{g^2}(1-s_0(g)^2).
```

The last comparison uses $`s_0(g)+s_0(g)^2\ge1+\cos g`$, equivalent for $`b=g/2`$ to $`\tan b/b+s_0(b)^2\ge2`$. Indeed $`\tan b\ge b+b^3/3`$ by integration and $`s_0(b)\ge1-b^2/6`$. This proves (9). In particular the middle bound follows from $`V\ge 2x^2y^2/g^3\ge U^2/(2g)`$.

We also need

```math
V\le \frac{J_g}{B_g}(2\sin x-U),\qquad
J_g/B_g\le1,\quad J_g/B_g\le2/3\ \text{if }g\le\pi/2. \tag{10}
```

To see this, write the corner as the sinusoid $`\sin(t-x)`$ plus $`2\sin(x-t)`$ on $`[0,x]`$ and zero correction elsewhere. The correction has unscaled $`v`$-moment $`(x\cos x-\sin x,x\sin x)`$ by integration. Subtract the matching sinusoid using $`M^{-1}`$ from Section 2. Thus for $`b=\sin x-x\cos x>0`$, $`d=x\sin x`$,

```math
2\sin x-U=(2/\pi)(B_g d-A_g b),\qquad V=(2/\pi)(J_g d-L_g b).
```

Now $`B_gL_g-A_gJ_g=\pi^2\sin g/\Delta>0`$ by substitution. The first ratio bound follows from $`(1+\cos g)(g-\sin g)\ge0`$. For the second, $`2(g-\sin g\cos g)-3(\sin g-g\cos g)`$ has derivative $`\sin g(4\sin g-3g)`$, which changes sign once from positive to negative on $`[0,\pi/2]`$. Both endpoint values are nonnegative.

## 4. Which teachers can occur inside? (proved)

An interior teacher line has forward orientation if its teacher ray lies on the occupied arc, reversed otherwise. A forward teacher is inactive throughout $`E`$ and a reversed one is active throughout its interior.

If both are forward, (6) gives $`D=0`$. If both are reversed, put $`T_*=u(a)+u(-a)`$ in the physical frame. On $`E`$, $`F_*=T_*\cdot n`$, so $`D=2(I+M_E)^{-1}M_ET_*`$. The central normal $`n_0`$ is an eigenvector of $`M_E`$ with eigenvalue $`(\ell+\sin\ell)/\pi<1`$ by reflection and integration. Thus $`D\cdot n_0<T_*\cdot n_0`$, whereas every student projects strictly negatively there.

If just one teacher is strictly inside there are two rays. For a reversed interior teacher at $`x`$, adding (8) gives
```math
L_e+R_e\ge\frac{2\pi}{k+S}(\sin x+\sin(h-x)),
```
contradicting (9) since $`k+S<2\pi`$. This also covers a second teacher at an endpoint.

Suppose the unique interior teacher is forward. The other must be active somewhere on $`E`$ by (6). Reflect the arc if needed so the activation on $`E`$ in local time $`t`$ is $`\sin(b-t)`$ on $`[0,b]`$, zero thereafter, with $`0<b\le\ell`$. This describes all possibilities since its line is on the closed exterior. In fact its projection changes sign at an interior line, with either the initial or final segment active. Reversing the traversal interchanges the segments. For a line at an endpoint only the fully active choice survives, corresponding to $`b=\ell`$. Equation (8) gives

```math
kL_e+S R_e=2b\sin(\ell-b),\qquad kR_e+S L_e=2(k-b)\sin b.
```

The second right side is larger. For $`b\le\pi/2`$ use $`b/\sin b\le\pi/2`$ and $`k-b\ge\pi`$. Otherwise $`\sin(\ell-b)<\sin b`$ and $`b<\pi`$. Hence $`R_e>L_e`$ and $`R_e>\sin b`$ by $`k+S<2\pi`$. If $`b>\pi/2`$, then $`h<\pi/2`$ and $`\sin b\ge\sin h>h/2`$, impossible by (9). For $`b\le\pi/2`$ elimination gives

```math
L_e=\frac{2b\sin b}{k^2-S^2}\left[k\cos h+S-kS(1/b-\cot b)\right].
```

Since $`1/b-\cot b>0`$ and $`b/\sin b\le\pi/2`$, the inequality
```math
2\pi h(k\cos h+S)<k^2-S^2 \tag{11}
```
proved in Section 7 implies $`L_e<\sin^2 b/(2h)<R_e^2/(2h)`$, contradicting (9).

### Exclusion of three rays

Only mixed orientations remain. For this paragraph reflect so the reversed teacher is on the right, at distance $`y`$ from the right extreme. Write $`Z=h-y`$, and let the left and right gaps have lengths $`g,b`$ with $`g+b=h`$, $`b>y`$. Write $`M_0`$ for the middle value. Equation (8) gives

```math
L_e=\frac{2\pi(k\sin Z-S\sin y)}{k^2-S^2},\qquad
R_e=\frac{2\pi(k\sin y-S\sin Z)}{k^2-S^2}.
```

If $`y\ge h/2`$ then $`\sin y\ge\sin Z`$ and $`R_e\ge 2\pi\sin y/(k+S)>\sin y`$. But $`bR_e\le2(b-y)\sin y`$ by (7), impossible. Thus $`y<h/2`$. Also
```math
h/2\ge L_e+R_e=\frac{2\pi(\sin Z+\sin y)}{k+S}>\sin h
```
by (9), so $`h>\pi/2`$. Put $`u=\ell+y`$, $`t=y/u`$, $`A_0=L_e/(2u)`$, $`B_0=R_e/(2u)`$. Then $`u<3\pi/4`$, $`u(1+t)<\pi`$. The second finite inequality of Section 7 gives

```math
3\pi A_0^2>2h(1-t)(B_0+s_0(\ell)A_0). \tag{12}
```

On the other hand by (9), (10) and (8),

```math
L_e^2\le2g M_0\le 2g(J_b/B_b)(2\sin y-R_e)
\le \frac{4h}{3\pi}(\ell R_e+S L_e).
```

Indeed $`gJ_b/B_b\le2h/3`$ for $`b\le\pi/2`$ by (10), and otherwise $`g<h/2`$. Here (10) is applied from the right, with $`U=R_e,V=M_0`$, and $`\pi(2\sin y-R_e)=\ell R_e+S L_e`$ by (8). Substitution contradicts (12).

## 5. The two-ray equations (proved)

For distinct teacher lines reflect about the bisector if necessary so the reversed line comes first in increasing angle. The representatives inside the arc must then be $`-u(a)=u(a-\pi)`$ followed by $`u(-a)`$, separated by $`\pi-2a=2z`$. The other assignment, $`-u(-a)`$ followed by $`u(a)`$, would require a positive increment $`\pi+2a>\pi`$. For coincident lines take the common representative $`u(-\pi/2)`$ up to reflection. Thus their local angles are $`x=H+c-z`$ and $`Z=H+c+z`$, with $`|c|+z<H`$, and the physical extremes are as in (3). For $`\alpha=\pi`$ the two lines coincide and $`z=0`$. There is still one corner per teacher counted with multiplicity. On $`E`$ only the reversed teacher is active. Equation (8) now gives (3), with the mass formulas obtained by evaluating $`q`$ at the two extremes.

For clarity, the sum and right-minus-left difference of the errors (7) for a corner at $`H+b`$ are

```math
\frac{2(h\sin H\cos b-2b\cos H\sin b)}{h+S},\qquad
\frac{2(2b\sin H\cos b-h\cos H\sin b)}{h-S}.
```

Add these for $`b=c\pm z`$ and divide by $`4\sin H\cos c\cos z`$. The two expressions become

```math
\frac{h-2(c\tan c+z\tan z)/T}{h+S},\qquad
\frac{2c-2z\tan c\tan z-h\tan c/T}{h-S}.
```

By (3) the corresponding exterior expressions are $`\pi(1+\tan c\tan z)/p_+`$ and $`\pi(\tan z-\tan c)/(T p_-)`$. Equality is exactly (2). All eliminations are reversible by Section 3.

We first restrict the domain. The function $`f(b)=b\cot b`$, extended by $`f(0)=1`$, decreases strictly and is strictly concave on $`[0,\pi/2)`$, since $`f''=2\csc^2 b(f-1)<0`$ in the interior. For $`z=0`$ the second equation would require $`c=0`$ or $`2f(|c|)=(h-B)/T<2f(H)`$, the latter impossible. The first excludes $`c=0`$ since $`h-A=\ell(h-S)/p_+>0`$. Thus the antipodal teacher has no nonglobal nonparallel configuration.

For $`z>0`$ necessarily $`c\ne0`$. Let $`d=|c|`$. Dividing the second equation by $`\tan c`$ yields

```math
2(f(d)-f(H))=2z\tan z+(B/T)(\tan z/\tan c-1). \tag{13}
```

If $`d\ge z`$, concavity gives $`f(d)-f(H)> f(d)-f(d+z)\ge f(z)-f(2z)=z\tan z`$, whereas the right side is at most $`2z\tan z`$. Hence $`d<z`$.

In both signs put $`w=d/(\ell z)`$. We have $`0<w<7`$. For $`\ell\ge1/4`$ this is immediate. Otherwise $`A>2`$ and $`\ell T>1`$ by $`h>\pi-1/4`$, $`S\le\ell`$ and $`\ell T=2(\ell/2)\cot(\ell/2)`$. For negative $`c`$, the first equation gives $`AT\tan d\tan z<2z\tan z+2d\tan d<4z\tan z`$, hence $`w<4/(A\ell T)`$. For positive $`c`$, $`(h-A)T<2`$ since $`\ell T<2`$, so $`z\tan z<1`$, $`z<1`$, and $`w<2/(A\ell T z^2)`$, sufficient if $`z\ge2/5`$. For smaller $`z`$, (13) gives

```math
w[2f(d)-(h-B)/T-2z\tan z]=\frac B{\ell T}\frac{\tan z/z}{\tan d/d}.
```

The bracket exceeds one since $`f(d)\ge\cos(2/5)>0.92`$, $`h/T<0.4`$, $`\tan(2/5)<0.43`$. These follow from the sine and cosine series (for $`h/T`$ use $`1/T=\tan(\ell/2)`$). The right side is less than $`2\pi`$ since $`B<h`$, proving the bound.

## 6. Existence, uniqueness and regularity (proved using Section 7)

To keep all calculations regular at the ends define

```math
N(t)=\frac{1-s_0(t)}{t^2},\quad I(t)=\frac{1-t\cot t}{t^2},\quad
\tau(t)=\frac{\tan t}{t},\qquad
r=\frac{s_0(H)}{s_0(\ell/2)},\quad
U=\frac{N(h)r}{p_+},\quad G=\frac{\pi h^2(1+s_0(h))r}{p_+},\quad
J=\frac{\pi N(h)}{p_-r}.
```

Use continuous extensions $`N(0)=1/6,I(0)=1/3,\tau(0)=1`$. Then $`T=hr/\ell`$, $`(h-A)T=h^4 U`$, $`AT\ell=G`$, $`B/T=\ell h^2 J`$.

For $`c<0`$ take $`b=z/h`$, $`k_0=\ell w`$, $`d=k_0z`$. The equations (2), (13), after rescaling, become

```math
\begin{aligned}
P_-&=(h^2U-2b^2 k_0^2\tau(d))\cos z+b^2s_0(z)(G w\tau(d)-2)=0,\\
Q_-&=-w(I(H)/2+\ell J-2b^2 k_0^2 I(d))\cos z+
(2wb^2-J/\tau(d))s_0(z)=0 .
\end{aligned}
\tag{14}
```

In fact multiply the first residual (left minus right) by $`\cos z/h^2`$ and use $`2f(d)-h/T=h^2 I(H)/2-2d^2 I(d)`$ in the second. Section 7 excludes all such roots for $`0<h<\pi,0<b<1/2,0<w<7,k_0<1,b(1+k_0)<1/2`$.

For $`c>0`$ take $`v=z/h^2`$, $`k_0=\ell w`$, $`c=k_0 z`$. We have $`v<1/4`$ since $`2v^2\le U\le1/12`$ by $`N\le1/6`$, $`r\le\pi/2`$. Dividing the first residual by $`h^4`$ and using (13) gives

```math
\begin{aligned}
P_0&=U-v^2(2\tau(z)+2k_0^2\tau(c)+Gw\tau(c)\tau(z)),\\
Q_0&=w[I(H)/2+\ell J-2h^2v^2(k_0^2 I(c)+\tau(z))]-J\tau(z)/\tau(c).
\end{aligned}
\tag{15}
```

At every admissible common zero Section 7 proves

```math
\det\begin{pmatrix}
(h\partial_h-2v\partial_v)P_0 & \partial_w P_0\\
(h\partial_h-2v\partial_v)Q_0 & \partial_w Q_0
\end{pmatrix}>0,\qquad r_L>0 .
\tag{16}
```

Indeed substitution into (3) gives

```math
\frac{r_L}{2}=
\frac{\cos c\cos z(1+s_0(\ell))-\pi w z s_0(c)\sin z}{s_0(\ell/2)p_+}
-\frac{hv}{s_0(H)}\left(k_0s_0(c)\cos z+
\frac{\pi(1-k_0)s_0(z-c)}{p_-}\right).
\tag{17}
```

For $`r_R/2`$ the subtraction becomes addition, so $`r_R>r_L`$. In particular the masses are positive. The first column in (16) differentiates in $`\log h`$ at fixed $`z,w`$. Thus each solution is locally a smooth graph over $`z`$. More explicitly, let $`E_1,E_2`$ be the two left sides minus right sides of (2). For $`c>0`$ they equal $`h^4 P_0,\ell z\tau(c)h^2 Q_0`$. For $`c<0`$ they equal $`h^2P_-/\cos z,\ell z\tau(d)h^2 Q_-/\cos z`$. None of these factors vanishes in its open domain.

We justify the global count. At $`h=0`$ equations (15) reduce to

```math
1/24-2v^2(1+\pi^2 w^2)=0,\qquad w/3-1/(6\pi)=0.
```

They have the unique nonnegative solution $`w=1/(2\pi)`$, $`v=1/\sqrt{60}`$, regular in $`(v,w)`$. Indeed the determinant is $`-4v(1+\pi^2w^2)/3`$ and $`k_0=1/2`$ there. The implicit function theorem gives one admissible branch for small positive $`h`$, with $`z=h^2v(h)`$ strictly increasing there by differentiation. Any sequence of roots with $`z\to0`$ must tend to this end. Indeed for any limiting $`h>0`$ one has $`v\to0`$ and $`P_0\to U>0`$, even for $`h=\pi`$.

At $`h=\pi`$ and fixed positive limiting $`z`$, (15) reduces after multiplying by $`\pi^4,\pi^2`$ respectively to

```math
2(1-z\tan z)=2\pi w z\tan z,\qquad
2w(1-z\tan z)=(\pi/2)\tau(z).
```

The second equation forces $`w>0`$ and $`1-z\tan z>0`$. Eliminating $`w`$ gives $`(1-z\tan z)^2=(\pi^2/4)\tan^2 z`$. Thus $`1-z\tan z=(\pi/2)\tan z`$, whose unique positive solution in $`(0,1)`$ is $`z_c=\pi/2-a_c`$. Indeed $`\cot z=\pi/2+z`$ and the two sides cross once before $`z=1`$.

There is no other boundary through which solutions can enter or leave at positive $`z`$. In fact the parameters $`h,v,w`$ lie in a bounded box. At a limit with $`0<h<\pi`$ and $`z>0`$, $`w=0`$ is excluded by $`Q_0`$, and $`c=z`$ by (13) when $`c+z<H`$. If $`c+z=H`$ the forward teacher is at the right endpoint and the reversed one is interior, already excluded by the endpoint sum in Section 4. Here $`x=h-2z`$ could equal zero only if $`c=0`$, already excluded. This exclusion requires no assumption about the limiting masses. The inner and exterior endpoint formulas still agree by continuity for $`0<h<\pi`$. The corner at $`Z=h`$ contributes zero, so (9) gives a sum at most $`h(\sin x+\sin(h-x))/(h+S)`$ while (8) gives $`2\pi(\sin x+\sin(h-x))/(k+S)`$, strictly larger. All other bounds above are strict consequences of the equations, including $`z<1`$.

Consequently on compact subintervals of $`(0,z_c)`$ or $`(z_c,\pi/2)`$ the solution set is compact and locally a graph by (16). Each fiber is finite by compactness and isolation, and its size is locally constant by the implicit function theorem and compactness (an additional sequence would have a limit on an existing graph). Near zero the count is one, and above $`1`$ it is zero. At $`z_c`$ any interior root would persist above $`z_c`$, so there is none. This proves the claimed range, uniqueness, and convergence to $`h=\pi`$ at $`z_c`$. Formulas (3), (17) give bounded masses there, and the limiting forces at the opposite rays fix the masses to $`P(\pi),P(0)`$ by the kernel formula. At $`h\to0`$ formula (17) and its companion give $`r_L,r_R\to1/2`$.

## 7. Finite inequalities (proved by rational interval arithmetic)

This section specifies the finite part of the proof. The accompanying [`sim/angle_certify.py`](sim/angle_certify.py) is executable verification using only integer and rational operations for decisions. The following are the complete tests, including their domains. A box passes if its exclusion or its required strict inequality holds throughout by the enclosure rules below. Otherwise bisect the coordinate of largest relative width, covering both closed halves. The initial boxes have lower endpoints zero.

| Test | Upper endpoints | Boxes examined, including subdivisions |
|---|---|---:|
| `exterior` | $`\pi`$ | 27 |
| `three` | $`3\pi/4,1`$ | 233 |
| `equations` | $`\pi,1/4,7`$ | 2625 |
| `negative` | $`\pi,1/2,7`$ | 2327 |

1. For (11) test the positive difference of the right and left sides.
2. For (12) substitute $`\ell=u(1-t)`$, $`h=\pi-\ell`$, $`S=\sin\ell`$, $`k=\pi+\ell`$ and
   ```math
   A_0=\frac{\pi(k s_0(u)-St s_0(ut))}{k^2-S^2},\qquad B_0=\frac{\pi(kt s_0(ut)-S s_0(u))}{k^2-S^2}.
   ```
   Exclude $`\ell>\pi/2`$, $`u(1+t)>\pi`$, $`4u(A_0+B_0)>h`$, or $`B_0<0`$. These exclusions are valid by Section 4. On remaining boxes check $`A_0>0`$ and (12).
3. For (16) use variables $`(h,v,w)`$ in (15). Exclude $`k_0\ge1`$, $`z>1`$, $`hv(1+k_0)\ge1/2`$, or either residual separated from zero. On remaining boxes certify $`k_0<1`$, $`hv(1+k_0)<1/2`$, positivity of (17) and the determinant in (16).
4. For (14) use $`(h,b,w)`$. Exclude $`k_0\ge1`$, $`b(1+k_0)\ge1/2`$, or either residual separated from zero. The remaining boxes are near the boundary zero $`X_*=(\pi,1/2,1/\pi)`$ of (14), verified by substitution. At $`X_*`$, $`d=0`$, $`z=\pi/2`$, $`G=2\pi`$, $`J=1/(2\pi)`$, so both coefficients of $`s_0(z)`$ vanish and $`\cos z=0`$. They lie in $`h\ge3`$, $`b\ge0.45`$, $`0.25\le w\le0.4`$. Enlarge each to include $`X_*`$. With $`Y=(P_-,Q_-)`$ form the interval columns $`Y_h,Y_b,Y_w`$ on the enlarged box. Certify the strict upper bounds

```math
\det(Y_b,Y_w)<0,\qquad
\det(Y_h,Y_w)+\det(Y_b,Y_w)/10<0 .
```

To justify the last test, if $`Y(X)=0`$, integrate the Jacobian on the segment from $`X_*`$ to $`X`$. Each averaged column lies in the same interval enclosure. Taking determinants against the averaged third column gives $`0=D_h(h-\pi)+D_b(b-1/2)`$ with $`D_b<0`$, $`D_h+D_b/10<0`$. But $`b-1/2<-b\ell w\le-\ell/10`$ by the box bounds and the domain. The combination is strictly positive, a contradiction.

### Verification details

The mesh is $`1/M`$ for $`M=10^{48}`$. Each operation rounds lower and upper endpoints outward. For multiplication take the minimum and maximum of the four integer products divided by $`M`$, with floor and ceiling. Reciprocals of strictly positive intervals use $`M^2`$ divided by the endpoints in reverse order. Midpoints round down with the shared cut included in both children. The relative widths for the split are the integer parts of $`M`$ times width divided by initial upper endpoint, ties going to the first coordinate. Use

```math
3.141592653589793238<\pi<3.141592653589793239,
```

checked by the alternating arctangent series through 16 terms with the next term bounding the error in $`\pi=16\arctan(1/5)-4\arctan(1/239)`$. The identity follows by the tangent addition formula with $`4\arctan(1/5)-\arctan(1/239)\in(0,\pi/2)`$ and tangent one.

For the four functions $`\cos t,s_0(t),N(t),I(t)s_0(t)`$ the coefficients of $`t^{2i}`$ are $`(-1)^i`$ times

```math
\frac1{(2i)!},\quad\frac1{(2i+1)!},\quad\frac1{(2i+3)!},\quad\frac{2i+2}{(2i+3)!}.
```

Evaluate through $`i=32`$ by interval Horner evaluation and add $`[-1/M,1/M]`$. This also works for the termwise derivative, evaluated as $`t`$ times a polynomial in $`t^2`$. The alternating tails for $`0\le t\le4`$ are bounded by $`70\cdot4^{66}/66!<1/M`$ by the first omitted term. For function values evaluate at the two endpoints using decrease on $`[0,\pi]`$. Indeed $`s_0`$ decreases there, $`I(t)s_0(t)=\int_0^1 r^2s_0(rt)\,dr`$, and $`N(t)=\int_0^1\int_0^1 r^2(1-y)\cos(try)\,dy\,dr`$ by integrating twice. Here $`I(t)s_0(t)`$ always denotes the continuous product $`(s_0(t)-\cos t)/t^2`$, even at $`\pi`$. The latter three functions also decrease up to $`4`$ since $`\sin t-t\cos t>0`$ through $`4`$ (it decreases from $`\pi`$ to a positive value on $`[\pi,4]`$ since $`4-\pi<1`$ and $`4\cos(4-\pi)>2`$), and $`N`$ is the integral of $`r I(rt)s_0(rt)`$ from $`r=0`$ to $`1`$ by integrating $`-s_0'`$. For cosine use lower bound $`-1`$ if the upper endpoint reaches the lower bound for $`\pi`$. For the upper bound use the cosine at the lower endpoint. This encloses the values on the intersection with $`[0,\pi]`$, which contains every actual cosine argument, even when the rounded box extends past $`\pi`$.

Use $`\sin t=t s_0(t)`$, $`\tau(t)=s_0(t)/\cos t`$ and $`I(t)=(I(t)s_0(t))/s_0(t)`$. Derivatives use the chain, product and quotient rules with the derivative polynomial evaluated on the whole argument interval. In the last two tests intersect $`\pi-h`$ with the nonnegative half-line, retaining its ordinary derivative. Subdivide before evaluating (15) if the upper bound of $`z`$ or $`c`$ exceeds $`1.3`$, or (14) if the upper bound of $`d`$ reaches $`1`$. This avoids divisions across a pole. In (14) only $`\tau(d)`$ is needed. Even on the segment to $`X_*`$ one has $`d\le (\pi-3)(2/5)\pi/2<1`$, and $`\cos z`$ is never a denominator there. Thus the finite tests enclose the entire specified regions, including points arbitrarily close to the open boundaries.

## 8. Collinear points and curvature (proved)

For a ray at $`t`$ of total mass $`r`$ the opposite contributes zero to its force. Its radial and tangential force components are $`(P(t)-r)/2`$ and $`P'(t)/2`$. For $`0<t<a`$,

```math
\pi P'(t)=2(t\sin a\cos t-(\pi-a)\cos a\sin t).
```

For $`a<\pi/2`$ the function $`\tan t/t`$ increases strictly from one to $`\tan a/a`$ by differentiation, and $`\tan a/a>\tan a/(\pi-a)`$. This gives exactly the off-axis roots in the theorem since $`\tan a+a`$ increases from zero to infinity. On $`[a,\pi-a]`$ both kernel derivatives are nonpositive and their sum is negative for $`a<\pi/2`$. For $`t=\pi-b`$, $`0<b<a`$,

```math
\pi P'(t)=(a-b)\sin(a-b)-(a+b)\sin(a+b)
=-2b\sin a\cos b-2a\cos a\sin b<0.
```

Evenness gives the other half. When $`a=\pi/2`$, the first derivative formula is positive on $`(0,a)`$, $`P'(a)=0`$, and the last formula is negative beyond $`a`$. Thus the only opposite stationary pairs are the bisector line and, at $`\alpha=\pi`$, the teacher line. The stated masses and losses follow. In particular $`P(0)=2(\sin a+(\pi-a)\cos a)/\pi`$, $`P(\pi)=2(\sin a-a\cos a)/\pi>0`$.

For collinear rows perturb each by $`\eta_i`$ times a fixed unit vector perpendicular to their line. If $`q_*`$ is the value of $`q`$ there, the second derivative is

```math
-\frac{q_*}{\pi}\sum_i\frac{\eta_i^2}{r_i}
+\frac12\sum_{\text{occupied rays }J}\left(\sum_{i\in J}\eta_i\right)^2 . \tag{18}
```

Indeed the test direction variation in the force contributes $`q_*/(\pi r_i)`$ times the transverse perturbation by Section 1. The residual variation uses the second moment on the common active region, $`I/2`$ for the same ray and zero for opposite rays. Differentiation follows by the ReLU Lipschitz bound and the finite second moment. With a single occupied ray and $`q_*>0`$ choose two entries $`1,-1`$. Here $`q_*=|\sin(t-a)|+|\sin(t+a)|`$ for any collinear configuration on that line. It vanishes only on the teacher line at $`\alpha=\pi`$. With both bisector rays occupied, $`q_*=2\sin a`$ and $`P(\pi)\le 2\sin a/\pi<2q_*/\pi`$, so perturb just one row on the negative ray. All these points also have positive curvature under common rescaling by radial stationarity.

### Curvature on the asymmetric branch

For two rays the full four-dimensional Hessian is nonsingular along this branch. Here are details relating the force Jacobian to (16). In smooth polar coordinates take the four scalar force components at the two occupied directions. The inner and exterior vector moment residuals are invertible linear combinations of them, since they are proportional to $`F_R-F_L`$ and $`-F_L-F_R`$ by Section 1. Testing each against its two endpoint normals is invertible since $`S>0`$. The defect formulas then replace the moment residuals by the two differences between actual endpoint values and prescribed inner values, and the two differences from prescribed exterior values. Indeed the multiplying matrices have diagonals $`h,h`$ or $`k,k`$ and off-diagonals $`S`$, both invertible. The actual endpoint values depend on the masses by the invertible map with off-diagonal entries $`-S`$ and diagonal zero. Subtract the exterior pair from the inner pair. This leaves an angular system independent of the masses, equivalent by the sum and difference, scaling and elimination in Sections 5 and 6 to (15). All changes of equations are smooth invertible row operations near a root, so their derivatives preserve rank there. The change from the two angles to $`(h,w)`$ at fixed $`z`$ is nonsingular since $`c=\ell zw`$, $`\ell z>0`$. By (16) the angular block has rank two. The force is the negative Cartesian gradient and the polar coordinate change is nonsingular, proving the Hessian assertion.

The unique graph over $`(0,z_c)`$ is continuous by local smoothness. At the limit $`z_c`$ the two rows have strictly negative curvature in the negative-ray variation of (18). The other transverse coefficient $`1/2-2\sin a_c/(\pi P(0))`$ vanishes because $`(\pi-a_c)\cos a_c=\sin a_c`$. Only the strictly negative direction is needed at the limit. By continuity this persists nearby. A continuous nonsingular symmetric matrix on a connected interval cannot change the number of negative eigenvalues, so a negative direction exists everywhere on the branch. For a splitting, distribute the perturbation of each merged row in the same positive proportions as its masses. The loss along the resulting straight line is identical by homogeneity. At the other end the two limiting rows are nonzero and the limiting Hessian is positive semidefinite as proved next. By continuity its least eigenvalue must be zero.

### Single teacher ray at the antipodal endpoint

Rotate so the teacher is $`|x_1|`$ and the occupied ray is $`e_1`$ with mass one. Since $`q_*=0`$, the full Hessian is positive semidefinite. In fact for arbitrary variations $`\delta w_i`$ the second derivative is $`\frac12|\sum_i\delta w_i|^2`$ by the same force differentiation as (18). Radial variations increase the loss in some directions.

Partition the rows into two nonempty groups of masses $`p,q=1-p`$. If necessary perturb the masses arbitrarily little along the stationary set so $`p\ne q`$. Within the groups split the perturbed aggregate vectors $`(p,\epsilon),(q,-\epsilon)`$ proportionally. Write $`g`$ for the change in the student. The identity $`s(t)-s(-t)=t`$ shows $`g`$ is even under simultaneous input reversal. On $`x_1\ge0`$ it equals $`(\epsilon x_2-q x_1)_++(-\epsilon x_2-p x_1)_+`$ for $`\epsilon>0`$. Thus the loss change is $`\tfrac12\mathbb E[g^2-|x_1|g]`$. On the right semicircle set $`t=x_1/|x_2|`$ separately in each quadrant. The change becomes

```math
\frac1\pi\sum_{b\in\{p,q\}}\int_0^{\epsilon/b}
\frac{(\epsilon-bt)^2-t(\epsilon-bt)}{(1+t^2)^2}\,dt
=\frac{\epsilon^3}{6\pi}\left(\frac2p+\frac2q-\frac1{p^2}-\frac1{q^2}\right)+O(\epsilon^5).
```

This expansion follows by rescaling $`t=\epsilon y`$ on fixed bounded intervals. The parenthesis is $`-(p-q)^2/(p^2q^2)<0`$. Even if the original masses were equal there are therefore points of lower loss arbitrarily close, by first varying the masses at constant loss. This proves the saddle assertion. Since local minima must pass the nonzero gradient and zero-row directional tests, the classification proves the local minimum claim.

## Numerical evidence (separate from the proof)

Bisection gives $`\alpha_c\simeq127.521476444374^\circ`$. The following values use the reflected representative with positive angles measured from the bisector, sorted increasingly. The last column is the least Cartesian Hessian eigenvalue for two rows.

| $`\alpha`$ in degrees | Angles in degrees | Masses | $`L/C`$ | Least eigenvalue |
|---:|---:|---:|---:|---:|
| 127.53 | 0.08895, 179.99994 | 1.141953, 0.257845 | 0.3624533 | -1.71247 |
| 130 | 13.76346, 178.34735 | 1.117334, 0.269824 | 0.3792863 | -1.29246 |
| 140 | 34.52897, 165.90614 | 1.023712, 0.296321 | 0.4332938 | -0.69768 |
| 150 | 46.11975, 151.44696 | 0.930444, 0.313554 | 0.4682874 | -0.43856 |
| 160 | 55.90844, 136.08984 | 0.829390, 0.335128 | 0.4887169 | -0.23940 |
| 175 | 73.48713, 109.28896 | 0.638701, 0.403043 | 0.4996542 | -0.02134 |
| 179 | 82.60181, 97.92111 | 0.555498, 0.452906 | 0.4999938 | -0.00142 |

The floating-point checks in [`sim/angle_check.py`](sim/angle_check.py) solve (2), test the closed-form forces before and after splitting, compare loss ratios to a direct root search, and use centered differences of the Cartesian gradient with step $`10^{-6}`$ followed by Jacobi diagonalization. They also test the additional single-ray roots and compare the normalized equations with the endpoint formulas at 250 parameter triples away from the solution branch. Only the rational enclosures in Section 7 enter the proof.
