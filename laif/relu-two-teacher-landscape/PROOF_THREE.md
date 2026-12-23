# A spurious minimum for three ReLU teachers at every width

## Statements

Write $`u(t)=(\cos t,\sin t)`$ and $`v(t)=u'(t)`$. Let the input in $`\mathbb R^d`$, $`d\ge2`$, be rotation invariant with $`\mathbb E|x|^2=d`$. Put $`\sigma(y)=\max(y,0)`$ and

```math
 f_T(x)=\sum_{y\in T}\sigma(y\cdot x),\qquad
 f_W(x)=\sum_{i=1}^m\sigma(w_i\cdot x),\qquad
 L(W)=\tfrac12\mathbb E(f_T-f_W)^2 .
```

Teachers are a list, so multiplicities count. Embed the displayed plane isometrically in the input space. All angles below are in radians.

**Theorem.** Put $`A=2\pi/3`$. For every $`0<a<A`$ and $`T=(u(-a),u(0),u(a))`$ the following hold.

1. **Stationarity.** There is a smooth branch of width-three critical points
   $`W=(s u(b),s u(-b),r u(\pi))`$ with
   $`0<b<\min(a,\pi-a,\pi/2)`$, $`s>0`$, $`0<r<1`$, and $`s\sin b>\sin a`$. Its loss is positive. As $`a\downarrow0`$,
   $`b/a\to4/5`$, $`s\to3/2`$, and $`r\sim 58a^3/(375\pi)`$. At $`a=A`$ the branch extends from the left to $`b=\pi/3`$, $`s=r=1`$, an exact fit.
2. **Stability.** The Cartesian Hessian at width three is positive definite. The point is a strict spurious local minimum.
3. **All widths.** Distribute the third length in any positive proportions among $`m-2`$ rows on its ray. For every $`m\ge3`$ this gives a spurious local minimum with the same loss. For $`m>3`$ the Hessian kernel consists precisely of the $`m-3`$ radial redistributions with fixed sum. Locally these redistributions give the entire set of points of equal minimum value.
4. **Dimension.** The same statements hold in every $`d\ge3`$, including strictness at width three and the precise kernel after splitting.
5. **Openness.** For each fixed $`a,d`$ there is a single open neighbourhood of the teacher triple in $`(\mathbb R^d)^3`$ on which the strict width-three minimum continues as a $`C^1`$ function of the teachers. Every positive split of its continued third row has the properties in assertion 3 simultaneously for every $`m\ge3`$. The teachers can vary in length and direction, including out of the plane.
6. **More teachers.** For each $`k>3`$ there are open sets of $`k`$ distinct teacher directions with positive lengths inside any prescribed open cone of positive aperture, giving spurious local minima for every $`m\ge k`$. The examples allow the additional teachers to be arbitrarily short. For each fixed $`k,d`$ and cone, a single open set of teacher vectors works for all those widths. Each split has its own neighbourhood of local minimality in student space.

Here spurious means that the loss is above the global minimum. In every assertion about spurious minima the global minimum is zero, since there are at least as many student rows as teachers. One can copy the teachers and use zero rows or positive splits.

## 1. Kernel, force and curvature

Expectations of degree-two positively homogeneous integrands agree with those for a standard Gaussian. Indeed angular averaging leaves the second radial moment as the only distributional factor. For integrands depending only on the projection to a plane, the projected Gaussian has second radial moment two. Thus the expectation is $`1/\pi`$ times the unit-circle integral. These observations also handle an atom at zero.

For two nonzero vectors $`w,y`$ let $`g\in[0,\pi]`$ be their angle and $`e=w/|w|`$. Integration in their plane gives

```math
 2\pi\,\mathbb E[\mathbf1_{w\cdot x>0}x\,\sigma(y\cdot x)]
 = |y|\sin g\,e+(\pi-g)y,\qquad
 \mathbb E[\sigma(w\cdot x)\sigma(y\cdot x)]=\frac{|w||y|}{2}K(g),
```



```math
 K(g)=\frac{\sin g+(\pi-g)\cos g}{\pi}.
```

For the first identity take $`e=u(0)`$ and $`y=|y|u(g)`$ and integrate $`2|y|\cos(t-g)u(t)`$ from $`g-\pi/2`$ to $`\pi/2`$. Orthogonal components vanish by symmetry. Dotting with $`w`$ gives the second identity.

The kernel is jointly $`C^2`$ away from zero vectors, including parallel and antiparallel pairs. Near parallelism subtract the smooth dot-product term $`w\cdot y/2`$. Near antiparallelism use the kernel itself. In both cases the remaining angular numerator is $`B(\delta)=\sin\delta-\delta\cos\delta`$ with $`\delta`$ the small angle to the nearer line. If $`z=e\mp y/|y|`$ is the corresponding chord, $`\delta=2\arcsin(|z|/2)`$. The numerator is $`|z|^3`$ times a smooth function of $`|z|^2`$. The first two derivatives of $`|z|^3`$ extend continuously at zero. Expanding the loss into pairwise kernels proves the claimed regularity also at all positive splits.

Write $`R_x=f_T(x)-f_W(x)`$ and use the scaled force
$`F(e)=2\pi\mathbb E[R_x\mathbf1_{e\cdot x>0}x]`$. Then $`2\pi\nabla_i L=-F(e_i)`$, $`e_i=w_i/r_i`$, $`r_i=|w_i|`$. Differentiation under the expectation for the first derivative follows by domination by a constant times $`|x|^2`$. A nonzero gate vector has a null switching hyperplane off the origin, and the integrand vanishes at the origin. For coplanar data define

```math
 q(t)=\sum_{y\in T}|y\cdot v(t)|-\sum_j|w_j\cdot v(t)|.
```

With all rows nonzero and in the plane, decompose each variation into its in-plane and perpendicular parts. The quadratic form of $`2\pi\nabla^2 L`$ is

```math
 2\pi\mathbb E\left(\sum_i\mathbf1_{w_i\cdot x>0}h_i\cdot x\right)^2
 -\sum_i\frac{q(t_i)}{r_i}\left(2(h_i\cdot v(t_i))^2+|h_i^\perp|^2\right).
 \tag{1}
```

The square comes from varying the residual. For the other term, freeze the residual and differentiate the test gate via the first kernel identity. For a single feature $`y`$ and a tangent displacement $`\eta`$ of $`e`$, put $`p=y/|y|-(\cos g)e`$. The derivative dotted with $`\eta`$ is
$`|y|(\sin g\,|\eta|^2+(p\cdot\eta)^2/\sin g)`$ by differentiating $`\cos g`$. Indeed differentiating the first identity cancels the components along $`e`$, leaving $`|y|(\sin g\,\eta+p(p\cdot\eta)/\sin g)`$. Since $`|p|=\sin g`$, the derivative extends by zero at collinearity. The force is constant on rays, and the gate derivative in row coordinates contributes a factor $`1/r_i`$. In the plane $`p=\pm\sin g\,v(t_i)`$, giving (1) after signed summation.

For later use the planar gate blocks of the square in (1) are

```math
 G_{ij}=(\pi-g_{ij})I_2+\sin g_{ij}
 \begin{pmatrix}
 \cos(t_i+t_j)&\sin(t_i+t_j)\\
 \sin(t_i+t_j)&-\cos(t_i+t_j)
 \end{pmatrix}.
 \tag{2}
```

Indeed integrate $`2u(t)u(t)^T`$ over the intersection of the two active semicircles, of length $`\pi-g_{ij}`$ and midpoint $`(t_i+t_j)/2`$ modulo $`\pi`$. Each perpendicular coordinate has gate entries $`\pi-g_{ij}`$ by Gaussian independence. The perpendicular Gaussian coordinates are centered, independent of the plane and mutually independent, so every mixed gate block vanishes. The residual term in (1) is already diagonal between these subspaces. Coincident gates give $`\pi I_d`$ and opposite gates give zero in the gate square.

## 2. A scalar equation

Work in $`0<b<\min(a,\pi-a,\pi/2)`$. Set $`c=\cos b`$, $`D=s\sin b-\sin a`$. Then
$`q(\pi)=-2D`$ and $`q(b)=(1-r)\sin b-2Dc`$ by adding the absolute sines. Reflection reduces stationarity to the two components at $`b`$ and the radial component at $`\pi`$. The force identity gives

```math
\begin{aligned}
 F_x(u(b)) &= q(b)c+\pi-b+2(\pi-a)\cos a-2(\pi-b)sc+br,\\
 F_y(u(b)) &= q(b)\sin b-2bD,\\
 -F_x(u(\pi)) &= 2B(a)-2sB(b)-\pi r .
\end{aligned} \tag{3}
```

For example the two outside teachers at the first gate have coefficients $`\pi-a+b,\pi-a-b`$ multiplying their vectors. The two student coefficients are $`\pi,\pi-2b`$. At the last gate the teacher at zero contributes nothing. Perpendicular forces vanish.

Use the entire functions, with removable values filled in,

```math
 U(x)=\frac{\sin x}{x},\qquad J(x)=\frac{U(x)-\cos x}{x^2},\qquad
 N(x)=\frac{1-U(x)}{x^2}.
```

Thus $`B(x)=x^3J(x)`$ and $`U(0)=1`$, $`J(0)=1/3`$, $`N(0)=1/6`$. Put $`t=b/a`$, abbreviate $`U=U(b)`$, and define

```math
 P=1+Uc,\quad d_0=\frac{U}{2P},\qquad s_0=\frac{U(a)}{tU}+d_0 .
```

The vertical equation in (3) gives
$`2D(b+\sin b\,c)=(1-r)\sin^2 b`$. Hence $`s=s_0-rd_0`$. Substituting into the last equation gives the following explicit elimination and remaining scalar equation.

```math
\begin{aligned}
 R &=\frac{2(J(a)-t^3J(b)s_0)}{\pi-2b^3J(b)d_0},&
 r&=a^3R,& s&=s_0-rd_0,\\
 h&=2(1-r)d_0,& 2D&=bUh,& q(b)&=bh,\\
 E(a,t)&=bhc+\pi-b+2(\pi-a)\cos a-2(\pi-b)sc+br=0 .
\end{aligned} \tag{4}
```

Here $`R`$ denotes a rescaled length. In the stated sector $`0<d_0\le1/2`$ and $`0<B(b)<1`$ by $`B'(b)=b\sin b`$, so the denominator is positive. The formulas extend regularly to $`a=0`$ at positive $`t`$. For $`a>0`$, $`0<r<1`$ implies $`h>0`$, $`s>0`$ and $`2D>0`$.

At any root in this sector with $`0<r<1`$, $`q(\pi)<0`$ proves positive loss directly. Equality in mean square would imply equality on the entire sphere by continuity and angular averaging, whereas $`q(\pi)`$ is the sum of residuals at $`v(\pi)`$ and $`-v(\pi)`$.

## 3. Positive definiteness reduced to scalar inequalities

All blocks below use the scale $`2\pi`$ in (1). Define

```math
 H=h/s,\qquad V=4N(2b),\qquad
 p=bP=b+\sin b\,c,\qquad n=b^3V=b-\sin b\,c.
```

Reflection in the horizontal axis accompanied by exchange of rows 1 and 2 preserves the Hessian. In either parity take the first two variations to be $`(x,y)/\sqrt2`$ and $`\pm(x,-y)/\sqrt2`$. Take the last variation to be $`(z,0)`$ in even parity and $`(0,z)`$ in odd parity. From (1) and (2) the blocks are

```math
 \begin{pmatrix}
 2\big[\operatorname{diag}(l_1,l_2)-bH v(b)v(b)^T\big]&\sqrt2\,j\\
 \sqrt2\,j^T& L_3
 \end{pmatrix},\qquad
 \begin{array}{c|c|c|c}
 & (l_1,l_2)&j^T&L_3\\ \hline
 +&(\pi-n,p)&(n,-\sin^2 b)&\pi\\
 -&(n,\pi-p)&(-\sin^2 b,p)&\pi+4D/r
 \end{array} . \tag{5}
```

In fact $`G_{12}`$ is diagonal with entries $`\pi-2b\pm\sin(2b)`$, while $`G_{13}`$ has diagonal $`n,p`$ and off-diagonal $`-\sin^2 b`$. This gives the table including the factors from the normalized pair. For this reduction assume $`s,r,D>0`$ in the open sector. The last pivot is positive in both cases. For the odd inverse pivot use

```math
 Z=a^2R,\qquad T_0=\frac{Z}{\pi Z+2tUh}=\frac1{\pi+4D/r}.
```

The first expression cancels a factor $`a`$ and extends to zero. Divide the Schur complement by two. In even parity it equals
$`\left(\begin{smallmatrix}X&b^2 M\\b^2 M&bY\end{smallmatrix}\right)`$ with

```math
 X=\pi-n-b^3HU^2-n^2/\pi,\quad
 Y=P-Hc^2-b^3U^4/\pi,\quad
 M=HUc+nU^2/\pi .
```

In odd parity it equals
$`\left(\begin{smallmatrix}b^3 X&b^2 M\\b^2 M&Y\end{smallmatrix}\right)`$ with

```math
 X=V-HU^2-bU^4T_0,\quad
 Y=\pi-p-bHc^2-p^2T_0,\quad
 M=HUc+U^2pT_0 .
```

These follow by subtracting $`jj^T/L_3`$ from the bracket in (5). The two determinants of the half Schur complements are $`b(XY-b^3M^2)`$ and $`b^3(XY-bM^2)`$ respectively. Since $`b>0`$, the tests for positive definiteness are

```math
 \begin{array}{ll}
 + : & X>0,\quad XY-b^3M^2>0,\\
 - : & X>0,\quad XY-bM^2>0 .
 \end{array} \tag{6}
```

For each perpendicular coordinate the block entries are
$`\pi-g_{ij}-\delta_{ij}q(t_i)/r_i`$. The antisymmetric eigenvalue is $`b(2-H)`$, and the normalized symmetric pair and last row give

```math
 \begin{pmatrix}
 2(\pi-b)-bH & \sqrt2 b\\
 \sqrt2 b & \pi+2D/r
 \end{pmatrix}.
```

The last pivot is at least $`\pi`$ for $`D\ge0`$, so the subtraction from the first diagonal entry in its Schur complement is at most $`2b^2/\pi`$. Sufficient tests are

```math
 2-H>0,\qquad 2(\pi-b)-bH-2b^2/\pi>0 . \tag{7}
```

## 4. Existence and verification on the full interval

**Finite interval lemma.** Write $`a_0=A-1/100`$.

* On $`[0,a_0]`$ there is a partition into closed intervals with disjoint interiors. For each interval $`I`$ there is a bracket $`[l,u]\subset[0.48,0.84]`$ with $`E(I,l)<0<E(I,u)`$. Throughout $`I\times[l,u]`$ one has
  $`E_t>0`$, $`a+b<\pi`$, $`2b<\pi`$, $`R,s>0`$, $`r<1`$, and (6), (7).
* On $`[a_0,A]`$ use $`t=1/2+(A-a)z`$ with $`0.36\le z\le0.53`$. The derivative of $`E(a,t)`$ with respect to $`a`$ at fixed $`z`$ is positive on the lower face $`z=0.36`$ and negative on the upper face $`z=0.53`$. The corresponding derivative of $`r`$ is positive throughout. Also $`E_t>0`$, $`t<1`$, $`2b<\pi`$, $`R,s>0`$ and (6), (7) hold throughout.
* At every join, $`E_t>0`$ on the hull of the two adjacent brackets at the join.

### Why these checks suffice, including both endpoints

At $`a=0`$, (4) gives $`s=1/t+1/4`$ and $`E=\pi(5/2-2/t)`$. The unique root is $`4/5`$. At this root $`P=2`$, $`d_0=1/4`$, $`s=s_0=3/2`$, and

```math
R=\frac{2}{3\pi}\left(1-\left(\frac45\right)^3\frac32\right)
 =\frac{58}{375\pi}.
```

Also $`h=1/2`$, $`H=1/3`$, $`V=2/3`$, $`p=n=Z=0`$, $`T_0=0`$ and both values of $`M`$ are $`1/3`$. The even limiting $`(X,Y)`$ is $`(\pi,5/3)`$ and the odd one is $`(1/3,\pi)`$. Thus the rescaled determinant tests stay strict at the collapsed end. These are limits of the rescaled expressions. The actual limiting student has a zero row and gives an exact fit to three coincident teachers.

At $`a=A`$, $`t=1/2`$, the student vectors are exactly the negatives of the three teacher vectors up to permutation. Their sum is zero, so $`\sigma(y)-\sigma(-y)=y`$ gives equality of the functions. Equivalently $`s=r=1`$ solves (3) by continuity, and the elimination remains nonsingular. Thus $`E=0`$ and $`r=1`$ at the common endpoint of all the $`z`$ curves. At fixed $`z`$ the derivative operator is $`\partial_a-z\partial_t`$. For $`G=E,r`$ one has

```math
 G(a,1/2+(A-a)z)=G(A,1/2)-
 \int_a^A (G_a-zG_t)(x,1/2+(A-x)z)\,dx .
```

Thus for $`a_0\le a<A`$ the lower face has $`E<0`$, the upper has $`E>0`$, and $`r<1`$ throughout the curved region. At $`A`$ the bracket is the singleton $`\{1/2\}`$. The geometry follows from
$`\pi-a-b=(A-a)(3/2-az)>0`$ for $`a_0\le a<A`$, since $`0.53A<3/2`$.

For $`a<A`$ the intermediate value theorem and $`E_t>0`$ give exactly one root in each specified bracket. At each common boundary the hull contains both roots and $`E`$ is strictly increasing on it, so they agree. The root is interior to each positive-width bracket by the strict face signs. On the cap the faces vary continuously and squeeze the root to $`1/2`$ at $`A`$. By the implicit function theorem the roots form a smooth branch, with smooth one-sided extensions from the analytic formula (4) at both ends. This proves the claimed limits. The signs in (4), the sector conditions, and (6), (7) prove assertions 1, 2 and the width-three part of 4.

### Proof of the finite lemma by rational arithmetic

Use integer interval endpoints in units of $`1/S`$, $`S=10^{48}`$. The following finite calculation, implemented by the default command **python3 sim/three_certify.py** with assertions enabled, gives 117 accepted main intervals and one cap. All constants written as finite decimals are rational.

1. For sums and differences use endpoint arithmetic. For products take the extreme endpoint products and round outwards. For division by a positive interval multiply by its outward reciprocal, checking strict positivity before inversion. Division by a positive integer can round the two quotients directly. Use
   $`[3141592653589793238,3141592653589793239]\,10^{-18}`$ for $`\pi`$. The program verifies this enclosure with the first 16 terms and the next-term bound for both arctangents in $`16\arctan(1/5)-4\arctan(1/239)=\pi`$ (if $`\theta=\arctan(1/5)`$ then $`\tan(2\theta)=5/12`$ and $`\tan(4\theta)=120/119`$, so $`4\theta-\arctan(1/239)`$ is in $`(0,\pi/2)`$ and has tangent one).
2. In order $`\cos x,U(x),N(x),J(x)`$ use Horner evaluation in $`x^2`$ for $`i=0,\ldots,32`$ with coefficients

```math
 (-1)^i\left(\frac1{(2i)!},\frac1{(2i+1)!},
 \frac1{(2i+3)!},\frac{2i+2}{(2i+3)!}\right).
```

   For derivatives use the differentiated polynomials, evaluating the series with coefficients $`2i`$ times the original ones for $`i\ge1`$ in descending order, followed by multiplication by $`x`$. Add $`[-1,1]/S`$ to either result for the tail. For $`0\le x\le4`$ the omitted series alternate with decreasing magnitudes (compare consecutive factorials starting at $`i=33`$). The first omitted term for either evaluation is bounded by $`70\cdot4^{66}/66!<1/S`$. The value arguments lie in $`[0,\pi]`$. Even after rounding, $`a<2.1`$ and $`b<1.77`$ in the search, and $`2b`$ is used only after its sector test against the lower bound for $`\pi`$. All four functions decrease there. Indeed $`U(x)=\int_0^1\cos(tx)\,dt`$, $`J(x)=\int_0^1t^2 U(tx)\,dt`$ by integration, and $`N(x)=\int_0^1t J(tx)\,dt`$ by the series. Thus for values use endpoint evaluations. For derivatives evaluate on the whole interval. Propagate value and derivative pairs by the ordinary sum, product and quotient rules, using $`(f/g)'=(f'-(f/g)g')/g`$.

3. Evaluate (4) in the displayed order with $`b=at`$. For the stability test require $`R,s>0`$ everywhere and $`r<1`$ on the main intervals. On the upper cap the derivative test already proves $`r\le1`$ on the curved domain, so intersect the enclosure for $`h`$ with $`[0,\infty)`$ there. Compute $`P,V,H,Z,T_0,n,p`$ and test (6), (7) by strict lower bounds. For the upper cap use the whole rectangle $`[a_0,A]\times[1/2,1/2+(A-a_0)0.53]`$ for these enclosures, applying the intersection only for the curved domain. Use the same rectangle for $`E_t`$ and the sector bounds $`t<1`$, $`2b<\pi`$. For each of the three fixed-$`z`$ derivative tests use the pair $`(a,1)`$ and construct $`t`$ by its displayed formula with constant $`z`$, once for each endpoint and once for the full $`z`$ interval. Check $`0.53A<3/2`$.
4. For the main interval, use the upper endpoint of the enclosure for $`a_0`$ as right limit. Starting with the entire interval, try the procedure below. On failure bisect $`I`$ at its grid midpoint and process the right child first. All midpoints round down on the grid. A strict sign means a sign of the whole interval evaluation, denoted by negative or positive below.

        L = 0.48, Uright = 0.84
        require E(I,L) negative and E(I,Uright) positive
        left = L, right = Uright
        repeat 13 times
            m = midpoint(left,right)
            if E(I,m) negative
                L = left = m
            else if E(I,m) positive
                Uright = right = m
            else
                right = m
        left = right, right = Uright   (simultaneous)
        repeat up to 13 times while Uright - L > 1/8000
            m = midpoint(left,right)
            if E(I,m) positive
                Uright = right = m
            else
                left = m
        bracket = [L,Uright]
        require a+b < pi and 2b < pi on I times bracket
        require the stability test and E_t > 0 on I times bracket
        accept

   Only signed evaluations ever update the retained faces. In the search (4) defines an auxiliary expression on a larger domain. Only the accepted boxes need the geometric interpretation. Evaluate $`E_t`$ with input derivatives $`(0,1)`$ for $`(a,t)`$.

5. At each acceptance check $`E_t>0`$ on the hull with the preceding accepted bracket at their common boundary. For the first acceptance use the upper cap rectangle's $`t`$ interval and the entire enclosure for $`a_0`$ as the join angle. Check adjacency and arrival at zero. Require every denominator tested for inversion to have strictly positive lower endpoint. Before each subdivision require fewer than 50000 intervals visited and width greater than $`10^{-8}`$.

The face, derivative, sector, stability and adjacency comparisons above all succeed. The main recursion visits 233 intervals, of which 116 are bisected. Every pair of children covers its parent and meets at a single endpoint. The rightmost accepted interval has width larger than the rounding uncertainty in $`a_0`$ by the subdivision bound. Restrict it to end at the exact $`a_0`$. All its bounds survive restriction, and the join test includes that exact angle and both brackets. This gives the partition in the lemma.

## 5. Splitting a nonzero row

The following argument also applies to noncoplanar teachers. At a local minimum with all student and teacher rows nonzero select a row $`w`$ with unit direction $`e`$. Freeze the residual there and let $`B_w`$ denote the Hessian at $`w`$ of the function

```math
 y\longmapsto -\mathbb E[R_x\,\sigma(y\cdot x)].
```

It is continuous in the configuration by the kernel regularity. It annihilates $`w`$ by homogeneity. Suppose $`B_w`$ is positive definite on $`e^\perp`$. In the planar setting this is precisely $`q<0`$ by (1), and the same sign suffices for planar configurations in higher dimensions. For the theorem, (4) gives $`q(\pi)=-2D<0`$, so the third row has this property in every dimension.

Split $`w`$ into $`N`$ rows $`\lambda_i w`$ with $`\lambda_i>0`$, $`\sum_i\lambda_i=1`$. Denote the other rows by $`Y`$. Near the split use coordinates

```math
 y=\sum_i y_i,\qquad
 p_i=\frac{e\cdot y_i}{e\cdot y},\qquad
 z_i=y_i-p_i y .
```

Thus $`\sum p_i=1`$, all $`p_i>0`$, $`z_i\perp e`$ and $`\sum z_i=0`$. These are smooth coordinates with inverse $`y_i=p_i y+z_i`$, keeping $`e`$ fixed. At $`z=0`$ the split loss equals the merged loss at $`(Y,y)`$ for **every** nearby $`Y,y,p`$. Its derivative in $`z`$ is zero there because all split gates coincide and the variations sum to zero.

At the specified split the second derivative in the $`z`$ variables on this constrained space is

```math
 \sum_i \lambda_i^{-1} z_i^T B_w z_i .
```

Indeed the gate square vanishes, and the Hessian of a degree-one homogeneous function scales by the inverse length factor. This is positive definite. By continuity it is bounded below by a positive constant times $`\sum|z_i|^2`$ in a neighbourhood for this fixed split. Integrating twice along the segment from zero to $`z`$ shows that the split loss is at least the merged loss plus a positive multiple of $`\sum|z_i|^2`$. Local minimality follows, even without a nonsingular merged Hessian. If the merged minimum is strict, equality locally requires the original $`Y,y`$ and $`z=0`$, leaving exactly the proportions free.

For the theorem the merged Hessian is positive definite. In the new coordinates the mixed second derivatives involving $`z`$ vanish at $`z=0`$ by the identically zero first derivative there. The restriction to $`z=0`$ is independent of $`p`$. At a critical point the Hessians in smooth coordinates are congruent, so the only kernel directions change $`p`$ with zero total change. A change $`(\delta p_i)`$ gives variations $`\delta p_i w`$ with $`\sum_i\delta p_i=0`$. Taking $`N=m-2`$ proves assertions 3 and 4.

**Boundary of the proportion simplex.** At any configuration with positive loss, stationary nonzero rows and at least one active row, a zero row admits strict descent. Indeed, radial stationarity of every active row gives $`\mathbb E[R_x f_W(x)]=0`$, so

```math
 \sum_{v\in T}\mathbb E[R_x\sigma(v\cdot x)]=\mathbb E R_x^2>0.
```

Choose a teacher $`v`$ with positive summand $`C`$. Changing a zero row to $`\tau v`$ for $`\tau>0`$ changes the loss by $`-\tau C+\tau^2|v|^2/4`$, strictly negative for sufficiently small $`\tau`$. This argument uses only one-sided variations.

In fact the loss is nondifferentiable in that row. A linear directional derivative would force $`\mathbb E[R_x|v\cdot x|]=0`$ for every $`v`$ by adding the derivatives in opposite directions. The even part of $`R_x`$ is a linear combination of such absolute values and is orthogonal to the odd part. Hence its squared norm would vanish. The remaining odd part has the form $`p\cdot x`$ by the ReLU identity. At any active student row $`w`$, the force would then equal $`\pi p`$ by central symmetry and isotropy. Stationarity would imply $`p=0`$, contradicting positive loss.

## 6. Openness and additional teachers

Fix $`a`$ in the open interval and fix the dimension. The width-three student gradient is jointly $`C^1`$ in the nonzero student and teacher vectors. Its student derivative is invertible by (5) to (7). The implicit function theorem therefore continues the critical point to all triples in an open neighbourhood. Positive definiteness, positive loss and positivity of $`B_w`$ on the complement of the continued third row persist by continuity (use a local orthonormal frame). All conditions hold on one teacher neighbourhood chosen at width three. For every teacher list there, every finite width and every positive proportion vector, Section 5 gives a local minimum with the stated kernel. Its student neighbourhood may depend on all these choices.

For any desired cone choose an interior unit direction as $`u(0)`$ and take $`a>0`$ small enough to place the three directions strictly inside it. The neighbourhood can be shrunk to keep them there. For $`k>3`$ choose $`k-3`$ more distinct unit directions inside, avoiding the first three. Add their ReLU features with scalar coefficients $`\epsilon_j`$. Allow real coefficients in the continuation argument. The loss is polynomial in them with jointly $`C^2`$ kernel coefficients near the chosen nonzero vectors. At $`\epsilon=0`$ the same width-three implicit function theorem applies. Hence all sufficiently small positive coefficients preserve the three open conditions. For these coefficients the added features are precisely teachers with vectors $`\epsilon_j u_j`$ by positive homogeneity. Polar coordinates give an open neighbourhood of these nonzero vectors by varying the coefficients and unit directions near the selected values. Shrink the neighbourhood to preserve distinctness and cone membership. The width-three conditions hold throughout this open set before choosing a width or proportions. For each such teacher list, split the continued third student row into $`m-2`$ parts. This works locally for every $`m\ge3`$. For **every $`m\ge k`$** the original $`k`$ teacher vectors themselves provide a zero-loss competitor with any surplus width supplied by splits, proving spuriousness as claimed.
