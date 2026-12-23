# The interpolation rate for two narrow groups of incoming offsets

## Theorem R

Let $`m\ge1`$ be an integer and let $`x`$ have a rotation-invariant law on $`\mathbb R^2`$ with $`\mathbb E|x|^2=2`$. Write

```math
\begin{gathered}
s(z)=\max(z,0),\quad f^*(x)=s(x_1)+s(x_2),\quad
f_W(x)=\sum_{i=1}^m s(w_i\cdot x),\quad R=f^*-f_W,\\
L(W)=\tfrac12\mathbb E R^2,\qquad L_0=L(0)=\tfrac12(1+1/\pi),\\
T=e_1+e_2,\quad b=\sqrt2,\quad e=T/b,\quad f=(e_1-e_2)/b,\quad
s_0=b(3/4+1/\pi),\quad \lambda=b/s_0.
\end{gathered}
```

In original time $`\tau`$ a nonzero row satisfies

```math
\frac{dw_i}{d\tau}=F_W(w_i),\qquad
F_W(u)=\mathbb E[R(x)\mathbf1_{\{u\cdot x>0\}}x].
```

Solutions are locally absolutely continuous, and a row that reaches zero stays there (absorbing solutions in the sense of [P] below). Use the normalization

```math
t=m\tau/\pi,\qquad n_i=mw_i,\qquad
\dot n_i=G(n_i),\quad G=\pi F_W,\qquad
f_W(x)=\overline{s(n_i\cdot x)},
```

where a bar averages over all rows. For labels $`Z_i`$ prescribe, as $`t\to-\infty`$,

```math
n_i=s_0e+e^{\lambda t}(Z_i-\bar Z)f+o(e^{\lambda t}).
\tag{1}
```

Multiplying all centered offsets by the same positive constant only translates time. In particular (1) gives original row coefficients $`(Z_i-\bar Z)/m`$ at exponent $`m\lambda/\pi`$. A constant sample gives the stationary collapse.

Let the labels be independent with common symmetric law $`\kappa`$ supported on
$`[-1-a,-1+a]\cup[1-a,1+a]`$, where $`0\le a\le10^{-17}`$. For every sample the incoming solution exists uniquely and has a limit $`W`$ in original row units. For an independent copy $`W'`$ define

```math
B(U,V)=\max_{0\le t\le1}L((1-t)U+tV),\qquad
\mathcal B=\frac1{L_0}\min_{\sigma\in S_m}B(W,P_\sigma W'),
\qquad (P_\sigma V)_i=V_{\sigma(i)} .
```

The maximum includes both endpoints. There are absolute $`c,C>0`$ such that

1. With probability at least $`1-Ce^{-cm}`$ every limiting length lies in $`[1/m,5/m]`$, and each row lies on the positive $`e_1`$ ray for $`Z_i>0`$ and the positive $`e_2`$ ray for $`Z_i<0`$. The proof gives the failure bound $`2e^{-2\cdot10^{-48}m}`$.
2. For every $`m\ge3`$,
   $`c/m\le\mathbb E\mathcal B\le C/m`$.
3. For the equiprobable atoms $`\{-1,1\}`$,
   $`\displaystyle\lim_{m\to\infty}m\mathbb E\mathcal B=(\pi-2)/(4(\pi+1))`$.

The constants $`c,C`$ do not depend on the law $`\kappa`$ in this class. They are not optimized, and the general bounds are asymptotic statements. The lower bound for arbitrary laws requires the qualification on width. At $`m=2`$ any atomless law gives $`\mathcal B=0`$ almost surely. Section 7 gives the formula at this width.

We use [Critical points and convergence for two orthogonal ReLU teachers](PROOF.md), abbreviated [P]. Theorem B of [P] gives convergence to a single global minimum for an absorbing solution incoming from the equal collapse with both transverse signs at arbitrarily early times. Theorem A of [P] identifies the minima as positive coordinate splittings of mass one per axis, allowing zero rows. These applications concern $`m\ge2`$. We give the incoming construction, the uniform estimates and the barrier calculation below.

**Proof.** The balanced two-atom solution supplies a common time at which both groups are close to their teachers. Up to that time we divide deviations by the transverse coordinate of the reference solution. After that time we separate the residual into its projection onto the four teacher gate features and its orthogonal complement. The first part controls motion shared by a group. The second part pulls individual rows toward the axis. Together they give a bound on the remaining path length of each row.

## 1. Angular identities and the incoming solution

For every degree-two positively homogeneous integrand here, averaging over rotations gives

```math
\mathbb E H(x)=\pi^{-1}\int_0^{2\pi} H(u(y))\,dy,\qquad
u(y)=(\cos y,\sin y).
```

This also permits the standard Gaussian law. In particular $`\mathbb E xx^\top=I`$, and $`\mathbb E s(x_j)^2=1/2`$, $`\mathbb E s(x_1)s(x_2)=1/(2\pi)`$, giving $`L_0`$. Differentiation at a nonzero row gives $`-\nabla_{w_i}L=F_W(w_i)`$ by domination by a constant times $`|x|^2`$ and nullity of the gate boundary off the origin.

For fixed residual the gate uses only direction. Put $`v=u'`$, $`D=T-\sum_i w_i`$ and write $`w_i=r_i u(t_i)`$ for nonzero rows. With $`F(y)=F_W(u(y))`$,

```math
\begin{aligned}
F(y)+F(y+\pi)&=\mathbb E[Rx]=D/2,\\
\pi F'(y)&=q(y)v(y),\\
q(y)&=R(v(y))+R(-v(y))
=|\sin y|+|\cos y|-\sum_i r_i|\sin(y-t_i)|.
\end{aligned}
```

Indeed $`R(x)-R(-x)=D\cdot x`$, and differentiating the active semicircle integral moves its two endpoints. Thus the constants are $`c_0=1/2`$ and $`c_1=1/\pi`$. The absolute sines are $`\pi`$-periodic and have derivative jump two at their zeros. Thus modulo $`\pi`$,

```math
q''+q=2\delta_0+2\delta_{\pi/2}-2\sum_i r_i\delta_{t_i}.
```

In orthonormal coordinates from $`B/|B|`$ toward $`A/|A|`$ with included angle $`g\in[0,\pi]`$, product-to-sum integration gives

```math
2\pi\mathbb E[s(A\cdot x)\mathbf1_{\{B\cdot x>0\}}x]
=2|A|\int_{g-\pi/2}^{\pi/2}\cos(y-g)u(y)\,dy
=|A|\sin g\, B/|B|+(\pi-g)A .
```

These identities apply also in the frame $`(e,f)`$. In what follows write $`\langle\cdot,\cdot\rangle`$ and $`\|\cdot\|_2`$ for the **unnormalized** circle integral inner product and norm. Set $`S_n(x)=s(n\cdot x)`$ and $`A_n h(x)=\mathbf1_{\{n\cdot x>0\}}h\cdot x`$. Then $`G(n)=A_n^*R`$, $`A_n^*A_n=(\pi/2)I`$. Gates at angular distance $`\theta`$ differ on arcs of total length $`2\theta`$.

At collapse the closed form gives zero force, since the teacher force in direction $`e`$ is $`(\pi/2)s_0 e`$. Put $`h_i=n_i-s_0e`$, $`\|h\|_\infty=\max_i|h_i|`$. The linearization is

```math
(Jh)_i=\lambda ff^\top h_i-(\pi/2)\bar h.
```

Here we use the direction as argument of the angular functions. The first term comes from $`q(e)=b`$ and angular differentiation, the second from the common gate. The field has Lipschitz derivative uniformly in $`m`$ for $`\|h\|_\infty\le1/4`$. Indeed the test derivative is $`q\,vv^\top/|n|`$, with $`q`$ a sum of absolute projections with averaged student weights. Variation of a source contributes $`-A_{n_i}^*A_{n_j}/m`$ by dominated differentiation. The arc bound makes these matrices Lipschitz with the factor $`1/m`$, since directions are Lipschitz on this ball. Consequently the nonlinear remainder $`N`$ vanishes at zero and satisfies

```math
\|N(h)-N(k)\|_\infty\le C(\|h\|_\infty+\|k\|_\infty)\|h-k\|_\infty .
```

The commuting transverse and averaging projections give $`\|\exp(uJ)\|_\infty\le 2e^{\lambda u}`$ for $`u\ge0`$, since the averaging factor subtracts $`(1-e^{-\pi u/2})\bar h`$. Write $`z_i=(Z_i-\bar Z)f`$, so $`Jz=\lambda z`$. On continuous curves for $`t\le t_0`$ with norm $`\sup e^{-\lambda t}\|h(t)\|_\infty`$ use

```math
h(t)\longmapsto e^{\lambda t}z+
\int_{-\infty}^t e^{(t-s)J}N(h(s))\,ds .
```

On the closed ball of radius 8 in this Banach space the arguments stay in the coordinate ball for sufficiently negative $`t_0`$. The integral has weighted norm and Lipschitz constant bounded by $`C'e^{\lambda t_0}/\lambda`$ by integrating $`e^{\lambda(t-s)}e^{2\lambda s}`$. Since $`\|z\|_\infty<3`$, this is a contraction into the ball for a common $`t_0`$. Its fixed point has remainder $`O(e^{2\lambda t})`$. Variation of constants from $`s\to-\infty`$ recovers this equation from (1), as the propagated little-oh term vanishes. Restricting to an earlier tail if necessary proves uniqueness. Subtracting the contraction equations gives continuous dependence on the labels, which extends through every compact time interval without zero rows by local Lipschitz continuity.

Forward continuation is unique under absorption. Until a hit, $`dL/d\tau=-\sum_i |F_W(w_i)|^2`$ over moving rows and $`|F_W|\le2\sqrt L`$ by Cauchy-Schwarz. Bounded velocities give limits at any finite maximal endpoint. Freeze all newly zero rows and restart the locally Lipschitz equation on the others, using continuity of loss and at most $`m`$ stopped rows. This construction is measurable in the labels. For instance on each fixed active set the lifetime is lower semicontinuous by continuous dependence, and the finite exit state is a limit of states at fractions of the lifetime tending to one. The finite recursion and the subsequent limit at integer times preserve measurability.

For nonconstant samples (1) has both signs at sufficiently negative times. Theorems B and A of [P] give convergence and the asserted splitting description. For constant samples uniqueness gives the collapse. In particular every limit has total length at most two. The same holds on any interpolating segment by convexity, so $`0\le f_W,f^*\le2|x|`$ there and $`\mathcal B\le 4/L_0< 8`$.

## 2. Two groups of identical labels

With exactly two distinct labels, all rows within each group remain identical by permutation symmetry and uniqueness. Both groups must have nonzero limits on distinct teacher rays by Section 1. Hence neither can hit zero. By (1) the two groups initially have opposite transverse signs. The larger label keeps positive transverse coordinate and the smaller keeps negative transverse coordinate at all finite times. Indeed at a first contact with zero transverse coordinate the test direction is $`\pm e`$. The teacher transverse force vanishes there. The closed form gives strictly positive transverse force if the other group is still negative, and strictly negative force if it is positive, precluding a first contact in either case. Simultaneous contact is excluded by local uniqueness backwards on the invariant collinear subspace. Thus with $`k`$ larger labels their limiting original lengths are $`1/k`$ on $`e_1`$, and the others have lengths $`1/(m-k)`$ on $`e_2`$.

For the balanced reference use two labels $`\pm1`$ of weight $`1/2`$. Reflection gives normalized rows $`N_\pm=Xe\pm Yf`$. Write

```math
l=Y/X,\qquad w(u)=(1+u^2)^{-2},\qquad
h_l=\int_0^l w(u)\,du,\qquad h_o=\pi/4+h_1 .
```

On $`X\ge b,\ 0<Y<b`$ the reference satisfies

```math
\dot Y=(b-Y)h_l,\qquad
\dot X=-h_o(X-b)+\int_l^1 u(b-uX)w(u)\,du .
\tag{2}
```

Indeed at angle $`\arctan u`$ from $`e`$ toward $`f`$, $`u\ge0`$, the absolute-projection formula gives $`q=Q(u)/\sqrt{1+u^2}`$ with $`Q=b\max(1,u)-\max(uX,Y)`$. The transverse force at slope zero vanishes by reflection. The longitudinal force at infinite slope is $`\pi(b-X)/4`$ by complementary gates and reflection. Integrating the angular derivative gives transverse force $`\int_0^l Qw`$ and longitudinal force $`\pi(b-X)/4+\int_l^\infty uQw`$. Substitution $`u\mapsto1/u`$ above one gives (2).

The incoming asymptotics start in this region. At $`X=b`$ the longitudinal velocity is positive, and $`b-Y`$ stays positive by its linear equation. Extending the integral down to zero increases it, giving $`\dot X\le-(\pi/2)(X-s_0)`$ since $`h_o+\int_0^1u^2w=\pi/2`$ and the extended expression vanishes at collapse. Integration from the incoming end gives $`X\le s_0`$. Moreover

```math
\dot X\le-h_o(X-b)+(b-Y)/4,
```

since $`uX\ge Y`$ on the integration interval and $`\int_0^1uw=1/4`$. At $`X-b=b-Y`$ this gives $`\dot X+\dot Y<0`$ because $`h_o-h_1=\pi/4`$. Hence $`0\le X-b\le b-Y`$ throughout. As $`h_l\ge l/4\ge Y/8`$, $`Y`$ increases to $`b`$. At the unique time $`t_*`$ with $`b-Y=10^{-17}`$ we have

```math
|N_+-2e_1|,\ |N_--2e_2|\le 2\cdot10^{-17},
\qquad
\int_{-\infty}^{t_*}Y\,dt\le8\log(b\,10^{17})<400 .
\tag{3}
```

## 3. Comparison up to a common time

Let $`\sigma_i=\operatorname{sgn}Z_i`$, $`p=\#\{\sigma_i=+\}/m-1/2`$ and assume $`|p|\le10^{-24}`$. Put $`N_i=N_{\sigma_i}`$ and use the relative displacements

```math
z_i=\frac{n_i-N_i}{Y}+2p f,\qquad
\alpha=\dot Y/Y,\quad A_i=A_{N_i},\quad
L_i=\frac{q_{\rm ref}(N_i)}{|N_i|}v_i v_i^\top ,
```

where $`v_i`$ is a unit perpendicular and $`q_{\rm ref}`$ uses the balanced residual. The common correction $`2p f`$ accounts for centering. From (2),

```math
\frac{q_{\rm ref}(N_i)}{|N_i|}=\frac{b-Y}{X(1+l^2)}
\le\frac{b-Y}{X}\frac{h_l}{l}=\alpha\le1 .
```

Here $`h_l\ge l/(1+l^2)`$ follows by differentiating the right side. The two coefficients differ by at most $`l^2`$, and $`|(I-v_iv_i^\top)f|\le l`$. Thus $`L_i-\alpha I`$ is negative semidefinite and $`|(L_i-\alpha I)f|\le2Y`$.

For $`\rho=\max_i|z_i|+2|p|\le1/10`$ we claim

```math
\dot z_i=(L_i-\alpha I)z_i-A_i^*\overline{A_jz_j}+r_i,\qquad
|r_i|\le200Y(\rho^2+|p|).
\tag{4}
```

To verify the error, let $`h_i=n_i-N_i`$, so $`|h_i|\le Y\rho`$. All segments from $`N_i`$ to $`n_i`$ stay at radius above one. The derivative of the balanced test force is $`q_{\rm ref}vv^\top/|n|`$. Both the bound and angular Lipschitz constant of $`q_{\rm ref}`$ are at most five by the absolute projections, since $`2+|N_+|<5`$. Along these segments angle, unit perpendicular and reciprocal radius each vary by at most the distance traveled. Thus the test force Taylor error is at most $`10|h_i|^2`$ by integrating the derivative difference.

Write $`\Delta=\overline{S_{n_i}}-(S_{N_+}+S_{N_-})/2`$. In circle $`L^1`$,

```math
\left\|\Delta/Y-\overline{A_jz_j}\right\|_1
\le 2Y\rho^2+8|p|Y .
```

Indeed $`S_{n_i}-S_{N_i}-A_i h_i`$ has height at most $`|h_i|`$ on arcs of total length at most $`2|h_i|`$. The remaining term is
$`p[(S_{N_+}-S_{N_-})/Y-2\overline{A_j f}]`$.
The difference quotient is $`\int_{-1}^1 A_{Xe+uYf}f\,du`$. Each integrand differs from either endpoint feature in $`L^1`$ by at most $`4Y`$ by the arc bound. Applying $`A_{n_i}^*`$ costs at most the $`L^1`$ norm. Replacing it by $`A_i^*`$ on $`\overline{A_jz_j}`$ costs at most $`2Y\rho^2`$. Subtract the balanced velocity, divide by $`Y`$ and differentiate the quotient. The correction contributes $`-2p(L_i-\alpha I)f`$, bounded by $`4|p|Y`$. This proves (4).

Let $`c_i`$ be the average of $`z`$ within the sign group of $`i`$, and put

```math
H=(\overline{|c_i|^2})^{1/2}+\max_i|z_i-c_i| .
```

The forcing $`-A_i^*\overline{A_j z_j}`$ is common within each group. In the equation for the group means its average inner product with $`c_i`$ is $`-\|\overline{A_i c_i}\|_2^2`$. In the centered equations it cancels. Using negative semidefiniteness in both equations gives, almost everywhere,

```math
H'\le3\max_i|r_i|,\qquad \rho\le 2H+2|p|.
```

The second inequality uses group fractions at least $`1/4`$. The first follows by differentiating the two norms, with centered error at most twice the maximum error, also valid by upper right derivatives at zeros and ties.

At the incoming end $`z_i\to (Z_i-\sigma_i-\overline{Z-\sigma})f`$, so $`\lim H\le6a`$. While $`H\le10^{-16}`$, (3) and (4) yield up to $`t_*`$

```math
H\le 6\cdot10^{-17}
+600\cdot400\big((3\cdot10^{-16})^2+10^{-24}\big)<10^{-16}.
```

This strict bound prevents a first exit, including a zero row. In particular $`|n_i-N_i|\le Y(2\cdot10^{-16}+2\cdot10^{-24})`$, so the transverse signs persist throughout this interval. At $`t_*`$ the rows of group $`j`$ (positive labels for $`j=1`$, negative for $`j=2`$) satisfy

```math
|n_i-2e_j|\le4\cdot10^{-16}.
\tag{5}
```

## 4. A local estimate at the two axes

Fix two groups with fractions $`b_j\ge1/4`$. Write $`\int_j`$ for summation in group $`j`$ divided by $`m`$, and $`\int`$ without a subscript for the full row average when the variable is a row. Write $`j^*=3-j`$. For a row in group $`j`$ put

```math
n_i=a_i e_j+d_i e_{j^*},\qquad R_i=|n_i|,\qquad
\theta_i=\angle(n_i,e_j),\qquad D_1=\overline{|d_i|}.
```

Work provisionally in the region

```math
1\le R_i\le5,\qquad \theta_i\le\delta=10^{-8}.
\tag{6}
```

Let $`A(h_1,h_2)=A_{e_1}h_1+A_{e_2}h_2`$, $`P`$ the orthogonal projection onto its range, and put

```math
E=\|PR\|_2,\qquad g_j=G(e_j),\qquad
G^0(n)=A_n^*(I-P)R,\qquad G^P(n)=A_n^*PR .
```

The Gram matrix $`A^*A`$ has diagonal blocks $`(\pi/2)I`$ and both off-diagonal blocks equal to
$`\left(\begin{smallmatrix}\pi/4&1/2\\1/2&\pi/4\end{smallmatrix}\right)`$ by quadrant integration. Its eigenvalues are between $`1/4`$ and 3. Hence

```math
E/2\le |(g_1,g_2)|\le2E,\qquad
|G^P(n_i)|\le 2E,\qquad
|G^P(n_i)-g_j|\le6\theta_i E .
\tag{7}
```

Indeed $`PR=A h`$ with $`|h|\le2E`$, so $`|PR|\le 3E`$ on the circle, and the last bound follows from the gate arcs. The middle one follows from $`\|A_{n_i}\|=\sqrt{\pi/2}`$.

### 4.1. Means and the projected force

Set $`M=\overline{R_i\theta_i^2}`$. The residual has the representation

```math
R=A c-C,\qquad c_j=e_j-\int_j n_i,\qquad
C=\overline{C_i},\qquad C_i=S_{n_i}-A_{e_j}n_i .
```

Each $`C_i`$ is nonnegative and even off the gate boundaries. On each of the two arcs of disagreement it equals the absolute preactivation, increasing from zero to $`R_i\sin\theta_i`$ when measured from the row boundary toward the axis boundary. Thus $`\|C_i\|_1=2R_i(1-\cos\theta_i)\le R_i\theta_i^2`$. Since $`|A^* C|\le\sqrt2 M`$, projection gives $`|c|\le2E+6M`$. In particular

```math
W_d:=\sum_j\left|\int_j d_i\right|
\le4E+12M\le4E+24\delta D_1 .
\tag{8}
```

Here $`\theta\le2\sin\theta`$ in (6).

For a target row define $`J_i=|G^0(n_i)|`$ and
$`N_i=-\operatorname{sgn}(d_i)e_{j^*}\cdot G^0(n_i)`$, now using $`N_i`$ for a scalar. We prove

```math
0\le N_i\le J_i\le 2N_i,\qquad J_i\le8D_1|d_i|,
\qquad \int_S N_i\ge\frac1{48}\left(\int_S |d_i|\right)^2
\tag{9}
```

for any subset $`S`$ in a single group with a single sign of $`d_i`$. At $`d_i=0`$, $`G^0(n_i)=A_{e_j}^*(I-P)R=0`$ by orthogonality.

For the proof take a target in group $`j`$ on side $`\epsilon=\operatorname{sgn}d_i=\pm1`$. Order coordinates as $`(j,j^*)`$. Follow test directions $`(\cos t,\epsilon\sin t)`$, $`0<t<\pi/2`$, with perpendicular input $`v=(-\sin t,\epsilon\cos t)`$. Write $`B(t)=(\sin t,\cos t)^\top`$ and $`H(t)=2C(v)`$. The sum of the two opposite values of $`(I-P)R`$ is

```math
q^0(t)=B(t)^\top K^{-1}\int_0^{\pi/2} B(u)H(u)\,du-H(t),
\qquad
K=\begin{pmatrix}d&1/2\\1/2&d\end{pmatrix},\quad
d=\begin{cases}\pi/4&\epsilon=+1,\\3\pi/4&\epsilon=-1.\end{cases}
\tag{10}
```

To see this, $`(I-P)R=PC-C`$, so fit $`A h`$ to $`C`$. At opposite inputs $`x,-x`$ the difference of the fitted values is $`(h_j+h_{j^*})\cdot x`$. Their sum is $`\sum_k\operatorname{sgn}(x_k)h_k\cdot x`$. On opposite-sign inputs this last expression is a sinusoid in $`B`$ with coefficient vector $`h_j-h_{j^*}`$ up to coordinate signs. On same-sign inputs it has coefficient vector $`h_j+h_{j^*}`$ in the ordered coordinates. These two vectors vary independently. The paired squared error equals half the sum of the squared sum error and squared difference error. Integrating the difference term over a half-circle adds $`(\pi/2)|h_j+h_{j^*}|^2`$ inside this half factor. The sum terms have Gram matrix $`\int BB^\top`$ with diagonal $`\pi/4`$ and off-diagonal $`1/2`$. This gives exactly (10). For each sector the inputs $`\pm v`$ cover the relevant quadrants.

The force $`G^0`$ vanishes at the starting axis. Its value at target angle $`t=\theta_i`$ is the integral from zero to $`t`$ of $`q^0(u)(-\sin u,\epsilon\cos u)`$ by endpoint differentiation, valid almost everywhere for the bounded piecewise continuous residual. Only rows with sign $`\epsilon`$ contribute to $`H`$. A source of unit radius and angle $`p\le\delta`$ from its own axis contributes

```math
2(\sin(p-u))_+\quad\text{in group }j,\qquad
2(\sin(p+u-\pi/2))_+\quad\text{in group }j^* .
```

These expressions follow by testing the two preactivations at $`v`$. Each has integral $`2(1-\cos p)\le p^2`$. The fitted sinusoid has absolute value at most $`4p^2`$ since $`\|K^{-1}\|<4`$.

For a source in group $`j`$, the negative signed transverse component is at least

```math
\int_0^{\min(t,p/2)} 2\sin(p-u)\cos u\,du-4tp^2
\ \ge\ \tfrac14 p\min(t,p).
```

Indeed the integrand is at least $`0.9p`$ there and $`tp^2\le\delta p\min(t,p)`$. The full vector has norm at most $`2p\min(t,p)+4tp^2\le3p\min(t,p)`$. Its longitudinal component is at most $`3\delta p\min(t,p)`$ in magnitude from the extra sine factor, so its norm is at most twice the negative signed transverse component.

For a source in group $`j^*`$ there is no direct hinge on $`[0,t]`$. The fitted sinusoid is nonpositive there. Indeed for $`u\le\delta`$ and $`y\ge\pi/2-\delta`$ in this quadrant,

```math
(d^2-1/4)B(u)^\top K^{-1}B(y)
=d\cos(y-u)-\tfrac12\sin(y+u)
\le 2d\delta-\tfrac12\cos\delta<0 .
```

The resulting norm is at most $`4tp^2`$ and at most twice the negative signed transverse component by $`\cos u\ge1/2`$. Restoring radii and averaging proves the first bound of (9), and $`J_i\le3t\overline{R_k\theta_k}\le8D_1|d_i|`$ since $`\theta\le1.01\sin\theta`$ and $`R_i\ge1`$.

For the last bound of (9) retain only sources and targets in $`S`$ with target angle $`t\le p`$. The lower bound per pair is $`R_{\rm source}pt/4\ge |d_{\rm source}d_{\rm target}|/20`$ by (6). The ordered region contains at least half the symmetric product integral, including ties. This proves (9).

### 4.2. Integrated control and continuation

Differentiating $`E^2/2`$ against the fixed projection gives

```math
E\dot E=-\overline{G^P(n_i)\cdot(G^P(n_i)+G^0(n_i))}.
```

In fact $`\dot R=-\overline{A_{n_i}\dot n_i}`$ in circle $`L^2`$ by dominated differentiation. By (7), the mean square of $`G^P`$ is at least $`\sum_j b_j|g_j|^2-24\delta E^2\ge E^2/20`$. By (9), $`\overline{J_i}\le8D_1^2`$. Thus

```math
\dot E\le-E/20+16D_1^2.
\tag{11}
```

All norm and absolute value inequalities here hold almost everywhere, including zero sets where the derivative of a nonnegative absolutely continuous function vanishes almost everywhere.

Define the group means and centered deviation

```math
\mu_j=b_j^{-1}\int_j d_i,\qquad
Z=\sum_j\int_j |d_i-\mu_j| .
```

For each row,

```math
\dot d_i=g_j\cdot e_{j^*}-\operatorname{sgn}(d_i)N_i+\xi_i,
\qquad |\xi_i|\le6\theta_i E .
```

Write $`N_{j,\pm}`$ and $`D_{j,\pm}`$ for the integrals of $`N_i`$ and $`|d_i|`$ over the two signs in group $`j`$. The common term disappears on centering. In differentiating $`Z`$, the direct signed term gives $`-\sum_{j,\pm}N_{j,\pm}`$ up to an error at most $`16D_1W_d`$. Indeed where the signs of $`d_i-\mu_j`$ and $`d_i`$ differ we have $`|d_i|\le|\mu_j|`$, and (9) bounds twice $`N_i`$ there by $`16D_1|\mu_j|`$. Subtracting the signed group means costs at most $`\sum_j|N_{j,+}-N_{j,-}|`$. The errors $`\xi_i`$ and their means cost at most $`12\overline{\theta_i}E\le13D_1 E`$. Hence

```math
\dot Z\le-2\sum_j\min(N_{j,+},N_{j,-})+16D_1W_d+13D_1E .
```

By (9) the subtracted quantity is at least $`\sum_j\min(D_{j,+},D_{j,-})^2/24`$, which dominates $`(D_1-W_d)^2/192`$, since the two smaller one-sided masses sum to $`(D_1-W_d)/2`$ and the sum of their squares is at least half the square of this sum. Using (8),

```math
\dot Z\le-D_1^2/192+17D_1W_d+13D_1 E
\le-D_1^2/256+81D_1 E .
```

Put $`V=Z+2^{-13}E`$. Since $`D_1\le5\delta`$, (11) gives

```math
\dot V\le-2^{-10}D_1^2-2^{-20}E,\qquad
V\le2D_1+2^{-13}E .
\tag{12}
```

Conversely $`D_1\le Z+W_d`$, so (8) bounds $`D_1+E`$ by an absolute multiple of $`V`$. In particular, starting at time $`t_0`$ in (6), up to any time $`u`$ for which (6) persists,

```math
\begin{aligned}
\int_{t_0}^u E\,dt&\le 2^{20}V(t_0),\\
\int_{t_0}^u|\dot n_i|\,dt&\le 2|d_i(t_0)|+6\cdot2^{20}V(t_0).
\end{aligned}
\tag{13}
```

Indeed $`(|d_i|)'\le2E-N_i`$ and $`|\dot n_i|\le2E+2N_i`$ by (7) and (9).

Suppose now that at $`t_0`$

```math
|n_i-b_j^{-1}e_j|\le\eta=5\cdot10^{-16}\qquad(i\text{ in group }j).
\tag{14}
```

The comparison configuration realizes the teacher. Thus $`D_1\le\eta`$, $`E\le\sqrt{2\pi}\eta`$ by the pointwise Lipschitz bound on the circle, and $`V\le2.001\eta`$. The right side of the travel estimate in (13) is less than $`7\cdot10^{-9}`$. The reference radii $`1/b_j`$ are in $`[4/3,4]`$. Throughout this travel each radius stays strictly between one and five, and each angle stays below $`\delta`$ since the transverse magnitude is at most $`\eta+7\cdot10^{-9}`$ and the longitudinal coordinate exceeds one. A first exit is impossible. Thus (6) persists forever, and (13) gives convergence of every row. Each limit is on its assigned positive axis, either by Section 1 for the incoming solutions or directly since (12) makes $`D_1^2`$ integrable and the rows converge.

## 5. Sampling and count fluctuations

Write $`K=\#\{Z_i>0\}`$, $`\gamma=10^{-24}`$, and $`\mathcal G=\{|K/m-1/2|\le\gamma\}`$. On this event $`|b_j^{-1}-2|\le 5\gamma`$, so (5) gives (14). Sections 3 and 4 show that every transverse sign persists from the incoming end and that the limiting lengths in original units lie in $`[1/m,5/m]`$.

Symmetry and the support condition make $`K`$ binomial with parameters $`(m,1/2)`$. For any $`h>0`$,

```math
\mathbb P(|K-m/2|\ge mh)\le 2e^{-2mh^2}.
\tag{15}
```

Indeed the centered moment generating function is $`\cosh(u/2)^m\le e^{mu^2/8}`$ by the power series, and exponential Markov with $`u=4h`$ gives each tail. This proves the first assertion.

For independent counts $`K,K'`$ let $`D_K=|K-K'|`$. Then

```math
\mathbb E D_K^2=m/2,\qquad
\mathbb E D_K^4=m/2+3m(m-1)/4\le3m^2/4 .
```

The signed difference is a sum of independent centered variables with second and fourth moments $`1/2`$, so the fourth moment comes from single indices and pairs. In particular $`\mathbb P(D_K\ge\sqrt m/2)\ge1/12`$ by bounding the second moment below that threshold by $`m/4`$ and applying Cauchy-Schwarz on the rest. By the union bound,
$`\mathbb P((\mathcal G\cap\mathcal G')^c)\le4e^{-2m\gamma^2}`$. Thus for all sufficiently large $`m`$ the fluctuation and both good events occur together with probability at least $`1/24`$.

## 6. Interpolation and the rate

Suppose both endpoints realize the teacher. For each permutation the residual along the segment is the sum of the differences between the interpolated activations and the activation of the interpolated rows. These differences are nonnegative by convexity and vanish for same-axis pairs by positive homogeneity. A pair $`a e_1,b' e_2`$ has difference

```math
\mathbf1_{\{x_1x_2<0\}}\min\{(1-t)a|x_1|,t b'|x_2|\},
\tag{16}
```

as follows by considering the two mixed quadrants. For the other orientation interchange the coordinates. In particular the differences add before squaring. A zero row paired with any row contributes zero by homogeneity.

For $`u,v>0`$ put

```math
\begin{aligned}
I(u,v)&=\mathbb E\big[\mathbf1_{\{x_1x_2<0\}}\min(u|x_1|,v|x_2|)^2\big]\\
&=\frac{u^2\arctan(v/u)+v^2\arctan(u/v)-uv}{\pi}.
\end{aligned}
\tag{17}
```

Indeed integrate $`2/\pi`$ times $`v^2\sin^2 y`$ from zero to $`\arctan(u/v)`$ and $`u^2\cos^2 y`$ from there to $`\pi/2`$. Extend continuously by zero on the boundary. In particular $`I(1,1)=1/2-1/\pi`$.

On $`\mathcal G\cap\mathcal G'`$, every permutation has at least $`D_K`$ cross-axis pairs since the difference of the two oriented mismatch counts is $`K-K'`$. At the midpoint each contributes at least $`\min(|x_1|,|x_2|)/(2m)`$ on mixed quadrants. For an explicit upper bound, order the indices on each axis in increasing index order at each endpoint, pair those lists in order up to the shorter length, then pair the two leftover lists in order. Exactly $`D_K`$ pairs cross, each contributing at most $`5|x|/m`$ uniformly in $`t`$. Consequently

```math
\frac{I(1,1)}{8L_0}\frac{D_K^2}{m^2}
\le\mathcal B\le \frac{25}{L_0}\frac{D_K^2}{m^2}.
\tag{18}
```

Section 5 now gives the lower bound for sufficiently large widths. For the upper bound take expectations using $`\mathbb E D_K^2=m/2`$ and the bound 8 outside the two good events. The exponential error is bounded by an absolute multiple of $`1/m`$.

### All remaining widths at least three

For each fixed $`m\ge3`$ let $`k=\lfloor(m-1)/2\rfloor`$. Both $`k/m`$ and $`1-k/m`$ are in $`[1/4,3/4]`$, and $`m-2k\ge1`$. Take first a specified pattern of $`k`$ positive signs and then its reversal of all signs. With labels exactly $`\pm1`$, Section 2 gives for each pattern convergence to the configuration in (14) with zero error in the limit. Neither trajectory has a finite zero. Choose a common finite time with errors below $`\eta/2`$. Continuous dependence from Section 1 gives a number $`\epsilon_m>0`$ such that deviations below $`\epsilon_m`$ from the two sign patterns in maximum norm give (14) at this time. By time translation the same conclusion holds at a shifted time for labels near the patterns multiplied by any $`r\in[1/2,2]`$ with errors below $`\epsilon_m/2`$, as one sees by dividing all labels by $`r`$ in (1).

Partition $`[1-10^{-17},1+10^{-17}]`$ into $`J_m`$ intervals of length less than $`\epsilon_m/2`$. One has probability at least $`1/(2J_m)`$, and the reflected interval has the same probability. Take $`r`$ its positive midpoint. With probability at least $`(2J_m)^{-2m}`$ the two runs fall in the prescribed intervals for the two patterns. By Section 4 the mass and assignment bounds hold, so the midpoint argument gives $`\mathcal B\ge I(1,1)/(8L_0m^2)`$. This yields a positive lower bound on $`m\mathbb E\mathcal B`$ depending only on this width. Taking the minimum over the finite range below the absolute large-width threshold proves the uniform assertion.

## 7. Width two

Let $`q_c=\mathbb P(Z_1=Z_2)`$ and write $`L_c`$ for collapse loss. Then

```math
\mathbb E\mathcal B=(2q_c-q_c^2)L_c/L_0,\qquad
L_c=L_0-s_0^2/4>0 .
```

Indeed the closed form gives $`\mathbb E[f^* S_e]=s_0/2`$ and $`\mathbb E S_e^2=1/2`$, and the collapse does not realize the teacher. Every nonconstant sample ends at the two unit teachers by Section 1. If both samples are nonconstant they match exactly. If both are constant the entire segment is the collapse.

For the remaining pairing the normalized symmetric segment has $`X=s_0-(s_0-b)t`$ and $`Y=bt`$. Denote the two force components on the right of (2) by $`U,V`$ in longitudinal and transverse order. The derivative of the loss along the segment is $`((s_0-b)U-bV)/\pi`$ by the row gradient. The bounds used in Section 2 give

```math
U\le\min\{(\pi/2)(s_0-b)t,\ b(1-t)/4\},\qquad
V\ge b^2t(1-t)/(4s_0).
```

For $`t\le1/2`$, $`(\pi/2)(s_0-b)^2<b^3/(8s_0)`$, and for $`t\ge1/2`$, $`(s_0-b)b/4<b^3/(8s_0)`$, both immediate from $`0<s_0-b<0.1`$ and $`s_0<1.6`$. Thus the maximum is the collapse loss. This proves the formula and shows why a positive lower bound at width two fails for atomless laws. At width one the stationary convention always gives $`L_c/L_0`$.

## 8. Exact asymptotic constant for the two atoms

Assume now the law is uniform on $`\{-1,1\}`$. Conditional on $`0<k=K<m`$ and $`0<j=K'<m`$, assume $`k\ge j`$ by exchanging the runs. Section 2 gives the masses for these counts without any restriction on their imbalance. Any two mismatches of opposite orientation can be replaced by two same-axis matches by exchanging partners, decreasing the residual pointwise by (16). After this operation is repeated, all remaining $`k-j`$ mismatches have masses $`1/k`$ and $`1/(m-j)`$. Thus the permutation from Section 6 minimizes loss simultaneously at every interpolation fraction and

```math
\mathcal B=\frac{(k-j)^2}{2L_0m^2}\,
M\left(\frac{m}{k},\frac{m}{m-j}\right),\qquad
M(A,B)=\max_{0\le t\le1}I((1-t)A,tB).
\tag{19}
```

For completeness the maximum has a unique interior optimizer for $`A,B>0`$. With $`u=(1-t)A,\ v=tB,\ r=v/u`$ put $`h(r)=\arctan r-r/(1+r^2)`$. Differentiation of (17) gives $`I_u=2u h(r)/\pi`$, $`I_v=2v h(1/r)/\pi`$. Here $`h(0)=0`$ and $`h'(r)=2r^2/(1+r^2)^2`$. The ratio

```math
I_u/I_v=\frac{h(r)}{r h(1/r)}
```

increases strictly from zero to infinity. Indeed $`h(r)<r^3/(1+r^2)`$ by $`\arctan r<r`$, so $`rh'(r)/h(r)>2/(1+r^2)`$. The logarithmic derivative of the ratio with respect to $`\log r`$ is the sum of these quantities at $`r`$ and $`1/r`$ minus one, hence positive. The endpoint limits follow from the same bound at zero and $`h(\infty)=\pi/2`$. The segment derivative $`B I_v-A I_u`$ therefore changes sign once from positive to negative. For $`A=B=2`$ the maximum is at $`t=1/2`$, giving $`M(2,2)=I(1,1)`$.

The maximum is continuous in the parameters by uniform continuity on compact sets. On the event that both counts lie in $`[m/4,3m/4]`$, both arguments in (19) after ordering are bounded by four and converge in probability to two by (15). Define $`M_m`$ by this maximum on the event and zero outside. Then $`M_m\to I(1,1)`$ in mean square by boundedness. The omitted event contributes at most $`32m e^{-m/8}`$ to $`m\mathbb E\mathcal B`$, including constant samples. Since $`\mathbb E(D_K^2/m)^2\le3/4`$, Cauchy-Schwarz and Section 5 give

```math
\lim_{m\to\infty}m\mathbb E\mathcal B
=\frac{I(1,1)}{2L_0}\lim_{m\to\infty}\mathbb E\frac{D_K^2}{m}
=\frac{1/2-1/\pi}{4L_0}
=\boxed{\frac{\pi-2}{4(\pi+1)}} .
\qquad\square
```
