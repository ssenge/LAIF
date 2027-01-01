# Proofs: two-layer networks with a learned linear skip

## Statements

Let $1\le k\le m$, $d\ge1$, and $X\sim N(0,I_d)$. Put
$f_V=\sum_{j=1}^k|v_j^T X|$, define $f_W$ analogously with $m$ rows, and set
$F=\frac12 E(f_W-f_V)^2$. All local minima here are in the full space of raw student rows.

**1. Orthonormal teacher, two restricted results.** For $v_j=e_j$ ($k\le d$), every local minimum satisfying **either** condition below has zero loss.

* After independent row signs and signs of teacher coordinates, the student coordinates along the teacher axes are all nonnegative.
* Discard zero rows and take one unit representative per distinct unoriented student line. With these rows in $U$,
  $$\|UU^T-I\|_{\rm op}\le 10^{-5}.$$

There is no bound on multiplicities. In particular the second condition allows arbitrary sign patterns and does not require the lines to be close to the teacher axes. The unrestricted orthonormal case is not covered.

**2. Local minima with positive loss in dimension three, and for linearly independent teachers in dimension five.** Use the following five teacher rows in dimension three, with the indicated extension in dimension five:
$$
V_e=
\begin{pmatrix}
0&0&1\\
1&-1&1\\
-1&2&3\\
2&1&0\\
-2e&e&0
\end{pmatrix}.
$$
In dimension five append two zero columns and set entries $(4,4),(5,5)$ to $10^{-100}$. The first three rows have $3\times3$ determinant one and the last two have the block $10^{-100}I_2$ in coordinates $4,5$, so the extended teacher is independent. Either version can be embedded by zero padding in **any** higher dimension.

* At $e=3/200$, $m=k=5$, there is a **strict** positive-loss local minimum with positive definite Hessian. No two student rows are parallel. In the independent version the student rows are also independent.
* At $e=1/100$ there is a positive-loss local minimum **for every $m\ge5$**. It comes from a strict four-row minimum by splitting the first row. The minima so obtained are flat under redistribution of mass on that line.

The rational centres in `sim/center.txt` and `sim/split_center.txt` and the integer checker `sim/certify.py` are part of the proof. Only this command is needed to reproduce the finite calculations, with assertions enabled and no external packages.

    python3 certify.py

**3. General facts.** At any local minimum the residual correlation and its spherical gradient vanish at all nonzero student directions. Positive loss rules out zero rows. The residual part of the diagonal Hessian must be positive semidefinite at any repeated line. The precise split expansion and a sufficient condition for finite splitting are proved below. We also prove confinement to the teacher span.

All loss landscape conclusions hold up to multiplication of the loss by a positive constant for a rotation-invariant input with finite, nonzero second moment. For the learned linear skip and ReLU the minimized half mean square loss is $F/4$ under the same input law. The examples have positive masses and thus also apply in the mass and direction parametrization of [1].

## Proofs

### Kernel, stationarity and splitting

For a rotation-invariant input the squared error is homogeneous of degree two, so averaging over directions leaves a multiplier $E\|X\|^2/d$ relative to the Gaussian. For ReLU, use $t_+=(|t|+t)/2$. The even and odd errors are orthogonal by reflection and the skip cancels the entire odd part. Choosing the optimal skip above a local minimum of the minimized loss gives a local minimum jointly. Positive output masses can be absorbed into rows by a continuous map, so local minimality pulls back.

Use $P=\pi/2$, and write $\mathcal F=PF$. For $a=ru,b=tv$ with $r,t>0$ and unit $u,v$, set $c=u^Tv$, $s=\sqrt{1-c^2}$, $p=v-cu$, $q=u-cv$. Then
$$
K(a,b)=E|a^TX||b^TX|=rt\,\kappa(c)/P,\qquad
\kappa(c)=s+c\arcsin c.
$$
Indeed, for angle $\theta=\arccos c$, the two-dimensional polar integral divided by $rt$ is $\pi^{-1}\int_0^{2\pi}|\cos z\cos(z-\theta)|\,dz$ since the mean squared radius is two. Over $[-\pi/2,\pi/2]$ the product is negative up to $\theta-\pi/2$. Integrating $(\cos\theta+\cos(2z-\theta))/2$ with this sign change and doubling gives the formula. Collinear cases follow directly. A zero argument gives zero.

For $L=PK$ differentiation using $\kappa'=\arcsin$ gives
$$
L_a=t(su+v\arcsin c),\quad
L_{aa}=\frac tr\left[s(I-uu^T)+pp^T/s\right],\quad
L_{ab}=I\arcsin c+suv^T+pq^T/s.
\tag{1}
$$
Quotients with $s=0$ here mean zero. These derivatives extend continuously since $\|p\|=\|q\|=s$. The function $L$ is twice continuously differentiable at every pair of nonzero arguments, including parallel ones, and (1) holds there. This is proved in [PROOF_ORTHONORMAL.md](PROOF_ORTHONORMAL.md), where the function $L$ is written $K$ and the second argument $a'$.

Let $h(a)=E[(f_V-f_W)|a^TX|]$ with $W$ fixed. The raw gradient of $F$ at row $i$ is $-\nabla h(w_i)$, by the first variation under the expectation, dominated by a constant times $\|X\|^2$ locally. Homogeneity gives both asserted vanishing conditions. In fact $E[(f_V-f_W)f_W]=0$, so $\sum_j h(v_j)=2F$. At positive loss one can insert $\tau v_j$ at a zero row with $h(v_j)>0$, gaining a negative linear term $-\tau h(v_j)$ against a quadratic cost.

For unscaled $F$ put $N_i=-\nabla^2 h(w_i)$. For nonzero rows,
$$
D^2 F[Z,Z]=E\left(\sum_i\operatorname{sgn}(w_i^TX)z_i^TX\right)^2+
\sum_i z_i^TN_i z_i .
\tag{2}
$$
Indeed the mixed kernel derivative follows by differentiating once in each argument under the expectation (the difference quotients are bounded by products of linear absolute values). The remaining terms are the pure derivatives in (1). Thus the diagonal block is $I+N_i$, and $N_i w_i=0$. Zero teacher terms can be dropped.

Replace a single row $w$ by $w/2+z,w/2-z$. The change is $2z^TN_w z+o(\|z\|^2)$ by (2), since the first-order outputs cancel and each residual Hessian doubles. More generally, repeated lines may be oriented alike. Opposite perturbations at two copies have zero first-order output and their residual forms differ only by a positive length factor. This proves necessity of semidefiniteness. Merging copies preserves local minimality since perturbations of the merged row lift by fixed positive proportions.

Conversely, suppose a nonzero row at a local minimum has $N_w$ positive definite on $w^\perp$. Split into any finite number of positive proportions. For nearby split configurations write the copies as $a_j y+z_j$ where $y$ is their sum, $z_j\perp y$, $\sum z_j=0$, $\sum a_j=1$, and $a_j>0$ by continuity. Compare with the configuration having copies $a_j y$, keeping all other rows fixed. The linear variation cancels. At the latter configuration the quadratic Hessian form in the deviations is $\sum_j z_j^TN_y z_j/a_j$, with residual computed at the nearby merged network. This is uniformly positive on unit deviations of the stated kind by continuity and compactness, also along sufficiently short comparison segments by continuity of the full Hessian. Here all rows are assumed nonzero, as in the application. Taylor's formula and local minimality of the merged network prove the claim.

### Confinement

Here is a direct proof of the span reduction used in [1]. Zero rows can be held fixed and omitted. Split $X=(x,y)$ into teacher span and orthogonal complement of dimensions $n,b$, with $b>0$. Apply $y\mapsto(1+t)y+Bx$ in the student. The teacher is unchanged. Let $J$ be the resulting loss. Changing variables in the Gaussian integral gives a density factor in $y$ proportional to
$(1+t)^{-b}\exp(-\|y-Bx\|^2/(2(1+t)^2))$.
Near zero the derivatives through order two times the loss integrand are bounded by a polynomial times a decaying Gaussian in both variables. With $S=\|y\|^2$ and $\ell=(f_W-f_V)^2/2$, differentiation at zero yields
$$
J_t=E\ell(S-b),\qquad
J_{tt}+\sum_{ij}J_{B_{ij}B_{ij}}
=E\ell[(S-b)^2+b-3S+\|x\|^2(S-b)]
=(n+1)J_t .
$$
For the last equality use $E[\|X\|^2 g]=(d+j)Eg$ for degree $j$ homogeneous $g$, by radial integration by parts, with $g=\ell,\ell S$. At a minimum $J_t=0$, so $J_{tt}=0$. Positive semidefiniteness then forces zero mixed curvature with uniform row scaling. In raw coordinates this mixed term equals $E[f_W\partial_t f_W]$ by (2), since the residual Hessians kill the rows. It is half the derivative of the student second moment.

Writing $q_i$ for the normal projection of $w_i=r_i u_i$, this last expression multiplied by $P$ is
$$
\sum_{ij}(r_j/r_i)s_{ij}\|q_i\|^2+
\sum_{ij}\arcsin(u_i^Tu_j)\,q_i^T q_j .
$$
The second sum is nonnegative by the positive power series of arcsine (integrate the binomial series), since entrywise integer powers of a Gram matrix are Gram matrices of tensor powers. The first is strictly positive if some $q_i\ne0$ and the lines are not all identical. If all coincide, the second is $P(\sum_i\|q_i\|)^2$. This proves confinement.


### Orthonormal teachers

Assume positive loss for contradiction. Merge lines, denote their count by $n$, lengths by $r_i$, and use confinement to work in $\mathbb R^k$. For $k=1$ all lines coincide with the teacher and radial stationarity gives exact fit. Hence take $k\ge2$.

Put $\gamma=P-1$, $\phi(t)=\kappa(t)-1$, $b(t)=\arcsin(t)/t-1$ with $b(0)=0$, and $T(t)=t b(t)$, applied entrywise. Define
$$
G=UU^T,\quad C=G-I,\quad
A_i=\sum_l\phi(u_{il}),\quad D_i=\sum_l u_{il}^2 b(u_{il}),\quad
\delta=k-\sum_i r_i.
$$
By (1), the radial and tangential equations are
$$
\gamma r_i=\delta+A_i-\sum_{j\ne i}r_j\phi(C_{ij}),\qquad
Z_i:=T(u_i)-D_i u_i
=\sum_{j\ne i}r_j\arcsin(C_{ij})(u_j-C_{ij}u_i).
\tag{3}
$$
Rows in vector formulas may be transposed as needed. The series of $b$ and $\phi(t)/t^2$ have nonnegative coefficients in $t^2$, the latter since $\phi'=\arcsin$. Thus $1/2\le A_i\le\gamma$, $0\le D_i\le\gamma$, and $t^2/6\le b(t)\le\gamma t^2$.

**First condition.** Sign the coordinates and rows as in the hypothesis. If $u_{il}=0$, (3) implies every row with positive inner product with $u_i$ also vanishes there. Thus intersecting supports coincide. In any common support class choose a smallest positive entry $u_{il}$. The left hand coordinate of the tangential equation is nonpositive by monotonicity of $b$. Each other row in the class contributes strictly positively to the right, since $0<C_{ij}<1$ and $u_{jl}\ge u_{il}$. Thus the distinct lines are orthogonal. This reduces to the second condition.

**Second condition.** Set $\eta=10^{-5}$ and suppose $\|C\|\le\eta$. Unsubscripted matrix norms are operator norms, and $\|\cdot\|_F$ is Frobenius norm. In particular $n\le k$. Summing (3) gives
$$
(\gamma+n)\delta=\gamma k-\sum_i A_i+\sum_{i\ne j}r_j\phi(C_{ij})\ge0.
$$
Set $a=1+\delta/\gamma$, $\rho_i=r_i/a$, $R=\operatorname{diag}(\rho_i)$. Then
$$
.87\le(\delta+A_i)/(\gamma+\delta)-\eta^2\le\rho_i
\le(\delta+A_i)/(\gamma+\delta)\le1 .
\tag{4}
$$
Indeed use the upper bound first, then $\phi(t)\le\gamma t^2$ and $\sum_j C_{ij}^2\le\eta^2$.

Write $\lambda=1/a\in(0,1]$. The matrix equation is
$$
\lambda Z=L U,\qquad
L=\arcsin(C)R-\operatorname{diag}\left(\sum_j\rho_j C_{ij}\arcsin(C_{ij})\right).
\tag{5}
$$


In fact $\lambda\ge .88$. If $n=k$, the summed equation gives $\delta\le\gamma-1/2+\gamma\eta^2$ since $\sum r_i\le k$. If $n<k$, some line was repeated. At such a line the trace of $PN_i$ for the merged row, times $r_i/k$ (trace taken in the teacher span), equals
$$
\sum_j r_j\sqrt{1-G_{ij}^2}-\sum_l\sqrt{1-u_{il}^2}
=1+D_i-P r_i-\sum_{j\ne i}r_j C_{ij}\arcsin(C_{ij}).
\tag{6}
$$
This follows from (1) and radial stationarity. Semidefiniteness forces $r_i\le1$. By (4), $r_i\ge(\delta+1/2)/\gamma-a\eta^2$, hence $\delta\le(\gamma-1/2+\gamma\eta^2)/(1-\eta^2)$, giving the asserted $.88$ in both cases.

Some elementary estimates used below are
$$
\|U\|\le1.001,\quad
\|L-CR\|\le 3\eta^2,\quad
\|L\|\le1.001\eta,\quad
\|Z\|\le1.2\eta.
\tag{7}
$$
Indeed $|\arcsin t-t|\le |t|^3$ and the row and column sums of $|C_{ij}|^3$ are at most $\eta^3$. The diagonal correction is bounded by $2\eta^2$. We use $\|M\|\le\sqrt{\|M\|_1\|M\|_\infty}$, by weighted Cauchy-Schwarz, with the maximum column and row sums. On any off-diagonal rectangular block $I,J$ with disjoint indices,
$\|(L-CR)_{IJ}\|_F\le\eta^2\|C_{IJ}\|_F$ entrywise in the sense of the corresponding absolute error bound.

#### Separating rows near axes

Call a row large if its largest absolute coordinate $x$ is at least $.73$. Put $s=\sqrt{1-x^2}$. The norm of $Z_i$ is the weighted standard deviation of $b(u_{il})$ with weights $u_{il}^2$. Comparing the largest coordinate with the rest gives
$$
\|Z_i\|\ge xs(b(x)-b(s))\ge xs(x^2-s^2)/6 .
$$
Here the other coordinates have magnitude at most $s$, and we used the first nonconstant coefficient of $b$. Thus $s\le 151\eta$ by (7), then $x>.999$, and reusing the inequality gives $s\le8\eta$. The large coordinates are in distinct columns since column squared norms are at most $1+\eta$. Permute and sign so that the large rows come first with positive diagonal, partitioning
$$
U=\begin{pmatrix}A&B\\ E&Y\end{pmatrix},\qquad H=AE^T+BY^T.
$$
Here $A$ is square and $H$ is the cross block of $C$. Use subscripts $p,m$ for large and remaining row sets and write $D_p,D_m$ for diagonal matrices of $D_i$.

On large rows $.56\le D_i\le\gamma$. Indeed $D_i\ge x\arcsin x-x^2$ and $\arcsin x=P-\arcsin s\ge P-2s$. Also
$$
\|[A-I,\ B]\|\le 5\eta .
\tag{8}
$$
To see this, retain just the entries outside the large diagonal in $Z_p$. Its norm is at most $2.4\eta$ by (7) and diagonal deletion. The corresponding part of $T(U_p)$ has norm at most $100\eta^2$, since its absolute row sums are at most $(8\eta)^3$ and column sums at most $8\eta(1+\eta)$. Divide the difference rowwise by $D_i$ and add back the diagonal error $1-x\le64\eta^2$.

We show $H=B=E=0$. Empty blocks require no argument except that if all rows are large, $B=0$ follows directly from the first inequality below. Write $h=\|H\|_F$. The top right part of (5) gives
$$
\|\lambda D_p B+H R_m Y\|_F
\le (64\eta^2+1.001\eta)\|B\|_F+2\eta^2 h .
$$
Indeed the omitted terms are $\lambda T(B)$, $L_{pp}B$, and the cross-block error from (7). Thus $\|B\|_F\le 2.1h$. From $H^T=EA^T+YB^T$ and (8), $\|E\|_F\le3.2h$, $\|E\|\le7\eta$. Substituting for $B$ gives
$$
\|E-H^T-R_m H^T(\lambda D_p)^{-1}\|_F\le 40\eta h .
\tag{9}
$$
In detail, replacing $EA^T$ by $E$ costs at most $16\eta h$, replacing $B$ by $-(\lambda D_p)^{-1}H R_m Y$ inside $YB^T$ costs at most $5\eta h$, and replacing $YY^T$ by $I$ costs at most $3\eta h$ since $\|YY^T-I\|\le\eta+49\eta^2$.

The lower left part of (5) gives
$$
\|\lambda D_m E+H^T R_p\|_F\le 12\eta h.
$$
Indeed $T(E)$ costs at most $49\eta^2\|E\|_F$, $L_{mm}E$ costs at most $1.001\eta\|E\|_F$, and replacing $L_{mp} A$ by $H^T R_p$ costs at most $(5\eta+2\eta^2)h$. Inserting (9) makes the bound at most $40\eta h$. But the resulting matrix has entries $H_{ij}$ times
$\rho_i+\lambda D_j+D_j\rho_j/D_i$ for $i\in p,j\in m$, which are factors at least $.87$. Hence $h=0$ as claimed.

The large block is exactly $I$. Here are details to exclude an infinitesimal skew or symmetric displacement. Set $J=A-I$, $j=\|J\|_F$, $C_p=AA^T-I$. Then
$$
\|\operatorname{diag}(J)\|_F\le8\eta j,\qquad
\|C_p-J-J^T\|_F\le5\eta j,\qquad \|C_p\|_F\le 2.001j .
$$
The first bound uses $1-x\le s^2$, the second (8). Each $|\gamma-D_i|\le 4s$ by the large-coordinate estimate and $\arcsin s\le2s$. Thus
$$
\|\lambda\gamma J+(J+J^T)R_p\|_F\le 100\eta j .
$$
For explicit bookkeeping, outside the diagonal $Z_p+\gamma J$ on the first columns costs at most $(32\eta+64\eta^2)j$. On the diagonal, $|Z_{ii}|=x|b(x)-D_i|\le\gamma s^2$, so including $\gamma J$ costs at most $16\eta j$. For the right side of (5), $\|L_{pp}-C_pR_p\|_F\le(\eta^2+2\eta)\|C_p\|_F$ by bounding each diagonal correction by $2\eta$ times its row norm in $C_p$. Multiplication by $A$, replacing $A$ by $I$ in $C_pR_p A$, and dropping $JJ^T$ together cost at most $21\eta j$. Right multiply the displayed estimate by $R_p^{-1}$ and take the Frobenius inner product with $J$. The left side matrix has inner product at least $\lambda\gamma j^2$ because $\langle J+J^T,J\rangle=\|J+J^T\|_F^2/2$. This forces $j=0$.


#### A common rotation rules out the remaining block

Suppose there are remaining rows. Restrict $U,C,R,Z,L$ to this block and its columns, so (5) still holds. Take the largest absolute entry, say $x=u_{il}>0$ by signs. Set $e=e_l$, $u=u_i$, $s=\sqrt{1-x^2}$, $v=(e-xu)/s$ and $b_*=b(x)$. We use
$$
\phi(x)/x^2<.5271,\qquad b_*<.23 x^2,\qquad
b_*<.19x^2\ \text{if }x\le .5.
\tag{10}
$$
By the positive series it suffices to check $.73$ and $.5$. For example $\arcsin(.73)<.81833$, $\arcsin(.5)<.52360$ by the alternating sine polynomial through degree 7 as lower bound at those proposed upper endpoints. For the first estimate one can use $\sqrt{1-.73^2}<.68345$ and the same arcsine bound. Consequently $A_j\le .5271$ and (4) gives $\max_j\rho_j/\rho_i\le1.055$ within this block.

Rotate all these rows in the $u,v$ plane with unit angular speed, fixing orthogonal directions. Student pair terms and lengths are constant. The quantity to maximize locally is the attraction $\sum_{jl}\rho_j\phi(u_{jl})$. Subtracting the constant quadratic contribution $\sum_{jl}\rho_j u_{jl}^2/2$ makes its component derivatives $T$. In the rotating block all arguments have magnitude below one. The second derivative is
$$
\sum_{ja}\rho_j T'(u_{ja})\dot u_{ja}^2
-u^T M u-v^T M v,\qquad M=U^T R T(U).
\tag{11}
$$
Indeed the acceleration is minus projection onto the rotation plane. $M$ is symmetric by stationarity under all common rotations in this block (the first variation pairs $M$ with every skew matrix).

Every term in the sum is nonnegative. Just row $i$ contributes $\rho_i Q$ where
$$
Q=\sum_a T'(u_{ia})v_a^2
\ge s(1-s)+\frac{3x^2}{s^2}(D_i-x^2 b_*) .
$$
Here $T'(t)\ge 3b(t)$ termwise and $T'(x)s^2=s(1-s)$. Minimizing this lower bound minus $D_i$ over $x^2 b_*\le D_i\le b_*$ gives
$$
Q-D_i\ge s(1-s)-\max\{x^2,1-3x^2\}b_*>1.21 b_* .
\tag{12}
$$
For $x\le.5$ use $s(1-s)=x^2s/(1+s)>.46x^2$ and (10). For $.5\le x\le.73$ use $s/(1+s)>.405$ and the maximum at most $.533$.

To bound the acceleration terms with errors proportional to $b_*$ even in high dimension, put $c=C e_i$ in row index space. We have
$$
\|c\|\le 2 b_*,\qquad \|T(U)u\|\le 8 b_* .
$$
Indeed $\|Z_i\|\le b_*$ by the variance formula. By (5) and the minimum singular value of $U$ on row combinations, $\|L_{i,:}\|\le b_*/\sqrt{1-\eta}$. Its off-diagonal entries have magnitude at least $.87|c_j|$. Also $\|L e_i\|\le 2\|c\|$ by (5), using $|\arcsin t|\le(1+\eta^2)|t|$ here and diagonal bound $2\eta\|c\|$. Now
$T(U)u=(\operatorname{diag}(D)+L/\lambda)(e_i+c)$, where $\operatorname{diag}(D)$ denotes the diagonal of the $D_j$'s. This gives the second bound using $D_j\le b_*$ and (7).

It follows that
$$
|u^T M u-\rho_i D_i|\le8\eta b_*,
\quad |u^T M e-\rho_i x b_*|\le2\eta b_*,
\quad e^T M e\le1.055\rho_i(1+\eta)b_* .
$$
Use $Uu=e_i+c$, $\|c\|\le\eta$, and $\|T(U)e\|\le b_*\|Ue\|$. Substitution of $v$ gives
$$
u^T M u+v^T M v
\le \rho_i D_i+
\frac{\rho_i(1.055(1+\eta)-x^2)+12\eta}{1-x^2} b_*
<\rho_i(D_i+1.13 b_*),
$$
using $D_i\le b_*$, $\rho_i\ge.87$, and $1-x^2>.467$. By (12) the second derivative in (11) is positive, a contradiction.

Thus all directions are distinct coordinate axes after merging. Then $A_i=\gamma$, $r_i=1+\delta/\gamma$, and $(\gamma+n)\delta=\gamma(k-n)$. If $n<k$, every length exceeds one, violating (6) at the repeated line. If $n=k$, the lengths are one and the fit is exact. This completes both restricted results.


### Certified examples

The construction uses a short fifth teacher row. The same first four teacher rows work for two different purposes. For the smaller fifth row we certify positive residual curvature at a four-row solution. For the larger fifth row two nearby, distinct student directions take the place of the first row. The latter solution is certified directly, so the proof requires no assertion about continuation or bifurcation.

#### Finite interval calculation

All bounds here refer to $\mathcal F=PF$. Each file gives a matrix $W_0$ of exact terminating decimals, one row per line. Pad with zeros to the indicated dimension. The following table states the finite inequalities checked by `certify.py` in each of $d=3,4,5,6$. Dimensions 3 and 4 use the three-dimensional teacher, dimensions 5 and 6 the independent teacher. In each case put $\mathcal B=\{W:\|W-W_0\|_{\max}\le r\}$, using the entrywise maximum norm.

| Centre | $e$ | rows | $r$ | $\|\nabla\mathcal F(W_0)\|_{\max}<$ | $\nabla^2\mathcal F$ on $\mathcal B$ exceeds |
|---|---:|---:|---:|---:|---:|
| `center.txt` | $3/200$ | 5 | $10^{-45}$ | $10^{-90}$ | $10^{-20} I$ |
| `split_center.txt` | $1/100$ | 4 | $10^{-17}$ | $10^{-23}$ | $10^{-2} I$ |

In both cases every row stays nonzero and every sine for distinct student indices or a student-teacher pair exceeds $10^{-8}$ throughout the box. In the first case the $5\times5$ matrix
$$
B_{ij}=\arcsin\left(\frac{w_i^Tv_j}{\|w_i\|\|v_j\|}\right)
$$
has nonzero determinant throughout. In the second case $(w_1)_3>0$ and the principal submatrix of $PN_1$ deleting coordinate 3 exceeds $10^{-5}I$ throughout.

Here are the reproducible arithmetic details of the certificate. They also give a way to verify the inequalities with other software.

1. The checker uses arbitrary-size integers with common denominator $D=10^{155}$. `iv` converts rational inputs by floor and ceiling. `I` adds endpoints, negates in reverse order, and uses the extrema of all four products, rounding out after division by $D$. Division multiplies by the outward reciprocal of a strictly positive interval, and square root uses integer square root of the numerator times $D$ with one extra unit on top. Thus every operation encloses its real value. All positivity conditions on denominators are asserted.
2. `atan` replaces its argument four times by $x/(1+\sqrt{1+x^2})$, halving the principal angle each time. It checks $|x|\le1/10$ at the end and evaluates $x\sum_{j=0}^{69}(-x^2)^j/(2j+1)$ by Horner's rule. The alternating remainder is bounded by $10^{-141}/141<10^{-140}$, the allowance added before multiplying by 16. Use $P=2\arctan(1)$ and $\arcsin c=\arctan(c/s)$ for $s>0$.
3. `evaluate` uses (1) with $s=\|v-cu\|$, testing the sine lower bounds. For row $i$ initialize the gradient with $P w_i$ and its Hessian diagonal with $P I$ for the self term. Add $L_a,L_{aa}$ for each other student and subtract them for each teacher. Off-diagonal student blocks are $L_{ab}$. The pure-derivative sum before adding $P I$ is $PN_i$. The determinant check uses the signed sum over all 120 permutations, counting inversions.
4. `check_pd` subtracts the table floor from the diagonal and eliminates in natural order. At pivot $i$ check its lower endpoint is positive and update each trailing entry by $B_{jk}\leftarrow B_{jk}-B_{ji}B_{ik}/B_{ii}$. For any fixed real input in the box each resulting interval contains the corresponding exact Schur complement entry by induction. Positive pivots imply positive definiteness by completing squares. No interval eigenvalue routine or floating-point rounding mode is assumed.

These instructions, the two centre files and the supplied short integer program specify all loops and comparisons in the computer-assisted part of the proof.

#### From the inequalities to actual minima

The closed Euclidean ball of radius $r$ is in $\mathcal B$. If $\mu$ is the Hessian floor and $g$ the gradient entry bound, then on its boundary
$$
\mathcal F(W)-\mathcal F(W_0)\ge -\sqrt{md}\,g r+\mu r^2/2>0
$$
in both rows of the table, since $\sqrt{md}<6$ in the checks. The compact ball therefore has an interior minimizer, stationary with positive definite Hessian. Strict convexity on the box implies uniqueness there. In the four-row case $N_1$ kills $w_1$ and is positive definite on the coordinate plane $z_3=0$. Every vector decomposes uniquely into a multiple of $w_1$ and a vector in that plane. Thus $N_1$ is positive definite on $w_1^\perp$, as required for the finite splitting argument.

The minima have positive loss. Otherwise continuity and full Gaussian support give identity everywhere. The hyperplane perpendicular to the first teacher row contains a point outside the finitely many other teacher and student hyperplanes, since no other teacher line coincides with that teacher line, no student row is parallel to it (every student-teacher sine exceeds $10^{-8}$ in the box), and finitely many proper subspaces have measure zero in the hyperplane. At that point the teacher has a kink across the hyperplane while the student is locally linear. Splitting preserves the same output. For the independent teacher at width five, (1) and stationarity express each row of $B V_e$ as a linear combination of student rows (using the extended $V_e$). Since $B$ is invertible, these student rows must be independent. At the two centres the loss $F/4$ is $3.366\cdot10^{-6}$ for $e=1/100$ and $7.552\cdot10^{-6}$ for $e=3/200$, by evaluation of the kernel formula.

To justify arbitrary padding, start in dimension $d_0=3$ or $5$. The stationary solution with one zero column appended is stationary in dimension $d_0+1$ by reflection symmetry and unchanged loss on the original subspace. It lies in the padded box, so the additional check in dimension 4 or 6 proves positive curvature there, including the asserted residual curvature in the splitting case. In any further dimension, sign flips of the new coordinates kill all Hessian cross terms involving one occurrence of such a coordinate, and permutations identify their diagonal blocks with the one just checked. This applies also to the residual Hessian by (1). Thus all conclusions persist under arbitrary padding.

## Reference

1. J. P. Zimmermann, A. Balakin, M. Grillo, G. Loho. Removing spurious minima for planar features by skip connections. arXiv:2610.01728.
