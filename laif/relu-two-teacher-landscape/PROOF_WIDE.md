# The interpolation rate for two groups of half-width 0.13

## Theorem

The three conclusions of Theorem R of [PROOF_RATE.md](PROOF_RATE.md), denoted by [R], hold with
$`0\le a\le 13/100`$ and the uniform failure bound (28). The explicit numerical failure bound in [R] applies to its original narrow class.
We use its notation, incoming condition (1) and locally absolutely continuous absorbing solutions as in [PROOF.md](PROOF.md), denoted by [P]. In particular the labels are independent with a common symmetric law on
$`[-1-a,-1+a]\cup[1-a,1+a]`$. The constants are uniform over these laws.

1. For every sample the incoming solution exists uniquely and has a limit. With probability at least $`1-Ce^{-cm}`$, all limiting original lengths are in $`[1/m,5/m]`$ and the positive and negative labels go to the positive first and second axes, respectively.
2. For every $`m\ge3`$, with two independent limits,
   $`c/m\le\mathbb E\mathcal B\le C/m`$, where $`\mathcal B=\min_\sigma B(W,P_\sigma W')/L_0`$.
3. For the equiprobable atoms $`\{-1,1\}`$, the limit of $`m\mathbb E\mathcal B`$ is $`(\pi-2)/(4(\pi+1))`$.

**Proof.** All decimal bounds below are rational. The arithmetic uses only $`3.1415<\pi<3.1416`$ and $`1.4142<\sqrt2<1.4143`$ for the two constants.

We control the symmetric law together with every test label in the two intervals, even a label with zero probability. Up to a first mean threshold we bound the length of the curve parametrized by the label. Subsequently we use its two coordinate ranges. The average transverse error becomes arbitrarily small, while a test label may still have appreciable slope. A separate stability estimate allows such rows in finite samples.

## 1. Identities and dependence on the law

Section 1 of [R] applies unchanged to finite samples since $`2(1+a)<3`$. This includes the applications of Theorems A and B of [P]. In particular the universal bound $`\mathcal B<8`$ holds. To check the force conventions, rotation averaging gives the circle integral divided by $`\pi`$ for the degree-two integrands. Complementary gates and $`R(x)-R(-x)=D\cdot x`$ give $`F(t)+F(t+\pi)=D/2`$. Moving the two endpoints of the active semicircle gives $`\pi F'(t)=(R(v)+R(-v))v=q(t)v`$. Each absolute sine contributes jump two to its derivative per period, giving the stated distributional equation. Integrating $`2|A|\cos(y-g)u(y)`$ from $`g-\pi/2`$ to $`\pi/2`$ in the test frame gives $`|A|\sin(g)u(0)+(\pi-g)A`$, the stated closed form for $`2\pi`$ times the expectation.

Fix $`I=[.87,1.13]`$, $`K=I\cup(-I)`$. For any probability measure $`\nu`$ on $`K`$, solve the normalized equation of [R] for $`n(t,z)`$, $`z\in K`$, using integration against $`\nu`$ for the row average and $`z-\int z\,d\nu`$ in (1). We work only through times when the whole curve avoids zero. The incoming construction in [R], Section 1, works on $`C(K;\mathbb R^2)`$ with the supremum norm. The derivative estimates there use only the triangle inequality for the average. The contraction and its $`O(e^{2\lambda t})`$ error are uniform in the measure. For an empirical measure the values at the observations solve the finite system.

At every fixed time through which a given curve avoids zero, the solution is continuous in the measure for weak convergence, uniformly in the test label. Indeed, integrals of a compact family of continuous functions converge uniformly by finite nets. This applies to the field on a fixed compact time interval along the given curve, by the closed form, and to the averaging projection in the incoming semigroup. In the contraction equation evaluated on the fixed curve, the part with integration variable below $`s_1`$ costs $`O(e^{\lambda s_1})`$ in the weighted norm, uniformly by the quadratic bound. On the remaining compact interval use the preceding uniform convergence. The common contraction factor gives convergence of fixed points. Local Lipschitz bounds and Gronwall then give continuation and convergence on compact time intervals away from zero.

For a fixed law the label derivative exists on either interval, one-sided at endpoints. It satisfies the test variational equation and has incoming term $`e^{\lambda t}f`$ with error $`O(e^{2\lambda t})`$. Indeed, keep the source field fixed and subtract the equations at two labels. On the incoming tail the difference quotient has coefficient $`\lambda ff^\top+O(e^{\lambda t})`$ by averaging the test derivative on the joining segment. For each fixed pair its incoming term follows from (1). Variation of constants with the constant coefficient gives a linear integral equation with contraction factor $`O(e^{\lambda t_0})`$ on the weighted tail ending at $`t_0`$. The coefficients converge as the labels coalesce, uniformly on compact intervals, with the same integrable tail bound. Thus the quotients converge to the continuous variational solution with the asserted error. Ordinary differentiable dependence for the fixed field continues it forward.

## 2. Symmetric equations

Let the law be symmetric. Reflection and uniqueness give the negative group from the positive one by exchanging axes. Use the conditional positive law for all averages in Sections 2 to 4. In addition to $`b=\sqrt2,e,f`$ of [R] use coordinates
```math
n=b(Xe+Yf)=2(u e_1+d e_2),\qquad
u=(X+Y)/2,\quad d=(X-Y)/2,\quad
P=1-\bar Y,\quad A=1-\bar X.
```
For now $`X,Y>0`$. Put $`w(r)=(1+r^2)^{-2}`$, $`h_l=\int_0^l w`$, $`h=h_1=\pi/8+1/4`$, $`o=h+\pi/4`$. As in [R], Section 2, the absolute projections of a reflected pair give, with $`l=Y/X`$,
```math
Q(r)=\max(1,r)-\overline{\max(rX,Y)},\qquad
\dot Y=\int_0^l Qw,\qquad
\dot X=\pi A/4+\int_l^\infty rQw .
\tag{1}
```
In particular the test derivative in the orthonormal frame $`(e,f)`$ is $`\beta vv^\top`$ with $`v`$ the unit perpendicular and $`\beta=Q(l)/(X(1+l^2))`$.

We record the same equations in slopes from the first axis. Use signs $`+, -`$ for $`d>0,d<0`$, respectively. Set
```math
\begin{aligned}
B_\pm(s)&=\overline{(\pm d-us)_+},&
J_\pm(r)&=\int_0^r B_\pm(s)w(s)\,ds,&
L_\pm(r)&=\int_0^r sB_\pm(s)w(s)\,ds,\\
H_\pm(r)&=J_\pm(r)+L_\pm(r),&
K_\pm(r)&=J_\pm(r)-L_\pm(r),\\
i(r)&=\tfrac12\int_0^r(1+s)^2w(s)\,ds,&
k(r)&=\tfrac12\int_0^r(1-s^2)w(s)\,ds .
\end{aligned}
```
An omitted argument of a hinge integral means 1. Let $`H=H_++H_-`$. The velocities at the first axis are
$`U=o A-H_-,\ V=hP-H_+`$ in $`X,Y`$ order. At a row with $`r=|d|/u`$ they are
```math
\begin{array}{c|cc}
 &\dot X-U&\dot Y-V\\ \hline
+& P k(r)-K_+(r)&-P i(r)+H_+(r)\\
-&-A i(r)+H_-(r)& A k(r)-K_-(r).
\end{array}
\tag{2}
```
Both corrections vanish at zero slope. Indeed below 1 in (1) substitute $`l=(1-s)/(1+s)`$, giving $`Q(l)=P-2B_+(s)/(1+s)`$. Above 1 substitute $`l=(1+s)/(1-s)`$, giving $`Q(l)=lA-2B_-(s)/(1-s)`$. This gives (2) including the two integration constants.

Use subscripts on averages for restriction to a side, without renormalizing. For example $`\overline i_+=\overline{\mathbf1_{\{d>0\}}i(r)}`$. Thus
```math
\begin{aligned}
\dot P&=-(h-\overline i_+)P-\overline k_- A+T_+, &
T_+&=H_+-\overline{H_+(r)}_++\overline{K_-(r)}_-,\\
\dot A&=-(o-\overline i_-)A-\overline k_+ P+T_-, &
T_-&=H_--\overline{H_-(r)}_-+\overline{K_+(r)}_+ .
\end{aligned}
\tag{3}
```
Here $`T_\pm\ge0`$, $`T_++T_-\le H`$ since $`0\le K_\pm(r)\le H_\pm(r)`$. Also $`i(1)=h,\ k(1)=1/4`$. If $`r\le q_*`$ for every row, then
```math
L_\pm\le(q_*/3)J_\pm,\qquad
H\le\frac{1+q_*/3}{2\min u}\overline{d^2},\qquad
H\le\tfrac12(1+q_*/3)q_*\overline{|d|}.
\tag{4}
```
Indeed the mean of $`s`$ under each triangular hinge is one third its endpoint, and the decreasing weight only lowers it. Dropping the weight gives hinge area $`d^2/(2u)`$.

## 3. Length of the label curve up to the mean threshold

We prove that the flow reaches $`P=.06`$ with
```math
-.34P\le A\le .25P,\qquad
\mathcal L:=\int_I |\partial_z(u,d)|\,dz
\le \frac{.26}{.87\sqrt2}\bar Y < .212\bar Y .
\tag{5}
```
In fact these bounds hold throughout the approach. For the bootstrap allow $`\mathcal L\le .212\bar Y`$ and the two bounds on $`A`$, with $`X,Y>0`$. Indeed, writing $`\chi=e^{\lambda t}/\sqrt2`$ and using the zero mean of the full symmetric law gives
```math
 X=3/4+1/\pi+O(\chi^2),\quad Y=\chi z+O(\chi^2),\quad
 (X_z,Y_z)=(0,\chi)+O(\chi^2).
```
Thus $`P\to1`$, $`A\to1/4-1/\pi`$ and $`\mathcal L/\bar Y\to .26/(\sqrt2\,\bar z)`$ with $`.87\le\bar z\le1.13`$ under the conditional law. The bootstrap inequalities start strictly, even when the limiting ratio equals the sharper coefficient in (5). We have $`0<\bar Y\le .94`$ prior to the threshold.

Put $`D_*=.212(1-P)`$ throughout the bootstrap. Each coordinate range in $`(u,d)`$ is at most $`D_*`$. First consider the case that some test label has $`d<0`$. Since $`\bar d=(P-A)/2\ge .375P`$, this forces $`P<.362`$. Thus
```math
u\ge 1-.625P-D_*>.638,\quad
|d|\le .67P+D_*<.378,\quad r<.60 .
```
The negative side has $`r\le D_*/.638<1/3`$. The variance of a variable of range $`D_*`$ is at most $`D_*^2/4`$ by comparison to its midrange. Thus $`2\overline{(-d)_+}=\overline{|d|}-\bar d\le\sqrt{D_*^2/4+\bar d^2}-\bar d\le D_*/2`$ by Cauchy-Schwarz and $`\bar d\ge0`$. It follows that
```math
\overline i_-<.053,\qquad \overline k_-<.040,
```
using $`\overline r_-\le .212\cdot .94/(4\cdot .638)`$, $`k(r)\le r/2`$ and, on $`r\le1/3`$, $`i(r)\le (r+r^2)/2\le 2r/3`$ by $`(1+s)^2w(s)\le1+2s`$. By (4)
```math
H/P\le\frac{1.2}{2\cdot .638}
\left(\frac{.212^2(1-P)^2}{4P}+.67^2P\right)<.182 .
\tag{6}
```
At $`A=.25P`$ replace $`.67`$ by $`.375`$ and the bound is $`.164`$. Both inequalities follow by convexity, evaluating at $`.06,.362`$.

At the lower boundary $`A=-.34P`$, (3) gives
```math
(\dot A+.34\dot P)/P\ge .34(o-h)-.34\overline i_- -\overline k_+
\ge .34\pi/4-1/4>0
```
since the averages have disjoint sides. At the upper boundary with some negative $`d`$,
```math
(\dot A-.25\dot P)/P\le
-.25(o-.053-h-.25\cdot .040)+.164<0 .
```
If instead all $`d\ge0`$, then $`Q(1)=A`$ and $`Q`$ is concave on $`[0,1]`$ with $`Q(0)=P`$. At the upper boundary this gives $`\dot X\ge oA`$ by (1) and $`\dot Y\le hP`$, again strictly inward.

We next show for every test row that
```math
\dot Y>0,\qquad \max(0,\beta)\le \dot Y/Y .
\tag{7}
```
When all $`d\ge0`$, concavity gives $`Q(s)\ge P(1-1.34s)`$ on $`[0,1]`$. As the weighted mean of $`s`$ on $`[0,l]`$ is at most $`l/2`$, we get $`\dot Y\ge .33P h_l`$. When some $`d<0`$, each $`Y\ge(1-\sqrt2\cdot .212)(1-P)`$ and $`X\le1+.34P+\sqrt2 D_*`$, so $`l>.32`$. For $`l\le1`$, (2) gives $`\dot Y\ge P h_l-H> .10P`$ by (6) and $`h_l\ge l/(1+l^2)`$. In either case on $`l\le1`$, monotonicity of $`Q`$ gives $`\dot Y\ge Q(l)h_l`$, which proves (7) there. For $`l>1`$ use (2) and (6) to get
```math
\dot Y\ge hP-H-.34P/4>.25P,\qquad
\beta Y\le A l^2/(1+l^2)\le .25P .
```

The largest eigenvalue of $`\beta vv^\top`$ is $`\max(0,\beta)`$, including when $`\beta<0`$. By the variational equation, (7) makes $`|\partial_z(X,Y)|/Y`$ nonincreasing, with incoming limit $`1/z`$. In particular $`|\partial_z\log Y|\le1/z`$. If the minimum of $`Y`$ occurs at $`z_0`$, then
```math
\int_I Y(z)\,\frac{dz}{z}
\le (\min Y)\left(\frac{z_0}{.87}+\frac{1.13}{z_0}-2\right)
\le (\min Y)\frac{.26}{.87}
```
by convexity in $`z_0`$. Dividing by $`\sqrt2`$ proves the strict length improvement in (5).

These inequalities preclude a first exit. In particular $`X\ge1-.25P-\sqrt2D_*>0`$, and $`Y`$ increases. From any fixed early time the rows stay bounded with $`l`$ bounded below by a positive constant, so the velocity lower bounds force the threshold in finite time. At this time, denoted by $`t_0`$, we have
```math
|P|+|A|\le .0804,\qquad
\mathcal L\le .94\cdot .26/(.87\sqrt2)<.199 .
\tag{8}
```

## 4. The two ranges after the threshold

Let $`D,W`$ be the ranges of $`d,u`$ on the whole interval $`I`$, and $`S=|P|+|A|`$. Subscripts 0 denote data at $`t_0`$. The two ranges are bounded by the two total variations, so the triangle inequality for the integral of the componentwise absolute derivative gives
```math
\sqrt{D_0^2+W_0^2}\le\mathcal L(t_0)<.199 .
\tag{9}
```
Work provisionally with
```math
S\le .081,\quad D\le .24,\quad W\le .27,\quad
.68\le u\le1.32,\qquad r\le .27 .
\tag{10}
```
The initial bounds are strict by (8), (9), $`|\bar d|,|1-\bar u|\le S/2`$ and $`D_0+.27W_0\le .199\sqrt{1+.27^2}`$. In particular both $`X,Y`$ stay positive here. All inequalities for extrema and absolute values below hold almost everywhere. For the compact interval of labels the extrema are locally Lipschitz, and at differentiability times one can use the velocity at an attaining label, by comparison with that fixed label on both sides in time.

Write $`b_1=i+k,\ b_2=i-k`$, so
```math
b_1(r)=\int_0^r(1+s)w(s)\,ds\le1.135r,\qquad
b_2(r)=\int_0^r s(1+s)w(s)\,ds\le .044 .
```
By (3),
```math
\dot S\le -(h-\overline{b_1})S+H\le -.43S+H .
\tag{11}
```
Indeed $`\overline{|d|}\le\sqrt{D^2+S^2}/2`$, so $`\overline{b_1}\le (1.135/.68)\sqrt{.24^2+.081^2}/2`$. By (4), $`H\le(1.09/1.36)(.24^2+.081^2)/4<.013`$, giving strict inward velocity at $`S=.081`$.

Subtracting the common axis velocities, the corrections to $`\dot d,\dot u`$ on side $`\epsilon=\pm1`$ are
```math
\epsilon\big(C_\epsilon b_1(r)/2-J_\epsilon(r)\big),\qquad
-C_\epsilon b_2(r)/2+L_\epsilon(r),\qquad
C_+=P,\quad C_-=A .
\tag{12}
```
Consequently
```math
\dot W\le .022S+.09H.
\tag{13}
```
Here and for $`D`$, two rows on the same side cost only the range of the coefficient of their common scalar. On different sides use the sum with $`|P|,|A|`$. The $`L`$ terms are nonnegative and bounded by $`.09H`$.

On each occupied side the label with greatest $`|d|`$ on that side captures at least $`.84H_\epsilon`$ in $`J_\epsilon(r)`$. Indeed its slope is at least $`(\min u)/(\max u)`$ times every source slope on the side. The missed fraction of a triangular area is at most
```math
(1-\min u/\max u)^2\le (.27/.95)^2
```
since $`\min u\ge .68`$ and $`W\le .27`$. The decreasing weight improves this estimate, and $`J_\epsilon\ge H_\epsilon/1.09`$ by (4). This proves the claim.

If the range of $`d`$ contains zero, (12) now gives $`\dot D\le .154S-.84H`$ since $`b_1/2\le .154`$. If all rows are on one side, the other extremum may return up to $`H`$, giving $`\dot D\le .154S+.16H`$. In this case $`\overline{|d|}=|\bar d|\le S/2`$, so (4) gives $`H\le .074 S`$ and (11) improves to $`\dot S\le -.57S+H`$ by $`\overline{b_1}\le1.135 S/1.36`$. In both cases
```math
(D+.42S)'\le -.40 H .
\tag{14}
```
For the one-sided case use $`.154-.42\cdot .57+(.16+.42+.40)\cdot .074<0`$.

Put $`I_H=\int_{t_0}^t H\,ds`$. Integrating (11), (13), (14) yields
```math
D+.42S+.40 I_H\le D_0+.03402,\qquad
W\le W_0+.0042+.142 I_H .
\tag{15}
```
In particular $`D<.234`$, and
```math
W\le .199\sqrt{1+.355^2}+.0042+.355\cdot .03402<.228 .
```
Thus the bounds on $`u`$ improve strictly. To verify the slope bound, for $`0\le q\le .27`$ use (9), (15) to obtain
```math
\max|d|+q(1-\min u)
\le .199\sqrt{1+q^2}+.03402+.0042q+(.08+q/2)S .
\tag{16}
```
At $`q=.27`$ the right side is below $`.26`$. This closes (10), hence gives global continuation.

Both $`H`$ and $`S`$ are integrable by (11), (15), and tend to zero by uniform continuity from the bounded velocities and the Lipschitz integral formulas. Since $`w\ge1/4`$ on $`[0,1]`$, $`H\ge\overline{d^2}/(8\max u)`$, so $`\overline{|d|}\to0`$. With $`q=.24`$ the limiting upper bound in (16) is at most
$`.199\cdot1.029+.03402+.0042\cdot .24<.2399`$.
In particular, for all sufficiently late times, uniformly over the test labels,
```math
.75<u<1.25,\qquad |d|/u<.24 .
\tag{17}
```
We have also $`\bar u\to1`$. Thus the residual tends uniformly to zero on the circle, by replacing each row by its axial part at cost at most $`2\overline{|d|}`$ and using symmetry.

## 5. Stability with small average error

We return to finite samples and the row units of [R], Section 4. Take two fixed groups of fractions at least $`1/4`$, write $`n_i=a_i e_j+d_i e_{j^*}`$ in group $`j`$, and put $`p_i=|d_i|/a_i`$. In these units the positive symmetric group above has $`a_i=2u,\ d_i=2d`$. Use the projection and notation of [R], Section 4, writing $`\Pi`$ for its projection $`P`$. In particular
```math
E=\|\Pi R\|_2,\quad G^P=A_n^*\Pi R,\quad G^0=A_n^*(I-\Pi)R,\quad
D_1=\overline{|d_i|},\qquad M=\overline{a_i p_i^2}.
```
Here $`M`$ uses slopes. Bars now average over all rows. We prove that for an absolute $`\eta>0`$, entry with
```math
1.5<a_i<2.5,\qquad p_i<.24,\qquad E+D_1<\eta
\tag{18}
```
ensures convergence on the assigned rays with normalized lengths in $`[1,5]`$. For a uniform margin on slope we will use $`.241`$ as the outer bound. Work provisionally with
```math
1\le a_i\le4,\qquad p_i\le \delta=.241 .
\tag{19}
```

### 5.1. The projected force in slope coordinates

The Gram calculation and (7) of [R] hold throughout (19), since the gate arc estimate holds for every angle. The representation $`R=Ac-C`$ and the derivation of (10) in Section 4.1 of [R] also apply, with $`A`$ now the axis feature map. We give the estimates for the larger slopes in detail. Define
```math
N_i=-\operatorname{sgn}(d_i)e_{j^*}\cdot G^0(n_i).
```
At $`d_i=0`$, $`G^0(n_i)=0`$ by orthogonality. We claim
```math
N_i\ge0,\qquad |e_j\cdot G^0(n_i)|\le N_i/2,\qquad
N_i\le C D_1 |d_i| .
\tag{20}
```
In estimates $`c,C`$ denote positive absolute constants, allowed to change.

For a target slope $`t>0`$ on one side of group $`j`$, only sources on the same signed side of their own axes enter (10) of [R]. Consider a source with axial coordinate $`a`$ and slope $`p>0`$, suppressing its averaging weight. Put
```math
\rho=\begin{cases}\pi/4&\text{positive side},\\3\pi/4&\text{negative side},\end{cases}
\quad \Delta=\rho^2-1/4,\quad
d\mu(y)=2a(p-y)w(y)\,dy\quad(0\le y\le p),\quad m_\mu=\int d\mu .
```
Then $`m_\mu\le ap^2`$ and $`\bar y=\int y\,d\mu/m_\mu\le p/3`$. The source contributes to $`N_i`$ and the longitudinal component respectively the zeroth and first moments on $`[0,t]`$ of
```math
\left[\mathbf1_{\{\text{same group}\}}2a(p-x)_+
-\int k(x,y)\,d\mu(y)\right]w(x)\,dx ,
\tag{21}
```
where
```math
\Delta k(x,y)=
\begin{cases}
\rho(1+xy)-(x+y)/2&\text{same group},\\
\rho(x+y)-(1+xy)/2&\text{other group}.
\end{cases}
```
Indeed in (10) of [R] substitute the tangent $`x`$ of test angle and tangent $`y`$ of source integration angle measured from its own axis. The two vectors in the inverse matrix product become $`(x,1)`$ and either $`(y,1)`$ or $`(1,y)`$, each divided by its Euclidean length. The paired source hinge is $`2a(p-y)_+/\sqrt{1+y^2}`$. The target factor for the signed transverse component is cosine, and for the longitudinal one it is sine. These give exactly the two weights in (21). The other group's direct hinge is disjoint from the target interval since $`\delta<1`$.

For the same group $`0\le k\le2.15`$. For $`\rho=\pi/4`$ use $`\rho xy\le(x+y)/2`$, and for $`3\pi/4`$ even $`\rho(1+\delta^2)/\Delta<1`$. Let $`J=\int_0^t 2a(p-x)_+ w(x)\,dx`$. Then
```math
J\ge m_\mu\min(1,t/p),\qquad
J\ge w(\delta)ap\min(t,p).
```
The first inequality uses the decreasing density. The fitted mass is at most $`2.15t m_\mu\le .519J`$. The direct first moment is at most $`pJ/3`$ and the fitted one at most $`.519\delta J`$. Their difference in absolute value is at most the larger of the two, less than half the net mass. Thus this source gives (20) for the first two inequalities and contributes at least
$`c ap\min(t,p)`$ to $`N_i`$.

For the other group the density in (21), up to a positive constant, is
```math
(1/2-\rho\bar y-(\rho-\bar y/2)x)w(x).
```
Let $`\bar x,\sigma_x^2`$ be the mean and variance under normalized $`w`$ on $`[0,t]`$. Then $`\bar x\le t/2`$ and $`\sigma_x^2\le t^2/(12w(\delta))`$ by comparison to the midpoint. The average linear factor satisfies
```math
b_*:=1/2-\rho\bar y-(\rho-\bar y/2)\bar x\ge 1/2-2.357\cdot 5\delta/6>.0266 .
```
Thus the mass is positive. The ratio of first moment to mass is
$`\bar x-(\rho-\bar y/2)\sigma_x^2/b_*`$,
between $`-1/2`$ and $`1/2`$ since $`2.357\delta^2/(12w(\delta)\cdot .0266)<.49`$. Both kernels are bounded, so the absolute masses in (21) are at most $`C apt`$. Averaging proves (20).

Two consequences of the same-group lower bound will be used. For any set $`S_1`$ in one group and on one side,
```math
\int_{S_1}N_i\ge c\left(\int_{S_1}|d_i|\right)^2 .
\tag{22}
```
Here integrals of rows are divided by $`m`$. Indeed restrict pairs to $`t\le p`$, giving at least $`c|d_{\rm source}d_{\rm target}|`$ per pair by (19). This retains at least half the symmetric product integral. Also, a target of maximal slope on a side receives at least $`c\int_{\rm side} a_i p_i^2`$ by taking all the sources of that group and side.

### 5.2. Means and integrated estimates

Write $`W_d=\sum_j|\int_j d_i|`$. The projection identity gives
```math
W_d\le C E+2M\le C E+2\delta D_1 .
\tag{23}
```
To check the coefficient, $`Ac=\Pi R+\Pi C`$. The coefficients of $`\Pi R`$ have norm at most $`2E`$. For one source, in the fit of $`C`$ the vector on its sector in (10) of [R] is the inverse matrix times $`\int (y,1)^\top d\mu(y)`$ up to coordinate interchange. The other sector has zero vector. These are the sum and difference of the two axis coefficient vectors up to signs, so each axis coefficient takes half the fitted vector up to signs. The sum of the two absolute transverse entries is at most
```math
\tfrac12(\pi/4-1/2)^{-1}(1+\delta/3)ap^2<2ap^2
```
by the maximum absolute column sum of the inverse. Averaging proves (23).

Define $`Z=\sum_j\int_j|d_i-\mu_j|`$ with $`\mu_j`$ the conditional group mean as in [R], Section 4.2. We have
```math
\dot E\le -c E+C D_1^2,\qquad
\dot Z\le -c D_1^2+C D_1(E+M)
\tag{24}
```
as long as $`D_1`$ is sufficiently small. Indeed, in the derivative of $`E^2/2`$ in that section the mean square of $`G^P`$ is at least $`(1/16-24\overline{\theta_i})E^2`$ by (7) of [R], where $`\theta_i=\arctan p_i\le|d_i|`$. The mixed term costs at most $`CE D_1^2`$ by (20). For $`Z`$, the common axis term cancels, and replacing $`G^P(n_i)`$ by its axis value costs $`C D_1 E`$ including centering. The sign of $`d_i-\mu_j`$ can disagree with that of $`d_i`$ only at $`|d_i|\le |\mu_j|`$, costing $`C D_1 W_d`$ by (20). Write $`N_{j,\pm}`$ for the integrals of $`N_i`$ on the two sides of group $`j`$. The direct terms give $`-N_{j,+}-N_{j,-}`$ up to the sign error just estimated. Subtracting the signed group mean costs at most $`|N_{j,+}-N_{j,-}|`$, leaving dissipation at least $`2\min(N_{j,+},N_{j,-})`$. By (22) the total dissipation is at least $`c(D_1-W_d)^2`$, since the smaller absolute transverse masses sum to $`(D_1-W_d)/2`$. Expansion and (23) give (24). All norm inequalities apply almost everywhere, including zero sets as in [R].

Choose a sufficiently small fixed $`\alpha>0`$, then a sufficiently small bound on $`D_1`$. By (23), $`D_1\le Z+W_d`$ gives $`D_1+E\le C V`$ for $`V=Z+\alpha E`$, and $`V\le C(D_1+E)`$. From (24),
```math
\dot V\le -c(D_1^2+E)+C M V .
\tag{25}
```
We control the last coefficient by the four maximal slopes. Let $`Q_*`$ be the sum over groups and signs of the maxima of $`(\pm d_i)_+/a_i`$ in that group. By (20), at a positive slope
```math
\dot p_i\le C E-(1-\delta/2)N_i/a_i .
```
Summing over the four maxima and using the lower bound following (22) gives
```math
\dot Q_*\le C E-c M .
\tag{26}
```
A zero maximum contributes zero almost everywhere on its zero set and the corresponding source moment is zero there.

Start at (18). While (19), the small bound on $`D_1`$ and $`\int E\,dt\le1`$ hold, (26) gives $`\int M\,dt\le C`$ since $`Q_*\le4\delta`$. Multiplying (25) by $`\exp(-C\int M\,dt)`$ gives
```math
D_1+E+\int(D_1^2+E)\,dt\le C\eta
\tag{27}
```
with integrals from entry. Consequently $`p_i\le .24+C\eta`$. Also $`(|d_i|)'\le2E-N_i`$, and hence
```math
\int |\dot a_i|\,dt\le 2\int E\,dt+\tfrac12\int N_i\,dt
\le .30+C\eta
```
since initially $`|d_i|\le .60`$. Choosing $`\eta`$ sufficiently small makes every continuation bound strict. Thus (27) holds forever. Each row has integrable speed by (20), and the limit of $`D_1`$ is zero by (27). This proves the assertion following (18).

## 6. Sampling and interpolation

For each symmetric probability measure on $`K`$, Sections 3 and 4 give a finite time at which (18) holds strictly, with the pointwise bounds on all of $`K`$. Here (18) is interpreted using law averages and the two label signs. Indeed (17) gives the pointwise bounds, and the final paragraph of Section 4 gives $`D_1+E\to0`$. Both group fractions are $`1/2`$.

By Section 1 there is a weakly open neighborhood of this measure in the space of all probability measures on $`K`$ where the flow exists to that same time without zeros and satisfies (18), with group fractions above $`1/4`$. The group indicators are continuous on $`K`$. The residual on the circle depends continuously in the uniform norm by the compact family argument of Section 1, so the projected norm is continuous too.

The symmetric measures form a closed subset of the weakly compact space of probability measures on the compact set $`K`$. Take for each a basic neighborhood contained in the preceding open set, specified by finitely many inequalities
```math
\left|\int \phi\,d(\nu-\kappa)\right|<\epsilon
```
about its center $`\kappa`$, with continuous real functions $`|\phi|\le1`$ and positive tolerances. Halve the tolerances and extract a finite subcover of the symmetric measures. Let $`\mathcal G`$ be the event that the empirical law is in the union of the corresponding original neighborhoods. For every allowed sampling law, choose a halved neighborhood containing it. If the empirical integrals differ from their expectations by less than half the corresponding tolerances, $`\mathcal G`$ holds. Thus uniformly
```math
\mathbb P(\mathcal G^c)\le C e^{-cm}.
\tag{28}
```
Indeed the log moment generating function of a centered observation has second derivative at most one by the variance bound under exponential tilting. Exponential Markov therefore gives two-sided deviation probability at most $`2e^{-mh^2/2}`$ at tolerance $`h`$, and the list is finite.

On $`\mathcal G`$, Section 5 gives the claimed assignment and lengths upon dividing by $`m`$. The endpoints realize the teacher by Section 1 since both groups occur. This proves assertion 1. For the counts use [R], Section 5, from (15) through the fourth moment and fluctuation argument, replacing the bound for failure of the two good events by $`2Ce^{-cm}`$ from (28). No independence between a good event and its count is needed. Thus with probability at least $`1/24`$ for all sufficiently large $`m`$, both good events occur and the count difference $`D_K`$ is at least $`\sqrt m/2`$.

Section 6 of [R] through (18) now applies unchanged. In particular on the two good events
```math
\frac{1/2-1/\pi}{8L_0}\frac{D_K^2}{m^2}
\le \mathcal B\le \frac{25}{L_0}\frac{D_K^2}{m^2}.
```
The fluctuation event gives the lower rate, and $`\mathbb E D_K^2=m/2`$ together with (28) and $`\mathcal B<8`$ gives the upper rate.

For the remaining finite range $`m\ge3`$, use the last part of [R], Section 6, with the partition interval replaced by $`I=[.87,1.13]`$. This argument uses [R], Sections 1, 2 and 4, including the original small neighborhood (14) there. The exact two-label trajectories enter that neighborhood for the two prescribed patterns, whose group fractions are at least $`1/4`$. The continuity radii are fixed for the width, and every midpoint in the new partition still lies in $`[1/2,2]`$, as required by the time translation. Symmetry gives equal probabilities to the selected interval and its reflection, with each probability at least $`1/(2J_m)`$ for $`J_m`$ partition intervals. Hence the same positive law-independent lower bound on $`m\mathbb E\mathcal B`$ holds at each such width. Taking the finite minimum proves assertion 2.

Sections 7 and 8 of [R] apply unchanged, giving the width-two qualification and assertion 3.
$`\square`$
