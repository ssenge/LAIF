# The interpolation rate with a small central component

## Theorem

Let $`m\ge1`$ be an integer and $`W=(w_i)_{i=1}^m`$ have rows in $`\mathbb R^2`$. Let $`x`$ have a rotation-invariant law on $`\mathbb R^2`$ with $`\mathbb E|x|^2=2`$. Write
```math
\begin{gathered}
s(z)=z_+,\qquad f^*(x)=s(x_1)+s(x_2),\qquad f_W(x)=\sum_i s(w_i\cdot x),\\
R=f^*-f_W,\qquad L=\tfrac12\mathbb E R^2,\qquad L_0=L(0)=(1+1/\pi)/2.
\end{gathered}
```
Let $`u_1,u_2`$ be the coordinate unit vectors, $`k=\sqrt2`$, $`e=(u_1+u_2)/k`$, $`f=(u_1-u_2)/k`$, $`s_0=k(3/4+1/\pi)`$, $`\lambda=k/s_0`$. Use $`n_i=mw_i`$, probability averages $`\langle\cdot\rangle`$ over rows and real labels $`Z_i`$. Prescribe the absorbing flow
```math
\begin{aligned}
\dot n_i&=G(n_i)\quad(n_i\ne0),\qquad G(v)=\pi\mathbb E[R(x)\mathbf1_{\{v\cdot x>0\}}x]\quad(v\ne0),\\
n_i(t)&=s_0e+e^{\lambda t}(Z_i-\langle Z\rangle)f+o(e^{\lambda t})
\qquad(t\to-\infty).
\end{aligned}
\tag{1}
```
Solutions are locally absolutely continuous and satisfy the equations almost everywhere. A row stays zero after a hit. For two limits $`W,W'`$ in original units from independent samples of the same law set
```math
\mathcal B=L_0^{-1}\min_{\sigma\in S_m}\max_{0\le v\le1}
 L((1-v)W+vP_\sigma W'),\qquad (P_\sigma W')_i=w'_{\sigma(i)} .
```

Draw the labels independently, each with law
```math
\tfrac{1-p}2(\mu+\check\mu)+p\rho,\qquad
\operatorname{supp}\mu\subset[1-a,1+a],\qquad
\operatorname{supp}\rho\subset[-1,1],\qquad \rho=\check\rho,
```
where checks denote reflection and $`\mu,\rho`$ are probability measures. The three terms give the positive outer, negative outer and central tags. The law may depend on $`m`$. Each draw first selects a tag with these mixture weights and then draws its label from that component, even when supports overlap.

There exist absolute $`a_*,p_*,c,C>0`$ such that for $`0\le a\le a_*`$, $`0\le p\le p_*`$ the following hold.

1. For every sample the incoming solution exists uniquely and converges. Except on an event of probability at most $`Ce^{-cm}`$, the number of outer rows failing to end on their assigned ray with original length at least $`1/(2m)`$ is at most $`C`$ times the number of central draws. The positive and negative outer rays are $`u_1,u_2`$, respectively.
2. For every $`m\ge1`$,
   $`\mathbb E\mathcal B\le C(m^{-1}+p^2)`$.
3. For each fixed $`K\ge0`$ there are $`c_K,C_K>0`$ such that for **every** $`m\ge3`$ with $`p\le\min(p_*,K/\sqrt m)`$,
   $`c_K/m\le\mathbb E\mathcal B\le C_K/m`$.

**Proof.** We use Theorems A and B of [PROOF.md](PROOF.md), denoted by [P], and Theorem R of [PROOF_RATE.md](PROOF_RATE.md), denoted by [R]. Throughout take $`a\le10^{-17}`$ and $`p<1/4`$. We choose the final positive thresholds in Section 5. The letters $`c,C`$ denote positive constants which may change between estimates. Unless dependence is indicated, they are absolute, independent of the laws, $`a,p,m`$ and the sample. All lengths in the estimates are in $`n`$ units unless specified, so a row integral of lengths gives original mass.

## 1. Estimates at small loss

Use unnormalized circle integrals for function norms and adjoints. Write $`S_n(x)=s(n\cdot x)`$, $`A_v h(x)=\mathbf1_{\{v\cdot x>0\}}h\cdot x`$. Rotation averaging for the degree-two integrands gives the circle integral divided by $`\pi`$, so $`G(v)=A_v^*R`$, $`f_W=\langle S_n\rangle`$ and $`\|R\|_2^2=2\pi L`$. Write $`\ell=L`$, $`r=|n|`$, $`g^2=\langle|\dot n|^2\rangle`$, $`U_j=u_j\cdot G(u_j)`$. Here $`g\ge0`$ and $`j=1,2`$. The estimates also apply with finite probability weights in place of equal weights, defining $`f_W=\langle S_n\rangle`$ with those weights. Then
```math
\dot\ell=-g^2/\pi,\qquad
\langle n\cdot\dot n\rangle=\int f_W R=U_1+U_2-2\pi\ell .
\tag{2}
```
Indeed stopped rows contribute zero, and between hits these follow by differentiation and homogeneity.

For a unit direction $`u(t)`$ turning at unit speed in either orientation, put $`v(t)=u'(t)`$. Moving the two endpoints of the gate gives
```math
\frac{d}{dt}G(u(t))=q(t)v(t),\qquad
q(t)=R(v(t))+R(-v(t))=\sum_j|u_j\cdot v(t)|-\langle|n\cdot v(t)|\rangle .
```
Here the sources are fixed. In ordinary coordinate angles modulo $`\pi`$,
```math
q''+q=2\delta_0+2\delta_{\pi/2}-2\langle r\delta_{\arg n}\rangle
\tag{3}
```
by the derivative jumps of the absolute sines, omitting zeros. Thus $`\|q\|_2\le C\sqrt\ell`$, and $`\langle r\rangle\le C`$ at small loss by integrating $`f_W`$.

Take $`0<b\le b_{\rm ref}=\pi/32`$. The teacher lines divide the circle of lines into two open sectors. On either side of either teacher measure angle $`t`$ from that teacher into the sector and use row line angles $`\theta`$ in this coordinate. With row probability $`\nu`$, on $`[0,2b]`$,
```math
q(t)=A\cos t+B\sin t-H(t),\qquad
H(t)=2\int_{0<\theta\le2b}r\sin((\theta-t)_+)\,d\nu,\qquad
|A|+|B|+\|H\|_2\le C_b\sqrt\ell .
\tag{4}
```
In fact testing (3) with smooth nonnegative cutoffs in the open sector bounds the length on each compact subinterval by a constant times $`\sqrt\ell`$. First include the knots through $`4b`$. The sum of $`q`$ and the hinges is a sinusoid in the open interval by (3), hence also up to the endpoints by continuity. On $`[2b,4b]`$ these hinges are $`O_b(\sqrt\ell)`$. Norm equivalence bounds both coefficients there. Removing the knots above $`2b`$ changes the coefficients on the shorter interval by $`O_b(\sqrt\ell)`$.

The total length outside the two **positive** cones of half-angle $`b`$ is $`O_b(\sqrt\ell)`$. The cutoff test covers lines away from the axes. Near the negative rays the prediction on a fixed arc around $`-e`$ dominates a constant times their length and the teacher vanishes. In each positive cone the integral of $`n`$ differs from its teacher by $`O_b(\sqrt\ell)`$. Indeed on a fixed subarc of the corresponding mixed quadrant the two cone gates are constant, one active and one inactive. The other rows cost $`O_b(\sqrt\ell)`$ and the norm of the resulting linear form controls both coefficients.

For actual directions in the positive cone of half-angle $`2b`$, write $`\theta`$ for unsigned angle and $`P_j(n)=u_j\cdot G(n)`$. On each side
```math
U_j-P_j(n)=\int_0^\theta q(t)\sin t\,dt,\qquad
\int_{\theta\le2b}r|U_j-P_j|\,d\nu\le C_b\ell,\qquad
\int_{\theta\le2b} r\theta^2\,d\nu\le C_b\sqrt\ell .
\tag{5}
```
The sign follows from $`u_j\cdot v(t)=-\sin t`$. For the second estimate use $`t\int_{t\le\theta\le2b}r\,d\nu\le C H(t/2)`$, Fubini and Cauchy-Schwarz. Integrating $`H`$ gives the third. We also need a bound with an absolute constant. Apply (4) at $`b_{\rm ref}`$. The hinge is nonnegative, so $`q\le C\sqrt\ell`$ near the endpoint. Integrating the larger hinge over $`[0,b]`$ gives
```math
\int_{\theta\le b}r\theta^2\,d\nu\le C\sqrt b\sqrt\ell,\qquad
\int_{\theta\le b}r(U_j-P_j)_+\,d\nu\le C\sqrt b\,\ell .
\tag{6}
```
Indeed each included knot contributes $`2r(1-\cos\theta)`$ to the integral of the larger hinge, bounded in total by Cauchy-Schwarz. Also $`(U_j-P_j)_+\le C\theta^2\sqrt\ell`$ by the one-sided bound on $`q`$.

## 2. Motion after small loss

Fix $`b`$ small enough that the sum of the second bounds in (6) over both sides of both teachers is at most $`\pi\ell/2`$. Assume at time zero that $`r\le8`$, $`\ell\le d^2`$, and a fraction at least $`p_0>0`$ at each teacher has $`1\le r\le4`$ and $`\theta\le b/2`$. Let $`\phi_j`$ be the component along $`u_j`$ multiplied by a smooth angular cutoff in $`[0,1]`$, one through angle $`b`$ and zero from $`2b`$ onward. Call the cone through angle $`b`$ the core. Extend by zero at the origin. These are Lipschitz, with disjoint positive sets and $`\sum_j\phi_j^2\le r^2`$. Section 1 gives $`\langle\phi_j\rangle=1+O_b(\sqrt\ell)`$.

For sufficiently small $`d>0`$ we prove
```math
\int_0^\infty\ell\,dt\le Cd,\qquad
\left\langle\sup_{t\ge0}|\phi_j(n(t))-\phi_j(n(0))|\right\rangle
\le C\sqrt d .
\tag{7}
```
For each fixed $`l>0`$, the fraction starting at $`\phi_j\ge l`$ and ever falling to $`l/2`$ or below is at most $`C_l d`$. Constants here may depend on $`p_0,b`$.

### Integrated loss

Stop at zero loss, since then all motion ceases. Work on intervals from time zero with positive loss. Provisionally retain a fraction at least $`p_0/2`$ at each teacher with $`1/2\le\phi_j\le6`$. On this set $`r\ge1/2`$, so averaging (5) there yields
$`|U_j|\le C(g+\ell)`$.
Use
```math
\begin{aligned}
B&=B_0(d^2/\ell)^{1/4},\\
H_*&=\min_{\substack{0\le a_j\le B\\\langle a_j\rangle=1}}
\tfrac12\left\langle r^2-\sum_j\phi_j^2+
\sum_j\left((a_j-\phi_j)^2+(a_j-B/2)_+^2\right)\right\rangle .
\end{aligned}
```
The variables $`a_j`$ are separate functions on the rows, each with mean one, including the stopped rows. Take $`d`$ small enough for both initial means of $`\phi_j`$ to exceed $`1/2`$. For $`B_0`$ sufficiently large, $`0\le H_*(0)\le Cd`$. Choose $`a_j=\phi_j/\langle\phi_j\rangle`$, with zero penalty. Indeed $`a_j\le16`$ initially, so $`B_0\ge32`$ suffices. The initial bound on $`r`$, the length outside the cores and (5) bound the first difference by $`Cd`$ in mean. The mean squared adjustment is $`O(d^2)`$ since $`\langle\phi_j\rangle=1+O(d)`$ and $`\phi_j\le8`$ initially.

The minimum is locally absolutely continuous while $`\ell>0`$. On each compact time interval the objective is Lipschitz on the bounded range of its arguments. Increasing the cap keeps all competitors feasible. When reducing a cap $`B`$ to $`B'`$, replace $`a_j`$ by $`1+(a_j-1)(B'-1)/(B-1)`$. This preserves feasibility and moves the entries by at most $`B-B'`$ for $`B'\ge2`$. These comparisons give local Lipschitz dependence of the value on positions and cap. The cap itself is locally absolutely continuous.

Let $`h_B(x)`$ minimize $`a^2/2-ax+(a-B/2)_+^2/2`$ on $`[0,B]`$. It is zero below zero, the identity through $`B/2`$ on the positive side and then $`\min(B,x/2+B/4)`$. The minimizing entries are $`a_j=h_B(\phi_j+\lambda_j)`$ with shifts giving mean one, by continuity and cancellation of the linear multiplier on the constraint. While $`H_*\le1`$,
```math
\Lambda^2:=\max_j|\lambda_j|^2\le C(\ell+H_*/B).
\tag{8}
```
Indeed $`(\phi_j-B/2)_+\le|\phi_j-a_j|+(a_j-B/2)_+`$, so the squared tail has mean at most $`4H_*`$. Its support has probability $`O(1/B)`$ by the first moment. Since $`0\le \phi_j-h_B(\phi_j)\le(\phi_j-B/2)_+`$, Cauchy-Schwarz shows the unshifted mean differs from one by at most $`C(\sqrt\ell+\sqrt{H_*/B})`$. On shifts in $`[-1/4,1/4]`$ the retained fraction responds with slope one and the rest monotonically. For large $`B_0`$ and small $`d`$ this brackets the required shift and proves (8). All constants in (8) are independent of $`B_0`$ once it exceeds this fixed lower threshold and the bracketing holds.

Since $`B`$ increases, using the old minimizer at a later time can only decrease its cap penalty. Expanding the squares and taking right differences gives almost everywhere
```math
\begin{aligned}
H_*'&\le -2\pi\ell+\sum_j\langle a_j(U_j-\dot\phi_j)\rangle\\
&\le -3\pi\ell/2+C\big(\Lambda+\sqrt{B\sqrt\ell}\big)(g+\ell).
\end{aligned}
\tag{9}
```
The first line uses (2) and the two means. To see the second, $`a_j\le\min(r,B)+\Lambda`$. In the core $`\dot\phi_j=P_j`$ for moving rows, and the part $`\min(a_j,r)`$ costs at most (6) since it is nonnegative. The excess is at most $`\Lambda`$. In the annulus $`b\le\theta\le2b`$ the mean of $`\min(r,B)^2`$ restricted to it is at most $`CB\sqrt\ell`$ by the cutoff test. Outside the support $`a_j\le\Lambda`$. Thus Cauchy-Schwarz, the bound on $`U_j`$ and $`|\dot\phi_j|\le C|\dot n|`$ suffice everywhere else, including at stopped rows where $`\dot\phi_j=0`$.

Now $`B\sqrt\ell\le B_0d`$. Under $`H_*\le1`$, the coefficient of $`g+\ell`$ in (9) is bounded by $`C(d+B_0^{-1/2}+\sqrt{B_0d})`$. Make this at most $`\pi/2`$ by taking $`B_0`$ large, then $`d`$ small. For the term in $`g`$, Young's inequality costs at most $`\pi\ell/2+C(\Lambda^2+B\sqrt\ell)g^2/\ell`$. By (8),
```math
H_*'+c\ell\le C\left(1+\frac B{\sqrt\ell}+\frac{H_*}{B\ell}\right)g^2 .
\tag{10}
```
Using (2), the two singular integrals are bounded using
```math
\int_0^{d^2}\frac{B}{\sqrt\ell}\,d\ell=4B_0d,\qquad
\int_0^{d^2}\frac{d\ell}{B\ell}=4/B_0 .
```
On every provisional interval this gives $`\sup H_*+c\int\ell\le C(d+d^2+B_0d)+C\sup H_*/B_0`$, taking a supremum and separately bounding the integral. The constants in this inequality depend only on $`b,p_0`$ and the chosen cutoffs. Choose $`B_0`$ large first, then $`d`$ small. This improves $`H_*\le1`$ strictly and gives the first estimate in (7) up to the fraction restriction.

### Longitudinal motion

For $`0<h<1/4`$ on the same interval,
```math
\int\left\langle\mathbf1_{\{\phi_j\ge h\}}|\dot\phi_j-U_j|\right\rangle dt
 \le Cd/h .
\tag{11}
```
In the core divide (5) by $`h`$. The relevant annulus probability is at most $`C\sqrt\ell/h`$. Its velocity cost is bounded by
```math
C h^{-1/2}\left(\int\ell\,dt\right)^{1/2}
 \left(\int g^2/\sqrt\ell\,dt\right)^{1/2}\le Cd/\sqrt h
```
since $`\int g^2/\sqrt\ell\,dt\le2\pi d`$ by (2), and the first estimate in (7) holds provisionally. For $`U_j`$ the same bound applies to the $`g`$ term since the probability is at most its square root, and the remaining integral costs $`Cd`$.

Put $`S(t)=\int_0^t U_j(s)\,ds`$. On a compact interval with oscillation $`\omega\le1/8`$ consider
```math
\left\langle(\phi_j-h-S+\min S)_+\right\rangle .
```
Its total variation is at most $`Cd/h`$ by (11), since the active threshold is at least $`h`$. At a minimum time of $`S`$ it is at least $`1-Cd-h`$. At a maximum time it is at most $`1+Cd-(p_0/2)\omega`$, since the retained fraction exceeds $`h+\omega`$. Either time ordering gives $`\omega\le C(h+d/h)`$. With $`h=\sqrt d`$, continuity excludes a first oscillation of $`1/8`$ on intervals starting at zero.

While $`\phi_j\ge h`$, its change is bounded by the oscillation plus its individual integral in (11). If it passes below $`h`$, compare the initial and final excursions separately with level $`h`$, paying at most two oscillations, the integral and $`h`$. Averaging proves the second estimate of (7). For a fall from $`l`$ to $`l/2`$, use (11) up to the first fall with fixed $`h<\min(1/4,l/2)`$. For sufficiently small $`d`$ the individual integral must be at least $`l/4`$, giving the asserted fraction by Markov's inequality.

In particular the initial fractions at angles at most $`b/2`$ start with $`\cos(b/2)\le\phi_j\le4`$. Up to a first exit from $`(1/2,6)`$ a fixed positive change is necessary, so (11) at a fixed level costs at least a constant per exiting row for small $`d`$. Only $`O(d)`$ of the probability can exit, even counting simultaneous first exits. This closes the fraction restriction by continuity. Passage to infinite time or to a first zero of the loss proves (7) including absorbing trajectories. All bounds hold up to a first exit by taking limits from the left. A limiting value strictly below $`l/2`$ also entails a finite crossing by continuity.

## 3. Uniform entry at a fixed time

### Weighted incoming solutions

Allow finitely many active labels of positive weights summing to one and finitely many passive labels of weight zero, all in $`[-1.2,1.2]`$. In (1) use the weighted average for both the prediction and the label mean. The equal configuration $`s_0e`$ is stationary. Indeed the teacher contribution to $`G(e)`$ is along $`e`$ by reflection, with component
```math
2\int_{-\pi/4}^{\pi/2}\cos(t-\pi/4)\cos t\,dt
=3\pi k/8+k/2=(\pi/2)s_0,
```
equal to the student contribution. The linearization on displacements $`h_i=n_i-s_0e`$ is
```math
(Jh)_i=\lambda ff^\top h_i-(\pi/2)\langle h\rangle .
```
The first term follows from angular differentiation with perpendicular $`f`$ and $`q=k`$ and the second from $`A_e^*A_e=(\pi/2)I`$. For either the supremum or the norm $`\|h\|_{\rm pair}=\langle |h|\rangle+|h_{\rm passive}|`$ on the active rows with one passive row, the semigroup has norm at most $`3e^{\lambda t}`$ for $`t\ge0`$. Indeed the averaging factor subtracts $`(1-e^{-\pi t/2})\langle h\rangle`$ and commutes with the transverse factor.

For the nonlinear remainder $`N(h)=(G(s_0e+h_i))_i-Jh`$ with the corresponding weighted sources, if $`h,\tilde h`$ have supremum norms at most $`r_0\le1/4`$, then
```math
|N_i(h)-N_i(\tilde h)|\le C r_0
 (|h_i-\tilde h_i|+\langle|h-\tilde h|\rangle).
\tag{12}
```
Indeed the test derivative is $`qvv^\top/|n_i|`$ for unit perpendicular $`v`$. The source derivative for row $`j`$ is $`-A_{n_i}^*A_{n_j}`$ times its probability. The absolute projections and the gate arc estimate (two gates at angle $`\theta`$ differ on arcs of total length $`2\theta`$) bound the differences from the constant derivatives by $`Cr_0`$ with the respective weights. Integrate along the segment.

Writing $`z`$ for the array of raw labels, the integral equation for $`h`$ has free term $`e^{\lambda t}(z-\langle z\rangle)f`$ and integral $`\int_{-\infty}^t e^{(t-s)J}N(h(s))\,ds`$. In the norm $`\sup_{t\le t_0} e^{-\lambda t}\|h(t)\|_\infty`$ it contracts on the closed ball of radius eight in the space of continuous curves with finite norm for a common sufficiently negative $`t_0`$, since (12) gives factor $`Ce^{\lambda t_0}`$. This also gives the uniform $`O(e^{2\lambda t})`$ incoming remainder. Indeed the free coefficient has supremum at most $`2.4`$, and the integral is bounded by $`C\int_{-\infty}^t e^{\lambda(t-s)}e^{2\lambda s}\,ds=Ce^{2\lambda t}/\lambda`$. Conversely any solution of (1) satisfies this equation on a sufficiently early tail by variation of constants. The free coefficient is a $`\lambda`$-eigenvector when nonzero and the propagated little-oh term vanishes by the semigroup bound. This proves uniqueness and continuous dependence on the labels on the tail by contraction.

Away from zero the force is locally Lipschitz by the gate arc estimate. Until a hit, (2) and $`|G(v)|\le C\sqrt{\ell}`$ bound all speeds, even for passive rows. At a finite maximal endpoint take the limits, freeze all newly zero rows and restart on the others. This gives unique continuation since only finitely many rows can stop. For fixed weights this construction is measurable in the labels. For each fixed set of nonzero rows, including any moving passive rows, the lifetime is lower semicontinuous by continuous dependence, and the state at a finite exit is the limit of states at fractions of the lifetime tending to one. Iteration on the finitely many possible remaining sets gives measurability at every time.

For the original equal weights, constant samples give the stationary solution. Otherwise $`m\ge2`$ and the centered labels have both signs, hence so do the early transverse components. With original time $`\tau=\pi t/m`$ we have $`dw_i/d\tau=G(n_i)/\pi`$ on nonzero rows. Theorems B and A of [P] give convergence to an exact fit of original mass one on each positive ray, allowing zeros. The limit is measurable by passage along integer times. In either case total original length is at most two, also along every interpolating segment by convexity. Both predictions and the teacher lie in $`[0,2|x|]`$, so $`\mathcal B\le 4/L_0<8`$. The maximum over interpolation fractions is measurable by continuity and restriction to a countable dense set.

### Entry criterion

For every sufficiently small prescribed error $`\epsilon>0`$ there is a fixed $`T`$ and then a tolerance $`\gamma>0`$ with the following property. Let $`b_1,b_2`$ be the two outer fractions and $`q_x`$ the central fraction of a sample. If
```math
a+q_x+|b_1-1/2|\le\gamma ,
\tag{13}
```
then up to $`T`$ there are no zeros. At $`T`$ all radii lie in $`[1,4]`$, each outer group lies within $`\epsilon`$ of its respective $`2u_j`$, and $`\max_j|G(u_j)|\le\epsilon`$.

### Balanced reference and passive rows

Use the balanced atoms at $`\pm1`$ as reference, and solve also for passive labels of weight zero in the field of the atoms. The incoming term for a passive label uses the same source mean as the active labels. For the balanced pair let $`Xe\pm Yf`$ be the active rows. Put
```math
w(u)=(1+u^2)^{-2},\qquad h_v=\int_0^v w,\qquad j_v=\int_0^v uw,\qquad
h_o=\pi/4+h_1,\qquad l=Y/X .
```
For $`X\ge k,\ 0<Y<k`$ we have
```math
\dot Y=(k-Y)h_l,\qquad
\dot X=-h_o(X-k)+\int_l^1 u(k-uX)w(u)\,du .
\tag{14}
```
Indeed at slope $`u\ge0`$ in the $`e,f`$ frame the absolute projections give
$`q=Q(u)/\sqrt{1+u^2}`$ with $`Q(u)=k\max(1,u)-\max(uX,Y)`$. By symmetry the transverse force at slope zero is zero. At infinite slope the longitudinal force is $`\pi(k-X)/4`$ by reflection and the complementary gate identity $`G(v)+G(-v)=\pi(ke-\langle n\rangle)/2`$, obtained by taking the odd part of the residual. Integrating the angular derivative to slope $`l`$ gives $`\int_0^l Qw`$ transversely and $`\pi(k-X)/4+\int_l^\infty uQw`$ longitudinally. Substitution of $`1/u`$ above one gives (14).

The incoming asymptotics start in this region. At $`X=k`$ the longitudinal force is positive, and $`k-Y`$ stays positive by its linear equation. Extending the integral down to zero increases it, giving $`\dot X\le-(\pi/2)(X-s_0)`$ since $`j_1=1/4`$ and $`h_o+\int_0^1u^2w=\pi/2`$. Thus $`X\le s_0`$ by integration from the incoming end. Now $`h_l`$ is bounded below after any fixed time, and $`\dot X\le-h_o(X-k)+(k-Y)/4`$, so $`(X,Y)\to(k,k)`$ exponentially.

For a passive label $`z\in[0,1]`$, write $`xe+yf`$ for its row and $`v=y/x`$. For $`0\le v\le l`$ the same integration gives
```math
\dot y=(k-Y)h_v,\qquad \dot x=\dot X+(k-Y)(j_l-j_v).
```
For $`0<z<1`$ initially $`0<y<Y`$ and $`v<l`$. While ordered, $`x-X`$ and $`Y-y`$ are nondecreasing from zero at the incoming end, the latter strictly positive. This preserves order, since $`x\ge X`$ and $`y<Y`$ imply $`v<l`$. At $`z=0`$ reflection forces $`y=0`$ and the same equation gives $`x\ge X`$. At $`z=1`$ uniqueness gives the active trajectory. Since $`j_l/h_l`$ is an increasing weighted mean,
```math
k\le X\le x\le X+\int_{-\infty}^t(k-Y)j_l\,dt
\le s_0+k j_1/h_1< 2.1 .
```
Together with $`0\le y\le k`$ and reflection these bounds place all reference radii strictly between one and three.

### Comparison with finite samples

Couple two finite laws by splitting their weights into common weighted pairs. Copying paths solves the split equations, so uniqueness preserves all original trajectories. In either system a passive copy of an active label also follows its active path. Write $`\Delta=\langle|z-\tilde z|\rangle`$ on the coupled active pairs and use a common raw label $`\zeta`$ for one passive pair. The two means differ by at most $`\Delta`$. Thus the differences of centered free coefficients cost at most $`2\Delta`$ on average and $`\Delta`$ at the passive pair, including $`\zeta=0`$. This last difference need not vanish.

Let $`D_0`$ be the supremum over $`t\le t_0`$ of $`e^{-\lambda t}\|h(t)-\tilde h(t)\|_{\rm pair}`$. The two equations now have the same weights and $`J`$. Taking $`r_0=8e^{\lambda s}`$ at time $`s`$ in (12) gives
```math
D_0\le 3\Delta+C e^{\lambda t_0}D_0 .
```
Take $`t_0`$ sufficiently negative once for both norms. On the annulus $`1/2\le r\le4`$, the gate arc estimate and $`|S_n-S_{\tilde n}|\le |n-\tilde n|`$ on the circle give
```math
|G(n_i)-\widetilde G(\tilde n_i)|
 \le C\big(|n_i-\tilde n_i|+\langle|n-\tilde n|\rangle\big).
```
Gronwall in the pair norm gives a bound $`C_T\Delta`$ through any fixed $`T`$ while the annulus holds. In one field with passive labels $`\zeta,\zeta'`$, the active differences vanish and the free difference is $`|\zeta-\zeta'|`$. The contraction estimate with this free difference and then Gronwall give $`C_T|\zeta-\zeta'|`$.

For fixed $`T`$ first extend the reference passive labels to $`[-1-\eta_T,1+\eta_T]`$ for some $`0<\eta_T\le0.2`$. Compare to the nearest label in $`[-1,1]`$, choosing $`C_T\eta_T<1/4`$. The reference bounds exclude a first exit from the annulus and give radii in $`[k-1/4,3+1/4]`$. Now include one passive copy on both sides for each raw label of the sample. All start inside the annulus on the incoming tail. Up to their common first exit the pair estimates apply separately, uniformly in the chosen label. If $`C_T\Delta<1/8`$ every sample radius stays strictly between one and four, excluding such an exit.

In applying this construction choose $`T`$ by (14) so the two reference rows and both axis forces are within $`\epsilon/2`$ of their limiting values. Match each outer group to its own atom up to the smaller mass. The unmatched mass is at most $`q_x+\sum_j|b_j-1/2|`$, where $`|b_2-1/2|\le q_x+|b_1-1/2|`$. Thus $`\Delta\le C(a+q_x+|b_1-1/2|)`$. Take $`\gamma\le\eta_T`$ small enough for the preceding comparisons. Each outer row differs from the reference atom trajectory by at most $`C_T(\Delta+a)`$, comparing first at the same raw label and then within the reference field. At a fixed axis the force difference is bounded by $`C\langle|n-\tilde n|\rangle\le C_T\Delta`$. This proves the entry criterion after reducing $`\gamma`$. Within either outer group the diameter through $`T`$ is at most $`2C_T a`$ by the single-field comparison, also for unequal group counts satisfying the criterion.

## 4. Evolution of the two outer groups

Use row integrals with the original probability, writing $`\int_j`$ for outer group $`j`$ and $`\int_b`$ for their union. Work from $`T`$ with $`b_j\ge1/3`$. Use $`\theta_i`$ for the unsigned angle from the assigned teacher. Provisionally the outer radii are in $`[1,4]`$ and their angles to the assigned axes at most a small $`\delta>0`$. The central radii are in $`[1/2,6]`$, with arbitrary directions. On the outer groups write
```math
n_i=a_i u_j+d_i u_{3-j},\quad a_i>0,\quad |d_i|=r_i\sin\theta_i,\qquad
D_b=\int_b |d_i|,\quad M_b=\int_b r_i\theta_i^2\le 2\delta D_b .
```
Define $`A(c_1,c_2)=A_{u_1}c_1+A_{u_2}c_2`$, $`H=A^*A`$, $`P=AH^{-1}A^*`$, $`g_j=G(u_j)`$, $`g_{\rm ax}=(g_1^\top,g_2^\top)^\top`$ and
$`E^2=g_{\rm ax}^\top H^{-1}g_{\rm ax}=\|PR\|_2^2`$.
Here $`E\ge0`$. The Gram matrix is positive definite by testing on the two mixed quadrants. We impose a small upper bound on $`E`$ provisionally.

### Projection at both ends of each sector

With $`c_j=u_j-\int_j n_i`$,
```math
R=Ac-C_b-C_x,\qquad C_b=\int_b(S_{n_i}-A_{u_j}n_i),\qquad C_x=\int_{\rm central}S_{n_i}.
```
Here the index $`j`$ in the integrand is the assigned group. Each crossing error is even and nonnegative off the gate boundaries. It equals the absolute preactivation on two disagreement arcs of length $`\theta_i`$, vanishing elsewhere. Its circle integral is $`2r_i(1-\cos\theta_i)`$. Thus
$`\|C_b\|_1\le M_b`$, $`\|C_b\|_\infty\le C D_b`$ and $`\|C_x\|_\infty\le6q_x`$. Applying $`H^{-1}A^*`$ and using bounded features gives
```math
|c|+\sup_{v\ne0}|G(v)|\le C(E+M_b+q_x).
\tag{15}
```
In the force decompose the residual as $`PR-(I-P)C_x-(I-P)C_b`$. The first term has circle supremum $`O(E)`$, the second $`O(q_x)`$, and the second and third give zero force at the two teachers. Hence the changes in the first two forces from the assigned teacher cost $`C\theta_i(E+q_x)`$ by the gate arcs. This estimate uses no sector condition on central rows.

Write $`G_b^0(v)=-A_v^*(I-P)C_b`$. We derive the normal component near each teacher. Start at either teacher and turn toward the other positive teacher (inner) or its negative (exterior). Let $`t\in(0,\pi/2)`$ be the turning angle and $`b(t)=(\sin t,\cos t)^\top`$. On perpendicular unit inputs the doubled crossing error in this sector is a sum $`H_s`$ over outer sources in it, with row weights. In this section $`\alpha`$ denotes a source angle. A source at distance $`\alpha`$ from the starting end gives $`2r\sin((\alpha-t)_+)`$ and one at distance $`\alpha`$ from the far end gives $`2r\sin((\alpha+t-\pi/2)_+)`$. This follows by evaluating the preactivation on the disagreement arcs, taking source directions modulo $`\pi`$.

The sum of the two antipodal residual values for $`-(I-P)C_b`$ on these inputs is
```math
q_b^0(t)=b(t)^\top B^{-1}\int_0^{\pi/2}b(v)H_s(v)\,dv-H_s(t),\qquad
B=\begin{pmatrix}\pi/4&1/2\\1/2&\pi/4\end{pmatrix}
+\begin{cases}0&\text{inner},\\(\pi/2)I&\text{exterior}.\end{cases}
\tag{16}
```
Indeed the odd and even parts of $`2Ah`$ on the circle are $`(h_1+h_2)\cdot x`$ and $`\sum_j\operatorname{sgn}(x_j)h_j\cdot x`$. On mixed inputs the even sinusoid is parametrized by the difference, on same-sign inputs by the sum, up to orthogonal coordinate changes. These inputs correspond respectively to inner and exterior lines. For example starting at $`u_1`$ choose representatives $`x=(\sin t,-\cos t)`$ inside and $`x=(\sin t,\cos t)`$ outside. The coefficients in the $`b(t)`$ basis are then $`\operatorname{diag}(1,-1)(h_1-h_2)`$ and $`h_1+h_2`$. Starting at $`u_2`$ exchanges the two indices and coordinates. The two coefficient vectors vary independently. In the least squares problem for $`2C_b`$, using one representative of each antipodal pair, the odd part adds $`(\pi/2)|h_1+h_2|^2`$ since its squared integral is over a half-circle. The even Gram matrix on either quadrant is $`\int bb^\top`$. This proves (16).

For a target angle $`t\le\delta`$ the component along the direction of turning at the start is $`\int_0^t q_b^0(v)\cos v\,dv`$, by the zero initial force and angular differentiation almost everywhere. For a unit source at distance $`\alpha\le\delta`$ from the starting end, the sinusoid costs $`C\alpha^2`$ pointwise. The integrated hinge against cosine is at least $`c\alpha\min(t,\alpha)`$ by restricting to $`[0,\min(t,\alpha/2)]`$. Since $`t\alpha^2\le\delta \alpha\min(t,\alpha)`$, for small $`\delta`$ the negative of this force component dominates $`c\alpha\min(t,\alpha)`$. The full vector has norm at most $`C\alpha\min(t,\alpha)`$. For a unit source at distance $`0<\alpha\le\delta`$ from the far end, the hinge is absent near the start. Its integral is comparable to $`\alpha^2`$ and its normalized moment vector tends to $`(1,0)^\top`$ as $`\alpha\downarrow0`$. Both inverses in (16) have strictly negative off-diagonal entry. Thus the sinusoid near the start lies between $`-C\alpha^2`$ and $`-c\alpha^2`$, uniformly for sufficiently small $`\delta`$ by continuity at $`(t,\alpha)=(0,0)`$ after division by the hinge integral. The negative turning component is therefore at least $`ct\alpha^2`$ and the vector norm at most $`Ct\alpha^2`$. Sources at zero distance contribute zero. Sources in the other sector give zero by (16) and the zero initial force.

Both vector bounds are at most $`Ct\alpha`$ per unit source length. Sum using $`\int_b r_i\theta_i\le 2D_b`$ and the common sign of the turning components. With $`\operatorname{sgn}(0)=0`$ and $`N_i=-\operatorname{sgn}(d_i)u_{3-j}\cdot G_b^0(n_i)`$, this gives
```math
\begin{aligned}
0\le N_i\le |G_b^0(n_i)|&\le C N_i,\qquad |G_b^0(n_i)|\le C\theta_i D_b,\\
\dot d_i&=u_{3-j}\cdot g_j-\operatorname{sgn}(d_i)N_i
             +O(\theta_i(E+q_x)).
\end{aligned}
\tag{17}
```
For a subset $`S`$ of one group and sign,
```math
\int_S N_i\ge c\left(\int_S |d_i|\right)^2 .
\tag{18}
```
Indeed restrict the pair integral to target angle $`t\le \alpha`$, the source angle. The kernel dominates $`cr_{\rm source}\alpha t\ge c'|d_{\rm source}d_{\rm target}|`$ by the upper radius bound. At least half the symmetric product integral remains, including ties.

### Centering and travel

Let $`m_j=b_j^{-1}\int_j d_i`$, $`Z=\sum_j\int_j|d_i-m_j|`$. By (15),
```math
\sum_j |m_j|\le C(E+M_b+q_x),\qquad D_b\le Z+\sum_j b_j|m_j| .
\tag{19}
```
We claim that with a fixed sufficiently small $`\nu_0>0`$, for $`W_b=Z+\nu_0 E`$,
```math
D_b+E\le C(W_b+q_x),\qquad
W_b'\le-c(E+D_b^2)+Cq_x^2\le-c'W_b^2+Cq_x^2 .
\tag{20}
```
The first bound follows by absorbing $`C\delta D_b`$ in (19).

Differentiate the stacked vector $`g_{\rm ax}=A^*R`$. Its derivative is $`-A^*\langle A_{n_i}\dot n_i\rangle`$. The central cost is at most $`Cq_x(E+M_b+q_x)`$ by (15). On outer rows replace velocities by $`g_j`$ using (17) and the two other force estimates, then gates by axis gates at matrix cost $`C\theta_i`$. Since $`\int_b\theta_i\le C D_b`$, the main term is $`-H\operatorname{diag}(b_1 I,b_2 I)g_{\rm ax}`$ with total error bounded by
$`C(D_b^2+q_x^2+(D_b+q_x)E)`$.
For $`E>0`$ the main contribution to $`EE'`$ is exactly $`-\sum_j b_j|g_j|^2`$. Norm equivalence and $`b_j\ge1/3`$ yield
```math
E'\le-c E+C(D_b^2+q_x^2)
\tag{21}
```
for small $`\delta,q_x`$.

In $`Z'`$ the common velocity in (17) cancels. Denote by $`N_{j,\pm}`$ and $`D_{j,\pm}`$ the integrals of $`N_i`$ and $`|d_i|`$ on each sign. Replacing $`\operatorname{sgn}(d_i-m_j)`$ by $`\operatorname{sgn}(d_i)`$ in the direct normal term costs $`CD_b|m_j|`$ per group since a discrepancy requires $`|d_i|\le |m_j|`$. The mean subtraction contributes $`b_j^{-1}(N_{j,+}-N_{j,-})\int_j\operatorname{sgn}(d_i-m_j)`$, at most $`|N_{j,+}-N_{j,-}|`$, leaving dissipation at least $`2\min(N_{j,+},N_{j,-})`$. By (18) this dominates $`c\min(D_{j,+},D_{j,-})^2`$. The smaller masses sum to $`(D_b-\sum_j b_j|m_j|)/2`$. The velocity errors and their means cost at most $`2C\int_b\theta_i(E+q_x)`$. Thus
```math
Z'\le-cD_b^2+C D_b\left(E+q_x+\sum_j|m_j|\right).
```
All norm derivatives here are taken almost everywhere, with zero derivative almost everywhere on zero sets. Choose $`\nu_0`$ small enough to absorb the quadratic error in (21), then the angle and force tolerances sufficiently small. Use (19), $`M_b\le2\delta D_b`$, $`D_b\le4\delta`$ and Young's inequality on $`D_b q_x`$. This proves (20) since $`Z\le2D_b`$ and $`E\le1`$.

For each group and sign take the maximum $`h_{j,\pm}`$ of $`(\pm d_i)_+`$ in that group, and let $`H_d`$ be their sum. At a positive maximum attained by a row of angle $`t`$, all source angles in that group and sign satisfy $`\alpha\le Ct`$ by the radius bounds. Thus $`\alpha\min(t,\alpha)\ge c \alpha^2`$. The starting-end estimate used in (17) yields
```math
H_d'\le -c M_b+C(E+q_x).
\tag{22}
```
Indeed every positive maximizer obeys the corresponding inequality. At zero the corresponding moment vanishes and the maximum has derivative zero almost everywhere there.

Take a fixed $`s_*>0`$ and continue up to $`T+s_*/q_x`$, interpreted as infinity when $`q_x=0`$. On any provisional subinterval starting at $`T`$, (20) gives
```math
W_b(t)+c\int_T^t E\,ds\le W_b(T)+Cs_* q_x .
```
Integrating (22) and then (15) bounds the travel of **each** row by
```math
C\big(H_d(T)+W_b(T)+s_*\big).
\tag{23}
```
Fix the tolerances of (20) first, with $`\delta<b/2`$. Choose $`s_*`$ small, then prescribe sufficiently accurate entry in Section 3, choose $`T`$, and finally reduce $`\gamma`$ in (13). Indeed $`H_d(T)+W_b(T)\le C\epsilon`$, and (13) gives $`b_j\ge1/2-\gamma`$. Choose the parameters so the bound in (23) plus $`\epsilon`$ is below $`\delta/4`$, and $`W_b(T)+Cs_*\gamma`$ is below $`\nu_0`$ times the force tolerance. The travel keeps the radii and angles strictly inside their bounds and gives $`\phi_j>1`$ on the outer groups. The bound on $`W_b`$ keeps $`E`$ strictly small. This excludes every first exit. All choices precede the width and empirical fractions.

For $`q_x>0`$, scalar comparison in (20) gives $`W_b(t)\le Cq_x+C/(t-T)`$ for $`t>T`$, since $`Mq_x+M/(t-T)`$ is a supersolution for $`M>0`$ with $`c'M^2\ge\max(M,C)`$ and diverges at $`T`$. At the final time $`D_b+E\le C_{s_*}q_x`$. The residual decomposition and (15) give $`\|R\|_\infty\le C(E+M_b+q_x+D_b)`$, hence $`\ell\le C q_x^2`$. Reduce $`\gamma`$ if necessary and apply Section 2 with $`d=C' q_x`$, $`p_0=1/3`$, $`l=1`$. The sample is nonconstant. At the exact limit $`\phi_j`$ is the normalized length on ray $`j`$, zero elsewhere. A failed row has limiting $`\phi_j<1/2`$ for its assigned ray and therefore crosses $`1/2`$ at finite time. Thus at most $`Cmq_x`$ outer rows fail the stated assignment and length test. When $`q_x=0`$, (23) keeps all rows near their assigned axes forever, and (20) gives $`D_b+E\to0`$. There are no failures.

## 5. Sampling and interpolation

Let $`C_f`$ be the fixed failure constant of Section 4. Decrease $`\gamma>0`$ so that $`(1+C_f)\gamma\le1/4`$. On (13) each group then supplies at least $`m(1/2-\gamma-C_f\gamma)\ge m/4`$ successful outer rows. Set
```math
a_*=\min(10^{-17},\gamma/8),\qquad p_*=\min(1/8,\gamma/8).
```
The counts $`mq_x,k_+=mb_1`$ have binomial marginals with probabilities $`p,(1-p)/2`$. If both empirical fractions differ from these probabilities by at most $`\gamma/4`$, the left side of (13) is at most $`a_*+3p_*/2+\gamma/2<\gamma`$. Binomial concentration bounds the probability of failure by $`4e^{-m\gamma^2/8}`$. This proves assertion 1. Call a sample successful when (13) holds.

For two successful samples the residual on an interpolating segment is the sum of nonnegative convexity defects since the endpoints fit exactly. Equal-ray pairs and pairs containing a zero give zero. A pair with normalized lengths $`r,r'`$ on rays $`1,2`$ gives
```math
\frac{\mathbf1_{\{x_1x_2<0\}}}{m}
\min((1-v)r|x_1|,v r'|x_2|),
\tag{24}
```
by the two signs of the preactivations. Reverse the coordinates for the other orientation.

Assign zeros arbitrarily to either ray for counting. The first-ray count in each sample differs from $`k_+`$ by at most $`Cmq_x`$, allowing both central and unsuccessful outer rows. Thus the absolute difference $`D`$ of first-ray counts is at most
```math
|k_+-k'_+|+Cm(q_x+q'_x).
\tag{25}
```
In the group with surplus on each side reserve its $`D`$ smallest rows, pair all remaining rows on like rays and then pair the reserves. Each surplus group has original mass one and count at least $`m/4`$, so its reserve (including any assigned zeros) has original mass at most $`4D/m`$ by comparison of averages. By (24) the defect is bounded by $`4D|x|/m`$ uniformly in $`v`$. Hence $`\mathcal B\le C D^2/m^2`$. The second moments satisfy
```math
\mathbb E(k_+-k'_+)^2\le m/2,\qquad
\mathbb E q_x^2=p^2+p(1-p)/m .
```
Using the universal bound on the exceptional event proves assertion 2.

Suppose $`p\le K/\sqrt m`$. Uniformly in this range, both empirical central fractions are at most $`(2K+1)/\sqrt m`$ with probability tending to one since the threshold exceeds the mean by at least $`(K+1)/\sqrt m`$ and the variance is at most $`K/m^{3/2}`$. Also
```math
(k_+-k'_+)/\sqrt m\ \Longrightarrow\ N(0,1/2)
```
along every sequence of admissible laws as $`m\to\infty`$. Indeed the paired indicator differences are independent, centered and bounded by one, with variance $`(1-p^2)/2`$. Thus the bounded triangular-array central limit theorem applies. For each fixed $`A`$ the probability of exceeding $`A`$ is bounded below uniformly for sufficiently large widths, since otherwise a violating sequence contradicts this limit.

On two successful samples, for any permutation discard pairs containing any central or unsuccessful outer row. At most $`Cm(q_x+q'_x)`$ pairs are discarded, each changing the signed positive outer count difference by at most one. Among retained pairs the signed difference counts the two opposite orientations with opposite signs. Here take $`C=1+C_f`$. Choose $`A>1+2C(2K+1)`$. By the union bound, with probability at least $`c_K>0`$ for all large widths, both samples are successful, both fractions obey the bound, and $`k_+-k'_+>A\sqrt m`$. Then every permutation retains at least $`\sqrt m`$ opposite pairs with both normalized lengths at least $`1/2`$.

At the midpoint each contributes at least $`\min(|x_1|,|x_2|)/(4m)`$ on mixed quadrants. Since
```math
\mathbb E[\mathbf1_{\{x_1x_2<0\}}\min(|x_1|,|x_2|)^2]
=\frac4\pi\int_0^{\pi/4}\sin^2 t\,dt=\frac12-\frac1\pi ,
```
summing before squaring gives $`\mathcal B\ge (1/2-1/\pi)/(32L_0m)`$ there. This gives the large-width lower bound.

For every $`m\ge3`$, the event of only outer tags in both runs has probability $`(1-p)^{2m}`$. Conditionally the two samples are independent with iid symmetric labels of law $`(\mu+\check\mu)/2`$ and $`a\le10^{-17}`$. Theorem R of [R] has the same flow normalization and includes the endpoints in its barrier. Its law-independent lower bound gives
```math
\mathbb E\mathcal B\ge (1-p)^{2m}c/m .
```
Choose $`m_0(K)\ge3`$ so the large-width estimate holds from that width on. Over $`3\le m<m_0(K)`$ the factor is at least $`(1-p_*)^{2m_0(K)}>0`$. Taking the smaller lower constant and using assertion 2 with $`C_K=C(1+K^2)`$ proves assertion 3. At width two an atomless law gives two nonconstant samples almost surely. Each limit then consists of exactly the two unit teachers by Section 3, giving zero barrier.
$`\square`$

