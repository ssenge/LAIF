# Four incoming lines

Every incoming block of four new lines with arbitrary finite offsets, any number of old lines and sufficiently small normalized reserve converges to the prescribed measure. For networks, four consecutive dates may be treated together under the conditions of Theorem 1. If three dates stay within bounded distance of one another while the fourth separates from them, the fourth weight contributes to the reserve of the triple.

We write CG, CP, CW, CT and TW for `PROOF_CLOSE_GROUPS.md`, `PROOF_CLOSE_PAIR.md`, `PROOF_CLOSE_WEIGHTS.md`, `PROOF_CLOSE_TRIPLES.md` and `PROOF_THREE_WEIGHTS.md`. All terminating decimals in inequalities are exact.

## 1. Finite networks

Let $e_1,\ldots,e_k$ be orthonormal in $\mathbb R^D$ and let $X$ be standard Gaussian there. With $v_+=\max(v,0)$ use
$$
\begin{array}{c|c|c}
 & f_\Theta(X)& f_*(X)\\ \hline
 |x|&\sum_l |z_l|\,|z_l^TX|&\sum_i a_i|e_i^TX|\\
 \mathrm{ReLU}&\mathbf b^TX+\sum_l |z_l|(z_l^TX)_+
 &\mathbf b_*^TX+\sum_i a_i(e_i^TX)_+
\end{array} \tag{1}
$$
where $\mathbf b_*$ is arbitrary. Train all parameters in the Euclidean metric, summing squared lengths over the rows. Draw independent $Y_l\sim N(0,S_0 I_D/(mD))$, $1\le l\le m$. Start with the $m$ rows $Y_l$ for absolute values and the $2m$ rows $\pm Y_l/\sqrt2$ and $\mathbf b_0=\mathbf b_*+\tfrac12\sum_i a_i e_i$ for ReLU. There are no subsequent constraints. In the uniform continuum integrate over uniform spherical probability with the corresponding $L^2$ metric and initial row $\sqrt{S_0}\,\omega$ for label $\omega$.

For independent copies $X_j$ of $X$, independent also of the initialization, put
$$
 \mathcal L=\tfrac12\mathbb E(f_\Theta-f_*)^2,\qquad
 \mathcal L_N=\tfrac1{2N}\sum_{j=1}^N(f_\Theta(X_j)-f_*(X_j))^2 . \tag{2}
$$
Use negative gradient flow in physical time $s_{\rm phys}$. For empirical flow allow any absolutely continuous solution with negative formal gradient almost everywhere, taking slopes independently at each kink for each row and observation in $[-1,1]$ for absolute values and $[0,1]$ for ReLU. The differential at a zero row is zero. Also allow the smaller inclusion using the closed convex hull of limits of ordinary gradients at nearby differentiability points. Full batch descent subtracts the step size times any formal gradient at each step.

Let $\mu=\sqrt{2/\pi}$ and let $\ell=1,1/2$ respectively. For $\kappa\ge1$ use natural logarithms and set
$$
 \alpha=\pi/2,\qquad \beta=\alpha-1,\qquad
 t=\ell^2\mu^2s_{\rm phys},\qquad t_i=\frac{\log D}{2a_i},\qquad
 t_0=(\kappa+1)\log D . \tag{3}
$$
In the continuum let $M$ integrate $|z|^2\delta_u$ for $u=z/|z|$, omitting zero rows. Write $u_i=e_i^Tu$, denote the projection to the teacher coordinates by $M_{\rm proj}$ and let $\pi_i$ give equal shares of unit mass to the two poles of line $i$.

**Theorem 1.** Fix $\kappa\ge1$ and $c_1,c_2>0$ in (4). For $k=4$ the conclusions below hold for each fixed list of weights, with powers independent of the list. There is also the following sufficient condition on a sequence of varying lists of four. Order the dates increasingly in each dimension and let $b_3$ be the bound in TW Theorem 2. On every subsequence on which $t_3-t_1$ stays bounded and $t_4-t_3\to\infty$, require $\limsup a_4/a_3\le b_3$. Then the conclusions hold along the sequence, with the same powers. In particular a bounded last gap suffices. Section 9 gives an equivalent block condition for the unrestricted assertion.

For the uniform partition assertion fix an integer $k\ge1$. Fix the constants $K(n,h)\ge1$ of CG (11) for $3\le n\le6$ and integers $h\ge0$, increasing them if necessary to be nondecreasing in $h$. There exists $b_*=b_*(k)\in(0,1)$ such that for every $\kappa\ge1$ there are $0<\eta\le\rho<\infty$ and $0<P<\infty$ with the following property. For every fixed $0\le C_0<\infty$ there is a finite $G>\max(\rho,C_0,\kappa\sqrt{k})$. Fix $c_1,c_2>0$ and allow deterministic data varying with $D$ such that
$$
 1/\kappa\le a_i\le\kappa,\qquad c_1/D\le S_0\le c_2D . \tag{4}
$$
Order the lines by increasing date $t_i$. Require a partition of the whole list into consecutive nonempty pieces with adjacent gaps between pieces at least $G$. Each piece must satisfy at least one of the following conditions.

1. It has at most two members.
2. Its last date minus its first is at most $\rho$.
3. It has $n\in\{3,4,5,6\}$ members. With $a_+,a_-$ its largest and smallest weights, $r$ the number of lines before the piece and $h$ the number after it, require
$$
 s_D=a_+(t_{\rm last}-t_{\rm first})
     =\frac{(a_+-a_-)\log D}{2a_-},\qquad
 r\ge K(n,h)(1+s_D)^2 . \tag{5}
$$

4. It has $n\ge3$ members, some $n-1$ of its dates have diameter at most $\eta$, and the total weight of all lines after the piece is at most $b_*a_-$, where $a_-$ is the smallest weight in the piece.
5. It has three members and the total weight after it is at most $b_*a_-$, where $a_-$ is the smallest weight in the piece.
6. It has four members. Write $a_{(j)},t_{(j)}$ in local date order. The total weight after the piece is at most $b_*a_{(4)}$. Require either $t_{(4)}-t_{(3)}\le C_0$ or that the total weight after its third member, including the fourth, be at most $b_*a_{(3)}$.

Counts and sums include the whole list. Conditions 5 and 6 have no earlier count requirement. The uniformity over data stated below concerns the partition assertion. In the separate sequence assertion for four lines the dimension thresholds and the constants in the learning time estimates may depend on the sequence.

For the partition assertion one may equivalently cut at every adjacent gap at least $G$ and test the resulting pieces. Indeed, extra cuts preserve condition 1. They cannot divide a piece of condition 2 since $G>\rho$, or one of condition 3 since (5) gives spread at most $\kappa\sqrt{k}$. In condition 4 the close subset stays together and satisfies condition 2 if separated from the exceptional member. A cut in condition 5 leaves only singletons or pairs. In condition 6 a surviving final triple satisfies condition 5. A surviving initial triple requires a cut at the last gap, so only the second alternative can apply and it gives condition 5 for that triple. All smaller fragments satisfy condition 1. Moreover, in the second alternative $a_{(4)}\le b_*a_{(3)}$, so the last gap is at least $(1-b_*)\log D/(2\kappa)$. Thus for sufficiently large $D$ only the first alternative of condition 6 is needed after making all these cuts.

A sufficient condition for dropping both alternatives in condition 6 and allowing all varying lists for $k=4$ is success of arbitrary three-line blocks with any old count and normalized reserve up to $1+b_*$.

Then as $D\to\infty$ the following assertions hold.

1. **Population flow.** For every $m\ge\lceil D^P\rceil$ the loss at normalized time $t_0$ is $o(1)$ in probability. With probability $1-o(1)$ the parameters converge to an exact fit. In the uniform continuum the loss at $t_0$ is $o(1)$ and for each sufficiently large $D$ it tends to zero as time tends to infinity.
2. **Finite samples and full batch descent.** Take $m=\lceil D^P\rceil$. For fixed $A>0$ there are $T,C_{\rm s}>0$ depending only on $k,\kappa,A$ such that with joint probability $1-o(1)$, simultaneously for both models and every prefix $N\ge\lceil D^{C_{\rm s}}\rceil$, all empirical flows have **population loss** at most $D^{-A}$ at physical time $D^T$. Both inclusions admit global solutions. Every full batch descent with step $D^{-C_{\rm s}}$ has this accuracy at index $\lfloor D^{C_{\rm s}+T}\rfloor$.
3. **Learning times.** In the uniform continuum, for fixed $1/2<q<1$ and $0<\theta<1$, the first normalized time with $M\{u_i^2\ge q\}\ge\theta a_i$ is $t_i+O(1)$. The same estimate holds for first simultaneous attainment within an exact tie. For a cut after a distinct date let $I$ contain all lines through it. At times with diverging delay after that date and diverging time remaining to the next distinct date, requiring only the delay for the final cut,
$$
 M_{\rm proj}=\sum_{i\in I}a_i\pi_i+\sum_{j\notin I}a_j\delta_0+o(1),
 \qquad \frac{\mathcal L}{\ell^2\mu^2}=\frac\beta2\sum_{j\notin I}a_j^2+o(1). \tag{6}
$$
The measure error is weak.

For the partition assertion the asymptotics are uniform over the indicated deterministic data and population widths at fixed $C_0$. Events may depend on the data. Dimension thresholds may depend on $c_1,c_2$ and time offsets also on $q,\theta$. The empirical assertions concern the specified finite times.

## 2. Incoming blocks

We use CT (7) to (11) in units with common new weight one. For common weight $a>0$, divide weights, masses and potentials by $a$, energy by $a^2$ and multiply translated time by $a$. The incoming factors are unchanged.

Let $d\ge0$ denote the number of old lines with weights $a_l\ge1$. There are $n$ new lines and a reserve $b\ge0$. All lines are mutually orthogonal. Write $\pi_l^{\rm o}$ for the old pole pairs and identify the new closed unit ball with the hemisphere $u=(x,y)$, $y=\sqrt{1-|x|^2}$. The origin denotes zero projection. With $\nu$ a positive measure on this ball invariant under each coordinate reflection, put
$$
\begin{aligned}
 N&=n+b,\qquad M_*=\sum_l a_l\pi_l^{\rm o}+\sum_i\pi_i+b\delta_0,
 &M&=\sum_l m_l\pi_l^{\rm o}+\nu,\\
 R&=\nu(1),\qquad \delta_l=m_l-a_l,
 &c&=R-N+\sum_l\delta_l .
\end{aligned} \tag{7}
$$
Use projected dot products in the orthogonal sum, even for self interaction. Set
$$
\begin{aligned}
 J(z)&=\sqrt{1-z^2}+z\arcsin z-1,\qquad U(z)=\arcsin(z)/z,\quad U(0)=1,\\
 E&=\tfrac12\iint(1+J(X\cdot V))\,d(M-M_*)(X)\,d(M-M_*)(V),\\
 Q(x)&=\int J(x\cdot v)d\nu(v),\qquad f(x)=\sum_iJ(x_i)-Q(x),\\
 h(x)&=c-f(x),\qquad h_l^{\rm o}=c+\beta\delta_l,\\
 B_i&=\int v_i^2d\nu,\qquad F_i=1-B_i,\qquad
 D_i=f(e_i),\qquad H_i=\alpha-\int v_i\arcsin v_i\,d\nu .
\end{aligned} \tag{8}
$$
Here $h$ and $h_l^{\rm o}$ are the potential on the new ball and the old poles. Use the spherical gradient $\nabla_s$ on the lift, extending evenly across $y=0$. Derivatives in $x$ use the continuous first derivatives up to the boundary.

Take independent standard normal labels $g_i$ with joint law $\mathbb P$. An incoming block is an entire solution with bounded total mass, positive differentiable $m_l$ and measurable labelled paths $u(t,g),w(t,g)$ with $\nu_t=x(t,\cdot)_\#(w(t,\cdot)d\mathbb P)$. On a common set of full probability the paths are differentiable with $y,w>0$ at every finite time. With $p=x/y$ the equations are
$$
 \dot u=\nabla_s f,\qquad \dot x=(I-xx^T)\nabla f,\qquad
 \dot y=-y\,x\cdot\nabla f,\qquad
 (\log w)'=4(f(x)-c),\qquad (\log m_l)'=-4h_l^{\rm o}. \tag{9}
$$
Dots and primes refer to normalized time. For $\tau_i\ge0$ with $\min_i\tau_i=0$ put $\lambda_i=e^{-\tau_i}$. Require for some $\gamma>0$ at $-\infty$ and on the same set of labels
$$
\begin{gathered}
 m_l\to a_l,\qquad \nu\rightharpoonup N\delta_0,\qquad
 |c|+\max_i B_i=O(e^{\gamma t}),\qquad e^{-t}p_i(t,g)\to\lambda_i g_i,\\
 w(t,g)=N\exp\left(4\int_{-\infty}^t[f(v,x(v,g))-c(v)]\,dv\right).
\end{gathered} \tag{10}
$$
The weight identity holds at every time. Weak convergence uses continuous tests.

Call a block successful if, as $t\to+\infty$,
$$
\begin{gathered}
 E(t)\to0,\qquad m_l(t)\to a_l,\qquad
 \nu(t)\rightharpoonup\sum_i\pi_i+b\delta_0,\qquad M(t)\rightharpoonup M_*,\\
 \|h(t)\|_{C^2}+\|f(t)\|_{C^2}\to0,\qquad
 h_l^{\rm o}(t)\to0,\qquad c(t)-D_i(t)\to0,\qquad D_i(t)\to0 .
\end{gathered} \tag{11}
$$
The norms use the spherical lift.

**Theorem 2.** There is an absolute $b_0>0$ such that for $n=4$, every $d\ge0$, arbitrary old weights at least one, arbitrary finite offsets and $0\le b\le b_0$, every incoming block satisfies (11).

This gives no general conclusion for large later weight or for blocks with five or more different offsets. In a partition a separated class of three preceding a fourth may have large later weight even when there is no weight after the four.

In Sections 3 to 8 use $L=1+d/\beta$, $\kappa_0=\beta+d$, $D=4+\kappa_0$ and $\lambda=4\beta$. Write $J_t=J(\sqrt t)$ and $U_t=U(\sqrt t)$. Define
$$
\begin{aligned}
 A&=\int(1-|v|^2)d\nu, &V_j&=\int v_j^2(1-v_j^2)d\nu,\\
 l(t)&=\beta t-J_t,&m(t)&=\beta t(1-U_t/\alpha),\\
 l_j&=\int l(v_j^2)d\nu=D_j-\beta F_j,&
 m_j&=\int m(v_j^2)d\nu=\beta(H_j/\alpha-F_j).
\end{aligned} \tag{12}
$$
The new indices on $m_j$ are distinct from old mass indices. We use TW (14), in particular
$$
 0\le l(t)\le\min(.071t,.342m(t)),\qquad m(t)\ge.207t\sqrt{1-t}. \tag{13}
$$

**Proposition 3.** Let $\nu$ be a finite positive measure on the closed unit four-ball invariant under coordinate reflections. Assume $B_j>0$ for every $j$, $R=4+Lc$ and $f=c$, $\nabla_s f=0$ on its support. Then for each $i$
$$
 \beta F_i+.70m_i\ge c,\qquad c_+\le p A+.59m_i,\qquad
 \begin{array}{c|rrrr}
 d&0&1&2,3&\ge4\\\hline
 p&.160&.145&.130&.1135\\
 P&.281&.255&.228&.199\\
 z&.560&.348&.187&0\\
 w&.281&.255&.228&.199
 \end{array} \tag{14}
$$
Here $p\le\beta P$. The last two rows are used in the proof.

**Proposition 4.** In three coordinates let a finite positive measure on the unit sphere invariant under each coordinate reflection have all three $B_j>0$, mass at least three, and $f=c\ge0$, $\nabla_{S^2}f=0$ on its support. Then $c=0$ and the measure is the sum of the three unit pole pairs.

## 3. Comparison at a maximum

We prove the first inequality of (14). Choose $t>0$ maximal among support squares on axis $i$. We have
$$
 B_i\le \max(4.57t,U_t). \tag{15}
$$
For $c\le0$ use $R\le4$. Otherwise, if any interior support point has nonzero $i$ component, stationarity there and the pure terms in the proof of CP (16), valid in four coordinates by CG §3, give $B_i\le\int v_i^2 U(x_i v_i)\,d\nu\le U(x_i)\le U_t$. In the remaining case only the spherical part contributes. Its mass is at most $\sum B_j\le8\beta$ by $0<Rc\le\beta\sum B_j-\sum B_j^2/2$ as in CG (17).

Use CG (21) to (27), with $k=\alpha/\beta$, $l=k/2-1$. By reflection take the maximizing component positive. At this maximizing point $x_{\rm test}$ we have $x_{\rm test}\cdot\nabla f=\partial_i f/\sqrt t$ by stationarity, with both sides zero in the interior. In the lower bound for each source contribution in CG (25) stop at $(1-t)(v/r)\arcsin(rv)+kJ(rv)$, with $r=\sqrt t$, $v$ the absolute source component and $x=v^2$. The teacher bound CG (27) is unchanged. For (14) we need the integrated source to dominate $\int x(.70 U_x+.30\alpha)$ up to the teacher gap
$$
 g=\alpha-(1-t)U_t-kJ_t-l(1-t)\ge0 . \tag{16}
$$
Indeed $k(\beta F_i+.70m_i)=\alpha-\int x(.30\alpha+.70U_x)$.
After division by $x>0$ the available difference is the following function, extended to $x=0$ by $J_z/z\to1/2$ as $z\downarrow0$.
$$
 b(x)=(1-t)U_{tx}+kt J_{tx}/(tx)-.70U_x-.30\alpha . \tag{17}
$$
Its minimum on $[0,t]$ is at an endpoint. For powers $x^n$, $n\ge1$, the coefficient divided by the positive coefficient of $U_x$ is
$t^n(1-t+kt/(2n+2))-.70$, decreasing. Thus the derivative can only change from positive to negative (divide by the power at the sign change), with endpoints by continuity.

For $t\le.99$, `maximum_test` bisects the interval and checks
$g-\max(4.57t,U_t)\max(0,-b(0),-b(t))\ge0$, using $J_z/z\ge1/2$ in boxes meeting zero. Indeed the required inequality is $g+\int x b(x)\,d\nu\ge0$, with zero product interpreted by continuity. Apply (15). For $.99\le t\le1$, $b(0)=lt-.30\beta>0$. Use $J_{t^2}\ge\beta-\alpha(1-t^2)/2$ and $\alpha-U_t\ge .9\sqrt{1-t}$ (write the complementary angle and use $\alpha(1-\sqrt t)\le.08\sqrt{1-t}$). Then $b(t)\ge .63\sqrt{1-t}-k\alpha(1-t)\ge0$. This proves the first assertion of (14).

## 4. Stationary inequalities

**Proof of the second assertion of Proposition 3.** Fix $i$.
In the rest of the static argument $p_j=v_j^2$, $a=1-|v|^2$, $M_{jk}=\int p_jp_k$, $N=m_i/.207$, $O=A+N$, $T=\sum_{j\ne i}F_j=A-Lc-F_i$. A subscript $g$ or $b$ restricts an integral to good or bad sources respectively. In particular $N$ always integrates the density $m(p_i)/.207$. Suppose
$$
 c>pA+nN,\qquad n=.59(.207)=.12213 \tag{18}
$$
with $p$ from the table. By the first assertion of (14),
$$
 T<z A-.081N,\qquad
 (z,w)=(.560,.281),(.348,.255),(.187,.228), (0,.199) \tag{19}
$$
in order of increasing count, with the third pair for both two and three old lines and the last for all larger counts. Here $z\ge1-p(L+1/\beta)$ and $w\ge p/\beta$.

At a support point write $u=x_i^2$ and sort the three outside squares $t\ge h\ge k$, ties by index. Put $s=1-t$, $v_0=1-t-h-k$, $r=k/h$ if $h>0$.

* On the original good set $t<1, v_0\le s/3$ draw the edge of $t,h$.
* Outside that set, if $u\le s/3$ and $k>0, t\ge.20$, the local test in Section 5 gives an immediate contradiction.
* Outside the original set, if $u\le s/3$, $k=0<h$, $t\ge.28$, draw the edge of $t,h$ as well. These are the added good points.

Call all remaining points bad, including all poles. The first rule has $h\ge s/3>0$ and the third requires $h>0$, so no edge joins a missing coordinate. All classes are Borel with the fixed tie rule. The edges are drawn from the support, including points of zero individual mass. Each edge has positive integrated product by continuity. On good sources either secondary product is at most $rth$. On bad sources any two outside products together cost at most
$$
 .20 A_b+2N_b, \tag{20}
$$
and all three cost at most 1.5 times this. Indeed with $w'=h+k$ the sum of any two is at most $tw'$. When $u\ge s/3$, $w'\le2u$ and $tu\le u(1-u)$. Otherwise either $w'=0$, or $t<.20,w'\le2t,v_0>.40$, or $t<.28,k=0,w'\le t,v_0>.44$. Hence $tw'\le.20v_0$ in these cases. To charge the $u$ part here one can use $u\le1/3$ and $.20u\le2u\sqrt{1-u}$. We use $m(u)/.207\ge u\sqrt{1-u}$ throughout.

Two more bad-source bounds will be useful.

1. For a vertex $o$ never leading at a bad point with $.39\le t<1$, its bad square mass **excluding poles** is at most $.65 A_b+2.32 N_b$. When $u\ge s/3$, a nonleader has $p_o\le\min(2u,(1-u)/2)$, bounded by $2.32u\sqrt{1-u}$ by splitting at $.20$. A leader has $t<.39$ and $s/3\le u\le s$. For $t>0$ the two endpoint ratios for $t/(u\sqrt{1-u})$ are $3t/(s\sqrt{1-s/3})$ and $\sqrt t/s$. Both increase to less than $2.32$ at $.39$, and the denominator is concave. Zero $t$ is immediate. In the other cases just listed $p_o\le.65v_0$, including $w'=0$ since a leading nonpole then has $t<.39$. Use $u\le1/3$.
2. On bad points the outside defects sum to at most $1.20 A_b+5N_b$. Their density is $(t+w')v_0+2tw'+2hk$. For $u\ge s/3$ the first term is at most $a+u(1-u)$, the others at most $2(t+w')w'\le4u(1-u)$. For $w'=0$ the first bound suffices. For $t<.20$ the density is at most $.6v_0+.24\le1.2v_0$, and for $k=0,t<.28$ at most $.56v_0+2(.28)^2\le1.2v_0$. Again use $u\le1/3$.

### A stronger energy budget

Let $E$ be the $J$ energy of the signed difference from the four unit
pole pairs, without the factor $1/2$. Integrating the support values
and evaluating at the poles gives
$$
 Dc+Lc^2+E=\beta A+\sum l_j. \tag{21}
$$
The series $J_t=\sum_{m\ge1}\eta_m t^m$ has
$\eta_m=\binom{2m-2}{m-1}/(4^{m-1}(2m-1)2m)$ by integration of
arcsine. Thus $E$ is a sum of squares of even moment differences with
these coefficients. Keep degree two, every pure higher power and the
mixed degree four terms. For $j\ne i$ put $b_m=\int p_j^m$. At
$m\ge2$ the contribution to $l_j$ less the corresponding pure energy,
in units of $\eta_m$, is
$$
 1-F_j-b_m-(1-b_m)^2=b_m-b_m^2-F_j\le1/4-F_j . \tag{22}
$$
Writing $e=\beta-1/2$, using $l_i\le.342(.207)N$ and
$eF_i-F_i^2/2\le e^2/2$ gives
$$
 (4+L/2)c-A/2-.342(.207)N+Lc^2+
 \tfrac12\sum_{j\ne i}F_j^2+\tfrac14\sum_{j<k}M_{jk}^2
 \le 3e/4+e^2/2 . \tag{23}
$$
Since $6\eta_2=1/4$, substitution of our prices gives
$$
 .22 A+.47 N+\tfrac12\sum_{j\ne i} F_j^2+\tfrac14\sum_{j<k}M_{jk}^2<.056 . \tag{24}
$$
Here $e$ in the preceding calculation denotes only the series tail.

### Centred tests

Write $Q(W)=\sum_{j\ne i}W_j(F_j-T/3)$ and $K=\sum_{j\ne i} W_j/3$.
For a test with value multiplier $d'$ and teacher outputs $(W,I)$,
where $I$ is on $i$, let the sign-averaged tested kernel less
$\sum W_j p_j+I p_i$ integrate to at least $C$. Then
$$
 Q(W)\ge d'c+K(Lc-A)+(K-I)F_i+C. \tag{25}
$$
Indeed the tested support equation gives $\sum_{j\ne i}W_jF_j+IF_i\ge d'c+C$, and we subtract $KT$. We will use $K\ge I\ge0$, sometimes only after adding rows.
Substituting the first assertion of (14) and the violation, the two budgets before $C$ are at least
$$
 pd'-zK-wI,\qquad .122d'+.081K . \tag{26}
$$
Indeed $nL+(n-.70(.207))/\beta>.081$ and the remaining $I$ coefficient for $N$ is positive. There is strict surplus at least $d'(c-pA-nN)$, also for combinations. When $I>K$ on an auxiliary row, (26) means its contribution **after combining**. We use the same $p,z,w$ throughout each combination. For $d\ge4$ both the coefficient of $c$ in (23) and the coefficient $K L$ in (25) increase with $L$. Thus the last choice of prices needs only the checks at $d=4$.

Here are the local estimates proved in Sections 5 and 6. On an edge $jl$ with omitted vertex $o$, abbreviate $M=M_{jl}$, $P=M_{jo}$, $R=M_{lo}$ and $A_l=\int a p_l$. The letters $P,R$ here refer to products only.

* Equal weights give
$$
 Q(1,1,0)>.160A+.295N+a_0M-b_0(P+R),\qquad
 b_0=\max(.001,.0594-.205r), \tag{27}
$$
$$
 a_0=\max(.095,.119+.048r-.100v_0/(h+k),2r(.150+b_0)). \tag{28}
$$
* Half weight on $j$ gives
$$
 Q(1/2,1,0)>.130A-.065 A_l+.295N+
 [.021+r(.095+b_1)]M-.021P-b_1 R,\qquad
 b_1=\max(.004,.095-.160r). \tag{29}
$$

On added points $r=0$ and $v_0/(h+k)>1/2$, so only $.095$ is required for $a_0$. The scaled excess $K-I$ is at least $1/6$ in (27) and at least zero in (29). The ordered check enforces this excess also on added points. The strict surplus is uniform at fixed violation, since the divisor of the test with unit value multiplier is bounded above. Hence one can take suprema of ratios or of $a_0$ as indicated below.

### Combining the tests

**Triangle.** Use (27) on each edge along a sequence approaching the supremum of $a_0$, bounding both other costs by $.0594$. Sum to zero on the left. Each net product coefficient is at least $-.024$. On a good source the combined products are bounded below by
$(.048r-.100v_0/(h+k)-.048r)th\ge-.100t v_0$,
costing at most $.100O_g$. On bad sources (20) gives at most $.072O_b$. Indeed the available $.480A+.885N$ dominates these losses, and the strict surplus persists even at $A=N=0$.

**Two edges.** Use (29) with the common vertex half-weighted on both, at the two suprema $r_1,r_2$, writing $M_1,M_2$ for the respective main products. The centred rows cancel. After cancelling the $.021$ charges, the remaining credits pay the coefficient $b_1(r_1)+b_1(r_2)$ on the missing product on all good points, since there it integrates to at most $r_1M_1+r_2M_2$. The bad cost is at most $.038A_b+.380N_b$. The two leaf charges add to at most $.065 A$. This contradicts the combined lower bound, which has $.260A+.590N$ available before the leaf charges.

**One edge.** Take the supremum $r$ on the only edge. If a bad point has $o$ leading with $.39\le t<1$, let $j,l$ be the other outside axes in descending order there. An auxiliary test supplies the following contribution to a sum of rows, for some $\rho\in\{0,.25,.5\}$ and $x=2\rho$,
$$
 Q(\rho,0,1)>
 (-.055+.110x)A+.065xA_l+(.015+.071x)N-C_\rho , \tag{30}
$$
where the inequality sign applies only after addition of the rows specified below, as in (26). Here $C_\rho$ interpolates with fraction $x$ from $.095(P+R)+.010 M$ to $-.021P+.095R+.021M$. Its possible deficit $I-K$ is at most $(1-x)/6$ in these units. Add $(1-x)$ times (27) and $x$ times (29). For the equal row take a sequence with ratio tending to $r$, replacing $a_0$ by its lower bound $\max(.095,2r(.150+b_0))$ evaluated at each actual ratio before passage to the limit. The centred expressions cancel and $K-I\ge0$ in total. At $x=0$ the good costs are covered by $a_0\ge.010+2r(.095+b_0)$, using $.095$ for $r\le.1$ and the last branch above that. At $x=1$ the good costs cancel using $R_g\le rM$. Bad costs are at most $.1544(.20A_b+2N_b)$ and $.190(.20A_b+2N_b)$ respectively. Available budgets at the endpoints are $.105A+.310N$ and $.185A+.381N$, including cancellation on the leaf. This proves the contradiction by interpolation.

If that auxiliary point is absent, put $Z_o=-F_o$, $M'=(P+R)_g$. Use (27) and $Q(1,1,0)=T/3-F_o$. Use again the continuous lower bound for $a_0$ at the supremum. After covering the good charges with $.150M'$ left, (20) gives
$$
 Z_o>-.039A+.203N+.150M'. \tag{31}
$$
Indeed $.160-.560/3-.20(.0594)>-.039$ and $.295+.081/3-2(.0594)>.203$.
If the $o$ pole occurs then $Z_o+c/\beta=l_o/\beta$. On good points $p_o\le1/3$, and $l(p_o)/\beta\le.150p_o(1-p_o)$ since $l(x)/(x(1-x))=\sum_{m\ge2}\eta_m(1+\cdots+x^{m-2})$ increases and the checker verifies the endpoint $1/3$. This costs $.150(M'+O_g)$. On bad nonpoles use $l(p_o)/\beta\le.125p_o$ and bad bound 1. This contradicts the displayed lower bound since $p/\beta>.198$ and $n/\beta>.213$. Indeed after subtracting $.150M'$ from both sides the upper bound on $l_o/\beta-.150M'$ is at most $.150A+.290N$, whereas the lower bound is greater than $.159A+.416N$.

Without the pole,
$$
 M'\ge(1+Z_o-.65A-2.32N)/2. \tag{32}
$$
The total omitted square mass is $B_o=1+Z_o$. Bad bound 1 accounts for at most $.65A+2.32N$ of it, since the pole is absent. Among good points only the original ones contribute, since $k=0$ on added points. On the original ones $t+h\ge1/2$ since $t\ge1/4$ and $h\ge(1-t)/3$. Multiplying the remaining square mass by this lower bound gives (32). Thus $Z_o>.081-.096 A$ by substitution. Since $2M\ge M'$, the three outside product squares in (24) cost at least $3(M')^2/16$. The bounds on $A,N$ from (24) make both substituted lower bounds positive. But
$$
 .22A+.47N+(.081-.096A)^2/2+3(1.081-.746 A-2.32 N)^2/64>.056 \tag{33}
$$
by the tangent plane at zero, whose constant exceeds $.056$ and whose two slopes are positive. This contradicts (24).

**No edges.** Put $S_j=F_j+.090 V_j$ outside $i$, and let $\bar S$ be their mean. By bad bound 2,
$$
 3\bar S<(z+.108)A+.369N. \tag{34}
$$
For each vertex leading at some point with $.39\le t<1$, Section 6 supplies another outside vertex $l$ and $0\le\rho\le.5$ with
$$
 (S_j-\bar S)+\rho(S_l-\bar S)>0. \tag{35}
$$
For any other vertex without its pole, $S_j\ge1-.65A-2.32N>\bar S$ by (24). With its pole,
$$
 S_j=c/\beta-\int[l(p_j)/\beta-.090p_j(1-p_j)] . \tag{36}
$$
The bracket vanishes at poles and is at most $.038p_j$ by $J_x\ge x/2+x^2/24+x^3/80$ and $\beta<.5708$ (maximize the resulting quadratic after dividing by $p_j$). Thus $S_j>\bar S$ using bad bound 1, since $p/\beta-.038(.65)>(z+.108)/3$ in each count and $.213-.038(2.32)>.369/3$. This gives (35) with $\rho=0$. The largest centred value is at most twice the absolute value of the smallest, contradicting (35) on a smallest vertex.

## 5. Tests on edges

All decimals in the inequalities are rational. Apply a constant
coefficient combination of value and coordinate dilations at a
support point, holding the chosen coefficients fixed. The derivative
part is tangent on the sphere and unrestricted in the interior. For
a value multiplier one write it as $1+\sum b_j x_j\partial_j$.
The output on a teacher square $x$ is $J_x+b xU_x$. Subtract the
teacher outputs times the corresponding source squares from the
sign-averaged tested kernel to get the remainder used in (25).
Absolute convergence through first derivatives holds since
$\sum 2m\eta_m=\alpha$ and $\sum |x_jv_j|\le1$.

### Original good points

Use integer weights $(1,1)$ for equal or $(1,2)$ for half, weight
one at the common end in the half test. Reorder the first two
squares locally as $t,h$ with weights $w_t,w_h$ to make the
numerator below nonnegative, retaining $t\ge h$ for equal.
Recompute $s=1-t$, $H_1=h/s$, $Y=k/s$, $y=v_0/s$.
Then $y\le1/3$, $t\ge1/4$. In the switched order use
$J_t\ge(J_h+J_k)/2\ge J_{(h+k)/2}$ and $h+k\ge2s/3$.
Set
$$
 B=\frac{w_h J_t-w_t J_h+(w_t-w_h)J_k}
 {w_h U_t+w_t H_1U_h+(w_h-w_t)YU_k},\qquad d_0=B/t. \tag{37}
$$
The denominator is positive by $H_1U_h\ge YU_k$.
Take $b_t=-d_0$ and $B/s$ elsewhere. Write
$G=J_k+BYU_k$, $I=J_u+B(u/s)U_u$. The two main outputs are
$J_t-BU_t$ and $J_h+BH_1U_h$. Their excesses over $G$ are
nonnegative in the specified ratio. Write $Z$ for the larger excess.
Convexity of the transverse output and $u\le(h+k)/2$ give
$I\le G+Z/2$. Thus $K=G+2Z/3$ or $G+Z/2$. Centring removes
$G$ and leaves exactly $Z$ times the indicated centred row.

A pure term on test square $x$ costs at most
$$
 P(1-P)\sum_{m\ge2}(m-1)\eta_m x^m(1+2mb)_+ \tag{38}
$$
on source square $P$, by a geometric sum. Call the coefficient
on $t$ bounded this way $B_t$, taking exact factors through $m=4$
and $(1-10d_0)_+$ thereafter. The unfactored sum is $tU_t/2-J_t$.
For transverse $x=sR'$ the coefficient is
$$
 B_x=xU_x/2-J_x+(BR'/2)((1-x)^{-1/2}-U_x). \tag{39}
$$
For $x\le.05$ use $s(R')^2(.061s+.190B)$ by the increasing
series after dividing the two terms by $x^2$ and $BR'x$.
Use $u\le sy\le h$ for the distinguished bound.

Group all transverse signed products into one sum of absolute
value $w$, let $a_1=\sqrt{tP}$, and write
$$
 C=\tfrac12[J(a_1+w)+J(a_1-w)]-J(a_1)-J(w),\quad
 P_1=a_1 C_{a_1},\quad Q_1=w C_w . \tag{40}
$$
We use $C-d_0P_1+(B/s)Q_1\ge v a_1^2w^2/s$ with $v>0$.
Here are the bounds used by the integer checker.

Write $A_1\pm A_2=\arcsin(a_1\pm w)$, $m=\cos A_1$,
$n_1=\cos A_2$, $X=1-m^2,Y'=1-n_1^2$.
Then $a_1^2=X(1-Y')$, $w^2=Y'(1-X)$, $X\le t,Y'\le s$.
Indeed $a_1^2/t+w^2/s\le1$ by Cauchy. The distances on the
sphere from a unit vector beginning with $(a_1/\sqrt t,w/\sqrt s)$
to $(\pm\sqrt t,\sqrt s,0)$ differ by $2A_1$, at most
$2\arcsin\sqrt t$. Interchange the axes for $A_2$.

For positive products divide by $a_1^2 w^2$. The ratio for
$P_1=a_1(A_1-\arcsin a_1)$ is the average of
$(1-Xr^2)^{-1/2}$ over $[n_1,1]$ divided by $n_1(1+n_1)m^2$,
by integration. Interchange the angles for $Q_1$. With
$b(x)=1/(2\sqrt{1-x}(1+\sqrt{1-x}))$, the three ratios for
$C,P_1,Q_1$ are respectively bounded below, above, below by
$$
 c_*=b(a_1^2)+b(w^2)-1/4,\quad
 p_*=\frac{1/m+1/\sqrt{1-a_1^2}}{2n_1(1+n_1)m^2},\quad
 q_*=\frac1{\sqrt{1-Y'((1+m)/2)^2}\ m(1+m)n_1^2}. \tag{41}
$$
For the first keep all mixed terms quadratic in either argument,
counting the overlap once, using $J''$. For the others use the
trapezoid and midpoint bounds for convex functions.
For $t\le.9$, `mixed` checks
$$
 ts(c_*-1/4)+B[t(q_*-1/2)-s(p_*-1/2)]\ge-.002 . \tag{42}
$$
At $B=0$ the inequality follows from $c_*\ge1/4$. For the other endpoint use the full interval enclosure of
$(J_t-s/6)_+/(U_t+1/3)$ on each hundredth of $t$ from $.25$ to $.90$, and interpolate linearly. This bounds $B$
since after division by $w_h$ the subtracted terms are at least
$(J_h+J_k)/2$ and the added denominator at least
$(H_1U_h+YU_k)/2$. Bisect the longer side in the enclosing
$X,Y'$ rectangle. This yields $v=s/4+B(t-s)/(2t)-.002/t$.

On $[.4,.9]$ take the better of this and
$$
 s/4+\min\{-sd_0\Phi(t/(2s)),
 (3/16)st m_* - d_0\Phi(1-\sqrt s)/\sqrt s\}, \tag{43}
$$
where $m_*=\max(t,\min(1,s/t))$ and
$\Phi(b)=1/2-b+(.75-2b)_+^2/(4(b-.125))$.
Indeed degree six gives the ratio for $C$ at least
$1/4+(3/16)(a_1^2+w^2)$ and $a_1^2+w^2\ge m_* X$
by $1-Y'\ge t$ and the convex combination of $X,1-X$, since $1-X\ge sX/t$.
Writing $x=1/m,z=1/n_1$, the ratio for $P_1-(t/s)Q_1$ is at most
$$
 x^3 z^2/(1+z)-(t/s)z^2 x^2/(1+x) \tag{44}
$$
using integrand bounds $1/m$ and one. This is convex in $x$ since
$(t/s)(1+z)<24\le3x(1+x)^3$. The lower bound is therefore
concave in $x$ and we use $1,1/\sqrt s$. After division by $x^3$
the last display is $z^2/(1+z)-bz^2$ at the respective arguments
of $\Phi$. Taylor at one with second derivative at most $1/4$
on the first term gives $\Phi$ by quadratic maximization.
For $t\ge.9$ the same integrand bounds give
$P_1/Q_1\le(1+\sqrt s)/(2s)$. Use the degree-four lower
bounds $1/4,1/2$ on the ratios for $C,Q_1$ to get
$v=s/4+B(1-(1+\sqrt s)/(2t))/2$. Zero products are immediate.

After averaging $w^2$ and expanding each $P(1-P)$ into pair products
and slack, the main and two other pair coefficients in the local
order are bounded below by
$$
 H_1tv-B_t-B_h,\qquad Ytv-B_t-B_k,\qquad
 H_1Ys(s/4+B)-B_h-B_k . \tag{45}
$$
The main coefficient multiplies the product on $t,h$, the next the product on $t,k$, and the last the product on $h,k$. The last uses degree four within the transverse group, where all
mixed terms are nonnegative. `edge_test` checks these against
$Z$ times the corresponding product coefficients in (27) to (29),
including both orders. It requires the main coefficient to exceed $(a+10^{-9})Z$ strictly, where $a$ is the main multiplier in (28) or (29). This extra margin will serve also for Proposition 4. It bounds $B_t,B_h,B_k$ by $.017,.034$ for equal and half weights respectively and checks $G+Z\le.27,.36$ respectively.
A source slack term $ap_j$ costs at most $B_{x_j^2}$ and all
distinguished pairs cost at most $(\max(B_t,B_h)+B_u)N$.
Indeed $\sum_{j\ne i}p_i p_j\le p_i(1-p_i)\le m(p_i)/.207$. Mixed terms involving $i$ may be discarded here since the grouped lower bound is nonnegative, as are mixed terms entirely transverse to $t$. Using the minimum of the four slack budgets in (26), `edge_test` checks the remaining amounts are at least $.160Z$ on slack and $.310Z$ on $N$ in (27), and $.130Z$ on slack except $.065Z$ on the leaf, $.295Z$ on $N$ in (29). For slack, expand the pure losses with weights $ap_j$, using $\sum p_j\le1$. In particular the leaf allowance is used only on that leaf. If $Z=0$ the centred left side is zero and strict surplus already gives a contradiction. Otherwise divide by $Z$. Since $I\le G+Z/2$, the claimed excesses hold.

The edge check covers $t,y,R$ with $R=k/h$ in local order,
$H_1=(1-y)/(1+R),Y=RH_1$. The original ratio is $\max(R,k/t)$. The equal test never switches, so the checker uses $y/(1-y)$ there.
Use $[.25,1]\times[0,1/3]\times[0,1]$, splitting at $.4,.9$
in $t$ and $.08$ in $y$, then bisect by largest width with triple
priority on $t$. Discard only boxes violating $t\ge k$, $t\ge h$ when $w_t\ge w_h$, nonnegativity of the numerator, or $3ys\le1-\max(t,h)$ throughout. If both orders are possible choose one satisfying these rules. On small transverse squares the last coefficient in (45) may also be checked by factoring out $s>0$ and proving the remaining factor nonnegative. All expressions extend to
$s=0$ by the small-square rule. Endpoints are integers in units
$10^{-15}$ with four-corner products, reversed positive reciprocals
and integer square roots rounded out. The $\alpha$ check uses
32 and 33 terms for $2(\arctan(1/2)+\arctan(1/3))$. Evaluate $U$
through 50 terms at arguments at most $1/2$, bounding the Horner
tail by $[0,2]$, and use the complementary angle above that.
The endpoint functions $U_t,J_t,tU_t/2-J_t-t^2/24$ increase by
their series.

### Interior extension by increasing transverse outputs

Suppose now $v_0>s/3$, $u\le s/3$ and $t<1$. These points are interior because $v_0>u$. Keep $t$ leading. First let $k=0<h$ and $t\ge.60$. Use the original test calculated at the **virtual** squares
$$
 (t,h_*,0,u_*)=(t,2s/3,0,s/3). \tag{46}
$$
All three weight choices have $B\ge0$ without switching since $J_{.60}>2J_{.267}$. The virtual test is used only to calculate coefficients. At the actual point use the same dilation on $t$ and $u$. Put $g_h=J_{h_*}+B(h_*/s)U_{h_*}$ and choose dilation on $h$ with numerator $a_h=(g_h-J_h)/U_h$ (dilation $a_h/h$). This preserves the two main outputs, and the distinguished output only decreases. Here $h\le h_*$. All product and slack estimates persist for the following reasons.

* At fixed output $g_h$ on a transverse square $x\le h_*$ the pure loss
$$
 xU_x/2-J_x+(g_h-J_x)xU'_x/U_x \tag{47}
$$
is nondecreasing. Its derivative is $(g_h-J_x)(xU'_x/U_x)'\ge0$ by the variance formula for the positive series. Primes here use the square argument.
* First apply the common transverse dilation $B/s$. The additional nonnegative dilation numerator is at least $(h_*-h)(1/2+B/s)$ since $J'_x=U_x/2$ and $U_x$ increases. It earns at least $t/2$ times that amount per main product by degree four, and all its other mixed contributions are nonnegative. This covers the lost $tv(h_*-h)/s$ because the displayed choices of $v$ above satisfy $v\le s/4+B/2$. For the minimum involving $\Phi$ use its first branch and $\Phi(b)\ge1/2-b$.
* The unused outside coordinate has zero test square, so the two off-edge losses are bounded by the same respective pure losses as in the virtual test. The $u$ loss decreases at fixed dilation. Smaller $I$ is allowed in (26).

This proves (27) to (29) here. The other added points with $k=0$ are checked in Section 6.

For $k>0$, $t\ge.40$, take the same virtual **equal** test (valid since $t\ge h_*$), now prescribing the common output $g=g_h$ on both $h,k$. It gives $g$ on $t$ as well. Both pairs involving $t$ are covered by the preceding calculation for the main product. The outside centred expression is zero and $I\le g$. The slack budget before division must now use $K=g$. This is checked by bisection of $[.40,1]$ in `virtual_test` using $I$ at $u_*$ and the maximum of the two virtual pure losses. The $N$ budget is immediate since each such loss is at most $.017$ by `edge_test`, and the third and distinguished losses are no larger than the transverse one.

For the remaining pair the following elementary bound suffices. For $0<y\le x\le.40$ with the same output $g\ge J_x$ write $a_z=(g-J_z)/U_z$. Then $a_y\ge a_x+(x-y)/2$. Pure costs on these two coordinates sum to at most
$$
 .061(x^2+y^2)+.304(xa_x+ya_y)\le xy/4+(ya_x+xa_y)/2. \tag{48}
$$
The first bound uses the increasing positive series of $(zU_z/2-J_z)/z^2$ and $U'_z$ at $.40$. For the second substitute the lower bound on $a_y$, leaving nonnegative coefficient $.196(x+y)$ on $a_x$ and constant $.189x^2-.152xy+.091y^2$. The right side is just mixed degree four. These transverse-only terms have positive dilations, separate from the grouped interaction with $t$.

For $.20\le t\le.40$ and $k>0$, set all outside outputs to $g=\max(.15,J_t)$ and leave $u$ undilated. Here $J_u<g$. All outside pairs are covered by the same elementary bound. The maximum outside pure loss occurs at $t$ by the fixed-output monotonicity. A separate loop checks on thousandths the slack bound in (26) against that loss and the one at $u_*=s/3$, using $I=J_{u_*}$. For $N$ the two losses together are below $.122$ even by $.061z^2+.304zg$ on each square ($g<.21$). In both cases the centred expression vanishes, contradicting the strict surplus.

## 6. Ordered estimates

Keep the order $(t,h,k,u)$ and use the same family of tested teacher outputs
for the auxiliary and shifted tests,
$$
 (W_t,W_h,W_k,I)=(1,g+(1-g)\rho,g,I). \tag{49}
$$
Choose a scale $G'>0$. For test squares $x_j$ (in this paragraph
$x_j$ denotes a square) put $a_j=(G'W_j-J_{x_j})/U_{x_j}$
with $W_i=I$, and dilation $b_j=a_j/x_j$ at positive squares.
In this formula the ordered output lists for added edges stated below are also allowed. Weights vanish on absent coordinates, where the dilation is zero.
On the sphere choose $G'=(\sum J_{x_j}/U_{x_j})/(\sum W_j/U_{x_j})$
so $\sum a_j=0$. Inside use one of the listed rational constants.
Divide the whole test by $G'$, so $d'=1/G'$.

Here is the bound before that division. For a test and source square
$x,P$ define
$$
 B=\frac{P J_x-J_{xP}}{P(1-P)},\qquad
 W_0=\frac{U_x-U_{xP}}{1-P}. \tag{50}
$$
For $0<P<1$ the pure loss per $P(1-P)$ is $B+a_j W_0$. At zero use the limits $B=J_x-x/2$ and $W_0=U_x-1$. Both functions increase
in both variables by their series. At $P=1$ the endpoints are
$xU_x/2-J_x$ and $((1-x)^{-1/2}-U_x)/2$, the latter interpreted as $+\infty$ for $x=1$. At an actual source endpoint $P=0$ or $P=1$ the undivided pure loss is zero.

For another test and source square $y,Q$ and dilation numerator $a_k$,
the undifferentiated mixed value per $PQ$ earns at least
$xy[b(xP)+b(yQ)-1/4]$ with the same $b$ as above. Sum such
bounds over pairs by keeping only monomials on exactly two axes.
A positive $a_j$ also earns at least $2a_j y b(yQ)$ by keeping
terms quadratic in the first coordinate.
For negative $a_j$ group the entire remaining signed dot product
into $w$ and put $z=\sqrt{xP}$. The function
$$
 [\arcsin(z+w)+\arcsin(z-w)]/2-\arcsin z \tag{51}
$$
is convex in $w^2$ by its series and vanishes at zero. At
$w^2=(1-x)(1-P)$ the average before subtraction equals
$\arcsin\sqrt{\min(x,P)}$ by addition of angles. Use the chord
upper bound, then average $w^2$ to the sum of remaining products
of test and source squares. Multiplying by the negative coefficient
gives a lower bound per $PQ$ of
$$
 a_j r(W_0+E),\qquad r=y/(1-x),\qquad
 E=\frac{U_{\min(x,P)}/\sqrt{\max(x,P)}-U_x}{1-P}. \tag{52}
$$
This accounts also for negative derivatives of terms on three or
more axes. Thus the ordered contribution is
$$
 x(y+2(a_k)_+)[b(xP)-1/8]+(a_j)_+y/4-B
 -\begin{cases}
 a_j W_0 & a_j\ge0,\\
 a_j[(1-r)W_0-rE] & a_j<0.
 \end{cases} \tag{53}
$$
Add the contribution with the axes exchanged. The two positive
derivative terms then have exactly the stated coefficients.
Use separate infima over source squares. Vanishing products need
no estimate.

For the auxiliary test require $I\le(1+g)/2$. The three ordinary
pair costs must be bounded by $G'(1-g)$ times the coefficients of
$C_\rho$ (including the negative coefficient). The middle choice
rounds the $.0155$ cost down to $.015$, a stronger check. When a signed cost multiplies the scale, the lower endpoint is used for a nonnegative cost and the upper endpoint for a negative cost. In particular at $\rho=.5$ the cost $-.021$ requires the upper endpoint.

In detail, for the auxiliary check use the minimum of $p/G'-zK-wI$ in the four count ranges and deduct
$$
 (1-g)[-.055+.110x+.065x\,1_{j=l}] \tag{54}
$$
for the slack charge at slot $j$, with $x=2\rho$ and $l$ the third outside slot. For pairs with $i$ use $.122/G'+.081K-(1-g)(.015+.071x)$. Require nonnegative budgets and multiply by the lower scale endpoint before comparing to the pure or pair costs. Divide the resulting row by $1-g$. Then its centred expression is $Q(\rho,0,1)$ in the order $j,l,o$, and $(I-K)/(1-g)\le(1-2\rho)/6$. This proves the claimed combination rule.

For the no-edge test require $I\le K$. Changing from $F$ to $S$ adds
$.090\sum W_jV_j-.090K\sum V_j$ outside $i$. Use bad bound 2 for the last term. Thus on each outside coordinate the pure charge is reduced by $.090G' W_j$, on pairs at both relevant ends. The budgets divided by $G'$ become
$$
 \min(p/G'-zK-wI)-.108K,\qquad .122/G'+.081K-.450K. \tag{55}
$$
Deduct respectively the largest remaining positive slack and distinguished-pair costs in the same units. If the three remaining positive outside pair costs are $c_j$ (truncate below at zero), require the residual budgets to cover $1/10$ times and once
$\max(2\max c_j,\sum c_j)$ respectively. This follows from (20), since with any two products summing to at most two their vector lies in the convex hull of zero, twice each unit vector and $(1,1,1)$, as is also seen by subtracting the smallest coordinate times $(1,1,1)$. The code takes the shift debit inside the parentheses before multiplying the nonnegative budgets by the lower scale endpoint. This proves (35) after division by $1-g$.

Finally `interior` applies the same ordered pair bounds to added points with $.28\le t\le.60$, $h>0,k=0$. Its three outside weight lists are $(1,1,0),(1,.5,0),(.5,1,0)$ and $I\le.50$ (the equal case uses at most $.50$ and the others at most $.30$). The scale is in thousandths. Before division use the slack budget
$$
 p-G'[zK+.281I+q_j], \tag{56}
$$
minimized over counts, with $q_j=.160$ in the equal case and $.130$ except $.065$ on the leaf in the half cases. The leaf refund uses the lower scale endpoint. For distinguished pairs use $.1219+G'(.080K-.295)$ with adverse endpoints. For outside pairs check the coefficients in (27) to (29) at $r=0$ directly, requiring $.095$ on the equal main product and allowing only $.059$ on each other product. This proves the remaining edge tests.

### Outward rounding and reproducibility

The ordered tests use integer arithmetic on a $2^{-24}$ mesh with 16 equal closed bins covering $[0,1]$ for each source square. Floors give lower bounds and negative floors of negatives give upper bounds. The table uses the lower endpoints for $b(xP)-1/8$, upper endpoints for $B$ in (50) and both ends for $W_0$. In the sphere scale formula sum lower numerators and upper denominators for the lower bound, reversing for the upper bound. In $(G'W_j-J_x)/U_x$ choose the endpoint of the positive denominator according to the sign of the numerator bound. Percent products in (49) are exact for the listed choices. For $r$ use the upper endpoint since $W_0+E\ge0$, with
caps $.667,.334$ from the leader to second and third by badness.
For $P\ge x$ one has $E=U_x/(\sqrt P+P)$. For $P<x$ replace
$U_P$ by $U_x$ and then increase $P$ to $x$ for the same upper
bound with $x$ in the denominator. Strictly separated bins also
use the defining quotient with the denominator chosen by numerator
sign. At test lower endpoint zero use $|a_j|\le x/2$ for negative
$a_j$ and pay $r\sqrt x U_x/2$ separately for the $E$ term.
For either sign of the lower bound on $(1-r)W_0-rE$ choose the
adverse negative coefficient endpoint, testing also the positive
case if needed. At upper endpoint one only a strictly negative
upper coefficient is accepted. These checks do not assume a
uniform bound on dilations near absent coordinates.

The endpoint routine works at internal scale $2^{90}$. Starting
from $\sqrt x/(1+\sqrt{1-x})$ apply
$w\mapsto w/(1+\sqrt{1+w^2})$ three times. This gives
$\tan(\arcsin(\sqrt x)/16)<.1$. The first ratio loses at most
three internal units and the later steps at most two each by the
Lipschitz bound one and integer square roots. Evaluate arctangent
by Horner through degree 51. Allow 52 internal units in the
polynomial in $w^2$ and tail below $.11^{53}$. The rescaled angle
error is below 2000 internal units. Nonzero mesh arguments have
$\sqrt x\ge2^{-12}$, so errors on $U,J$ before final flooring
are below $10^8$ internal units, less than one final unit. Use
one below and two above the floor, with monotonicity on rounded
product arguments.

In the auxiliary and no-edge tests the four variables range over $t\ge.39$,
$h\le.5,k\le.25,u\le1$, clipped by the simplex, order, sphere
equality when required and $3(h+k)\le2(1-t)$. Modes 0 to 2 have
$k>0$, 3 to 5 have $h=0$, 6 to 8 have $h>0,k=0$. In each group
the residues 0,1,2 modulo three denote interior with $u>0$,
sphere and interior with $u=0$. On the sphere $u>0$ at the tested
bad nonpoles. The mode applies on its stated stratum even when
the enclosing box reaches a face. In particular a nonzero prescribed
output on a coordinate approaching zero is used only while that
coordinate is positive. Each box tries the finite choices in
`leading` (weights in percent), bisecting on failure. Floating
priorities choose the split axis only. Each accepted choice works
for all source bins. An unresolved box raises an exception.
For these two tests, if $h>0$ then badness also requires $3u\ge1-t$, used for interior discards. For `interior` use the stated smaller $t$ range, $h\le.5,k=0,3u\le1-t$, also capping $u/(1-t)$ by $.334$. Its test requires zero weight on $i$ whenever the lower endpoint of $u$ is zero. Thus every required local inequality holds. This proves Proposition 3. $\square$

## 7. Rigidity

**Proof of Proposition 4.** Write $M_{jl}=\int v_j^2v_l^2d\nu$. Then $\sum F_j=3-R\le0$. Use the three vertices and the two largest squares of each nonpolar support point, breaking ties by index. These are precisely the original good tests of Section 5 with $v_0=u=0$. The linear part of the tested identity leaves $G\sum F_j$ plus $Z$ times the indicated weighted sum of the $F_j$. There is no source slack. For an edge $jl$ with omitted vertex $o$, use the notation of (27) to (29). The strict main coefficient and $M>0$ exclude $Z=0$, since $c\ge0$ and $G\ge0$. Division gives
$$
\begin{aligned}
 F_j+F_l&\ge (a_0+10^{-9})M-b_0(P+R'),\\
 F_j/2+F_l&\ge (.021+r(.095+b_1)+10^{-9})M-.021P-b_1 R',
\end{aligned} \tag{57}
$$
where $R'=M_{lo}$ replaces the product symbol $R$ to distinguish mass. The margin survives taking the supremum of $r$ on any edge.

With three edges the first inequalities sum to a strictly positive lower bound on $2\sum F_j$, since $.119>2(.0594)$. With two edges use the second inequalities with the common vertex half weighted. The missing product is at most $r_1M_1+r_2M_2$ by pointwise comparison on the two classes, with $r_j$ the respective suprema. As $b_1\le.095$, the $.021$ terms cancel and the remaining credits cover the missing product, leaving the strict margin on $\sum F_j$.

With one edge, $P+R'=V_o\le2r_* M$ for its supremum $r_*$. Hence $F_j+F_l>.150V_o$. If the omitted pole pair is absent, $B_o\le\min(B_j,B_l)$ by pointwise comparison, so $F_o>0$. If present, $\beta F_o+l_o=c$ and $l_o\le.150\beta V_o$ by the endpoint estimate at $1/3$ in Section 4. Both cases contradict the trace. Thus only poles occur. Presence and reflections give three pairs of mass $1-c/\beta$ by the support equations, forcing $c=0$. $\square$

## 8. The incoming flow

**Proof of Theorem 2.** Suppose failures occur for $b\to0$. First work within one such block.
CT §3 gives limiting energy $e\ge e_0=\varepsilon_{\rm gap}(4)>0$, approach to a compact limit set, and at every limit
$$
 f=c,\quad \nabla_s f=0\quad\text{on support},\qquad
 R=4+b+Lc,\qquad R B_j\ge(3/(16\alpha))^2,\qquad c\le\beta^2/2, \tag{58}
$$
$$
 \sum D_j=(4+b)c+2e,\qquad
 \sum\beta F_j=\beta(A-b)-\kappa_0 c,\qquad
 (D+b)c=\beta(A-b)+\sum l_j-2e. \tag{59}
$$

The old masses are their targets minus $c/\beta$, and $dc^2\le4\beta^2$ by CT (13). Also $\beta F_j+m_j\ge c$ by CG Lemma 4. In what follows $p_j$ denotes a rescaled time integral. In CT (16) and (17) write $b_j$ for the path ratio $x_j/y$ and $z(b)=b/\sqrt{1+b^2}$ for positive $b$. Put $\varphi_j(z)=1-\int v_j^2U(zv_j)/U(z)\,d\nu$.

### Scaled dips

Use CT (18) to (21), (27) for a fixed sufficiently high $z_0<1$, taking $b$ small as in CT (20). The records $r_j$ are the running maxima of the integrals of $D_j-c$, and $M=\max r_j$ grows at least linearly. If all $I_j=\int_0^t\varphi_j(z_0)$ are bounded below, CT (27) gives
$$
 \lambda r_j\le\sum_{k\ne j}\max_{[0,t]}(r_k-r_j)+o(t). \tag{60}
$$
At any horizon each of the four records is at least $(\lambda-2)M-o(t)$ by the leading row, since a chosen other column contributes at most its final record and the two remaining columns at most $M$ each. This holds on all prefixes with a common $o(t)$ by taking the supremum of the errors. Thus the leading row costs at most $3(3-\lambda)M+o(t)$, impossible since $\lambda>2.28$.

Send $z_0\uparrow1$ and choose times $T\to\infty$ with some $I_i(T)\le0$, fixing the index on a subsequence. Divide primitives to $Ts$ by $T$, $0\le s\le1$, and take simultaneous uniform limits. Denote the limits for
$$
 \beta F_j,\ c,\ \beta A,\ m_j,\ l_j,\ c_+
 \quad\text{by}\quad p_j,\ q,\ a,\ N_j,\ L_j,\ B^+ \tag{61}
$$
respectively. They start at zero and are Lipschitz by bounded mass for this block. Include other continuous observables as needed. Linear inequalities on the limit set pass to the derivatives a.e. by integration on each interval and approach to the set. Equivalently the rate vector lies a.e. in the closed convex hull, by countably many separating directions. In particular with $u_j=p_j+N_j$, $y_j=p_j-q$,
$$
 \sum y_j=a-\beta bs-Dq,\qquad (u_j-q)'\ge0,\qquad
 0\le L_j'\le.342N_j'. \tag{62}
$$
Uniform convergence of $\beta\varphi_i(z_0)$ to $\beta H_i/\alpha$ in time gives a dip $u_i(1)\le0$. With $X=-q(1)$ and $z_j(s)=\max_{[0,s]}p_j$, omitting final arguments,
$$
 X\ge0,\qquad p_i(1)\le-N_i(1),\qquad
 z_i\le X+\max(q-N_i). \tag{63}
$$
Indeed $0\le u_i-q\le X$ throughout. This deduction does not assert that a nonnegative scaled height permits a high start.

### A row through returns

There are simultaneous Lipschitz functions $w_j$, starting at zero, with $p_j'\le w_j'\le u_j'$ a.e., and $w_j'=u_j'$ on $w_j>0$. Put
$$
 C_{jk}(s)=\max_{[0,s]}(p_k-\alpha(w_j)_+),\qquad
 J_j^+(s)=\int_0^s{\bf1}_{w_j>0}L_j'. \tag{64}
$$
Then on every prefix
$$
 \lambda(y_j+J_j^+)\le\sum_{k\ne j} C_{jk}. \tag{65}
$$
In particular $w_j\ge p_j$, so an equal-offset coordinate costs zero by CW Lemma 5.

Here are details of the comparison. In CT (16),(17) denote row ratios by $b_j$ and solve in actual time
$$
 Y'=\varphi_j(z(W^{-1}(Y)))-T^{-2},\qquad Y(0)=K \tag{66}
$$
for fixed large $K$. Take $w_j$ as a uniform limit of $\beta Y(T\cdot)/T$. Monotonicity of $\varphi_j$ and its uniform endpoint values $F_j,H_j/\alpha$ give the rate bounds and the equality on compact subintervals of positive height. At horizon $Ts$ take CT (22) with zero extra height and widths
$$
 T^{-6}\exp\{-\max_{0\le v\le Ts}(\int_0^v F_k-\alpha Y(v)_+)\}. \tag{67}
$$
The widths are at most $T^{-6}e^{\alpha K}$ by the value at zero. In CT (16), $W$ has derivative $1/U(z)$ in log ratio and is asymptotic to the log ratio at zero. The relative transverse norm is $|b_{-j}|/\sqrt{1+b_j^2}$. Until first contact with relative transverse norm $T^{-3}$, CT (17) gives $W(b_j)\ge Y$ by scalar comparison, since the error is smaller than the forcing. The log denominator $\log\sqrt{1+b_j^2}$ is at least $\alpha Y_+-O(1)$ by CG (39). CG (16) gives transverse log growth at most $\int F_k+O(T^{-5})$ since $|x_k|\le T^{-3}$. Thus the relative norm stays $O(T^{-6})$, excluding contact.

Let $\mathcal T$ denote CT (26). By CT (17) and (25), along the selected rows,
$$
 f(x)+\frac{d}{dt}\mathcal T(b_j)
 =f(x)+(\beta-J(z(b_j)))(W(b_j))'\ge\beta F_j-O(T^{-3}). \tag{68}
$$
Since $\mathcal T\le0$ and its initial value is bounded below, the integrated lower bound for $f$ loses only $O(1)$. On compact subintervals of positive scaled height the left side equals $D_j+o(1)$ uniformly, so each finite union of such intervals adds the corresponding increments of $L_j$ after scaling. Exhaust the open set, using $L_j'\ge0$. In the log weight gain (9) this gives a lower bound $4(y_j+J_j^+)$ after division by $T$ in the limit. The negative logs of the widths in CT (22), multiplied by $\beta/T$, converge to the costs by uniform convergence of the primitives and scalar heights. Bounded mass gives (65). The selected sets may depend on the horizon, but the four scalar comparisons are fixed on $[0,T]$. Rational horizons and continuity therefore suffice. The scalar right hand side is bounded and locally Lipschitz at finite heights, so returns to arbitrarily low heights cause no loss of existence or comparison.

### Unbounded old counts

If $d\to\infty$ along a subsequence, $B^+(1)\le2\beta/\sqrt d=o(1)$ by CT (13). Put $Z=\max_{j\ne i}z_j(1)$. At its attainment (65) gives
$$
 (\lambda-2)Z\le\lambda B^+(1)+z_i(1),\qquad z_i(1)\le X+B^+(1). \tag{69}
$$
At the final time sum the three rows other than $i$. Use $\sum y_j=a-\beta bs-Dq$ and $p_i(1)\le-N_i(1)$ to get
$$
 \lambda[a(1)-\beta b+N_i(1)+(D-1)X]\le 6Z+3z_i(1). \tag{70}
$$
Thus $a(1)+N_i(1)+DX=o(1)$, absorbing a fixed multiple of $X$ for large $D$. In particular the scaled averages of $R$ and $W_*=A+m_i$ are $4+b-LX=4+o(1)$ and $o(1)$ respectively.

There exist $\epsilon,\eta>0$ such that for all sufficiently late blocks of this subsequence and every stationary limit of each such block, $W_*\le\epsilon$ implies $R\le4-\eta$. Otherwise take $W_*\to0$ and $R\ge4-o(1)$. Since $R=A+\sum B_j$ and CG (15) bounds the sum, pass to a weak limit, fixing $i$. CT (14) preserves presence. CP Lemma 2 gives the support equations by uniform convergence and approximation of each support point, and $c\to0$. The law is spherical and $m_i=0$ forces $v_i^2\in\{0,1\}$ almost everywhere. The supported pole pair has mass one by its value equation. On the perpendicular sphere the removed teacher and source cancel, and tangential stationarity restricts to that sphere. Proposition 4 applies to the remaining mass of at least three. The resulting fit contradicts (59) with $e\ge e_0$. This proves the separation. On $W_*>\epsilon$ use $R\le W_*+O(1)$ to obtain $R\le4-\eta+C W_*$ everywhere for a fixed $C$. Averaging contradicts the preceding limits.

### Bounded old counts

Pass to fixed $d,i$ and take the scaled limits above first within each block and then along the blocks. The rate vectors in this last limit belong almost everywhere to the closed convex hull of the corresponding zero-reserve stationary vectors with $e\ge e_0$. Indeed CT (13),(14) bound mass and ensure presence. Extract weak limits on the closed ball, pass support equations by CP Lemma 2 and approximation of each support point, and use interval integration and separation as above. Old target sizes do not occur in these vectors. The same compactness gives uniform Lipschitz bounds for the scaled primitives and heights. The inequalities for $w_j'$ pass on all intervals, and the equality passes inside $w_j>0$. We can drop $J_j^+$ before this second limit.

Put $B=B^+$, $n=B-q$, $H=a$, $K=N_i$, and denote the final $H,K$ by $A_*,N_*$. Thus $n$ is nondecreasing. By (14), with $\delta=.30$,
$$
 \delta N_*\le X,\qquad
 p_i\le B-n+X-K-\delta(N_*-K). \tag{71}
$$
Indeed $(u_i-q)'\ge\delta K'$ and $(u_i-q)(1)\le X$.
Proposition 3 gives $B\le P H+.59 K$ by integration (trivial for nonpositive $c$), so $p_i\le X+PH-\delta N_*$. Set $D_0=4.57+\min(d,4)$, $l=2.28$ in this section. On the other three axes define
$$
 R_j(s)=\max_{[0,s]}(p_j+n). \tag{72}
$$
The function $(w_j)_++n$ is nondecreasing, by the positive-height identity and the derivative on the zero set of the positive part. Indeed on $w_j>0$ its derivative is $(u_j-q)'+B'\ge0$, and elsewhere it is $n'\ge0$ almost everywhere. It dominates $R_j$. Thus at an attainment of $C_{jk}$, setting $v=R_k$ for another outside vertex and $v=B+X-K-\delta(N_*-K)$ for the dip,
$$
 C_{jk}\le v-n,\qquad C_{jk}\le v-1.57R_j+.57n . \tag{73}
$$
These use $\alpha\ge1.57$ before substituting the lower bound on $(w_j)_+$. The first bound uses the nonnegative height penalty even when $R_j<n$. At every time we have the following bounds, using the first only for $d<4$.
$$
\begin{aligned}
 \sum R_j &\ge H+K-X+\delta(N_*-K)-(D_0+.001-3)B+D_0n,\\
 l(R_j-B)&\le\sum_{k\ne j} C_{jk}.
\end{aligned} \tag{74}
$$
For $d<4$ use $\sum_{j\ne i}p_j=H-\kappa_0 q-p_i$ and $R_j\ge p_j+n$. Substitution of (71) and $q=B-n$ gives $\sum_{j\ne i}R_j\ge H+K-X+\delta(N_*-K)-(D-3)B+Dn$. Since $B,n\ge0$, use the upper bound on $D$ in the negative term and the lower bound in the positive one. The second uses the row at the record time, $p_j+n=y_j+B$ and monotonicity of $B$ and the costs. In lowering $\lambda$ to $l$ use the trivial bound if $R_j-B\le0$. At the end,
$$
 A_*+N_*+(D_0-1)X\le \sum_{j\ne i} y_j(1)\le \sum C_{jk}(1)/l , \tag{75}
$$
where all nine directed costs out of the three vertices are included.

Suppose the left side of the final bound is positive and normalize it to one. The following finite system gives a contradiction. All its variables are nonnegative. Label the outside vertices $0,1,2$ and the remaining vertex $3$. Use $X,A_*,N_*$, nine final costs $c_r$ and, at one time of attainment of each final cost, the three records, $B,n,H,K$ and nine running costs $f_{tr}$. Here $t$ indexes events and $r$ indexes directed edges. There are 156 variables.

* Require $.30N_*\le X$. At each event impose the two attainment bounds for its final cost, $B\le PH+.59K$, $H\le A_*$ and $K\le N_*$. Impose the three row bounds with the running costs and, for $d<4$, the trace lower bound there. The latter uses $D_0\le D<D_0+.001$ with the adverse sign on each term.
* Require $f_{tr}\le c_r$. For an outside destination also require $f_{tr}$ at most its record at $t$. For destination $3$ use $f_{tr}\le X+PH(t)-.30N_*$, valid by the pointwise upper bound on $p_i$ and monotonicity of $H$.
* Impose monotonicity of the seven records and primitives in known time orders. Order the six internal attainments, relabelling the first as $(0,1)$, leaving $5!=120$ permutations. For each of the other three events keep a range of possible slots from 0 to 6, counting earlier internal events. For range $[a,b]$ compare with internal event $a$ if $a>0$ and event $b+1$ if $b<6$, numbering internal events from one. Bisect a longest range when specified by the certificate, taking the first in a tie. Both children are checked. Coincident events can be ordered arbitrarily and no comparison among the last three events is required.

Write each upper inequality with right side zero and append $A_*+N_*+(D_0-1)X\le1$. Multiply by 1000 to obtain integer matrix $U$ with last right side 1000. Let $z$ have entry 1000 at each final cost and zero elsewhere. The certificate verifies integers $h>0$, $y\ge0$ satisfying
$$
 y^TU\ge h z^T,\qquad 1000y_{\rm last}<2280 h . \tag{76}
$$
Thus the final cost sum is strictly below $2.28$, impossible. The script stores only branching flags and masks of rows and columns, compressed with zlib and encoded in base 64. Each leaf uses the indicated columns as equalities on the indicated rows to recover rational multipliers by elimination, with unused multipliers zero. Clearing denominators and checking all columns independently suffices regardless of the choice of masks.

Hence $A_*=N_*=X=0$, so $B(1)=n(1)=0$. Nonnegativity forces $c_+=(-c)_+=A=m_i=0$ in every constituent of almost every limiting rate mixture. Indeed the stationary vectors form a compact set in finite dimensions and its convex hull is compact. Removing the unit pair on $i$ and applying Proposition 4 as above contradicts (59). This excludes every sequence of failures with reserve tending to zero, proving the absolute assertion. $\square$

## 9. Partitions

**Proof of Theorem 1.** Choose $b_*$ smaller than one and no larger than the bounds in Theorem 2 and TW (52). Use $\rho,\eta$ as in TW Section 9. We extend TW Lemma 4 in the ranges TW (51), retaining its four types, with the additional type
$$
 n=4,\qquad b/a+l\le b_*,\qquad u_{(4)}^{\rm date}-u_{(3)}^{\rm date}\le C_0 . \tag{77}
$$
Here $a$ is the common weight, $b$ the unscaled reserve and $l$ the number of new lines after the piece. To obtain $G$, repeat the compactness argument of TW Lemma 4 with separating gaps tending to infinity. CW Lemma 12 gives classes of finite limiting differences each lying in one piece. The four types in TW succeed exactly as there. A whole additional piece succeeds by Theorem 2 after division by $a$. If it splits, the last two stay together. The only possible triple is the final three, with normalized reserve at most $b_*$, so TW Theorem 2 applies. Singletons and pairs succeed by CP. This contradicts CW Lemma 12 and gives a sufficient gap. Increasing it preserves sufficiency, so take $G>\max(\rho,C_0,\kappa\sqrt{k})$.

In the network extraction of TW Section 9 pass also to fixed alternatives in condition 6. Intersect each piece with the successive classes of finite limiting date differences. The earlier types are treated by TW. Inside a class the limiting weight $a$ is common by TW (54) and the reserve is given by TW (55). A whole four-member piece under the first alternative meets the additional type by TW (56). A whole piece under the second alternative is impossible since its fourth weight would have limiting ratio one to its third. For a split piece the only intersections to consider beyond pairs are triples. A final triple satisfies the small reserve condition by the trailing sum after the whole piece. An initial triple requires the second alternative, which bounds the trailing sum including the fourth. In both cases the limiting normalized reserve including later members of the class is at most $b_*$ by the same calculation as TW (56). Hence the extended lemma gives success of each entire class, including when several pieces meet one class.

For the conditional assertion omit the last gap bound in the additional type. An initial triple in CW Lemma 12 then has normalized reserve at most $1+b_*$. In the network extraction its fourth weight has limiting ratio at most one to the common triple weight. Accordingly include also triples with $b/a+l\le1+b_*$ in the extended lemma under the stated hypothesis. Such triples either stay whole or split into singletons and pairs. This proves the same induction under that hypothesis.

For a fixed list use exact ties as pieces, since distinct dates then separate by diverging gaps. For varying lists of four under the subsequence hypothesis use the classes directly. A whole group of four uses Theorem 2. A triple is either initial, with reserve at most $b_3$ in its own units, or final, with zero reserve. Pairs and singletons use CP. Once every class succeeds, the proof of TW Theorem 1 from the passage to the time assertions onwards applies verbatim. CW Proposition 9 and the energy comparison after the last class give (6), and the waiting estimates of TW (57) and weak convergence at diverging delays give the first times. CW Lemma 15 and CW (72), (73) give finite population convergence and the continuum assertion. The perturbation and sample comparisons CW (74) to (79) yield the stated simultaneous finite-time bounds with the same powers. The partition enters those arguments only through class success. This proves Theorem 1. $\square$

**The initial triple.** For $k=4$ the three network assertions for all varying lists and all fixed $\kappa$ are equivalent to success of every three-line block with $d=0$ and $0\le b\le1$. For sufficiency apply the preceding proof with one in place of $b_3$, since $a_4/a_3\le1$.

For necessity only the continuum assertion (6) is needed. The case $b=0$ follows from TW. Given $0<b\le1$ and fixed incoming triple offsets $\tau_j$, take dates $(\log D)/2+\tau_j$ for the first three and $(\log D)/(2b)+\sqrt{\log D}$ for the fourth. Use the corresponding weights in (3) and $S_0=1$, choosing a fixed $\kappa$ large enough. By CW Proposition 9 and uniqueness in CW Lemma 5, at every fixed shift from the first date the limiting energy is the prescribed block energy plus $\beta b^2/2$. For successive integer shifts $m\to\infty$ choose increasing dimensions with error below $1/m$ and with the fourth date more than $2m$ after the first. At those shifts (6) gives limiting energy $\beta b^2/2$, so the block energy tends to zero. CT Section 3 gives success. Thus the split with a large reserve cannot be inferred merely by applying the four-line assertion to finite limiting offsets.

## 10. Integer computations

The integer certificates in `sim/check_four_weights.py` establish the scalar margins, maximum comparison and virtual estimates above. The box counts include internal subdivisions except where indicated.

| Test | Counts |
|---|---|
| Mixed interaction | 28801 |
| Original edges, equal and the two half orders | 138814, 43698, 41580 |
| Added edges, equal and the two half orders | 3147, 7960, 5622 |
| Auxiliary, modes 4, 5, 3, 7, 8, 6, 1, 2, 0 | 121, 15, 49, 941, 5, 677, 3837, 5, 1026 |
| Shifted, same modes | 57, 7, 127, 439, 5, 597, 1640, 4, 2225 |

The ordered counts omit boxes discarded before attempting a test. In the five record cases $d=0,1,2,3,\ge4$ there are respectively $816,819,120,120,120$ leaves. The largest certified upper bounds on the sum divided by $2.28$ are below $.999647,.996245,.980898,.987842,.983913$ respectively. All acceptance tests use exact integer or rational comparisons.
