# Learning orthogonal lines with fixed positive weights

## Overview

Measure each teacher coordinate relative to the length perpendicular to the teachers. Its initial size is of order $d^{-1/2}$ and its early growth rate is the teacher weight. Around each predicted date we obtain a limiting flow for the lines of that weight. Earlier directions are fixed in this limit and later lines contribute a target mass at zero projection. The new ratios enter with a Gaussian law.

The main difficulty is that stationarity alone allows mass away from the desired lines. We compare the ratios with a scalar motion on one axis. Expansion in the incoming radius limits the time that most such motions can spend between zero and the pole. The Gaussian cost of large radii then rules out persistent positive loss. To pass to the next date we compare each direction with the direction obtained by setting the waiting Gaussian coordinates to zero in the same field. This controls the mass carried by rare labels and preserves independence at the start of the next limiting flow. A comparison of outputs at one deterministic time suffices for finite training.

## 1. Models and conclusions

Let $e_1,\ldots,e_k$ be orthonormal in $\mathbb R^d$, $a_i>0$, $\Lambda=\sum_i a_i$, and $X\sim N(0,I_d)$. Write $v_i=e_i^Tv$ for a teacher coordinate, $|\cdot|$ for Euclidean length or absolute value and $x_+=\max(x,0)$. For student rows $Z=(z_l)$ the two student and teacher functions are
$$
\begin{array}{c|c|c}
 & f_\Theta(X)& f_*(X)\\ \hline
 \text{absolute values}&\sum_l |z_l|\,|z_l^TX|&\sum_i a_i|e_i^TX|\\
 \text{ReLU}& b^TX+\sum_l |z_l|(z_l^TX)_+&
 b_*^TX+\sum_i a_i(e_i^TX)_+
\end{array}                                                       \tag{1}
$$
where $b_*$ is arbitrary. All student parameters $\Theta$ are trained in the Euclidean metric, with squared row lengths summed. In ReLU start the linear coefficient at $b_0=b_*+\tfrac12\sum_i a_i e_i$, the best linear fit to the teacher by parity. Omit coefficient terms for absolute values. For independent copies $X_\nu$ of $X$ labelled by $f_*$, write
$$
 \mathcal L=\tfrac12\mathbb E(f_\Theta-f_*)^2,\qquad
 \mathcal L_N=\tfrac1{2N}\sum_{\nu=1}^N(f_\Theta(X_\nu)-f_*(X_\nu))^2.
                                                                    \tag{2}
$$
A dot denotes differentiation in physical time $s$. Population flow is $\dot\Theta=-\nabla\mathcal L$. Use $\mu=\sqrt{2/\pi}$ and $\ell=1$ for absolute values, $\ell=1/2$ for ReLU. A prime on a trajectory denotes differentiation in normalized time $t=\ell^2\mu^2s$, also after a translation of this clock.

The uniform continuum replaces summation over rows by integration over uniform probability on $\mathbb S^{d-1}$, with the corresponding $L^2$ metric on rows. Start at $z(0,\omega)=\sqrt{S_0}\,\omega$. At finite width draw independent $y_l\sim N(0,S_0 I_d/(md))$, $1\le l\le m$, independently of the observations. Use the rows $y_l$ for absolute values and the $2m$ rows $\pm y_l/\sqrt2$ for ReLU. The pairs are imposed only initially.

Write $r=|z|^2$, $u=z/|z|$ for nonzero rows. The direction measure $M$ sums or integrates $r\delta_u$ over such rows and $S$ denotes its mass. Write $x=(u_i)_{i\le k}$, $y=\sqrt{1-|x|^2}$ and call $(x,y)$ the lifted projection. In a projected measure $\delta_0$ means mass at $x=0$, thus $y=1$. Put $\pi_i=(\delta_{e_i}+\delta_{-e_i})/2$, using the corresponding coordinate vectors in the projection. Set
$$
 \psi_u=|u^TX|/\mu,\qquad
 \mathcal F=\int\psi_u\,dM,\quad \mathcal F_*=\sum_i a_i\psi_{e_i},
 \qquad E=\tfrac12\|\mathcal F-\mathcal F_*\|_2^2,                 \tag{3}
$$
with Gaussian $L^2$ norm. Along the population flows from these starts $\mathcal L=\ell^2\mu^2 E$.

For empirical training let $\mathcal G_N(\Theta)$ be the set of formal gradients of $\mathcal L_N$ in (2), choosing slopes independently for each row and observation at zero, in $[-1,1]$ for absolute values and $[0,1]$ for ReLU. A zero row has zero differential. Empirical flows are absolutely continuous solutions of $\dot\Theta\in-\mathcal G_N(\Theta)$ almost everywhere. We also allow the differential inclusion using the closed convex hull of limits of gradients at nearby differentiability points. Full batch gradient descent takes $\Theta_{j+1}=\Theta_j-h_{\rm step}g_j$ with any $g_j\in\mathcal G_N(\Theta_j)$.

**Theorem 1.** Consider orthonormal teachers and either of the activations $|x|$ and ReLU in (1). Fix $k\ge1$, $\kappa\ge1$, $c_1,c_2>0$ and a gap $\Delta_0>0$. Suppose
$$
 c_1/d\le S_0\le c_2d,\qquad
 \kappa^{-1}\le a_i\le\kappa,\qquad
 a_i\ne a_j\ \Longrightarrow\ |a_i-a_j|\ge\Delta_0 .
                                                                    \tag{4}
$$
All conclusions as $d\to\infty$ are uniform over these data in both models. The probability bounds are uniform even though the events may depend on the data. Order groups of equal weights by decreasing weight. With natural logarithms put
$$
 t_a=\frac{\log d}{2a},\qquad t_0=(\kappa+1)\log d,\qquad
 \alpha=\pi/2,\qquad \beta=\alpha-1 .                              \tag{5}
$$

**(A)** In the continuum, for fixed $1/2<q<1$, $0<\theta<1$, the first time at which $M\{u_i^2\ge q\}\ge\theta a_i$ is $t_{a_i}+O(1)$. The same estimate holds for simultaneous attainment within a group. At times with diverging delay after a date and diverging time remaining before the next date, let $I$ consist of exactly the lines through that date. After the last date require only the diverging delay. Then the projected measure and energy satisfy
$$
 M_{\rm proj}=\sum_{i\in I}a_i\pi_i+\sum_{j\notin I}a_j\delta_0+o(1),
 \qquad E=\frac{\beta}{2}\sum_{j\notin I}a_j^2+o(1),             \tag{6}
$$
where measure errors are weak. In particular $\mathcal L=o(1)$ at normalized time $t_0$. For each sufficiently large $d$ the continuum loss tends to zero as time tends to infinity.

**(B)** There is $P=P(k,\kappa)$ such that for $m\ge\lceil d^P\rceil$ both population flows have loss $o(1)$ in probability at $t_0$ and, with probability $1-o(1)$, converge in parameters to exact fits.

**(C)** Take $m=\lceil d^P\rceil$. For every fixed $A>0$ there are $T,C_{\rm s}>0$ depending only on $k,\kappa,A$ such that with joint probability $1-o(1)$, simultaneously for both models and every prefix $N\ge\lceil d^{C_{\rm s}}\rceil$, all empirical flows have population loss at most $d^{-A}$ at physical time $d^T$. Both inclusions admit global solutions. Every full batch descent with constant step $d^{-C_{\rm s}}$ has this accuracy at index $\lfloor d^{C_{\rm s}+T}\rfloor$.

Every fixed positive list is covered by choosing bounds and a gap. The offsets and the dimension required may depend on the gap. The dates concern fixed cap and mass thresholds. They do not assert finite time formation of atoms or convergence in continuum parameter norm.

## 2. Field and projected limits

We use $M$ also for its projected measure when working on the hemisphere. In estimates $C$ denotes a finite positive bound which can increase between occurrences. Until the finite training argument it may depend on the fixed data in (4), unless more restricted dependence is specified. We use spherical derivatives $\nabla_s,\nabla_s^2$. Define
$$
 J(z)=\sqrt{1-z^2}+z\arcsin z-1,\qquad
 U(z)=\arcsin(z)/z,\quad U(0)=1,\qquad
 Q(u)=\int J(u\cdot v)\,dM(v).
                                                                    \tag{7}
$$

**Lemma 2 (population field).** The continuum is unique and global. It retains all teacher reflections, permutations within equal groups and orthogonal symmetries of the complement. With $h(u)=\langle\mathcal F-\mathcal F_*,\psi_u\rangle$,
$$
\begin{aligned}
 h(u)&=S-\Lambda+Q(u)-\sum_i a_iJ(u_i),\\
 u'&=-\nabla_s h,\qquad (\log r)'=-4h,\qquad S'=-4\int h\,dM,\\
 2E&=\int h\,dM-\sum_i a_i h(e_i),\qquad
 -E'=\int(4h^2+|\nabla_s h|^2)\,dM .
\end{aligned}                                                       \tag{8}
$$
The field and its first two spherical derivatives have norms and spatial Lipschitz constants at most $C(S+\Lambda)$. For $a_{\max}=\max_i a_i$,
$$
\begin{aligned}
 \min(S_0,\Lambda/\alpha)&\le S(t)\le\max(S_0,\Lambda+\beta a_{\max}),\\
 \int_0^t S&\le(\Lambda+\beta a_{\max})t+\tfrac14\log(S_0/S(t)),
 \qquad \sup_{t\ge1} S(t)\le C .
\end{aligned}                                                       \tag{9}
$$

*Proof.* Apply PROOF_TWO_WEIGHTS.md, Lemma 4, (8) to (13), valid at every fixed rank. In particular, the normalized ReLU loss is half the squared norm of the even residual in (3) together with the vector $(\int r u+2(b-b_0))/\mu$ in a second orthogonal slot. Here the integral denotes the row sum or label integral. Opposite directions cancel the vector at $b=b_0$ and the even row field is odd in the test row. Uniqueness preserves this solution, also for the exact finite pairs. Permutations follow by the same uniqueness. The kernel is $1+J(u\cdot v)$. For $z=u\cdot v$, $w=v-zu$, its spherical Hessian is
$$
 ww^T/|w|-z\arcsin(z)I_{\rm tan},                                \tag{10}
$$
with zero quotient at $w=0$. The quotient is Lipschitz by its bounded derivative off zero and continuity along segments through zero. Also $\arcsin z=\alpha-\operatorname{dist}(u,v)$ in spherical distance. These facts give joint Lipschitz control in the source and test, with parallel transport for the test. The mass estimates follow from $4S(\Lambda-\alpha S)\le S'\le4S(\Lambda+\beta a_{\max}-S)$. $\square$

The series argument for PROOF.md, (1), gives
$$
 J(z)=\sum_{j\ge1}\eta_j z^{2j},\qquad
 \eta_j>0,\quad\sum \eta_j=\beta,\quad\sum 2j \eta_j=\alpha,\qquad
 J(z)\le\beta z^2,\quad 0\le U(z)-1\le\beta z^2 .               \tag{11}
$$
Indeed $J'=\arcsin$ gives $\eta_j=\binom{2j-2}{j-1}/[4^{j-1}(2j-1)2j]$ by integration. The endpoint sums follow by monotone convergence.

**Lemma 3 (projected flow).** On compact translated time intervals with bounded masses and converging weights, the lifted measures of the uniform continuum have subsequential limits as $d\to\infty$. These solve (8) on the hemisphere with $Q(x)=\int J(x\cdot v)\,dM(v)$, using only teacher coordinates in the product. The energies converge to
$$
 2E=(S-\Lambda)^2+
 \sum_{j\ge1}\eta_j\left\|\int x^{\otimes 2j}dM-\sum_i a_i e_i^{\otimes 2j}\right\|^2 .
                                                                    \tag{12}
$$
Tensor norms are Euclidean. Constant marks on labels can be retained if their mass weighted laws are tight on each compact interval.

*Proof.* Put $D_\perp=d-k$. Complementary invariance gives second moment at most $S/D_\perp$ on every unit complementary direction. Omitting the complementary dot product costs at most $\alpha S/\sqrt{D_\perp}$ in potential and $CS D_\perp^{-1/4}$ in ambient gradient, by the second moment bound and the square root modulus of arcsine. After omission the complementary gradient vanishes by reflection. Before omission it is parallel to the test complement by rotations. The direction of the test complement is therefore fixed along each trajectory with $y>0$. The lifted motion on a fixed meridian describes $y$ exactly, with reflection across $y=0$. For the limiting kernel lift the test to $(x,y,0)$ and the source to $(v,0,\sqrt{1-|v|^2})$. This gives the regularity of (10) even at the equator.

Bounded velocities and log mass rates give a common time Lipschitz bound against tests of bounded Lipschitz norm one. Extract on a countable dense family on the compact hemisphere and on increasing compact intervals. With marks use compact exhaustion and tightness. Joint continuity and finite spatial nets give uniform convergence of the fields and first derivatives, using the omission estimates. The uniform Lipschitz bounds give convergence of characteristic maps and multiplicative weights on each fixed interval by Gronwall’s inequality. Transporting the measure from one time identifies the limit, also backwards since the maps are invertible and the weights positive. Differentiating the symmetric energy integral gives (8) in the limit. Expansion by (11) gives (12), also valid before projection with full directions. This proves energy convergence by the omission bound. $\square$

In a projected problem the target may include an additional mass $\tau\ge0$ at zero projection. Include it in $\Lambda$ and subtract $\tau h(0)$ in the pairing for $2E$ in (8). It contributes no positive order tensor. If (12) vanishes, equality of the second and fourth diagonal moments gives $\int x_i^2(1-x_i^2)dM=0$ for every coordinate. The ball constraint, the second moments and total mass then force the indicated poles and zero, with the stated split under reflections.

## 3. One group with a Gaussian incoming law

Consider the projected equations with a set $\mathcal O$ of old lines of weights $a_i>a$, a block of $n\ge1$ new lines of equal weight $a$, and target mass $\tau\ge0$ at zero. Thus $\Lambda=\sum_{\mathcal O}a_i+na+\tau$. The student consists of masses $m_i\pi_i$ on old lines and a measure $\nu$ on the new ball, invariant under signs and permutations there. These supports are invariant by reflection. In Sections 3 and 4 coordinates in the ball are local to the block. Put
$$
\begin{aligned}
 R&=\int d\nu,\qquad c=S-\Lambda,\qquad
 f(x)=a\sum_{j=1}^n J(x_j)-Q(x),\qquad Q(x)=\int J(x\cdot v)d\nu(v),\\
 D&=f(e_1),\qquad B=\int v_1^2d\nu,\qquad F=a-B,\qquad
 H=\alpha a-\int v_1\arcsin(v_1)d\nu .
\end{aligned}                                                       \tag{13}
$$
Then $h=c-f$ on the ball and $h(e_i)=c+\beta(m_i-a_i)$ on each old line. Where $y>0$ put $p=x/y$, a signed vector. The equations are
$$
 x'=(I-xx^T)\nabla f,\qquad y'=-y\,x\cdot\nabla f,\qquad
 p'=\nabla f/y,\qquad m_i'=-4m_i[c+\beta(m_i-a_i)] .            \tag{14}
$$

An entire solution here is defined at every real normalized time, with bounded total mass, positive old masses, and limit $\sum_{\mathcal O}a_i\pi_i+(na+\tau)\delta_0$ at $-\infty$. Require $|c|+B=O(e^{\gamma t})$ there for some $\gamma>0$. By the Gaussian incoming law we mean that $\nu$ is the image under $g\mapsto x(t,g)$ of $w(t,g)d\mathbb P(g)$, where $g\sim N(0,I_n)$, $t\mapsto x(t,g)$ follows (14) with $y>0$ for almost every $g$, and
$$
 e^{-at}p(t,g)\longrightarrow g\quad(t\to-\infty),\qquad
 w(t,g)=(na+\tau)\exp\left(4\int_{-\infty}^t
                    [f(x(s,g))-c(s)]\,ds\right).                 \tag{15}
$$
Fields along trajectories are evaluated at the time of integration.

**Lemma 4 (ratio bounds).** Define for $0\le z\le1$
$$
 \varphi_t(z)=a-\int v_1^2\,\frac{U(zv_1)}{U(z)}\,d\nu(v). \tag{16}
$$
For each nonzero coordinate,
$$
 (\log|p_i|)'=aU(x_i)-\partial_i Q/x_i
 \le U(x_i)\varphi_t(|x_i|),\qquad
 \varphi_t(0)=F\le D/\beta\le H/\alpha=\varphi_t(1).              \tag{17}
$$
The rate inequality is an equality on axis $i$. The function $\varphi_t$ is nondecreasing. Its derivative in the open interval is positive and both middle comparisons are strict if $\nu\{0<|v_1|<1\}>0$.

*Proof.* Expand $\arcsin(x\cdot v)$ in the derivative of $Q$ and average over signs. After multiplication by $v_i$ and division by $x_i$ only even powers with nonnegative coefficients remain. The pure terms give $\int v_i^2 U(x_iv_i)d\nu$. The expansion is justified by absolute convergence since $\sum |x_jv_j|\le1$. Permutations give the same function (16) for each coordinate in (17). For a power series with positive coefficients the derivative of its logarithm in $\log z$ is the mean exponent under its series weights, with derivative the variance. Thus $U(zv)/U(z)$ has strictly negative derivative for $0<|v|<1$ and $0<z<1$. Applied to $J$ this gives $zJ'(z)/J(z)<\alpha/\beta$ there, as in PROOF_TWO_WEIGHTS.md, Lemma 5. Integrate this inequality and $J(z)\le\beta z^2$, strict for $0<|z|<1$, to get (17). $\square$

**Lemma 5 (incoming trajectories and uniqueness).** For a prescribed field of this class each incoming vector specifies a unique trajectory. Every neighbourhood of zero and of each pole has positive block mass at every finite time under (15). There is at most one entire solution with the stated incoming law and old masses.

*Proof.* Near zero, signs and (11) give $p'=ap+\mathcal R(t,p)$ with $\mathcal R(t,0)=0$ and $\|D_p\mathcal R\|\le C(B+|p|^2)$, since the linear student term is $Bp$. In $e^{-at}p$ the integral equation from $-\infty$ with initial value $g$ has Lipschitz coefficient at most $C(B+(1+|g|)^2e^{2at})$ on the ball of radius $2(1+|g|)$. Up to
$$
 t_g=-C_0-a^{-1}\log(1+|g|)
                                                                    \tag{18}
$$
choose $C_0$ so its integral is below $1/4$. The integral map preserves this ball in supremum norm and contracts there. Every solution with that limit agrees sufficiently far back and hence everywhere by ordinary uniqueness. On bounded label sets take a common cutoff. The linearized integral equation is a contraction with the same bound and constant term the identity matrix. Difference quotients converge to its solution by continuity of the derivative and dominated convergence with the integrable coefficient above. This gives continuous dependence and differentiation in $g$, with derivative of $e^{-at}p$ tending to the identity. Forward continuation follows on the sphere, since $y$ stays positive by (14).

Up to (18), $|p|\le2|g|e^{at}$ by the integral bound, and $|f|\le C|p|^2$. Thereafter up to any fixed time the interval has length at most $C+C\log(1+|g|)$ if nonempty. The log mass rate and the logarithmic rates of nonzero ratios are bounded, the latter because each reflected velocity component vanishes on its coordinate face and is Lipschitz, including the component in $y$. Thus $w,w^{-1},y^{-1}$ are bounded by a polynomial in $1+|g|$ up to any fixed time. Also $|x(t,g)|\le P_g e^{at}$, where $P_g$ denotes such a polynomial bound which may increase. The zero label stays at zero. For a positive scalar argument $r$ define
$$
 W(r)=\log r+\int_0^r\left(\frac1{U(v/\sqrt{1+v^2})}-1\right)\frac{dv}{v}
 \quad(r>0).
                                                                    \tag{19}
$$
It is increasing onto $\mathbb R$ since $1\le U\le\alpha$. On a coordinate axis (17) gives $\frac{d}{dt}W(|p|)=\varphi_t(|x|)\ge a-B$. Thus $W(|p(t)|)\ge\log|g|+at-\int_{-\infty}^t B$ on a nonzero axis. Arbitrarily large axis amplitudes reach arbitrarily small pole neighbourhoods at that time. Continuity, Gaussian support and positive weights prove the mass assertions.

For uniqueness of the field compare two solutions on the same Gaussian labels. Write $X_g=(x,y)$ for the lift, tildes for the second solution and $\delta$ for differences. Choose $0<\eta<\min(a,\gamma,\widetilde\gamma)$ and put
$$
 N_t=\sup_{s\le t}e^{-\eta s}
 \left(\sum_{\mathcal O}|\delta m_i|+
 \mathbb E[|\delta w|+(w+\widetilde w)|\delta X_g|]\right)(s).
                                                                    \tag{20}
$$
For negative times $|w-(na+\tau)|\le P_g(e^{\gamma s}+e^{2as})$ by (15) and the polynomial bounds. Also $m_i-a_i=O(e^{\gamma s})$ by solving (14) with coefficient $-4\beta m_i$ from the bounded past. The analogous estimates for the second solution show $N_t<\infty$.

For $s\le t$ sufficiently negative the spherical $C^2$ field difference at the same point is at most $CN_t e^{\eta s}$ by (10) in the source variable. The difference $\delta f$ and its gradient vanish at zero. Near zero, $x$ is a regular chart on the lift, so the same difference bound holds for the first two derivatives in $x$. Hence the forcing difference in the rescaled ratio equation up to a common cutoff (18) is at most $C(1+|g|)N_t e^{\eta s}$, by the first order bound on the gradient in $|x|$. Integrating with the preceding Lipschitz coefficient gives
$$
 |\delta X_g(s)|\le P_g N_t e^{(a+\eta)s},\qquad
 |f(x(s,g))-\widetilde f(\widetilde x(s,g))|
       \le P_g N_t e^{(2a+\eta)s}.                               \tag{21}
$$
For the first bound beyond the cutoff, the spherical velocity difference is bounded by $C|\delta X_g|+CN_t e^{\eta s}$. The factor in Gronwall’s inequality over this interval is at most $P_g$ and $e^{-as}\le e^{-at_g}\le P_g$. For the second, the field difference at the same point costs $CN_t e^{\eta s}|x|^2$ and the motion costs $C(|x|+|\widetilde x|)|\delta X_g|$ by the vanishing gradient near zero and bounded derivatives elsewhere.

First use $|\delta c|\le N_t e^{\eta s}$ in (15). This gives $|\delta w|\le P_g N_t e^{\eta s}$ by bounding the exponential difference by the larger weight times the log difference. Consequently $|\delta\mathbb E(wf)|\le CN_t e^{(2a+\eta)s}$. Now $R'=-4Rc+4\mathbb E(wf)$. For $v=((\delta m_i)_{i\in\mathcal O},\delta R)$ and $D_0=\operatorname{diag}((a_i)_{i\in\mathcal O},na+\tau)$, subtraction gives
$$
 v'=\left[-4D_0\big(\mathbf1\mathbf1^T+
       \operatorname{diag}(\beta,\ldots,\beta,0)\big)+o(1)\right]v
       +O(N_t e^{(2a+\eta)s}).                                   \tag{22}
$$
Here $\mathbf1$ has every entry one. The symmetric matrix after $D_0$ is positive definite, since its quadratic form controls the old components and the sum of all components. Hence the homogeneous equation contracts exponentially in the norm from $D_0^{-1}$ sufficiently far back, by differentiation of the squared norm. Integrating from the bounded past gives $|v|+|\delta c|\le CN_t e^{(2a+\eta)s}$. Reinsert this in (15) to get $|\delta w|\le P_g N_t e^{(2a+\eta)s}$. All Gaussian polynomial moments are finite, so (20) gives $N_t\le C e^{at}N_t$. The solutions agree for sufficiently negative $t$. On finite intervals the quantity in parentheses in (20) has upper derivative at most a constant times itself, by (10), (14), bounded rates and bounded integrated weights. This proves forward uniqueness. $\square$

## 4. Excluding positive limiting energy

**Lemma 6 (stationary alternatives).** If an entire solution with (15) has $E\downarrow E_\infty>0$ at $+\infty$, then $\tau>0$. At every limiting measure
$$
 m_i=a_i-c/\beta,\qquad R=na+\tau+Lc,\qquad
 L=1+|\mathcal O|/\beta,\qquad
 2E_\infty=na(D-c)-\tau c .                                     \tag{23}
$$
There are $\epsilon,\delta>0$ such that at all sufficiently late times $\nu\{\epsilon\le|v_1|\le1-\epsilon\}\ge\delta$.

*Proof.* The intersection of the nested compact connected weak tail closures is compact and connected. Dissipation in (8) is continuous on the compact space of measures of bounded mass and uniformly continuous along the trajectory by the time modulus of Lemma 3. It is integrable, so tends to zero. At each limit both $h$ and its spherical gradient vanish on the support. If the block is nonempty then $c=f\le\beta a$ there. Otherwise, summing the surviving old masses $a_i-c/\beta$ gives $c<0$ since $na+\tau>0$. Thus $\limsup c\le\beta a$. As $a_i>a$, each old log mass rate is uniformly positive below a sufficiently small positive mass at late times. It must reach that level if below and cannot cross down. All old masses therefore survive. Summation and the energy pairing (8) give (23).

Consider limits with block supported on zero and poles. If empty, $c<0$ and $f\ge0$ throughout the block, excluding nearby nonempty stationary supports. If only zero occurs, $c=0$ and $f=a\sum J(x_j)$ vanishes only at zero, where the Hessian of $h$ is $-aI$. If both types occur, $c=D=0$ gives a fit. If only poles occur, $R/n=a-c/\beta$ by permutations and stationarity, whence $c=-\tau/(L+n/\beta)<0$ in the non-fit case. Then $f=(c/\beta)\sum J(x_j)$ takes value $c$ only at poles, by (11) and strictness off the endpoints. There the Hessian of $h$ on the block has entries $c$ towards other teachers and $\alpha c/\beta$ towards the extra coordinate by (10).

In each nonempty non-fit case the value equation confines nearby stationary supports to small neighbourhoods of the stated points. These centres stay critical by reflections, including reflection of the lifted coordinate. Fields converge in spherical $C^2$ by joint continuity on compact sets. Uniform definiteness and integration on geodesic radii exclude other critical points there. The masses are fixed by (23) and symmetry. Thus each of these alternatives, including the empty one, is isolated among the limits and by connectedness would be the whole limit.

For an empty limiting block the eventual log growth is uniformly positive throughout the block. For a limit only at zero, a pole has log growth $4\beta a$ and Hessian entries of $h$ equal to $\beta a$ towards other teachers and $\alpha a$ towards the extra coordinate. For a limit only on poles, zero has growth $-4c$ and Hessian $-(c/\beta)I$. In the last two cases a sufficiently small cap around the indicated critical point is eventually invariant with uniformly positive growth. Indeed the positive Hessian integrated on radii makes $-\nabla_s h$ point inwards. By Lemma 5 each cap has positive mass at the start of this regime. All cases contradict bounded mass.

Failure of the claimed band bound would give a sequence of late times with mass tending to zero in $1/j\le |v_1|\le1-1/j$ as $j\to\infty$. Passing to a limit on open interior intervals and using permutations leaves only zero and poles. This proves the bound. It makes both strict gaps in (17) uniform and bounds $\varphi_t'$ below by a positive constant on each compact subinterval of $(0,1)$, by the strict integrand estimates on the band.

If $\tau=0$, (23) gives $D-c>0$. For $c\ge0$ this gives $D>0$, and for $c<0$ use $D\ge\beta(a-R/n)>0$ from (11) and $\int v_1^2d\nu\le R/n$. By compactness the positivity at limits is uniform. At a pole the Hessian entries by (10) are $H$ towards the extra coordinate and
$$
 H-a+\int \frac{v_j^2}{\sqrt{1-v_1^2}}\,d\nu\ \ge H-F\qquad(j\ne1) \tag{24}
$$
towards other teachers, with zero quotient at poles. Both bounds are positive by (17) and $D>0$. The pole growth $4(D-c)$ is also uniformly positive. The same invariant cap argument proves the contradiction. $\square$

**Lemma 7 (axis comparison).** For the same incoming radius the trajectory on a coordinate axis dominates the ratio norm of any block trajectory.

*Proof.* For $p\ne0$ let $P(s)$ solve the auxiliary equation
$$
 \frac{dP_i}{ds}=-P_i U(P_i/\sqrt{1+|P|^2}),\qquad P(0)=p . \tag{25}
$$
Write $L_1(p)=\sum_i p_i^2 U(x_i)/|p|^2$ with $x=p/\sqrt{1+|p|^2}$. Define
$$
 V(p)=\lim_{s\to\infty}(\log|P(s)|+s)
     =\log|p|-\int_0^\infty (L_1(P(s))-1)\,ds .                  \tag{26}
$$
Indeed $|P(s)|\le e^{-s}|p|$ and $L_1-1=O(|p|^2)$ near zero. There $DL_1=O(|p|)$ and the equation has derivative $-I+O(|p|^2)$, so the derivative of the solution map is $O(e^{-s})$ locally uniformly on compact initial sets as $s$ grows. Differentiated integration gives $V\in C^1$ off zero. In the positive orthant the off-diagonal derivatives of the auxiliary field are nonnegative by monotonicity of $U$. Its variational equation preserves the positive cone by adding a bounded scalar diagonal on each finite interval, solving by iteration and removing the scalar factor. Hence $V$ is nondecreasing in each modulus, by (26) and symmetry. Time translation in (26) gives
$$
 p_i\partial_i V\ge0,\qquad \sum_i p_i\partial_i V\,U(x_i)=1 . \tag{27}
$$
On an axis $V(re_1)=W(r)$ by this identity and the asymptotic $\log r+O(r^2)$ at zero. Since $L_1(p)\le U(|p|/\sqrt{1+|p|^2})$, radial decay in the auxiliary equation is fastest on the axis at a given norm. Scalar comparison and (26) give $W(|p|)\le V(p)\le\log|p|$.

Put $\chi(r)=r/\sqrt{1+r^2}$. Along the actual motion, (17) and the nonnegative weights above give
$$
 V'\le\varphi_t(\max_i |x_i|)\le
 \varphi_t\big(\chi(W^{-1}(V))\big).                              \tag{28}
$$
Equality holds on an axis. The last scalar right hand side has derivative $\varphi_t'(z)z(1-z^2)U(z)$ at $z=\chi(W^{-1}(V))$, of order $O(z^2)$ near zero by (11). The two scalar values for a label and its axis comparison differ by $o(1)$ at $-\infty$ by (15), and the intervening Lipschitz bound is $O_g(e^{2at})$ there. Comparison from finite negative times and passage to the limit prove dominance in $V$, hence in norm by the lower bound on $V$. Coordinate faces follow by restriction and the zero label separately by (14). $\square$

Assume still $E_\infty>0$. Translate the clock so the band and gaps of Lemma 6 hold for $t\ge0$. Keep the original Gaussian labels, so the incoming coefficient in this clock is a fixed positive multiple of $g$. The polynomial bounds through time zero in Lemma 5 still hold. Put
$$
 I(t)=\int_0^t H/\alpha,\qquad Z_D(t)=\int_0^t D,\qquad
 G(t)=4\int_0^t(D-c). \tag{29}
$$
For some $\epsilon_1>0$, uniformly for $0\le t\le T$ as $T\to\infty$,
$$
 Z_D(t)\le\beta I(t)-\epsilon_1 t,\qquad
 G(t)=\frac4{na+\tau}\big(2E_\infty t+\tau Z_D(t)\big)+o(T).
                                                                    \tag{30}
$$
The first follows from (17). In the second the pointwise error in the integrand tends to zero by (23) at every limit. The integral of its absolute value up to $T$ is $o(T)$.

Choose $\rho>0$ with mass bounded below at $|p|\ge\rho$ throughout $t\ge0$ by Lemma 6. Let $q_*(t)$ be the positive Gaussian label radius whose first axis trajectory has $p_1(t)=\rho$. The axis equation for $W$ has nondecreasing right hand side in $W$, so differences are at least the initial log radius differences. Continuity and the limits at zero and infinity from Lemma 5 give a unique continuous $q_*$. Define the running maximum
$$
 M_*(T)=\max_{0\le t\le T} q_*(t)^2/2 .                           \tag{31}
$$
By Lemma 7 the mass at $|p|\ge\rho$ requires $|g|\ge q_*(t)$. By (15), the polynomial bound at clock zero and bounded subsequent rates it is at most $C e^{Ct}(1+q_*)^C e^{-q_*^2/2}$. For this estimate and those below, a polynomial times the radial Gaussian density integrates above $r$ to at most $C(1+r)^C e^{-r^2/2}$ by integration by parts. Absorbing the logarithm of the polynomial into $q_*^2/4+C$ gives $M_*(T)=O(1+T)$.

**Lemma 8 (occupation and Gaussian cost).** Under the positive energy assumption,
$$
 G(T)\le M_*(T)+o(T).                                             \tag{32}
$$
On any sequence with $M_*(T)/T\to m_*>0$, for each fixed $0<\lambda_1<\lambda_2<m_*$ there are $w_*\in[0,T]$ with
$$
 I(w_*)=o(T),\qquad G(w_*)\ge\lambda_1 T-o(T).                    \tag{33}
$$

*Proof.* Consider positive first axis labels of radius $\sqrt{2\lambda T}$ with $\lambda$ in a compact subinterval of $(0,\infty)$. For any fixed compact interval of positive finite ratios and $\delta>0$, the length of the set of $\lambda$ spending at least $\delta T$ time there in $[0,T]$ tends to zero. Indeed put $J_{\rm ax}(t)=\partial W(p_1(t))/\partial\log|g|$. It tends to one at $-\infty$ by Lemma 5 and (19). The scalar variational equation preserves positivity and gives $(\log J_{\rm ax})'=\varphi_t'(x_1)x_1(1-x_1^2)U(x_1)$ by (28). This is nonnegative, and bounded below by a positive constant on the indicated interval for $t\ge0$. At a point in the interval when half the occupation has accumulated, move to a grid time in $[0,T]$ within one unit, using integers and the endpoints. Bounded log speed enlarges the ratio interval by a fixed factor and the derivative is then at least $\exp(c_\delta T-O(1))$ for some $c_\delta>0$. At each grid time the integral of the derivative over the preimage of the enlarged interval in log radius is at most its bounded $W$ length by monotonicity. Since $d\log |g|=d\lambda/(2\lambda)$, summing over the grid gives exceptional length $O((1+T)e^{-c_\delta T})$. Taking intervals $[1/j,j]$ and tolerances $1/j$ for a sufficiently slowly increasing number of integers $j$ makes their total exceptional length $o(1)$. Thus in any interval of $\lambda$ of fixed positive length within the compact range, even a moving interval, we can select labels spending $o(T)$ time in every fixed compact ratio interval.

For (32) fix $\delta>0$ and select such a label with
$$
 M_*(T)/T+\delta\le\lambda\le M_*(T)/T+2\delta . \tag{34}
$$
Its axis stays above $\rho$ by (31) and monotonicity in the label radius. Write $l=\log p_1$ on this axis. By boundedness and uniform continuity at the pole,
$$
 \int_0^T\big(|f-D|+|l'-H|+\min(1,e^{-l})\big)=o(T).             \tag{35}
$$
Indeed the time in $[\rho,K]$ is $o(T)$ for each fixed $K$, and the errors above $K$ tend uniformly to zero as $K$ grows by (17) and the kernel bounds. Also $|l(0)|=O(\log T)$ by the polynomial bound of Lemma 5 and $p_1(0)\ge\rho$. Every prefix therefore satisfies $\int_0^s H\ge-o(T)$, and
$$
 \int_0^s(F-H)\le(1/\alpha-1)\int_0^s H\le o(T)
 \qquad(0\le s\le T).                                           \tag{36}
$$

To transfer the gain to positive probability, write $\widetilde l=\log\widetilde p_1$ and $z_j=\widetilde p_j/\widetilde p_1$ for $j>1$ on a neighbouring trajectory with $\widetilde p_1>0$. While $|\widetilde l-l|+|z|\le1/2$,
$$
\begin{aligned}
 |\widetilde l'-l'|&\le C_\rho |z|+
           C_\rho\min(1,e^{-l})|\widetilde l-l|,\\
 (\log|z_j|)'&\le F-H+C_\rho(|z|+|\widetilde l-l|)+|l'-H|.
\end{aligned}                                                       \tag{37}
$$
For the first bound $x_1$ stays bounded below on both trajectories. The ambient arcsines in the first quotient in (17) are Lipschitz in lifted spherical distance by (10) and its proof. Varying the transverse ratios costs $C|z|$ by normalization, and the axis angle $\arctan(e^l)$ has derivative $e^l/(1+e^{2l})$. For the second, the first series term gives $(\log|\widetilde p_j|)'\le F+C|z|^2$. Subtract the first rate. Zero transverse coordinates remain zero.

Fix $\xi>0$. In the incoming Euclidean ball of radius $e^{-\xi T}$ about the chosen axis label the errors at clock zero are bounded by a polynomial in $T$ times this radius. Indeed the incoming contraction works to a common cutoff (18) adjusted for the translation. Spherical dependence over the remaining $O(\log T)$ time costs a polynomial, as does conversion to the ratios by the bound on $y^{-1}$ and $p_1(0)\ge\rho$. Stop at error $T^{-2}$. Up to the stop (35) to (37) bound transverse amplification from zero by $\exp(o(T))$ on every prefix. The first inequality of (37) then costs at most another $(1+T)\exp(o(T))$ by Gronwall’s inequality. Thus the stop is impossible for large $T$. This uses only prefix integrals in (36), and the transverse estimate is vacuous for $n=1$.

The log mass gain from time zero to $T$ is $G(T)+o(T)$ throughout this ball by (35) and Lipschitz continuity. The Gaussian density on the ball is at least $(2\pi)^{-n/2}\exp(-(\sqrt{2\lambda T}+e^{-\xi T})^2/2)$. Its volume is the unit ball volume times $e^{-n\xi T}$. Thus its probability is at least $\exp(-\lambda T-n\xi T-o(T))$, and the multiplier through zero loses at most a polynomial. Bounded total mass gives $G(T)\le M_*(T)+(2\delta+n\xi)T+o(T)$. Let $T$ grow before decreasing $\delta,\xi$ to zero. This proves (32).

For (33) select a label with the same occupation property in $[\lambda_1,\lambda_2]$. It starts above $\rho$ since $q_*(0)$ is fixed. The running maximum ensures a first contact $w_*$ with $\rho$. Up to contact the occupation argument gives $\int_0^{w_*}|W(p_1)'-H/\alpha|=o(T)$ by (17). Hence $I(w_*)=W(\rho)-W(p_1(0))+o(T)=o(T)$.

At contact consider all the mass with $|p|\ge\rho$. Discard $|g|>C_1\sqrt T$ at exponentially small mass cost by the tail estimate following (31) with $C_1$ large. Each remaining label has $|g|\ge\sqrt{2\lambda_1T}$ by Lemma 7 and $V(p(0))\le O(\log T)$ by Lemma 5. Since $V(p(w_*))\ge W(\rho)$, (28) yields uniformly
$$
 0\le\int_0^{w_*}\big[H/\alpha-\varphi_t(\max_i |x_i|)\big]\,dt
 \le I(w_*)+V(p(0))-W(\rho)\le o(T).                              \tag{38}
$$
The integrand is uniformly positive outside every fixed neighbourhood of the pole set, by integrating the lower bound on $\varphi_t'$ on an interior interval. These labels therefore spend $o(T)$ time outside each such neighbourhood. The value of $f$ at every pole is $D$ by symmetry. Uniform continuity gives log gains $G(w_*)+o(T)$ uniformly. Their total mass is bounded below, whereas the Gaussian tail with the polynomial initial multipliers gives an upper bound $\exp(G(w_*)-\lambda_1 T+o(T))$. This proves (33). $\square$

**Proposition 9 (convergence of a group).** Every entire solution with (15) has $E\to0$ as $t\to+\infty$.

*Proof.* Otherwise Lemma 6 gives $\tau>0$. Extract limits of $M_*(T)/T$ and $Z_D(T)/T$ along any sequence tending to infinity. If the first limit is zero, (30) and (32) give $\tau Z_D(T)\le-2E_\infty T+o(T)$. For a positive limit $m_*$, subtract (30) at $w_*$ from (30) at $T$ and use (32), (33) and $Z_D(w_*)\le-\epsilon_1 w_*+o(T)$. This gives
$$
 \tau Z_D(T)\le-\tau\epsilon_1 w_*-2E_\infty(T-w_*)
       +\tfrac{na+\tau}{4}(m_*-\lambda_1)T+o(T).                 \tag{39}
$$
The negative terms sum to at most $-\min(\tau\epsilon_1,2E_\infty)T$. Choose $\lambda_1$ sufficiently close to $m_*$ and $\lambda_2$ between them. Thus $\limsup Z_D(T)/T<0$. By (17) and the limiting relation (23), both $\int_0^t F$ and $\int_0^t c=(na Z_D(t)-2E_\infty t)/(na+\tau)+o(t)$ are bounded above by $C_2-\epsilon_2 t$ for some $\epsilon_2>0$ and all $t\ge0$.

Near zero $(\log |p|)'\le F+C|p|^2$ by the series bound in Lemma 4. While $\int_0^t C|p|^2\le1$ we have $|p(t)|\le|p(0)|e^{C_2+1-\epsilon_2t}$. Choosing the starting ball small keeps the integral strictly below one forever and the motion in that neighbourhood. This ball has positive mass by Lemma 5. On it $\int_0^t |f|$ stays bounded, so the negative integral of $c$ forces unbounded mass by (15). This contradiction proves the proposition. $\square$

## 5. Estimates before a group arrives

Take any sequence satisfying (4) with $d\to\infty$. Pass to a fixed ordering and tie pattern and converging weights. Unequal limiting weights remain distinct and successive dates are separated by at least a positive multiple of $\log d$. In every estimate before passage to a limit use the actual weights, in particular $e^{at_a}=\sqrt d$. The same symbols in limiting equations denote limits.

For a group of weight $a$ let $\mathcal O$ be the earlier axes, $\mathcal N$ the present group and $\mathcal W$ this and all later groups. Put
$$
 n=|\mathcal N|,\quad \tau=\sum_{\mathcal W\setminus\mathcal N}a_j,
 \quad t_*=t_a,\qquad E_{\mathcal J}=\frac{\beta}{2}\sum_{j\in\mathcal J}a_j^2
                                                                    \tag{40}
$$
for any set $\mathcal J$ of teacher indices. If there are old axes let $t_-$ be the immediately preceding date. Call an interval between dates a plateau when considering sequences diverging in time from both ends.

**Proposition 10 (transition windows).** After translation by $t_*$ every sequence has a subsequence converging on all compact time intervals to the entire solution of Section 3 with these limiting data, embedded with later coordinates zero. The full limiting energy is its energy plus $E_{\mathcal W\setminus\mathcal N}$. On the plateau immediately before this date, if there is a preceding date, (6) holds with $I=\mathcal O$.

The induction is over groups in their order of arrival. Assume all earlier windows and the plateaus ending at those earlier dates have been proved. If $\mathcal O$ is nonempty we may use
$$
 \limsup (E(t)-E_{\mathcal W})\le0\qquad\text{when }t-t_-\to+\infty .
                                                                    \tag{41}
$$
Indeed extract the preceding window along a subsequence realizing the limsup. Compare by monotonicity to every fixed positive shift of $t_-$, then send the shift to infinity by Proposition 9. In particular for every fixed tolerance the upper bound with that tolerance holds after a fixed delay for all sufficiently large $d$, by a diagonal contradiction. This uses no concentration assumption on the interval ending at $t_*$.

Represent a uniform label by independent standard teacher normals $g_j$, independent complementary Gaussian length $L_\perp$ with $L_\perp^2\sim\chi^2_{D_\perp}$, and an independent uniform complementary direction. The initial signed ratios are $p_j=u_j/y=g_j/L_\perp$. Retain the rectangular set
$$
 |g_{\mathcal O}|\le\log d,\qquad R_g=|g_{\mathcal W}|\le\log d,
 \qquad |L_\perp/\sqrt d-1|\le d^{-1/4}.                         \tag{42}
$$
Through $(\kappa+2)\log d$, (8) and (9) bound $r$, the mass multiplier and its inverse by $d^C$ with exponent depending only on $k,\kappa$ for sufficiently large $d$. The discarded probability and mass are smaller than every inverse power uniformly there. Indeed the normal tails cost $O(e^{-c'\log^2 d})$ for some $c'>0$ and the length tail costs $O(e^{-c'\sqrt d})$ by applying the exponential moment $(1-2s)^{-D_\perp/2}$ at $s=\pm c''d^{-1/4}$ for a sufficiently small $c''>0$.

**Lemma 11 (small ratios).** Write $B_j=\int v_j^2\,dM(v)$, $B_{\mathcal J}=\sum_{j\in\mathcal J}B_j$, and $l_*=t_*-t$. Then for nonzero ratios
$$
 -C\sqrt{SB_j}\le(\log|p_j|)'-a_j U(u_j)
       \le CS/\sqrt{D_\perp}.                                   \tag{43}
$$
For retained lengths and $0\le t\le t_*$,
$$
 |p_{\mathcal W}(t)|\le C R_g e^{-a l_*}
       \quad\text{if } R_g e^{-a l_*}\le c_0                    \tag{44}
$$
for a sufficiently small constant $c_0>0$. This also holds for a single coordinate with its own weight and date.

*Proof.* The reflection argument of PROOF_TWO_WEIGHTS.md, Lemma 11, (28), applies to every coordinate. By uniqueness backwards, nonzero coordinates and $y>0$ cannot reach their invariant zero sets in finite time. In a reflected coordinate with positive test value $x$ and absolute source value $v$, write $z$ for the remaining dot product. The paired ambient derivative divided by $x$ has integrand
$$
 \frac{v}{2x}[\arcsin(z+xv)-\arcsin(z-xv)]\in[v^2,\alpha v]. \tag{45}
$$
The lower bound uses $(\arcsin)'\ge1$ and the upper uses the distance $2\arcsin x$ to the reflected test. The spherical projection cancels in the log ratio, leaving the teacher term minus this quotient for the teacher coordinate plus the quotient for the fixed complement direction. The respective upper bounds are $\alpha\sqrt{SB_j}$ and $\alpha S/\sqrt{D_\perp}$ by the second moments. This gives (43) for both signs.

By (11) and (43),
$$
 |p_j(t)|\le\frac{|g_j|e^{a_jt}}{L_\perp}
       \exp\left(C\int_0^t |p_{\mathcal W}|^2+
                 C\int_0^t S/\sqrt{D_\perp}\right)\quad(j\in\mathcal W). \tag{46}
$$
The trial bound $4R_g e^{at}/\sqrt d$ for the norm makes the first integral at most $8R_g^2 e^{-2a l_*}/a$ and the second is $o(1)$ by (9). Since $a_j\le a$ the trial bound improves for small $c_0$ and thus holds by continuity. The same proof works for a single coordinate. $\square$

Use a reference trajectory with $g_{\mathcal W}$ set to zero before normalizing the initial direction, starting with mass $S_0$ and evolving in the very same full field (8). Denote its direction and mass by $\bar u,\bar r$. They depend only on $g_{\mathcal O},L_\perp$ and the complementary direction. Equation (43) holds for each nonzero reference coordinate. For $\mathcal I\subseteq\mathcal O$ project each trajectory to the span of $\mathcal I$ and the complement and normalize. Denote the spherical distance of the two resulting directions by $d_{\mathcal I}$ and the supremum norm of the restricted spherical Hessian of $h$ there by $K_{\mathcal I}$. We may work on the meridian of the common complement direction. For empty $\mathcal I$ the distance is zero.

**Lemma 12 (comparison through earlier dates).** If $\mathcal O$ is nonempty, at $t_-$ on the set (42),
$$
 d_{\mathcal O}+|\log(r/\bar r)|
 \le C R_g(\log d)^C e^{-a(t_*-t_-)} .                           \tag{47}
$$
For the first group at time one the left hand side is at most $C R_g(1+\log d)^3/\sqrt d$.

*Proof.* For small $|p_{\mathcal W}|$ the normalized projection onto the old and complementary subspace solves the restricted spherical equation with velocity error at most $C(\Lambda+S)|p_{\mathcal W}|$. Indeed normalization has bounded derivative there, the subspace is invariant, and the full velocity is Lipschitz. The initial projections coincide. Comparing by parallel transport along a shortest geodesic gives
$$
\begin{aligned}
 d_{\mathcal O}'&\le K_{\mathcal O}d_{\mathcal O}
                     +C(\Lambda+S)|p_{\mathcal W}|,\\
 |(\log(r/\bar r))'|&\le C(\Lambda+S)(d_{\mathcal O}+|p_{\mathcal W}|).
\end{aligned}                                                       \tag{48}
$$
The first bound integrates the covariant derivative of the restricted velocity, and the second uses (8). Distance and maximum inequalities may be read as upper differential inequalities.

On $[0,1]$ all retained teacher ratios are $O(\log d/\sqrt d)$ by (43), $U\le\alpha$ and (9). The second moment operator of the sources has norm at most $CS\log^2 d/d+d^{-100}$ by reflections, complementary isotropy and the discards. For any source measure of second moment norm $N_2$, its student Hessian has norm at most $CN_2$. In (10) the scalar term costs $\alpha\int z^2dM$, the quotient tested on a unit tangent $v_0$ costs at most $2\int(v_0\cdot v)^2dM$ on $|z|\le1/2$, and elsewhere its norm is at most one with mass at most $4\int z^2dM$. The potential and gradient obey the same bound by (11) and $|\arcsin z|\le\alpha |z|$. Thus $\int_0^1 K_{\mathcal O}=O(1)$ by (9). On this unit interval (44) and (48) give $d_{\mathcal O}\le CR_g(1+\log d)/\sqrt d$, and the log mass difference costs at most one more logarithm.

We need a bound on log ratio differences even near faces. On the fixed meridian a velocity component $b_i^{\rm ang}$ vanishes on $u_i=0$ by reflection and is $C^{1,1}$ with bound $C(\Lambda+S)$ by (10). In the chart $(u_i,\widehat u_{-i})$ for $|u_i|\le3/4$, with the hat denoting unit normalization, $b_i^{\rm ang}/u_i$ is the integral from zero to one of the first partial derivative at $(\theta u_i,\widehat u_{-i})$ in the chart. Thus the quotient is Lipschitz with the same order of bound. Away from the face use division directly. Subtract the corresponding quotient for the signed complement coordinate to obtain this Lipschitz bound for each log ratio rate. Integration on $[0,1]$ using the distance estimate gives log differences for all old coordinates bounded by $CR_g(1+\log d)^3/\sqrt d$. We omit null initial coordinate hyperplanes.

On each previously established plateau with learned set $\mathcal I$, (6) implies, modulo constants,
$$
 h=-\sum_{j\notin\mathcal I}a_j J(u_j)+o(1)
                  \quad\text{in spherical } C^2 .                \tag{49}
$$
To see this on the varying spheres assign sources by nearest projected signed learned pole or origin. Those assigned to poles converge in mean full distance to them since $|u_i|\to1$ there in mass. Apply (10) in the source variable. The origin portion has vanishing teacher trace and complementary second moment norm at most $S/D_\perp$ by symmetry. Use the preceding Hessian estimate for that portion. Thus $K_{\mathcal I}\to0$ since the displayed teacher terms vanish identically on the restriction.

On such an interval put $\mathcal J=\mathcal O\setminus\mathcal I$ and let $l_{\mathcal J}$ be the maximum absolute difference of $\log|p_j|$ and $\log|\bar p_j|$ for $j\in\mathcal J$, zero for the empty set. Suppose both sets of intervening ratios have norm at most $\sigma\ll1$, as does $p_{\mathcal W}$. From a normalized projection $z$ with complement length $z_y$ reconstruct the full direction by adjoining $z_y$ times the signed omitted ratios and normalizing. Corresponding intervening ratios differ by at most $\sigma l_{\mathcal J}$ since signs agree. Thus full distance is at most $C(d_{\mathcal I}+\sigma l_{\mathcal J}+|p_{\mathcal W}|)$. For $t\ge1$ and $K_{\mathcal I}\le\delta$ this gives
$$
\begin{aligned}
 l_{\mathcal J}'&\le C(d_{\mathcal I}+\sigma l_{\mathcal J}+|p_{\mathcal W}|),\\
 d_{\mathcal I}'&\le(\delta+C\sigma)d_{\mathcal I}
                        +C\sigma l_{\mathcal J}+C|p_{\mathcal W}|.
\end{aligned}                                                       \tag{50}
$$
For the second inequality apply the derivative of normalized projection to the velocity at the reconstructed point. As a function of $z$ and the omitted ratios this has bounded Lipschitz first derivative since the projection length is bounded below. At zero ratios its covariant derivative in $z$ is bounded by the restricted Hessian. Varying the ratios changes this derivative by $O(\sigma)$, using signed complement coordinate on the meridian. Compare first at equal ratios by parallel transport and then vary the ratios. For empty $\mathcal I$ only the first inequality is needed. Consequently $d_{\mathcal I}+\sqrt\sigma l_{\mathcal J}$ has growth coefficient at most $\lambda=\delta+C\sqrt\sigma$ and forcing $C|p_{\mathcal W}|$.

Choose $\lambda<1/(4\kappa)$ by taking $\delta,\sigma$ small. Between time one and $t_-$ remove strips of radius $C_3\log\log d$ about all dates through $t_-$ with $C_3>4\kappa$. Off the strips the required small ratios on both trajectories are $O((\log d)^{1-C_3/\kappa})$ by (44) at their own dates. The restricted Hessian is uniformly small by (49), since any contrary sequence diverges from both endpoints. Before the first strip the learned set is empty and the restriction to the complementary sphere is constant by symmetry. Within a strip use $d_{\mathcal O}$ and keep the log differences for axes of $\mathcal O$ still waiting after the strip. These have bounded growth coefficient and forcing $C|p_{\mathcal W}|$ by (48) and the quotient bound. On entry reconstruction gives $d_{\mathcal O}\le C(d_{\mathcal I}+\sigma l_{\mathcal J})$. On leaving, project to the enlarged learned set, with projection length bounded below by the small remaining ratios. The retained log differences are already available. No learned coordinate has to be recovered in logarithms from a distance estimate.

There are only finitely many changes, each at bounded cost for fixed $\sigma$, and the total strip length is $O(\log\log d)$. Thus up to a fixed power of $\log d$ the error at $1\le t\le t_-$ is bounded by
$$
 CR_g\left[d^{-1/2} e^{\lambda(t-1)}
       +\int_1^t e^{\lambda(t-s)}e^{-a(t_*-s)}\,ds\right]
 \le C'R_g e^{-a(t_*-t)} .                                       \tag{51}
$$
Here $a>\lambda$ and $d^{-1/2}=e^{-at_*}$. The reconstructed distance obeys this bound with the same allowance for logarithms. Integrating the log mass inequality in (48) proves (47). $\square$

**Lemma 13 (relative moments and settling).** Let $t_{\rm b}=t_-$ if there are old lines and $t_{\rm b}=1$ otherwise. Write $\bar S_{\rm ret}$ for $\bar r$ integrated over the retained old normals, complement length and orientation. For some sufficiently large fixed $L_0$, on $t_{\rm b}\le t\le t_*-L_0$,
$$
 \bar S_{\rm ret}\le CS,\qquad
 r\le C(1+R_g)^C\bar r\ \text{on (42)},\qquad
 B_{\mathcal W}\le CS e^{-2a l_*}+d^{-90}.                       \tag{52}
$$
For the first group and fixed $L\ge L_0$, at $t_*-L$ we have
$$
 |S-\Lambda|\le C e^{-2aL}+o(1).                                \tag{53}
$$

*Proof.* With old lines, at any limiting measure with $B_{\mathcal W}=0$, (12) gives $E\ge E_{\mathcal W}$ by orthogonality of the waiting tensors. Equality forces the old poles and all missing mass at zero by Lemma 3 and the moment argument following it. Thus for sufficiently small energy tolerance in (41) and sufficiently small positive threshold for $B_{\mathcal W}$, the restricted Hessian $K_{\mathcal O}$ is at most $a/4$ whenever the two upper bounds hold for large $d$. Otherwise take tolerances tending to zero, extract a limit and apply the proof of (49). Use (41) after a fixed delay from $t_-$ and stop at first crossing of the moment threshold. During the delay use bounded rates. No crossing occurs there since (44) and the cutoffs already give $o(1)$ by separation of dates. For empty $\mathcal O$ there is no stop.

On (42) until the stop, for $t_{\rm b}\le t\le t_*$ and $R_g e^{-a l_*}\le c_0$, (47) and (48) give
$$
 d_{\mathcal O}+|\log(r/\bar r)|
 \le C R_g e^{-a l_*}
 +C R_g(\log d)^C e^{-a(t_*-t_-)} e^{a(t-t_-)/4}.                \tag{54}
$$
For empty $\mathcal O$ replace the last term by $C R_g(1+\log d)^3/\sqrt d$. Indeed with old lines the distance propagator from $s$ to $t$ is at most $Ce^{a(t-s)/4}$ including the fixed delay. Convolution against (44) gives the first term since $a-a/4>0$, and integration for log mass preserves both bounds. For empty $\mathcal O$ distance vanishes and only the log mass integral is needed. The last term is $o(1)$ uniformly even after time integration by separation and (42).

For $l_*$ sufficiently large and $R_g\le1$, (54) gives $r\ge C^{-1}\bar r$. This event has fixed positive probability independently of the retained reference labels, proving the first bound of (52) before replacing $S$ by any absolute upper bound. All retained labels start in the range of (54) at $t_{\rm b}$ for large $d$. If $R_g e^{-a l_*}>c_0$, compare from the time of equality in this condition. The subsequent log mass rates are bounded for both trajectories and the elapsed time is $a^{-1}\log(R_g e^{-a l_*}/c_0)$. This proves the polynomial upper bound in (52). In both ranges $\sum_{\mathcal W}u_j^2\le C R_g^2 e^{-2a l_*}$, using (44) or the bound one. Integrating with the independent Gaussian and adding the discarded mass gives the last bound of (52). The constants work for every sufficiently large $L_0$. Increase $L_0$ so the bound is strictly below the threshold throughout, excluding the stop by continuity. For later use, when old lines exist, on $[1,t_-]$ we have directly
$$
 B_{\mathcal W}\le C(\log d)^2e^{-2a l_*}+d^{-90}                \tag{55}
$$
by (44) on (42) and bounded mass.

For the first group $\mathcal W$ is the whole list. Put $T_{\rm teach}(u)=\sum_j a_j J(u_j)$. The exact identity is
$$
 \frac{S'}{4S}=\Lambda-S+
 \frac1S\int T_{\rm teach}\,dM-\frac1S\iint J(u\cdot v)dM(u)dM(v).
                                                                    \tag{56}
$$
The positive correction is bounded by $C B_{\mathcal W}/S$. The negative one has magnitude at most $C(B_{\mathcal W}+S/\sqrt{D_\perp})$ by omission of the complementary product and (11). By (9), $S\gtrsim d^{-1}$ and $S=O(1)$ after time one. Hence (52) bounds the combined error throughout $[1,t_*-L]$ by $C(e^{-2aL}+d^{-1/2})$. Compare with $S'=4S(K-S)$ for $K=\Lambda\pm C(e^{-2aL}+d^{-1/2})$. The reciprocal solutions are
$$
 K^{-1}+(S(1)^{-1}-K^{-1})e^{-4K(t-1)} . \tag{57}
$$
At $t_*-L$ the transient is $O_L(d^{1-2K/a})=o(1)$ since $\Lambda\ge a$ and $L_0$ may be taken large enough for $K/a$ uniformly above $1/2$. This gives (53). $\square$

## 6. The incoming law and the induction

With old lines, (52) gives $B_{\mathcal W}\to0$ on the plateau before $t_*$. By (41) and the equality case used in Lemma 13 every limit has the measure and energy in (6) for $I=\mathcal O$. This establishes the plateau part of Proposition 10.

Retain the original signed vector $g_{\mathcal W}$ as a constant mark. At $t_*-L_0$ its mass tail above $K$ is at most
$$
 C\mathbb E[(1+R_g)^C{\bf1}_{R_g>K}]+d^{-90}
                                                                    \tag{58}
$$
by (52) and independence, uniformly also back to $t_{\rm b}$. Bounded log rates propagate tightness in both directions on every fixed shifted interval. Apply Lemma 3 by diagonal extraction on such intervals, writing $\sigma_*=t-t_*$ for shifted time. This gives a marked solution on the whole real line.

**Lemma 14 (negative end of a window).** In this limit at $\sigma_*=-L$ for all sufficiently large $L$, let $E_{\rm old}$ be the energy with only the old teacher tensors and the same total target mass $\Lambda$. Then
$$
\begin{aligned}
 E_{\rm old}&=E-E_{\mathcal W}+\sum_{j\in\mathcal W}a_j\int J(x_j)dM
                    \le C e^{-2aL},\qquad B_{\mathcal W}\le C e^{-2aL},\\
 |S-\Lambda|+\sum_{i\in\mathcal O}\left(
   \left|\int x_i^2dM-a_i\right|+\int x_i^2(1-x_i^2)dM\right)
                    &\le C e^{-aL}.
\end{aligned}                                                       \tag{59}
$$
The marked measure tends as $L\to\infty$ to
$$
 \left(\sum_{i\in\mathcal O}a_i\pi_i+(na+\tau)\delta_0\right)
                    \otimes N(0,I_{|\mathcal W|}).               \tag{60}
$$
Later coordinates vanish throughout the window. For almost every transported point with $R_g\le K$ and all sufficiently large $L$ depending on $K$, each $j\in\mathcal N$ satisfies
$$
 x_j=y\,g_j e^{-aL}\exp\{O_K(e^{-aL})\}.                         \tag{61}
$$

*Proof.* The energy identity follows by expanding (12). With old lines use (41), (52) and (11). Without them use (53) and $\iint J(x\cdot v)dM(x)dM(v)\le\beta S B_{\mathcal W}$ in the projected limit. The constant term and second and fourth diagonal moments in (12) then give the last line of (59) by subtraction. In particular the unmarked measure has the limit in (60).

At finite $d$ on (42) with $R_g\le K$, (43) gives at $t_*-L$
$$
 p_j=\frac{g_j e^{a_j(t_*-L)}}{\sqrt d}
          \exp\{O_K(e^{-aL})+o(1)\}\quad (j\in\mathcal W).        \tag{62}
$$
Indeed the integral of $\sqrt{SB_j}$ through time one is $O(\log^2 d/\sqrt d)+o(1)$ by the second moment estimate on $[0,1]$ in Lemma 12 and (9). Through the subsequent interval to $t_-$ if present, (55) costs $O(\log d\, e^{-a(t_*-t_-)})+o(1)$ by integration. On the final interval (52) costs $O(e^{-aL})+o(1)$. Also $\int S/\sqrt{D_\perp}=o(1)$, $\int(U(u_j)-1)\le C_K e^{-2aL}$ by (44), and $\log(L_\perp/\sqrt d)=o(1)$. These are two-sided bounds, with zero coordinates preserved. For later $j$ the factor multiplying $g_j$ before the error is $d^{-(1-a_j/a)/2}e^{-a_j L}$, which tends to zero. For present $j$ it is $e^{-aL}$. Multiply (62) by $y$ before taking limits. The closed bounds with the matching signs pass to the marked law on bounded mark sets using slightly larger cutoffs and negligible discards. They hold along almost every characteristic simultaneously at rational shifted times by invertible transport with positive weights, hence throughout the negative tail by continuity. This proves (61), including at $y=0$. Later coordinates vanish for each bounded mark sufficiently far back, hence at all times by invariance.

To prove (60), compare at $t_*-L$ with the reference of Lemma 12 embedded with waiting coordinates zero. For bounded Lipschitz tests on $R_g\le K$, replacement of the direction and mass costs $O_K(e^{-aL})+o(1)$ by (44), (54) and bounded integrated reference mass. On the rectangular truncation the reference integral factors exactly against the Gaussian marks. More explicitly, for a test $\phi$ of direction and mark compare also the direction test $\int\phi(\,\cdot\,,g)d\mathbb P(g)$ with the reference. The two reference integrals agree up to the omitted Gaussian tails. The actual tails are bounded by (58), and the reference tails by independence and (52). Take $d\to\infty$, then $L\to\infty$ for fixed $K$, then $K\to\infty$. The unmarked limit now gives (60). $\square$

**Lemma 15 (fixed old directions).** Throughout the limiting window the measure is supported on the old poles and the new ball. The old masses are positive and the block has exactly the incoming law (15).

*Proof.* At $-L$ assign each source with $x_i^2>1/2$ for some old $i$ to its signed pole and all others to the complementary pole $(0,1)$ of the lift. The integral of squared chordal error is $O(e^{-aL})$. Indeed near an old pole the error is $2(1-|x_i|)\le4x_i^2(1-x_i^2)$, and elsewhere it is $2(1-y)\le2|x|^2$ with each old $x_i^2\le2x_i^2(1-x_i^2)$. Use (59). The assigned mass at each old line differs from its target by $O(e^{-aL})$, since $|{\bf1}_{x_i^2>1/2}-x_i^2|\le2x_i^2(1-x_i^2)$. The assigned origin contributes no projected interaction. On the old and complementary sphere the waiting teacher terms vanish. Hence by (10), (59) and the first moment bound from the squared errors,
$$
 \|h|_{x_{\mathcal W}=0}\|_{C^2}\le C e^{-aL/2}.          \tag{63}
$$
This holds on the whole negative tail with common constants.

Fix $R_g\le K$. For sufficiently negative $\sigma_*$ the omitted ratios have size at most $C_K e^{a\sigma_*}$ by (61). At $y=0$ the omitted coordinates vanish and we may use zero ratios there. The normalized old and complementary projection is well defined. As in (50), its velocity for given omitted ratios has covariant derivative bounded by $C_K e^{a\sigma_*/2}$ by (63) and the Lipschitz first derivative of the reconstructed velocity. This velocity fixes the complementary pole and every old pole for **each** allowed ratio vector. At the complementary pole the old components have zero velocity by reflections and normalization removes the complementary length change. At old poles the reconstruction adds zero components and all transverse velocities vanish. Thus distance of the normalized projection to this finite set grows at most at rate $C_K e^{a\sigma_*/2}$ times the distance, without additive forcing. Also $|h|\le C_K e^{a\sigma_*/2}$ by (63) and reconstruction.

Both bounds are integrable at $-\infty$. From $-L$ to a fixed sufficiently negative time the integral of squared distance over $R_g\le K$ therefore increases by at most a bounded factor, including the mass multiplier. Its starting value tends to zero by the assignment estimate, equivalence of spherical and chordal distances and the small omitted coordinates. Hence the distance is zero almost everywhere at that fixed time. Reconstruction gives either an old pole or a point of the new ball. Invariance propagates this conclusion forward. Taking arbitrarily negative starting times and increasing $K$ proves the support assertion. Old directions are fixed, while (14) governs their masses. They are positive by (60) and transport.

The test $1-\sum_{i\in\mathcal O}x_i^2$ now selects exactly the block. On it $y>0$ sufficiently far back for bounded marks by (61) and the unit constraint, hence at every finite time by uniqueness. Its signed incoming amplitude is $g_{\mathcal N}$ by (61). We have $B=O(e^{2a\sigma_*})$ and $|c|=O(e^{a\sigma_*})$ at the negative end by (59). Thus Lemma 5 in the prescribed field identifies the block trajectory of each mark almost surely. On compact mark sets the integral of the log mass rate from $-L$ to a fixed time converges uniformly as $L\to\infty$ by (63) and reconstruction. Indeed on the block the bound $|p|\le C_K e^{a\sigma_*}$ also follows directly for every label in the compact set from (18), and $|f-c|\le C_K(e^{2a\sigma_*}+e^{a\sigma_*})$. The multipliers are continuous functions of the mark by the incoming contraction and continuous dependence on finite intervals. Transport the block mark measure from $-L$ to that time and test against continuous functions of compact mark support. By (60) the resulting law is $(na+\tau)$ times the Gaussian multiplied by the exponential in (15). Exhausting mark space and integrating out the later marks gives (15), since the trajectory depends only on $g_{\mathcal N}$. $\square$

*Conclusion of Proposition 10.* The compact limit has bounded mass by (9) and the exact permutations within the group. With later coordinates zero their terms vanish on the invariant subspace and their tensors in (12) contribute exactly $E_{\mathcal W\setminus\mathcal N}$ beyond the block problem with target mass $\tau$ at zero. Lemmas 14 and 15 supply all incoming hypotheses and Lemma 5 gives uniqueness. For the first group the preceding interval comparison uses only time one and (53). At every later group Lemma 12 uses only plateaus ending at or before $t_-$, and Lemma 13 uses (41) and its own moment stop. Proposition 9 now gives (41) for the next step. This completes the induction. $\square$

**Corollary 16 (dates and loss).** The assertions in (A) as $d\to\infty$ hold.

*Proof.* Between dates use Proposition 10. After the last date the monotonicity argument for (41) gives zero limiting energy for every diverging delay, even beyond the logarithmic horizon. Lemma 3 or its fixed time projection estimate and (12) then give the full pole pattern. In particular $t_0-t_{a_{\min}}\to\infty$ for $a_{\min}=\min_i a_i$.

For a line in the present group the cap mass is at most $B_j/q$. By (52) this is below $\theta a_j$ up to $t_*-L$ from $t_{\rm b}$ for sufficiently large fixed $L$. Use (55) at earlier times after one. On $[0,1]$ all retained ratios are small, so only the negligible discarded mass can enter the cap, even for large $S_0$. For the other direction, if a first attainment had unbounded positive delay on a sequence, take a diverging delay smaller than that delay and at most half the separation to the next date if present. At these times (6) gives cap mass $a_i+o(1)$ for every line of the group, since the boundaries have zero limiting mass. This contradicts failure of attainment, including simultaneous attainment. The same argument permits an infinite first time, and the closed cap mass is upper semicontinuous in time by weak continuity, so a finite first time is attained. All arguments started with arbitrary sequences under (4) and used the actual centres before passing to converging weights. A violating sequence for uniformity would have the same subsequence conclusions, proving uniformity. $\square$

## 7. Finite width and empirical training

We give the fixed rank forms of the finite training estimates. All powers below are independent of $\Delta_0$. Write $\|\cdot\|$ for the Hilbert norm on each output or parameter space, using the Frobenius norm for row arrays. Put $S_Z=\|Z\|^2$. In ReLU let $\zeta=b-b_0+\tfrac12\sum_l|z_l|z_l$. Define the joint output and target by
$$
 \mathcal A(\Theta)=(\mathcal F,2\zeta/\mu),\qquad
 \mathcal A_*=(\mathcal F_*,0),\qquad
 \mathcal L=\tfrac12\ell^2\mu^2\|\mathcal A-\mathcal A_*\|^2,      \tag{64}
$$
omitting the second slot for absolute values. This is PROOF_TWO_WEIGHTS.md, (10). The mean residual is $\ell\mu(S_Z-\Lambda)$, and $|b-b_0|\le|\zeta|+S_Z/2$. Consequently
$$
 S_Z+|b-b_0|\le C(\Lambda+\sqrt{\mathcal L}).                     \tag{65}
$$

**Lemma 17 (local convergence).** There exist $\epsilon_*,\gamma_*>0$ depending only on $k,\kappa$ such that in either model
$$
 \|\nabla\mathcal L\|\ge\gamma_*\mathcal L^{3/4}
                  \quad(\mathcal L\le\epsilon_*).                 \tag{66}
$$
The exact finite population flow is unique and global. From any physical time $s_0$ in this sublevel it converges in parameters to an exact fit and
$$
 \mathcal L(s)\le
 [\mathcal L(s_0)^{-1/2}+\gamma_*^2(s-s_0)/2]^{-2}
                       \quad(s\ge s_0),                          \tag{67}
$$
interpreted as zero at zero initial loss.

*Proof.* This is the fixed $k$ consequence of PROOF_THRESHOLD_WEIGHTS.md, (1) and the theorem proved there. Explicitly, for the even physical residual $g=\mu(\mathcal F-\mathcal F_*)$ of norm $\delta_g$ small and positive, (1) there supplies a variation of norm at most $C k^{1/4}\sqrt{\delta_g}$ approximating $g$ by the output differential within $4\delta_g/5$. Pairing with $g$ yields (66) for $L_{\rm abs}=\delta_g^2/2$. In ReLU $\mathcal L=L_{\rm abs}/4+|\zeta|^2/2$, $\nabla_b\mathcal L=\zeta$ and the odd row gradient norm is at most $\sqrt{S_Z}|\zeta|$ since $D(|z|z)=|z|(I+uu^T)$ off zero and vanishes at zero. Thus $\|\nabla L_{\rm abs}\|/4\le(1+\sqrt{S_Z})\|\nabla\mathcal L\|$. Use (65) and $\mathcal L^{3/4}\le L_{\rm abs}^{3/4}+|\zeta|$ for $|\zeta|\le1$. This is the argument of PROOF_TWO_WEIGHTS.md, Lemma 14, with $\Lambda\le k\kappa$ and the fixed factor $k^{1/4}$ retained.

Local Lipschitz continuity follows from PROOF_TWO_WEIGHTS.md, Lemma 4, (11), including the radial extensions through zero, and (65) gives global continuation by loss decrease. On the positive part of the sublevel differentiate $\mathcal L^{-1/2}$ and $-\mathcal L^{1/4}$ using $\dot{\mathcal L}=-\|\nabla\mathcal L\|^2$. Their derivatives are at least $\gamma_*^2/2$ and $\gamma_*\|\dot\Theta\|/4$ respectively. This proves (67) and finite remaining length. At zero the gradient vanishes. Completeness, continuity and full Gaussian support give parameter convergence and equality of functions. $\square$

For the comparison allow arbitrary absolutely continuous paths from the specified starts satisfying almost everywhere in physical time
$$
 \dot\Theta=-\nabla\mathcal L+\mathfrak e,\qquad
 |\mathfrak e_l|\le d^{-H_0}|z_l|,\qquad |\mathfrak e_b|\le d^{-H_0}.
                                                                    \tag{68}
$$

**Lemma 18 (deterministic time comparison).** There are $P,H_1$ depending only on $k,\kappa$ such that for $m\ge\lceil d^P\rceil$ and $H_0\ge H_1$ the physical loss at normalized time $t_0$ differs from the continuum loss by $o(1)$ on an event of probability $1-o(1)$ common to all paths (68) and both models. For fixed $d,S_0$ and each fixed finite time, exact finite losses converge in probability to the continuum loss as $m\to\infty$.

*Proof.* In PROOF_TWO_WEIGHTS.md, Lemma 15, (35) to (38), the teacher enters through the zero odd continuum residual, the field bound $C(S+\Lambda)$ and its time integral, the target bound $\|\mathcal F_*\|_2\le\Lambda/\mu$ and (65), all available here for fixed $k$. We detail a comparison using the first moment of the output error. Let $\overline{\mathcal A}$ denote the continuum output and $\mathcal R_{\rm c}=\overline{\mathcal A}-\mathcal A_*$. Take the reference array $Y$ including its coefficient when present, with the actual initial values and equation
$$
 Y'=-D\mathcal A(Y)^*\mathcal R_{\rm c}. \tag{69}
$$
The coefficient stays at $b_0$. The directions $\omega_l=y_l/|y_l|$ are independent uniform directions, independent of the factors $\xi_l=m|y_l|^2/S_0\sim\chi_d^2/d$. The test row gradient at fixed residual is homogeneous of degree one. Hence each reference row follows the corresponding continuum direction with mass $\xi_l r(t,\omega_l)/m$, split equally between the two opposite directions for a ReLU pair. Thus the independent contributions counted by draws are unbiased in sum, and the odd output is zero.

By (8), (9) choose $C_4=C_4(k,\kappa)$ so for large $d$
$$
 \sup_{0\le t\le t_0,\,\omega}r(t,\omega)\le d^{C_4},
 \qquad \int_0^{t_0}(1+\Lambda+S)\le C_4\log d .                 \tag{70}
$$
Fixed factors $c_1,c_2$ in (4) are absorbed by increasing the dimension threshold. Put $e(t)=\|\mathcal A(Y)-\overline{\mathcal A}\|$ and write $S_Y$ for the row mass of $Y$. By $\mathbb E\xi_l=1$, $\mathbb E\xi_l^2\le3$ and $\|\psi_u\|_2=1/\mu$, summing variances as in PROOF_TWO_WEIGHTS.md, (35), gives
$$
 \mathbb E e(t)^2\le 3d^{2C_4}/(m\mu^2),\qquad
 \mathbb E\left[e(t_0)+\int_0^{t_0}e\right]
       \le C(1+t_0)d^{C_4}/\sqrt m .                             \tag{71}
$$
The mean test gives $S_Y\le S+e$. On $\sum_l\xi_l/m\le2$, of failure probability at most $2/(dm)$ by the variance, we also have $\sup S_Y\le2d^{C_4}$ and $S_Z(0)\le2S_0$.

Write $J_0=\|\Theta-Y\|$ including the coefficient. By PROOF.md, (16), $\|D\mathcal A(\Theta)\|\le C(1+\sqrt{S_Z})$. Indeed the even row derivative on $v$ is $|z|\operatorname{sign}(z^TX)X^T(I+uu^T)v/\mu$ and the odd derivative is bounded as in Lemma 17. Segment integration gives output difference at most $C(1+\sqrt{S_Y}+J_0)J_0$. The field with residual fixed to $\mathcal R_{\rm c}$ is Lipschitz with constant $C(S+\Lambda)$ by (10) and the radial extension of degree one, summed in squares over rows. The remaining force has norm bounded by
$$
 C(1+\sqrt{S_Y}+J_0)\big[e+C(1+\sqrt{S_Y}+J_0)J_0\big]. \tag{72}
$$
The normalized error in (68) has norm at most $C d^{-H_0}(1+\sqrt{S_Y}+J_0)$. Therefore until $J_0=1$, using an upper derivative at zero,
$$
 J_0'\le C(1+\Lambda+S+S_Y)J_0+
                     C(1+\sqrt{S_Y})(e+d^{-H_0}).              \tag{73}
$$
In the exponential use $\int S_Y\le\int S+\int e$. In the forcing use the separate supremum estimate for $S_Y$. Thus on the preceding event with $\int e\le1$, Gronwall’s inequality gives up to the stop
$$
 \sup J_0\le d^{C_5}\left(\int_0^{t_0}e+t_0 d^{-H_0}\right)       \tag{74}
$$
for $C_5=C_5(k,\kappa)$. This comparison does not impose any pairing on the perturbed path.

By Markov’s inequality in (71), $e(t_0)+\int e\le d^{C_4+2-P/2}$ with probability tending to one. Choose
$$
 \min(P/2,H_1)> C_5+3C_4/2+6 .                                  \tag{75}
$$
Then (74) excludes the stop and gives $J_0=o(d^{-C_4/2})$. The endpoint output error is at most $e(t_0)+C(1+\sqrt{S_Y}+J_0)J_0=o(1)$. The continuum residual is bounded at $t_0$ by (9). This proves the loss comparison, simultaneously since the events use only the draws. At fixed data and on a fixed finite interval all deterministic bounds in (70) are finite. The variance bound tends to zero as $m\to\infty$ and the exact equation has no error term, so the same stopped argument proves the fixed data assertion. $\square$

By Corollary 16 and Lemma 18 both exact finite population losses are below $\epsilon_*/2$ at the indicated times with probability tending to one. Lemma 17 proves (B). For each sufficiently large fixed $d$ the continuum loss is strictly below $\epsilon_*$ at $t_0$. Apply the fixed data comparison at this and any fixed later time. Convergence in probability holds jointly, so (67) passes to the two deterministic limits by continuity, including at zero. Letting the later time tend to infinity proves the remaining assertion of (A).

**Lemma 19 (accuracy with errors).** For fixed $A>0$ choose
$$
 T>2+3A/2,\qquad H_0\ge H_1,\qquad
 2H_0>T+5,\qquad H_0>2+3A/4 .                                   \tag{76}
$$
On the event of Lemma 18, all paths (68) on $[0,d^T]$ have $\mathcal L\le d^{-A}$ throughout $[d^T-1,d^T]$ for large $d$.

*Proof.* Apply the argument of PROOF_TWO_WEIGHTS.md, Lemma 17, using (36) and (39) there. Use (66) in place of (32) there and use Corollary 16 above at the deterministic time (5) together with Lemma 18 for entry, including the initial mass event in its proof. Indeed
$$
 \dot{\mathcal L}\le-\tfrac12\|\nabla\mathcal L\|^2+
                       \tfrac12d^{-2H_0}(S_Z+1).                \tag{77}
$$
Initially $S_Z\le2S_0$ and $\mathcal L(0)\le C(S_0+\Lambda)^2$ by (64). Up to first contact with $\mathcal L(0)+1$, (65) gives $S_Z+|b-b_0|=O(d)$. The possible increase $O(d^{T+1-2H_0})$ excludes contact, so this bound holds throughout, also on paths defined only up to any earlier stopping time. At $s=t_0/(\ell^2\mu^2)$ loss is at most $\epsilon_*/2$ by Lemma 18 and Corollary 16. For $a_0=d^{-A}/2$ and $a_0\le\mathcal L\le\epsilon_*$, (66) and (76) give the following bounds almost everywhere, using $\dot{\mathcal L}=-\|\nabla\mathcal L\|^2+\langle\nabla\mathcal L,\mathfrak e\rangle$ directly.
$$
 \|\mathfrak e\|\le d^{-H_0}\sqrt{S_Z+1}\le\gamma_*a_0^{3/4}/2,
 \qquad \dot{\mathcal L}\le-\gamma_*^2 a_0^{3/2}/2 . \tag{78}
$$
Integration prevents exit above the sublevel and forces contact with $a_0$ from above within $O(a_0^{-3/2})$ additional time. Any excursion above $a_0$ from below contradicts the same inequality integrated from its left endpoint. This covers the last unit by (76). $\square$

**Lemma 20 (empirical approximation).** For sufficiently large $C_{\rm s}=C_{\rm s}(k,\kappa,A)$ the empirical flows and the linear interpolants of all descents in (C) satisfy (68) up to $d^T$ on a common event of probability $1-o(1)$. Both empirical inclusions have global solutions.

*Proof.* PROOF_TWO_WEIGHTS.md, Lemma 18, applies unchanged. Its finite cell description of the incident gradients, compact convex slope sets, local existence by Euler polygons and chain rule $\dot{\mathcal L}_N=-\|\dot\Theta\|^2$ use no teacher rank restriction. In particular the smaller gradient set is contained in $\mathcal G_N$, and the length through time $s$ is at most $\sqrt{s\mathcal L_N(0)}$, giving continuation.

Apply PROOF_TWO_WEIGHTS.md, Lemma 19, (40) to (42), with region $S_Z+|b-b_0|\le d^4$ and tolerance exponent $H_0+2$. Its uniform estimate for products of a feature, a linear form and a slope ranges over all unit vectors and all choices at kinks. The only teacher dependence in passing to gradients is the sum of absolute feature coefficients in the residual, at most $S_Z+2\Lambda+|b-b_0|$ by (1). Thus the same proof with $\Lambda\le k\kappa$ gives, for any $K_1>H_0+10$ and $C_{\rm s}\ge2K_1+16$, with probability $1-o(1)$ simultaneously on all indicated prefixes and both models,
$$
 |(g_N-\nabla\mathcal L)_l|\le d^{-H_0-2}|z_l|,\qquad
 |(g_N-\nabla\mathcal L)_b|\le d^{-H_0-2}
                       \qquad(g_N\in\mathcal G_N).              \tag{79}
$$
The coefficient bounds use only $b-b_0$ and $|b_0-b_*|\le\Lambda/2$. There is no union over rows or parameter choices.

Likewise PROOF_TWO_WEIGHTS.md, Lemma 20, (43), uses the teacher only in the pointwise residual bound $(S_Z+2\Lambda+|b-b_0|)|X|$. The difference of two residuals cancels the teacher, and the angular disagreement estimate for a row uses only Gaussian invariance. Thus there is a polynomial $Q_2$ independent of width such that for two parameters in the region at distance $D_2$, with gradients $g,\widetilde g$ of the population loss,
$$
\begin{aligned}
 |g_l|&\le Q_2|z_l|,\qquad |g_b|\le Q_2,\\
 |g_l-\widetilde g_l|&\le Q_2(|z_l-\widetilde z_l|+|\widetilde z_l|D_2),
 \qquad |g_b-\widetilde g_b|\le Q_2 D_2 .
\end{aligned}                                                       \tag{80}
$$
Thus the sampling and population gradient estimates (40) and (43) of PROOF_TWO_WEIGHTS.md hold for every fixed $k$ with constants allowed to depend on $k$.

For the given population data intersect the event of Lemma 18 on the independent starting draws with the single event (79) on the observation sequence, which is independent of the start and covers both models, every indicated prefix and all admissible slope choices. Up to first exit from the region the flow satisfies (68) by (79). The $O(d)$ bound from (77) excludes exit by continuity. At a descent grid point in the region, (79), (80) and $S_Z\le d^4$ bound total speed, row speed divided by nonzero starting row length and $Q_2$ by $d^{p_0}$ for some fixed $p_0$. Zero rows have zero step. With $C_{\rm s}>2p_0+H_0+4$, segment displacement is at most $h_{\rm step}d^{p_0}$ and row displacement at most this times starting length. Row lengths stay within a factor two of starting lengths. Up to first exit, (80) bounds the row gradient change by $2h_{\rm step}d^{2p_0}$ times starting length, and the coefficient change in gradient by $h_{\rm step}d^{2p_0}$. Combining with (79) gives (68) since
$$
 2d^{-H_0-2}+4h_{\rm step}d^{2p_0}\le d^{-H_0}. \tag{81}
$$
Again (77) excludes exit. Interpolate through the first grid point at or beyond $d^T$ and restrict the interpolant to $[0,d^T]$. $\square$

Lemma 19 applies simultaneously to all these paths. The time corresponding to the index in (C) lies in the last unit since $0\le d^T-d^{-C_{\rm s}}\lfloor d^{C_{\rm s}+T}\rfloor<d^{-C_{\rm s}}\le1$. This proves (C) and Theorem 1.

## 8. Order of constants

Fix $k,\kappa$ and the bounds in (4). The mass and field estimates on the logarithmic horizon give the powers in (70), (74) using only $k,\kappa$. Choose the local constants in Lemma 17 and $P,H_1$ in (75) before any choice of accuracy or use of a dimension threshold depending on the gap.

For each transition use the preceding windows first. Choose $c_0$ in (44), then the small growth coefficient and strip width in Lemma 12. Choose the moment threshold and energy tolerance jointly, then the delay in (41), and finally $L_0$ in Lemma 13. Extract the dimension limit on compact shifted intervals before taking either end of the window. For the incoming law take the negative time limit at fixed mark cutoff before exhausting the marks. In a limiting group choose the incoming cutoff and uniqueness exponent as in Lemma 5. Under the positive energy hypothesis fix the mixed band, late time origin and $\rho$ before the occupation estimates. In (32) take the time limit before shrinking the cost interval and the exponent of the radius of the label ball. In (39) choose $\lambda_1,\lambda_2$ after extracting the limiting cost. No rate from this contradiction enters the width power. Fix cap thresholds before choosing the offsets in Corollary 16.

For finite samples fix $A$, choose $T,H_0$ by (76), then $K_1,p_0$ from the sampling and velocity bounds and finally $C_{\rm s}$ in Lemma 20. Take $d$ sufficiently large for all the fixed data, including the prescribed gap.
