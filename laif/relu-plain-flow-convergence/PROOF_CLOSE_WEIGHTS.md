# Learning orthogonal lines when the weight gaps can close

## Overview

A teacher coordinate starts at scale $d^{-1/2}$ and grows initially at a rate given by its weight. Lines whose predicted arrival times stay a bounded distance apart enter one limiting flow. Their time differences become factors multiplying independent Gaussian coordinates. We control the mass carried by these coordinates through all earlier arrivals, even when the intervening times diverge arbitrarily slowly.

Equal factors give a symmetric flow. A positive lower bound on the final energy of any unsuccessful flow extends this conclusion to a small positive spread of arrival times. We then separate groups by a fixed gap. If no such gap worked, a sequence of unsuccessful flows would split in the limit into successful ones. We implement this argument by realizing the flows in increasing dimensions. Finally, comparison at one deterministic time transfers small loss to finite training.

## 1. Setting and conclusions

Let $k\ge1$ be an integer. Let $e_1,\ldots,e_k$ be orthonormal in $\mathbb R^d$, let $X$ have the standard Gaussian law there and put $\Lambda=\sum_i a_i$ for positive weights $a_i$. Write $|\cdot|$ for Euclidean length or absolute value and $\|\cdot\|$ for the norm of the indicated Hilbert space. Use the Euclidean metric on the parameters $\Theta$, summing squared lengths over the rows $z_l$ of $Z$. With $v_+=\max(v,0)$ for a scalar $v$, the student and teacher are
$$
\begin{array}{c|c|c}
 & f_\Theta(X)& f_*(X)\\ \hline
 |x|&\sum_l |z_l|\,|z_l^TX|&\sum_i a_i|e_i^TX|\\
 \mathrm{ReLU}&\mathbf b^TX+\sum_l |z_l|(z_l^TX)_+
 &\mathbf b_*^TX+\sum_i a_i(e_i^TX)_+
\end{array} \tag{1}
$$
where $\mathbf b_*$ is arbitrary. Train all parameters. Start the linear coefficient at $\mathbf b_0=\mathbf b_*+\tfrac12\sum_i a_i e_i$ and omit it in the absolute value model. Draw independent $Y_l\sim N(0,S_0 I_d/(md))$, $1\le l\le m$. Start with the $m$ rows $Y_l$ for absolute values and the $2m$ rows $\pm Y_l/\sqrt2$ for ReLU. There are no subsequent constraints. In the uniform continuum replace sums by integrals over uniform spherical probability with the corresponding $L^2$ metric and start at $\sqrt{S_0}\,\omega$ for label $\omega$.

For an independent sequence of copies $X_j$ labelled by $f_*$, define
$$
 \mathcal L=\tfrac12\mathbb E(f_\Theta-f_*)^2,\qquad
 \mathcal L_N=\tfrac1{2N}\sum_{j=1}^N(f_\Theta(X_j)-f_*(X_j))^2 .
 \tag{2}
$$
Population flow is $\dot\Theta=-\nabla\mathcal L$ in physical time $s$. In empirical flow take any absolutely continuous solution of $\dot\Theta\in-\mathcal G_N(\Theta)$ almost everywhere. Here $\mathcal G_N$ consists of the formal gradients of (2) with independent choices of slope at each kink for each row and observation, in $[-1,1]$ for absolute values and $[0,1]$ for ReLU. The differential at a zero row is zero. We also use the smaller inclusion with the closed convex hull of limits of ordinary gradients at nearby differentiability points. Full batch descent subtracts the step size times any element of $\mathcal G_N$ at the current iterate.

Write $\mu=\sqrt{2/\pi}$ and let $\ell=1$ for absolute values and $\ell=1/2$ for ReLU. Use primes for differentiation in normalized time, including translations of that time. For a weight bound $\kappa\ge1$ define
$$
 t=\ell^2\mu^2s,\qquad t_i=\frac{\log d}{2a_i},\qquad
 t_0=(\kappa+1)\log d,\qquad \alpha=\pi/2,\qquad\beta=\alpha-1
 \tag{3}
$$
with natural logarithms. For a nonzero row put $r=|z|^2$, $u=z/|z|$. The direction measure $M$ sums or integrates $r\delta_u$ and has mass $S$. Write $u_i=e_i^Tu$, $x=(u_i)_{i\le k}$, $y=\sqrt{1-|x|^2}$ and $p=x/y$ for $y>0$. Denote the projection to $x$ by $M_{\rm proj}$, identifying the ball with its lift $(x,y)$ to the unit hemisphere. Write $\pi_i=(\delta_{e_i}+\delta_{-e_i})/2$ also in teacher coordinates. With Gaussian $L^2$ norm set
$$
 \psi_u=|u^TX|/\mu,\qquad \mathcal F=\int\psi_u\,dM,\qquad
 \mathcal F_*=\sum_i a_i\psi_{e_i},\qquad
 E=\tfrac12\|\mathcal F-\mathcal F_*\|_2^2 .
 \tag{4}
$$

**Theorem 1.** Consider orthonormal teachers and either of the activations $|x|$ and ReLU in (1). For each fixed integer $k\ge1$ and $\kappa\ge1$ there exist $0<\rho<G<\infty$ and $0<P<\infty$ depending only on $k,\kappa$ with the following property. Fix $c_1,c_2>0$. Allow deterministic data depending on $d$ with
$$
 1/\kappa\le a_i\le\kappa,\qquad c_1/d\le S_0\le c_2d .
 \tag{5}
$$
Order the lines by increasing date $t_i$. Split at every adjacent gap strictly greater than $G$. Each resulting part must have at most two members or have last date minus first date at most $\rho$.

1. **Population flow.** For every $m\ge\lceil d^P\rceil$ the loss at normalized time $t_0$ is $o(1)$ in probability. With probability $1-o(1)$ the parameters converge to an exact fit. In the uniform continuum the loss at $t_0$ is $o(1)$ and for each sufficiently large $d$ it tends to zero as time tends to infinity.
2. **Finite samples and full batch descent.** Take $m=\lceil d^P\rceil$. For fixed $A>0$ there are $T,C_{\rm s}>0$ depending only on $k,\kappa,A$ such that with joint probability $1-o(1)$, simultaneously for both models and every prefix $N\ge\lceil d^{C_{\rm s}}\rceil$, all empirical flows have **population loss** at most $d^{-A}$ at physical time $d^T$. Both inclusions admit global solutions. Every full batch descent with step $d^{-C_{\rm s}}$ has this accuracy at index $\lfloor d^{C_{\rm s}+T}\rfloor$.
3. **Learning times.** In the uniform continuum, for fixed $1/2<q<1$ and $0<\theta<1$, the first normalized time with $M\{u_i^2\ge q\}\ge\theta a_i$ is $t_i+O(1)$. The same estimate holds for first simultaneous attainment within an exact tie. For a cut after a distinct date let $I$ contain all lines through that date. At times with diverging delay after it and diverging time remaining to the next distinct date, requiring only the delay for the last date,
$$
 M_{\rm proj}=\sum_{i\in I}a_i\pi_i+\sum_{j\notin I}a_j\delta_0+o(1),
 \qquad E=\frac{\beta}{2}\sum_{j\notin I}a_j^2+o(1).
 \tag{6}
$$
The measure error is weak.

The asymptotics are uniform over the indicated deterministic data and population widths. Events may depend on the data. Dimension thresholds may depend on $c_1,c_2$, and the time offsets may also depend on $q,\theta$. The empirical conclusions concern the specified finite times.

**Corollary 2.** For $k=1,2$ no further condition on (5) is needed. For $k\ge3$ every list excluded by the date condition has a part of at least three lines with spread greater than $\rho$ and adjacent gaps at most $G$. All weights in this part lie within $2\kappa^2(k-1)G/\log d$ of one another.

**Proof.** The split gives exactly these alternatives, and
$$
 |a_i-a_j|=2a_i a_j|t_i-t_j|/\log d .
 \tag{7}
$$
Sum the at most $k-1$ adjacent gaps in the part. $\square$

## 2. Population equations and limiting blocks

Throughout, $C$ denotes a positive upper bound which can increase. A subscript on a generic bound records allowed dependence, in particular $C_{\rm cap}(n)$ depends only on $n$. In subsequence estimates it may depend on the extracted data unless specified otherwise. Write $\mathrm{Id}$ for the identity operator when the space is implicit. We use spherical derivatives $\nabla_{\!s}$ and $\nabla_{\!s}^2$. Set
$$
 J(z)=\sqrt{1-z^2}+z\arcsin z-1,\qquad U(z)=\arcsin(z)/z,\quad U(0)=1,
 \qquad c=S-\Lambda .
 \tag{8}
$$

**Lemma 3 (field and projection).** The continuum is global and unique. It preserves reflections in teacher coordinates and orthogonal symmetries of their complement. On this flow and on the exact finite population flows from the stated starts, $\mathcal L=\ell^2\mu^2 E$. The field and evolution are
$$
\begin{aligned}
 h(u)&=c+\int J(u\cdot v)dM(v)-\sum_i a_i J(u_i),\\
 u'&=-\nabla_{\!s} h,\qquad (\log r)'=-4h,\qquad S'=-4\int h\,dM,\\
 2E&=\int h\,dM-\sum_i a_i h(e_i),\qquad
 -E'=\int(4h^2+|\nabla_{\!s}h|^2)dM .
\end{aligned}\tag{9}
$$
In the continuum
$$
 \min(S_0,\Lambda/\alpha)\le S,\quad
 \int_0^t S\le(\Lambda+\beta\kappa)t+\tfrac14\log(S_0/S(t)),
 \qquad \sup_{t\ge1} S\le C(k,\kappa).
 \tag{10}
$$
Along sequences with $d\to\infty$, fixed $k$, converging weights and bounded masses on compact translated intervals, the lifted continuum measures have subsequential limits there. One can retain fixed label marks whose weighted laws are tight there. The limits obey (9) on the lift using teacher coordinates alone in every dot product in $J$. Their energy is
$$
 2E=c^2+\sum_{j\ge1}\eta_j
 \left\|\int x^{\otimes 2j}dM-\sum_i a_i e_i^{\otimes 2j}\right\|^2,
 \qquad J(z)=\sum_{j\ge1}\eta_j z^{2j}.
 \tag{11}
$$
Here and below $M$ in a projected problem denotes the lifted measure and tensor norms are Euclidean. A target mass $b\ge0$ at zero projection adds $b$ to $\Lambda$ and $-bc$ to the pairing in (9), with no tensor term.

**Proof.** These are `PROOF_FIXED_WEIGHTS.md` Lemmas 2 and 3, equations (8) to (12). We detail the uniformity used here. The kernel of the features in (4) is $1+J$. The odd residual in ReLU vanishes at the paired start and stays zero by oddness of the even row gradient and uniqueness. The radial bounds follow from $4S(\Lambda-\alpha S)\le S'\le4S(\Lambda+\beta\kappa-S)$. The series has positive coefficients with $\eta_1=1/2$, $\eta_2=1/24$, $\sum\eta_j=\beta$, $\sum 2j\eta_j=\alpha$. In particular $J(z)\le\beta z^2$ and $0\le U(z)-1\le\beta z^2$.

For $z=u\cdot v$ and $v^\perp=v-zu$ the spherical Hessian of $J(u\cdot v)$ is
$$
 \frac{v^\perp(v^\perp)^T}{|v^\perp|}-z\arcsin(z)I_{\rm tan},
 \tag{12}
$$
with zero quotient at the poles. The quotient is Lipschitz by its bounded derivative off zero, and $\arcsin z$ is $\alpha$ minus spherical distance. Thus the kernel through two spherical derivatives is jointly Lipschitz, using parallel transport in the test variable. The integral term in $h$ has $C^2$ norm at most $C N_2$, where $N_2=\|\int vv^T dM\|_{\rm op}$. For the gradient use $|\arcsin z|\le\alpha|z|$ and the Cauchy-Schwarz inequality. In (12) the quotient on a unit tangent costs at most twice its source second moment for $|z|\le1/2$, and elsewhere has norm at most one on mass at most $4N_2$.

The complement has second moment at most $S/(d-k)$ on any unit vector there. Omitting its dot product costs at most $\alpha S/\sqrt{d-k}$ in potential and $CS(d-k)^{-1/4}$ in gradient by the square root modulus of arcsine and reflection. The complement direction stays fixed. The projected kernel has the same regularity by placing the extra coordinates of test and source on orthogonal axes. Bounded speeds and log mass rates give compactness against bounded Lipschitz tests, using tightness for marks. Finite spatial nets give uniform convergence of the fields and gradients, hence convergence of transport and multipliers on compact intervals by the Lipschitz bounds. Transport is invertible there and multipliers are positive. Expanding the kernel gives (11), also at individual times with bounded masses. None of these bounds uses weight separation. Zero energy in (11) forces $\int x_i^2(1-x_i^2)dM=0$ by the second and fourth moments. These and total mass determine the pole masses and the mass at zero, with equal splitting at opposite poles under reflections. $\square$


**Definition 4 (incoming block).** In the projected equations take old lines $\mathcal O$ with weights $a_l\ge a>0$ and positive masses $m_l\pi_l$, $n\ge1$ new lines of weight $a$, and reserve $b\ge0$ at zero. Put $M_0=na+b$. On the ball of the new coordinates let $\nu$ be the remaining student measure, invariant under individual coordinate reflections, of mass $R$. Thus $S=\sum_{\mathcal O}m_l+R$ and $\Lambda=\sum_{\mathcal O}a_l+M_0$. Index the new coordinates locally by $1,\ldots,n$. Set
$$
\begin{aligned}
 f(x)&=a\sum_i J(x_i)-\int J(x\cdot v)d\nu(v),\qquad h=c-f,\\
 B_i&=\int v_i^2d\nu,\qquad F_i=a-B_i,\qquad D_i=f(e_i).
\end{aligned}\tag{13}
$$
With mass $w$ per new label, the equations are
$$
 x'=(\mathrm{Id}-xx^T)\nabla f,\quad y'=-y\,x\cdot\nabla f,\quad
 p'=\nabla f/y,\quad (\log w)'=4(f-c),\quad
 (\log m_l)'=-4[c+\beta(m_l-a_l)] .
 \tag{14}
$$
An incoming block is a solution for all real times with bounded mass, tending at $-\infty$ to $\sum_{\mathcal O}a_l\pi_l+M_0\delta_0$, with $|c|+\max_i B_i=O(e^{\gamma t})$ there for some $\gamma>0$. For standard independent Gaussian labels $g_i$ and factors $0<\lambda_i\le1$, $\max_i\lambda_i=1$, take measurable labelled paths, identified up to a single null set of labels. On a common set of full Gaussian probability require differentiable paths with $y,w>0$ satisfying (14) at every finite time and impose
$$
 e^{-at}p_i(t,g)\longrightarrow\lambda_i g_i\quad(t\to-\infty),\quad
 w(t,g)=M_0\exp\left(4\int_{-\infty}^t(f(x(v,g))-c(v))\,dv\right),
 \quad \nu_t=x(t,\cdot)_\#(w(t,\cdot)d\mathbb P).
 \tag{15}
$$
The fields in time integrals are evaluated at the integration time. Call a block successful if $E_\infty=\lim_{t\to\infty}E(t)=0$, with energy (11). By `PROOF_CLOSE_PAIR.md` Theorem 1 every such block with $n=1,2$ is successful.

**Lemma 5 (uniqueness).** For a prescribed block field the incoming vector determines a unique trajectory. Every neighbourhood of zero has positive mass at each finite time. The entire block is unique for given data. Equal factors imply permutation symmetry of the new coordinates.

**Proof.** We give the extension of `PROOF_FIXED_WEIGHTS.md` Lemmas 4 and 5, equations (16) to (22). Sign averaging in $\partial_i\int J(x\cdot v)d\nu$ and division by $x_i$ leave nonnegative terms in the arcsine series, with first term $B_i$. The expansion is absolutely convergent since $\sum_j |x_jv_j|\le1$. Hence
$$
 (\log|p_i|)'\le F_i+\beta a x_i^2\quad(p_i\ne0),\qquad F_i\le D_i/\beta ,
 \tag{16}
$$
where the second inequality uses $J(v_i)\le\beta v_i^2$. No equality of the $B_i$ is needed.

Near zero the equation for $p$ has linear part $(a\mathrm{Id}-\operatorname{diag}(B_i))p$ and the remaining derivative is $O(|p|^2)$ by the series. In the equation for $e^{-at}p$ on the ball of radius $2(1+|g|)$ the Lipschitz bound is $C(\max_i B_i+(1+|g|)^2e^{2at})$. Up to
$$
 t_g=-C_{\rm in}-a^{-1}\log(1+|g|)
 \tag{17}
$$
its integral from the past is less than $1/4$ for large $C_{\rm in}$. The integral map with constant vector $(\lambda_i g_i)_i$ preserves this supremum ball and contracts it. Any trajectory with that limit agrees sufficiently far back, hence everywhere. We obtain $|p|\le2|g|e^{at}$ up to (17) and continuous dependence on bounded labels by a common cutoff. The spherical velocity is Lipschitz and each component vanishes on its coordinate face, including $y=0$. Thus nonzero components retain sign and log ratio rates are bounded. The remaining interval through any fixed time has length at most $C+C\log(1+|g|)$ when nonempty. Consequently $w,w^{-1},y^{-1}$ and $e^{-at}|x|$ are bounded through that time by a polynomial $P_g$ in $1+|g|$, allowed to increase. Here we used $|f|\le C|x|^2$ before the cutoff and bounded log mass rate afterwards. The zero label stays zero, proving the mass assertion by continuity.

For two solutions use tildes for the second and $\delta$ for differences. Write $X_g^{\rm lift}=(x,y)$ along a trajectory. Take $0<\zeta<\min(a,\gamma,\widetilde\gamma)$ and put
$$
 \mathcal D_t=\sup_{v\le t}e^{-\zeta v}
 \left(\sum_{\mathcal O}|\delta m_l|+
 \mathbb E[|\delta w|+(w+\widetilde w)|\delta X_g^{\rm lift}|]\right)(v).
 \tag{18}
$$
This is finite. Indeed (15) gives $|w-M_0|\le P_g(e^{\gamma v}+e^{2av})$ for negative $v$, and $m_l-a_l=O(e^{\gamma v})$ by solving its linear equation with damping $4\beta m_l$ from the bounded past.

For $v\le t$ sufficiently negative the field difference at the same point in spherical $C^2$ is at most $C\mathcal D_t e^{\zeta v}$ by (12). The difference of the two functions $f$ and its gradient vanish at zero. Thus in the rescaled ratio equation through a common (17) the forcing difference is at most $C(1+|g|)\mathcal D_t e^{\zeta v}$. Integrating by the contraction estimate and converting back gives
$$
 |\delta X_g^{\rm lift}(v)|\le P_g\mathcal D_t e^{(a+\zeta)v},
 \qquad |\delta(f(x(v,g)))|\le P_g\mathcal D_t e^{(2a+\zeta)v}.
 \tag{19}
$$
Beyond the cutoff the velocity difference costs $C(|\delta X_g^{\rm lift}|+\mathcal D_t e^{\zeta v})$, and both the exponential amplification and $e^{-av}$ cost only polynomials there. For the second estimate use the quadratic vanishing of the same point difference and the gradient bound $C|x|$.

First $|\delta c|\le\mathcal D_t e^{\zeta v}$ in (15) gives $|\delta w|\le P_g\mathcal D_t e^{\zeta v}$ by multiplying the log difference by the larger weight. Hence $|\delta\mathbb E(wf)|\le C\mathcal D_t e^{(2a+\zeta)v}$. Since $R'=-4Rc+4\mathbb E(wf)$, the vector of old mass differences and $\delta R$ has forcing of this last order and coefficient matrix
$$
 -4D_0\big(\mathbf1\mathbf1^T+\operatorname{diag}(\beta,\ldots,\beta,0)\big)+o(1),
 \qquad D_0=\operatorname{diag}((a_l)_{l\in\mathcal O},M_0).
 \tag{20}
$$
The bracket controls the old components and the sum, so it is positive definite. Differentiating the squared norm from $D_0^{-1}$ gives exponential contraction sufficiently far back. Integration from the bounded past improves the mass differences and $|\delta c|$ to $O(\mathcal D_t e^{(2a+\zeta)v})$. Substitution in (15) improves $|\delta w|$ to that order times $P_g$. Gaussian moments in (18) now give $\mathcal D_t\le C e^{at}\mathcal D_t$, hence equality of the solutions far back. On finite intervals the quantity in parentheses in (18) has upper derivative at most a constant times itself by (12), (14) and bounded integrated weights. This proves uniqueness. Relabelling equal factors proves the symmetry. $\square$

**Lemma 6 (stationary limits and equal factors).** At every weak limit at $+\infty$ the field and its spherical gradient vanish on the support. All old lines survive and
$$
 m_l=a_l-c/\beta,\qquad R=M_0+L_{\rm old}c,\qquad
 L_{\rm old}=1+|\mathcal O|/\beta,\qquad
 2E_\infty=a\sum_i D_i-M_0c .
 \tag{21}
$$
Every block with equal incoming factors is successful.

**Proof.** Dissipation in (9) is integrable and uniformly continuous by bounded speeds, bounded log mass rates and compactness of the lift. It tends to zero, giving stationarity by continuity. If the limiting block measure is nonempty then at a support point $c=f\le\beta a|x|^2\le\beta a$. Equality would require a pole by strictness of $J(z)<\beta z^2$ for $0<|z|<1$ and zero student interaction there, impossible by positivity near that support point. With empty block, writing $\mathcal V$ for the surviving old indices, stationarity gives
$$
 (1+|\mathcal V|/\beta)c=-M_0-\sum_{\mathcal O\setminus\mathcal V}a_l<0 .
 \tag{22}
$$
Compactness therefore gives $\limsup c<\beta a$. Even when $a_l=a$, its log mass rate is eventually uniformly positive below a sufficiently small positive mass. It reaches that level if below and cannot cross down. Summation and (9), including $-bc$, give (21).

If the factors coincide, their maximum forces them all to be one. We apply the proof of `PROOF_FIXED_WEIGHTS.md` Proposition 9 with reserve $b$. We specify why its old weight hypothesis can be relaxed. Lemma 5 gives the required permutation symmetry and (15) is exactly `PROOF_FIXED_WEIGHTS.md` (15). In `PROOF_FIXED_WEIGHTS.md` Lemma 6 the strict comparison of weights is used to get survival. The argument above gives survival and `PROOF_FIXED_WEIGHTS.md` (23) by (21), since all $D_i$ coincide. The isolation and invariant neighbourhood arguments of that lemma involve only the block field, `PROOF_FIXED_WEIGHTS.md` (23), compact connected limiting set and positive mass in the indicated neighbourhoods. The latter follows from `PROOF_FIXED_WEIGHTS.md` Lemma 5, equation (19), since the axis rate and the prescribed field argument there use only (13) to (15) and integrability of $B_i$ at the negative end. Thus positive limiting energy gives $b>0$ and the interior mass bound of `PROOF_FIXED_WEIGHTS.md` Lemma 6. The next two lemmas there use only the new trajectories, that bound, the Gaussian law and `PROOF_FIXED_WEIGHTS.md` (23) at limits. The first inequality in `PROOF_FIXED_WEIGHTS.md` (30) follows from the uniform strict gap in `PROOF_FIXED_WEIGHTS.md` (17) on using the interior mass bound. For the second relation, (21) gives $M_0(D_1-c)=2E_\infty+bD_1+o(1)$ along the trajectory since the identity holds at every limit. The integrated error is $o(T)$ uniformly over prefixes of $[0,T]$. For precision, in the notation of `PROOF_FIXED_WEIGHTS.md` (29) to (33), the running maximum divided by the time horizon stays bounded. Along a subsequence where this quotient tends to zero, `PROOF_FIXED_WEIGHTS.md` (30) and (32) give an upper time average of $D_1$ at most $-2E_\infty/b$. If the quotient tends to a positive limit, `PROOF_FIXED_WEIGHTS.md` (33) gives the contact time used in `PROOF_FIXED_WEIGHTS.md` (39). The two negative terms there sum to at most minus the horizon times $\min(b\epsilon_1,2E_\infty)$, where $\epsilon_1>0$ is the strict gap in `PROOF_FIXED_WEIGHTS.md` (30). The remaining linear error can be made smaller than half this amount by taking the lower label parameter in `PROOF_FIXED_WEIGHTS.md` (33) sufficiently close to the positive limit. This proves a strictly negative upper time average of $D_1$ in all cases.

By (16) and (21) the integrals of $F_1$ and $c$ from zero are therefore bounded above by $C-\epsilon t$ for some $\epsilon>0$. Until $\beta a\int_0^t |p|^2=1$, (16) gives $|p(t)|\le |p(0)|e^{C+1-\epsilon t}$. A small fixed starting ball prevents contact forever. It has positive mass and bounded $\int_0^\infty|f|$ along its trajectories, contradicting bounded mass by (15). $\square$

## 3. A lower bound on the energy of failure

We first give the estimate needed when the new ball is considered on its own. The scalar term in its target can have either sign.

**Lemma 7 (constant term).** In any finite dimension with $n$ orthonormal axes, put $\phi(v)=|v^TX|$, $G_Z=\sum_l |z_l|\phi(z_l)$, $G_*=\sum_{i=1}^n\phi(e_i)$, and $S_Z=\sum_l|z_l|^2$. Suppose the direction measure is invariant under the coordinate reflections in an orthonormal basis extending the axes. For $b'\in\mathbb R$ let
$$
 g_{\rm res}=G_Z-G_*-\mu b',\qquad \delta_{\rm res}=\|g_{\rm res}\|_2,\qquad
 c_Z=S_Z-n-b'.
 \tag{23}
$$
There exist constants $\delta_n,\sigma_{\rm cap}(n)>0$ depending only on $n$ such that for $\delta_{\rm res}\le\delta_n$,
$$
 \sigma_{\rm cap}(n)\delta_{\rm res}^2+\mu^2 b'c_Z
 \le C_{\rm cap}(n)\sqrt{S_Z}\,\|\nabla_Z(\delta_{\rm res}^2/2)\|.
 \tag{24}
$$

**Proof.** Omit zero rows. The kernel expansion (11) in full directions gives $|c_Z|\le\delta_{\rm res}/\mu$ and bounds the second and fourth moment tensor errors by $C\delta_{\rm res}$. In particular
$$
 \left|\sum_l r_l u_{li}^2-1\right|
 +\sum_l r_l u_{li}^2(1-u_{li}^2)\le C\delta_{\rm res},
 \qquad u_{li}=u_l\cdot e_i .
 \tag{25}
$$
Use disjoint caps $\mathcal I_i$ of rows with $u_{li}^2\ge(1+h_0^2)^{-1}$, $h_0=1/16$, and denote the remainder by $\mathcal I_*$. Reverse rows in each cap to point towards $e_i$, an isometry preserving $G_Z$. Write
$$
 u_l=(e_i+v_l)/\sqrt{1+s_l^2},\qquad v_l\perp e_i,\qquad
 s_l=|v_l|,\qquad d_l=r_l/\sqrt{1+s_l^2},\qquad
 P_i^{\rm cap}=\sum_{\mathcal I_i}d_l .
 \tag{26}
$$
Then $|P_i^{\rm cap}-1|+\sum_{\mathcal I_i}r_ls_l^2\le C\delta_{\rm res}$. Indeed (25) bounds the second moment outside each cap and the squared slopes inside, and $|d_l-r_l u_{li}^2|\le C r_ls_l^2$. For the remaining rows put $S_*=\sum_{\mathcal I_*}r_l$. We have
$$
 |S_*-b'|\le C_{\rm cap}(n)\delta_{\rm res},\qquad
 \left\|\sum_{\mathcal I_*}r_l u_lu_l^T\right\|_{\rm op}\le C_{\rm cap}(n)\delta_{\rm res}.
 \tag{27}
$$
The first follows by total mass and the bound on squared slopes. For the second, the trace on teacher coordinates is bounded by (25) outside the caps and the restriction to their complement by the second moment error. The cross terms vanish by reflections. Also $\sum d_l v_l=0$ in each cap and in each concentric subcap by the same symmetry.

For $v\perp e_i$ write
$$
 q_i(v)=\phi(e_i+v)-\phi(e_i)-D\phi(e_i)v,\qquad
 w_i^{\rm cap}(v)=q_i(v)-\tfrac12 Dq_i(v)v ,
 \tag{28}
$$
where $D\phi(u)v=\operatorname{sign}(u^TX)v^TX$ for $u\ne0$, by dominated convergence. Fix $0<h_{\rm cap}\le h_0/2$ to be chosen. On $\mathcal J_i=\{l\in\mathcal I_i:s_l\le h_{\rm cap}\}$ sum $q_i(v_l),w_i^{\rm cap}(v_l),1,s_l^2$ with weights $d_l$ to obtain $Q_i,W_i,R_i^{\rm cap},A_i^{\rm cap}$ respectively. Write $Q_\Sigma=\sum_i Q_i$ and $U_\Sigma^2=\sum_i\|Q_i\|_2^2$. We use the first inequality of `PROOF_THRESHOLD_WEIGHTS.md` (5),
$$
 \|W_i\|_2\le \tfrac{51}{100}\|Q_i\|_2 .
 \tag{29}
$$
It is a two test estimate on a single cap with positive weights and slopes at most $1/32$, independent of the target.

Here are bounds for summing and testing these functions. On a sign change between $e_i$ and $e_i+v$, the two functions in (28) equal $2(|v^TX|-|e_i^TX|)$ and $|v^TX|-2|e_i^TX|$ almost surely, and elsewhere vanish. In particular $q_i\ge0$. For $s_v=|v|\le h_{\rm cap}$,
$$
 \mathbb E q_i(v)\le C s_v^2,\quad
 \mathbb E[q_i(v)\mathbf1_{\{|e_i^TX|\le h_{\rm cap}\}}]\ge C^{-1}s_v^2,\quad
 \langle q_i(v),\phi(e_j)\rangle\le C s_v^2 .
 \tag{30}
$$
Integrate first in $e_i^TX$ on the interval of sign change of length $|v^TX|$, bounding the density above, and below for the second bound on $s_v/2\le|v^TX|\le s_v$ for nonzero $v$. For the last bound use the third absolute moment if $j=i$, and the Cauchy-Schwarz inequality on $|v^TX|^2|e_j^TX|$ otherwise. Thus
$$
 \sum_i A_i^{\rm cap}\le C_{\rm cap}(n)\sqrt{h_{\rm cap}}\,U_\Sigma .
 \tag{31}
$$
For tests on different axes with slopes $v,\widetilde v$, any product of the functions in (28) has absolute expectation at most $C |v|^2|\widetilde v|^2$. Indeed condition on all coordinates but these two, writing their values as $\xi,\widetilde\xi$ and the remaining contributions to the two linear forms as $|v|\xi_1^{\rm rest},|\widetilde v|\xi_2^{\rm rest}$ with Gaussian variances at most one for $\xi_1^{\rm rest},\xi_2^{\rm rest}$. Zero slopes give zero. On simultaneous sign changes,
$|\xi|\le |v|(|\widetilde\xi|+|\xi_1^{\rm rest}|)$ and $|\widetilde\xi|\le|\widetilde v|(|\xi|+|\xi_2^{\rm rest}|)$. Substitution bounds the two interval widths and the two test magnitudes respectively by $C|v|(|\xi_1^{\rm rest}|+|\xi_2^{\rm rest}|)$ and $C|\widetilde v|(|\xi_1^{\rm rest}|+|\xi_2^{\rm rest}|)$. Use the bounded joint density and the fourth moments. Consequently (29) and (31) give
$$
 \|Q_\Sigma\|_2^2\le(1+C_{\rm cap}(n) h_{\rm cap})U_\Sigma^2,\qquad
 \left\|\sum_i W_i/R_i^{\rm cap}\right\|_2^2
 \le\frac{(51/100)^2+C_{\rm cap}(n) h_{\rm cap}}{(\min_i R_i^{\rm cap})^2}U_\Sigma^2 .
 \tag{32}
$$
Here $|R_i^{\rm cap}-1|\le C(1+h_{\rm cap}^{-2})\delta_{\rm res}$ by (25) and (26), so the denominators are positive for sufficiently small residual at fixed scale.

Expand the cap sums in $G_Z$ by (28). Their linear terms cancel, their coefficients of $\phi(e_i)$ are $P_i^{\rm cap}$, and all their remainders are nonnegative. For each nonzero near slope $v$ let $\Pi$ project onto the plane of $e_i,v$. Conditional on $\Pi X$ the expected value of $\phi(u)$ for a unit vector $u$ is at least $\mu\sqrt{1-|\Pi u|^2}$, by convexity and symmetry in the shift. By (27) the conditional expectation of $\sum_{\mathcal I_*} r_l\phi(u_l)-\mu b'$ is at least $-C_{\rm cap}(n)\delta_{\rm res}$, using $\sqrt{1-z}\ge1-z$ and the trace on this plane. Multiply by $q_i(v)$ and use (30) also for the coefficient errors. It follows that
$$
 U_\Sigma^2\le \|Q_\Sigma\|_2^2
 \le \langle Q_\Sigma,g_{\rm res}\rangle+C_{\rm cap}(n)\delta_{\rm res}\sum_i A_i^{\rm cap}
 \le (1+C_{\rm cap}(n)\sqrt{h_{\rm cap}})\delta_{\rm res} U_\Sigma .
 \tag{33}
$$
All constants here are independent of $h_{\rm cap}$.

Define
$$
 H_{\rm cap}=\sum_i\sum_{l\in\mathcal J_i}\frac{d_l}{R_i^{\rm cap}}
 \left[\phi(e_i+v_l)-\tfrac12D\phi(e_i+v_l)v_l\right].
 \tag{34}
$$
By reflection $H_{\rm cap}-G_*=\sum_i W_i/R_i^{\rm cap}$. Equations (32) and (33) give $\|H_{\rm cap}-G_*\|_2\le(1-\sigma_{\rm cap}(n))\delta_{\rm res}$ for some $\sigma_{\rm cap}(n)>0$ by choosing $h_{\rm cap}$ small and then $\delta_n$ small.

The derivative of $z\mapsto |z|z$ is $|z|(\mathrm{Id}+uu^T)$ off zero. Apply its inverse row by row to $|z_l|z_l$ minus $(d_l/R_i^{\rm cap})(e_i+v_l/2)$ on near rows, subtracting zero elsewhere. The resulting variation has norm at most $C_{\rm cap}(n)\sqrt{S_Z}$ since each input to the inverse is $O(r_l)$. Its output derivative is $G_Z-H_{\rm cap}$ by homogeneity. Pairing with $g_{\rm res}$ gives at least $\sigma_{\rm cap}(n)\delta_{\rm res}^2+\mu^2 b'c_Z$, since $\mathbb E g_{\rm res}=\mu c_Z$. This proves (24). $\square$

**Proposition 8 (energy gap).** There is $\varepsilon_{\rm gap}(n)>0$ depending only on the number of new lines such that for any incoming block
$$
 E_\infty>0\quad\Longrightarrow\quad E_\infty\ge \varepsilon_{\rm gap}(n) a^2 .
 \tag{35}
$$

**Proof.** Divide masses and weights by $a$, energy by $a^2$ and multiply time by $a$. Equations (14) and (15) now have $a=1$ and the same factors. At any limiting measure take just the new ball, with scalar target
$$
 b'=R-n-c=b+(L_{\rm old}-1)c,\qquad
 s_*^2=c^2+\sum_{j\ge1}\eta_j
 \left\|\int x^{\otimes 2j}d\nu-\sum_{i=1}^n e_i^{\otimes 2j}\right\|^2 .
 \tag{36}
$$
This preserves $h$ there. By orthogonality $2E_\infty=s_*^2+\beta\sum_{\mathcal O}(m_l-a_l)^2$, so $s_*=0$ forces a fit by (21).

For $\mu s_*<\delta_n$ we claim
$$
 b'c\le-\sigma_{\rm cap}(n) s_*^2 .
 \tag{37}
$$
Approximate $\nu$ by finite atomic measures of equal mass on the compact lift, using partitions of vanishing mesh and averaging over signs. Replace each atom $(x,y)$ by equal shares at $(x,\pm y e_j^{\rm extra})$ on $m_{\rm ext}$ common extra orthonormal axes, with row lengths the square roots of the shares. This gives all the reflections in Lemma 7. Only fraction $1/m_{\rm ext}$ of source mass changes dot product for a given test copy. Boundedness of $J,J'$ gives potential and teacher gradient errors $O(R/m_{\rm ext})$, and each extra gradient component is bounded by $\alpha R/m_{\rm ext}$. Projecting the teacher gradient onto the test tangent realizes the lifted gradient at that copy. Thus as $m_{\rm ext}\to\infty$ and then the atoms are refined, $\delta_{\rm res}^2\to\mu^2 s_*^2$ and $c_Z=c$. The squared gradient in (24) tends to zero. Indeed differentiation of the row potential $\mu^2|z|^2 h(u)$ with residual fixed gives squared gradient sum $\mu^4\int(4h^2+|\nabla_{\!s}h|^2)dM$ for the array field. The errors just bounded vanish in norm, and continuity on the compact lift gives the stationary integral zero. With $S_Z=R$ fixed, (24) proves (37).

Suppose $s_*>0$ is sufficiently small depending only on $n$. Then $c<0$ and $b'>0$ by (36), (37) and $b\ge0$. The second and fourth moments give
$$
 |B_i-1|+\int x_i^2(1-x_i^2)d\nu\le Cs_* .
 \tag{38}
$$
Assign $x_i^2>1/2$ to line $i$. Assigned masses are $1+O(s_*)$ since $|\mathbf1_{\{z>1/2\}}-z|\le2z(1-z)$ on $[0,1]$. The remaining mass is $b'+O_n(s_*)$ and its integrated $|x|^2$ is at most $C_{\rm cap}(n) s_*$. If $b'>C'_n s_*$ for a sufficiently large $C'_n$, a support point has $|x|^2\le C_{\rm cap}(n) s_*/b'\le1/4$. Here $h=\nabla_x h=0$ by interior stationarity. Cancelling the quadratic term in (11) gives
$$
 |h-c-\tfrac12x\cdot\nabla_x h|
 \le s_*\left(\sum_{j\ge2}\eta_j(j-1)^2|x|^{4j}\right)^{1/2}
 \le C s_* |x|^4 .
 \tag{39}
$$
Thus $\sigma_{\rm cap}(n) s_*^2\le b'|c|\le C_{\rm cap}(n) s_*^3/b'$. In either case $b'\le C_{\rm cap}(n) s_*$ and $c\le-c_{\rm neg}(n) s_*$ for some $c_{\rm neg}(n)>0$ by (37).

On each assigned set the integrated squared spherical distance to the nearer signed pole is $O(s_*)$ by (38). The remainder has mass $O_n(s_*)$. By (12) in the source variable and the Cauchy-Schwarz inequality, $\|h\|_{C^2}\le C_{\rm cap}(n)\sqrt{s_*}$ on the lift. The poles are critical by reflections, and for each line there is a support point within squared distance $O(s_*)$ of a signed pole. Taylor integration from that pole yields $|c-D_i|\le C_{\rm cap}(n) s_*^{3/2}$. Decreasing the smallness threshold gives $F_i\le D_i/\beta\le-c_{\rm neg}(n) s_* /(2\beta)$ by (16).

If $0<E_\infty<\varepsilon_{\rm gap}(n)$ for sufficiently small $\varepsilon_{\rm gap}(n)$, every limit satisfies these estimates since $s_*^2\le2E_\infty$. On the compact limit set of this flow $s_*$ has a positive minimum. Thus $c,F_i$ are eventually uniformly negative. By (16) and $|f|\le C|p|^2$, a sufficiently small fixed ratio ball is invariant from then on and has uniformly positive log mass rate. It has positive mass by Lemma 5, a contradiction. Restoring units proves (35). $\square$


## 4. Passage between dates

For this section assume only (5), with any fixed rank and bounds. Given a sequence $d\to\infty$, extract a fixed ordering and tie pattern, limits of all weights and limits of all date differences in the extended real line. Finiteness of the limiting difference is an equivalence relation by addition. Its consecutive classes $\mathcal N_j$ have bounded date spread on this sequence, and gaps between classes diverge. Within each class the weights have a common limit by (7). Limits in successive classes may coincide.

Write $\tau_j$ for the first date in class $j$, $\mathcal W_j$ for that class and all later lines. At the current class write $t_*=\tau_j$, $\mathcal N=\mathcal N_j$, $\mathcal W=\mathcal W_j$, with $\mathcal O$ the earlier lines and $t_-$ the preceding first date when present. Put
$$
 a=\max_{i\in\mathcal W} a_i,\qquad \Delta_*=t_*-t,\qquad
 E_{\mathcal I}=\tfrac{\beta}{2}\sum_{i\in\mathcal I}a_i^2
 \tag{40}
$$
for any index set $\mathcal I$. Before passage to a limit use the actual weights, so $e^{at_*}=\sqrt d$. In limiting equations use their limits.

**Proposition 9 (arrival of a class).** Suppose all previous classes have successful limiting blocks. After translation by $t_*$ every subsequence has a further subsequence converging on all compact time intervals to an incoming block with the old lines $\mathcal O$, new lines $\mathcal N$, and
$$
 b=\sum_{\mathcal W\setminus\mathcal N}a_i,\qquad
 \lambda_i=\exp\{-a\lim(t_i-t_*)\}\quad(i\in\mathcal N).
 \tag{41}
$$
Later coordinates are zero in this limit and the full limiting energy is the block energy plus $E_{\mathcal W\setminus\mathcal N}$. If there are old lines, (6) holds with $I=\mathcal O$ whenever $t-t_-\to\infty$ and $t_*-t\to\infty$.

We prove the proposition by induction, including a weighted tail estimate at each step. With old lines, success at the preceding step already gives
$$
 \limsup (E(t)-E_{\mathcal W})\le0\qquad (t-t_-\to\infty).
 \tag{42}
$$
Indeed extract the preceding translated limit on a subsequence realizing the upper limit. Use monotonicity at each fixed positive shift of $t_-$ and then let that shift tend to infinity. Thus for any fixed tolerance the upper estimate with that tolerance holds after a fixed delay for all sufficiently large dimensions. Otherwise increasing delays and dimensions would violate (42). This uses no information about the interval now to be treated.

### 4.1. Labels and ratios

Represent the initial direction by normalizing independent standard Gaussian teacher labels $g_i$ and a complementary Gaussian vector of length $L_\perp\sim\chi_{d-k}$ and independent uniform direction. Initially $p_i=g_i/L_\perp$. Throughout the induction use the same product set
$$
 \mathcal T=\{|g_{\mathcal N_j}|\le\log d\ \text{for all }j,\quad
 |L_\perp/\sqrt d-1|\le d^{-1/4}\}.
 \tag{43}
$$
Restrictions on labels are only in integrals and comparisons. The field always uses the entire law. By Gaussian tails and the exponential moment of the squared length at $\pm c_{\rm tail}d^{-1/4}$ for a sufficiently small $c_{\rm tail}>0$, the excluded probability is $O_k(e^{-c_{\rm tail}'\log^2 d}+e^{-c_{\rm tail}'\sqrt d})$ for some $c_{\rm tail}'>0$. Equations (9) and (10) bound $r$, its multiplier and the inverse multiplier by powers of $d$ through $(\kappa+2)\log d$. Thus excluded mass is smaller than every inverse power throughout this interval.

Choose fixed large $L_j$ at the successive steps and set $\sigma_j=\tau_j-L_j$, with $\sigma_0=1$. The additional inductive assertion is that for some $C_{\rm tail}(j),\epsilon_{\rm tail}(j)>0$
$$
 \int_{\mathcal T}\mathbf1_{\{|g_{\mathcal W_j}|>u_0\}}r(t)\,d\mathbb P
 \le C_{\rm tail}(j) e^{-\epsilon_{\rm tail}(j) u_0^2}\quad
 (\sigma_{j-1}\le t\le\sigma_j,\ u_0\ge0).
 \tag{44}
$$
There is no additive error inside this set.

For finite dimensions write $B_i=\int u_i^2dM$ and $B_{\mathcal I}=\sum_{i\in\mathcal I}B_i$. Let $R_g=|g_{\mathcal W}|$. The following bounds hold up to $t_*$. The first concerns nonzero ratios and the last two use lengths in (43).
$$
\begin{aligned}
 -C\sqrt{SB_i}&\le(\log|p_i|)'-a_i U(x_i)\le CS/\sqrt{d-k},\\
 |p_{\mathcal W}|&\le C R_g e^{-a \Delta_*}\quad (R_g e^{-a \Delta_*}\le c_0),\\
 |x_{\mathcal W}|^2&\le C R_g^2 e^{-2a \Delta_*}.
\end{aligned}\tag{45}
$$
Here $c_0>0$ is sufficiently small. For the first bound, nonzero components retain sign by invariance and uniqueness. The radial projection cancels in the log ratio. In a reflected coordinate with absolute test and source values $\xi,v_0$ and remaining product $z_0$, the paired derivative quotient has integrand
$$
 \frac{v_0}{2\xi}\big[\arcsin(z_0+\xi v_0)-\arcsin(z_0-\xi v_0)\big]
 \in[v_0^2,\alpha v_0].
 \tag{46}
$$
Use the derivative lower bound one and the reflected test distance $2\arcsin\xi$. The complement quotient enters positively, giving (45) by second moments as in `PROOF_FIXED_WEIGHTS.md` Lemma 11. For the norm integrate with $U-1\le\beta |p_{\mathcal W}|^2$ on waiting coordinates and $e^{a_i t}/\sqrt d\le e^{-a \Delta_*}$. The trial bound $4R_g e^{-a \Delta_*}$ has integrated square at most $8R_g^2e^{-2a \Delta_*}/a$ and $\int_0^{t_*} S/\sqrt{d-k}=o(1)$. Thus it improves itself for small $c_0$ and holds by continuity, with the zero vector handled by invariance. Use $|x_{\mathcal W}|\le1$ beyond the cutoff. The same proof applies to any class alone with its own maximum weight and first date.

On every earlier interval $\mathcal W$ is contained in the waiting set for that step. Integration of (44) against $2u_0\,du_0$ and (45) therefore give
$$
 B_{\mathcal W}\le C e^{-2a \Delta_*}+d^{-90}
 \tag{47}
$$
from one through the last earlier endpoint. The inverse power here comes only from outside (43).

### 4.2. Comparing trajectories through earlier arrivals

With old classes set $\Delta_j=t_*-\tau_j$ for each such class and $\Delta=t_*-t_-$. Denote the last earlier endpoint by $\sigma_-=t_--L_-$ with $L_-$ its offset. For the comparison impose in addition to (43)
$$
 |g_{\mathcal N_j}|\le\Delta_j^2\quad(j\text{ earlier}),\qquad R_g\le\Delta .
 \tag{48}
$$
Call the resulting labels retained. In the first class retain just (43). On $[\sigma_-,t_*]$ the additional exclusions inside (43) cost at most
$$
 \sum_{j\ {\rm earlier}} C e^{-\epsilon\Delta_j^4+C(\Delta_j+L_j)}
       + C e^{-\epsilon\Delta^2+C(\Delta+L_-)}
 \tag{49}
$$
for some $\epsilon>0$. Indeed apply (44) separately at $\sigma_j$ to each earlier class and at $\sigma_-$ to the waiting set, propagating only forwards at bounded log mass rates. The endpoints are eventually ordered.

Set $g_{\mathcal W}=0$ before normalization and start at mass $S_0$ in the same actual field. Denote this reference by bars. For $\mathcal I\subseteq\mathcal O$ project onto the span of $\mathcal I$ and the complement and normalize. Write $d_{\mathcal I}$ for the spherical distance between the resulting directions and $K_{\mathcal I}$ for the supremum norm of the spherical Hessian of the restricted $h$. Both trajectories use the same complementary meridian. For empty $\mathcal I$ the distance is zero.

**Lemma 10.** On the retained labels with old classes, throughout $[\sigma_-,t_-]$,
$$
 d_{\mathcal O}+|\log(r/\bar r)|\le C R_g(2+\Delta)^C e^{-a\Delta}.
 \tag{50}
$$

**Proof.** We develop the comparison in `PROOF_FIXED_WEIGHTS.md` (48) to (50) with lengths depending on the individual spacings. For small waiting ratios the normalized old projection has velocity error at most $C(\Lambda+S)|p_{\mathcal W}|$ relative to the restricted velocity, since the subspace is invariant and normalization has bounded derivative there. Comparison along a shortest geodesic gives
$$
 d_{\mathcal O}'\le K_{\mathcal O}d_{\mathcal O}+C(\Lambda+S)|p_{\mathcal W}|,
 \qquad |(\log(r/\bar r))'|\le C(\Lambda+S)(d_{\mathcal O}+|p_{\mathcal W}|).
 \tag{51}
$$
Distance and maximum inequalities use upper derivatives. The initial projections coincide. Through time one all retained teacher ratios on both paths are $O(\log d/\sqrt d)$ by (45). Thus (43), reflections and isotropy give $N_2\le CS\log^2 d/d+d^{-100}$. Lemma 3 implies $\int_0^1 K_{\mathcal O}=O(1)$ even for the largest starts. By (45), (51) the distance through one is at most $C R_g(1+\log d)/\sqrt d$, and the log mass difference costs one further logarithm.

Each angular velocity component divided by its signed coordinate is Lipschitz with bound $C(\Lambda+S)$ on the meridian. Near its face use the signed coordinate and the unit remaining vector as a chart. If the component in this chart is $V(\xi,\omega_{\rm rest})$, the quotient equals $\int_0^1\partial_\xi V(\lambda\xi,\omega_{\rm rest})\,d\lambda$ since the component vanishes on the face. Use the Lipschitz derivative from (12), and direct division away from the face. Subtract the quotient for the signed complement to obtain the log ratio rate. Integration through one bounds all the old log ratio differences and the previous two errors by $C R_g(1+\log d)^3/\sqrt d$. Null initial faces may be omitted.

Whenever (6) holds with learned set $\mathcal I$, $K_{\mathcal I}=o(1)$. Indeed assign sources by nearest projected learned signed pole or origin. Pole assignments converge in integrated full distance to their poles, by convergence of $|u_i|$ to one there. Apply (12) in the source variable. On the origin part the teacher trace tends to zero and the complementary second moment norm is at most $S/(d-k)$ by isotropy. Lemma 3 bounds its Hessian. Unlearned teacher terms vanish identically on the restriction.

Put $\mathcal J=\mathcal O\setminus\mathcal I$ and let $l_{\mathcal J}$ be the maximum absolute difference of $\log|p_i|$ and $\log|\bar p_i|$ over $\mathcal J$, zero for the empty set. Suppose both intervening ratio vectors on $\mathcal J$ and the waiting vector have norms at most $\sigma\ll1$. Reconstruct from a normalized projection by adjoining its complement coordinate times the omitted ratios and normalizing. Intervening ratios differ by at most $C\sigma l_{\mathcal J}$ by agreement of signs. Thus full distance is bounded by $C(d_{\mathcal I}+\sigma l_{\mathcal J}+|p_{\mathcal W}|)$. For $t\ge1$ and $K_{\mathcal I}\le\delta$ we have
$$
\begin{aligned}
 l_{\mathcal J}'&\le C(d_{\mathcal I}+\sigma l_{\mathcal J}+|p_{\mathcal W}|),\\
 d_{\mathcal I}'&\le(\delta+C\sigma)d_{\mathcal I}
                  +C\sigma l_{\mathcal J}+C|p_{\mathcal W}|.
\end{aligned}\tag{52}
$$
The first bound uses the quotient estimate. For the second apply the derivative of normalized projection to the velocity at the reconstructed point. The resulting function of the projected direction and omitted ratios has bounded Lipschitz derivative since the projection length is bounded below. At zero ratios its covariant derivative in the direction variable is bounded by $K_{\mathcal I}$. At fixed small ratios that derivative changes by $O(\sigma)$. Compare directions first and vary ratios separately. Choose $\delta,\sigma$ so the growth coefficient of $d_{\mathcal I}+\sqrt\sigma l_{\mathcal J}$ is at most $\eta=\delta+C\sqrt\sigma<1/(4\kappa)$, with forcing $C|p_{\mathcal W}|$.

Up to $t_-$ take strips around all earlier $\tau_j$ of radii $C_0(1+\log(2+\Delta_j))$, $C_0>4\kappa$, merging overlaps. Outside the strips take $\mathcal I$ to consist of classes already passed. For both trajectories each intervening class has small ratios by its own (45), since $\Delta_j^2(2+\Delta_j)^{-C_0/\kappa}\to0$. Also $\Delta e^{-a\Delta}\to0$. For nonempty $\mathcal I$ the previous instances of (6) give the required uniform Hessian bound there, since any contrary subsequence has distances diverging from both neighbouring dates. Before the first strip only the log comparison is needed.

Within a merged strip use $d_{\mathcal O}$ plus the maximum log difference for old classes still to come after the strip. Equation (51) and the quotient bound give a bounded growth coefficient with forcing $C R_g e^{-a \Delta_*}$. At entry reconstruct the old projection from the small omitted old ratios. At exit project to the enlarged learned set, with length bounded below because the remaining ratios are small. The log differences still needed are carried through the strip. These changes cost bounded factors at finitely many endpoints.

For $1\le v\le t\le t_-$ each individual strip meeting $[v,t]$ satisfies
$$
 \Delta_j\le t_*-v+C_0(1+\log(2+\Delta_j))\le t_*-v+\Delta_j/2+C .
 \tag{53}
$$
Thus the total intersected length is $O(1+\log(2+t_*-v))$. The amplification from $v$ to $t$ is at most $C(2+t_*-v)^C e^{\eta(t-v)}$. The integrated forcing costs at most
$$
 C R_g(2+\Delta_*)^C e^{-a \Delta_*}
 \int_0^\infty(1+z)^C e^{-(a-\eta)z}dz .
 \tag{54}
$$
The initial term satisfies the same bound since $d^{-1/2}=e^{-at_*}$, $1+\log d\le C(2+\Delta_*)(1+t)$ and the exponential slack absorbs powers of $1+t$. Reconstruction bounds $d_{\mathcal O}$ everywhere by this order, and integration in (51) preserves it for the log mass. On the final fixed length interval this gives (50). $\square$

### 4.3. The last interval before arrival

**Lemma 11.** The current step satisfies (44), (47) up to its endpoint and, with old lines, the assertion of Proposition 9 about (6). In the first class, for fixed sufficiently large $L$,
$$
 |S(t_*-L)-\Lambda|\le C e^{-2aL}+o(1).
 \tag{55}
$$

**Proof.** With old lines, at any projected limit with $B_{\mathcal W}=0$ the energy (11) is at least $E_{\mathcal W}$ by orthogonality. Equality gives exactly the pattern (6) by Lemma 3, hence $K_{\mathcal O}\to0$ as in Lemma 10. Consequently for large dimensions and times after one there are fixed positive tolerances on $B_{\mathcal W}$ and on $E-E_{\mathcal W}$ from above which together give $K_{\mathcal O}\le a/4$. Otherwise send both tolerances to zero and extract a bounded mass limit. Apply (42) after a fixed delay from $t_-$. Through this delay from $\sigma_-$, (44) at $\sigma_-$, bounded log rates and (45) give $B_{\mathcal W}=o(1)$. Stop subsequently at first contact with the moment tolerance, working at most to $t_*$.

On retained labels with $R_g e^{-a \Delta_*}\le c_0$, (50), (51) give up to the stop
$$
 d_{\mathcal O}+|\log(r/\bar r)|
 \le C R_g e^{-a \Delta_*}
 + C R_g(2+\Delta)^C e^{-a\Delta+(a/4)(t-t_-)} .
 \tag{56}
$$
Indeed use bounded coefficients through the fixed delay, then integrate the forcing with exponential rate difference $3a/4$, and integrate once more for the log mass. Constants cover the interval back to $\sigma_-$. The second term and its time integral are uniformly $o(1)$ by $R_g\le\Delta$. For the first class start at one with zero distance and no stop. The initial comparison in Lemma 10 and (51) give (56) with second term $C R_g(1+\log d)^3/\sqrt d$.

Work first with $\Delta_*$ sufficiently large. On $R_g\le1$, (56) gives $r\ge C^{-1}\bar r$. The reference depends only on the old labels, length and complementary direction. The waiting event has fixed positive probability independent of those variables and satisfies all waiting cuts. Thus the integral of $\bar r$ over the restricted old labels and lengths, including the complementary direction, is at most $CS$. Every retained label starts the interval below the cutoff in (56). If it passes the cutoff, the time since crossing is $a^{-1}\log(R_g e^{-a \Delta_*}/c_0)$, so bounded log rates give
$$
 r\le C(1+R_g)^C\bar r
 \tag{57}
$$
on the retained set. Integrating over the independent waiting Gaussian, with finite exponential moment at squared norm coefficient $1/4$, bounds the retained tail by $CS e^{-\epsilon' u_0^2}$ for some $\epsilon'>0$.

For old classes and $u_0\le\Delta$, add (49), bounded by $C e^{-\epsilon'' u_0^2}$ for some $\epsilon''>0$ since $\Delta_j\ge\Delta\to\infty$. For $u_0>\Delta$ propagate (44) directly from $\sigma_-$, absorbing $e^{C(\Delta+L_-)}$ into a weakened Gaussian. This proves (44) up to the stop for sufficiently large $\Delta_*$. Only the true mass was propagated on the additional exclusions. Integration with (45) gives (47). Now choose $L_j$ large enough to keep this bound strictly below the moment tolerance up to $\tau_j-L_j$, excluding contact. For diverging distances from both dates (42), (47) and the equality case at the start of the proof yield (6).

In the first class there are no additional exclusions, so we have the stronger $B_{\mathcal W}\le CS e^{-2a \Delta_*}+d^{-90}$ from one to the endpoint. Divide the mass equation by $4S$. The teacher correction to $\Lambda-S$ lies between zero and $CB_{\mathcal W}/S$. The subtracted student correction is at most $C(B_{\mathcal W}+S/\sqrt{d-k})$ by omission and $J(z)\le\beta z^2$. Thus on $[1,t_*-L]$ compare with the two logistic equations of rate $4S(K-S)$, $K=\Lambda\pm C(e^{-2aL}+d^{-1/2})$, using (10) and $S\gtrsim d^{-1}$. Their reciprocals are
$$
 K^{-1}+(S(1)^{-1}-K^{-1})e^{-4K(t-1)} .
 \tag{58}
$$
At $t_*-L$ the transient is $O_L(d^{1-2K/a})=o(1)$ since $\Lambda\ge a$ and $K/a$ stays strictly above $1/2$ for large fixed $L$. This proves (55). $\square$

### 4.4. The law at the negative end

**Proof of Proposition 9.** Keep $g_{\mathcal W}$ as a constant signed mark. Equation (44) at the current endpoint and bounded subsequent and backward log rates on compact shifted intervals give tightness, including the negligible discarded mass. Apply Lemma 3 on increasing compact intervals in the time $\tau=t-t_*$. At $\tau=-L$ for large fixed $L$ in the limit let $E_{\rm old}$ be (11) with just the old target tensors but the original total target mass. Expansion gives
$$
 E_{\rm old}=E-E_{\mathcal W}+\sum_{i\in\mathcal W}a_i\int J(x_i)dM
 \le C e^{-2aL},\qquad B_{\mathcal W}\le C e^{-2aL}.
 \tag{59}
$$
Use (42), (47) with old lines. Without them use (55) and $\iint J(x\cdot x')dM(x)dM(x')\le\beta S B_{\mathcal W}$. Hence
$$
 |c|+\sum_{i\in\mathcal O}\left(
 |\int x_i^2dM-a_i|+\int x_i^2(1-x_i^2)dM\right)\le C e^{-aL}.
 \tag{60}
$$

On (43) with $R_g\le K_g$ fixed, integrate the first line of (45) for each waiting coordinate. Through time one the integral of $\sqrt{SB_i}$ is $O((1+\log d)^2/\sqrt d)+o(1)$ by the initial second moment estimate of Lemma 10. From one through $\sigma_-$ it is $O(e^{-a\Delta})+o(1)$ by (47) integrated over all earlier intervals. On the final interval to $t_*-L$ it is $O(e^{-aL})+o(1)$. For the first class use just the last estimate from one. The complement cost is $o(1)$ and the integral of $U(x_i)-1$ is $O_{K_g}(e^{-2aL})$ by (45). Thus at finite dimension
$$
 p_i(t_*-L)=g_i e^{-a_i(t_i-t_*)}e^{-a_i L}
       \exp\{O_{K_g}(e^{-aL})+o(1)\}.
 \tag{61}
$$
Here the initial length error is $o(1)$. The date factor tends to zero on later lines and to (41) on current lines. Multiplication by $y$ gives closed signed bounds in the lift that pass to the limit on bounded marks, using slightly larger mark cutoffs. By invertible transport intersect these full measure assertions at rational sufficiently negative times and use continuity. Later coordinates vanish sufficiently far back on every bounded mark set and hence always by face invariance.

We next show weak convergence as $L\to\infty$ of the marked measure at $-L$ to
$$
 \left(\sum_{i\in\mathcal O}a_i\pi_i+M_0\delta_0\right)
 \otimes N(0,I_{|\mathcal W|}),\qquad M_0=\sum_{\mathcal W}a_i .
 \tag{62}
$$
The unmarked limit follows from (59) and Lemma 3. For a bounded Lipschitz test of the projection and marks compare its true integral with the integral of its Gaussian average in the mark variable. For both, restrict to retained labels and $R_g\le K_g$. The true tails are bounded by (44), (49) and the discards in (43). In each integral replace the direction and mass by the reference with waiting coordinates zero. Equations (45), (56) give distance and log mass error $O_{K_g}(e^{-aL})+o(1)$, with bounded restricted reference integral. The reference factors over the product cuts, so the two reference integrals agree up to the Gaussian tails of the waiting cuts and $K_g$. Take dimension first, then $L\to\infty$ at fixed $K_g$, and finally $K_g\to\infty$. This proves (62) for the mass weighted law.

It remains to show that trajectories coming from the old poles cannot leave them. At $-L$ assign $x_i^2>1/2$ for each old $i$ to its signed pole and the remainder to the complementary pole $(0,1)$. The integrated squared chordal error is $O(e^{-aL})$ by (59), (60). On the assigned caps use $2(1-|x_i|)\le4x_i^2(1-x_i^2)$ and on the remainder use $2(1-y)\le2|x|^2$ and $x_i^2\le2x_i^2(1-x_i^2)$ for old coordinates there. The assigned masses have errors $O(e^{-aL})$ by the indicator estimate after (38). By source Lipschitz continuity and the Cauchy-Schwarz inequality this gives
$$
 \|h|_{x_{\mathcal W}=0}\|_{C^2}\le C e^{-aL/2}.
 \tag{63}
$$

For bounded marks, (61) in the limit bounds omitted ratios by $C_{K_g}e^{a\tau}$ sufficiently far back, with zero used if $y=0$ since then $x_{\mathcal W}=0$. Project to old coordinates and the complementary coordinate and normalize. As in (52), at fixed omitted ratios the projected velocity has covariant derivative bounded by $C_{K_g}e^{a\tau/2}$ by (63). It fixes every old pole and the complementary pole. At an old pole reconstruction adds zero, while at the complementary pole reflections kill old velocities and normalization removes length change. Distance to this finite set thus grows at most multiplicatively at this integrable rate. The absolute log mass rate has the same bound by (63) and reconstruction. At any fixed sufficiently negative time the integral on bounded marks of squared projected distance is therefore at most a fixed multiple of its value at $-L$. This tends to zero by the assignment estimate, since normalization has bounded derivative here and the assigned poles project to themselves. Exhausting the marks and using invariance gives support at all finite times on the old poles and the new ball.

Old masses are positive by (62) and transport, since on this support $x_i^2$ selects precisely the pole pair of an old line $i$. The test $1-\sum_{\mathcal O} x_i^2$ selects the ball on this support. There $y>0$ far back by (61) and the unit constraint, hence always. Restriction of (9) gives exactly (13), (14), and (59), (60) give the required negative time decay. On the ball (61) identifies the incoming vector, so the prescribed field argument of Lemma 5 determines each trajectory from its current class marks alone. On compact marks $|f|\le C|p|^2$ far back and the integral of $4(f-c)$ from the past converges uniformly. Its exponential is continuous in the marks by the contraction and finite time dependence. Transport compactly supported mark tests on the ball from $-L$ using (62) and this multiplier, then exhaust the marks. Integrating out the independent later normals gives (15). Reflections follow from those of the finite continuum. The bound (10) gives bounded mass on the whole real line in the limit. The later teachers contribute just their sum to the reserve and their separate tensor energy $E_{\mathcal W\setminus\mathcal N}$ by orthogonality. This proves the proposition and the inductive assertions without using success of the current block. $\square$


## 5. Choosing the two date tolerances

For a fixed positive integer $K_{\rm lines}$ consider blocks in the ranges
$$
 n,|\mathcal O|\le K_{\rm lines},\qquad
 a\in[1/\kappa,\kappa],\qquad a\le a_l\le\kappa\ (l\in\mathcal O),\qquad b\in\{0\}\cup[1/\kappa,K_{\rm lines}\kappa].
 \tag{64}
$$
Order their offsets
$$
 u_i^{\rm date}=-a^{-1}\log\lambda_i,\qquad
 0=u_1^{\rm date}\le\cdots\le u_n^{\rm date}<\infty .
 \tag{65}
$$
They need not stay bounded along sequences.

**Lemma 12 (compactness of failing blocks).** Consider a sequence of unsuccessful incoming blocks in (64). Pass to fixed counts and reserve regime, converging weights and reserve, and all extended limits of offset differences. Group new lines by finite limiting difference. At least one resulting class must be unsuccessful with the following induced data. Its old list consists of the original old lines and all earlier classes, its reserve is the limiting reserve plus the limiting weights of all later classes, and its factors are obtained from its limiting offsets relative to the first in the class by (41).

**Proof.** First realize one fixed block. In auxiliary dimension $d$ take new dates $(\log d)/(2a)+u_i^{\rm date}$. Order the old weights nonincreasingly and give the old lines dates $(\log d)/(2a_l)-j_l\sqrt{\log d}$ with distinct positive integers $j_l$ decreasing in that order. When $b>0$ take a fixed integer $m_{\rm aux}>2K_{\rm lines}\kappa^2$ and add $m_{\rm aux}$ later lines with nominal weights $b/m_{\rm aux}$ and distinct positive integer multiples of $\sqrt{\log d}$ added to their nominal dates. When $b=0$ add none. The actual weight at each date is $\log d$ divided by twice that date. Each nominal auxiliary weight when present lies between $1/(\kappa m_{\rm aux})$ and $1/(2\kappa)$. The actual weights tend to their nominal values, so for each fixed realization all actual weights eventually lie in $[1/(2\kappa m_{\rm aux}),2\kappa]$, taking the same integer $m_{\rm aux}$ also when no auxiliary lines are added. Use $S_0=1$.

All old dates are eventually separated singletons with diverging gaps, even for equal nominal weights. They succeed by `PROOF_CLOSE_PAIR.md` Theorem 1. Proposition 9 therefore reaches the new class. Its limit is the prescribed block by Lemma 5 and (41). In particular at every fixed shift from the first new date the full energy converges to the given block energy plus the nominal auxiliary energy, since every subsequence admits that further limit.

For the $j$th failing block choose an increasing dimension $d_j$ in its own realization so large that

1. all actual weights are within $1/j$ of their nominal values and the actual auxiliary energy within $1/j$ of its nominal value,
2. the old singletons are separated from one another and the first new date by more than $j^2$, and the auxiliary dates, if present, are separated from one another and the last new date by more than $j^2$,
3. at shift $u_n^{\rm date}+j$ from the first new date the full energy differs by less than $1/j$ from that block's energy at this shift plus the nominal auxiliary energy.

This shift is fixed while choosing the dimension for that block. By (35) and monotonicity the excess over the actual auxiliary energy at observation is at least $\varepsilon_{\rm gap}(n)/\kappa^2-o(1)$.

Apply Proposition 9 again along these dimensions, with the enlarged fixed rank and bounds. The new date differences are exactly the prescribed offset differences. By the spacings and convergence of the actual weights, the successive new classes have precisely the data in the statement. If all succeed, induction reaches the last new class. The observation follows its first date by a diverging delay. By the monotonicity argument of (42), first comparing to any fixed positive shift from that date and then sending the shift to infinity, the excess over the auxiliary energy has upper limit at most zero. This contradicts the lower bound. $\square$

**Lemma 13 (small positive spread and fixed gap).** There exist $0<\rho<G<\infty$, depending only on $k,\kappa$, such that the following hold.

1. In (64) with $K_{\rm lines}=2k$, every block of offset spread at most $\rho$ is successful.
2. In (64) with $K_{\rm lines}=k$, a block is successful if its offsets admit a partition into consecutive pieces of size at most two or spread at most $\rho$, with gaps **at least** $G$ between pieces.

**Proof.** If the first assertion were false, take failing blocks of spread tending to zero. Extract as in Lemma 12. There is only one new class, with all factors one. It succeeds by Lemma 6, contradicting Lemma 12. This gives a uniform strictly positive $\rho$.

Fix this $\rho$. If the second assertion fails for every finite $G>\rho$, take failing blocks with such partitions for gaps tending to infinity. Extract fixed counts, partition and types of pieces along with the limits in Lemma 12. Each class of finite limiting differences lies inside a single piece. A piece of spread at most $\rho$ remains together and its limiting spread is at most $\rho$. A pair may remain together or split into singletons. The induced old weights are at least the new weight. There are at most $2k$ old and new lines in total and the induced reserve is zero or between $1/\kappa$ and $2k\kappa$. Thus every induced class succeeds by the first assertion or `PROOF_CLOSE_PAIR.md` Theorem 1. This contradicts Lemma 12 and proves the second assertion. $\square$

**Proposition 14 (continuum dates and loss).** Under the cut of Theorem 1, (6) and all the learning time assertions hold. The continuum loss at $t_0$ is $o(1)$.

**Proof.** Start with any sequence of the stated data and extract as for Proposition 9, also fixing the partition and types of parts from the strict cut. One class of finite limiting differences can contain several parts. Intersect the partition with that class. Parts of size at most two can be truncated and small spreads stay at most $\rho$. Between successive nonempty intersections the limiting gap is at least $G$, including equality. The class offsets (65) are exactly the limiting date differences from its first date by (41), and its old weights and reserve are in (64) with $K_{\rm lines}=k$. Thus Lemma 13 applies to the whole class. Induction in Proposition 9 now gives success at every step.

A cut with both delays diverging cannot split a class. At such a cut Proposition 9 gives (6). After the last class every diverging delay gives $E\to0$ by (42) with no remaining lines. Even beyond the logarithmic comparison horizon the single time projection statement of Lemma 3 and (11) then give (6). In particular $t_i\le(\kappa/2)\log d$ gives the assertion at $t_0$.

For a line in the current class, consider times from one until a sufficiently large fixed time before the class centre. The cap mass is at most $B_i/q<\theta a_i$ by (47) over the successive intervals. Through time one all ratios on (43) vanish uniformly and the omitted mass is negligible. Conversely if attainment is absent or delayed by a diverging amount, take a smaller diverging delay from the class centre, at most half the gap to the next centre when present. Equation (6) gives the desired masses simultaneously since the boundaries have zero limiting mass. This contradicts the delay, also for simultaneous attainment within an exact tie. The mass of a closed cap is upper semicontinuous in time by weak continuity, so first attainment exists. Offsets from dates within the class are bounded on this subsequence.

Any failure of uniformity would give a sequence retaining its violation on every subsequence, using unbounded offsets for the time bounds. The extraction just proved rules this out. $\square$

## 6. Finite training and long times

We give the dependencies in the finite training argument explicitly. In (1) write $S_Z=\|Z\|^2$ and $\mathbf z_{\rm odd}=\mathbf b-\mathbf b_0+\tfrac12\sum_l |z_l|z_l$, omitting vector terms in the absolute value model. By parity and the mean test, as in `PROOF_FIXED_WEIGHTS.md` (64), (65),
$$
 \mathcal A=(\mathcal F,2\mathbf z_{\rm odd}/\mu),\qquad
 \mathcal A_*=(\mathcal F_*,0),\qquad
 \mathcal L=\tfrac12\ell^2\mu^2\|\mathcal A-\mathcal A_*\|^2,\qquad
 S_Z+|\mathbf b-\mathbf b_0|\le C(\Lambda+\sqrt{\mathcal L}).
 \tag{66}
$$
In fact the mean residual is $\ell\mu(S_Z-\Lambda)$ and $|\mathbf b-\mathbf b_0|\le|\mathbf z_{\rm odd}|+S_Z/2$.

**Lemma 15 (comparison at a deterministic time).** There are $P,H_1>0$ depending only on $k,\kappa$ such that for $m\ge\lceil d^P\rceil$ and $H_0\ge H_1$ the loss at $t_0$ differs from its continuum value by $o(1)$ on an event of probability $1-o(1)$ common to both models and all absolutely continuous paths from the prescribed starts satisfying almost everywhere
$$
 \dot\Theta=-\nabla\mathcal L+\mathfrak e,\qquad
 |\mathfrak e_l|\le d^{-H_0}|z_l|,\qquad
 |\mathfrak e_{\mathbf b}|\le d^{-H_0}.
 \tag{67}
$$
At fixed data and each fixed finite time exact finite losses converge in probability to the continuum value as $m\to\infty$.

**Proof.** We use the comparison of `PROOF_FIXED_WEIGHTS.md` Lemma 18. By (9), (10) one can choose $C_4=C_4(k,\kappa)\ge1$ with
$$
 \sup_{0\le t\le t_0,\,\omega}r(t,\omega)\le d^{C_4},\qquad
 \int_0^{t_0}(1+\Lambda+S)\le C_4\log d .
 \tag{68}
$$
Indeed the integral of $|h|$ on any path is bounded by $C\int(S+\Lambda)$ and fixed starting factors can be absorbed in the dimension threshold. Denote the continuum output by $\overline{\mathcal A}$. Let $\Theta_{\rm ref}$ start at the actual draw and evolve by $-D\mathcal A(\Theta_{\rm ref})^*(\overline{\mathcal A}-\mathcal A_*)$ in normalized time. The odd residual is zero. Homogeneity of the row gradient gives reference mass $\xi_l r(t,\omega_l)/m$ per draw, split equally between the opposite rows in ReLU, where $\omega_l=Y_l/|Y_l|$ and $\xi_l=m|Y_l|^2/S_0$ are independent uniform directions and independent $\chi_d^2/d$ factors.

Put $e_{\rm ref}=\|\mathcal A(\Theta_{\rm ref})-\overline{\mathcal A}\|$ and let $S_{\rm ref}$ be the reference row mass. Independent contributions are unbiased in sum. Using $\mathbb E\xi_l^2\le3$ and $\|\psi_u\|_2=1/\mu$ gives
$$
 \mathbb E e_{\rm ref}(t)^2\le3d^{2C_4}/(m\mu^2),\qquad
 \mathbb E\left[e_{\rm ref}(t_0)+\int_0^{t_0} e_{\rm ref}\right]
 \le C(1+t_0)d^{C_4}/\sqrt m .
 \tag{69}
$$
With failure probability at most $2/(dm)$ by variance, $\sum_l\xi_l/m\le2$, so $S_Z(0)\le2S_0$ and $\sup S_{\rm ref}\le2d^{C_4}$. Also $S_{\rm ref}\le S+e_{\rm ref}$ by the mean. By Markov's inequality the random sum in the second expectation in (69) is at most $d^{C_4+2-P/2}$ with probability tending to one.

Let $J_0=\|\Theta-\Theta_{\rm ref}\|$. By `PROOF.md` (16) and differentiation of $|z|z$, $\|D\mathcal A\|\le C(1+\sqrt{S_Z})$. Segment integration bounds the output difference by $C(1+\sqrt{S_{\rm ref}}+J_0)J_0$. With the continuum residual fixed, the row field is Lipschitz with constant $C(S+\Lambda)$ by (12) and degree one radial extension through zero. The remaining force is bounded by the derivative norm times the sum of the output difference and $e_{\rm ref}$. Thus until $J_0=1$, including the upper derivative at zero,
$$
 J_0'\le C(1+\Lambda+S+S_{\rm ref})J_0+
 C(1+\sqrt{S_{\rm ref}})(e_{\rm ref}+d^{-H_0}).
 \tag{70}
$$
The clock change costs a fixed factor. Use $\int S_{\rm ref}\le\int S+\int e_{\rm ref}$ in the exponential and the supremum bound only in the forcing. For $\int e_{\rm ref}\le1$ integration gives
$$
 \sup J_0\le d^{C_5}\left(\int_0^{t_0}e_{\rm ref}+t_0 d^{-H_0}\right),
 \qquad C_5=C_5(k,\kappa).
 \tag{71}
$$
Choose $\min(P/2,H_1)>C_5+3C_4/2+6$. This excludes contact and gives $J_0=o(d^{-C_4/2})$. The endpoint output error tends to zero and the continuum residual there is bounded. The event involves only the initial draws and imposes no pairing on perturbed paths. For fixed data on a fixed interval the bounds in (68) are finite, and (69) tends to zero with width. The same stopped comparison with zero error proves the last assertion. $\square$

**Proposition 16 (population convergence).** The population conclusions of Theorem 1 hold.

**Proof.** By `PROOF_FIXED_WEIGHTS.md` Lemma 17, equations (66), (67), exact finite population flows are global and unique. There are $\epsilon_*,\gamma_*>0$ depending only on $k,\kappa$ such that
$$
 \|\nabla\mathcal L\|\ge\gamma_*\mathcal L^{3/4}
 \quad(\mathcal L\le\epsilon_*).
 \tag{72}
$$
This uses the theorem of `PROOF_THRESHOLD_WEIGHTS.md`, proved through its (1), for the actual unshifted absolute target at weights in (5), without a separation condition. For ReLU, $\mathcal L$ is one quarter of the absolute loss plus $|\mathbf z_{\rm odd}|^2/2$. The coefficient gradient is $\mathbf z_{\rm odd}$ and the odd row gradient norm is at most $\sqrt{S_Z}|\mathbf z_{\rm odd}|$, so (66) gives the same fixed rank conclusion.

By Proposition 14 and Lemma 15 the loss at $t_0$ tends to zero in probability, hence is below $\epsilon_*/2$ with probability tending to one. From any physical time $s_0$ in the sublevel differentiate $\mathcal L^{-1/2}$ and $-\mathcal L^{1/4}$ while the loss is positive. Their derivatives are at least $\gamma_*^2/2$ and $\gamma_*\|\dot\Theta\|/4$, respectively. Thus the remaining length is finite and
$$
 \mathcal L(s)\le
 [\mathcal L(s_0)^{-1/2}+\gamma_*^2(s-s_0)/2]^{-2}\quad(s\ge s_0),
 \tag{73}
$$
with zero continued at zero. Completeness, continuity and full Gaussian support give parameter convergence to an exact fit. For sufficiently large fixed $d$ the continuum loss is strictly below threshold at $t_0$. Use Lemma 15 at this and any fixed later time as width tends to infinity. Joint convergence in probability passes (73) to the deterministic continuum values by continuity. Now let the later time tend to infinity. $\square$

**Proposition 17 (empirical training).** The finite sample and full batch conclusions of Theorem 1 hold.

**Proof.** Take $m=\lceil d^P\rceil$ and choose
$$
 T>2+3A/2,\qquad H_0\ge H_1,\qquad 2H_0>T+5,\qquad H_0>2+3A/4 .
 \tag{74}
$$
First consider (67) through $d^T$ on the event in Lemma 15. As in `PROOF_FIXED_WEIGHTS.md` Lemma 19,
$$
 \dot{\mathcal L}\le-\tfrac12\|\nabla\mathcal L\|^2
                      +\tfrac12 d^{-2H_0}(S_Z+1).
 \tag{75}
$$
Initially $\mathcal L(0)\le C(S_0+\Lambda)^2$ by (66) and the initial mass bound. Up to first contact with $\mathcal L(0)+1$, (66) gives $S_Z+|\mathbf b-\mathbf b_0|=O(d)$. The possible increase $O(d^{T+1-2H_0})$ excludes contact, also on paths defined only up to any earlier stopping time. At $s=t_0/(\ell^2\mu^2)$ the loss is at most $\epsilon_*/2$ by Proposition 14 and Lemma 15. Put $a_0=d^{-A}/2$. On $a_0\le\mathcal L\le\epsilon_*$, (72), (74) give $\|\mathfrak e\|\le\gamma_*a_0^{3/4}/2$ and therefore $\dot{\mathcal L}\le-\gamma_*^2 a_0^{3/2}/2$. Integration prevents upward excursions and forces the lower level within $O(a_0^{-3/2})$ additional time. Thus the loss is at most $a_0$ throughout $[d^T-1,d^T]$.

Both empirical inclusions have global solutions by `PROOF_TWO_WEIGHTS.md` Lemma 18. Its argument uses only finite data and the model form. The finitely many cells of preactivation signs have incident gradients extending to the boundary, with zero row derivatives at zero. Their convex hull lies in the compact convex formal slope set by affinity in slopes. Both sets have closed graphs and are locally bounded, so the local existence argument by Euler polygons applies. Along absolutely continuous paths each preactivation derivative vanishes almost everywhere on its zero set. Thus all allowed slopes give the chain rule $\dot{\mathcal L}_N=-\|\dot\Theta\|^2$ along solutions, bounding length through $s$ by $\sqrt{s\mathcal L_N(0)}$ and giving continuation.

For clarity we record the uniformity of `PROOF_FIXED_WEIGHTS.md` Lemma 20, equations (79) to (81). In the region $S_Z+|\mathbf b-\mathbf b_0|\le d^4$ the sum of absolute feature coefficients in the residual is at most $S_Z+2\Lambda+|\mathbf b-\mathbf b_0|$ after combining the linear terms. Take $K_1>H_0+10$. The product estimate of `PROOF_TWO_WEIGHTS.md` Lemma 19, equations (40) to (42), gives empirical errors at most $d^{-K_1}$ for products of a unit absolute, positive part or linear feature, a unit linear form and an allowed slope in any unit direction, including constant slope one. This event has probability $1-o(1)$ for all prefixes starting at $\lceil d^{2K_1+16}\rceil$ simultaneously. It concerns only the Gaussian observations and includes independent legal choices at zeros. A row derivative against a unit increment $v$ is
$$
 |z|\big[(u\cdot v)\Phi(u^TX)+(v^TX)\Phi'(u^TX)\big],
 \tag{76}
$$
where $\Phi$ is the activation and $\Phi'$ the chosen slope. Since $\Phi(u^TX)=(u^TX)\Phi'(u^TX)$ even at zero, the product estimate gives for every $g_N\in\mathcal G_N$
$$
 |(g_N-\nabla\mathcal L)_l|\le d^{-H_0-2}|z_l|,\qquad
 |(g_N-\nabla\mathcal L)_{\mathbf b}|\le d^{-H_0-2}.
 \tag{77}
$$
Only $\Lambda\le k\kappa$ enters this step, with no union over parameters or widths.

For two parameters in the region at distance $D_2$, with population gradients $g_{\rm pop},\widetilde g_{\rm pop}$, there is a width independent polynomial $Q_2$ in $d$ such that
$$
\begin{aligned}
 |(g_{\rm pop})_l|&\le Q_2|z_l|,\qquad |(g_{\rm pop})_{\mathbf b}|\le Q_2,\\
 |(g_{\rm pop}-\widetilde g_{\rm pop})_l|
 &\le Q_2(|z_l-\widetilde z_l|+|\widetilde z_l|D_2),\qquad
 |(g_{\rm pop}-\widetilde g_{\rm pop})_{\mathbf b}|\le Q_2 D_2 .
\end{aligned}\tag{78}
$$
Indeed the pointwise residual is bounded by the coefficient sum above times $|X|$ and its change by $C(1+d^2)D_2|X|$ by the Cauchy-Schwarz inequality. In (76) the derivative change costs $C|X|$ times row distance plus $C|X|$ times the smaller length on sign disagreement. For nonzero rows disagreement has probability the angle divided by $\pi$, independently of $|X|$, and the smaller length times the chord is at most the row distance. Integrate with $\mathbb E|X|^2=d$ to get (78), as in `PROOF_TWO_WEIGHTS.md` Lemma 20, equation (43).

Intersect the observation event with the event of Lemma 15. Up to first exit from the region every empirical flow satisfies (67) by (77), and the $O(d)$ bound from (75) prevents exit. At grid points (77), (78) and $S_Z\le d^4$ bound $Q_2$, total speed and row speed divided by nonzero starting row length by $d^{p_0}$ for some fixed $p_0$. Zero rows have zero step. Choose
$$
 C_{\rm s}\ge2K_1+16,\qquad C_{\rm s}>2p_0+H_0+4 .
 \tag{79}
$$
On a linear interpolation segment the displacement is at most $d^{-C_{\rm s}+p_0}$ and per row at most this times starting length. Row lengths stay within a factor two. Up to exit, (78) bounds the change in gradient by $2d^{-C_{\rm s}+2p_0}$ times starting length for rows and $d^{-C_{\rm s}+2p_0}$ for the coefficient. Since $2d^{-H_0-2}+4d^{-C_{\rm s}+2p_0}\le d^{-H_0}$, (67) holds and again (75) excludes exit. Interpolate through the first grid point at or beyond $d^T$ and restrict to the horizon. The floor index in Theorem 1 is within the final unit of physical time. The event covers both models and all stated prefixes and choices. This proves Proposition 17 and completes Theorem 1. $\square$

## 7. Order of constants

| Order | Constants | Choice and dependence |
|---|---|---|
| 1 | $k,\kappa$ | Fix the rank and weight bound. The starting factors $c_1,c_2$ in (5) may affect dimension thresholds. |
| 2 | $C_4,C_5,P,H_1,\epsilon_*,\gamma_*$ | Use (68), (71), then $\min(P/2,H_1)>C_5+3C_4/2+6$ and (72). Only $k,\kappa$ enter. |
| 3 | $h_{\rm cap},\delta_n,\sigma_{\rm cap}(n),\varepsilon_{\rm gap}(n)$ | At each new count choose the scale in (32), (33), then the residual tolerance and positive margin. Decrease the energy threshold in (35) using (37) to (39). |
| 4 | $c_0,\delta,\sigma,\eta,C_0,L_j$ | In each extracted passage choose the ratio cutoff, the growth bound in (52) and strip coefficient $C_0>4\kappa$. Choose the moment and energy tolerances, then the delay in (42), then $L_j$ in Lemma 11. These local choices may depend on the sequence. |
| 5 | $m_{\rm aux},\rho,G$ | Use $m_{\rm aux}>2K_{\rm lines}\kappa^2$ in Lemma 12. Choose $\rho$ for $2k$ and then $G>\rho$ for $k$ by Lemma 13. Both depend only on $k,\kappa$. |
| 6 | $q,\theta$ | Fixed cap parameters enter the offsets in Proposition 14. |
| 7 | $A,T,H_0,K_1,p_0,C_{\rm s}$ | Given $A$ use (74), then $K_1>H_0+10$, the speed bound after (78) and (79). These powers depend only on $k,\kappa,A$. |

