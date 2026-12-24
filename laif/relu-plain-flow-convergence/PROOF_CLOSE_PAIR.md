# Convergence for one or two new lines

The energy decreases along the flow. If its limit were positive, the incoming Gaussian law would force every new coordinate to occur in every limit state, and would give at least one limit with nonnegative excess mass. This settles the case of one line. For two lines the main difficulty is that the limit states could form a continuum. We show that each would have to admit a critical zero with singular Hessian. An equation on the boundary circle then prevents the radial curvature at either pole from passing through zero on this connected set. Both poles would attract nearby directions, and their combined mass growth would contradict bounded mass.

## 1. Statement

Let $n\in\{1,2\}$ and let $d$ be a nonnegative integer. Take mutually orthogonal lines with unit representatives $e_i$ for the new lines ($1\le i\le n$) and $e_l^{\mathrm o}$ for the old lines ($1\le l\le d$). Identify their spans with coordinate spaces in their orthogonal sum. Write $\pi_i$ and $\pi_l^{\mathrm o}$ for the probability measures giving equal shares to the two poles of the respective lines. The common new weight is $a>0$, the old weights are $a_l\ge a$, and the reserve is any finite $b\ge0$. Put
$$
 N=na+b,\qquad
 M_*=\sum_l a_l\pi_l^{\mathrm o}+a\sum_i\pi_i+b\delta_0 .
 \tag{1}
$$
The point $0$ denotes zero projection. The new closed unit ball is identified with the hemisphere $\mathbb S^n_+=\{u=(x,y):x\in\mathbb R^n,\ |x|^2+y^2=1,\ y\ge0\}$. Thus $0$ lifts to $(0,1)$. Write $\nabla_s$ for the spherical gradient on the full unit sphere, extending functions of $x$ evenly across $y=0$. Derivatives in $x$ alone are Euclidean. At the boundary, first derivatives in $x$ mean their continuous limits from the interior, using $J'(\pm1)=\pm\alpha$.

For projected points $X,V$ in the unit ball of the orthogonal sum use the kernel
$$
 \begin{split}
 \alpha&=\pi/2,\qquad \beta=\alpha-1,\qquad
 \mathsf K(X,V)=1+J(X\cdot V),\\
 J(q)&=\sqrt{1-q^2}+q\arcsin q-1,\qquad
 U(q)=\arcsin(q)/q,\quad U(0)=1 \qquad (|q|\le1).
 \end{split}\tag{2}
$$
Only projected coordinates enter the product, even for a point paired with itself. For the numerical margins below, the inscribed and circumscribed regular hexagons of the unit circle give $3<\pi<2\sqrt3<7/2$, using $48<49$ for the last comparison. Thus $1/2<\beta<3/4$ and $4\beta>2$.

At time $t$ let $m_l$ be the mass on old pair $l$ and let the student measure be $M=\sum_l m_l\pi_l^{\mathrm o}+\nu$, where $\nu$ is a finite positive measure on the new ball invariant under each coordinate reflection. Write $R=\nu(1)$ for its mass, $S=R+\sum_l m_l$ and $c=S-N-\sum_l a_l$. The energy and potential are
$$
 E=\tfrac12\iint \mathsf K(X,V)\,d(M-M_*)(X)\,d(M-M_*)(V),
 \qquad h(X)=\int\mathsf K(X,V)\,d(M-M_*)(V).
 \tag{3}
$$
We use $h$ also for its lift. On the new ball and the old poles respectively,
$$
 \begin{aligned}
 Q(x)&=\int J(x\cdot v)\,d\nu(v),&
 f(x)&=a\sum_iJ(x_i)-Q(x),\\
 h(x)&=c-f(x),& h_l^{\mathrm o}&=c+\beta(m_l-a_l).
 \end{aligned}\tag{4}
$$
Here $v$ denotes a new projected source. Define
$$
 B_i=\int v_i^2\,d\nu,\qquad F_i=a-B_i,\qquad
 D_i=f(e_i),\qquad H_i=\alpha a-\int v_i\arcsin v_i\,d\nu .
 \tag{5}
$$
In particular the new pole values of $h$ are $c-D_i$.

Let $g=(g_1,\ldots,g_n)$ have independent standard normal coordinates with law $\mathbb P$. Choose $0<\lambda_i\le1$ with $\max_i\lambda_i=1$. An entire solution here consists of differentiable positive old masses and measurable labelled characteristics $u(t,g)=(x(t,g),y(t,g))\in\mathbb S^n_+$, $w(t,g)>0$, defined for all real times, with $\sup_t S(t)<\infty$. At each time $\nu(t)$ is the image of $w(t,g)d\mathbb P(g)$ by $x(t,g)$ and has the reflection symmetries above. On a single set of labels of full probability the paths are differentiable in time, $y>0$ and (8) holds. With $p=x/y$, the flow equations hold at every time on this set
$$
 \begin{aligned}
 \dot u&=-\nabla_s h,\qquad
 \dot x=(I-xx^T)\nabla f,\qquad \dot y=-y\,x\cdot\nabla f,\\
 \frac{d}{dt}\log w&=4(f(x)-c),\qquad
 \frac{d}{dt}\log m_l=-4h_l^{\mathrm o}.
 \end{aligned}\tag{6}
$$
A dot means a time derivative and $I$ is the identity matrix. The two component equations express the spherical equation. Fields are evaluated at the current time. Require, as $t\to-\infty$, for some $\gamma>0$,
$$
 m_l\longrightarrow a_l,\qquad \nu\rightharpoonup N\delta_0,\qquad
 |c|+\max_i B_i=O(e^{\gamma t}).
 \tag{7}
$$
The arrow $\rightharpoonup$ means weak convergence against continuous tests. The incoming law for almost every label is
$$
 \lim_{t\to-\infty}e^{-at}p_i(t,g)=\lambda_i g_i,\qquad
 w(t,g)=N\exp\left(4\int_{-\infty}^t
       [f(s,x(s,g))-c(s)]\,ds\right).
 \tag{8}
$$

**Theorem 1.** For every choice of the data above, every such entire solution satisfies, as $t\to+\infty$,
$$
 \begin{gathered}
 E(t)\to0,\qquad m_l(t)\to a_l,\qquad
 \nu(t)\rightharpoonup a\sum_i\pi_i+b\delta_0,\qquad M(t)\rightharpoonup M_*,\\
 \|h(t)\|_{C^2(\mathbb S^n_+)}+\|f(t)\|_{C^2(\mathbb S^n_+)}\to0,
 \qquad h_l^{\mathrm o}(t)\to0,\quad c(t)-D_i(t)\to0,\quad D_i(t)\to0 .
 \end{gathered}\tag{9}
$$
The $C^2$ norms use the spherical lifts. In particular the lifted $Q$ converges in $C^2$ to $a\sum_i J(x_i)$. The assertion assumes the entire solution and requires no symmetry interchanging the new coordinates.

## 2. Energy and limits

Divide all weights, masses, $w$ and potentials by $a$, and energy by $a^2$. Replace time by $at$. Equations (1) to (8) then have $a=1$, with the same incoming factors and decay exponent $\gamma/a$. We use these units until the end. Constants denoted by $C$ may vary and may depend on the fixed data and mass bound.

**Lemma 2.** On sets of bounded mass the lifted potential depends continuously in $C^2$ on the weak state $(\nu,(m_l)_l)$. Its derivatives through order two are uniformly Lipschitz in smooth local charts on compact subcharts. The energy is nonnegative and
$$
 \begin{aligned}
 2E&=\int h\,d\nu+\sum_l(m_l-a_l)h_l^{\mathrm o}
       -\sum_i(c-D_i)-bc,\\
 \mathcal D:=-\dot E
    &=\int(4h^2+|\nabla_s h|^2)\,d\nu+4\sum_l m_l(h_l^{\mathrm o})^2 .
 \end{aligned}\tag{10}
$$

**Proof.** As in PROOF_FIXED_WEIGHTS.md, (10) and Lemma 3, lift a test and source to distinct extra coordinates, $(x,y,0)$ and $(v,0,\sqrt{1-|v|^2})$. Their scalar product is $q=x\cdot v$. If $\tau$ is the projection of the second vector on the tangent space at the first in the larger sphere, the spherical gradient of the kernel there is $\arcsin(q)\tau$ and the Hessian is
$$
 \tau\tau^T/|\tau|-q\arcsin(q) I_{\rm tan}.
 \tag{11}
$$
Indeed $J'=\arcsin$, $J''=1/\sqrt{1-q^2}$ in the open interval and $|\tau|=\sqrt{1-q^2}$. The quotient extends by zero and is Lipschitz by its bounded derivative off zero and integration along segments. Also $\arcsin q$ is $\alpha$ minus spherical distance. The continuous derivative formulae extend through coincidence and antipodal coincidence by integration along arcs. Restriction to the great test sphere gives joint Lipschitz bounds through two test derivatives in the lifted points. Finite nets in compact charts now give the asserted uniform convergence from weak convergence. The same argument applies to the lift on the full orthogonal sum.

Integration of the arcsine series gives, as in PROOF_FIXED_WEIGHTS.md, (11),
$$
 J(q)=\sum_{k\ge1}\eta_k q^{2k},\quad
 \eta_k=\frac{\binom{2k-2}{k-1}}{4^{k-1}(2k-1)2k},\qquad
 \sum_k\eta_k=\beta,\quad\sum_k2k\eta_k=\alpha .
 \tag{12}
$$
The endpoint sums follow by monotone convergence. With $\Delta=\nu-\sum_i\pi_i$, orthogonality and (3) give
$$
 2E=c^2+\beta\sum_l(m_l-a_l)^2+
 \sum_{k\ge1}\eta_k\left\|\int x^{\otimes 2k}\,d\Delta\right\|^2 ,
 \tag{13}
$$
using Euclidean tensor norms. The reserve has only the constant component. Pairing $h$ with $M-M_*$ gives the first identity in (10), since $h(0)=c$. Differentiating (3), the two variations agree by symmetry. In one slot the mass derivative contributes $-4h^2$ per unit mass and the motion contributes $-|\nabla_s h|^2$ on the new sphere. The old poles are fixed. All rates of logarithmic mass change and spherical speeds are bounded, so on compact time intervals a constant times the initial mass density dominates the differentiated integrands in each moving slot. This proves (10). $\square$

Let $E_\infty=\lim_{t\to\infty}E(t)$, and let $\mathcal K$ consist of all subsequential weak state limits at $+\infty$. A **critical zero** is any point of the new hemisphere where $h=\nabla_s h=0$, whether occupied or unoccupied. It is degenerate if the full spherical Hessian is singular, using reflection at the equator.

**Lemma 3.** The set $\mathcal K$ is nonempty, compact and connected. At every state in it the support of $\nu$ consists of critical zeros, all old masses are positive and, putting $L=1+d/\beta$,
$$
 m_l=a_l-c/\beta,\qquad R=N+Lc,\qquad
 2E_\infty=\sum_i D_i-Nc .
 \tag{14}
$$

**Proof.** For weak limits allow nonnegative old masses and the zero measure, retain the reflection symmetries and impose the bound $S\le C_*$ for a fixed $C_*>\sup_t S(t)$. These conditions are weakly closed, since reflections are continuous and mass is tested by the constant one. Use the distance given by the supremum of differences against tests with supremum norm and Lipschitz constant at most one on the hemisphere, plus Euclidean distance of the old masses. On a bounded mass set this metrizes weak convergence by finite uniform nets of these tests and uniform approximation of continuous functions by Lipschitz functions. For instance the infima of a continuous function plus increasing multiples of distance from the test point give such approximations. The closed bounded mass space is compact by diagonal extraction on a countable dense set of continuous tests and representation of the limiting positive functional by a measure (Riesz representation theorem, *Real and Complex Analysis*, third edition, Theorem 2.14). Finite nets above follow by rounding values on finite spatial nets, which also gives separability by taking all integer Lipschitz and norm bounds.

The trajectory is Lipschitz in this metric by (6) and bounded mass. Each closed tail is the closure of a connected continuous image. Their nested intersection is nonempty and compact, and connected since a separation by disjoint open neighbourhoods would contain a whole late tail by compactness, with that tail meeting both. This intersection equals $\mathcal K$ and the distance to it tends to zero. Thus a continuous strict inequality throughout $\mathcal K$ has uniform slack eventually.

By Lemma 2 both $E$ and $\mathcal D$ are continuous on this compact state space. Along the trajectory $\mathcal D$ is uniformly continuous and has finite integral on $[0,\infty)$ by (10), hence tends to zero. Otherwise disjoint intervals of fixed length would each contribute a fixed positive amount. At every limit $E=E_\infty$, and (10) gives the support assertion and $h_l^{\mathrm o}=0$ for surviving old masses.

By (12), $J(q)\le\beta q^2$ with strict inequality for $0<|q|<1$. On nonempty support $c=f(x)\le\beta |x|^2$. Equality at value $\beta$ would require a pole with $Q=0$, whereas a neighbourhood of a support pole contributes strictly positively to $Q$ there. For empty support, if $\mathcal I$ indexes the surviving old masses then
$(1+|\mathcal I|/\beta)c=-N-\sum_{l\notin\mathcal I}a_l$.
Thus eventually $c\le\beta-\epsilon$ for some $\epsilon>0$. From then on, whenever $m_l\le\epsilon/(2\beta)$, $h_l^{\mathrm o}\le-\epsilon/2$ even for $a_l=1$. Any mass below the threshold grows at logarithmic rate at least $2\epsilon$ until it reaches the threshold, and no mass can cross down through it. All survive. Their value equations, the definition of $c$ and (10) give (14). $\square$

By (13), zero energy forces every old mass to equal its weight, $c=0$ and the diagonal second and fourth moments of each new coordinate both to equal one. Thus $\int x_i^2(1-x_i^2)\,d\nu=0$ for every $i$. The ball constraint leaves only poles and zero. The second moments give unit mass per new pair and the total mass leaves $b$ at zero. Reflections fix the two shares. We call this state the fit.

## 3. Coordinate estimates and the incoming law

For each new index $i$ and $0\le z\le1$ define $\varphi_i$ below. When $j\ne i$ is another new index also define $K_{ji}$.
$$
 K_{ji}=1-\int\frac{v_j^2}{\sqrt{1-v_i^2}}\,d\nu,\qquad
 \varphi_i(z)=1-\int v_i^2\frac{U(zv_i)}{U(z)}\,d\nu .
 \tag{15}
$$
The quotient in $K_{ji}$ is extended by zero at $|v_i|=1$, since it is at most $\sqrt{1-v_i^2}$. In particular $K_{ji}\le F_j$. We call $0<|v_i|<1$ intermediate in coordinate $i$.

**Lemma 4.** For $x_i\ne0$ the following bounds hold. The logarithmic rate is taken where $y>0$.
$$
 \begin{aligned}
 F_i=\varphi_i(0)&\le D_i/\beta\le H_i/\alpha=\varphi_i(1),\\
 \frac{d}{dt}\log|p_i|=\frac{\partial_i f}{x_i}
 &\le U(x_i)\varphi_i(|x_i|)\le U(x_i)H_i/\alpha,\\
 \frac{\partial_i f}{x_i}&\le F_i+\beta x_i^2,\qquad
 0\le\frac{\partial_i Q}{x_i}\le\alpha\sqrt{RB_i}.
 \end{aligned}\tag{16}
$$
The first bound on the derivative quotient of $f$ is exact on its axis. If there is positive mass intermediate in $i$, both comparisons in the first line are strict and $\varphi_i'>0$ on $(0,1)$. Otherwise $\varphi_i$ is constant. At pole $i$ the spherical Hessian of $h$ is diagonal, with entries $H_i$ in the lift direction and $H_i-K_{ji}$ in direction $j$.

**Proof.** We give the coordinate argument of PROOF_FIXED_WEIGHTS.md, Lemma 4 and (45). Equation (6) gives $\dot p=\nabla f/y$. Expand $\partial_i Q=\int v_i\arcsin(x\cdot v)\,d\nu$ and average over independent signs. The absolute series converges since $\sum_j|x_jv_j|\le1$. After division by $x_i$ only even powers with nonnegative coefficients remain. The pure terms are $\int v_i^2 U(x_iv_i)\,d\nu$. This gives the first rate bound and, since $1\le U(q)\le1+\beta q^2$ by (12), the bound by $F_i+\beta x_i^2$. Reflecting the test in coordinate $i$ changes $\arcsin(x\cdot v)$ by at most the spherical distance $2\arcsin|x_i|$ between the tests, by (11) and its distance formula. Half the difference times $v_i$ integrates to $\partial_i Q$ by symmetry. Use $U\le\alpha$ and Cauchy-Schwarz to get the last bound.

For a series with positive coefficients, the derivative of its logarithm with respect to the logarithm of its positive argument is the mean degree under the normalized series terms. Another such derivative gives their variance, strictly positive for more than one degree. Thus $U(zv_i)/U(z)$ has strictly negative derivative for intermediate $v_i$ and $0<z<1$. Differentiation is uniform on compact subintervals. Applied to $J$ and using (12) at one, the same computation gives
$$
 qJ'(q)/\alpha\le J(q)/\beta\le q^2,
 \tag{17}
$$
strict in both places for intermediate absolute argument. Integration gives the first line of (16). At pole $i$ the scalar term of (11) in the Hessian of $h$ gives $H_i I_{\rm tan}$. The quotient term is zero in the lift direction. In direction $j$ it gives $\int v_j^2/\sqrt{1-v_i^2}\,d\nu-1=-K_{ji}$, with the zero convention of (11), since teacher $j$ contributes $-1$. Reflection removes all cross terms. $\square$

An open axis is the part of an axis with $0<|x_i|<1$. On its positive half
$$
 \frac{d}{dz}f(ze_i)=\arcsin(z)\varphi_i(z).
 \tag{18}
$$
If an open axis contains a support point at a limit, there is intermediate mass by the support property. Stationarity gives a root of $\varphi_i$ at that radius. By Lemma 4 this is the unique radius of an axial minimum, with positive second derivative. Integrating (18) on either side and using $f(0)=0$ yields
$$
 H_i>0,\quad F_i<0,\quad c<0,\quad D_i>c .
 \tag{19}
$$
In particular that axis cannot also carry a pole.

**Lemma 5.** Every neighbourhood of each new pole has positive mass at each finite time. At time zero, for some $\kappa_0>0$ and all sufficiently small $r_0>0$, the mass with $|p|\le r_0$ is at least $\kappa_0 r_0^n$.

**Proof.** Fix the field of the given solution. On any compact set of labels one can use a version of $p$ Lipschitz in $g$ at each finite time, including on coordinate faces. Indeed near $p=0$, substituting $x=p/\sqrt{1+|p|^2}$ in $\dot p$ gives linear part $(I-\operatorname{diag}(B_i))p$ and a remainder with derivative $O(|p|^2)$ by (12) and sign symmetry. In $\widehat p=e^{-t}p$ write the equation as $\dot{\widehat p}=\mathcal R(t,\widehat p)$. On a ball of radius twice the largest incoming norm plus one, $\mathcal R(t,0)=0$ and its Lipschitz coefficient is at most $C(\max_i B_i+e^{2t})$ for sufficiently negative $t$. By (7) take a common cutoff so the integral of this bound up to the cutoff is below $1/4$. The map
$$
 \widehat p\longmapsto(\lambda_i g_i)_i+
          \int_{-\infty}^{\,\cdot}\mathcal R(s,\widehat p(s))\,ds
 \tag{20}
$$
preserves the closed ball of bounded continuous paths of that radius in supremum norm. Its iterates converge by geometric summation to a unique fixed point, Lipschitz in the incoming vector by subtracting the two equations. Any given incoming path agrees sufficiently far back by the same uniqueness. Continuation gives agreement at all finite times. Indeed the spherical velocity is uniformly Lipschitz, so distances grow at most exponentially on finite intervals by the differential inequality for distance. The bounded rate $\dot y/y$ keeps $y$ uniformly positive on these intervals for the compact label set. Reflections, uniqueness forwards and backwards and the incoming limits preserve faces and signs. Formula (8) bounds weights above and below by positive constants there through any fixed time, since $|f|\le C|p|^2$ near zero and (7) holds.

Define $W$ on $(0,\infty)$ by $dW/d\log r_0=1/U(r_0/\sqrt{1+r_0^2})$ and $W(r_0)-\log r_0\to0$ at zero. This normalization exists by (12), and $W$ increases to infinity. On the $i$ axis (16) gives $\dot W=\varphi_i(|x_i|)\ge1-B_i$, so
$$
 W(|p_i(t,g)|)\ge\log|\lambda_i g_i|+t-\int_{-\infty}^t B_i(s)\,ds .
 \tag{21}
$$
Arbitrarily large finite labels on either half of the axis therefore reach any chosen cap at the specified time. Continuity and positive Gaussian density give positive weighted mass there. At time zero the zero label has $p=0$ and nearby $|p|\le C|g|$. The weight and density lower bounds give the second assertion. $\square$

## 4. Restrictions on the limit set

For the rest of the proof until the final contradiction suppose $E_\infty>0$. Say that pole $i$ is strictly stable at a state if $H_i>0$ and $H_i>K_{ji}$ for every $j\ne i$.

**Lemma 6.** If pole $i$ is strictly stable throughout $\mathcal K$, then
$$
 \limsup_{t\to\infty}\frac1t\int_0^t(D_i-c)\,ds\le0 .
 \tag{22}
$$
Moreover $B_j>0$ for every $j$ at every state of $\mathcal K$.

**Proof.** The pole is critical at all times by reflections. Lemmas 2 to 4 give a common cap and time $t_0$ after which the Hessian there is bounded below by $\kappa I$ for some $\kappa>0$. Integrating along geodesic radii gives $\dot{\mathrm{dist}}\le-\kappa\,\mathrm{dist}$ for distance to the pole under (6). The cap is invariant, and by the spatial Lipschitz bound and exponential contraction the integral of the absolute difference between the potential on such a path and at the pole is uniformly bounded. Its mass at $t_0$ is some $M_0>0$ by Lemma 5. Thus
$$
 R(t)\ge M_0\exp\left(4\int_{t_0}^t(D_i-c)\,ds-C\right)
 \qquad(t\ge t_0).
 \tag{23}
$$
Bounded mass proves (22).

At a limit put $B_\Sigma=\sum_i B_i$. The quadratic term of $Q$ in (12), with signs cancelling off-diagonal second moments, gives
$$
 Rc=\int f\,d\nu\le\beta B_\Sigma-\tfrac12\sum_i B_i^2
       \le\beta B_\Sigma-B_\Sigma^2/(2n)\le n\beta^2/2 .
 \tag{24}
$$
For $c\ge0$, (14) gives $R\ge n$, hence always $c\le\beta^2/2$. Write $\chi=x\cdot\nabla f$. On support,
$$
 \chi\le 2c+\alpha-2\beta
 \le\beta^2+\alpha-2\beta=1-\beta(1-\beta)<13/16<1 .
 \tag{25}
$$
The rational bound follows from $\beta(1-\beta)=1/4-(\beta-1/2)^2>3/16$. In $\chi-2f$ the student term is nonpositive by $qJ'(q)\ge2J(q)$, and the teacher sum is at most $(\alpha-2\beta)|x|^2$ by (12). For $x_j\ne0$ on support, stationarity requires $\chi=\partial_j f/x_j\ge1-\alpha\sqrt{RB_j}$ by (16). Thus sufficiently small $B_j$ forces $B_j=0$. The vanishing set is relatively open and closed, so if nonempty it is all of $\mathcal K$. Then $H_j=\alpha>1\ge K_{ij}$ and $D_j=\beta>c$ throughout, contradicting (22). $\square$

For $T\ge2$ set
$$
 P_i(t)=\int_0^t F_i(s)\,ds,\qquad
 \mathcal C(t)=\int_0^t c(s)\,ds,\qquad
 \mathcal A_T=\max_{i,\,0\le t\le T} P_i(t)\ge0 .
 \tag{26}
$$

**Lemma 7.** Some state in $\mathcal K$ has $c\ge0$, and $\mathcal K$ cannot be a singleton.

**Proof.** First, the two bounds $\mathcal C(t)\le C_0-\eta t$ for all $t\ge0$ with $\eta>0$, and $\mathcal A_T=o(T)$, are incompatible. Choose $0<\delta<4\eta/n$. Start at time zero with $|p(0)|\le e^{-\delta T}$. Until first contact with $|p|=1/T$, integrate (16) coordinatewise. For every $0\le t\le T$ up to contact,
$$
 |p(t)|\le\exp(-\delta T+\mathcal A_T+\beta/T).
 \tag{27}
$$
This excludes contact for large $T$. Then $\int_0^T|f|\,dt\le C/T$. By Lemma 5 and (6) the final log mass of these labels is at least $(4\eta-n\delta)T-O(1)$, a contradiction.

We next show that the bound on $\mathcal C$ alone forces $\mathcal A_T=o(T)$. For fixed $i$ take
$$
 1\le g_i\le2,\qquad |g_j|\le T^{-6}e^{-\mathcal A_T}\quad(j\ne i).
 \tag{28}
$$
Their time-zero mass is at least a fixed positive multiple of $(T^{-6}e^{-\mathcal A_T})^{n-1}$ by independence, the Gaussian density and the weight bounds in Lemma 5. There $p_i$ starts in a compact positive interval and the other ratios are $O(T^{-6}e^{-\mathcal A_T})$ by Lipschitz dependence and face invariance. Stop when any transverse magnitude reaches $T^{-3}$. Its growth factor up to that time and $T$ is at most $\exp(\mathcal A_T+\beta T^{-5})$ by (16). Thus no stop occurs for large $T$, and the transverse ratios remain $O(T^{-6})$.

Put $\xi=\log p_i$ and $z(\xi)=e^\xi/\sqrt{1+e^{2\xi}}$. Deleting the transverse ratios moves the normalized vector $(p,1)/\sqrt{1+|p|^2}$ by $O(T^{-3})$ uniformly, since the norm before normalization is at least one. This costs $O(T^{-3})$ also in $f$ and $\dot\xi$. For the latter, $\dot\xi=\dot x_i/x_i-\dot y/y$. Each quotient extends to a uniformly Lipschitz function on the sphere. Near its zero face use the corresponding coordinate as a chart variable. The velocity component vanishes on that face, so its quotient is the average of its first derivative on the coordinate segment from the face. This derivative is Lipschitz by Lemma 2. Away from the face division is regular. Now use (16) on the axis and $J(zv_i)\le v_i^2J(z)$ from (12) to obtain
$$
 \dot\xi/U(z)\ge F_i-O(T^{-3}),\qquad f\ge J(z)F_i-O(T^{-3}).
 \tag{29}
$$
Take a primitive $\mathcal V'(\xi)=(\beta-J(z(\xi)))/U(z(\xi))$. It is nondecreasing and bounded above since its derivative is $O(e^{-2\xi})$ at $+\infty$ by bounded $J'$ and $1-z=O(e^{-2\xi})$. Its initial values are bounded below. Multiply the first inequality by $\beta-J(z)\ge0$ and add the second. Integrating $f+\dot{\mathcal V}\ge\beta F_i-O(T^{-3})$ in (6) and comparing the resulting mass with the total bound gives, for every $0\le t\le T$,
$$
 4\beta P_i(t)-4\mathcal C(t)
 \le(n-1)\mathcal A_T+6(n-1)\log T+O(1).
 \tag{30}
$$
At a maximizing index and time in (26), $\mathcal C(t)\le C_0-\eta t$ therefore yields $\mathcal A_T=O(1+\log T)$ since $4\beta>2\ge n-1$. If all limits had $c<0$, compactness would give just this bound on $\mathcal C$, contradicting (27).

For a singleton the state would converge. At that limit a positive maximum $D_i$ would give
$H_i\ge\alpha D_i/\beta>D_i/\beta\ge F_j\ge K_{ji}$ for every $j\ne i$, and $H_i>0$. Also $Nc\le nD_i-2E_\infty$ implies $D_i>c$, contrary to (22). For a nonpositive maximum, (14) gives $c<0$ and (16) gives all $F_i\le0$ at the limit. Then $\mathcal C(t)\le C_0-\eta t$ and for every $\epsilon>0$, $\mathcal A_T\le C_\epsilon+\epsilon T$ by convergence. Again (27) gives a contradiction. $\square$

**Corollary 8.** For $n=1$ the limiting energy is zero. For $n=2$ under the positive energy supposition, every limit with $c\ge0$ has a support point with both coordinates nonzero.

**Proof.** Take a limit with $c\ge0$, available by Lemma 7. If all support lies on the axes, (19) excludes open axes and Lemma 6 requires every pole pair. Each pair has mass $1-c/\beta$ by its value equation. Support at zero implies $c=0$ directly. Otherwise $n(1-c/\beta)=n+b+Lc$ by (14), again forcing $c=0$. The remaining mass is $b$ at zero, a fit. This contradicts positive limiting energy and exhausts the possibilities for one line. $\square$

## 5. A finite-dimensional power estimate

We give the analytic estimate needed for a finite collection of rows. The preliminary decomposition uses only local analytic functions. For local level coordinates we use the implicit function theorem (*Principles of Mathematical Analysis*, third edition, Theorem 9.28). For the classical complex variable facts used here, see *Complex Analysis*, third edition, McGraw-Hill, 1979, Chapters 4 and 8, on the argument principle, removable singularities and analytic continuation along paths.

**Lemma 9.** Let $\mathscr A$ be real analytic near a point $\zeta_*$ of a finite-dimensional Euclidean space. For some $1/2\le\vartheta<1$ and $C<\infty$ one has near that point
$$
 |\mathscr A(\zeta)-\mathscr A(\zeta_*)|^\vartheta
       \le C\|\nabla\mathscr A(\zeta)\| .
 \tag{31}
$$

**Proof.** We first prove a local fact about finitely many real analytic functions near $(0,\zeta_0)$ in the variables $(s,\zeta)$. In a neighbourhood on the side $0<s<\epsilon$ there is a finite decomposition into smooth pieces with constant signs for these functions, allowing zero as a sign. Each piece projects submersively onto $(0,\epsilon)$, has fibres connected by piecewise smooth paths and admits a section given by convergent power series in $s^{1/m}$ for a positive integer $m$. It suffices that the pieces cover a smaller neighbourhood on that side.

Induct on the number of spatial variables. For $s$ alone the first nonzero Taylor coefficient determines each nonzero germ's sign. In the induction step centre the spatial variables at $\zeta_0$, omit identically zero germs and divide each remaining germ by the highest power of $s$ dividing it. Its restriction to $s=0$ is now a nonzero germ. Choose a last spatial direction on which all the leading homogeneous parts of these restrictions are nonzero. Their product is a nonzero polynomial. Denote the last coordinate by $\zeta_{\rm last}$ and call the other variables, including $s$, the base.

A germ nonzero at the centre stays nonzero locally. For each of the others, complexify the convergent series and choose a common small circle in $\zeta_{\rm last}$ centred at zero so that at the base centre the only enclosed zero is zero and the contour is free of zeros. The contour remains free of zeros for nearby base parameters. The argument principle fixes the number of enclosed zeros with multiplicity. For a germ $\mathscr B$, the contour integrals
$$
 \frac{1}{2\pi\mathrm i}\oint
 \zeta_{\rm last}^{\,k}\frac{\partial_{\zeta_{\rm last}}\mathscr B}{\mathscr B}
 \,d\zeta_{\rm last}
 \tag{32}
$$
are their power sums, analytic in the base. Hence the monic polynomial with these roots has analytic coefficients, real for real parameters by conjugation. Indeed the elementary symmetric coefficients are obtained successively by comparing coefficients in the logarithmic derivative of the product of the linear factors. Shrink the base so all roots lie within half the circle radius, using the same count on a smaller circle. Use the open real interval of the original radius in the last coordinate.

For the product polynomial $\mathscr P$ of positive degree take as base functions all minors of the Sylvester matrix of $\mathscr P,\mathscr P'$ in the last coordinate. Its nullity is the degree of their greatest common divisor. In fact in a relation $U_1\mathscr P+U_2\mathscr P'=0$ with degrees respectively less than $\deg\mathscr P'$ and $\deg\mathscr P$, cancellation of the common divisor leaves relatively prime factors. The two coefficients are then multiples of the opposite reduced factors with opposite signs, with common multiplier of degree less than the cancelled degree. Thus on each base piece from the induction the number of distinct complex roots, the degree minus this nullity, is fixed.

Locally separate those roots by small disjoint circles. Each retains its multiplicity count, and none can split since their distinct number is fixed. Each is smooth on the piece by its contour mean from (32). Real branches remain real by conjugation. Membership in each factor is locally constant by the same contour counts. The base piece is path connected by its section and fibre paths. Thus the ordered real roots give global graphs there. Cut the last interval into those graphs and the intervening open strips, using its endpoints as outer bounds. When there are no polynomials use just the interval. Graph and interval parametrizations preserve submersion and the fibre path property. On each graph each germ either vanishes throughout or is nowhere zero by membership in the corresponding polynomial. On strips every retained germ is nonzero. Connectedness thus gives constant signs.

Over a base section the coefficients are analytic in one parameter after the fractional power substitution. In a sufficiently small punctured complex disc the distinct count is again constant. Indeed minors vanishing identically on the positive section vanish as germs, and the other analytic germs have no zeros sufficiently near zero except possibly at zero. The contour means now give local holomorphic roots. Continuation around the puncture permutes finitely many branches. A further power substitution of degree the order of this permutation gives single-valued branches, since loops in the punctured disc are generated up to homotopy by one circuit. These roots are bounded and extend holomorphically at zero. On the positive interval the ordered real roots therefore give sections in convergent fractional powers, and midpoints give sections of the strips. This completes the induction.

Now write $\mathscr F=\mathscr A-\mathscr A(\zeta_*)$, $\mathscr G=\|\nabla\mathscr A\|^2$. Minimize $\mathscr G$ on each nonempty level $\mathscr F=\pm s$, $s>0$, in a small closed ball about $\zeta_*$ contained in the analytic domain. Each minimizer meets one of two analytic sign conditions including the level equation. In the interior $d\mathscr F,d\mathscr G$ have rank at most one. On the boundary their restrictions to the tangent sphere have rank at most one, expressed by adjoining the radial normal and imposing rank at most two. Indeed when the restricted level differential is nonzero, the derivative of $\mathscr G$ must vanish along its kernel by local level coordinates. When it vanishes the rank condition is automatic. The ranks are expressed by minors.

Apply the decomposition to these necessary conditions near each point at $s=0$ of the compact zero level in the ball. Finitely many such neighbourhoods suffice, and by compactness they contain all minimizers for sufficiently small $s$. Retain the pieces satisfying the conditions. On each, the level differential in space, restricted to the boundary sphere for a boundary piece, is nonzero because projection to $s$ is submersive and $\mathscr F=\pm s$. The rank condition therefore makes $d\mathscr G$ vanish along every fibre tangent. Fibre paths give constancy of $\mathscr G$ on each fibre. In particular its value at any minimizer there equals its value on the section $\zeta(s)$.

Convergent fractional powers give $\|\zeta'(s)\|\le Cs^{\delta_*-1}$ for some $\delta_*>0$. Differentiation of the level equation gives
$$
 1\le\sqrt{\mathscr G(\zeta(s))}\,Cs^{\delta_*-1}.
 \tag{33}
$$
Take the minimum of the finitely many positive exponents and $1/2$, for both signs. The resulting bound holds for the minimum on every occurring small level, giving (31) with exponent one minus this minimum. The zero level is immediate, as is the case of no small nonzero levels. $\square$

## 6. Reduction to finite rows

**Lemma 10.** If at a limit state all critical zeros are nondegenerate, then in a weak neighbourhood of that state
$$
 |E-E_\infty|^\vartheta\le C\sqrt{\mathcal D},
       \qquad 1/2\le\vartheta<1.
 \tag{34}
$$
Consequently, under the positive energy supposition every state in $\mathcal K$ has a degenerate critical zero.

**Proof.** We first describe the gradient in row variables. Let
$$
 \mathcal H=L^2(\mathbb P;\mathbb R^{n+1})\oplus\mathbb R^d,\qquad
 Z_{\rm row}=\big((\sqrt w\,u)(g),(\sqrt{m_l})_l\big).
 \tag{35}
$$
Allow unrestricted new rows $\mathbf z$ and old lengths $\mu_l$. For a nonzero row use $u=\mathbf z/|\mathbf z|$ on the full sphere with projected coordinate $x$. In the Hilbert sum of a constant coordinate, the Euclidean tensor spaces of (13) and $d$ old coordinates, put
$$
 \Phi(u)=(1,(\sqrt{\eta_k}x^{\otimes 2k})_{k\ge1},0).
 \tag{36}
$$
The old feature $\Phi_l^{\mathrm o}$ has constant entry one, zero tensors and $\sqrt\beta$ in old slot $l$ only. The output is the integral of $|\mathbf z|^2\Phi(u)$, taken as zero at a zero row, plus $\sum_l\mu_l^2\Phi_l^{\mathrm o}$. Subtract the fixed target output formed with (1), including $b\Phi((0,1))$, to get the residual. Its half squared norm is $E$ by (13), and pairing it with features gives the potentials. The same description applies to finite rows with counting measure.

The feature is Lipschitz on the sphere. Its squared difference at two points is the rectangular mixed difference of $\mathsf K$ since feature products equal the kernel. Integrate the test derivative difference along a shortest arc between the points. The source Lipschitz bound in Lemma 2 bounds this difference by $C$ times the same arc length, giving the square bound. For two nonzero rows with directions $u,\widetilde u$,
$$
 \min(|\mathbf z|,|\widetilde{\mathbf z}|)\,|u-\widetilde u|
       \le2|\mathbf z-\widetilde{\mathbf z}|.
 \tag{37}
$$
This follows by subtracting the lengths first. Spherical distance is at most $\alpha$ times chord length. Splitting the weighted feature difference into length change and direction change at the smaller mass, then integrating by Cauchy-Schwarz, bounds the output change by
$C(\|Z_{\rm row}\|+\|\Delta Z_{\rm row}\|)\|\Delta Z_{\rm row}\|$,
also for zero rows and old lengths.

For a fixed residual the row pairing is $|\mathbf z|^2h(u)$, with gradient
$$
 |\mathbf z|\big(2h(u)u+\nabla_s h(u)\big)
 \tag{38}
$$
and zero gradient at zero. Its derivative off zero is bounded on bounded mass sets by Lemma 2, since the directional derivative of normalization costs at most $1/|\mathbf z|$. Integration along segments, splitting at zero if necessary, gives a Lipschitz gradient and a quadratic Taylor remainder. The old gradient is $2\mu_l h_l^{\mathrm o}$. Integrate the remainders and add half the squared output change to obtain a quadratic remainder in $\mathcal H$. This proves Fréchet differentiability. The gradient is continuous by (37) and the same estimate for the kernel and its test gradient in the source, which controls field changes in $C^1$ on bounded sets. Equation (6) gives negative gradient flow in (35), with squared speed $\mathcal D$ by (10). Differentiation in $L^2$ follows by domination on each compact time interval by a constant times the row lengths at its start.

Fix the stated limit. Invertibility of the Hessian isolates each critical zero on the reflected sphere, so the closed set of zeros of $h,\nabla_s h$ is finite by compactness. About all such points on the hemisphere take disjoint small convex coordinate balls, using half balls with $y$ as a coordinate at the equator. For all weakly nearby states the coordinate Hessian in each ball differs from the central limiting matrix by less than half its least singular value by Lemma 2. Thus for chart coordinates $\varsigma,\widetilde\varsigma$ in that ball,
$$
 |\varsigma-\widetilde\varsigma|\le C|\partial h(\varsigma)-\partial h(\widetilde\varsigma)|.
 \tag{39}
$$
Indeed subtract the central matrix times the displacement from the gradient difference and integrate the matrix error along the segment. This also covers indefinite matrices. On the compact complement $4h^2+|\nabla_s h|^2$ has a uniform positive lower bound. Discarding that part costs $O(\mathcal D)$ mass.

For each ball of mass $M_{\rm ball}>0$ use one row of length $\sqrt{M_{\rm ball}}$ at the chart mean $\bar\varsigma$. Use a zero row for an empty ball and keep the old lengths. Within the ball,
$$
 \int|\varsigma-\bar\varsigma|^2\,d\nu
 =\frac{1}{2M_{\rm ball}}\iint|\varsigma-\widetilde\varsigma|^2\,d\nu\,d\nu
 \le C\int|\nabla_s h|^2\,d\nu
 \tag{40}
$$
by expanding the square and using (39) and equivalence of chart and spherical norms. There is no lower mass requirement. The resulting finite array need have no symmetry. Its energy $E_{\rm fin}$ satisfies
$$
 |E_{\rm fin}-E|\le C\mathcal D,\qquad
 \|\nabla E_{\rm fin}\|\le C\sqrt{\mathcal D}.
 \tag{41}
$$
In detail, the output change in feature norm and the field change in $C^1$ are $O(\sqrt{\mathcal D})$ by (40), Cauchy-Schwarz and the source Lipschitz bounds, including the discarded mass since $\mathcal D$ is bounded. Pairing the output change with the original residual integrates $h(\bar\varsigma)-h(\varsigma)$ in each ball. The linear Taylor terms at the mean cancel, and (40) and bounded $h$ on the discarded set give $O(\mathcal D)$. Adding half the squared output change proves the energy bound. At each mean the magnitude of the finite field and its gradient is bounded by the original magnitudes at a point in the ball plus $C(|\varsigma-\bar\varsigma|+\sqrt{\mathcal D})$. Square and integrate over the ball, then sum and use (10), (38) and (40). The old values change by $O(\sqrt{\mathcal D})$ as well, proving the gradient bound.

As the state tends weakly to the limit the finite rows converge to the corresponding limiting array of energy $E_\infty$. Indeed ball boundaries relative to the hemisphere have no limiting mass, so masses and chart first moments converge by continuous cutoffs. Vanishing masses give rows tending to zero regardless of direction. The limiting law is supported on the centres by Lemma 3.

We apply Lemma 9 to an analytic function of additional variables. Write each finite new row as a signed length times a sphere direction in local analytic coordinates, retaining the old length variables. For every occurrence of $J(q)$ in the finite energy, including self pairs, take a separate real angle $\psi$ and replace that occurrence by
$$
 \cos\psi+\psi q-1 .
 \tag{42}
$$
The resulting function is real analytic. On the graph $\psi=\arcsin q$ its value agrees with the original, its angle derivatives vanish and the derivative of (42) in $q$ is $J'(q)$, including at the endpoints. Hence the analytic gradient there has norm at most $C\|\nabla E_{\rm fin}\|$ by the bounded differential of the map from lengths and directions to rows on smaller charts. This uses only the first derivative of $J$ and no derivative of inverse sine. At zero radius the squared length makes the first variations in radius and direction zero.

The graph above a small closed array ball, with bounded signed lengths and all directions allowed at zero, is compact before choosing charts. The fibre over the limiting array has value $E_\infty$. Cover it by finitely many chart neighbourhoods from Lemma 9 and take the largest exponent, restricting energy differences to at most one. All lifts of sufficiently close arrays belong to the cover by compactness. Thus
$|E_{\rm fin}-E_\infty|^\vartheta\le C\|\nabla E_{\rm fin}\|$.
Using (41) and $\vartheta\ge1/2$ proves (34).

Finally on any stay in this neighbourhood with $E>E_\infty$,
$$
 -\frac{d}{dt}(E-E_\infty)^{1-\vartheta}
 \ge (1-\vartheta)\sqrt{\mathcal D}/C .
 \tag{43}
$$
Equality of $E$ with its limit gives a constant tail by (10) and the speed formula. Otherwise the remaining length during the stay from time $t$ is at most $C(E(t)-E_\infty)^{1-\vartheta}/(1-\vartheta)$. The weak metric of Lemma 3 is bounded by a constant times row distance on bounded sets by (37) applied to bounded Lipschitz tests and by the old length squares. Choose a metric ball of radius $\epsilon_*$ about the limit inside the neighbourhood. At a sufficiently late return within $\epsilon_*/3$ the distance cost before any exit is below $\epsilon_*/3$. Continuity precludes exit. Finite length and completeness of $\mathcal H$ give a row limit and hence a singleton weak limit, contradicting Lemma 7. This proves the last assertion of the lemma. $\square$

## 7. Geometry of the disc

We now have $n=2$. Use reflections to describe points in the closed positive quadrant. A mixed point has both coordinates positive there. Interior and circle refer to $|x|<1$ and $|x|=1$ respectively. At any mixed critical point both quotients $\partial_i f/x_i$ equal $\chi=x\cdot\nabla f$ by (6), and in the interior they vanish since $I-xx^T$ is invertible.

**Lemma 11.** For $x_j>0$ and the other index $i$,
$$
 \frac{\partial_j f}{x_j}\ge U(x_j)K_{ji}.
 \tag{44}
$$
At a limit with mixed support, $H_i>0$ implies strict stability of pole $i$. Mixed interior support implies both $H_i>0$.

**Proof.** Take nonnegative source coordinates by sign averaging. Let $A_+$ and $A_-$ be respectively the half sum and half difference of $\arcsin(x_iv_i+x_jv_j)$ and $\arcsin(x_iv_i-x_jv_j)$. Both are nonnegative. The half sum increases weakly in both products by differentiation, since the first argument has greater or equal absolute value, and by continuity at the boundary. Raise $x_i,v_j$ to $\sqrt{1-x_j^2},\sqrt{1-v_i^2}$ with $x_j,v_i$ fixed. Writing $v_i=\sin\omega$, $x_j=\sin\upsilon$ with angles in $[0,\alpha]$, the arguments become $\sin(\omega+\upsilon)$ and $\sin(\omega-\upsilon)$. Their inverse sines are at most $\omega+\upsilon$ and exactly $\omega-\upsilon$ respectively. Hence $A_+\le\arcsin v_i$. Since $\cos A_+\sin A_-=x_jv_j$ and $0\le A_-\le\alpha$, convexity of arcsine on $[0,1]$ gives
$$
 A_-\le \arcsin\left(\frac{x_jv_j}{\sqrt{1-v_i^2}}\right)
       \le \frac{v_j}{\sqrt{1-v_i^2}}\arcsin x_j
 \quad(v_i<1).
 \tag{45}
$$
For $v_i=1$ the product $v_j A_-$ is zero. Its integral is $\partial_j Q$, proving (44).

At a mixed support point with $H_i>0$ we have $\chi\le U(x_i)H_i/\alpha<H_i$ by (16) and $x_i<1$. If $K_{ji}\ge0$, (44) gives $\chi\ge K_{ji}$, and for negative $K_{ji}$ the conclusion is immediate. At a mixed interior support point $\chi=0$, and mixed mass makes $\varphi_i(|x_i|)<\varphi_i(1)$ for each coordinate. Equation (16) therefore gives both $H_i>0$. $\square$

**Lemma 12.** At a limit with mixed circle support and no mixed interior support, $D_j\ge c$ for each pole, with equality only at a critical zero.

**Proof.** Measure angle $\theta$ from pole $j$ towards pole $i$, so $(x_j,x_i)=(\cos\theta,\sin\theta)$, $0\le\theta\le\alpha$. Write $h_\circ$ for this restriction. An open $j$ axis source already gives $D_j>c$ by (19). Otherwise the only possible sources away from the circle are zero and a single radius $r$ on the open $i$ axis by (18). Its total mass is denoted by $m_{\rm ax}$, with $m_{\rm ax}=0$ and $r=1/2$ if absent. This radius, if present, is isolated in the folded support and carries an atom.

Push the full circle restriction of $\nu$ to angles modulo $\pi$, obtaining $\sigma$. Fold $\sigma$ by reflection to $[0,\alpha]$, obtaining $\rho$. Thus $\rho=2\sigma$ in the open quadrant and the folded atom at either endpoint equals the full projective atom there. The support of the circle restriction is contained in the full support. Here the possible interior sources form a finite set away from the circle, so all circle support points occur in this restriction.

If $h_\circ(0)=0$ the pole is critical by reflection. Otherwise there is no pole source there. The first folded circle support angle $\theta_*$ exists by compactness, belongs to $(0,\alpha)$ by mixed support, and $h_\circ(\theta_*)=h_\circ'(\theta_*)=0$. Define the periodic circle kernel of period $\pi$ by
$$
 \mathsf K_\circ(\theta)=1+J(\cos\theta)
       =\sin\theta+(\alpha-\theta)\cos\theta\quad(0\le\theta\le\pi).
 \tag{46}
$$
For $0\le\theta\le\phi\le\alpha$ the average of $\mathsf K_\circ(\phi-\theta)$ and $\mathsf K_\circ(\phi+\theta)$ is
$\sin\phi(\cos\theta+\theta\sin\theta)+(\alpha-\phi)\cos\phi\cos\theta$
by angle addition, also at endpoint sources. Integrate against $\rho$, subtract both teachers $\mathsf K_\circ(\theta)+\mathsf K_\circ(\alpha-\theta)$ and collect the constants. For $0\le\theta\le\theta_*$ this gives
$$
 \begin{aligned}
 h_\circ(\theta)&=A_\circ(\cos\theta+\theta\sin\theta)-H_j\cos\theta
 -(\sin\theta-\theta\cos\theta)+d_\circ+m_{\rm ax}J(r\sin\theta),\\
 A_\circ&=\int\sin\phi\,d\rho(\phi)-1\ge-1,\qquad
 d_\circ=c+2-\rho([0,\alpha]).
 \end{aligned}\tag{47}
$$
Indeed the remaining cosine coefficient is $\int(\alpha-\phi)\cos\phi\,d\rho-\alpha=-H_j$. In this gap without a starting pole source, for $0<\theta\le\theta_*$,
$$
 q_\circ(\theta):=\frac{h_\circ'(\theta)}{\sin\theta}
 =A_\circ\theta\cot\theta+H_j-\theta+
 m_{\rm ax}r\cot\theta\,\arcsin(r\sin\theta).
 \tag{48}
$$
The last term is nonincreasing. The factor $\theta\cot\theta$ decreases since $\sin\theta\cos\theta<\theta$. The factor $\arcsin(r\sin\theta)/\theta$ is nonincreasing by concavity of its numerator, whose second derivative is
$-r(1-r^2)\sin\theta/(1-r^2\sin^2\theta)^{3/2}$.

Subtract $q_\circ(\theta_*)=0$ and integrate against $\sin\theta$. Since $A_\circ\ge-1$,
$$
 \begin{aligned}
 -h_\circ(0)&\ge
 \int_0^{\theta_*}\sin\theta\,
   [\theta_*-\theta-\theta\cot\theta+\theta_*\cot\theta_*]\,d\theta\\
 &=(1-\tan(\theta_*/2))(\theta_*-\sin\theta_*)>0 .
 \end{aligned}\tag{49}
$$
The three contributions are $\theta_*-\sin\theta_*$, $1-\cos\theta_*-\theta_*\sin\theta_*$ and $\theta_*\cot\theta_*(1-\cos\theta_*)$. Both final factors are positive for $0<\theta_*<\alpha$. Since $h_\circ(0)=c-D_j$, this proves the inequality. Either index can be the starting pole for this same law. $\square$

## 8. The circle equation and its gaps

Keep the angular convention and measures of Lemma 12. For the next two lemmas assume there is no mass at zero, no open $j$ axis source and no mixed interior support. The remaining sources are the circle and the possible open $i$ axis pair of mass $m_{\rm ax}$.

**Lemma 13.** On $(0,\alpha)$ in distributions,
$$
 \begin{aligned}
 (\partial_\theta^2+1)^2 h_\circ&=\mathfrak g(\theta)+4\sigma,\\
 \mathfrak g(\theta)&=c+2-R+
 m_{\rm ax}\frac{(1-r^2)^2(1+2r^2\sin^2\theta)}
                  {(1-r^2\sin^2\theta)^{5/2}} .
 \end{aligned}\tag{50}
$$
The forcing $\mathfrak g$ is constant for $m_{\rm ax}=0$ and strictly increasing otherwise. The third derivative has one-sided traces with nonnegative jumps inside, and
$$
 h_\circ'''(0+)=2(\sigma\{0\}-1).
 \tag{51}
$$

**Proof.** Here $\sigma$ is the student measure on angles modulo $\pi$. The signed measure in PROOF_TWO_WEIGHTS.md, (15), corresponds for the circle terms to $\sigma-\delta_0-\delta_\alpha$. By (46), on $(0,\pi)$ one has
$(\partial_\theta^2+1)\mathsf K_\circ=2\sin\theta$ and
$\mathsf K_\circ'''=2\cos\theta+(\alpha-\theta)\sin\theta$.
The periodic extension is $C^2$ with third derivative jump four at zero. Thus its convolution with the circle measure contributes $4\sigma$, and the teachers contribute $-4\delta_0-4\delta_\alpha$ on the projective circle. The constant outside the kernels $1+J$ is $c+2-R$.

For the axial kernel put $q=r\sin\theta$, $s_r=\sqrt{1-q^2}$, $d_r=1-r^2$ and $\mathcal L=\partial_\theta^2+1$. From $q''=-q$, $(q')^2=r^2-q^2$ one obtains
$$
 \begin{aligned}
 \mathcal L(1+J(q))&=2s_r-d_r/s_r,\qquad
 \mathcal L s_r=d_r/s_r^3,\\
 \mathcal L(1/s_r)&=[1+r^2+(2r^2-4)q^2]/s_r^5 .
 \end{aligned}\tag{52}
$$
Substitution gives $d_r^2(1+2q^2)/s_r^5$ after two applications, proving (50) and the monotonicity. The fourth derivative is a finite measure locally also across the poles by the full equation. Hence the third derivative has a representative of bounded variation, obtained by integrating this measure and adding a constant. Its jumps are the atoms. At zero the jump is twice the right trace by reflection, giving (51). $\square$

Define the closed set of double zeros
$$
 Z_\circ=\{\theta\in[0,\alpha]:h_\circ(\theta)=h_\circ'(\theta)=0\}.
 \tag{53}
$$
It contains all folded circle support angles. A gap between consecutive members has no circle mass inside. We refer to the zero value and zero first derivative at both ends as clamped conditions.

**Lemma 14.** On a clamped gap $(\theta_0,\theta_1)$ of length $\ell=\theta_1-\theta_0$, the curvature $h_\circ''$ at either endpoint is a positive linear functional of the forcing on the gap. For unit forcing its value is
$$
 \mathcal B(\ell)=\frac{\ell-\sin\ell}{\ell+\sin\ell},
 \tag{54}
$$
strictly increasing for $0<\ell\le\alpha$. If $\mathfrak g$ is strictly increasing and either curvature is zero, then $\mathfrak g(\theta_0)<0<\mathfrak g(\theta_1)$. If the right curvature is zero in this case, $h_\circ'''(\theta_1-)>0$.

**Proof.** Use inward distance $\varpi$ from the chosen endpoint and denote the restriction and forcing in this coordinate by $\widetilde h_\circ,\widetilde{\mathfrak g}$. Let $K_2$ be the endpoint second derivative and $T_3$ the inward third trace. Set
$$
 G(\varpi)=\tfrac12(\sin\varpi-\varpi\cos\varpi),\qquad
 P(\varpi)=G'(\varpi)=\tfrac12\varpi\sin\varpi .
 \tag{55}
$$
Both solve the homogeneous fourth order equation with zero value and first derivative at zero. Their second and third derivatives there are respectively $(0,1)$ and $(1,0)$. Thus
$$
 \widetilde h_\circ(\varpi)=K_2P(\varpi)+T_3G(\varpi)
       +\int_0^\varpi G(\varpi-s)\widetilde{\mathfrak g}(s)\,ds .
 \tag{56}
$$
Differentiation verifies the equation and initial data. Uniqueness follows by solving the homogeneous second order equation twice with zero data. On intervals with interior mass, add the convolution with $4\sigma$ restricted to the interior in the same coordinate. Indeed $G$ extended by zero to negative arguments has third derivative jump one at zero, so applying the fourth order operator to this convolution gives exactly the measure. The added term has zero initial data, including the inward third trace since there is no initial atom in the restriction.

For $0<\varpi\le\alpha$, $G>0$ since $P>0$, and $k_\circ=G'/G$ strictly decreases since
$4(G''G-G'^2)=\sin^2\varpi-\varpi^2<0$.
Subtract $k_\circ(\ell)$ times the value condition from the derivative condition at $\ell$. This gives
$$
 \int_0^\ell G(\ell-s)[k_\circ(\ell-s)-k_\circ(\ell)]
                \widetilde{\mathfrak g}(s)\,ds
 = K_2[P(\ell)k_\circ(\ell)-P'(\ell)] .
 \tag{57}
$$
The bracket on the right is $-G(\ell)k_\circ'(\ell)>0$. The integral weight is strictly positive in the interior, proving positivity and the sign change assertion. For unit forcing $\int_0^\ell G=1-\cos\ell-\ell\sin\ell/2$. Solving (57) gives, with functions evaluated at $\ell$,
$$
 K_2=\frac{G^2-P\int_0^\ell G}{P^2-GP'}
     =\frac{(\ell-\sin\ell)^2}{\ell^2-\sin^2\ell}=\mathcal B(\ell).
 \tag{58}
$$
This increases strictly since $\sin\ell/\ell$ decreases, as seen from $G(\ell)>0$.

If the right curvature vanishes and $\mathfrak g$ strictly increases, measure inward from the right. Then $\widetilde{\mathfrak g}$ strictly decreases while $k_\circ(\ell-s)-k_\circ(\ell)$ strictly increases with $s$. Under the probability density proportional to $G(\ell-s)$ their covariance is strictly negative. Indeed it is half the integral over two independent draws of the product of the two differences, negative off the diagonal. All integrals exist since $Gk_\circ=G'$. Equation (57) gives zero mean product and the increasing factor has positive mean. Hence the mean forcing is strictly positive. In (56) at $\ell$ this forces $T_3<0$, that is, $h_\circ'''(\theta_1-)>0$. $\square$

## 9. A pole with zero radial curvature

**Lemma 15.** At a state of $\mathcal K$ with $H_j=0$ and $H_i\ge0$, there is mixed circle support. Every critical zero is nondegenerate except possibly at poles with vanishing $H$. At each such pole which is a critical zero, the angular second derivative is nonzero.

**Proof.** There must be mass intermediate in $j$. Otherwise $H_j=0$ gives unit mass at pole pair $j$, whence $D_j=c=0$. All other sources lie on the $i$ axis. By (19) and Lemma 6 there must be a second pole pair, of unit mass by its value equation, giving a fit by (14). With intermediate mass, (16) gives $F_j<0$, $D_j<0$ and
$$
 \partial_j f/x_j<0\qquad (0<|x_j|<1).
 \tag{59}
$$
This excludes open $j$ axis and mixed interior support. Intermediate mass therefore requires mixed circle support. By Lemma 12, $c\le D_j<0$, excluding zero. Lemmas 13 and 14 apply.

In the interior, (59) restricts every critical zero to the open $i$ axis. The axial second derivative of $f$ there is positive by (18) and strict increase with positive derivative of $\varphi_i$ from mixed mass. Its transverse second derivative is at most $F_j<0$ by passage to the face in (16), and the cross derivative vanishes by reflection. The projected coordinates are a smooth chart in the interior, and at a critical point the ordinary coordinate Hessian represents the spherical Hessian in that basis. At a mixed circle critical zero the lift curvature of $h$ is $\chi<0$ by (59), as follows by replacing $x$ by $\sqrt{1-y^2}\,x$ in $c-f$. The cross term vanishes by reflection in $y$. Poles with positive $H$ are strictly stable by Lemma 11. It remains to study angular curvature on $Z_\circ$.

First, the constant forcing in (50) when $m_{\rm ax}=0$ cannot be zero here. If it were and there were at least two double zeros, the field would vanish between the extreme double zeros. Indeed it vanishes on $Z_\circ$ and on each complementary gap the homogeneous clamped equation gives $\int(h_\circ''+h_\circ)^2=0$ by two integrations by parts, hence zero solution by the initial data. At both extremes the curvature is then zero by continuity. Any remaining outer interval from an extreme to a pole has solution $T_3G$ in distance from the extreme by (56). The pole derivative is zero by reflection and $G'>0$ at positive distance, forcing $T_3=0$. Vanishing on the whole quadrant excludes mixed circle mass by (50). If there is only one double zero, it must be mixed and all the mass folds to this angle $\theta_*$. Zero forcing would imply $R=2+c<2$. Yet (47) and (48) with $H_j=m_{\rm ax}=0$ give
$$
 R\sin\theta_*-1=A_\circ=\tan\theta_*,
 \qquad R=1/\sin\theta_*+1/\cos\theta_*>2 .
 \tag{60}
$$
This proves the exclusion.

If $0\in Z_\circ$, double zeros cannot accumulate there from the right. The one-sided Taylor expansion through order three, obtained by integrating the third derivative with its right trace, would give $h_\circ''(0)=h_\circ'''(0+)=0$. By (51) the pole would have unit mass, which together with mixed mass makes $H_j<0$. Hence a next double zero exists by closedness and mixed support. When $m_{\rm ax}>0$, the angular curvature at zero is $-K_{ij}>0$ by $K_{ij}\le F_i<0$ from (19). Otherwise the constant nonzero forcing gives nonzero curvature by Lemma 14 on this first gap. The same reasoning applies from the other pole if $H_i=0$ and $\alpha\in Z_\circ$, since then (19) excludes either open axis.

If $0\notin Z_\circ$, the least double zero $\theta_{\min}$ is mixed and at or before the first circle source. Formula (48) applies up to it, and
$$
 \frac{q_\circ(\theta)}{\theta\cot\theta}
 =A_\circ-\tan\theta+
      m_{\rm ax}r\,\frac{\arcsin(r\sin\theta)}{\theta}.
 \tag{61}
$$
Its derivative is at most $-\sec^2\theta$ by the concavity used in Lemma 12. Since $q_\circ(\theta_{\min})=0$, this gives
$h_\circ''(\theta_{\min})=\sin\theta_{\min}\,q_\circ'(\theta_{\min})<0$,
using left derivatives and $C^2$ continuity even at an atom.

Suppose some mixed double zero has zero curvature. There is a first such angle $\theta_z$, by restricting to the closed interval up to any candidate and using the nonzero curvature at $\min Z_\circ$. If there is an immediate predecessor in $Z_\circ$, Lemma 14 and exclusion of constant zero forcing show that $\mathfrak g$ strictly increases, $\mathfrak g(\theta_z)>0$ and $h_\circ'''(\theta_z-)>0$. The jump is nonnegative. Starting at $\theta_z$ with zero value, slope and curvature, formula (56) to the right gives a strictly positive field all the way to $\alpha$. Indeed the right trace multiplies $G>0$, the forcing is positive and the interior mass convolution is nonnegative. An atom at the final endpoint contributes zero to its value. This contradicts $h_\circ(\alpha)=c-D_i\le0$ by Lemma 12.

It remains possible that $\theta_z$ is accumulated from the left. Every earlier double zero is isolated, since an accumulation of double zeros forces zero curvature by differentiating $h_\circ'$ along them. Starting at the least double zero, take successive next zeros by closedness and isolation. They form an infinite sequence tending to $\theta_z$, since an earlier accumulation and an immediate predecessor are both excluded. If $\mathfrak g(\theta_z)>0$, then
$$
 h_\circ''''=\mathfrak g-2h_\circ''-h_\circ+4\sigma
 \tag{62}
$$
dominates a strictly positive constant times Lebesgue measure nearby by continuity. Integrating shows $h_\circ''$ is strictly convex there. This precludes the infinitely many zeros of $h_\circ''$ obtained between successive zeros of $h_\circ'$ by Rolle's theorem (*Principles of Mathematical Analysis*, third edition, Theorem 5.10). Otherwise $\mathfrak g<0$ immediately to the left by monotonicity and exclusion of constant zero. At a shared endpoint $\theta_v$ of two successive gaps there, of lengths $\ell_1,\ell_2$ in increasing angular order, Lemma 14 gives
$$
 \mathfrak g(\theta_v)\mathcal B(\ell_2)
 \le h_\circ''(\theta_v)
 \le\mathfrak g(\theta_v)\mathcal B(\ell_1).
 \tag{63}
$$
The forcing is at least the endpoint value on the right and at most that value on the left. Its negative sign and (54) give $\ell_2\ge\ell_1$. Infinitely many such positive nondecreasing lengths cannot fit in a finite interval. This finishes the angular argument and proves the lemma. $\square$

## 10. Connectedness and convergence

**Lemma 16.** Under the positive energy supposition both $H_i$ are positive throughout $\mathcal K$.

**Proof.** By Lemma 7 there is a limit with $c\ge0$. At every such limit there is mixed support by Corollary 8. Mixed interior support suffices by Lemma 11. Otherwise Lemma 12 gives $D_i\ge c$ for each index and the strict comparisons in (16) give $H_i>0$ for both.

Thus the relatively open subset of $\mathcal K$ where both $H_i$ are positive is nonempty. If proper, it has a relative boundary point by connectedness, approached by a sequence from the subset. At that point $\min_i H_i=0$ by continuity. Lemma 15 gives mixed support there, so mixed mass persists along the sequence by testing with a nonnegative continuous function supported where both coordinates are nonzero and having positive limiting integral.

At each approximating state Lemma 10 gives a degenerate critical zero. Indeed absence of such a zero would give (34), confinement on a late return by (43) and a singleton limit, excluded by Lemma 7. A subsequence of the chosen zeros converges on the compact hemisphere. By $C^2$ convergence it gives a degenerate critical zero at the boundary state. Lemma 15 leaves only a pole with vanishing $H$, say pole $j$, with nonzero angular second derivative.

Use the other coordinate $x_i$ and the lift coordinate $y$ as a chart about that pole. The $x_i$ second derivative at the pole is the angular curvature, so it stays bounded away from zero with fixed sign in a common neighbourhood for the late approximants. The $x_i$ derivative vanishes on $x_i=0$ by reflection. Integrating across this face shows that nearby critical points must lie on it. At the pole itself both Hessian entries are positive for the approximants by Lemma 11. Elsewhere on the face near the pole the axial radius $\sqrt{1-y^2}$ has nonzero derivative in $y$. At a critical point the axial derivative vanishes, and (18) with intermediate mass gives strictly positive second derivative of $f$ in the radius. At this root the second derivative of $h$ in $y$ is the negative axial second derivative of $f$ multiplied by the square of the radius derivative, hence is nonzero. Reflection in $x_i$ removes the cross term. This contradicts degeneracy along the sequence and proves the lemma. $\square$

**Lemma 17.** At every state in $\mathcal K$ under the same supposition both poles are strictly stable and
$$
 D_1+D_2-2c>0 .
 \tag{64}
$$

**Proof.** With mixed support, strict stability follows from Lemmas 11 and 16. Without mixed support, $c<0$ by Corollary 8 and both axes occur by Lemma 6. A pole on axis $i$ would exclude an open source there by (19), so its pair mass would be $1-c/\beta$ and $H_i=\alpha c/\beta<0$. Thus both open axes occur, giving $F_i<0$ and $D_i>c$ by (19). Since $K_{ji}\le F_j$, both poles are strictly stable and (64) holds in this case.

For $c\ge0$, (14) gives $D_1+D_2-2c=2E_\infty+bc>0$. For $c<0$ and mixed interior support choose such a point $x$ in the positive quadrant. Its two derivative quotients vanish. Removing the nonnegative mixed terms of the student derivative series in Lemma 4 gives nonnegative axial derivatives at the separate radii $x_i$. By (18) and monotonicity of $\varphi_i$, $D_i\ge f(x_i e_i)$. Likewise sign averaging (12) leaves nonnegative mixed terms in $Q$, so
$$
 D_1+D_2\ge f(x_1e_1)+f(x_2e_2)\ge f(x)=c>2c.
 \tag{65}
$$

In the remaining case $c<0$ with mixed circle support and no mixed interior support, Lemma 12 suffices unless both poles are double zeros. Then (19) excludes both open axes and $c<0$ excludes zero. Equation (50) has constant forcing $\mathfrak g=c+2-R$. Both endpoint curvatures are positive by strict stability. Hence zero is isolated in $Z_\circ$ and a first clamped gap exists. Its far endpoint is mixed because mixed circle support exists. The starting curvature equals $\mathfrak g\mathcal B(\ell)$ by Lemma 14, so $\mathfrak g>0$. Its end curvature is positive as well. This isolates that endpoint and gives a next gap since $\alpha\in Z_\circ$. On both gaps, at either end the inward third trace is strictly negative. Indeed (56) at the opposite endpoint has zero left side and strictly positive contributions from the curvature and the forcing. At the shared endpoint the left third trace is therefore positive and the right trace negative, a negative jump contrary to Lemma 13. This proves (64). $\square$

**Proof of Theorem 1.** By compactness, (64) has a uniform positive lower bound at all sufficiently late times. Its time average therefore has positive lower limit. Adding (22) for the two strictly stable poles gives upper limit at most zero. This contradiction proves $E_\infty=0$ for two lines, and Corollary 8 gives the same conclusion for one line. The moment argument following Lemma 3 identifies every limit with the fit. Compactness gives weak convergence of the whole trajectory and convergence of old masses. Lemma 2 gives $C^2$ convergence of the lifted potential to zero, and (4) and (5) give the remaining field and pole limits. Restoring the original units proves (9). $\square$

