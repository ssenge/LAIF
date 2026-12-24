# Learning groups of orthogonal lines with close weights

We consider orthonormal teachers and the activations $|x|$ and ReLU. When several lines arrive together, the mass on lines learned earlier controls the time integral of the excess mass. We use this control to follow a set of incoming rows near each new pole. The mass required of these rows depends on the largest previous excesses of one running maximum over a multiple of another. Comparing these maxima on every initial interval gives convergence for up to six new lines when sufficiently many lines have been learned earlier.

We write CW for `PROOF_CLOSE_WEIGHTS.md` and CP for `PROOF_CLOSE_PAIR.md`.

## 1. Finite networks

Let $e_1,\ldots,e_k$ be orthonormal in $\mathbb R^D$ and let $X$ be standard Gaussian there. With $v_+=\max(v,0)$ use
$$
\begin{array}{c|c|c}
 & f_\Theta(X)& f_*(X)\\ \hline
 |x|&\sum_l |z_l|\,|z_l^TX|&\sum_i a_i|e_i^TX|\\
 \mathrm{ReLU}&\mathbf b^TX+\sum_l |z_l|(z_l^TX)_+
 &\mathbf b_*^TX+\sum_i a_i(e_i^TX)_+
\end{array}\tag{1}
$$
where $\mathbf b_*$ is arbitrary. Train all parameters in the Euclidean metric, summing squared lengths over the rows. Draw independent $Y_l\sim N(0,S_0 I_D/(mD))$, $1\le l\le m$. Start with the $m$ rows $Y_l$ for absolute values and the $2m$ rows $\pm Y_l/\sqrt2$ and $\mathbf b_0=\mathbf b_*+\tfrac12\sum_i a_i e_i$ for ReLU. There are no subsequent constraints. In the uniform continuum integrate over uniform spherical probability with the corresponding $L^2$ metric and initial row $\sqrt{S_0}\,\omega$ for label $\omega$.

For an independent sequence of independent copies $X_j$ of $X$ put
$$
 \mathcal L=\tfrac12\mathbb E(f_\Theta-f_*)^2,\qquad
 \mathcal L_N=\tfrac1{2N}\sum_{j=1}^N(f_\Theta(X_j)-f_*(X_j))^2 .
 \tag{2}
$$
Use negative gradient flow in physical time $s_{\rm phys}$. For empirical flow allow any absolutely continuous solution with negative formal gradient almost everywhere, taking slopes independently at each kink for each row and observation in $[-1,1]$ for absolute values and $[0,1]$ for ReLU. The differential at a zero row is zero. Also allow the smaller inclusion using the closed convex hull of limits of ordinary gradients at nearby differentiability points. Full batch descent subtracts the step size times any formal gradient at each step.

Let $\mu=\sqrt{2/\pi}$ and let $\ell=1,1/2$ respectively. For $\kappa\ge1$ use natural logarithms and set
$$
 \alpha=\pi/2,\qquad \beta=\alpha-1,\qquad
 t=\ell^2\mu^2s_{\rm phys},\qquad t_i=\frac{\log D}{2a_i},\qquad
 t_0=(\kappa+1)\log D .
 \tag{3}
$$
In the continuum let $M$ integrate $|z|^2\delta_u$ for $u=z/|z|$, omitting zero rows. Write $u_i=e_i^Tu$, denote the projection to the teacher coordinates by $M_{\rm proj}$ and let $\pi_i$ give equal shares of unit mass to the two poles of line $i$.

**Theorem 1.** Consider orthonormal teachers and either of the activations $|x|$ and ReLU in (1). Fix the constants $K(n,h)\ge1$ of Theorem 2 for $3\le n\le6$ and integers $h\ge0$, increasing them if necessary to be nondecreasing in $h$. For each fixed integer $k\ge1$ and $\kappa\ge1$ there are $0<\rho<G<\infty$ and $0<P<\infty$ depending only on $k,\kappa$ with the following property. Fix $c_1,c_2>0$. Allow deterministic data varying with $D$ such that
$$
 1/\kappa\le a_i\le\kappa,\qquad c_1/D\le S_0\le c_2D .
 \tag{4}
$$
Order the lines by increasing date $t_i$. Require a partition of the whole list into consecutive nonempty pieces with adjacent gaps between pieces at least $G$. Each piece must satisfy at least one of the following conditions.

1. It has at most two members.
2. Its last date minus its first is at most $\rho$.
3. It has $n\in\{3,4,5,6\}$ members. With $a_+,a_-$ its largest and smallest weights, $r$ the number of lines before the piece and $h$ the number after it, require
$$
 s_D=a_+(t_{\rm last}-t_{\rm first})
     =\frac{(a_+-a_-)\log D}{2a_-},\qquad
 r\ge K(n,h)(1+s_D)^2 .
 \tag{5}
$$

Then as $D\to\infty$ the following assertions hold.

1. **Population flow.** For every $m\ge\lceil D^P\rceil$ the loss at normalized time $t_0$ is $o(1)$ in probability. With probability $1-o(1)$ the parameters converge to an exact fit. In the uniform continuum the loss at $t_0$ is $o(1)$ and for each sufficiently large $D$ it tends to zero as time tends to infinity.
2. **Finite samples and full batch descent.** Take $m=\lceil D^P\rceil$. For fixed $A>0$ there are $T,C_{\rm s}>0$ depending only on $k,\kappa,A$ such that with joint probability $1-o(1)$, simultaneously for both models and every prefix $N\ge\lceil D^{C_{\rm s}}\rceil$, all empirical flows have **population loss** at most $D^{-A}$ at physical time $D^T$. Both inclusions admit global solutions. Every full batch descent with step $D^{-C_{\rm s}}$ has this accuracy at index $\lfloor D^{C_{\rm s}+T}\rfloor$.
3. **Learning times.** In the uniform continuum, for fixed $1/2<q<1$ and $0<\theta<1$, the first normalized time with $M\{u_i^2\ge q\}\ge\theta a_i$ is $t_i+O(1)$. The same estimate holds for first simultaneous attainment within an exact tie. For a cut after a distinct date let $I$ contain all lines through it. At times with diverging delay after that date and diverging time remaining to the next distinct date, requiring only the delay for the final cut,
$$
 M_{\rm proj}=\sum_{i\in I}a_i\pi_i+\sum_{j\notin I}a_j\delta_0+o(1),
 \qquad \frac{\mathcal L}{\ell^2\mu^2}=\frac\beta2\sum_{j\notin I}a_j^2+o(1).
 \tag{6}
$$
The measure error is weak.

The asymptotics are uniform over the indicated deterministic data and population widths. Events may depend on the data. Dimension thresholds may depend on $c_1,c_2$ and time offsets also on $q,\theta$. The empirical assertions concern the specified finite times.

In particular one may split at every gap strictly greater than $G$ if the pieces qualify. Ties are allowed and cannot be split. Several pieces may use (5). For weight diameter at most $C/\log D$ it suffices in (5) to have $r\ge K(n,h)(1+C/(2a_-))^2$, hence also to have $r\ge K(n,h)(1+\kappa C/2)^2$. A radius bound about a common centre gives twice that bound on the diameter. The last piece uses $K(n,0)$. Replacing $h$ by $k$ throughout is sufficient but can make (5) vacuous.

The constant $K$ is not explicit. There is no guarantee that a given small $k$ permits (5). We may enlarge $G$ so that $G>\kappa\sqrt{k}$. Then a piece satisfying (5) has date spread at most $\kappa\sqrt{k}<G$. Split at every adjacent gap at least $G$. No piece of size at least three in any admissible partition can cross such a gap, and splitting a pair leaves two admissible singletons. Thus this split decides admissibility. Among the resulting pieces of spread above $\rho$, those of size three to six must satisfy (5), and those of size at least seven are outside the criterion. Only lines in earlier pieces count towards $r$.

## 2. Incoming blocks

We use CW Definition 4 in units with common new weight one. For common weight $a>0$, divide weights, masses and potentials by $a$, energy by $a^2$ and multiply translated time by $a$. The incoming factors are unchanged.

Let $d\ge0$ denote the number of old lines with weights $a_l\ge1$. There are $n$ new lines and a reserve $b\ge0$. All lines are mutually orthogonal. Write $\pi_l^{\rm o}$ for the old pole pairs and identify the new closed unit ball with the hemisphere $u=(x,y)$, $y=\sqrt{1-|x|^2}$. The origin denotes zero projection. With $\nu$ a positive measure on this ball invariant under each coordinate reflection, put
$$
\begin{aligned}
 N&=n+b,\qquad M_*=\sum_l a_l\pi_l^{\rm o}+\sum_i\pi_i+b\delta_0,
 &M&=\sum_l m_l\pi_l^{\rm o}+\nu,\\
 R&=\nu(1),\qquad \delta_l=m_l-a_l,
 &c&=R-N+\sum_l\delta_l .
\end{aligned}\tag{7}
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
\end{aligned}\tag{8}
$$
Here $h$ and $h_l^{\rm o}$ are the potential on the new ball and the old poles. Use the spherical gradient $\nabla_s$ on the lift, extending evenly across $y=0$. Derivatives in $x$ use the continuous first derivatives up to the boundary.

Take independent standard normal labels $g_i$ with joint law $\mathbb P$. An incoming block is an entire solution with bounded total mass, positive differentiable $m_l$ and measurable labelled paths $u(t,g),w(t,g)$ with $\nu_t=x(t,\cdot)_\#(w(t,\cdot)d\mathbb P)$. On a common set of full probability the paths are differentiable with $y,w>0$ at every finite time. With $p=x/y$ the equations are
$$
 \dot u=\nabla_s f,\qquad \dot x=(I-xx^T)\nabla f,\qquad
 \dot y=-y\,x\cdot\nabla f,\qquad
 (\log w)'=4(f(x)-c),\qquad (\log m_l)'=-4h_l^{\rm o}.
 \tag{9}
$$
Dots and primes refer to normalized time. For $\tau_i\ge0$ with $\min_i\tau_i=0$ put $\lambda_i=e^{-\tau_i}$ and $s=\max_i\tau_i$. Require for some $\gamma>0$ at $-\infty$ and on the same set of labels
$$
\begin{gathered}
 m_l\to a_l,\qquad \nu\rightharpoonup N\delta_0,\qquad
 |c|+\max_i B_i=O(e^{\gamma t}),\qquad e^{-t}p_i(t,g)\to\lambda_i g_i,\\
 w(t,g)=N\exp\left(4\int_{-\infty}^t[f(v,x(v,g))-c(v)]\,dv\right).
\end{gathered}\tag{10}
$$
The weight identity holds at every time. Weak convergence uses continuous tests.

**Theorem 2.** For $n\in\{3,4,5,6\}$ and $0\le b_{\max}<\infty$ there is a finite $K=K(n,b_{\max})\ge1$ such that every incoming block with
$$
 0\le b\le b_{\max},\qquad d\ge K(1+s)^2
 \tag{11}
$$
is successful. More precisely, as $t\to+\infty$,
$$
\begin{gathered}
 E(t)\to0,\qquad m_l(t)\to a_l,\qquad
 \nu(t)\rightharpoonup\sum_i\pi_i+b\delta_0,\qquad M(t)\rightharpoonup M_*,\\
 \|h(t)\|_{C^2}+\|f(t)\|_{C^2}\to0,\qquad
 h_l^{\rm o}(t)\to0,\qquad c(t)-D_i(t)\to0,\qquad D_i(t)\to0 .
\end{gathered}\tag{12}
$$
The norms use the spherical lift. No upper bound on the old weights or separation of the dates is required.

**Theorem 3.** For $n\in\{3,4,5,6\}$ and arbitrary fixed block data, put $C(t)=\int_0^t c(v)\,dv$. Then (12) holds if
$$
 \limsup_{T\to\infty}\left(\min_{0\le t\le T} C(t)+\tfrac\beta2\log T\right)=+\infty .
 \tag{13}
$$
In particular a lower bound on $C$ suffices.

## 3. Energy and coordinate bounds

Write $\mathcal D=-E'$ and $e=E(+\infty)$. We use the proofs of CP Lemmas 2 to 4 in any fixed finite number of new coordinates. For CP Lemma 2 the two extra axes in CP (11) and the tensor expansion in CP (12) and (13) work unchanged. The compactness argument of CP Lemma 3 is unchanged, and CW Lemma 6 gives stationarity and survival directly. For CP Lemma 4 the sign average in $\partial_i Q/x_i$ leaves only nonnegative even monomials, including the pure terms $\int v_i^2U(x_iv_i)d\nu$, in every such dimension. The scalar inequalities in CP (17) are independent of dimension. In particular with $\Delta=\nu-\sum_i\pi_i$,
$$
\begin{aligned}
 2E&=c^2+\beta\sum_l\delta_l^2+
 \sum_{m\ge1}\eta_m\left\|\int x^{\otimes 2m}d\Delta\right\|^2\\
 &=\int h\,d\nu+\sum_l\delta_l h_l^{\rm o}+\sum_i(D_i-c)-bc,\\
 \mathcal D&=\int(4h^2+|\nabla_s f|^2)d\nu+4\sum_l m_l(h_l^{\rm o})^2,\\
 J(z)&=\sum_{m\ge1}\eta_m z^{2m},\qquad
 \eta_m=\frac{\binom{2m-2}{m-1}}{4^{m-1}(2m-1)2m}.
\end{aligned}\tag{14}
$$
The incoming energy is $n\beta/2$. Consequently $e$ exists and the integral of $\mathcal D$ over the whole line is at most $n\beta/2$. If $e=0$, at every weak limit at $+\infty$ the second and fourth moments of each new coordinate are both one. Thus $x_i^2(1-x_i^2)=0$ almost everywhere for each $i$. The ball constraint, reflections and second moments give the unit pole pairs, and $c=\delta_l=0$ leaves mass $b$ at zero. Compactness and lifted continuity from CP Lemmas 2 and 3 give (12).

Use $K_0$ for a bound which can increase. In uniform estimates the constants depend only on $n,b_{\max}$ and any indicated test parameters. For fixed data we indicate where dependence on the solution is allowed. Set $k_0=\alpha/\beta$. By (14), including its degree two term, and CP Lemma 4,
$$
 c^2+\beta\sum_l\delta_l^2\le n\beta,\qquad
 \tfrac12\sum_i(B_i-1)^2\le n\beta,\qquad
 F_i\le D_i/\beta\le H_i/\alpha .
 \tag{15}
$$
Thus $\sum_i B_i\le K_0$. Since $0\le J(z)\le\beta z^2$, we have $|f(x)|\le K_0|x|^2$ and $\int |f|d\nu\le K_0$. The lifted $C^{2,1}$ norm of $f$ is bounded uniformly. Indeed for $|v|\le1/2$ the kernel $J(x\cdot v)$ through three lifted derivatives costs $O(|v|^2)$ by its series. For $|v|>1/2$ the mass is at most $4\sum_i B_i$ and the lifted kernel bound of CP Lemma 2 applies.

For a nonzero component CP Lemma 4 gives
$$
 (\log|p_j|)'=\partial_j f/x_j\le F_j+\beta x_j^2,\qquad
 |(\log|p_j|)'|\le K_0 .
 \tag{16}
$$
For the absolute bound write the rate as $\dot x_j/x_j-\dot y/y$. Each numerator vanishes on the corresponding face by reflection and is uniformly $C^{1,1}$ on the full sphere. In charts using the vanishing coordinate, the quotient is the average of a first derivative along the segment from the face. This gives a uniform Lipschitz bound for the extended rate by a finite cover, including near intersections of faces. Signs and zero components are preserved by uniqueness for the spherical velocity.

For fixed data the state approaches its compact set of subsequential limits at $+\infty$. At each such limit CP Lemma 3 gives $f=c$ and $\nabla_s f=0$ on the support, with
$$
 m_l=a_l-c/\beta,\qquad R=N+(1+d/\beta)c,\qquad
 \sum_i D_i=Nc+2e,\qquad c\le\beta^2/2 .
 \tag{17}
$$
Indeed $Rc=\int f\,d\nu\le\beta\sum_i B_i-\tfrac12\sum_i B_i^2\le n\beta^2/2$ by the quadratic term of $Q$, and $R\ge n$ if $c\ge0$. For $a>0$ define
$$
 G_i(t)=\int_0^t(D_i-c),\qquad r_i(t)=\max_{0\le v\le t}G_i(v),\qquad
 M_t=\max_i r_i(t),\qquad b_{ij}^{a}(t)=\max_{0\le v\le t}(r_j(v)-a r_i(v)).
 \tag{18}
$$
The leads $b_{ij}^{a}$ are nonnegative by the value at zero and nonincreasing in $a$ since $r_i\ge0$. Here and below integrals of time dependent quantities without a differential use time as variable. By (17) and continuity, $\sum_i(D_i-c)-bc\to2e$, so for fixed data
$$
 \sum_iG_i(t)=2et+bC(t)+o(t).
 \tag{19}
$$

## 4. A comparison at stationary points

**Lemma 4.** At every limit in (17),
$$
 H_i\ge k_0c .
 \tag{20}
$$
Equality requires mass $1-c/\beta$ on pair $i$ and all remaining mass on $v_i=0$.

**Proof.** Put $L(u)=k_0J(u)-u\arcsin u$ and $l_0=k_0/2-1>1/(2\sqrt2)$, using $\pi<22/7$. Both this bound and $\pi>157/50$ used below follow by bounding each arctangent in $\pi/4=\arctan(1/2)+\arctan(1/3)$ between the first four and first five terms of its alternating series. We first show
$$
 l_0 u^2\sqrt{1-u^2}\le L(u)\le l_0u^2 .
 \tag{21}
$$
In $L(u)/u^2=l_0-\sum_{m\ge1}a'_m u^{2m}$ the coefficients $a'_m=(2m+2-k_0)\eta_{m+1}$ are positive and sum to $l_0$ since $L(1)=0$. Their ratios to the coefficients of $1-\sqrt{1-z}$ at $z^m$ are
$(1-k_0/(2m+2))(2m-1)/(2m+1)$, increasing in $m$. After normalization this decreases the mean of $z^m$ for $0\le z\le1$. Indeed the covariance of the ratios and $z^m$ under the latter coefficients is nonpositive by pairing the differences at two independent indices. This proves (21).

For $u,w\ge0$ with $u+w\le1$ let bars denote averages at $u\pm w$. We claim
$$
 k_0(\overline J-J(u))\ge \tfrac w2(\arcsin(u+w)-\arcsin(u-w)).
 \tag{22}
$$
For $w>0$ divide by $w^2$ and integrate $J''$ twice on the left and once on the right. The respective weights are $k_0(1-z)$ and $1$ on $[0,1]$ against the density
$$
 A(z)=\tfrac12\sum_{\pm}(1-(u\pm wz)^2)^{-1/2}.
 \tag{23}
$$
The normalized mean of $z$ increases weakly with $w$. Indeed the binomial series gives a sum of nonnegative multiples of $(wz)^{2m}$, with individual means $(2m+1)/(2m+2)$ increasing in $m$. Increasing $w$ reweights these terms by increasing factors, giving the assertion by the same covariance identity. At $w=1-u$ the ratio to $(1-z^2)^{-1/2}$ is proportional to
$$
 \sqrt{\frac{1+z}{1+qz}}+\sqrt{\frac{1-z}{1-qz}},\qquad q=\frac{1-u}{1+u}.
 \tag{24}
$$
The derivative of the displayed sum in (24) is $(1-q)/2$ times the difference of $(1+z)^{-1/2}(1+qz)^{-3/2}$ and $(1-z)^{-1/2}(1-qz)^{-3/2}$, hence nonpositive. Thus the mean is at most $1/\alpha=1-1/k_0$, the mean for $(1-z^2)^{-1/2}$. The endpoint singularities are integrable and the series passes to the endpoint by monotone convergence. This proves (22), trivially also for $w=0$.

If coordinate $i$ is absent then $H_i=\alpha>k_0c$ by (17). Otherwise choose a support point maximizing $x_i=r>0$ and put $t=r^2$. For a source with $v=|v_i|\le r$ take $u=rv$ and $w$ the absolute value of the remaining dot product. Cauchy-Schwarz gives $u+w\le1$. Average over the sign of coordinate $i$, using evenness of $L$ and oddness of arcsine. With $A_\pm=\arcsin(u\pm w)$ and $\bar A=(A_++A_-)/2$, the source contribution satisfies
$$
\begin{aligned}
 (v/r)\bar A+\overline L
 &=(1-t)(v/r)\bar A+k_0\overline J-w(A_+-A_-)/2\\
 &\ge(1-t)(v/r)\arcsin(rv)+k_0J(rv)\ge v\arcsin v .
\end{aligned}\tag{25}
$$
The first inequality uses (22) and $\bar A\ge\arcsin u$ by the odd power series. For the second, the difference is $L(rv)-v^2[U(v)-U(rv)]$. The bracket increases with $v$ by the series. At $v=r$ we have
$$
 U(\sqrt t)-U(t)
 \le\log\frac{1+\sqrt{1-t^2}}{1+\sqrt{1-t}}
 \le\frac{\sqrt{1-t^2}-\sqrt{1-t}}{1+\sqrt{1-t}}
 \le\frac{t\sqrt{1-t^2}}{2\sqrt2}.
 \tag{26}
$$
Indeed $(U(\sqrt z))'=[(1-z)^{-1/2}-U(\sqrt z)]/(2z)$ is at most $1/[2\sqrt{1-z}(1+\sqrt{1-z})]$. Integrate from $t^2$ to $t$. For the last inequality rationalize and use $(1+\sqrt{1+t})\sqrt{1+t}(1+\sqrt{1-t})\ge2\sqrt2$, since $(1+t)(1+\sqrt{1-t})^2\ge(1+t)(2-t)\ge2$. Now (21) gives (25), including the endpoints by continuity.

On support $\chi=x\cdot\nabla f=\partial_i f/r$ by (9) and stationarity, also in the interior where both vanish. In $k_0c=\chi+\sum_j L(x_j)-\int L(x\cdot v)d\nu$ use (25) on the subtracted terms from $\chi$ and the integral, and (21) on the other teacher coordinates. This gives
$$
 k_0c+\int v_i\arcsin v_i\,d\nu
 \le (1-t)U(\sqrt t)+k_0J(\sqrt t)+l_0(1-t).
 \tag{27}
$$
The right side increases strictly to $\alpha$, its derivative on $(0,1)$ being $(1-t)(U(\sqrt t))'+l_0(U(\sqrt t)-1)$. Thus equality requires $r=1$. Then $D_i=c$ and $H_i-k_0c=\int L(v_i)d\nu$. By (21) only $|v_i|=0,1$ are possible at equality and $D_i=c$ fixes the pair mass. $\square$

**Lemma 5.** Let $0\le\psi(v_i^2)\le1$ be continuous, zero near $v_i=0$ and one near $|v_i|=1$. If $\int\psi\,d\nu\le1/2$, then $H_i-k_0c$ has a uniform positive lower bound for all sufficiently large $d$ and sufficiently small $\mathcal D$, with $b\le b_{\max}$. For fixed data the same conclusion holds on a sufficiently late tail with constants allowed to depend on the solution.

**Proof.** For fixed data use (17), Lemma 4 and compactness, since $1-c/\beta\ge1-\beta/2>1/2$ at a limit. For the uniform assertion at most $4n$ old masses can be below $1/2$ by (15). Sum $c^2\le2(h_l^{\rm o})^2+2\beta^2\delta_l^2$ over the others to obtain
$$
 d c^2\le K_0(1+\mathcal D)\qquad(d\ge8n+1).
 \tag{28}
$$
On any sequence with $d\to\infty$ and $\mathcal D\to0$, we therefore have $c\to0$.

Pass to a weak limit $\sigma$ of $|v|^2d\nu$ in polar coordinates $(r,\theta)\in[0,1]\times\mathbb S^{n-1}$, using (15). The kernel $J(rx\cdot\theta)/r^2$ extends at zero as $(x\cdot\theta)^2/2$ through two lifted test derivatives by (14). Away from zero use CP Lemma 2. Thus the fields converge in lifted $C^2$ by compactness, and the Euclidean first derivatives converge as well by the continuous divided kernel derivative. At positive radius let $\nu_+$ be the image of $r^{-2}d\sigma$ there. It has finite second moment. By (14) with cutoffs away from zero its nonzero support consists of critical zeros of the limiting $f$.

By reflections the part at zero adds $\tfrac12\sum_j b'_j x_j^2$ to $Q$, where $b'_j=\int_{r=0}\theta_j^2d\sigma$. It adds $b'_j$ to both $B_j$ and $\alpha-H_j$ by continuity of the divided integrands. Near the origin $\partial_j f=F_j x_j+O(|x|^3)$ uniformly by the series and reflections. Thus
$$
 \frac{|\nabla_s f(r\theta)|^2}{r^2}
 =\frac{|\nabla f|^2-(x\cdot\nabla f)^2}{r^2}
 =\sum_j F_j^2\theta_j^2+O(r^2).
 \tag{29}
$$
These quotients extended to zero converge uniformly, by the expansion and convergence away from zero. Their integrals against the weighted measures tend to zero by (14), so $b'_j F_j^2=0$ in the limit. If $b'_i>0$, then $F_i=0$ and $H_i-\alpha F_i\ge(\alpha-1)b'_i>0$ since $U\le\alpha$.

It remains to consider $b'_i=0$. If the coordinate is absent from $\nu_+$ then $H_i=\alpha$. Otherwise its positive maximum on the support is attained away from zero. The proof of Lemma 4 applies with $c=0$ and $\nu_+$, since all source integrands in the comparison are $O(|v|^2)$ for fixed positive maximum. The extra quadratic source contributes zero to $\partial_i Q$ and adds $l_0\sum_j b'_j x_j^2$ to the subtracted source term in (27). Thus $H_i\ge0$ with equality requiring a unit pair. This is impossible since $\psi/r^2$ extends by zero and the cutoff mass is at most $1/2$. A sequence with $d\ge j$, $\mathcal D\le1/j$ and $H_i-k_0c\le1/j$ would contradict this strict inequality. $\square$

## 5. Mass near a pole

Put
$$
 \varphi_i(z)=1-\int v_i^2\frac{U(zv_i)}{U(z)}d\nu,\qquad
 V_i=\int v_i^2(1-v_i^2)d\nu .
 \tag{30}
$$
In particular $\varphi_i(1)=H_i/\alpha$ and $\varphi_i(z)\ge F_i$ on $[0,1]$.

**Lemma 6.** There exist $z_0<1$, $K_1<\infty$ and a bounded differentiable function $A_i$ along the flow such that for $z_0\le z\le1$,
$$
 \varphi_i(z)\ge D_i/\beta,\qquad
 \varphi_i(z)\ge c/\beta+A_i'-K_1\mathcal D .
 \tag{31}
$$
The bounds are uniform at all times for sufficiently large $d$ and $b\le b_{\max}$. For arbitrary fixed data they hold on a sufficiently late tail with constants allowed to depend on the solution.

**Proof.** Choose a smooth cutoff $\psi(v_i^2)$ as in Lemma 5 supported in a cap $v_i^2>1-\delta$ with $0<\delta<1/2$. Write $m=\int\psi\,d\nu$ and $A_i=A(m)$, where $A'(m)=1/(4\beta m)$ for $m\ge1/2$ and the derivative is cut off smoothly to zero for $m\le1/4$. The cap mass is at most $2B_i$, so $A_i$ is bounded. By (9),
$$
 m'=4\int\psi(f-c)d\nu+\int\nabla_s\psi\cdot\nabla_s f\,d\nu,
 \qquad |m'|\le K_\psi\sqrt{\mathcal D}.
 \tag{32}
$$
If $m\ge1/2$, then
$$
 |A_i'-(D_i-c)/\beta|
 \le K_2\int_{\rm cap}(1-v_i^2)d\nu+K_\psi\sqrt{V_i\mathcal D}.
 \tag{33}
$$
Indeed the lifted gradient vanishes at the poles by reflections, so $|f(v)-D_i|\le K_0(1-v_i^2)$ by the lifted Hessian bound. Thus $K_2$ is independent of cap size. The support of $\nabla_s\psi$ has mass at most $K_\psi V_i$ since $v_i^2(1-v_i^2)$ is bounded below there. This gives the other term by Cauchy-Schwarz.

For $0\le v\le1$ put $B_z(v)=J(v)/(\beta v^2)-U(zv)/U(z)$ by continuity at zero. At $z=1$ it is positive for $v<1$ by (21) and $B_1(0)=1/(2\beta)-1/\alpha>0$. Also $B_z(1)=0$ and $-\partial_v B_z(v)\to+\infty$ as $v,z\to1$ from below, since the first term has bounded derivative there and $U'(zv)\to+\infty$. Integrating back from one, choose the cap small enough and $z_0$ close enough to one that $v^2B_z(v)\ge(2K_2+1)(1-v^2)$ on the cap for $z\ge z_0$. On the remaining closed interval $B_z$ has a positive lower bound after increasing $z_0$. Hence for some $\eta>0$,
$$
 \varphi_i(z)-D_i/\beta=\int v_i^2 B_z(|v_i|)d\nu
 \ge 2K_2\int_{\rm cap}(1-v_i^2)d\nu+\eta V_i .
 \tag{34}
$$
This gives the first assertion everywhere. For $m\ge1/2$ absorb the last term of (33) by $\eta V_i+K_1\mathcal D$ to obtain the second.

For $m\le1/2$ use Lemma 5. As $z\to1$, $\varphi_i(z)\to H_i/\alpha$ uniformly by (15) and uniform continuity of $U$. Thus for $z_0$ sufficiently near one, $\varphi_i(z)-c/\beta$ has positive slack at sufficiently small dissipation in the stated regimes. By (32) this covers $A_i'$ on decreasing the dissipation threshold. Above the threshold enlarge $K_1$ using boundedness of $\varphi_i,c$ and (32). $\square$

The integral of $A_i'-K_1\mathcal D$ over any interval is bounded below by a constant independent of its length. For fixed data the part of $[0,\infty)$ before the tail costs at most another constant in the integrated second inequality, by (15), (30) and boundedness of $A_i$. These bounds apply also to varying $z\ge z_0$.

## 6. Running maxima on initial intervals

**Lemma 7.** Put $a=157/100$ and $\xi=57/25$, so $1<a<\alpha$ and $\xi<4\beta$ by $\pi>157/50$. Let $r_i$ be at most six continuous nondecreasing functions on $[0,T]$ starting at zero, with $M_t,b_{ij}^a(t)$ as in (18). If for a common $B\ge0$
$$
 \xi r_i(t)\le\sum_{j\ne i} b_{ij}^a(t)+B
 \qquad(0\le t\le T,\ \text{all }i),
 \tag{35}
$$
then $M_T\le K_3 B$ for an absolute constant $K_3$.

**Proof.** Add zero functions to make six. Their rows are automatic and the extra leads in the other rows vanish. At any $t\le T$ order the values $x_i=r_i(t)$ so that $M=x_1\ge\cdots\ge x_6=h$, permuting the whole histories. Put $A_k=\sum_{i\le k}x_i$. Bounds on ordered values proved for arbitrary $t$ apply at each earlier time with the order taken there. All constants in $O(B)$ below are absolute, since we use only a fixed finite number of steps.

For the first $m$ indices put $E_0=A_6-A_m$. Suppose that for all distinct $i,j\le m$ and $0\le v\le t$,
$$
 r_j(v)-a r_i(v)\le q r_j(v)+u E_0+O(B),
 \qquad 0<q\le1,\quad u\ge0 .
 \tag{36}
$$
We can always take $q=1,u=0$. For $i<j\le m$ we claim
$$
 b_{ij}^a(t)+b_{ji}^a(t)\le c_q x_i+2u E_0+O(B),
 \qquad c_q=q+(1-q)q/a .
 \tag{37}
$$
Call the earlier maximum $P$ and the later $Q$, breaking ties arbitrarily. If $y$ is the value of the leading coordinate at the earlier maximum, then $P\le qy+u E_0+O(B)$. This coordinate is subtracted with factor $a$ at the later maximum and has value at least $y$ there. Either coordinate ends at most at $x_i$, so $Q\le x_i-a y$ and by (36) also $Q\le q x_i+u E_0+O(B)$. Thus $P+Q\le(q/a)x_i+(1-q/a)Q+u E_0+O(B)$. Since $0\le1-q/a\le1$, substitution gives (37) in either order.

Sum (35) over the first $k\le m$ rows. The internal pairs in (37) use $\sum_{i<j\le k}x_i=\sum_{l<k} A_l$ and cost $k(k-1)u E_0$ besides this term and the error. The next $m-k$ indices contribute at most $kq(A_m-A_k)+k(m-k)u E_0+O(B)$ by (36) and monotonicity, and the rest at most $k E_0$. Hence
$$
\begin{aligned}
 (\xi+kq) A_k&\le c_q\sum_{l<k}A_l+kZ+O(B),
 &Z&=q A_m+[1+(m-1)u]E_0,\\
 d_k&=\frac{k+c_q\sum_{l<k}d_l}{\xi+kq},
 &P_k&=(1-qd_k)(\xi+q).
\end{aligned}\tag{38}
$$
Induction gives $A_k\le d_k Z+O(B)$ and the first row gives $Z\ge(\xi+q)M-O(B)$. Whenever $P_k>0$ we therefore have
$q(A_m-A_k)+[1+(m-1)u]E_0=Z-q A_k\ge P_k M-O(B)$.

Here are rational bounds for (38). Decimals denote rationals. The entries $U_j$ bound $10^5 d_j$ from above and the last column bounds $P_k/D$ strictly from below, with $k$ the last index filled.

| $q$ | $U_1$ | $U_2$ | $U_3$ | $U_4$ | $U_5$ | $D$ | $P_k/D>$ |
|---|---:|---:|---:|---:|---:|---:|---:|
| $1$ | 30488 | 53853 | 72792 | 88716 | | $1$ | 0.37 |
| $1-0.37a$ | 37050 | 70962 | 102343 | 131630 | 159150 | $1+4a$ | 0.12 |
| $1-0.12a$ | 32346 | 58773 | 81197 | 100723 | 118049 | $q$ | 0.15 |
| $1-0.15a$ | 32847 | 60089 | 83461 | 103988 | 122329 | $q$ | 0.25 |
| $1-0.25a$ | 34633 | 64750 | 91522 | 115705 | 137816 | $q$ | 0.50 |

Indeed in each row $(\xi+jq)U_j\ge10^5 j+c_q\sum_{l<j}U_l$ and $(10^5-qU_k)(\xi+q)>10^5 D$ times the last entry. In particular every $P_k$ used is positive.

Take $m=6,q=1,u=0,k=4$. The first bound gives $x_5+x_6\ge0.37M-O(B)$. Thus at every $v\le t$ the sum of any two records is at least $0.37 M_v-O(B)$. Now take $m=5$ and pair each $i\le5$ with the index sixth at $t$. Since $r_6(v)\le h$, we have $r_i(v)\ge0.37 r_j(v)-h-O(B)$ for every $j\le5$. This proves (36) with $q=1-0.37a,u=a,E_0=h$. Taking $k=5$ gives $(1+4a)h\ge P_5 M-O(B)$, hence $h\ge0.12M-O(B)$.

Whenever $h\ge pM-O(B)$ holds on all initial intervals, $r_i(v)\ge p M_v-O(B)$ for every $i,v$. Thus (36) holds with $m=6,q=1-ap,u=0$ when $q>0$. Taking $k=5$ gives $qh\ge P_5 M-O(B)$. The last three rows successively give $p=0.15,0.25,0.50$ on all initial intervals. Finally apply (36) with $p=1/2$ at the maximizing times in the first row of (35). This gives $\xi M\le5(1-a/2)M+O(B)$. Since $5(1-a/2)=43/40<\xi$, the assertion follows at $t=T$. $\square$

## 7. Rows near a pole on a prescribed interval

For $p>0$ define $W$ by
$$
 \frac{dW}{d\log p}=\frac1{U(z)},\qquad z=\frac p{\sqrt{1+p^2}},
 \qquad W(p)-\log p\to0\quad(p\downarrow0).
 \tag{39}
$$
This exists since $U(z)-1=O(p^2)$ at zero. The derivative lies in $[1/\alpha,1]$, so $W\le\log p$ and $W$ increases to infinity. For $p\ge1$ we have $\log p=\alpha W(p)+O(1)$. Indeed $\arcsin z=\arctan p$ gives $U(z)=\alpha+O(1/p)$, so $1-\alpha/U(z)$ is integrable against $dp/p$ there.

For $p_i>0$ put $q=|p_{-i}|/\sqrt{1+p_i^2}$, where $p_{-i}$ omits coordinate $i$. Deleting the other components before normalizing $(p,1)$ changes the unit vector by at most $2q$. On the positive $i$-axis put $z=p_i/\sqrt{1+p_i^2}$. Differentiating (8) gives $\partial_i f(ze_i)/z=U(z)-\int v_i^2 U(zv_i)d\nu=U(z)\varphi_i(z)$ by (30), which is the rate in (16). The Lipschitz bound after (16) therefore gives
$$
 (W(p_i))'=\varphi_i(z)+O(q).
 \tag{40}
$$

Work in either regime of Lemma 6. Fix $0<\epsilon\le1$. By the lifted Hessian bound and criticality at the pole, $|f(x)-D_i|\le C_*(1-x_i^2)\le C_*(p_i^{-2}+q^2)$ with a constant uniform in the large-$d$ regime. Choose $W_0=W_0(\epsilon)>0$ independently of $T$ so that $W(p_i)\ge W_0$ implies $z\ge z_0$ and $C_*p_i^{-2}\le\epsilon/2$. Then take $T$ sufficiently large that $C_*T^{-4}\le\epsilon/2$. Thus $q\le T^{-2}$ suffices for the remaining error.

**Lemma 8.** Choose $u_i\in[0,T]$ and $L_i$ satisfying
$$
 L_i\ge\max_{u_i\le v\le T}[-(C(v)-C(u_i))/\beta].
 \tag{41}
$$
There are positive constants $K_4,K_5,K_6$ independent of $T,\epsilon,u_i,L_i$ and the endpoint $t$, uniform in the large-$d$ regime and allowed to depend on the solution for fixed data, such that for every sufficiently large $T$ (depending on $\epsilon$) the following holds for every $u_i\le t\le T$. Consider any measurable subset of the common full-probability set in (9) and (10) whose labels have $p_i(u_i)>0$ and satisfy
$$
 W(p_i(u_i))\ge W_0+K_4+L_i,\qquad
 |p_j(u_i)|\le\Delta_j(t):=T^{-4}
       \exp\{-b_{ij}^{\alpha}(t)/\beta-K_5(1+u_i)\}\quad(j\ne i).
 \tag{42}
$$
Throughout $[u_i,t]$ these labels have $W(p_i)\ge W_0$ and $q\le T^{-2}$. If their weighted mass at $u_i$ is at least $\exp(-\sum_{j\ne i}b_{ij}^{\alpha}(t)/\beta-B_0)$ with $B_0\ge0$, then
$$
 4\beta r_i(t)\le\sum_{j\ne i}b_{ij}^{\alpha}(t)
 +\beta\left(B_0+4\epsilon t+\log^+\sup_{[0,T]}R\right)+K_6(1+u_i).
 \tag{43}
$$
Here $\log^+v=\max(0,\log v)$. The same inequality holds for $0\le t<u_i$ without a mass assumption.

**Proof.** Fix the field and the endpoint $t$. Work on the common set of labels in (10). Since $L_i\ge0$ and all leads are nonnegative, the two bounds start strict for $K_4,K_5>0$ and $T$ sufficiently large. Up to and including first contact with either boundary, $\int_{u_i}^v q\le1/T$ for $v\le t$. By (40) and the integrated second bound in (31),
$$
 W(p_i(v))\ge W(p_i(u_i))+(C(v)-C(u_i))/\beta-O(1).
 \tag{44}
$$
Choose $K_4$ larger than this loss by one. Then (41) keeps $W(p_i(v))>W_0>0$, so $p_i(v)>1$.

For each such $v$ choose $w$ maximizing $G_i$ on $[u_i,v]$. Integrate the first bound of (31) to $w$ and the second from $w$ to $v$ along the same path. Since $G_i(w)\ge G_i(u_i)$ and the records before $u_i$ cost $O(u_i)$ by (15), $G_i(w)-G_i(u_i)\ge r_i(v)-O(u_i)$. Thus
$$
\begin{aligned}
 W(p_i(v))&\ge W(p_i(u_i))+
 [C(v)-C(u_i)+G_i(w)-G_i(u_i)]/\beta-O(1),\\
 \log p_i(v)&\ge \alpha L_i+
 \alpha[C(v)-C(u_i)+r_i(v)]/\beta-K_7(1+u_i).
\end{aligned}\tag{45}
$$
The second line uses (42) and the estimate after (39) only where $p_i(v)>1$. For $j\ne i$, use $|x_j|\le q$ and (15), (16) to get
$$
 \log\frac{|p_j(v)|}{|p_j(u_i)|}
 \le [G_j(v)+C(v)-C(u_i)]/\beta+K_7(1+u_i)+\beta T^{-3}
 \tag{46}
$$
when nonzero, absorbing $-G_j(u_i)/\beta$ in the error. A zero stays zero. Subtract the second line of (45) and use (42). The log of $|p_j(v)|/\sqrt{1+p_i(v)^2}$ is at most
$$
\begin{aligned}
 &-4\log T-(K_5-2K_7)(1+u_i)+\beta T^{-3}\\
 &\quad+[G_j(v)-\alpha r_i(v)-b_{ij}^{\alpha}(t)]/\beta
 -(\alpha-1)[C(v)-C(u_i)]/\beta-\alpha L_i .
\end{aligned}\tag{47}
$$
The first bracket in the second line is nonpositive since $G_j(v)\le r_j(v)$ and $v\le t$. The remaining two terms sum to at most $-L_i$ by (41). Taking $K_5>2K_7$ and then $T$ large gives $q<T^{-2}$ even after taking the Euclidean norm. By continuity neither boundary is reached.

For this same set with initial weighted mass $m_Q$ at $u_i$, (9) gives
$$
 R(v)\ge m_Q\exp\{4[G_i(v)-G_i(u_i)]-4\epsilon(v-u_i)\}
 \qquad(u_i\le v\le t).
 \tag{48}
$$
Take logarithms, use the mass lower bound and maximize over $u_i\le v\le t$, using $v-u_i\le t$. The initial value $G_i(u_i)$ and every record before $u_i$ cost $O(u_i)$ by (15). This proves (43), including the early endpoints on enlarging $K_6$. $\square$

In (42) the factor $T^{-4}$ is common to all endpoints. The leads $b_{ij}^{\alpha}(t)$ use only the interval ending at $t$. We may choose a new set of labels for each such interval since the field always uses the entire law.

## 8. Gaussian labels and the cumulative excess

We give the estimates needed to use Lemma 8 with a common error. First, for $z_j(t)=\lambda_j|g_j|e^t$,
$$
 |p_j(t)|\le2z_j(t)\quad(z_j(t)\le1/2),\qquad
 |x_j(t)|\le2z_j(t)\quad\text{at all times}.
 \tag{49}
$$
Indeed for a nonzero component, up to first contact with $2z_j$ the incoming limit and (16) give $\log(|p_j|/z_j)\le4\beta\int_{-\infty}^t z_j^2=2\beta z_j(t)^2$. This excludes contact while $z_j\le1/2$. Afterwards use $|x_j|\le1$. We may omit the null set of labels with a zero coordinate.

**Lemma 9.** Uniformly over the incoming blocks with $b\le b_{\max}$,
$$
 \int_{-\infty}^0 |c|\le K_8,\qquad
 R(t)\le K_8,\qquad B_i(t)\le K_8 e^{2(t-\tau_i)}\quad(t\le0).
 \tag{50}
$$
For sufficiently large $d$ and $0\le u\le t\le d$,
$$
 \int_0^d c^2\le K_9,\qquad m_l(t)\ge m_*>0,\qquad
 C(t)-C(u)\ge-K_9,\qquad R(t)\le K_9(1+t).
 \tag{51}
$$
If $s\le d$ and $u_i=\tau_i-\log(1+\tau_i)$, then
$$
 0\le u_i\le\tau_i,\qquad \int_{-\infty}^{u_i} B_i\le K_{10}.
 \tag{52}
$$

**Proof.** By (49) and the quadratic bound for $f$, the integral of $|f(x(t,g))|$ up to $-\log(2+|g|)-1$ is bounded uniformly. From there to zero use bounded $f$. Thus for $t\le0$,
$$
 |\log(w(t,g)/N)|\le K_0(1+\log(2+|g|))+4\int_{-\infty}^t |c|.
 \tag{53}
$$
Up to a first time on this half-line with $\int_{-\infty}^t|c|=1$, this bounds $w$ by a fixed polynomial in $2+|g|$. The argument starts for each solution by (10). Gaussian integration and (49) give the bounds on $R,B_i$ in (50) up to this time and $|\int f\,d\nu|\le K_0 e^{2t}$. Put $Y^2=c^2+\beta\sum_l\delta_l^2$. From $c'=R'+\sum_l m_l'$ and (9),
$$
 (Y^2)'=8c\int f\,d\nu-8Rc^2-8\sum_l m_l(h_l^{\rm o})^2 .
 \tag{54}
$$
Differentiate $\sqrt{Y^2+\eta^2}$, integrate from $-\infty$ and let $\eta\downarrow0$. This gives $Y(t)\le4\int_{-\infty}^t|\int f\,d\nu|\le K_0 e^{2t}$. Hence $\int_{-\infty}^t |c|\le K_0e^{2t}$ up to the first contact, excluding it before a common fixed negative time. On the remaining bounded interval use (15). Reapplying (53) with the resulting integral bound proves (50).

Integrate (28) through $d$ and use (14) to obtain the first bound of (51). Whenever $m_l<1/2$, (9) gives $(\log m_l)'\ge2\beta-4c$. Start at the last crossing of $1/2$, which exists if needed by (10). The possible loss before zero is at most $4K_8$. On any positive time portion of length $v$ through $d$ the loss is at most $4\sqrt{K_9v}-2\beta v$, bounded above independently of $v$. This proves the uniform lower bound. Thus by (15) and the mean value theorem $\sum_l|\log(m_l/a_l)|\le\sqrt{dn}/\min(1,m_*)$. Summing the log equations using (7) gives
$$
 (d+\beta)(C(t)-C(u))=\beta\int_u^t(R-N)
          -\tfrac14\sum_l\log(m_l(t)/m_l(u)).
 \tag{55}
$$
As $R\ge0$ and $t-u\le d$, this proves the asserted lower bound on every subinterval. Variation of constants in $R'+4cR=4\int f\,d\nu$ now uses multipliers at most $e^{4K_9}$. The bound on $\int|f|d\nu$ and (50) give the last assertion of (51), enlarging $K_9$. Independently (7), (15) give $R\le N+K_0(1+\sqrt d)$ at all times.

For $0\le t\le u_i$, (53), (50) and the bounded log weight rate give $w(t,g)\le K_0(2+|g|)^{K_0} e^{K_0t}$. Outside $|g|\le K_{11}\sqrt{1+t}$ take $K_{11}$ large enough that $e^{K_0t}\le e^{|g|^2/4}$. The integral of $|g|^2w$ there against $\mathbb P$ is bounded uniformly. Inside it is at most $K_{11}^2(1+t)R(t)$. For the bounded values of $d$ outside (51), the estimate $R\le N+K_0(1+\sqrt d)$ above also gives $R(t)\le K_0(1+t)$ after increasing $K_0$. Thus by (49) and the mass bound in either case,
$$
 B_i(t)\le K_0(1+t)^2e^{2(t-\tau_i)} .
 \tag{56}
$$
Its integral through $u_i$ from zero is at most $K_0(1+u_i)^2e^{2(u_i-\tau_i)}/2\le K_0/2$. Add (50) to obtain (52). $\square$

**Lemma 10.** For each fixed $\epsilon\in(0,1]$ and all sufficiently large $T$, (35) holds at every $t\in[0,T]$ with the following common errors.

1. For fixed data let $L_T=-\min_{0\le v\le T} C(v)/\beta$. One may take
$$
 B=4\beta\epsilon T+K_\epsilon(1+e^{2L_T}+\log T).
 \tag{57}
$$
2. Uniformly for $b\le b_{\max}$, $T=d$ and $s\le d$, one may take
$$
 B=4\beta\epsilon T+K_\epsilon((1+s)^2+\log T).
 \tag{58}
$$

**Proof.** For fixed data take $u_i=0$, $L_i=L_T$ in (41). In the second case take $u_i$ from (52) and $L_i=K_9/\beta$ by (51). In both cases $\int_{-\infty}^{u_i}B_i$ is bounded by (50) or (52). For each $t\ge u_i$ choose the label set
$$
 g_i\in[Z,Z+1],\qquad |g_j|\le e^{-u_i}\Delta_j(t)/4\quad(j\ne i).
 \tag{59}
$$
Since $b_{ij}^{\alpha}(t)\ge0$, each $\Delta_j(t)\le T^{-4}\exp\{-K_5(1+u_i)\}$. For $v\le u_i$, (49) gives $|p_j(v)|\le\Delta_j(t)e^{v-u_i}/2$, so the transverse bound in (42) holds and $\int_{-\infty}^{u_i}q=O(1)$. Integrate (40) using $\varphi_i\ge1-B_i$ and $W(p_i(v))-v\to\log(\lambda_i g_i)$ as $v\to-\infty$. This gives
$$
 W(p_i(u_i))\ge\log g_i-\tau_i+u_i-K_{12}.
 \tag{60}
$$
Thus the first bound of (42) follows on taking
$$
 Z=K'_\epsilon e^{L_T}\quad\text{for fixed data},\qquad
 Z=K'_\epsilon(1+\tau_i)\quad\text{in the uniform case}.
 \tag{61}
$$
In the first case $K'_\epsilon$ may absorb all the fixed $\tau_i$. In the second, $\tau_i-u_i=\log(1+\tau_i)$ and $L_i$ is bounded uniformly. In particular the coefficient of $L_T$ in $\log Z$ in the first case is one.

By (53), (50) and bounded log weight rates after zero, the log weight loss relative to $N$ on (59) through $u_i$ is at most $K_0(1+\log(2+Z)+u_i)$. The axial label probability is at least $(2\pi)^{-1/2}e^{-(Z+1)^2/2}$ and each transverse probability is bounded below by a fixed positive multiple of its width. Independence and (42) therefore give the mass bound of Lemma 8 with
$$
 B_0\le (Z+1)^2/2+K_0(1+\log(2+Z)+u_i)
       +(n-1)[4\log T+K_5(1+u_i)+u_i].
 \tag{62}
$$
The factor $\exp(-\sum_{j\ne i} b_{ij}^{\alpha}(t)/\beta)$ has been taken out exactly. In (43) the supremum of $R$ is bounded for fixed data and is $O(1+\sqrt d)$ in the second case. Substitution of (61), (62), using $u_i\le s$ in the second case, gives (35) with (57), (58), since $b_{ij}^{\alpha}(t)\le b_{ij}^a(t)$ for $a=157/100$, $\xi<4\beta$ and $t\le T$. For $t<u_i$ the last assertion of Lemma 8 suffices. Thus the same error works on all initial intervals, including those too short to use their length in place of $T$ in (42). $\square$

## 9. Convergence of the blocks

**Proof of Theorem 2.** Suppose there are unsuccessful blocks with $d/(1+s)^2\to\infty$ and $b\le b_{\max}$. Then $s\le d$ eventually. CW Proposition 8 applies to any number $n\ge1$ of new lines in CW Definition 4. In our units it gives $E(t)\ge e\ge\varepsilon_{\rm gap}(n)>0$ for every such block. We need an estimate uniform at time $d$. By (14),
$$
 \sum_iG_i(d)=2\int_0^d E+bC(d)
 -\int_0^d\left(\int h\,d\nu+\sum_l\delta_l h_l^{\rm o}\right)dt .
 \tag{63}
$$
The first error integral in absolute value is at most $\tfrac12(\int_0^d R)^{1/2}(\int_0^d\mathcal D)^{1/2}=O(d^{3/4})$ since $R=O(1+\sqrt d)$. The second is $O(\sqrt d)$ by (15), $m_l\ge m_*$ in (51) and (14), applying Cauchy-Schwarz in the indices and time. Also $bC(d)\ge-b_{\max}K_9$. Thus
$$
 \liminf M_d/d\ge 2\varepsilon_{\rm gap}(n)/n .
 \tag{64}
$$
On the same sequence Lemmas 7 and 10 give for every fixed $\epsilon>0$ sufficiently small
$$
 M_d/d\le4\beta K_3\epsilon+
 O_\epsilon\left(\frac{(1+s)^2+\log d}{d}\right).
 \tag{65}
$$
Choosing $\epsilon$ so the first term is smaller than the right side of (64) contradicts (64). Hence a finite $K$ exists. The argument after (14) gives (12). $\square$

**Proof of Theorem 3.** With $L_T$ as in Lemma 10, by (13) there is a sequence $T\to\infty$ with $L_T-\tfrac12\log T\to-\infty$. Then $e^{2L_T}=o(T)$ and $C(T)\ge-\beta L_T\ge-(\beta/2)\log T$ eventually. By (19), $nM_T\ge2eT-o(T)$. But Lemmas 7 and 10 give $\limsup M_T/T\le4\beta K_3\epsilon$ on this sequence for each fixed $\epsilon\in(0,1]$. Thus $e=0$ and (12) follows. $\square$

## 10. Passage to the finite networks

Return to common new weight $a$ before the normalization in Section 2. For an integer $k'\ge1$ consider the ranges of CW Lemma 12, writing $o$ for the number of old lines and $m'$ for the number of new ones,
$$
 o,m'\le k',\qquad 1/\kappa\le a\le a_l\le\kappa,\qquad
 b\in\{0\}\cup[1/\kappa,k'\kappa],\qquad
 u_i^{\rm date}=-a^{-1}\log\lambda_i .
 \tag{66}
$$
The bounds on $a$ apply also when $o=0$. Order the offsets $u_i^{\rm date}$ increasingly, starting at zero. For a piece $J$ write $\Delta_J$ for its last offset minus its first.

**Lemma 11.** Choose $\rho$ by CW Lemma 13, assertion 1, for blocks in (66) with $k'=2k$. There is $G>\rho$ such that a block in (66) with $k'=k$ is successful if its ordered offsets admit a partition into consecutive nonempty pieces with intervening gaps at least $G$ as follows. Each piece has at most two members, has spread at most $\rho$, or has $n\in\{3,4,5,6\}$ members and an integer $0\le h\le k$ satisfying
$$
 b/a+l\le h,\qquad o+p\ge K(n,h)(1+a\Delta_J)^2 ,
 \tag{67}
$$
where $p,l$ count the new lines before and after that piece.

**Proof.** Otherwise take unsuccessful blocks with intervening gaps tending to infinity. Pass to fixed counts, partition, types and integers $h$, converging weights and reserve in a fixed reserve regime, and extended limits of all offset differences. By CW Lemma 12 at least one class of finite limiting differences must be unsuccessful with the induced data. Each such class lies in one piece. A pair may split, but both singletons and pairs succeed by CP Theorem 1. A piece of spread at most $\rho$ stays together and succeeds by the choice of $\rho$. Indeed the induced old and new counts total at most $o+m'\le2k$ and the old weights are at least the new weight. The induced reserve adds at most $k$ weights in $[1/\kappa,\kappa]$ to the limiting reserve, so is zero or in $[1/\kappa,2k\kappa]$.

A piece using (67) stays together since $o+p\le2k$, $K\ge1$ and $a\ge1/\kappa$ bound its spread. By CW Lemma 12 its induced old count is $o+p$. After normalization its reserve is $\lim(b/a)+l\le h$. Its factors use offsets relative to the first in this piece, so $s=\lim a\Delta_J$. Both weak inequalities in (67) pass to the limit. The old weights after normalization are at least one. Theorem 2 gives success also for this class. This contradicts CW Lemma 12. $\square$

**Proof of Theorem 1.** Take any sequence of the indicated data with $D\to\infty$. Extract a fixed ordering, tie pattern, partition and types, limits of the weights and extended limits of all date differences. Group dates with finite limiting differences into classes. Each class has a common limiting weight $a$ since $|a_i-a_j|=2a_i a_j|t_i-t_j|/\log D$. Successive classes have diverging gaps, even if their limiting weights coincide.

Starting with no old lines, apply CW Proposition 9 inductively. Given success of the preceding classes, translating by the first date $t_*$ of the current class gives subsequential incoming blocks with all earlier lines old, reserve $b$ equal to the sum of all later limiting weights and
$$
 \lambda_i=\exp\{-a\lim(t_i-t_*)\}.
 \tag{68}
$$
These data satisfy (66) for $k'=k$. A class can contain several pieces. Intersect the partition with it. A piece of spread at most $\rho$ stays together. So does one using (5), since $s_D\le\sqrt k$ and $a_+\ge1/\kappa$. A truncated pair gives a singleton. The gaps between consecutive intersections are at least $G$ in the limit.

For each piece using (5), its actual trailing count $h$ includes the $l$ later lines in the class. Every weight after the class has limit at most $a$, so $b/a+l\le h$. Its earlier count is $r=o+p$. By (68) the spread for the piece satisfies
$$
 a\Delta_J=a\lim(t_{\rm last}-t_{\rm first})=\lim s_D .
 \tag{69}
$$
Thus (67) holds, including equality. Lemma 11 gives success of the whole class. This completes the induction. In particular for fixed intervening gaps the argument requires no assertion of an exact fit at the next finite offset.

CW Proposition 14 is stated for the cut in CW Theorem 1. We now repeat the remainder of its proof using the class success just established for the present partition. A cut with the indicated diverging delays cannot split a class. Between classes CW Proposition 9 gives (6), using $\mathcal L=\ell^2\mu^2 E$ for the continuum by CW Lemma 3. After the last class compare energy at any diverging delay with its value at a fixed positive shift from the first date of that class. By monotonicity and Proposition 9, letting the fixed shift tend to infinity gives zero limiting energy. The single time projection in CW Lemma 3 then gives the final projected law by the second and fourth moments. In particular $t_i\le(\kappa/2)\log D$ gives vanishing continuum loss at $t_0$.

For the lower bound on first attainment use the proof of CW Proposition 9. Through the end of the earlier waiting intervals use CW (47). Throughout this argument use the product set $\mathcal T$ of CW (43) alone, without the extra cuts of CW (48). The estimate following CW (43) gives omitted mass $o(1)$ uniformly through the class centre. On the last waiting interval integrate CW (45) over $\mathcal T$ using CW (44), which bounds the weighted second moment of the waiting labels by integration of its tail. Thus from time one up to a sufficiently large fixed time before the class centre the cap mass is at most $q^{-1}\int u_i^2dM<\theta a_i$. Through time one the ratio bound in CW (45) tends uniformly to zero on $\mathcal T$, since the waiting label norm is $O_k(\log D)$ there and $e^{-a(t_*-t)}=O_\kappa(D^{-1/2})$ for the current maximum waiting weight $a$. Conversely, if attainment were missing or delayed by a diverging amount, take a smaller diverging delay from the class centre, at most half the gap to the next centre if present. By (6) the masses then exceed the required levels simultaneously, since the cap boundaries have zero limiting mass. This also applies to an exact tie. Weak continuity makes the mass of each closed cap upper semicontinuous in time, so first attainment exists. Offsets within the class are bounded on this subsequence. Any failure of uniformity would give a sequence preserving the violation on every subsequence, taking unbounded offsets for the time bounds. The extraction rules this out.

Finally CW Lemma 15 uses only the basic bounds (4) for the comparison at $t_0$. In CW Propositions 16 and 17 the date condition enters through the continuum loss at that time, now proved to be $o(1)$. In Proposition 16 the comparison puts finite population flow in the fixed small loss sublevel with probability tending to one. The gradient bound there gives finite remaining length and decay to zero, and the decay estimate passes to the continuum at fixed sufficiently large $D$ by taking the width to infinity. In Proposition 17 the same comparison puts the perturbed flows used for empirical training and descent in this sublevel. Its bounds on the perturbations, simultaneous sampling event, existence for the two inclusions and descent estimates are unchanged. Thus the powers $P,T,C_{\rm s}$ of those results give exactly assertions 1 and 2, completing the proof. $\square$
