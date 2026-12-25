# Four lines whose last weight is at most one twentieth of the third

An incoming block of three new lines without old lines converges to the prescribed measure for arbitrary finite offsets whenever its normalized reserve is at most $1/20$. For networks this gives the convergence, finite sample and learning time conclusions for all lists of four weights in a fixed compact subinterval of $(0,\infty)$ whose smallest weight is at most one twentieth of the next one, with no further condition on the other three weights and their dates.

We write CG, CP, CW, CT, TW and FW for `PROOF_CLOSE_GROUPS.md`, `PROOF_CLOSE_PAIR.md`, `PROOF_CLOSE_WEIGHTS.md`, `PROOF_CLOSE_TRIPLES.md`, `PROOF_THREE_WEIGHTS.md` and `PROOF_FOUR_WEIGHTS.md`. All terminating decimals in inequalities are exact.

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

**Theorem 1.** For orthonormal teachers and the activations $|x|$ and ReLU in (1) let $k=4$ and fix $\kappa\ge1$. There is $0<P<\infty$ depending only on $\kappa$, and for each $A>0$ there are $T,C_{\rm s}>0$ depending only on $\kappa,A$, with the following property. Fix $c_1,c_2>0$. Allow deterministic data varying with $D$ such that
$$
 \kappa\ge a_1\ge a_2\ge a_3\ge a_4\ge1/\kappa,\qquad a_4\le a_3/20,\qquad
 c_1/D\le S_0\le c_2D . \tag{4}
$$
Then as $D\to\infty$ the following assertions hold.

1. **Population flow.** For every $m\ge\lceil D^P\rceil$ the loss at normalized time $t_0$ is $o(1)$ in probability. With probability $1-o(1)$ the parameters converge to an exact fit. In the uniform continuum the loss at $t_0$ is $o(1)$ and for each sufficiently large $D$ it tends to zero as time tends to infinity.
2. **Finite samples and full batch descent.** Take $m=\lceil D^P\rceil$. With joint probability $1-o(1)$, simultaneously for both models and every prefix $N\ge\lceil D^{C_{\rm s}}\rceil$, all empirical flows have **population loss** at most $D^{-A}$ at physical time $D^T$. Both inclusions admit global solutions. Every full batch descent with step $D^{-C_{\rm s}}$ has this accuracy at index $\lfloor D^{C_{\rm s}+T}\rfloor$.
3. **Learning times.** In the uniform continuum, for fixed $1/2<q<1$ and $0<\theta<1$, the first normalized time with $M\{u_i^2\ge q\}\ge\theta a_i$ is $t_i+O(1)$. The same estimate holds for first simultaneous attainment within an exact tie. For a cut after a distinct date let $I$ contain all lines through it. At times with diverging delay after that date and diverging time remaining to the next distinct date, requiring only the delay for the final cut,
$$
 M_{\rm proj}=\sum_{i\in I}a_i\pi_i+\sum_{j\notin I}a_j\delta_0+o(1),
 \qquad \frac{\mathcal L}{\ell^2\mu^2}=\frac\beta2\sum_{j\notin I}a_j^2+o(1). \tag{5}
$$
The measure error is weak.

The asymptotics are uniform over the lists and the values $S_0$ in (4) and over the population widths. Events may depend on the data. Dimension thresholds may depend on $c_1,c_2$ and time offsets also on $q,\theta$. The empirical assertions concern the specified finite times.

There is no condition on $a_1,a_2,a_3$ or on the gaps between their dates beyond (4). The lists in (4) exist exactly for $\kappa\ge\sqrt{20}$. The dimension threshold is not explicit.

**Relation to the earlier theorems.** TW Theorem 2 gives success of blocks of three new lines for every number of old lines, for normalized reserve up to an absolute positive constant which is not explicit. Through FW Theorem 1 it gives the conclusions above when $a_4/a_3$ is at most that constant. Here the constant is the explicit number $1/20$, for no old lines, which is the case met by the first three of four lines. For each fixed list of four weights the conclusions are already contained in FW Theorem 1 without any condition on the ratio.

**What is not covered.** The case of varying lists for which the first three dates stay within bounded distance of one another, the fourth separates from them, and $a_4/a_3$ has limit points above $1/20$ (and above the constant of TW Theorem 2) is not treated here. By the last part of FW Section 9 the assertion for all varying lists of four weights is equivalent to success of blocks of three lines without old lines for all normalized reserves in $[0,1]$.

## 2. Incoming blocks

We use CT (7) to (11) with three new lines and no old lines, in units with common new weight one. For common weight $a>0$, divide weights, masses and potentials by $a$, energy by $a^2$ and multiply translated time by $a$. The incoming factors are unchanged. Thus a common weight $a$ with reserve $b'$ has **normalized reserve** $b=b'/a$.

Identify the closed unit ball of $\mathbb R^3$ with the hemisphere $u=(x,y)$, $y=\sqrt{1-|x|^2}$. Let $\nu$ be a positive measure on the ball invariant under each coordinate reflection and put
$$
\begin{aligned}
 J(z)&=\sqrt{1-z^2}+z\arcsin z-1,\qquad U(z)=\arcsin(z)/z,\quad U(0)=1,\\
 R&=\nu(1),\qquad c=R-3-b,\qquad
 f(x)=\sum_iJ(x_i)-\int J(x\cdot v)d\nu(v),\\
 B_i&=\int v_i^2d\nu,\qquad F_i=1-B_i,\qquad
 D_i=f(e_i),\qquad H_i=\alpha-\int v_i\arcsin v_i\,d\nu,\\
 E&=\tfrac12\iint(1+J(x\cdot v))\,d(\nu-M_*)(x)\,d(\nu-M_*)(v),\qquad M_*=\sum_i\pi_i+b\delta_0 .
\end{aligned} \tag{6}
$$
Use the spherical gradient $\nabla_s$ on the lift, extending evenly across $y=0$. Take independent standard normal labels $g_i$ with joint law $\mathbb P$. An incoming block is an entire solution with bounded mass and measurable labelled paths $u(t,g),w(t,g)$ with $\nu_t=x(t,\cdot)_\#(w(t,\cdot)d\mathbb P)$, where for almost every label $y,w>0$ at every finite time and, with $p=x/y$,
$$
 \dot u=\nabla_s f,\qquad (\log w)'=4(f(x)-c) . \tag{7}
$$
For $\tau^{\rm o}_i\ge0$ with $\min_i\tau^{\rm o}_i=0$ (the offsets) put $\lambda_i=e^{-\tau^{\rm o}_i}$. Require for some $\gamma>0$ at $-\infty$
$$
\begin{gathered}
 \nu\rightharpoonup (3+b)\delta_0,\qquad |c|+\max_i B_i=O(e^{\gamma t}),\qquad e^{-t}p_i(t,g)\to\lambda_i g_i,\\
 w(t,g)=(3+b)\exp\left(4\int_{-\infty}^t[f(v,x(v,g))-c(v)]\,dv\right).
\end{gathered} \tag{8}
$$
The block is successful if CT (11) holds. In particular then $E(t)\to0$ and $\nu(t)\rightharpoonup M_*$ as $t\to+\infty$.

**Theorem 2.** For orthonormal teachers and either of the activations $|x|$ and ReLU, every incoming block (6) to (8) with three new lines, no old lines, arbitrary finite offsets and normalized reserve $0\le b\le1/20$ is successful.

In the rest of the text put $\lambda=4\beta$, $k_0=\alpha/\beta$, $l_0=k_0/2-1$. We have $\lambda>2.28$ and $l_0>0$. For a square $z\in[0,1]$ write
$$
 J_z=J(\sqrt z),\qquad U_z=U(\sqrt z),\qquad J_z=\sum_{m\ge1}\eta_mz^m,\qquad
 \eta_m=\frac{\binom{2m-2}{m-1}}{4^{m-1}(2m-1)2m} \tag{9}
$$
by CG (14). Thus $J_z'=U_z/2$, $J_1=\beta$, $U_1=\alpha$, $\eta_1=1/2$ and $\eta_2=1/24$. Write $p_j=v_j^2$ for the squares of a source $v$, no longer using $p$ for the ratio in (7). Unless another measure is shown, integrals in $v$ or $p$ are against $\nu$.

A **law** is a finite positive measure $\nu$ on the closed unit ball of $\mathbb R^3$, invariant under each coordinate reflection, with
$$
 B_i>0\ (i=1,2,3),\qquad R=3+b+c,\qquad f=c,\quad\nabla_sf=0\ \text{ on }\operatorname{supp}\nu . \tag{10}
$$
Its energy is $e=E$. Integrating $f=c$ gives $\int S\,d\nu-\langle\nu,\nu\rangle=Rc$, where
$$
 S(v)=\sum_jJ_{p_j},\qquad \langle\mu,\mu'\rangle=\iint J(v\cdot w)\,d\mu(v)\,d\mu'(w) .
$$
Expanding the square in (6), where $J(x\cdot0)=0$, therefore gives
$$
 2e=c^2+3\beta-2\int S\,d\nu+\langle\nu,\nu\rangle=\sum_jD_j-(3+b)c . \tag{11}
$$
By CG (17), whose proof uses only (10), $c\le\beta^2/2<.163$. Also $c\ge-3-b$ since $R\ge0$.

For $i\in\{1,2,3\}$ and the other two indices $j,k$ put
$$
 \Phi_i=\lambda(\beta F_j+\beta F_k-2c)+\frac{4\beta H_i}{\alpha}
 -2\beta(F_i)_+-\beta(F_j)_+-\beta(F_k)_+ . \tag{12}
$$

## 3. A static inequality suffices

**Proposition 3.** Consider an incoming block (6) to (8) with any $b\ge0$ and finite offsets which is not successful. Its set $\mathcal K$ of weak limits at $+\infty$ consists of laws of one common energy $e>0$. It contains a law with $c=0$, and for some $i$ it contains a law with $\Phi_i\le0$.

**Proof.** By CT Section 3 the energy decreases to a limit $e$ and failure means $e>0$. The set $\mathcal K$ is compact and connected, the trajectory approaches it, and every state in it satisfies (10) by CT (13), (14). In CT (18) to (28) we use only statements without a restriction on $b$. The restriction in CT (20) enters there in CT (20) and (31), which are not used. Constants and errors in this proof may depend on the block.

As in CT (18) put $C(t)=\int_0^tc$, $X=-C$, $Q_*=\max_{[0,t]}C$, $P_j=\int_0^tF_j$, $P_j^*=\max_{[0,t]}P_j$, $G_j=\int_0^t(D_j-c)$, $r_j=\max_{[0,t]}G_j$ and $M_t=\max_jr_j$.

*Rows that stay near the origin.* For $t\ge2$,
$$
 4X(t)\le\sum_jP_j^*(t)+O(1+\log t). \tag{13}
$$
For the proof let $0<\Delta_j\le1/16$ and take labels with $|g_j|\le\Delta_j/4$. By CG (49) the ratio $x_j/y$ is at most $\Delta_j$ in absolute value at time zero. The weights of these labels at time zero are bounded below by a positive constant by CG (50), (53), and the probability of the set is at least a positive constant times $\prod_j\Delta_j$. Put $\Delta_j=t^{-4}\exp(-P_j^*(t))$. By CG (16) the logarithmic rate of $|x_j/y|$ is at most $F_j+\beta x_j^2$. Up to first contact of $\max_j|x_j/y|$ with $t^{-2}$ these ratios are therefore at most $\Delta_j\exp(P_j(v)+\beta t^{-3})\le t^{-4}e^{\beta/8}<t^{-2}$ at each time $v\le t$. So there is no contact through time $t$. There $|f|\le K|x|^2=O(t^{-8})$ by the bound after CG (15). By (7) each log weight increases by at least $4X(t)-O(1)$. Since the total mass is bounded, $4X(t)+\sum_j\log\Delta_j\le O(1)$, which is (13).

By CT (24), $(4\beta-2)P_j^*\le4Q_*+O(1+\log t)$ for each $j$. Hence, as $3/(4\beta-2)<10.7$,
$$
 X(t)\le10.7\,Q_*(t)+O(1+\log t). \tag{14}
$$

*Times with nonpositive axial integral.* Put $\varphi_j(z)=1-\int v_j^2U(zv_j)/U(z)\,d\nu$, so that $\varphi_j(1)=H_j/\alpha$. As $z\to1$, $\varphi_j(z)\to\varphi_j(1)$ uniformly in time, since the mass is bounded and $U$ is uniformly continuous on $[0,1]$. Fix any $z_0<1$ sufficiently close to one for CT (21), (27) and put $I_j=\int_0^t\varphi_j(z_0)$. We claim that for some $j$ there are arbitrarily large times with $I_j\le0$. Otherwise every $I_j$ is bounded below on $[0,\infty)$, since it is bounded on compact intervals. Then CT (27) gives
$$
 4\beta r_i(t)\le\sum_{j\ne i}\max_{0\le v\le t}(r_j(v)-r_i(v))+o(t)\qquad(i=1,2,3). \tag{15}
$$
By CT (19), $\sum_jG_j(t)=2et+bC(t)+o(t)$. There are times $t_n\to\infty$ with $C(t_n)\ge-o(t_n)$. If $C$ is unbounded above take times of new maxima of $C$. If $C$ is bounded above all late times qualify by (14). At these times $M_{t_n}\ge\tfrac13\sum_jG_j\ge\tfrac23et_n-o(t_n)$. Take $i$ with $r_i(t_n)=M_{t_n}$. Since $r_i\ge0$ and each $r_j$ is nondecreasing, both maxima in (15) are at most $M_{t_n}$. Thus $4\beta M_{t_n}\le2M_{t_n}+o(t_n)$, which is impossible as $4\beta>2.28$.

*A law with $c=0$.* If $c<0$ throughout $\mathcal K$, then by compactness $c\le-\delta$ there for some $\delta>0$, hence $c\le-\delta/2$ at late times. So $Q_*$ is bounded while $X$ grows linearly, against (14). Hence $\mathcal K$ contains a state with $c\ge0$. If $H_j>0$ throughout $\mathcal K$ for all $j$, then by compactness and the uniform convergence of $\varphi_j(z)$ we can take $z_0$ so close to one that all $\varphi_j(z_0)$ are bounded below by a positive constant at late times. This contradicts the claim just proved. Hence $\mathcal K$ contains a state with some $H_i\le0$. There $c\le0$ by CG Lemma 4. The function $c$ is continuous on the connected set $\mathcal K$, so it vanishes somewhere on it.

*Two rows.* Suppose now that $\Phi_i>0$ on $\mathcal K$ for all $i$. Each $\Phi_i$ is weakly continuous, so there is $\delta>0$ with $\Phi_i\ge4\delta$ on $\mathcal K$ for all $i$, and $\Phi_i\ge3\delta$ along the flow at all late times. Fix $z_0$ as above and also so that $4\beta|\varphi_i(z_0)-H_i/\alpha|\le\delta$ at all times and for all $i$. By the claim there are a fixed $i$ and times $T\to\infty$ with $I_i(T)\le0$. Let $j,k$ be the other indices. CT (23) for the row $j$, multiplied by $\beta$, reads
$$
 \lambda(\beta P_j-C)(T)\le\beta(P_i^*+P_k^*)(T)+O(\log T).
$$
Add the same inequality for $k$. Since $P_l^*(T)\le\int_0^T(F_l)_+$ and $4\beta I_i(T)\le0$, we obtain
$$
 \int_0^T\left[\lambda(\beta F_j+\beta F_k-2c)+4\beta\varphi_i(z_0)-2\beta(F_i)_+-\beta(F_j)_+-\beta(F_k)_+\right]dt\le O(\log T). \tag{16}
$$
The integrand differs from $\Phi_i$ by at most $\delta$ and is therefore at least $2\delta$ at late times. The left side is at least $2\delta T-O(1)$, a contradiction for large $T$. $\square$

The positive parts are integrated along the flow itself. No average of states enters.

## 4. The error in tensor coordinates

For $x$ in the ball let $\Psi(x)=(\sqrt{\eta_m}\,x^{\otimes2m})_{m\ge1}$, so $\langle\Psi(x),\Psi(v)\rangle=J(x\cdot v)$. For a law put
$$
 z=\sum_j\Psi(e_j)-\int\Psi(v)\,d\nu ,\qquad \langle z,\Psi(x)\rangle=f(x),\qquad \|z\|^2=2e-c^2 , \tag{17}
$$
the last by CG (14). By the reflections only entries with an even number of copies of each index are nonzero in $z$. An entry is **pure** if all its indices are equal and **mixed** otherwise. Mixed entries of $z$ are nonpositive, since the poles contribute only to pure ones. Let $X,Y$ here be the squared norms of the pure and mixed parts of $z$, so $X+Y=2e-c^2$.

For each $j$ let $\tau_j=\max\{x_j^2:x\in\operatorname{supp}\nu\}$ and $s_j=1-\tau_j$. Since $B_j>0$, $\tau_j>0$. Fix $j$ and a support point with $x_j=\sqrt{\tau_j}>0$. Suppose first $s_j>0$ and drop the index on $\tau,s$. Write the lift as $x(\theta)=\cos\theta\,e_j+\sin\theta\,\omega$ with $\omega$ a unit vector of $\mathbb R^4$ perpendicular to $e_j$, and put
$$
 r=\cos\theta=\sqrt\tau,\qquad u=\sin\theta=\sqrt s,\qquad q=\frac u{2r},\qquad
 \mathcal E_j=\Psi(e_j)-\Psi(x(\theta))+q\,\partial_\theta\Psi(x(\theta)) , \tag{18}
$$
where $\Psi$ uses the first three coordinates. The derivative exists in norm, since on unit vectors of $\mathbb R^4$ the squared norms of the derivatives sum to $\sum2m\eta_m=\alpha$ uniformly. By $f=c$ and $\nabla_sf=0$ at $x$,
$$
 D_j-c=\langle z,\mathcal E_j\rangle . \tag{19}
$$
Average $\mathcal E_j$ over the coordinate reflections of $x$, which preserves (19). Then delete its positive mixed entries, which can only increase the right side of (19). Keep the notation $\mathcal E_j$ and use (19) with $\le$. If $s_j=0$ then $D_j=c$ and we put $\mathcal E_j=0$.

**Lemma 4.** With $\theta=\arcsin u$ define for $0<s<1$
$$
 W(s)=\frac{\alpha(1-r)^4}{4\tau}+\theta\left(1+\frac s4\right)+ur+\frac{u^3}{4r}-2u , \tag{20}
$$
$$
 P(s)=\beta-2J_\tau-sU_\tau+J_{\tau^2}+s\tau U_{\tau^2}
 +\frac{s^2}4\left(U_{\tau^2}+\frac1{\sqrt{1-\tau^2}}\right)+\frac{s^4}{24(1-1.2s^2)}\quad(1.2s^2<1), \tag{21}
$$
$$
 B(s)=\beta-J_\tau^2/J_{\tau^2} , \tag{22}
$$
where $\tau=1-s$, $r=\sqrt\tau$, $u=\sqrt s$, and put $W(0)=P(0)=B(0)=0$. Then

1. $\|\mathcal E_j\|^2\le W(s_j)$, and $W$ is nondecreasing,
2. the pure part of $\mathcal E_j$ has squared norm at most $P(s_j)$, and $P$ is nondecreasing,
3. if $0\le\sigma_l\le s_l$ for $l=1,2,3$ then $X\ge\sum_lB(\sigma_l)$.

**Proof.** (1) Use all four coordinates in $\Psi$, which does not decrease norms, and average (18) only over the two signs of $\omega$. The further averages, the projection and the deletion do not increase the norm. For unit vectors at angle $a\in[0,\pi]$ the kernel is $K(a)-1$ with $K(a)=\sin a+(\alpha-a)\cos a$. Here
$$
 K'(a)=-(\alpha-a)\sin a,\qquad K''(a)=\sin a-(\alpha-a)\cos a,\qquad -K''(0)=\alpha .
$$
Two copies with equal sign of $\omega$ have inner product $\alpha-1+q^2\alpha$, two with opposite signs $K(2\theta)-2qK'(2\theta)+q^2K''(2\theta)-1$, and the product with $\Psi(e_j)$ is $K(\theta)-qK'(\theta)-1$. The constants cancel, so the squared norm is
$$
 \alpha+\tfrac12\left[\alpha(1+q^2)+K(2\theta)-2qK'(2\theta)+q^2K''(2\theta)\right]-2\left[K(\theta)-qK'(\theta)\right]. \tag{23}
$$
Substitute $\sin2\theta=2ur$, $\cos2\theta=1-2s$ and $q^2=s/(4\tau)$. The terms without $\alpha$ and without a factor $\theta$ are $ur+u^3/(4r)-2u$. The coefficient of $\alpha$ is $2+s^2/(4\tau)-2r-s/r=(1-r)^4/(4\tau)$, and that of $\theta$ is
$$
 -1+\frac{s(1-2s)}{4\tau}+2r+\frac sr=1+\frac s4-\frac{(1-r)^4}{4\tau}.
$$
So (23) is (20) with $\alpha-\theta$ in place of $\alpha$, hence at most $W(s)$. The first term of (20) is nondecreasing in $s$. The $u$ derivative of the rest is $1/r+r-2+\theta u/2+u^4/(4r^3)\ge0$.

(2) The entry of $\mathcal E_j$ with all $2m$ indices equal to $j$ is $\sqrt{\eta_m}$ times $1-\tau^m-ms\tau^{m-1}$. This is nonnegative and has $s$ derivative $m(m-1)s\tau^{m-2}\ge0$. The sum of $\eta_m$ times its square is the part of (21) before the last term, by (9), $\sum m\eta_mz^{m-1}=U_z/2$ and
$$
 \sum_mm^2\eta_mz^{m-1}=(zJ_z')'=\tfrac14\left(U_z+(1-z)^{-1/2}\right)
$$
at $z=\tau^2$. The entry with all indices equal to $l\ne j$ is $\sqrt{\eta_m}\,(m-1)x_l^{2m}$. As $\sum_{l\ne j}x_l^{4m}\le s^{2m}$, these entries contribute at most $\sum_{m\ge2}\eta_m(m-1)^2s^{2m}$. The first term is $s^4/24$ and the ratio of successive terms is
$$
 \frac{(2m-1)^2m^2}{(2m+1)(2m+2)(m-1)^2}\,s^2\le\frac65s^2\qquad(m\ge2),
$$
since $6(m-1)^2(2m+1)(2m+2)-5m^2(2m-1)^2=4m^4+8m^3-41m^2+12m+12$ vanishes at $m=2$ and increases for $m\ge2$. This proves the bound and its monotonicity.

(3) On axis $l$ the pure entries of $z$ are $\sqrt{\eta_m}\,(1-\int p_l^m\,d\nu)$ with $p_l\le A:=1-\sigma_l$ on the support. The case $A=1$ is trivial. In the space of sequences with weights $\eta_m$ let $\rho_m=1-A^mJ_A/J_{A^2}$. It is orthogonal to $(A^m)$, increasing in $m$, and has squared norm $\langle\rho,1\rangle=B(\sigma_l)$. For $0\le p\le A$ the factor $(p/A)^m$ is nonincreasing in $m$, so $\sum\eta_m\rho_mA^m(p/A)^m\le0$. Pairing $\rho$ with $1-\int p_l^m\,d\nu$ gives at least $B(\sigma_l)$, and Cauchy's inequality gives the assertion. $\square$

**Products of two errors.** For distinct $j,l$ with $s_j,s_l\le\bar s\le1/2$ the pure parts satisfy
$$
 \langle \mathcal E_j,\mathcal E_l\rangle_{\rm pure}\le s_j^2s_l^2\sum_{m\ge2}\eta_m(m-1)^2\left[m\bar s^{\,m-2}+\bar s^{\,2m-4}\right]
 <\begin{cases}.24\,s_j^2s_l^2&(\bar s=1/3),\\ .34\,s_j^2s_l^2&(\bar s=1/2).\end{cases} \tag{24}
$$
Indeed $1-\tau^m-ms\tau^{m-1}\le\binom m2s^2$ by Taylor's formula. On axis $j$ the product is at most $\binom m2s_j^2(m-1)s_l^m$, similarly on axis $l$, and on the third axis at most $(m-1)^2s_j^ms_l^m$.

A mixed entry of (18) with $2h_j$ copies of $j$ among its $2m$ indices is $-\sqrt{\eta_m}$ times the monomial in $x$ times $1-m+h_j/\tau_j$. It survives the deletion only if $h_j>(m-1)\tau_j$. Two errors can keep a common mixed entry only if also $h_l>(m-1)\tau_l$, where $h_j+h_l\le m$. For $m=2$ this leaves $h_j=h_l=1$. There the monomial in $\mathcal E_j$ is at most $\tau_js_j$, the factor is $s_j/\tau_j$, and each entry is at most $\sqrt{\eta_2}\,s_j^2$ in absolute value. There are six positions for the indices, so the products cost at most $6\eta_2s_j^2s_l^2=.25s_j^2s_l^2$. For $m\ge3$ there is no common entry in each of the following ranges.

* $s_j,s_l\le1/3$. From $(m-1)\tfrac43<m$ we get $m=3$, and then $h_j,h_l>4/3$ gives $h_j+h_l\ge4$.
* One of $s_j,s_l$ is at most $.45$ and the other at most $.33$. From $1.22(m-1)<m$ we get $m\le5$. The two lower bounds on the integers $h$ are $2,2$ for $m=3$, then $2,3$ for $m=4$, and $3,3$ for $m=5$, each with sum above $m$.
* One is at most $.5$ and the other at most $.2$. From $1.3(m-1)<m$ we get $m\le4$, and the lower bounds are $2,2$ and $2,3$.

## 5. The least energy at a law with $c=0$

**Lemma 5.** For every $b\ge0$, a law with $c=0$ and $e>0$ satisfies $2e>.0193$.

**Proof.** By (11), (17) and (19) with $c=0$, putting $\mathcal E=\sum_j\mathcal E_j$,
$$
 X+Y=2e=\sum_jD_j\le\langle z,\mathcal E\rangle . \tag{25}
$$
Suppose $2e\le.0193$. By Lemma 4 and $B(\sigma)>.0193$ at $\sigma=\lfloor2^{20}/3\rfloor/2^{20}$ every $s_j$ is less than $1/3$.

*Small errors.* Let all $s_j\le.04$ and $u_j=\sqrt{s_j}\le.2$. We show
$$
 W(s)\le.172u^3,\qquad B(s)\ge.174u^3\qquad(0\le u\le.2). \tag{26}
$$
For $W$ use $1-r\le.5052s$, $r\le1-s/2-s^2/8$, $1/r\le1+.52s$ and $\theta\le u+u^3/6+.077u^5$. The first term of (20) is at most $.03u^8$. The terms in $u$ cancel, those in $u^3$ sum to $u^3/6$, and
$$
 W/u^3\le\tfrac16+.1237u^2+.0193u^4+.03u^5<.172 .
$$
For $B$ put $\gamma(v)=v-\sqrt{1-v^2}\arcsin v$ and $w=\sqrt{1-\tau^2}=u\sqrt{2-s}$. Since $\arcsin r=\alpha-\theta$, we have $J_\tau=\alpha r-1+\gamma(u)$ and $J_{\tau^2}=\alpha\tau-1+\gamma(w)$. With $x=1-r$ we have $2x-s=x^2$ and
$$
 \beta J_{\tau^2}-J_\tau^2=-\alpha x^2+\beta(\gamma(w)-2\gamma(u))+\gamma(u)(2\alpha x-\gamma(u)). \tag{27}
$$
The derivative $\gamma'(v)=v\arcsin v/\sqrt{1-v^2}$ has the series $v^2+\tfrac23v^4+\tfrac8{15}v^6+\cdots$ with decreasing coefficients, so
$$
 \tfrac{v^3}3+\tfrac{2v^5}{15}\le\gamma(v)\le\tfrac{v^3}3+\tfrac{2v^5}{15}+\tfrac{8v^7}{105(1-v^2)} .
$$
In particular $\gamma(u)\le.339u^3$ and $\gamma(w)\le.346w^3\le.979u^3$. By $(2-s)^{3/2}\ge2\sqrt2(1-3s/4)$ and $(2-s)^{5/2}\ge(1.96)^{5/2}$,
$$
 \gamma(w)-2\gamma(u)\ge.276u^3-.265u^5 .
$$
Also $\alpha x^2\le.401u^4$ and, by $2x\ge s$, the last term of (27) is at least $\tfrac{u^3}3(\alpha u^2-.339u^3)\ge.5u^5$. Hence (27) is at least $u^3(.157-.401u+.348u^2)$. On the other hand $J_{\tau^2}=\beta-\alpha s+\gamma(w)\le.5708-1.374u^2$. The difference
$$
 .157-.401u+.348u^2-.174(.5708-1.374u^2)\ge.0576-.401u+.587u^2
$$
decreases on $[0,.2]$ and is positive at $.2$. Dividing by $J_{\tau^2}>0$ gives (26).

By (25) and Cauchy's inequality $\|z\|\le\|\mathcal E\|$. The products in Section 4 with $\bar s=1/3$ and $u_j^4u_l^4\le(u_j^8+u_l^8)/2$ give
$$
 .174\sum u_j^3\le X\le\|z\|^2\le\|\mathcal E\|^2\le.172\sum u_j^3+.98\sum_{j<l}u_j^4u_l^4\le(.172+.98(.2)^5)\sum u_j^3 .
$$
Since $.98(.2)^5<.0004$, all $u_j$ vanish. Then $\mathcal E=0$, and (25) gives $e=0$, a contradiction.

*The remaining errors.* Let $s_j$ lie in $[\sigma_j,\sigma_j']$ with $\sigma'_j\le1/3$ and put $\Sigma=2\sum_{j<l}(\sigma_j'\sigma_l')^2$,
$$
 B_0=\sum_jB(\sigma_j),\qquad P_0=\sum_jP(\sigma_j')+.24\Sigma,\qquad W_0=\sum_jW(\sigma_j')+.49\Sigma .
$$
By Section 4 these bound $X$ from below and the squared norms of the pure part of $\mathcal E$ and of $\mathcal E$ from above. For $0<a\le h$ apply Young's inequality to the pure and the mixed parts of (25). With $p_E$ the squared norm of the pure part of $\mathcal E$,
$$
 2e\le aX+hY+\frac{p_E}{4a}+\frac{W_0-p_E}{4h}\le2eh-(h-a)B_0+\frac{P_0}{4a}+\frac{W_0-P_0}{4h} . \tag{28}
$$
The second step collects the coefficient $1/(4a)-1/(4h)$ of $p_E$. It is nonnegative because $a\le h$, and this is needed since $P_0$ is only an upper bound of $p_E$. If $h\ge1$ and
$$
 (h-a)B_0-(h-1)(.0193)>\frac{P_0}{4a}+\frac{W_0-P_0}{4h} , \tag{29}
$$
then (28) contradicts $2e\le.0193$. After relabelling $s_1\ge s_2\ge s_3$. The certificate gives finitely many boxes on the mesh $2^{-20}$ covering $\{1/3\ge s_1\ge s_2\ge s_3\ge0\}$ up to the cut above. On each box all $\sigma'_j\le.04$, or $B_0>.0193$, or (29) holds for the indicated $a,h$ in $10^{-3}\mathbb Z$. Each alternative is a contradiction. $\square$

**Use of the threshold.** For $b>0$ three pole pairs of mass $1-c/\beta$ each with $c=-\beta b/(3+\beta)$ form a law. It has $\beta F_j=\beta H_j/\alpha=c$, so $\Phi_i=4c<0$ for every $i$. By (11) its energy satisfies $2e=\beta b^2/(3+\beta)$, which is below $.0004$ for $b\le1/20$. So Proposition 8 below fails without its hypothesis on the energy for every $0<b\le1/20$, at some laws with $c<0$, and Lemma 5 does not extend to $c<0$. The proof of Theorem 2 uses that the energy is constant on $\mathcal K$.

## 6. Linear inequalities at a law

All inequalities in this section have the form $\int g\,d\nu+(c_r+bd_r)c\le\rho$. Let $\tau_j\in[a_j,A_j]$. Where $c^2$ occurs we use $c^2\ge2c_0c-c_0^2$ with any real $c_0$.

**First comparison.** For every $j$, with $t=\tau_j$ and $p=p_j$,
$$
 k_0c+\int\left[(1-t)pU_{tp}+k_0J_{tp}\right]d\nu\le(1-t)U_t+k_0J_t+l_0(1-t). \tag{30}
$$
The integrand and the right side are nondecreasing in $t$, so $t$ may be replaced by $a_j$ on the left and by $A_j$ on the right.

Proof. Put $L(u)=k_0J(u)-u\arcsin u$ and take a support point $x$ with $x_j=\sqrt t$. By stationarity $x\cdot\nabla f=\partial_jf/x_j$ there, as noted before CG (27). Since $f(x)=c$,
$$
 k_0c=\frac{\partial_jf(x)}{x_j}+\sum_lL(x_l)-\int L(x\cdot v)\,d\nu .
$$
The first inequality of CG (25), averaged over the sign of $v_j$, bounds the total source contribution to $-\partial_jf/x_j+\int L$ below by the integral in (30). The teacher terms are $U_t+L(\sqrt t)=(1-t)U_t+k_0J_t$ and, by CG (21), $\sum_{l\ne j}L(x_l)\le l_0(1-t)$. The $t$ derivative of the integrand is $l_0pU_{tp}+(1-t)p^2U'_{tp}\ge0$ and that of the right side is $l_0(U_t-1)+(1-t)U'_t\ge0$, with $U'_z=dU_z/dz$.

**Second comparison.** For every $j$, with $t=\tau_j$,
$$
 -\int J_{tp_j}\,d\nu-\tfrac23(1-t)\int|v|^2d\nu-c\le-J_t, \tag{31}
$$
$$
 -\int J_{p_j}\,d\nu-\tfrac23(1-t)\int|v|^2d\nu-c\le-\beta+\tfrac\alpha2(1-t). \tag{32}
$$
In (31) replace $t$ by $A_j$ in the first term, by $a_j$ in the second and on the right. In (32) replace $t$ by $a_j$.

Proof. At the same support point $c\ge J_t-\int J(x\cdot v)d\nu$. Put $a=\sqrt t\,|v_j|$ and let $w$ be the absolute value of the remaining part of $x\cdot v$. Then $a+w\le1$ and, since $1-(a\pm\xi w)^2\ge(1-\xi)(1-a^2)$ for $0\le\xi\le1$ by concavity,
$$
 \tfrac12\left(J(a+w)+J(a-w)\right)-J(a)=w^2\int_0^1(1-\xi)\,\frac{J''(a+\xi w)+J''(a-\xi w)}2\,d\xi\le\frac{2w^2}{3\sqrt{1-a^2}}
$$
for $a<1$, where $J''(z)=(1-z^2)^{-1/2}$. For $a=1$ we have $w=0$ and there is no increase. The average of $w^2$ over the other signs is at most $(1-t)(|v|^2-p_j)$, and
$$
 \frac{|v|^2-p_j}{\sqrt{1-tp_j}}\le\frac{|v|^2-p_j}{\sqrt{1-p_j}}\le|v|^2,
$$
since $|v|^2\sqrt{1-p_j}\ge|v|^2(1-p_j)\ge|v|^2-p_j$ for $p_j<1$. The left side is read as zero at $p_j=1$. This gives (31). For (32) use $J_{tp}\le J_p$ and $\beta-J_t\le\alpha(1-t)/2$.

**Comparison measures.** For every finite positive measure $\mu$ on the ball, with $J_\mu(v)=\int J(v\cdot w)\,d\mu(w)$,
$$
 \int(2J_\mu-S)\,d\nu+(3+b)c+c^2\le\langle\mu,\mu\rangle . \tag{33}
$$
Proof. The kernel has nonnegative coefficients in (9), so $\langle\nu-\mu,\nu-\mu\rangle\ge0$. Insert $\langle\nu,\nu\rangle=\int S\,d\nu-Rc$ and $R=3+b+c$.

We may average $\mu$ over the reflections. Two kinds of $\mu$ are used.

* *Rotational.* $\mu$ is $m$ times the uniform probability on the unit sphere, plus $q$ times that on the unit circle in the plane $v_1=0$, plus unit pole pairs on the axes with masses $w_1,w_2,w_3$. Then $J_\mu(v)=m\kappa_{\rm s}(|v|^2)+q\kappa_{\rm c}(p_2+p_3)+\sum_jw_jJ_{p_j}$ with
$$
 \kappa_{\rm s}(z)=\sum_{m'\ge1}\frac{\eta_{m'}z^{m'}}{2m'+1},\qquad
 \kappa_{\rm c}(z)=\sum_{m'\ge1}\eta_{m'}\binom{2m'}{m'}\frac{z^{m'}}{4^{m'}} . \tag{34}
$$
The uniform sphere has product $\kappa_{\rm s}(1)=\int_0^1J(z)\,dz=3\pi/8-1$ with every probability on the unit sphere. The circle has product $\kappa_{\rm c}(1)=4/\pi-1$ with itself and with the pole pairs in its plane, and zero with the first pair. Different pole pairs have product zero and each has product $\beta$ with itself. For these $\mu$ we drop $c^2\ge0$ in (33).

* *Planar.* $\mu$ has finitely many atoms $w$ of masses $\varpi$ with squares $q_l=w_l^2$ in $\tfrac1{200}\mathbb Z$. After averaging the reflections and dropping nonnegative terms of the series which mix $p_1$ with $p_2,p_3$,
$$
 J_\mu(v)\ge\sum_w\varpi\left[J_{q_1p_1}+h_w(p_2,p_3)\right],\qquad
 h_w(p_2,p_3)=\tfrac12\sum_\pm J\left(\sqrt{q_2p_2}\pm\sqrt{q_3p_3}\right). \tag{35}
$$

**Norm inequalities.** Let $s'_j=1-a_j$. If $s'_j<1$ then for every $q>0$ and both signs
$$
 \pm(D_j-c)\le q(2e-c^2)+\frac{W(s'_j)}{4q} . \tag{36}
$$
This follows from (17), Lemma 4 and the equality (19) for the averaged error before the deletion, which has the same bound $W$. By (11) and $D_l=\beta-\int J_{p_l}d\nu$ it is linear in $\nu$, $c$, $bc$ and $c^2$. It is used for $s'_j\le.75$.

Let $I$ be one of $\{2\},\{3\},\{2,3\},\{1,2,3\}$. If $I$ has one element assume that $s'_j\le.55$ there. Otherwise assume that the largest $s'_j$ with $j\in I$ is at most $.45$ and the others at most $.33$, or that the largest is at most $.5$ and the others at most $.2$. Put $\Sigma=2\sum_{j<l,\,j,l\in I}(s_j's_l')^2$, $P_I=\sum_{j\in I}P(s'_j)+.34\Sigma$ and $W_I=\sum_{j\in I}W(s_j')+.59\Sigma$. Then for $0<a\le h$
$$
 \sum_{j\in I}(D_j-c)\le h(2e-c^2)-(h-a)\sum_{l=1}^3B(1-A_l)+\frac{P_I}{4a}+\frac{W_I-P_I}{4h} . \tag{37}
$$
The proof is that of (28), with $X+Y=2e-c^2$, Lemma 4 and the products of Section 4 with $\bar s=1/2$. Again $a\le h$ is needed because the upper bound $P_I$ is inserted after collecting the coefficient $1/(4a)-1/(4h)$. No lower bound on $h$ is required.

**Energy.** If $2e\ge.0193$ then by $2e\ge\|z\|^2\ge X$ and Lemma 4
$$
 2e\ge\max\left(.0193,\ \sum_lB(1-A_l)\right). \tag{38}
$$

**Signs.** We use $F_j\ge0$ or $F_j\le0$ when this belongs to the case considered, that is $\int p_j\,d\nu\le1$ or $\ge1$, and $F_2\ge F_3$ in the form $\int(p_2-p_3)\,d\nu\le0$.

## 7. The static inequality

By symmetry take $i=1$. In this section $s=(s_1,s_2,s_3)\in\{0,1\}^3$ denotes a choice of signs, unrelated to the numbers $1-\tau_j$. Put
$$
 L_s=\lambda(\beta F_2+\beta F_3-2c)+\frac{4\beta H_1}{\alpha}-2s_1\beta F_1-s_2\beta F_2-s_3\beta F_3 .
$$
If $s_j=1$ where $F_j>0$ and $s_j=0$ where $F_j<0$, then $\Phi_1=L_s$. By (6) and (12)
$$
 L_s=\beta(4+2\lambda-2s_1-s_2-s_3)-2\lambda c+\int\left[2s_1\beta p_1-\frac{4\beta}\alpha p_1U_{p_1}-\beta(\lambda-s_2)p_2-\beta(\lambda-s_3)p_3\right]d\nu .
$$

Fix a box of values of $b,\tau_1,\tau_2,\tau_3,c$ and a sign case. Take inequalities of Section 6, numbered by $r$, valid there with integrands $g_r$, coefficients $c_r+bd_r$ and right sides $\rho_r$. Let $y_r\ge0$ and let $\mu_0$ be a real number of either sign. Let $G(p)$ be the integrand of $L_s$ plus $\sum_ry_rg_r$. If
$$
 G(p)\ge\mu_0\quad\text{for }p_j\ge0,\ p_1+p_2+p_3\le1,\ p_j\le A_j , \tag{39}
$$
then $\int G\,d\nu\ge\mu_0R=\mu_0(3+b+c)$, since the support satisfies $p_j\le\tau_j\le A_j$. Hence $\Phi_1>0$ on the box if in addition
$$
 \beta(4+2\lambda-2s_1-s_2-s_3)-\sum_ry_r\rho_r+\mu_0(3+b)+\left[\mu_0-2\lambda+\sum_ry_r(c_r+bd_r)\right]c>0 . \tag{40}
$$
The left side is affine in $b$ and in $c$ separately, so it suffices to verify (40) at the four corners of the range of $(b,c)$.

After replacing the kernels by the lower bounds (35) and by partial sums of (34), the function $G$ has the form
$$
 G(p)=g_1(p_1)+g_2(p_2)+g_3(p_3)+g_4(p_2+p_3)+g_5(p_1+p_2+p_3)+\sum_w\varpi'_wh_w(p_2,p_3),\qquad\varpi_w'\ge0, \tag{41}
$$
where each $g_n$ is a sum of a convex and a concave function of one variable.

**Lemma 6 (mesh).** Let $\varepsilon=1/200$ and let all $A_j$ be multiples of $\varepsilon$. For a convex function $g$ on $[0,1]$ and a mesh interval $[\xi,\xi+\varepsilon]$ let its loss be $g(\xi)+g(\xi+\varepsilon)-2g(\xi+\varepsilon/2)$. At each mesh point subtract from $g$ the larger loss of the adjacent intervals. Leave concave functions unchanged. For $h_w$ consider the triangles in the $(p_2,p_3)$ plane with vertices $(\xi,\eta),(\xi+\epsilon',\eta),(\xi,\eta+\epsilon')$, $\epsilon'=\pm\varepsilon$, inside $p_2,p_3\ge0$, $p_2+p_3\le1$. Let the loss of such a triangle be the sum of the losses of $h_w$ on its two legs, and subtract from $h_w$ at each mesh point the largest loss of the triangles having it as a vertex. Then $G$ on the region in (39) is bounded below by the minimum over the mesh points in this region of the sum (41) formed with the corrected values.

**Proof.** Let $g$ be convex on an interval with midpoint value $g_{\rm m}$ and end values $g_-,g_+$. On the first half $g$ is at least the line through the midpoint and the right end. The interpolation of the end values exceeds this line by an affine function with values $g_-+g_+-2g_{\rm m}$ at the left end and half of that at the midpoint. The other half is symmetric. So $g$ is at least its interpolation minus the loss, hence at least the interpolation of the corrected values. A concave function is at least its interpolation.

In the coordinates $(p_3,\,p_2+p_3,\,p_1+p_2+p_3)$ divide each cube of the mesh of width $\varepsilon$ into six tetrahedra, following the coordinate directions from the lowest vertex in the six possible orders. On each tetrahedron the three coordinates and the differences $p_2$, $p_1$ of successive ones are affine and take only two adjacent mesh values at the vertices. All five arguments in (41) therefore stay in one mesh interval, and interpolation there agrees with the barycentric interpolation. The region in (39) is bounded by planes on which one of these five arguments is a multiple of $\varepsilon$, so it is a union of such tetrahedra.

The projection of a tetrahedron to the $(p_2,p_3)$ plane is one of the triangles in the statement or, with a repeated vertex, has the same vertices. Indeed from the lowest vertex $(\xi,\eta)$ the step in the first coordinate leads to $(\xi-\varepsilon,\eta+\varepsilon)$ and then the step in the second to $(\xi,\eta+\varepsilon)$, whereas the other order gives $(\xi+\varepsilon,\eta)$ and then $(\xi,\eta+\varepsilon)$. The step in the third coordinate does not move the projection.

By (9) $h_w$ has a power series in $p_2,p_3$ with nonnegative coefficients. It is convex in each variable and has nonnegative mixed second derivative. For increments $x,y$ of equal sign
$$
 h_w(\xi+x,\eta+y)\ge h_w(\xi+x,\eta)+h_w(\xi,\eta+y)-h_w(\xi,\eta).
$$
On the triangle each of the first two terms is at least its interpolation on the leg minus the loss of that leg. The sum of the two interpolations minus $h_w(\xi,\eta)$ is the interpolation on the triangle. Thus $h_w$ is at least the interpolation of its corrected values. Adding all terms, $G$ at any point of a tetrahedron is at least a convex combination of the corrected sums at its vertices, which are mesh points of the region. $\square$

**Lemma 7 (coverage).** Let $\mathcal R$ be a box cut out further by finitely many inequalities $x_i\ge x_k$ between coordinates, with nonempty interior. If finitely many closed boxes contain all interior points of $\mathcal R$ outside finitely many hyperplanes, they contain $\mathcal R$.

Indeed $\mathcal R$ is convex, so it is the closure of these points, and the union of the boxes is closed. In the ordered ranges this allows us to leave out boxes meeting the range only in a face.

**Proposition 8.** Let $0\le b\le1/20$. Every law with $2e\ge.0193$ satisfies $\Phi_i>0$ for $i=1,2,3$. The condition on the energy is not needed for an index $i$ with $\tau_i\le.99$, nor for $\tau_i\le.995$ if $F_j,F_k\ge0$ for the other two indices.

**Proof.** Take $i=1$. All laws in question have $-3.05\le c\le.163$ and $0<\tau_j\le1$. The certificate consists of boxes with multipliers $y_r$ and a number $\mu_0$ for each box and sign case, in the four parts of the following table. All have $0\le b\le1/20$, and $c$ runs through $[-3.05,.163]$.

| Part | $\tau_1$ | Labels of the other lines | Cases $(s_1,s_2,s_3)$, $s_1=0,1$ | Inequalities | Boxes |
|---|---|---|---|---|---|
| 1 | $[0,.99]$ | $F_2\ge F_3$ | $(s_2,s_3)=(0,0),(1,0),(1,1)$ | (30) to (32) for $j=1,2$, (33) rotational, $F_2\ge F_3$ | 174 |
| 2 | $[.99,.995]$ | $F_2\ge F_3\ge0$ | $(1,1)$ | the same and $F_3\ge0$ | 1 |
| 3 | $[.99,.995]$ | $\tau_2\ge\tau_3$ | $(0,0),(0,1),(1,0)$ | (30) to (32), (33) planar, (36) to (38), signs | 125 |
| 4 | $[.995,1]$ | $\tau_2\ge\tau_3$ | all four | as in part 3 | 2336 |

In parts 1 and 2, $\tau_2$ and $\tau_3$ run through $[0,1]$ without an order, and the lines 2, 3 are labelled so that $F_2\ge F_3$. Then $F_3>0\ge F_2$ does not occur and the three listed pairs of signs suffice. Neither the energy nor $c^2$ is used there. In parts 3 and 4 the lines are labelled so that $\tau_2\ge\tau_3$, and in the case $s$ the signs $F_j\ge0$ for $s_j=1$ and $F_j\le0$ for $s_j=0$ may be used. In part 3 at least one of $F_2,F_3$ is nonpositive, the other laws belonging to part 2. When some $F_j=0$, $\Phi_1=L_s$ for either value of $s_j$, so every law belongs to a listed case. All intervals are closed and the four parts contain every $\tau_1\in(0,1]$.

In each part the boxes cover the stated range by Lemma 7. For each box and case the script verifies $y_r\ge0$, (39) by Lemma 6 and (40) at the corners. This gives $\Phi_1>0$. $\square$

## 8. Proofs of the theorems

**Proof of Theorem 2.** Suppose an incoming block with $0\le b\le1/20$ is not successful. By Proposition 3 all states of $\mathcal K$ are laws with the same energy $e>0$, and one of them has $c=0$. Lemma 5 at that state gives $2e>.0193$. Since $e$ is constant on $\mathcal K$, this holds at every state of $\mathcal K$, also at those with $c\ne0$. Proposition 8 gives $\Phi_i>0$ on $\mathcal K$ for $i=1,2,3$. This contradicts the last assertion of Proposition 3. $\square$

**Proof of Theorem 1.** Take $P$ from CW Lemma 15 and $T,C_{\rm s}$ from CW (74), (79) for $k=4$, as in the proof of TW Theorem 1. They depend only on $\kappa$ and on $\kappa,A$ respectively and are chosen before $c_1,c_2$. Take any sequence of data in (4) with $D\to\infty$. Pass to a subsequence with a fixed tie pattern, limits of the weights and extended limits of all differences of dates, and group the lines whose dates have finite limiting differences into classes. By TW (54) the weights in a class have a common limit. By (3) and (4)
$$
 t_4-t_3=\frac{\log D}2\left(\frac1{a_4}-\frac1{a_3}\right)\ge\frac{19\log D}{2a_3}\ge\frac{19\log D}{2\kappa}\longrightarrow\infty . \tag{42}
$$
Thus line 4 forms a class by itself.

Apply CW Proposition 9 inductively over the classes in the order of their dates, as in the proof of TW Theorem 1. Once all earlier classes succeed, the limiting block of the next class has the earlier lines as old lines, and its reserve and factors are given by TW (55). A class with one or two members succeeds by CP Theorem 1. The only other possibility is the class $\{1,2,3\}$. It is the first class, so there are no old lines. Its common weight is $a=\lim a_3$, its reserve is $\lim a_4$, and its offsets are finite. The normalized reserve is $\lim a_4/a_3\le1/20$, and Theorem 2 gives success. Hence every class succeeds.

From the success of all classes, the part of the proof of TW Theorem 1 from the passage to the assertions about time onwards applies. There the partition enters only through this success. CW Proposition 9 and the comparison of energies after the last class give (5) and the loss at $t_0$. TW (57) and weak convergence at diverging delays give the first times. CW Lemma 15 with CW (72), (73) gives assertion 1, and CW (74) to (79) give assertion 2 with the powers chosen above. If uniformity over the data in (4) or over the population widths failed, some sequence would keep the failure on all its subsequences. The extraction just made excludes this. $\square$

**Sequences of lists.** The same argument extends the criterion of FW Theorem 1 for a sequence of varying lists of four weights satisfying FW (4). There, on every subsequence on which $t_3-t_1$ stays bounded and $t_4-t_3\to\infty$, the requirement is $\limsup a_4/a_3\le b_3$ with $b_3$ the bound of TW Theorem 2. It may be replaced by
$$
 \limsup a_4/a_3\le\max(b_3,1/20). \tag{43}
$$
Indeed in the proof in FW Section 9 this requirement is used only for a class consisting of the first three lines. Such a class has no old lines and normalized reserve $\lim a_4/a_3$, so TW Theorem 2 or Theorem 2 above applies.

## 9. Integer computations

The script `check_fourth_weight.py` with the certificate `check_fourth_weight.json` establishes the numerical statements used above. These are $4\beta>2.28$, $\beta^2/2<.163$, the two bounds in (24), the bound on $B$ and the inequalities (29) in Lemma 5, and (39), (40) in Proposition 8 with the coverage of all ranges. The ranges, the threshold $.0193$ and the lists of sign cases are fixed in the script. The certificate contains only boxes, the comparison measures, multipliers and the numbers $\mu_0$.

| Test | Boxes | Cases for each box |
|---|---|---|
| Energy at $c=0$ | 780 | 1 |
| Part 1 | 174 | 6 |
| Part 2 | 1 | 2 |
| Part 3 | 125 | 6 |
| Part 4 | 2336 | 8 |

There are 14 rotational and 137 planar comparison measures.

*Arithmetic.* All real numbers are enclosed between integers in units of $2^{-70}$, rounded outward after each operation. The multipliers are integers divided by $10^5$. The number $\alpha$ comes from $\pi/4=\arctan(1/2)+\arctan(1/3)$ and the alternating series. For $z\le1/2$, $U_z$ is enclosed by 80 terms of its positive series, whose ratios are below $1/2$, plus an upper bound of the remainder. For $z>1/2$ use $\arcsin\sqrt z=\alpha-\arcsin\sqrt{1-z}$. The kernels (34) are truncated after 4000 terms with coefficients rounded down. The truncated series is convex and a lower bound. At the irrational arguments in (35), $J_z$ is bounded below by tangents and above by chords from a table on the mesh $2^{-12}$ in $z$.

*Inequality (39).* Lower bounds are used at mesh points for all functions, and upper bounds at the ends of the intervals in the losses of Lemma 6. The minimum is computed first over $p_2$ at fixed $p_2+p_3$ and then over $p_1$ and $p_2+p_3$.

*Inequality (40).* For each corner the end of the enclosure of the coefficient of $c$ giving the smaller value is used.

*Coverage.* The script takes a box of the certificate meeting the interior of the given region, cuts the region along the faces of this box and repeats this on the pieces. Pieces on which the required order holds at most on a face are omitted, as Lemma 7 permits. A piece which no box meets is a failure.

Every failed test raises an exception, independently of the interpreter options. All tests are exact comparisons of integers or rational numbers.

## 10. Scope

Theorem 2 concerns three new lines, no old lines and normalized reserve at most $1/20$. It gives no explicit constant when old lines are present, and none for larger groups. In particular it does not make the constants $b_*$ in the partition theorems of TW and FW explicit. Theorem 1 does not cover varying lists of four weights in which $a_4/a_3$ stays above $1/20$ while the first three dates stay close together and the fourth separates, apart from ratios below the constant of TW Theorem 2. The value $1/20$ is the end of the range verified here and is not claimed to be a limit of validity.
