# Learning triples and groups with one exceptional weight

We consider orthonormal teachers and the activations $|x|$ and ReLU. We prove two convergence results for incoming blocks with sufficiently small reserve. When all but one of the offsets agree, we compare the trace of the second moments with a directional derivative at the largest value of the exceptional coordinate. For three arbitrary offsets and sufficiently many old lines, we use a comparison on the circle left by a pure coordinate. Both arguments use sets of incoming rows chosen separately for each initial time interval.

We write CG, CP and CW for `PROOF_CLOSE_GROUPS.md`, `PROOF_CLOSE_PAIR.md` and `PROOF_CLOSE_WEIGHTS.md`, respectively.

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

For independent copies $X_j$ of $X$, independent also of the initialization, put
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

**Theorem 1.** Consider orthonormal teachers and either of the activations $|x|$ and ReLU in (1). Fix the constants $K(n,h)\ge1$ of CG (11) for $3\le n\le6$ and integers $h\ge0$, increasing them if necessary to be nondecreasing in $h$. There is an absolute positive integer $r_*$ and for each fixed integer $k\ge1$ there is $b_*=b_*(k)>0$ such that for every $\kappa\ge1$ there are $0<\eta\le\rho<G<\infty$ and $0<P<\infty$ depending only on $k,\kappa$ with the following property. Fix $c_1,c_2>0$. Allow deterministic data varying with $D$ such that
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

4. It has $n\ge3$ members, some $n-1$ of its dates have diameter at most $\eta$, and the total weight of all lines after the piece is at most $b_*a_-$, where $a_-$ is the smallest weight in the piece.
5. It has three members, at least $r_*$ lines before it and total weight after it at most $b_*a_-$.

Here conditions 1 to 3 are those of CG Theorem 1. Counts and trailing sums refer to the whole ordered list. There is no spread restriction in condition 5 or on the exceptional date in condition 4.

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

**Corollary.** For $k\le2$ all the conclusions of Theorem 1 hold under (4) alone. For fixed $k\ge3$ and $\kappa\ge1$ there is $\eta_{\rm w}>0$ such that the same conclusions hold under (4) if some $k-1$ weights have diameter at most $\eta_{\rm w}/\log D$. The remaining weight is arbitrary in (4).

**Proof.** For $k\le2$ use condition 1. Otherwise take $\eta_{\rm w}=2\eta/\kappa^2$. By (3) the corresponding $k-1$ dates have diameter at most $\eta$. Take the entire list as one piece in condition 4. The trailing sum is zero even when the exceptional line comes last. In particular a bounded date distance needs no split. If the exceptional line follows the group by a gap at least $G$, one may also split there, using condition 2 for the group and condition 1 for the last line. This second partition permits the full weight of that line as reserve in the earlier group. The same split works in the reverse order. $\square$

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
Dots and primes refer to normalized time. For $\tau_i\ge0$ with $\min_i\tau_i=0$ put $\lambda_i=e^{-\tau_i}$. Require for some $\gamma>0$ at $-\infty$ and on the same set of labels
$$
\begin{gathered}
 m_l\to a_l,\qquad \nu\rightharpoonup N\delta_0,\qquad
 |c|+\max_i B_i=O(e^{\gamma t}),\qquad e^{-t}p_i(t,g)\to\lambda_i g_i,\\
 w(t,g)=N\exp\left(4\int_{-\infty}^t[f(v,x(v,g))-c(v)]\,dv\right).
\end{gathered}\tag{10}
$$
The weight identity holds at every time. Weak convergence uses continuous tests.

Call a block successful if, as $t\to+\infty$,
$$
\begin{gathered}
 E(t)\to0,\qquad m_l(t)\to a_l,\qquad
 \nu(t)\rightharpoonup\sum_i\pi_i+b\delta_0,\qquad M(t)\rightharpoonup M_*,\\
 \|h(t)\|_{C^2}+\|f(t)\|_{C^2}\to0,\qquad
 h_l^{\rm o}(t)\to0,\qquad c(t)-D_i(t)\to0,\qquad D_i(t)\to0 .
\end{gathered}\tag{11}
$$
The norms use the spherical lift.

**Theorem 2.** For each $n\ge3$ there exists $b_n>0$ such that every incoming block with $n-1$ equal offsets and $0\le b\le b_n$ is successful, for every $d\ge0$.

**Theorem 3.** There are absolute constants $b_{\rm tr}>0$ and $r_*<\infty$ such that every incoming block with $n=3$, $0\le b\le b_{\rm tr}$ and $d\ge r_*$ is successful.

In both theorems the finite offsets may have arbitrarily large spread and the old weights have no upper bound. These results leave open general triples with few old lines, even three distinct offsets with $d=b=0$. They give no general conclusion for large reserve or for arbitrary larger groups.

## 3. Limits and integrals

By CG (14) the energy decreases from $n\beta/2$ to a limit $e\ge0$. If $e=0$, the second and fourth moments of each new coordinate are one at every limit. The ball constraint confines the law to poles and zero, and (7), the constant and old terms of CG (14) and reflections give the masses in (11). Compactness and the lifted kernel continuity proved in CP Lemma 2 give all of (11). As observed in CG §3 before (14), the proof with separate lift axes for test and source works in every fixed finite dimension. Hence suppose throughout the block proofs that
$$
 e\ge e_0=\varepsilon_{\rm gap}(n)>0 ,
 \tag{12}
$$
as we may under failure by CW (35).

For fixed data the set $\mathcal K$ of limits at positive infinity is compact and connected. Indeed it is the intersection of the nested compact connected closures of the continuous trajectory on successive tails, using weak convergence on the compact ball and bounded masses. The trajectory approaches this set. By CW Lemma 6 and CG (15), (17), at every such limit
$$
\begin{gathered}
 f=c,\quad \nabla_s f=0\quad\text{on }\operatorname{supp}\nu,\qquad
 m_l=a_l-c/\beta,\quad R=N+Lc,\quad L=1+d/\beta,\\
 c\le\beta^2/2,\qquad \sum_i D_i=Nc+2e,\qquad d c^2\le n\beta^2 .
\end{gathered}\tag{13}
$$

**Lemma 4.** At every state in $\mathcal K$ and for every $i$,
$$
 B_i>0,\qquad R B_i\ge (3/(16\alpha))^2 .
 \tag{14}
$$

**Proof.** The coordinate bounds of CP (16) apply in every finite dimension. Indeed in $\partial_i Q/x_i$ the sign average of the arcsine series retains nonnegative terms including $\int v_i^2 U(x_i v_i)d\nu$. For the upper bound reflect the test in coordinate $i$. The change in arcsine is at most the spherical distance $2\arcsin|x_i|$ between the lifted tests, using a separate lift axis for the source. Half the difference times $v_i$ integrates to $\partial_i Q$. Thus with $\chi=x\cdot\nabla f$, at a support point with $x_i\ne0$,
$$
 1-\alpha\sqrt{RB_i}\le\partial_i f/x_i=\chi
 \le 2c+\alpha-2\beta\le1-\beta(1-\beta)<13/16 .
 \tag{15}
$$
Here stationarity gives the equality even on the boundary. In $\chi-2f$ the subtracted source integrand is nonnegative by the series of CG (14), and the teacher sum is at most $(\alpha-2\beta)|x|^2$ by the same series. Hence (14) holds whenever $B_i>0$. Bounded $R$ for the given block and connectedness show that absence anywhere would mean absence throughout $\mathcal K$.

In that case $D_i=\beta$ at every limit. At $e_i$ the lifted Hessian of $h$ has eigenvalue $\alpha$ in the lift direction and $\alpha-1+B_j$ in each direction $j\ne i$, by direct differentiation at $v_i=0$ as in CP Lemma 4. Reflections cancel the cross terms and keep the pole critical at all times. By compactness and lifted continuity a fixed cap about it has Hessian at least $\xi I$ for some $\xi>0$ at all sufficiently late times. Integrating on geodesics from the pole shows that distance to it decreases at rate at least $\xi$ times the distance under (9). Shrink the cap so $f-c$ is uniformly positive there by (13).

This cap has positive mass at any fixed late time. For clarity, take $p_i>0$ and use CG (39), (40), writing
$$
 z(p)=p/\sqrt{1+p^2},\quad
 \frac{dW}{d\log p}=\frac1{U(z(p))},\quad W(p)-\log p\to0\ (p\downarrow0),
 \quad q=\frac{|p_{-i}|}{\sqrt{1+p_i^2}} .
 \tag{16}
$$
Here $p_{-i}$ omits coordinate $i$, $W\le\log p$ and $W$ increases to infinity. With $\varphi_i(z)=1-\int v_i^2 U(zv_i)/U(z)d\nu$ we have
$$
 (W(p_i))'=\varphi_i(z(p_i))+O(q),\qquad f(x)=f(z(p_i)e_i)+O(q).
 \tag{17}
$$
These estimates hold down to arbitrarily small positive $p_i$ by the Lipschitz bound for the extended rate following CG (16), since deleting the other components before normalization moves the lift by at most $2q$. Signs are preserved by reflection and uniqueness of the lifted flow, and the incoming limit fixes the sign for nonzero labels. For any fixed time $T$, choose $|g_j|$ sufficiently small for $j\ne i$ so that CG (49) gives $|p_j(v)|\le 2|g_j|e^v$ through $T$. Since $\varphi_i\ge1-B_i$, integration from the incoming end gives $W(p_i(T))\ge\log g_i-\tau_i+T-\int_{-\infty}^T B_i-O(1)$ for $g_i>0$. The integral is finite by (10). Thus an interval of sufficiently large positive $g_i$, together with the transverse restrictions, gives a set of positive Gaussian measure in the cap, with positive weights. These rows stay there and grow exponentially by (9), contradicting bounded mass. $\square$

Put $A=\int(1-|v|^2)d\nu$ and $V_i=\int v_i^2(1-v_i^2)d\nu$. We call a present coordinate pure if $V_i=0$. Its nonzero part is then a pole pair, of mass $1-c/\beta$ by $f(e_i)=c$ at a stationary limit.

For $t\ge0$ use bars for time integrals from zero and set
$$
\begin{gathered}
 C=\bar c,\quad X=-C,\quad Q_*=\max_{[0,t]} C,\quad
 P_i=\bar F_i,\quad P_i^*=\max_{[0,t]}P_i,\quad P^*=\max_i P_i^*,\\
 G_i=\overline{D_i-c},\qquad r_i=\max_{[0,t]}G_i,\qquad M_t=\max_i r_i .
\end{gathered}\tag{18}
$$
All errors in time estimates may depend on the fixed solution. By (13) and positivity the old log masses are bounded on $[0,\infty)$. Summing (9) gives the identity CG (55) on every interval, without the restrictions on $d$ and time in CG (51). In particular $\beta\overline{R-N}=(d+\beta)C+\tfrac14\sum_l\log(m_l(t)/m_l(0))$, so $\overline{R-N}=LC+O(1)$. Using $\sum B_i=R-A$, CG (19) and $D_i\ge\beta F_i$ from CG (15) gives
$$
\begin{aligned}
 \sum_i P_i&=\bar A-bt+LX+O(1),\\
 \sum_i G_i&=2et-bX+o(t)\ge(n+\beta+d)X+\beta(\bar A-bt)-O(1).
\end{aligned}\tag{19}
$$
For $b\sqrt{n\beta}\le e_0/2$ and $b\le e_0/(2n)$ we have eventually
$$
 M_t\ge et/n,\qquad M_t-X(t)\ge\delta_n t
 \tag{20}
$$
for some $\delta_n>0$ depending only on $n$. Indeed $|X|\le\sqrt{n\beta}\,t$ by CG (15), and $nM_t\ge\sum G_i$. Subtract the upper bound on $X$ in (19) from $M_t$ to get at least $(\beta+d)M_t/(n+\beta+d)-\beta bt/(n+\beta+d)-O(1)$, with linear coefficient at least $\beta e_0/(2n(n+\beta))$ before the bounded error.

Choose $z_0<1$ sufficiently close to one for CG Lemma 6 and $U(z_0)\ge3/2$. We may increase it. Write $I_i=\overline{\varphi_i(z_0)}$. Then
$$
\begin{aligned}
 P_i(t)&\le I_i(t)-\bar V_i(t)/3,\\
 I_i(t)-I_i(u)&\ge [C(t)-C(u)]/\beta-O(1)\qquad(0\le u\le t),\\
 \beta I_i(t)&\ge r_i(t)+C(t)-O(1),\\
 P_i^*(t)&\le I_i(t)+(X(t)+Q_*(t))/\beta+O(1).
\end{aligned}\tag{21}
$$
Indeed $U(zv)-1\le v^2(U(z)-1)$ by the series. In CG (31) the auxiliary function is bounded and the dissipation integrable by CG (14). Any initial time interval before those estimates hold costs a bounded error. Integrate $\varphi_i(z_0)\ge D_i/\beta$ up to a maximizer of $G_i$, then apply the second line for the remaining time. This gives the third line. Apply the first two lines at a maximizer of $P_i$ for the last.

## 4. Tests on initial intervals

For $K>0$ fixed, $h_0\ge0$ and $0<\Delta_j\le1/4$ for $j\ne i$, we can select rows at time zero with $p_i>0$, $W(p_i)\ge K+h_0$, $|p_j|\le\Delta_j$ and total weight $m_0$ satisfying
$$
 \log m_0\ge\sum_{j\ne i}\log\Delta_j-O_K(1+e^{2h_0}).
 \tag{22}
$$
Take $g_i\in[Ze^{h_0},Ze^{h_0}+1]$, $|g_j|\le\Delta_j/4$. The proof of Lemma 4 at $T=0$ gives the height for sufficiently large fixed $Z$, since the integrated transverse error is bounded independently of $g_i$. Each transverse interval has probability at least a constant times $\Delta_j$. The interval for $g_i$ has probability at least $(2\pi)^{-1/2}\exp(-(Ze^{h_0}+1)^2/2)$. The log weight per label is bounded below by $-O_K(1+h_0)$ by CG (50), (53). Independence proves (22).

**Lemma 5.** For $t\ge2$,
$$
 4\beta P_i(t)+4X(t)\le\sum_{j\ne i}P_j^*(t)+O(1+\log t).
 \tag{23}
$$
In particular for $n=3$,
$$
 (4\beta-2)P^*(t)\le4Q_*(t)+O(1+\log t).
 \tag{24}
$$

**Proof.** Take $h_0=0$ and $\Delta_j=t^{-4}\exp(-P_j^*(t))$. Up to first contact with any $|p_j|=t^{-2}$, CG (16) gives $|p_j(v)|\le\Delta_j\exp(P_j(v)+\beta t^{-3})$ for $0\le v\le t$, excluding contact for large $t$. Thus $q=O(t^{-2})$.

At each fixed time $\varphi_i$ is nondecreasing by the scalar argument of CP Lemma 4. The derivative of $zU'(z)/U(z)$ with respect to $\log z$ is the variance of the degrees under the normalized series terms. Thus $U(zv)/U(z)$ is nonincreasing for $|v|\le1$. By the axis identity CP (18),
$$
 \frac d{dz}\{f(ze_i)+(\beta-J(z))\varphi_i(z)\}
   =(\beta-J(z))\varphi_i'(z)\ge0\qquad(0<z<1).
 \tag{25}
$$
The value at zero is $\beta F_i$. Put
$$
 T(p)=-\int_p^\infty\frac{\beta-J(z(a))}{U(z(a))}\frac{da}{a}.
 \tag{26}
$$
The integrand before $da/a$ is $O(a^{-2})$ at infinity since $J'$ is bounded. Thus $T\le0$ and $T(p_i(0))$ is bounded below. By (17), (25), $f(x)+(T(p_i))'\ge\beta F_i-O(q)$. Integration gives $\int_0^t f(x)\ge\beta P_i(t)-O(1)$ even if the final height is small. Combine (9), (22) and bounded mass to obtain (23), absorbing bounded times. For $t\ge2$ we may use (23) at any $v\in[0,t]$ with error $O(1+\log t)$, since all its terms are bounded on $[0,2]$. For $n=3$ choose $i,v$ with $P_i(v)=P^*(t)$. Both terms on the right at $v$ are at most $P^*(t)$ and $-X(v)\le Q_*(t)$, giving (24). $\square$

**Lemma 6.** If $I_i$ is bounded below on $[0,\infty)$, then
$$
 4\beta r_i(t)\le\sum_{j\ne i} b_{ij}(t)+o(t),\qquad
 b_{ij}(t)=\max_{0\le v\le t}(r_j(v)-r_i(v)).
 \tag{27}
$$
For general $I_i$ the error can be taken to be
$$
 4\beta\epsilon t+O_\epsilon(1+\log t+e^{2h_0}),\qquad
 h_0=-\min_{[0,t]} I_i ,
 \tag{28}
$$
for any fixed $\epsilon>0$.

**Proof.** Choose $W_0$ so $W(p_i)\ge W_0$ implies $z(p_i)\ge z_0$ and $|f(x)-D_i|\le\epsilon$ if $q\le t^{-2}$ for sufficiently large $t$, by (17) and lifted continuity. Take $K>W_0+1$ and $\Delta_j=t^{-4}\exp(-b_{ij}(t)/\beta)$ in (22). Up to first contact with $W_0$ or $q=t^{-2}$, (17) and monotonicity of $\varphi_i$ give
$$
 W(p_i(v))\ge K+h_0+I_i(v)-O(1/t)>W_0 .
 \tag{29}
$$
Also $|x_j|\le q$ for $j\ne i$. By CG (16), (15) and (21),
$$
\begin{aligned}
 \log |p_j(v)|&\le\log\Delta_j+P_j(v)+\beta t^{-3}
 \le\log\Delta_j+(C(v)+G_j(v))/\beta+\beta t^{-3},\\
 \log\frac{|p_j(v)|}{\sqrt{1+p_i(v)^2}}
 &\le\log\Delta_j+(r_j(v)-r_i(v))/\beta+O(1)\le-4\log t+O(1).
\end{aligned}\tag{30}
$$
Indeed subtracting $W(p_i(v))\le\log p_i(v)$ removes the common $C(v)/\beta$. Zero components need no estimate. Hence $q=O(t^{-4})$ and neither contact occurs. At a maximizer of $G_i$ through $t$ the log weight gain is at least $4r_i(t)-4\epsilon t$. By (22) and bounded mass this proves (28) after multiplication by $\beta$. For bounded $h_0$ divide by $t$, take the upper limit and then let $\epsilon$ decrease to zero. $\square$

For $n=3$ under (20), if $r_i(T)=M_T$ then each lead in (27) is at most $M_T$. Since $4\beta>2$, taking $\epsilon$ small in (28) forces $e^{2h_0}\ge c_0T$ for some $c_0>0$ at all large $T$. At a minimizing time $u$,
$$
 I_i(u)\le-\tfrac12\log T+O(1),\qquad
 C(u)+r_i(u)\le-\tfrac\beta2\log T+O(1)
 \tag{31}
$$
by (21). In particular times with some $I_i\le0$ are unbounded under failure, since all the integrals are bounded on compact intervals.

## 5. One exceptional coordinate

Let $m=n-1\ge2$ offsets agree. Use subscript $p$ for the common quantities of these coordinates and $s$ for the exceptional index. The law is invariant under permutations of the first group by CW Lemma 5.

**Lemma 7.** Let a reflected law with this permutation symmetry have all coordinates present and satisfy $f=c$, $\nabla_s f=0$ on its support. If $R\le n$, $c\le0$ and $H_p\le0$, then $c=0$ and $\nu=\sum_i\pi_i$.

**Proof.** In this proof write $\mathbf v=(v_1,\ldots,v_n)$ for a source, $v=|v_s|$ and $\lambda(u)=1-U(u)/\alpha$ on $[0,1]$. It is nonnegative, nonincreasing and vanishes only at one. For each $j\ne s$, $H_j\le0$ gives
$$
 B_j-1\ge\int v_j^2\lambda(|v_j|)d\nu .
 \tag{32}
$$
We have
$$
 \lambda(\sqrt{1-v^2})\ge\frac{v}{2(1+v)}
 \tag{33}
$$
strictly for $0<v<1$. Indeed with $\theta=\arccos v$ and $0<\theta\le\alpha$ this is $\theta\le(\alpha/2)(\sin\theta+\tan(\theta/2))$. The right side agrees with the left at $0,\alpha$ and has strictly decreasing derivative $(\alpha/2)(\cos\theta+1/(1+\cos\theta))$ in between. At $v=1$ use continuity of $\lambda$.

For $j\ne s$ we have $|v_j|\le\sqrt{1-v^2}$. The unused squared radius $1-|\mathbf v|^2$ in $A$ has coefficient one, at least $\lambda(\sqrt{1-v^2})$. Consequently the trace gives
$$
 F_s=n-R+A+\sum_{j\ne s}(B_j-1)
 \ge\int (1-v^2)\lambda(\sqrt{1-v^2})d\nu
 \ge\tfrac12\int v(1-v)d\nu .
 \tag{34}
$$

Choose a support point $x$ maximizing $x_s=r>0$, so $v\le r$ by reflection. If $r=1$, the pole belongs to the support whether or not initially known to be an atom. Then $0\le F_s\le D_s/\beta=c/\beta\le0$. Thus $c=0$, $B_s=1$, and the nonnegative terms $n-R,A,B_j-1$ all vanish. By (32) each repeated coordinate takes only values $0,\pm1$ almost everywhere. Since $A=0$, there is no mass at zero and the remaining support is on the exceptional pair. The moments and reflections give the stated law.

Let $0<r<1$. At an interior point $\chi=0$ by stationarity. On the boundary some $j\ne s$ has $x_j\ne0$, so $\chi=\partial_j f/x_j\le U(x_j)H_j/\alpha\le0$ by the sign average in Lemma 4 and monotonicity of $\varphi_j$. In both cases $\partial_s f/r=\chi\le0$, giving a lower bound on $\partial_s Q$.

After averaging the sign in coordinate $s$ the integrand of $\partial_s Q$ is $v a(w)$, where
$$
 a(w)=\tfrac12(\arcsin(rv+w)+\arcsin(rv-w)),\quad
 w=\sum_{j\ne s}x_jv_j,\quad |w|\le w_*=\sqrt{(1-r^2)(1-v^2)} .
 \tag{35}
$$
Since $rv+w_*\le1$, expansion of the odd arcsine series and cancellation of odd powers of $w$ give a nondecreasing convex function of $w^2$, with the endpoint included by continuity. If $r=\cos u$, $v=\cos z$ with $0\le u\le z\le\alpha$, the endpoint arguments are $\cos(z-u)$ and $\cos(z+u)$. Both angles lie in $[0,\pi]$, so $a(w_*)=\alpha-z=\arcsin v$.

Average over signs and permutations of the repeated source coordinates for each fixed source. Signs kill the cross terms and every slot receives each square equally often, so the mean of $w^2$ is $|x_{-s}|^2|\mathbf v_{-s}|^2/m\le w_*^2/m$. The graph lies below the chord from zero to $w_*^2>0$. Its average is therefore at most $(1-1/m)a(0)+a(w_*)/m$. Invariance of the law gives
$$
\begin{aligned}
 1\le\frac{\partial_s Q(x)}{rU(r)}
 &\le\int\left[(1-1/m)v^2\frac{U(rv)}{U(r)}
       +\frac1m\frac{v^2 U(v)}{rU(r)}\right]d\nu\\
 &\le B_s+\frac1m\int v(1-v)d\nu .
\end{aligned}\tag{36}
$$
Here $U(rv),U(v)\le U(r)$ and $v^2/r\le v$. Thus $F_s\le m^{-1}\int v(1-v)d\nu$. Presence and $r<1$ make the last inequality in (34) strict on integration. This is impossible even for $m=2$. $\square$

**Proof of Theorem 2.** For sufficiently small $b\ge0$ depending only on $n$, failure implies $H_p>0$ throughout $\mathcal K$. Otherwise take failing blocks with $b\to0$ and a limit in each with $H_p\le0$. By CG Lemma 4, $H_p\ge\alpha c/\beta$, so $c\le0$ and $R\le n+b$ by (13). Extract convergence of $c$ and weak convergence of the new measures. The symmetries persist, and (14) keeps every coordinate present. The support equations pass to the limit by uniform convergence of the fields and lifted gradients, since every neighbourhood of a limiting support point eventually has positive mass. Lemma 7 applies. Hence $c\to0$ and the new law tends to the unit pairs.

The old count need not be bounded. In CG (14) the constant and old terms together are $c^2+\beta\sum_l\delta_l^2=Lc^2$ at these limits. Since $Lc=R-N$ is bounded, this tends to zero. The new term tends to zero by weak convergence and continuity of the kernel on the compact ball. This contradicts (12).

Choose $b_n>0$ small enough for this conclusion and (20). For a fixed failing block compactness now gives $\inf_{\mathcal K}H_p>0$, hence a positive lower bound on a late tail. By CG (15) the $B_i$ are bounded, so uniform continuity of $U$ gives $\varphi_p(z)\to H_p/\alpha$ uniformly in time as $z\uparrow1$. Increase $z_0$ in (21) if needed. Then $I_p(t)\ge\epsilon t-O(1)$ for some $\epsilon>0$ for this block. In (27) the leads from within the repeated class vanish identically, giving
$$
 4\beta r_p(t)\le r_s(t)+o(t).
 \tag{37}
$$
Since $4\beta>1$ and $M_t\ge et/n$ eventually, any arbitrarily late equality $r_p(t)=M_t$ would give $(4\beta-1)et/n\le o(t)$ along a sequence. Thus eventually $r_s(t)=M_t$, and (20), (21) give $\beta I_s(t)\ge\delta_n t-O(1)$. Now apply (27) to $s$. Every maximum of $r_p-r_s$ on $[0,t]$ is bounded by the maximum on a fixed initial interval, since the difference is eventually nonpositive. Hence $r_s(t)=o(t)$, contradicting (20). $\square$

## 6. Two polar integrals for three lines

We record a further restriction on failure when $n=3$. For distinct indices $i,j,k$ put
$$
 S=I_j+I_k,\qquad Y=\bar A+(\bar V_j+\bar V_k)/3,\qquad D'=3+\beta+d+b .
 \tag{38}
$$
For each fixed failing block with sufficiently small reserve there is a constant $\sigma>0$ such that $S(t)\ge\sigma t$ for all sufficiently large $t$. Indeed $V_i\le A+V_j+V_k$ by expanding $1-v_i^2$ and using $v_i^2\le1-v_h^2$ for $h=j,k$. The coefficients $\eta_l$ of $J$ in CG (14) give
$$
 0\le D_h-\beta F_h\le(\alpha/2-\beta)V_h .
 \tag{39}
$$
Use $v^2-v^{2l}\le(l-1)v^2(1-v^2)$ and $\sum(l-1)\eta_l=\alpha/2-\beta$. Thus $\beta A+\sum_h(D_h-\beta F_h)\le(31/24)Y'$ since both $\alpha/2$ and $6(\alpha/2-\beta)$ are below $31/24$ (use $\pi>157/50$). By (19),
$$
 D'X+(31/24)Y\ge et+\beta bt-O(1),\qquad
 Q_*\le(31/24)Y/D'+O(1).
 \tag{40}
$$
Indeed $\sum G_h+bX\ge et-O(1)$ and the trace gives its upper bound $D'X-\beta bt+(31/24)Y+O(1)$. Apply the first inequality at a maximizer of $C$ and use monotonicity of $Y$ for the second.

From (19), (21), $P_i\ge LX+Y-bt-S-O(1)$. In (23) bound $P_j^*+P_k^*$ by $S+2(X+Q_*)/\beta+O(1)$. Substitution of (40) gives
$$
\begin{gathered}
 aX+gY\le(4\beta+1)S+4\beta bt+O(1+\log t),\\
 a=4(1+\beta+d)-2/\beta,\qquad g=4\beta-31/(12\beta D').
\end{gathered}\tag{41}
$$
For $b\le1$, $a>D'/2$ and $g>31/48$ by $0.57<\beta<0.58$. Subtract half the first bound of (40) from (41), discard the remaining nonnegative $Y$ term and use $X\ge-\beta S/2-O(1)$ from (21). This yields
$$
 [4\beta+1+(\beta/2)(a-D'/2)]S
 \ge (e/2-7\beta b/2)t-O(1+\log t).
 \tag{42}
$$
By (12) the coefficient on the right is positive for small enough $b$, independently of $d$. The slope obtained after division may depend on $d$. At a late time when one $I_i$ is nonpositive, applying (42) to the two pairs containing it makes each of the others at least linear at that time.

## 7. A circle and the remaining mass

**Lemma 8.** In two coordinates let a reflected law of mass $R'\ge2$ be supported on the unit circle, with both coordinates present. Suppose $0\le c\le R'-2$ and $h=c-f$ has value and angular derivative zero on the support. Then $c=0$ and the law is the two unit pairs.

**Proof.** With only pole support both pairs have mass $1-c/\beta$, giving the result. Otherwise fold to $[0,\alpha]$ by taking absolute coordinates $(\cos\theta,\sin\theta)$, and write $\rho$ for the folded measure. We show $h\le0$ everywhere on the circle. On an open gap between support angles CP (50) gives
$$
 (\partial_\theta^2+1)^2 h=c+2-R'\le0 .
 \tag{43}
$$
This identity only uses the circle kernel. In fact $1+J(\cos\theta)=\sin\theta+(\alpha-\theta)\cos\theta$ on $[0,\pi]$ with periodic extension of period $\pi$. The operator kills each translate away from its source and the constant left in $h$ is $c+2-R'$.

In centred coordinates $[-a,a]$, $0<a\le\pi/4$, the solution for unit forcing with value and slope zero at both ends is
$$
 H(u)=1-\frac{(\sin a+a\cos a)\cos u+\sin a\,u\sin u}
                   {a+\sin a\cos a}.
 \tag{44}
$$
The numerator solves the homogeneous equation, and substitution gives the endpoint conditions. Uniqueness follows by integrating the homogeneous equation against a clamped difference $w$, giving $\int(w''+w)^2=0$, then using the zero initial data. For $0<u<a$, $H'(u)$ has the sign of $a\cot a-u\cot u<0$, so $H\ge0$ by evenness. Multiplication by the forcing in (43) gives the desired sign.

For a gap from an absent pole $j$ to the first support angle $\theta_*$ measured from it, $0<\theta_*<\alpha$ by mixed support. By CP (47), (48) with no interior source,
$$
 \frac{h'(\theta)}{\sin\theta}=A_\circ\theta\cot\theta+H_j-\theta,\qquad
 A_\circ=\int\sin\phi\,d\rho(\phi)-1\ge2\sin\theta_*-1 .
 \tag{45}
$$
Here the folding uses $j$ as first coordinate. The quotient decreases to zero at $\theta_*$. Indeed $\theta\cot\theta$ decreases, so this follows for $A_\circ\ge0$, in particular if $\theta_*\ge\pi/6$. Otherwise $A_\circ\ge-1$ and $(\theta\cot\theta)'>-1$ up to $\pi/6$, since its second derivative is $2\csc^2\theta(\theta\cot\theta-1)<0$ and the first derivative at $\pi/6$ is $\sqrt3-2\pi/3>-1$. Thus $h$ increases to zero on the gap. This applies at either absent pole. These arguments cover every component of the complement of the closed support, including when there are infinitely many gaps.

Rotation invariance of angular averaging gives mean $c+(R'-2)\langle J(\cos\theta)\rangle\ge0$, with strictly positive kernel mean. Consequently $c=0$, $R'=2$ and $h\equiv0$. Pairing $h$ with the difference from the two unit pairs now gives zero tensor sum in CG (14). The second and fourth moments and reflections give the assertion. $\square$

**Lemma 9.** Fix $n\ge3$ and suppose $m=n-2$ specified offsets agree, with common index notation $p$ (any one coordinate for $n=3$). There are $\eta_n>0$, $K_n<\infty$ such that for sufficiently small $b\ge0$ depending only on $n$, at every limit under failure
$$
 R\le n-\eta_n+K_n(A+V_p).
 \tag{46}
$$

**Proof.** Otherwise choose violations for $0\le b\le1/j$, $\eta_n=1/j$, $K_n=j$ as $j\to\infty$. Since $R=A+\sum B_i\le A+O_n(1)$ by CG (15), the violations force $(j-1)A+jV_p=O_n(1)$. Hence $A+V_p\to0$ and $R$ is bounded with lower limit at least $n$. Extract weak limits of the laws and limits of $c$, denoting the limiting mass and scalar by $R,c$. By (13), $0\le c\le R-n$. Indeed the prelimit $c$ is $(R_{\rm seq}-n-b)/L$ with $L\ge1$, so a negative part tends to zero and the positive part is at most $(R_{\rm seq}-n-b)_+$.

As in Theorem 2 the equations and symmetries pass to the limit and (14) preserves presence. Since $A=0$ all mass is on the sphere. By symmetry and $V_p=0$ each specified coordinate is pure of mass $1-c/\beta$. Removing those pairs leaves a law on the orthogonal circle of the last two coordinates, both present. The restriction of $h$ to the circle is exactly its two-coordinate expression since $J(0)=0$, with the same $c$ and vanishing angular derivative on the remaining support. Its mass is
$$
 R'=R-m+mc/\beta\ge2+c .
 \tag{47}
$$
Lemma 8 gives $c=0$ and the two unit pairs. All $n$ pairs are now unit, and $L c_{\rm seq}^2\to0$ by boundedness of $L c_{\rm seq}$. This contradicts (12) as in Theorem 2. $\square$

By continuity and compactness (46) holds also on a late tail of each failing solution after halving $\eta_n$. We use this smaller constant below. Integrating and using (19) or CG (55) gives
$$
 (\eta_n+b)t\le LX+K_n(\bar A+\bar V_p)+O(1).
 \tag{48}
$$

## 8. Three arbitrary offsets

**Proof of Theorem 3.** Use Lemma 9 with $n=3$ and any $i$ in place of $p$. At any $t\ge2$ with $I_i(t)\le0$, (21) gives $X\ge-O(1)$ and $P_i\le-\bar V_i/3$. Thus (19), (24) give
$$
 \bar A+\bar V_i/3+LX
 \le bt+2P^*+O(1)
 \le bt+K'Q_*+O(1+\log t),\qquad K'=\frac8{4\beta-2}.
 \tag{49}
$$
Take $K''=\max(1,3K_3)$, where $K_3$ is the constant in (46). Since $LX$ is bounded below at such times for the fixed block, (48) is bounded above on its right by $K''$ times the left side of (49) plus $O(1)$. The additive error can depend on $d$. Take $b_{\rm tr}>0$ small enough for Lemma 9, (20) and $K'' b_{\rm tr}\le\eta_3/2$. Then for all sufficiently late such times
$$
 Q_*(t)\ge \eta' t,\qquad \eta'=\eta_3/(4K''K')>0 .
 \tag{50}
$$
All constants in $\eta'$ are absolute. By (31) these times are unbounded under failure. Maximizers $u\le t$ of $C$ must tend to infinity along them, and $C(u)/u\ge\eta'$ there. But (13) and proximity to $\mathcal K$ give for $d>0$
$$
 \limsup_{t\to\infty} C(t)/t\le\limsup_{t\to\infty}c(t)
 \le\beta\sqrt{3/d}.
 \tag{51}
$$
Choose an integer $r_*>3\beta^2/(\eta')^2$. This contradicts failure for $d\ge r_*$. $\square$

**Further consequence.** For each fixed $n\ge4$, two groups of equal offsets of sizes $m=n-2$ and two also suffice for small enough reserve and sufficiently many old lines, with both thresholds depending only on $n$.

Indeed call the last two indices $j,k$, initially allowing their offsets to differ. At $I_p(t)\le0$, (21) gives $X\ge-O(1)$ and $P_p^*\le(X+Q_*)/\beta+O(1)$. Put $Z=\max(P_j^*,P_k^*)$. Apply (23) at a time attaining $Z$, bounding the other single term by $Z$, to obtain
$$
 (4\beta-1)Z\le mP_p^*+4Q_*+O(1+\log t).
 \tag{52}
$$
The trace (19) and $P_p\le-\bar V_p/3$ give
$$
\begin{gathered}
 \bar A+(m/3)\bar V_p+(L-h_m)X
 \le bt+k_m Q_*+O(1+\log t),\\
 h_m=\frac{2m}{\beta(4\beta-1)},\qquad k_m=h_m+\frac8{4\beta-1}.
\end{gathered}\tag{53}
$$
Take $L\ge2h_m$. By the lower bound on $X$ the right side of (48) is at most $J_m=\max(2,K_n,3K_n/m)$ times the left side of (53) plus $O(1)$. Choose $b$ small enough for (20), (46) and $J_m b\le\eta_n/2$. Then $Q_*(t)/t\ge\eta_n/(4J_m k_m)$ at sufficiently late such times. As in (51), $\limsup Q_*(t)/t\le\beta\sqrt{n/d}$ by bounding $C$ after a fixed time and absorbing the earlier maximum. For sufficiently large $d$ this excludes arbitrarily late times with $I_p\le0$.

Thus $I_p$ is bounded below. When the remaining offsets agree, write $r_s$ for their common record. By (27), $4\beta r_p\le2r_s+o(t)$. Since $4\beta>2$, (20) forces $r_s=M_t$ eventually, so (21) bounds their common integral below. In (27) for either of them the lead of the other is zero and every repeated-class lead is bounded on all prefixes by eventual dominance of $r_s$. Hence $r_s=o(t)$, contradicting (20).

## 9. Partitions and finite networks

Return to weights before division by the common new weight $a$. Use the ranges of CW (64), (65) with $o$ old and $m'$ new lines,
$$
 o,m'\le k',\quad 1/\kappa\le a\le\kappa,\quad
 a\le a_l\le\kappa,\quad b\in\{0\}\cup[1/\kappa,k'\kappa],\qquad
 u_i^{\rm date}=-a^{-1}\log\lambda_i .
 \tag{54}
$$
The offsets are ordered starting at zero. Write $\Delta_J$ for the diameter of the offsets of a piece $J$. Choose $\rho$ by CW Lemma 13, assertion 1, for $k'=2k$. Take
$$
 b_*=\min\big(\{b_{\rm tr}\}\cup\{b_n:3\le n\le k\}\big)
 \tag{55}
$$
and take $r_*$ from Theorem 3.

**Lemma 10.** There is $0<\eta\le\rho$ such that a block in (54) for $k'=2k$ with $3\le n=m'\le k$ and $b/a\le b_*$ succeeds whenever $n-1$ offsets have diameter at most $\eta$.

**Proof.** Otherwise take failing blocks with the indicated diameter tending to zero. Fix counts and the specified subset along a subsequence and extract as in CW Lemma 12, including a fixed reserve regime, converging weights and reserve and all extended offset differences. The specified offsets belong to one class of finite limiting differences. If the remaining offset stays at bounded distance, there is only one class. Its limiting factors coincide on the specified subset, and its normalized reserve is at most $b_n$. Theorem 2 gives success after scaling by the limiting $a$.

If the remaining offset separates, the induced classes are a singleton and a class with all factors equal, in either order. CP (9) and CW Lemma 6 give success. In particular if the singleton is later, its weight is added to the earlier reserve and no smallness is needed there. Both alternatives contradict CW Lemma 12. $\square$

**Lemma 11.** There exists $G>\rho$ such that every block in (54) for $k'=k$ succeeds if its offsets admit a partition into consecutive nonempty pieces separated by gaps at least $G$ with the following property. For each piece $J$ of size $n$, let $p,l$ count the new lines before and after it and put $B=b/a+l$. Require at least one of the following conditions.

1. $n\le2$ or $\Delta_J\le\rho$,
2. $3\le n\le6$ and for some integer $0\le h\le k$,
$$
 B\le h,\qquad o+p\ge K(n,h)(1+a\Delta_J)^2 ,
 \tag{56}
$$
3. $n\ge3$, some $n-1$ offsets in $J$ have diameter at most $\eta$, and $B\le b_*$,
4. $n=3$, $o+p\ge r_*$ and $B\le b_*$.

**Proof.** If no such gap suffices, take unsuccessful blocks with separating gaps tending to infinity. Fix counts, partition, types, indicated subsets and integers $h$ by extraction and take all limits required by CW Lemma 12. Every class of finite limiting differences lies inside a single piece. The induced block belongs to (54) with $k'=2k$, since the old and new counts together are at most $2k$ and the induced reserve adds at most $k$ new weights to the original limiting reserve. For a piece remaining whole the induced old count is $o+p$, the normalized reserve is $\lim B$ and the normalized spread is $\lim a\Delta_J$, using the first offset in that piece as origin.

Singletons and pairs succeed by CP (9). A piece of spread at most $\rho$ stays together and succeeds by CW Lemma 13. A piece using (56) stays together since $K\ge1$, $o+p\le2k$ and $a\ge1/\kappa$ bound its spread. The closed inequalities pass to the limit, so CG (11), (12) give success. A whole piece of type 3 succeeds by Lemma 10. If it splits, the specified $n-1$ stay together with diameter at most $\eta\le\rho$, so CW Lemma 13 applies to them with the induced reserve, and the other class is a singleton. A whole piece of type 4 succeeds by Theorem 3, while a split piece of that type gives only singletons or pairs. Thus every induced class succeeds, contradicting CW Lemma 12. $\square$

**Proof of Theorem 1.** Take any sequence of the stated data as $D\to\infty$. Extract fixed ordering, tie pattern, partition, types and specified subsets, limits of all weights and extended limits of all date differences. Group dates with finite limiting differences. Each class has a common limiting weight $a$ since
$$
 |a_i-a_j|=2a_i a_j|t_i-t_j|/\log D .
 \tag{57}
$$
Gaps between classes diverge even if successive limiting weights coincide.

Starting with no old lines, apply CW Proposition 9 inductively. Once all earlier classes succeed, translation by the first date $t_*$ of the current class gives subsequential incoming blocks with all earlier lines old and
$$
 b=\sum_{j\ \mathrm{in\ later\ classes}}\lim a_j,\qquad
 \lambda_i=\exp\{-a\lim(t_i-t_*)\}.
 \tag{58}
$$
Here the sum runs over lines after the class. The limiting full energy is the block energy plus $\beta/2$ times the sum of squares of the later limiting weights. The block satisfies (54) for $k'=k$.

Intersect the original partition with this class. Nonempty intersections have intervening gaps at least $G$ in the limit. Small spreads remain whole, as do pieces using (5) since $s_D\le\sqrt k$. A truncated pair or triple has size at most two. If a larger piece of condition 4 is cut, its specified subset remains together with spread at most $\eta\le\rho$ and the exceptional line gives a singleton. For whole pieces write $o,p,l$ as in Lemma 11. The original earlier count is $o+p$. For (5) we have $a\Delta_J=\lim s_D$ and $b/a+l\le h$ since later limiting weights are at most $a$. For conditions 4 and 5,
$$
 b/a+l=\lim\frac{\sum_{j\ {\rm after}\ J}a_j}{a_-}\le b_* .
 \tag{59}
$$
The specified diameter in condition 4 passes to the limit. Thus Lemma 11 gives success of the entire class, including when several pieces have finite gaps between them. This proves the induction without assuming convergence to a fit at a finite translated time.

We detail the passage to the assertions about time. A cut with the indicated diverging delays cannot split a class. Between classes CW Proposition 9 gives (6) by CW Lemma 3. After the last class compare energy at a diverging delay with its value at a fixed positive shift from the first date of that class. By monotonicity and (58), letting the shift tend to infinity gives zero limiting energy. Mass is bounded by CW (10), so CW (11) at individual times gives the final projected law by the second and fourth moments and reflections, also for arbitrarily late observation times. Since $t_i\le(\kappa/2)\log D$, the continuum loss at $t_0$ is $o(1)$.

For first attainment use the Gaussian labels on the product set of CW (43). The omitted mass is $o(1)$ uniformly through the class centre by the Gaussian tails there and the polynomial mass multiplier bound from CW (9), (10). Through time one the ratios on this set tend uniformly to zero by CW (45), since the waiting label norm is $O_k(\log D)$ and $e^{-a(t_*-t)}=O_\kappa(D^{-1/2})$ with $a$ here the actual largest waiting weight. Hence the cap contains no retained label then. From time one through the earlier waiting intervals use CW (47). On the last waiting interval integrate CW (45) on the same product set, using CW (44) integrated against $2u\,du$ to bound the weighted second moment of the waiting labels. Thus for some sufficiently large fixed $L_0$ and all $1\le t\le t_*-L_0$,
$$
 M\{u_i^2\ge q\}\le q^{-1}\int u_i^2dM
 \le q^{-1}\big(C e^{-2a(t_*-t)}+o(1)\big)<\theta a_i
 \qquad(1\le t\le t_*-L_0).
 \tag{60}
$$
If attainment were absent or delayed by a diverging amount, take a smaller diverging delay from the class centre, at most half the gap to the next centre when present. By (6) the required masses then exceed their levels simultaneously since the cap boundaries have zero limiting mass. This works also for an exact tie. Weak continuity makes each closed cap mass upper semicontinuous in time, so first times exist. The within-class date offsets are bounded on this extraction. Any failure of uniformity would persist on a sequence and all its subsequences, choosing unbounded errors for the time estimates. This contradicts the extraction.

Finally take $P$ from CW Lemma 15, which uses only (4). It gives the finite population comparison at $t_0$ and entry with probability tending to one into the fixed small loss sublevel of CW (72). The proof of CW Proposition 16 from that point uses CW (72), (73) to give finite remaining length and convergence to an exact fit. At fixed sufficiently large $D$ the continuum is strictly inside that sublevel at $t_0$. CW Lemma 15 at that and each fixed later time passes CW (73) to the continuum as width tends to infinity, giving its long time conclusion.

For empirical training take the powers in CW (74), (79). In the proof of CW Proposition 17 the date condition enters only to give loss at most half the sublevel threshold at $t_0$ for the perturbed paths of CW (67). This follows here from CW Lemma 15 and the continuum bound just proved. As in the proof of CW Proposition 17, CW (75) and (66) first give $S_Z+|\mathbf b-\mathbf b_0|=O(D)$ up to the horizon, where $S_Z=\sum_l|z_l|^2$ and the linear term is omitted for absolute values. Put $a_0=D^{-A}/2$. On $a_0\le\mathcal L\le\epsilon_*$, with $\epsilon_*$ from CW (72), CW (67), (72), (74) and this size bound give $d\mathcal L/ds_{\rm phys}\le-\gamma_*^2a_0^{3/2}/2$. Thus the loss reaches the lower sublevel within $O(D^{3A/2})$ additional physical time and stays there through $D^T$, including the last unit of time. The existence argument of CW Proposition 17 uses only finite data and the two gradient conventions. Its estimates CW (77), (78) apply on the same simultaneous event for both models and all stated prefixes, giving CW (67) for the empirical paths and the linear interpolations of descent, with the size bound from CW (75) preventing exit from the comparison region. The stated floor index is in that last unit of time. This gives assertion 2 with the indicated dependences and completes the proof. $\square$
