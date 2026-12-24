# Population learning for arbitrary lists at logarithmic ranks

## 1. Statement and overview

Fix $B_0\ge1$, $0<c_-\le c_+<\infty$ and put $R=c_+/c_-$. Fix an orthonormal frame $(e_i)_{i=1}^k$ in $\mathbb R^d$, weights $\omega_i\in[c_-,c_+]$ and a scale $d^{-B_0}\le S_0\le B_0d$. Put
$$
 a_*=\min_i\omega_i,\qquad a_i=\omega_i/a_*\le R,\qquad
 m=\lceil d^P\rceil,\quad D=\log m,\quad H=\log k,\qquad D^2\le k<D^{2.99}. \tag{1}
$$
All logarithms are natural. Vector lengths are Euclidean. For a standard Gaussian input $X$ use the loss $L=\tfrac12\mathbb E(F(X)-F_*(X))^2$ and the negative Euclidean gradient flow in all student parameters. Draw independent $y_j^0\sim N(0,S_0 I_d/(md))$, $1\le j\le m$.

Write $v_\pm=\max(\pm v,0)$.

**Theorem 1.** For every sufficiently large fixed $P$ depending only on the fixed bounds, the following conclusions hold with probability $1-o(1)$ as $d\to\infty$.

1. For
$$
 F(X)=\sum_{j=1}^m |z_j|\,|z_j^TX|,\quad
 F_*(X)=\sum_{i=1}^k\omega_i |e_i^TX|,\quad z_j(0)=y_j^0, \tag{2}
$$
the loss reaches $2^{-584}k^{-110}$ or less by time $O(\log d+k^{100})$. The parameters converge to an exact fit.
2. For any $b_*\in\mathbb R^d$ take
$$
 \begin{aligned}
 F(X)&=b^TX+\sum_{j=1}^{2m}|z_j|(z_j^TX)_+,&
 F_*(X)&=b_*^TX+\sum_i\omega_i(e_i^TX)_+,\\
 z_j(0)&=-z_{m+j}(0)=y_j^0/\sqrt2\quad(j\le m),&
 b(0)&=b_*+\tfrac12\sum_i\omega_i e_i .
 \end{aligned} \tag{3}
$$
The same conclusion holds with one quarter of the loss level and four times the time.

The failure bound is uniform over deterministic data fixed before sampling. The event may depend on the frame and list. There is no restriction on spacing or multiplicities. This text concerns the population loss.

**Overview.** We compare the rows with a symmetric distribution of diffuse rows and masses on teacher lines. Dissipation controls the time for which the common growth rate is large, even when many lines receive mass together. An integral bound then keeps enough diffuse mass on each line still waiting. Inverse squares time the approach to a line. To deal with exceptional sample projections we predict which lines are waiting from short records of a single clock and the largest initial scores. A translation in time turns this prediction into a one-sided integral bound on every sample. This controls the mass omitted from the comparison until the last line receives its share. An autonomous evolution then brings the loss into a region of exact convergence.

Throughout, $H\asymp\log D$, $k$ and $D$ are polynomially comparable and $d$ dominates every fixed power of $k$. Constants in $O,\lesssim,\asymp$ may depend on the data bounds and previous fixed choices. We indicate where fixed $P$ is allowed in errors. All probability statements are for fixed deterministic data with uniform failure bounds. Time estimates apply on each elapsed interval, with both limits at a jump. A deadline rules out continued waiting through the indicated time whenever that time is available.

## 2. Field and moments

We first treat (2). Use time $2a_*t_{\rm orig}/\pi$ and divide rows by $\sqrt{a_*}$. In these units write $r_z=|z|^2$, $u=\widehat z=z/|z|$, $\psi_u=|u^TX|/\sqrt{2/\pi}$. Use the Gaussian $L^2$ norm for outputs and the Frobenius norm for row arrays. The normalized residual is the student sum of $r_z\psi_u$ minus $\sum a_i\psi_{e_i}$. Its inner product with $\psi_u$ is the potential $\mathcal H(u)$. By `PROOF.md` (1), (2) and (4),
$$
 \langle\psi_u,\psi_w\rangle=1+J(u\cdot w),\quad
 J(v)=\sqrt{1-v^2}+v\arcsin v-1,\qquad
 u'=-\nabla_s\mathcal H,\quad (\log r_z)'=-4\mathcal H. \tag{4}
$$
Here $\nabla_s$ is the spherical gradient. Write
$$
 J_4(v)=J(v)-v^2/2,\quad G(v)=J_4'(v)/v,\quad b_0=\pi/2-1,\quad
 \beta=J_4(1),\quad\delta=2\beta,\quad g=1+\delta,\quad\theta=\delta/g . \tag{5}
$$
Quotients use continuous values at zero. By `PROOF_WEIGHTS.md` (10),
$0\le J_4(v)\le\beta v^4$ and $v^2/6\le G(v)\le b_0v^2$, with $G(v)=v^2/6+O(v^4)$.

Indeed the normalized flow follows by scaling the residual by $1/(a_*\sqrt{2/\pi})$ and differentiating in radius and direction. The series bounds follow by summing the positive coefficients of $\arcsin v-v$ and its integral at one. In particular $6G(v)/v^2=1+O(v^2)$ on the whole interval.

Write $\Phi(z)=r_z\psi_{\widehat z}$, with value zero at zero. The spherical gradient and Hessian of the kernel in (4) are bounded and the gradient is jointly Lipschitz by `PROOF.md` (4). In fact with $v=u\cdot w$ the Hessian is $(w-vu)(w-vu)^T/\sqrt{1-v^2}-v\arcsin(v)I_{\rm tan}$, with first term zero at the poles. Multiplying angular factors by the length in the row gradient gives a locally Lipschitz field even at zero, by $|\widehat z-\widehat y|\le 2|z-y|/|y|$. The source rows carry squared length. Descent bounds the residual norm, whose mean controls total student mass. This gives global existence and uniqueness for finite arrays, with nonzero rows staying nonzero in finite time by (4). For bounded label functions on a probability space the same local argument in supremum norm applies to integrals, also with prescribed bounded pole masses between changes of membership. A mass bound gives continuation by (4).

Complete the frame to an orthonormal basis and write $u_o$ for the block off the teacher span. Put $A=\sum_{i=1}^k a_i$. The reference student consists of a background mass measure $\mu$ on directions, invariant under separate coordinate reflections and permutations off the span, and masses $p_i$ on the teacher lines, called poles. Transport the background by (4) in the reference field. Use $\mathcal H$ for the reference potential in comparisons and $\mathcal H_{\rm act}$ for the actual potential when both occur. Put
$$
 \begin{gathered}
 b_i=\int w_i^2\,d\mu\quad(i\le k),\qquad c_o=\int w_j^2\,d\mu\quad(j>k),\quad
 kn_o=(d-k)c_o,\quad B=\sum_i b_i,\\
 X_i=b_i+p_i,\quad d_i=X_i-a_i,\quad S=\sum_i X_i+kn_o,\quad
 l=2(\sum_i a_i-S),\quad Z_i=b_i+gp_i-ga_i,\quad \alpha_i=(a_i-p_i)b_i .
 \end{gathered} \tag{6}
$$
Unqualified coordinate sums run over teachers. Invariance follows by uniqueness whenever the initial labels and subsequent restrictions have these symmetries. In particular all axes are stationary in angle. Write $V(u)=\int J_4(u\cdot w)d\mu(w)$, $V_i=\partial_i V$. Thus
$$
 \begin{aligned}
 \mathcal H(u)&=-l/2+\tfrac12\sum_i d_i u_i^2+c_o|u_o|^2/2-\sum_i(a_i-p_i)J_4(u_i)+V(u),\\
 C(u)&=\sum_i(a_i-p_i)(2J_4(u_i)-u_iJ_4'(u_i))-2V+u\cdot\nabla V,\\
 R_i(u)&=(a_i-p_i)G(u_i)-V_i/u_i+C(u),\qquad
 (\log|z_i|)'=l-d_i+R_i(u).
 \end{aligned} \tag{7}
$$
Here $z_i$ denotes a coordinate of a single row. Off the span omit the teacher term and use $c_o$ for $d_i$. Use the multiplicative equation at zeros. The quadratic term follows from diagonal covariance. Projecting the gradient in (4) cancels the quadratic mean from the coordinate rate. Denote $\int w_i^2 R_i(w)\,d\mu(w)$ divided by the corresponding coordinate moment by $f_i$ on teachers and $f_o$ off span. Differentiating the squared coordinates and averaging gives the background equations below. Write $f_i^p$ for the pole rate error in
$$
 b_i'=2b_i(l-d_i+f_i),\quad c_o'=2c_o(l-c_o+f_o),\quad
 p_i'=2p_i(l-Z_i+f_i^p). \tag{8}
$$
For an exact pole $-2\mathcal H(e_i)=l-d_i+\delta(a_i-p_i)-2V(e_i)$, so $f_i^p=-2V(e_i)$. A hit is the first time $\sigma_i$ with $p_i\ge.1$, with value infinity if missing. Let $U(t)=\{i:\sigma_i>t\}$. A line waits until hit and is learned thereafter.

Here $n_o$ has the same log rate as $c_o$. A waiting endpoint at a hit uses the incoming value. The learned designation persists even if the mass falls below $.1$.

**Lemma 2 (reflection estimate).** If every background direction square is at most $Q_b$, on any unit test
$$
 |V_i/u_i|\le C\max_{1\le j\le d}\int w_i^2w_j^2\,d\mu+CS e^{-c/Q_b}
 \le C Q_b\int w_i^2\,d\mu+CS e^{-c/Q_b}. \tag{9}
$$
Also $0\le V\le u\cdot\nabla V$.

**Proof.** As in `PROOF_WEIGHTS.md` (13), condition on moduli and average independent signs. Pairing sign $i$ gives the difference of $J_4'$ at the remaining sum plus and minus $|u_iw_i|$, times $|w_i|/(2|u_i|)$. If both arguments lie in $[-1/2,1/2]$, use $J_4''(v)=O(v^2)$. Averaging gives at most $C w_i^2\sum_{j=1}^d u_j^2 w_j^2$. Otherwise the divided expression is bounded since reflection of $u$ moves it through angle $2\arcsin|u_i|$ and $\arcsin(u\cdot w)$ is a constant minus spherical distance. Write the two arguments in random order as $s+\epsilon t,s-\epsilon t$, where $s$ is the remaining signed sum, $t=|u_iw_i|$ and $\epsilon$ is an independent uniform sign. This leaves the exceptional event unchanged. Each argument has exponential moment at most $\exp(\lambda^2 Q_b/2)$ at parameter $\lambda$ by $\cosh x\le e^{x^2/2}$ and $\sum_{j=1}^d u_j^2 w_j^2\le Q_b$. A union bound gives the exceptional term. The quotient at zero uses the continuous limit by spherical differentiation. Convexity gives the last assertion. $\square$

**Lemma 3 (dissipation and the common rate).** In (8) start with positive background moments, $p_i=0$ and $|l|+\max_i|d_i|+n_o+c_o=o(1)$. Through at most $2k^{100}$ time let the errors $f_i,f_i^p,f_o$ have modulus at most a time envelope $F$, with $\sup F=o(1)$ and $\int F\le1$. Allow finitely many pole injections and background deletions of total mass variation $o(1)$, with cumulative absolute log loss $o(1)$ per background coordinate uniformly. Then
$$
\begin{split}
 & |l|+\max X_i\le C,\quad \min X_i\ge c,\quad n_o+c_o=o(1),\quad
 \int l_+\le C,\qquad |\{t:|l|>h\}|\le C_h\quad(h>0),\\
 & b_i\ge c\text{ while waiting},\quad p_i\ge c\text{ after hit},\quad
 p_i(s)\le C e^{-c(t-s)}\quad (s\le t\le\sigma_i,\text{ left at hit}).
\end{split} \tag{10}
$$
The constants are independent of the horizon.

**Proof.** First test $n_o\le .01$. Put
$$
 Q=l^2/2+\sum(d_i^2+\delta(p_i-a_i)^2)+(d-k)c_o^2,\qquad
 W_0=\sum[b_i(l-d_i)^2+p_i(l-Z_i)^2]+kn_o(l-c_o)^2 . \tag{11}
$$
The partial derivatives of $Q$ per coordinate mass are $2(d_i-l),2(Z_i-l),2(c_o-l)$ respectively, counting each complementary copy. Thus $Q'=-4W_0+O(4\sqrt{W_0 S}F)$ with error constant one, and $Q'\le-2W_0+2SF^2$. A jump of variation $j$ changes $\sqrt Q$ by at most $Cj$ by the triangle inequality, since the complementary vector changes by at most $j/\sqrt{d-k}$ in norm. Initially $Q\le C_R k$ and $|S-A|\le\sqrt{Q/2}$. Stopping at twice this initial upper bound on $Q$, the continuous error costs $O(k\sup F\int F)=o(k)$ and total upward jump costs are $o(\sqrt k)$. Hence the bound improves and $Q+\int W_0\le Ck$, $S\asymp k$. Now
$$
 l'/4=-Sl+\sum (b_i d_i+p_i Z_i)+kn_o c_o+O(SF). \tag{12}
$$
The forcing sum is $O(k)$ since $\sum(X_i^2+p_i^2+Z_i^2)+(d-k)c_o^2\lesssim k$. Damping and $|\Delta l|\le2j$ give $|l|\le C$. For $X_i>2R+2\sup|l|+2$ both component rates are negative. Allowing the total injection for overshoot gives $X_i\le C$.

For each fixed $h>0$ the time with $l<-h$ is bounded uniformly. Indeed on this set $W_0/k$ has a positive lower bound. Otherwise take a sequence with $k\to\infty$ and this ratio tending to zero, extract limits of $l,n_o$ and a weak limit of the empirical laws of $(a_i,b_i,p_i)$ on their compact box. Write $(a,b,p)$ for the limiting variables and $X=b+p$. Then $n_o\to0$ by the complementary term and $\int(X-a)=0$ since $k^{-1}\sum(X_i-a_i)=-n_o-l/(2k)$. The limiting expectation of the continuous nonnegative teacher integrand in $W_0$ is zero. On the limiting support positive $b$ requires $X=a+l$ and positive $p$ requires $b+gp=g a+l$. Both positive would give $p=a$, $b=l<0$. Thus $X\le a-\min(1,h/g)$, a contradiction. The infimum is therefore positive uniformly for large $k$. Dividing the bound on $\int W_0/k$ by it gives the time bound.

When $X_i\le1/2$ both half log rates are at least $l+1/2-F$. Thus excursions below $1/2$ have bounded log loss by the preceding estimate at $h=1/4$ and the deletion log budget. Indeed outside this set the rates are positive, inside they are bounded below, and a downward jump costs at most its log loss on $b_i$, including a jump across the level. This gives $X_i\ge c$.

Now the same compactness proof at $l>h$ gives a contradiction since $c_o=o(1)$ under the test again forces $n_o\to0$ along a violating sequence, $X>0$ and all possibilities have $X\ge a+h/g$ (in the mixed case $p=a,b=l$). This proves the time estimate in (10).

For $p_i\le .1$ the log ratio $p_i/b_i$ when positive grows at rate at least $2\delta(.9)-4F$, and jumps help. If $X_i$ has a very small lower bound this alone need not bound the ratio at first hit. To see the required pre-hit bounds, use
$$
 b_i'/(2b_i)=l+a_i-b_i-p_i+f_i . \tag{13}
$$
Below $.4$ before hit the same excursion proof gives $b_i\ge c$, also on the incoming side at hit. The terminal waiting ratio is at most $.1/\inf b_i$ on the waiting interval. Integration backwards gives (10), also when the earlier mass is zero. After hit, on each excursion of $p_i$ below $.1$ its ratio to $b_i$ starts bounded below and increases, hence $p_i\ge c$ by $X_i\ge c$.

Write $I=\int l_+$, $D_i=b_i+gp_i$, $s_i^*=\delta p_i b_i/D_i$, $E_i=d_i-s_i^*$ and fix $D_*>0$ below the lower bound for $X_i$. Adding (8) gives
$$
 d_i'/2=X_i l-D_i d_i+\delta p_i b_i+b_i f_i+p_i f_i^p
       =X_i l-D_i E_i+O(X_iF). \tag{14}
$$
For each small fixed $h$, $\int l_+^2\le hI+C_h$. For total variation including jumps we claim
$$
 \operatorname{Var}s_i^*\le C_h+C h I,                              \tag{15}
$$
with $C$ independent of $h$. Before hit use the backward decay, $|b_i'|\le C b_i$, $|p_i'|\le C p_i$, and the partial derivatives $\delta g p_i^2/D_i^2,\delta b_i^2/D_i^2$. Thus the variation density is at most $Cp_i$, with bounded integral. Jumps cost $O(j)$. After hit suppress $i$ and subtract $1/g$ times the pole log equation from the background log equation to obtain
$$
 w=b p^{-1/g}\asymp b,\qquad (\log w)'=2\theta(l-b)+2(f-f^p/g) .       \tag{16}
$$
Jumps decrease $w$. Integrating its equation gives
$$
 \int b^2+\int b l_-\le C+C\int b l_+, \tag{17}
$$
since $w\asymp b$ and $\int wF\le C$. Absorbing a small multiple of $\int b^2$ gives $\int b(b+|l|)\le C(1+\int l_+^2)$. By (14)
$$
 (d_-)'\le-2D_i d_-+C(l_-+F) \tag{18}
$$
with positive jumps bounded by deletions. For any fixed $h_0>0$ a common upper bound is $Ch_0+e(t)$ where, for the cumulative deleted mass $J_-$,
$$
 e(t)=C e^{-2D_*t}+C\int_{[0,t]} e^{-2D_*(t-s)}
 \left[(F+l_-{\bf1}_{l_->h_0})\,ds+dJ_-(s)\right],\qquad \int e\le C_{h_0}.
 \tag{19}
$$
Choose $h_0$ with $2(1+C)h_0<D_*$. Splitting $l_+$ at this level too gives $b'/b\le D_*+e_1$, $e_1=2(e+F+l_+{\bf1}_{l_+>h_0})$ with bounded integral. As $bd_-$ is bounded,
$$
 (b d_-)' \le -D_* b d_-+C e_1+Cb(l_-+F). \tag{20}
$$
Positive jumps cost $Cj$. Thus $\int bd_-\le C(1+\int l_+^2)$, and moving $2bd_+$ to the left in the signed $b$ equation gives the same bound on $\int bd_+$. Since $a-p=b-d$, $|p'|\le C(|l|+|d|+b+F)$ and $|\partial_p s^*|\le Cb$, the variation density after hit is at most $Cb(|l|+|d|+b+F)$. This proves (15) by splitting $\int l_+^2$ at the independent level $h$.

For $L_E=\sum(E_i)_++l_+/2$ we have
$$
 L_E'\le-cL_E+CkF+\sum|(s_i^*)'|,\qquad
 (l_+)'\le-ck l_++C(L_E+kn_o c_o+kF). \tag{21}
$$
When $l\le0$ differentiate the positive parts using (14). When $l>0$, mass balance gives $L_E=\sum(E_i)_--kn_o-\sum s_i^*$. Negative parts have damping $2D_*$ and favourable common term. The extra damping on $kn_o$ absorbs $2kn_oc_o$ since $c_o=o(1)$ under the test. The derivatives of $s_i^*$ cancel on negative parts and cost at most one absolute derivative elsewhere.

The scalar bound uses $b_i d_i+p_i Z_i=D_i E_i$ and $\sum D_i E_i\le C L_E$. These inequalities hold almost everywhere, including level sets at zero. At jumps the costs are $Cj$. Integrating in order gives
$$
 k^{-1}\int L_E\le C+C k^{-1}\sum_i {\rm Var}(s_i^*),\qquad
 I\le C+C k^{-1}\int L_E+C\int n_oc_o. \tag{22}
$$
The last integral is $O(k^{101}/(d-k))=o(1)$. Hence $I\le C_h+C h I$. Choose $h$ last with $Ch<1/2$. Now $n_o(t)\le n_o(0)e^{2I+2}$ closes the test strictly. $\square$

## 3. Consequences for the clock

Put $\lambda(t)=\int_0^t ds/B(s)$, $\mathcal R(t)=\exp(2\theta\int_0^t l)$, $B_g=(\prod b_i)^{1/k}$ and $\nu=1+1/(2k)$.

**Lemma 4 (age and deviations).** Under Lemma 3, $b_i(t)\lesssim b_i(s)$ for $s\le t$ and $b_i(t)\lesssim(1+t-s)^{-1}$ for $\sigma_i\le s\le t$. We have
$$
 \begin{aligned}
 &b_i(t),\ n_o(t)/n_o(0),\ \mathcal R(t)\gtrsim (1+t)^{-C},
 \quad n_o+c_o\lesssim(1+t)^{-1},\quad kn_o=o(B),\\
 &\int (|l|+\max_i(d_i)_-)\lesssim 1+H,\quad
 \int\max_i(Z_i)_+\lesssim1,\quad \int_{\sigma_i}^{\rm end}|a_i-p_i|\lesssim 1+H .
 \end{aligned}\tag{23}
$$
Integrals after a missing hit are zero. There is a common envelope $E_b$ with
$$
 |b_i-a_i|\le E_b(t)+C\exp(-c(v-t))\quad(t\le v\le\sigma_i),\qquad
 \int E_b\lesssim1+H,\quad 0\le E_b\le C.                         \tag{24}
$$
Also $\int_{\rm waiting}(d_i)_+\le C$ per line and
$$
 \int|\alpha_i-a_i^2{\bf1}_{t<\sigma_i}|\lesssim1+H,\qquad
                       \alpha_i\ge c\text{ while waiting}.         \tag{25}
$$

**Proof.** From a learned time $s$, multiply $\mathcal R$ by the exponential of the accumulated error and log jumps of $w$ in (16), calling the result $\widetilde{\mathcal R}$. The factor is bounded above and below since injections after hit cost at most their mass divided by the pole floor in log units. Then $\widetilde{\mathcal R}/w$ is continuous with derivative $2\theta\widetilde{\mathcal R}p_i^{1/g}$. Thus
$$
 b_i(t)\asymp\frac{\mathcal R(t)}{\mathcal R(s)/b_i(s)+\int_s^t\mathcal R}
 \lesssim(1+t-s)^{-1}. \tag{26}
$$
Indeed $\mathcal R(t)\lesssim\mathcal R(v)$ for any $v\le t$ by (10). The same formula gives forward comparison, which extends across a hit by the waiting floor. Starting at hit gives $b_i(t)\gtrsim\mathcal R(t)/(1+t)$ since $\mathcal R$ is bounded above.

Averaging (8) gives $(\log B_g)'=2(\nu l+n_o)+O(F)$. Subtract $1/\nu$ times this equation from the log equation for $m_o=n_o+c_o$. The remaining drift is $-2\gamma_o m_o+O(F)$, $\gamma_o=(c_o+n_o/\nu)/m_o\in[1/\nu,1]$ constant. With $H_o$ equal to $B_g^{1/\nu}$ times the exponential of the integrated error and jumps of $\log(m_o/B_g^{1/\nu})$, we have
$$
 m_o(t)=\frac{H_o(t)}{H_o(s)/m_o(s)+2\gamma_o\int_s^t H_o}. \tag{27}
$$
Forward comparison gives $H_o(t)\lesssim H_o(v)$ for $v\le t$, so $m_o(t)\lesssim(1+t)^{-1}$ and $n_o\lesssim n_o(0) B_g^{1/\nu}$. Integrating the mean equation now gives
$$
 c\mathcal R/(1+t)\le B_g\le C\mathcal R^{\nu/\theta}(1+t)^C . \tag{28}
$$
As $\nu/\theta-1$ is bounded away from zero, $\mathcal R\gtrsim(1+t)^{-C}$ and $\int_0^t |l|\lesssim 1+\log(1+t)$ by (10). Log integration gives the relative complement lower bound. Since $B_g\ge k^{-C}$, $B_g^{1/\nu-1}\le k^{C/(2k+1)}$ and $B_g\le B/k$, we get $kn_o/B\lesssim n_o(0)$.

Convolve the negative deviation inequality with all of $l_-$ to bound the integral of $\max_i(d_i)_-$. On $Z_i>0$, $g d_i=Z_i+\delta b_i$ gives $Z_i'/2\le D_i(l_++F-Z_i/g)$. A common exponential convolution with the injections multiplied by $g$ bounds the positive parts, giving their asserted integral. Since $g(p_i-a_i)=Z_i-b_i$, the excess has bounded integral. Integrate the pole log equation from hit, with bounded endpoints and bounded log jumps, and use $\int b_i\lesssim1+H$ there to control the signed deficit and hence its absolute integral.

While waiting, damp $b_i-a_i$ at rate $2b_i\ge c$ with forcing $2b_i(l-p_i+f_i)$. Convolution of $p_i$ is at most $C e^{-c(v-t)}$ by (10). The remaining convolution with $|l|+F$, maximum initial error and deleted mass gives (24), using the common lower damping constant. It is uniformly bounded by the bounded inputs and total jump budget. For an upper bound use just $l_++F$ and favourable deletions, then add $p_i$ to bound $(d_i)_+$. Expanding $\alpha_i-a_i^2=a_i(b_i-a_i)-p_i b_i$ before hit and using age after hit proves (25). $\square$

**Lemma 5 (a backward estimate).** Under Lemma 3,
$$
 B(t)\le k^{1/4}\quad\Longrightarrow\quad B(t)\lambda(t)\gtrsim H^2 . \tag{29}
$$

**Proof.** Summing the polynomial lower bound gives $t\ge k^{c'}$ for some $c'>0$. For $U_0=\min(t/2,k^{1/4})$ work backwards through $[t-U_0,t]$, stopping $r_v=\mathcal R(v)/\mathcal R(t)$ at a large fixed maximum $M$. Multiplying out (26) yields
$$
 b_i(v)\le C b_i(t)(r_v+M(t-v)b_i(v)). \tag{30}
$$
If the hit intervenes, start (26) there and use (10), including $\mathcal R(\sigma_i)\lesssim\mathcal R(v)$. If still waiting at $t$, use (10) directly. Absorb the second term except for $O(MU_0 B(t))$ indices with $CMU_0 b_i(t)>1/2$. Each exceptional ratio is at most $CM(1+U_0)$. The geometric mean equation and $\int_v^t n_o=O(1)$ give
$$
 r_v^{\nu/\theta}\lesssim B_g(v)/B_g(t)
 \le C r_v[CM(1+U_0)]^{O(MU_0B(t)/k)} \tag{31}
$$
since $r_v\gtrsim1$. The last factor has log $O_M(k^{-1/2}\log k)$, excluding contact for large fixed $M$. Thus $b_i(t-u)\lesssim b_i(t)$ up to $c/b_i(t)$ by absorption and is bounded thereafter. Integrating with weight $(1+u)^{-2}$ costs $O(b_i(t))$ per line. Cauchy-Schwarz gives $\log^2(1+U_0)\lesssim B(t)\lambda(t)$ as required. $\square$

We record a further consequence of the algebra for intervals without jumps. Suppose $S\asymp k$, $c_o=o(1)$, $c\le X_i\le C$, and let $L_d=\sum(d_i)_++l_+/2$, $m_b=k^{-1}\sum p_i b_i$. Then
$$
 (L_d/k)'\le-c L_d/k+C(F+m_b),\qquad
 (|l|)'\le-ck|l|+Ck(L_d/k+n_o+m_b+F). \tag{32}
$$
Indeed on $l\le0$ sum (14) on positive parts, paying the source $2\delta p_i b_i$. On $l>0$ use $L_d=\sum(d_i)_--kn_o$ and absorb the complement cost as for (21). In the scalar equation use $\sum|d_i|\le2L_d+kn_o+|l|/2$, absorbing $O(|l|)$ into damping of order $k$. Convolution with $\lambda'e^{-\lambda' v}$, $\lambda'\ge c$, preserves a bound $C/(1+v)$ by splitting at $v/2$.

## 4. Initial interval

Generate $m$ independent labels $q$ of independent standard normal coordinates in the completed frame. The actual initial row in normalized units is $\sqrt{S_0/(a_*md)}q$. For continuum calculations use the original Gaussian probability on retained labels, without renormalizing. Transport the unscaled rows starting at $\sqrt{S_0/(a_*d)}q$, weighting the measure of directions by squared radius. Sampled comparison rows have the extra divisor $\sqrt m$. A test follows the continuum field even when excluded. Write $s_i=q_i^2/2$ for the teacher scores.

Require $q_j^2\le4D$ for all coordinates, the teacher square sum within $.1k$ of $k$, the complementary square sum within a factor two of $d-k$, and square sum at least $c_R k$ on every subset of at least $k/(400R)$ teachers. Use a sufficiently small $c_R>0$. For the initial background also require $s_i\le\eta_o D$ for all teachers with fixed $0<\eta_o<.05$. These cuts preserve the symmetries in Section 2. There are no poles during this interval.

**Lemma 6 (reset estimates).** Given any small fixed $\varepsilon_s>0$, there is $t_b=C_b\log d$ with $C_b$ independent of large $P$ such that the following hold for sufficiently large fixed $P$, with probability $1-o(1)$. Write $v_i=b_i$ on teachers and $v_i=c_o$ elsewhere in this interval. At $t_b$, $|l|+\max_i|d_i|=O(1/\log d)$ on teachers. For the unscaled test $z^*$ at $t_b$,
$$
 \begin{split}
 & (z_i^*)^2=b_i q_i^2(1+O(\varepsilon_s)),\qquad
 |z^*|^2\asymp k,\qquad n_o\asymp1/\log d,\\
 & \Lambda_i=D^2\int_0^{t_b}a_i v_i/S\,dt\le C D^3/(Pk)\le\varepsilon_s D,\\
 & 3D^2 b_i/(z_i^*)^2=3D^2/(2s_i)-\Lambda_i+
 O_c(1+ D^3 k^{-1}\sqrt{D/k})\qquad (s_i\ge cD).
 \end{split} \tag{33}
$$
In the last line $c>0$ is any fixed constant and we use sample tests. The first coordinate estimate includes complementary coordinates with $c_o$ in place of $b_i$.
The first line holds on the support and all sampled tests. The Frobenius error on sampled background rows and the individual relative errors on all sampled tests, comparing actual rows with $z^*/\sqrt m$, are at most $e^{-.4\eta_oD}$.

**Proof.** All samples pass the norm, subset and coordinate restrictions with high probability. The maximum failure costs $O(md e^{-2D})$, and the norm tails are $O(e^{-ck}+e^{-c(d-k)})$ per row. A failing subset requires at least half the minimum size to have modulus below a small fixed number, with probability $e^{-c_R' k}$ by a binomial union. Gaussian integration gives removed probability and relative initial moment changes at most $e^{-.8\eta_o D}$, using the normal tail with a factor $O(1+D)$ for a squared coordinate and Cauchy-Schwarz for the norm and subset exclusions. The omitted sample fraction is at most $e^{-.7\eta_o D}$ with high probability by Markov's inequality. On all samples the $j$th largest teacher square is at most $C(\log(ek/j)+D/j)$, since the subset and sample union costs $\exp(D+j\log(ek/j))$ against $\exp(-C'(j\log(ek/j)+D))$ for arbitrarily large fixed $C'$ by increasing $C$. Thus
$$
 \sum_{i\le k} q_i^4\lesssim k+D^2\lesssim k . \tag{34}
$$

Extend $a_i$ by zeros, $d_i=v_i-a_i$ and $f_i=f_o$ off span. Test $\max v_i\le100RS/k$ and $1/2\le z_i^2/(v_i q_i^2)\le2$ on the support and sampled tests, using the multiplicative solution at zeros. If teachers carry half the mass, at least $k/(400R)$ have $v_i\ge S/(4k)$, since these carry at least $S/4$. Otherwise use the complement norm. Thus $r=|z|^2\asymp S$ and the largest direction square is $O(D/k)$. In (9) the tail is $CS e^{-ck/D}\le(S/k)O_N(k^{-N})$ for each fixed $N$. Hence (7) gives
$$
 |R_i|+|f_i|\le C(D/k)(1+S/k). \tag{35}
$$
Here and in the two tests the constants before time integration are independent of $C_b,P$.

The student kernel integral lies between $S$ and $(\pi/2)S$, the teacher one between $A$ and $A+b_0R$ by (4) and the series. Thus above $4A$, $S'\le-2S^2$, and below $A/4$, $(\log S)'\gtrsim k$. This proves entry and invariance in $[A/4,4A]$ within $O((1+\log d)/k)$ and $\int_0^t S\lesssim kt+\log d$. Subtracting the moment log rate from twice (7) gives total absolute log ratio change at most
$$
 C\frac Dk(C_b\log d+\log d/k)\le C(C_b+1)/P+o(1). \tag{36}
$$
At $k=\lceil D^2\rceil$ the factor $D\log d/k$ tends to $1/P$. We impose a fixed small margin on (36), including the requested tolerance.

Through entry and another $O(\log k/k)$ the same integration gives $o(1)$. The spread of log moments has upper derivative at most $2R+4\max|f_i|$ by damping of the extremal difference. It stays $o(1)$ through this short time, so $v_i\asymp S/d$. After entry $l'=-4Sl+4\sum_{\rm all}v_i(d_i-f_i)$ gives $|l|\le5R$ after the additional time. Thereafter $E_0=CD/k$ bounds $|f_i|$. At a maximum of $l-2E_0$ and all $d_i$, the former has negative drift if active, the latter have derivative at most $6v_iE_0$. Up to $6R$ this costs at most $42R t_b E_0$, made less than $R/2$ by $P$. The lower face $l=-6R$ points up. Thus $v_i\le7R$, $S=A+O(1)$ and the maximum test improves. These arguments apply simultaneously on every prefix.

At this stage put $\mathcal D=\sum_{\rm all}[v_i-a_i-a_i\log(v_i/a_i)]$, using $v_i$ at zero target, and $\mathcal Q=l^2/2+\sum_{\rm all}d_i^2$. Initially here $\mathcal D=O(k\log d)$ since $v_i\asymp k/d$. Direct differentiation gives
$$
 \mathcal D'=-2\mathcal Q+2\sum_{\rm all}d_i f_i\le-2\mathcal Q+Ck E_0,\qquad
 \mathcal Q'=4\sum_{\rm all} v_i(d_i-l)(l-d_i+f_i)\le S E_0^2. \tag{37}
$$
Within $C'\log d$ one gets $\mathcal Q/k\le C/C'+CE_0$ somewhere, thereafter an increase at most $Ct_b E_0^2=o(1)$. The forcing average for $l$ is bounded by $(\max v_i\,\mathcal Q/S)^{1/2}+E_0$. Thus $|l|\le .1$ after one more unit for large $C'$. Each teacher below $.5$ then has log speed at least $.7$ and cannot cross back. Its log deficit is at most $C(1+C')\log d$ by the bounded rates since entry. These times determine a finite $C_b$ leaving half the interval. We choose it under the fixed margins just used and then impose them by $P$.

On the last half $B_g\asymp1$, so (27) gives $n_o+c_o\lesssim(1+v)^{-1}$ in elapsed time $v$, since $t_bE_0=O(1)$. For the reverse bound start (27) at mass entry with $n_o\asymp1$. Divide numerator and denominator by the final $H_o$. Its earlier values relative to the final one are bounded by bounded $B_g$ and its final lower bound. Choose the error factor one at entry, so the final $H_o$ is bounded below. Thus $n_o(t_b)\gtrsim(1+t_b)^{-1}$. Convolving (32) with no poles first for $L_d/k$, then $|l|$, then (14) for each teacher gives $O((1+v)^{-1}+E_0)$, as claimed. Also
$$
 \int_0^{t_b}(|l|+\max_{\rm all}|d_i|+(D/k)(1+S/k))\,dt\lesssim\log d . \tag{38}
$$
Indeed during entry $(|\log(S/A)|)'\le-4|S-A|+O(1+S/k)$ by the mass equation and maximum test. Thereafter the rates are bounded.

For precision, $\int z_i^2z_j^2/r$ in label probability is $O(v_i v_j/S)$ by the ratio test. Thus (9) costs $O(S/k^2)$ and the common teacher fourth sum on samples is $O(1/k)$ by (34). In a squared coordinate average the same bound follows by Gaussian sixth moments, and the own $G$ term costs $O(1/k)$. Consequently the log ratio error rate on samples is $O((1+q_i^2)/k+S/k^2)$ on teachers, omitting $q_i^2$ off span. Integrating and using the coarse bound to exponentiate gives relative square errors $O((1+q_i^2)D/k)$ and $O(D/k)$ respectively throughout.

For each fixed time the deterministic weights $v_i/S$ sum to one with maximum $100R/k$. The centred weighted square log moment is at most $C\tau^2/k$ for $|\tau|\le ck$ by the normal integral. Thus the weighted sum differs from one by $O(\sqrt{D/k})$ on all samples throughout, by exponential Markov on a sufficiently fine $d^{-C}$ mesh and a union over samples. The normalized weights have polynomial speeds by (8), (35), and the square sums are $O(d)$. Summing the relative errors with weights $v_i q_i^2/S$ costs $O(D/k)$ by (34), so $r/S=1+O(\sqrt{D/k}+D/k)$.

For $s_i\ge cD$, $y=z_i/\sqrt{v_i}$ satisfies $y^2\asymp_c D$. Differentiation gives
$$
 (3D^2/y^2)'=-D^2 a_i v_i/r\,(1+O(D/k))+O_c(D(1+S/k)/k). \tag{39}
$$
The additive error integrates to $O_c(1)$, the initial moment change costs exponentially little and replacing $r$ by $S$ and dropping the series error costs $O_c((D^3/k)\sqrt{D/k})$. This proves (33), keeping the full deterministic shift $\Lambda_i$.

**Comparison with the actual start.** We give the distance calculation also used later. For two arrays write $J_{\rm row}$ for their Frobenius distance and suppose the sum of squared lengths in each is $O(U)$. For the sum of row outputs the derivative norm is $O(\sqrt U)$ and the remainder using the derivative at the first array is
$$
 O(U^{1/4}J_{\rm row}^{3/2}+J_{\rm row}^2). \tag{40}
$$
This is `PROOF.md` (16) for the even output. Indeed the sign change for directions at angle $\vartheta$ restricts the Gaussian to wedges of probability $\vartheta/\pi$, independent of planar radius and orthogonal coordinates. The derivative of $\Phi$ therefore varies by $O(\sqrt{|z||h|}+|h|)$ over displacement $h$, using the size bound for $|h|\ge |z|/2$. Integrate and use Hölder's inequality, equally for integrals over labels.

For a fixed comparison residual with potential $\mathcal H$, the row field is the gradient of $-|z|^2\mathcal H(\widehat z)$. The Hessian of $|z|^2\mathcal H(\widehat z)$ in radial and tangent coordinates is
$$
 \begin{pmatrix}2\mathcal H&(\nabla_s\mathcal H)^T\\
 \nabla_s\mathcal H&2\mathcal H I+\nabla_s^2\mathcal H\end{pmatrix} . \tag{41}
$$
This follows by differentiating $|z|(2\mathcal H u+\nabla_s\mathcal H)$. On relative segments of size $d^{-10}$ about start tests the absolute potential and the upper curvature of the negative expression are bounded by $G_b$ equal to a constant times the integrand of (38). Indeed the quadratic is exact, higher teacher terms have $J_4''(v)=O(v^2)$ at small coordinates and the projected ambient Hessian of $-V$ is nonpositive. Bound the other terms by (9) including the projection correction. Thus segment integration bounds the contribution of the fixed field to the derivative of half the squared distance by $G_b J_{\rm row}^2$.

For a fixed deterministic restriction and time the sampled output is an average of independent Hilbert space variables bounded by $d^C$, zero on exclusions. Its expected norm error is at most $d^C/\sqrt m$ by variance. Changing one label costs $2d^C/m$, so bounded differences at tolerance $e^{-D/4}/2$ gives failure at most $\exp(-c e^{D/2}/d^C)$ for large $P$. Polynomial speeds and a mesh $e^{-D}$ give error $\le e^{-D/4}$ throughout.

Stop background Frobenius error $J_b$ and individual errors relative to test lengths, including omitted tests, at $d^{-10}$. Total sample mass is $O(U)$ with $U=S_0+k$ by the ratio and norm tests and mass bounds. Omitted actual mass is at most $d^C e^{-.7\eta_o D}$. Put $\varepsilon_b=d^C e^{-.7\eta_o D}+e^{-D/4}$. Let $Y$ be the actual output minus the reference output and $T_b$ the output differential at the actual background rows applied to the actual minus comparison row vector. The contribution from changing fields in the half derivative of $J_b^2$ is $-\langle Y,T_b\rangle$ by the gradient equation. By (40) this contributes at most $-N^2+CN(U^{1/4}J_b^{3/2}+J_b^2+\varepsilon_b)$, where $N=\|T_b\|_2$ since $Y-T_b$ consists of the remainder, omission and sampling errors. Completing the square gives
$$
 (J_b^2)'\le C(G_b+\sqrt U J_b+J_b^2)J_b^2+C\varepsilon_b^2 . \tag{42}
$$
For each relative distance $h$ the fixed field bound and the log speed of the comparison length give
$h'\le C G_b h+C(1+h)(\sqrt U J_b+\varepsilon_b)$
by the derivative size bound, including on omitted tests. The nonlinear coefficient in (42) integrates to $o(1)$. Integrating first the square and then the individual bounds gives $d^C\varepsilon_b$ by (38). All powers of $d$ here are independent of large $P$, so both stops improve and the asserted precision follows. $\square$

## 5. Comparison during learning

Reset time to zero at $t_b$. For positive constants $c_0,\eta,\alpha$ put
$$
 S_1=\lfloor H^{3/2}\rfloor,\quad s_c=\eta S_1,\quad A_c=\alpha s_c,\quad H_*=c_0 S_1 H^2 . \tag{43}
$$
Restrict the deterministic background and its sampled part further to scores $<s_c$ on teachers. Make grid cuts from zero at spacing $k^{-6}$ with $\widetilde b_i=k^{-6}\lfloor k^6 b_i\rfloor$ computed before each cut, retaining $\sum \widetilde b_i q_i^2\ge .8\sum\widetilde b_i$. All discarded samples, including the initial exclusions, are called tail rows. The actual rows always follow the unmodified flow. Assign a tail row once at first chord distance $\le e^{-A_c}$ from a signed teacher, adding its actual squared radius on that line to the reference and continuing to use its actual radius. The learning interval ends at the last hit. At simultaneous events take all assignments before the cut and omit the cut if learning ends. Write $U_j=u_j^2$ on any unit test. A cap on $i$ means $U_i=u_i^2\ge1-\gamma$, with fixed $\gamma>0$ sufficiently small below. Use first entries while waiting.

Write $n(t)=\inf_{[0,t]}B$. Let $M_u$ be unassigned tail mass. At every assignment count the incoming mass once towards cumulative assignment mass. For a nonempty pole $f_i^p$ is the mass-weighted correction to the half log squared-radius rate in (8), determined by the actual flow. For an empty pole use $-2V(e_i)$.

Until the last hit test
$$
 t\le k^2,\qquad \lambda\le L_0/S_1,\qquad B\ge H_*,\qquad
 F=K s_c/n(t),\qquad \int F\le1/2 .                     \tag{44}
$$
Here $L_0$ is sufficiently large depending on (10), (25). Bound by $F$ the individual background $R_i$ of (7) and all the errors in (8). Both $M_u$ and cumulative assignment mass must be $\le e^{-10A_c}$. Test the joint Frobenius error $J_0$ of sampled background and assigned rows at $e^{-3A_c}$, individual background errors relative to comparison radii at $e^{-A_c}$, assigned chords at $e^{-A_c/2}$ and field discrepancy $\mathcal E$ in supremum norm of the differences of actual and reference potentials and their spherical gradients at $e^{-2A_c}$. Assigned comparison rows are the signed axes with actual radii. Allow grid deletion losses in mass and cumulative absolute log per coordinate up to $k^{-1000}e^{-20A_c}$. Apply the initial score restriction before initializing (8) at reset. Start the grid loss counters with the first grid cut at time zero.

**Lemma 7 (background and distances).** On every prefix satisfying these tests, the lower bound on $B$, the error envelope and its integral, deletion bounds, distance bounds and field bound improve strictly, with probability $1-o(1)$ simultaneously. On retained labels and for the indicated field quantities one has
$$
 \begin{gathered}
 z_i^2\asymp b_i q_i^2,\quad r\gtrsim B,\quad r\lesssim k,\quad
 L_q:=\sum b_i q_i^2\ge .79 B \quad\text{on retained labels},\\
 |V_i/u_i|+|V|+|u\cdot\nabla V|+|f_i|+|f_o|+|f_i^p|\lesssim1/B,
 \end{gathered} \tag{45}
$$
Here $z$ is unscaled, $r=|z|^2$, $b_j=c_o$ off span in coordinate estimates and the field estimates hold for arbitrary unit tests. Define $L_q$ by the same teacher sum on all samples.

**Proof.** The reset score restriction costs $O(k e^{-.8s_c})$ in mass, $O(e^{-.8s_c})$ in relative moments by Gaussian integration and the coarse bounds in (33). Thus Lemma 3 starts with its required small errors. Under (44), $\sup F=O(K\eta/H^2)$ for fixed $c_0$. Lemmas 3 to 5 give $B\ge4H_*$ by (29) for sufficiently small $c_0$ given $L_0$, automatically for $B>k^{1/4}$. Since $B\lesssim n$, $\int F\le CK\eta L_0$.

Subtracting half the moment log equations from (7) gives the coordinate comparison in (45) by (33) and the integral and log jump bounds.

At each grid time the probability under the unrestricted Gaussian of failing the cut for any fixed realized weights is bounded, for small fixed $a>0$, by
$$
 \exp(.8a\textstyle\sum\widetilde b_i)\prod(1+2a\widetilde b_i)^{-1/2}
 \le e^{-cH_*} \tag{46}
$$
since $b_i\le C$ and $\sum\widetilde b_i\ge H_*/2$. This bounds the deletion integral over the original labels for every vector of weights. The incoming coordinate comparison and Cauchy-Schwarz bound each relative loss by $Ce^{-cH_*/2}$. Even multiplied by $Ck(1+k^8)$ this is $o(k^{-1000}e^{-20A_c})$. This argument applies first at zero directly with (33). Between cuts the bounded moment speeds, rounding, teacher square sum $\le2k$ and negligible jumps change the lower test by $O(k^{-5})$. Hence $L_q\ge .79B$. The norm cuts give $cB\le r\le Ck$ and $Q_b\le C s_c/B$ since $Dc_o=o(1)$.

In (9) the tail is $Ck e^{-cH^2}$ and mixed moments are $O(b_i b_j/B)$ by integrating $z_i^2 z_j^2/r$. In squared coordinate averages the teacher fourth sum costs $C\sum b_i^2/B^2\le C/B$ by sixth moments, and the own $G$ term costs $C b_i/B$. The pole correction is $-2V(e_i)+O(k^C e^{-A_c/2})$ by the chord and field bounds. These prove (45) and the individual $Cs_c/B$ bound in (7). Take $K$ large and then $\eta$ small.

**Curvature.** On relative segments of size $k^{-10}$ about diffuse comparisons the upper row curvature is bounded by
$$
 G_0=C(|l|+\max(d_i)_-+\max(Z_i)_++F),\qquad \int G_0\lesssim1+H. \tag{47}
$$
Indeed the quadratic costs only $C(|l|+\max(d_i)_-)$ in an upper bound. In (41) the higher teacher terms cost $C Q_b$ and the remaining terms from $-V$ cost $C/B$ after dropping its nonpositive projected Hessian, as at the start. Integrability follows from (23), (44).

For assigned rows write $e$ for the signed axis. In the half derivative of $r|u-e|^2$ up to errors of $O(F+k e^{-A_c/2})$, the radial and angular contributions per squared distance in the reference field are bounded above respectively by
$$
 l-Z_i,\qquad d_i+\max_j(d_j)_--b_0(a_i-p_i). \tag{48}
$$
The first is $-2\mathcal H(e)$ up to these errors. For the second, the angular equation multiplies each coordinate by
$$
 B_j^{\rm ang}-\sum_{\rm all} U_h B_h^{\rm ang},\qquad
 B_j^{\rm ang}=-d_j+(a_j-p_j)G(u_j)-V_j/u_j, \tag{49}
$$
where $d_j=c_o$ and the teacher term is absent off span. Differentiating $1-u\cdot e$ gives the transverse weighted advantage over the axis times $(u\cdot e)(1+u\cdot e)/2$ per squared chord. Use $G(u_i)=b_0+O(|u-e|)$ and (45). The angular coefficient and the sum of both coefficients are bounded above by (47) with the small chord error since
$d_i-b_0(a_i-p_i)=Z_i+(\delta-b_0)(a_i-p_i)$,
$\delta<b_0$ and $g(p_i-a_i)_+\le (Z_i)_+$.

**Uniform sampling.** Consider deterministic histories with the fixed start, a given list of rounded cuts and prescribed nonnegative pole paths. Use common deterministic bounds on the prefix for all such histories, including polynomial upper and lower lengths on every surviving label, polynomial pole variation and integrated upper curvature $O(1+H)$ on the indicated relative segments. Allow a final interval without cuts having the same bounds and global upper curvature of the same integral order. Fix common bounds large enough for Section 10 below, which establishes them for the autonomous reference independently of sampling. The variation during learning is polynomial since $|p_i'|\lesssim p_i$ and injections have bounded sum.

On the same list the distance $J_F$ in label $L^2$ between two backgrounds satisfies
$$
 (J_F^2)'/2\le G_0 J_F^2+C(\sqrt k J_F^3+J_F^4)
                 +C\sqrt k J_F\sum|\Delta p_i| . \tag{50}
$$
Use the curvature of the first history, with its global bound on the final interval. Indeed the background difference gives the same negative square as (42) with (40), and the pole difference contributes the last term by the derivative bound. Common cuts decrease the square. Up to $k^{-110}$ aggregate and individual relative stops, $k^{100}(\sqrt k k^{-110}+k^{-220})=o(1)$. Divide by the norm, regularizing it by $\sqrt{J_F^2+\epsilon^2}$ and taking $\epsilon\downarrow0$. Integration bounds $J_F$ by $k^C\int\sum|\Delta p_i|$. Each absolute row distance satisfies the individual inequality with curvature coefficient and forcing $k^C(J_F+\sum|\Delta p_i|)$ by the derivative bound. Integrate and use polynomial lower lengths to get the same polynomial estimate for relative distances. Thus for exponentially close forcings in integrated norm the stops improve, and both continuum and individual outputs differ by at most a polynomial times that norm.

There are at most $1+k^8$ rounded vectors, each with log count $O(k\log k)$. Include the last cut index and endpoint side so that no unmatched deletion is crossed. Record pole values on time cells of length $h_F=e^{-.3D}$, rounding values and endpoints at this precision. On full cells total variation times spacing plus $O(kt h_F)$ bounds the integrated path difference for matching records. Partial cells and unmatched time at the endpoint cost $k^C h_F$ by bounded forces and polynomial speeds. Thus a deterministic representative from each occupied class suffices with interpolation error $k^C h_F$. The log count is at most $O(k^9\log k)+k^C e^{.3D}$. For a fixed representative the sampled background output, zero on exclusions, has expected norm error at most $k^C/\sqrt m$ and changing one label costs $k^C/m$. Bounded differences at $e^{-D/5}/4$ gives negative log failure at least $e^{.6D}/k^C$. This beats the log count and $k^C h_F=o(e^{-D/5})$. Hence the sampled background output differs from its integral by at most $e^{-D/5}$ also on paths selected by the sample.

**Actual distance.** The mean of the sampled output bounds sampled mass, giving total compared mass $O(k)$ and
$\mathcal E\lesssim\sqrt{k}J_0+M_u+e^{-D/5}$
by the derivative bound and bounded feature value and spherical derivative in $L^2$. Add to the diffuse output differential the assigned terms $rD\psi_u[(I-uu^T)(u-e)]$. These pair with minus the output discrepancy in the half derivative of the angular distance square. By (40) the total remainder is $C(k^{1/4}J_0^{3/2}+J_0^2)$ since removing the radial part costs $O(r|u-e|^2)$ per assigned row. Complete the negative square as in (42), adding $C\mathcal E J_0^2$ for the radial discrepancy. Thus
$$
 (J_0^2)'\le C(G_0+k e^{-A_c/2})J_0^2+
 C(e^{-2D/5}+M_u^2+\sqrt k J_0^3+J_0^4). \tag{51}
$$
Assignments add at most $e^{-2A_c}$ times injected mass to the square, at most $e^{-12A_c}$ in total, and cuts decrease it. Integration from Lemma 6 gives $J_0\le k^C e^{-6A_c}$ and $\mathcal E\le e^{-5A_c}$. For individual background rows integrate the absolute distance inequality in unscaled coordinates with forcing $k^C\mathcal E$ and use polynomial lower lengths. For assigned chords integrate the angular bound alone from $e^{-A_c}$ with forcing $C\mathcal E$. All distance tests improve since $A_c/H\to\infty$. $\square$

## 6. Directions and deadlines

All results through Section 9 concern prefixes with the comparison tests in force. We take the actual directions and masses on every sample, including retained and assigned rows.

**Lemma 8 (persistence in a cap).** For fixed sufficiently small $\gamma>0$, entry on a waiting line implies assignment within $C(1+A_c)$ unless hit or truncation intervenes. From first entry to any waiting endpoint the log mass gain is $4\beta a_i$ times duration up to $O(1+H)$.

**Proof.** By (49), while $U_i\ge1-\gamma_0$ and $i$ waits, the advantage over every transverse direction is at least
$$
 .9(1-\gamma_0)/6-R b_0\gamma_0-(d_i)_+-\max_j(d_j)_--C/B . \tag{52}
$$
Take $\gamma_0$ so the first two terms give $>.12$. On any waiting interval of length $a$ the integral of the negative costs is $\le .04a+C$. This follows from (19) with a sufficiently small fixed level, $\int_{\rm waiting}(d_i)_+\le C$ and (45). For the transverse norm divided by axial modulus the common projection cancels. Its upper derivative is at most minus the advantage times the ratio plus $C\mathcal E$ inside the larger cap. Hence the ratio, starting at time $v$, is bounded up to exit by
$$
 C e^{-.08(t-v)}\sqrt{(1-U_i(v))/U_i(v)}+C e^{-2A_c}, \tag{53}
$$
using variation of constants with angular forcing $O(\mathcal E)$. Choose $\gamma$ so entry to $1-\gamma$ keeps the row in $1-\gamma_0$ until hit. Its angular distance has bounded integral there and assignment occurs within $C(A_c+1)$ unless hit intervenes. Indeed a retained sampled row is diffuse by (45) and the distance bound, and a row assigned elsewhere cannot enter by the chord bound. By (7), (10), (24), (45) the log mass gain from cap to any waiting endpoint or hit is $4\beta a_i$ times duration up to $O(1+H)$, including time after assignment. Indeed on the axis the rate is $2(l-d_i+\delta(a_i-p_i)-2V(e_i))$, and the change off axis is bounded by $C(1-U_i)+C/B+O(\mathcal E)$. The integrated error is bounded as asserted by (10), (23), (24), (44) and the ratio estimate. $\square$

**Lemma 9 (lifting the directions).** Write $Z(0)=|z^*|$, $\lambda_i=b_i$ on teachers and $\lambda_j=n_o(t)/n_o(0)$ on the complementary block. Define
$$
 Z'/Z=l+\sum_{\rm all} U_j B_j^{\rm ang},\qquad
 y_j=Z u_j/\sqrt{\lambda_j},\qquad Z^2=\sum_{\rm all}\lambda_j y_j^2 , \tag{54}
$$
keeping $Z$ continuous at jumps. Let $Z_o^2$ be the complementary contribution and $Z_{-i}^2=Z^2-b_i y_i^2$ for a teacher. Up to the first $|y|\ge k^{L_{\rm cut}}$, for a sufficiently large fixed exponent, we have
$$
 y_i'=[(a_i-p_i)G(u_i)-V_i/u_i-f_i]y_i+\zeta_i,\qquad |\zeta|\le k^C\mathcal E|y|,       \tag{55}
$$
with no teacher term and $f_o$ off span. Moreover
$$
 |y_i|\ge c|q_i|-e^{-A_c}\quad(i\le k),\qquad
 Z^2\gtrsim L_q,\qquad Z_o^2\le Ckn_o+e^{-A_c}=o(B). \tag{56}
$$
After cutoff every teacher with $|y_i|\le k^{21}$ at cutoff has $U_i\le k^{-20}$ thereafter, and the same holds for the whole complementary block with its norm.

**Proof.** Substitution of (49) cancels the projected mean. The tangent discrepancy is multiplied by $Z/\sqrt{\lambda_j}$, giving (55) since the factors $\lambda_j$ and inverses cost powers of $k$ by (23). At cuts multiply each $y_j$ by the square root of the incoming to outgoing moment ratio. The total log cost is negligible. By Lemma 6 the initial teacher moduli equal $|q_i|(1+O(\varepsilon_s))$ up to exponentially small additive error, and the initial complementary norm squared is $O(kn_o(0))$. By (45) and the bound on $(p_i-a_i)_+$, the diagonal rates are bounded below by $-C(1/B+\max_i(Z_i)_+)$, of bounded integral, and above on the complement by $C/B$. Before cutoff the forcing is at most $k^{C+L_{\rm cut}}\mathcal E$. Integrating the modulus inequalities gives (56), using the teacher norm cut and polynomial lower moments to absorb the additive errors in the sum.

After cutoff divide by $|y|$. For $h=|y_i|/|y|$ or the analogous block ratio, the corresponding direction square is $\le k^{C_1}h^2$, with $C_1$ independent of $L_{\rm cut}$. The normalized equation subtracts the mean diagonal rate and the normalized radial forcing. Thus
$$
 h'\le C(1/B+\max_i(Z_i)_+)h+k^{C_2}h^3+k^{C_2}\mathcal E \tag{57}
$$
in upper derivative, with negligible cumulative multiplicative jumps. Take $L_{\rm cut}$ so large that $k^{C_2+2}(k^{21-L_{\rm cut}}+e^{-A_c})^2=o(1)$ and $k^{C_1}(k^{21-L_{\rm cut}}+e^{-A_c})^2=o(k^{-20})$. Testing at a large constant times $k^{21-L_{\rm cut}}+e^{-A_c}$ and integrating proves the assertion. This applies also at a jump across cutoff.

Here are more precise consequences before cutoff. On a teacher excursion $|y_i|\le2|q_i|$ apply (55) from reset or the last equality. The negative teacher term integrates to at most $C\sup_{s\le t}q_i^2/L_q(s)$ by (56) and $\int\max(p_i-a_i)_+\lesssim1$. Thus the relative lower loss against $|q_i|$ is at most the initial relative loss plus $C(\lambda+\sup_{s\le t}q_i^2/L_q(s))$, allowing a further absolute error $e^{-A_c}$. For an upper bound put $h=|y_i|+e^{-A_c}$. Then
$h'\le (C/B+k^{-110})h+Ch^3/L_q$.
After removal of the linear factor and log jumps integrate the inverse square. The resulting lower bound for $h(t)^{-2}$ is $e^{-O(\lambda)-o(k^{-100})}(h(0)^{-2}-C\int_0^t ds/L_q(s))$. This gives $|y_i|\le C(|q_i|+e^{-.9A_c})$ if $s_i\int dt/L_q$ is sufficiently small, and upper growth of order $\lambda+s_i\int dt/L_q$ relative to the initial modulus, with the same additive allowance. Indeed $L_q\ge k^{-C}$, so terms from the additive allowance are negligible to any fixed polynomial order. A transverse raw sum with polynomial lower bound can replace $L_q$ in these arguments.

For teacher moduli bounded below by a fixed positive constant, (55) gives before cutoff
$$
 (3/y_i^2)'=-\alpha_i(6G(u_i)/U_i)/Z^2+O(1/B)(3/y_i^2)+O(k^{-100}),\quad
 (\log|y_i|)'\ge .9 U_i/6-C/B-O(k^{-100})\quad\text{while waiting}. \tag{58}
$$
For the actual mass $r$, subtract the log derivative of $Z$ from $-2\mathcal H(u)$ to obtain
$$
 (\log(\sqrt r/Z))'=C(u)+O(\mathcal E),\qquad
 |C(u)|\lesssim\sum_{i\le k} U_i^2+1/B. \tag{59}
$$
By dropping favourable terms in $-4\mathcal H$ and integrating $2l_++2\max(d_i)_-$ and the discrepancy, the log gain on any interval, also after cutoff, is at most
$$
 C(1+H)+4\int\sum_i(a_i-p_i)_+J_4(u_i).                              \tag{60}
$$
$\square$

Fix small positive $\delta_0,\delta_1,\varepsilon$ with $\delta_1<.1$, $\varepsilon<.05$, and large $R_{\rm test}$. Write $\mathcal J_q=\{i:s_i\ge s_c\}$, $N_q=\sum_{\mathcal J_q}\lfloor s_i\rfloor$. A row is bad at integer level $\lceil s_c/2\rceil\le v\le\lfloor D/5\rfloor$ if $|L_q/B-1|>\varepsilon$ somewhere with $B\ge R_{\rm test}v$. Call rows bad at the highest level exceptional. For other tail rows put
$$
 w=\max(\lceil s_c/2\rceil,N_q,1+\text{largest bad level}), \tag{61}
$$
using zero for a missing level. These rows are regular while $B\ge R_{\rm test}w$. Include among tail rows for counting purposes those failing a proposed cut at the incoming vector.

**Lemma 10 (counts).** With probability $1-o(1)$ simultaneously on all such prefixes, the scores indexed by $\mathcal J_q$ on each sample sum to at most $(1+\delta_0)D$. There are at most $k^{20}$ exceptional rows and at most $m e^{-(1-2\delta_0)w}$ nonexceptional tail rows of level $w$. For every teacher column $i$ and integer $s_c\le j\le(1-\delta_1)D$ at least $m\exp(-j-O(H))$ samples have $s_i\in[j,j+1]$, all other scores $\le10H$ and $|\sum_{h\ne i}b_h q_h^2-B|\le\varepsilon B$ throughout.

**Proof.** The score density is $e^{-s}/\sqrt{\pi s}$. For any small fixed $\delta_*>0$,
$\mathbb E e^{(1-\delta_*/3)N_q}\le(1+C_{\delta_*}e^{-\delta_*s_c/3})^k\le2$.
Markov's inequality and summation over integer $v\ge\lceil s_c/2\rceil$ bound counts with $N_q\ge v$ by $m e^{-(1-\delta_*)v}$ with high probability. Use $\delta_*$ sufficiently small compared with $\delta_0$ and restore at most $N_q/(s_c-1)$ floors to get the score sum bound.

Mesh weights in $[0,C]^k$ at spacing $k^{-6}$. For any vector of sum $\ge R_{\rm test}v/2$ the half-tolerance failure probability is $\le2e^{-c_\varepsilon R_{\rm test}v/2}$ by the weighted square exponential moment. With $j'=\lceil m e^{-6v}\rceil+k^3$ the binomial upper bound $(em\,{\rm Prob}({\rm fail})/j')^{j'}$ beats the $O(k\log k)$ log mesh count and level union for large $R_{\rm test}$. Now use a time mesh of spacing $k^{-6}$ on any path. Rounding and interpolation errors are negligible by bounded speeds, negligible jumps and $\sum q_i^2\le2k$ on teachers. Hence at most $C(1+k^8)j'$ rows are bad at level $v$. At $\lfloor D/5\rfloor$ this is below $k^{20}$. For $w$ up to this level use the estimate at $w-1$ and the score count, absorbing polynomial factors since $w\gg H$ and $w\le D/5$. Above it only the score count is needed. The artificial floor adds no uncontrolled rows. Every sampled initial exclusion has a large score on the norm event, and a deletion without one fails the rounded test at $B\ge H_*$, implying badness even at $\lceil s_c\rceil$. In particular every score on a nonexceptional tail row is at most $w+1$.

For each column and bin the candidate mean before the weighted test is $\gtrsim m e^{-j}/\sqrt D$ by independence and the transverse score cut. Binomial lower tails give this order simultaneously. For a fixed mesh vector of sum $\ge H_*/2$, omitting the designated coordinate changes the mean by $O(1)$. Joint probability of bin membership and transverse failure at half tolerance is $\lesssim e^{-j-cH_*}$. Use $\lceil m e^{-j-c'H_*}\rceil+k^3$ with $0<c'<c$ in the same binomial upper bound and mesh union. Even after the time mesh this is negligible relative to the candidate mean since $H_*\gg H$ and $D-j\ge\delta_1D$. $\square$

Write $C_i(t)=\int_0^t\alpha_i\,d\lambda$, $x=D^2\lambda$ and fix small $\epsilon_1>0$. Choose a small fixed square $\rho_1>0$ and $\varepsilon,\varepsilon_s$ sufficiently small in terms of $\epsilon_1$.

**Lemma 11 (deadlines).** For any bin in Lemma 10 and a line waiting through $t\ge v$,
$$
 C_i(v)>(1+\epsilon_1)3/(2j)\quad\Longrightarrow\quad
 4\beta a_i(t-v)\le j+C_R(H+1/\rho_1+A_c+1),                        \tag{62}
$$

**Proof.** On the preceding bin rows the transverse contribution to $Z^2$ is within any prescribed small fraction of $B$ by Lemma 9 with the transverse raw sum alone, taking $\varepsilon,\varepsilon_s$ small and using $H\lambda=o(1)$ and $H/H_*=o(1)$. The initial direction square is $O(D/k)=o(1)$. Up to $U_i=\rho_1$, $Z^2\le Z_{-i}^2/(1-\rho_1)$, so (33), (58) and $6G/U_i\ge1$ force that square by $v$ for small $\rho_1$. Indeed the initial reciprocal is at most $(1+O(\varepsilon_s))3/(2j)$ up to negligible error, while the decrement with the linear integrating factor removed is at least $(1-O(\rho_1+\varepsilon+\varepsilon_s)-o(1))C_i(v)$ since $\lambda=o(1)$.

Write $B_{\rm entry}$ for $B$ at the crossing. There $y_i^2=\rho_1 Z^2/b_i\gtrsim\rho_1 B_{\rm entry}$ by (10) and the transverse bound. Before cap $Z^2\le Z_{-i}^2/\gamma\lesssim B_{\rm entry}$ by forward comparison. The remaining inverse square is $O(1/(\rho_1 B_{\rm entry}))$ and its leading decrement rate is $\gtrsim 1/B_{\rm entry}$, so (25), (58) force cap in $O_R(1/\rho_1)$ time. No cutoff or transverse assignment can intervene since before cap the transverse teacher squares are $O(H/B)$, the block is small, and the waiting floor bounds $y_i^2\le C Z^2$, excluding cutoff.

Up to cap $\int U_i\lesssim1+H$ by (58) and the polynomial endpoint modulus, and the transverse fourth sum integrates to $O(H\lambda)$ by its maximum square. Equation (59) gives cap mass $\ge k^{-C}/m$ since $r(0)/Z(0)^2\asymp1/m$ and $Z^2\gtrsim B$ at cap. If assignment time is available for all these rows, Lemma 8 gives $C\ge p_i(t)\ge\exp(-j+4\beta a_i(t-v)-O_R(H+1/\rho_1+1))$ by summing their masses. Otherwise charge travel and assignment time directly. This proves (62).

On a line waiting at the tested endpoint or just incoming there, $C_i\ge c\lambda$ by (25). Thus use $j=S_1$ at $\lambda=L_0/(2S_1)$ for large $L_0$. This leaves $O(S_1)$ time at cost $O(S_1/H_*)=o(1/S_1)$, excluding both time limits in (44) since $B\le Ck$ gives $\lambda(k^2)\gtrsim k$ if that time is reached.

From the first time $B\le R_{\rm test}w$ the remaining duration is $O_{R,R_{\rm test}}(\sqrt w)$ by taking $j=\lceil\sqrt w\rceil$, since then $w\gtrsim H_*\gg S_1^2$ and $B\lesssim R_{\rm test}w$ forward. Thus the required clock increment costs $O_{R,R_{\rm test}}(w/\sqrt w)$ time and (62) bounds the rest.

Fix a small scalar $b>0$ for the mass threshold in the absolute value problem. Truncate the tested history at the first time $B\le bD^2$ or its endpoint, whichever is earlier, calling this time $T$. Then
$$
 B\gtrsim bD^2,\qquad x\le C_b' D\quad\text{through }T .                \tag{63}
$$
Indeed at $\lambda=C/D$ take $j=\lfloor .8D\rfloor$ in (62) for sufficiently large $C$ to leave $O(D)$ time, at clock cost $O_b(1/D)$ before the small crossing. The crossing jump is negligible. At an actual small crossing use $j=\lceil\sqrt b D\rceil$ and forward comparison to leave at most $C_R\sqrt b D+O_R(H+1/\rho_1+A_c+1)$ time, with leading constant independent of $b$. Indeed the increment needed in $C_i$ is $O(1/(\sqrt b D))$ at rate at least $c/(bD^2)$, followed by (62). $\square$

## 7. Projections and passages

Set $\Delta=D^{.999}$ and $T'=\max(0,T-10\Delta)$. The estimate needed on every sample is
$$
 L_q\gtrsim_b D^2,\qquad
 \int_0^v dt/L_q\le\lambda(v)+o_b(1/D)\qquad (v\le T').              \tag{64}
$$
We first prove passage estimates on a large subset of samples, then use a translated waiting set to prove (64). In Sections 7 and 8 constants in vanishing errors may depend on fixed $P$.

**Lemma 12 (Gaussian projections).** Let $a=\lceil D^{1.99}\rceil$. With probability $1-o(1)$, for any $a$ selected rows and any common nonnegative coefficients $b_i\le C$ of sum $B>0$,
$$
 \frac1a\sum_{\rm selected}|L_q/B-1|
 \lesssim \sqrt{D/B}+D/B+\sqrt{\log D/a}+\log D/a+D^{-28}.        \tag{65}
$$
On each history through $T$, outside $O(a\log D)$ rows,
$$
 L_q\asymp B,\qquad
 \int_0^{x(t)} |L_q/B-1|\,dx
 \lesssim_b D\sqrt{D/n(t)}+D^{.006}\quad(0\le t\le T).             \tag{66}
$$

**Proof.** Write $M_i=\max_{\rm rows}s_i$ and call the maximizing row the winner of column $i$. The score density and row independence give $M_i=D+O(\log D)$ simultaneously. Indeed the upper tail costs $O(km e^{-D-C\log D})$, and the lower failure per column is at most $\exp(-cD^{C-1/2})$ by using one bin. A winner index depends only on its column, so all winners have transverse scores $O(\log D)$ by a union over $k(k-1)$ tests. For any fixed $c>0$ used below, specify all scores $\ge cD$ by location and integer bin. On the score sum event there are $O_c(1)$ such scores per row, hence polynomially many specifications. For each possible pattern of that bounded size with bin indices at most $2D$, let $I_c$ be its set of specified columns. The unconditional mean count is $\le\exp(D-\sum_{i\in I_c}\lfloor s_i\rfloor+O_c(1))$. Markov's inequality and a union give counts at most
$$
 \exp(D-\textstyle\sum_{i\in I_c}\lfloor s_i\rfloor+O_c(D^{.1})). \tag{67}
$$

Reveal only the locations and values of scores above $.95D$ and absence elsewhere, calling the revealed entries marks. All maxima are then known on the stated event, and the probability of two marks in one row is at most $Cmk^2e^{-1.9D}$ over the whole array. Conditional on the revelation alone, unmarked squares are independent truncated normal squares. Their means differ from one by an exponentially small amount and their centred log moments are at most $C\tau^2$ for $|\tau|\le c'$ by the bounded exponential second moment near zero. We impose the other events by intersection afterwards.

For a rectangle of $a$ rows and $z$ columns with arbitrary row signs the signed centred sum omitting marks is bounded simultaneously by
$$
 C(\sqrt{azT_0}+T_0),\qquad T_0=C'(aD+z\log D). \tag{68}
$$
Indeed exponential Markov with parameter a small constant times $\min(1,\sqrt{T_0/(az)})$ pays for row choices and signs of log count $\le a(D+\log 2)$, column choices of log count $\le z\log(ek)$ and the sizes. Choose the signs of the weighted row errors and integrate the rectangle bounds over layers $\{i:b_i\ge u\}$, $0\le u\le C$. The integrals of their sizes and square roots are $B$ and at most $\sqrt{CB}$. Divide by $aB$ and restore at most one mark costing $O(D/B)$ per row. This gives (65) with the mean shift absorbed by $D^{-28}$.

Since $B(t)\asymp n(t)$, split at successive halvings of $n$ through $T$, including the endpoint. There are $O(\log D)$ blocks by (63). At both ends of each block discard the worst $a$ rows in (65), whose average error tends to zero. On all remaining rows use forward comparison of each moment from the earlier end for an upper bound and towards the later end for a lower bound. At each block end also discard the worst $a$ prefix integrals in (66). Apply (65) to that same selection at every earlier time and integrate over $x\le C_b'D$. The column cost contributes $O_b(D^{.005}\sqrt{\log D})=O_b(D^{.006})$. The other terms fit $O_b(D\sqrt{D/n})$. Nonnegativity extends the bound to interior times since $n$ stays within a constant factor on each block. Include both sides at jumps. $\square$

Call the remaining rows good. Exclude from the waiting set comparison the winner columns of discarded rows and the actual assignment destinations of discarded rows on the prefix. This costs $O(a\log D)$ columns since a row can win at most one column and be assigned once. The exclusions may depend on the full sample.

Define
$$
 Q_i(x)=a_i^2 x+\Lambda_i,\qquad \xi_i=3D^2/(2M_i),\qquad
 E(n)=D\sqrt{D/n}+D^{.006}+D^2(1+H)/n . \tag{69}
$$
Through $T$, for a good row call the first pre-hit occurrence of $U_i\ge D^{-.1}$ or $|y_i|\ge k$ an activation, using the modulus before cutoff, testing both at jumps. Entries still waiting and unactivated at cutoff stay negligible by Lemma 9.

**Lemma 13 (passages).** Activation requires $s_i\ge cD$ for a sufficiently small fixed $c=c(b)>0$. At activation time $z$,
$$
 Q_i(x(z))\ge 3D^2/(2s_i)-O_b(E(n(z))+D^{2.1}/n(z)+D^2/k^2).                    \tag{70}
$$
On good winners and good bin rows with designated score $s_i\ge cD$ and transverse scores $O(\log^2D)$, until cap or hit,
$$
 3D^2/y_i^2=3D^2/(2s_i)-Q_i(x)+O_b(E(n)).                         \tag{71}
$$

**Proof.** By (63), (66), $\int dt/L_q=O_b(1/D)$ on good rows. For $s_i<cD$ take $c$ small in the cubic bound of Lemma 9. Then $|y_i|\le C(|q_i|+e^{-.9A_c})$ and $U_i=O_b(1/D)$ before cutoff, excluding activation. We can decrease $c$ further. For $s_i\ge cD$ the modulus is bounded below by $c'\sqrt D$ before cutoff by (56).

Up to activation the leading decrement of $3D^2/y_i^2$ from (58) is $\alpha_i(6G(u_i)/U_i)(B/Z^2)\,dx$. Its integral has magnitude at most
$$
 a_i^2 x+O_b(E(n)). \tag{72}
$$
Indeed the lower excursions, using the refined starting bound $O((1+q_i^2)D/k)$ from the proof of (33), give
$$
 Z^2\ge L_q-C(b)\left[\frac Dk\sum b_j(q_j^2+q_j^4)
          +\lambda L_q+\frac{1}{n(t)}\sum b_j q_j^4\right]-k^{-100} \tag{73}
$$
at time $t$ before cutoff. For each teacher coordinate integrate (55) from reset or last equality with $2|q_j|$, using $L_q\gtrsim n(t)$ throughout the past, $G\le b_0 U$ and $\int\max(p_j-a_j)_+\lesssim1$. Negative lower bounds are harmless, and the negligible additive error follows by variation of constants on lower excursions (or the lower linear inequality there).

For the fourth sum a sharper weighted bound than the global one is useful. On every sample, for any bounded nonnegative weights of sum $B\gtrsim_b D^2$,
$$
 \sum b_j q_j^4\lesssim B(1+\log^2(e+Ck/B))+D^2 \tag{74}
$$
by the ordered square estimate in Lemma 6. Fill the largest $\lceil B/C\rceil$ positions at the maximum allowed weight $C$, allowing one extra, and sum the squared order bounds from Lemma 6, using $\sum_{j\le h}\log^2(ek/j)\lesssim h(1+\log^2(ek/h))$ by integral comparison. Thus the relative lower loss is $O_b((1+\log^2 D)/D)$, with the $\lambda$ term included. This costs $O_b(1+\log^2D)$ in $dx$, absorbed by $D^{.006}$. Replace $B/L_q$ by one using (66) and comparability.

The series correction costs $O_b(D^2(1+H)/n)$ since (58) gives $\int U_i\lesssim1+H$ up to activation on $s_i\ge cD$ (the modulus is bounded below by $c'\sqrt D$ and above by a power of $k$). Replacing $\alpha_i$ costs the same by (25). The linear term costs $O_b(1)$ by (63) and the modulus lower bound. The error in (33) fits $E(n)$ since $k\ge D^2$ and $n\lesssim k$. Finally the terminal reciprocal is $O_b(D^{2.1}/n+D^2/k^2)$ by (63), (66) and $Z^2\gtrsim L_q$ or the modulus stop. Rescalings cost less than any fixed inverse power by the deletion estimate. This proves (70).

For (71), (55), (63), (66) give transverse teacher squares $y_j^2=q_j^2(1+O_b((1+\log^2D)/D))+O(k^{-100})$ by upper and lower integration, using the refined start. The complementary contribution divided by $B$ is $O_P(1/D)$ by (56) and Lemma 6 since $n_o\lesssim n_o(0) B_g^{1/\nu}$ and $B_g\le B/k$, $B_g\ge k^{-C}$. Removing the designated summand costs $O_b(D/B)$ in relative terms. Hence $Z_{-i}^2/B=L_q/B+O_{b,P}((1+\log^2D)/D)$, bounded above and below by constants. No transverse cap or cutoff can intervene before the designated cap, since $Z^2\le Z_{-i}^2/\gamma$ and $b_i\ge c'$ while waiting. The difference between $B/Z^2$ and $B/Z_{-i}^2$ costs $O_b(D^2(1+H)/n)$ since the difference is $U_i B/Z_{-i}^2$ and $\int U_i\lesssim1+H$ from (58), also through cap. The other errors are as in (70), proving (71). These rows have mass at cap $\ge k^{-C(b)}/m$ by (59) as in (62), since the transverse maximum square integrates to $O_b(\log^2 D/D)$.

The crucial time error is
$$
 \sup_{c_bD^2\le n\le Ck} \frac n{D^2} E(n)
 \lesssim_b D^{.995}+D^{.996}+1+H=o(\Delta).                       \tag{75}
$$
Indeed the first two terms after multiplication are $\sqrt{n/D}$ and $nD^{-1.994}$, and $n\lesssim k<D^{2.99}$. The extra terminal cost in (70) gives $O_b(D^{.1}+n/k^2)=o(\Delta)$ in time. After any activation on a good row the continuous threshold $Q_i=\xi_i$ has already passed or must pass within this time error if available through $T$ by (70), $s_i\le M_i$, monotonicity and $x'\gtrsim D^2/n(z)$ forward. Conversely, at continuous passage a still waiting uncapped good winner has remaining reciprocal $O_b(E(n))$ by (71). Until cap $Z^2\lesssim_b n$ using the scale at passage, so (58), (25) with integrating factor force cap within $O_b(n E(n)/D^2)$ unless hit or truncation intervenes. This argument uses only the history up to the test endpoint. $\square$

## 8. Short records and translation

Record $x$ rounded down at spacing $D^{-3}$ on a time grid from zero of step $D^{.998}$ through $T$, writing $x_w$ for a record. Freeze the record at $T$. Give each line the following proposed dates using available records only.

* The time of the first recorded $Q_i(x_w)\ge\xi_i$, plus $D/(4\beta a_i)$ in time.
* At any record $w$ with $r_i(w)=3D^2/(2Q_i(x_w))\le D-3D^{.96}$, the date $w+r_i(w)/(4\beta a_i)$, taking zero denominator as infinite.

Let $\mathcal P(t)$ consist of lines whose earliest date exceeds $t$, taking a missing date as infinity.

**Lemma 14 (prediction).** Off the common column exclusions,
$$
                   \mathcal P(t+\Delta)\subset U(t)\subset \mathcal P(t-\Delta)
                   \qquad(0\le t\le T).                              \tag{76}
$$

**Proof.** If the first type of date is already past by $\Delta$ at time $t\le T$, the unrounded passage occurred by its record. The good winner has capped by the record plus $o(\Delta)$ if still waiting by Lemma 13. Its mass at cap is at least $k^{-C}/m$. The assignment delay $O(A_c+1)$ and Lemma 8 would give $p_i(t)\ge\exp(4\beta a_i(\Delta-o(\Delta))-O(1+H))$ under continued waiting, a contradiction.

For the other dates take the bin $j=\lceil r_i(w)+D^{.96}\rceil$. By (63), (33) the relevant $r_i(w)\gtrsim_b D$. Choose $c$ smaller than this lower coefficient. For every integer bin from $\lceil cD\rceil$ through $D-D^{.96}$ there are at least $m\exp(-j-O(\log D))$ good rows per column with all transverse scores $O(\log^2 D)$. Indeed before discards this follows by independence in a row, normal tails and a binomial lower tail with exponential mean, then subtract polynomially many discards. Increasing the score by $D^{.96}$ lowers the reciprocal threshold by at least a constant times $D^{.96}$ since these scores are $O(D)$. By (71), since $E(n)=O_b(D^{.51})$, the bin rows have capped by $w$ if still waiting. Sum their cap gains as in (62). This forces hit by the proposed date plus $O_b(D^{.96}+H+A_c+1)$. Both arguments apply if the deadline with slack is available.

For the other inclusion consider a hit at $t$ on a nonexcluded column $i$, and its assigned contributors including incoming ones. Each is good and activates on $i$ by assignment, since otherwise it could not reach assignment square. Every competing score is $\le(1-c/2)D$ by the large score sum with $\delta_0<c/4$.

For each competing activation while its own line $j$ waits, apply (70) to the contributor and (71) to good rows on that line with bin $\lceil s_j+5D^{.96}\rceil$. This bin lies below $D-D^{.96}$ for large $d$. Its good rows have capped by that activation, since increasing the score decreases the threshold by $\gtrsim D^{.96}$. Thus the charge at rate $4\beta a_j$ from activation through that line's hit or the contributor endpoint, whichever is first, is at most $s_j+O_b(D^{.97})$ in log mass. Indeed once the assignment delay is available the count and Lemma 8 give $C\ge p_j\ge\exp(-\lceil s_j+5D^{.96}\rceil+4\beta a_j\,\text{duration}-O_b(1+H))$ at the waiting endpoint. A shorter duration is covered by $O(1+A_c)$. This uses no winner on the competing column, so also applies there after a column exclusion.

Entries below $cD$ stay bounded multiples plus negligible errors before cutoff and negligible afterwards by (55), (66). Their total fourth-order cost in (60) is $O_b(1)$ by $O_b(D/B)$ for the maximum square and (63). Each of the bounded number of larger entries costs $O_b(1+H)$ while waiting before activation by (58) and the cutoff bound, and after its hit by (25) and the absolute pole deficit integral proved above. A still waiting entry unactivated at cutoff remains negligible.

On the destination pay the full rate $4\beta a_i$ from activation $z$ through $t$, including after assignment. Group contributors by the score specifications in (67). Multiplying the initial mass bound $Ck/m$ by the count cancels the competing charges up to $O_b(D^{.97})$ in the logarithm, since only $O_c(1)$ floors are restored. More explicitly each group contributes at most
$$
 \exp\{-\lfloor s_i\rfloor+\max_{\rm group}4\beta a_i(t-z)+O_b(D^{.97})\}. \tag{77}
$$
The hit mass is at least $.1$, so by the polynomial group count some contributor satisfies $4\beta a_i(t-z)\ge s_i-O_b(D^{.97})$. In particular $t-z\gtrsim_b D$.

For $s_i\ge D-10D^{.96}$ the first recorded passage occurs by $z+o(\Delta)$ by (75), since rounding down costs at most $O(D^{-3} k/D^2)$ ordinary time plus two grid steps. Since $D-s_i\le10D^{.96}$ and $4\beta a_i(t-z)\ge s_i-O_b(D^{.97})$, the first date is at most $t+o(\Delta)$. Otherwise at the next record after $z$, (70) gives $r_i(w)\le s_i+O_b(D^{.51})\le D-3D^{.96}$, so the second date works. All records used here exist by the lower bound on $t-z$. Nesting extends the assertion to every later test time. At an incoming endpoint use the same bounds with slack or take limits from below. This proves (76). $\square$

**Lemma 15 (size of the prediction family).** Consider revelations with at least one mark per column, at most one per row and every marked score at most $2D$. Conditional only on such a revelation, all possible prediction sets at test times through $T+10\Delta$ belong to a family of log count $O_b(D^{.002}\log D+\log k)$. With probability $1-o(1)$ on every sample, for every such set $I$ and each of the two weight vectors $h=(1,\ldots,1)$ and $h=(a_1,\ldots,a_k)$,
$$
 \sum_{i\in I} h_i(q_i^2-1)=o(|I|+D^2),\qquad
 \sum_{i\in I\setminus E} h_i q_i^2\ge\sum_{i\in I}h_i-o(|I|+D^2) \tag{78}
$$
for arbitrary $|E|\le C a\log D$.

**Proof.** The $\xi_i$ are fixed on the revelation event and the $\Lambda_i$ are deterministic. For a test time $\tau$ retain the records in $[\tau-LD,\tau]$ and one immediately preceding record if present, with fixed $L>1/(4\beta)+1$. Truncate at the last available index, also if $\tau>T$. Both qualifying conditions are monotone in recorded $x$, and both delays are between zero and $D/(4\beta)$. If an earlier record qualified, the extra preceding one qualifies and its date has already passed. If all records are old, keep the last one. Thus trimming preserves membership, including the first passage rule. Future records cannot change the set. Negative tests give the full set.

There are polynomially many choices for the boundary and truncation indices by $t\le k^2$. There are at most $C D^{.002}+2$ values to retain, each with at most $1+C_b'D^4$ possibilities. For each segment take all its nested sets as the test time varies, at most $k+1$ including both sides of ties. This proves the claimed log count without conditioning on the realized record.

For a fixed family given the marks, the exponential moments in Lemma 12 and a union over $m$ rows and all sets give centred error $O(\sqrt{Dj}+D)$ at size $j$, using parameter of order $\min(1,\sqrt{D/j})$ for $j>0$. A further subset union with fixed small exponential parameter bounds the square sum on any $z$ of these entries by $O(z\log(ej/z)+D)$ for $1\le z\le j$. Restoring marks costs $O(D)$. For $z\le Ca\log D$ this bound is $O(D^{1.99}\log^2 D+D)=o(D^2)$, and $\sqrt{Dj}+D=o(j+D^2)$ uniformly. This proves (78) even for deletions chosen afterwards. $\square$

**Lemma 16 (translation).** Estimate (64) holds on all samples simultaneously.

**Proof.** If $T<10\Delta$, $T'=0$. Use $b_i(0)\gtrsim1$ and the teacher norm cut to get $L_q(0)\gtrsim k\ge D^2$. Both integrals vanish. Otherwise all the following times are available. For $t\le T'$ put $w=t+8\Delta$. By (76), off the exceptions
$$
              U(t+5\Delta)\subset \mathcal P(t+3\Delta)\subset U(t+\Delta). \tag{79}
$$
All lines hit by $t+5\Delta$ have age at least $3\Delta$ at $w$ and contribute at most $Ck/\Delta\le CD^{1.991}=o(D^2)$ to $B(w)$ by the age bound. Excluded columns cost $O(a\log D)=o(D^2)$ in $B$. Other lines have $b_i(w)\le a_i+E_+(w)$ with $\int E_+\lesssim1$, $0\le E_+\le C$. Indeed $b_i-a_i$ on its positive part has damping at least two and forcing $C(l_++F)$, with favourable deletions. The lines in the prediction off exceptions have $b_i(t)\ge c'$ and $b_i(t)\ge a_i-E_b(t)-C e^{-c'\Delta}$ by (24). Thus with $\mathcal P_*=\mathcal P(t+3\Delta)$,
$$
 B(w)\le (1+E_+(w))\sum_{\mathcal P_*}a_i+o(D^2),\quad
 \sum_{\mathcal P_*}a_i\le (1+C E_b(t)+C e^{-c'\Delta}) L_q(t)+o(|\mathcal P_*|+D^2). \tag{80}
$$
The second bound uses $a_i/b_i(t)\le1+C(E_b(t)+e^{-c'\Delta})$ on the contributing set and the lower estimate (78) after removing the excluded columns. As $|\mathcal P_*|\le\sum_{\mathcal P_*}a_i$, absorb the relative loss and then the additive error by $B(w)\gtrsim_b D^2$. This gives the floor in (64) and
$$
 1/L_q(t)\le [1+o_b(1)+C(E_b(t)+E_+(w))]/B(w). \tag{81}
$$
The extra integrated cost is $o_b(1/D)+O_b((1+H)/D^2)$ by (63), bounding the product of envelopes by a constant times their sum. Finally
$$
 \int_0^v\frac{dt}{B(t+8\Delta)}-\int_0^v\frac{dt}{B(t)}
 \le\int_v^{v+8\Delta}\frac{ds}{B(s)}
 \le C_b'\Delta/D^2=o_b(1/D). \tag{82}
$$
This proves (64). $\square$

## 9. Mass budgets and the last lines

**Lemma 17 (assignment and omission).** The sum of cumulative incoming mass at assignments and current unassigned tail mass is $o(e^{-10A_c})$. The same bound includes all sampled survivors failing a proposed grid cut, evaluated on the incoming history.

**Proof.** Charge each tail row once from reset to its assignment or the tested endpoint, using the incoming mass. Classify using the entire available history, including for previously retained rows. Stop every duration used in the charge at the earlier of the assignment and the tested endpoint. On nonexceptional rows of level $w$ first work up to the first time $B\le R_{\rm test}w$. Thereafter the log gain is at most $O_{R,R_{\rm test}}(\sqrt w)=o(w)$ by the duration estimate after (62) and bounded potential from (7), (10), (45).

If the crossing occurs at a cut, use the incoming vector up to that cut and charge the remaining time from there. On the first part $L_q\ge(1-\varepsilon)B$, all scores are $\le w+1$, and the lower excursion estimate gives
$$
 Z^2\ge(1-O_R(\varepsilon+\varepsilon_s+1/R_{\rm test})-o(1))B \tag{83}
$$
before cutoff. Count the entries in $\mathcal J_q$. Those below $s_c$ remain bounded multiples up to the additive allowance by Lemma 9, $s_c\lambda\le L_0\eta$, and after cutoff are negligible. Together they cost $O_R(1)$ in (60) by the maximum square bound $C s_c/B$ before cutoff.

On exceptional rows work through $T'$. By (64), (25), at every waiting endpoint $v\le T'$,
$$
 \int_0^v\alpha_i(1/L_q-1/B)\,dt
 \le a_i^2 o_b(1/D)+O_b((1+H)/D^2)=o_b(1/D). \tag{84}
$$
Here subtract $a_i^2$ before bounding the absolute errors. Count scores $\ge\omega D$ for sufficiently small fixed $\omega=\omega(b)>0$. All others stay bounded multiples plus the additive allowance and together cost $O_b(1)$ by Lemma 9, (63), (64). Before cutoff $Z^2\ge (1-O(\varepsilon_s)-o_b(1))L_q$ by the lower excursions. Indeed $D\int_0^{T'}dt/L_q=O_b(1)$ and $\max_i q_i^2/L_q=O_b(1/D)$. This applies also to the discarded rows of Lemma 12.

For this mass calculation on either class activate counted entries on first $U_i\ge\rho_1$ or $|y_i|\ge k$ before cutoff while waiting. Use both sides at a jump. Still waiting entries unactivated at cutoff have negligible square thereafter by Lemma 9. At such activation $z$,
$$
                         C_i(z)\ge (1-\epsilon_1)3/(2s_i).          \tag{85}
$$
Indeed in (58) use $6G/U_i\le1+C\rho_1$ before activation, linear integral $o(1)$, starting reciprocal $(1+O(\varepsilon_s))3/(2s_i)$ by (33), and terminal reciprocal at most $C/(\rho_1 B)+3/k^2$ on the regular part or $C(b)/(\rho_1D^2)+3/k^2$ on the exceptional part. Relative to $1/s_i$ these cost $O(1/(\rho_1 R_{\rm test}))+o(1)$ or $o_b(1)$ respectively. To bound the decrement in (58), remove the linear term by its integrating factor $1+O(\lambda)$, using $\alpha_i>0$ up to activation.

The lower norm estimates and the signed bound above for exceptional rows control the leading integral by $(1+O_R(\rho_1+\varepsilon_s+\varepsilon+1/R_{\rm test})+o_b(1))C_i(z)+o_b(1/D)$, with the last error needed only on exceptional rows apart from negligible forcing and jumps. Take $\rho_1,\varepsilon_s,\varepsilon$ sufficiently small and then $R_{\rm test}$ sufficiently large for the losses to fit $\epsilon_1$. This proves (85).

Every counted entry costs $O_R(1+H)$ while waiting before activation by (58), the polynomial modulus stop and the cutoff estimate, and after hit by the learned integral of $|a_i-p_i|$. From first waiting cap to assignment or hit it costs $O_R(1+A_c)$ by cap contraction. Fix $\mu_1>0$ with $R\mu_1<.01$. A counted score $s_i\le(1-\mu_1)D$ permits $j=\lceil(1+4\epsilon_1)s_i\rceil$ in (62) if $\epsilon_1,\delta_1$ are small enough. By (85) the strict threshold holds at activation since $(1+\epsilon_1)/(1+4\epsilon_1)<1-\epsilon_1$. Up to first cap, $J_4(u_i)\le\beta(1-\gamma)^2$, so the additional cost from activation to cap, hit or endpoint is bounded by
$$
 (1-\gamma)^2(1+4\epsilon_1)s_i+C_R(1+H+1/\rho_1+A_c).             \tag{86}
$$
This charge can be summed even over overlapping intervals.

At most one higher score is possible. If present on $i$, pay the entire fourth-order gain once at rate $4\beta R$ on the union of the other counted entries' waiting intervals after activation. By (62) this costs at most $R(1+4\epsilon_1)(\mu_1+\delta_0)D$ plus the same type of per-entry errors. Here $\sum U_j^2\le1$ and the remaining counted scores sum to at most $(\mu_1+\delta_0)D$.

On the complement up to the first cap or hit of $i$, when $|u_i|\ge k^{-10}$ the angular equation gives
$$
 (\log|u_i|)'\ge .9\gamma U_i/6-C_R\left((d_i)_++\max(d_j)_-
      +\sum_{j\ne i}(a_j-p_j)_+ U_j^2+1/B+k^{10}\mathcal E\right). \tag{87}
$$
Indeed subtract the direction-square mean in (49). The own term is at least $.9(1-U_i)U_i/6$ before cap, the other nonlinear teacher terms cost at most $b_0\sum_{j\ne i}(a_j-p_j)_+U_j^2$, and the tangent discrepancy divided by the modulus costs $C k^{10}\mathcal E$. Use (45) for the background. Integrate the log clipped below at $-10H$, costing $O(H)$ on each of at most $1+\#\text{counted}$ intervals, with the ignored fourth powers costing at most $k^{-40}k^2$. The transverse terms outside the union have only the small-entry, preactivation and learned costs already bounded. The waiting integral of $(d_i)_+$ is bounded, and $\int\max(d_j)_-\lesssim1+H$. Thus the remaining cost is $O_R((1+\#\text{counted})(H+1)+1+A_c)$ plus the fixed small-entry bound, paying the high cap separately. In particular the union cost has no inverse factor of $\gamma$.

Choose $\epsilon_1,\delta_1$ sufficiently small relative to $\gamma,\mu_1$ that the bin fits with strict margin and $\chi=(1-\gamma)^2(1+4\epsilon_1)<1$. With no high score the leading gain in (86) is at most $\chi$ times the sum of counted scores. With a high score the leading union cost is $R(1+4\epsilon_1)(\mu_1+\delta_0)D$, while $w\ge(1-\mu_1)D-1$ on that nonexceptional class. Each counted score is at least $s_c$ eventually, $H=o(s_c)$, $A_c=\alpha s_c$ and
$$
 \sum_{\mathcal J_q}s_i\le N_q+|\mathcal J_q|,\qquad
 |\mathcal J_q|\le N_q/(s_c-1). \tag{88}
$$
Thus the per-entry costs divided by the score are at most $o(1)+C_R\alpha$. On nonexceptional rows $N_q\le w$ and $w\ge s_c/2$ absorbs fixed errors even with an empty counted set. On exceptional rows use the total score bound $(1+\delta_0)D$ for large scores. This leaves a fixed saving $\kappa_R>0$, reserved first with $\alpha,\delta_0$ and lower order losses set to zero and then reduced to allow sufficiently small positive $\alpha,\delta_0$.

The gain is at most $(1-\kappa_R)w$ on nonexceptional rows and $(1-\kappa_R)D$ through $T'$ on exceptional rows. The last strip through $T$ costs $O_R(\Delta)=o(D)$, also if $T'=0$. After a small crossing it costs at most $C_R\sqrt b D+o(D)$ by Lemma 11 and the bounded global potential. Choose $b$ small enough to leave half the saving, then choose $\omega,c(b),\delta_0$ as required above. The leading savings are independent of $b$.

With reset masses at most $Ck/m$ the sum of all charges is bounded by
$$
 Ck\sum_{w\ge s_c/2} e^{-(\kappa_R-2\delta_0)w}+Ck^{21}e^{-\kappa_R D/2}
                    =o(e^{-10A_c}) \tag{89}
$$
for $2\delta_0<\kappa_R/2$ and $10\alpha<\kappa_R/5$. $\square$

**Lemma 18 (closure).** With probability $1-o(1)$ the last hit occurs at a time $t_f\le k^2$ and all comparison bounds hold to that time.

**Proof.** Intersect the simultaneous events above. At reset the initial tail has negligible mass by Lemma 10, the initial grid test and the reset mass bound. There are no caps since the sample squares in direction are $O(D/k)$. The restriction gives the initial moment bounds and diffuse support directly. Sampling and initial distances give the field bound. As in Lemma 7, (9) then gives the rate bounds with strict slack.

On every continuous prefix allow equality at first contact. Lemmas 3 to 7 improve the moment, support, field and distance estimates under the mass budgets. Lemmas 8 to 11 give the lifts and deadlines. Lemmas 12 to 15 use the projection estimates on good rows before Lemma 16 extends the integral bound to all rows. Lemma 17 now improves both budgets, paying the last strip for this endpoint. All the probability bounds cover the choices on such prefixes without a union over stopping times.

At an assignment event include all candidate injections in the single charge sum on the left along with past injections and remaining tails. A hit caused by the jump need not yet be counted. On a simultaneous grid event include sampled survivors failing the proposed test on the incoming vector in that same sum. They qualify by their score or by a bad level at the incoming vector, and their actual trajectories satisfy the estimates from reset even while retained. Thus the budget is available before changing membership.

Add the injections first, decreasing $l$ by twice their total mass and increasing $J_0^2$ by at most $e^{-2A_c}$ times that mass. These leave $b_i$ unchanged. Apply the grid cut if still learning, taking its continuum loss from the incoming bound in Lemma 7. Newly removed rows are diffuse, so none can require immediate assignment. The distance square decreases on deletion. The field and rate bounds follow again from the improved distances, mass and support, and the moment estimates allow the jumps just bounded. At the last hit freeze membership after any simultaneous assignments and before any further cut.

There are at most $m$ assignments, $k$ first hits and $1+k^8$ grid cuts. Thus no test can end learning prematurely, and the two time exclusions of Lemma 11 force the last hit. In particular those deadlines apply to a single remaining line regardless of whether its winner was discarded. $\square$

## 10. Autonomous evolution and exact convergence

**Lemma 19 (final comparison).** At time $t_f+k^{100}$ from reset the normalized actual residual norm is $O(k^{-99})$.

**Proof.** Freeze all memberships and evolve the reference autonomously. Split each comparison pole among its assigned rows in the current proportions with the assigned signs. There is no distance jump. The exact poles remain on their axes by reflection symmetry and have $f_i^p=-2V(e_i)$. Put $B_f=B(t_f)$, $v=t-t_f$, $Q_+=s_c/B_f$, $\varrho(v)=\mathcal R(t)/\mathcal R(t_f)$ and $u_+(v)=\int_0^v\varrho(s)\,ds$. Test individual background and moment rate errors at
$$
 F_+(v)=K_+ Q_+/(1+.001v),\qquad 0\le v\le k^{100}. \tag{90}
$$
This has integral $O(K_+ Q_+ H)=o(1)$ since $B_f\gtrsim S_1 H^2$. The full horizon fits $2k^{100}$ and the total error integral is at most one. Lemmas 3 and 4 continue from reset. The individual coordinate comparison of (45) continues by log integration. Formula (26) gives
$$
 b_i(t)\asymp\frac{\varrho(v)}{1/b_i(t_f)+u_+(v)} . \tag{91}
$$
Thus the teacher squared norm on survivors is $\gtrsim B_f\varrho/(1+u_+)$ by the retained sum at $t_f$ and $b_i(t_f)\le C$. Each teacher numerator is $\lesssim s_c\varrho/(1+u_+)$, and each complement numerator is $O(Dk/d)$ since $c_o\lesssim k/d$. This is negligible since $\varrho\ge k^{-C}$ and $d$ dominates every fixed power of $k$. The maximum direction square is $O(Q_+)$.

By age and (23), $\max b_i+n_o+c_o+m_b\lesssim(1+v)^{-1}$ even for $m_b$ initially of order one. Apply (32) first to $L_d/k$, then to $|l|$, and finally apply (14) to each $d_i$ with $p_i b_i=O((1+v)^{-1})$. All initial values used are bounded. Also $F_+\le(1+v)^{-1}$ eventually for each fixed $K_+$. The convolution bound after (32) gives
$$
 |l|+\max |d_i|+\max |a_i-p_i|+\max b_i+n_o+c_o\lesssim(1+v)^{-1}. \tag{92}
$$
By (9) the paired terms are $O(Q_+/(1+v))$ since $k e^{-c/Q_+}$ is smaller than every fixed inverse power of $k$. Higher teacher errors on support in (7) have the same size by (92). All constants are independent of fixed $K_+$ for sufficiently large $d$. This improves (90) for large $K_+$, including at the initial time where (45) and the bounded moments already give these estimates.

The absolute potential and the upper row curvature of $-|z|^2\mathcal H(\widehat z)$ are $O((1+v)^{-1})$ globally. Indeed for a unit tangent $\xi$, $\xi_i^2\le1-u_i^2$ controls the singular second derivative on the at most four coordinates with $|u_i|>1/2$. On the rest sum bounded multiples of $\xi_i^2$. Values and gradients of the teacher terms are bounded using $|J_4'(x)|\le C|x|$ and (92). For $-V$ drop the nonpositive projected Hessian and bound values and gradients by $C(\max b_i+c_o)$ by covariance Cauchy-Schwarz with the same derivative estimate. Use (41), splitting segments at zero where the row gradient is continuous. The integral of the bound is $O(1+H)$, preserving polynomial upper and lower surviving lengths.

The pole paths have polynomial variation by (8), (92). These deterministic bounds supply the final portion of the sampling family in Lemma 7.

Stop Frobenius distance $J_0$ on all compared rows and omitted real mass $M_u$ at $e^{-A_c}$ each. The field discrepancy is $O(k^C e^{-A_c})$ by sampling and the derivative bound, with negligible integral through $k^{100}$. Thus $M_u\le k^C e^{-10A_c}$ by (4) and the global potential bound. All compared rows now follow their respective fields. Apply the square calculation (42) with global curvature, no jumps and the sampling and omitted errors just established. Since $k^{100}(\sqrt k e^{-A_c}+e^{-2A_c})=o(1)$,
$$
 J_0^2\le k^C[J_0(t_f)^2+k^{100}(e^{-2D/5}+k^C e^{-20A_c})]. \tag{93}
$$
Both stops improve. The reference residual norm at $v=k^{100}$ is at most $C(\sum|a_i-p_i|+B+kn_o)=O(k^{-99})$ by (92). Sampling, distance and omitted mass add $o(k^{-100})$. $\square$

**Proof of Theorem 1.** Returning to original units multiplies time by $\pi/(2a_*)$ and gives loss $a_*^2/\pi$ times the squared normalized residual norm. Lemmas 6, 18 and 19 give loss $O(k^{-198})$ by $O(\log d+k^{100})$. This is eventually below both $2^{-584}k^{-110}$ and the fixed local loss threshold. For $\kappa=\max(1,c_+,1/c_-)$ apply `PROOF_THRESHOLD_WEIGHTS.md` (1) to the original absolute residual $g_{\rm res}$. This estimate is for arbitrary finite width, orthonormal teachers and weights in $[\kappa^{-1},\kappa]$. At small positive residual norm it supplies a parameter direction with output differential within $.8\|g_{\rm res}\|_2$ of the residual and squared length $\le C\sqrt k\|g_{\rm res}\|_2$. Pairing with the residual gives
$$
 \|\nabla L\|\ge c' k^{-1/4}L^{3/4}. \tag{94}
$$
While loss is positive, $(L^{-1/2})'\ge(c')^2 k^{-1/2}/2$ and $-(L^{1/4})'\ge c' k^{-1/4}\|\dot\Theta\|/4$ in original time for parameter array $\Theta$. Zero loss is stationary. Thus the loss tends to zero and the remaining length is finite, giving parameter convergence and exact fit everywhere by continuity and Gaussian full support.

Return now to the linear parameter $b$ of (3). The odd residual is linear with vector $b-b_*+(\sum_j |z_j|z_j-\sum_i\omega_i e_i)/2$. It vanishes on the paired subspace with $b$ fixed at its initial value. The even residual is half the absolute residual for $y_j=\sqrt2 z_j$, $j\le m$. Parity kills the linear gradient. Differentiating one row with its partner fixed gives $\nabla_{y_j} L_{\rm abs}/(4\sqrt2)$ by homogeneity of the row derivative, and the partner gradient is opposite. The derivative of $z\mapsto |z|z$ is locally Lipschitz, including at zero, by the length and direction inequality in Section 2. Thus uniqueness preserves this paired solution. We have $\dot y_j=-\nabla_{y_j}L_{\rm abs}/4$ and $L_{\rm ReLU}=L_{\rm abs}/4$, proving the second assertion. $\square$

## 11. Order of constants

All choices before $P$ are independent of $P$. Bounds at each stage may use the preceding choices. The preliminary use of (33) for fixed comparisons needs only a factor of two. In the table $C,c$ in a condition denote the corresponding fixed upper and lower constants in its proof.

| Order | Constants | Choice |
|---|---|---|
| 1 | $B_0,c_-,c_+,R$ | Fix the data bounds and ratio. |
| 2 | Box, excursion times, floors, $D_*$ | Bound $Q/k,l,X_i$ above. Use the negative excursion at $1/4$ to get the lower floors, then the positive excursion bounds in Lemma 3. |
| 3 | $h_0,h$ | First $2(1+C)h_0<D_*$ in (19). After fixing the variation coefficients take $Ch<1/2$ after (21). Fix Lemmas 4 and 5. |
| 4 | $\gamma_0,\gamma,L_0,c_0$ | Use the $.12$ and $.04$ margins in Lemma 8, decreasing the excursion level if necessary for that estimate. Fit the smaller cap inside the larger one after propagation. Take $L_0$ large by (25), (62) with $\epsilon_1<.1$, then $c_0$ small by (29). |
| 5 | $K,\eta,L_{\rm cut}$ | Dominate the individual bound in Lemma 7. Take $CK\eta L_0<1/2$ and $\eta L_0$ small for Lemma 9 on regular rows. Take $L_{\rm cut}$ large for the normalized modulus bound. |
| 6 | $\eta_o,C',C_b$ | Fix the initial cuts. Under fixed ratio and maximum margins use (37) and teacher growth to leave half the initial interval. |
| 7 | $\mu_1,\epsilon_1,\delta_1,\kappa_R$ | Take $R\mu_1<.01$, fit the bin of (86) and ensure $\chi<1$. Reserve a strictly smaller saving than both leading margins in Lemma 17. |
| 8 | $\rho_1,\varepsilon,\varepsilon_s,R_{\rm test}$ | Take the first three small for (62), (85), then the last large for (85) and Lemma 10. |
| 9 | $\alpha,b,\omega,c(b),\delta_0$ | Take $\alpha$ small for per-entry costs and $10\alpha<\kappa_R/5$. Take $b$ small for the final duration, $\omega,c(b)$ small for cubic bounds and bins, then $\delta_0<c(b)/4$ small for counts and savings with $2\delta_0<\kappa_R/2$. |
| 10 | $K_+$ | Choose large for (90) using (92). |
| 11 | $P$, then $d$ | Impose (36), the maximum margin $42Rt_bE_0<R/2$, the shift bound in (33) and the start sampling and distance bounds. Fix any sufficiently large such $P$ and take $d$ large. |

The powers of $d$ in the start comparison and the constant in the time bound can be fixed independently of large $P$. The complementary fraction $O_P(1/D)$ in (71), constants in the resulting vanishing passage and translation errors, the onset of the asymptotic bounds and the failure estimates may depend on fixed $P$. No uniformity for $P$ growing with $d$ is asserted.
