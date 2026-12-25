# Learning a list of teacher neurons with a terminal cluster and late pieces

## Theorem 1

Consider orthonormal teachers and the activations $|x|$ and ReLU. Fix $\kappa\ge1$ and $c_1,c_2>0$. A positive constant $P_0$ can be chosen in terms of these bounds alone. Fix $P\ge P_0$ and put $m=\lceil d^P\rceil$. Use deterministic data consisting of orthonormal $e_1,\ldots,e_k\in\mathbb R^d$, weights $\omega_i\in[\kappa^{-1},\kappa]$, $b_*\in\mathbb R^d$ and $c_1/d\le S_0\le c_2d$. Take $d,k\to\infty$ with $1\le k\le d$ and $k<x(\log x)^{110}$, where $x=\log d$ and all logarithms are natural.

Take independent $y_j\sim N(0,S_0 I_d/(md))$, shared by the models. Write $v_+=\max(v,0)$. Use

$$
\begin{array}{c|c|c}
 f_\Theta(X)&f_*(X)&\text{initial rows}\\ \hline
 \sum_{j=1}^m |z_j|\,|z_j^TX| & \sum_{i=1}^k\omega_i|e_i^TX| & z_j=y_j\\
 b^TX+\sum_{j=1}^{2m}|z_j|(z_j^TX)_+ &
 b_*^TX+\sum_{i=1}^k\omega_i(e_i^TX)_+ & z_j=-z_{m+j}=y_j/\sqrt2\quad(j\le m).
\end{array} \tag{1}
$$
For ReLU start $b$ at $b_{\rm in}=b_*+\frac12\sum_i\omega_i e_i$. Train all parameters freely in the Euclidean metric. Write $L=\frac12\mathbb E(f_\Theta(X)-f_*(X))^2$ for $X\sim N(0,I_d)$. Independently of initialization draw an infinite sequence of independent copies of $X$ with noiseless teacher outputs. Let $L_n$ be half the mean squared error on the first $n$ observations, kept fixed during a run. A dot denotes differentiation in physical time $s$.

Let $\mathcal D_n$ be the set of gradients of the empirical formula allowing separate slope choices at zero for every observation and row, in $[-1,1]$ for absolute values and $[0,1]$ for ReLU. A whole zero row has derivative zero. We consider two empirical inclusions, $\dot\Theta\in-\mathcal D_n$ and the inclusion obtained by replacing $\mathcal D_n$ by the closed convex hull of limiting gradients of $L_n$ at differentiability points approaching $\Theta$. An empirical flow is a locally absolutely continuous path satisfying either inclusion almost everywhere. A full-batch gradient descent step of size $h$ subtracts $h g_n$ for any $g_n\in\mathcal D_n$.

Write $a_*=\min_i\omega_i$, $a_i=\omega_i/a_*$ and order the dates $t_i=x/(2a_i)$ increasingly, counting multiplicities. Thus $t_*=t_k=x/2$. Fix $0\le W<\infty$. There are positive integers $N,B$ and a constant $\epsilon>0$, depending only on the data bounds and $W$, for which the following conditions suffice for some choice of scale, prefix and partition of the remaining dates. In the first condition one may replace the count near $T$ by the weaker sum condition (2) below.

* Choose $\log k\le Z\le k^\epsilon$ with $t_k-t_1\le e^Z$. A nonempty prefix $O$ ends at a date $T$ and contains at least $Z^{1210}$ dates in $[T-Z^{606},T]$.
* At most $Z$ lines follow. If there are any, the first is at least $k/Z$ after $T$. They form consecutive nonempty pieces of spread at most $W$, with gaps of at least $Z^B$ from last date to next first date.
* At the beginning of each piece count all lines in that piece and all later pieces. If this count is at most $N$, the piece has at most six members. A piece beginning above the threshold may cross it in one step.

With probability $1-o(1)$ both population gradient flows converge in parameters to functions agreeing with their teachers everywhere. For every fixed $A_{\rm acc}>0$ there are fixed $T_s,C_{\rm emp}>0$ such that with joint probability $1-o(1)$, simultaneously for both models and every sample prefix of size $n\ge\lceil d^{C_{\rm emp}}\rceil$, all empirical flows at physical time $d^{T_s}$ and all full-batch runs with step $d^{-C_{\rm emp}}$ at index $\lfloor d^{C_{\rm emp}+T_s}\rfloor$ have population loss at most $d^{-A_{\rm acc}}$. Both inclusions admit global solutions. The time and sample exponents may be chosen using only the data bounds, $P$ and $A_{\rm acc}$.

The count near $T$ may be replaced by
$$
 \sum_{i\in O}\frac1{Z^{606}+T-t_i}\ge Z^{600}. \tag{2}
$$
Indeed the stated count gives at least $Z^{604}/2$ for large $k$. The width threshold is independent of the list constants. For fixed choices the failure probabilities tend to zero uniformly over the deterministic problems satisfying the hypotheses. The events may depend on the problem.

**Corollary.** For any fixed $a\ge1$ take $Z=(\log k)^a$. Thus span at most $\exp((\log k)^a)$, at least $(\log k)^{1210a}$ prefix dates within $(\log k)^{606a}$ of $T$, at most $(\log k)^a$ late lines, first gap at least $k/(\log k)^a$ and piece gaps at least $(\log k)^{aB}$ suffice with the same spread and terminal size conditions. This follows since $(\log k)^a\le k^\epsilon$ eventually.

The dates are nominal learning dates and ties are allowed. Earlier spacings are unrestricted within the span bound. The latter forces $1-1/a_1\le2e^Z/x$, which can be restrictive for slowly growing $k$. No upper bound on $\log\log d$ in terms of $\log k$ is required. The conditions do not cover general sparse prefixes, arbitrary short first gaps, unbounded spreads within inseparable pieces or unrestricted terminal sizes. The empirical assertion is at finite time.

## Proof

Use D = [PROOF_LISTS_DENSE](PROOF_LISTS_DENSE.md), F = [PROOF_FINITE_WEIGHTS](PROOF_FINITE_WEIGHTS.md), A = [PROOF_FINITE_WEIGHTS_ALL](PROOF_FINITE_WEIGHTS_ALL.md) and G = [PROOF_CLOSE_GROUPS](PROOF_CLOSE_GROUPS.md). References with a letter are to their numbered formulas or lemmas.

### Dynamics and plan

Use D(4) to D(10). In normalized time $t=a_*(2/\pi)s$ for the absolute model, divide rows by $\sqrt{a_*}$. The continuum starts at squared length $S_0/a_*$ in the direction of a standard Gaussian mark $q$. Write $M_f$ for the law weighted by squared lengths, $S_f$ for its mass and $y$ for directional length outside the teacher span. Thus with $u$ a unit direction, $r_z$ its squared row length, $\mathcal H$ the potential and $\nabla_s$ the spherical gradient,
$$
\begin{gathered}
 J(v)=\sqrt{1-v^2}+v\arcsin v-1,\qquad
 b=J(1),\quad G_0=2b,\quad \theta=1-1/G_0,\quad\beta=b-1/2,\\
 l=2(\sum a_i-S_f),\qquad
 \mathcal H=-l/2+\int J(u\cdot v)dM_f(v)-\sum_i a_iJ(u_i),\\
 u'=-\nabla_s\mathcal H,\qquad (\log r_z)'=-4\mathcal H .
\end{gathered} \tag{3}
$$
In the group argument G's $\beta$ equals our $b$. A centred problem uses only $J$, a reduced problem replaces waiting teachers by their means. All motion uses the full field. Reflections, complementary rotations, tensor norms and the increase bound for reduced energy are as in D(6),(7). We use A(4) to A(6) for the centred kernel on a ball lifted by its remaining length. On $s'$ axes with norm of the residual $w$, potential $h$, $g^2=\int(4h^2+|\nabla_s h|^2)$ against row mass and $Q=\sum\int z_i^2(1-z_i^2)$ for projected direction $z$, these give for small $w$
$$
 Q\le C\sqrt{s'}w,\quad g\ge c(s')^{-1/4}w^{3/2},\quad
 \max|h(e_i)|\le C(g+w^{4/3}),\qquad a_i-\int z_i^2\le Cg . \tag{4}
$$

First work along an arbitrary sequence with $Z\ge\log k$ and $Z=k^{o(1)}$, using (2). In particular $Z^C=o(k^\alpha)$ for every fixed $C,\alpha>0$, and $x\ge k^{1-o(1)}$. We choose $N,B$ independently of the sequence. We pass to a fixed $\epsilon$ at deterministic continuum entry.

Use $B_i=\int u_i^2dM_f$ for full axial second moments. Write $O$ for the prefix, $p=|O|=k-O(Z)$, $I$ for the already completed late axes. From now to the finite width argument $m$ denotes the total waiting weight. A window for a piece begins at $s_*=t_{\rm first}-Y^4/a_{\rm first}$, where $Y=Z^6$. On gaps $m$ is constant. The prefix creates a distributed mass $L$ outside $I$, with $L\gtrsim m$. When $m$ is large we show that a window of $n$ lines costs at most $O(n L^{-1/3})$ of this mass. A comparison of the old coordinates keeps $L$ above a fixed multiple of $m$ on gaps. Only boundedly many final pieces can require a separate finite-dimensional argument.

### The prefix

If the suffix is empty apply D(2) with one block. Its logarithm is at most $Z$, so (2) implies the final sum condition there. Use the continuum conclusion D(68). Assume henceforth that a suffix is present. Put $K=e^Z$, $h_0=\log K=Z$. Use a local time origin at $t_1-F_0 Z$ for the prefix grid. The interval from this point through the last exit has length at most $K+F_0 Z+Z^{O(1)}<K^{40}$ for fixed approach constant $F_0$. Its endpoint will be at most $x/2+Z^{O(1)}<2x$. We never count grid points back to time zero of the full flow.

Use the first start D(11),(62),(64),(66),(67) with all marks, no earlier axes and no intervening strips. Here $2K^{50}\le\min(e^{k^2},e^{x/8})$ and $t_1-F_0 Z-\eta x\gtrsim x$ for sufficiently small fixed $\eta$. D(62) on the first approach is a shell bound for all radii $\ge k^2$ with no spacing hypothesis. Its log costs $O(k\log(2z))$ up to $z=e^{k^2}$ and $O(k^4\log(2z))$ above this are $o(z^2)$ in the respective ranges. Above $e^{x/8}$ the global $O(kx+x)$ suffices. Impose the complementary cut of D(8), prefix norm at most $K^{50}$ and separately $|q_i|\le K^{49}$ for each later coordinate. Their joint later norm is at most $K^{50}$. The first-start shell estimate D(62) gives discarded mass $O(e^{-cK^{98}}+e^{-c\sqrt d})$, sufficient even with log cost $O(kK^{40})$. For clarity, D(9) puts $S_f\asymp k$ from $\eta x$ onwards for small fixed $\eta$. By D(67) the capacity error in $S_f'/(4S_f)$ is $O(k^6K^{-2F_0}+k/(d-k)+e^{-c\sqrt d})$ from then to the start, using the teacher trace divided by $S_f$. Logistic comparison gives $S_f=\sum a_i+O(K^{-100})$ there for large $F_0$. In the proof of D(66) take $z=2K^{50}$ and increase $F_0$ so the log mass difference is $O(K^{-101})$ on the boxes. The reference deleting all teacher marks is independent of them. Integrating over the complementary cut therefore gives a constant times Gaussian density to this relative error. Integrating again over the boxes, of probability $1-O(e^{-cK^{98}})$, and using the discarded mass and the estimate for $S_f$ identifies the constant as $\sum a_i$ to relative $O(K^{-100})$. For an individual date the trace bound D(67) holds with that date by D(10) and the $O(k^5)$ integrated squared mark bound in D(67). Integrating D(8) gives $u_i/y=q_i e^{a_i(t-t_i)}(1+O(K^{-100}))$ at the start, even for the smallest seeds. On the first unit use the $x^2$ Gaussian cut and $\int_0^1 S_f=O(k+x)$, giving exponentially small error. On the rest the integrated student term is $O(k^{7/2}K^{-F_0}+(kx+x)/\sqrt{d-k})$ and the nonlinear term $O(K^{100-2F_0})$. Through the first late start the omitted later ratios are $O(e^{-cY^4})$ by D(10), since even $K^{C}e^{-c'Y^4}\le e^{-cY^4}$ for $c<c'$. The first-unit cut estimates the source trace. The tested labels themselves can use the full boxes since $K^C=e^{o(x)}$.

Use D(12) to D(59) for the first block with the prefix as arriving set and weight $m$ inactive. Here $M,b_i,L=M+\sum b_i$ are actual background moments as in D(12), $p_i$ are assigned masses and $l$ in D(12) omits negligible terms. We detail the scales, since the assignment accuracy must survive many later intervals. In D's lift formulas the letter $Z$ denotes a separate normalizing length, denoted here by $\mathcal Z$. We use the calculations in D with explicit changes of scale, without assuming its count condition on the later blocks.

* Retain the grid $K^{-6}$ and the activation, hit and lift rules D(14),(39) to D(42). In the test powers of D(17),(18) and the proof through D(59) use $Y$ for the test parameter, so the score cut is $Y^5$, the mass floor $Y^{98}$, the teacher test ratio $Y^{40}$, the waiting integral $Y^{-25}$ and the separate errors $Y^{-10}$. Set the assignment logarithm $J_0=Y^3$. Use $e^{-J_0/4}$ for rate remainders from omitted quantities. Indeed there are no earlier axes, complementary errors are $O(k(d-k)^{-1/8})$ by the differencing in D(15) to D(18), later errors cost $O(e^{-cY^4})$ and chord and charge tests allow $e^{-J_0/2},e^{-10J_0}$. All these field remainders remain negligible after any fixed losses in $K$, since $J_0/Z\to\infty$ and $J_0=o(x)$. The fixed accuracy at the start enters only relative initial values as in D(16),(41).
* Keep actual logarithms in D(19) to D(33). These estimates use separate integrated errors and log jumps, bounded rates and $\log(1+K^{40})=O(Z)$. Thus $M\ge K^{-C}$, and the learned backgrounds are at least $K^{-C}$ by D(21) from hit. In the argument following D(32) the moving threshold may thus be cut off below $\inf M$ at log cost $O(Z)$. Consequently the bounds of D(27) cost $O(Z)$ and activation is within $O(Z)$ of the date. Pointwise bounds for the axial moments and $l$ depend only on the data box by D(19),(20). In D(34),(35) the maximum square is $O(Y^{-93})$, the sign remainder $O(k e^{-cY^{93}})$ and the learned addition to each waiting integral $O(Z/Y^{98})$. The dyadic sum is $O(Y^{-23})$, hence the common and own costs are $O(Y^{-13}),O(Y^{-20})$. For a fixed active set use the last waiting member to control $\int 1/L$ until it finishes, then D(21). In particular the maximum positive pole excess has integral $O(Z)$, using the common exponential majorant from D(28) with input $Cl_+$ and the sum of injections.
* Losses by fixed powers of $K$ in D(39) to D(46) are $e^{o(J_0)}$. Indeed $\mathcal Z^{-2}\le K^C$ from the complement, so the preactivation threshold $K^{-C_{\rm pre}}$ in D(41) works by taking $C_{\rm pre}>C+150$. The grid in D(45) has at most $O(K^{47})$ sides. For a designated bin with $Y^5\le j\le k$, restrict the other scores to $10Y$. The conditional failure costs $O(k e^{-10Y}+K^{47}e^{-cY^{98}})=o(1)$ and the bin fits in the ball since $kY=o(K^{100})$. Its initial mass is at least $e^{-j-O(Z)}$. The transverse fourth powers in the bin cost $O(Y^2Y^{-23})$. From a small square crossing at $L=W'$ the subsequent bound $L\le CZW'$ follows on the whole suffix by D(37),(38), keeping the negative $M$ term on high excursions and applying D(21) on the last $k/(ZW')$ units to lines already learned. Thus the reciprocal reaches dominance within $O(Y^4)$ and there is room for the further $CJ_0$ travel, or the remaining interval is already shorter. D(44) has error $O(Y^4)$. Its bins $j=\lceil Y^{30}\rceil,\lceil\sqrt k\rceil$ give respectively $O(Y^{-98}+Y^{-30}+Y^{30-98})$ in D(18) and the $C\sqrt k$ deadline.
* In D(47) to D(54) full and teacher deletion probabilities have exponents at least $cY^{98},cY^{40}$, paying $20J_0$ even after square roots and grid summation. The counted-score moment costs at most $(1+C_\zeta e^{-\zeta Y^5/4})^k=1+o(1)$, and the factor $K^{O(1)}$ for bad levels costs $O(Z)=o(w)$ in logs even at the artificial floor. Use $W_q=R_0Y^2w$ in D(47) to D(54). The counted indices at level $w$ number at most $w/(Y^5-1)$. Uncounted doubling costs $O(Y^5Y^{-23})$, and $O((J_0+Y^4)w/(Y^5-1))=o(w)$ for counted errors. A final interval requires $w\gtrsim Y^{96}$ and costs $O(Y^2\sqrt w+Y^4)=o(w)$ by the local deadline, or $O(\sqrt k)=o(w)$ if $CY^3 w\gtrsim k^{.6}$. The local deadline uses $j=\lceil\sqrt{Y W'}\rceil$ for $W'<k^{.6}$, with $Y^{3/2}(W')^{3/2}=o(k)$. On the regular part $R_0Y^2w<L\le Ck$ keeps the bin used after D(52) below $k$. The fixed cap saving of D(51) to D(54) therefore persists. With probability slack smaller than half that saving the charge is $O(e^{-cY^5})$. To retain the strict coefficient in D(54) use the cap saving first and then choose the reciprocal slack $\xi$ with $(1-\gamma_A)^2(1+4\xi)<1$. The charge bound times $\Pr(E)$ holds for any event $E$ in later marks, since the upper level witnesses use only prefix marks and the initial marginal bound is relative. This applies up to assignment or truncation. All grid assignments and proposed deletions use incoming values, with one union of tests. Newly deleted rows still have small lifts by D(40). These strict improvements apply on both sides.
* For D(55) to D(57) use reverse length $6k/Y^{100}$, wait $Y^{101}$ and bin $\lceil Y^{99}\rceil$. At a low floor the positive duration term of D(26) is $O(k/Y)$ on that length. The sum of $(Y^{101}+T-t_i)^{-1}$ over the prefix is at least $Y^{100}$ by (2). Here $Y^{101}\le k/Y^{100}$ and $Y^{99}<k$. Lags above $2k/Y^{100}$ cost at most $Y^{100}/2$, the remainder at a low floor is $O(L+ZL/Y^{101})$ by D(23),(56),(57). Indeed if a line is actively waiting throughout $[t-Y^{101},t]$ at a low-floor endpoint $t$, D(55) bounds $L(s)$ by $C(1+t-s)L(t)$ there. Its clock gains $\gtrsim Y^{-98}$ in the first half, contradicting D(44) with $j=\lceil Y^{99}\rceil$ in the second half. Hence at low mass while a prefix line waits, $t\le T+Y^{101}+O(Z)$, so recent learned ages fit D(56). Inactive contributions use D(23), and the later lines are simply omitted from the sum. The contradiction for every fixed multiple of the floor excludes contact through the last hit $t_h$. Freeze at ratio $\sum b_i/\max b_i\ge Y^{80}$ within $k/Y^{100}$ after $t_h$. Indeed if the ratio is initially smaller, $M(t_h)/Y^{98}\to\infty$, excluding a first floor failure by D(55). Until freeze $M\ge1$. With $U=\int_{t_h}^t M^\theta\ge k/Y^{100}$ at the proposed endpoint, D(21) bounds the maximum by $CM(t)^\theta/U$ and each moment below by $cM(t)^\theta/(U+Ck^\theta(T-t_i+\sqrt k))$. Since $Y^{100} k^{\theta-1}(u+\sqrt k)\le Y^{101}+u$ for $u\ge0$, the same sum forces the ratio. Freeze tests use the incoming moments.
* Continue with membership fixed to the first late start. D(58),(59) apply over the available interval of length at most $K^{40}$. The parameter $\int_{t_f}^t(M/M(t_f))^\theta$ from freeze is at most $K^C$, so $O(Z)$ simultaneous dyadic tests as in the proof following D(57) suffice. In fact the common denominator in D(21) from freeze and the teacher test give maximum square $O(Y^{-75})$. Thus the errors are at most $CY^{-65}(\max b_i+\max|p_i-a_i|)$ plus negligible terms, improving even the separate $Y^{-10}$ tolerance by D(58). The integrated field bound D(59) for the reduced field costs $O(Z)$, leaving chords and unassigned tails below $e^{-J_0/3}$, the latter also with the future event factor. Restoring waiting teachers on retained labels uses D(10). Thus as in D, up to freeze the separate tests improve on every available prefix and on the proposed outgoing side, with the extra freeze tests in the same union. With membership fixed we use the common maximum test after D(58), now at $Y^{-5}$, improved by the displayed error bounds. Neither step uses the mass estimate below.

### A lower bound independent of the number of late pieces

Put $q_*=\lceil k/Z^{1000}\rceil$. Count all inactive lines, including the suffix. This count starts at $k$ and falls below $q_*$ by $T+O(Z)$ since the suffix has at most $Z$ members. Let $v$ be the time of this crossing and $\mathcal P\subset O$ the lines active just afterwards, including all ties. At most $q_*$ lines lie outside $\mathcal P$. We use incoming values for the inactive count at $v$ and may then use outgoing moments since all relative cuts are negligible.

Write $d_i=b_i+p_i-a_i$ in the prefix calculation. On any subinterval $[a,t]$ the log increment of $M$ is $2\int_a^t l+o(1)$. We use D(25) in the form $(k+1/2)\log(M(a)/M(t))=2\int_a^t M+\sum_i\int_a^t 2(d_i-l)+o(k)$, with the sum over all $k$ axes. The error is uniform on subintervals by the absolute integral and jump bounds. On a learned interval D(14),(21) give
$$
 \begin{aligned}
 b_i(t)&\asymp\frac{M(t)^\theta}{M(a)^\theta/b_i(a)+\int_a^t M^\theta},\\
 \int_a^t 2(d_i-l)&=-2\theta\int_a^t l+2\theta\int_a^t b_i+O(1).
 \end{aligned} \tag{5}
$$
Indeed $d_i=l/G_0+\theta b_i-(\log p_i)'/(2G_0)$ up to the rate error between cuts, with bounded pole logs and negligible log jumps after hit. On an active waiting interval the second left side is bounded by the endpoint background logs, and before activation it is at most $C-c(t-a)$ by the estimate after D(20). Thus on any interval a single line costs at most $CZ$ in this upper estimate by D(21),(27), even if it changes status. A line still inactive may have a much larger negative integral.

We first show
$$
 M(v)\ge k/Z^C . \tag{6}
$$
Go backwards to $a$ while $M\le R M(v)$ with $R=Z^{C_1}$. In D(25) each already active line at the incoming endpoint $v$ costs at most $C+\theta\log R+\log(1+v-a)$. Indeed divide the reciprocal in (5) by the terminal multiplier, using the bounded initial background, starting at hit if later than $a$. Pre-hit parts have bounded upper cost. There are at least $q_*$ inactive lines, each costing at most $C-c(v-a)$. In particular the lines activating at $v$ give this saving on the incoming interval. If $M(v)<c q_* /(4R)$, the integral of $2M$ uses at most half the inactive saving. The remaining time cost per line is at most $\sup_{h\ge0}(\log(1+h)-cq_*h/(2k))\le C+\log(k/q_*)$. A reverse contact would therefore imply $(1-\theta)\log R\le C+\log(k/q_*)+o(1)$, impossible for sufficiently large fixed $C_1$. A reverse jump changes the log by $o(1)$ and fits the same slack. Without contact the initial $M\asymp k$ contradicts the assumed smallness. This proves (6).

Put $D_0=k^{.96}$ and $u=v+D_0$. Both $u$ and freeze precede the first late start by the first gap, since $t_h\le T+O(Z+\sqrt k)$ and $k/Y^{100}+D_0+Y^4=o(k/Z)$. Throughout $[v,u]$,
$$
 M(t)\ge c k/(1+D_0)^{1+G_0}. \tag{7}
$$
Set $D'=1+D_0$. Below $k/D'$ start at the last downward crossing, available by (6). Then $\int M\le k$ and $M\le k/D'$ after the crossing. With $X=\log(k/(D'M(t)))$, each learned log ratio in D(25) costs at most $C+\log D'+\theta X$ by (5) from the crossing or hit. Inactive and waiting upper costs are bounded. Hence $X\le C+\log D'+\theta X$, up to negligible crossing errors. Since $1/(1-\theta)=G_0$, this gives (7).

For $s\ge v$ put $D(s)=k^\theta+\int_v^s M^\theta$, $E=M^\theta/D$, $B_{\mathcal P}=\sum_{\mathcal P} b_i$ and $R_{\mathcal P}=M+B_{\mathcal P}$. By (7),
$$
 D(u)/k^\theta\gtrsim D_0^{1-(1+G_0)\theta}\gg k^{.65}, \tag{8}
$$
since $.96(1-(1+G_0)\theta)>.70$. We claim until the first late start that
$$
 \max_{\mathcal P} b_i\le C R_{\mathcal P}/k\qquad(s\ge u). \tag{9}
$$
Take $w$ with $D(w)=k^\theta k^{.55}$. All of $\mathcal P$ have hit by $w$, since $D(v+C\sqrt k)\le C'k^\theta(1+\sqrt k)$ and D(44) gives the waiting deadline. For $i\in\mathcal P$ put $a_i^\circ=\max(v,\sigma_i)$ with hit time $\sigma_i$, and $h_i=M(a_i^\circ)^\theta/b_i(a_i^\circ)$. For $s\ge w$, (5) gives
$$
 b_i(s)/E(s)\asymp D(s)/(h_i+D(s)). \tag{10}
$$
The omitted part of $D$ is $O(k^\theta(1+\sqrt k))$.

Fix a small constant $\delta>0$. If $B_{\mathcal P}\ge\delta k E$ anywhere from $w$ on, monotonicity of the right side of (10) gives $B_{\mathcal P}\gtrsim\delta k E$ there and forever after. This proves (9) on that part. Work now before any such event, so in particular $B_{\mathcal P}(w)<\delta k E(w)$. At most $C\delta k$ indices have $h_i\le D(w)$, including all still waiting at $v$ by the hit floor. For the others (5) gives $\int_v^w b_i\le C D(w)/h_i$. For the exceptional indices integrate only after $a_i^\circ$, using $C\log(1+D(w)/h_i)=O(\log k)$ by (7) and $b_i\le C$. Thus
$$
 \sum_{i\in\mathcal P}\int_{a_i^\circ}^w b_i\le C k+C\delta k\log k . \tag{11}
$$
In D(25) on any $[a,b]\subset[v,w]$, the lines outside $\mathcal P$ cost at most $Cq_* Z=o(k)$ in total. On $\mathcal P$ use (5) after hit and the bounded upper cost before hit. Extending the signed term $-2\theta\int l$ to the parts before hit costs at most $C\delta k\log k$ in total, since (7) bounds every signed integral of $l$ here by $O(\log k)$. Moving this term to the left gives coefficient $k+1/2-\theta|\mathcal P|\asymp k$ on $-2\int l$. Consequently
$$
 -\frac{2}{G_0}\int_a^b l\le C+C\delta\log k+\frac Ck\int_a^b M . \tag{12}
$$
On intervals after $w$ before the event the same inequality holds with $C\delta\int_a^b E$ in place of $C\delta\log k$. Constants here are independent of $\delta$.

Set $F=kE/M$. Its log increment is $-(2/G_0)\int l-\int E+o(1)$. On excursions $F\ge C_2$ with $C_2$ sufficiently large, $CM/k\le E/4$. Since $F(v)=(k/M(v))^{1/G_0}$, (6) and (12) give $\log_+ F(w)\le O(\log Z)+C\delta\log k+C$. On the later excursions the log gain is at most $C-\frac12\int E$ for small $\delta$. If there is no event by $u$, then $\int_w^u E=\log(D(u)/D(w))\ge .09\log k$. Choose $\delta$ small enough to absorb the earlier cost, using $\log Z=o(\log k)$. Either this saving applies throughout $[w,u]$ or the last high excursion starts at bounded height. Thus $F(u)$ and all later values before the event are bounded. Together with (10) this proves (9), with the same argument on either side of a cut.

Next $R_{\mathcal P}(u)>k^{.01}$. Otherwise every $b_i(u)$ in $\mathcal P$ is at most $Ck^{-.99}$ by (9). Work backwards towards $v$ while $M\le R M(u)$, now for fixed large $R$. From any learned start $a$ back to $a_i^\circ$ we get $b_i(a)\le C R^\theta b_i(u)(1+D_0 b_i(a))$ by (5). Absorb the last term since $D_0 k^{-.99}=o(1)$. The upper cost in D(25) per such line is at most $C+\theta\log R$, including any waiting part. The other lines cost at most $Cq_* Z$, and $2\int M\le2R D_0 k^{.01}=o(k)$. This excludes contact for large $R$ as in (6), contradicting (6) at $v$.

On every subinterval between $u$ and the first start the suffix contributes exactly $-2m\,\mathrm{duration}-2(k-p)\int l$ in D(25). Use (5) for $\mathcal P$ and the upper cost $Cq_*Z$ for $O\setminus\mathcal P$. Thus
$$
 (p+1/2-\theta|\mathcal P|)\int l\ge\int(m-M-\theta B_{\mathcal P})-Ck . \tag{13}
$$
On a terminal excursion $R_{\mathcal P}\le c' m$ this gives $\int l\ge c m\,\mathrm{duration}/k-C$ for sufficiently small $c'$. The half log change of $M$ is bounded below by a negative constant, as is that of each $b_i$ in $\mathcal P$ by $\theta\int(l-b_i)+(2G_0)^{-1}\Delta\log p_i+o(1)$ and (9), decreasing $c'$ if necessary. Sum the resulting lower bounds from the crossing, using $m\le\kappa^2 Z=o(k^{.01})$. Hence $R_{\mathcal P}\ge c_* m$ at the first start.

To obtain the other first-start bounds, use the last $k/(3Z^3)$ units, available since $t_h\le T+O(Z+\sqrt k)$ and the first gap is at least $k/Z$. By D(58) somewhere in their first half
$$
 |M-m|+k(\max b_i+\max|p_i-a_i|+|l|)\le C Z^4. \tag{14}
$$
On every subinterval from that point to the start D(37) with only the waiting weight $m$ omitted gives $\int l\le C+Cm\,\mathrm{duration}/k\le C$. Thus $L\le CZ^4$, $\max b_i\le CZ^4/k$ by D(14),(21). The old pole equation is A(14), with nonpole mass $R_\nu$, moments $m_i$ on old axes and $\eta_i=p_i-a_i$. The centre $l/2$ and leaves $\eta_i$ sum to $m-R_\nu$ up to negligible error. Subtract the equilibrium with centre $\ell/2$, leaves $\ell/G_0$, $\ell=(m-R_\nu)/(p/G_0+1/2)$. The total forcing in sum norm is $Z^{O(1)}$ since $|R_\nu'|\le CR_\nu$ and $\sum m_i\le R_\nu$. The homogeneous transport has rates $4p_i,2G_0p_i$ out of and into the centre for each leaf. It contracts zero sums in one unit by a fixed factor as in A(20), since the centre retains at least $c/k$ in the second half from every unit column and each leaf then receives at least $c'/k$. Hence sum norm stays $Z^{O(1)}$. Centre damping $ck$ and individual leaf damping $c$ with input $O(\max m_i)$ give $k(|l|+\max|\eta_i|)\le Z^{O(1)}$. Thus at this start $k\max_O b_i/L\le Z^5$, $k\max_{\mathcal P} b_i/L\le C$ and $M\ge e^{-CZ}$.

### Fixed classes and Gaussian marks

Keep the old assignments. The remaining law $\nu$ of mass $R_\nu$ consists of the retained prefix background (the core) and its unassigned remainder $\mathcal B$, subject to the exclusions below. All memberships ignore temporary assignments in later windows. The core is defined by the prefix box, initial score cut, survival of the deterministic prefix tests and the raw prefix tests below, followed only by cuts on marks at their own starts. In particular its membership never tests a current trajectory against an actual temporary cap. The remaining unassigned prefix tails form $\mathcal B$ before the additional exclusions. All tests preserve reflections and complementary rotations. Use $T_\varnothing=1$. At a start record incoming values before the new mark cut, then use the restricted law for that window. In gap and window comparisons include this cut as a jump. If its removed mass is $D$, the changes of $R_\nu,L,L_\chi$ are at most $D$, those of the weighted numerators with weight $q_i^2$ at most $2Y^5D$ on the core, and $v_i$ is continuous since its equation uses the full law. A centred projected norm changes by at most $\sqrt b D$. Thus even after all fixed size losses these jumps fit any prescribed inverse power of $Z$ by the exclusion bounds below. Use slack of a factor two in the input norm at a cut. The first raw exclusions are covered in the same way. We use A(9) to A(13), with the following precise conventions. On gaps and at starts and exits write
$$
\begin{gathered}
 r^2=1-|u_I|^2,\quad L=\int r^2d\nu,\quad m_i=\int u_i^2d\nu\ (i\in O),\quad B_o=\sum_O m_i,\\
 v_i(0)=b_i^0/M^0,\quad (\log v_i)'=-2d_i,\quad
 d_i=\int u_i^2dM_f-a_i,\quad
 f_0=\lambda^2=(1+\sum_O v_i)^{-1},\quad f_i=f_0v_i,\\
 M=Lf_0,\qquad b_i=Lf_i,\qquad B_*=\sum_O b_i,\qquad
 L_\chi=\int_{\rm core}\chi r^2d\nu .
\end{gathered} \tag{15}
$$
Zero here denotes the first late start and superscript zero uses the actual prefix moments. Thereafter $M,b_i$ are proxies. Use the same definitions of $B_{\mathcal P},R_{\mathcal P}$ with the proxies. At the first start $L$ agrees with the prefix mass up to negligible absolute errors, since the added tails and the omitted waiting trace are negligible. Thus the proxies inherit the bounds after (14) with slack, by their common scaling. Continue $v_i$ even in windows. The full deterministic $d_i$ differs from $m_i+\eta_i$ by negligible chord and discard errors. For the indicators $\chi_i={\bf1}_{1/2\le |q_i|\le2}$ the fractions $L_{\chi_i}/L$ start above a common constant. Indeed write $N_0=\sum a_i$. On a survivor, log subtraction in D(14),(40) gives squared length multiplier comparable to $(M+\sum b_jq_j^2)/N_0$ up to negligible later shares. This is at most $CY^5L/N_0$ by the score cut. For the lower bound write $b_j\asymp \mathfrak r b_j^0/(1+zb_j^0)$ as after D(58), now with superscript zero denoting freeze values in this argument only. For the rational weights $w_j=b_j^0/(1+zb_j^0)$ the ratio $\sum w_j/\max w_j$ is at least its freeze value, since each $w_j/\max w_j$ is nondecreasing. The actual ratio is comparable to this one. It is therefore $\gtrsim Y^{80}$. Use the matching dyadic freeze test (zero for $z<1$, using $b_j^0\le C$) to obtain $\sum b_jq_j^2\gtrsim\sum b_j$. Thus the multiplier is at least $cL/N_0$. The initial Gaussian probability of each indicator is a fixed positive number and the union of score, grid, freeze and raw failures has probability $o(1)$ uniformly in the indicator. Integrating the lower bound proves the assertion. The upper bound with $Y^5$ suffices for all density estimates. The marginal of $\mathcal B$ on future marks is initially bounded by $e^{-J_0/3}$ times their uncut Gaussian law.

Call a bound of the form $Z^C$ a size bound. At starts and exits and on gaps we require size bounds on
$$
 L,\ L^{-1},\ R_\nu,\ k\max f_i,\ k(|l|+\max|\eta_i|),\quad
 \max_i L/L_{\chi_i},
 \qquad \lambda\ge e^{-CZ}. \tag{16}
$$
In particular test $k\max_O f_i\le Z^{30}$ and $k\max_{\mathcal P} f_i\le C$ with slack in the latter constant. Test also the following estimates, writing $T_I=\min(1,\min_{i\in I}(1-u_i^2))$ and $\rho_O$ for the largest old chord.
$$
\begin{aligned}
 |u_i|/y&=\sqrt{v_i}|q_i|\exp(O(Y^{-8})) &&\text{on the core},\\
 |u_i|/y&\ge\sqrt{v_i}|q_i|\exp(-O(Y^{-8})-w_i),\quad
 w_i\ge0,\quad\sum w_i=O(Z^2) &&\text{on }\mathcal B,\\
 \rho_O+\int_{\mathcal B}T_I\,d\nu&\le e^{-J_0/6}.
\end{aligned} \tag{17}
$$
The integral bound holds also with an extra event on still unused marks and its Gaussian probability on the right. During a window this statement uses the axes following the current piece and $T_{I\cup N_a}$. The core ratio test is continued with the actual log changes during the window. We test the lower comparison on $\mathcal B$ in the same way, with $w_i$ allowed to depend on the label and the bound on their sum uniform in the label. We require (16) only at the stated endpoints and on gaps, not for a changing outside mass in the middle of a window. We allow a loss $CZ$ in the exponential budget per step. Initial log errors are $O(Y^{-10})$ by D(40),(41), since on $\mathcal B$ the additional adverse own terms are bounded in sum by $C\int\max(p_i-a_i)_+=O(Z)$. For the late intervals we add errors to these comparisons.

On both classes impose the following raw tests using only prefix marks. Require $\max_O q_i^2\le k^{.01}$ and $\sum_{j\in O}q_j^2\le2p$. On a mesh of width $k^{-40}$ covering the remaining interval of length at most $K^{40}$ require the following bounds at half tolerance
$$
 \left|\sum_O \min(f_i,k^{-.95})c_i(q_i^2-1)\right|\le k^{-.12},
 \qquad c_i=1\ \text{or}\ d_i/\max(k^{-4},\max_O |d_i|). \tag{18}
$$
Indeed the coefficients have squared sum at most $k^{-.95}$. D(45) with either sign and parameter $k^{.4}$ gives probability at most $2\exp(-k^{.28}/2+O(k^{-.15}))$. The mesh has $\exp(O(Z))$ points, absorbed by this bound. The other failures are also $O(e^{-k^c})$. Derivatives of full moments are $O(k^2)$, normalized coefficients are $O(k^6)$ Lipschitz and $|(\log f_i)'|\le Ck$, so the tests hold throughout. The core density costs at most a polynomial in $Z$ at the first start. On $\mathcal B$ split the prefix charge at level $k^{c/2}$, using the probability below and the saved exponential above. Thus raw exclusions cost $O(e^{-k^{c'}})$ with the future event factor as well. On the size tests clipping is inactive. Multiplying $(y^2+|u_O|^2)/y^2$ by $f_0$, the lower sum loss is at most $2k^{.01}\max f_i\sum w_i$. This is $O(k^{.01}Z^{32}/k)=o(Y^{-12})$, also allowing a factor two on the size tests during a window by the log change estimates below. Hence, with $r_0^2=y^2+|u_O|^2$,
$$
 y/r_0=(1+O(Y^{-8}))\lambda,\quad u_i^2/r_0^2\le C Y^5 f_i
 \quad\text{on the core},\qquad y/r_0\le(1+O(Y^{-8}))\lambda\quad\text{on }\mathcal B . \tag{19}
$$
On gaps $r_0/r$ differs from one negligibly by D(10).

### Independence at each start

Consider an as yet unused suffix starting with date $t_a$ of weight $a$. On the original boxes, at its start $s_*$,
$$
 u_i/y=q_i e^{a_i(s_*-t_i)}(1+O(e^{-cY^4})) \quad(t_i\ge t_a). \tag{20}
$$
Integrate D(8) as at the first approach, keeping the distance to the individual date. After the prefix start use D(10) on the original boxes. For $t\le s_*$ this bounds $\sqrt{S_f B_i}$ there by $\exp(CZ-(t_i-t))$ plus negligible discards. Its integral from the prefix start costs $\exp(CZ-(t_i-s_*))$ plus negligible terms even over $K^{40}$. The nonlinear teacher error on a tested row has the same upper bound by integrating the squared ratio. Before the prefix start the first-unit error is exponentially small in $x$ and the remaining integrals use the individual date as well. Here $t_i-s_*\ge Y^4/\kappa^2$, so all these errors fit (20).

On the core compare with the row started with all these unused marks zero, renormalized with the same initial squared length, in the same full field. Through the first unit the comparison errors are at most $K^{50}(1+k+x)^C e^{-x/2}$ as in D(66). Subsequently the forcing on earlier directions, their log ratios and log mass is at most $e^{CZ-(t_a-t)}$. We give the amplification estimate because a factor polynomial in $k$ at every window without decay would be too expensive.

From time one to the prefix start, $S_f\le Ck$ by D(9) and all earlier ratios have joint norm at most $k^{-15}$ by choice of $F_0$. Reconstruction and the $Ck$ Lipschitz bound on divided rates in D(66) give coefficient at most $1/4$ in maximum log differences. Through the prefix and its extension use log ratios of prefix coordinates to $y$, stopping at discrepancy $.01$. Along interpolation the prefix squares are $O(Y^{-75})$ by the retained estimates. A unit log variation changes each normalized coordinate by at most twice its modulus and has norm at most two. The paired ambient quotient of a source $v$, with other dot product $z$, is
$$
 \tfrac12 v_i^2\int_{-1}^1 J''(z+\tau u_i v_i)\,d\tau . \tag{21}
$$
When both endpoint arguments are within $1/2$, variation costs $Cv_i^2(|z|+|u_iv_i|)$ by $J'''(z)=O(|z|)$ there. On assigned poles the arguments are uniformly small. On background signs the expected absolute dot product is $o(1)$ and the exceptional probability testing both signs is $O(e^{-cY^{75}})$ by the maximum square. For the complementary quotient reflect along the fixed meridian, first excluding sources with absolute meridian projection $>d^{-1/4}$ of mass $O(k/\sqrt d)$. On exceptional pairs and unassigned tails use the global divided Lipschitz bound per unit mass from D(6),(66), pairing the signs before applying it. These are derivative estimates at each point, requiring no differentiation of a cutoff. Since axial moments are bounded, the integrated source derivative is $o(1)$ in this metric, and own teacher variation costs $C u_i^2$. Include intervening late ratios of norm $\le k^{-15}$ with weight $k^{-6}$ on their maximum log differences. Their feedback costs $Ck k^{-15}k^6$ and their weighted equations cost $O(k^{-5})$. This improves the coefficient to at most $1/4$.

After the prefix use D(66)'s normalized completed-plus-complement distance with the same weighted logs on intervening unlearned coordinates. Include the current piece in the distance from the beginning of its window. A switch costs at most a polynomial by reconstruction. On gaps the reduced full norm is $o(1)$ by the exit estimates below and D(7). The restricted Hessian is $o(1)$ uniformly in dimension. Indeed along a great circle in a two-plane the contribution of a unit source to the Lipschitz constant of the second derivative is at most $C$ times its squared projection on the plane, by the series below projection $1/2$ and D(6) otherwise. The total is bounded by the covariance estimate from the quadratic tensor. The field value is $o(1)$ by pairing, so symmetric second differences at step the cube root of the norm give the assertion. Centred waiting teachers vanish on the restriction. Thus outside windows the coefficient is again $\le1/4$ by D(66). In windows bounded covariance below gives a bounded coefficient, including the weighted logs of any still small coordinates.

For forcing time $v$ and any intermediate endpoint $u\le s_*$ each earlier window meeting $[v,u]$ has its whole following gap in $[v,s_*]$. Its duration and the $O(Z)$ switch cost are uniformly little-oh of that gap by the spacing chosen below. Summing over disjoint gaps gives amplification at most $e^{CZ}\exp((u-v)/4+(s_*-v)/4)$. Convolution gives $O(e^{-cY^4})$ for terminal distance and integrated distance, also for log mass by another integration with coefficient $Ck$ and no feedback. The first-unit term remains exponentially small in $x$ since $s_*\le x/2$ and $Z=o(x)$. This proves the stopped comparisons, including the log test through the prefix.

Consequently on the core any class cut on the reference path and past marks has joint mass marginal on current and future marks equal to a constant times their product Gaussian law to relative $O(e^{-cY^4})$ on the boxes, also after restricting by an old indicator. Indeed the old grid and raw tests use deterministic coefficients from the full law and only prefix marks. Earlier core mark cuts involve only past marks. Integrate the pointwise mass comparison over these past variables and the complement. This gives a relative estimate even on tiny classes. On $\mathcal B$ we use only weighted domination, never this relative assertion. Cut core marks at $Z^u$ per coordinate only at their own start. Cut all such large marks on $\mathcal B$ at the first start using its unweighted domination. Keep original boxes on old assignments. Since $Z^u\ll e^{49Z}$, these exclusions cost $O(k^2e^{-Z^{2u}/2})$ on creation. Later growth is estimated below. On $\mathcal B$ use actual cap cuts and weighted domination with an extra future event. In particular no independence of actual assignment decisions is needed.

### Reduction on a window

Write $N_a$ for the arriving set of $n$ lines. Prescribe input centred norm $\le Z^{-d_0}$ on $I$ for $\nu$ with the true weights, zero on the empty set. Put $\sigma=d_0/100$. Temporarily assign previous poles on $I$ at chord $\le Z^{-d_0/8}$ and take as principal the core with $|u_I|\le Z^{-d_0/8}$, using reference directions on the core. Write $\mu$ for $\nu$ off the temporary assignments, and call its other rows ordinary. By A(4), $|{\bf1}_{u_i^2>1/2}-u_i^2|\le2u_i^2(1-u_i^2)$ gives summed mass error and squared chord or off-cap projection at most $C\sqrt{|I|}Z^{-d_0}$. Markov's inequality at half the cutoff and the reference comparison show that ordinary mass, summed pole mass errors and discrepancy of principal mass from $L$ are at most $Z^{-d_0/2}$ for large $d_0$. Ordinary mass from $\mathcal B$ costs at most $CZ^{d_0/4}$ times its weighted budget. The corresponding bounds on mark densities follow from the preceding comparisons.

Use $z_N=u_{N_a}$, $r_N^2=1-|z_N|^2$ and the centred projected field
$$
 h_N(z)=\int J(z\cdot v_{N_a})d\mu(v)-a\sum_{j\in N_a}J(z_j),\qquad a=a_{\rm first}. \tag{22}
$$
Freeze $L,\lambda$ at the start. Take a size bound $Z^v$ for $R_\nu$, a fixed power of $Z$ for duration and $\sigma$ much larger than these exponents, the cut exponent and all required accuracies. Test previous chords, individual mass errors and $\int |u_I|^2d\mu$ at $Z^{-\sigma}$, old geometry and weighted mass as above with $T_{I\cup N_a}$, $|l|+\max|\eta_i|\le k^{-.8}$, changes in old log ratios at $k^{-.2}$, and individual new second moments at a sufficiently large constant. The following estimates hold up to any first contact.

The full reduced norm before restoring the new teachers is small at entry. Indeed collapse old poles with cost $Ck\rho_O+C\sqrt k\max|\eta_i|$ in centred norm and add $|l|/2$ for the mean. For $\nu$ conditioning on $I$ loses squared norm at most
$C R_\nu^{3/2}\sqrt{\max m_i+S_f/(d-k)+B_W}$ by subtracting kernel double integrals and Cauchy-Schwarz, where $B_W$ is waiting trace. Restoring the new teachers gives energy $O(n)$ by D(7), so $\sum_{N_a}(B_i-a_i)^2\le Cn$ throughout. This suffices for bounded $n$. For growing $n$ the individual test is improved by the calculation below. Hence fields through second derivatives are bounded by D(6).

Old squares on the core are $\le k^{-.98}$, on $\mathcal B$ at most $T_{I\cup N_a}$. Thus after collapsing old assignments D(8) gives change in old log ratios bounded by duration times $C(\max|\eta_i|+\max\sqrt{R_\nu m_i}+k^2\rho_O+k/\sqrt{d-k})=o(k^{-.2})$. The old equations are
$$
 p_i'=2p_i(l-G_0\eta_i-m_i+e_i),\qquad
 |e_i|\le C\int u_i^4d\nu+O(k^2\rho_O)+\text{negligible} \tag{23}
$$
by $2J(t)=t^2+O(t^4)$ as in A(14). The same centre and leaf argument as at the first start, with all late weight in place of $m$, gives a size bound for $k(|l|+\max|\eta_i|+\max m_i)$ since $m_i\le CY^5 f_i R_\nu+$ negligible using incoming $f_i$. Changes of $\log v_i,\log\lambda$ cost $k^{-1+o(1)}$.

Omitting components of $\mu$ in value costs
$C\sqrt{R_\nu(\max m_i+Z^{-\sigma}+S_f/(d-k)+B_W)}$ by covariance, with only strictly later axes in $B_W$. Second differences at step $Z^{-\sigma/7}$ on this part cost
$O(Z^{v/2-\sigma/2+2\sigma/7}+Z^{v-\sigma/7})$ plus terms with a strict power saving in $k$, by D(6). Collapsing old and previous assignments costs their chords times their masses through order two, and pole discrepancies cost their maximum times a constant. Include the mean separately. Since $|a_i-a|\le2\kappa^4 W/x$ on this piece, the comparison error is $O(Z^{-\sigma/10})$ through order two after deleting strictly later centred teachers. Reflection and integration from the equators give this error also for divided spherical velocities. For $r_N$ average the outside log rates with weights $u_j^2/r_N^2$. Later teachers cost $O(|u_{\rm later}|^2/y^2)$ there. Thus the outside shares divided by $r_N$ have negligible log changes except for individual later coordinates.

Put $s=t-t_a+a^{-1}\log\lambda$, $\Delta_i=t_i-t_a$ and $K=L+n+2$ locally. For current marks $q$ we have, when $|q|e^{as}$ is small and $ne^{2as}\ll1$,
$$
 u_i/r_N=f q_i e^{a(s-\Delta_i)}
 \exp O((|q|^2+K^2)e^{2as}+Z^{-\sigma/11}),\qquad
 f=y(s_*)/(\lambda r_N(s_*)). \tag{24}
$$
Here $f=1+O(Y^{-8})$ on principal rows and $f\le1+O(Y^{-8})$ throughout $\mu$. Indeed use A(15) with the offsets, since replacing $a_i$ in the exponent costs $O(W(Y^4+|\log\lambda|+W)/x)=k^{-1+o(1)}$ on approach. In the initial ratio the factor $\lambda$ cancels against the time translation before estimating relative errors. The projected student quotient is nonnegative. The trial bound $C|q|e^{as}$ integrates the nonlinear teacher excess to $O(|q|^2 e^{2as})$ and likewise bounds log mass change apart from integrated outer errors. After first crossing of a small fixed threshold the remaining duration costs $O(1+\log_+(|q|e^{as}))$. Thus the upper mass multiplier is $C(1+|q|e^{as})^C$, yielding trace $\le CK^2 e^{2as}$ by Gaussian integration. At small ratio the student quotient costs $C\int v_i^2d\mu$ by pairing, proving the relative formula. For large $K$ use this trace estimate only up to $s_0=-F_1h/a$, where it is $O(K^{2-2F_1})$. The integrated Gaussian multiplier bounds the mass there and earlier by $CK$ since $ne^{2as}\le1$. For the compact case the energy estimate already bounds each covariance and the tilt bounds mass up to a fixed negative time, followed by bounded rates on a fixed interval. To choose the common covariance stop in the large calculation, first take a fixed bound strictly above the scalar drift bounds for $b_i+p_i$ with rate errors at most one and total injections at most one, and above the small-residual bounds on local descent. These scalar bounds use only $a\le\kappa^2$. With this stop fixed, the approach constants and the threshold for large $K$ can be chosen. Below that threshold only the bounded-count compact argument is needed, with its own energy bound. Test $R_\nu$ with slack above the resulting fixed powers. On the clock the background mass is $M_c+\sum b_i=O(K)$, the inserted mass is $O(n)$ and unassigned mass is bounded by the charge. Previous caps add $O(|I|)$ on their mass tests. The local length bound below then improves the same mass test through exit.

### Entry for bounded incoming mass

**Lemma 2.** Normalize a common arriving weight $a$ to one by dividing masses and fields by $a$ and multiplying translated time by $a$. Let $1\le n\le6$. Use the reflected positive ball measures of G Section 2, the definitions of $J,Q,f,B_i,F_i,D_i,H_i$ in G(8), and the labelled path and incoming conditions G(9),(10) with $c=0$, no old equations and arbitrary incoming mass $\rho\in[\rho_-,\rho_+]\subset(0,\infty)$ in place of $N$. The measure is finite with mass bounded on compact time intervals. Use the centred energy below in place of the mean-retaining energy in G(8). Require the solution on $(-\infty,T_0]$ only. The offsets lie in $[0,\kappa^2 W]$. Energy is the centred tensor energy in G(14). For every $\epsilon_0>0$ there is a finite $T_0$, uniform in these data and the solution, by which $E<\epsilon_0$ at some time in $[0,T_0]$.

**Proof.** In this statement $c$ is identically zero by definition. There is no mass constraint G(7) and the law need only exist up to the asserted horizon. We need the estimates only on finite intervals. Energy starts at $nb/2$, dissipation $\mathcal D=\int(4f^2+|\nabla_s f|^2)d\nu$ has bounded integral, and G(15) to G(16) and the uniform field bounds there follow from the same degree-two term. On negative time G(49),(53) with $c=0$ give the polynomial Gaussian tilt, $R(0)\le C$ and $\int_{-\infty}^0 B_i\le C$, where $R$ here is ball mass. Indeed the integral of the quadratic bound for $f$ up to $-1-\log(2+|g|)$ is bounded and the rest costs $O(1+\log(2+|g|))$. On positive time $|R'|\le4\int |f|\le C$.

G Lemma 5 holds with $c=0$ at small dissipation, uniformly even without a total mass bound. For clarity, in its contradiction proof start directly at the polar compactness paragraph after G(28). The measures $|v|^2d\nu$ are bounded. The divided kernel extends to radius zero by the quadratic term, the fields converge through two lifted derivatives and dissipation forces critical zeros on the positive-radius support. The atom in radius at zero has diagonal moments $b'_j$ satisfying $b'_jF_j^2=0$ by G(29). If $b'_i>0$, then $H_i\ge(\alpha-1)b'_i>0$. Otherwise the maximum-coordinate proof G(21) to G(27) gives $H_i\ge0$ with equality only at a unit pair of mass one. The additional quadratic source has zero $i$-derivative and favourable sign in G(27). Absence gives $H_i=\alpha$. A cutoff mass at most $1/2$ excludes equality, proving the uniform strict bound. This uses neither compactness of unweighted masses nor G(17) for a varying old system. The proof of G Lemma 6, G(30) to G(34), now applies verbatim with $c=0$. In particular $\varphi_i(z)\ge D_i/b$ near one and its integral along any path there is at least $-C$ on every subinterval, by the bounded primitive and total dissipation.

Take $G_i=\int_0^t D_i$, and $r_i,b_{ij},M_t$ as in G(18), with $b_{ij}=b_{ij}^{\alpha}$, $\alpha=\pi/2$. Thus $r_i(t)=\max_{0\le v\le t}G_i(v)$ and $b_{ij}(t)=\max_{0\le v\le t}(r_j(v)-\alpha r_i(v))$. For any fixed small $\epsilon>0$, use G Lemma 8 with $u_i=L_i=0$ and horizon $T$ large. The proof of G Lemma 10 gives, **on every prefix** $t\le T$,
$$
 4b r_i(t)\le\sum_{j\ne i} b_{ij}(t)+4b\epsilon T+C_\epsilon(1+\log T). \tag{25}
$$
Indeed in G(59) take a fixed large axial bin depending on $\epsilon$ and the offset bound. The integrated $B_i$ bound and G(40),G(60) ensure G(42). Indeed for $g_i\in[z_*,z_*+1]$ and $|g_j|\le\Delta_j(t)/4$ as in G(42), G(49) bounds the transverse integral up to zero by $O(1)$. Integrating G(40) gives $W(p_i(0))\ge\log z_*-\tau_i-C$, so $z_*$ is independent of the horizon. The transverse widths are constant multiples of $T^{-4}\exp(-b_{ij}(t)/b)$. Independence, the lower mass bound and the two-sided tilt give the mass bound for the bin as in G(62), and $R\le C(1+T)$ suffices in G(43). In particular one pays for the **differences** of running maxima. Since $b_{ij}^{\alpha}\le b_{ij}^{157/100}$ and $4b>57/25$, G Lemma 7 applies, padding by zeros if necessary.

Finally we have
$$
 \sum_iG_i(T)=2\int_0^T E(t)\,dt+[R(T)-R(0)]/4. \tag{26}
$$
It follows from $2E=-\int f\,d\nu+\sum D_i$ and $R'=4\int f\,d\nu$. If entry failed, $nM_T\ge2\epsilon_0T-C$, contrary to G Lemma 7 by first taking $\epsilon$ small and then $T$ large. This proves the assertion. No energy gap at infinite time is required. $\square$

For $1\le n\le6$ and $L$ in a compact subinterval of $(0,\infty)$ take any sequence failing to enter a prescribed small A(4) neighbourhood. Pass to limits of $n,a,\Delta_i,L$. In time $as$ the incoming mass is $\lim L/a$, offsets $\lim a\Delta_i$. Use Lemma 2 with energy level strictly inside the desired neighbourhood after rescaling. Through its fixed horizon the trace bound on negative time and bounded rates thereafter bound the mass independently of the size tests. Take joint weak limits of marks, lifted paths and log mass multipliers relative to the starting law, first on compact mark sets and time intervals, then diagonally to the left. Equicontinuity follows from the field bounds. The polynomial tilt gives uniform integrability on each such interval, and ordinary rows disappear. Finite nets and D(6) give uniform convergence of fields and gradients, hence the limiting characteristic equations. At $s=-U$ the relative ratio errors and log mass changes on bounded marks are $O((|q|^2+K^2)e^{-2aU})+o(1)$. Thus the limiting paths have positive complementary length and the incoming asymptotes and mass identity of G(10). For a given field and mark there is only one incoming path. On the negative tail in ratio coordinates the linear part in normalized time is the identity and the derivative of the remainder is $O_q(e^{2as})$ by Taylor expansion and the trace bound. Subtract two paths, divide their difference by $e^{as}$ and integrate from minus infinity. Ordinary uniqueness then continues the path and its mass is determined by integration. This yields exactly the labelled law of Lemma 2. The bounded kernel and mass tails give energy convergence, contradicting failed entry. On every incoming indicator a small fixed ball of marks retains a fixed positive fraction at arbitrarily small new angle through entry by the same negative-time estimate and bounded rates. All constants here are uniform on the compact mass interval.

### Entry when $L$ is large

Suppose $K=L+n+2$ is sufficiently large and $L\ge cK$ with fixed $c>0$. Write $h=\log K$. Constants in this calculation may depend on $c,W$. Here $K\le Z^{O(1)}$, so $Y^{-8}=o(h^{-20})$ uniformly and outer errors can be required smaller than any specified inverse power of $K$. We prove entry with $w_b\le K^{-30}$ and a summable estimate for the actual mass left outside the new axes.

Start at $s_0=-F_1h/a$. Keep a fixed background of principal rows with every score $s_i=q_i^2/2<h^5$. Use the other rows of $\mu$ as tails, eligible for insertion if $|q|\le K^2$. No upper raw sum cut is needed on the background because its complementary moment alone will be comparable to $K$. Put
$$
 M_c=\int_{\rm bg}r_N^2d\mu,\quad b_i^c=\int_{\rm bg}u_i^2d\mu,\quad
 L_c=M_c+\sum b_i^c,\qquad V=\int_{\rm bg}J_4(z_N\cdot v_{N_a})d\mu(v) \tag{27}
$$
with $J_4(v)=J(v)-v^2/2$. Within this calculation write $b_i,p_i$ for $b_i^c$ and the inserted mass on the new axis, $d_i=b_i+p_i-a$, and $G(v)=J_4'(v)/v$ as in D(5). Use activation $b_i=1/4$, hit $p_i\ge.1$, and insert on any active axis through the last hit, even on a learned line. On the grid $K^{-6}$ use D(42) on incoming tails at threshold $J_c=D_c h$ with the lift
$$
 u_i=\sqrt{b_i} y_i/\mathcal Z,\quad r_N=\sqrt{M_c}y_o/\mathcal Z,\qquad
 \mathcal Z^2=M_c y_o^2+\sum b_i y_i^2,\quad \mathcal Z(s_0)=\sqrt{M_c(s_0)}. \tag{28}
$$
Test through the last hit with deadline $C'\sqrt K$ after each activation. Charge mass at first insertion or current truncation on each tail, testing total charge $\le e^{-10J_c}$ and inserted chords $\le e^{-J_c/2}$. These bounds include ordinary tails, whose prefactor is made sufficiently small by $d_0$. Test moment and retained component rate errors separately at $h^{-10}$ in supremum and absolute integral. The incoming estimates, Gaussian tails and relative product law give
$$
 M_c(s_0)=(1+o(h^{-20}))L,\quad
 b_i(s_0)=(1+o(h^{-20}))L e^{-2F_1h-2a\Delta_i}. \tag{29}
$$
Indeed the score loss in each second moment costs $O(K(1+h^5)e^{-h^5})$, and on $|q|\le K^2$ the approach errors apart from incoming normalization cost $O((K^4+K^2)e^{-2F_1h}+Z^{-\sigma/11})$. On $|q|\le K^2$ the initial lift moduli are $1+o(h^{-20})$ on the complement and $(1+o(h^{-20}))f|q_i|$ on new axes. This includes the whole background for large $K$. Outside this box use only the Gaussian tilt and crude mass growth as in the upper charge estimate. For principal labels absorb $f=1+O(Y^{-8})$ into the initial relative error in (29) and the lift estimates. Keep the actual multiplier for physical mass changes. All little-oh estimates in the large calculation are uniform as the lower threshold for $K$ tends to infinity and $Z$ is sufficiently large, with $K\le Z^C$ for a fixed $C$. For bounded $K$ above the chosen threshold use the resulting fixed strict inequalities.

The represented field is $\sum d_i u_i^2/2-\sum(a-p_i)J_4(u_i)+V$. The log rate of the physical outside length is
$$
 \mathcal C=\sum_i(a-p_i)(2J_4(u_i)-u_iJ_4'(u_i))-2V+z_N\cdot\partial V \tag{30}
$$
up to representation errors, by cancellation of the quadratic terms. On a new coordinate add $-d_i+(a-p_i)G(u_i)-\partial_i V/u_i$. As in D(13),(14),(40) the half log rates of $M_c,b_i,p_i$ therefore have main parts $0,-d_i,G_0(a-p_i)-b_i$, with pole error $-2V(e_i)$ apart from representation errors. Choose $\mathcal Z'/\mathcal Z$ to cancel the common angular subtraction. Then
$$
 (\log |y_i|)'=(a-p_i)G(u_i)+\epsilon_i,\quad
 (\log y_o)'=\epsilon_o,\quad
 (\log(\sqrt{r_z}/\mathcal Z))'=\mathcal C+\text{representation errors}. \tag{31}
$$
The $\epsilon$ terms subtract the moment errors and include $-\partial_iV/u_i$ on new axes. Representation errors here include the outer errors and cost $O(K e^{-J_c/2}+e^{-10J_c}+Z^{-\sigma/10})$ by D(6) and reflection.

On the tests $M_c\asymp K$ and $b_i,p_i\le C$ by negative drift and the jump bound. This improves the individual covariance test. Inactive $b_i$ grow at positive log speed with integral $O(1)$ and activate by $\Delta_i+O_{F_1}(h)$. The active sum has a positive floor by drift below $.25$, as does the waiting background. While $0<p_i\le.1$ the log ratio $p_i/b_i$ increases at speed bounded below with favourable jumps. Thus $\int_{\rm waiting}p_i\le C$ by backward integration and after hit $p_i\ge c'$ by the sum floor and the ratio on excursions. Subtracting $1/G_0$ times the pole log equation from the background equation and integrating as in D(21),(22) with zero mean gives, from any learned time $v$,
$$
 b_i(t)\asymp [b_i(v)^{-1}+t-v]^{-1},\qquad
 \int_{\rm learned}(b_i+|a-p_i|)=O(h). \tag{32}
$$
The second estimate follows by exponential damping of the pole deviation with input $O(b_i+|f_i^p|)$ and the jumps, where $f_i^p$ denotes pole error. The common maximum of positive pole excess has integral $O(h^{-10})$ or smaller by the nonpositive $-b_i-2V(e_i)$ and summed injections.

Here are details closing the rate estimates. On retained rows half log subtraction gives physical squares relative to incoming mass comparable to $b_i q_i^2/L,M_c/L$ respectively. Hence the length squared multiplier is bounded below, $u_i^2\le Ch^5 b_i/K$, and mixed moments cost $Cb_i b_j/K$ by using one lower length bound in the denominator and Gaussian fourth moments. D(15) then gives on every test
$$
 0\le \partial_iV/u_i\le C b_i \max b_j/K+CK e^{-c'K/h^5}. \tag{33}
$$
At the pole use $Cb_i^2/K$ plus the same remainder. On retained rows $|\mathcal C|\le Ch^{10}\sum b_i^2/K^2$ plus the remainder. Thus all rate errors and the divided lift errors on eligible labels are $O(h^{10}/K)$ plus representation and exponential errors, improving the tests even integrated over $O_{F_1}(h)+C'\sqrt K$. Constants in the upper moment bounds are independent of $C'$.

The lift denominator squared is at least $c'K$. Up to $b_i=e^{-C_{\rm pre}h}$ doubling the initial modulus costs at most $CK^{5-C_{\rm pre}}$ times the horizon in nonlinear log gain, so choose $C_{\rm pre}>15$. From there to activation costs $O(C_{\rm pre}h)$ independently of $F_1$. Learned gains cost $O(h)$ in logs and losses use the positive excess estimate. Hence at first cutoff $\max |y_i|=e^{J_c}$ the witness is active and keeps $\mathcal Z\ge e^{J_c-O(h)}$ by the reciprocal estimate. Smaller competitors below $e^{J_c/2}$ at cutoff remain within twice their moduli by their negligible squares. At insertion let $i$ be the axis selected by D(42), possibly different from the first cutoff witness. Then $|y_i|\ge e^{J_c}$ and all competitor ratios to $|y_i|$ are at most $e^{-J_c}$. From insertion onward use $i$ as the reference axis. It is active, loses only a bounded factor in modulus by the positive excess and error estimates, and has $b_i\ge e^{-O(h)}$ by the waiting floor and (32). On the doubled logarithmic tolerance $e^{-.9J_c}$ their squares are $\le e^{-1.8J_c+O(h)}$, improving the ratios by the lift equations and giving chord $\le e^{-.8J_c}$.

**The waiting time.** Write $\mathcal T_i(v)=\int_{\{t\le v\,\colon\,i\text{ actively waiting}\}}(a-p_i)b_i/L_c$. For small fixed $\zeta>0$, integer $j$ in $h^5\le j\le K/h^{14}$, and through waiting at $t\ge v$,
$$
 \mathcal T_i(v)>(1+\zeta)3/(2j)
 \quad\Longrightarrow\quad 4\beta a(t-v)\le j+O_\zeta(h^4). \tag{34}
$$
Indeed take a principal bin $s_i\in[j,j+1]$ with other scores $\le10h$ and transverse raw sums $M_c+\sum_{j'\ne i} b_{j'}q_{j'}^2$ within small fixed relative tolerance $\varepsilon$ of $L_c$ throughout. Failure on the other marks is $o(1)$ conditionally by D(45), since $\sum b_i^2\le CK$, $L_c\gtrsim K$, there are polynomially many grid sides and rates are bounded between them. The bin has mass $\ge e^{-j-O(h)}$. Transverse doubling costs $O(h/\sqrt K+h^{-10})$, so $\mathcal Z^2-b_i y_i^2=(1\pm2\varepsilon)L_c$. The reciprocal identity D(46) reads
$$
 (3/y_i^2)'=-6G(u_i)(a-p_i)b_i/(u_i^2 \mathcal Z^2)-2\epsilon_i(3/y_i^2). \tag{35}
$$
The integrating factor is $1+O(h^{-10})$. Before activation the decrement is $O(1/K)$ and crossing a small fixed square $\rho$ would give terminal reciprocal $O(1/K)$ against initial $\gtrsim h^{14}/K$. During active waiting up to crossing the decrement is at least $(1-o(1))(1-\rho)/(1+2\varepsilon)$ times the clock. Choose this above $1/(1+\zeta)$. At crossing $y_i^2\gtrsim K$, so the reciprocal reaches dominance within bounded time and positive log growth forces insertion within $O(J_c+h)$ more, if still waiting. Before insertion $\int u_i^2=O(J_c+h)$ by the lift equation, D(5) and the failed preceding grid test. Transverse fourth powers cost $O(h^2/\sqrt K)$. Since $\mathcal C\ge-C\sum u_i^4$ and $\mathcal Z^2\gtrsim K$, log mass loss is $O(J_c+h)$. After insertion subtract the log background rate from log mass rate to get $4\beta(a-p_i)$ up to bounded integrated loss. Use the waiting floor and $\int_{\rm waiting}p_i\le C$. Comparison with bounded pole mass gives the implication, also if the delay exhausts the interval. Taking $j=\lceil\sqrt K\rceil$ forces the deadline by the lower clock speed $c'/K$.

**The upper charge.** Rows with $|q|>K^2$ cost negligibly by the incoming tilt and crude log gain $O_{F_1}(h+\sqrt K)$. The same holds for any failure of the full raw sum $M_c+\sum b_i q_i^2=(1\pm\varepsilon)L_c$ by the grid estimate $K^{O(1)}e^{-c_\varepsilon K}$. These are upper estimates only and do not remove any bin from insertion. For counted scores $s_i\ge h^5$ let $w$ be the sum of their integer parts. Its level costs at most $C e^{-(1-\zeta')w}$ times the incoming prefactor by the exponential moment at $1-\zeta'$ bounded by $(1+C_{\zeta'}e^{-\zeta'h^5})^n$. Use crude growth also for $w\ge K/h^{15}$. With no counted score only ordinary tails remain and doubling gives polynomial gain independently of $D_c$.

For the other levels $\mathcal Z^2/f^2\ge(1-3\varepsilon)L_c$ by the raw sum, small integrated positive pole excess and $f\le1+O(Y^{-8})$. Uncounted moduli stay below twice their initial upper bounds by doubling. Up to cutoff the common positive correction costs $O(1)$ in integral by the paired estimate and positive pole excess. Hence log mass gain is $O(J_c+h)$ by the lift. After cutoff only counted lines active there with modulus at least $e^{J_c/2}$ can matter. The integral of the maximum negative part of $d_i$ on this fixed active set is bounded, since
$d_i'/2=-(b_i+G_0p_i)d_i+(G_0-1)p_i b_i$ apart from integrably small errors and favourable jumps. Learned fourth-power terms cost $O(h)$ per counted index.

For a remaining waiting line use first passage by cutoff of square $\rho_A$ or modulus $e^{J_c/2}$. The adjusted reciprocal $3f^2/y_i^2$ starts at $(1+o(1))3/(2s_i)$ and ends at most $C/(\rho_A K)+Ce^{-J_c}$. Preactivation costs $O(1/K)$ and the other decrement is at most $(1+o(1))(1+C\rho_A)/(1-3\varepsilon)$ times the clock by D(5). Thus the clock is at least $(1-\zeta)3/(2s_i)$ with sufficiently small tolerances. Apply the waiting implication at $\lceil(1+4\zeta)s_i\rceil$, which fits and has $(1-\zeta)(1+4\zeta)>1+\zeta$.

Outside square $1-\gamma$ the term $4\beta a u_i^4$ saves a factor $(1-\gamma)^2$. At first entry after cutoff a competing active waiting modulus has ratio $\le C\sqrt\gamma$ by the waiting floors. On twice that bound the log ratio derivative is $\le(C'\gamma-.9/6)u_i^2+|\epsilon_i|+|\epsilon_j|$, improving the bound even on cap exits for small $\gamma$. After a competitor hits it gains at most $O(h)$ in log. Already learned competitors have ratio at most $e^{O(h)}$ by the reciprocal floor, and inactive competitors are negligible by the cutoff argument. The cap modulus starts there at least $e^{J_c-O(h)}$ by the witness and grows by at least $.9\int u_i^2/6-O(h^{-10})$ in log. Thus assignment or hit occurs within $O(J_c+h)$ more integrated square, including the last partial grid. Total log gain is at most
$$
 (1-\gamma)^2(1+4\zeta)\sum_{\rm counted}s_i+
 O_\zeta((h^4+J_c)\#\mathrm{counted}+J_c+h). \tag{36}
$$
Choose $\gamma$ first, then $\zeta$ for strict saving, then $\zeta'$ below half the saving. Since $\#\mathrm{counted}\le w/(h^5-1)$, summation gives $o(e^{-10J_c})$ for principal tails and at most a polynomial times each ordinary prefactor. The bounds apply with any extra future event since all witnesses for the upper charge involve only incoming marks. They include proposed insertions on the incoming side. This closes the tests by continuity between grid points and the improved jump and chord bounds at each grid.

**Extension.** Freeze at last hit and extend through $K^{80}$ units with common maximum error test $h^{-5}$ pointwise and in integral. On available prefixes also stop inserted chords and remaining unassigned tail mass at $e^{-J_c/3}$. Thus their field errors cost $O(K e^{-J_c/3})$ before integration, which fits the rate test for sufficiently large $D_c$. The same reciprocal from freeze gives $\max b_i\le C/(1+t)$ in elapsed time, and damping gives $\int\max|p_i-a|=O(h)$. The complementary floor and retained comparison give maximum square $Ch^5\max b_i/K$. Thus by D(15) the rate errors are bounded by $Ch^5(\max b_i+\max|p_i-a|)/K$ plus representation and sign remainders. These improve the tests. The projected field through second derivatives costs $O(h)$ in integral by covariance and pole cancellation, giving polynomial growth of unassigned mass and inserted chords. Allow $e^{-J_c/3}$ for both here. Choose $D_c$ above these polynomial losses and the preactivation and learned losses, then $F_1$ large. In the last half select a point with maximum moments and deviations $O(h K^{-80})$. By the covariance Frobenius estimate from D(7) the residual norm is at most $CKh K^{-80}$ plus negligible errors, hence $\le K^{-30}$. The new angle on retained rows is at most $K^{-12}$.

For later use the absolute change of log physical outside square on each retained row through selection is bounded by
$$
 C n h^{10}K^{-3/2}+O(K^{-10})+O(Z^{-q'}) \tag{37}
$$
for any fixed prescribed outer precision $q'$. Indeed the quadratic cancellation above leaves $Ch^{10}\sum b_i^2(1+|a-p_i|)/K^2$ by the paired bound with bounded peak moment. Each $\int b_i^2=O(1+\sqrt K)$ by preactivation, deadline and the integrable squared reciprocal. The incoming approach on the clock box costs $O(K^{-10})$ by increasing $F_1$. The physical quantity uses actual starting mass, so the relative error in $f$ never multiplies $L$ in this estimate.

### Local descent and the change of outside mass

Fix output exponent $d_1$. Continue the new projection until its norm is at most $\epsilon=Z^{-2d_1-10}$, stopping immediately if possible. Above this level the row error $O(Z^{v/2-\sigma/10})$ is $o(n^{-1/4}\epsilon^{3/2})$, so $(w_N^2/2)'\le-g^2/2$. Integrating as in A(17) gives
$$
 \mathrm{duration}\le C\sqrt n/\epsilon,\qquad
 \int g\le C n^{1/4}\sqrt{w_b},\qquad
 \int w_N^{4/3}\le C\sqrt n\,w_b^{1/3}. \tag{38}
$$
The last two quantities in (38) are bounded. The length in the $L^2$ space of physical rows on the fixed labels of $\mu$ is bounded by $\int g$ plus the integrated $L^2$ velocity error. In particular this bounds the change in the square root of total mass. The unused direction outside the lift has negligible rotation on the good labels by the divided estimates and later ratio bound. This bounds growth of the square root of mass. Before local descent mass was bounded on the negative approach by the tilt, then by bounded rates for compact entry or $O(K)$ from the clock estimates. Hence the required mass power is independent of descent accuracy. At small $\phi=\arcsin|z_N|$, A(5) gives outward speed at most $C(g+w_N^{4/3}+Z^{-\sigma/10})\phi$. Also $h_N\le C(g+w_N^{4/3})+C\phi\partial_\phi h_N$ there by the mixed powers and the degree two and four terms in the pure covariance as in A(17). Integration of $\phi\phi'$ bounds additional log mass loss by a constant times the two integrals plus the entering angle squared and integrated errors. Thus small-angle subclasses retain a fixed fraction.

We detail the simultaneous geometry bounds.

* On previous caps the arriving ratios to the pole start bounded by $C\lambda |q_i|e^{a_i(s_*-t_i)}$ times the actual chord, and on old caps omit $\lambda$ and allow the original boxes $|q_i|\le e^{49Z}$. The linear rate is bounded above by $a$ on approach. At compact entry the remaining gain to entry is bounded. In the clock the linear gain from $s_0$ to any later point is $\le C\sqrt{b_i(t)/b_i(s_0)}$ by the background log equation and the nonnegative excess student quotient. Thus the exponential seed cancels. On local descent the linear rate is $\le Cg$ by A(4). Own nonlinear corrections integrate negligibly on the chord tests. Other outside ratios change negligibly except for later components controlled by D(10). This gives at most a size factor on previous chords and $e^{O(Z)}/\lambda$ on old chords, a log cost $O(Z)$ since $|\log\lambda|\le CZ$. The cancellation on previous caps uses (19) also for $\mathcal B$.
* On principal rows the previous square costs $CZ^{-d_0/4}R_\nu$ by the outside shares. On ordinary rows use the upper mass bound through compact entry or the clock charge to insertion or truncation. After insertion the transverse square is bounded by the squared chord. More precisely the chord bound holds relative to the insertion chord up to polynomial factors by the lift ratio argument (all activation times lie within $O_{F_1}(h)$ and $b_i(s_0)^{-1}$ is polynomial). The common physical correction has bounded positive integral before freeze and the outside components have zero other projected physical rate. Each transverse new component gains at most a polynomial by background subtraction and the negligible own correction. Thus mass times squared chord costs at most a polynomial times insertion mass even when the axial mass later becomes large. Extension costs a polynomial. Through local descent use mass times squared pole angle truncated at a fixed small radius. Inside a new cap its upper log rate is $C(g+w_N^{4/3}+Z^{-\sigma/10})$ by A(5),(16), outside use A(5) on mass. This controls the previous projection and $T_{I\cup N_a}$, including on $\mathcal B$. Rows on previous caps use actual chords there. Every estimate on $\mathcal B$ thus carries the future event factor by integration of the mark bounds. In the clock, inserted principal failures also cost $\le K^{-10}$ in transverse mass at selection by the summed charge and chord estimate, taking $D_c$ above the extension losses. For inserted principal rows the squared chord to the assigned pole at selection is $\le e^{-2J_c/3}$ and total inserted mass is $O(K)$. Retained principal background rows instead have small new projection.
* Previous mass errors are damped individually with forcing $O(|l|+\int |u_I|^2d\mu+Z^{O(1)}\rho_I^2+k^2\rho_O)$, $\rho_I$ the maximum previous chord, by stationarity at the poles in both arguments as in A(14). Indeed the preceding estimates give $\rho_I\le Z^{-d_0/8+O(1)}$ and $\int |u_I|^2d\mu\le Z^{-d_0/4+O(1)}+Z^{-d_0/2+O(1)}$ plus negligible terms. Here the losses in the exponents are fixed before $d_0$. Thus the forcing is $o(Z^{-\sigma})$ and individual damping improves the mass tests. In the first two items all incoming powers lost to the duration, cut and mass can be paid with $\sigma$ sufficiently large. Comparing the projected norm on $I\cup N_a$ with $w_N$ costs at most $CR_\nu^{3/2}(\int |u_I|^2d\mu)^{1/2}$ in squared norm for conditioning $\mu$, plus polynomial times previous chords and summed mass errors in norm. Restore true weights at cost $O(\sqrt n W/x)$. Hence the enlarged centred norm is at most $Z^{-d_1}$, and the full reduced norm is $o(1)$ by the entry comparison with the enlarged axes. All assertions hold on stopped intervals, including charge bounds before the proposed last insertion.

Write $L^+,L_\chi^+$ for the outgoing quantities. With $\varepsilon=Z^{-q}$ for any fixed sufficiently large $q$, large $K$ and $L\ge cK$ give
$$
 |L^+-L|\le C n K^{-1/3}+\varepsilon,\qquad
 L_\chi^+\ge(1-C n K^{-4/3})L_\chi-\varepsilon \tag{39}
$$
for each old indicator. Indeed previous caps contribute only squared chords at either end. Ordinary rows have negligible initial mass and outgoing transverse cost. Principal clock failures cost $O(K^{-20})$ relatively at entrance on every indicator by the Gaussian law and score restriction. Their outgoing unassigned mass and inserted transverse contributions are $O(K^{-10})$ at selection. For retained rows use (37), removing the previous shares at negligible cost. The absolute change during local descent is bounded by twice the largest square root of mass times path length, $O(\sqrt K n^{1/4}K^{-15})$ plus outer errors. For the relative lower bound drop failures at exit and use the small-angle estimate with initial angle $\le K^{-12}$, costing $O(K^{-4})$ or less in log loss, including the outside square. Multiplication of the retained relative error by $L\asymp K$ gives the asserted absolute power. For compact entry with bounded count the small-ball argument gives $L^+\gtrsim L$, $L_\chi^+\gtrsim L_\chi$ for fractions bounded below, with bounded upper mass. Constants here may depend on the compact interval.

### Gaps up to $kZ^r$ units

On a gap use $\tau=m\ge1$, $A_I=\sum_I a_i$. In time bounds $r$ in an exponent denotes a large fixed number, distinct from directional length. Write $P_Z$ for fixed powers from the size tests, allowed to increase in estimates. Use the preceding size and geometry tests with slack, $\int(|l|+\max|\eta_i|+\max m_i)\le C_4 Z$ and centred norm at most $Z^{-d_1/2}$ allowing the shift below. The full reduced norm stays small by D(7),(10), hence full covariance and field are bounded independently of size powers. For given $q,r$ take $d_1$ sufficiently large. Geometric and discard terms called negligible below can be taken smaller than $e^{-C'Z}$ for any fixed $C'$ using the margins and exponential budgets.

Use A(18) to A(24) with
$$
 \ell={\tau+A_I-R_\nu+B_o/G_0\over p/G_0+1/2},\qquad
 c_*=-\ell/2,\qquad a_i'=a_i-c_*/b\quad(i\in I). \tag{40}
$$
Here $w,g,Q$ refer to the shifted centred problem on $\nu$ on $I$, and $w_I$ is its unshifted norm. The norm shift costs $C\sqrt{|I|}|\ell|$. The combined mean and small field equal $h+c_*(1-\sum_I J(u_i)/b)+(\ell-l)/2$. We specify the estimates needed with these scales and nonidentical old coordinates.

1. Put $a_s=P_Z/k$ for an upper error scale. A(19) uses only $v_i^2\le\omega r_v^2$ on core sources, $\omega=P_Z/k$, and $\int_{\mathcal B} r_v\,d\nu$ negligible by Cauchy-Schwarz. Indeed with $z=u_I$, $s=z\cdot v_I$, $t=u_O\cdot v_O$ and $D'=1-|s|\ge(r^2+r_v^2)/2$, the old sign variance is $\le\omega r^2r_v^2$, and the exceptional probability $|t|>D'/2$ is $O(e^{-c/\omega})$. On the rest cancellation of the linear term costs $C\omega r^2r_v^2/\sqrt{D'}$ in value. The lifted gradient costs $Ca_s r|z|$ after integration by A(19). For the old divided derivative subtract $v_i^2$ in the paired formula. The excess is bounded by $Cv_i^2(s^2+t_+^2+t_-^2)/\sqrt{D'}$ on the good signs, with $t_\pm$ the two sign choices. The first term integrates to $C\omega\int r_v|v_I|^2\le C\omega\sqrt{Q\int|v_I|^2}$ and the others to $C\omega^2 R_\nu$. Exceptional pairs cost their mass by D(8). This gives error $Ca_s(\sqrt Q+a_s)$ in the quotient and controls rotation after subtracting the off-block average.
2. Centre the old equations at $\ell/2,(\ell-m_i)/G_0$ as in A(20). The fourth power errors are $\le P_Z/k^2$ individually. Total forcing is $P_Z(g+a_s)$, since $|R_\nu'|+\sum|m_i'|$ has that bound by row Cauchy-Schwarz and A(19). Individually $|m_i'|\le(P_Z/k)(g+a_s)$ up to negligible terms by using $2(u_i/r)^2 r r'$ for the lifted contribution, the rotation bound and the weighted remainder estimate. The unit contraction, centre damping $ck$ and leaf damping $c$ give
$$
\begin{aligned}
 |\ell'|&\le a_s(g+a_s),\qquad
 |l-\ell|\le a_s e^{-ct}+a_s K_c*g+a_s^2,\quad K_c(t)=e^{-ct}+k e^{-ckt},\\
 |l-\ell|+\max|\eta_i-(\ell-m_i)/G_0|&\le a_s e^{-ct}+k^{-1}Z^{-q'}
\end{aligned} \tag{41}
$$
for any fixed $q'$ by increasing $d_1$, since $g\le C\sqrt{R_\nu}w$. Time is elapsed from exit, convolution is causal and the transient needs only entering powers.
3. In A(23) angular and radial costs are $Ca_s(\sqrt Q\,g+wQ)$, the remaining mean costs $P_Z|l-\ell|g$ and moving targets $P_Z w|\ell'|$. Add memory $\mathcal M=C_5 a_s^2(\int_{\cdot}^{\infty}K_c)*g^2$ with constant enlarged $a_s$ and large $C_5$. Its derivative absorbs the convolution square since $(K_c*g)^2\le C K_c*g^2$. Thus A(24) gives, with $W_1^2=w^2+2\mathcal M$,
$$
 (W_1^2/2)'\le-c(g^2+\mathcal M)+P_Z(k^{-1}w^2+k^{-2}w+k^{-2}e^{-ct}+k^{-4}). \tag{42}
$$
Through $Z^2$ units Gronwall gives $\sup W_1+\|g\|_2\le P_Z Z^{-d_1}+k^{-1+o(1)}$. Thereafter above $k^{-.9}$ the adverse terms are absorbed by $g^2+\mathcal M\gtrsim |I|^{-1/2} W_1^3$ by A(4). Integrate as in A(17). Below that level there is no return, and integration over at most $kZ^r$ gives $\int g^2\le k^{-1.8+o(1)}$ there. Consequently
$$
 \int(g+w^{4/3})\le P_Z Z^{-d_1/3}+k^{-.2+o(1)},\qquad
 w_I(t)\le {C\sqrt{|I|}\over t-Z^2}+2k^{-.9}+P_Z/k\quad(t>Z^2). \tag{43}
$$
This estimate does not require reaching the small floor.
4. A(25) now continues the old log tests. The quotient error integrates to $\le Z^r P_Z(Z^{-d_1/4}+k^{-c})$, the core own cost to $P_Z Z/k$, and the adverse own terms on $\mathcal B$ sum to $C\int\max|\eta_i|$. For A(26) the error before division in differentiating the physical $r^2$ moment is at most
$$
 C(\sqrt Q\,g+wQ+a_s Q+a_s^2)+\text{negligible}. \tag{44}
$$
Indeed use A(6) for the small field, A(19) for angular costs and subtract the sign variance term in the radial part. For $|z|\le1/2$ the remainder costs $C\mathbb E(t^2s^2+t^4)$ with the sign notation above, $\mathbb E t^4\le3\omega^2 r^4r_v^4$. Elsewhere use A(19) times $r^2$. Replacing $r^2$ by one in the quadratic costs $Ca_s Q$. Old fourth powers use the core maximum and weighted budget. Thus
$(\log L)'/2=l-\sum d_i m_i/L+e_L$ with $\int|e_L|\le Z^{-q'}$ at will. The absolute moment error also has this accuracy with fixed label weights bounded by $2Y^5$, after increasing $d_1$.

**Gaussian replacement and integrated bounds.** Before replacing moments, apply A(5),(16) to the projection on $O\cup I$, keeping the mean separately. The absolute centred pole values cost $C(\max|\eta_i|+\max m_i)$ on $O$ and $C(g+w^{4/3}+|\ell|)$ on $I$ plus negligible terms. Their integral is $O(Z)$ by the provisional tests and centre estimate. This gives a log mass gain at most $CZ$ on good labels by A(5). Thus the core density as a marginal against the original Gaussian marks is at most $\exp(k^{o(1)})$ times Gaussian density. Indeed up to first start use the survivor bound, then bounded rates on windows of total duration a fixed power of $Z$, and $O(Z)$ log cost per gap, including the long portions proved below.

At any fixed time use the deterministic signs $\epsilon_i=\operatorname{sign}(m_i/L-f_i)$ in D(45) with coefficients $\epsilon_i f_i$, as for the raw tests. The exponential exceptional probability still beats the density, mark maximum and division by $L$. There is no union over signs or time. Sum with these signs under the integral using $u_i^2/r^2=f_i q_i^2(1+O(Y^{-8}))$ on the core. The relative errors multiply $\sum f_i q_i^2\le\sum f_i+k^{-.12}$, and the missing fraction and direct contribution from $\mathcal B$ are negligible. Together with the pointwise mesh test this gives
$$
 \sum|m_i/L-f_i|\le CY^{-8}\sum f_i+O(k^{-.1}),\qquad
 \left|\sum d_i(u_i^2/r^2-f_i)\right|\le CY^{-8}\max|d_i|+O(k^{-4}) \tag{45}
$$
with the second bound on the core. In particular $|B_o-B_*|\le CY^{-8}B_*+O(k^{-.09})$.

Using $(\log f_0)'/2=\sum f_i d_i$ and the centred leaf estimates gives
$$
\begin{aligned}
 (\log M)'/2&=l+e,\quad (\log b_i)'/2=\theta(l-m_i)+e+e_i',\\
 l&=l_0+e_0,\qquad l_0={\tau-M-\theta B_*\over p/G_0+1/2},\\
 \int(|e|+\max|e_i'|+|e_0|)&\le C Y^{-7}+\varepsilon .
\end{aligned} \tag{46}
$$
Here $e_i'$ denotes an error. For the second equation use $d_i=\theta m_i+l/G_0$ up to the centred leaf errors. For the third substitute $R_\nu=L+A_I+O(\sqrt{|I|}w_I)$ and $B_o=B_*+(B_o-B_*)$ in (40), so $-L+B_*/G_0=-M-\theta B_*$. Indeed $R_\nu-L-A_I=O(\sqrt{|I|}w_I)$ by the diagonal tensors, $B_*/k\le2\max m_i+O(k^{-1.09})$ and the first signed replacement costs $CY^{-8}\int\max|d_i|$ plus terms $o(Z^{-q'})$ for any fixed $q'$ on $kZ^r$ units. Here $ZY^{-8}\le Y^{-7}$, and the term $O(k^{-.1}L)$ in the moment sum is divided by order $k$ in the centre equation. Terms $Z^r P_Z Z^{-q'}$ are paid by increasing $q'$ before $d_1$. Applying the physical moment calculation with label weights gives
$$
 |(L_\chi/L)'|\le C(Y^{-8}\max|d_i|+k^{-4})L_\chi/L+|\epsilon_\chi|,\qquad
 \int|\epsilon_\chi|\le Z^{-q'} \tag{47}
$$
after all size losses, by the pointwise replacement. Thus the indicator fractions and $c_i^q=L_{q_i^2}/L$ change relatively by $O(Y^{-7}+\varepsilon)$ since $q_i^2\ge1/4$ on the indicator. Use $q'$ above the inverse fraction loss. In particular $m_i=(1+o(1))c_i^q(0)b_i+$ negligible.

For $b_i^\dagger=c_i^q(0)b_i$, $D_l=\exp(2\int_0^t l)$, integration as in A(30) gives
$$
 F_i/b_i^\dagger=1/b_i^\dagger(0)+2\theta\int_0^t\alpha_i F_i,
 \qquad 1/2\le\alpha_i\le2,\qquad F_i\asymp D_l^\theta . \tag{48}
$$
Here $F_i$ includes the exponential of twice the integrated errors, including the negligible additive part of $m_i$. Since $M\asymp M(0)D_l$ and the entering floor is $e^{-CZ}$, $D_l\le e^{C'Z}$ on size tests. Use the common upper formula with largest initial $b_i^\dagger$. Its integral costs $C\log(1+C\max b_i^\dagger(0)\int D_l^\theta)=O(Z)$ since $kZ^r\le k^2$. On $M\le\tau$ charge $l_-$ to $CB_*/k+|e_0|$. On $M>\tau$ charge $l_+$ to $|e_0|$ and integrate $(\log(M/\tau))_+$ for the negative part. The upper endpoint log of $M/M(0)$ now gives $\int |l|=O(Z)$, and leaf damping gives $\int\max|\eta_i|=O(Z)$. This improves the integral test using only the entering floor and errors at most one. For the size tests below we use the main drift directly. In particular no power $Z^r$ enters those bounds.

### Longer gaps

If the gap reaches $kZ^r$, the preceding estimates hold through that time. First prove the short estimates on the available interval through $kZ^r$. If more time is needed, for all subsequent sums and primitive identities use the short estimates only up to $v$ and the long estimates from $v$ onwards. On the overlap use the already established short bounds to initialize the long estimates. Choose $v$ in the last half of the first $kZ^r$ units at which
$$
 |M-\tau|+k(\max m_i+|l|+\max|\eta_i|)\le C Z^{1-r}. \tag{49}
$$
Indeed $|M-\tau|/k\le C(|l|+|e_0|+B_*/k)$ has integral $O(Z)$. At the point in (49) the full reduced norm satisfies $e_r(v)\le Z^{-r/3}/\sqrt k$ for sufficiently large $r$. To see this, condition $\nu$ on $I$ after deleting rotation and waiting terms as in D(61). In the student double integral use the sign notation of A(19). For $|s|\le1/2$ the remainder after linear cancellation costs $Ct^2$ even for $|t|>1/4$ by boundedness, hence at most $C\sum m_i^2$ in integral. For $|s|>1/2$ the sign bound gives $C(P_Z/k) r_u^2 r_v^2/\sqrt{1-|s|}$ plus negligible terms. Since $r_v^2\le2(1-|s|)$ and $|u_I|^2>1/4$, integration costs $C(P_Z/k)R_\nu Q$, where $Q\le P_Z k^{-.9}$ by the first portion. Weighted bad terms cost negligibly. Add the projected norm, mean, chords and $C\sqrt k\max|\eta_i|$ as at window entry. This proves the claimed scale.

Condition the full reduced problem on all completed axes with constant target $\tau$. Write $w_p,c_p,g_p,Q_{\rm all},U_c$ for projected norm, mean error, gradient norm, summed defects and complementary mass statistic of D(60). For $\sqrt k\,w_p$ small,
$$
 |c_p|\le C(g_p+w_p^2),\qquad g_p\ge c k^{-1/4}w_p^{3/2}. \tag{50}
$$
Indeed $Q_{\rm all}\le C\sqrt k\,w_p$ and $U_c=\tau+O(\sqrt k\,w_p)$ by D(60). The reflected set $A'=\{|z|^2\le1/2\}$ there has mass at least $1/2$. Its integrated centred feature has squared norm at most $b\iint_{A'\times A'}(z\cdot v)^2\le4b\sum D_i^2\le Cw_p^2$ by diagonal covariance, where $D_i=\int z_i^2(1-z_i^2)$. Pair with the centred residual and use Cauchy-Schwarz on the full field on $A'$. This gives the first inequality. In F(76) the mean parenthesis costs $O(\sqrt k\,w_p)$, so the resulting $C\sqrt k\,w_p^3$ absorbs and $\sqrt k\,w_p\le k^{1/4}\sqrt{w_p}$ gives the second.

By D(7),(10) the smallness persists. In the projection comparison preceding D(61) the norm and gradient errors are bounded by $Ck^3(B_W^{1/4}+(d-k)^{-1/4})$ for waiting trace $B_W$. That comparison itself uses no $k^{-10}$ smallness assumption. These errors are $o(e^{-C'Z})$ for every fixed $C'$ by the boxes, discards and $x\gg Z$. Throughout the long portion keep this precision also in A(19),(23),(25) before rounding additive errors to powers of $k^{-1}$. Indeed the complementary cost is $O(k(d-k)^{-1/8})$, the waiting ratios are $O(e^{-cY^4})$, old chords and the weighted bad mass are bounded by $e^{-J_0/6}$ and the exceptional signs cost $O(e^{-k^{1-o(1)}})$. Fixed powers, square roots and integration over a gap preserve the stated precision. Write $g_t$ for actual row speed in the full law. Above a floor $e^{-N'Z}$, $N'>100$, we have $g_t\ge c k^{-1/4}e_r^{3/2}$ and $(e_r^2/2)'\le-g_t^2/2$ by pairing gradients. Below the floor there is no return and speed is at most $C\sqrt k\, e^{-N'Z}+$ negligible by feature pairing. Thus with $s=k+t-v$, integration gives
$$
 e_r\le C\sqrt k/s+e^{-N'Z},\qquad
 \int_v^{\rm end}(g_t+|l|)\le C Z^{-r/6},\qquad
 \int_{S\le s\le2S}g_t\le C\sqrt{k/S}\quad(S\ge k). \tag{51}
$$
Indeed the remaining length from any point is at most $C k^{1/4}\sqrt{e_r}$ plus the floor cost, and the remaining integral of $e_r^2$ at most $C\sqrt k e_r$ plus that cost. Use the improved mean estimate for $l$. The integrated speed cost below the floor is at most $C\sqrt k e^{Z-N'Z}$ plus negligible terms since the full span plus approach and exit allowances is at most $2e^Z$.

On the geometry tests $B_o\le2Q_{\rm all}+$ negligible by the core maximum and $T_I$ budget. Summed diagonal errors give $\sum|\eta_i|\le C\sqrt k e_r+B_o+$ negligible. Subtracting old assignments and moments on $I$ gives $L=\tau+O(\sqrt k e_r)+$ negligible. Hence $R_\nu$ has a size bound. Each indicator fraction and $c_i^q$ changes by at most $P_Z Z^{-r/6}$ from $v$ since its numerator is a projected squared row norm with fixed weights bounded by $2Y^5$. This gives relative errors $\le\varepsilon$ for large $r$.

Test $\max f_i\le P_Z/s$ and the old log comparisons. The raw test with coefficients one gives $f_0\ge1/2$ since $B_o/L=o(1)$ and the core carries all but negligible outside mass. Thus $m_i$ is comparable to $c_i^q(v)\tau v_i$ up to negligible additive errors. By the old pole equation,
$$
 (\log v_i)'=-2\theta m_i-2l/G_0+(\log p_i)'/G_0-2e_i/G_0+\text{negligible}. \tag{52}
$$
Here $|e_i|\le P_Z/s^2+$ negligible by fourth powers. Removing the pole log, $l$ and the integrable errors gives bounded factors on every subinterval. Reciprocal comparison therefore bounds $c_i^q(v)\tau v_i$ by
$C/(1/(c_i^q(v)\tau v_i(v))+t-v)$. This improves the $f_i$ test with a power determined by entering sizes, and $\int\max m_i\le CZ$ by the common maximum formula since $\log(2+2e^Z)=O(Z)$. Leaf damping gives $\int\max|\eta_i|\le CZ$. The mixed quotient estimate of A(19) now uses $\omega=P_Z/s$, costing $(P_Z/s)(\sqrt{Q_{\rm all}}+P_Z/s)$ plus negligible terms. Its integral is $\le P_Z Z Z^{-r/6}+k^{-1+o(1)}$. In A(25) the core own cost is $\le P_Z Z/k$, the summed adverse own cost on $\mathcal B$ is $O(Z)$. These improve the log tests by choosing $r$ after the size powers. Endpoint pole logs differ on any subinterval by $O(k^{-1/2})$ from the individual diagonal errors and $m_i$ bound.

**Pole values through the whole gap.** Use the shifted problem on $I$ again. By the full diagonal bounds just obtained, $|\ell|\le C\sqrt k e_r/k+$ negligible, hence $\le C/s$. On the fixed class $|R_\nu'|+\sum|m_i'|\le C\sqrt{R_\nu}g_t$ by row Cauchy-Schwarz. Consequently $|\ell'|\le P_Z g_t/k$. In the same zero-sum transport giving A(22) the total forcing is at most $P_Z(g_t+k/s^2)$ including all fourth powers. Thus
$$
 |l-\ell|\le (P_Z/k)(e^{-c(s-k)}+K_c*(g_t+k/s^2))+\text{negligible}. \tag{53}
$$
Since $g_t\le C\sqrt k e_r+$ negligible, exponential convolution gives $|l|+\max|\eta_i|\le P_Z/s$ by centre then leaf damping. On $[S,2S]$, $S\ge k$, we have
$$
 \int (|\ell'|+|l-\ell|)\le P_Z/\sqrt{kS}. \tag{54}
$$
For $S\ge4k$ start the speed estimate at $S/2$, the earlier convolution being exponentially small, and use $1/S\le1/\sqrt{kS}$. For earlier intervals use the whole length bound.

The shifted norm $w$ is small by conditioning and removing old chords, then shifting. Before absorbing the convolution in A(23), use $a_s=P_Z/s$ on the angular and radial terms, keeping the actual centre error and target derivative. Divide by $w$, using $g\le P_Z w$, $Q\le C\sqrt{|I|}w$ and Young's inequality on $a_s\sqrt Q\,g$. By A(4),
$$
 w'\le-c |I|^{-1/2} w^2+P_Z(s^{-2}+s^{-1}w+|\ell'|+|l-\ell|)+O(e^{-N'Z/2}). \tag{55}
$$
One may use $\max(w,e^{-N'Z/2})$ throughout with the added squared floor and sufficiently small original errors. Absorb the linear term for a further $P_Z/s^2$. On the first two dyadic intervals integrate from $k$, using $w(v)\le P_Z k^{-.9}$. For $S\ge4k$ multiply by a cutoff rising quadratically from zero at $S/2$ to one at $S$, then constant. Its derivative squared divided by the cutoff is $O(S^{-2})$, so the derivative term absorbs against half the weighted quadratic with integrated cost $P_Z/S$. Thus on truncated dyadic intervals
$$
 \int_S^{2S} w^2\le P_Z\big({\bf1}_{S<4k} k^{-.9}+(kS)^{-1/2}\big),
 \qquad
 \int_S^{2S}w^{4/3}\le P_Z(k^{-.8/3}+k^{-1/3}) \tag{56}
$$
by Hölder. There are $O(Z)$ intervals, so the sum is $o(1)$ and even the integrated square-root floor costs $O(P_Z e^{Z-N'Z/2})$. To bound $\int g$ retain also $-c g^2/w$ in the divided inequality, spending only half the available dissipation. With the floored norm $\bar w$ this works below the floor as well by $g\le P_Z w$ with an extra $P_Z e^{-N'Z/2}$ error. Thus $\int_S^{2S}g^2/\bar w$ has the same upper bound $D_S$ as $\int_S^{2S}\bar w^2$. Twice applying Cauchy-Schwarz gives $\int_S^{2S}g\le S^{1/4}D_S^{3/4}$, summable with $o(1)$ cost over the gap. Since $\int|\ell|\le\int|l|+P_Z/k$, A(4) now gives the required integral of the maximum absolute centred pole value on $I$ after shift removal. On $O$ use the integrated maxima above. At the end $w_I\le k^{-.4}$ by conditioning the full residual and removing the projected old chords. Also $L=\tau+O(Z^{-r/4})$, $M\sim\tau$ by the raw sum and $B_o/L=o(1)$, using also $\sqrt k e_r\le 2Z^{-r/3}$ throughout by D(7) from (49).

On both portions of a gap these pole estimates prove the omitted transport bounds. Apply A(5) and the proof of A(16) to the projection on $O\cup I$. The adverse field is bounded by the maximum absolute pole value plus the absolute mean, and the adverse angular derivative in a pole cap by $C\phi$ times the maximum absolute centred pole value, since the nonnegative remainder in A(5) has nonnegative outward derivative there. Student omission costs negligible second derivatives by A(19)'s complementary and waiting estimates. Waiting teachers have negligible value and negligible relative chord speed since their directional length is negligible relative to $y\le\sin\phi$. Thus mass, old chords, and mass times squared angle to the nearest $I$ pole truncated at a fixed cap radius grow by at most $e^{CZ}$. The last quantity is comparable to mass times $T_I$ and the estimate holds pointwise, hence also with an extra future event. This improves the geometry tests on all prefixes.

### Induction over the pieces

Until $m$ falls below a fixed $m_0$, test the indicator fractions at half a common initial lower bound. On every gap under these tests
$$
 m_i\ge c L f_i. \tag{57}
$$
For the lower bound use core labels in the indicator and (17),(19), with waiting length negligible relative to $y$. For the comparison put $c_i(t)=\int_{\rm core}u_i^2d\nu/(Lf_i)$. This is comparable to the integral of $r^2 q_i^2$ divided by $L$, $r^2=1-|u_I|^2$. In particular
$$
 c_i\ge c,\qquad \sum_{j\in O} c_j\le C k. \tag{58}
$$
The upper bound follows from the raw test $\sum_O q_j^2\le2p$. Use only the core contribution in $c_i$, moving the additive $O(e^{-J_0/6})$ in $m_i$ from $\mathcal B$ into the log errors. Thus no division by a tiny $f_i$ is needed.

On the union of gap intervals the proxy equations on first portions and the pole log identity on long portions give
$$
 (\log v_i)'=a(t)-2\theta c_i(t)L f_0 v_i+E_i,\qquad a=-2l/G_0. \tag{59}
$$
Use zero main coefficients on windows and include the actual log changes there in the errors. Over any interval the primitive of each error is $o(1)$ by summation over at most $Z$ pieces. Indeed each first portion costs $O(Y^{-7}+\varepsilon)$, each long portion costs $O(k^{-1/2}+P_Z/k)$ by the endpoint pole logs and fourth powers, and windows cost $k^{-1+o(1)}$ each. With $D=\exp(\int a)$ reset at any gap point or window endpoint $s$, the integrating factor formula therefore gives
$$
 D(t)/v_i(t)\asymp 1/v_i(s)+2\theta\int_{[s,t]\cap\{\rm gaps\}} c_i L f_0D . \tag{60}
$$
Indeed with $U_i$ the error primitive from $s$, the derivative of $D e^{U_i}/v_i$ is $2\theta c_i M D e^{U_i}$ on gaps and zero on windows. Since $e^{U_i}=1+o(1)$ uniformly, integration gives (60). All $v_i$ are positive. Treat windows as jumps between their endpoints.

Fix $A=O$ or $\mathcal P$. If $\sum_A f_i(s)\ge c$ and $\max_A f_i(s)\le D_*/k$, $D_*\ge1$, there are at least $ck/(2D_*)$ indices in $A$ with $f_j(s)\ge c/(2k)$. Average the right side of (60) over these indices. The initial term is at most $2D_*/c$ times that for any $i\in A$. By (58) the averaged integral costs at most $C D_*$ times that for the same $i$. The harmonic-arithmetic mean inequality therefore gives $\sum_A v_j(t)\ge c' k v_i(t)/D_*^2$, hence $\max_A f_i(t)\le C D_*^2/k$ thereafter. Likewise if $\max_A v_i(s)\le C V$ and $\sum_A v_i(s)\ge c k V$, use at least $c'k$ entries of size at least $c'V$ to get $\max_A f_i(t)\le C'/k$ thereafter.

Suppose instead that $f_0\ge1/2$ at the first start. Initialize $V=\max_A v_i$ there and evolve it on gaps by
$$
 (\log V)'=a-2\theta c_{\min} M V , \tag{61}
$$
where $c_{\min}>0$ is a common lower bound in (58). Keep $V$ constant across windows. By (60), $\max_A v_i\le C V$. Stop when $\sum_A v_i\ge\delta' kV$ for small fixed $\delta'>0$. From then on the second comparison applies, also if the first such point is an outgoing endpoint. Until then suppose $L\le2(M+\sum_A b_i)$, automatic for $A=O$. On first portions (46) gives
$$
 (\log V)'\le C M/k+C\delta' M V-2\theta c_{\min}M V+C|e_0|. \tag{62}
$$
Thus for small $\delta'$ excursions above $C'/k$ gain at most the integrated error in logs on these portions. Long portions cost at most $C\int|l|=O(Z^{-r/6})$ each in positive log gain by (51). The costs are summable over at most $Z$ gaps, giving $V\le C(V(0)+1/k)$ until the stop.

Apply this first to $O$. If initially $f_0<1/2$ use the first comparison with $D_*=Z^5$. Otherwise $V(0)\le2Z^5/k$. Thus throughout $\max_O f_i\le Z^{12}/k$ for large $k$. Consequently
$$
 \sum_{O\setminus\mathcal P} f_i\le 2Z^{-988},\qquad
 \max_{\mathcal P} f_i\le C/k . \tag{63}
$$
For the second assertion repeat the argument for $\mathcal P$, using (9) at entry. If initially $f_0<1/2$, the first bound gives $\sum_{\mathcal P} f_i\ge .4$ there. Otherwise $V(0)\le C/k$ and the first bound supplies $L\le2R_{\mathcal P}$. These comparisons improve the provisional bounds on first portions. On long portions the weaker preliminary bound from (52) suffices to obtain (60), then the comparisons apply.

On first portions use (46) to obtain
$$
 R_{\mathcal P}'/2=(M+\theta B_{\mathcal P})l_0-\theta\sum_{\mathcal P} b_i m_i+\text{error},\quad
 \sum_{\mathcal P} b_i m_i\le C L^2/k \tag{64}
$$
by (63) and $B_o\le L$. Indeed $\sum_{\mathcal P} b_i m_i\le (\max_{\mathcal P} b_i) B_o$. The error divided by $R_{\mathcal P}$ costs $O(Y^{-7}+\varepsilon)$ in absolute integral. Since $R_{\mathcal P}\ge(1-2Z^{-988})L$, the main drift is nonnegative for $L\le5c_0m$ with sufficiently small fixed $c_0$. In this range $l_0\gtrsim m/k$ and $M+\theta B_{\mathcal P}\ge\theta R_{\mathcal P}$. On a terminal excursion below this level integrate the log bound for $R_{\mathcal P}$ and convert back to $L$ once. With $L(0)$ here denoting entry to the gap, we obtain
$$
 L(t)\ge e^{-C(Y^{-7}+\varepsilon+Z^{-988})}\min(L(0),4c_0m). \tag{65}
$$
Summing (46) over all of $O$ gives the same drift formula for $L$ with $B_*$ and the full sum. Its main part is nonpositive when $L\ge2m/\theta$, giving the corresponding upper barrier with the integrable errors. Include negligible cuts in these estimates. On a long portion use $L=m+o(1)$. Choose $4c_0$ smaller also than the first-start lower coefficient.

For a window $n\le m-m'\le\kappa^2 n$, with $m'$ the exact remaining weight. For $m\ge m_0$ use $L\ge2c_0m$ at starts, so $L\ge c(L+n+2)$ for fixed $c>0$. Take $m_0$ so large that (39) applies and costs at most $c_0(m-m')/2$ in $L$. Induct with lower coefficient $3c_0\exp(-Cj(Y^{-7}+\varepsilon+Z^{-988}))$ after $j$ gaps. This gives at least $2c_0m$ at starts and a fixed positive mass at a crossing to bounded nonzero $m'$. The upper bound is polynomial in $Z$ by the upper barrier and $\sum n\le Z$. In fact the first-start bound is $CZ^4$, the product of gap error factors is $1+o(1)$ and the large-window increases sum to $O(Z)$. Both the absolute log changes of $L$ on windows and the relative losses in fractions there cost in sum at most
$$
 C_{c_0}\sum_{m\ge m_0} n m^{-4/3}+o(1)\le C'_{c_0}m_0^{-1/3}+o(1). \tag{66}
$$
Integrate $s^{-4/3}$ over the disjoint weight intervals above $m_0$ and bound the single crossing term separately. Increasing $m_0$ now improves the half-fraction test. The order was fraction test, comparison constant, $c_0$, then $m_0$.

For completeness the lower bound $e^{-CZ}$ for $\lambda$ cannot be iterated with a new exponent at each gap. Use the last excursion $M\le1/4$ treating windows by jumps at exit. Long portions have $M\sim m$. On first portions with $L\ge2m/(3\theta)$ in this excursion, $B_*\ge(1-3\theta/8)L$, $l_0\le G_0\theta L/(2p)$. Equation (45) and (63) give $\sum b_i m_i\ge B_*^2/p-o(L^2/k)$. In fact the main part of $L'/2$ there is at most
$$
 \frac{\theta L^2}{p}
 \left[\frac{11G_0\theta}{16}-(1-3\theta/8)^2+o(1)\right].
$$
The bracket is strictly negative. Thus $(\log L)'\le-c L/k$ up to errors whose absolute integrals sum to $o(1)$ over the large-count gaps. Below the threshold $l_0\ge0$. Integrate $(\log(3\theta L/(2m)))_+$, charging the window jumps by the preceding sum and the telescoping log decrease of $m$ while positive. This bounds the high-range integral of $L/k$ by $O(1+\log Z)$, including the initial positive part by the size bound. Since $(l_0)_-\le CL/k$ there and vanishes elsewhere on the excursion, $\int l_-=O(1+\log Z)$. The log equation for $M$, the initial exponential floor, and the bounded total window log changes of $M$ give the fixed floor. As usual the proof runs with a provisional weaker floor. All constants in the improved exponent use the initial one and the size bounds, since the total integrated errors are $o(1)$ for any fixed provisional exponent. Individual star bounds reset after the transient by the centre and leaf estimates, using $m_i\le CY^5 L f_i+\text{negligible}$, $R_\nu=L+\sum_I a_i+O(\sqrt{|I|}w_I)$ at exits and the damped pole equations. This closes the tests without a size exponent increasing with the number of pieces.

Indeed $\sum b_i m_i\ge\sum_{\mathcal P} b_i^2-\max_{\mathcal P} b_i\sum|m_i-b_i|$, where $\sum_{\mathcal P} b_i^2\ge(B_*-2Z^{-988}L)_+^2/p$ by (63), and (45) bounds the subtracted term by $o(L^2/k)$. For the negative drift just used, $M+\theta B_*\le(\theta+3\theta/8)L$ in that range and $G_0(11\theta/8)/2<(1-3\theta/8)^2$. Below the threshold $M+\theta B_*\le1/4+2m/3<m$. Here and in the floor argument stop the excursion at the last start if the next remaining weight is zero. No threshold involving division by $m$ is used after that exit. Across every window, including the last, the changes of $\log M$ differ from those of $\log L$ by $k^{-1+o(1)}$ since $f_0$ is determined by the $v_i$. The last exit thus inherits the floor directly from (39) or compact retention. These observations include a crossing by a jump, charging the whole jump. Long portions cannot occur within that excursion. This proves a single floor exponent independently of provisional constants.

Set $N=\lceil m_0\rceil$. Once $0<m<m_0$ there are at most $N$ remaining steps and each piece has at most six members. At the first such start both $L$ and the fractions have fixed positive lower bounds. With bounded $n$ use the large calculation above a sufficiently large absolute mass threshold ($L\ge K/2$ there), and Lemma 2 with the compact transfer below it. In either case positive lower bounds persist at exit, possibly smaller by a fixed factor. For the next gap test half the new fraction bound. Applying both comparisons from (60) over the whole past with the smaller lower bound still gives (63) with a new fixed constant. The same drift proof therefore gives a fixed positive lower bound throughout the gap, decreasing $c_0$ if needed. The upper bound and the exponential floor persist by the same arguments or the single-gap integrals. Iterate only $N$ times. Thus no zero incoming mass limit is needed. The compact bounds are chosen successively on fixed positive intervals, independently of outer accuracies.

### Order of constants and end of the continuum argument

All the estimates were on available prefixes. We spell out their use together.

1. Choose prefix tests and the geometric constants in the clock first, including the cap saving before the reciprocal slack and the probability slack. Fix the fraction test, reciprocal constant, lower barrier, then large threshold $m_0$ as above. The forward bounds include the finite terminal losses. The upper barrier and summed window costs give a fixed power for $L$ independent of gap lengths. On gaps the diagonal estimate gives $R_\nu=L+A_I+O(\sqrt{|I|}w_I)$. The centre after the transient uses only these powers and $B_o$ divided by order $k$, and individual leaf bounds use $\max m_i\le CY^5 L\max f_i+$ negligible. Thus the start bounds have fixed powers, since every gap contains more than $Z^2$ units. Inside windows use the entering powers and the mass bound, then inside the following transient use the exit powers. They are never multiplied recursively over the growing number of gaps. Fix the provisional floor weaker than the single improved floor and choose the integrated maximum test with slack using that entering floor. The long estimates need only the already obtained size powers. More explicitly, on the overlap (43) and (49) give the small reduced norm at $v$ and hence the long estimates from that point. Restart the test $\max f_i\le P_Z/s$ at $v$, where $s=k$, including the overlap up to $kZ^r$. Use the already closed short estimates there to initialize the long argument. The reciprocal comparison from (52) improves this test on each available prefix from $v$, so it also supplies the bound at the end of the overlap with a power independent of $r$. The entering $v_i(v)$ are $O(Z^{12}/k)$ by (63) and the all-axis bound since $f_0(v)\ge1/2$. The lower bounds for $c_i^q(v)$ are fixed, so the common reciprocal bound uses no power depending on $r$. In (53) use $g_t\le Ck/s+$ negligible from (51). This gives $P_Z/s$ for the centre and leaves by exponential damping. Only the entering sizes determine their powers. Use (60) to recover the two bounds leading to (63). In the short estimates use one integral stop above the sum of the short and long improvements, with the provisional entering floor fixed. The improved floor uses only that the accumulated errors tend to zero for each such fixed stop.
2. Choose $q$ above fixed division and summation losses and $82$, then $r$ large for the long portion, then $d_1$ large for first portions including duration factors $Z^r$ and the requested window precision. Take all added core log errors at most $Y^{-12}$ per step. Their sum fits $Y^{-8}$ and the signed relative cost $O(Y^{-7})$ per gap is summable. The adverse budget on $\mathcal B$ and the charges to old chords and weighted mass total $O(Z^2)=o(J_0)$ in logs, including losses of $1/\lambda$. Even after multiplication by $k^{.01}\max f_i$ the adverse budget is negligible.
3. Choose a duration power covering the approach $Y^4/a+|\log\lambda|/a$, the clock including $K^{80}$, compact entry and local continuation $C\sqrt n Z^{2d_1+10}$. Fix the mass power with slack and take $u$ covering the clock boxes and so large that $Z^{2u}$ dominates $Y^4$ and the total duration of all windows plus $Z^2$. On additional discarded rows charge bounded rates in windows and $CZ$ in logs per gap by the pole transport, since original boxes are retained. The resulting mass remains $o(e^{-Y^4})$, also for the old raw exclusions. Original complementary and large ball failures use the separate crude bound. These estimates apply through any provisional stopping time.
4. Choose $d_0$ last among accuracy powers so $\sigma=d_0/100$ pays every duration, mass, mark and projection loss. The previous-cap and ordinary bounds use $Z^{-d_0/8}$ and $Z^{-d_0/2}$ before those losses. Choose $B$ above all duration powers plus ten and above $d_0+11$. At least half the designated spacing remains for the actual gap. The decay in (43) or the long-portion conclusion yields $w_I\le Z^{-d_0}$ there. The first input has empty $I$. Fix $F_0$ for the prefix approach. This order requires no backward choice repeated along the list.

Thus a first failure of any provisional bound is excluded by the strict improvements, with the incoming grid convention at jumps. The large calculation is uniform above a fixed threshold since all its improvements use fixed powers of $\log K$ against positive powers of $K$, the strict cap saving and the stated uniform outer errors. The compact argument is used only a bounded number of times.

At the last exit there are no waiting teachers. Write $R_t$ for the full normalized continuum residual. For a nonempty suffix we have
$$
 \|R_{t_e}\|=o(1),\qquad t_e\le x/2+Z^{O(1)},\qquad
 \int_0^{t_e}4\|\mathcal H\|_{C^2}\le C_G x . \tag{67}
$$
Here $C_G$ depends only on the data box. Up to the prefix start use the initial estimates of D(8) to D(11),(67),(68). Through the prefix the pointwise field bound after the approach follows from D(19),(20) and bounded background and pole moments. On gaps the reduced norm is small, so the quadratic tensor controls covariance and the mean is bounded. Restoring waiting teachers adds bounded covariance norm and zero mean. All window costs together are at most a fixed power of $Z$, hence $o(x)$ even with constants depending on the fixed list bounds. In the empty case D(68) allows the longer endpoint $O(x+k^{20})$ with the same type of integral bound.

### Uniform choice of the scale exponent

Fix $B,N$ as above. Fix $C_G$ with slack for both cases and choose a positive $\rho$ depending only on the data box so that normalized residual norm $2\rho$ gives physical loss strictly below half the local descent threshold of D(72) in both models. Seek an endpoint $t_e\le d$ with the integral bound in (67) and $\|R_{t_e}\|\le\rho$. If no fixed $\epsilon>0$ gave this conclusion eventually, for each $j$ there would be a failure with $k,d\ge j$ and a witnessing scale $\log k\le Z\le k^{1/j}$ satisfying all the other conditions, using (2). This sequence has $Z=k^{o(1)}$, contradicting (67) or D(68). Thus some fixed $\epsilon>0$ works. We may decrease it. This argument uses only deterministic continuum estimates. It requires neither a rate for the little-oh in (67) nor a choice of accuracy or width.

### Finite width and empirical training

Return to $m=\lceil d^P\rceil$ and physical loss $L$. Use the endpoint just obtained in the comparison of D(69) to D(76). We give the details of the implication to make the uniformity clear. Take
$$
\begin{gathered}
 C_8=C_G+2,\qquad C_9>2C_8+2,\qquad P_0>2C_G+C_9+12,\\
 A'=\max(A_{\rm acc},112),\qquad T_s>101+3(1+A')/2,\\
 H_{\rm err}>\max((T_s+5)/2,2+3(1+A')/4,C_G+8).
\end{gathered} \tag{68}
$$
These choices allow $P_0$ to be fixed before $W,N,B,\epsilon$ since the field constant with slack is data dependent only. Consider any path with additive velocity errors bounded by $d^{-H_{\rm err}}|z_j|$ per row and $d^{-H_{\rm err}}$ on the linear coefficient. With probability $1-o(1)$ initial mass is at most $2S_0$ by variance. Then D(70) gives $\sum|z_j|^2+|b-b_{\rm in}|\le Cd$ on available prefixes through $d^{T_s}$, omitting the coefficient when absent. Indeed pairing the residual with one controls mass, the odd residual controls coefficient displacement, and $\dot L\le-\|\nabla L\|^2/2+\|\mathfrak e\|^2/2$ bounds the rise before an increase by one by $O(d^{T_s+1-2H_{\rm err}})$.

Use D(69) on the full output space with $\ell=1,1/2$ respectively and normalized time $t=a_*\ell^2(2/\pi)s$. In the prescribed continuum residual take independent uniform directions and multiply the continuum rows by $\sqrt{\xi_j/m}$ with independent $\xi_j\sim\chi_d^2/d$. Use opposite pairs divided by $\sqrt2$ for ReLU. These are exactly the normalized Gaussian starts, and the factors persist by homogeneity. Each continuum squared length is at most $d^{C_8}$ by the field integral. Since $\mathbb E\xi_j^2\le3$, the expected integrated plus endpoint squared sampling error is $\le C(1+t_e)d^{2C_8-P}$, so with probability $1-o(1)$ it is $\le d^{C_9-P}$ since $t_e\le d$. The failure bound $C(1+d)d^{2C_8-C_9}$ is uniform and uses only the deterministic endpoint, with no union over scales or lists.

Stop normalized parameter distance $J_d$ from this prescribed path at $d^{-4}$. The prescribed field costs $4\|\mathcal H\|_{C^2}$ in the Lipschitz bound. Pairing the remaining output gradient with the displacement as in D(71) gives $-\|v\|^2+\|v\|(N_t+C(d^{1/4}J_d^{3/2}+J_d^2))$, where $v$ is the output differential applied to the displacement and $N_t$ is the sampling error norm. Completing the square, the nonlinear coefficient integrates to $o(1)$ before stopping. The perturbation costs $Cd^{-1}J_d^2+Cd^{2-2H_{\rm err}}$. Hence
$$
 \sup J_d^2\le C d^{2C_G}(d^{C_9-P}+d^{3-2H_{\rm err}})<d^{-10}. \tag{69}
$$
This excludes contact and transfers the endpoint norm with total additional error at most $N_{t_e}+C\sqrt d\,d^{-5}=o(1)$. Thus the normalized norm is at most $2\rho$ for large $d$. The argument allows separation of partners. In exact population flow parity and uniqueness as in D(69) preserve pairing with $L_{\rm ReLU}(4s)=L_{\rm abs}(s)/4$.

The local gradient inequality used in A(35), D(72) is $\|\nabla L\|\ge c k^{-3/4}L^{3/4}$ below a fixed threshold. The endpoint is inside half this level. While positive, exact descent gives $(L^{-1/2})'\ge c' k^{-3/2}$ and $-(L^{1/4})'\ge c' k^{-3/4}\|\dot\Theta\|$ in physical time. Thus loss tends to zero with finite remaining length for each problem, and at zero the path is stationary. Continuity and Gaussian full support give equality everywhere. For perturbed paths the error is at most half the gradient norm down to $d^{-A'}/2$. D(72) precludes escape and gives loss at most $d^{-A_{\rm acc}}$ throughout the final unit before $d^{T_s}$.

Finally apply the all-prefix bounds in D(73) to D(76) with $K_s>H_{\rm err}+10$ and $C_{\rm emp}>\max(2K_s+16,24+H_{\rm err})$. The observation estimate there is uniform in directions and permissible slopes. In the region $\sum|z_j|^2+|b-b_{\rm in}|\le d^4$ the residual has sum of absolute feature coefficients $O(d^4)$, so every empirical gradient error costs $Cd^{4-K_s}$ relatively on rows and absolutely on the coefficient. Both empirical inclusions are covered, with existence and continuation as in the argument of D(73) to D(76). For linear interpolation D(74) bounds changes of the population gradient over a step by $Cd^{20-C_{\rm emp}}$ in the same units at the step start, since full speed and relative row speeds are at most $d^{10}$. Radii change by a factor $1+O(d^{10-C_{\rm emp}})$ and zero rows stay zero. Thus D(75) gives the required path error up to first boundary contact, which D(70) excludes. D(76) places the indicated iterate within the final unit. The observation event is common to all these prefixes and choices, and the comparison event concerns only initialization. Both failure bounds tend to zero uniformly over the stated data, for each fixed $P$ and accuracy exponent. This proves Theorem 1. $\square$
