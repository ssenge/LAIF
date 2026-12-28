# Gradient descent for deep linear least squares

## 1. Statements and convergence estimates

Let $N,d_0,\ldots,d_N,m_0$ be positive integers. For real matrices
$$
 W_i\in\mathbb R^{d_i\times d_{i-1}},\qquad
 X\in\mathbb R^{d_0\times m_0},\qquad Y\in\mathbb R^{d_N\times m_0}
$$
consider
$$
 L(W)=\tfrac12|W_N\cdots W_1 X-Y|^2,\qquad
 W^+=W-\eta\nabla L(W).
$$
Use the Euclidean structure given by the sum of Frobenius inner products
$\langle A,B\rangle=\operatorname{tr}(A^TB)$. Write $|\cdot|$ for the resulting norm (Frobenius for one matrix), $\|\cdot\|$ for operator norm (spectral for a matrix), $+$ for the next iterate and $\Delta$ for next minus current. Put $d_x=d_0$, $d_y=d_N$ and $L_N=L$. At iteration $k$ write $\eta=\eta_k$. All schedules are prescribed. Null sets are Lebesgue null. An almost-everywhere assertion on any set $B$ allows an exceptional subset of an ambient null set, which may depend on the schedule. Write $\asymp$ for two-sided comparison by positive constants and $\sim$ for a ratio tending to one.

**Theorem 1 (depth three).** Let $N=3$ and $XX^T$ have full rank. Let $B$ be a bounded set of starts and put
$$
 L_B=\sup_B L_N,\qquad
 M_B=\frac{\sqrt{2L_B}+\|Y\|}{\sigma_{\min}(X)} .
$$
Suppose that for some $\delta>0$ and $0\le\alpha<1$,
$$
 \|W_{j+1}^TW_{j+1}-W_jW_j^T\|\le\alpha\delta
 \quad(1\le j<N)
$$
on $B$. Define
$$
 K=M_B^{2/N}+(N+1)^2\delta,\qquad
 B_\delta=2\mathrm e N K^{N-1}\|X\|^2+
 \sqrt{\mathrm e}\,N K^{N/2-1}\|XY^T\|.
$$
Assume for all $k$ that
$$
 0<\eta_k\le
 \frac{2(1-\alpha)\delta}{4L_B+(1-\alpha)\delta B_\delta}
 \tag{L}
$$
and either

1. $\eta_k=\eta$ is constant, or
2. $\eta_k\ge C/k$ for some $C>0$ and $\eta_k\to0$.

Steps are numbered from one. In case 2 the arguments below use only $\sum_k\eta_k=\infty$; the other assumptions are those of [2]. The letters $K,\alpha,\delta$ have this meaning only in Section 1, and later sections introduce their notation anew. Then almost every start in $B$ converges to a global minimizer of $L_N$.

**Theorem 2 (arbitrary data).** For any $N,X,Y$ and bounded set $B$, let $\eta_0(B)>0$ be given in Sections 1.1 and 1.2. For every schedule
$$
 0<\eta_k<\eta_0(B),\qquad \sum_k\eta_k=\infty,
$$
all starts in $B$ give bounded iterates of finite length $\sum_k|W_{k+1}-W_k|$ converging to critical points. For $N\le3$ almost every start in $B$ converges to a global minimizer.

**Theorem 3 (further cases).** Under the data, balance and step hypotheses of Theorem 1 with the indicated depth in place of three, or under the hypotheses of Theorem 2, almost every start in $B$ converges to a global minimizer in each of the following cases.

* $N=4$ and the effective target $M$ of Section 1.1 has full row or full column rank, or $N=4$ and $d_2=1$.
* At any depth, $M=0$ or all hidden widths are one.

Under the hypotheses of Theorem 1 with $N=2$ the same conclusion holds for arbitrary $M$ and widths.

The main difficulty is a nonglobal critical limit with positive semidefinite Hessian. The secant theorem in Section 2 gives a limiting direction and a subsequence on which the gradient norm is comparable to excess loss divided by distance. Section 3 compares two nearby tails after eliminating the positive Hessian directions. A negative direction in the Hessian of the leading reduced term at the limiting secant forces expansion of differences. Section 4 detects this sign using variations of the matrix product.

### 1.1. Active variables

Put $d=\operatorname{rank}X$. If $d=0$ take $M$ to have zero columns and $\eta_0=1$. The loss is constant and all assertions follow. Otherwise let $U$ have orthonormal columns spanning $\operatorname{im}X$ and set
$$
 Z=U^TX,\qquad S=ZZ^T>0,\qquad Q=Z^TS^{-1/2},\qquad M=YQ.
$$
In the physical active tuple $x=(B_1,\ldots,B_N)=(W_1U,W_2,\ldots,W_N)$ one has
$$
 L=c_X+\tfrac12|F-M|^2,\qquad
 F=B_N\cdots B_1 S^{1/2},\qquad c_X=\tfrac12|Y(I-QQ^T)|^2 .
$$
This is the orthogonal reduction of [1, Section 2]. The complementary columns are fixed and the active update is Euclidean gradient descent. Null sets of active starts lift to null sets by Fubini's theorem. For $R_*=\min(\operatorname{rank}M,d_1,\ldots,d_{N-1})$ the minimum is
$c_X+\tfrac12\sum_{j>R_*}\sigma_j(M)^2$ in decreasing singular value order [1, Section 2].

### 1.2. Uniform bounds

We may assume $B$ nonempty and $d>0$. In the full row rank setting with (L), $L_B=0$ means that all starts are stationary global minimizers. For $L_B>0$ put $\bar\eta$ equal to the right side of (L). Then
$$
 \bar\eta B_\delta=2-\frac{8L_B}{4L_B+(1-\alpha)\delta B_\delta}<2 .
$$
For $N\ge2$ use [2, Theorem 2.4 and Proposition 3.4] under precisely the full row rank, balance and schedule assumptions above. The right side of [2, (2.8)] is computed from the starting loss. It decreases when this loss or $B_\delta$ increases, and $B_\delta$ increases with $M_B$. So (L) implies [2, (2.8)] for every start in $B$. Thus the iterates are bounded, converge to a critical point and satisfy $\|W_j(k)\|^2\le K$. The proof of [2, Proposition 3.4], in the estimates from [2, (3.15)] to [2, (3.18)], shows moreover that $\|D^2L\|\le B_\delta$ on every step segment and that the loss drop is at least $(1-\eta B_\delta/2)\eta|\nabla L|^2$. The active transformation is orthogonal here. Thus at each possible limit $q$ we have $\bar\eta\|D^2L(q)\|<2$ by continuity. For $N=1$ the constant Hessian has norm $\|X\|^2\le B_\delta/(2\mathrm e)$, giving the same estimates on the Hessian and loss drop directly. Convergence in this case follows in Section 1.4.

For the arbitrary data setting of Theorem 2 take $T\ge1$ bounding the norm of the starting tuples in $B$. Define
$$
 s=\|S^{1/2}\|,\quad E=1+c_X+\tfrac12(sT^N+|M|)^2,\quad
 D=2T^2+1,\quad J=(\sqrt{2E}+|M|)\|S^{-1/2}\|.
$$
With $n_0=d$ and $n_i=d_i$ for $i>0$, set
$$
 R=1+\left[(J^{2/N}+2(N-1)D)
                 \sum_{i=1}^N\min(n_{i-1},n_i)\right]^{1/2},\qquad T_1=R+1.
$$
Finally put
$$
 C=sT_1^N+|M|,\quad C_1=NsT_1^{N-1},\quad C_2=N(N-1)sT_1^{N-2},
 \quad G=1+CC_1,\quad H=1+C_1^2+CC_2,
$$
$$
 \boxed{\displaystyle\eta_0(B)=\min\{1/G,\ 1/(2H),\ 1/(2E)\}.} \tag{1}
$$

Set $\bar\eta=\eta_0(B)$ and put $D_i=B_{i+1}^TB_{i+1}-B_iB_i^T$ for $1\le i<N$. Initially $L\le E$ and $|D_i|\le D-1$. We first bound the region
$$
 L\le E,\qquad |D_i|\le D .
$$
There $\|B_N\cdots B_1\|\le J$. Start with a unit top right singular vector of $B_1$ and normalize after each multiplication. If a unit input $z$ gives $B_i z=h y$ with $h>0$ and $|y|=1$, then
$$
 |B_{i+1}y|^2\ge |B_i^T y|^2-D\ge h^2-D .
$$
If $\|B_1\|^2>(N-1)D$, all gains are therefore positive and their product is at least $(\|B_1\|^2-(N-1)D)^{N/2}$. In all cases $\|B_1\|^2\le J^{2/N}+(N-1)D$. Since $\|B_{i+1}\|^2\le\|B_i\|^2+D$ and $|B_i|^2\le\min(n_{i-1},n_i)\|B_i\|^2$, we obtain $|x|\le R$.

On $|x|\le T_1$ the residual has norm at most $C$. Replacing one or two distinct factors by unit variations in all possible orders gives derivative bounds $C_1,C_2$ for $F$. Thus $|\nabla L|\le G$ and $\|D^2L\|\le H$. From the region above, $\eta G<1$ keeps the segment of a step in this ball. Taylor's inequality gives a loss drop at least $(1-\eta H/2)\eta|\nabla L|^2$, with $\bar\eta H\le1/2$.

In both settings, writing $a=|\nabla L|$, we have
$$
 L-L^+\ge \rho\eta a^2,\qquad
 \rho=1-\bar\eta B_\delta/2>0\ \text{in (L)},\quad
 \rho=1/2\ \text{in Theorem 2}. \tag{2}
$$
For Theorem 2 this holds so far for steps starting in the region. To prove invariance, write $g_i=\nabla_{B_i} L$. The variation $(\delta B_i,\delta B_{i+1})=(A B_i,-B_{i+1}A)$ preserves the product to first order for every $A$, so $g_i B_i^T=B_{i+1}^Tg_{i+1}$. Expansion gives exactly
$$
 \Delta D_i=\eta^2(g_{i+1}^T g_{i+1}-g_i g_i^T).
$$
Including the new step, the sum of norms of these changes for each $i$ is at most $\sum\eta_k^2 a_k^2\le2E\max\eta_k<1$, with sum and maximum over the finite prefix, by (2). This proves invariance by induction and gives $\bar\eta\|D^2L(q)\|<2$ at all limit points.

In both settings $0<\eta_k\le\bar\eta<\infty$ and the elapsed time $t_k=\sum_{j<k}\eta_j$ tends to infinity, by harmonic divergence in case 2 of Theorem 1. We may restart time at any tail, numbering its first point zero. For $c>0$,
$$
 \log(1+c\eta)\ge c\eta/(1+c\bar\eta).
$$
Hence products of $1+c\eta$ diverge. Products of nonnegative $1-c\eta$ from $j$ through $k-1$ are at most $\exp(-c(t_k-t_j))$. If $b_k\ge0$ and $b_{k+1}\le(1-c\eta_k)b_k$, then $\sum_{j\ge k}\eta_j b_j\le b_k/c$ by telescoping.

For any bounded polynomial descent sequence satisfying (2) with a fixed $\rho>0$, set $L_\infty=\lim L(x_k)$. A stationary iterate ends the argument. Otherwise $e_k=L(x_k)-L_\infty>0$. We use the static polynomial level estimate of [1, Section 2]. On a closed ball containing the sequence the minimum of $a$ at level $L_\infty+e$ is at least $c e^\theta$ for small $e>0$, with $c>0$ and $0\le\theta<1$. Indeed the closed ball is convex and contains a limit point of the sequence at level $L_\infty$, so all levels between $L_\infty$ and $L(x_0)$ occur. A semialgebraic choice of minimizers $w(e)$ has monotone smooth coordinates after shortening the interval, so $\int |w'|\,de<\infty$. Since $1\le a(w(e))|w'(e)|$, the minimum is positive with integrable reciprocal. Semialgebraic power comparison and boundedness give the stated exponent. Concavity now gives eventually
$$
 e_k^{1-\theta}-e_{k+1}^{1-\theta}
 \ge (1-\theta)e_k^{-\theta}\rho\eta_k a_k^2
 \ge c(1-\theta)\rho\eta_k a_k .
$$
Thus the iterates have finite length and converge to some $q$, with
$$
 r_k=|x_k-q|\le C' e_k^{1-\theta}. \tag{3}
$$
A nonzero limiting gradient would contradict finite length since $t_k\to\infty$. This proves the convergence assertion of Theorem 2.

### 1.3. Measure and strict saddles

One spectral estimate will be useful throughout. For a symmetric positive definite matrix $A$ with $\bar\eta\|A\|<2$ put
$$
 \lambda_A=\min\{\lambda_{\min}(A),\,2/\bar\eta-\lambda_{\max}(A)\}>0 .
$$
For every eigenvalue $\mu$ and $0<\eta\le\bar\eta$,
$$
 |1-\eta\mu|=1-\eta\min\{\mu,2/\eta-\mu\}\le1-\lambda_A\eta .
 \tag{S}
$$
This bounds the operator norm even when some multipliers are zero or negative.

**Lemma 1.** In the two settings above null sets pull back to null sets by every finite number of steps. Starts in $B$ converging to critical points with a negative Hessian eigenvalue form a null set.

**Proof.** In active space the determinant of $I-\eta D^2L$ is a polynomial. For $N\ge3$ its value at zero is one, since the nonconstant terms of the loss have degrees $N$ and $2N$ when present. For Theorem 2 the value at zero is nonzero at every depth by $\bar\eta H\le1/2$. For (L) at depth two, the Hessian at zero has quadratic form $-2\langle Y,V_2 V_1 Z\rangle$ on variations $V_1,V_2$. Its norm is at most $\|ZY^T\|=\|XY^T\|$ by $2|V_1||V_2|\le |V_1|^2+|V_2|^2$. Thus $\bar\eta\|D^2L(0)\|\le1/\sqrt{\mathrm e}<1$ by the second term of $B_\delta$. At depth one use Section 1.2. In every case the determinant zero set is null by the polynomial identity principle and [1, Section 2, semialgebraic facts]. On the regular set use a countable cover by inverse function charts. The inverses are locally Lipschitz and preserve nullity by ball coverings, proving the first assertion by iteration.

At a possible critical limit with negative eigenvalues split differences $(p,z)$ into the negative Hessian space and its orthogonal complement. Choose $c>0$ with negative eigenvalues at most $-3c$. On the complement the linear step at the limit has norm at most one by (S) on positive eigenvalues and identity on the kernel. In a convex ball with Hessian error less than $c/2$, integration of the step derivative on a chord with $|z|\le |p|$ gives
$$
 |p^+|\ge(1+2c\eta)|p|,\qquad |z^+|\le(1+c\eta)|p|.
$$
The error is at most $\eta c\sqrt2|p|/2$. The cone is invariant and the product of the expansion factors diverges. At each fixed entry time two distinct points with equal complementary coordinates therefore cannot both stay forever in this ball. The confined set is Borel by continuity of finite compositions and null by Fubini. A countable subcover of the possible limits and pullback from each integer entry time prove the assertion. $\square$

For $d>0$ the active polynomial is nonconstant, since one can scale a nonzero product. Its stationary set is null by a nonzero partial derivative, so eventual stationarity can also be discarded in almost-everywhere arguments.

### 1.4. The first two depths and the zero target

For $N=1$ the active error $B_1-MS^{-1/2}$ is multiplied on the right by $I-\eta S$. By (S) its norm is bounded by the initial norm times $\exp(-\lambda_S t_k)$. Every start converges to a minimizer.

For $N\ge2$ write $C_1'=B_1 S^{1/2}$ and $C_i'=B_i$ for $i>1$. At criticality the first and last factor equations give $F=\Pi M=M\Theta$, with $\Pi$ the image projection of $C_N'\cdots C_2'$ and $\Theta$ the row projection of $C_{N-1}'\cdots C_1'$ [1, Section 3]. Thus $M=0$ gives only global minima at critical points.

Call a nonglobal critical point bad. By the singular value and block coordinates of [1, Section 3], a bad point with positive semidefinite Hessian retains $h=\operatorname{rank}F<R_*$ positive singular values. Indeed retained values dominate omitted ones by the two-variable quadratic forms there, so equality of ranks would attain the minimum. Every residual hidden width $d_i-h$ is positive. For $N=2$ the residual middle product is $I_{d_1-h}$, whereas [1, Section 3, Lemma 1] forces it to vanish. Thus all bad points at depth two are strict saddles, covered by Lemma 1.

## 2. A discrete secant theorem

**Theorem 4.** Let $L$ be a real polynomial on a finite-dimensional Euclidean space and $x^+=x-\eta\nabla L(x)$ with $0<\eta=\eta_k\le\bar\eta<\infty$ and $t_k=\sum_{j<k}\eta_j\to\infty$. Suppose $x_k\to q$, no iterate is stationary,
$\bar\eta\|D^2L(q)\|<2$ and
$$
 a_k=|\nabla L(x_k)|=o(r_k),\qquad r_k=|x_k-q|.
$$
Then $e_k=L(x_k)-L(q)>0$ eventually. For some rational $p>2$, $l>0$ and unit vector $u_*$,
$$
 u_k=(x_k-q)/r_k\longrightarrow u_*,\qquad
 \sum_k|u_{k+1}-u_k|<\infty,\qquad
 e_k\sim l r_k^p,\qquad t_k\asymp r_k^{2-p}.
$$
Moreover $a_k^2=o(e_k)$ and, writing $\tau=-\log e$ on the tail, for every $\epsilon>0$
$$
 \sum_{\{k:\ |r_k\nabla L(x_k)/e_k-pu_*|>\epsilon\}}\Delta\tau_k<\infty . \tag{4}
$$
In particular there is a subsequence with $a_k\sim p e_k/r_k$. Moreover $H_0u_*=0$ with $H_0=D^2L(q)$.

**Proof.** Since $a=o(r)$, $\nabla L(q)=0$. In a ball about $q$ we have $\bar\eta\|D^2L\|\le\gamma<2$. Eventually the segments lie there, so Taylor's inequality gives (2) with $\rho=1-\gamma/2>0$ and $e>0$. By (3), $e\ge c r^P$ for some integer $P>2$, increasing the exponent if necessary.

### 2.1. Accuracy of the increments

Write $g=\nabla L(x)$ and $H_0=D^2L(q)$. Since $a=o(r)$,
$$
 r^+/r=1+o(\eta),\qquad
 g^+=(I-\eta H_0)g+O(\eta r a). \tag{5}
$$
The second estimate follows by integration along the segment, where $D^2L=H_0+O(r)$. Here and below $o(\eta)$ denotes $\eta$ times a quantity tending to zero as $k\to\infty$.

We show that $g/a$ approaches the kernel of $H_0$ in distance. The following two comparisons are made only when the spectral space being tested is nonempty. Fix $s>0$.

First let $b$ be the norm of the negative projection of $g$ and $d$ the norm of the remaining projection. With $\lambda>0$ the least absolute negative eigenvalue, (5) and (S) give
$$
 b^+\ge(1+\lambda\eta)b-C\eta r a,\qquad d^+\le d+C\eta r a .
$$
On $b\ge s d$ we have $a\le(1+1/s)b$, so late in the sequence
$$
 b^+-s d^+\ge b-s d+\lambda\eta b/2,\qquad b^+\ge(1+\lambda\eta/2)b.
$$
Entry would imply growth without bound by Section 1.2, contradicting $a\to0$. Varying $s$ gives $b=o(a)$.

Now let $b$ be the norm of the positive projection and $d$ the norm of the nonpositive projection. With $\lambda$ from (S) on the positive space,
$$
 b^+\le(1-\lambda\eta)b+C\eta r a,\qquad
 d^+\ge d-C\eta r a .
$$
On $b\le s d$, $a\le(1+s)d$ and
$$
 b^+-s d^+\le -\lambda\eta s d+(1+s)^2 C\eta r d\le0
$$
eventually, since $1-\lambda\eta\ge0$ by (S). If this region were never entered on that tail, then $a\le(1+1/s)b$ there and $b^+\le(1-\lambda\eta/2)b$ after further shortening. Telescoping would give
$$
 r_k\le\sum_{j\ge k}\eta_j a_j\le 2(1+1/s)b_k/\lambda,
$$
contrary to $a=o(r)$. Thus $b=o(a)$ also for the positive projection. In particular $H_0g=o(a)$ and (5) gives $a^+/a=1+o(\eta)$.

For any $T>0$ take the least $n>k$ with $t_n-t_k\ge T$. The elapsed time is at most $T+\bar\eta$. Summing $\Delta\log a=o(\eta)$ gives $a_j/a_k\to1$ uniformly for $k\le j\le n$. By (2), $\liminf e_k/a_k^2\ge\rho T$. Hence $a^2=o(e)$.

In fact the projection of $g$ off the kernel is $O(ra)$. For an eigenvalue $\mu\ne0$ with spectral projection $\Pi_\mu$ put $z_k=|\Pi_\mu g_k|/(r_k a_k)$. Since $r^+a^+/(ra)=1+o(\eta)$, (5) gives for $\mu>0$
$$
 z_{k+1}\le(1-c\eta_k)z_k+C\eta_k
$$
with $c>0$ by (S), for instance half the positive spectral rate. For $\mu<0$ solve (5) in that eigenspace backwards to get
$$
 z_k\le(1-c\eta_k)z_{k+1}+C\eta_k ,
$$
since $(1+o(\eta))/(1+\eta|\mu|)\le1-c\eta$ for a sufficiently small $c>0$. Take the factors nonnegative in both bounds. The positive part of the excess above $C/c$ contracts in the direction of iteration. In the backward bound the terminal contribution from $n$ is at most $\exp(-c(t_n-t_k))/r_n$, tending to zero for fixed $k$ since $\Delta\log r=o(\eta)$ implies $\log r_n=o(t_n)$. This proves boundedness in both cases.

Put
$$
 b=ra/e,\quad d_r=r\langle u,g\rangle/e,\quad
 w=rg/e-d_r u,\quad R_0=-\log r .
$$
In particular $b^2=d_r^2+|w|^2$. The quadratic Taylor remainder in the loss is $O(\eta^2 r a^2)$ since $H_0g=O(ra)$ and the Hessian varies by $O(r)$ on the segment. Expanding the logarithm, and using $(r^+/r)^2=1-2\eta e d_r/r^2+(\eta a/r)^2$, gives
$$
 \Delta\tau=\frac{\eta a^2}{e}\bigl(1+O(\eta r+\eta a^2/e)\bigr)=o(1),\qquad
 \Delta R_0=\frac{\eta e d_r}{r^2}+O((\eta a/r)^2).
 \tag{6}
$$
In particular $|\Delta R_0|\le3\Delta\tau/b$ late, since $|\Delta R_0|\le 2\eta a/r$.

### 2.2. Static bands

We use cell decomposition, selection, monotonicity and rational power comparison from [1, Section 2]. For a positive semialgebraic function $h(r)\asymp r^\nu$ near zero,
$r h'/h\to\nu$. The expression has an extended limit by monotonicity, and integration with respect to $\log r$ forces this value. Likewise $r h'\to0$ for bounded semialgebraic $h$. All such functions are smooth on a sufficiently short open interval. In selection arguments an accumulating semialgebraic set of positive radii contains such an interval. Limits of additional bounded quantities along selected arcs can be imposed by selecting within a vanishing tolerance of the fibre infimum or supremum, which is semialgebraic by quantifier elimination.

For all sufficiently small $r>0$ and $|u|=1$ with $e=L(q+ru)-L(q)>0$ one has $b\ge c_0>0$. Otherwise the fibre infimum of $b$ has limit zero by monotonicity. Select a semialgebraic arc $u(r)$ within $r$ of this infimum. Along it $b\to0$, $e\asymp r^\nu$ with $\nu>0$ and
$$
 r e'/e=d_r+\langle w,r u'\rangle,\qquad r u'\to0, \tag{7}
$$
contradicting $r e'/e\to\nu$.

Fix $B_0>20(P+1)$. For small positive $r$, the set $e>0$, $|u|=1$, $b\le B_0$ is covered by finitely many bands with distinct positive rational $p_j$,
$$
 c_j r^{p_j}\le e\le C_j r^{p_j},\qquad
 |d_r-p_j|\le C r^\delta \quad(\delta>0). \tag{8}
$$
To prove the first bounds decompose this set cylindrically with $r$ first, using the ambient coordinates of $u$, which lie in a bounded cube. The cells are contained in the set, so all paths below stay on the sphere. After shrinking, each remaining cell projects onto the small interval of radii. Any two points in one fibre of a cell can be joined in that fibre by a path of uniformly bounded length. Indeed construct paths inductively, lifting through graphs or through midpoints of intervals and adding vertical end segments in the latter case. This gives a continuous piecewise smooth semialgebraic family parametrized by radius and endpoints, with the path parameter on fixed subdivisions of $[0,1]$. Decomposition with this parameter last, splitting also at derivative sign changes, bounds the number of monotone pieces of every coordinate uniformly. Boundedness then bounds total variation and length. Along a fibre path the change of $\log e$ is bounded by $B_0$ times length, by differentiation. A semialgebraic section of each cell has energy comparable to a rational power, hence the whole cell has this comparison. Merge equal powers and shrink to make distinct bands disjoint.

Within each such band with $b\le B_0$, failure of uniform convergence $d_r\to p_j$ gives an arc with error bounded below. Equation (7) gives convergence on that arc. The supremum of the error at fixed radius therefore tends to zero and is either eventually zero or bounded by a positive power, proving (8).

### 2.3. Successive visits and angular length

Call an index with $b\le B_0$ a visit. Only exponents $2<p_j\le P$ are possible at late visits, by $e\ge c r^P$ and $e/r^2=a/(br)\to0$. At every late nonvisit,
$$
 \Delta(\tau-\nu R_0)\ge\tfrac12\Delta\tau
 \qquad(0\le\nu\le P)
$$
by (6). There are infinitely many visits, since $\tau-P R_0$ is bounded above while $\tau\to\infty$. At a visit in band $j$, $\tau-p_jR_0$ is bounded on both sides. The step leaving this index changes it by $o(1)$ by (6) and $b\ge c_0$. It then increases up to the next visit, so at the next visit it is bounded below by a constant that depends only on the band. Hence that visit cannot have smaller exponent sufficiently late. Indeed there the same expression would be $(p_i-p_j)R_0+O(1)\to-\infty$ for $p_i<p_j$, and there are only finitely many pairs. Thus eventually every visit has the same exponent $p$. The departure bound and monotonicity up to the next visit give both bounds between visits as well. Hence
$$
 F=e/r^p\asymp1
$$
throughout the tail.

At visits, $a^2/e=b^2 e/r^2=O(r^{p-2})$ and $\eta a/r=O(\eta r^{p-2})$. The error $O((\eta a/r)^2)$ divided by $\Delta\tau$ is $O(\eta e/r^2)$. Thus (6) and (8) give, decreasing $\delta$ to at most $\min(1,p-2)$,
$$
 -\Delta\log F
 =\Delta\tau\left(1-\frac{p d_r}{b^2}+O(r^\delta)\right)
 =\Delta\tau\left(\frac{|w|^2}{b^2}+O(r^\delta)\right).
$$
At nonvisits the left side is at least $\Delta\tau/2$. Choose rational $0<\alpha<\delta/p$ and put $D=\log F+e^\alpha$. Since $-\Delta e^\alpha=e^\alpha(1-\exp(-\alpha\Delta\tau))\ge (\alpha/2)e^\alpha\Delta\tau$ late and $r^\delta=o(e^\alpha)$,
$$
 -\Delta D\ge c\Delta\tau
 \begin{cases}
 |w|^2+e^\alpha & b\le B_0,\\
 1 & b>B_0 .
 \end{cases} \tag{9}
$$
This bounded decreasing quantity has a limit $D_*=\log l$, $0<l<\infty$, giving $F\to l$.

On the band (8) of exponent $p$, for $b\le B_0$, $r$ small and $F$ sufficiently close to $l$, we claim for some $1/2\le\theta<1$ that
$$
 |F-l|^\theta\le C(|w|+e^{\alpha/2}). \tag{10}
$$
First suppose a semialgebraic arc there approaches these limits with $F\ne l$ and $|w|+e^{\alpha/2}=O(|F-l|)$. Then (7) yields
$$
 rF'=F(d_r-p+\langle w,ru'\rangle)=o(|F-l|)
$$
since $r^\delta=o(e^{\alpha/2})$. This contradicts the strictly positive power exponent of $|F-l|$. To obtain (10), take the infimum of $|w|+e^{\alpha/2}$ at fixed $t=|F-l|>0$ on this band, with $l/2<F<2l$. If such $t$ accumulate at zero they contain an interval there. The semialgebraic infimum divided by $t$ must tend to infinity. Otherwise selection within $t$ of the infimum gives the excluded arc, since $e\to0$ forces $r\to0$ and the radius can be used as parameter by eventual strict monotonicity. Power comparison gives an exponent less than one, which can be increased to at least $1/2$. This proves (10), also when no positive $t$ occur near zero.

Because $\log$ is Lipschitz near $l$, $(D-D_*)^\theta\le C'(|w|+e^{\alpha/2})$ at visits. By concavity and (9) the drop of $(D-D_*)^{1-\theta}$ is at least $c'\Delta\tau |w|$ there, using $(x^2+y^2)/(x+y)\ge x/2$ for $x,y\ge0$, $y>0$. At every late step $u^+\cdot u>0$ and the projection of $u^+$ onto $u^\perp$ is $-\eta e w/(rr^+)$. Consequently
$$
 |u^+-u|\le C\eta e |w|/r^2\le C'\Delta\tau |w|/b^2 .
$$
This is summable at visits by the concavity bound and $b\ge c_0$, and elsewhere by $|w|\le b$ and (9). Thus $u\to u_*$. For each $\epsilon>0$, late visits violating the tolerance in (4) must have $|w|>\epsilon/2$ by (8) and $rg/e=d_r u+w$. By (9) these visits and all nonvisits together have finite $\Delta\tau$ sum. This proves (4). Since $\sum\Delta\tau=\infty$, successive tolerances $1/j$ give a subsequence with $rg/e\to p u_*$.

Moreover $H_0u_*=0$. Indeed the projection of $g$ off the kernel of $H_0$ is $O(ra)$ by Section 2.1, so that of $rg/e$ is $O(rb)$. Along the subsequence $b\to p$ and $rg/e\to pu_*$.

Finally put $\omega=1-2/p>0$. By (6) and $e\sim l r^p$,
$$
 \eta_k\asymp \frac{\Delta\tau_k}{b_k^2}\exp(\omega\tau_k).
$$
Summing to index $k-1$ and using $b\ge c_0$ gives $t_k\le C\exp(\omega\tau_k)$ by comparison with the integral of the increasing exponential. The indices starting in $[\tau_k-1,\tau_k)$ have total mesh weight $1+o(1)$ since $\Delta\tau\to0$, and the nonvisits among them have weight $o(1)$ by (9). The visits there have $b\le B_0$ and give the matching lower bound. Since $\exp(\omega\tau_k)\asymp r_k^{2-p}$, this proves Theorem 4. $\square$

## 3. Nullity from the first nonconstant reduced term

Let $L$ be a polynomial in physical Euclidean coordinates, with a prescribed schedule as in Theorem 4. Assume for each step that $\det(I-\eta_k D^2L)$ is not the zero polynomial. Work near a critical point $q_c$ with $\bar\eta\|D^2L(q_c)\|<2$. In local Nash coordinates $(\xi,b)$ write the loss, up to an additive constant, as $U(\xi,b)$, the centre as $(0,b_c)$ and suppose
$$
 U_\xi(0,b)=0,\qquad U_{\xi\xi}>0,\qquad
 f(b)=U(0,b),\qquad Df(b_c)=D^2f(b_c)=0.
$$
Nash means analytic with semialgebraic graph. The fast block $\xi$ can be empty. Assume $f$ is nonconstant on a connected box. The section $\xi=0$ has physical parametrization $\phi(b)$. Consider nonstationary tails with limits $q=\phi(b_q)$ in a smaller box, with $Df(b_q)=D^2f(b_q)=0$. Write
$$
 P_m(z)=\frac1{m!}D^m f(b_q)[z,\ldots,z]
$$
for the first nonconstant homogeneous Taylor term there. Such a finite $m\ge3$ exists by analyticity and connectedness.

**Lemma 2.** Outside a null set of starts, these tails satisfy $a=o(r)$ and Theorem 4, with $a=|\nabla L|$, $r=|x-q|$ in physical space. There are section points $\phi(s)$ at distance $O(a)$ from the iterates, with
$$
 a\asymp |\nabla f(s)|,\qquad (s-b_q)/r\to\sigma,\qquad D\phi(b_q)\sigma=u_* .
$$
The starts for which these conclusions hold and $D^2P_m(\sigma)$ has a negative eigenvalue form a null set. The direction $\sigma$ is unique since $D\phi(b_q)$ is injective.

**Proof.** Shrink boxes with closures inside the coordinate domain. We may assume $\bar\eta\|D^2L\|\le\gamma<2$ in a physical neighbourhood of the centre. Finite pullbacks preserve nullity by the determinant hypothesis and the inverse chart argument of Lemma 1. We may therefore work from a common integer tail time, comparing points with the same subsequent steps, and take a countable union over entry times. Changes of coordinates in either direction preserve nullity by local Lipschitz continuity.

### 3.1. Steps in adapted coordinates

Let $G$ be the inverse of the metric matrix in $(\xi,b)$, that is, the inverse Gram matrix of the derivative of the physical parametrization. Define
$$
 J_0=G_{\xi\xi}(0,b_c)^{1/2},\quad
 D_0(b)=G_{b\xi}(0,b)G_{\xi\xi}(0,b)^{-1},\quad
 v=J_0^{-1}\xi,\qquad s=b-D_0(b)\xi .
$$
For an empty fast block take $s=b$. On the section the differential has block rows $(J_0^{-1},0)$ and $(-D_0,I)$. It is invertible and conjugates the inverse metric by congruence to one with zero mixed block on the section and identity fast block at the centre. In particular $b=s+O(|v|)$. Denote the new coordinate map from physical space by $\psi$, the coordinates by $y=(v,s)$ and the inverse by $\chi$. Put $\mathcal V(y)=-D\psi(x)\nabla L(x)$ at $x=\chi(y)$. By the chain rule this is minus the new inverse metric times the gradient of $L\circ\chi$. At the centre
$$
 D\mathcal V=\operatorname{diag}(-A,0),\qquad A=J_0^T U_{\xi\xi}J_0>0 .
$$
Indeed $U_{\xi b}=0$ on the section and $D^2f=0$ at the centre, so the Hessian there has just the fast block in the new coordinates. Since the physical gradient vanishes, $D\mathcal V$ is similar to $-D^2L(q_c)$ via $D\psi(q_c)$. In particular $\bar\eta\|A\|<2$.

The exact step in these coordinates is
$$
 y^+=y+\eta Y_\eta(y),\qquad Y_\eta=\mathcal V+\eta E_\eta,\qquad
 |E_\eta|\le C|\mathcal V|^2,\quad \|DE_\eta\|\le C|\mathcal V|. \tag{11}
$$
In fact $E_\eta$ is the integral from zero to one of
$(1-t)D^2\psi(x-t\eta\nabla L(x))[\nabla L(x),\nabla L(x)]$.
By shrinking, the segments are in a compact chart neighbourhood since the centre is fixed. Bounded derivatives and $|\mathcal V|\asymp a$ give (11) and bounded second derivatives of $Y_\eta$, uniformly for $0<\eta\le\bar\eta$. Only finiteness of $\bar\eta$ is needed for these Taylor bounds.

Put $g=\nabla f$ and let $G_s(s)$ be the slow inverse metric block at $(0,s)$. There the potential has partials $g(s)$ in $s$ and a smooth matrix times $g(s)$ in $v$, because $U_\xi=0$. Hence $\mathcal V_s(0,s)=-G_s(s)g(s)$ and $\mathcal V_v(0,s)$ is a smooth matrix times $g(s)$. Differentiation gives
$$
 \begin{aligned}
 D_s Y_{\eta,s}&=-G_s(s)D^2f(s)+O(|g(s)|+|v|),\\
 \|D_vY_{\eta,s}\|+\|D_sY_{\eta,v}\|
 &\le C(\|D^2 f(s)\|+|g(s)|+|v|).
 \end{aligned} \tag{12}
$$
For the $v$ derivative of the slow component at $v=0$, the mixed metric vanishes and the mixed potential derivative is the $s$ derivative of the fast partial there. Metric derivatives multiply partials of size $O(|g|)$. Equation (11) and bounded second derivatives extend the estimates off the section.

### 3.2. Removing fast convergence

When the fast block is present, take $0<2\kappa\le\lambda_A$ from (S). Thus $\|I-\eta A\|\le1-2\kappa\eta$. By (11) and $D\mathcal V$ at the centre we can shrink until $\|D_vY_{\eta,v}+A\|\le\kappa$ uniformly, giving
$$
 \|I+\eta D_vY_{\eta,v}\|\le1-\kappa\eta .
 \tag{F}
$$
Integrating in $v$, using $Y_\eta(0,s)=O(|g(s)|)$ and $Dg(b_c)=0$, gives
$$
 |v^+|\le(1-\kappa\eta)|v|+C\eta |g(s)|,\qquad
 |s^+-s|\le C\eta(|v|+|g(s)|),\qquad
 |g(s^+)-g(s)|\le\epsilon\eta(|v|+|g(s)|).
$$
Here $C$ can be fixed before shrinking to make $\epsilon$ small. Choose $C_0>2C/\kappa$ and then $C_0\epsilon(1+C_0)<\kappa C_0-C$. When $|v|\le C_0|g(s)|$ the first bound gives at most $(C_0-\eta(\kappa C_0-C))|g(s)|$, which is at most $C_0|g(s^+)|$ by the last bound. Thus this region is invariant for confined tails. Outside it $|v^+|\le(1-\kappa\eta/2)|v|$.

Inside, $a\le C'|g(s)|$ by (11) and the bounds on $\mathcal V$. Conversely
$$
 U_b(\xi,b)=g(b)+O(|\xi|^2)=g(s)+o(|v|)
$$
along the tail, since $U_{b\xi}(0,b)=0$ and $Dg(b_q)=0$. As $|U_b|\le C a$ and $|v|\le C_0|g(s)|$, this gives $|g(s)|\le C'a$ late. Also $|s-b_q|=O(r)$ and $g(b_q)=0$, so $a\asymp |g(s)|=o(r)$ and $|x-\phi(s)|=O(|v|)=O(a)$. Theorem 4 applies. Differentiating $\psi$ at $q$ gives the limit $\sigma$ and $D\phi(b_q)\sigma=u_*$ since $v=o(r)$. These conclusions hold immediately with no fast block.

To show nullity for tails always outside, reset the index at confinement and put $t_k=\sum_{0\le j<k}\eta_j$. By contraction and the step bounds,
$$
 |y_k-y_\infty|\le C\sum_{j\ge k}\eta_j |v_j|
 \le 2C|v_k|/\kappa\le C_1\exp(-\kappa t_k/2)
$$
uniformly on the box by Section 1.2. For two such tails put $q_0=y_{1,\infty}-y_{2,\infty}$ and $d_k=y_{1,k}-y_{2,k}-q_0$. With $A_*=\operatorname{diag}(-A,0)$,
$$
 d_{k+1}=(I+\eta A_*)d_k+\eta R_k,\qquad
 |R_k|\le\epsilon'|d_k|+C_2\exp(-\kappa t_k/2)|q_0|. \tag{13}
$$
Indeed subtract the difference at the two fixed limits from the step difference. For $Y_\eta-A_*y$ integrate the derivative along both chords. The chord vectors differ by $d_k$ and the derivative is bounded by arbitrarily small $\epsilon'$ near the centre. At equal interpolation parameters the points are within $C_1\exp(-\kappa t_k/2)$, so bounded second derivatives give the second term.

For $\nu=\kappa/4$ use $\|d\|_\nu=\sup_k\exp(\nu t_k)|d_k|$, finite by the preceding estimate, and similarly for $R$. Write $\Phi(k,j)=\prod_{i=j}^{k-1}(I-\eta_i A)$ with empty product $I$. Iteration in the fast equation and summation to the limit in the slow equation give
$$
 d_{v,k}=\Phi(k,0)d_{v,0}+\sum_{j<k}\eta_j\Phi(k,j+1)R_{v,j},
 \qquad d_{s,k}=-\sum_{j\ge k}\eta_j R_{s,j}.
$$
Here $\|\Phi(k,j)\|\le\exp(-2\kappa(t_k-t_j))$. After weighting, both sums have kernels bounded by
$\exp(2\kappa\bar\eta)\eta_j\exp(-\nu|t_j-t_k|)$, where the first factor allows for the omitted step $j$ in the fast product. Uniformly in $k$,
$$
 \sum_{j\ge0}\eta_j\exp(-\nu|t_j-t_k|)
 \le \exp(\nu\bar\eta)\int_0^\infty\exp(-\nu|t-t_k|)\,dt
 \le 2\exp(\nu\bar\eta)/\nu
$$
by comparison on $[t_j,t_{j+1}]$. Thus $\|d\|_\nu\le |d_{v,0}|+C_3\|R\|_\nu$ independently of box shrinkage. Taking $C_3\epsilon'<1/2$ in (13) gives
$$
 |y_{1,0}-y_{2,0}|\le C_4(|d_{v,0}|+|q_0|).
$$
Thus the initial points are Lipschitz images of subsets of the parameter space $(v_0,b_q)$ with $g(b_q)=0$. This set is null by Fubini, since the semialgebraic zero set of $g$ has empty interior by analyticity and nonconstancy [1, Section 2]. Lipschitz maps on subsets preserve nullity in equal dimensions by ball coverings. This completes the exclusion.

### 3.3. Comparing different limits

On the remaining tails, Taylor's formula at $b_q$ gives
$$
 |v|+a=O(r^{m-1}),\qquad s-b_q=r(\sigma+o(1)).
 \tag{14}
$$
Fix $m$ and a reference pair $(b_*,\sigma_*)$ with the asserted negative eigenvalue. Make a constant invertible linear change in the slow coordinates, on the section as well, so $G_s(b_*)=I$. Homogeneous terms transform by substitution and their Hessians by congruence at the corresponding directions, preserving the sign test. Use the resulting coordinates throughout this comparison. Define
$$
 B_*=-\frac{D^m f(b_*)[\sigma_*^{m-2},\cdot,\cdot]}{(m-2)!},
$$
where a power in a tensor argument denotes repetition. Let $U_+$ be its positive eigenspace sum, $\pi_+$ the orthogonal projection onto it and $\beta>0$ the least positive eigenvalue.

Compare two tails of this degree with limits $b_i$ near $b_*$, radii $r_i$ measured from their own physical limits, and $|(s_i-b_i)/r_i-\sigma_*|\le\delta$ at every compared time. Require $|v_i|\le C_5 r_i^{m-1}$ for a fixed integer $C_5$ and small radii. Write $s_1-s_2=p+z$ in $U_+\oplus U_+^\perp$, $v'=v_1-v_2$. Consider the cone
$$
 |z|\le|p|,\qquad |v'|\le\epsilon_0|p|. \tag{15}
$$
We give uniform estimates for one step in this cone.

Set $d_q=b_1-b_2$, $R'=r_1+r_2$. Since $D^{m-1}f$ vanishes at both limits, Taylor expansion gives the tensor bound
$$
 \|D^m f(b_1)[d_q,\cdot,\ldots,\cdot]\|\le C|d_q|^2. \tag{16}
$$
Contracting with $m-2$ copies of $\sigma_*$ and replacing $b_1$ by $b_*$ shows $|B_* d_q|\le C(|d_q|+|b_1-b_*|)|d_q|$. Hence $|\pi_+ d_q|\le\epsilon_1|d_q|$ with arbitrarily small $\epsilon_1$ on a small neighbourhood, using the gap $\beta$. Now
$$
 |p|\le\epsilon_1|d_q|+CR',\qquad
 |d_q|\le\sqrt2|p|+CR'
$$
by (15). Absorption gives $|d_q|+|p|\le C' R'$.

On the segment from point one to point two let $r_t=(1-t)r_1+t r_2$ for $0\le t\le1$. The slow coordinate relative to $b_1$ is
$$
 s_t-b_1=r_t\sigma_*-t d_q+O(\delta R').
$$
It is $O(R')$, so $g(s_t)=O((R')^{m-1})$ and $|v_t|\le C_5(R')^{m-1}$. In the Taylor expansion of $D^2f$ at $b_1$, the first term contracts $D^m f(b_1)/(m-2)!$ with $m-2$ copies of $s_t-b_1$. Every term containing $d_q$ is $O((R')^{m-1})$ by (16), including for $m=3$. The direction errors cost $O(\delta(R')^{m-2})$ and the Taylor remainder is $O((R')^{m-1})$. Replacing $b_1$ by $b_*$ in the tensor, and $G_s(s_t)$ by $I$, costs at most $C(|b_1-b_*|+R')(R')^{m-2}$. Thus (12) gives
$$
 \begin{aligned}
 D_s Y_{\eta,s}&=r_t^{m-2}B_*+E_t,\qquad
 \|E_t\|\le\epsilon (R')^{m-2},\\
 \|D_vY_{\eta,s}\|+\|D_sY_{\eta,v}\|&\le C_6 (R')^{m-2},
 \end{aligned} \tag{17}
$$
where $\epsilon$ can be made arbitrarily small. Constants for the second bound can be fixed on a preliminary neighbourhood. No comparison of the two radii is required.

Put $h'=\int_0^1 r_t^{m-2}\,dt$. On the half interval adjacent to the larger endpoint $r_t\ge R'/4$, so $c_m(R')^{m-2}\le h'\le(R')^{m-2}$ with $c_m=4^{2-m}/2$. Integrating (17) gives the new slow difference as
$$
 (I+\eta h' B_*)(p+z)+E',\qquad
 |E'|\le\eta(R')^{m-2}(\sqrt2\epsilon+C_6\epsilon_0)|p|.
$$
Choose $\epsilon_0>0$ and then $\epsilon$ small enough to bound this by $\beta\eta h'|p|/4$. For small radii $\bar\eta h'\|B_*\|\le1$ since $m\ge3$, so the restriction of $I+\eta h'B_*$ to $U_+^\perp$ has norm at most one. Hence
$$
 |p^+|\ge(1+3\beta\eta h'/4)|p|,\qquad
 |z^+|\le(1+\beta\eta h'/4)|p|.
$$
For a nonempty fast block integrate (F) and (17) on the same segment to obtain
$$
 |(v')^+|\le(1-\kappa\eta)\epsilon_0|p|
                  +\sqrt2 C_6\eta(R')^{m-2}|p|\le\epsilon_0|p|
$$
by further restricting the radii. This proves invariance. Since $|\Delta r_i|\le\eta a_i$, (14) gives $|\Delta\log r_i|\le C\eta r_i^{m-2}$ late. The logarithm tends to minus infinity, so $\sum_k\eta_k r_{i,k}^{m-2}=\infty$ and therefore $\sum_k\eta_k h'_k=\infty$. The increments $\eta_k h'_k$ are bounded. The logarithm estimate of Section 1.2 applied to these increments gives divergence of the expansion product, contradicting boundedness for any nonzero difference in (15).

For each degree and integer bound $C_5$ proceed as follows. For every pair $(b,\sigma)$ of this degree with the asserted negative eigenvalue choose an open neighbourhood in the space of pairs on which (15) to (17) hold with constants depending on the pair, the limiting direction being in the interior of the required tolerance. By second countability countably many of these neighbourhoods cover all such pairs. Each tail is assigned to one containing its pair, and satisfies the restrictions from some integer time on. The bound on $v$ is unchanged by the slow linear normalization. Allow every integer tail time for the restrictions just used. Take the sets defined by these restrictions directly, including confinement, the limit and degree conditions and (14) with the specified direction tolerance and bound on $v$. They are Borel since convergence is a Borel condition, limits and limiting ratios on their domains are Borel, and the remaining tests are continuous inequalities or countable combinations thereof. Two points of one such set with the same fast coordinates and the same projection of $s$ onto $U_+^\perp$ at the entry time satisfy (15) there with $z=0$ and $v'=0$. If they were distinct, then $p\ne0$ and the contradiction above applies. So each such fibre has at most one point, and $\dim U_+\ge1$. Fubini, coordinate inversion and finite pullbacks prove Lemma 2. $\square$

## 4. Application to the network

It remains to consider $N\ge3$, $M\ne0$ and bad critical limits with positive semidefinite Hessian. We use $r$ for distance to the actual physical limit and $h$ for retained rank.
In this section $K$ denotes the residual middle product, and $H$ a block of the last residual matrix. The scalar bounds of Section 1 are no longer needed.

### 4.1. The reduced section

Here are the static coordinates of [1, Section 3, product coordinates and slice at tied singular values]. At a bad positive semidefinite centre put $\ell_i=n_i-h>0$, $m_0'=\operatorname{rank}M-h>0$. In singular bases the retained positive values form a diagonal matrix $\Lambda$ and the omitted positive values form an invertible diagonal matrix $D$ of size $m_0'$. There are independent residual matrices $X_i$ of sizes $\ell_i\times\ell_{i-1}$, passive coordinates $z$ and coordinates $u=(u_{11},u_{12},u_{21})$ in a linear slice, with
$$
 L-c_X=\tfrac12|u|^2+
 \tfrac12|\Psi+u_{21}(\Lambda+u_{11})^{-1}u_{12}-\operatorname{diag}(D,0)|^2,
 \qquad \Psi=X_N\cdots X_1 .
$$
For $h=0$ omit the $u$ terms. The coordinates are Nash. The slice gives $L_{uu}>0$ locally and $L_u=0$ identically at $u=0$. All nearby critical points have $u=0$, $\Psi=0$ and the central critical value. Write
$$
 X_1=[A\ P],\qquad X_N=\begin{pmatrix}J\\H\end{pmatrix},\qquad K=X_{N-1}\cdots X_2,
 \qquad f_0=\tfrac12|\Psi|^2-\operatorname{tr}(ADJK).
 \tag{18}
$$
Here $A$ has $m_0'$ columns and $J$ has $m_0'$ rows. At $u=0$ the excess over the central value is $f_0$. Call $(z,X_1,\ldots,X_N)$ the raw variables of $f_0$.

Let $K_i[B]=L_i B R_i$ replace middle slot $i$ by $B$, with $L_i=X_{N-1}\cdots X_{i+1}$ and $R_i=X_{i-1}\cdots X_2$ using identity empty products. At any positive semidefinite critical point in the box, [1, Section 3, Lemma 1] gives
$$
 K=0,\qquad JK_i[B]=0,\qquad K_i[B]A=0,\qquad
 D^2 f_0[\delta,\delta]=|H\,dK[\delta]P|^2 . \tag{19}
$$
In the middle slots take translated orthonormal coordinates $y$ on the orthogonal complement of the kernel of $\delta\mapsto H\,dK[\delta]P$ at the centre. Write $b$ for all remaining raw coordinates. As in [1, Section 5, “Elimination of the positive middle block”], solve $(f_0)_y=0$ for $y=y_*(b)$ by the implicit function theorem. The graph is Nash by the polynomial equation and local uniqueness, $Dy_*=0$ at the centre by (19), and the block is omitted if empty. Take
$$
 \xi=(u,y-y_*(b)),\qquad \iota(b)=(b,y_*(b)),\qquad f=f_0\circ\iota .
$$
The fast partials vanish on the section and the fast Hessian is positive definite since the $u,y$ cross block vanishes there. Every nearby critical point is on the section. Mixed fast and slow derivatives vanish there, so critical points of the central Hessian rank have $Df=D^2 f=0$. At each such point the tangent lift $D\iota$ maps onto the raw Hessian kernel. Indeed the raw quadratic form on $(w,l)$ equals
$$
 D^2 f[w,w]+(f_0)_{yy}[l-Dy_*w,l-Dy_*w]
$$
by the square completion of [1, Section 5]. These assertions hold at the actual limit, which need not be the chart centre.

**Lemma 3.** The reduced function is nonconstant on every sufficiently small connected box about the centre.

**Proof.** Constancy makes the entire section critical with positive semidefinite Hessian by the fast and slow splitting. Without $y$, (19) makes $K$ zero on an open set of middle matrices. This is impossible for a polynomial product through positive widths, since each factor can send the first coordinate vector to the next first coordinate vector. With $y$, some $K_i$ is a nonzero linear map of its variation at the centre. Thus both $L_i$ and $R_i$ are nonzero and remain so locally. On the section $L_i B R_i A=0$ for all $B$, forcing $R_i A=0$ by mapping any nonzero column to a vector outside $\ker L_i$. Differentiate this identity at the centre in an arbitrary $A$ direction. The middle matrices have zero derivative there in this direction since $Dy_*=0$. Thus $R_i\delta A=0$ for all $\delta A$, impossible since $m_0'>0$ and $R_i\ne0$. $\square$

For each physical Hessian rank take a countable subcover of the bad positive semidefinite points of that rank satisfying $\bar\eta\|D^2L\|<2$ by the smaller open boxes of Lemma 2 centred at such points of that rank. This covers all possible bad positive semidefinite limits by Section 1.2. The determinant hypothesis holds by Lemma 1. In each chart treat only limits of the chosen rank. Discard the null exceptions in Lemmas 1 and 2, including eventual stationarity as in Section 1.3. We show that the remaining bad limits in the stated cases would satisfy the negative eigenvalue test of Lemma 2.

### 4.2. The section estimates and the cubic test

Evaluate raw variables at the section point $\widetilde x=\phi(s)$ of Lemma 2. Denote by $\zeta=D\iota(b_q)\sigma$ the raw limiting direction, using the original section coordinates. All raw increments from the limit, divided by $r$, tend to the corresponding components of $\zeta$. By Taylor expansion over distance $O(a)$, bounded Hessian, the chain rule in the raw chart and Theorem 4,
$$
 f_0(\widetilde x)=e+O(a^2)\sim e,\qquad
 |\nabla_{\rm raw} f_0(\widetilde x)|\le C a,\qquad
 K(\widetilde x)=r K_*'+o(r),\quad K_*'=dK(q)[\zeta].
 \tag{20}
$$
Indeed the physical gradient at $\widetilde x$ is $O(a)$ and $a^2=o(e)$. The estimate for the raw gradient persists under smooth local coordinate changes. Use the subsequence of Theorem 4 with $a\sim p e/r$, called the radial indices. For every middle slot,
$$
 \langle (f_0)_{X_i},X_i\rangle=f_0+\tfrac12|\Psi|^2 \tag{21}
$$
by scaling that slot in (18).

**Lemma 4.** If $K_*'\ne0$ then the first nonconstant reduced term is cubic and its Hessian at $\sigma$ has a negative eigenvalue.

**Proof.** At the limit the raw gradient is zero and the raw Hessian kills every tangent lift. In the third derivative of $f_0\circ\iota$ all terms containing $D^2\iota$ pair it by the Hessian with a tangent lift, and the term containing $D^3\iota$ multiplies the gradient. Thus
$$
 D^3 f[\sigma,w,w]=D^3 f_0[\zeta,D\iota w,D\iota w].
$$
Every raw variation $\delta$ supported on $A,J$ is in the kernel by (19), hence has a slow preimage $w$. Write its two blocks as $a_1,j$. The endpoint second derivative of $\tfrac12|\Psi|^2$ is $O(|K|^2)|\delta|^2$ locally, since both copies of the product contain $K$. Its derivative at $K=0$ is zero. The trace term therefore gives
$$
 D^3 f[\sigma,w,w]=-2\langle D,j K_*' a_1\rangle .
$$
Choose unit vectors $v,u$ with $u^T K_*'v>0$, and $a_1=v e_1^T$, $j=e_1u^T$ using the first omitted coordinate. This gives a negative value. Since lower derivatives vanish, the cubic is nonzero and its Hessian at $\sigma$ is exactly the tested form. $\square$

**Completion of Theorems 1 and 2.** At depth three $K_2[B]=B$ for every $B$, so (19) gives $K=X_2=0$, $J=0$ and $A=0$ at the limit. Equations (20) and (21) give $Ca|K|\ge e/2$ late, hence $|K|\ge c r$ at radial indices. Thus $K_*'\ne0$ and Lemmas 4 and 2 exclude these starts up to a null set. Together with Section 1, including restoration of inactive columns, this proves Theorems 1 and 2 for both constant and varying steps in their respective ranges. $\square$

### 4.3. Vanishing middle factors

We give the higher-degree argument for the two configurations needed below. At depth four both middle matrices may vanish at the limit. With all hidden widths one, $h<R_*\le1$ gives $h=0$ and every middle matrix is scalar. In the scalar case at least one middle factor vanishes by (19). Multiply all nonvanishing middle scalars into one vanishing scalar, keeping the nonvanishing ones as additional coordinates. This has a smooth local inverse by division. The countable cover and Lemma 2 are applied in the original chart. Only the sign test for the first nonconstant term is carried out in these product coordinates, as justified below. Thus in either configuration
$$
 K=B_n\cdots B_1,\qquad B_i(q)=0 ,
$$
where the $B_i$ here denote independent middle coordinates. They are either all scalars or two arbitrary matrices. Equation (21) holds for each $B_i$ by the same scaling. If $n=1$, the depth-three estimate gives $K_*'\ne0$.

For $n\ge2$, $dK(q)=0$, so the raw Hessian vanishes by (19). The rank equality in Section 4.1 forces $y$ to be empty, since the rank of the raw Hessian is $\dim y$ at the limit. Thus $f$ is the raw function. Under a smooth invertible coordinate change the first nonconstant term transforms by substitution of the linear tangent map, by Taylor expansion. Its Hessian at the transformed direction is related by congruence, so we may test it in the displayed product coordinates.

**Lemma 5.** In these configurations with $n\ge2$, the directions $Z_i=\lim B_i/r$ satisfy $Z_n\cdots Z_1\ne0$, and the first nonconstant term passes the test of Lemma 2.

**Proof.** The limits exist by (20) and smoothness. At radial indices pass to a subsequence so that $C_i=\lim (r/e)(f_0)_{B_i}$ exist, using (20). By (21), $\langle C_i,Z_i\rangle\ge1$. This proves the product assertion for scalars. For two matrices, varying $(B_1,B_2)$ by $(T B_1,-B_2 T)$ preserves the product to first order for every fixed endomorphism $T$. After division of the derivative identity by $e$ and passage to the limit,
$$
 \langle C_1,T Z_1\rangle=\langle C_2,Z_2 T\rangle .
$$
If $Z_2 Z_1=0$, take $T$ to be the orthogonal projection onto $\operatorname{im}Z_1$. Then $TZ_1=Z_1$ and $Z_2T=0$, contradicting $\langle C_1,Z_1\rangle\ge1$.

Write $A_0,J_0$ for the limiting endpoints and $a_1,j$ for their increments. The squared product starts at degree at least $2n$. We identify the first term and test its Hessian at the limiting direction. In each mixed test below a form $\operatorname{tr}(C U E V)$ with $C,E\ne0$ is nonzero for suitable independent rectangular $U,V$. Indeed take $U=x y^T$, $V=z w^T$ with $w^TCx$ and $y^TEz$ nonzero.

* If $A_0 D J_0\ne0$, the first term is $-\operatorname{tr}(A_0D J_0 B_n\cdots B_1)$ of degree $n$. It is a nonzero polynomial by the mixed test on $B_n,B_1$ with intervening product $Z_{n-1}\cdots Z_2$, nonzero by the product assertion, with identity for an empty product. Thus $n=2$ here would contradict the zero Hessian. For $n\ge3$ the mixed Hessian just tested is nonzero.
* If $A_0 D J_0=0$ and at least one endpoint is nonzero, the first term is
  $-\operatorname{tr}((a_1D J_0+A_0D j) B_n\cdots B_1)$
  of degree $n+1<2n$. For $A_0\ne0$ test $j,B_1$ with $A_0D\ne0$ and $Z_n\cdots Z_2\ne0$. For $J_0\ne0$ test $a_1,B_n$ with $D J_0\ne0$ and $Z_{n-1}\cdots Z_1\ne0$.
* If $A_0=J_0=0$, the first term contains $-\operatorname{tr}(a_1D j B_n\cdots B_1)$ of degree $n+2$. For $n=2$ it also contains $\tfrac12|H(q)B_2B_1P(q)|^2$, independent of $a_1,j$. For $n>2$ the squared product has higher degree. Test $a_1,j$ with $D$ and $Z_n\cdots Z_1$.

Each test has zero pure second derivatives and a nonzero mixed derivative, so the term is nonzero and its Hessian has a negative value on a sum or difference of the variations. $\square$

This proves the assertion for hidden widths one. For $N=4$ and $d_2=1$ the retained rank is again zero. Write $K=VU$ with $U=X_2$, $V=X_3$. If both vanish at the limit, Lemma 5 applies. Otherwise exactly one vanishes because this product is an outer product. For the vanishing factor (20) and (21) give a nonzero limiting direction by the radial indices. Multiplication by the other nonzero vector is injective on its variations, so $K_*'\ne0$ and Lemma 4 applies.

### 4.4. Full rank at depth four

Suppose $N=4$ and $M$ has full row or column rank. Again write $K=VU$. At least one of $H,P$ is absent, so (19) gives zero raw Hessian and $y$ is empty as in Section 4.3. If both $U,V$ vanish at the limit use Lemma 5. If $K_*'\ne0$ use Lemma 4. We treat the remaining case.

First, $|\Psi|=O(a)$ at the section points. When $P$ is absent put $B=KA$. Then $B\to0$ and
$$
 (f_0)_J=JBB^T-DB^T .
$$
Thus $\sigma_{\min}(D)|B|\le Ca+C'|B|^2$ by (20), giving $|B|=O(a)$ and hence the claim. When $H$ is absent use $B=JK$ and $(f_0)_A=B^TBA-B^TD$ with the same estimate. By (20) and $a^2=o(e)$,
$$
 -\operatorname{tr}(ADJK)\sim e,\qquad
 \langle(f_0)_J,J\rangle\sim e,\qquad
 \langle(f_0)_A,A\rangle\sim e .
$$
Indeed the squared product contributions in the last two contractions are $|JKX_1|^2$ and $|X_NKA|^2$, each at most $|\Psi|^2$. Thus if $J(q)=0$ its direction $J_*'=\lim J/r$ is nonzero by the radial indices, and likewise for $A(q)=0$.

If $U(q)\ne0$, (19) gives $J(q) Z U(q)=0$ for every variation $Z$ of $V$, so $J(q)=0$. Test the cubic Hessian on an $A$ variation $a_1$ and a $V$ variation $Z$. Differentiating the mixed trace derivative along $\zeta$ gives
$$
 -\operatorname{tr}(a_1D J_*' Z U(q)),
$$
nonzero for suitable variations by the rank-one test of Lemma 5. If $V(q)\ne0$, (19) gives $V(q)Z A(q)=0$ for all $U$ variations $Z$, so $A(q)=0$. The mixed test on $J$ and $U$ gives
$$
 -\operatorname{tr}(A_*' D j V(q) Z),
$$
again nonzero.

In either test the squared product has zero mixed contribution at cubic order. Indeed along the raw line through the limit in direction $\zeta$, with parameter $t$, one has $K=O(t^2)$ since $K_*'=0$. Both $\Psi$ and its endpoint derivative are $O(t^2)$, whereas the middle and mixed derivatives are bounded. The mixed derivative of $\tfrac12|\Psi|^2$ is therefore $O(t^2)$ by the product rule. The pure endpoint second derivative is $O(|K|^2)$ and the trace is linear in that endpoint. Hence the cubic has a zero pure endpoint value and a nonzero mixed value. Such a symmetric form takes negative values by adding a sufficiently small signed multiple of the other variation to the endpoint variation. The cubic is the first nonconstant term and Lemma 2 applies.

All the bad limits in Theorem 3 have now been excluded outside null sets. Convergence and restoration of inactive columns as in Section 1 complete the proof. $\square$

## References

[1] [Linear networks of every depth with general widths](../linear-networks-general-widths/PROOF.md).

[2] G. M. Nguegnang, H. Rauhut, U. Terstiege. *Convergence of gradient descent for learning linear neural networks.* arXiv:2108.02040.
