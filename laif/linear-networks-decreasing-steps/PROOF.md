# Gradient descent with steps of order 1/k on linear networks of every depth

## 1. Statement

Let $N\ge2$ and let $d_0,\ldots,d_N,m$ be arbitrary positive integers. For real matrices $W_i$ of size $d_i\times d_{i-1}$, $X$ of size $d_0\times m$ and $Y$ of size $d_N\times m$, consider
$$
 L(W)=\tfrac12|W_N\cdots W_1 X-Y|^2,\qquad
 W(k+1)=W(k)-\eta_k\nabla L(W(k)),\qquad
 t_k=\sum_{1\le i<k}\eta_i .
$$
Use the sum of the Frobenius inner products. Write $|\cdot|$ for the resulting Euclidean norm, also for a single matrix, and $\|\cdot\|$ for operator norm. Let $B$ be a nonempty bounded set of starting tuples. We use either of the following step bounds from [P].

**Arbitrary data.** Take $0<\eta_k<\eta_0(B)$ of [P, Theorem 2], given explicitly in Section 2 below.

**Full row rank.** For $X$ of full row rank suppose that for some $\delta>0$ and $0\le\gamma<1$,
$$
 \|W_{i+1}^TW_{i+1}-W_iW_i^T\|\le\gamma\delta
 \qquad(1\le i<N)
$$
on $B$. Put
$$
 \begin{aligned}
 L_B&=\sup_B L, & M_B&=(\sqrt{2L_B}+\|Y\|)/\sigma_{\min}(X),\\
 K_\delta&=M_B^{2/N}+(N+1)^2\delta, &
 B_\delta&=2\mathrm e N K_\delta^{N-1}\|X\|^2+
 \sqrt{\mathrm e}\,N K_\delta^{N/2-1}\|XY^T\|.
 \end{aligned}
$$
Use the step bound (L) of [P, Theorem 1], read at depth $N$ as in [P, Theorem 3]. Section 2 derives the consequences needed here. We require
$$
 0<\eta_k\le\frac{2(1-\gamma)\delta}{4L_B+(1-\gamma)\delta B_\delta}.
 \tag{L}
$$

**Theorem.** Assume the gradient flow result [1, Theorem 3]. Here [1, Theorem 3] rests on the non-oscillation theorem [2, Theorem 1.1] of arXiv:2612.33902. Under either step bound, for each prescribed schedule with $\sum_k\eta_k=\infty$ and $\eta_k=O(1/k)$, almost every start in $B$ converges to a global minimizer of $L$. There is no rank condition on the effective target. More generally the same conclusion holds if the order bound is replaced by
$$
 \eta_k\le C\exp(-c t_k^\alpha)\quad\text{eventually},\qquad
 \beta=\frac1{2N-2},\qquad \alpha=1-\beta
 \tag{1}
$$
for some $C,c>0$. If $N\ge4$ and the effective target $M$ defined in Section 2 has full row or column rank, one may instead take $\beta=1/(N-2)$ in (1). Every start in $B$ gives a bounded sequence of finite length converging to a critical point. The exceptional set is contained in an ambient Lebesgue null set which can depend on the schedule.

The chosen step bound must hold for every $k$. For any $C>0$ one may take $\eta_k=\min\{\eta_*,C/k\}$, where $\eta_*>0$ is strictly below $\eta_0(B)$ for arbitrary data or at most the right side of (L) under the full row rank hypotheses. Alternatively, take $\eta_k=C/(k+k_0)$ with $k_0$ large enough to satisfy the bound from the first step.

For arbitrary data, $\eta_k=O((\log k)^b/k)$ suffices for $b\le 1/(2N-3)$, subject to the step bound and divergent sum. Indeed $t_k=O((\log k)^{1+\max(b,0)})$ and $\alpha(1+\max(b,0))\le1$. For steps comparable to $(\log k)^b/k$ with larger $b$, integral comparison gives $t_k\asymp(\log k)^{1+b}$, so the arbitrary data bound in (1) fails. This is a threshold for this sufficient condition. With the improved exponent $\beta=1/(N-2)$ (that is, $N\ge4$ and $M$ of full row or column rank), the same computation allows $b\le1/(N-3)$.

Simultaneously for all depths, the decay bounds in (1) amount to $\eta_k=O(\exp(-t_k^a))$ for each $0<a<1$, since the exponents tend to one and a larger exponent absorbs any positive constant in the exponential. No monotonicity or lower bound beyond positivity and divergent sum is needed.

The proof first obtains an explicit gradient inequality by multiplying the layer gradients. It then treats the whole positive space of the physical Hessian at the limit as fast. At the endpoint in (1) we also need the first variation of the Hessian on its kernel. We derive the requisite scaled limit in Section 4. The only dynamical input from [1] is that almost every start of the Euclidean flow $\dot W=-\nabla L(W)$ converges to a global minimizer for arbitrary data and widths.

## 2. Reduction, bounds and finite pullbacks

Let $d=\operatorname{rank}X$. If $d=0$ set $\eta_0(B)=1$. The loss is then constant. Otherwise take $U$ with orthonormal columns spanning $\operatorname{im}X$ and write
$$
 Z=U^TX,\quad S=ZZ^T>0,\quad Q=Z^TS^{-1/2},\quad M=YQ,\quad
 c_X=\tfrac12|Y(I-QQ^T)|^2 .
$$
In the active tuple $x=(B_1,\ldots,B_N)=(W_1U,W_2,\ldots,W_N)$ we have
$$
 L=c_X+\tfrac12|F-M|^2,\qquad F=B_N\cdots B_1 S^{1/2}.
$$
Indeed $Q^TQ=I$ and $Z=S^{1/2}Q^T$. Completing $U$ to an orthogonal matrix shows that the other first layer columns are fixed and both dynamics are Euclidean in $x$. Global minimization reduces to this space, where [1, Theorem 3] applies with data $Z,Y$. Null sets lift by taking products with the inactive space. For (L) we can take $U=I$.

Write $g_i=\nabla_{B_i}L$, $a=|\nabla L|$ and $D_i=B_{i+1}^TB_{i+1}-B_iB_i^T$. Varying adjacent layers by $(A B_i,-B_{i+1}A)$ preserves the product to first order for every $A$, so $g_i B_i^T=B_{i+1}^Tg_{i+1}$. Thus one step gives
$$
 D_i^+-D_i=\eta^2(g_{i+1}^Tg_{i+1}-g_i g_i^T),\qquad
 |D_i^+-D_i|\le\eta^2 a^2.                                      \tag{2}
$$
If $\|D_i\|\le D$ and $\|B_N\cdots B_1\|\le J$, then
$$
 \max_i\|B_i\|^2\le J^{2/N}+2(N-1)D.                              \tag{3}
$$
Start with a top unit right singular vector of $B_1$ and normalize at every multiplication. A gain $h>0$ with normalized output $y$ gives next squared gain at least $|B_i^T y|^2-D\ge h^2-D$. If $\|B_1\|^2>(N-1)D$, the total gain is at least $(\|B_1\|^2-(N-1)D)^{N/2}$. Hence always $\|B_1\|^2\le J^{2/N}+(N-1)D$. Now use $\|B_{i+1}\|^2\le\|B_i\|^2+D$.

### Arbitrary data

Choose $T\ge1$ bounding the starting tuple norms on $B$. With $n_0=d$ and $n_i=d_i$ for $i>0$, set
$$
 \begin{aligned}
 s&=\|S^{1/2}\|, & E&=1+c_X+\tfrac12(sT^N+|M|)^2,\\
 D&=2T^2+1, & J&=(\sqrt{2E}+|M|)\|S^{-1/2}\|,\\
 R&=1+\left[(J^{2/N}+2(N-1)D)\sum_{i=1}^N\min(n_{i-1},n_i)\right]^{1/2},
 & T_1&=R+1 .
 \end{aligned}
$$
Put
$$
 C=sT_1^N+|M|,\quad C_1=NsT_1^{N-1},\quad C_2=N(N-1)sT_1^{N-2},
 \quad G=1+CC_1,\quad H_{\max}=1+C_1^2+CC_2,
$$
$$
 \eta_0(B)=\min\{1/G,1/(2H_{\max}),1/(2E)\}.
$$
For the same choice of $T$, these constants agree with those in [P, (1)], where $H_{\max}$ is denoted by $H$, so $\eta_0(B)$ is the bound in [P, Theorem 2].

In the region $L\le E$, $|D_i|\le D$, the product bound in (3) holds and $|x|\le R$ by the rank bound on each Frobenius norm. On $|x|\le T_1$ the residual has norm at most $C$, and replacing one or two distinct factors by unit variations in all orders bounds the first two derivatives of $F$ by $C_1,C_2$. Thus $a\le G$, $\|D^2 L\|\le H_{\max}$. A step from the region stays in this ball along its segment. Taylor expansion gives
$$
 L-L^+\ge\rho\eta a^2                                             \tag{4}
$$
with $\rho=1/2$. Initially $L\le E$ and $|D_i|\le D-1$. Including the current step, the cumulative change in (2) is at most $2E\max\eta_k<1$ over every finite prefix on which (4) holds. This proves invariance by induction.

### Full row rank under (L)

We may take $L_B>0$, since zero loss already minimizes. Write $\bar\eta$ for the right side of (L). In the region $L\le L_B$, $\|D_i\|\le\delta$, the product norm is at most $M_B$ by using a right inverse of $X$. Hence (3) gives $\|W_i\|^2\le K_\delta$. Each gradient block satisfies
$$
 |g_i|\le \sqrt{2L_B}\,K_\delta^{(N-1)/2}\|X\|.
$$
Since $\eta L_B\le\delta/2$ and $\eta\le 2/B_\delta$, we have $\eta^2|g_i|^2\le\delta/(\mathrm e N)\le K_\delta/(4N^2)$. Thus on the segment the layer norms are at most $D'=\sqrt{K_\delta}(1+1/(2N))$. Writing $P=W_N\cdots W_1$, differentiate $|PX|^2/2-\langle Y,PX\rangle$ twice. On a unit tuple variation the first product derivative has norm at most $\sqrt N (D')^{N-1}$. Each ordered second derivative term contains two variations, of norms $h_i,h_j$, and its pairing with $PXX^T-YX^T$ is bounded by
$$
 h_i h_j (D')^{N-2}((D')^N\|X\|^2+\|XY^T\|).
$$
This follows by cycling the trace and applying the Frobenius inequality to the two varied factors with intervening factors bounded in operator norm. As $\sum_{i\ne j}h_i h_j\le N$, the Hessian norm is at most $2N(D')^{2N-2}\|X\|^2+N(D')^{N-2}\|XY^T\|\le B_\delta$. Thus (4) holds with $\rho=1-\bar\eta B_\delta/2>0$. The cumulative variation in (2) is at most $\bar\eta L_B/\rho=(1-\gamma)\delta/2$. This again proves invariance.

### Null pullbacks

For each step $E_k(x)=x-\eta_k\nabla L(x)$ the Jacobian determinant is a polynomial nonzero at zero. For $N\ge3$ the Hessian there vanishes. For arbitrary data under the first bound use $\eta_k H_{\max}\le1/2$. At depth two in (L) the quadratic form there is $-2\langle Y,V_2V_1X\rangle$, of norm at most $\|XY^T\|$ by the trace inequality. Its product with $\eta_k$ in norm is at most $1/\sqrt{\mathrm e}$ by (L). A nonzero polynomial has null zero set by induction in the variables and integration on lines. Off this set countably many local inverse charts suffice, and smooth local inverses preserve nullity by local Lipschitz bounds. Thus any finite number of steps pulls null sets back to null sets.

## 3. A gradient inequality independent of the widths

We prove at every critical tuple $q$ the local estimate
$$
 |L(x)-L(q)|\le C a^{2N/(2N-1)},\qquad a=|\nabla L(x)|.               \tag{5}
$$
Constants in local estimates can change from line to line. Set $Q_1=B_1 S^{1/2}$ and $Q_i=B_i$ for $i>1$, so $F=Q_N\cdots Q_1$. All layer gradients in these variables are $O(a)$ by fixed linear invertibility. Write $E=F-M$. Multiplying the first and last gradient equations by bounded factors gives
$$
 |F^TE|+|EF^T|=O(a).                                                \tag{6}
$$
At $q$ each positive singular pair of $F(q)$ is therefore a singular pair of $M$ with the same value.

Put $h=\operatorname{rank}F(q)$. Use orthonormal singular bases of $F$ to split off its $h$ large singular values. In these bases write
$$
 F=\begin{pmatrix}\Sigma&0\\0&R\end{pmatrix},\qquad
 M=\begin{pmatrix}M_{11}&M_{12}\\M_{21}&T\end{pmatrix},\qquad
 E_0=R-T,\qquad \tau=|R|.
$$
The diagonal entries of $\Sigma$ stay bounded away from zero and $\tau\to0$. By (6), $M_{11}=\Sigma+O(a)$ and $M_{12},M_{21}=O(a)$. Empty blocks are allowed.

Let $\Lambda$ list the positive singular values at $q$ in decreasing order, with the same ordering for $\Sigma$. Then
$$
 |M_{11}|^2=|\Lambda|^2+O(a^2).                                    \tag{7}
$$
Indeed, for each large pair $u,v$ with value $\sigma$ tending to $\lambda$, we have $Mv=\sigma u+O(a)$, $M^Tu=\sigma v+O(a)$. Hence $(M^TM-\sigma^2 I)v=O(a)$. By the fixed spectral gaps, the part of $v$ outside the $\lambda^2$ eigenspace is $O(a)$, so $|Mv|^2=\lambda^2+O(a^2)$ by orthogonality. Sum over the pairs and use $M_{21}=O(a)$. This also handles multiplicities. At $q$ the residual has squared norm $|M|^2-|\Lambda|^2$. Expanding the current residual and using (7) gives
$$
 L(x)-L(q)=\operatorname{tr}(E_0^T R)-\tfrac12\tau^2+O(a^2).         \tag{8}
$$

The small block $R$ is a product $P_N\cdots P_1$ obtained by restricting the input of $Q_1$ and projecting the output of $Q_N$ in these bases. The layer gradients $G_i$ of $|P_N\cdots P_1-T|^2/2$ with these factors as independent variables are $O(a)$. Indeed replacing $E$ by its embedded block $E_0$ changes the original gradients by $O(a)$, and restriction at the endpoints gives exactly the asserted gradients. This calculation freezes the bases at the point. Put $A=E_0^T R$. We have
$$
 |A|+|R E_0^T|=O(a),\qquad
 G_1^T\cdots G_N^T=A^{N-1}E_0^T .
$$
The first assertion follows from (6). For the second, each transposed gradient is
$P_{i-1}\cdots P_1 E_0^T P_N\cdots P_{i+1}$ with empty products omitted. Multiplication and then right multiplication by $R$ give
$$
 \|A^{N-1}E_0^T\|\le C a^N,\qquad
 |\operatorname{tr} A|\le C a\tau^{1/N}.                            \tag{9}
$$
Indeed $\|A^N\|\le C a^N\tau$ bounds the $N$th power of every eigenvalue in modulus.

We show $\tau^{2-1/N}\le C a$. It suffices to consider $\tau>a$ small. Make further orthogonal changes within the small spaces to diagonalize $E_0$ in singular bases. Its large block $\Gamma$ has size $m'=\operatorname{rank}M-h$ and uniformly bounded inverse. The remaining block $\Gamma_0$ is $O(\tau+a)$. To see this, the singular values of $\operatorname{diag}(M_{11},-E_0)$ differ from those of $M$ by $O(\tau+a)$ by the variational characterization, and $M_{11}$ has $h$ singular values bounded below. In these bases write
$$
 E_0=\begin{pmatrix}\Gamma&0\\0&\Gamma_0\end{pmatrix},\qquad
 R=\begin{pmatrix}R_{11}&R_{12}\\R_{21}&R_{22}\end{pmatrix}.
$$
The first block row and column of $R$ are $O(a)$ by the bounds on $A,R E_0^T$. Moreover $T_{22}=O((\tau+a)^2)$. Indeed group the original $h$ coordinates and the next $m'$ coordinates together in $M$. The resulting leading square block is uniformly invertible, being close to $\operatorname{diag}(M_{11},-\Gamma)$. Both off-diagonal blocks are $O(\tau+a)$ and the Schur complement vanishes because the leading size is the rank of $M$. If this size is zero then $M=0$.

Write $U_1=\Gamma^T R_{11}$ for the leading block of $A$. The lower left block of $A$ is $\Gamma_0^T R_{21}=O((\tau+a)a)$. Therefore
$$
 \|U_1^{N-1}\|\le C a^N+C(\tau+a)a^{N-1},\qquad
 |\operatorname{tr} U_1|\le C a(\tau+a)^{1/(N-1)} .
$$
In fact the leading block of $A^{N-1}$ is $O(a^N)$ by (9) and invertibility of $\Gamma$. Every term differing from $U_1^{N-1}$ contains the lower left block, and all other factors are $O(a)$. The trace bound follows again by eigenvalues. With no large block take this trace as zero. Now
$$
 \operatorname{tr} A-\operatorname{tr} U_1
 =\langle \Gamma_0,R_{22}\rangle=\tau^2+O(a^2+\tau(\tau+a)^2).
$$
Since $a<\tau<1$, (9) and the last two estimates give $\tau^2\le C a\tau^{1/N}+C\tau^3$. Absorb the cubic term. When $\tau\le a$ the claimed bound is immediate. Substitution in (8) and (9) proves (5).

For full row or column rank, the same block decomposition works without the restriction $\tau>a$. The first block row or column then exhausts $R$, so $\tau=O(a)$ and $\operatorname{tr} A=\operatorname{tr} U_1$. The bound on this last trace and (8) give $|L(x)-L(q)|\le C a^{N/(N-1)}$.

For general data the exponent in (5) is sharp even at some nonglobal positive semidefinite critical points. Take $N\ge3$, all widths two, $X=I_2$, $Y=\operatorname{diag}(1,0)$ and $q=0$. The Hessian there vanishes and the target can be attained. Along $W_i=\operatorname{diag}(0,r)$ for every $i$, the excess is $r^{2N}/2$ and $a=\sqrt N\,r^{2N-1}$ for $r>0$. This example concerns the gradient inequality alone.

### Convergence and rate

Put $p=2N$ in general and $p=N$ when $M$ has full row or column rank and $N\ge4$. Thus $\beta=1/(p-2)$ and the local gradient bound is $a\ge c_0'|L(x)-L(q)|^\theta$ with $\theta=1-1/p$.

By Section 2 the iterates are bounded and the loss decreases to a limit. Since $\sum\eta_k a_k^2<\infty$ and $\sum\eta_k=\infty$, some cluster point $q$ is critical, with $L(q)$ equal to the limiting loss. Write $e_k=L(x_k)-L(q)$. A zero excess gives stationarity by (4). Otherwise, whenever $x_k$ lies in the neighbourhood of the gradient bound, concavity gives
$$
 e_k^{1-\theta}-e_{k+1}^{1-\theta}
 \ge (1-\theta)\rho e_k^{-\theta}\eta_k a_k^2\ge c_0\eta_k a_k .
$$
Entering sufficiently close to $q$ with sufficiently small excess prevents exit, since the total length up to and including an exit step would be at most $e_k^{1-\theta}/c_0$. Thus the sequence has finite length and converges to $q$. By convexity of $e^{-(2\theta-1)}$ as a function of $e>0$, (4) and the local gradient bound give
$$
 e_{k+1}^{-(2\theta-1)}-e_k^{-(2\theta-1)}\ge c_1\eta_k.
$$
Consequently with $w_k=t_k^{-\beta}$ for $t_k\ge1$,
$$
 e_k=O(w_k^p),\qquad |x_k-q|=O(e_k^{1/p})=O(w_k).                   \tag{10}
$$
If an iterate is stationary, then $x_k=q$ from that index onwards, so (10) holds and the scaled limit in (11) is $v_*=0$. The flow and the descent steps both fix $q$. In the setting of Section 7, for any sufficiently late $J$ we therefore have $R_k(0)=0$ for all $k\ge J$. The unique fixed point is then $d=0$, so $z_J=x_J=q$. If $q$ is nonglobal, it belongs to the null set of flow starts converging to a nonglobal critical point by [1, Theorem 3].

**Shorter argument for steps of order $1/k$.** For this case $t_k\le C(1+\log k)$, so $\eta_k\le C'\exp(-c't_k)$. In the rest of the proof one may replace $\beta$ by any $\widetilde\beta\in(0,\beta)$, for instance $\widetilde\beta=\beta/2$, and use $w_k=t_k^{-\widetilde\beta}$ and $\alpha=1-\widetilde\beta$. The schedule still satisfies (1) with this $\alpha$. By (10) the scaled position now tends to zero. Thus one may omit Section 4, use only the first paragraph of Section 5 to exclude negative Hessian eigenvalues, and proceed to Section 6 with $T_3=B_0=0$ in (15). In this argument the frame is constant along each tail. The same simplification applies whenever the schedule admits a strictly larger exponent in (1).

## 4. A limit at the scale of (10)

We prove
$$
                   (x_k-q)/w_k\longrightarrow v_* .                 \tag{11}
$$
This step will let us treat an arbitrarily small $c$ in (1).

### Elementary real algebraic facts

We give details of the semialgebraic tools used below, following [1, Section 2]. A semialgebraic set is given by a finite Boolean combination of polynomial sign tests with real coefficients. For a map we use its graph. A finite list of polynomials admits a finite decomposition into connected smooth semialgebraic cells of constant signs, formed successively by graphs and open strips in the next variable, allowing infinite bounds.

Indeed, split the line at the finitely many roots of the nonzero polynomials. For the induction step enlarge the list by all derivatives in the last variable $z$. In the preceding variables use as tests the coefficients and enough polynomial minors to fix the number of distinct complex roots of the product $P$ of the specialized nonzero members. For degree $d>0$ the nullity of
$$
 (A,B)\longmapsto AP+BP',\qquad \deg A<d-1,\quad \deg B<d
$$
equals the degree of $\gcd(P,P')$, since after division by this common factor the two polynomials are coprime and kernel pairs are multiples of the interchanged quotients with one sign reversed. Thus the rank determines the number of distinct roots. Include the minors for every possible subset and degree, truncating to that degree. Constant products need no test.

On a connected base cell the degrees and number of distinct product roots are fixed. By continuity of the multiset of roots, small disjoint discs about them each keep exactly one distinct root locally, with unchanged multiplicities in every member. This continuity follows by normalizing to monic polynomials, using local boundedness of the roots from the coefficients and taking subsequences in the factorization. Conjugation preserves reality of the real roots. The ordered real roots vary smoothly by applying the implicit function theorem to the derivative one order below the multiplicity. Their graphs and intervening strips are connected and have constant signs. They are semialgebraic because the signs of the enlarged list distinguish the pieces in each fibre. In fact for one polynomial a prescribed sign list of all derivatives including order zero cuts out an interval, possibly empty or a point, by descending induction using monotonicity on the preceding interval. Intersect these intervals for the list. This proves the decomposition.

Projection now takes unions of cells to unions of base cells, so quantifiers can be eliminated by projection and complementation. This also makes derivatives semialgebraic by their limit formulas. For nonempty fibres a semialgebraic selection is obtained by choosing an available cell over each base cell and taking graph values or interior points of strips successively, using midpoints, a unit offset from a single bound or zero for an entire line. A one-variable semialgebraic function is smooth and monotone on a sufficiently short interval next to zero by decomposing its graph and splitting at derivative sign changes.

A positive such function is comparable to a rational power of the argument. Indeed a polynomial relation holds on its graph, since at least one of the finitely many nonzero polynomials describing the graph must vanish at each point, and one can multiply them. The largest two monomials in absolute value after collecting terms are comparable by cancellation. Their indices stabilize by semialgebraicity, and their powers of the function must differ. Division proves the assertion. It follows that for a bounded semialgebraic curve $v(s)$, $s|v'(s)|=O(s^\epsilon)$ for some $\epsilon>0$, since its coordinate derivatives are absolutely integrable and each nonzero absolute derivative is comparable to a power. Also $|s'(r)|/s(r)=O(1/r)$ for positive semialgebraic $s(r)$ tending to zero. Indeed if the derivative is nonzero, integrate its power comparison from zero to $r$ using monotonicity.

### The rescaled potential

Set
$$
 G(s,v)=s^{-p}(L(q+sv)-L(q))-\tfrac{\beta}{2}|v|^2,\qquad
 g=\nabla_v G,\qquad s>0.
$$
For any fixed bounds on $|v|,|G|$, there is $\nu>0$ such that
$$
                     |s G_s|\le C s^\nu(1+|g|).                    \tag{12}
$$
Maximize the ratio on the left divided by $1+|g|$ on the closed bounded fibres. If nonempty arbitrarily near zero they are nonempty on a short interval. Choose a semialgebraic maximizer $v(s)$. Differentiate $G(s,v(s))$ and use the bounded curve estimates for both $v(s)$ and this bounded value. Division by $1+|g|$ proves (12).

For each fixed $l$ and rational $0<d'<\nu$, there are $0<\theta'<1$ and $c'>0$ such that on the same bounded region
$$
 |g|\ge c' r^{\theta'}\quad\text{if}\quad
 r=G(s,v)-l>0,\quad s^{d'}\le r,\quad r\ \text{sufficiently small}. \tag{13}
$$
If the fibres occur arbitrarily close to zero, take a semialgebraic selection $(s(r),v(r))$ with $|g|$ at most the fibre infimum plus $r^2$. The infimum is semialgebraic by its quantified definition. Differentiating the level equation gives
$$
 1\le C r^{\nu/d'-1}(1+|g|)+|g|\,|v'(r)|.
$$
Here we used (12) and the logarithmic derivative bound for $s(r)$. Since $|v'(r)|=O(r^{-1+\epsilon})$ for some $\epsilon>0$, absorption proves (13) on the selection with some $0<\theta'<1$, hence also on the fibre after decreasing the constant.

Apply these estimates with $s=w_k$, $v=v_k=(x_k-q)/w_k$, $h=\eta_k/t_k$. Both $v_k$ and $G_k=G(w_k,v_k)$ are bounded by (10). We have $\sum h=\infty$ by $\Delta\log t_k=\log(1+h)$. Since $s^{p-2}=1/t_k$ and $\nabla L(q+sv)=s^{p-1}(g+\beta v)$, the step reads
$$
 w_{k+1}=s(1+h)^{-\beta},\qquad
 v_{k+1}=(1+h)^\beta(v-h(g+\beta v)).
$$
Thus $\Delta v=-h g+O(h^2(1+|g|))$. We obtain for late steps
$$
 G_{k+1}-G_k\le-\tfrac12 h |g|^2+C h s^\nu .                        \tag{14}
$$
For details, on the segment in $(s,v)$ the first and second derivatives are bounded by a fixed power of $1/s$ since $v$ stays bounded and the two scales are comparable. The same holds for $|g|$. Hence the Taylor remainder and errors from the first order increments are $O(h^2 s^{-D})$ for some finite $D$, which is $o(h s^\nu)$ by (1). The linear scale term is $-\beta h sG_s$, controlled by (12) and the elementary quadratic inequality.

Choose rational $0<d'<\nu$. Adding $w_k^{d'}$ to $G_k$ gives a bounded sequence decreasing eventually to some $l$, with excess $H_k=G_k+w_k^{d'}-l$ satisfying
$$
 H_k-H_{k+1}\ge c_2 h (|g|^2+s^{d'}).
$$
Indeed the added term drops by $(\beta d'+o(1))h s^{d'}$. In particular $G_k\to l$. If $H_k\ge2s^{d'}$, (13) applies with $r\ge H_k/2$. Otherwise $H_k^{1/2}\le\sqrt2 s^{d'/2}$. With $\vartheta=\max(\theta',1/2)<1$ we get $H_k^\vartheta\le C(|g|+s^{d'/2})$. Concavity of the power $1-\vartheta$ now gives $\sum h (|g|+s^{d'/2})<\infty$. The increment formula proves finite length of $v_k$ and (11).

## 5. Hessian splitting and null exclusions

First discard limits with a negative Hessian eigenvalue. Around each such centre split into the negative eigenspace and its orthogonal complement. Let $b=\xi+z$ be a difference in this splitting with $|z|\le |\xi|$, and let $\lambda>0$ be the smallest absolute negative eigenvalue. On a sufficiently small ball the Hessian differs from the central one by at most $\lambda/8$. For late steps the central linear step has norm at most one on the complement and expands the first component by at least $1+\eta_k\lambda$. Integration over the chord gives $|\xi^+|\ge(1+\eta_k\lambda/2)|\xi|$ and $|z^+|\le(1+\eta_k\lambda/4)|\xi|$. A nonzero such difference cannot remain in the ball forever, since the expansion product diverges. Confined starts at a common late index thus form a graph with Lipschitz constant at most one over a subset of the complement. This is null by ball coverings in lower dimension. Countable subcovers of the balls and all integer entry times, with Section 2, suffice.

For a positive semidefinite limit put
$$
 H=D^2 L(q),\quad K_0=\ker H,\quad P=\operatorname{proj}_{K_0},\quad
 T_3=D^3 L(q)[v_*,\cdot,\cdot],\qquad B_0=P T_3 P|_{K_0}.
$$
We now use the entire orthogonal complement $K_0^\perp$ as the fast space. In particular any positive directions arising from middle layers are included. From (11),
$$
 D^2 L(x_k)=H+w_k T_3+o(w_k).                                        \tag{15}
$$
We show that limits with $B_0$ having a negative eigenvalue occur only on a null set. We include the argument for differing limits.

Work near a fixed pair $(q_*,v_*^{\,0})$ of limit and scaled limit with this property, keeping $\operatorname{rank} H$ and the number of negative eigenvalues of $B_0$ fixed. The kernel projection and the projection onto the negative space $U_-$ of $B_0$ are continuous there relative to these restrictions, with uniform gaps for the nonzero spectrum of $H$ and negative spectrum of $B_0$. This follows by taking convergent subsequences of orthonormal eigenbases and using continuity of ordered eigenvalues. Write $\lambda>0$ for a common lower bound on the absolute negative eigenvalues of $B_0$.

For two such pairs let $d=q'-q$. We claim
$$
                |\operatorname{proj}_{U_-} d|\le C|d|^2.            \tag{16}
$$
Indeed stationarity implies $Hd=O(|d|^2)$, so $(I-P)d=O(|d|^2)$. Also $P D^2 L(q') P=O(|d|^2)$, since $D^2 L(q')P=O(|d|)$ and the projection of $P$ onto the positive space at $q'$ has norm $O(|d|)$ by the gap. Taylor expansion gives $P D^3 L(q)[d,\cdot,\cdot]P=O(|d|^2)$ in matrix notation. We need $v_*\in K_0$ here. This follows from (10) and the Taylor expansion of the loss divided by $w_k^2$, which gives $\langle H v_*,v_*\rangle=0$. By symmetry of the third derivative we get $B_0 P d=O(|d|^2)$, proving (16).

Restrict both tails from a common index on by $|(x_k-q)/w_k-v_*|\le\delta_1$ and its counterpart, with $\delta_1$ small. Split their difference in the spaces of the first pair as
$$
 b=x'_k-x_k=\xi+z+f\quad\text{in}\quad
 U_-\oplus(K_0\ominus U_-)\oplus K_0^\perp .
$$
Consider $|z|\le|\xi|$, $|f|\le\epsilon_0 |\xi|$ with $0<\epsilon_0\le1$. In this cone $|d|\le\sqrt3 |\xi|+Cw_k$ and $|\xi|\le C|d|^2+Cw_k$ by (16). Shrink the pair neighbourhood to absorb the quadratic term. Thus $|d|+|b|\le C w_k$, uniformly for $\delta_1,\epsilon_0\le1$.

On the chord let $\mathcal A$ denote the Hessian averaged over the segment. Its fast block is uniformly positive definite when present and the mixed block is $O(w_k)$. Its kernel block satisfies
$$
 \|P\mathcal A P|_{K_0}-w_k B_0\|\le\epsilon w_k                     \tag{17}
$$
for arbitrarily small $\epsilon>0$ by shrinking the pair neighbourhood, decreasing $\delta_1$ and starting sufficiently late. Indeed at fraction $u$ the displacement from $q$ is $u d+w_k v_*+O(w_k(\delta_1+|v_*'-v_*|))$. The compressed linear term in $d$ is $O(|d|^2)$ as in (16), and the quadratic remainder is $O(w_k^2)$.

The difference step is $(I-\eta_k\mathcal A)b$. In the kernel it differs from $(I-\eta_k w_k B_0)(\xi+z)$ by at most $(\sqrt2\epsilon+C\epsilon_0)\eta_k w_k |\xi|$. Choose $\epsilon_0$ and then $\epsilon$ so the coefficient is at most $\lambda/4$, using the preliminary uniform mixed bound. The complementary kernel block of the model step has norm at most one for late steps. Therefore
$$
 |\xi^+|\ge(1+3\lambda\eta_k w_k/4)|\xi|,\qquad
 |z^+|\le(1+\lambda\eta_k w_k/4)|\xi|.
$$
The fast component is at most $((1-\kappa\eta_k)\epsilon_0+C\eta_k w_k)|\xi|\le\epsilon_0|\xi|$ for some $\kappa>0$ and late steps. Hence the cone is invariant. Since $\sum\eta_k w_k=\infty$ by integration, nonzero differences in the cone contradict boundedness.

By continuity, after shrinking again every difference whose projection onto the complement of the central negative space has norm at most a fixed small multiple of its central negative projection belongs to the cone of the first pair. Thus the restricted starts are again a Lipschitz graph over a lower dimensional space. There are finitely many rank and index choices and countable subcovers of the relative pair neighbourhoods by second countability. Taking all sufficiently late integer entry times covers (11). This proves the exclusion, including finite pullbacks.


## 6. Local estimates for the comparison

We need only consider tails for which $H$ and $B_0$ are positive semidefinite. In the fixed splitting $K_0^\perp\oplus K_0$ of a given pair, write $H_f$ for the positive block. Define a skew matrix $S_0$ by its upper right block $-H_f^{-1}(T_3)_{fs}$, its lower left block the negative transpose and zero diagonal blocks. Here $(T_3)_{fs}$ maps the kernel into the fast space. If a space is absent use zero. Put $O_k=\exp(w_k S_0)$, an orthogonal matrix. Expanding (15) gives
$$
 O_k^T D^2 L(x_k) O_k
 =\operatorname{diag}(H_f+w_k (T_3)_{ff},w_k B_0)+o(w_k),
$$
since the order $w_k$ term is $T_3+HS_0-S_0 H$. Also $\|O_{k+1}-O_k\|=O(\eta_k w_k/t_k)$. In the moving frame the derivative of the descent step is thus
$$
 O_{k+1}^T DE_k(x_k) O_k=L_k+o(\eta_k w_k),\qquad
 L_k=\operatorname{diag}(A_k,I),\qquad
 \|A_k\|\le1-\kappa\eta_k w_k .                                    \tag{18}
$$
Here the first space $V$ is $K_0^\perp$ plus the positive space of $B_0$ in $K_0$, the second space $Z_0$ is its orthogonal complement, and $A_k$ consists of $I-\eta_k(H_f+w_k(T_3)_{ff})$ and $I-\eta_k w_k B_0$ on the respective summands. For sufficiently late steps the bound follows from the positive spectral gaps and $\eta_k\to0$. Use any $\kappa>0$ for an empty first space. These frames act only on differences and errors. The positions and both dynamics remain in physical coordinates.

Let $F_k$ now denote the time $\eta_k$ map of the physical negative gradient flow. On a closed ball containing the tails with a fixed interior margin we have, for late steps,
$$
 \|F_k-E_k\|_{C^1}\le C_0\eta_k^2,\qquad
 \|D^2F_k\|+\|D^2 E_k\|\le C_0\eta_k .                              \tag{19}
$$
Indeed the vector field is smooth on a larger ball and has bounded speed there, giving a common local time of existence. The maps agree at duration zero and have the same first duration derivative there. Taylor expansion in duration, with spatial derivatives by smooth dependence, gives (19).

Use $u_k=t_k^\alpha$ and $m_k=\eta_k w_k$. For late steps
$$
 \alpha m_k/2\le u_{k+1}-u_k\le\alpha m_k,\qquad \Delta u_k\le1.       \tag{20}
$$
In particular $w_k$ is a negative power of $u_k$. Products of $A_k$ from $i+1$ to $l-1$ have norm at most $\exp(-\kappa(u_l-u_{i+1}))$ by (18), (20). For $0<a<\kappa$ we record a summation bound. A forcing $|h_i|\le D_h m_i e^{-a u_i}$ on $J\le i<L$ gives
$$
 \left|\sum_{i=J}^{l-1} A_{l-1}\cdots A_{i+1}h_{i,V}\right|
 +\left|\sum_{i=l}^{L-1}h_{i,Z_0}\right|
 \le K_a D_h e^{-a u_l}                                             \tag{21}
$$
for $J\le l\le L$ finite, allowing $L=\infty$. Empty products are identities. After multiplication by $e^{a u_l}$ the forward summands are bounded by $D_h e^a m_i e^{-(\kappa-a)(u_l-u_{i+1})}$, the backward ones by $D_h m_i e^{-a(u_i-u_l)}$. Use $m_i\le2\Delta u_i/\alpha$ and compare with the integrals of these exponentials, paying at most a factor $e^\kappa$ for sampling at an endpoint. This gives a finite constant independent of all indices.

For clarity we specify the uniform choices. Work on one ball with margin one, with a fixed positive rational lower bound $\kappa$ in (18), and with fixed dimension of $V$. Fix a reference plane $V_0$ of this dimension and require
$$
              \|\operatorname{proj}_{O_J V}-\operatorname{proj}_{V_0}\|
                  \le 1/4 .                                       \tag{22}
$$
Use the common initial condition that the physical displacement at index $J$ lies in $V_0^\perp$. In the frame of the tail this reads $d_{J,V}=T_J d_{J,Z_0}$ with $\|T_J\|\le1/3\le1$. Indeed the projection onto $O_J V$ of a vector in $V_0^\perp$ has length at most a quarter of its norm. The complementary projection therefore has length at least three quarters of the norm. It is injective and hence surjective by dimension, giving the graph and the stated bound. The plane condition is important when comparing two tails.

Choose $0<\lambda<\min(c,\kappa)$, $\mu=\lambda/2$, $a'=(\lambda-\mu)/2$. For a small $\epsilon>0$ and all $k\ge J$ require the remainder in (18) to have norm at most $\epsilon m_k$. We choose $\epsilon$ sufficiently small below, then take $J$ sufficiently large. Constants can depend on the ball, schedule, $\kappa$ and the chosen exponents. The bounds used below are uniform in the tail and in large $J$.

## 7. A close flow line

Seek $z_k=x_k+O_k d_k$, $z_{k+1}=F_k(z_k)$, with $\sup_{k\ge J} e^{\lambda u_k}|d_k|\le1$. For $|d|\le e^{-\lambda u_k}$ put
$$
 R_k(d)=O_{k+1}^T(F_k(x_k+O_k d)-E_k(x_k))-L_k d.
$$
Equations (1), (18), (19) give for large $J$
$$
 |R_k(0)|\le C_0\eta_k^2\le\epsilon m_k e^{-\lambda u_k},\qquad
 \operatorname{Lip} R_k\le2\epsilon m_k.                            \tag{23}
$$
Indeed $\eta_k e^{\lambda u_k}/w_k\to0$ and $e^{-\lambda u_k}/w_k\to0$. All translated points stay in the ball.

On the closed unit ball of this weighted supremum norm, first set
$$
 \widehat d_{l,Z_0}=-\sum_{i=l}^\infty R_{i,Z_0}(d_i),
$$
and then set
$$
 \widehat d_{l,V}=A_{l-1}\cdots A_J T_J\widehat d_{J,Z_0}
       +\sum_{i=J}^{l-1}A_{l-1}\cdots A_{i+1}R_{i,V}(d_i).
$$
The propagated initial term costs at most the weighted bound on the backward sum since $\lambda<\kappa$. Thus (21), (23) bound the output norm by $6 K_\lambda\epsilon$ and the Lipschitz constant by $4 K_\lambda\epsilon$. Choose $6K_\lambda\epsilon<1/2$. Multiplication by the weights identifies the space with bounded sequences, so completeness gives a unique fixed point by contraction. Subtraction gives $d_{k+1}=L_k d_k+R_k(d_k)$ and the required initial condition. Hence $z_k$ samples one physical flow line starting at $z_J$ at elapsed time zero, with the same limit as $x_k$. Between sampling times bounded speed and $\eta_k\to0$ give the same continuous limit.

## 8. Inverse Lipschitz bound

For two starts in the same restricted set of Section 9, let $b_k=x_k-\bar x_k$, $B=|b_J|$ in this section only. Write $e_k=z_k-x_k$, $\bar e_k=\bar z_k-\bar x_k$ for the physical displacements and use the frame of the first tail alone to put $D_k=O_k^T(e_k-\bar e_k)$. Both displacements at $J$ are in $V_0^\perp$, hence $D_{J,V}=T_J D_{J,Z_0}$ in the first frame. No regularity of the frames as functions of the start is required.

For small $\delta_2>0$ take $L$ to be the first $k\ge J$ with $|b_k|>\delta_2 w_k$, or infinity. For $J\le i<L$, integration of the step derivative on the chord using (18), (19) gives
$$
 |b_{i+1}|\le(1+(\epsilon+C_0\delta_2)m_i)|b_i|.
$$
Taking $2(\epsilon+C_0\delta_2)/\alpha\le\mu$ gives
$$
 |b_i|\le B e^{\mu(u_i-u_J)}                                        \tag{24}
$$
up to and including a finite exit by (20). At such an exit
$$
 |D_L|\le2 e^{-\lambda u_L}
 \le \frac{2B}{\delta_2 w_L}e^{-(\lambda-\mu)u_L}.                    \tag{25}
$$
At infinity $D_i\to0$.

Before exit subtract the two physical displacement equations and use the first frame to write $D_{i+1}=L_i D_i+h_i$. The difference of $F_i(x_i+e_i)$ and $F_i(x_i+\bar e_i)$ after subtracting the framed linear term costs at most $2\epsilon m_i |D_i|$ by (23). The remaining term is the difference at $x_i,\bar x_i$ of $x\mapsto F_i(x+\bar e_i)-E_i(x)$, followed by an orthogonal map. Its norm is at most $C_0\eta_i(\eta_i+e^{-\lambda u_i})|b_i|$ by (19) on the translated chords. By (1), (24),
$$
 |h_i|\le2\epsilon m_i |D_i|+c_3 B\eta_i e^{-(\lambda-\mu)u_i}.
$$
Put $\mathcal E=\sup e^{a'u_i}|D_i|$ over finite $J\le i\le L$. This is finite by the individual displacement bounds. Since $e^{-a'u_i}/w_i$ is bounded, the forcing is at most
$$
          (2\epsilon \mathcal E+c_4 B)m_i e^{-a'u_i}.
$$
The weighted terminal contribution to the backward sum is at most $c_5 B$ by (25), or zero at infinity. Iterate the $V$ equation forward and sum the $Z_0$ equation backward. As in Section 7 the initial term costs at most the bound for the backward solution, including its terminal term. By (21),
$$
 \mathcal E\le 2 c_5 B+2 K_{a'}(2\epsilon \mathcal E+c_4 B).
$$
This includes $L=J$. Choose also $4K_{a'}\epsilon<1/2$. We obtain $\mathcal E\le c_6 B$ independently of large $J$. Thus after increasing the lower bound on $J$,
$$
 |e_J-\bar e_J|\le c_6 e^{-a'u_J}|x_J-\bar x_J|\le\tfrac12 |x_J-\bar x_J|,
 \qquad |z_J-\bar z_J|\ge\tfrac12 |x_J-\bar x_J| .                  \tag{26}
$$
The exponents and summation constants were fixed first, then $\epsilon,\delta_2$, then the lower bound on $J$.

## 9. Countable cover and conclusion

Consider starts with nonglobal limits. Outside the null sets excluded in Section 5, both $H$ and $B_0$ are positive semidefinite. Take closed balls about zero of positive integer radius $r$, allowing a margin of one. For each ball fix a positive rational $\kappa$, a possible dimension $n_V$ of $V$ and a plane $V_0$ of that dimension from a countable dense family, for instance the spans of independent rational vectors. For each such choice fix the exponents and constants of Sections 6 to 8, including $\epsilon$ and $\delta_2$, and choose $0<\delta_1\le1$. Let $J_0$ be large enough for the uniform estimates of those sections.

For each integer $J\ge J_0$ let $A$ consist of the starts $x_J$ at index $J$ satisfying all the following conditions.

* The tail converges to a nonglobal critical point $q$ and has scaled limit $v_*$ as in (11). Both $H$ and $B_0$ are positive semidefinite.
* The space $V$ has dimension $n_V$ and (22) holds at $J$ with the chosen $V_0$.
* For every $k\ge J$ we have $|x_k|\le r-1$ and $|(x_k-q)/w_k-v_*|\le\delta_1$.
* For every $k\ge J$ the remainders in (15) and (18) have norms at most $\epsilon w_k$ and $\epsilon m_k$, respectively, and $\|A_k\|\le1-\kappa m_k$.

These sets form a countable family. Every remaining tail eventually satisfies the restrictions by (11), (15) and (18). Indeed one can choose a positive rational lower bound for the gap in (18) and a plane $V_0$ at projection distance strictly less than $1/4$ from $V$. Then $O_k\to I$ gives (22) for all sufficiently large $J$.

On each $A$ the limit and scaled limit determine the splitting, and Section 7 defines the map $\Phi(x_J)=z_J$. For a stationary tail starting at $q$ this gives $\Phi(q)=q$ as in Section 3. Section 8 compares two starts in the same $A$, so both physical displacements at $J$ lie in the same $V_0^\perp$.

The image $\Phi(A)$ lies in the null set of flow starts converging to nonglobal critical points by [1, Theorem 3]. By (26), $\Phi$ is injective and its inverse on $\Phi(A)$ is $2$-Lipschitz. A Lipschitz map on a subset of a null set in equal dimensions has null image by covering with balls, with no measurability requirement on the subset. Applying this to the inverse shows that $A$ is null. The finite pullbacks of Section 2 and a countable union prove the assertion in active space. Restoring the fixed columns completes the proof. $\square$

## References

[P] *Gradient descent on linear networks with three and more layers*. [PROOF.md](../linear-networks-gradient-descent/PROOF.md).

[1] *Linear networks of every depth with general widths*. [PROOF.md](../linear-networks-general-widths/PROOF.md).

[2] T. Do, A. Jentzen, B. Kuckuck. *Non-oscillation of gradient trajectories for definable potentials.* arXiv:2612.33902.

