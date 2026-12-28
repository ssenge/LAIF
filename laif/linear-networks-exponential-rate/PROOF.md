# Exponential convergence and Morse-Bott minima of deep linear networks

## 1. Statements

Let $N\ge1$ and let $p_0,\ldots,p_N,m$ be positive integers. For real matrices
$$
 W_i\in\mathbb R^{p_i\times p_{i-1}},\qquad
 X\in\mathbb R^{p_0\times m},\qquad Y\in\mathbb R^{p_N\times m}
$$
consider
$$
 L(W)=\tfrac12|W_N\cdots W_1 X-Y|^2,\qquad \dot W=-\nabla L(W).
$$
The metric is the sum of the Frobenius inner products. We denote the associated norms by $|\cdot|$ and operator norms by $\|\cdot\|$. Almost every start refers to Lebesgue measure on the full weight space. A minimizer $q$ is **Morse-Bott** if near $q$ the critical set is a smooth submanifold with tangent space at $q$ equal to $\ker D^2L(q)$. Locally this manifold consists of minima, since $L$ is constant along its paths.

The non-oscillation hypothesis is [2, Theorem 1.1] in the form of [1, Section 1]. For an open $U\subset\mathbb R^k$, a $C^1$ function $\phi:U\to\mathbb R$ and a set $A\subset U$, all definable in one o-minimal structure, a $C^1$ solution $x$ of $\dot x=\nabla\phi(x)$ on an interval with nonempty interior has $x^{-1}(A)$ a finite union of intervals and points. Only the semialgebraic case is needed.

**Theorem 1 (under the non-oscillation hypothesis).** For every depth, all widths and all data, almost every start gives a solution converging to a Morse-Bott global minimizer $W_\infty$. There are $C,c>0$ depending on the start such that for all $t\ge0$,
$$
 L(W(t))-\min L\le C e^{-ct},\qquad |W(t)-W_\infty|\le C e^{-ct}.
$$

**Theorem 2.** At depth $N=2$ the conclusion of Theorem 1 holds for all widths and data.

For the rank test put $d_0=d=\operatorname{rank}X$, $d_i=p_i$ for $i\ge1$,
$$
 D_*=\sum_{i=1}^N d_i d_{i-1},\qquad D_{\rm in}=p_1(p_0-d),\qquad
 \rho=\operatorname{rank}(YX^T),\quad b=\min_{0\le i\le N}d_i,\quad r=\min(b,\rho).
$$
Write $\Pi_X$ for orthogonal projection onto the row space of $X$. At a global minimizer define the prefix and suffix ranks by
$$
 l_i=\operatorname{rank}(W_i\cdots W_1 X)\quad(0\le i\le N),\qquad
 s_i=\operatorname{rank}(W_N\cdots W_{i+1})\quad(1\le i\le N),\qquad s_0=r .
$$
Empty products are identities, so $l_0=d$ and $s_N=d_N$. The convention for $s_0$ restricts the domain of the full product to $\operatorname{im}X$. We have $l_N=r$. Put
$$
 m_i=l_{i-1}-l_i,\qquad n_i=s_i-s_{i-1}\quad(1\le i\le N),\qquad
 h_i=d_i-l_i-s_i+r\quad(0\le i\le N).
$$

**Theorem 3.** If $d=0$ every tuple is Morse-Bott with zero Hessian. For $d>0$ the following statements hold at every global minimizer.

* In the saturated case $b\le\rho$ the minimizer is Morse-Bott. The Hessian rank is $r(d+d_N-r)-e$, where $e$ counts the pairs $i\le r<j\le\rho$ of equal singular values of $Y\Pi_X$ in decreasing order, with multiplicities.
* In the unsaturated case $\rho<b$ the Hessian kernel in the active variables has dimension
$$
 D_*-r(d+d_N-r)-\sum_{1\le j\le i\le N} n_jm_i . \tag{2}
$$
  The local dimension of the active minimum set equals (2) precisely when the minimizer is Morse-Bott. Both conditions are equivalent to the absence of a pair
$$
 1\le i<j\le N,\qquad m_i n_j>0,\qquad h_i h_{i+1}\cdots h_{j-1}>0. \tag{3}
$$
  In full weight space the Hessian rank is unchanged, and $D_{\rm in}$ is added to the kernel dimension and to the local dimension.

Local dimension here can be taken as the largest dimension of smooth submanifolds contained in the set in arbitrarily small neighbourhoods.

**Proposition 1.** For every $N\ge2$ and every $a>0$ there are data and a start for which
$$
 L(W(t))-\min L=\tfrac12\big(a^{-(2N-2)}+(2N-2)t\big)^{-N/(N-1)} .
$$

## 2. Reduction and the saturated case

By [1, Section 2, active variables and minimum value], for $d>0$ choose an orthonormal frame $U$ for $\operatorname{im}X$ and set
$$
 Z=U^TX,\qquad S=ZZ^T>0,\qquad Q=Z^TS^{-1/2},\qquad M=YQ.
$$
Then $Q^TQ=I$, $QQ^T=\Pi_X$, $YX^T=MS^{1/2}U^T$ and $Y\Pi_X=MQ^T$. Thus $M$ has rank $\rho$ and the indicated positive singular values. The physical active tuple is $B=(W_1U,W_2,\ldots,W_N)$. The other $D_{\rm in}$ coordinates are constant and free. In algebraic layers $C_1=B_1 S^{1/2}$, $C_i=B_i$ for $i>1$,
$$
 F=C_N\cdots C_1,\qquad L=c_X+\tfrac12|F-M|^2,\qquad
 c_X=\tfrac12|Y(I-\Pi_X)|^2 .
$$
The minimum is $c_X+\tfrac12\sum_{j>r}\sigma_j(M)^2$. At a minimum $F$ retains the first $r$ positive singular values, allowing choices within ties, by the critical product description in [1, Section 3] and this minimum formula. In particular $l_N=r$. At depth one this follows directly from $F=M$.

All solutions exist globally, are bounded, have finite length and converge to a critical point by [1, Theorem 1, Section 2]. We work in active space and lift null sets by Fubini. Smooth charts and inverse time maps preserve nullity locally. Indeed each finite time map is a smooth diffeomorphism onto its open image by uniqueness and smooth dependence along finite orbit segments. A locally Lipschitz map in equal dimensions takes null sets to null sets by covering with balls, and the same argument gives null images for lower dimensional domains. Countably many local pieces suffice throughout.

Write $f=L-\min L$. In coordinates $B=\chi(\xi)$ we also write $f$ for the pullback. The velocity is $-G\nabla_\xi f$ with $G=((D\chi)^TD\chi)^{-1}$. On smaller coordinate boxes the two gradient norms are comparable. Hessians at critical points transform by congruence. Constants $c,C>0$ may vary, and $\asymp$ denotes two-sided bounds by positive constant multiples.

For $d=0$ the claims follow from constant loss. At depth one the active loss has positive definite Hessian and
$$
 B_1(t)-MS^{-1/2}=(B_1(0)-MS^{-1/2})e^{-tS}.
$$
The Hessian rank is $dd_N$ and no pair (3) exists. In the saturated case $r(d+d_N-r)=dd_N$ and $e=0$. In the unsaturated case (2) equals $dd_N-r(d+d_N-r)-(d-r)(d_N-r)=0$. Henceforth $d>0$ and $N\ge2$.

At a minimum choose singular bases so that $F_*=\operatorname{diag}(\Lambda,0)$ and $M=\operatorname{diag}(\Lambda,T)$ with $\Lambda=\operatorname{diag}(\sigma_1,\ldots,\sigma_r)$ and $T$ the remaining rectangular diagonal block. Use the product coordinates of [1, Section 3, product coordinates]. The construction there needs only that the retained block is invertible and the central product has this form. There are independent residual layers $X_i:E_{i-1}\to E_i$ on spaces of dimensions $b_i=d_i-r$, passive coordinates and
$$
 u=(F_{11}-\Lambda,F_{12},F_{21}),\quad
 w(u)=u_{21}(\Lambda+u_{11})^{-1}u_{12},\quad P=X_N\cdots X_1,
$$
with
$$
 L-c_X=\tfrac12|u|^2+\tfrac12|P+w(u)-T|^2 .
$$
Here $|u|^2$ is the sum of the three squared block norms, and $P$ is the Schur complement of $F_{11}$. At the centre $u=P=0$. For $r=0$ use $X_i=C_i$ and omit $u,w$.

We record the ranks in these coordinates. For $r>0$ let $L_i$ be the lower unit block triangular matrix with lower left block $(\mathcal F_i)_{21}(\mathcal F_i)_{11}^{-1}$ for the prefix $\mathcal F_i=C_i\cdots C_1$, and $L_0=I$. Then $L_i^{-1}C_i L_{i-1}$ is upper block triangular with invertible leading block and lower diagonal block $X_i$. Indeed it takes the leading plane to the leading plane by the prefix identity. If $C_i$ has blocks $a,b',c',e'$ and the preceding slope is $\gamma$, its lower diagonal block is
$$
 e'-(c'+e'\gamma)(a+b'\gamma)^{-1}b'
 =(e'-c'a^{-1}b')(I+\gamma a^{-1}b')^{-1},
$$
where the equality follows by multiplying on the right by $I+\gamma a^{-1}b'$. This is the residual coordinate in [1, Section 3]. Products telescope and an invertible leading block contributes exactly $r$ to the rank by column elimination. Likewise $C_N\cdots C_{i+1}=L_NU_N\cdots U_{i+1}L_i^{-1}$ with $U_j=L_j^{-1}C_jL_{j-1}$, so its rank is $r$ plus the rank of $X_N\cdots X_{i+1}$. Right multiplication by $S^{1/2}$ does not affect prefix ranks. Consequently at all minima in this chart the residual prefix and suffix ranks are $l_i-r,s_i-r$, including the empty products. This also holds directly for $r=0$.

If $b\le\rho$, some $b_i=0$, hence $P\equiv0$. The Hessian in $u$ consists of squares and the pairs
$$
 x^2+y^2-2(\sigma_j/\sigma_i)xy,\qquad
 x=(u_{21})_{j-r,i},\quad y=(u_{12})_{i,j-r},\quad i\le r<j\le\rho,
$$
by expanding $-\langle T,w(u)\rangle$ to second order. The ratios are at most one. For each equality impose $x+y=0$ on a slice and introduce a simultaneous rotation in the corresponding input and output planes as in [1, Section 3, slice at tied singular values], which uses only the block forms of $F_*$ and $M$. Indeed the rotations preserve $M$ under left and transposed right action and hence preserve the loss when applied to the two outer algebraic layers. Composing them in fixed order gives derivative $(\sigma_i,\sigma_i)$ in each corresponding pair at zero angles, with zero variation in the other pairs. The missing half-sums thus have invertible diagonal derivative, so the inverse function theorem supplies coordinates. The loss is independent of the angles and passive variables. On the slice its $u$ Hessian is positive definite near zero and its derivative vanishes at zero. Integration along rays gives $u=0$ as the exact critical set there. This proves the saturated assertion of Theorem 3.

## 3. Residual coordinates and the rank test

Suppose $\rho<b$, so $T=0$ and
$$
 f=\tfrac12|u|^2+\tfrac12|P+w(u)|^2 .
$$
Fix a minimum $q$ as centre. A star on a layer denotes evaluation there. Write $T_i=X_i^*\cdots X_1^*$, $S_i=X_N^*\cdots X_{i+1}^*$, with identity empty products. Their ranks are $a_i=l_i-r$ and $c_i=s_i-r$. Since $S_iT_i=0$, $h_i=b_i-a_i-c_i\ge0$. Monotonicity gives $m_i=a_{i-1}-a_i\ge0$ and $n_i=c_i-c_{i-1}\ge0$.

**Lemma 1.** There are smooth local coordinates with
$$
 P=\mathcal T_g(y+R),\qquad \mathcal T_g Z=G_N ZG_0^{-1},\qquad
 R_{ji}=B_j' K_{j-1}\cdots K_{i+1} A_i\quad(j>i). \tag{1}
$$
Here column groups have sizes $m_i$ and row groups sizes $n_j$. The variable $y$ ranges freely over blocks $j\le i$ and is zero elsewhere, while $R$ vanishes for $j\le i$. The independent maps $A_i:\mathbb R^{m_i}\to\mathbb R^{h_i}$ and $B_j':\mathbb R^{h_{j-1}}\to\mathbb R^{n_j}$ vanish at the centre, and $K_i:\mathbb R^{h_{i-1}}\to\mathbb R^{h_i}$ are free near their central values. The invertible $G_i$ depend only on separate coordinates $g$. At any nearby minimum with the same prefix and suffix ranks all $A_i,B_j'$ vanish.

**Proof.** Put $U_i=\operatorname{im}T_i$. Choose complements $Z_i$ to $U_i$ backwards from $Z_N=E_N$ such that $X_i^* Z_{i-1}\subset Z_i$. Indeed $X_i^* U_{i-1}=U_i$, so from any representative modulo $U_{i-1}$ one can subtract a vector of $U_{i-1}$ to cancel the $U_i$ component of its image. Lift a quotient basis this way. Set $H_i=Z_i\cap\ker S_i$. These spaces map into one another and have dimensions $h_i$ since $S_i$ kills $U_i$. Choose complements $O_i$ of $H_i$ in $Z_i$ forwards from $O_0=0$, containing $X_i^*O_{i-1}$. This is possible because $S_iX_i^*=S_{i-1}$ is injective on $O_{i-1}$. Thus the central layers are block diagonal in the splittings
$$
 E_i=U_i\oplus H_i\oplus O_i
$$
with surjections on $U$ and injections on $O$.

In $E_0$ choose an orthonormal basis adapted to the increasing kernels of $T_i$, group $i$ spanning the orthogonal increment at step $i$. The images of the surviving groups form bases of $U_i$, so the maps $D_i$ on $U$ delete group $i$. In $E_N$ choose an orthonormal basis adapted to the increasing images of $S_j$, group $j$ spanning the increment at $j$. Lift these bases by the isomorphisms $S_i|_{O_i}$ onto $\operatorname{im}S_i$. Thus the maps $J_i$ on $O$ include the old groups into the first $i$ groups. Use arbitrary fixed bases of $H_i$.

Parametrize the layers by
$$
 X_i=G_i
 \begin{pmatrix}
 D_i&0&0\\
 \widehat A_i&K_i&0\\
 C_i'&\widehat B_i&J_i
 \end{pmatrix}
 G_{i-1}^{-1},\qquad G_i=I+g_i\quad(0\le i\le N),
$$
where $\widehat A_i$ has just the group $i$ columns $A_i$ and $\widehat B_i$ just the group $i$ rows $B_i'$, all other entries being zero. The $C_i'$ are unrestricted. Initially $g,A,B',C'$ vanish.

We verify local invertibility after a linear restriction of $g$. In block $(V,W)$ the derivative from basis changes is
$$
 g_i^{VW} X_i^{*,WW}-X_i^{*,VV}g_{i-1}^{VW}.
$$
Here $X_i^{*,VV}$ denotes the central diagonal block on the summands labelled $V$. These equations are independent for distinct block positions. Project onto all entries missing from the free layer variations. For row $U$ solve the equations backwards from $g_N^{UW}=0$, lifting by the surjection $D_i$. For column $O$ outside that row solve forwards from $g_0^{VO}=0$ by extending a prescribed map on $\operatorname{im}J_i$. For block $HU$ prescribe only the surviving columns of $g_i^{HU}D_i-K_i^*g_{i-1}^{HU}$, solving forwards from zero since $D_i$ is an isomorphism there. For $OH$ prescribe only the old rows of $g_i^{OH}K_i^*-J_i g_{i-1}^{OH}$, solving backwards from zero since $J_i$ identifies the old rows. This exhausts the missing entries. Restrict $g$ to a linear complement of the kernel of this projected map. Its projected derivative is now bijective, while the independent layer variations map identically onto the complementary entries. The full derivative is therefore bijective. The inverse function theorem gives a smooth chart, including the endpoint changes of basis.

The intermediate $G_i$ cancel in the product. A direct transition from input group $i$ to output group $j$ through $C_k'$ is possible exactly for $j\le k\le i$. Its contribution is the corresponding subblock of $C_k'$. Their sum maps the $C'$ variables linearly onto all blocks $j\le i$ independently, since one can choose $k=i$ for each and the subblocks are distinct. Take this sum as $y$ and retain coordinates on the kernel of the linear map. A transition through $H$ must enter at layer $i$ and leave at layer $j>i$ by the supports of the two hatted blocks. It gives exactly (1). These exhaust the paths since $E_0=U_0$ and $E_N=O_N$. The two block spaces are orthogonal before applying $\mathcal T_g$. Their images intersect only in zero by invertibility, and $\mathcal T_g$ and its inverse are uniformly bounded on smaller boxes.

Finally compute ranks with the $G_i$ removed. In the prefix through layer $i$ the surviving columns project bijectively onto $U_i$, while group $i$ projects to zero there. A column of group $i$ enters the $H$ spaces only at layer $i$, since $\widehat A_k$ is supported on group $k$, so its $H_i$ component is $A_i$. Rank $a_i$ forces these latter columns to vanish. In the suffix starting with layer $j$, the old output rows restrict bijectively to $O_{j-1}$, while group $j$ restricts to zero there. Since $\widehat B_k$ is supported on group $k$, a row of group $j$ meets the $H$ spaces only through layer $j$, so its $H_{j-1}$ component is $B_j'$. Rank $c_{j-1}$ forces those new rows to vanish. The rank identities of Section 2 apply at every minimum under consideration. $\square$

**Completion of the proof of Theorem 3.** At the centre $Dw=DR=0$ and $y+R=0$. The Hessian form is $|\delta u|^2+|\mathcal T_0\delta y|^2$, so its rank is $\dim u+\dim y=r(d+d_N-r)+\sum_{j\le i}n_jm_i$. This proves (2). The minima solve $u=y=0$, $R=0$ by disjointness. If (3) has no solution then each block of $R$ has a zero dimension along its path, so $R\equiv0$. The Hessian in $(u,y)$ stays positive definite locally and these partial derivatives vanish at $(0,0)$ for all remaining coordinates. Integration along segments shows that the critical set is precisely $u=y=0$, with the asserted tangent space.

If (3) holds, choose one such pair and send one input basis vector through nonzero vectors in the intervening $H$ spaces to one output basis vector. This gives a nonzero polynomial entry of $R$ in the free coordinates, regardless of the central $K_i^*$. Its zero set is covered by finitely many smooth hypersurface pieces. Indeed at each zero choose a derivative of least order with nonzero value, which exists by the finite Taylor formula. Removing one differentiation gives a polynomial vanishing there with nonzero gradient. Use the regular zero loci of these finitely many polynomials. Thus in the free coordinates the minimum set is null and has strictly smaller dimension than (2), since a submanifold of full dimension would contain an open set. A Morse-Bott critical manifold would consist locally of minima and have dimension (2), which is impossible. This proves Theorem 3. $\square$

## 4. Exponential convergence and exceptional limits

**Lemma 2.** Convergence to a Morse-Bott global minimum implies both exponential bounds of Theorem 1. For a solution converging to any global minimum, exponential decay of the gap implies exponential convergence in position.

**Proof.** Near a Morse-Bott minimum straighten the minimum manifold to $v=0$ in coordinates $(v,z)$. The transverse Hessian is positive definite at the centre since the full Hessian is positive semidefinite with kernel exactly the tangent space. On a smaller box, integration from $v=0$ gives $f\asymp |v|^2$ and $\langle f_v,v\rangle\ge c|v|^2$. If the transverse space is zero the gap vanishes locally. Otherwise gradient comparison gives $\dot f=-|\nabla L|^2\le-cf$ on the tail. For the second assertion, on $[t+k,t+k+1]$ the length is at most $\sqrt{f(t+k)}$ by Cauchy-Schwarz and dissipation. Sum the geometric bound for integers $k\ge0$. Reduce the exponent if necessary and enlarge the prefactor on the initial compact interval. $\square$

**Lemma 3.** The starts converging exponentially in position to global minima that are not Morse-Bott form a null set.

**Proof.** Work in active physical space. At each such minimum $q_0$, the chart of Lemma 1 places all nearby minima in the image of a null set in $k=\dim\ker D^2 L(q_0)$ variables, by setting $u=y=0$ and using the polynomial zero set in Section 3. On a smaller box this parametrization is Lipschitz. It suffices to control the dependence of a tail on its limit and its initial components in the positive Hessian space.

Fix rational $\beta>0$ and consider centres $q_0$ whose positive Hessian eigenvalues all exceed $2\beta$, allowing none. Split the physical space orthogonally into the positive space $E$ and kernel $H$ at $q_0$. Write the field as $Dx+e(x)$ with $D=-D^2L(q_0)$, using physical positions $x$. In a convex ball about $q_0$ within the chart arrange $\|De\|\le\epsilon$, $\|D^2e\|\le C$, where $3\epsilon/\beta<1/2$. Consider tails remaining in the ball, with global minimizing limits $q$ in its inner half and $|x(t)-q|\le K e^{-\beta t}$ for an integer $K$, measuring time from the start of the tail.

For two such tails set $\Delta q=q_1-q_2$ and $\Delta(t)=(x_1(t)-q_1)-(x_2(t)-q_2)$. Subtract the stationary equations to obtain
$$
 \dot \Delta=D \Delta+R_0,\qquad
 |R_0|\le\epsilon|\Delta|+CKe^{-\beta t}|\Delta q|.
$$
Indeed, integrate $De$ on the segments from $x_2$ to $x_1$ and from $q_2$ to $q_1$. The first averaged derivative multiplies $\Delta$ and the difference of the two averages multiplies $\Delta q$. Corresponding points have distance at most $K e^{-\beta t}$.

Use the finite norm $\|\Delta\|_*=\sup_{t\ge0}e^{\beta t/2}|\Delta(t)|$. The $E$ component is given by forward variation of constants with decay at least $2\beta$, and the $H$ component by $-\int_t^\infty (R_0)_H(s)\,ds$ since the difference tends to zero. The weighted integral bounds are $1/(2\beta-\beta/2)$ and $2/\beta$. Hence
$$
 \|\Delta\|_*\le |\Delta_E(0)|
 +\frac3\beta\big(\epsilon\|\Delta\|_*+CK|\Delta q|\big).
$$
Absorption gives $|x_1(0)-x_2(0)|\le C_K(|(x_1(0)-x_2(0))_E|+|\Delta q|)$ for the fixed ball and rate. Thus initial positions are a Lipschitz function on the realized subset of the parameters consisting of $x_E(0)$ and the $k$ chart coordinates of $q$. The latter range over a null set, so the product is null in the ambient dimension by Fubini, and so is the image.

For each $\beta$ cover the eligible centres by countably many inner half balls from this construction, using second countability. For any exponential tail one can choose rational $\beta$ below its rate and below half every positive eigenvalue at its limit. An integer time shift ensures residence in the selected ball, with some integer $K$. Countable union and time pullback prove the claim, including stationary solutions. $\square$

## 5. Proof of Theorem 1

Under non-oscillation, by [1, Theorem 3, Section 7], almost every start converges to a global minimizer. By Lemmas 2 and 3 it remains to exclude, up to a null set, convergence to a minimum without exponential gap decay. We use the following level estimate also in the unconditional proof.

**Lemma 4.** Let $p$ be a polynomial on a Euclidean space and $K$ a compact box or closed ball. For a real $l$ there are $\epsilon,c>0$ and $0\le\theta<1$ such that
$$
 |\nabla p(x)|\ge c(p(x)-l)^\theta
 \quad(x\in K,\ 0<p(x)-l<\epsilon).
$$

**Proof.** We give the level argument of [1, Section 2, finite length]. For each attained positive level $p=l+s$ in $K$ choose the lexicographically first minimizer $x(s)$ of $|\nabla p|^2$ on that level. Compactness gives existence. Its graph is described by polynomial sign conditions with real quantifiers, by comparing with all other points on the same level.

We use the cylindrical decomposition, quantifier elimination and semialgebraic selection of [1, Section 2, semialgebraic facts]. The cell functions there are locally simple roots of iterated derivatives of polynomials, hence real analytic by the analytic implicit function theorem, inductively over the variables, since the coefficients are analytic on the base cell.

It follows that either small positive levels are absent or all sufficiently small $s>0$ occur. In the latter case the selected coordinates are real analytic algebraic functions of $s$ on a small interval. Indeed with $s$ first, uniqueness forces graph steps in each coordinate, each a root of a nonzero polynomial over the preceding coordinates. Algebraicity follows by transitivity in the field of fractions of analytic functions on the interval. Each such bounded function is eventually monotone. For a nonconstant branch with irreducible polynomial relation $P(s,y)$, both $P_y$ and $P_s$ are coprime to $P$ over $\mathbb R(s)$, where $P$ is taken irreducible in $\mathbb R[s,y]$. Indeed neither partial vanishes identically, each has lower degree in the differentiated variable and a primitive polynomial dividing a partial over $\mathbb R(s)$ would already divide it in $\mathbb R[s,y]$. Thus each can vanish on the branch only at finitely many $s$ by the polynomial Bézout identity over that field. Implicit differentiation gives the assertion.

Hence $\int_0^\epsilon |x'(s)|\,ds<\infty$ and
$$
 1=\langle\nabla p(x(s)),x'(s)\rangle\le E(s)|x'(s)|,\qquad E(s)=|\nabla p(x(s))|.
$$
The positive algebraic function $E$ satisfies $E(s)\asymp s^\theta$ for some rational $\theta$. Indeed in a nonzero polynomial relation for $E$, combine like terms. The two largest monomials in absolute value are comparable since their sum with the remaining terms is zero. Their ordering stabilizes after breaking ties, since a nonzero algebraic function has only finitely many zeros near zero by the constant term of its minimal polynomial. The two powers of $E$ must differ since distinct powers of $s$ alone are not comparable. Division gives the claimed power bound. Boundedness gives $\theta\ge0$, and integrability of $1/E$ gives $\theta<1$. $\square$

**Lemma 5 (under the non-oscillation hypothesis).** On a nonstationary trajectory converging to a global minimum $q$ without exponential gap decay, write $s=|B-q|$ and $a=|\nabla L(B)|$. Then $a=o(\sqrt f)$ and eventually
$$
 sa\le Cf,\qquad f/a^2\le Ct,\qquad s^2\le Ctf . \tag{4}
$$

**Proof.** Uniqueness gives $s,a,f>0$ at finite times. Under non-oscillation every eventually defined semialgebraic scalar function of position has an extended limit by applying the hypothesis to $-L$ and testing its rational sublevels. Otherwise some rational level between the lower and upper limits would be crossed arbitrarily late in both directions. In particular $a^2/f$ has a limit. A positive lower bound would give exponential gap decay by $\dot f=-a^2$, so the limit is zero.

Lemma 4 gives $a\ge c f^\theta$ on the tail. If $\theta\le1/2$, then for $f\le1$ this gives $a^2\ge c^2 f$, already exponential. Thus $1/2<\theta<1$. Integration of $(f^{1-2\theta})'\ge c^2(2\theta-1)$ and $-(f^{1-\theta})'\ge c(1-\theta)a$ gives
$$
 f\le C t^{-1/(2\theta-1)},\qquad s\le \int_t^\infty a(\tau)\,d\tau\le C f^{1-\theta}.
$$
If the extended limit of $sa/f$ were infinite, for each fixed $K>0$ eventually
$$
 -(\log f)'=a^2/f\ge K a/s\ge-K(\log s)'
$$
since $|\dot s|\le a$. Integration gives $f\le C_K s^K$, contradicting the distance estimate for $K(1-\theta)>1$.

Next $H=f/a^2$ has derivative along the field rational in position, with nonzero denominator on the tail. Hence $\dot H$ has an extended limit. Its averages from a fixed time have the same limit, including infinite limits by eventual one-sided bounds, so $H(t)/t$ has that limit. It cannot be negative. If it were infinite, then $-(\log f)'=1/H=o(1/t)$, giving $f\ge c_\eta t^{-\eta}$ eventually for each $\eta>0$. This contradicts the preceding upper bound for $\eta<1/(2\theta-1)$. Thus $H\le Ct$. Squaring $sa\le Cf$ and using this bound proves the last estimate. $\square$

**Completion of the proof of Theorem 1.** A tail as in Lemma 5 has an unsaturated limit by Theorem 3 and Lemma 2. In Lemma 1 put $E=P+w(u)$, so $2f=|u|^2+|E|^2$. Then $|P|=O(\sqrt f)$ since $w=O(|u|^2)$, and $|y|+|R|=O(\sqrt f)$ by (1) and bounded inversion. Also
$$
 f_u=u+Dw(u)^TE=u+O(\sqrt f\,|u|),\qquad |f_u|+|f_y|\le Ca .
$$
Thus $|u|=O(a)=o(\sqrt f)$ and
$$
 \langle E,\mathcal T_g R\rangle
 =|E|^2-\langle E,w(u)\rangle-\langle f_y,y\rangle
 =2f+o(f).
$$
Here the $y$ derivative pairs with $y$ as $\langle E,\mathcal T_g y\rangle$.

At the current chart point $\xi$ vary all $A_i$ by $e^\tau A_i$ and all $B_j'$ by $e^{-\tau}B_j'$, fixing every other coordinate. Each product in (1) contains exactly one factor of each kind, so $R,P,E$ and the loss are constant on the curve. In these slots the velocity at zero is $v=(A,-B')$ and the acceleration is $w_0=(A,B')$. The derivative of $R$ on $w_0$ is $2R$ since varying the entrance alone contributes $R$ and varying the exit alone contributes another $R$. Twice differentiating the constant loss therefore gives
$$
 0=D_\xi^2 f[v,v]+D_\xi f[w_0]
   =D_\xi^2 f[v,v]+2\langle E,\mathcal T_g R\rangle .
$$
Both groups vanish at $q$, so $|v|\le Cs$ by local smooth inversion. In physical space the chain rule gives
$$
 D^2 L[D\chi\,v,D\chi\,v]
 =D_\xi^2f[v,v]-\langle\nabla L,D^2\chi[v,v]\rangle
 =-4f+o(f),
$$
since the correction is $O(as^2)=O(fs)=o(f)$ by (4). In particular $D\chi\,v\ne0$ eventually. Its norm is at most $Cs$, whence
$$
 \lambda_{\max}(-D^2 L(B(t)))\ge c f/s^2\ge c'/t .
$$
The limit of this eigenvalue is zero by continuity, the lower bound and positive semidefiniteness of the limiting loss Hessian. The field is the gradient of the polynomial $-L$ and the orbit is bounded. The null-set theorem [1, Theorem 2, Section 6] therefore excludes these starts up to a null set. Lemmas 2 and 3 now prove both conclusions. $\square$

## 6. Proof of Theorem 2

No non-oscillation hypothesis is used in this section. At depth two every nonglobal critical point is a strict saddle by [1, Section 3, Lemma 1 and its depth-two consequence]. Indeed a nonglobal critical point with positive semidefinite Hessian would have a positive residual hidden width and its empty middle product would be zero, impossible for an identity matrix. By the strict saddle argument [1, Section 2, flow and measure] and [1, Theorem 1], almost every start converges to a global minimizer.

It suffices by Lemmas 2 and 3 to exclude nonexponential convergence to minima failing the rank test. Fix one such centre and restrict limits to minima of the same prefix and suffix ranks in a small chart there. Formula (1) has just one possible remaining block
$$
 R=BA,\qquad A=A_1,\quad B=B_2',
$$
where in this section $B$ denotes the exit matrix. All three dimensions of the product are positive by (3). Set $x=(A,B)$ and let $z$ collect the coordinates other than $x,u,y$. At every limit under consideration $x=0$ by Lemma 1.

### 6.1. A quartic estimate

For $u=0$ minimize $\tfrac12|\mathcal T_g(y+R)|^2$ over $y$. With $T_1,T_2$ the restrictions of $\mathcal T_g$ to the two block spaces, the solution is
$$
 y_* = -(T_1^TT_1)^{-1}T_1^TT_2 R.
$$
Omit this term if $y$ is absent. With $v=(u,y-y_*)$ and $\zeta=(x,z)$, the section $v=0$ satisfies
$$
 f_v(0,\zeta)=0,\qquad f(0,\zeta)=F_z(x)=\tfrac12\langle BA,H(z)BA\rangle .
$$
Indeed $Dw(0)=0$ and $H=T_2^T(I-\Pi)T_2$ for the orthogonal projection $\Pi$ onto $\operatorname{im}T_1$. This matrix is positive definite by the disjoint ranges in Lemma 1. It is smooth in $z$ and independent of $x$. Since $y_*$ is linear in $R$ with $DR=0$ at the centre, the shift has identity derivative there. Thus $f_{vv}$ is positive definite at the centre by Section 3 and uniformly so after shrinking. Call $v$ the fast variables and $\zeta$ the slow variables. If the fast space is zero, omit all fast blocks and changes involving them. All estimates below are local on smaller boxes.

**Lemma 6.** In this chart the physical gradient satisfies $|\nabla L|\ge c f^{3/4}$. On any nonstationary tail converging to a minimum in the chart,
$$
 f(t)\le Ct^{-2},\qquad \text{remaining physical length}\le C f(t)^{1/4}.
$$

**Proof.** Write $p=|BA|>0$. Let $P$ project onto the left singular directions of $A$ with singular values greater than $\sqrt p$. Then $|(I-P)A|\le C\sqrt p$ and $|BP|\le\sqrt p$. For the latter, in a singular decomposition with left vectors $u_i$ one has $p^2=\sum_i\sigma_i^2|Bu_i|^2$. The variation
$$
 (\delta A,\delta B)=((I-P)A,BP)
$$
gives $\delta(BA)=BA$ and hence $D_x F_z[\delta x]=2F_z$. Since $F_z\asymp p^2$ this proves $|\nabla_x F_z|\ge c F_z^{3/4}$, also true for $p=0$.

Integration in $v$ gives $|f_v|\ge c|v|$, $f\le F_z+C|v|^2$ and $|f_x-\nabla_x F_z|\le C|v|$. Thus $f^{3/4}\le C(F_z^{3/4}+|v|^{3/2})\le C|\nabla L|$ by metric comparison. The bounds follow by integrating $(f^{-1/2})'\ge c$ and $-(f^{1/4})'\ge c|\nabla L|$. $\square$

### 6.2. The rescaled limit

Write $G$ for the inverse metric in the chart. Replace $\zeta$ by
$$
 \zeta-G_{\zeta v}(0,\zeta)G_{vv}(0,\zeta)^{-1}v .
$$
This is locally invertible by its triangular derivative on the section. It fixes the section and makes the new inverse metric block diagonal there, since under a coordinate change with derivative $J$ it becomes $JGJ^T$. Keep the notation $(v,\zeta)$ and $G$ for the new variables and inverse metric. A constant linear change of $v$ makes $G_{vv}$ the identity at the centre. Put $r_0=|x|$, $\mathcal F(\zeta)=F_z(x)$ and $g=\nabla_{\zeta}\mathcal F$. Homogeneity gives
$$
 |g|=O(r_0^3),\quad \|Dg\|=O(r_0^2),\quad |\nabla_z\mathcal F|=O(r_0^4).
$$
The new $f_v(0,\zeta)$ is a smooth matrix times $g$ by the chain rule. Its $\zeta$ derivative is $O(r_0^2)$. The fast Hessian at the centre remains positive definite since before the change the full Hessian there was supported on $v$ alone.

Write $(P,Y)$ for the fast and slow components of the coordinate velocity in $(v,\zeta)$. For some $\kappa>0$ one has
$$
 \operatorname{sym}P_v\le-\kappa I,\qquad
 P(0,\zeta)=O(r_0^3),\qquad Y(0,\zeta)=-G_{\zeta\zeta}(0,\zeta)g,\qquad
 \|P_{\zeta}(0,\zeta)\|+\|Y_v(0,\zeta)\|=O(r_0^2). \tag{5}
$$
Here $\operatorname{sym}D=(D+D^T)/2$. The first bound follows by continuity from $P_v=-f_{vv}$ at the centre. The section identities follow from the block diagonal inverse metric. Differentiating $P$ along the section gives the stated bound. In $Y_v$ the term multiplying $f_{vv}$ vanishes on the section, the mixed Hessian is $O(r_0^2)$ and derivatives of the metric multiply $O(r_0^3)$ gradients.

Consider a nonstationary tail converging to $(0,0,z_*)$ without exponential convergence. It eventually satisfies
$$
 |v|\le K_0 r_0^3 . \tag{6}
$$
Indeed $(|v|)'\le-\kappa|v|+Cr_0^3$ for $v\ne0$, by integration of $P_v$, and $|\dot \zeta|\le C(r_0^3+|v|)$. Choose $K_0>2C/\kappa$. On the nonzero boundary $|v|=K_0r_0^3$, the first bound is at most $-\kappa K_0r_0^3/2$ while $|(K_0r_0^3)'|\le C_{K_0}r_0^5$. After shrinking, the field points strictly inwards. The boundary with $v=x=0$ is stationary. Remaining outside forever would give $(|v|)'\le-\kappa|v|/2$ and $|(P,Y)|\le C|v|$ by (5) and smoothness, which implies exponential convergence. This proves (6).

In (6), $r_0>0$ by uniqueness. Taylor expansion using $f_v(0,\zeta)=O(r_0^3)$ yields
$$
 f=F_z(x)+O(r_0^6)\le Cr_0^4 .
$$
Conversely Lemma 6 and local smooth inversion give $r_0\le C f^{1/4}$ since the limiting $x$ is zero. Hence $F_z(x)\ge c r_0^4$ eventually. We have $r_0\le Ct^{-1/2}$ by Lemma 6, and $|\dot r_0|\le Cr_0^3$ implies $(r_0^{-2})'\le C$, giving the reverse bound. In summary,
$$
 r_0\asymp t^{-1/2},\qquad |v|=O(t^{-3/2}),\qquad |z-z_*|=O(t^{-1/2}), \tag{7}
$$
where the last estimate follows from the length bound.

Set $\tau=\log t$, $w=\sqrt t\,x$, $F_*=F_{z_*}$ and $D=G_{xx}(0,0,z_*)$. Then
$$
 \frac{dw}{d\tau}=-D\nabla U(w)+O(e^{-\tau/2}),\qquad
 U(w)=F_*(w)-\tfrac14 w^TD^{-1}w .
$$
In fact the error in using $Y(0,\zeta)$ is $O((r_0^2+|v|)|v|)$ by (5). In its $x$ component the $z$ gradient contributes $O(t^{-2})$, and freezing the smooth coefficients at the limit costs $O(t^{-1/2}r_0^3)$. Multiplication by $t^{3/2}$ and cubic homogeneity of $\nabla F_*$ give the equation.

The bounded vector $w$ converges. To see this set $l=e^{-\tau/2}$ and $\mathcal U(w,l)=U(w)+C_0 l^2$. Since $dl/d\tau=-l/2$, positive definiteness of $D$ and Young's inequality give, for $C_0$ large,
$$
 \frac{d\mathcal U}{d\tau}\le-c(|\nabla U|^2+l^2),\qquad
 \left|\frac{d(w,l)}{d\tau}\right|\le C(|\nabla U|+l).
$$
The polynomial $\mathcal U$ decreases to a finite limit $u_*$ on this bounded curve. Apply Lemma 4 on a ball containing it. Since $|\nabla\mathcal U|\asymp|\nabla U|+l$, the negative derivative of $(\mathcal U-u_*)^{1-\theta}$ bounds the speed from below up to a positive constant. This gives finite length and $w\to w_*$. Since $dw/d\tau$ has the limit $-D\nabla U(w_*)$, which must be zero, and $D$ is invertible, $\nabla U(w_*)=0$. By (7) and $F_z(x)\ge c r_0^4$, $F_*(w_*)>0$.

### 6.3. Differences of tails

Write $w_*=(A_*,B_*)$ and $Jw_*=(A_*,-B_*)$. The quartic $F_*$ is constant along $(e^\sigma A_*,e^{-\sigma}B_*)$ since the product is fixed. The acceleration at zero is $w_*$, so
$$
 D^2F_*(w_*)[Jw_*,Jw_*]=-DF_*(w_*)[w_*]=-4F_*(w_*)<0 .
$$
Thus the matrix
$$
 M_*=-G_{\zeta\zeta}(0,0,z_*)\begin{pmatrix}D^2F_*(w_*)&0\\0&0\end{pmatrix}
$$
has a positive eigenvalue and is diagonalizable over the reals. Indeed conjugation by the positive square root of the metric block gives a symmetric matrix congruent to the negative block Hessian.

Fix a limit pair $(z_*,w_*)$ and use a fixed linear change on differences in $\zeta$ diagonalizing $M_*$. Write $p$ for the component in the top eigenspace with eigenvalue $\lambda>0$, and $q$ for the remaining component. Choose $0<\delta<\lambda/4$ such that all remaining eigenvalues are at most $\lambda-4\delta$ if present.

For a fixed positive integer $K$ restrict attention to tails satisfying for $t\ge T$
$$
 |v|\le Kt^{-3/2},\qquad z\in V,\qquad \sqrt t\,x\in U_0 ,
$$
where $V,U_0$ are small open balls about $z_*,w_*$. These restrictions hold also on the segment joining any two positions at each time. Uniformly on these segments $tY_{\zeta}$ is within $\delta/4$ of $M_*$ in the diagonalizing coordinates after shrinking the balls and increasing $T$. Indeed
$$
 Y_{\zeta}(v,\zeta)=-G_{\zeta\zeta}(0,\zeta)D^2\mathcal F(\zeta)+O(r_0^3+|v|)
$$
by differentiation on the section and smoothness. The $xx$ block of $tD^2\mathcal F$ equals $D^2F_z(\sqrt t\,x)$ and the mixed and $zz$ blocks are $O(t^{-1/2})$ and $O(t^{-1})$. This proves the uniform approximation by continuity. Also (5) and smoothness give
$$
 t\|Y_v\|+t\|P_{\zeta}\|\le C_1,\qquad \operatorname{sym}P_v\le-\kappa I
$$
in the fixed coordinates.

For two distinct solutions let $d_v$ be their fast difference and consider the cone
$$
 |q|\le |p|,\qquad |d_v|\le\eta |p|
$$
with $C_1\eta<\delta/4$, $\eta>0$. The difference never vanishes by uniqueness, hence $p\ne0$ in the cone. Integrate the derivative of the field along the joining segment. In the slow equations multiplied by $t$, the error from the diagonal model has norm at most $(\delta/4)(|p|+|q|)+C_1|d_v|<\delta|p|$. Thus
$$
 t(|p|)'\ge(\lambda-\delta)|p|,\qquad
 t(|q|)'\le(\lambda-3\delta)|p|\quad\text{when }|q|=|p|,
$$
with the first inequality throughout the cone. On $|d_v|=\eta|p|$,
$$
 (|d_v|)'\le(-\kappa\eta+2C_1/t)|p|<0
$$
for $T$ large. These strict boundary inequalities make the cone forward invariant. Entry would force $|p|$ to grow at least as a positive multiple of $t^{\lambda-\delta}$, contradicting boundedness. Therefore at time $T$ each distinct pair satisfies $|p|\le\max(|q|,|d_v|/\eta)$. The positions form a Lipschitz graph over a subset of the other components. Its dimension is strictly below the ambient dimension because the top eigenspace is nonzero, so it is null.

For each $K$ in each chart choose a countable subcover of the possible limit pairs by the open products $V\times U_0$, keeping the corresponding fixed diagonalizations and lower bounds on $T$. Every tail in (7) with convergent $w$ lies in one such family for some $K$ and sufficiently large integer $T$. There are finitely many prefix and suffix rank patterns. For each, the small charts centred at the corresponding minima have a countable subcover of that subset, and Lemma 1 ensures that the limiting $x$ in every such chart is zero. Time pullback and countable union prove nullity. Together with the global convergence argument at the start of this section and Lemmas 2 and 3, this proves Theorem 2. $\square$

## 7. A depth-three consequence

**Corollary 1.** At depth three, if $YX^T=0$ and some hidden width is one, the conclusion of Theorem 1 holds.

**Proof.** Assume $d>0$. Split at a hidden vertex of width one. The reduced product is a column times a row and $M=0$. Hence $f=2g(a)h(b)$ on disjoint physical variables, where $g$ and $h$ are half the squared norms of the products on the two sides. Label the one-layer side $g$ and the two-layer side $h$. The input side includes the fixed right factor $S^{1/2}$, so each side is itself a zero-target problem with invertible input matrix, using identity input on the output side.

Write $a(s),b(u)$ for the separate gradient flows from the chosen starts. Outside a null set their limits are Morse-Bott zeros by depth one, Theorem 2 and Fubini. Both initial losses are positive outside zero sets of nonzero polynomials, and remain positive for finite times by uniqueness. The coupled flow is $(a(s(t)),b(u(t)))$ with
$$
 \dot s=2h(b(u)),\qquad \dot u=2g(a(s)),\qquad s(0)=u(0)=0
$$
by the chain rule. These times exist globally since their derivatives are bounded by the initial losses times two. At least one time tends to infinity, since otherwise both derivatives have positive limits. If both times tend to infinity, differentiation and integration give
$$
 \int_0^\infty g(a(s))\,ds=\int_0^\infty h(b(u))\,du
$$
as the two integrals up to the moving times have identical derivatives. This equality is exceptional. The left integral equals $|a(0)|^2/4$, since along the separate depth-one flow $d|a|^2/ds=-2\langle a,\nabla g(a)\rangle=-4g(a)$ and $a(s)\to0$. The right integral depends only on $b(0)$ and is measurable as an increasing limit of continuous finite-time integrals. Each fixed value, including infinity, gives a null level set on the left. Fubini proves the assertion.

Thus almost surely exactly one side reaches a Morse-Bott zero in the limit and the other has positive limiting loss. Near this limit, say $g=0$ and $h>0$, the critical equation in $a$ forces $\nabla g=0$, hence $g=0$ locally. The critical set is the product of that minimum manifold with the other variables, and its Hessian is $2h D^2g$ on the first variables and zero elsewhere. The reversed case is identical. Lemma 2 finishes the proof. $\square$

## 8. Polynomial decay

**Proof of Proposition 1.** Take scalar layers, $X=1$, $Y=0$ and all initial weights equal to $a>0$. Symmetry and uniqueness keep all weights equal to $x(t)$, with $\dot x=-x^{2N-1}$. Hence
$$
 x(t)=\big(a^{-(2N-2)}+(2N-2)t\big)^{-1/(2N-2)},\qquad
 f(t)=\tfrac12 x(t)^{2N},\qquad |W(t)-W_\infty|=\sqrt N\,x(t).
$$
This gives the stated formula. At the origin the Hessian is zero and the pair $i=1,j=N$ satisfies (3). $\square$

## 9. References

[1] [Linear networks of every depth with general widths](../linear-networks-general-widths/PROOF.md).

[2] T. Do, A. Jentzen, B. Kuckuck. *Non-oscillation of gradient trajectories for definable potentials.* arXiv:2612.33902, 2026, Theorem 1.1.
