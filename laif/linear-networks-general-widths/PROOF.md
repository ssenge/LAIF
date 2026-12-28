# Gradient flow for deep linear networks

## 1. Statements

Let $N\ge1$, let $d_0,\ldots,d_N$ and $m_0$ be positive integers and let
$$
 W_i\in\mathbb R^{d_i\times d_{i-1}},\qquad
 X\in\mathbb R^{d_0\times m_0},\qquad Y\in\mathbb R^{d_N\times m_0}.
$$
Give the weight space the sum of the Frobenius inner products $\langle A,B\rangle=\operatorname{tr}(A^TB)$. Write $|\cdot|$ for the resulting norm, also for vectors and single matrices, and $\|\cdot\|$ for the operator norm. Consider
$$
 L(W)=\tfrac12|W_N\cdots W_1 X-Y|^2,\qquad \dot W=-\nabla L(W).
$$
A start is the tuple $W(0)$. Nullity and almost every refer to Lebesgue measure in the indicated spaces. All times are forward times. We use $\asymp$ for two-sided comparison by positive constants.

**Theorem 1.** For arbitrary $X,Y$, every solution exists for all $t\ge0$, is bounded, has finite length and converges to a critical point.

For Theorems 2 and 3 and the corollary assume the following non-oscillation theorem [5, Theorem 1.1], in the form quoted in [4, Section 6]. Let $U\subset\mathbb R^k$ be open, and let $f\in C^1(U,\mathbb R)$ and $A\subset U$ be definable in an o-minimal structure. If $I$ is an interval with nonempty interior and $\theta\in C^1(I,U)$ solves $\theta'=\nabla f(\theta)$, then $\theta^{-1}(A)$ is a finite union of intervals and points.

**Theorem 2.** Let $V$ be the gradient of a real polynomial on $\mathbb R^n$, $n\ge1$, and put $\lambda(x)=\lambda_{\max}(DV(x))$. The starts of bounded forward solutions of $x'=V(x)$ satisfying
$$
 \lambda(x(t))\longrightarrow0,\qquad
 \liminf_{t\to\infty}t\lambda(x(t))>0
$$
form a Lebesgue null set.

For example, for the potential $-x^4/4+x^2y^2/2$ take $y(0)=0$, $x(0)\ne0$. Then $y=0$, $x^2=(x(0)^{-2}+2t)^{-1}$ and $DV=\operatorname{diag}(-3x^2,x^2)$, so $t\lambda\to1/2$.

Without the lower bound the assertion fails even with eventual positivity. For the potential $-x^4(1-y^2)/4$ take $0<x(0)<1/2$, $|y(0)|<1/4$. While $|y|\le1/2$,
$$
 (x^{-2})'=2(1-y^2)\ge3/2,\qquad y'=x^4y/2.
$$
Thus $\int_0^t x(\tau)^4\,d\tau\le 2x(0)^2/3$ by integration of the upper bound $(x(0)^{-2}+3t/2)^{-2}$. Hence $|y|\le |y(0)|\exp(x(0)^2/3)<1/2$ and the solution continues for all time. The Hessian has diagonal entries $-3x^2(1-y^2),x^4/2$ and off-diagonal entry $2x^3 y$. Completing the square in the first component gives $x^4/2\le\lambda\le x^4(1/2+4y^2/(3(1-y^2)))$. Thus $t\lambda\to0$ on this open set.

**Theorem 3.** For every $N\ge1$, all widths and arbitrary $X,Y$, almost every start converges to a global minimizer of $L$.

**Corollary.** Both of the following assertions hold, with Lebesgue measure on the full weight space.

* Conjecture 41(a) of [6]. If $XX^T$ is invertible, then for every $N>2$, all widths and every $Y$, almost every start of the Euclidean factor flow of $L$ converges to a global minimizer over all tuples.
* Conjecture 1 of [7]. Let $N=\ell+1$ with $\ell\ge1$ hidden layers, $m_0\ge d_x=d_0\ge d_y=d_N$ and all hidden widths at least $d_y$. Suppose $X,Y$ have full row rank and $YX^T(XX^T)^{-1}XY^T$ has distinct positive eigenvalues. Under these Assumptions 1 to 3, almost every start of the Euclidean flow in the barred weights of [7, Definition 2.1] converges to a global minimizer. The limiting product in the original weights is $YX^T(XX^T)^{-1}$.

## 2. Data reduction, flow and measure

### Active variables and minimum value

Set $d=\operatorname{rank}X$. If $d=0$ the loss is constant, equal to $|Y|^2/2$, and every tuple is a stationary global minimizer. Otherwise take an orthogonal matrix $[U\ U']$ with the $d$ columns of $U$ spanning $\operatorname{im}X$. In the orthogonal coordinates $V=W_1U$, $V'=W_1U'$, the variable $V'$ is absent from the loss and remains constant. Define
$$
 Z=U^TX,\quad S=ZZ^T,\quad Q_X=Z^TS^{-1/2},\quad M=YQ_X,\quad
 G=W_N\cdots W_2V .
$$
Empty products are identities, so $G=V$ at depth one. Here $Z$ has full row rank, $S>0$, $Q_X^TQ_X=I$ and $Z=S^{1/2}Q_X^T$. The orthogonal splitting of the columns on the right by $Q_X Q_X^T$ and its complement gives
$$
 L=c_X+\tfrac12|F-M|^2,\qquad F=GS^{1/2},\qquad
 c_X=\tfrac12|Y(I-Q_XQ_X^T)|^2=\tfrac12(|Y|^2-|M|^2).
$$

Write $\rho=\operatorname{rank}M$ and $R=\min(\rho,d_1,\ldots,d_{N-1})$. Then
$$
 \min L=c_X+\tfrac12\sum_{j>R}\sigma_j(M)^2,
$$
with singular values in decreasing order, as in the rank approximation formula [1, Section 2, T5]. Indeed the attainable products $F$ are exactly the matrices of rank at most $\min(d,d_1,\ldots,d_N)$. The upper bound on rank follows by composition, and a rank-$k$ singular value decomposition factors through the first $k$ coordinates of each hidden space, with zeros on the other coordinates. Right multiplication of the first factor by $S^{-1/2}$ recovers $V$. For any attainable $F$ let $\Pi_F$ be orthogonal projection onto its image. Then
$$
 |M-F|^2\ge |M|^2-|\Pi_F M|^2,\qquad
 |\Pi_F M|^2=\sum_j\sigma_j(M)^2|\Pi_F u_j|^2
$$
for left singular vectors $u_j$. The coefficients on the positive values lie in $[0,1]$ and sum to at most $R$ by the trace of the projection and the number of positive values. Moving mass to the largest values bounds the sum by $\sum_{j\le R}\sigma_j(M)^2$. Retaining those terms in the singular value decomposition attains equality.

The physical active variables are $B=(V,W_2,\ldots,W_N)$, with Euclidean metric. In algebraic variables $C_1=VS^{1/2}$, $C_i=W_i$ for $i>1$, the product is $F=C_N\cdots C_1$ and the squared line element is
$$
 |dC_1 S^{-1/2}|^2+\sum_{i=2}^N |dC_i|^2 .
$$
In any further coordinates $x$ with physical parametrization $B=\chi(x)$ the metric is $(D\chi)^TD\chi$ and the coordinate velocity is minus its inverse times $\nabla_x(L\circ\chi)$. This follows by the chain rule. In particular criticality is unchanged and at critical points Hessians transform by congruence. A null set of active starts lifts to a null set of all starts by Fubini's theorem and orthogonality.

For $N=1$ the active product $F=VS^{1/2}$ ranges freely. The equation $\dot V=-(VS^{1/2}-M)S^{1/2}$ gives $V(t)-MS^{-1/2}=(V(0)-MS^{-1/2})\exp(-tS)$. This proves both network theorems in this case, including finite length by exponential decay of the velocity. Henceforth in the network argument $N\ge2$.

### Proof of Theorem 1

In physical variables the replacement $(B_i,B_{i+1})\mapsto (D B_i,B_{i+1}D^{-1})$ preserves the product for every invertible $D$. Differentiation at $I$ in an arbitrary direction $A$ gives
$$
 0=\operatorname{tr}\big((B_i(\nabla_i L)^T-(\nabla_{i+1} L)^T B_{i+1})A\big).
$$
The coefficient of $A$ vanishes. Adding its transpose and substituting the flow shows that
$$
 B_{i+1}^TB_{i+1}-B_i B_i^T
$$
is constant for each $i$. Also $\dot L=-|\nabla L|^2$, so $F$ and $G=FS^{-1/2}$ remain bounded.

If $|B|$ were unbounded on the maximal forward interval, take times with $|B|\to\infty$ and a subsequence with $B/|B|\to A$ of norm one. Division of the conserved matrices by $|B|^2$ and of $G$ by $|B|^N$ gives
$$
 A_{i+1}^TA_{i+1}=A_iA_i^T,\qquad A_N\cdots A_1=0.
$$
Taking traces gives equal, positive layer norms. For a unit right singular vector $v_0$ of $A_1$ with singular value $b>0$, $v_1=A_1v_0/b$ is unit and $A_2^TA_2v_1=b^2v_1$. Repetition gives $A_N\cdots A_1v_0=b^Nv_N$ with $|v_N|=1$, a contradiction. Boundedness gives continuation for all forward time by local existence on a neighbourhood of the compact orbit closure.

### Semialgebraic facts

We give the details of the semialgebraic tools used below. Sets described by finite Boolean combinations of polynomial sign tests with real coefficients are called semialgebraic, and maps are semialgebraic if their graphs are. For any finite family of polynomials there is a finite cylindrical decomposition into connected smooth semialgebraic cells on which all signs are constant. In one variable split at the real roots of the nonzero polynomials. In each further variable the cells over a base cell are graphs of ordered smooth functions and the open intervals between successive graphs, with the two exterior intervals included. With no graph use the whole line.

To prove this by induction, close the polynomial list under differentiation in the last variable $z$, discarding identically zero polynomials. In the base variables include as tests all coefficients in $z$. Also provide tests fixing the number of distinct complex roots of the product of those members which specialize to nonzero polynomials. There are finitely many possible subsets and degrees, so use the following tests for each possible product and truncation to degree $d'>0$. For a polynomial $P$ of that degree, take all minors of the coefficient matrix of
$$
 (A,B)\longmapsto AP+BP',\qquad \deg A<d'-1,\quad \deg B<d',
$$
where the prime denotes $z$ differentiation. The nullity is $\deg G$ for $G=\gcd(P,P')$, since after division by $G$ the two factors are coprime and kernel pairs are multiples of $(P'/G,-P/G)$ by polynomials of degree less than $\deg G$. Thus the rank fixes $d'-\deg G$, the number of distinct complex roots. Constant products need no tests.

Apply induction to these base tests. On a base cell the nonzero members and their degrees are fixed. Near any point of the cell, disjoint small discs about the distinct product roots contain the same numbers of roots with multiplicities as at the point, for each nonzero member. Indeed after making the polynomials monic their coefficients vary continuously, and their roots are locally bounded by one plus the maximum modulus of the lower coefficients, by the geometric sum bound. Along a converging sequence a subsequence of all the roots therefore converges, and factorization gives exactly the limiting multiset. The fixed number of distinct product roots now forces a single distinct root in each disc. Thus coincidences and multiplicities persist locally. Real roots stay real by conjugation and nonreal roots stay off the real axis locally. A real root of multiplicity $a$ in the product is a simple root of its $(a-1)$st derivative, so the implicit function theorem makes it smooth on the cell. Connectedness gives a fixed ordered list of real roots on that cell, and all signs are constant on the graphs and intervening strips. These new cells are connected by lifting paths in the base to graphs or to interior sections of strips and using vertical segments.

They are semialgebraic already by their signs over the base cell. Indeed on a line each prescribed sign list for a polynomial and all its derivatives defines an interval, possibly empty or a point. Induct from the highest derivative, since on an interval with fixed derivative sign the next lower derivative is monotone. Intersect these intervals for all polynomials. Distinct cells in a fibre cannot have the same signs, since at each dividing root a nonzero polynomial vanishes and is nonzero on the adjacent intervals. This completes the induction.

Thus projection is semialgebraic by taking the union of the corresponding base cells. Together with complementation this eliminates real quantifiers. In particular closure and derivatives wherever defined are semialgebraic by their limit formulas. Decomposing graphs with arguments first makes finitely many given semialgebraic maps smooth on a common decomposition of their domain, since single-valuedness allows only graph steps in the output variables. One-variable maps are piecewise monotone by splitting also at changes of derivative sign.

A semialgebraic family of nonempty fibres admits a semialgebraic selection. In a cylindrical decomposition choose the first available cell over each base cell and use graph values or interior points of intervals successively, taking midpoints for finite bounds, a distance one from a sole finite bound and zero on the whole line.

Each cell is a smooth graph over an open set in its free coordinates, the variables introduced by interval steps. Its dimension is their number. The largest cell dimension of a nonempty semialgebraic set equals the largest number of coordinates onto which its projection has interior. Indeed projections into higher dimensions are null by countably many local Lipschitz parametrizations and ball coverings. In particular a semialgebraic set of empty interior is null. For a semialgebraic set of dimension $k$ its frontier, meaning the closure minus the set, has dimension less than $k$. This is immediate for a finite set. Otherwise, if the frontier projects onto a set with interior in $k$ coordinates, decompose with those coordinates first, compatibly with the set and its frontier. The projected frontier contains an open base cell of dimension $k$. Over that cell the original set is a finite union of continuous graphs, possibly empty, since any further interval step would increase dimension. It is relatively closed over this open cell, a contradiction.

### Finite length and completion of Theorem 1

Any positive semialgebraic function $E_1$ on an interval $(0,r_*)$ satisfies $E_1(r)\asymp r^p$ as $r\downarrow0$ for some rational $p$. Its graph has empty interior and is described by a Boolean combination of sign tests on finitely many nonzero polynomials. At every graph point some test polynomial must vanish, since otherwise the signs would persist on an open neighbourhood. Their product therefore gives a nonzero polynomial relation
$$
 \sum_{i,j} c_{ij}r^i E_1(r)^j=0 .
$$
Combine like terms and omit zero coefficients. Among the finitely many terms the largest absolute value is at most the sum of all the others. Thus the two largest absolute values are comparable, with ratio at most the number of terms minus one. Their indices can be fixed for all sufficiently small $r>0$ by breaking ties in a fixed order and using that semialgebraic subsets of the line are finite unions of intervals and points. The indices have distinct exponents of $E_1$, since distinct powers of $r$ alone cannot be comparable at zero. Dividing the two monomials now gives the claimed power comparison.

Let $L_\infty$ be the limiting loss. A stationary trajectory already has the asserted properties. Otherwise $e=L-L_\infty$ decreases strictly to zero by uniqueness. On a closed ball containing the trajectory, minimize $|\nabla L|$ at each level $L=L_\infty+r$ for small $r>0$. These levels are nonempty there. Choose minimizers $w(r)$ semialgebraically by compactness, quantifier elimination and selection. After decreasing the interval the coordinates are $C^1$ and monotone, so $\int_0^{r_*}|w'|\,dr<\infty$ by boundedness. Differentiation gives
$$
 1=\langle\nabla L(w(r)),w'(r)\rangle\le |\nabla L(w(r))|\,|w'(r)|.
$$
The minimum is therefore positive and is comparable to $r^\theta$ by the power comparison just proved. Boundedness gives $\theta\ge0$ and integrability of its reciprocal gives $\theta<1$. Hence on the tail, with $a=|\nabla L|$,
$$
 a\ge c e^\theta,\qquad
 -(e^{1-\theta})'=(1-\theta)e^{-\theta}a^2\ge c(1-\theta)a .
$$
The remaining length is finite, so the trajectory converges. Its limit is critical since otherwise the speed would be bounded below there. Reinstating $V'$ preserves both conclusions. $\square$

### Flow and measure

From now on $W$ denotes the active physical tuple and the active input width is $d$. Constants $c,C>0$ in local estimates may change from line to line. A critical point above the minimum is called bad. A strict saddle is a critical point with a negative Hessian eigenvalue. The active loss is a nonconstant polynomial, since products of arbitrarily large norm occur. Stationary starts lie in the zero set of a nonzero partial derivative and are null.

Each time map $\Phi_t$ is a smooth diffeomorphism onto an open image by uniqueness, smooth dependence and local backward solution along each finite orbit segment. Its inverse, like a smooth change of coordinates, is Lipschitz on a countable cover by small balls. Thus null sets have null preimages. For a general polynomial field the same holds on the open domain of existence up to the indicated time.

At a strict saddle $q$ split the space into the top eigenspace of $-D^2 L(q)$, of eigenvalue $\mu>0$, and its orthogonal complement with eigenvalues at most $\mu'<\mu$. If the complement is empty take $\mu'=0$. In a sufficiently small ball the difference $(p,z)$ of two solutions in this splitting satisfies
$$
 (p,z)'=-D^2 L(q)(p,z)+r,\qquad |r|\le\epsilon|(p,z)|,
$$
by integration along the joining segment, with $4\epsilon<\min(\mu,\mu-\mu')$. For distinct solutions with $|z|\le |p|$, one has $(|p|)'\ge(\mu-2\epsilon)|p|$ and at $|z|=|p|$ one has $(|z|)'\le(\mu'+2\epsilon)|p|$. Thus the cone is forward invariant during residence in the ball and its exponential growth precludes indefinite residence of both solutions. Points staying forever therefore form a subset of a Lipschitz graph over the complement, since $|p|<|z|$ for every distinct pair. This is null by ball coverings in the lower dimensional domain. Take a countable subcover of the strict saddles by the corresponding half-radius balls. Convergence puts an integer tail in a larger ball, so the integer-time preimages of these null sets suffice.

Apply non-oscillation to the polynomial $-L$ on the entire physical space, or to the potential of Theorem 2 on $\mathbb R^n$, with semialgebraic sets and interval $[0,\infty)$. The semialgebraic sets with real parameters form an o-minimal structure by projection and the one-variable description above. Thus membership in every semialgebraic set eventually stabilizes. We call this property tameness. An eventually defined semialgebraic scalar observable has an extended limit, since otherwise a rational level strictly between its lower and upper limits would violate stabilization. This applies also to derivatives along the field wherever the observable is smooth and semialgebraic, by the difference quotient definition and quantifier elimination.

## 3. Coordinates near a bad critical point

### Retained singular values

Work first in algebraic variables. Let $\Pi$ project orthogonally onto the image of $C_N\cdots C_2$ and $\Theta$ onto the row space of $C_{N-1}\cdots C_1$. The first and last partial derivatives at a critical point give
$$
 (C_N\cdots C_2)^T(F-M)=0,\qquad
 (F-M)(C_{N-1}\cdots C_1)^T=0.
$$
Since $\Pi F=F=F\Theta$, these equations yield $F=\Pi M=M\Theta$. In particular $M=0$ implies that every critical point minimizes. Also $\Pi MM^T=M\Theta M^T$ is symmetric, so $\Pi$ commutes with $MM^T$. On each positive eigenspace of $MM^T$ choose an orthonormal basis diagonalizing $\Pi$. Pair each vector $u$ there with $M^Tu/\sigma$ for eigenvalue $\sigma^2$, and complete on the null spaces. In these bases at the point in question
$$
 F_*=\operatorname{diag}(\Lambda,0),\qquad
 M=\operatorname{diag}(\Lambda,T),\qquad T=\operatorname{diag}(D,0).
$$
Here $\Lambda=\operatorname{diag}(s_1,\ldots,s_r)$ lists the retained positive singular values, $r=\operatorname{rank}F_*$, and $D=\operatorname{diag}(t_1,\ldots,t_m)$ lists the omitted positive values, $m=\rho-r$. Zero blocks may be rectangular. At a bad point $m>0$.

### Product coordinates

The following construction gives the rectangular, arbitrary-depth version of [2, Propositions 4.4 and 4.6] and [3, Propositions 6.1 and 6.2]. Write $b_0=d-r$ and $b_i=d_i-r$ for $i\ge1$. Suppose first $r>0$. Each prefix $\mathcal F_i=C_i\cdots C_1$ is injective on the retained input space at the centre, since the final product is injective there. At each hidden vertex choose an orthonormal basis starting with a basis of its image under the prefix. Each layer then takes the first $r$ coordinates isomorphically to the next first $r$ coordinates. All layer and prefix leading blocks are invertible and their lower left blocks vanish at the centre.

For any of these matrices $B$ write
$$
 B=\begin{pmatrix}I&0\\ \gamma_B&I\end{pmatrix}
 \begin{pmatrix}A_B&0\\0&\Delta_B\end{pmatrix}
 \begin{pmatrix}I&\beta_B\\0&I\end{pmatrix}.
$$
The coordinates are $A_B=B_{11}$, $\gamma_B=B_{21}A_B^{-1}$, $\beta_B=A_B^{-1}B_{12}$ and $\Delta_B=B_{22}-B_{21}A_B^{-1}B_{12}$. Use subscript $i$ for a layer. In multiplying layer $i$ by $\mathcal F_{i-1}$ the inner triangular factors give
$$
 \begin{pmatrix}I+\beta_i\gamma&\beta_i\\ \gamma&I\end{pmatrix},
 \qquad \gamma=\gamma_{\mathcal F_{i-1}} .
$$
Its lower Schur complement is $I-\gamma(I+\beta_i\gamma)^{-1}\beta_i=(I+\gamma\beta_i)^{-1}$ by multiplication. All inverses exist near the centre since $\gamma=0$ there. Outer lower and upper unit triangular factors leave the complement unchanged, and the block diagonals multiply it on the left and right by their lower blocks, as follows by substitution in the formula for $\Delta_B$. Thus
$$
 X_1=\Delta_1,\qquad X_i=\Delta_i(I+\gamma_{\mathcal F_{i-1}}\beta_i)^{-1}\quad(i>1),
 \qquad \Delta_F=\Psi=X_N\cdots X_1.
$$
The $X_i$ are independent matrix coordinates of sizes $b_i\times b_{i-1}$. In detail, retain as $z$ all $A_i,\beta_i,\gamma_i$ except $A_N,\beta_1,\gamma_N$, replacing those three by
$$
 u=(u_{11},u_{12},u_{21})=(F_{11}-\Lambda,F_{12},F_{21}).
$$
Starting with $\Delta_1=X_1$, recover $\Delta_i=X_i(I+\gamma_{\mathcal F_{i-1}}\beta_i)$ in order. The rightmost upper triangular factor containing $\beta_1$ leaves the first $r$ columns unchanged, so the prefix slopes used here are known without it. Neither $A_N$ nor $\gamma_N$ occurs in them. Now
$$
 F_{11}=A_N(I+\beta_N\gamma_{\mathcal F_{N-1}})A_{\mathcal F_{N-1}}
$$
determines $A_N$. With the two outer triangular factors removed let the resulting product be $F^0$. Then $F^0_{11}=F_{11}$ and
$$
 F_{12}=F^0_{12}+F_{11}\beta_1,\qquad
 F_{21}=F^0_{21}+\gamma_N F_{11}
$$
determine the remaining coordinates. This proves rational local invertibility. It gives the identity
$$
 L-c_X=\tfrac12|u|^2+\tfrac12|\Psi+w(u)-T|^2,\qquad
 w(u)=u_{21}(\Lambda+u_{11})^{-1}u_{12}.
$$
For $r=0$ take $X_i=C_i$ in the chosen bases and omit $u,z,w$.

### The slice at tied singular values

At the centre $u=0$, $\Psi=0$. Since $Dw(0)=0$, the $u$ Hessian consists of individual squares and the forms
$$
 x^2+y^2-2(t_j/s_i)xy,\qquad x=(u_{21})_{ji},\quad y=(u_{12})_{ij}.
$$
Indeed the quadratic contribution from the target is $-\langle T,u_{21}\Lambda^{-1}u_{12}\rangle$ in the loss. A pair with $t_j>s_i$ gives a strict saddle. At a bad point with positive semidefinite Hessian, therefore, all retained values dominate all omitted ones. If $r=R$ the minimum formula would give equality with the minimum. Thus $r<R$ and every $b_i$ is positive.

From here on the centre is a bad critical point with positive semidefinite Hessian. For each tie $t_j=s_i$ impose $x+y=0$ and use the induced Euclidean structure on this subspace of $u$. Introduce one parameter $\theta_{ji}$ for each such pair. On the input and output spaces separately form skew matrices $B_{\rm in},B_{\rm out}$ with entries $(r+j,i)$ equal to $\theta_{ji}$, opposite entries $-\theta_{ji}$ and all others zero. Put
$$
 O(B)=(I+B/2)(I-B/2)^{-1}.
$$
These matrices are orthogonal, with differential $B$ at zero in direction $B$. Since $B_{\rm out}M=MB_{\rm in}$, the corresponding $O_{\rm out},O_{\rm in}$ satisfy $O_{\rm out}MO_{\rm in}^T=M$. From a point of the slice form the tuple with last factor $O_{\rm out}C_N$ and first factor $C_1 O_{\rm in}^T$, leaving the others unchanged. This preserves the algebraic loss. Its product variation at the centre is $B_{\rm out}F_*-F_*B_{\rm in}$, giving $s_i\theta_{ji}$ in both entries of each tied pair. Thus the missing half-sums have an invertible diagonal derivative in the new parameters. The slice tangent space is exactly the kernel of their differential. The inverse function theorem now gives coordinates with $\theta$ adjoined to $z$. The loss formula uses the slice representative.

These charts are Nash, meaning analytic with semialgebraic graph. The parametrizations are rational on small boxes, and the graph of a local inverse is obtained by interchanging coordinates on such a graph. The resulting metric is the one in Section 2 with all basis changes, rotations and the first-layer transformation included in $\chi$. No invariance of this metric under the slice rotations is required.

The restricted $u$ Hessian is positive definite at the centre and uniformly so after shrinking. Since $L_u(0,z,X_1,\ldots,X_N)=0$ identically, integration of $L_{uu}$ on the segment from $0$ to $u$ gives $\langle L_u,u\rangle\ge c|u|^2$ for some $c>0$. Every nearby critical point has $u=0$, and its residual tuple is critical for $\tfrac12|\Psi-T|^2$. The endpoint argument above with $T$ in place of $M$ gives either $\Psi=0$ or $|\Psi|\ge\min_j t_j$. Shrinking excludes the latter. In particular all these critical points have the same loss.

### Residual Hessian

Use the block notation
$$
 X_1=[A\ P],\qquad X_N=\begin{pmatrix}J\\H\end{pmatrix},\qquad
 K=X_{N-1}\cdots X_2,\qquad
 f_0=\tfrac12|X_N K X_1|^2-\operatorname{tr}(ADJK).
$$
Here $A$ has $m$ columns and $J$ has $m$ rows. The remaining columns and rows correspond to null spaces of $T$. At $u=0$ the excess over the central value is $f_0$. Write
$$
 L_i=X_{N-1}\cdots X_{i+1},\qquad R_i=X_{i-1}\cdots X_2,\qquad
 K_i[B]=L_i B R_i,\quad 2\le i\le N-1,
$$
using identity empty products. In particular $K=I_{b_1}$ for $N=2$. Write $K_{ij}$ for replacement of two distinct slots by their variations.

**Lemma 1.** In this chart the positive semidefinite critical points are given by $u=0$ and
$$
 K=0,\qquad J K_i=0,\qquad K_i A=0,\qquad
 \operatorname{tr}(ADJ K_{ij})=0
$$
for all variations. At such points the quadratic form of $D^2 f_0$ is $|H\,dK\,P|^2$.

**Proof.** At a critical point $\Psi=0$. In variations $j$ of $J$ and $a_1$ of $A$ the Hessian is
$$
 |jKX_1|^2+|X_N K a_1|^2-2\langle D,jK a_1\rangle .
$$
Indeed the endpoint equations $(X_NK)^TT=0$ and $T(KX_1)^T=0$ give $JK=0$ and $KA=0$ by invertibility of $D$. Thus the two first product variations vanish on the leading rectangle, the only block where their supports could intersect.

In a positive semidefinite form every vector of zero quadratic value pairs to zero with every vector, by testing all scalar multiples. In fact nonnegativity of the quadratic polynomial on any line gives the Cauchy-Schwarz inequality for the form by its discriminant, with the linear case forcing the mixed coefficient to vanish. Thus $jKX_1=0$ implies $\langle D,jK a_1\rangle=0$ for every $a_1$, hence $jK=0$. Testing individual rows gives $\operatorname{im}(KX_1)=\operatorname{im}K$. Since $\Psi=0$, this yields $X_NK=0$. Now every $a_1$ has zero pure value, so the mixed pairing vanishes identically, forcing $K=0$.

All endpoint variations now have zero pure value. Pairing them with middle variations gives $JK_i=0$ and $K_iA=0$, since the Gram terms vanish and $D$ is invertible. For $i<j$, if either slot differential is identically zero, that slot has zero pure value and zero Gram pairing, forcing the mixed trace to vanish. Otherwise $L_i\ne0$, so $L_i B R_i A=0$ for every $B$ implies $R_iA=0$ by mapping any nonzero column to a vector outside $\ker L_i$. This kills $K_{ij}A$ as well.

Conversely the identities give zero product, zero trace differential and zero trace Hessian. Only the squared norm of the product differential remains, supported on the lower right block $H\,dK\,P$. The $u$ block is positive definite with zero mixed derivatives on $u=0$, and $z$ is passive. This proves the assertion. $\square$

For $N=2$ this would force $I_{b_1}=0$ with $b_1>0$. Thus every bad critical point at depth two is a strict saddle and Section 2 proves Theorem 3 in this case. In the remaining network argument $N\ge3$.

## 4. A first nullity criterion

Write the physical polynomial loss, up to a constant, in local Nash coordinates $(\xi,b)$ as $U(\xi,b)$. The centre is $(0,b_*)$. Use the following hypotheses.

* The potential $U$ is Nash and the metric is Nash and positive definite. The fast block $\xi$ may be empty. Otherwise $U_\xi(0,b)=0$ identically and $U_{\xi\xi}$ is positive definite near the centre.
* The reduced function $f(b)=U(0,b)$ is Nash and nonconstant on a connected box. Put $g=\nabla f$, $\mathcal H=D^2 f$, $h=|\mathcal H|$. At the centre $g=\mathcal H=0$.
* Consider nonstationary solutions converging to points in the box with $\xi=0$ and $g=\mathcal H=0$. The flow is the negative Euclidean gradient flow in physical variables.

**Lemma 2.** In a sufficiently small box there are Nash coordinates $(v,s)$ agreeing with $(0,b)$ on the zero section such that, outside a null set of starts, every such solution satisfies on a tail
$$
 |v|\le C_0 |g(s)|,\quad 0<|g(s)|=o(h(s)),\quad
 |(\log |g(s)|)'|\le C h(s),\quad \liminf_{t\to\infty}t h(s(t))>0,
$$
and
$$
 \lim_{t\to\infty}\frac{\mathcal H(s(t))}{h(s(t))}\ \text{is positive semidefinite}. \tag{1}
$$
This limit has Frobenius norm one. If $q$ is the physical limit and $a=|\nabla L(W)|$, then $a\asymp |g(s)|$, $a=o(|W-q|)$ and the physical point represented by $(0,s)$ is within $O(a)$ of $W$.

### Gradient estimate and equations

**Proof of Lemma 2.** All boxes below have closure in larger coordinate neighbourhoods.

Decompose the set $h=0$ in a box into finitely many cells, each connected by piecewise $C^1$ paths. On each, $Dg=0$ gives constant $g$. Shrinking excludes the cells whose closures miss the centre, so $g=0$ on $h=0$. At each such zero $s_*$ one has $|g|=o(h)$ as $s\to s_*$ with $h>0$. Otherwise selection from the offending set at distance $t$ from $s_*$ gives (since the set of distances contains an interval at zero) an arc $\gamma$ from $s_*$ with $|g|\ge\epsilon h>0$, smooth away from its initial point. On a short interval $h\circ\gamma$ is increasing and each coordinate is monotone by one-variable semialgebraic monotonicity. Hence
$$
 |g(\gamma(t))|\le h(\gamma(t))\operatorname{length}(\gamma|_{[0,t]}),
$$
by integrating $Dg$. The length tends to zero since it is bounded by the sum of the coordinate variations. This is a contradiction. Shrink so $|g|\le h$. Also $\{g=0\}$ is null. It is semialgebraic and has empty interior by analyticity and nonconstancy, hence has lower dimension by cell decomposition.

Let $G$ denote the inverse metric in $(\xi,b)$. Define
$$
 J_0=G_{\xi\xi}(0,b_*)^{1/2},\qquad
 D_0(b)=G_{b\xi}(0,b)G_{\xi\xi}(0,b)^{-1},\qquad
 v=J_0^{-1}\xi,\qquad s=b-D_0(b)\xi .
$$
The differential on the section has rows $(J_0^{-1},0)$ and $(-D_0,I)$, so this is a local Nash diffeomorphism. The new inverse metric is the congruence by this differential. Its mixed block is zero on the section by $G_{b\xi}-D_0G_{\xi\xi}=0$, and its fast block is the identity at the centre. If the fast block is empty use $s=b$ and omit all fast blocks. At the centre the gradient vanishes and the transformed Hessian has only the fast block $A_0=J_0^TU_{\xi\xi}J_0>0$, since $U_{\xi b}=0$ on the section and $\mathcal H=0$ at the centre.

Write the new velocity as $\mathcal V=(P_f,Y_f)$. Its differential at the centre is $A_*=\operatorname{diag}(-A_0,0)$. Choose $\kappa>0$ with $A_0\ge2\kappa I$, or $\kappa=1$ for an empty fast block. On a smaller convex box $\operatorname{sym}(P_f)_v\le-\kappa I$ by continuity. The velocity on $v=0$ is $O(|g|)$ by the coordinate transformation and the vanishing fast partial.

For a fixed $C\ge1$ it follows by integration along fast segments and the chain rule that
$$
 (|v|)'\le-\kappa |v|+C|g|\quad(v\ne0),\qquad
 |\mathcal V|\le C(|v|+|g|),\qquad
 |\dot g|\le C h(|v|+|g|).
$$
Choose $C_0>2C/\kappa$ and shrink until $C_0C(1+C_0)h<\kappa C_0-C$. At equality $|v|=C_0|g|$ on a nonstationary solution both norms are positive by uniqueness. The derivative of $|v|-C_0|g|$ is at most
$$
 (-\kappa C_0+C+C_0C(1+C_0)h)|g|<0.
$$
Thus the cone $|v|\le C_0|g|$ is invariant while the solution stays in the box. Inside it, $g\ne0$, $h>0$ and the logarithmic derivative bound follows by division. With no fast coordinates every nonstationary tail is inside.

Inside the cone the physical speed is $O(|g|)$ by bounded coordinate derivatives. Conversely $U_b(\xi,b)=g(b)+O(|\xi|^2)$ since $U_{b\xi}(0,b)=0$. As $b-s=O(|v|)$ and $Dg$ vanishes at the limit, $g(b)-g(s)=o(|v|)$ in the sense of a bound by a factor tending to zero times $|v|$. Thus $|U_b|\ge |g(s)|/2$ eventually and $a\asymp |g(s)|$. Also $g(s)=o(|W-q|)$ by differentiability at the limit and local Lipschitz continuity of the chart. The distance to the point $(0,s)$ in physical space is $O(|v|)=O(a)$.

### Tails outside the cone

If the solution never enters the cone on a tail, then $|v|$ decays at rate at least $\kappa/2$ and $|\mathcal V|\le C(1+1/C_0)|v|$. For $x=(v,s)$ write $\mathcal V(x)=A_*x+E_*(x)$. Bound $\|D^2E_*\|\le C_2$ on a larger box and shrink the working box $\mathcal B$ so
$$
 \varepsilon=\sup_{\mathcal B}\|DE_*\|+C_2\operatorname{diam}\mathcal B<\kappa/12
$$
using $DE_*=0$ at the centre. For solutions with limit in this box reset time to zero at an integer after which they stay in the box and outside the cone. Two such tails have $a_i(t)=x_i(t)-x_i^\infty$ bounded by $C_1e^{-\kappa t/2}$ uniformly, by integrating the speed. Set $d(t)=a_1(t)-a_2(t)$, $q_0=x_1^\infty-x_2^\infty$. Subtracting the stationary equations at the limits from the evolution equations and taking the difference gives
$$
 \dot d=A_*d+E_*(x_1)-E_*(x_2)-E_*(x_1^\infty)+E_*(x_2^\infty).
$$
The two segments used to integrate the differences of $E_*$ have vectors $q_0+d$ and $q_0$, and corresponding points differ by $a_2+\theta d$ for $0\le\theta\le1$. Hence the forcing is bounded by $\varepsilon |d|+C_2 C_1e^{-\kappa t/2}|q_0|$. Put $D_{\rm sup}=\sup_{t\ge0}e^{\kappa t/4}|d(t)|<\infty$. Integrate the fast part forward with kernel bounded by $e^{-\kappa(t-s)}$ and the slow part backwards from zero at infinity. After weighting, the kernel integrals are bounded by $\int_0^t e^{-3\kappa(t-u)/4}\,du\le4/(3\kappa)$ and $\int_t^\infty e^{-\kappa(u-t)/4}\,du=4/\kappa$, respectively. Thus
$$
 D_{\rm sup}\le |d_v(0)|+(6/\kappa)(\varepsilon D_{\rm sup}+C_2C_1|q_0|).
$$
Absorption gives $|x_1(0)-x_2(0)|\le |q_0|+D_{\rm sup}\le C(|d_v(0)|+|q_0|)$. Since $(q_0)_v=0$, the initial point is a single-valued Lipschitz function of $(v(0),s^\infty)$ on the realized parameter set. This set lies in the product of the fast space and $\{g=0\}$, which is null. A Lipschitz map in equal dimensions takes null sets to null sets by ball coverings, even on a subset. This proves nullity after taking integer-time preimages.

### The limiting reduced Hessian

On an inside tail $h>0$ tends to zero and $(1/h)'$ has an extended limit by tameness, since $h$ is Nash where positive. Integrating from a fixed late time and dividing by $t$ shows that $1/(th)$ has the same limit, also for an infinite limit by one-sided bounds. If it were $+\infty$, then $h=o(1/t)$ and the logarithmic derivative bound would give $|g|\ge c t^{-1/2}$ eventually, by integration of $(\log|g|)'\ge-1/(2t)$. This contradicts $|g|=o(h)$. Thus $\liminf th>0$.

By tameness $\mathcal H/h$ has a limit of norm one. Write $\zeta(s)$ for the physical parametrization of the section $(0,s)$. At the limit $q$ the physical Hessian is positive semidefinite with kernel of dimension $\dim b>0$ by congruence, since the fast block is positive definite, the mixed block vanishes in $(\xi,b)$ and $\mathcal H=0$. Hence $\lambda=\lambda_{\max}(-D^2 L(W))\to0$. If (1) fails, there is a fixed unit vector $w$ with $\mathcal H[w,w]\le-c h$ eventually. But
$$
 \mathcal H[w,w]=D^2L(W)[D\zeta\,w,D\zeta\,w]+O(a).
$$
Indeed $f=L\circ\zeta$ up to a constant, $|\zeta(s)-W|=O(a)$, the physical Hessian is locally Lipschitz, $|\nabla L(\zeta(s))|=O(a)$ and the first two derivatives of $\zeta$ are bounded. Since $a=o(h)$, the Rayleigh quotient gives $\lambda\ge c' h$ eventually. Thus $\liminf t\lambda>0$. By Theorem 2, proved independently in Section 6, these starts form a null set. This proves Lemma 2. $\square$

## 5. Elimination and estimates

### Elimination of the positive middle block

Consider a chart at a bad positive semidefinite point. In the Euclidean direct sum of the middle slots take $y$ along the orthogonal complement of the kernel of
$$
 (\delta X_i)_{2\le i<N}\longmapsto H\sum_i K_i[\delta X_i]P
$$
at the centre, using translated orthonormal coordinates. Let $b$ consist of the remaining middle coordinates, both endpoints and $z$. By Lemma 1 the $yy$ block of $D^2 f_0$ is positive definite, and the $bb$ and mixed blocks are zero at the centre. If the complement is empty omit $y$ and all terms involving it. Otherwise the implicit function theorem gives a unique nearby solution $y=y_*(b)$ of $(f_0)_y=0$. Its graph in a small product box is defined by this polynomial equation and the box inequalities. Thus $y_*$ is Nash. Write the blocks of the raw Hessian of $f_0$ in $(b,y)$ on this graph as
$$
 \begin{pmatrix}B_0&C_0\\C_0^T&A_0\end{pmatrix},\qquad A_0\ge cI .
$$
Here and below the raw Hessian includes passive zero rows when needed. For $f(b)=f_0(b,y_*(b))$ differentiation gives
$$
 Dy_*=-A_0^{-1}C_0^T,\quad g=(f_0)_b,\qquad
 \mathcal H=B_0-C_0 A_0^{-1}C_0^T.
$$
In particular for variations $(w,l)$ the raw quadratic form is
$$
 \mathcal H[w,w]+\langle A_0(l-Dy_*w),l-Dy_*w\rangle .
$$
At the centre $Dy_*=0$ and $\mathcal H=0$.

Use fast variables $\xi=(u,y-y_*(b))$. On $\xi=0$ the two fast partials vanish, by Section 3 and the graph equation. The fast Hessian there has positive definite diagonal blocks $L_{uu},A_0$ and zero cross block, hence remains positive definite nearby. The reduced function is exactly $f$ after subtracting the central value. The coordinate map and its inverse are Nash and the physical metric pulls back as in Section 2. Every nearby critical point lies on this section. Its full Hessian rank equals $\dim\xi+\operatorname{rank}\mathcal H$, since mixed fast and slow derivatives vanish there. Accordingly every such point of the central full Hessian rank has $g=\mathcal H=0$.

The reduced function cannot be constant on the box. Otherwise the entire section would consist of critical points with positive semidefinite Hessian. If $y$ is absent, Lemma 1 would give $K=0$ on an open set, impossible since the middle product can map a first coordinate to a first coordinate. If $y$ is present, some $K_i$ is nonzero as a linear map at the centre. Then both $L_i,R_i$ stay nonzero nearby. By Lemma 1, $L_i B R_i A=0$ for every $B$ on the section, hence $R_i A=0$. Differentiation at the centre in an arbitrary $A$ direction gives $R_i\delta A=0$, since the middle variables have zero derivative in this direction by $Dy_*=0$. This forces $R_i=0$ there because $m>0$, a contradiction.

For each possible full Hessian rank take a countable subcover of the bad positive semidefinite points of that rank by the boxes of Lemma 2 centred at points of that rank. For a solution with such limit $q$, use a box from its rank cover containing $q$. The preceding rank identity verifies the limit hypothesis even when $q$ differs from the centre. Thus outside a null set only tails satisfying Lemma 2, including (1), need be considered. In particular the physical Hessian at $q$ has a kernel, since the nonconstant reduced function has at least one variable.

### Energy, distance and time

Put $s_0=|W(t)-q|$, $a=|\nabla L(W(t))|$ and $e=L(W(t))-L(q)$. They are positive on a nonstationary tail by uniqueness and strict descent. Then for some $p>2$,
$$
 e\asymp s_0 a,\qquad e\asymp s_0^p,\qquad t\asymp s_0^{2-p}. \tag{2}
$$
Indeed the unit velocity is semialgebraic as a function of $W$ away from critical points, so it tends to a unit vector $u_\infty$ by tameness. Write $\ell(t)=\int_t^\infty a(\tau)\,d\tau$. Integrating the velocity gives $(q-W(t))/\ell(t)\to u_\infty$, since the norm of the error is bounded by the supremum of the unit velocity error after $t$. Thus $s_0\sim\ell(t)$ and $s_0'=\langle (W-q)/s_0,\dot W\rangle\sim-a$. Here $\sim$ denotes a ratio tending to one.

The ratio $s_0a/e$ has an extended limit by tameness. On the eventual interval where $s_0$ decreases, regard $e$ as a function of $s_0$. Then
$$
 \frac{de}{ds_0}=\frac{a^2}{-s_0'}\ge a,\qquad
 \frac{d\log e}{d\log s_0}\sim\frac{s_0 a}{e}.
$$
By the level estimate in Section 2, $a\ge c e^\theta$ on the tail for some $\theta<1$. Integrating the derivative of $e^{1-\theta}$ from zero gives $e^{1-\theta}\ge c(1-\theta)s_0$. An infinite logarithmic derivative limit would give $e\le C_k s_0^k$ for every $k>0$ by integration up to a fixed small radius, contradicting this lower bound. A zero limit would give $e\ge c' s_0$ by using the upper bound one on the derivative, contrary to $e=O(s_0^2)$ by Taylor expansion at $q$. This proves the first comparison.

For the second comparison take $C$ large enough that the tail belongs in polar coordinates to the semialgebraic set
$$
 0<r<r_*,\quad |u|=1,\quad E(r,u)=L(q+ru)-L(q)>0,\quad
 r|\nabla L(q+ru)|\le C E(r,u).
$$
Take a finite cylindrical cell decomposition with $r$ first and the other coordinates in a bounded cube. For each cell the fibres over $r$ admit paths within the fibre of uniformly bounded length joining any two points. To see this, construct a semialgebraic family of paths with parameters $r$ and the endpoints by induction on the number of fibre coordinates. Start with a point in zero dimensions. For a graph lift the path in the base by its continuous defining function. For an interval lift it by the midpoint of the two continuous bounds, adding vertical segments at both ends. The bounds are finite by the cube restriction. Parametrize the pieces on fixed subdivisions of $[0,1]$. Each coordinate is bounded and has a uniformly bounded number of monotonicity intervals by semialgebraic cell decomposition in the parameters and path variable, splitting at derivative sign changes and nonsmooth points. Its total variation is uniformly bounded, hence so is the length.

Along such a path the absolute change of $\log E$ is bounded by $C$ times its length, by the gradient condition and piecewise differentiation. By tameness applied to $(s_0,(W-q)/s_0)$ the tail eventually occupies one cell. Its base contains an interval $(0,r_1)$ since $s_0$ decreases continuously to zero. Choose a semialgebraic section there by the same graph and midpoint construction. Write $E_1(r)$ for its energy, which is positive and tends to zero by continuity of $L$.

By the power comparison of Section 2, $E_1(r)\asymp r^p$ for some rational $p$. The bounded logarithmic variation gives $e\asymp s_0^p$ on the tail. Since $a=o(s_0)$ by Lemma 2, $e=o(s_0^2)$, so $p>2$. Finally $-s_0'\asymp s_0^{p-1}$ gives upper and positive lower bounds on $(s_0^{2-p})'$, proving the last comparison.

### Values on the section

In all residual expressions evaluate the variables at $b=s$, $y=y_*(s)$, $u=0$, where $s$ is the corrected coordinate of Lemma 2. Denote the physical point there by $\widetilde W$. Then $|\widetilde W-W|=O(a)$ and $|\widetilde W-q|=O(s_0)$. Taylor expansion with bounded Hessian and the chain rule give
$$
 f_0=e+O(a^2),\qquad |\nabla f_0|=O(a).
$$
The gradient here is in all residual layers, since the raw section with $u=0$ realizes $f_0$ in those variables before elimination and the eliminated partials vanish.

Since $a^2=o(s_0a)$, (2) gives $f_0\sim e$. Write
$$
 \nu=\max(0,\lambda_{\max}(-D^2 f_0)),\qquad
 \lambda=\lambda_{\max}(-D^2 L(W(t))).
$$
Then
$$
 \nu=o(h),\qquad \nu\le C(\max(0,\lambda)+a). \tag{3}
$$
Indeed (1) gives $\mathcal H[w,w]\ge-o(h)|w|^2$ uniformly, and the completed square above gives the same lower bound for the raw form on unit vectors. For the other estimate, the physical Hessian at $\widetilde W$ differs from that at $W$ by $O(a)$ by bounded third derivatives. For the raw parametrization $\chi$ with $u=0$ and a unit residual vector $w$, the Hessian is
$$
 D^2L(\widetilde W)[D\chi\,w,D\chi\,w]
 +\langle\nabla L(\widetilde W),D^2\chi[w,w]\rangle .
$$
The derivatives of $\chi$ are bounded, and $|\nabla L(\widetilde W)|=O(a)$, giving (3). Also $\lambda\to0$ since $D^2L(q)$ is positive semidefinite with kernel.

### Mixed derivatives

We claim
$$
 |K|\le C\nu. \tag{4}
$$

For variations $\alpha,\beta$ of the raw residual layers one has
$$
 D^2 f_0[\alpha,\beta]
 =\langle d\Psi[\alpha],d\Psi[\beta]\rangle
 +\langle\Psi-T,d^2\Psi[\alpha,\beta]\rangle .
$$
If $K=0$ the bound already holds. Otherwise take a maximal singular pair $K v=\|K\|u$ with unit vectors and put $j=e_1u^T$, $a_1=v e_1^T$ in the $J,A$ slots respectively, with $e_1$ the first omitted coordinate. Then $\langle D,jK a_1\rangle=t_1\|K\|$. On their sum the first product variation is $O(|K|)$ and the second is twice $jK a_1$ embedded in the leading rectangle. Since $\Psi=O(|K|)$ the Hessian value is $-2t_1\|K\|+O(|K|^2)$. It is at least $-2\nu$. Since $|K|\le\sqrt{\min(b_1,b_{N-1})}\|K\|$ and $K\to0$, absorption proves (4).

For each unit variation $B$ in middle slot $i$,
$$
 |K_i[B]A|+|JK_i[B]|
 \le C\sqrt{\nu}\big(\sqrt{\nu}+|K_i[B]|\big). \tag{5}
$$
To prove this, the positive semidefinite form $D^2f_0+\nu\,\mathrm{Id}$ has pure value at most $C|K|^2+\nu=O(\nu)$ on either unit endpoint variation. On $B$ its value is $|X_N K_i[B]X_1|^2+\nu\le C|K_i[B]|^2+\nu$. Cauchy-Schwarz for this form bounds either mixed pairing by the right side of (5). The identity contributes zero to this pairing. The first product variations have norms $O(|K|)$ and $O(|K_i[B]|)$ respectively, and the mixed second variation has norm $O(|K_i[B]|)$. Thus the squared product part is $O(|K|\,|K_i[B]|)$, which is absorbed using (4) and $\nu\to0$. The remaining pairings are $-\langle D,jK_i[B]A\rangle$ and $-\langle D,JK_i[B]a_1\rangle$. Taking the supremum over unit $j$ and $a_1$ respectively and multiplying by the fixed inverse of $D$ proves (5), including $\nu=0$.

### Size of the reduced Hessian

We have
$$
 h=O(s_0^2),\qquad \nu=o(s_0^2). \tag{6}
$$
At $q$ the lift $w\mapsto (w,Dy_*(s^\infty)w)$ maps the slow space isomorphically to the kernel of the raw Hessian by the square completion and $\mathcal H(s^\infty)=0$. Here $s^\infty$ is the slow coordinate of $q$. By Lemma 1 this kernel is the direct sum of the passive space, the two endpoint spaces and the middle kernel
$$
 \mathcal K=\ker\big(B\mapsto H\,dK[B]\,P\big)\big|_q .
$$
Let $l_i=|L_i||R_i|$. Each slot with $l_i(q)=0$ is entirely in $\mathcal K$. Split off each such slot separately, and take as one further summand the kernel restricted to all remaining slots. This is a direct sum since the slots split off contribute zero to the defining map.

Consider the section parametrization $b\mapsto\Psi(b,y_*(b))$. Its differential at $s^\infty$ is zero, since every lift there is in the raw kernel and the raw Hessian there is exactly the Gram form of $d\Psi$. The section value at $s^\infty$ is zero as well. Taylor expansion and $|s-s^\infty|=O(s_0)$ therefore give $|\Psi|=O(s_0^2)$.

Take a fixed basis in each summand. We bound the raw quadratic value at the current section point on each fixed basis vector. All variables there differ from their limiting values by $O(s_0)$ by smoothness. The passive values vanish and each pure endpoint value is $O(|K|^2)=O(s_0^2)$ since $K(q)=0$. For middle kernel vectors $B$, $d\Psi[B]$ vanishes at $q$ by Lemma 1 and its proof, so the Gram value is $O(s_0^2)$. The other part is $\langle\Psi-T,d^2\Psi[B,B]\rangle$. For a single slot this is zero. On the remaining summand the term with $\Psi$ is $O(s_0^2)$ by the section estimate and boundedness of $d^2\Psi$. For the target part a pair $i<j$ in this summand contributes, up to a constant factor,
$$
 -\operatorname{tr}\big(D J L_j B_j (X_{j-1}\cdots X_{i+1}) B_i R_i A\big).
$$
At $q$ both $R_i A=0$ and $J L_j=0$, since $L_i,R_j$ are nonzero and Lemma 1 holds for arbitrary slot variations. Each vanishing factor is $O(s_0)$, giving $O(s_0^2)$ for the trace.

For a fixed lifted basis vector $k=(w,Dy_*(s^\infty)w)$ the current lift differs by $\Delta k=O(s_0)$. Writing $B_{\rm raw}$ for the current Hessian, $B_{\rm raw}k=O(s_0)$ since the limiting Hessian kills $k$. The change of quadratic value is
$$
 2\langle B_{\rm raw}k,\Delta k\rangle+\langle B_{\rm raw}\Delta k,\Delta k\rangle=O(s_0^2).
$$
The value on the current lift equals $\mathcal H[w,w]$. Thus on a fixed basis of slow vectors all quadratic values are $O(s_0^2)$. If $h/s_0^2$ were unbounded, take a subsequence on which it tends to infinity. The positive semidefinite limit in (1) would have zero value on every basis vector and hence annihilate each of them. This contradicts norm one. The second assertion of (6) now follows from (3).

### Consequences of a small expansion rate

If $\liminf t\lambda\le0$, choose times tending to infinity with $t\max(0,\lambda)\to0$. By (2), $1/t\asymp e/s_0^2$ and $a\asymp e/s_0=o(e/s_0^2)$. Thus (3) and (6) give, along this sequence,
$$
 \nu=o(e/s_0^2),\qquad \nu^2=o(e), \tag{7}
$$
where the second estimate follows by multiplying the first by $\nu=o(s_0^2)$. Boundedness of the endpoints, (4) and $f_0\sim e$ now give
$$
 |\Psi|^2=O(|K|^2)=o(e),\qquad -\operatorname{tr}(ADJK)\sim e. \tag{8}
$$

## 6. Proof of Theorem 2

All notation in this section is local to the polynomial field $V$. Fix a bounded solution in Theorem 2 and a rational $b>0$ such that $t\lambda(x(t))\ge b$ eventually.

### Scales on a single trajectory

For a semialgebraic observable $\varphi$ and a fixed finite order $k$, use a finite $C^{k+1}$ semialgebraic cell decomposition on which $\varphi$ is $C^{k+1}$ on each cell. By Section 2 the solution eventually lies in one cell. Write it as a graph $x=\iota(u)$ over its free coordinates $u=\pi x$ on an open set. This is possible successively by the graph and interval description of cells. On this tail,
$$
 \frac{d}{dt}\varphi(x(t))=D(\varphi\circ\iota)(u)\,\pi V(\iota(u)).
$$
The right hand side is semialgebraic in $u$ by the limit definition of the derivative. Iteration gives all derivatives through order $k+1$ as semialgebraic observables on the cell. This includes a point cell with constant observables. Thus each derivative through order $k$ eventually has fixed sign, including possible vanishing, and is monotone, by stabilization of the sign of the next derivative. These statements require only a fixed finite number of derivatives at a time.

Order the eigenvalues of the symmetric matrix $DV$ decreasingly, with repetitions. Both the ordered list and a choice of orthogonal eigenvector matrix $Q$ are semialgebraic. Indeed impose $Q^TQ=I$, $Q^T DV Q=\Lambda$ diagonal and the order inequalities. Projection gives the unique list and semialgebraic selection gives a frame, for instance the lexicographically least one in each compact fibre. Tameness gives a limiting orthogonal frame $Q_\infty$. The cell argument applies to every entry, including on a cell of repeated eigenvalues.

Set $h_0=\lambda$. For every eigenvalue the ratio to $h_0$ has an extended limit bounded above by one. Put the eigenvalues with finite limits in group zero. The others have ratio tending to $-\infty$ and are eventually negative. Between any two of their magnitudes the ratio tends to zero, to a strictly positive finite number or to infinity. The middle alternative is an equivalence relation by multiplication of ratios. The other alternatives totally order the classes by asymptotic magnitude, independently of representatives. Number them $1,\ldots,m$ in increasing order and take $h_i$ to be the absolute value of the first eigenvalue in class $i$. Thus the scales are fixed semialgebraic functions of position once the indices have been specified. On a tail,
$$
 h_i\ge b/t,\qquad h_{i-1}/h_i\longrightarrow0\quad(1\le i\le m),
 \qquad t h_i\longrightarrow\infty\quad(i>0).
$$
All scales are bounded by boundedness of the trajectory and continuity of $DV$. Write $\Lambda_i$ for the diagonal block in group $i$, and $Q_i$ for the corresponding columns. Write $h(t)=(h_i(x(t)))_{i=0}^m$, abbreviating its entries by $h_i(t)$. Let $E_i=\operatorname{im}Q_{\infty,i}$ and let $B_i$ act on $E_i$ with matrix $\lim\Lambda_i/h_i$ in that basis. These limits exist entrywise. The top eigenvalue of $B_0$ is one, and $B_i$ is negative definite for $i>0$.

For each $i$, $t h_i'/h_i$ has a finite limit. This holds with limit zero if $h_i$ is eventually constant. Otherwise $h_i'$ eventually has strict sign. Put $\varphi_i=h_i/h_i'$. Its derivative $1-h_i h_i''/(h_i')^2$ has an extended limit by the cell argument. Integration and division by $t$ give the same limit for $\varphi_i/t$, since the average of a function tending to a finite or infinite limit tends to that limit. If this were zero then $|h_i'/h_i|\ge2/t$ eventually. Integration with fixed sign gives either $h_i\ge c t^2$ or $h_i\le C t^{-2}$, both impossible. Taking reciprocals now gives the assertion, including zero for an infinite limit of $\varphi_i/t$.

In particular $|h_i'/h_i|\le C/t$, so integration gives $2^{-C}\le h_i(u)/h_i(t)\le 2^C$ for $t/2\le u\le2t$ at large $t$. For each fixed $r\ge1$ we have
$$
 Q^{(r)}=o(t^{-r}),\qquad \Lambda_i^{(r)}=O(h_i t^{-r}),\qquad
 x^{(r)}=o(t^{-r}). \tag{9}
$$

Indeed $Q,x$ have convergent entries by boundedness and tameness. For an entry $\varphi$ of any of the three arrays use the interval $[t/2,t]$ if $|\varphi^{(r)}|$ is nonincreasing and $[t,2t]$ otherwise. On the chosen interval $[a_*,b_*]$ the derivative has fixed sign and magnitude at least its value in modulus at $t$. Thus
$$
 |\varphi^{(r)}(t)|\le (2/t)|\varphi^{(r-1)}(b_*)-\varphi^{(r-1)}(a_*)|.
$$
For $r=1$ the difference is $o(1)$ for $Q,x$ and $O(h_i(t))$ for $\Lambda_i$. For $r>1$ the preceding order bounds the difference by $o(t^{1-r})$ and $O(h_i(t)t^{1-r})$ respectively, proving (9) by induction.

### Differentials of the time derivatives

Put $J_0(x)=x$, $J_{k+1}=DJ_k\,V$, so $J_k(x(t))=x^{(k)}(t)$. Define
$$
 c_0=1,\qquad c_{k+1}=c_k h_k\quad(0\le k\le m).
$$
For fixed positive scales $g=(g_0,\ldots,g_m)$ let $d_0=1$, $d_{k+1}=d_k g_k$, and form
$$
 \mathcal J_g(x)=(J_k(x)/d_k)_{k=0}^{m+1}.
$$
The differential in $x$ always holds $g$ fixed. We claim that along the trajectory, with $g=h(t)$, the image of this differential converges to the $n$-plane
$$
 \mathcal P=\{w:\ w_0=a_0,\quad w_{i+1}=B_i a_i+a_{i+1}
 \ (0\le i\le m),\quad a_i\in E_i\ (0\le i\le m),\quad a_{m+1}=0\}. \tag{10}
$$
For $m=0$ the two entries are $a_0,B_0a_0$.

Take any sequence of times tending to infinity and at each chosen time a unit vector in the differential image. Let $y$ solve $y'=DV(x(t))y$ locally with value at that time equal to the zeroth entry of the vector. The identity $y^{(k)}=DJ_k(x(t))y$ follows from the case $k=0$ by differentiating,
$$
 (DJ_k(x)y)'=D^2J_k(x)[V(x),y]+DJ_k(x)DV(x)y=DJ_{k+1}(x)y.
$$
Thus the entries of the vector are $y^{(k)}/c_k$ and $|y^{(k)}|\le c_k$ at the chosen time for $0\le k\le m+1$. All estimates involving $y$ below are at these times and are uniform in the unit vectors. Put $z=Q^T y$. By the product rule
$$
 \frac{z^{(k)}}{c_k}-Q^T\frac{y^{(k)}}{c_k}
 =\sum_{r=1}^k \binom{k}{r}(Q^{(r)})^T\frac{y^{(k-r)}}{c_k}=o(1),
$$
since $c_{k-r}/c_k\le(t/b)^r$ and (9) applies. In particular $z^{(k)}=O(c_k)$. In the moving frame
$$
 z'=(\Lambda+\Omega)z,\qquad \Omega=(Q^T)'Q,\qquad
 \Omega^{(r)}=\sum_{a=0}^r \binom{r}{a}(Q^{(a+1)})^T Q^{(r-a)}
 =o(t^{-1-r})
$$
by (9) and boundedness of $Q$. For the group components $z_i$, and $0\le k\le m$, the full remainder after the leading term is
$$
 z_i^{(k+1)}-\Lambda_i z_i^{(k)}
 =\sum_{r=1}^k \binom{k}{r}\Lambda_i^{(r)} z_i^{(k-r)}
 +\sum_{r=0}^k \binom{k}{r}(\Omega^{(r)}z^{(k-r)})_i .
$$
Each term in the second sum is $o(t^{-1-r}c_{k-r})=o(c_k/t)$. We claim
$$
 z_i^{(k+1)}=\Lambda_i z_i^{(k)}
       +o\big(c_k\max(h_i,h_k)\big). \tag{11}
$$

For $k=0$ the first sum is empty and $1/t\le h_0/b$. Also $z'=O(h_0)$, so $\Lambda_i z_i=O(h_0)$ and $z_i=O(h_0/h_i)=o(1)$ for $i>0$, using bounded inverses of $\Lambda_i/h_i$. For $k=1$ (when $m\ge1$), $\Lambda_i' z_i=o(h_i/t)=o(c_1 h_i)$ for $i>0$ since $c_1=h_0$. For $i=0$ it is $O(h_0/t)=o(c_1h_1)$ since $t h_1\to\infty$. For $2\le k\le m$ every term in the first sum is $O(h_i t^{-r}c_{k-r})=o(h_i c_k)$, because
$$
 \frac{t^{-r}c_{k-r}}{c_k}
 =\prod_{a=k-r}^{k-1}(t h_a)^{-1}
 \le b^{1-r}(t h_{k-1})^{-1}\longrightarrow0.
$$
This proves (11).

If $i>k$, division by $c_k h_i$ makes the left side of (11) $O(h_k/h_i)=o(1)$, so $z_i^{(k)}/c_k\to0$ by invertibility of the limiting normalized block. If $i<k$, division by $c_{k+1}$ gives $z_i^{(k+1)}/c_{k+1}=O(h_i/h_k)+o(1)\to0$. For $i=k$ it gives
$$
 z_k^{(k+1)}/c_{k+1}=(\Lambda_k/h_k)z_k^{(k)}/c_k+o(1).
$$
Pass to a convergent subsequence of the unit vectors, with limit $w$. Since $Q\to Q_\infty$, the normalized $z_i^{(k)}$ tend to $Q_{\infty,i}^T w_k$. The only possible groups in entry $k$ are $k-1,k$ within the index range. Writing $a_i=\pi_{E_i}w_i$ with $\pi$ denoting orthogonal projection, the last relation identifies the group $k$ part of $w_{k+1}$ as $B_k a_k$. This is precisely (10). The image has dimension $n$ by its zeroth component and (10) has dimension $n$ since projection recovers all $a_i$. Every sequence admits a subsequence of orthonormal image bases converging to an orthonormal basis of (10). Hence the orthogonal projectors converge in operator norm.

### A comparison for scaled graphs

**Lemma 3 (comparison).** Fix a bound $R\ge1$ on $|\mathcal J_g(x)|$ and a tolerance $\epsilon>0$. There is $\delta>0$ such that for any orthogonal projector $P$ on the space of tuples there are finite-valued semialgebraic labels of $(x,g)$ with this property. Require
$$
 |\mathcal J_g(x)|\le R,\qquad |(J_1,\ldots,J_{m+1})(x)|<\delta,\qquad
 |(I-P)D_x\mathcal J_g(x)v|\le\delta |D_x\mathcal J_g(x)v|
 \quad\text{for all }v. \tag{12}
$$
If both points satisfy (12) and have equal labels at the same $g$, then
$$
 |(I-P)(\mathcal J_g(x)-\mathcal J_g(\bar x))|
 \le\epsilon|\mathcal J_g(x)-\mathcal J_g(\bar x)|. \tag{13}
$$

**Proof.** A bounded semialgebraic set $\mathcal Z$ admits a finite semialgebraic partition such that points in one piece can be joined in $\overline{\mathcal Z}$ by a path of length at most $K_0$ times their distance. To prove this, induct on dimension, using singletons in dimension zero. Up to lower dimensional pieces a set of dimension $k$ splits into $C^1$ graphs over bounded open coordinate domains in $\mathbb R^k$ with bounded derivative. Indeed on smooth cells choose the coordinate projection maximizing the absolute $k$-minor of an orthonormal tangent frame, breaking ties in a fixed order. The choice is semialgebraic and frame independent. The sum of squared minors is one, so the chosen minor is uniformly bounded away from zero. Since all singular values of the projection on the tangent space are at most one, the smallest is bounded below. For each choice the fibres are discrete by local invertibility and hence finite. A cylindrical $C^1$ cell decomposition over the projected coordinates makes the projection injective on each piece. Each piece of dimension $k$ is then the graph of a $C^1$ semialgebraic function over a bounded open subset of $\mathbb R^k$. Its derivative is bounded by the reciprocal of the lower bound for the smallest singular value of the projection on the tangent space.

For a graph over $U$ lift the segment from each $x\in U$ to a nearest boundary point, choosing the lexicographically first minimizer on the compact boundary. Up to its endpoint the segment is in $U$. Its lift has length at most $C'\operatorname{dist}(x,\partial U)$ for a fixed slope factor $C'$, hence has an endpoint in the graph frontier, semialgebraically dependent on $x$ by the limit formula. Partition according to the inductive partition of this lower dimensional frontier. For two lifts in one piece, if $|x-y|<\operatorname{dist}(x,\partial U)$ use the direct lifted segment. Otherwise the two distances to the boundary are at most $|x-y|$ and $2|x-y|$. The two lifts to the frontier then have total length at most $3C'|x-y|$, and their endpoints are separated by at most $1+3C'$ times the distance of the original lifts. If the frontier constant is $K_1$, the concatenation has length at most $[3C'+K_1(1+3C')]$ times the original distance and stays in the closure of the graph. Taking the maximum over these bounds, the direct segment bounds and the inductive bounds for the lower dimensional pieces proves the path assertion.

Use independent multipliers $u=(u_1,\ldots,u_{m+1})$ and write
$$
 F_u(x)=(x,u_1J_1(x),\ldots,u_{m+1}J_{m+1}(x)).
$$
In the product of Euclidean spaces, with Frobenius norm on the matrix coordinate, take the auxiliary set of tuples
$$
 Z=(F_u(x),u,C,CP)
$$
where $u_k>0$, $C>1$, $P=P^T=P^2$, and
$$
 |F_u(x)|\le R,\quad |(J_1,\ldots,J_{m+1})(x)|<1/C,\quad
 |(I-P)D_xF_u(x)v|\le C^{-1}|D_xF_u(x)v|\quad\text{for all }v.
$$
This set is semialgebraic by quantifier elimination. Invert by $\mathcal I(Z)=Z/|Z|^2$. The image is bounded since $|Z|\ge C>1$. Apply the path assertion to the whole image, obtaining a partition and $K_0\ge1$ before fixing any $C,P$. Set $C_R=64K_0R$. Choose an integer $C$ so that
$$
 C>\max(2,32K_0 R,1/\epsilon),\qquad
 8K_0\big((2+C_R)(1+2/C)+2\big)/C<\epsilon,
 \qquad \delta=1/C .
$$
For each fixed $P$ substitute $u_k=1/d_k$ and label a qualifying $(x,g)$ by the piece containing $\mathcal I(Z)$, with one dummy value elsewhere. These tests are semialgebraic.

For two qualifying points of equal label at the same $g$, the tuples $Z,\bar Z$ differ only in the first entry. Put $D_*=|Z-\bar Z|\le2R$ and suppose $D_*>0$. Squaring gives
$$
 |\mathcal I(Z)-\mathcal I(\bar Z)|=D_*/(|Z||\bar Z|).
$$
The path in the closure of the image has length at most $K_0$ times this distance. Its norm stays at least $1/(2|Z|)$ since $|\bar Z|\ge C>4K_0 R$. By the same distance identity inversion on that path is $4|Z|^2$-Lipschitz. As $|Z|/|\bar Z|\le1+2R/C\le2$, the pulled back path has length at most $8K_0D_*$. It lies in the closure of the auxiliary set by continuity of inversion away from zero.

Parametrize this path by arc length $s$ and write its last two entries as $C_s,M_s$. Each coordinate block changes by at most $16K_0R$, so $C_s\ge C/2$. Consequently $P_s=M_s/C_s$ is an orthogonal projector by passage to the limit, and
$$
 \|P_s-P\|\le (|M_s-CP|+|C-C_s|\|P\|)/C_s\le C_R/C.
$$
The position $x_s$ is read from the initial component of the first entry and $u_s$ from the second entry. The polynomial formula for $F_u$ shows that the first entry remains $F_{u_s}(x_s)$, even if a multiplier reaches zero. The three bounds hold weakly with $C_s,P_s$ by continuity, for the last bound separately for each $v$. No inverse of a path multiplier is used.

Almost everywhere the derivative of the first entry is
$$
 D_x F_{u_s}(x_s)\dot x_s+
 (0,\dot u_{s,1}J_1(x_s),\ldots,\dot u_{s,m+1}J_{m+1}(x_s)).
$$
Its norm is at most one. Since $|\dot u_s|\le1$, the second term has norm at most $1/C_s\le2/C$, and the first has norm at most $1+2/C$. Applying $I-P_s$ to the first term costs a factor at most $2/C$. Replacing $P_s$ by $P$ adds at most $(C_R/C)(1+2/C)$. Thus the norm of the derivative projected by $I-P$ is at most
$$
 \big((2+C_R)(1+2/C)+2\big)/C .
$$
The arc length parametrization is Lipschitz, so integration over length at most $8K_0D_*$ proves (13). $\square$

### A cone for differences

Fix group dimensions, the multiplicity $j\ge1$ of the largest eigenvalue of $B_0$, and an integer $L\ge2$. Consider models (10) with all $\|B_i\|\le L$, with $B_i\le-I/L$ for $i>0$, and with $B_0$ equal to the identity on a $j$-plane $U\subset E_0$ and at most $(1-1/L)I$ on $D=E_0\ominus U$. The operators are symmetric. These data range over a compact set, by parametrization with orthogonal frames and ordered eigenvalues in closed bounded intervals. Every limiting model occurs for some such choices. Indeed take $L$ large enough to bound all norms, make $1/L$ smaller than the absolute values of the negative eigenvalues for $i>0$ and smaller than the gap below one on $D$ when present. The plane projector depends continuously on these data by (10), since a matrix of basis columns $A$ for the plane gives the projector $A(A^TA)^{-1}A^T$.

For a tuple $w=(w_0,\ldots,w_{m+1})$ put $p=\pi_U w_0$, $z=\pi_D w_0$ and choose $H=4L$. Use the cone
$$
 |z|\le |p|,\qquad |w_i|\le H^i |p|\quad(1\le i\le m). \tag{14}
$$
There exists $\epsilon>0$ uniform over these models such that for every nonzero $w$ with distance at most $\epsilon |w|$ from the model plane the following hold.

* The coordinates $(\pi_{E_i}w_i)_{i=0}^m$ cannot all vanish. If all except the $U$ component vanish, (14) holds strictly.
* Inside (14), $p\ne0$ and
$$
 \langle p,w_1\rangle\ge (1-1/(4L))|p|^2 .
$$
Within the cone, on $|z|=|p|$ one has $\langle z,w_1\rangle\le(1-3/(4L))|p|^2$. Within the cone, on $|w_i|=H^i|p|$ for $1\le i\le m$ one has
$$
 \langle w_i,w_{i+1}\rangle\le -|w_i|^2/(2L).
$$

On the plane the projected coordinates are exactly $a_i$. With only the $U$ component nonzero the first two entries coincide and all later ones vanish, giving strict inequalities since $H>1$. In the cone $p=0$ forces $a_0=0$ and all $w_i=0$ for $1\le i\le m$, so all $a_i=0$. Since $B_0$ preserves $U,D$ and $a_0=p+z$, one has
$$
 \langle p,w_1\rangle=|p|^2,\qquad
 \langle z,w_1\rangle=\langle z,B_0 z\rangle\le(1-1/L)|z|^2 .
$$
At the $i$th boundary $|w_i|=H^i|p|$, the component $B_{i-1}a_{i-1}$ has norm at most $H^i |p|/2$. Indeed for $i=1$ the bound is $L\sqrt2 |p|$, and for $i>1$ it is $LH^{i-1}|p|$. By orthogonality $|a_i|^2\ge3|w_i|^2/4$, so
$$
 \langle w_i,w_{i+1}\rangle=\langle a_i,B_i a_i\rangle
 \le -3|w_i|^2/(4L).
$$
All the stated margins therefore hold strictly on the plane for nonzero vectors whenever the corresponding hypotheses hold. If there were no uniform $\epsilon$, one could normalize to unit vectors and pass to a sequence violating one fixed assertion with distances tending to zero. A converging subsequence of models and vectors gives a unit vector on the limit plane. The hypotheses of vanishing projected coordinates, cone membership and boundary equality are closed, and violation gives at least the reverse weak inequality or the prohibited vanishing at the limit. This contradicts the strict margins. Empty groups of constraints are omitted, including all $w_i$ constraints when $m=0$.

### Choices of scales and labels

Fix the ordered groups, $j,L$ and the rational $b$ as above. For each such compact family fix a uniform $\epsilon$ and a countable dense list of models, including their subspaces and operators. For each positive integer $R$ fix the partition and $\delta<\epsilon$ of Lemma 3 before selecting a model from this list. Thus each listed projector has one fixed label function. For the given trajectory take $R$ larger than its limiting position norm plus two and a listed model whose plane projector $P$ is within $\delta/4$ of the actual limit projector. From now on all subspaces and cone tests refer to this listed model.

By (10), every tangent vector $\xi$ to the scaled graph at $g=h(t)$ has $|(I-P)\xi|\le(\delta/2)|\xi|$ eventually. For $g_i=r_i h_i(x(t))$ the tuple and tangent vectors are multiplied by a block diagonal map $A_r$ with scalar blocks $\prod_{i<k}r_i^{-1}$ in entry $k$, including one in entry zero. Choose rational $0<\eta<1/2$ so that $|r_i-1|\le\eta$ for all $i$ implies $\|A_r-I\|\le\delta/8$. Then
$$
 |(I-P)A_r\xi|\le(5\delta/8)|\xi|\le\delta |A_r\xi|.
$$
Also $J_k/c_k=o(1)$ for $k\ge1$ by (9) and $c_k\ge(b/t)^k$. The position is unchanged and the other entries tend uniformly to zero. Thus both size tests and the tangent test in (12) hold on the entire ratio range eventually.

After substituting $g_i=r_i h_i(x)$ all label predicates are semialgebraic in $(x,r)$, hence are Boolean combinations of signs of finitely many polynomials in $r$ with polynomial coefficients in $x$. For each polynomial the coefficient vector is eventually zero or eventually nonzero by tameness. In the latter case divide by its positive norm. The resulting vectors converge by tameness to unit vectors, each defining a nonzero polynomial in $r$. The union of their zero sets has empty interior since their product is nonzero. Choose a closed box $\prod_i[l_i,u_i]$ with rational endpoints and positive side lengths inside $\prod_i(1-\eta,1+\eta)$ avoiding this union. Each limit polynomial has constant sign and positive minimum modulus there. Coefficient convergence is uniform convergence of the polynomials on this compact box, so eventually all tests are fixed on the whole box, including the identically zero tests. Hence one common label applies throughout it. Record the box and this label.

Fix rational interior points $\rho_i$ of the intervals and a rational $\gamma>0$ so small that $\rho_i\exp([-\gamma,\gamma])\subset[l_i,u_i]$ for all $i$. For a pair of trajectories with the same listed data and label on these boxes, work on any interval where
$$
 |\log h_i(x(t))-\log h_i(\bar x(t))|\le\gamma \quad(0\le i\le m). \tag{15}
$$
Use $g_i(t)=\rho_i h_i(x(t))$ from the first trajectory. The ratios on the second trajectory are $\rho_i h_i(x(t))/h_i(\bar x(t))\in[l_i,u_i]$. Thus both points qualify and have equal labels at these common scales. For
$$
 w(t)=\mathcal J_{g(t)}(x(t))-\mathcal J_{g(t)}(\bar x(t))
$$
condition (13) holds. Distinct trajectories give nonzero differences. Since $d_0=1$, $d_{i+1}/d_i=g_i$ and both unscaled entries differentiate to the next entries, the exact equations are
$$
 w_i'=g_i w_{i+1}-(d_i'/d_i)w_i,\qquad 0\le i\le m. \tag{16}
$$
On each single tail we can require $g_0\ge b/(2t)$ and $|d_i'/d_i|\le g_i/(4L)$ for $1\le i\le m$, since $d_i^{\prime}/d_i=\sum_{a=0}^{i-1}h_a^{\prime}/h_a$, each logarithmic derivative is $O(1/t)$ and $t g_i\to\infty$ for $i>0$.

Consequently the cone is forward invariant during (15) for pairs starting strictly inside it. In the cone
$$
 (|p|)'\ge (1-1/(4L))g_0|p|\ge b|p|/(4t).
$$
Indeed $p' = g_0\pi_U w_1$ and the first inner product bound applies by (13). On $|z|=|p|$ the derivative of $|z|$ is at most $(1-3/(4L))g_0|p|$, strictly below the lower bound for $(|p|)'$. On any boundary $|w_i|=H^i|p|$,
$$
 (|w_i|)'\le(-g_i/(2L)+|d_i'/d_i|)|w_i|\le-g_i|w_i|/(4L)<0
$$
by (16), whereas $H^i|p|$ increases. All differentiated norms at a contact are positive. At a first contact from the strict interior the derivative of an active left side minus its right side would be nonnegative. This proves invariance.

### Records and null fibres

Use as coordinates at an integer time $T$ the map
$$
 x\longmapsto (\pi_{E_i}J_i(x))_{i=0}^m. \tag{17}
$$
Its target $\bigoplus_{i=0}^m E_i$ has dimension $n$. At any point satisfying (12) take one qualifying $g$ and hold it fixed. If a direction $v$ is killed by the differential of (17), the vector $w=D_x\mathcal J_g(x)v$ satisfies $\pi_{E_i}w_i=0$ for every $0\le i\le m$, since each entry was divided by a fixed positive scalar. By (12) and $\delta<\epsilon$, the first assertion after (14) forces $w=0$, so $v=w_0=0$. Hence (17) is locally invertible. Cover its open regular domain by countably many open sets on each of which it is a diffeomorphism onto an open set.

In one such chart fix all coordinates of (17) except $\pi_U x$, a $j$-dimensional variable. For two distinct points of this fibre at time $T$ satisfying (15) and the common box and label conditions, use the common $g(T)$ above. The scaled difference $w(T)$ then has $\pi_D w_0=0$ and $\pi_{E_i}w_i=0$ for $1\le i\le m$, by equality of the corresponding unscaled coordinates. It is nonzero and satisfies (13), hence starts strictly inside (14). Its $p(T)$ is exactly the difference of the free coordinates.

Here are the remaining countable restrictions. Choose a positive integer $A$ so large that
$$
 (m+1)\log 3 < j b A/4 .
$$
Set $\Delta=\gamma/4$. Choose rational numbers $v_i$ so that eventually
$$
 |t h_i'/h_i-v_i|\le \Delta/A .
$$
Indeed choose the $v_i$ within $\Delta/(2A)$ of the finite limits, then take a sufficiently late tail. For the selected scale functions fix a finite $C^2$ cell decomposition as at the start of this section. Choose one cell and a positive integer $T$. For a position at time $T$ require existence for all $t\ge T$ and impose the following conditions at every such $t$.

* The position lies in the chosen cell with $|x|\le R$, all $h_i>0$ and $t h_0\ge b$.
* For every ratio in the closed box, (12) holds at $g_i=r_i h_i(x)$ with the specified label.
* With $g_i=\rho_i h_i(x)$ require $g_0\ge b/(2t)$ and $|\sum_{a=0}^{i-1} h_a'/h_a|\le g_i/(4L)$ for $1\le i\le m$.
* For all $i$ require $|t h_i'/h_i-v_i|\le\Delta/A$.

Finally fix the integers $\lfloor\log h_i(T)/\Delta\rfloor$ for all $i$. Derivatives in these conditions use the cell formula with $V$. Every trajectory in the theorem meets these conditions for some choices, by making $T$ large after the preceding choices. Only the finite index groups, integers, rationals, listed models, finite labels and cells enter the restrictions. The actual limiting frames, operators and logarithmic rates impose no further restrictions.

These sets at time $T$ are Borel. The domain of existence for all future times is a countable intersection of the open domains for positive integer durations. The initial integer conditions are Borel on the positive scales. Each pointwise failure set in $(t,x)$ is semialgebraic, including departure from the cell and the existence of a violating ratio in the box, by quantifier elimination. It is a countable union of closed sets, since polynomial sign conditions are finite unions of intersections of open and closed sets in Euclidean space. For any one closed set, the points whose trajectories hit it in $[T,T+k]$ form a relatively closed set in the domain of all future existence. Indeed for converging initial positions with limit in that domain, pass to a convergent subsequence of hitting times and use joint continuity of $(t,x)\mapsto(t,\Phi_{t-T}(x))$. Union over the closed sets and positive integers $k$ gives all failures.

Fix such a Borel set and a chart and fibre of (17). For $t_k=T\exp(kA)$, $0\le k\le M$, record for every $i$ the integer
$$
 \left\lfloor\frac{\log h_i(t_k)-v_i kA}{\Delta}\right\rfloor.
$$
For $0\le k<M$ and $t_k\le t\le t_{k+1}$ integration gives
$$
 |\log h_i(t)-\log h_i(t_k)-v_i\log(t/t_k)|
 \le(\Delta/A)\log(t/t_k)\le\Delta .
$$
Thus the numerator changes by at most $\Delta$ per step, and each floor stays fixed or changes by one in either direction. With the initial integers fixed there are at most $3^{(m+1)M}$ records. Equal records give log differences less than $\Delta$ at each sample. Between samples the common linear change cancels and the differences are at most $3\Delta<\gamma$. Hence (15) holds through $t_M$.

For distinct points of one record, integrating the cone estimate gives
$$
 |p(T)|\le |p(t_M)|\exp\left(-\frac b4\log(t_M/T)\right)
 \le 2R\exp(-bMA/4).
$$
This bounds the diameter in the free coordinates. Cover each nonempty record in the fibre by a ball of this radius centred at one of its points. The sum of the $j$th powers of the radii is bounded by
$$
 (2R)^j\exp\big(M((m+1)\log 3-jbA/4)\big)\longrightarrow0.
$$
Thus every fibre has zero outer measure. The chart image of the Borel set restricted to the chart is Borel by the continuous inverse. Fubini's theorem in (17) gives nullity there. Local smooth inversion, countable union over charts and data, and pullback by the time-$T$ maps on their open domains as in Section 2 prove Theorem 2. $\square$

## 7. The middle product and proof of Theorem 3

Return to the network notation of Sections 2 to 5. By Theorem 1 and Section 2 it suffices to treat nonstationary trajectories with bad positive semidefinite limit $q$ at depth $N\ge3$. Exclude the null sets in the countable rank covers of Section 5. We prove $\liminf t\lambda>0$ for every remaining such trajectory. Suppose otherwise and use the sequence of (7) and (8) throughout this section.

All residual matrices, their variations and the derivatives of $f_0,K,\Psi$ without argument are evaluated at the section point $\widetilde W$ of Section 5, with $u=0$, $b=s$, $y=y_*(s)$. The variations are in the independent residual layers before elimination. A value at $q$ uses the limit in the same chart. Each current layer differs from its value there by $O(s_0)$. The quantities $s_0,e,a,\lambda$ still refer to $W(t)$.

### Vanishing of the middle differential

If $dK(q)\ne0$, one slot $i$ has $L_i(q),R_i(q)$ both nonzero, so $\|L_i\|,\|R_i\|$ are bounded below by positive constants. Choose a full orthonormal basis of right singular vectors of $R_i$. For a positive singular value $\sigma$ with pair $R_i v=\sigma u$, take $B=w u^T$ where $w$ is a maximal unit right singular vector of $L_i$. Then $|B|=1$ and
$$
 K_i[B]=\sigma (L_i w)v^T,\qquad
 |K_i[B]A|=\sigma\|L_i\|\,|v^T A|.
$$
By (5), dividing by $\|L_i\|$ gives $\sigma|v^T A|\le C(\nu+\sqrt\nu\,\sigma)$, also true for $\sigma=0$. Let $A'$ be the orthogonal projection of $A$ onto the span of those basis vectors $v$ with $|v^T A|>2C\sqrt\nu$. On each retained direction the term $C\sqrt\nu\,\sigma$ is at most half the left side, so $\sigma|v^T A|\le2C\nu$. On each discarded direction $|v^T A|\le2C\sqrt\nu$. Summing squares gives
$$
 |A-A'|=O(\sqrt\nu),\qquad |R_i A'|=O(\nu).
$$
For each positive singular pair $L_i v=\sigma u$ use instead $B=v w^T$ with $w$ a maximal unit left singular vector of $R_i$. Then $K_i[B]=\sigma u w^T R_i$, so $\sigma|Ju|\le C(\nu+\sqrt\nu\,\sigma)$ by the other term of (5). Complete the left vectors by zero directions and project $J$ on the right onto the span of those with $|Ju|>2C\sqrt\nu$. This gives
$$
 |J-J'|=O(\sqrt\nu),\qquad |J'L_i|=O(\nu).
$$
No continuity of these singular vectors is needed.

Write $\tau(A,J)=\operatorname{tr}(ADJK)$ with $K$ fixed at the current point. Each endpoint partial of $\tfrac12|\Psi|^2$ is $O(|K|^2)$ because $\Psi$ and its endpoint differentials are $O(|K|)$. Hence the two partial gradients of $\tau$ at $(A,J)$ have size $O(a+|K|^2)$ by Section 5. Put $\Delta A=A'-A$, $\Delta J=J'-J$. In
$$
 \tau(A',J')-\tau(A,J)=
 \tau(\Delta A,J)+\tau(A,\Delta J)+\tau(\Delta A,\Delta J)
$$
the first two terms are $O((a+|K|^2)\sqrt\nu)=o(e)$ by $\sqrt\nu=o(s_0)$ and (2), (8). The last is $O(\nu|K|)=o(e)$ by (4), (7). But
$$
 \tau(A',J')=\operatorname{tr}(D(J'L_i)X_i(R_i A'))=O(\nu^2)=o(e),
$$
contradicting (8). This proves $dK(q)=0$.

### Two disjoint variations

Write $n_*=N-2$, $B_i=X_{i+1}:E_{i-1}\to E_i$ for $1\le i\le n_*$, where $E_i=\mathbb R^{b_{i+1}}$ for $0\le i\le n_*$. Set
$$
 T_i=B_i\cdots B_1,\qquad S_i=B_{n_*}\cdots B_{i+1},\qquad
 T_0=I,\quad S_{n_*}=I,\quad K=S_i T_i .
$$
Let $k$ be the first index with $T_k(q)=0$ and $l$ the last with $S_{l-1}(q)=0$. Both exist by $K(q)=0$. If $k\ge l$, then $T_{k-1}(q)\ne0$ by minimality of $k$, and $S_k(q)\ne0$ by maximality of $l$ or $S_{n_*}=I$. Some linear map in slot $k$ takes a nonzero vector of the former image outside the kernel of the latter, contradicting $dK(q)=0$. Hence $k<l$. This already excludes $n_*=1$.

Set $U_i=\operatorname{im}T_i(q)$. Choose complements $Z_i$ of $U_i$ in $E_i$ backwards, starting with $Z_{n_*}=E_{n_*}$, so that $B_i(q)Z_{i-1}\subset Z_i$. Indeed for any $v\in E_{i-1}$ the $U_i$ component of $B_i(q)v$ along $Z_i$ equals $B_i(q)u$ for some $u\in U_{i-1}$ because $B_i(q)U_{i-1}=U_i$. Thus $v-u$ lies in the inverse image of $Z_i$. This inverse image maps onto $E_{i-1}/U_{i-1}$, so lifts there of a quotient basis span a suitable $Z_{i-1}$.

Fix $F_i\subset E_0$ complementary to $\ker T_i(q)$. The maps
$$
 M_i:F_i\oplus Z_i\longrightarrow E_i,\qquad
 M_i(f,z)=T_i f+z
$$
are isomorphisms at the limit since $T_i(q)|_{F_i}$ maps bijectively onto $U_i$. They remain invertible nearby. Let $\Gamma_i:E_i\to E_0$ be the first component of $M_i^{-1}$ followed by inclusion, and put $P_i=T_i\Gamma_i$. Thus $P_i$ projects onto $T_i F_i$ along $Z_i$, even if the rank of $T_i$ changes. Both maps depend smoothly on the layers and are locally bounded. We have $P_0=I$ and $P_i=0$ for $i\ge k$ since then $F_i=0$. At the limit
$$
 P_i(q)B_i(q)=B_i(q)P_{i-1}(q)
$$
by the two inclusions for $U_{i-1},Z_{i-1}$.

Define a variation $\eta$ by $\eta_i=B_iP_{i-1}-P_iB_i$. It vanishes at the limit, so $|\eta|=O(s_0)$ by smoothness. It is supported in slots $1,\ldots,k$. In every differential the variation is held fixed at its current value. For each prefix, the product rule and cancellation give
$$
 dT_i[\eta]=\sum_{j=1}^i B_i\cdots B_{j+1}(B_jP_{j-1}-P_jB_j)T_{j-1}
 =T_i P_0-P_iT_i.
$$
In particular $dT_k[\eta]=T_k$ and $dK[\eta]=K$. For the component $\eta^{[i]}$ supported just in slot $i$,
$$
 \begin{aligned}
 dK[\eta^{[i]}]&=S_i\eta_iT_{i-1}\\
 &=S_{i-1}P_{i-1}T_{i-1}-S_iP_iT_i\\
 &=K(\Gamma_{i-1}T_{i-1}-\Gamma_i T_i).
 \end{aligned}
$$
This has norm $O(|K|)$ for each slot separately.

Apply the same construction to $\widehat B_j=B_{n_*+1-j}^T$ in the reversed spaces. Its product is $K^T$ and its prefix of length $j$ is $S_{n_*-j}^T$, first zero at the limit for $j=n_*-l+1$. Transposing the resulting variation back in reverse order gives $\delta$ supported in slots $l,\ldots,n_*$, with
$$
 |\delta|=O(s_0),\qquad dS_{l-1}[\delta]=S_{l-1},\qquad
 dK[\delta]=K,\qquad |dK[\delta^{[i]}]|=O(|K|).
$$
Indeed each of these differentials transposes to the corresponding prefix, product or single-slot differential of the reversed chain. In $K=S_{l-1}(B_{l-1}\cdots B_{k+1})T_k$, $\eta$ varies only $T_k$, $\delta$ varies only $S_{l-1}$, and the intervening product is the identity when $l=k+1$. Therefore
$$
 d^2K[\eta,\delta]=dS_{l-1}[\delta](B_{l-1}\cdots B_{k+1})dT_k[\eta]=K .
$$

### Contradiction

Use the positive semidefinite form $Q=D^2 f_0+\nu\,\mathrm{Id}$ at the same section point. For any one component $\alpha=\eta^{[i]}$ or $\delta^{[i]}$, affinity in that slot gives
$$
 Q[\alpha,\alpha]=|X_N dK[\alpha]X_1|^2+\nu|\alpha|^2
 =O(|K|^2+\nu s_0^2)=o(e)
$$
by (7), (8) and the individual bounds. By Cauchy-Schwarz for $Q$ each pairing of two such components is $o(e)$. Finite summation gives $Q[\eta,\delta]=o(e)$. The supports are disjoint, so the identity term in this pairing is zero. Since $d\Psi[\eta]=d\Psi[\delta]=d^2\Psi[\eta,\delta]=\Psi$, the raw Hessian formula gives
$$
 Q[\eta,\delta]=|\Psi|^2+\langle\Psi-T,\Psi\rangle
 =f_0+\tfrac32|\Psi|^2\sim e
$$
by Section 5 and (8). This contradiction proves $\liminf t\lambda>0$. Also $\lambda\to0$ by Section 5. Theorem 2 for the polynomial gradient $V=-\nabla L$ in active physical space gives nullity. Section 2 lifts it to the full weight space. This proves Theorem 3. $\square$

## 8. Proof of the corollary

**Proof.** Conjecture 41(a) asks for [6, Theorem 39(b)] at $N>2$, with no rank requirement on $YX^T$. Equations (2) and (5) of [6] give exactly $L$ and the physical Euclidean factor flow here. The assertion concerns global minimization over all tuples, including bottlenecks, with almost every initialization in the full weight space. Theorem 3 gives precisely this conclusion for every $X$ with $XX^T$ invertible and every $Y$.

For [7] write $\ell$ for the number of hidden layers and $N=\ell+1$. Its dimension and rank hypotheses are $m_0\ge d_x\ge d_y$, all hidden widths at least $d_y$, and $X,Y$ of full row ranks $d_x,d_y$. Write
$$
 X=U_X[S_X\ 0][V_X^1\ V_X^2]^T,\qquad
 \bar Y=YV_X^1=U_Y\Sigma_Y V_Y^T .
$$
Here $S_X$ is positive diagonal, $V_X^1$ has $d_x$ columns and the singular bases are orthogonal. Assumption 3 says $\bar Y\bar Y^T$ has distinct positive eigenvalues. In particular $\Sigma_Y=[S_Y\ 0]$ has full row rank. This last rank conclusion uses positivity, which need not follow from the separate row ranks of $X,Y$.

By [7, equations (2) to (4) and Definition 2.1], the state has
$$
 \bar W_1=W_1 U_X S_X V_Y,\qquad
 \bar W_N=U_Y^T W_N,\qquad \bar W_i=W_i\quad(1<i<N).
$$
The original loss equals $\tfrac12|YV_X^2|^2+\tfrac12|\bar W_N\cdots\bar W_1-\Sigma_Y|^2$. Differentiating in each factor gives [7, equation (6)],
$$
 \dot{\bar W}_i=(\bar W_N\cdots\bar W_{i+1})^T
 (\Sigma_Y-\bar W_N\cdots\bar W_1)(\bar W_{i-1}\cdots\bar W_1)^T .
$$
This uses the sum of Frobenius metrics on the barred weights. Pulled back to the original weights the first squared line element is $|dW_1 U_X S_X|^2$, generally different from $|dW_1|^2$. Indeed, if $A_X=U_X S_X V_Y$, then $A_X A_X^T=XX^T$ and the first metric pairs variations $B,C$ by $\langle B XX^T,C\rangle$. Thus the first original velocity under this flow is $-\nabla_{W_1}L\,(XX^T)^{-1}$. Theorem 3 with identity input $I_{d_x}$ and target $\Sigma_Y$ gives exactly the barred flow for $\ell\ge1$. Equivalently one can take whitened data $(X',Y')=(V_Y^T(V_X^1)^T,U_Y^TY)$, for which $X'(X')^T=I$ and $Y'(X')^T=\Sigma_Y$. The effective minimum is zero because every hidden width is at least $d_y$. Undoing the transformations gives product $U_Y\Sigma_Y V_Y^T S_X^{-1}U_X^T=YX^T(XX^T)^{-1}$ in original variables. The linear state transformation is invertible and preserves nullity in both directions. By Theorem 1 every barred trajectory converges to a critical point, so the union of the basins of the nonminimizing critical points is null.

For the almost-every-data formulation in [7, Section 1], at the stated dimensions the rank failures are polynomial null sets. For each full row rank $X$ the map $Y\mapsto YV_X^1$ is onto, and a zero determinant or repeated eigenvalue of $\bar Y\bar Y^T$ is detected by its determinant or characteristic discriminant, nonzero for a rectangular diagonal example with distinct positive entries. The Gram matrix equals $YX^T(XX^T)^{-1}XY^T$, so these tests are measurable jointly. Fubini's theorem gives the assertion for almost every data pair. $\square$

## References

[1] [Three-layer linear networks](../linear-networks-three-layers/PROOF.md).

[2] [Four-layer linear networks](../linear-networks-four-layers/PROOF.md).

[3] [Square linear networks of any depth](../linear-networks-any-depth/PROOF.md).

[4] [Square linear networks of every depth and width](../linear-networks-every-depth/PROOF.md).

[5] T. Do, A. Jentzen, B. Kuckuck. *Non-oscillation of gradient trajectories for definable potentials.* arXiv:2612.33902, 2026. Theorem 1.1, quoted in [4, Section 6].

[6] B. Bah, H. Rauhut, U. Terstiege, M. Westdickenberg. *Learning deep linear neural networks: Riemannian gradient flows and convergence to global minimizers.* Information and Inference 11, 2022. arXiv:1910.05505.

[7] Y. Chitour, Z. Liao, R. Couillet. *A geometric approach of gradient descent algorithms in linear neural networks.* arXiv:1811.03568.
