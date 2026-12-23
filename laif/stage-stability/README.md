# Stability limit of large random communities whose species have life stages

22 Dec 2026

## Result

A community of $S$ species is linearized at an equilibrium. In the classical one-stage model with self-regulation $-1$ and random interactions of variance $K^2/S$, it is stable for complexity $K<1$ and unstable for $K>1$ [2]. In [1] each species has $L$ life stages with their own
interactions. For two stages, full competition between the stages of a species, and correlation $\rho$ of the interactions across stages, the limit $K<2/\sqrt{1+3\rho}$ was derived there for infinitely fast maturation and reproduction, and finite rates were treated numerically.

Earlier results on the random matrices: for a deterministic matrix plus a matrix with independent, identically distributed entries, a general formula for the eigenvalue density and its support is derived in [4], and eigenvalues outside the support are studied in [5]. For $\rho=0$ the matrix $J$ is of this form up to the zero diagonal blocks, so the formula $K_c=g^{-1/2}$ in
Theorem 2 (ii) and Theorem 2 (iv) are implied by [4]. Eigenvalues outside the limiting spectrum of polynomials in several independent matrices and deterministic matrices are studied in [6], independent entries with a variance profile and a diagonal deformation in [7], and a conjectural method for the spectral boundary of block matrices is given in [8]. The stability of
communities with several patches coupled by dispersal, a related block structure, is studied in [9, 10]. The contributions here are the limit for correlated interactions across stages with a proof of both directions, the sharp bound over all life cycles, the explicit 2×2 form, and rates that depend on the interactions, with the instability that this dependence can cause for four or more stages.

| Result | Statement | Status |
|---|---|---|
| Theorem 1 | The exact critical complexity $K_c$ for any number of stages, any stable life cycles with bounded rates (different for each species) and Gaussian interactions with any nondegenerate covariance across stages | Claim |
| Theorem 2 (i) | For equal correlation $\rho$ and competition $c$ between the stages, $K_c\le(1+(L-1)c)/\sqrt{1+(L^2-1)\rho}$ for every life cycle, and this is sharp. For $L=2$, $c=1$ it is the limit of [1] for equal maturation and reproduction rates tending to infinity, so no life cycle in this setting is more stable. Fast life cycles with unequal rates stay below the bound | Lean: the formula for $K_c$. Claim: that $K_c$ is the stability limit (Theorem 1) |
| Theorem 2 (ii) | For $\rho\ge0$ and nonnegative off-diagonal entries of the life cycle matrices, $K_c^{-2}$ is the largest eigenvalue of an explicit 2×2 matrix | Lean: the formula for $K_c$. Claim: that $K_c$ is the stability limit (Theorem 1) |
| Theorem 2 (iii) | The same for two stages with $0\le c\le1$ and every $\rho$ | Lean: the formula for $K_c$. Claim: that $K_c$ is the stability limit (Theorem 1) |
| Theorem 2 (iv) | Two stages, $c=1$, $\rho=0$, equal maturation and reproduction rate $\Delta$: $K_c=2/\sqrt{1+\Delta^{-2}}$. Slow life cycles can lower the limit: it is below the one-stage value 1 exactly for $\Delta<1/\sqrt3$. Implied by [4] | Lean: the formula for $K_c$. Claim: that $K_c$ is the stability limit (Theorem 1) |
| Theorem 3 | Two stages, equal correlation $\rho\in(-1/3,1)$, $0\le c\le1$, rates that are functions of the row sums of the interactions with at most linear growth and $\kappa$ bounded below, which includes the rule used in [1] for $\Delta>0$: the limit is given by the same 2×2 matrix with the law of the rates that the row sums induce. The dependence adds a term of rank 1, which never causes the instability first | Claim |
| Theorem 4 | Any number of stages, equal correlation, bounded rates that are functions of the row sums: stable if $r_K<1$, with the law of the rates that the row sums induce, and the term of rank 1 satisfies $h(z)\ne1$ for $\mathrm{Re}\,z\ge0$; unstable if $r_K>1$ or $h(z)=1$ for some $\mathrm{Re}\,z>0$. For $L\ge4$ and $\rho=0$ there are such rates and values of $K$ for which the community is unstable through the term of rank 1, while with rates from an independent copy of the row sums it is stable | Claim |

The rate $\Delta$ is measured in units of the self-regulation within a stage.

## Setting

$n=LS$ and $J=\mathrm{diag}(D_1,\dots,D_S)+X$. The $D_i$ are real $L\times L$ matrices with $|D_i|\le R$ and all eigenvalues in $\mathrm{Re}<-d$, for fixed $R,d>0$. $X_{ii}=0$, and for $i\ne j$ the $L\times L$ blocks $X_{ij}$ are independent centred real Gaussian with covariance
$(K^2/S)\Sigma_1$, where $\Sigma_1$ is a fixed positive definite $L^2\times L^2$ matrix. Write $\Sigma_1(P)=SK^{-2}\,\mathbb E[X_{ij}PX_{ij}^*]$, $\Sigma=K^2\Sigma_1$, $\Sigma^*$ for the trace adjoint, $G_i(z)=(z-D_i)^{-1}$ and

$$T_z(P)=\frac1S\sum_iG_i(z)\,\Sigma(P)\,G_i(z)^*,\qquad r(z)=\text{spectral radius of }T_z .$$

$r$ is proportional to $K^2$, continuous on $\mathrm{Re}\,z\ge-d/2$ uniformly in $S$, and tends to 0 at infinity. $\Sigma_1(P)\ge c_1\mathrm{tr}(P)I$ for $P\ge0$, so $T_z$ and $T_z^*$ have positive definite Perron eigenvectors, bounded above and below uniformly in $S$ for $z$ in a compact set.

## Theorem 1

Let $r_S=\max_{\mathrm{Re}z\ge0}r(z)$; the maximum is attained on the imaginary axis. Fix $\varepsilon>0$.

- (a) If $r_S\le1-\varepsilon$ for all $S$, there is $c>0$ such that, with probability tending to 1, all eigenvalues of $J$ have real part $<-c$.
- (b) If $r_S\ge1+\varepsilon$ for all $S$, there is $c>0$ such that, with probability tending to 1, some eigenvalue of $J$ has real part $>c$.

The critical complexity is therefore $K_c=K_c(S)=K/\sqrt{r_S}$, which depends on the life cycles $D_1,\dots,D_S$ and on $\Sigma_1$ but not on $K$. Part (a) also holds for positive semidefinite $\Sigma_1$, and for non-Gaussian entries $X_{ij}=\sum_\nu\beta_\nu y^\nu_{ij}$ with the same covariance, where the $y^\nu_{ij}$ are independent over $(\nu,i,j)$, centred, of variance
$1/S$, with $\mathbb E|\sqrt S\,y^\nu_{ij}|^p\le C_p$ for every $p$.

*Attained on the imaginary axis.* With $\Sigma_1(P)=\sum_\nu\beta_\nu P\beta_\nu^T$, $a_m(z)=\mathrm{tr}\,T_z^m(I)$ is a mean of sums of $|W(z)|_F^2$ with $W$ holomorphic, so $\log a_m$ is subharmonic. As $a_{2m}\le a_m^2$, $a_m^{1/m}$ decreases to $r(z)$ along $m=2^k$. So $r$ is subharmonic, and it tends to 0 at infinity.

### Proof of (a)

$J$ is a Kronecker random matrix in the sense of [3, Definition 2.1]: $L^2$ independent $S\times S$ matrices with independent entries, bounded structure matrices and bounded expectation. By Theorem 2.4 and Remark 2.5(iv) of [3] it is enough to show $\mathrm{Im}\,m_j^\zeta(i\eta)\le C\eta$ for small $\eta$, uniformly in $S$, $j$ and
in $\mathrm{Re}\,\zeta\ge-c$, $|\zeta|\le C$, where $m^\zeta$ solves the Hermitized Dyson equation of [3]; larger $|\zeta|$ are excluded by $|J|\le C$.

By continuity there are $c,\delta>0$ with $r(\zeta)\le1-\delta$ for $\mathrm{Re}\,\zeta\ge-c$. Put $A_i=D_i-\zeta$. At spectral parameter 0 the equation has the solution $m_i^0$ with zero diagonal blocks and off-diagonal blocks $A_i^{-*}$, $A_i^{-1}$, because the self-energy $\mathcal S$ sees only the diagonal blocks. The linearization
$1-m^0\mathcal S[\cdot]m^0$ is block triangular; its diagonal part consists of $1-T_\zeta$ and a map with the spectrum of its adjoint, up to the missing term $k=i$, which has size $O(1/S)$. Here $(1-T_\zeta)^{-1}$ is bounded uniformly, since $T_\zeta$ is a bounded operator on a space of fixed dimension $L^2$ with spectral radius at most $1-\delta$. So the inverse of the linearization is bounded uniformly, and the implicit function theorem gives an analytic solution near 0, uniformly in $S$. At $i\eta$ its
diagonal part is $i\eta\sum_k(m^0\mathcal S\,m^0)^k[(m^0)^2]+O(\eta^2)$, where the sum is at least $(m^0)^2\ge c'$, since the map is positive with spectral radius below 1. So the imaginary part is positive, by uniqueness [3, Lemma 2.2] this is the solution, and $\mathrm{Im}\,m(i\eta)\le C\eta$. ∎

### Proof of (b)

By continuity there are $c>0$ and points $z_S$ in a fixed compact set with $\mathrm{Re}\,z_S=2c$ and $r(z_S)\ge1+\varepsilon/2$. Let $\Omega_S$ be the event that $J$ has no eigenvalue in $\mathrm{Re}\,z>c$. Put

$$h_S(z)=\frac1n\log|\det(J-z)|,\qquad U^0_S(z)=\frac1n\sum_i\log|\det(D_i-z)|.$$

**Step 1, regularized limit.** Fix $z$ and $\eta>0$, $A_i=D_i-z$. Let $u_i,v_i>0$ solve, with averages $\bar u,\bar v$ over $i$,

$$P=\eta+\Sigma(\bar v),\quad Q=\eta+\Sigma^*(\bar u),\quad u_i=(P+A_iQ^{-1}A_i^*)^{-1},\quad v_i=(Q+A_i^*P^{-1}A_i)^{-1},$$

$$2L\,U_{\eta,S}(z)=\frac1S\sum_i\log\det\begin{pmatrix}P&A_i\\-A_i^*&Q\end{pmatrix}-\mathrm{tr}\big(\bar u\,\Sigma(\bar v)\big).$$

This is the Dyson equation at $i\eta$ of $J-z$ with independent diagonal blocks $X_{ii}$ of the same law added, and $u_i,v_i$ are the imaginary parts of the diagonal blocks of its solution, which exists and is unique by [3, Lemma 2.2]. The right side is stationary in $\bar u,\bar v$, and the system is nondegenerate: its linearization in $(\bar u,-\bar v)$ is $1-N$ with a positive map $N$ and $N(\bar u,\bar v)=(\bar u,\bar v)-\eta\cdot(\text{positive definite})$, so $N$ has spectral radius below 1. Hence

$$\partial_\eta(2LU_{\eta,S})=\mathrm{tr}\,\bar u+\mathrm{tr}\,\bar v,\qquad\partial_{K^2}(2LU_{\eta,S})=\mathrm{tr}\big(\bar u\,\Sigma_1(\bar v)\big)\ge0,\qquad \mathrm{tr}\,\bar u=\mathrm{tr}\,\bar v .$$

The added blocks have norm $o(1)$ with probability tending to 1, so they change $\frac1{2n}\log\det((J-z)(J-z)^*+\eta^2)$ by $o(1)$ for fixed $\eta$. For the enlarged matrix the global law [3, Theorem 2.7], applied to $\frac12\log(x^2+\eta^2)$ cut off outside the bounded spectrum, gives the
limit $\int\frac12\log(x^2+\eta^2)\rho_S(dx)$ with the self-consistent density $\rho_S$. Its $\eta$-derivative is that of $U_{\eta,S}$, and both are $\log\eta+o(1)$ for $\eta\to\infty$. So $\frac1{2n}\log\det((J-z)(J-z)^*+\eta^2)-U_{\eta,S}(z)\to0$ in probability, also for points $z$ that vary with $S$ in a compact set.
$U_{\eta,S}$ decreases as $\eta\downarrow0$; let $U_{0,S}$ be the limit. From $u_i\le P^{-1}$ and $P\ge c_1K^2\mathrm{tr}(\bar v)I$ and $\mathrm{tr}\,\bar u=\mathrm{tr}\,\bar v$, which follows from $\mathrm{tr}(Pu_i)=\mathrm{tr}(Qv_i)$, one gets $\mathrm{tr}\,\bar v\le\sqrt{L/c_1}/K$, so $0\le U_{\eta,S}-U_{0,S}\le C\eta$.

**Step 2, comparison with $U^0_S$.** The identity $v_i=A_i^{-1}(P-Pu_iP)A_i^{-*}$ holds.

- *If $r(z)<1$, then $U_{0,S}(z)=U^0_S(z)$.* The identity gives $\bar v\le T_z(\bar v)+C\eta$, so $\bar v\le C'\eta$ since $(1-T_z)^{-1}$ is a positive map. So the $K^2$-derivative is $O(\eta^2)$, also for all smaller $K$, and at $K=0$, $\eta\to0$ the value is $U^0_S$.
- *If $r(z)\ge1+\varepsilon/2$, then $U_{0,S}(z)\ge U^0_S(z)+c_2$ with $c_2>0$ independent of $S$.* Integrate the derivative in $K'^2$ from 0 to $K^2$; $r$ is proportional to $K'^2$. The final interval, on which $r\ge1+\varepsilon/4$ for the complexity $K'$, has length at least $K^2(\varepsilon/4)/(1+\varepsilon/2)$. There $\mathrm{tr}\,\bar v\ge c_3>0$ for small $\eta$: otherwise $P,Q\to0$ along a sequence, $P^{1/2}u_iP^{1/2}\le C|P||Q|\to0$, so $\bar v\ge(1-o(1))T_z(\bar v)$, and pairing with
  the positive definite Perron eigenvector $W$ of $T_z^*$ gives $\mathrm{tr}(W\bar v)\ge(1-o(1))(1+\varepsilon/4)\mathrm{tr}(W\bar v)$, which is impossible for $\bar v>0$. So the $K^2$-derivative is at least $c_1(\mathrm{tr}\,\bar v)^2\ge c_1c_3^2$ on this interval, and it is nonnegative elsewhere.

**Step 3, small singular values.** For $z$ in a compact set, possibly depending on $S$, $h_S(z)-U_{0,S}(z)\to0$ in probability. By step 1 it is enough that $\frac1n\sum_k\log(1+\eta^2/s_k^2)\to0$ for $S\to\infty$ and then $\eta\to0$, with $s_1\ge\dots\ge s_n$ the singular values of $J-z$. Given all other rows, row $(i,a)$ is a fixed vector plus a
real Gaussian vector on the coordinates of the species $j\ne i$ with covariance at least $(c/S)I$.

- Its distance to a subspace of codimension $k\ge k_0$ spanned by other rows is at least $c\sqrt{k/S}$ except with probability $2e^{-ck}$, by Gaussian concentration, since at least $k-L$ dimensions of the projection act on the free coordinates. The inverse second moment identity for the first $n-\lceil k/2\rceil$ rows and interlacing give
  $s_{n-k}\ge ck/n$ for all $k\ge\log^2n$, with probability tending to 1.
- Let $\nu$ be a unit vector orthogonal to all rows except $(i,a)$. For $k\ne i$, $X_{ki}\nu_i=-((J-z)_{k,-i}\,\nu_{-i})$. The stacked blocks $(X_{ki})_{k\ne i}$ have smallest singular value at least $c$ with probability $1-e^{-cS}$ and $|J-z|\le C$, so $|\nu_{-i}|\ge c'$. The real or the imaginary part of $\nu_{-i}$ has at least half of
  this mass, so the distance of row $(i,a)$ to the span of the others is below $t$ with probability at most $Ct\sqrt S+e^{-cS}$. As $s_n$ is at least $n^{-1/2}$ times the smallest of these distances, a union over the rows with $t=n^{-7/2}$ gives $s_n\ge n^{-4}$ with probability tending to 1.

The terms with $k\ge\log^2n$ contribute at most $\int_0^1\log(1+C\eta^2/x^2)dx=O(\eta)$ and the others $O(\log^3n/n)$.

**Step 4, contradiction.** Realize all $J$ on one probability space. Suppose $P(\Omega_S)$ does not tend to 0. Pass to a subsequence with $P(\Omega_S\cap\{|J|\le C\})\ge p>0$, $z_S\to z^*$, and $U^0_S\to U^0$ locally uniformly in $H=\{\mathrm{Re}\,z>c\}$; $U^0$ is harmonic there because all $D_i$ are stable. By steps 2 and 3 and a further subsequence, almost surely
$h_S(z)\to U^0(z)$ for all $z$ in a countable dense subset of $H\cap\{|z|>C'\}$, where $r<1$, and $\liminf(h_S(z_S)-U^0_S(z_S))\ge c_2$. With positive probability $\Omega_S\cap\{|J|\le C\}$ occurs for infinitely many $S$; take such a realization and these $S$. Then the $h_S$ are harmonic in $H$ and locally bounded above, and they converge at some
points, so by Harnack's inequality a subsequence converges locally uniformly in $H$ to a harmonic function. It equals $U^0$ for $|z|>C'$, hence in all of $H$. So $h_S(z_S)-U^0_S(z_S)\to0$, a contradiction. ∎

## Theorem 2

Let the entries of each block have variance $K^2/S$ and pairwise correlation $\rho\in(-1/(L^2-1),1)$, and let $D_i\mathbf 1=-q\mathbf 1$ with $q=1+(L-1)c$, $c\ge0$. For $c=1$ and rates fixed in advance this is the interaction model of [1]: all equilibrium abundances are scaled to 1, self-regulation is $-1$ within a stage and $-c$ between the stages of a species.

- (i) $K_c\le q/\sqrt{1+(L^2-1)\rho}$ for all life cycles. The bound is sharp: for the cycle through the stages in order at equal rates $k$, $D_i=-(1-c)I-c\mathbf 1\mathbf 1^T+k(\Pi-I)$ with the cyclic shift $\Pi$, $K_c$ tends to it as $k\to\infty$.
- (ii) If $\rho\ge0$ and the off-diagonal entries of all $D_i$ are nonnegative, the maximum of $r$ is at $z=0$ and $K_c^{-2}$ is the largest eigenvalue of

$$\begin{pmatrix}(1-\rho)g&(1-\rho)L/q^2\\ \rho w&\rho L^2/q^2\end{pmatrix},\qquad g=\frac1S\sum_i|D_i^{-1}|_F^2,\quad w=\frac1S\sum_i|\mathbf 1^TD_i^{-1}|^2 .$$

  For $\rho=0$ this is $K_c=g^{-1/2}$, as implied by [4].
- (iii) Let $L=2$, $D_i=\begin{pmatrix}-1-\varphi_i&\varphi_i-c\\ \gamma_i-c&-1-\gamma_i\end{pmatrix}$ with reproduction rate $\varphi_i>0$, maturation rate $\gamma_i>0$ and $0\le c\le1$. For every $\rho$ the maximum of $r$ is at $z=0$, and $K_c^{-2}$ is the largest eigenvalue of the matrix in (ii) with $g=(1+m)/q^2+\overline{\kappa^{-2}}$,
  $w=2(1+m)/q^2$, where $\kappa_i=\varphi_i+\gamma_i+1-c$, $m$ is the mean of $((\varphi_i-\gamma_i)/\kappa_i)^2$ and the bar is the mean over the species.
- (iv) For $L=2$, $c=1$, $\rho=0$, $\varphi_i=\gamma_i=\Delta$: $K_c=2/\sqrt{1+\Delta^{-2}}$.

*Proof.* $\Sigma_1(P)=(1-\rho)\mathrm{tr}(P)I+\rho(\mathbf 1^TP\mathbf 1)\mathbf 1\mathbf 1^T$ and $G_i(z)\mathbf 1=\mathbf 1/(z+q)$.

(i) $I\ge\mathbf 1\mathbf 1^T/L$ gives $\Sigma_1(\mathbf 1\mathbf 1^T)=(1-\rho)L\,I+\rho L^2\mathbf 1\mathbf 1^T\ge(1+(L^2-1)\rho)\mathbf 1\mathbf 1^T$. So $T_0(\mathbf 1\mathbf 1^T)\ge K^2(1+(L^2-1)\rho)q^{-2}\,\mathbf 1\mathbf 1^T$ and $r(0)\ge K^2(1+(L^2-1)\rho)/q^2$. For the cycle, $D_i$ is normal with eigenvalue $-q$ on $\mathbf 1$ and
$-(1-c)-k(1-\omega)$ on the rest, $\omega\ne1$ an $L$-th root of unity. So $G_i(z)\to\mathbf 1\mathbf 1^T/(L(z+q))$ uniformly on $\mathrm{Re}\,z\ge0$ as $k\to\infty$, and with this limit $r(z)=K^2(1+(L^2-1)\rho)/|z+q|^2$.

(ii) $|G_i(z)|\le\int_0^\infty e^{-t\,\mathrm{Re}z}e^{tD_i}dt\le G_i(0)$ entrywise, and $\Sigma_1$ has nonnegative coefficients for $\rho\ge0$, so the matrix of $T_z$ is dominated entrywise by that of $T_0$. The range of $\Sigma_1$ is spanned by $I$ and $\mathbf 1\mathbf 1^T$, and $\mathrm{tr}(GG^T)=|G|_F^2$, $\mathbf 1^TGG^T\mathbf 1=|\mathbf 1^TG|^2$,
$\mathrm{tr}(G\mathbf 1\mathbf 1^TG^T)=L/q^2$, $\mathbf 1^TG\mathbf 1\mathbf 1^TG^T\mathbf 1=L^2/q^2$ for $G=G_i(0)$.

(iii) In the basis $(1,1)/\sqrt2$, $(1,-1)/\sqrt2$, $D_i$ is upper triangular with diagonal $-q,-\kappa_i$ and off-diagonal entry $y_i$ with $|y_i|=|\varphi_i-\gamma_i|$. $\Sigma_1(P)$ is diagonal and depends only on the diagonal of $P$, through the matrix $E=\begin{pmatrix}1+3\rho&1-\rho\\1-\rho&1-\rho\end{pmatrix}$. So $r(z)$ is $K^2$ times
the spectral radius of

$$E\cdot\frac1S\sum_i\begin{pmatrix}|z+q|^{-2}&|y_i|^2|z+q|^{-2}|z+\kappa_i|^{-2}\\0&|z+\kappa_i|^{-2}\end{pmatrix},$$

a product of nonnegative matrices whose entries are largest at $z=0$. Evaluating at 0 gives $g$ and $w$. (iv) Insert $m=0$, $\kappa=2\Delta$, $q=2$: $K_c^{-2}=\tfrac14+\tfrac1{4\Delta^2}$. ∎

## Theorem 3: rates that depend on the interactions

Let $L=2$, equal correlation $\rho\in(-1/3,1)$, $0\le c\le1$, $q=1+c$. Let $\xi_i=\sum_{j\ne i}X_{ij}\mathbf 1\in\mathbb R^2$ be the row sums of species $i$, and let its rates be functions of them, $\varphi_i=\varphi(\xi_i)$, $\gamma_i=\gamma(\xi_i)$, with $\varphi,\gamma\ge0$ measurable, $\varphi+\gamma\le C(1+|\xi|)$ and
$\kappa=\varphi+\gamma+1-c\ge\kappa_0>0$. The matrices $D_i$ are those of Theorem 2 (iii). The rule used for the numerical results in [1] is $c=1$, $\varphi=\max(0,q-\xi^1)+\Delta$, $\gamma=\max(0,q-\xi^2)+\Delta$, and satisfies this for $\Delta>0$.

Let $\xi=(s+d,s-d)$ with independent centred Gaussian $s,d$, $\mathrm{Var}\,s=K^2(1+3\rho)$, $\mathrm{Var}\,d=K^2(1-\rho)$, put $m=\mathbb E[((\varphi-\gamma)/\kappa)^2]$, $a=\mathbb E[\kappa^{-2}]$, and let $r_K$ be the largest eigenvalue of

$$K^2\begin{pmatrix}1+3\rho&1-\rho\\1-\rho&1-\rho\end{pmatrix}\begin{pmatrix}1/q^2&m/q^2\\0&a\end{pmatrix}.$$

If $r_K<1$, there is $c'>0$ such that, with probability tending to 1, all eigenvalues of $J$ have real part $<-c'$. If $r_K>1$, there is $c'>0$ such that, with probability tending to 1, some eigenvalue has real part $>c'$.

So the stability limit is the one for rates independent of the interactions, with the law that the row sums give them. Here $m$ and $a$ depend on $K$, and $K_c$ is where $r_K$ crosses 1; in all computed cases $r_K$ increases with $K$. For the rule of [1] and $\rho=0$:

| $\Delta$ | 0.01 | 0.1 | 0.5 | 1 | 3 | $\infty$ |
|---|---|---|---|---|---|---|
| $K_c$ | 0.71 | 1.12 | 1.55 | 1.72 | 1.89 | 2 |

For small $\Delta$ the limit is below the one-stage value 1. The rare species with both row sums above $q$ then carry much of $a$ (at $\Delta=0.05$, $\rho=0$ near $K_c$: 0.5 % of the species, 65 % of $a$), so $S$ must be large compared with the inverse of their fraction before the limit applies.

### Proof

**1. Decomposition.** $\mathbb E[X_{ij}\mid X_{ij}\mathbf 1=\zeta]=\zeta\mathbf 1^T/2$. Let $Y$ be a copy of $X$ independent of the $\xi_i$ and $\eta_i=\sum_jY_{ij}\mathbf 1$. Then $Y_{ij}+(\xi_i-\eta_i)\mathbf 1^T/(2(S-1))$, $i\ne j$, together with the $\xi_i$, has the law of $X$ together with its row sums. So $J=J_0+E+\delta$, where $J_0=\mathrm{diag}(D(\xi_i))+Y$ with $Y$
independent of all $D(\xi_i)$, $E=(\xi-\eta)\mathbf 1^T/(2(S-1))$ has rank 1, and $\delta$ is block diagonal of norm $O(\sqrt{\log S}/S)$.

**2. The matrix $J_0$.** With $e=(1,1)$, $f=(1,-1)$: $G(z)e=e/(z+q)$ and $G(z)f=f/(z+\kappa)+(\gamma-\varphi)e/((z+q)(z+\kappa))$. Since $|\gamma-\varphi|\le\kappa$, $|G_i(z)|\le C/(1+|z|)$ uniformly in $i$, $S$ and $\mathrm{Re}\,z\ge-c'$ for small $c'$, although the $D_i$ are unbounded. $z-J_0$ is invertible if and only if $Z-1$ is, with

$$Z=\begin{pmatrix}0&G(z)\\Y&0\end{pmatrix},$$

a Kronecker random matrix with bounded expectation, conditionally on the $\xi_i$. Its covariance map at the point 1 has the nonzero spectrum of $T_z$. The proof of Theorem 1(a), with $A_i=\begin{pmatrix}-1&G_i\\0&-1\end{pmatrix}$ and the pseudospectral form of the cited theorem [3, Lemma 6.1], bounds $(Z-1)^{-1}$. With a finite net in $z$, $|G(z)-G(z')|\le C|z-z'|$ and
$|G(z)Y|<\frac12$ for $|z|$ large, one gets: if $r_K<1$, then with probability tending to 1, $|(z-J_0)^{-1}|\le C$ for all $\mathrm{Re}\,z\ge-c'$. Averages over the species converge to expectations by the law of large numbers, and $r(z)\le r(0)=r_K$ on $\mathrm{Re}\,z\ge0$ as in Theorem 2 (iii).

**3. The term of rank 1.** Let $r_K<1$. Up to the effect of $\delta$, which tends to 0, $\det(z-J)=\det(z-J_0)(1-\sigma(z))$ with $\sigma(z)=\frac1{2(S-1)}\mathbf 1^T(z-J_0)^{-1}(\xi-\eta)$.

- For $u,v\in\{\mathbf 1,\xi\}/\sqrt S$, which are independent of $Y$, $u^T(z-J_0)^{-1}v-u^TG(z)v\to0$ in probability, locally uniformly in $\mathrm{Re}\,z\ge-c'$: for large $\mathrm{Re}\,z$ by the series $\sum_ku^T(GY)^kGv$, in which each term with $k\ge1$ has second moment $O(1/S)$ and the tail is at most $C2^{-k}$, and in the whole region by the bound of
  part 2 and Vitali's theorem along almost surely convergent subsequences.
- Since $\eta=Y\mathbf 1$ and $D\mathbf 1=-q\mathbf 1$, $\frac1{2S}\mathbf 1^T(z-J_0)^{-1}\eta=(z+q)\frac1{2S}\mathbf 1^T(z-J_0)^{-1}\mathbf 1-1\to0$.
- So $\sigma(z)\to h(z)=\frac12\mathbb E[\mathbf 1^TG(z)\xi]=\frac1{z+q}\mathbb E\big[\frac{d(\gamma-\varphi)}{z+\kappa}\big]$, uniformly in $\mathrm{Re}\,z\ge-c'$, as both sides are $O(1/|z|)$.
- For $\mathrm{Re}\,z\ge0$, by the Cauchy-Schwarz inequality, $|h(z)|^2\le\mathrm{Var}(d)\,m/q^2=K^2(1-\rho)m/q^2$. This is at most the $(2,2)$ entry $K^2(1-\rho)(m/q^2+a)$ of the nonnegative matrix that defines $r_K$, and a diagonal entry of a nonnegative matrix is at most its spectral radius. So $|h(z)|^2<r_K<1$.

By continuity $1-\sigma(z)\ne0$ on $\mathrm{Re}\,z\ge-c''$ with probability tending to 1, which proves the first claim.

**4. Instability.** Let $r_K>1$, and choose $c$, $z^*$ with $\mathrm{Re}\,z^*>c>0$ and $r(z^*)>1$. Put $M(z)=1-G(z)X'=G(z)(z-J)$ with $X'=J-\mathrm{diag}(D_i)$, and $\ell_S(z)=\frac1n\log|\det M(z)|$. Here $|M(z)|\le C$ with probability tending to 1.

*Lower bound at $z^*$.* For $R>0$ let $D_i^R=D_i$ if $|\xi_i|\le R$ and $D_i^R=-qI$ otherwise, and $M^R=1-G^R(z^*)Y$. For large $R$, steps 1 to 3 of the proof of Theorem 1(b) apply to $\mathrm{diag}(D_i^R)+Y$ and give $\frac1n\log|\det M^R|\ge c_2-o(1)$, where $c_2>0$ does not depend on $R$: step 2 uses only $|G_i^R(z^*)|\le C$ and, in the pairing, a nonzero positive semidefinite eigenvector $W$ of $T_{z^*}^*$, for which $\mathrm{tr}(W\bar v)>0$ since $\bar v>0$. So the
regularized quantity $\frac1{2n}\log\det(M^RM^{R*}+\eta^2)$ is at least $c_2-o(1)$. Passing to $M$ changes a matrix of rank at most $C\delta_Rn+1$, where $\delta_R\to0$ is the fraction of species with $|\xi_i|>R$, plus a term of vanishing norm, so $\frac1{2n}\log\det(MM^*+\eta^2)\ge c_2-C\delta_R\log(1/\eta)-o(1)$ for small $\eta$. By the estimate of small singular values below,
$\ell_S(z^*)$ is smaller than this by at most $C\eta+o(1)$. Choosing first $\eta$ small and then $R$ large gives $\ell_S(z^*)\ge c_2/2$ with probability tending to 1.

*Small singular values of $M=M(z^*)$.* Condition on all $\xi_i$. Then $D_i$ is fixed, and row $(i,a)$ of $J$, given the other rows, is Gaussian on the coordinates of the species $j\ne i$ with covariance at least $(c/S)(I-w'w'^T)$, where $w'$ is the constant unit vector on these coordinates.

- Let $t_1\ge\dots\ge t_n$ be the singular values of $M$. For $k\ge\log^2n$ let $M_*$ and $(z-J)_*$ consist of the rows of about $(n-k/2)/2$ species. As $(z-J)_*^+G_*^{-1}$ is a right inverse of $M_*$, $\sum_jt_j(M_*)^{-2}\le\sum_i|z-D_i|^2(\mathrm{dist}_{i1}^{-2}+\mathrm{dist}_{i2}^{-2})$, with $\mathrm{dist}_{ia}$ the distance of row $(i,a)$ of $z-J$ to the span of the
  other rows of $(z-J)_*$. As in Theorem 1(b), $\mathrm{dist}_{ia}\ge c\sqrt{k/S}$ except with probability $2e^{-ck}$, and $\sum_i|z-D_i|^2\le CS$ by the law of large numbers. So the sum is at most $Cn^2/k$, and interlacing gives $t_{n-k}\ge ck/n$ for all $k\ge\log^2n$.
- Let $\nu$ be a unit vector orthogonal to all rows of $z-J$ except $(i,a)$, and write $\nu_{-i}=\alpha w'+\beta$ with $\beta\perp w'$. Let $V=(X_{ji})_{j\ne i}$, and let $u_0$ have the blocks $(\xi_j-(q+z)\mathbf 1)/\sqrt{2(S-1)}$, $j\ne i$. The rows of the other species give $\alpha u_0+Vb=-(J-z)_{-i,-i}\,\beta$ with $b=\nu_i-\alpha\mathbf 1/\sqrt{2(S-1)}$. Given the
  $\xi_j$, $|u_0|$ is bounded above and below, and the part of $V$ orthogonal to $u_0$ has smallest singular value at least $c$ except with probability $e^{-cS}$. So the left side has norm at least $c(|\alpha|+|b|)$, while $|J-z|\le C\sqrt{\log S}$. As $|\nu|=1$, $|\beta|\ge c/\sqrt{\log S}$. So the distance of row $(i,a)$ to the span of the others is below $t$ with
  probability at most $Ct\sqrt{S\log S}+e^{-cS}$, so as before the smallest singular value of $z-J$ is at least $n^{-4}$ and $t_n\ge n^{-4}/\max_i|z-D_i|\ge n^{-5}$, with probability tending to 1.

Hence $\frac1n\sum_k\log(1+\eta^2/t_k^2)\le C\eta+o(1)$.

*Conclusion.* For $|z|>C'$, $|G(z)X'|<\frac12$, and with $M^R(z)=1-G^R(z)Y$, steps 1 to 3 of Theorem 1(b) give $\frac1n\log|\det M^R(z)|\to0$, since $r<1$ there. The singular values of $M$ and $M^R$ lie in $[\frac12,\frac32]$ and the two differ by a matrix of rank at most $C\delta_Rn+1$ plus a small norm, so $\limsup|\ell_S(z)|\le C\,\mathbb P(|\xi|>R)$. Letting $R\to\infty$ gives $\ell_S(z)\to0$. On the event that $J$ has no eigenvalue in $\mathrm{Re}\,z>c$, $\ell_S$ is harmonic there and locally bounded above. If the probability of this event did not tend to 0, the argument of step 4 of Theorem 1(b) would give a realization and a subsequence with
$\ell_S\to0$ locally uniformly in $\mathrm{Re}\,z>c$, in contradiction to $\ell_S(z^*)\ge c_2/2$. ∎

## Theorem 4: more than two stages

Let $L\ge2$, equal correlation $\rho\in(-1/(L^2-1),1)$, $c\ge0$, $q=1+(L-1)c$, and let $D_i=\mathcal D(\xi_i)$ with the row sums $\xi_i=\sum_{j\ne i}X_{ij}\mathbf 1\in\mathbb R^L$ and a bounded measurable function $\mathcal D$ with $\mathcal D(\xi)\mathbf 1=-q\mathbf 1$ and all eigenvalues of $\mathcal D(\xi)$ in $\mathrm{Re}<-d$, $d>0$.
Let $\xi$ be centred Gaussian with covariance $K^2(L(1-\rho)I+L^2\rho\mathbf 1\mathbf 1^T)$, $G(z)=(z-\mathcal D(\xi))^{-1}$, and

$$T_z(P)=\mathbb E[G(z)\Sigma(P)G(z)^*],\qquad r_K=\max_{\mathrm{Re}z\ge0}\text{spectral radius of }T_z,\qquad h(z)=\frac1L\,\mathbb E[\mathbf 1^TG(z)\xi].$$

- (a) If $r_K<1$ and $h(z)\ne1$ for all $\mathrm{Re}\,z\ge0$, there is $c'>0$ such that, with probability tending to 1, all eigenvalues of $J$ have real part $<-c'$.
- (b) If $r_K>1$, or if $r_K<1$ and $h(z_0)=1$ for some $\mathrm{Re}\,z_0>0$, there is $c'>0$ such that, with probability tending to 1, some eigenvalue has real part $>c'$. In the second case the community with rates $\mathcal D(\xi_i')$, where $\xi'$ is an independent copy of $\xi$, is stable.
- (c) Let $\rho=0$ and $\mathcal D(\xi)=-(1-c)I-c\mathbf 1\mathbf 1^T+RA(\xi)$, where $A(\xi)$ is the matrix of the cycle through the stages in order: row $a$ is $\tau_a(e_{a-1}-e_a)^T$, with $\tau_a=1$ if $\xi^a$ is the largest entry of $\xi$ and $\tau_a=M$ otherwise. Let $e_L$ be the expected maximum of $L$ independent standard Gaussians. In the limit $R\to\infty$ and then $M\to\infty$, the condition $r_K<1$ becomes
  $K<q/\sqrt L$, and $h(z_0)=1$ has a solution with $\mathrm{Re}\,z_0>0$ for $K>q/(\sqrt L\,e_L)$ and none for $K<q/(\sqrt L\,e_L)$. Since $e_L>1$ for $L\ge4$ ($e_4\approx1.029$, $e_5\approx1.163$, $e_8\approx1.424$), for $L\ge4$, $M$ large and $R$ large depending on $M$, there is a range of $K$ in which the community is unstable, while the community with rates from an independent copy of the row sums is stable.

By Theorem 3 the second case of (b) does not occur for $L=2$, $0\le c\le1$ and nonnegative rates.

**Meaning of the rates in (c).** Take Lotka-Volterra growth and, for each species, $\dot N_a=N_ag_a(N)+\tau_{a-1}N_{a-1}-\tau_aN_a$. Row $a$ of the linearization is the equation for the relative deviation of stage $a$ from its equilibrium abundance $N_a$. If the flux through the cycle is balanced, $\tau_aN_a$ is the same for all stages, $\tau_a$ is the rate at which individuals leave stage $a$, and $N_a$ is proportional to the time spent there.
In this reading $X$, the self-regulation $-1$ and the competition $-c$ act on relative deviations, and the per capita growth or loss rate of stage $a$ apart from self-regulation, competition and interactions is $q-\xi^a$, of either sign. The cycle in (c) then describes species whose individuals stay longest in the stage that gains most from the other species. If all stages have the same equilibrium abundance instead, as in [1], $\tau_a$ is the rate of the transition into stage $a$, and the growth or loss terms take the values that the equilibrium requires.

### Proof

*(a).* As in Theorem 3, $\mathbb E[X_{ij}\mid X_{ij}\mathbf 1=\zeta]=\zeta\mathbf 1^T/L$, so $J=J_0+E+\delta$ with $J_0=\mathrm{diag}(\mathcal D(\xi_i))+Y$, $Y$ independent of the $\xi_i$, $E=(\xi-\eta)\mathbf 1^T/(L(S-1))$, $\eta=Y\mathbf 1$ and $|\delta|\to0$. Given the $\xi_i$, $J_0$ is a matrix as in Theorem 1 with bounded $D_i$, and the averages over the species converge to expectations. So $|(z-J_0)^{-1}|\le C$ on $\mathrm{Re}\,z\ge-c'$
with probability tending to 1, by the pseudospectral form [3, Lemma 6.1] of the theorem used for Theorem 1. As in part 3 of the proof of Theorem 3, $\det(z-J)=\det(z-J_0)(1-\sigma(z))$ up to the effect of $\delta$. The part of $\sigma$ with $\eta$ vanishes in the limit, since $\mathbf 1^T(z-J_0)^{-1}Y\mathbf 1=(z+q)\mathbf 1^T(z-J_0)^{-1}\mathbf 1-LS$, and $\sigma\to h$ uniformly on $\mathrm{Re}\,z\ge-c'$. There $h$ is analytic and
$h(z)=O(1/|z|)$, so $|1-h|$ is bounded below on $\mathrm{Re}\,z\ge-c''$ for some $c''>0$.

*(b).* Let $r_K>1$. Part 4 of the proof of Theorem 3 needs one point $z_*$ with spectral radius above 1 and applies with these changes. The unit vector $w'$ has entries $(L(S-1))^{-1/2}$, the blocks of $u_0$ are $(\xi_j-(q+z)\mathbf 1)/\sqrt{L(S-1)}$, $V$ has $L$ columns and $b=\nu_i-\alpha\mathbf 1/\sqrt{L(S-1)}$. Row $(i,a)$ of $X$, given $\xi_i$ and all other rows, has covariance at least $(c_0/S)(I-ww^T)$ with a unit vector $w$, and the $L$ rows of a species cost at most $L$ further dimensions in the count of small singular values. Since $\mathcal D$ is bounded, no truncation is needed.

Let $r_K<1$ and $h(z_0)=1$. Since $h\to0$ at infinity, $h$ is not constant and $z_0$ is an isolated zero of $1-h$. By the uniform convergence $\sigma\to h$ and Rouché's theorem on a small circle around $z_0$, $1-\sigma$ has a zero inside with probability tending to 1; it is an eigenvalue of $J$. For rates $\mathcal D(\xi_i')$, Theorem 1 (a) applies given the rates.

*(c).* $A\mathbf 1=0$ and $\pi^TA=0$ with $\pi_a$ proportional to $1/\tau_a$, so $\pi_a=M/(M+L-1)$ at the largest entry of $\xi$ and $1/(M+L-1)$ elsewhere. With respect to $\mathrm{span}\,\mathbf 1\oplus\ker\pi^T$ the matrix $\mathcal D$ is block upper triangular, since $\mathbf 1\mathbf 1^T$ maps into $\mathrm{span}\,\mathbf 1$. Its diagonal blocks are $-q$ and $-(1-c)+RA_2$, where $A_2$ is the restriction of $A$ to $\ker\pi^T$, whose eigenvalues have
negative real part. $A$ takes $L$ values, so $\sup_{\mathrm{Re}z\ge0}|(z+1-c-RA_2)^{-1}|\le C/R$ for large $R$, the assumptions hold for large $R$, and $G(z)\to\mathbf 1\pi^T/(z+q)$ uniformly on $\mathrm{Re}\,z\ge0$ as $R\to\infty$. Hence $r_K\to K^2L\,\mathbb E|\pi|^2/q^2$ and $h(z)\to\mathbb E[\pi\cdot\xi]/(z+q)$, where $\mathbb E[\pi\cdot\xi]=K\sqrt L\,e_L(M-1)/(M+L-1)$. For $M\to\infty$, $\mathbb E|\pi|^2\to1$ and
$\mathbb E[\pi\cdot\xi]\to K\sqrt L\,e_L$. ∎

### Which cycles

In the limit of infinitely fast cycles with weights $\pi(\xi)$ and $\rho=0$, the term of rank 1 comes first if $\mathbb E[\pi\cdot Z]>(\mathbb E|\pi|^2)^{1/2}$ with $\xi=K\sqrt L\,Z$, and not if the inequality is reversed. The largest ratio of the two sides over all functions $\pi$ with values in the simplex, computed numerically, is 0.58, 0.91, 1.15, 1.35, 1.82 for $L=2,3,4,5,8$.

For the rule of [1] carried over to the cycle, with rate $\max(0,q-\xi^a)+\Delta$ in row $a$ and $c=1$, $|h|\le0.72$ on the imaginary axis at the threshold $r_K=1$ in all 24 computed cases with $L=2,3,5,8$. These rates are unbounded and for $L>2$ outside the assumptions of the theorems.

Simulated example (`sim/outlier.py`): $c=1$, $\rho=0$, rate $R\,e^{-tZ_a}$ in row $a$ with $Z=\xi/(K\sqrt L)$ cut off at $\pm3$, and $K$ between the threshold of the term of rank 1 and the threshold $r_K=1$. Means of the rightmost real part with standard errors:

| $L$, $R$, $t$ | thresholds (rank 1; $r_K=1$) | $K$ | limit | $S$ | rates from own row sums | rates from an independent copy |
|---|---|---|---|---|---|---|
| 5, 60, 1 | 3.34; 3.83 | 3.58 | 0.33 | 120 | −0.04 ± 0.12 | −0.59 ± 0.07 |
| | | | | 300 | 0.24 ± 0.14 | −0.41 ± 0.05 |
| | | | | 600 | 0.32 ± 0.12 | −0.42 ± 0.05 |
| 8, 60, 0.8 | 4.3; 6.0 | 5.08 | 1.2 | 75 | 0.45 ± 0.45 | −1.78 ± 0.19 |
| | | | | 150 | 0.88 ± 0.37 | −1.42 ± 0.12 |

## Lean

`lean/StageStability/`, Lean 4 with Mathlib, only the standard axioms (`lean/axioms.txt`):

- `Basic.lean`: the map $T_z$ for $K=1$ and equal correlation $\rho$ (`transfer`) and `critInvSq`, the supremum of its spectral radius over $\mathrm{Re}\,z\ge0$. This is $K_c^{-2}$ by the definition of $K_c$ after Theorem 1. Also the life cycle matrices of Theorem 2.
- `Main.lean`: Theorem 2. `critInvSq_ge` (the bound (i) for every stable life cycle, any number of species and stages), `critInvSq_cycle_tendsto` (its sharpness, for cycles with $L\ge2$ stages), `critInvSq_eq` (ii), `critInvSq_twoStage` (iii), `critInvSq_equal` and `slow_cycles_destabilize` (iv, with the threshold $\Delta<1/\sqrt3$).
- `twoStage_nonvacuous`: a community of two species with unequal rates that satisfies the hypotheses of (i), (ii) and (iii), with a nonzero value of `critInvSq`.

The theorems have no unproved premises. They are about the spectral radius of $T_z$; the random matrix $J$ does not appear in them.

## Simulations

- `sim/logdet.py`: $\frac1n\log|\det(J-z)|$ of sampled matrices against $U_0$ from the Dyson formula, two and three stages, general covariance, 12 cases, difference below 0.02; $U_0>U^0$ exactly in the cases with $r(z)>1$.
- `sim/stages.py`: the matrix in (ii), the upper bound (i) and the maximum at 0 on 150 random life cycles with 2 to 5 stages; the approach to the bound for equal-rate cycles.
- `sim/threshold.py`: rightmost eigenvalue of sampled communities with $n=240$, negative at $0.8K_c$ and positive at $1.25K_c$ in 8 settings.
- `sim/rule.py`: $K_c$ of Theorem 3 for 50 parameter sets of the rule in [1], also with $c=0.3$; $|h(0)|\le0.65$ at $K_c$ in all of them. Sampled communities with $S=120$: rightmost real part negative at $0.85K_c$ and positive at $1.2K_c$ in 6 settings with $\Delta\ge0.5$.
- `sim/small_rates.py`: $\Delta=0.05$, $\rho=0$. At $1.2K_c$ the mean rightmost real part is $-0.07$ for $S=120$ and $0.11$ for $S=1000$.
- `sim/outlier.py`: the example after Theorem 4.
- `sim/adaptive.py`: the largest ratios for infinitely fast cycles in Theorem 4.
- `sim/lstages.py`: the rule of [1] carried over to cycles with 2, 3, 5 and 8 stages, threshold $r_K=1$ and the largest $|h|$ on the imaginary axis.

## Scope

The equilibrium with all species present is prescribed, as in [1], and stability is local. Theorems 1 and 2 are for rates that do not depend on the random interactions, Theorem 3 for two stages with equal correlation, $0\le c\le1$ and rates given by the row sums, Theorem 4 for any number of stages with equal correlation and bounded rates given by the row sums. All interactions are present (connectance 1), and $\Delta=0$ in the rule of [1] is not covered. All statements are limits for $S\to\infty$; for small rates they need large $S$, see Theorem 3. The degenerate correlations $\rho=1$ and
$\rho=-1/(L^2-1)$ are covered only by part (a) of Theorem 1. Not formalized: Theorem 1, which connects $K_c$ with the eigenvalues of the random matrix, and Theorems 3 and 4.

## References

1. G. Garmire, J. P. O'Dwyer. Heterogeneity among and competition between life stages together extend the stability boundary of complex ecological communities. arXiv:2610.23557.
2. R. M. May. Will a large complex system be stable? Nature 238, 413-414, 1972.
3. J. Alt, L. Erdős, T. Krüger, Y. Nemish. Location of the spectrum of Kronecker random matrices. Annales de l'Institut Henri Poincaré, Probabilités et Statistiques, 2019. doi:10.1214/18-aihp894, arXiv:1706.08343.
4. Y. Ahmadian, F. Fumarola, K. D. Miller. Properties of networks with partially structured and partially random connectivity. Physical Review E, 2015. doi:10.1103/physreve.91.012820.
5. C. Bordenave, M. Capitaine. Outlier eigenvalues for deformed i.i.d. random matrices. Communications on Pure and Applied Mathematics, 2016. doi:10.1002/cpa.21629.
6. S. T. Belinschi, C. Bordenave, M. Capitaine, G. Cébron. Outlier eigenvalues for non-Hermitian polynomials in independent i.i.d. matrices and deterministic matrices. Electronic Journal of Probability, 2021. doi:10.1214/21-ejp666.
7. J. Alt, T. Krüger. Spectrum occupies pseudospectrum for random matrices with diagonal deformation and variance profile. arXiv:2404.17573.
8. P. Bousseyroux. R-transforms for non-Hermitian block random matrices: a spherical integral approach. arXiv:2609.31730.
9. D. Gravel, F. Massol, M. A. Leibold. Stability and complexity in model meta-ecosystems. Nature Communications, 2016. doi:10.1038/ncomms12457.
10. J. W. Baron, T. Galla. Dispersal-induced instability in complex ecosystems. Nature Communications, 2020. doi:10.1038/s41467-020-19824-4.
