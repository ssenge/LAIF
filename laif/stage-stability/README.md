# Stability limit of large random communities whose species have life stages

22 Dec 2026

## Result

A community of $S$ species is linearized at an equilibrium. In the classical one-stage model with self-regulation $-1$ and random interactions of variance $K^2/S$, it is stable for complexity $K<1$ and unstable for $K>1$ [2]. In [1] each species has $L$ life stages with their own
interactions. For two stages, full competition between the stages of a species, and correlation $\rho$ of the interactions across stages, the limit $K<2/\sqrt{1+3\rho}$ was derived there for infinitely fast maturation and reproduction, and finite rates were treated numerically.

| Result | Statement | Status |
|---|---|---|
| Theorem 1 | The exact critical complexity $K_c$ for any number of stages, any stable life cycles with bounded rates (different for each species) and Gaussian interactions with any nondegenerate covariance across stages | Claim |
| Theorem 2 (i) | For equal correlation $\rho$ and competition $c$ between the stages, $K_c\le(1+(L-1)c)/\sqrt{1+(L^2-1)\rho}$ for every life cycle, and this is sharp. For $L=2$, $c=1$ it is the limit of [1] for equal maturation and reproduction rates tending to infinity, so no life cycle in this setting is more stable. Fast life cycles with unequal rates stay below the bound | Claim |
| Theorem 2 (ii) | For $\rho\ge0$ and nonnegative off-diagonal entries of the life cycle matrices, $K_c^{-2}$ is the largest eigenvalue of an explicit 2×2 matrix | Claim |
| Theorem 2 (iii) | The same for two stages with $0\le c\le1$ and every $\rho$ | Claim |
| Theorem 2 (iv) | Two stages, $c=1$, $\rho=0$, equal maturation and reproduction rate $\Delta$: $K_c=2/\sqrt{1+\Delta^{-2}}$. Slow life cycles can lower the limit: it is below the one-stage value 1 exactly for $\Delta<1/\sqrt3$ | Claim |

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

  For $\rho=0$ this is $K_c=g^{-1/2}$.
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

## Simulations

- `sim/logdet.py`: $\frac1n\log|\det(J-z)|$ of sampled matrices against $U_0$ from the Dyson formula, two and three stages, general covariance, 12 cases, difference below 0.02; $U_0>U^0$ exactly in the cases with $r(z)>1$.
- `sim/stages.py`: the matrix in (ii), the upper bound (i) and the maximum at 0 on 150 random life cycles with 2 to 5 stages; the approach to the bound for equal-rate cycles.
- `sim/threshold.py`: rightmost eigenvalue of sampled communities with $n=240$, negative at $0.8K_c$ and positive at $1.25K_c$ in 8 settings.

## Scope

The equilibrium with all species present is prescribed, as in [1], and stability is local. The rates of a species are fixed and do not depend on its random interactions; the rule used for the numerical results in [1] sets them from the row sums of the interactions and is not covered. The degenerate correlations $\rho=1$ and
$\rho=-1/(L^2-1)$ are covered only by part (a) of Theorem 1. Not formalized: all statements.

## References

1. G. Garmire, J. P. O'Dwyer. Heterogeneity among and competition between life stages together extend the stability boundary of complex ecological communities. arXiv:2610.23557.
2. R. M. May. Will a large complex system be stable? Nature 238, 413-414, 1972.
3. J. Alt, L. Erdős, T. Krüger, Y. Nemish. Location of the spectrum of Kronecker random matrices. Annales de l'Institut Henri Poincaré, Probabilités et Statistiques, 2019. doi:10.1214/18-aihp894, arXiv:1706.08343.
