# Law and local stability of the uninvadable equilibrium for K < √2: proof

## Statement

$\dot x_i=x_i\big(1-x_i+K(Gx)_i\big)$, $i\le S$, $G$ with independent $N(0,1/S)$ entries, $0<K<\sqrt2$. An equilibrium $x\ge0$ is *uninvadable* if $1-x_i+K(Gx)_i\le0$ whenever $x_i=0$. This is equivalent to $x=(1+KGx)_+$.

The iteration used in the proof is $x^0=\mathbf 1$, $u^{s+1}=\mathbf 1+KGx^s$, $x^{s+1}=(u^{s+1})_+$, with $A_t=\{i:u^t_i>0\}$ and $D_t=\mathrm{diag}(1\{u^t_i>0\})$.

**Theorem.** For each fixed $K\in(0,\sqrt2)$ there is $r=r(K)>0$ such that, with probability tending to 1 as $S\to\infty$, there is an equilibrium $x^*$ with these properties.

1. (Existence and law) $x^*$ is uninvadable. The empirical distribution of its entries converges in probability, weakly and with second moments, to the law of $(1+\sqrt{v^*}N)_+$, where $v^*$ is the unique positive solution of $v=K^2\mathbb E(1+\sqrt vN)_+^2$. The fraction of surviving species tends to $\varphi^*=\Phi(1/\sqrt{v^*})$, and $K^2\varphi^*<1$.
2. (Local uniqueness) $x^*$ is the only uninvadable equilibrium $y$ with $\|y-x^*\|\le r\sqrt S$.
3. (Local stability) Absent species have negative growth rates at $x^*$, and all eigenvalues of the linearization at $x^*$ have negative real part.

## Proof of the theorem

Whp, $\|G\|\le3$. Let $\Psi(u)=u-\mathbf 1-KG\,u_+$. If $\Psi(u)=0$, then $x=u_+$ satisfies $x=(1+KGx)_+$; conversely $u=\mathbf 1+KGx$.

**Step 1, the iteration settles.** Let $\delta_t^2=\mathbb E(KZ_{t+1}-KZ_t)^2$. By Lemma 3 below, $\|u^{t+1}-u^t\|^2/S\to\delta_t^2$ in probability for fixed $t$. Claim: $\delta_t\to0$. Let $q_t=K^2\mathbb EZ_tZ_{t+1}$, so $\delta_t^2=v_t+v_{t+1}-2q_t$ and $q_{t+1}=K^2M(v_t,v_{t+1},q_t)$, where $M(v,v',q)=\mathbb E(1+g)_+(1+g')_+$ for centred Gaussian $(g,g')$ with variances $v,v'$ and covariance $q$.
$M$ is continuous, $M(v^*,v^*,v^*)=F(v^*)$, and $\partial_qM(v^*,v^*,q)=\mathbb P(1+g>0,1+g'>0)\in[0,\varphi^*]$. Note $q_t\ge0$, since $Z_t$ and $Z_{t+1}$ have covariance $\mathbb Ex_{t-1}x_t\ge0$, and $q_t\le\sqrt{v_tv_{t+1}}\le v^*$. So $0\le v^*-q_{t+1}\le K^2\varphi^*(v^*-q_t)+\epsilon_t$, with $\epsilon_t\to0$ by uniform continuity of $M$ and $v_t\to v^*$. As $K^2\varphi^*<1$, $q_t\to v^*$ and $\delta_t\to0$.

**Step 2, $\Psi$ expands near $u^t$.** For $u,w\in\mathbb R^S$, $u_+-w_+=D(u-w)$ with a diagonal $D$ with entries in $[0,1]$, so $\Psi(u)-\Psi(w)=(I-KGD)(u-w)$. Let $u,w$ be in the ball $B_t=\{\|\cdot-u^t\|\le r_0\sqrt S\}$ and $a>0$. If $|u^t_i|>a$, $|u_i-u^t_i|\le a$ and $|w_i-u^t_i|\le a$, then $D_{ii}=1\{u^t_i>0\}$ (choose this value also if $u_i=w_i$). So $D$ differs from $D_t$ in at most
$\#\{i:|u^t_i|\le a\}+2r_0^2S/a^2$ entries. By Lemma 3 the first number is at most $S(2a/(K\sqrt{2\pi})+\text{o}(1))$, since the limit law $N(1,v_t)$ has $v_t\ge K^2$. Choose $a$, then $r_0$, depending on $K$ only, such that whp the sum is at most $\eta S$ for each fixed $t$.
By Corollary B below, for $t\ge t_0$, whp $s_{\min}(I-KDG)\ge c$ for all these $D$ at once. Since $(I-KGD)^{-1}=I+KG(I-KDG)^{-1}D$, its norm is at most $1+3K/c=:1/c'$. Hence $\|\Psi(u)-\Psi(w)\|\ge c'\|u-w\|$ on $B_t$.

**Step 3, the solution.** $\Psi$ is continuous and injective on $B_t$, so by invariance of domain it maps the interior onto an open set. Together with the expansion this gives that $\Psi(B_t)$ contains the open ball of radius $c'r_0\sqrt S$ around $\Psi(u^t)$: on a segment from $\Psi(u^t)$ to a point $y$ of that ball, the set of points with a preimage in the interior is open, and it is closed, since preimages stay within distance $\|y-\Psi(u^t)\|/c'<r_0\sqrt S$ of $u^t$.
Now $\Psi(u^t)=u^t-u^{t+1}$ has norm at most $2\delta_t\sqrt S$ whp if $\delta_t>0$. (If $\delta_t=0$, $Z_{t+1}=Z_t$ almost surely, which Lemma 3(a) excludes.) For $t$ with $2\delta_t<c'r_0/4$ there is exactly one zero $u^*$ in $B_t$, and
$$\|u^*-u^t\|\le2\delta_t\sqrt S/c'\le r_0\sqrt S/4 .\tag{1}$$
Fix $t=t_1(K)\ge t_0$ such that this holds for all $t\ge t_1$ and such that $\sum_{s\ge t_1}\delta_s$ is at most $r_0/8$ (the sum is finite, see below), and put $x^*=u^*_+$.

*Law.* For every larger fixed $t$, the zero in $B_t$ is the same point whp: by (1) for both indices and $\|u^t-u^{t_1}\|\le\sum_{t_1\le s<t}\|u^{s+1}-u^s\|$, once $\sum_{s\ge t_1}\delta_s$ is small. This sum is finite if $\delta_s$ decays geometrically, which Step 1 gives: near $v^*$, $v^*-v_t$ decays geometrically by $K^2F'(v^*)=K^2\varphi^*<1$, $\epsilon_t=O(v^*-v_t)$ by the next paragraph, and $\delta_t^2\le2(v^*-q_t)$. (Choose $t_1\ge t_0$ accordingly.)

*The error term.* Write $q=\varrho\sqrt{vv'}$ and $M(v,v',q)=\mathbb E(1+\sqrt v\,N)_+(1+\sqrt{v'}N')_+$ with standard Gaussians $N,N'$ of correlation $\varrho$. For fixed $\varrho$ this is Lipschitz in $(\sqrt v,\sqrt{v'})$ on $[K,\sqrt{v^*}]^2$, with a constant that does not depend on $\varrho$. With $\varrho_t=q_t/\sqrt{v_tv_{t+1}}$ and $\tilde q=\varrho_tv^*$, therefore, $M(v_t,v_{t+1},q_t)=M(v^*,v^*,\tilde q)+O(v^*-v_t)$ and $|\tilde q-q_t|=O(v^*-v_t)$.
Since $0\le\partial_qM(v^*,v^*,\cdot)\le\varphi^*$, $v^*-q_{t+1}\le K^2\varphi^*(v^*-q_t)+O(v^*-v_t)$.
So for each fixed large $t$, whp $\|x^*-x^t\|\le2\delta_t\sqrt S/c'$. The rows of $u^t$ have limit law $N(1,v_t)$. Let $S\to\infty$ and then $t\to\infty$: the empirical law of $u^*$ converges to $N(1,v^*)$, weakly and with second moments. This law has no atom at 0, which gives the fraction $\varphi^*$.

*Local uniqueness.* If $y$ is an uninvadable equilibrium with $\|y-x^*\|\le r\sqrt S$, then $u=\mathbf 1+KGy$ is a zero of $\Psi$ with $\|u-u^*\|\le3Kr\sqrt S$. For $3Kr\le r_0/2$, $u\in B_t$ by (1), so $u=u^*$ and $y=x^*$.

**Step 4, strictness.** Almost surely no uninvadable equilibrium has $u_i=0$. Let $I$ be the support of $x$, $i\notin I$. Then $x_I=(I-KG_{II})^{-1}\mathbf 1$ (the matrix is almost surely invertible for all $I$), a nonzero function of $G_{II}$ if $I\ne\emptyset$, and $u_i=1+KG_{iI}x_I$ has a continuous distribution given $G_{II}$. If $I=\emptyset$, $u=\mathbf 1$, which is not a zero. There are finitely many pairs $(I,i)$. So absent species have $u_i<0$, which is their growth rate at $x^*$.

**Step 5, stability.** Let $A'$ be the support of $x^*$. The linearization at $x^*$ is block triangular, with the diagonal entries $u^*_i<0$ for $i\notin A'$ and the block $B=\mathrm{diag}(x^*)(-I+KG_{A'A'})$. If $Bw=zw$ with $w\ne0$ and $\mathrm{Re}\,z\ge0$, then $(I+z\,\mathrm{diag}(x^*)^{-1}-KG_{A'A'})w=0$. This contradicts Corollary C below with reference profile $x=(u^t_i)_{i\in A_t}$ once
$|A'\triangle A_t|+\#\{i\in A'\cap A_t:|\log(x^*_i/x_i)|>\delta\}\le\eta S$.
If $|u^t_i|>a$ and $|u^*_i-u^t_i|\le a\delta/2$, then $i$ is not counted, because $\delta\le1/2$ and $|\log(1+h)|\le2|h|$ for $|h|\le1/4$. The number of other indices is at most $S(2a/(K\sqrt{2\pi})+\text{o}(1))+4\|u^*-u^t\|^2/(a\delta)^2$, and by the bound $2\delta_t\sqrt S/c'$ it is at most $\eta S$ whp for small $a$ and then a large fixed $t$. ∎

## Invertibility along the iteration

Constants "depending on $K$" are independent of $t$ and $S$. Norms of vectors are Euclidean, $\|\cdot\|$ of a matrix is the operator norm, $\|\cdot\|_F$ the Frobenius norm. "Whp" means with probability tending to 1 as $S\to\infty$ with $t$ and $K$ fixed.

### 0. Statements

Put $F(v)=\mathbb E(1+\sqrt v\,N)_+^2$ with $N\sim N(0,1)$, $v_1=K^2$, $v_{s+1}=K^2F(v_s)$, $\varphi_s=\Phi(1/\sqrt{v_s})$.

For $t\ge1$ let $A_t=\{i:u^t_i>0\}$. For $x\in(0,\infty)^{A_t}$, $\delta,\eta\in(0,1)$ let $\mathcal D=\mathcal D(t,x,\delta,\eta)$ be the set of **complex** diagonal matrices $D'$ for which there are $z\in\mathbb C$, $\mathrm{Re}\,z\ge0$, and $J\subset[S]$, $|J|\le\eta S$, with

* $|D'_i|\le1$ for all $i$, and $D'_i=0$ for $i\notin A_t\cup J$,
* $|D'_i-(1+z/x_i)^{-1}|\le\delta$ for $i\in A_t\setminus J$.

**Theorem A.** Let $0<K<\sqrt2$. There are $t_0,c,\delta,\eta>0$ depending only on $K$ such that for every fixed $t\ge t_0$ and every choice of a random $x\in(0,\infty)^{A_t}$ that is a measurable function of $(Gx^0,\dots,Gx^{t-1})$,
$$\lim_{S\to\infty}\mathbb P\Big(s_{\min}(I-KD'G)\ge c\ \text{ for all } D'\in\mathcal D(t,x,\delta,\eta)\Big)=1 .$$

**Corollary A**. For each fixed $t\ge t_0$, whp $s_{\min}(I-KD_tG)\ge c$. *Proof.* Take $z=0$, $J=\emptyset$, $D'=D_t$.

**Corollary B**. For each fixed $t\ge t_0$, whp $s_{\min}(I-KDG)\ge c$ for all diagonal $D$ with entries in $[0,1]$ that differ from $D_t$ in at most $\eta S$ entries. *Proof.* Take $z=0$. Every diagonal $D$ with entries in $[0,1]$ that differs from $D_t$ in at most $\eta S$ entries is in $\mathcal D$.

**Corollary C**. With $t\ge t_0$ and $x$ as in Theorem A, whp the following holds simultaneously for all $z$ with $\mathrm{Re}\,z\ge0$, all $A'\subset[S]$ and all $x'\in(0,\infty)^{A'}$ such that $|A'\triangle A_t|+\#\{i\in A'\cap A_t:|\log(x'_i/x_i)|>\delta\}\le\eta S$:
$$s_{\min}\big(I+z\,\mathrm{diag}(x')^{-1}-K\,G_{A'A'}\big)\ge c .$$
In particular this holds for $A'=A_t$, $x'=(u^t_i)_{i\in A_t}$ and all $z$ at once, and for every deterministic $x$.

*Proof of Corollary C from Theorem A.* Let $\Lambda=z\,\mathrm{diag}(x')^{-1}$ and $E=(I+\Lambda)^{-1}$. As $\mathrm{Re}(1+\Lambda_{ii})\ge1$, we have $|E_i|\le1$ and $\|(I+\Lambda)w\|\ge\|w\|$. Since $I+\Lambda-KG_{A'A'}=(I+\Lambda)(I-KEG_{A'A'})$, it suffices to bound $s_{\min}(I-KEG_{A'A'})$ below. Let $D'_i=E_i$ on $A'$ and $D'_i=0$ elsewhere. For $y$ supported on $A'$, $(I-KD'G)y$ is supported on $A'$ and equals $(I-KEG_{A'A'})y$ there. So $s_{\min}(I-KEG_{A'A'})\ge s_{\min}(I-KD'G)$. Let $J$ be the exceptional set, $|J|\le\eta S$. For $i\in A_t\setminus J$ put $\lambda=z/e^{\ell}$; the derivative of $(1+ze^{-\ell})^{-1}$ in $\ell$ is $\lambda/(1+\lambda)^2$, and $|1+\lambda|^2\ge1+|\lambda|^2\ge2|\lambda|$ for $\mathrm{Re}\lambda\ge0$, so its modulus is at most $1/2$. Hence $|E_i-(1+z/x_i)^{-1}|\le\delta/2$, and $D'\in\mathcal D$. $\square$

### 1. Quoted facts

* **(Q1) Gaussian concentration**. If $f:\mathbb R^{m}\to\mathbb R$ is $L$-Lipschitz and $\gamma$ is standard Gaussian, then $\mathbb P(f(\gamma)\ge\mathbb Ef(\gamma)+s)\le e^{-s^2/(2L^2)}$, and $\mathrm{Var}f(\gamma)\le L^2$ (Poincaré). For a function of an $S\times S$ matrix with $N(0,1/S)$ entries that is $L$-Lipschitz in $\|\cdot\|_F$, this gives $e^{-Ss^2/(2L^2)}$ and $L^2/S$.
* **(Q2) Norm of a Gaussian matrix** (see [8] in the [README](README.md)). If $\tilde G$ is $S\times S$ with independent $N(0,1/S)$ entries, $\mathbb E\|\tilde G\|\le2$. With (Q1), $\mathbb P(\|\tilde G\|>2+r)\le e^{-Sr^2/2}$.
* **(Q3) Norms of powers** (see [9, 10] in the [README](README.md)). Let $H_N$ be $N\times N$ with entries $N^{-1/2}w_{ij}$, where the $w_{ij}$ are independent, identically distributed, with mean 0, variance 1 and finite fourth moment. For each fixed $k\ge1$, $\limsup_N\|H_N^k\|\le k+1$ almost surely. Used only for Gaussian entries and only as: $\mathbb P(\|H_N^k\|>k+1+\epsilon)\to0$ for each $\epsilon>0$.
State evolution and Gaussian conditioning are proved below rather than quoted.

### 2. The scalar recursion

**Lemma 2.** Let $0<K<\sqrt2$. The equation $v=K^2F(v)$ has exactly one solution $v^*>0$, $v_s\uparrow v^*$, $\varphi_s\downarrow\varphi^*:=\Phi(1/\sqrt{v^*})$, and $K^2\varphi^*<1$.

*Proof.* For $v>0$, $F(v)=(1+v)\Phi(1/\sqrt v)+\sqrt v\,\phi(1/\sqrt v)$ with $\phi=\Phi'$, by direct integration. Differentiate, with $m=v^{-1/2}$, $m'=-\tfrac12v^{-3/2}$ and $\phi'(m)=-m\phi(m)$:
$$F'(v)=\Phi(m)+(1+v)\phi(m)m'+\tfrac12v^{-1/2}\phi(m)-\sqrt v\,m\,\phi(m)m'
=\Phi(m)+\phi(m)\big[-\tfrac12v^{-3/2}-\tfrac12v^{-1/2}+\tfrac12v^{-1/2}+\tfrac12v^{-3/2}\big]=\Phi(1/\sqrt v).$$
So $F$ is increasing, $F'$ is strictly decreasing from $1$ to $\tfrac12$, $F$ is strictly concave, and $F(0+)=1$. Let $g(v)=K^2F(v)-v$. It is concave, $g(0+)=K^2>0$, and $g'(v)\to K^2/2-1<0$, so $g\to-\infty$ and $g$ has a zero $v^*$. By concavity $g>0$ on $(0,v^*)$, and $g'(v^*)\le(g(v^*)-g(0+))/v^*=-K^2/v^*<0$. So the zero is unique and $K^2\varphi^*-1=g'(v^*)<0$. Since $g(0+)>0$, $v_1=K^2=K^2F(0+)<K^2F(v^*)=v^*$. As $K^2F$ is increasing and $g>0$ below $v^*$, $v_s$ increases and stays below $v^*$; its limit is a fixed point, thus $v^*$. $\square$

**Constants, part 1.** Let $\kappa=(1+K^2\varphi^*)/2<1$ and let $t_0$ be the first $t$ with $K^2\varphi_t\le\kappa$. Then $K^2\varphi_t\le\kappa$ for all $t\ge t_0$. ($t_0=1$ is possible for small $K$.) Let
$$\theta_1=\frac{1+\sqrt\kappa}2<1,\qquad \psi=\min\Big(1,\frac{1+\kappa}{2K^2}\Big),\qquad K^2\psi\le\kappa_1:=\frac{1+\kappa}2<1 .$$

### 3. State evolution with nondegenerate Gram matrices

Let $z^{s+1}=Gx^s$, so $u^{s+1}=1+Kz^{s+1}$. Define a centred Gaussian sequence $(Z_s)_{s\ge1}$ and $x_0=1$, $x_s=(1+KZ_s)_+$, recursively by $\mathbb EZ_{r+1}Z_{s+1}=\mathbb Ex_rx_s$. The recursion is consistent: the law of $(Z_1,\dots,Z_s)$ determines the Gram matrix of $x_0,\dots,x_s$ in $L^2$, which is positive semidefinite, and its leading block is the covariance of $(Z_1,\dots,Z_s)$. Let $\Sigma^{(t)}$ be the covariance matrix of $(Z_1,\dots,Z_t)$. Here $K^2\mathrm{Var}Z_1=K^2=v_1$ and $K^2\mathrm{Var}Z_{s+1}=K^2\mathbb Ex_s^2=K^2F(K^2\mathrm{Var}Z_s)$, so $K^2\mathrm{Var}Z_s=v_s$ and $\mathbb P(1+KZ_s>0)=\varphi_s$.

**Lemma 3.** For every $t\ge1$: (a) $\Sigma^{(t)}$ is positive definite. (b) For every $f:\mathbb R^t\to\mathbb R$ with $|f(\zeta)|\le C(1+|\zeta|^2)$ that is continuous outside a Lebesgue null set, $\frac1S\sum_if(z^1_i,\dots,z^t_i)\to\mathbb Ef(Z_1,\dots,Z_t)$ in probability.

*Proof.* (a) By induction. $\Sigma^{(1)}=(1)$. Let $\Sigma^{(s)}$ be positive definite. $\Sigma^{(s+1)}$ is the Gram matrix of $x_0,\dots,x_s$ and $\Sigma^{(s)}$ that of $x_0,\dots,x_{s-1}$. So $\Sigma^{(s+1)}$ is singular only if $x_s$ is almost surely a linear combination of $x_0,\dots,x_{s-1}$, hence a function of $(Z_1,\dots,Z_{s-1})$. But given $(Z_1,\dots,Z_{s-1})$, $Z_s$ is Gaussian with positive variance since $\Sigma^{(s)}>0$, so $(1+KZ_s)_+$ is not almost surely constant given them. Contradiction.

(b) For continuous $f$ of quadratic growth, (b) is equivalent to weak convergence in probability of the empirical measure of the rows plus convergence of its second moments. Given these, it extends to $f$ continuous off a null set: truncate at $|\zeta|\le M$, use the continuous mapping theorem (the limit law has a density by (a)), and bound the tail by $\frac1S\sum(1+|\zeta_i|^2)1\{|\zeta_i|>M\}$, whose limit tends to 0 as $M\to\infty$. So it suffices to treat bounded Lipschitz $f$ and second moments. We use induction on $t$.

$t=1$: $z^1$ has independent $N(0,1)$ entries. Law of large numbers.

$t=s\to s+1$. Let $\mathcal F_s=\sigma(z^1,\dots,z^s)$, $X_s=[x^0,\dots,x^{s-1}]$, and $P_s$ the orthogonal projection onto its column span. By Lemma 4(i) below, $z^{s+1}=GP_sx^s+\beta\,\xi$ with $\beta=S^{-1/2}\|(I-P_s)x^s\|$ and $\xi\sim N(0,I_S)$ independent of $\mathcal F_s$. The entries of $\frac1SX_s^\top X_s$, $\frac1SX_s^\top x^s$, $\frac1S\|x^s\|^2$ are averages of continuous functions of quadratic growth of $(z^1_i,\dots,z^s_i)$, so they converge in probability to $\Sigma^{(s)}$, $b=(\mathbb Ex_rx_s)_{r<s}$, $\mathbb Ex_s^2$. As $\Sigma^{(s)}$ is invertible, whp $P_sx^s=X_sa^S$ with $a^S=(X_s^\top X_s)^{-1}X_s^\top x^s\to a:=(\Sigma^{(s)})^{-1}b$, and $\beta^2\to\beta_\infty^2=\mathbb Ex_s^2-b^\top a$. So $z^{s+1}=\sum_{r<s}a^S_rz^{r+1}+\beta\xi$. The empirical measure of the rows $(z^1_i,\dots,z^s_i,\xi_i)$ converges to the law of $(Z_1,\dots,Z_s,N)$, $N$ independent: for bounded Lipschitz $f$, given $\mathcal F_s$ the average has variance $O(1/S)$ and mean $\frac1S\sum_i\bar f(z^1_i,\dots,z^s_i)$ with $\bar f=\mathbb E_Nf(\cdot,N)$ bounded Lipschitz; mixed second moments $\frac1S\sum_iz^r_i\xi_i$ have conditional variance $\frac1{S^2}\|z^r\|^2\to0$, and $\frac1S\|\xi\|^2\to1$. Replacing $(a^S,\beta)$ by $(a,\beta_\infty)$ changes $z^{s+1}$ by a vector of norm $o(\sqrt S)$ in probability, which affects neither limit. So the rows converge to the law of $(Z_1,\dots,Z_s,\sum_ra_rZ_{r+1}+\beta_\infty N)$. Its last entry has covariance $\sum_ra_r\Sigma^{(s)}_{r+1,q+1}=b_q=\mathbb Ex_qx_s$ with $Z_{q+1}$ and variance $a^\top\Sigma^{(s)}a+\beta_\infty^2=\mathbb Ex_s^2$. This is the law of $(Z_1,\dots,Z_{s+1})$. $\square$

### 4. Conditioning

Let $\mathcal F_t=\sigma(z^1,\dots,z^t)$, $V=\mathrm{span}(x^0,\dots,x^{t-1})$ and $P$ the orthogonal projection onto $V$. The vectors $x^0,\dots,x^{t}$, $u^t$, $D_t$, $P$ and $GP$ are $\mathcal F_t$-measurable.

**Lemma 4.** (i) Conditionally on $\mathcal F_t$, $G(I-P)$ has the law of $G^\circ(I-P)$, where $G^\circ$ is a fresh copy of $G$ and $P$ is fixed. In particular $G(I-P)x^t$ is, given $\mathcal F_t$, $S^{-1/2}\|(I-P)x^t\|$ times a standard Gaussian vector.
(ii) Let $G'$ be a copy of $G$ independent of $G$ and put $\tilde G=G(I-P)+G'P$. Then $\tilde G$ is independent of $\mathcal F_t$, has independent $N(0,1/S)$ entries, and
$$G=GP+\tilde G(I-P).\tag{1}$$

*Proof.* (i) Induction on $t$; $t=0$ is trivial with $P=0$. Suppose it holds for $t$, with projection $P$. Now $\mathcal F_{t+1}$ is generated by $\mathcal F_t$ and $Gx^t=GPx^t+G(I-P)x^t$, so by $\mathcal F_t$ and $G(I-P)w$, $w=(I-P)x^t$, which is $\mathcal F_t$-measurable. If $w=0$ nothing changes. Otherwise the new projection is $P+ww^\top/\|w\|^2$. Given $\mathcal F_t$, $G^\circ w$ and $G^\circ(I-P-ww^\top/\|w\|^2)$ are jointly Gaussian and uncorrelated, since the rows of $G^\circ$ have covariance $I/S$ and the two are images under orthogonal projections. So conditioning further on $G^\circ w$ does not change the law of the second. (ii) Given $\mathcal F_t$, the rows of $\tilde G$ are independent centred Gaussian with covariance $\frac1S((I-P)+P)=\frac1SI$. This law does not depend on the condition. (1) is immediate, since $\tilde G(I-P)=G(I-P)$. $\square$

### 5. What the conditioned part does: the key inequality

**Lemma 5.** Fix $t\ge1$, $\epsilon>0$ and $\eta\in(0,1)$. There is a function $\omega$ with $\omega(\eta)\to0$ as $\eta\to0$, not depending on $t$ or $K$, such that whp, for all $p\in V$ (real or complex):

(a) $\|D_tGp\|^2\le(\varphi_t+\epsilon)\|p\|^2$,
(b) $\|1_JGp\|^2\le(\omega(\eta)+\epsilon)\|p\|^2$ for all $J\subset[S]$ with $|J|\le\eta S$,
(c) $\mathrm{rank}\,D_t\le(\varphi_t+\epsilon)S$.

*Proof.* (c) is Lemma 3(b) with $f=1\{1+K\zeta_t>0\}$. For (a), (b) let first $p=\sum_{s<t}a_sx^s$, $a\in\mathbb R^t$. Then $Gp=\sum a_sz^{s+1}$. By Lemma 3(b),
$$\tfrac1S\|p\|^2\to a^\top\Sigma^{(t)}a,\qquad\tfrac1S\|D_tGp\|^2\to\mathbb E\big[1\{1+KZ_t>0\}W^2\big],\qquad W=\sum a_sZ_{s+1}.$$
All are quadratic forms in $a$ of fixed dimension $t$ with converging coefficient matrices, so the convergence is uniform on $\{a^\top\Sigma^{(t)}a=1\}$, which is compact as $\Sigma^{(t)}>0$. Note $\mathrm{Var}W=a^\top\Sigma^{(t)}a$: **$G$ acts on $V$ asymptotically as an isometry.** Now
$$\mathbb E\big[1\{1+KZ_t>0\}W^2\big]\le\varphi_t\,\mathrm{Var}W .\tag{2}$$
To see (2), let $\mathrm{Var}W=1$, $\hat Z=Z_t/\mathrm{sd}(Z_t)$, $W=\rho\hat Z+\sqrt{1-\rho^2}\,\xi$, $\xi\sim N(0,1)$ independent of $\hat Z$, and $m=1/(K\,\mathrm{sd}(Z_t))=1/\sqrt{v_t}>0$, so the event is $\{\hat Z>-m\}$. Then the left side is $\rho^2\,\mathbb E[\hat Z^21\{\hat Z>-m\}]+(1-\rho^2)\Phi(m)=\Phi(m)-\rho^2m\phi(m)\le\Phi(m)=\varphi_t$, because $\int_{-m}^\infty\zeta^2\phi(\zeta)d\zeta=\Phi(m)-m\phi(m)$. This proves (a) for real $p$.

(b) For $M\ge1$ and $w=Gp$ with $\mathrm{Var}W=1$, $\frac1S\|1_Jw\|^2\le\eta M^2+\frac1S\sum_i\chi_M(w_i)$ with the continuous function $\chi_M(\zeta)=\zeta^2\min(1,(|\zeta|-M+1)_+)$. For fixed $a$ the last term tends to $\mathbb E\chi_M(W)\le\mathbb EN^21\{|N|\ge M-1\}$. As $|\chi_M'(\zeta)|\le C_M(1+|\zeta|)$, the average changes by at most $C|a-a'|\,\frac1S\sum_i(1+|(z^1_i,\dots,z^t_i)|^2)$ when $a$ changes to $a'$, so the bound is uniform on the compact set of $a$. Put $\omega(\eta)=\inf_{M\ge1}(\eta M^2+\mathbb EN^21\{|N|\ge M-1\})$; it tends to 0 with $\eta$ (take $M=\eta^{-1/4}$).

For complex $p=p_1+ip_2$ add the bounds for $p_1,p_2\in V$, since $G$, $D_t$, $1_J$ are real. $\square$

*Remark.* The sign $m>0$ makes (2) hold with constant exactly $\varphi_t$: the dependence between $D_t$ and $G$ can only help. This is why no constant depends on $t$, although $V$ has dimension $t$ and its Gram matrix degenerates as $t\to\infty$.

### 6. The fresh part: exponential bounds with rates free of $t$

Let $\Pi$ be the Euclidean projection of real $S\times S$ matrices onto the convex set $\{\|A\|\le3\}$, taken in $\|\cdot\|_F$. It is 1-Lipschitz in $\|\cdot\|_F$, and $\Pi(\tilde G)=\tilde G$ unless $\|\tilde G\|>3$, which has probability at most $e^{-S/2}$ by (Q2). In this section we work conditionally on $\mathcal F_t$. $D'$ is an $\mathcal F_t$-measurable complex diagonal matrix with $|D'_i|\le1$, with at most $N:=\min(S,\lceil\psi S\rceil)$ nonzero entries.

**Lemma 6 (powers).** There are $n\in\mathbb N$, $c_2>0$ depending only on $K$, and $S_1(K)$ such that for $S\ge S_1$ and all such $D'$,
$$\mathbb P\big(\|(KD'\Pi(\tilde G))^n\|>\tfrac12\,\big|\,\mathcal F_t\big)\le e^{-c_2S}.$$

*Proof.* *Step 1, domination.* Let $\bar D$ be a diagonal 0/1 matrix with exactly $N$ ones whose support contains that of $D'$. For $m\in\mathbb N$ expand $\mathrm{tr}\big[(D'\tilde G)^n((D'\tilde G)^n)^*\big]^m$ over index paths. Each term is a product of $2mn$ factors $D'_i$ or $\overline{D'_i}$ times a monomial in the entries of the real matrix $\tilde G$. A monomial in independent centred Gaussians has nonnegative expectation. So, taking absolute values,
$$\mathbb E\|(D'\tilde G)^n\|^{2m}\le\mathbb E\,\mathrm{tr}\big[(D'\tilde G)^n(\cdot)^*\big]^m\le\mathbb E\,\mathrm{tr}\big[(\bar D\tilde G)^n(\cdot)^\top\big]^m\le S\,\mathbb E\,Y^{2m},\qquad Y=\|(\bar D\tilde G)^n\|.\tag{3}$$

*Step 2, the size of $Y$.* Let $n\ge2$. $(\bar D\tilde G)^n=(\bar D\tilde G\bar D)^{n-1}\bar D\tilde G$, and the nonzero block of $\bar D\tilde G\bar D$ is $\sqrt{N/S}\,H_N$ with $H_N$ as in (Q3). So by (Q2), (Q3) and $N/S\to\psi$, $\mathbb P(Y\le b_n)\to1$ with $b_n:=3n\,\psi^{(n-1)/2}$ (the limit superior is at most $2n\psi^{(n-1)/2}<b_n$). The law of $Y$ depends only on $S,n,\psi$.

*Step 3, high moments of $Y$.* $Y_0=\|(\bar D\Pi(\tilde G))^n\|$ is a Lipschitz function of $\tilde G$ with constant $L_n=n3^{n-1}$ (telescoping a difference of products). By Step 2 its median is at most $b_n$ for large $S$, and by (Q1) $|\mathbb EY_0-\mathrm{med}Y_0|\le CL_n/\sqrt S$. So for fixed $s>0$ and large $S$, $\mathbb P(Y_0>b_n+s)\le e^{-Ss^2/(8L_n^2)}$. Let $m=\lceil\log^2S\rceil$. Then $\mathbb EY_0^{2m}\le(b_n+s)^{2m}+3^{2mn}e^{-Ss^2/(8L_n^2)}$. Also $\mathbb E\|\tilde G\|^q\le C^q$ for $q\le S$ by (Q2), so $\mathbb E[Y^{2m}1\{\|\tilde G\|>3\}]\le(\mathbb E\|\tilde G\|^{4mn})^{1/2}e^{-S/4}\le C^{2mn}e^{-S/4}$. As $mn=O(\log^2S)$ for fixed $n$, the two error terms are $o((b_n+s)^{2m})$, and $(\mathbb EY^{2m})^{1/2m}\le b_n+2s$ for large $S$. With (3) and $S^{1/2m}\to1$, for large $S$ and uniformly in $D'$,
$$\mathbb E\|(D'\tilde G)^n\|\le b_n+3s .$$

*Step 4, conclusion.* $K^nb_n=3Kn(K^2\psi)^{(n-1)/2}\le3Kn\kappa_1^{(n-1)/2}\to0$ as $n\to\infty$. Fix $n=n(K)\ge2$ with $K^nb_n\le\frac1{16}$, then $s=s(K)$ with $3K^ns\le\frac1{16}$. On $\{\|\tilde G\|\le3\}$ the norms with and without $\Pi$ agree, and otherwise the one with $\Pi$ is at most $3^n$, so $K^n\mathbb E\|(D'\Pi(\tilde G))^n\|\le\frac18+(3K)^ne^{-S/2}\le\frac14$ for large $S$. The function $K^n\|(D'\Pi(\tilde G))^n\|$ is $K^nL_n$-Lipschitz. By (Q1) it exceeds $\frac12$ with probability at most $\exp(-S/(32K^{2n}L_n^2))$. $\square$

**Constants, part 2.** With $n$ from Lemma 6 let $C_R=2\sum_{j<n}(3K)^j\ge1$, $\epsilon_0=(1-\theta_1)/4$, and choose $L=L(K)$ with $2^{-L}C_R\le\epsilon_0/2$.

If $\|\tilde G\|\le3$ and $\|(KD'\tilde G)^n\|\le\frac12$, then with $T=KD'\tilde G$ the matrix $I-T$ is invertible, because $\sum_{j<n}T^j\,(I-T)=I-T^n$, and
$$R:=(I-T)^{-1}=(I-T^n)^{-1}\sum_{j<n}T^j,\quad\|R\|\le C_R,\qquad R-I=\sum_{1\le j<nL}T^j+T^{nL}R,\quad\|T^{nL}R\|\le2^{-L}C_R\le\tfrac{\epsilon_0}2.\tag{4}$$

**Lemma 7 (the fresh resolvent acts as the identity between known subspaces).** Let $U$ be an $\mathcal F_t$-measurable complex subspace of dimension at most $2t$, and $P_U$ its orthogonal projection. There are $c_3=c_3(K)>0$ and $S_2(K,t)$ such that for $S\ge S_2$, uniformly in $D'$ and $U$,
$$\mathbb P\Big(\Big\|P\sum_{1\le j<nL}(KD'\Pi(\tilde G))^jP_U\Big\|>\tfrac{\epsilon_0}2\,\Big|\,\mathcal F_t\Big)\le e^{-c_3S}.$$

*Proof.* Let $Q(\tilde G)$ be the matrix inside the norm. $\|Q(\cdot)\|$ is Lipschitz with a constant $L'$ depending on $n,L,K$ only, so on $K$ only. By (Q1) it is enough that $\mathbb E\|Q\|\le\epsilon_0/4$ for $S\ge S_2$; then $c_3=\epsilon_0^2/(32L'^2)$. With orthonormal bases $(a_k)$ of the complexification of $V$ and $(b_l)$ of $U$, $(\mathbb E\|Q\|)^2\le\sum_{k,l}\mathbb E|a_k^*Qb_l|^2$ has at most $2t^2$ terms. The real and imaginary parts of $a_k^*Qb_l$ are $L'$-Lipschitz, so the variance is at most $2L'^2/S$. For the mean, we claim $\|\mathbb E(D'\tilde G)^j\|\le C_j/S$ for $j\ge1$. Replacing $\tilde G$ by $\Pi(\tilde G)$ then changes the expectation by at most $\mathbb E[(\|\tilde G\|^j+3^j)1\{\|\tilde G\|>3\}]\le C_je^{-S/4}$, and the lemma follows.

Claim: the entry $(i,l)$ of $\mathbb E(D'\tilde G)^j$ is a sum over walks $i=i_0\to i_1\to\dots\to i_j=l$ of coefficients of modulus at most 1 times $\mathbb E\prod_k\tilde G_{i_{k-1}i_k}$. The law of $\tilde G$ is invariant under $\tilde G\mapsto\Theta\tilde G\Theta$ for diagonal sign matrices $\Theta$, which commute with $D'$, so the expectation vanishes for $i\ne l$. For $i=l$ a nonzero term needs every directed edge of the closed walk to be used at least twice, so there are at most $j/2$ distinct directed edges. Every vertex of a closed walk has an outgoing edge in it, so there are at most $j/2$ distinct vertices, one of which is $i$. So there are at most $C_jS^{j/2-1}$ such walks, each with expectation at most $C_jS^{-j/2}$. The matrix is diagonal with entries at most $C_j/S$. $\square$

### 7. Proof of Theorem A

**Constants, part 3.** Let
$$c_0=\frac{1-\theta_1}{7C_R^2},\qquad c=\frac{c_0}2,\qquad\delta=\min\Big(\frac12,\frac{c_0}{12K}\Big),\qquad c_1=\min(c_2,c_3).$$
Choose $\epsilon,\eta>0$ depending on $K$ only so that
$$\sqrt{\kappa+K^2\epsilon}+K\sqrt{\omega(\eta)+\epsilon}\le\theta_1,\qquad \epsilon+\eta\le\frac{1-\kappa}{2K^2},\qquad H(\eta)+\eta\log(16/\delta^2)\le\frac{c_1}4,\quad\eta\le\tfrac12,\tag{5}$$
with $H(\eta)=-\eta\log\eta-(1-\eta)\log(1-\eta)$. This is possible as $\sqrt\kappa<\theta_1$. Fix $t\ge t_0$. Let $\mathcal E_t\in\mathcal F_t$ be the event of Lemma 5 with these $\epsilon,\eta$; $\mathbb P(\mathcal E_t)\to1$.

**Step 1: one $D''$.** Let $\mathcal E_t$ hold and let $D''$ be an $\mathcal F_t$-measurable diagonal matrix with $|D''|\le D_t+1_J$ entrywise (so $D''_i=0$ off $A_t\cup J$) and $|D''_i|\le1$, for some $|J|\le\eta S$. By (a), (b) and (5), for $p\in V$ (complexified),
$$K\|D''Gp\|\le K\|D_tGp\|+K\|1_JGp\|\le\theta_1\|p\| ,\tag{6}$$
using $K^2\varphi_t\le\kappa$. By (c), $D''$ has at most $(\varphi_t+\epsilon+\eta)S\le\big(\frac\kappa{K^2}+\frac{1-\kappa}{2K^2}\big)S=\frac{1+\kappa}{2K^2}S$ nonzero entries, and at most $S$, so at most $N$. Lemmas 6 and 7 apply with $D'=D''$ and
$$U=V+D''GV,\qquad\dim U\le2t .$$
Let $\mathcal G(D'')$ be the event that neither bad event of Lemmas 6 and 7 occurs. Then $\mathbb P(\mathcal G(D'')^c\mid\mathcal F_t)\le2e^{-c_1S}$ for $S\ge S_0(K,t)$.

*Deterministic claim: on $\mathcal E_t\cap\mathcal G(D'')\cap\{\|\tilde G\|\le3\}$, $s_{\min}(I-KD''G)\ge c_0$.* By (4) and Lemma 7, $\|R\|\le C_R$ and $\|P(R-I)P_U\|\le\epsilon_0$. Let $y\in\mathbb C^S$, $f=(I-KD''G)y$, $p=Py$. By (1), $f=y-KD''Gp-T(y-p)$ with $T=KD''\tilde G$. So
$$(I-T)(y-p)=f+\Delta,\qquad\Delta:=KD''Gp-p\in U,\qquad y-p=Rf+R\Delta .\tag{7}$$
Apply $P$. Since $P(y-p)=0$,
$$P\Delta=-PRf-P(R-I)\Delta .$$
On the one hand, by (6), $\|P\Delta\|\ge\|p\|-K\|D''Gp\|\ge(1-\theta_1)\|p\|$ and $\|\Delta\|\le2\|p\|$. On the other hand $\|P\Delta\|\le C_R\|f\|+\epsilon_0\|\Delta\|\le C_R\|f\|+\frac{1-\theta_1}2\|p\|$. Hence $\|p\|\le\frac{2C_R}{1-\theta_1}\|f\|$, and by (7)
$$\|y\|\le\|p\|+C_R\|f\|+2C_R\|p\|\le\Big(C_R+\frac{(1+2C_R)2C_R}{1-\theta_1}\Big)\|f\|\le\frac{7C_R^2}{1-\theta_1}\|f\| ,$$
since $C_R\ge1$. This is the claim. Neither $t$ nor the conditioning of the Gram matrix enters $c_0$.

**Step 2: a net for $\mathcal D$.** We construct, given $\mathcal F_t$, a finite $\mathcal F_t$-measurable set $\mathcal N$ of matrices $D''$ as in Step 1, such that every $D'\in\mathcal D(t,x,\delta,\eta)$ is within $2\delta$ of some element in operator norm, and $|\mathcal N|\le C_\delta S\,e^{c_1S/4}(S+1)$.

*Net in $z$.* Let $E_i(z)=(1+z/x_i)^{-1}$, $i\in A_t$, $\mathrm{Re}z\ge0$; $E(0)=1$. Write $z=\rho e^{i\vartheta}$, $|\vartheta|\le\pi/2$. Let $\mathcal U=\bigcup_{i\in A_t}[\log x_i-\log\frac1\delta,\log x_i+\log\frac1\delta]$, a union of at most $S$ intervals with total length at most $2S\log\frac1\delta$. If $\log\rho\notin\mathcal U$, then for each $i$ either $\rho<\delta x_i$ and $|E_i-1|=|\lambda|/|1+\lambda|\le|\lambda|\le\delta$ ($\lambda=z/x_i$), or $\rho>x_i/\delta$ and $|E_i|\le1/|\lambda|\le\delta$. The resulting 0/1 vector depends only on the component of $\mathbb R\setminus\mathcal U$ that contains $\log\rho$. This gives at most $S+1$ vectors. If $\log\rho\in\mathcal U$, use a grid of mesh at most $\delta$ in $(\log\rho,\vartheta)$; since $|\partial_{\log\rho}E_i|=|\partial_\vartheta E_i|=|\lambda|/|1+\lambda|^2\le\frac12$, $E$ is within $\delta$ of a grid value. So $C_\delta S$ vectors $E^{(k)}$, with entries of modulus at most 1, are $\delta$-dense in $\{E(z)\}$ in the maximum norm. No condition on the size or spread of $x$ is needed.

*Net in the exceptional entries.* For each $J$ with $|J|\le\eta S$ let the entries on $J$ range over a subset of the closed unit disc that is $\delta$-dense in it, with at most $16/\delta^2$ points, put $D''_i=E^{(k)}_i$ on $A_t\setminus J$ and $D''_i=0$ elsewhere. The number of pairs ($J$, values) is at most $(S+1)e^{S(H(\eta)+\eta\log(16/\delta^2))}\le(S+1)e^{c_1S/4}$ by (5). Every $D'\in\mathcal D$ is within $2\delta$ of some such $D''$, entrywise and so in operator norm.

**Step 3: conclusion.** On $\mathcal E_t$, by the union bound given $\mathcal F_t$, the probability that $\mathcal G(D'')$ fails for some $D''\in\mathcal N$ is at most $C_\delta S(S+1)e^{c_1S/4}\cdot2e^{-c_1S}\to0$. Also $\mathbb P(\|G\|>3)$ and $\mathbb P(\|\tilde G\|>3)$ are at most $e^{-S/2}$. Outside these events and on $\mathcal E_t$, for $D'\in\mathcal D$ and a $D''\in\mathcal N$ within $2\delta$,
$$s_{\min}(I-KD'G)\ge s_{\min}(I-KD''G)-K\|D'-D''\|\,\|G\|\ge c_0-6K\delta\ge\tfrac{c_0}2=c .$$
As $\mathbb P(\mathcal E_t)\to1$, Theorem A follows. $\square$

**Order of limits.** $t\ge t_0$ is fixed first, then $S\to\infty$. $t_0,c,\delta,\eta,n,L,c_1$ depend on $K$ only. The threshold in $S$ from which the probability is close to 1 does depend on $t$ (through Lemma 5 and $S_2(K,t)$), and the proof gives no uniformity in $t$ when $t$ grows with $S$. As $K\uparrow\sqrt2$, $\kappa\to1$ and $c\to0$.

## Unequal growth rates

This section states the theorem for growth rates that differ between the species and lists every step of the proofs above that changes. Everything not listed is used as it stands.

### 0′. Setting and theorem

$\dot x_i=x_i\big(r_i-x_i+K(Gx)_i\big)$, $i\le S$, $G$ with independent $N(0,1/S)$ entries, $K>0$. The rates $r=r^S\in\mathbb R^S$ are deterministic, and their empirical law $\nu_S$ converges to $\nu$ weakly **and with second moments**, $\int\rho^2d\nu_S\to\int\rho^2d\nu<\infty$. (For $r_i\in[0,R]$ weak convergence is enough.) Throughout $\rho\sim\nu$ is independent of all Gaussians, $\mathbb P(\rho>0)>0$, and $m_2^+=\mathbb E\rho_+^2>0$.

For $v>0$ and $m=\rho/\sqrt v$ put
$$F(v)=\mathbb E(\rho+\sqrt vN)_+^2,\quad\varphi(v)=\mathbb E\,\Phi(m),\quad\chi(v)=\mathbb E\big[\Phi(m)-m\,\phi(m)\big],\quad\mu(v)=\max(\varphi(v),\chi(v)).$$
An equilibrium $x\ge0$ is *uninvadable* if $r_i-x_i+K(Gx)_i\le0$ whenever $x_i=0$; equivalently $x=(r+KGx)_+$.

**Condition (C).** The equation $v=K^2F(v)$ has a positive solution, $v^*$ is the smallest one, and $K^2\mu(v^*)<1$. Write $\varphi^*=\varphi(v^*)$, $\mu^*=\mu(v^*)$.

**(C) holds:**
* if $\nu$ is supported on $[0,\infty)$: for **every** $K\in(0,\sqrt2)$; here $\mu=\varphi$, and the solution is unique;
* for signed $\nu$: for every $K\le1$; and for any $K$ at which (C) is checked. The solution is unique for $K<\sqrt2$.

**Theorem.** Assume (C). There is $\mathsf r>0$ such that, with probability tending to 1, there is an equilibrium $x^*$ with:

1. $x^*$ is uninvadable; the empirical law of $(r_i,\,r_i+K(Gx^*)_i)$ converges in probability, weakly and with second moments, to that of $(\rho,\rho+\sqrt{v^*}N)$. So the empirical law of $x^*$ tends to that of $(\rho+\sqrt{v^*}N)_+$, the surviving fraction tends to $\varphi^*=\mathbb E\,\Phi(\rho/\sqrt{v^*})$, and $K^2\varphi^*<1$.
2. $x^*$ is the only uninvadable equilibrium $y$ with $\|y-x^*\|\le\mathsf r\sqrt S$.
3. Absent species have negative growth rates, and all eigenvalues of the linearization at $x^*$ have negative real part.

If $\nu$ is supported on $[0,\infty)$ (in particular if all $r_i\ge0$), one may take $\mathsf r=\mathsf r_1(K)\sqrt{\mathbb E\rho^2}$, and the constants $t_0,c,\delta,\eta$ of Theorem A depend on $K$ only, not on $\nu$. (The threshold in $S$ does depend on the sequence $r^S$.) In general the constants depend on $K$ and $\nu$.

**Random rates.** The same holds if $r^S$ is random, independent of $G$, and $\nu_S\to\nu$ weakly with second moments in probability (for instance i.i.d. $r_i\sim\nu$ with finite second moment). *Proof.* Each subsequence of $S$ has a further one along which the convergence is almost sure. Along it, condition on $r$; the law of $G$ is unchanged, so the conditional probability of each failure event (with any fixed tolerance in part 1) tends to 0 almost surely. Bounded convergence finishes. $\square$ Rates that depend on $G$ are not covered.

### 1′. Iteration

$$x^0=r_+,\qquad u^{s+1}=r+KGx^s,\qquad x^{s+1}=(u^{s+1})_+,\qquad D_t=\mathrm{diag}\,1\{u^t_i>0\},\qquad z^{s+1}=Gx^s.$$
$x^0$ is deterministic and nonnegative. $A_t=\{u^t_i>0\}$.

### 2′. Replaces Section 2 (Lemma 2 and Constants, part 1)

For $s\ge0$ let $H(s)=\mathbb E(s\rho+N)_+^2$. Then $F(v)=vH(v^{-1/2})$.

**Lemma 2′.**
(a) $H$ is finite, $C^1$, strictly convex, $H(0)=\frac12$, $H'(s)=2\,\mathbb E\,\rho(s\rho+N)_+$, $H'(0)=2\mathbb E\rho/\sqrt{2\pi}$, $H(s)\to\infty$.
(b) $F'(v)=\varphi(v)$, $F(0+)=m_2^+$.
(c) For $K<\sqrt2$, $v=K^2F(v)$ has exactly one positive solution, and $K^2\varphi^*\le\frac{2+K^2}4<1$.
(d) Under (C), $v_1=K^2m_2^+$, $v_{s+1}=K^2F(v_s)$ satisfy $v_s\uparrow v^*$, and $K^2\varphi^*<1$.

*Proof.* (a) $(s\rho+n)_+^2$ is convex and $C^1$ in $s$, and $\rho^2$ is integrable. $H''(s)=2\mathbb E\,\rho^2\Phi(s\rho)>0$. $H(s)\to\infty$ because $\mathbb P(\rho>0)>0$. (b) By Gaussian integration by parts, $\frac d{dv}\mathbb E(\rho+\sqrt vN)_+^2=v^{-1/2}\,\mathbb E[(\rho+\sqrt vN)_+N]=\mathbb P(\rho+\sqrt vN>0)$. The limit at 0 is dominated convergence.
(c) With $s=v^{-1/2}$ the equation is $H(s)=1/K^2$. Here $1/K^2>\frac12=H(0)$ and $H$ is convex and unbounded, so there is exactly one solution $s^*>0$. By (b), $\varphi(v)=F'(v)=H(s)-sH'(s)/2$. Convexity gives $s^*H'(s^*)\ge H(s^*)-H(0)$, hence
$$\varphi^*\le\tfrac12\big(H(s^*)+H(0)\big)=\tfrac12\Big(\frac1{K^2}+\frac12\Big).$$
(d) $s^*=v^{*-1/2}$ is the largest root of $H=1/K^2$. So $H>1/K^2$ for $s>s^*$, that is $K^2F(v)>v$ on $(0,v^*)$. As $K^2F$ is increasing, $v_1=K^2F(0+)<v^*$ and $v_s$ increases to $v^*$. $K^2\varphi^*\le K^2\mu^*<1$. $\square$

Put $v_s$ as in (d), $\varphi_s=\varphi(v_s)$, $\chi_s=\chi(v_s)$, $\mu_s=\mu(v_s)$. Note $v_s\ge v_1>0$.

**Constants, part 1.** *General case.* $\kappa=(1+K^2\mu^*)/2<1$, and $t_0$ is such that $K^2\mu_t\le\kappa$ for all $t\ge t_0$; it exists since $\mu$ is continuous and $v_t\to v^*$. No monotonicity of $\mu_t$ is needed.

*Case $\rho\ge0$.* Here $\chi\le\varphi=\mu$, and $\varphi_t$ is nonincreasing because $v_t$ increases. Take $\kappa=(6+K^2)/8$, which is at least $(1+K^2\varphi^*)/2$. A $t_0$ depending on $K$ only exists: let $m_2=\mathbb E\rho^2$ and $w=v^*/m_2$. Since $\Phi(\rho/\sqrt x)-\frac12\le\rho/\sqrt{2\pi x}$, integration of (b) gives $F(v)\le m_2+v/2+\sqrt{2v/\pi}\,\mathbb E\rho$, and $\mathbb E\rho\le\sqrt{m_2}$. So $w\le K^2(1+w/2+\sqrt{2w/\pi})$, whence $w\le W(K)<\infty$ for $K<\sqrt2$. $F$ is concave here, so the chord slope of $K^2F$ on $[v,v^*]$ is at most the one on $[0,v^*]$, which is $\lambda=1-K^2m_2/v^*\le1-K^2/W$. Hence $v^*-v_t\le\lambda^{t-1}v^*$. With $m=\rho/\sqrt{v^*}$ and $\sqrt{v^*/v_t}=1+h$, $\Phi((1+h)m)-\Phi(m)\le h\,m\phi(m)\le h/4$, and $h\le (v^*-v_t)/v_t\le\lambda^{t-1}W/K^2$. So $\varphi_t-\varphi^*\to0$ at a rate depending on $K$ only.

In both cases let $\theta_1,\psi,\kappa_1$ be defined from $\kappa$ as above. $K^2\psi\le\kappa_1<1$ for every $K$.

### 3′. Replaces Section 3 (state evolution)

$(Z_s)_{s\ge1}$ is centred Gaussian, independent of $\rho$, with $x_0=\rho_+$, $x_s=(\rho+KZ_s)_+$ and $\mathbb EZ_{a+1}Z_{b+1}=\mathbb Ex_ax_b$. Consistency is as above. $\Sigma^{(t)}=\mathrm{Cov}(Z_1,\dots,Z_t)$, and $K^2\mathrm{Var}Z_s=v_s$, $\mathbb P(\rho+KZ_s>0)=\varphi_s$.

**Lemma 3′.** (a) $\Sigma^{(t)}>0$. (b) Let $f:\mathbb R\times\mathbb R^t\to\mathbb R$ satisfy $|f(\rho,\zeta)|\le C(1+\rho^2+|\zeta|^2)$ and let its discontinuity set be $\nu\otimes$Lebesgue null. Then $\frac1S\sum_if(r_i,z^1_i,\dots,z^t_i)\to\mathbb Ef(\rho,Z_1,\dots,Z_t)$ in probability.

*Proof.* (a) $\Sigma^{(1)}=(m_2^+)>0$. If $\Sigma^{(s)}>0$ and $\Sigma^{(s+1)}$ is singular, then $x_s$ is almost surely a linear combination of $x_0,\dots,x_{s-1}$, hence a function of $(\rho,Z_1,\dots,Z_{s-1})$. But given these, $Z_s$ is Gaussian with positive variance, and $z\mapsto(\rho+Kz)_+$ is not constant for any real $\rho$. Atoms of $\nu$ at 0 or negative values play no role.

(b) As above it suffices to show weak convergence in probability of the empirical law of the rows $(r_i,z^1_i,\dots,z^t_i)$ and convergence of second moments; the limit law $\nu\otimes N(0,\Sigma^{(t)})$ gives the discontinuity set measure 0.
$t=1$: $z^1=Gr_+$ has independent $N(0,\sigma_S^2)$ entries with $\sigma_S^2=\|r_+\|^2/S\to m_2^+$. For bounded Lipschitz $f$ the average has variance $O(1/S)$ and mean $\frac1S\sum_i\mathbb Ef(r_i,\sigma_SN)\to\mathbb Ef(\rho,Z_1)$. Second moments: $\nu_S\to\nu$ and $\frac1S\|z^1\|^2\to m_2^+$.
$s\to s+1$: the Gram entries are averages of products of $(r_i)_+$ and $(r_i+Kz^a_i)_+$, continuous of quadratic growth, so they converge to $\Sigma^{(s)}$, $b$, $\mathbb Ex_s^2$. The rest is the argument there with $\bar f(\rho,\zeta)=\mathbb E_Nf(\rho,\zeta,N)$: the rows $(r_i,z^1_i,\dots,z^s_i,\xi_i)$ converge to the law of $(\rho,Z_1,\dots,Z_s,N)$ with $N$ independent of $(\rho,Z)$. $\square$

### 4′. Section 4 (Lemma 4)

Unchanged, with $V=\mathrm{span}(x^0,\dots,x^{t-1})$, $x^0=r_+$. The vectors $x^0,\dots,x^t$, $u^t$, $D_t$, $P$, $GP$ are $\mathcal F_t$-measurable.

### 5′. Replaces Lemma 5 (a), (c)

**Lemma 5′.** Whp, for all real or complex $p\in V$: (a) $\|D_tGp\|^2\le(\mu_t+\epsilon)\|p\|^2$; (b) as above; (c) $\mathrm{rank}\,D_t\le(\varphi_t+\epsilon)S$.

*Proof.* (c): Lemma 3′ with $f=1\{\rho+K\zeta_t>0\}$. (a): for $p=\sum_{s<t}a_sx^s$, $W=\sum a_sZ_{s+1}$, the forms $\frac1S\|p\|^2$ and $\frac1S\|D_tGp\|^2$ converge coefficientwise (Lemma 3′) to $\mathrm{Var}\,W$ and $\mathbb E[1\{\rho+KZ_t>0\}W^2]$, hence uniformly on $\{a^\top\Sigma^{(t)}a=1\}$. Let $\mathrm{Var}\,W=1$ and $\gamma=\mathrm{corr}(W,Z_t)$, **which does not depend on $\rho$**. Conditioning on $\rho$, with $m=\rho/\sqrt{v_t}$, the computation there holds for either sign of $m$:
$$\mathbb E[1\{\rho+KZ_t>0\}W^2\mid\rho]=\Phi(m)-\gamma^2m\,\phi(m).$$
Averaging over $\nu$,
$$\mathbb E[1\{\rho+KZ_t>0\}W^2]=(1-\gamma^2)\,\varphi_t+\gamma^2\chi_t\le\mu_t.\tag{2′}$$
(b) involves only $z^1,\dots,z^t$ and is unchanged. $\square$

*Remarks.* For $\rho\ge0$, $\mu_t=\varphi_t$. For $t\ge2$ both $\gamma=0$ and $\gamma=1$ occur in $V$, so $\mu_t$ is the exact limit of $\|D_tG|_V\|^2$. One has $\chi_t=\mathbb E[1\{N>-m\}N^2]<1$.

### 6′. Section 6 (Lemmas 6, 7)

Unchanged. They use only $\mathcal F_t$-measurability of $D'$, $|D'_i|\le1$, at most $N=\min(S,\lceil\psi S\rceil)$ nonzero entries, and $\dim V\le t$, $\dim U\le2t$.

### 7′. Theorem A and its proof

**Theorem A′.** Under (C), Theorem A holds for the iteration of Section 1, with $t_0,c,\delta,\eta$ as in "Constants". Corollaries A, B, C and the proof of C from Theorem A are unchanged.

Changes in Section 7:
* (5) is unchanged in form, with the new $\kappa$.
* (6): $K\|D''Gp\|\le K\|D_tGp\|+K\|1_JGp\|\le\big(\sqrt{K^2\mu_t+K^2\epsilon}+K\sqrt{\omega(\eta)+\epsilon}\big)\|p\|\le\theta_1\|p\|$.
* Count: $D''$ has at most $(\varphi_t+\epsilon+\eta)S\le(\mu_t+\epsilon+\eta)S\le\frac{1+\kappa}{2K^2}S$ nonzero entries.
* The deterministic claim, the nets and the union bound are unchanged.

### 8′. Changes in the proof of the theorem

Whp $\|G\|\le3$. Now $\Psi(u)=u-r-KGu_+$, and $\Psi(u)=0$ corresponds to $x=u_+=(r+KGx)_+$.

**Step 1.** For $t\ge1$, $u^{t+1}-u^t=K(z^{t+1}-z^t)$, so $\|u^{t+1}-u^t\|^2/S\to\delta_t^2=\mathbb E(KZ_{t+1}-KZ_t)^2=v_t+v_{t+1}-2q_t$, $q_t=K^2\mathbb EZ_tZ_{t+1}$. Then $q_{t+1}=K^2M(v_t,v_{t+1},q_t)$ with $M(v,v',q)=\mathbb E(\rho+g)_+(\rho+g')_+$, $(g,g')$ centred Gaussian, independent of $\rho$. $M$ is continuous, $M(v^*,v^*,v^*)=F(v^*)$, and $\partial_qM(v^*,v^*,q)=\mathbb P(\rho+g>0,\rho+g'>0)\in[0,\varphi^*]$. Since $x_{t-1},x_t\ge0$, $0\le q_t\le\sqrt{v_tv_{t+1}}\le v^*$. So $0\le v^*-q_{t+1}\le K^2\varphi^*(v^*-q_t)+o(1)$, and $K^2\varphi^*<1$ gives $\delta_t\to0$. **This step needs only $K^2\varphi^*<1$, for either sign of $\rho$.**

*Summability.* $(K^2F)'(v^*)=K^2\varphi^*<1$, so $v^*-v_t$ decays geometrically (no concavity needed). $M(v,v',\varrho\sqrt{vv'})$ is Lipschitz in $(\sqrt v,\sqrt{v'})$ on $[\sqrt{v_1},\sqrt{v^*}]^2$ with constant $F(v^*)^{1/2}$ (Cauchy-Schwarz on the derivative), uniformly in $\varrho$. The rest of the error estimate is unchanged, with $v_1$ in place of $K^2$. So $v^*-q_t$, and with it $\delta_t^2\le2(v^*-q_t)$, decays geometrically up to a factor $t$, and $\sum\delta_t<\infty$.

**Step 2.** The rows of $u^t$ have limit law that of $\rho+KZ_t$. Its density is at most $1/\sqrt{2\pi v_t}\le1/(K\sqrt{2\pi m_2^+})$, atoms of $\nu$ included. So $\#\{|u^t_i|\le a\}\le S\big(2a/(K\sqrt{2\pi m_2^+})+o(1)\big)$. Choose $a$, then $r_0$, so that this plus $2r_0^2S/a^2$ is at most $\eta S$. Invertibility and $c'$ are unchanged (Corollary B). For $\rho\ge0$ one can take $a=a_1(K)\sqrt{\mathbb E\rho^2}$, $r_0=r_1(K)\sqrt{\mathbb E\rho^2}$.

**Step 3.** $\Psi(u^t)=u^t-u^{t+1}$, and $\delta_t>0$ by Lemma 3′(a). Invariance of domain, (1) and the choice of $t_1$ are unchanged; $x^*=u^*_+$. *Law:* Lemma 3′ and (1) give convergence of the empirical law of $(r_i,u^*_i)$ to that of $(\rho,\rho+\sqrt{v^*}N)$, letting first $S\to\infty$ and then $t\to\infty$. The second coordinate has no atom at 0, so the surviving fraction tends to $\varphi^*$. *Local uniqueness:* for an uninvadable $y$, $u=r+KGy$ is a zero of $\Psi$ with $\|u-u^*\|\le3K\|y-x^*\|$; take $\mathsf r=r_0/(6K)$.

**Step 4.** Take $S$ so large that some $r_j>0$. Almost surely $I-KG_{II}$ is invertible for all $I$. Let $x$ be uninvadable with support $I$ and $i\notin I$.
* $I=\emptyset$: $x=0$ is not uninvadable, since $r_j>0$. (So a species with $r_i=0$ causes no problem.)
* $I\ne\emptyset$: $x_I=(I-KG_{II})^{-1}r_I$ is positive, so $r_I\ne0$. For each $I$ with $r_I\ne0$ the vector $(I-KG_{II})^{-1}r_I$ is nonzero, and it depends on $G_{II}$ only. Given $G_{II}$, $u_i=r_i+KG_{iI}x_I$ is Gaussian with variance $K^2\|x_I\|^2/S>0$, so $\mathbb P(u_i=0)=0$. If $r_I=0$, no equilibrium has support $I$.

Finitely many pairs $(I,i)$ give the claim.

**Step 5.** Unchanged: the linearization is block triangular with diagonal entries $u^*_i<0$ off the support and the block $\mathrm{diag}(x^*)(-I+KG_{A'A'})$; Corollary C is used with the measurable profile $(u^t_i)_{i\in A_t}$, and the count of exceptional species uses the bound of Step 2. $\square$

### 9′. What happens at $\sqrt2$, and signed rates

* **$\rho\ge0$.** $v=K^2F(v)$ is solvable exactly for $K<\sqrt2$, for every $\nu$ (for $K\ge\sqrt2$, $H(s)>\frac12\ge1/K^2$ for $s>0$). As $K\uparrow\sqrt2$, $v^*\to\infty$ (a bounded limit would solve the equation at $\sqrt2$) and $K^2\varphi^*\to1$. The end point is the same for all $\nu$; $v^*$, the survivors and the abundances are not. As for equal rates, nothing is claimed about the dynamics for $K\ge\sqrt2$.
* **Signed $\nu$, uniqueness.** For $K<\sqrt2$ the solution is **unique for every $\nu$** (Lemma 2′(c)), although $F$ need not be concave.
* **Above $\sqrt2$.** If $\mathbb E\rho\ge0$ there is no solution for $K\ge\sqrt2$. If $\mathbb E\rho<0$, $H$ first decreases, solutions exist up to $K_{\max}=(\min_sH)^{-1/2}>\sqrt2$, and for $\sqrt2<K<K_{\max}$ there are two; (C) refers to the smaller $v$.
* **(C) beyond $\sqrt2$** (numerical evaluation of $\Phi,\phi$). $\nu=0.0214\,\delta_4+0.9786\,\delta_{-3/2}$, $K^2=1/F(1)$, $K\approx1.609$, $v^*=1$, $K^2\varphi^*\approx0.225$, $K^2\chi^*\approx0.717$. The theorem applies. So $\sqrt2$ is not a barrier for signed rates.
* **(C) failing below $\sqrt2$** (numerical). $\nu=0.0617\,\delta_2+0.9383\,\delta_{-1/2}$, $K\approx1.4074$, $v^*=1$, $K^2\varphi^*\approx0.693$, $K^2\chi^*\approx1.007$. Here $\|KD_tG|_V\|>1$, so the estimate (6) is not available. This limits the method; it is not a counterexample to the conclusions. A linear programme over $\nu$ on a grid suggests that $K^2\chi^*<1$ holds for every $\nu$ when $K<1.394$ (not proved; proved: $K\le1$).
* **$\mathbb P(\rho>0)=0$** is not covered. If all $r_i\le0$, $x=0$ is an uninvadable equilibrium.

**Harvest.** If $r_i=r_i^0-E_i\ge0$ does not depend on $G$ and its empirical law converges weakly and with second moments to $\nu\ne\delta_0$, the theorem holds for all $K<\sqrt2$. Culling that is set from the realized abundances depends on $G$ and is not covered.
