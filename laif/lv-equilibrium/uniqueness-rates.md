# Unequal nonnegative growth rates: exactly one uninvadable equilibrium

This file lists the changes to the proof in [uniqueness.md](uniqueness.md) (cited as UG; same notation). Everything not listed is used as it stands there.

**Setting.** $x=(r+KGx)_+$ with $0<K<\sqrt2$, $G$ as in UG, $r=r^S\in[0,\infty)^S$ deterministic with empirical law $\nu_S$. $\mathcal K$ is a set of laws on $[0,\infty)$ that is compact for weak convergence with second moments and does not contain $\delta_0$. $\rho$ denotes a variable with law $\nu\in\mathcal K$, independent of $g\sim N(0,1)$. $N_r$ is the number of solutions.

**Theorem R.** There are $C,c>0$ depending only on $K$ and $\mathcal K$ such that $\mathbb P(N_r\ne1)\le Ce^{-cS}$ for all $S\ge2$ and all $r$ with $\nu_S\in\mathcal K$.

**Corollary (many culling plans at once).** Let $\mathcal R_S$ be a set of at most $e^{cS/2}$ vectors $r$ with $\nu_S\in\mathcal K$, chosen independently of $G$. With probability at least $1-Ce^{-cS/2}$, $x=(r+KGx)_+$ has exactly one solution for every $r\in\mathcal R_S$ simultaneously. (Union bound.)

If $\nu_S\to\nu\ne\delta_0$ weakly with second moments, Theorem R applies with $\mathcal K=\{\nu\}\cup\{\nu_S:\nu_S\ne\delta_0\}$, for all $S$ with $r^S\ne0$.

## 1. Degree

UG Lemma 2 concerns $x=(sKGx)_+$ and does not contain $r$. In UG Lemma 3 put $F_s(x)=x-(r+sKGx)_+$; $F_0(x)=x-r$ has degree 1. $x=0$ is not a solution, since some $r_i>0$. If $A$ supports a solution, $x_A=M_A^{-1}r_A\ne0$, so $r_A\ne0$; for $i\notin A$ the variable $r_i+K\sum_{j\in A}G_{ij}x_j$ is a nondegenerate Gaussian given $G_{AA}$, also if $r_i=0$. The rest is unchanged: $N_r=1+2N_-$ off $\mathcal H$ and a null set.

## 2. Exact formula

Only $A$ with $r_A\ne0$ matter. In the change of variables $\mathbf 1$ is replaced by $r_A$: $m_1=(r_A-\sum_{j\ge2}x_jm_j)/x_1$, with the same Jacobian. $M_Ax\sim N(x,K^2qI)$ is evaluated at $r_A$, and for $i\notin A$ the probability is $\Phi(-r_iu)$, $u=1/(K\sqrt q)=R/|x|$. With $e=r_A/|r_A|$, $M\omega=(|r_A|/|x|)e$ and $\det M=(|r_A|/|x|)\det(V'^TU'-KV'^TG_{AA}U')$, $m(\omega)=e\cdot\omega\in(0,1]$ since $\omega>0$, $e\ge0$, $e\neq0$. So UG (7) becomes
$$\pi_A=|r_A|\int_0^\infty du\,\prod_{i\notin A}\Phi(-r_iu)\;R^{k-1}\int_{\Sigma_k}(2\pi)^{-k/2}e^{-|R\omega-ur_A|^2/2}\Delta(m(\omega))\,d\sigma(\omega),\tag{7'}$$
and $\pi_A=0$ for $k=1$. Here $|r_A|\le|r|\le C\sqrt S$.

## 3. Exponent

Let $J_A(u)$ be the integrand of (7') without $|r_A|$ and with $\Delta$ replaced by 1. As $r_A\cdot\omega\ge0$, the shell argument for UG (9) is unchanged and gives, for $\theta\in[-\frac12,\frac14]$,
$$J_A(u)\le Re^3e^{-\theta S/K^2}\prod_{i\in A}L_\theta(r_iu)\prod_{i\notin A}\Phi(-r_iu).$$
Summing over $|A|=k=\alpha S$, for every $z>0$ (the product below, expanded, contains each such term times $z^k$),
$$\sum_{|A|=k}J_A(u)\,e^{SD(K^2\alpha)}\le Re^3e^{S\,T_{\nu_S}(u,\alpha)},\qquad T_\nu=\min_{\theta\in[-\frac12,\frac14],\,z\in[\frac12,2]}T_{\nu,\theta,z},\tag{11'}$$
$$T_{\nu,\theta,z}(u,\alpha)=\mathbb E\log\big(\Phi(-\rho u)+zL_\theta(\rho u)\big)-\alpha\log z-\theta/K^2+D(K^2\alpha).$$
By UG (10), $|\log(\Phi(-s)+zL_\theta(s))|\le C(1+s^2)$ uniformly in $\theta,z$, and it is continuous. So $T_{\nu,\theta,z}(u,\alpha)$ is jointly continuous in $(\nu,\theta,z,u,\alpha)$, and $T_\nu(u,\alpha)$ in $(\nu,u,\alpha)$.

Let $F_\nu(u)=\mathbb E(g+\rho u)_+^2$. $F_\nu(0)=\frac12$, $F_\nu'(u)=2\mathbb E\rho(g+\rho u)_+>0$, $F_\nu\to\infty$. So $F_\nu(u)=1/K^2$ has exactly one solution $u^*>0$ (here $K<\sqrt2$ enters). Put $\alpha^*=\mathbb E\Phi(\rho u^*)$. As $\mathbb E(g+s)_+^2-\Phi(s)=s^2\Phi(s)+s\phi(s)$, $\beta^*=K^2\alpha^*<K^2F_\nu(u^*)=1$. $u^*,\alpha^*$ depend continuously on $\nu$, so on $\mathcal K$ they lie in compact subsets of $(0,\infty)$ and $[\frac12,1)$, and $\beta^*$ is bounded away from 1.

**Lemma 4'.** $T_\nu\le0$, and $T_\nu<0$ except possibly at $(u^*,\alpha^*)$. There are $U_{\mathcal K},c_{\mathcal K}>0$ with $T_\nu(u,\alpha)\le-1-c_{\mathcal K}u^2$ for $u\ge U_{\mathcal K}$, $\nu\in\mathcal K$.

*Proof.* Let $\beta=K^2\alpha<2$.

*Case $\beta\le1$.* $D=0$, and $\theta=0$, $z=1$ gives $\mathbb E\log(\Phi(-\rho u)+\Phi(\rho u))=0$. This point is interior, so $T_\nu<0$ unless both derivatives vanish there. The one in $z$ is $\mathbb E\Phi(\rho u)-\alpha$; the one in $\theta$ is $\mathbb E[1\{g+\rho u>0\}(g+\rho u)^2]-1/K^2=F_\nu(u)-1/K^2$. Both vanish only at $(u^*,\alpha^*)$.

*Case $\beta>1$.* Take $\theta=(1-\beta)/2\in(-\frac12,0)$ and $z=\sqrt\beta\,z'$. By UG (10), $\sqrt\beta L_\theta(s)=e^{-\frac{s^2}2(1-\frac1\beta)}\Phi(s/\sqrt\beta)$. The remaining terms $-\frac\alpha2\log\beta-\theta/K^2+D(\beta)$ cancel as in UG (13). So
$$T_\nu\le\mathbb E\log\Big(\Phi(-\rho u)+z'e^{-\frac{\rho^2u^2}2(1-\frac1\beta)}\Phi(\rho u/\sqrt\beta)\Big)-\alpha\log z'.$$
If $u>0$, take $z'=1$: for $s\ge0$ the bracket is at most $\Phi(-s)+\Phi(s)=1$, strictly less for $s>0$, and $\mathbb P(\rho>0)>0$. If $u=0$, the right side is $\log\frac{1+z'}2-\alpha\log z'$, zero at $z'=1$ with derivative $\frac12-\alpha<0$, because $\alpha>1/K^2>\frac12$; so it is negative for some $z'>1$ close to 1 ($z=\sqrt\beta z'<2$).

*Large $u$.* Take $\theta=-\frac12$, $z=1$. The bracket is at most 1, and at most $\min(1,2e^{-s^2/4})$ at $s=\rho u$. By compactness there are $p,b>0$ with $\mathbb P(\rho\ge b)\ge p$ for all $\nu\in\mathcal K$ (otherwise some $\nu_j\in\mathcal K$ would converge to $\delta_0$). The logarithm is at most 0 everywhere and $D\le\frac12\log2$. So $T_\nu\le p(\log2-\frac{b^2u^2}4)+\frac1{2K^2}+\frac12\log2$. $\square$

## 4. $\mathbb EN_-$

Choose $\tau_1<1$ and $\mathsf r>0$ depending on $K,\mathcal K$ with $K^2(\alpha^*+\mathsf r)\le\tau_1^2$ and $\mathsf r\le\frac12\min(u^*,\alpha^*)$ for all $\nu\in\mathcal K$. Enlarge $U_{\mathcal K}$ so that $U_{\mathcal K}\ge u^*+\mathsf r$ on $\mathcal K$. $\mathcal V_\nu=\{|u-u^*|<\mathsf r,|\alpha-\alpha^*|<\mathsf r\}$. The set $\{(\nu,u,\alpha):\nu\in\mathcal K,u\le U_{\mathcal K},(u,\alpha)\notin\mathcal V_\nu\}$ is compact, so $T_\nu\le-\eta(K,\mathcal K)<0$ on it.

**(i) Outside $\mathcal V$.** As in UG, with $\Delta\le\sqrt ke^{SD}$ and $|r_A|\le C\sqrt S$: at most $CS^{5/2}(e^{-\eta S}+e^{-S})$.

**(ii) Inside $\mathcal V$, $m(\omega)\ge m_0$.** $m_0\in(0,1)$ is chosen in (iii). UG Lemma 1 with this $m_0$, $\tau_0=\tau_1$, $T_0=K$ gives $\Delta(m)\le\sqrt k(C_1e^{-c_1S})^{1/2}$. By (11') with $\theta=0$, $z=1$, $D=0$, $\sum_AJ_A(u)\le Re^3$.

**(iii) Inside $\mathcal V$, $m(\omega)<m_0$.** Here $\Delta\le\sqrt k$ and $u\ge u_0:=\frac12\min_{\mathcal K}u^*$.

*Sets with small total rate.* Let $b>0$ be as above, $\bar r_i=\min(r_i,b)$, so $\sum_i\bar r_i\ge pbS$. By the bound on $J_A$ with $\theta=0$, $\sum_{A:\sum_A r_i\le\epsilon S}J_A(u)\le Re^3\,\mathbb P(\sum_i\bar r_i\xi_i\le\epsilon S)$ with independent $\xi_i\in\{0,1\}$, $\mathbb P(\xi_i=1)=\Phi(r_iu)\ge\frac12$. With $\epsilon=pb/4$ the mean is at least $2\epsilon S$, and Hoeffding's inequality gives $e^{-2\epsilon^2S/b^2}$.

*Other sets.* $\sum_Ar_i>\epsilon S$. As $r_A\cdot\omega=|r_A|m(\omega)$, the part of $J_A(u)$ with $m<m_0$ is at most $Ze^{uR|r_A|m_0}$, with $Z$ the value of $J_A(u)$ without the factor $e^{uRr_A\cdot\omega}$. By Jensen and $\bar\omega\ge\sqrt{2/(\pi k)}$, $J_A(u)\ge Z\exp(uR\sum_Ar_i\sqrt{2/(\pi k)})\ge Ze^{0.79\,uR\epsilon\sqrt S}$. Let $C_2$ be such that $|r|\le C_2\sqrt S$ on $\mathcal K$, and $m_0=\min(\frac12,\frac{\epsilon}{4C_2})$. Then the part with $m<m_0$ is at most $J_A(u)e^{-\frac12uR\epsilon\sqrt S}\le J_A(u)e^{-c_2S}$, $c_2=\frac{u_0\epsilon}{2K}$, and $\sum_AJ_A\le Re^3$.

All contributions are at most $CS^{5/2}e^{-cS}$. With UG Lemma 2 and (4) this proves Theorem R. $\square$

## 5. Remarks

- $r=\mathbf 1$ is $\mathcal K=\{\delta_1\}$.
- The same first moment bound without the condition on $\det M$ shows that the solution has $|A|/S$ and $R/|x|$ within any fixed distance of $\alpha^*$, $u^*$ up to probability $e^{-cS}$. Here $\mathbb E|\det|\le\sqrt k\,e^{SD}$ is used, and $k=1$ is included with $\Delta=1$. For $\nu_S\to\nu$ the solution is, with probability tending to 1, the locally stable equilibrium of [local-stability.md](local-stability.md).
- Rates of both signs are not covered: $r\ge0$ is used in Sections 2, 3 and 4.
- Random $r$ independent of $G$ with $\nu_S\in\mathcal K$: condition on $r$. Culling that is set from the realized abundances is not covered.
