# Proof of Theorems 1 and 2

[1] is arXiv:2611.37887. Lemma and equation numbers of [1] refer to its version 1.

## 1. Setting and statements

### 1.1 Hypotheses

Let $\mathcal H$ be a finite-dimensional Hilbert space (bounded operators on a separable space work the same way;
only norm-analyticity is used). For $\omega>0$ put
$\mathcal N_\omega=\{t\in\mathbb C:\operatorname{dist}(t,[0,T])<\omega\}$.

**(A) Analyticity.** $H(t)=\sum_{a=1}^m H_a(t)$, where each $H_a:\mathcal N_\omega\to B(\mathcal H)$ is analytic,
$H_a(t)$ is Hermitian for real $t$, and $\|H_a(t)\|\le h_*$ for all $t\in\mathcal N_\omega$.

**(A') Derivative form.** $\|\partial_t^kH_a(t)\|\le k!\,\Lambda^k$ for all $k\ge0$, $t\in[0,T]$ (so $\|H_a(t)\|\le1$).
Then (A) holds with $\omega=1/(2\Lambda)$, $h_*=2$.: the Taylor series at any real $t_0$ converges for
$|t-t_0|<1/\Lambda$ with $\|H_a(t)\|\le\sum_k(\Lambda|t-t_0|)^k\le 2$ for $|t-t_0|\le1/(2\Lambda)$; the local
continuations agree on overlaps by the identity theorem since they agree on a real segment. Conversely (A) implies
$\|\partial_t^kH_a\|\le k!\,h_*\omega^{-k}$ on $[0,T]$ by Cauchy.

**Primitive.** $e^{-i\theta H_a(t')}$ can be applied for every $a$, real $\theta$ and real $t'\in[0,T]$.
Cost = number of such exponentials. Target: $U(T,0)=\mathcal T\exp(-i\int_0^TH(t)\,dt)$.

### 1.2 Constants

$f(s)=1-\exp(1-e^s)$, $g=f'=\exp(1+s-e^s)$, $\mu(s)=\exp(-e^s/4)$, $G=4e^{1/4}$,
$I_\mu=\int_0^\infty\mu=E_1(\tfrac14)<1.0444$, all as in [1]. $D=\{u\in\mathbb C:\operatorname{dist}(u,[0,\infty))\le\tfrac14\}$.

* (1.1) $|g(u)|\le G\mu(s)\le G$ for $|u-s|\le\frac14$, $s\ge0$. (Eq. (E22) of [1], a statement about $g$ only.)
* (1.2) $\operatorname{dist}(f(u),[0,1])\le c_1:=e^{1/4}$ for $u\in D$.: pick $s\ge0$ with $|u-s|\le\frac14$;
  $|f(u)-f(s)|\le|u-s|\sup|g|\le G/4$ on the segment, and $f(s)\in[0,1)$.: the true value is $c_1\approx0.253$
  and $\sup_D|g|\approx1.03$.
* $C_{\log}:=(m+1)/\ln\frac32$ (Lemma 10 of [1] with $m+1$ symbols), $r_0:=1/(64C_{\log})$, $\rho_0:=r_0/2$,
  $\rho_q:=\rho_0/q$, $R:=r_0/q$.

### 1.3 Theorems

**Theorem 2 (one interval, order $q$).** Let $\tilde H_a:\,f(D)^{\rm nbhd}\to B(\mathcal H)$, $a=1,\dots,m$, be analytic on a
neighbourhood of $\overline{f(D)}$, Hermitian on $[0,1]$, $h:=\sup_{a,\,t\in f(D)}\|\tilde H_a(t)\|$, and
$U=\mathcal T\exp(-i\int_0^1\tilde H)$. Let $q\ge2$, $0<\delta\le\rho_q$, and let $V_q(\delta)$ be the polygon circuit of
Section 2 with cutoffs (8.1). Put $x=2Gh$.

If $C_{\log}(x+x^3)\le q^2$, then with $A:=C_{\log}^3(x+x^3)$
   $$\|V_q(\delta)-U\|\le C\,A\,\rho_q^2\,(\delta/\rho_q)^{2q},\qquad A\rho_q^2\le 2^{-14},$$
   with an absolute constant $C$.
The number of exponentials is
$D_q(\delta)\le (2m-1)\Big[2q+\frac{s_{\rm cut}}{\delta}\big(\tfrac{4q}{\pi}\ln q+O(q)\big)\Big]$ with
$s_{\rm cut}=\ln\!\big(1+2q\ln\frac{\rho_q}{\delta}+\ln(4q)+2\ln\frac1{\rho_q}\big)$; at $\delta=\rho_q/2$ this is
$O(m^2q^2\log q\,\log(q+\log m))$. All exponentials are $e^{-i\theta\tilde H_a(t')}$ with real $\theta$, $t'\in(0,1)$.

**Theorem 1 (general).** Assume (A). For $0<\varepsilon<1$ there is an ordered product $V$ of exponentials
$e^{-i\theta H_a(t')}$ (real $\theta$ of either sign, real $t'\in[0,T]$), acting on $\mathcal H$ alone, with
$\|V-U(T,0)\|\le\varepsilon$ and
$$\#\text{exponentials}=O\Big(\big(1+T\,[\,\omega^{-1}+h_*\,m^{1/3}q^{-2/3}\,]\big)\;m^2q^2\log q\,\log(q+\log m)\Big),
\qquad q=\Theta\big(\sqrt m+\log\tfrac{1+T(\omega^{-1}+h_*m^{1/3})}{\varepsilon}\big).$$
Under (A') ($\omega^{-1}=2\Lambda$, $h_*=2$), for fixed $m$:
$$\boxed{\;O\big(\big[(1+T\Lambda)\,\ell^{2}+T\,\ell^{4/3}\big]\log^2\ell\big),\qquad \ell=\max\{2,\log\big((1+T(\Lambda+1))/\varepsilon\big)\}.\;}$$
For $T\Lambda\ge1$ or $T\ge\ell^{2/3}$ this is $O\big(T(\Lambda\ell^2+\ell^{4/3})\log^2\ell\big)$.
The implied constants are absolute (dependence on $m$ is displayed in the first formula).

For $\omega=\infty$ (time-independent $H$) the statement reduces to the scaling of Theorem 1 of [1], with a
slightly different circuit (midpoint weights $\delta g(\mu_k)$ instead of $f((k+1)\delta)-f(k\delta)$, no tail stage)
and without the commutator prefactor $\alpha J$.

---


## 2. Construction

Work on one interval, rescaled to physical time $[0,1]$, with generators $\tilde H_a$ (Section 9 does the
rescaling). Define the analytic operator functions on $D$
$$M_a(u)=-i\,g(u)\,\tilde H_a(f(u)),\qquad M(u)=\sum_aM_a(u).$$
By the substitution $t=f(s)$, $U=\mathcal T\exp\int_0^\infty M(s)\,ds$.

**Frozen Strang stage.** With $(a_1,\dots,a_{2m-1})=(1,\dots,m-1,m,m-1,\dots,1)$,
$(\beta_i)=(\tfrac12,\dots,\tfrac12,1,\tfrac12,\dots,\tfrac12)$ (so $\sum_{i:a_i=a}\beta_i=1$, $\sum_i\beta_i=m$),
$$S^{\rm fr}(u;\delta)=\prod_{i=1}^{2m-1}\exp\big(\delta\beta_iM_{a_i}(u)\big)
\quad\text{(palindromic)},\qquad S_s(\delta):=S^{\rm fr}\big(s+\tfrac\delta2;\delta\big).$$
For real $s,\delta$: $S_s(\delta)$ is a product of $2m-1$ exponentials
$\exp(-i\,\delta\beta_ig(\mu)\,\tilde H_{a_i}(f(\mu)))$, $\mu=s+\delta/2$, i.e. allowed primitives at the single physical
time $t'=f(\mu)$ with durations $\delta\beta_ig(\mu)>0$. *Symmetry*: the stage over $[s,s+\delta]$ traversed
backwards is $S^{\rm fr}(\mu;-\delta)=S^{\rm fr}(\mu;\delta)^{-1}$ (palindrome, negated exponents).

**Circuits.** $Q_r(\delta)=S_{(r-1)\delta}(\delta)\cdots S_{\delta}(\delta)S_0(\delta)$ ($r$ stages, **no tail stage**),
$Q_\infty(\delta)=\lim_rQ_r(\delta)$, and the polygon circuit
$$V_q(\delta)=\prod_{j=1}^{2q-1}Q_{r_j}(\delta_j)^{(-1)^{j+1}},\qquad\delta_j=\delta\sin\frac{\pi j}{2q}.$$
$Q_r(\delta)^{-1}$ is the reversed product with negated durations, hence again a product of primitives with the same
count. No ancilla, no controlled operation; all classical data ($f$, $g$ at midpoints) are computed offline.

---


## 3. Formal even expansion (replacement of Lemma 9 of [1])

### 3.1 Clock operators

On functions $\Psi(s)$ with values in $\mathcal H$ put
$$X_0=-\partial_s,\qquad X_a=M_a(s)\ \ (a=1,\dots,m,\ \text{multiplication operators}),\qquad\sum_{a=0}^mX_a=-\partial_s+M(s).$$
$(e^{hX_0}\Psi)(s)=\Psi(s-h)$ and $(e^{hX_a}\Psi)(s)=e^{hM_a(s)}\Psi(s)$. Hence the symmetric product of the
$m+1$ symbols, with $X_0$ outermost,
$$\mathsf S_\delta=e^{\frac\delta2X_0}\Big[\prod_{i=1}^{2m-1}e^{\delta\beta_iX_{a_i}}\Big]e^{\frac\delta2X_0},
\qquad(\mathsf S_\delta\Psi)(s+\delta)=S^{\rm fr}\big(s+\tfrac\delta2;\delta\big)\Psi(s)=S_s(\delta)\Psi(s).\tag{3.1}$$ (shift by $\delta/2$, multiply at the midpoint, shift by $\delta/2$). Iterating,
$(\mathsf S_\delta^k\Psi)(k\delta)=Q_k(\delta)\Psi(0)$. This is the role of Eqs. (E12)–(E14) of [1]; the difference is
that [1] distributes the clock over the generators ($X_a=b_a\partial_s-ig(s)H_a$), which for time-dependent $H_a$ would
turn each factor into a time-ordered exponential of $H_a(\cdot)$ alone, not an allowed primitive (see Remark 3.4).

Commutators: for multiplication operators $Y(s)$,
$$[X_0,Y]=-Y',\qquad[Y,X_0]=Y',\qquad[X_0,X_0]=0,\tag{3.2}$$
so every nested commutator of at least two symbols is a multiplication operator (possibly zero). This is Eq. (E16)
of [1] with $c\in\{-1,0\}$.

### 3.2 The logarithm

Let $p_\ell(x_0,\dots,x_m)$ be the coefficients of the formal logarithm of the symmetric $(m+1)$-symbol Strang product,
$\log\big(e^{\delta x_0/2}\cdots e^{\delta x_m}\cdots e^{\delta x_0/2}\big)=\sum_{\ell\ge1}\delta^\ell p_\ell$.

* $p_1=\sum_ax_a$, $p_\ell=0$ for even $\ell$ (product is inverted by $\delta\to-\delta$), $p_\ell$ is a Lie polynomial.
  (Step 3 of the proof of Lemma 9 of [1]; pure free-algebra statement, any number of symbols.)
* $p_\ell=\sum_wc_w[[\cdots[y_1,y_2],y_3],\dots,y_\ell]$ over words $w=y_1\cdots y_\ell$ in $x_0,\dots,x_m$ with
  $\sum_w|c_w|\le C_{\log}^\ell/\ell$. (Lemma 10 of [1] with $m+1$ symbols; its proof only uses that the total
  exponent is $(m+1)\delta$ when all symbols are set to 1.)

Define, for odd $\ell\ge3$, the multiplication operators
$$K^{[\ell]}(s):=p_\ell(X_0,X_1,\dots,X_m)(s),\qquad
L_q(s,\delta)=M(s)+K_q(s,\delta),\quad K_q=\sum_{j=1}^{q-1}\delta^{2j}K^{[2j+1]}(s).$$
By (3.2) each $K^{[\ell]}$ is a real linear combination of nested commutators of the $M_a$ and their $s$-derivatives;
it is analytic on $D$ and anti-Hermitian for real $s$ (commutators and derivatives of anti-Hermitian functions of real
$s$ with real coefficients). Example ($m$ arbitrary), from $\log e^{x/2}e^ye^{x/2}=x+y-\frac1{24}[x,[x,y]]-\frac1{12}[y,[x,y]]+\dots$
with $x=X_0$, $y=\log(\text{inner product})$:
$$K^{[3]}(s)=p_3^{\rm Strang}(M_1,\dots,M_m)(s)-\tfrac1{24}M''(s)+\tfrac1{12}[M(s),M'(s)].\tag{3.3}$$
The term $-\frac1{24}\delta^2M''$ is the midpoint-quadrature defect; it has commutator degree one and does not vanish
for commuting generators.: with (3.3), stage minus comparison evolution scales as $\delta^5$.

### 3.3 Lemma 9' (stage matching)

Let $\Omega(s_1,s_0;\delta)$ be the evolution under $L_q(\cdot,\delta)$ from $s_0$ to $s_1$ (for complex endpoints in a
disc $\{|u-s|\le\frac18\}$: along the straight segment), $\Omega_{q,s}(\delta)=\Omega(s+\delta,s;\delta)$.

> **Lemma 9'.** For every $q\ge2$ and $s\ge0$: $S_s(\delta)-\Omega_{q,s}(\delta)=O(\delta^{2q+1})$ as $\delta\to0$, and both
> sides are analytic in $\delta$ for $|\delta|\le\frac18$.

*Proof.* Fix $s_*\ge0$. Let $\mathfrak A$ be the algebra of formal power series $\sum_n\delta^nT_n$ whose
coefficients $T_n$ are differential operators $\sum_{j\le j(n)}A_{n,j}(s)\partial_s^j$ with $A_{n,j}$ germs at $s_*$ of
analytic $B(\mathcal H)$-valued functions. It is complete for the $\delta$-adic filtration, so $\exp$ and $\log$ are
defined on $\delta\mathfrak A$ and $1+\delta\mathfrak A$ and are mutually inverse; the map $x_a\mapsto X_a$ extends to a
filtered homomorphism from formal series in $\delta$ over the free algebra. Hence, in $\mathfrak A$,
$$\widehat{\mathsf S}:=e^{\frac\delta2X_0}\prod_ie^{\delta\beta_iX_{a_i}}e^{\frac\delta2X_0}
=\exp\Big(\delta(-\partial_s+M)+\sum_{\ell\ge3\text{ odd}}\delta^\ell K^{[\ell]}\Big),\qquad
\widehat{\mathsf S}_q:=\exp\big(\delta(-\partial_s+L_q(s,\delta))\big),$$
and the two logarithms differ by $O(\delta^{2q+1})$, so $\widehat{\mathsf S}-\widehat{\mathsf S}_q\in\delta^{2q+1}\mathfrak A$.

*Claim A.* For an analytic germ $\Psi$, $(s,\delta)\mapsto S^{\rm fr}(s-\frac\delta2;\delta)\Psi(s-\delta)$ is jointly
analytic near $(s_*,0)$ and its Taylor series in $\delta$ is $\widehat{\mathsf S}\Psi$. Indeed each factor acts as
$\Psi\mapsto\Psi(\cdot-\delta/2)$ or $\Psi\mapsto e^{\delta\beta M_a(\cdot)}\Psi$; give the $2m+1$ factors independent
parameters $\delta_1,\dots,\delta_{2m+1}$. The composed map is jointly analytic in $(s,\delta_1,\dots)$; its Taylor
coefficients in each $\delta_i$ are given by the corresponding formal exponential (Taylor's theorem for the shift, the
exponential series for the multiplication), and differential operators in $s$ commute with taking Taylor coefficients
in the other parameters. Restricting the convergent multi-series to the diagonal $\delta_i=\delta$ gives the product
in $\mathfrak A$.

*Claim B.* For an analytic germ $\Psi$, $(s,\delta)\mapsto\Omega(s,s-\delta;\delta)\Psi(s-\delta)$ is jointly analytic and
its Taylor series is $\widehat{\mathsf S}_q\Psi$. Use two parameters:
$W(\tau,\epsilon)\Psi(s):=\Omega^{\epsilon}(s,s-\tau)\Psi(s-\tau)$ with generator $L_q(\cdot,\epsilon)$. With
$\partial_r\Omega(s,r)=-\Omega(s,r)L(r)$ and $\partial_s\Omega(s,r)=L(s)\Omega(s,r)$,
$$\partial_\tau(W\Psi)(s)=\Omega(s,s-\tau)\big[L(s-\tau)\Psi(s-\tau)-\Psi'(s-\tau)\big]=\big(-\partial_s+L(s,\epsilon)\big)(W\Psi)(s).$$
So $\partial_\tau^nW\Psi|_{\tau=0}=(-\partial_s+L_q(s,\epsilon))^n\Psi$; $W\Psi$ is jointly analytic in $(s,\tau,\epsilon)$
(analytic dependence of linear ODE solutions on endpoints and parameters; $L_q$ is polynomial in $\epsilon$). Restricting
the double Taylor series to $\tau=\epsilon=\delta$ gives $\exp(\delta(-\partial_s+L_q(s,\delta)))\Psi$.

Take $\Psi\equiv v$ constant. Then $A(s,\delta):=S^{\rm fr}(s-\frac\delta2;\delta)-\Omega(s,s-\delta;\delta)$ is jointly
analytic with all $\delta$-Taylor coefficients of order $\le2q$ vanishing identically in $s$ near $s_*$, so
$A(s,\delta)=\delta^{2q+1}B(s,\delta)$ with $B$ analytic, and $S_s(\delta)-\Omega_{q,s}(\delta)=A(s+\delta,\delta)=O(\delta^{2q+1})$.
Analyticity for $|\delta|\le\frac18$: $M_a$, $K^{[\ell]}$ are analytic on $\{|u-s|\le\frac14\}$. $\square$

Compared with [1]: Steps 1–4 of the proof of Lemma 9 are replaced by the above (the formal-to-analytic passage, which [1]
states in two sentences, is written out); **Step 5 of [1] (corrections have commutator degree $\ge3$) is false here and
is not used.**

**Remark 3.4 (variant with exact single-generator flows).** If every $H_a(t)$ commutes with itself at different
times (e.g. $H_a(t)=c_a(t)h_a$, or a layer $\sum_Sc_S(t)P_S$ with disjoint supports), the construction of [1] applies
literally with $X_a=b_a\partial_s-ig(s)H_a(f(s))$: each factor is $\exp(-i\int H_a)$ over the physical step, a single
exponential (a single layer). Lemma 9' holds with the same proof, the degree-one corrections cancel, the degree-two
ones need not. Any qubit Hamiltonian can be brought to this form by a Pauli expansion at the cost of a larger $m$.; not used below.

---


## 4. Bounds on the corrections (replacement of Lemma 11 of [1], norm version)

> **Lemma 11'.** Let $h=\sup_{a,t\in f(D)}\|\tilde H_a(t)\|$, $x=2Gh$. For odd $\ell\ge3$, $s\ge0$, $|u-s|\le\frac18$:
> $$\|K^{[\ell]}(u)\|\le\frac{C_{\log}^\ell}{\ell}\ \max_{1\le d\le\ell}(8\ell)^{\ell-d}\,\tfrac12x^{d}\ \mu(s).\tag{4.1}$$
> If moreover $x\le16q$ and $\ell\le2q-1$:
> $$\|K^{[\ell]}(u)\|\le576\,C_{\log}^3\,(x+x^3)\,(32C_{\log}q)^{\ell-3}\,\mu(s).\tag{4.2}$$

*Proof.* Fix a word $y_1\cdots y_\ell$ and let $Y_n$ be the left-nested commutator of its first $n$ letters.
Let $h_c=1/(8\ell)$, $r_n=\frac14-(n-1)h_c$, so $r_\ell\ge\frac18$ (the shrinking discs of Step 2 of the proof of
Lemma 11 of [1]). Let $d_n$ be the number of letters $\ne X_0$ among the first $n$. Claim: if $Y_n\ne0$ and $d_n\ge1$,
$$\sup_{|u-s|\le r_n}\|Y_n(u)\|\le(8\ell)^{n-d_n}\,(Gh)\,(2Gh)^{d_n-1}\mu(s).$$
$n=1$, $y_1=X_a$: $\|M_a(u)\|\le|g(u)|\,h\le Gh\mu(s)$ on the disc of radius $\frac14$ by (1.1).
$y_1=X_0$: then $y_2=X_a$ (else $Y_2=0$) and $Y_2=-M_a'$, bounded by Cauchy on a circle of radius $h_c$ by
$8\ell\cdot Gh\mu(s)$ on the disc of radius $r_2$. Step $n\to n+1$ with $y_{n+1}=X_0$: $Y_{n+1}=Y_n'$ by (3.2), Cauchy
gives the factor $8\ell$ and shrinks the radius by $h_c$. Step with $y_{n+1}=X_a$:
$\|[Y_n,M_a]\|\le2\|M_a\|\|Y_n\|\le2Gh\|Y_n\|$. This proves the claim; since $d_\ell\ge1$ for every nonzero term and
$\sum|c_w|\le C_{\log}^\ell/\ell$, (4.1) follows.

For (4.2) use $\ell\le2q$, $x\le16q$, and $\ell^2\le9\cdot2^{\ell-3}$, $\ell\le3\cdot2^{\ell-3}$ for $\ell\ge3$:
$d=1$: $(8\ell)^{\ell-1}x=64\ell^2(8\ell)^{\ell-3}x\le576\,(32q)^{\ell-3}x$;
$d=2$: $(8\ell)^{\ell-2}x^2\le24\,(32q)^{\ell-3}x^2$;
$d\ge3$: $(8\ell)^{\ell-d}x^d\le x^3(16q)^{\ell-3}(x/16q)^{d-3}\le x^3(16q)^{\ell-3}$.
With $x^2\le x+x^3$ the maximum is at most $576(x+x^3)(32q)^{\ell-3}$; multiply by $\frac12C_{\log}^\ell/\ell$. $\square$

> **Corollary 4.1.** Assume $x\le16q$. Let $A=C_{\log}^3(x+x^3)$, $0<r\le R=r_0/q$, $|\delta|\le r$, $s\ge0$, $|u-s|\le\frac18$. Then
> $$\|K_q(u,\delta)\|\le768\,A\,r^2\mu(s),\qquad r\,\|\partial_\delta K_q(u,\delta)\|\le2048\,A\,r^2\mu(s).\tag{4.3}$$

*Proof.* $|\delta|^{\ell-1}\|K^{[\ell]}\|\le576Ar^2\mu(s)(32C_{\log}qr)^{\ell-3}\le576Ar^2\mu(s)2^{-(\ell-3)}$; sum over odd
$\ell\ge3$: $\sum_{j\ge0}4^{-j}=\frac43$, and with the extra factor $\ell-1$: $\sum_{j\ge0}(2+2j)4^{-j}=\frac{32}9$. $\square$

This is Eq. (E41) of [1] with $\alpha J$ replaced by $A$. How the time derivatives of $H$ enter: only through the
Cauchy factor $8\ell$ per clock commutator, on discs of radius $\le\frac14$ in the $u$-plane, which is why $\tilde H_a$
must be analytic and bounded on $f(D)$, a $c_1$-neighbourhood of the rescaled physical interval.

**Consequences for $\Omega_q$ (Lemma 8 of [1], properties 1 and 2).** **[proved, same argument as Appendix E 4 a of [1]]**
For real $s$, (4.1) gives $\|L_q(s,\delta)\|\le C(q,h,m,|\delta|)\mu(s)$ with $\mu$ integrable, so
$\Omega_q(\delta):=\mathcal T\exp\int_0^\infty L_q(s,\delta)ds$ exists for every complex $\delta$ and is entire; $L_q$ and the
endpoints are unchanged under $\delta\to-\delta$, so $\Omega_q$ is even; $\Omega_q(0)=\mathcal T\exp\int_0^\infty M=U$. Hence
$$\Omega_q(\delta)U^{-1}=F(\delta^2),\qquad F\ \text{entire},\ F(0)=I,$$
and $\Omega_q(\delta)$ is unitary for real $\delta$ ($L_q$ anti-Hermitian). $F$ depends on $q$; that is harmless since all
vertices of one polygon use the same $q$.

---


## 5. One stage (replacement of Appendix E 4 c, Steps 1–2 of [1]), norm hypothesis

Fix $s\ge0$; $S(\delta)=S_s(\delta)$, $\Omega(\delta)=\Omega_{q,s}(\delta)$, $P_s=S^{-1}\Omega$. As in Eq. (E32)–(E35) of [1],
$\partial_\delta P_s=S^{-1}\Phi\,\Omega$ with
$$\Phi=\underbrace{K_q(s+\delta,\delta)}_{\Phi_{\rm end}}
+\underbrace{\int_s^{s+\delta}\Omega(s+\delta,s')\,\partial_\delta K_q(s',\delta)\,\Omega(s+\delta,s')^{-1}ds'}_{\Phi_{\rm gen}}
+\underbrace{M(s+\delta)-(\partial_\delta S)S^{-1}}_{\Phi_{\rm Str}}.\tag{5.1}$$: $(\partial_\delta\Omega)\Omega^{-1}=L_q(s+\delta,\delta)+\Phi_{\rm gen}$ (moving endpoint plus Duhamel; identical to
Eq. (E34) of [1]). New: the large term $M(s+\delta)$ no longer cancels identically against the stage; it is kept in
$\Phi_{\rm Str}$. $\Phi$ is analytic for $|\delta|\le\rho_q$ and, by Lemma 9', $\Phi=O(\delta^{2q})$.

> **Lemma 5.1.** Assume $C_{\log}(x+x^3)\le q^2$. Then $\sup_{|\delta|\le\rho_q}\|\Phi(\delta)\|\le C_\Phi A\rho_q^2\mu(s)$,
> $C_\Phi$ absolute.

*Proof.* The hypothesis gives $x\le q^{2/3}\le16q$ (if $x\ge1$ then $x^3\le q^2$), so Corollary 4.1 applies with
$r=\rho_q$; also $\rho_q\le1/256$, so all points $s+t\delta$ lie in $\{|u-s|\le\frac1{16}\}$.

*$\Phi_{\rm end}$*: $\le768A\rho_q^2\mu(s)$ by (4.3).

*$\Phi_{\rm gen}$*: on the segment the generator in $t\in[0,1]$ is $\delta L_q(s+t\delta,\delta)$ with norm
$\le\rho_q(mGh+768A\rho_q^2)$. Now $mGh\rho_q=\frac{m}{C_{\log}}\frac{x}{256q}\le1$ and
$768A\rho_q^3=768\,C_{\log}^3(x+x^3)/(128^3C_{\log}^3q^3)\le1$, so $\|\Omega(s+\delta,s')^{\pm1}\|\le e^2$ and
$\|\Phi_{\rm gen}\|\le e^4\rho_q\sup\|\partial_\delta K_q\|\le e^4\,2048A\rho_q^2\mu(s)$.

*$\Phi_{\rm Str}$*: write $S=E_{2m-1}\cdots E_1$, $E_j=e^{Z_j}$, $Z_j=\delta\beta_jM_{a_j}(\mu)$, $\mu=s+\delta/2$,
$\partial_\delta Z_j=\beta_jN_j$, $N_j=M_{a_j}(\mu)+\frac\delta2M'_{a_j}(\mu)$. Then
$$(\partial_\delta S)S^{-1}=\sum_j\beta_j\ \mathrm{Ad}_{E_{2m-1}}\cdots\mathrm{Ad}_{E_{j+1}}\int_0^1\mathrm{Ad}_{e^{yZ_j}}N_j\,dy
=\sum_j\beta_j\sum_{n_{2m-1},\dots,n_j\ge0}\Big[\prod_{i>j}\frac{\mathrm{ad}_{Z_i}^{n_i}}{n_i!}\Big]\frac{\mathrm{ad}_{Z_j}^{n_j}}{(n_j+1)!}N_j .$$
Group by $n=\sum n_i$. Cauchy on circles of radius $\frac1{16}$ (inside $\{|u-s|\le\frac18\}$):
$\|M_a'(\mu)\|\le16Gh\mu(s)$, $\|M''(v)\|\le512\,mGh\mu(s)$ for $|v-s|\le\frac1{16}$, hence $\|N_j\|\le2Gh\mu(s)$.

- $n=0$: $\sum_j\beta_jN_j=M(\mu)+\frac\delta2M'(\mu)$ (because $\sum_{i:a_i=a}\beta_i=1$). Taylor:
  $\|M(\mu+\frac\delta2)-M(\mu)-\frac\delta2M'(\mu)\|\le\frac{|\delta|^2}{8}\sup\|M''\|\le64\,mGh\,\rho_q^2\mu(s)$.
- $n=1$: $\sum_j\beta_j[\sum_{i>j}Z_i+\frac12Z_j,N_j]
  =\delta\sum_{i>j}\beta_i\beta_j[M_{a_i},M_{a_j}](\mu)+\frac{\delta^2}2\sum_j\beta_j[\sum_{i>j}\beta_iM_{a_i}+\frac12\beta_jM_{a_j},M_{a_j}'](\mu)$.
  The first sum vanishes: the involution $(i,j)\mapsto(2m-j,2m-i)$ of $\{i>j\}$ preserves $\beta_i\beta_j$ and swaps the two
  entries of the commutator; fixed pairs have $a_i=a_j$. (This is the second-order property of Strang.) The second sum has
  norm $\le\frac{|\delta|^2}2\cdot m\cdot2(mGh)(16Gh\mu(s))=16m^2G^2h^2\rho_q^2\mu(s)$.
- $n\ge2$: $\|\mathrm{ad}_{Z_i}\|\le2|\delta|\beta_iGh$, multinomial sum:
  $\le\sum_j\beta_j\|N_j\|(2m|\delta|Gh)^n/n!\le2mGh\mu(s)(2mGh\rho_q)^n/n!$; since $2mGh\rho_q\le1$ the sum over $n\ge2$ is
  $\le2mGh\mu(s)(2mGh\rho_q)^2$.

Total $\|\Phi_{\rm Str}\|\le C(mx+m^2x^2+m^3x^3)\rho_q^2\mu(s)\le3CA\rho_q^2\mu(s)$ since $m\le C_{\log}$ and $x^2\le x+x^3$. $\square$

> **Corollary 5.2 (stage error).** Under the same hypothesis, for $0\le\delta\le\rho_q$:
> $\|S_s(\delta)-\Omega_{q,s}(\delta)\|\le\dfrac{C_\Phi A\rho_q^3}{2q+1}\mu(s)(\delta/\rho_q)^{2q+1}$.

*Proof.* (Lemma 12 of [1]) with $P=P_s$ (unitary for real $\delta$, $P_s(0)=I$, $\|\partial_\delta P_s\|=\|\Phi\|$ on the
real axis), $\Psi=\Phi$ analytic on $|\delta|\le\rho_q$, vanishing to order $2q$, $M=C_\Phi A\rho_q^2\mu(s)$, $R=\rho_q$,
$k=2q+1$. Lemma 12 is a maximum-principle statement and uses nothing about the Hamiltonian. $\square$

---


## 6. Full sweep and cutoff

> **Lemma 8' (property 3).** Under $C_{\log}(x+x^3)\le q^2$, for $0<\delta\le\rho_q$: $Q_\infty(\delta)$ exists, is unitary, and
> $$\|Q_\infty(\delta)-\Omega_q(\delta)\|\le\frac{2.1\,C_\Phi A\rho_q^2}{2q+1}(\delta/\rho_q)^{2q}.$$

*Proof.* Existence: see Lemma 7' below. Telescoping over unitary factors,
$\|Q_r(\delta)-\Omega(r\delta,0;\delta)\|\le\sum_{k<r}\|S_{k\delta}(\delta)-\Omega_{q,k\delta}(\delta)\|$; let $r\to\infty$
($\Omega(r\delta,0)\to\Omega_q(\delta)$ because $\|L_q\|\le C\mu$ is integrable). $\mu$ is decreasing, so
$\sum_{k\ge0}\mu(k\delta)\le1+I_\mu/\delta\le2.1/\delta$ for $\delta\le1$; insert Corollary 5.2. $\square$

> **Lemma 7' (cutoff, no tail stage).** Let $h_{\mathbb R}=\max_a\sup_{t\in[0,1]}\|\tilde H_a(t)\|\le h$. For $\delta>0$, $r'>r\ge0$:
> $\|Q_{r'}(\delta)-Q_r(\delta)\|\le2mh_{\mathbb R}\tau_r$ with $\tau_r=1-f(r\delta)=\exp(1-e^{r\delta})$. Hence
> $Q_\infty(\delta)=\lim Q_r(\delta)$ exists, is unitary, and $\|Q_r(\delta)-Q_\infty(\delta)\|\le2mh_{\mathbb R}\tau_r$. If
> $r\ge\ln(1+\ln(1/\eta))/\delta$ then $\tau_r\le\eta$.

*Proof.* Each stage is a product of unitaries $e^{-i\theta_iH_i}$ with $\sum_i\theta_i\|H_i\|\le\delta g(\mu_k)mh_{\mathbb R}$,
so $\|S_{k\delta}(\delta)-I\|\le\delta g(\mu_k)mh_{\mathbb R}$, $\mu_k=(k+\frac12)\delta$. As $g'=(1-e^s)g\le0$ on $[0,\infty)$,
$\delta g(\mu_k)\le2\int_{k\delta}^{\mu_k}g\le2[f((k+1)\delta)-f(k\delta)]$, so $\sum_{k\ge r}\delta g(\mu_k)\le2\tau_r$. Telescoping over
unitaries gives the Cauchy bound. $\square$

This replaces Lemma 7 of [1]. The bound is first order in $\tau_r$ instead of third order with prefactor $\alpha J$, and the
tail stage is dropped. Because $\tau_r$ is double-exponentially small in $r\delta$, the cost changes only by an additive
$O(1)$ in $s_{\rm cut}$ (Section 8). The order-of-limits warning of [1] (Part 3 of its Appendix B) applies unchanged: at fixed
$r$, $\delta\to0$ gives $Q_r\to I$, not $U$; the comparison evolution is needed for the same reason.

---


## 7. Polygon remainder (replacement of Lemma 13 of [1]), norm hypothesis

$V_q^\Omega(\delta)=\prod_j\Omega_q(\delta_j)^{(-1)^{j+1}}$, $z=\delta^2$, $c_j=\sin^2\frac{\pi j}{2q}$,
$\Gamma(z)=V_q^\Omega(\delta)U^{-1}=\prod_jF(c_jz)^{(-1)^{j+1}}$.

* $\Gamma(z)=I+O(z^q)$. (Lemma 1 of [1]; it holds for any formal power series $F$ with $F(0)=I$, which Section 4
  provides. No property of the Hamiltonian enters.)

> **Lemma 13'.** Under $C_{\log}(x+x^3)\le q^2$ and $0<\delta\le\rho_q$:
> $\|V_q^\Omega(\delta)-U\|\le803\,A\,\rho_q^2(\delta/\rho_q)^{2q}$.

*Proof.* Let $U(t_1,t_0)$ be the exact evolution of $\tilde H$ and
$\mathcal R(s)=U(1,f(s))\,\Omega(s,0;\delta)\,U(1,0)^{-1}$, so $\mathcal R(0)=I$, $\mathcal R(\infty)=F(\delta^2)$. Since
$\partial_sU(1,f(s))=U(1,f(s))\,(+i g(s)\tilde H(f(s)))=-U(1,f(s))M(s)$ and $\partial_s\Omega=(M+K_q)\Omega$,
$$(\partial_s\mathcal R)\mathcal R^{-1}=U(1,f(s))\,K_q(s,\delta)\,U(1,f(s))^{-1}=:\mathcal G(s,\delta^2).$$
(This is Eq. (F6) of [1] with $e^{-i[1-f(s)]H}$ replaced by the time-ordered $U(1,f(s))$; that is the only change.)
$\mathcal G(s,z)$ is polynomial in $z$, and $U(1,f(s))$ is unitary ($s$ real), so for $|z|\le R^2$, by (4.3) with
$r=R\sqrt{c_j}$: $\|\mathcal G(s,c_jz)\|=\|K_q(s,\sqrt{c_jz})\|\le768A\,c_jR^2\mu(s)$. $F(c_jz)^{\pm1}$ is the (anti-)time-ordered
exponential of $\pm\mathcal G(\cdot,c_jz)$, hence analytic on the disc, and $\Gamma$ is a concatenation of $2q-1$ such
evolutions with total integrated generator norm
$$b\le768AR^2I_\mu\sum_jc_j=768\,I_\mu\,A\,R^2q\le803\,A\,r_0^2/q\le q/5,$$
using $\sum_{j=1}^{2q-1}c_j=q$ and $Ar_0^2=C_{\log}(x+x^3)/4096\le q^2/4096$. So $\sup_{|z|\le R^2}\|\Gamma(z)-I\|\le be^b$. By
the maximum principle applied to $(\Gamma(z)-I)/z^q$ (Eq. (E30) of [1]),
$\|\Gamma(z)-I\|\le be^b(|z|/R^2)^q$. With $z=\delta^2$, $R=2\rho_q$:
$be^b(\delta/R)^{2q}\le803A\rho_q^2\cdot\big[4q\,e^{q/5}4^{-q}\big](\delta/\rho_q)^{2q}$ and $4qe^{q/5}4^{-q}\le1$ for $q\ge2$. $\square$

The condition $A R^2q=O(q)$, i.e. $x^3\lesssim q^2$, is the same origin of the power $q^{2/3}$ as in [1]
($\lambda^3/q^2=O(1)$).

---


## 8. Proof of Theorem 2, part 1

Cutoffs: $\eta:=\rho_q^2(\delta/\rho_q)^{2q}/(4q)$,
$$s_{\rm cut}=\ln\big(1+\ln(1/\eta)\big),\qquad r_j=\lceil s_{\rm cut}/\delta_j\rceil.\tag{8.1}$$
Unitary telescoping (all factors unitary for real steps, $\|X^{-1}-Y^{-1}\|=\|X-Y\|$), as Eq. (B7) of [1]:
$$\|V_q-U\|\le\sum_j\|Q_{r_j}(\delta_j)-Q_\infty(\delta_j)\|+\sum_j\|Q_\infty(\delta_j)-\Omega_q(\delta_j)\|+\|V_q^\Omega-U\|.$$
First sum $\le(2q-1)2mh\eta\le mh\rho_q^2(\delta/\rho_q)^{2q}\le A\rho_q^2(\delta/\rho_q)^{2q}$ (Lemma 7'; $mh\le mx\le A$).
Second sum $\le(2q-1)\frac{2.1C_\Phi A\rho_q^2}{2q+1}(\delta/\rho_q)^{2q}$ (Lemma 8', $\delta_j\le\delta$). Third: Lemma 13'.
Hence $\|V_q-U\|\le CA\rho_q^2(\delta/\rho_q)^{2q}$, and $A\rho_q^2=C_{\log}(x+x^3)/(128^2q^2)\le2^{-14}$.

Count: vertex $j$ uses $r_j$ stages of $2m-1$ exponentials;
$\sum_jr_j\le2q-1+\frac{s_{\rm cut}}\delta\sum_j\csc\frac{\pi j}{2q}$ and $\sum_j\csc\frac{\pi j}{2q}=\frac{4q}\pi\ln q+O(q)$
(Eq. (F20) of [1], a trigonometric sum). At $\delta=\rho_q/2=1/(256C_{\log}q)$:
$\ln(1/\eta)=2q\ln2+\ln(4q)+2\ln(128C_{\log}q)$, $s_{\rm cut}=O(\log q+\log\log m)$, so
$D_q=O(m\cdot mq\cdot q\log q\cdot\log(q+\log m))$ and the error is $\le CA\rho_q^24^{-q}\le C4^{-q}$. $\square$

---


## 9. Proof of Theorem 1: rescaling and balancing

Split $[0,T]$ into $M_{\rm int}$ intervals of length $\tau=T/M_{\rm int}$. On $[t_0,t_0+\tau]$ put
$\tilde H_a(y)=\tau H_a(t_0+\tau y)$; then $\mathcal T\exp(-i\int_0^1\tilde H)=U(t_0+\tau,t_0)$.

*Analyticity.* By (1.2), $t_0+\tau f(D)\subset\{t:\operatorname{dist}(t,[t_0,t_0+\tau])\le c_1\tau\}\subset\mathcal N_\omega$ if
$c_1\tau<\omega$. Choose $\tau\le\omega/(2c_1)$; then $\tilde H_a$ is analytic on a neighbourhood of $\overline{f(D)}$ with
$h\le\tau h_*$.

*Norm hypothesis.* $x=2G\tau h_*$. Let $x_q=(q^2/(2C_{\log}))^{1/3}$ and require $q^2\ge2C_{\log}$. If $x\le x_q$ then
$x+x^3\le\max(2,2x^3)\le q^2/C_{\log}$. So take
$$\tau_q=\min\Big\{\frac{\omega}{2c_1},\ \frac{x_q}{2Gh_*}\Big\},\qquad M_{\rm int}=\lceil T/\tau_q\rceil
\le1+T\Big[\frac{2c_1}{\omega}+\frac{2Gh_*(2C_{\log})^{1/3}}{q^{2/3}}\Big].$$
*Error.* Each interval: Theorem 2 at $\delta=\rho_q/2$, error $\le C_E4^{-q}$. Unitary telescoping over intervals
(Proposition 2 of [1], (unitarity only; the intervals are different circuits here but the same telescoping
applies)) gives total error $\le M_{\rm int}C_E4^{-q}$. Choose
$$q=\max\Big\{\lceil\sqrt{2C_{\log}}\rceil,\ \big\lceil\log_4\big(C_EM_{\rm int}^{(0)}/\varepsilon\big)\big\rceil\Big\},\qquad
M^{(0)}_{\rm int}:=1+T\big[2c_1\omega^{-1}+2Gh_*(2C_{\log})^{1/3}\big]\ge M_{\rm int},$$
which is explicit (no circularity: $M_{\rm int}^{(0)}$ does not depend on $q$).

*Cost.* $M_{\rm int}\cdot D_q=O\big((1+T[\omega^{-1}+h_*m^{1/3}q^{-2/3}])\,m^2q^2\log q\log(q+\log m)\big)$. Under (A'),
fixed $m$: $O\big((1+T\Lambda)q^2\log^2q+Tq^{4/3}\log^2q\big)$ with $q=\Theta(\log((1+T(\Lambda+1))/\varepsilon))$.

The circuit on $[t_0,t_0+\tau]$ consists of exponentials $\exp(\mp i\,\tau\delta_j\beta_ig(\mu)\,H_{a_i}(t_0+\tau f(\mu)))$ with real
midpoints $\mu$: real durations of either sign, real times in $[0,T]$. $\square$

**Polylog exponents.** $\Lambda$-part: $\log^2\cdot(\log\log)^2$, i.e. $2+o(1)$. Norm part: $4/3+o(1)$ as in [1].
Dependence on $m$ (not optimized): $m^2\Lambda$ and $m^{7/3}$ respectively; on $\Lambda$: linear.

---


## 11. Where [1] uses time independence, and what replaces it

| Place in [1] | Use of time independence / generator norms | Here |
|---|---|---|
| Lemma 1 | none | reused verbatim |
| Eq. (5): $S_2(\Delta)^rU^\dagger$ even with $\Delta$-independent coefficients | $H$ constant | not needed; replaced by evenness of $\Omega_q$ |
| Lemma 7 (cutoff), Eq. (E3) | Strang error $\propto\alpha J\tau^3$ for constant $H$; tail stage | Lemma 7': first-order bound, no tail stage |
| Lemma 9 Steps 1–2 | $X_a=b_a\partial_s-ig(s)H_a$; $e^{hX_a}$ = single exponential because $H_a$ is constant | $X_0=-\partial_s$ separate; frozen midpoint stage (3.1) |
| Lemma 9 Step 3 (BCH, oddness) | none (formal) | reused with $m+1$ symbols |
| Lemma 9 Step 4 | analyticity of the stage in $\delta$; "$f$ entire" | Lemma 9' with full proof; needs $H_a$ analytic near the real point only |
| Lemma 9 Step 5 (degree $\ge3$) | second-order agreement of $S_2(\xi\Delta)$ with $e^{-i\xi\Delta H}$ | does not hold; degree-1 and degree-2 terms kept; prefactor $A$ instead of $\alpha J$ |
| Lemma 10 | none | reused with $m+1$ symbols ($C_{\log}=(m+1)/\ln\frac32$) |
| Lemma 11 | derivatives hit only the scalar $g$; BCH letters $-iH_a$ constant | Lemma 11'/11'': derivatives hit $g(u)H_a(f(u))$; Cauchy on the same discs; needs $H_a$ analytic and bounded on $f(D)$ |
| Lemma 8 props. 1–2 | none beyond integrability of $\|L_q\|$ | same proof |
| Lemma 12 | none | reused verbatim |
| (E33): $(\partial_\delta S)S^{-1}=g(s+\delta)(-iH+D)$, exact cancellation of $-ig(s+\delta)H$ | $\partial_\delta$ acts only through $\Delta(s,\delta)$ | $\Phi_{\rm Str}$ of (5.1): cancellation up to a Taylor remainder and a second-order commutator term |
| (E40): BCH-type series for $D(\tau)$ converges for $2mJ|\tau|\le\frac12$ | $\|H_a\|$- or $J$-based | same series with frozen generators at the complex midpoint; converges for $2mGh\rho_q\le1$ |
| Lemma 13, Eq. (F6) | conjugation by $e^{-i[1-f(s)]H}$ | conjugation by $U(1,f(s))$ (unitary; Dyson series in Lemma 6') |
| Lemma 13, norm case | $\alpha J\le\lambda^3$ | $A=C_{\log}^3(x+x^3)$ |
| Appendix G | homogeneity $H\to\tau H$ | rescaling $\tilde H_a(y)=\tau H_a(t_0+\tau y)$; extra cap $\tau\le\omega/(2c_1)$ |

**The unbounded clock generator.** $\|X_0\|=\infty$, so every place where [1] or a standard argument would use
$\|X_a\|$ was checked: (1) BCH is used only formally (Section 3.2) and the formal-to-analytic passage is Lemma 9', whose
proof uses Taylor expansion of analytic germs, not norm convergence of BCH in the clock algebra; (2) the coefficient
bounds (Lemma 11') bound commutators with $X_0$ by Cauchy's inequality, never by $2\|X_0\|\|Y\|$; (3) the stage
derivative (5.1) involves only bounded operators on $\mathcal H$ (the clock has been integrated out: $S_s(\delta)$ and
$\Omega_{q,s}(\delta)$ are matrices); (4) the conjugation lemmas act on $\mathcal H$ only. No estimate uses a norm of $X_0$.

---

