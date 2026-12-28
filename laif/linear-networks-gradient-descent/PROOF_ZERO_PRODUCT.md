# Gradient descent on linear networks of every depth: limits with zero product

## 1. Statements

Use the notation of [P, Section 1] and [D, Section 1]. For positive dimensions and real matrices $W_i\in\mathbb R^{d_i\times d_{i-1}}$, $X\in\mathbb R^{d_0\times m_0}$ and $Y\in\mathbb R^{d_N\times m_0}$, put

$$
 L(W)=\tfrac12|W_N\cdots W_1X-Y|^2,\qquad
 W^+=W-\eta_k\nabla L(W),\qquad t_k=\sum_{i<k}\eta_i .
$$

Steps are numbered from one. The metric is the sum of the Frobenius inner products. Write $|\cdot|$ for the Euclidean norm on arrays and $\|\cdot\|$ for operator norm. Let $d=\operatorname{rank}X$. For $d>0$ take $U$ with orthonormal columns spanning $\operatorname{im}X$ and set

$$
 Z=U^TX,\qquad S=ZZ^T,\qquad Q_X=Z^TS^{-1/2},\qquad M=YQ_X .
$$

For $d=0$ take $M$ to have zero columns. Let $B$ be a bounded set of starts. All schedules are prescribed. We use either of the following hypotheses.

1. As in [P, Theorem 2], the data are arbitrary and $0<\eta_k<\eta_0(B)$ with $\sum_k\eta_k=\infty$. The bound is defined in [P, Section 1.1] and [P, Section 1.2, equation (1)].
2. As in [P, Theorem 1] at depth $N$, $X$ has full row rank and for some $\delta>0$ and $0\le\alpha<1$ we have $\|W_{i+1}^TW_{i+1}-W_iW_i^T\|\le\alpha\delta$ on $B$ for $1\le i<N$. Put $L_B=\sup_B L$ for nonempty $B$ and set

$$
 \begin{aligned}
 M_B&=\frac{\sqrt{2L_B}+\|Y\|}{\sigma_{\min}(X)},\qquad
 K_B=M_B^{2/N}+(N+1)^2\delta,\\
 B_\delta&=2\mathrm e N K_B^{N-1}\|X\|^2+
 \sqrt{\mathrm e}\,N K_B^{N/2-1}\|XY^T\|.
 \end{aligned}
$$

In the second setting the steps satisfy

$$
 0<\eta_k\le
 \frac{2(1-\alpha)\delta}{4L_B+(1-\alpha)\delta B_\delta}
 \tag{L}
$$

and are either constant or tend to zero with $\eta_k\ge c_\ast/k$ for some $c_\ast>0$.

**Theorem Z.** Let $N\ge2$ with arbitrary widths and suppose that $M$ has positive full row or full column rank, that is, $\operatorname{rank}M=\min(d_N,d)>0$. For each schedule in either setting, the starts in $B$ converging to a point $W^\infty$ with

$$
 W_N^\infty\cdots W_1^\infty X=0
$$

form a Lebesgue null set. This includes constant steps within the respective bounds. The exceptional set may depend on the schedule. Nullity on $B$ means containment in an ambient null set.

**Corollary.** Under the same rank hypothesis, if

$$
 \min(d,d_1,\ldots,d_{N-1},d_N)=1 ,
$$

almost every start in $B$ converges to a global minimizer at every depth in either setting. For $M\ne0$ the rank hypothesis is automatic if the minimum is attained at $d$ or $d_N$. A hidden width of one alone does not imply it. For $M=0$ the conclusion on global minimization holds for all widths by [P, Theorem 3].

For fixed $X\ne0$ and almost every $Y$, Theorem Z holds for all widths and the conclusion on global minimization holds whenever the displayed minimum is one. This applies in the first setting and, for $X$ of full row rank, also in the second. The exceptional set of $Y$ depends only on $X$ and $d_N$, and is independent of the hidden widths, the depth, $B$ and the schedule. The step bounds are taken for the given data.

## 2. Reduction

We may assume $B$ nonempty and $M$ of positive full row or full column rank. In the physical active tuple $\theta=(W_1U,W_2,\ldots,W_N)$ put

$$
 F=W_N\cdots W_2(W_1U)S^{1/2},\qquad
 c_X=\tfrac12|Y(I-Q_XQ_X^T)|^2 .
$$

Since $Z$ has full row rank, $S>0$, $Q_X^TQ_X=I_d$ and $X=US^{1/2}Q_X^T$. Thus

$$
 W_N\cdots W_1X=FQ_X^T,\qquad
 L=c_X+\tfrac12|F-M|^2
$$

by orthogonal decomposition along the columns of $Q_X$ and their complement [1, Section 2]. The vanishing in Theorem Z is equivalent to $F=0$, or to $W_N\cdots W_1U=0$. The weight product need only vanish on $\operatorname{im}X$. Completing $U$ to an orthogonal matrix gives fixed complementary columns of the first weight and Euclidean gradient descent in $\theta$ [P, Section 1.1]. An active null set lifts to a null set by integration over the fixed columns.

Write $R_\ast=\min(\operatorname{rank}M,d_1,\ldots,d_{N-1})$. By [1, Section 2] the minimum loss is $c_X+\tfrac12\sum_{j>R_\ast}\sigma_j(M)^2$ with singular values in decreasing order. Since $R_\ast\ge1$, the loss at $F=0$ exceeds this by at least $\sigma_1(M)^2/2$. For $N=2$ both conclusions therefore follow from [P, Theorems 2 and 3]. We take $N\ge3$. In (L) we can omit $L_B=0$, since then all starts are stationary global minimizers.

Write $a=|\nabla L|$ and $h=|D^2L|$ in physical active variables. In particular $h$ is the Frobenius norm of the Hessian. Take $\bar\eta=\eta_0(B)$ in the first setting and the right hand side of (L) in the second. In both settings [P, Section 1.2] gives convergence to a critical point $q$ and, as in [D, Section 2],

$$
 0<\eta_k\le\bar\eta<\infty,\qquad t_k\to\infty,\qquad
 \bar\eta\|D^2L(q)\|<2 .
$$

Indeed in (L) the steps have divergent sum and $\bar\eta B_\delta=2-8L_B/(4L_B+(1-\alpha)\delta B_\delta)<2$. Let $\mathcal N_-$ consist of the starts in $B$ converging to critical points with a negative Hessian eigenvalue. By [P, Section 1.3, Lemma 1] this set is null and finite step compositions in active space pull null sets back to null sets. In particular, for $N\ge3$ each step determinant is a polynomial equal to one at the origin since the nonconstant terms of $L$ have degrees $N$ and $2N$.

It remains to consider the set $\mathcal Q$ of critical points $q$ with $F(q)=0$ and positive semidefinite Hessian. We first bound the loss of volume near such points. We then bound the time spent in small balls where differences expand in some directions.

## 3. A local bound on the trace

Fix $q\in\mathcal Q$. Denote the Laplacian in physical active coordinates by $\Delta L=\operatorname{tr}D^2L$. Put $\tau=\langle F,M\rangle$. Since each entry of $F$ is affine in each individual weight entry, $\Delta F=0$ entrywise. Thus

$$
 L-L(q)=\tfrac12|F|^2-\tau,\qquad
 \Delta L=\sum_{\nu=1}^n|\partial_\nu F|^2+
 \langle F-M,\Delta F\rangle=|dF|^2 ,
$$

where $n=d_1d+\sum_{i=2}^N d_id_{i-1}$.

Use singular bases in which $M=\operatorname{diag}(D,0)$ with $D$ positive diagonal of size $\operatorname{rank}M$. As in [D, Section 2.1], denote the factors in these bases by $X_i$, including the input scaling in $X_1$. Write

$$
 X_1=[A\ P],\qquad X_N=\begin{pmatrix}J\\ H\end{pmatrix},\qquad
 K=X_{N-1}\cdots X_2,\qquad
 \Psi=X_N K X_1,\qquad \tau=\operatorname{tr}(ADJK).
$$

The columns of $A$ and rows of $J$ correspond to $D$. The factors are invertible linear coordinates on active space and $\Psi$ represents $F$ in orthonormal bases. Since the retained rank is zero, [1, Section 3, Lemma 1] and [P, Section 4.1, equation (19)] give at $q$

$$
 K=0,\qquad D^2L(q)[v,v]=|H\,dK(q)[v]P|^2 .
$$

Here the variations in the factors are induced by $v$. Full column rank removes $P$ and full row rank removes $H$. Hence $h(q)=0$ and the trace identity gives $dF(q)=0$.

We show that on a neighbourhood of $q$,

$$
 0\le\Delta L\le C_3(h^2+a^2). \tag{1}
$$

If $P$ is absent, put $C=KA$, $R=X_N$ and $E=J$. Then

$$
 \Psi=RC,\qquad \nabla_E L=JCC^T-DC^T,\qquad
 \nabla_E\tau=DC^T .
$$

Otherwise $H$ is absent. Put $C=JK$, $R=X_1$ and $E=A$. Then

$$
 \Psi=CR,\qquad \nabla_E L=C^TCA-C^TD,\qquad
 \nabla_E\tau=C^TD .
$$

These partial gradients hold the other factor coordinates fixed. Let $T_E$ insert a variation of $E$ alone into the physical tuple by the inverse linear coordinate map. For any scalar function $f$ we have $\nabla_E f=T_E^T\nabla f$ and $d(\nabla_E f)=T_E^TD^2 f$. Take $\sigma=\sigma_{\min}(D)>0$ and on a bounded ball about $q$ take $R_0\ge1$ bounding $|R|,|dR|,|D^2F|$ on its closure. Since $C(q)=0$, shrink the ball so that $R_0|C|\le\sigma/2$. Both formulas give

$$
 \begin{aligned}
 \sigma|C|&\le|\nabla_E\tau|
 \le\|T_E\|a+R_0|C|^2\le\|T_E\|a+\tfrac12\sigma|C|,\\
 \sigma|dC|&\le|d(\nabla_E\tau)|\le\|T_E\|\,|D^2\tau| .
 \end{aligned}
$$

The second lower bound follows by applying the bound with $\sigma_{\min}(D)$ to each coordinate derivative of $C$. Thus $|C|\le 2\|T_E\|a/\sigma$ and $|dC|\le\|T_E\|\,|D^2\tau|/\sigma$. With $C_1=2R_0\|T_E\|/\sigma$ the product rule yields

$$
 |F|\le R_0|C|\le C_1a,\qquad
 |dF|\le R_0(|C|+|dC|)\le C_1(a+|D^2\tau|).
$$

Twice differentiating the loss gives

$$
 D^2\tau=(dF)^T dF+\langle F,D^2F\rangle-D^2L,\qquad
 |D^2\tau|\le |dF|^2+R_0C_1a+h .
$$

Consequently $|dF|\le C_1((1+R_0C_1)a+h)+C_1|dF|^2$. Shrink again so that $C_1|dF|\le1/2$. With $C_2=2C_1(1+R_0C_1)$ this gives $|dF|\le C_2(a+h)$, proving (1) with $C_3=2C_2^2$.

## 4. Restarts and volume

Choose a bounded open ball $V$ about $q$ with closure in the neighbourhood of (1) and with

$$
 \bar\eta h<1/2,\qquad h<1,\qquad C_3h\le1/4
$$

on its closure. This is possible since $h(q)=0$. Take a countable subcover $\mathcal V$ of $\mathcal Q$ by such balls, keeping the constants for each ball. Fix $V\in\mathcal V$ and an integer $n_0\ge0$. Write $\Phi_{n_0}$ for the composition of the first $n_0$ original steps, with $\Phi_0=I$. Restart at $y=\Phi_{n_0}(\theta_{\rm start})$. For this restart use the notation

$$
 s_i=\eta_{n_0+i+1},\qquad t_i=\sum_{0\le j<i}s_j,\qquad
 x_0=y,\qquad x_{i+1}=G_i(x_i),\qquad G_i(x)=x-s_i\nabla L(x).
$$

Thus $t_0=0$, $t_i\to\infty$ and $0<s_i\le\bar\eta$. Write $\phi_i(y)=x_i$, $a_i=a(x_i)$, $h_i=h(x_i)$ and

$$
 S_i(y)=\sum_{0\le j<i}s_j(h_j^2+a_j^2),\qquad
 S_\infty(y)=\lim_i S_i(y).
$$

We work with all $y\in V$. A prefix through $i$ is confined if $x_j\in V$ for $0\le j\le i$, and a trajectory is confined if this holds for every $i$. We need no initial balance or step bound recomputed on $V$.

For $u,v\in V$ integration on the chord gives $|\nabla L(u)-\nabla L(v)|\le |u-v|/(2\bar\eta)$. Thus, as in [D, Section 2.2],

$$
 |G_i(u)-G_i(v)|\ge(1-s_i/(2\bar\eta))|u-v|\ge |u-v|/2 .
$$

Also, when $x_i,x_{i+1}\in V$, putting $v=\nabla L(x_i)$ gives for $0\le s\le s_i$

$$
 \frac{d}{ds}L(x_i-sv)
 \le -|v|^2+|\nabla L(x_i-sv)-v|\,|v|
 \le -(1-s/(2\bar\eta))|v|^2\le -a_i^2/2 .
$$

Hence $L(x_i)-L(x_{i+1})\ge s_i a_i^2/2$.

On the open set of confined prefixes through $i$, $\phi_i$ is injective by successive use of the chord bound backwards. Each step derivative there has eigenvalues in $(1/2,3/2)$ for steps before $i$. For $|u|\le1/2$, the second derivative of $\log(1-u)$ is at least $-4$, so $\log(1-u)\ge-u-2u^2$. Applying this to $s_j$ times each Hessian eigenvalue gives

$$
 \begin{aligned}
 \log\det DG_j(x_j)
 &\ge -s_j\Delta L(x_j)-2s_j^2 h_j^2\\
 &\ge -(C_3+2\bar\eta)s_j(h_j^2+a_j^2).
 \end{aligned}
$$

With $C_4=C_3+2\bar\eta$ we obtain

$$
 \det D\phi_i(y)\ge\exp(-C_4 S_i(y)). \tag{2}
$$

The map on this open set has a smooth inverse on its image by injectivity and the inverse function theorem. We can therefore change variables on any Borel subset.

## 5. Expansion in a ball

Call $x\in V$ expanding if $h(x)>0$ and $\Delta L(x)\le h(x)/2$. At all other points

$$
 h^2\le4C_3a^2 ,
$$

since for $h>0$ we have $h/2<C_3(h^2+a^2)\le h/4+C_3a^2$ and $h<1$.

At an expanding point let $\mu_i$ be the eigenvalues of $D^2L(x)$. Since $\sum_i|\mu_i|\ge h$, we have

$$
 2\sum_{\mu_i<0}|\mu_i|=\sum_i|\mu_i|-\Delta L\ge h/2 .
$$

Thus the largest eigenvalue of $-D^2L(x)$ is at least $c_0 h$ with $c_0=1/(4n)$. Fix $0<b\le1$ and an expanding $x$ with $b\le h(x)\le2b$. Order the eigenvalues of $-D^2L(x)$ as $\lambda_1\ge\cdots\ge\lambda_n$. Put $p_i=\max(\lambda_i,0)$ and $p_{n+1}=0$. Since $\sum_{i=1}^n(p_i-p_{i+1})=\lambda_1\ge c_0 b$, some $j$ satisfies $p_j-p_{j+1}\ge gb$ with $g=c_0/n$. Then $\lambda_j\ge gb$ and every remaining eigenvalue is at most $\lambda_j-gb$.

Let $\Pi$ project orthogonally onto the first $j$ eigendirections and put $\Pi^\perp=I-\Pi$. Take $\Lambda=1+\sup_{\overline V}|D^3L|$, a Lipschitz constant for $D^2L$ in Frobenius norm. Set

$$
 \delta_0=\frac{g}{32\Lambda},\qquad
 \Omega(x,b)=V\cap B(x,4\delta_0 b),
$$

where $B(x,r)$ denotes the open Euclidean ball. For two points of $\Omega(x,b)$ let $w$ be their difference and $w^+$ their difference after a step of size $s_i$. The chord stays in $\Omega(x,b)$, so

$$
 w^+=(I-s_iD^2L(x))w+s_i E_iw,\qquad
 \|E_i\|\le4\Lambda\delta_0 b=gb/8
$$

by averaging the Hessian difference on the chord. All multipliers of the central linear map are positive. On the complement of the first $j$ directions its norm is at most $1+s_i(\lambda_j-gb)$, also valid for an empty complement. If $|\Pi^\perp w|\le|\Pi w|$, then $|w|\le\sqrt2|\Pi w|$, whence

$$
 \begin{aligned}
 |\Pi w^+|
 &\ge (1+s_i\lambda_j)|\Pi w|-s_i(gb/8)|w|\\
 &\ge (1+s_i(\lambda_j-gb/4))|\Pi w|,\\
 |\Pi^\perp w^+|
 &\le (1+s_i(\lambda_j-gb))|\Pi^\perp w|+s_i(gb/8)|w|\\
 &\le (1+s_i(\lambda_j-3gb/4))|\Pi w|.
 \end{aligned}
$$

This preserves the cone and multiplies the projected length by at least $1+3gbs_i/4$. Since $\log(1+u)\ge u/(1+u)$ for $u\ge0$, this factor is at least $\exp(cbs_i)$ with $c=3g/(4+3g\bar\eta)$.

For fixed indices $i\le l$, let $\Sigma_{i,l}(x,b)$ be the set of points at time $i$ whose iterates under $G_i,\ldots,G_{l-1}$ lie in $\Omega(x,b)$ from $i$ through $l$, including both ends. Write $D_V=\operatorname{diam}V$ and $\omega_j$ for the volume of the unit ball in dimension $j$, with $\omega_0=1$. Then

$$
 \operatorname{vol}\Sigma_{i,l}(x,b)
 \le C_5\exp(-cb(t_l-t_i)),\qquad
 C_5=D_V^n\max_{1\le j\le n}\omega_j\omega_{n-j}. \tag{3}
$$

Indeed any two points in the same fibre of $\Pi^\perp$ start with difference in the range of $\Pi$. Their final projected distance is at most $D_V$, so their initial distance is at most $D_V\exp(-cb(t_l-t_i))$. Each nonempty fibre section lies in a $j$-ball of that radius centred at one of its points. The projection lies in an $(n-j)$-ball of radius $D_V$. Integrating gives (3) since $j\ge1$. Only the chord estimate in $\Omega(x,b)$ uses convexity.

## 6. Counting intervals

For $T=2^m$, $m\ge1$, put $k(u)=\min\{i:t_i\ge u\}$ for $u\ge0$. Mark the distinct indices $k(r)$ for integers $T\le r\le2T$. We have $u\le t_{k(u)}<u+\bar\eta$ for $u>0$, so successive distinct marks have elapsed time gap at most $G=1+\bar\eta$. Indeed at a change from $k(r)$ to $k(r+1)$ the gap is at most $r+1+\bar\eta-r$. The first and last marks are $k(T)$ and $k(2T)$.

For each $b=2^{-j}$ with $0\le j\le m$, choose a maximal $\delta_0 b$-separated subset of the expanding points in $V$ with $b\le h\le2b$. The open balls of radius $\delta_0 b/2$ about the centres are disjoint and lie in a ball of radius $(D_V+\delta_0 b)/2$ concentric with $V$. Thus there are at most

$$
 (1+D_V/(\delta_0 b))^n\le C_6 b^{-n},\qquad C_6=(1+D_V/\delta_0)^n
$$

centres. This also ensures that successive addition of separated points terminates. The balls of radius $\delta_0 b$ cover the indicated points by maximality. Fix all centres and marks independently of the start.

Take $A_0=\max\{2C_4/c,2(n+4)/c\}$. Outside a null set $\mathcal N(V,n_0)$, every confined trajectory satisfies the following for all sufficiently large dyadic $T$. For every scale, centre $x$ and pair of marks $i\le l$ for which $x_i,\ldots,x_l$ lie in $\Omega(x,b)$,

$$
 b(t_l-t_i)\le A_0(\log T+S_i(y)). \tag{4}
$$

To prove this fix the choices and write $u=b(t_l-t_i)$. A violation requires $u>A_0\log T$ and $S_i(y)<u/A_0$. For choices with $u>A_0\log T$ define the event

$$
 E=\{y:x_0,\ldots,x_i\in V,\quad S_i(y)<u/A_0,\quad
 \phi_i(y)\in\Sigma_{i,l}(x,b)\}.
$$

The threshold $u/A_0$ is deterministic. On the whole event (2) bounds the determinant below by $\exp(-C_4u/A_0)$. Hence by injectivity, change of variables and (3),

$$
 \begin{aligned}
 \exp(-C_4u/A_0)\operatorname{vol}E
 &\le\operatorname{vol}\phi_i(E)\le C_5\exp(-cu),\\
 \operatorname{vol}E
 &\le C_5\exp(-(c-C_4/A_0)u)\le C_5\exp(-cu/2)\\
 &\le C_5 T^{-cA_0/2}\le C_5 T^{-(n+4)} .
 \end{aligned}
$$

Let $E_T$ be the union of these events at $T$. There are at most $(T+1)^2$ pairs, $m+1$ scales and $C_6 T^n$ centres per scale. Thus

$$
 \operatorname{vol}E_T\le4C_5C_6(m+1)T^{-2}.
$$

Define $\mathcal N(V,n_0)=\bigcap_{p\ge1}\bigcup_{m\ge p}E_{2^m}$. Its volume is bounded for every $p$ by $4C_5C_6\sum_{m\ge p}(m+1)4^{-m}$, which tends to zero. This proves (4).

## 7. Summability on confined trajectories

Fix a confined trajectory outside $\mathcal N(V,n_0)$ converging to $q'\in\mathcal Q\cap V$. In particular $h(q')=0$ by Section 3, even if $q'$ differs from the centre of $V$. If the trajectory is eventually stationary then $a_i=h_i=0$ from some index on, so $S_\infty<\infty$. Otherwise write $e_i=L(x_i)-L(q')$. By Section 4 the loss decreases strictly to $L(q')$, so $e_i>0$ and

$$
 \sum_{i\ge0}s_i a_i^2\le2e_0 .
$$

### 7.1. Length and Hessian bounds

Write $I_T=\{i:k(T)\le i<k(2T)\}$ and put

$$
 L_T=\sum_{i\in I_T}s_i a_i,\qquad H_T=\max_{i\in I_T}h_i ,
$$

taking the maximum as zero for an empty window. For some $\beta>0$ and $C_7<\infty$ depending on the trajectory we have eventually

$$
 L_T+H_T\le C_7T^{-\beta}. \tag{5}
$$

Indeed the polynomial level estimate in [P, Section 1.2] gives $a_i\ge c_1 e_i^\gamma$ for all $i\ge i_0$ with $c_1>0$ and $1/2<\gamma<1$, increasing the exponent if necessary once $e_i\le1$. This applies on a closed ball containing the confined sequence and its limit. By descent,

$$
 e_i-e_{i+1}\ge \tfrac12s_i a_i^2\ge\tfrac12c_1^2s_i e_i^{2\gamma}.
$$

Put $\nu=2\gamma-1>0$. By convexity of $e^{-\nu}$ on $e>0$,

$$
 e_{i+1}^{-\nu}-e_i^{-\nu}
 \ge\nu e_i^{-2\gamma}(e_i-e_{i+1})\ge\tfrac12\nu c_1^2s_i .
$$

Summing from $i_0$ gives $e_i^{-\nu}\ge\nu c_1^2(t_i-t_{i_0})/2\ge\nu c_1^2t_i/4$ once $t_i\ge2t_{i_0}$. By concavity of $e^{1-\gamma}$,

$$
 e_i^{1-\gamma}-e_{i+1}^{1-\gamma}
 \ge(1-\gamma)e_i^{-\gamma}(e_i-e_{i+1})
 \ge\tfrac12(1-\gamma)c_1s_i a_i .
$$

Telescoping gives the remaining length bound

$$
 \begin{aligned}
 |x_i-q'|&\le\sum_{j\ge i}s_j a_j
 \le\frac{2e_i^{1-\gamma}}{(1-\gamma)c_1}
 \le C_8t_i^{-\beta},\\
 \beta&=\frac{1-\gamma}{\nu},\qquad
 C_8=\frac{2}{(1-\gamma)c_1}\left(\frac4{\nu c_1^2}\right)^\beta
 \end{aligned}
$$

for all sufficiently large $i$. Since $h_i\le\Lambda|x_i-q'|$, applying the length bound at $k(T)$ and the distance bound throughout $I_T$ gives (5) with $C_7=(1+\Lambda)C_8$.

### 7.2. Contribution of one band

Take $T$ large enough for (4) and fix a scale $b$ from Section 6. Partition $I_T$ into consecutive groups on which the integer

$$
 \left\lfloor\frac{1}{\delta_0 b}
 \sum_{k(T)\le j<i}s_j a_j\right\rfloor
$$

is constant. The sum inside the formula increases from zero to at most $L_T$, so there are at most $1+L_T/(\delta_0 b)$ groups. The path length between any two points in one group is at most $\delta_0 b$. If the group contains an expanding point in the band $b\le h_i\le2b$, this point is within $\delta_0 b$ of a chosen centre. Thus the group lies within $2\delta_0 b$ of that centre and is contained in its $\Omega(x,b)$.

Write the group as $p\le j<r$ and let $D_{p,r}$ be the elapsed time between the first and last marks in the group, taken as zero with fewer than two marks. Then

$$
 \sum_{p\le j<r}s_j=t_r-t_p\le D_{p,r}+2G .
$$

Indeed if the group contains marks, the time from $p$ to the first mark and that from the last mark to $r$ are each at most $G$, since $k(T)$ and $k(2T)$ are marked. If it contains no marks, the last mark before $p$ and the first mark at or after $r$ are consecutive, so $t_r-t_p\le G$. In a group meeting the expanding band, (4) and monotonicity of $S_i$ give $bD_{p,r}\le A_0(\log T+S_{k(2T)})$, also when $D_{p,r}=0$. The contribution of the expanding indices in this band and group to $\sum s_jh_j^2$ is therefore at most

$$
 4b^2(D_{p,r}+2G)
 \le4A_0 b(\log T+S_{k(2T)})+8G b^2 .
$$

Multiplying by the bound on the number of groups and using $b\le1$ gives a total for the band of at most

$$
 C_9(b+L_T)(1+\log T+S_{k(2T)}),\qquad
 C_9=(4A_0+8G)\max\{1,\delta_0^{-1}\}.
$$

### 7.3. The recurrence

Only bands with $b\le H_T$ contribute. Their scales sum to at most $2H_T$ by the geometric series and their number is at most $1+\log T/\log 2\le2(1+\log T)$. Together they cover every expanding index with $h_i\ge1/T$ since $h_i<1$. The indices with $h_i<1/T$ contribute at most

$$
 T^{-2}(t_{k(2T)}-t_{k(T)})\le T^{-2}(T+\bar\eta)\le G/T .
$$

For the remaining nonexpanding indices use $h_i^2\le4C_3 a_i^2$. Including the gradient terms of $S_i$, put

$$
 \begin{aligned}
 v_T&=2C_9\big(H_T+(1+\log T)L_T\big),\\
 u_T&=(1+4C_3)\sum_{i\in I_T}s_i a_i^2+G/T+v_T(1+\log T).
 \end{aligned}
$$

The bounds give

$$
 S_{k(2T)}\le S_{k(T)}+u_T+v_T S_{k(2T)} .
$$

The windows are disjoint, so the sum of their gradient terms is at most $2(1+4C_3)e_0$. By (5),

$$
 v_T(1+\log T)\le2C_9C_7(1+\log T)^2T^{-\beta}.
$$

For $T=2^m$ the ratio of successive terms on the right tends to $2^{-\beta}<1$. Thus both $\sum_T u_T$ and $\sum_T v_T$ converge over dyadic $T$. Choose a dyadic $T_0$ so that all preceding estimates hold and $v_T\le1/2$ for $T\ge T_0$. Dividing by $1-v_T$ and iterating, using $-\log(1-v_T)\le2v_T$, gives

$$
 S_{k(2T)}
 \le\left(S_{k(T_0)}+\sum_{T_0\le R\le T}u_R\right)
 \exp\left(2\sum_{T_0\le R\le T}v_R\right)
$$

with dyadic sums. The right side is bounded and $k(2T)\to\infty$. Hence $S_\infty<\infty$.

## 8. Completion of the proofs

Fix $V,n_0$ as in Section 4. For each integer $m\ge1$ put

$$
 \Xi_m(V,n_0)=\{y\in V:x_i\in V\ \text{for all }i,\quad
 S_\infty(y)\le m,\quad F(x_i)\to0\}.
$$

These sets and the events in Section 6 are Borel since finite iterates and partial sums are continuous and the limit conditions can be expressed by countable unions and intersections. Write $\Xi_m=\Xi_m(V,n_0)$. For $\epsilon>0$ let $E_{i,\epsilon}=\{y\in\Xi_m:|F(x_i)|\le\epsilon\}$. By (2) and injectivity,

$$
 \exp(-C_4m)\operatorname{vol}E_{i,\epsilon}
 \le\operatorname{vol}\phi_i(E_{i,\epsilon})
 \le\operatorname{vol}\{x\in V:|F(x)|\le\epsilon\}.
$$

For fixed $\epsilon$ the indicators of $E_{i,\epsilon}$ tend pointwise to one on $\Xi_m$. Since $V$ has finite volume, dominated convergence gives

$$
 \operatorname{vol}\Xi_m
 \le\exp(C_4m)\operatorname{vol}\{x\in V:|F(x)|\le\epsilon\}.
$$

At least one entry of $F$ is a nonzero polynomial. Indeed one can choose $(W_1U)S^{1/2}$ and each subsequent factor to map the first coordinate vector to the first coordinate vector and all others to zero. Thus $\{F=0\}$ is null by [1, Section 2]. Letting $\epsilon\downarrow0$ and using continuity of finite volume from above proves $\operatorname{vol}\Xi_m=0$.

Every trajectory converging to a point of $\mathcal Q$ eventually stays in some $V\in\mathcal V$ containing its limit. By Section 7 its active start belongs to

$$
 \bigcup_{V\in\mathcal V}\ \bigcup_{n_0\ge0}
 \Phi_{n_0}^{-1}\left(
 \mathcal N(V,n_0)\ \cup\ \bigcup_{m\ge1}\Xi_m(V,n_0)
 \right).
$$

Each pullback is null by [P, Section 1.3, Lemma 1] applied to the original first $n_0$ steps. The union is countable. Restoring the inactive columns and adjoining $\mathcal N_-$ proves Theorem Z. $\square$

**Proof of the corollary.** For $M$ of positive full row or full column rank,

$$
 R_\ast=\min(d,d_1,\ldots,d_{N-1},d_N)=1
$$

under the width hypothesis. By [P, Section 1.4] every nonglobal critical point with positive semidefinite Hessian has retained rank $\operatorname{rank}F<R_\ast$. Indeed the retained singular values dominate the omitted ones, so retaining $R_\ast$ would attain the minimum in Section 2. Hence every such point has $F=0$. Theorem Z excludes these limits up to a null set. The other nonglobal critical limits have a negative Hessian eigenvalue and are covered by [P, Section 1.3, Lemma 1]. Convergence to critical points in both settings now gives the assertion. At depth one global convergence also follows from [P, Section 1.4].

If $d=1$ or $d_N=1$, every nonzero $M$ has rank one and hence full possible rank. For $M=0$ use [P, Theorem 3], including the constant loss case $X=0$. In this case of zero effective target the minimum is attained at $F=0$ for $d>0$, so the assertion about nullity in Theorem Z requires the positive rank hypothesis.

Finally fix $X\ne0$. As in [D, Section 1, Corollary A], the map $Y\mapsto YQ_X$ is onto, since $Y=M_0Q_X^T$ gives any prescribed $M_0\in\mathbb R^{d_N\times d}$. Taking $M_0$ with an identity minor of order $\min(d_N,d)$ shows that the corresponding minor of $YQ_X$ is a nonzero polynomial in $Y$. Rank failure lies in its null zero set [1, Section 2]. This exceptional set depends only on $X$ and the data dimensions. The two assertions follow for each remaining $Y$. $\square$

## References

[P] [PROOF.md](PROOF.md)

[D] [PROOF_DEEPER.md](PROOF_DEEPER.md)

[1] Linear networks of every depth with general widths, ../linear-networks-general-widths/PROOF.md
