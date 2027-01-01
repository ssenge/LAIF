# Sharp local gradient inequalities and training rates for absolute-value and ReLU networks

## 1. Notation, parametrization and exact gradient relations

Let $X$ have law $N(0,I_d)$. Function norms and inner products are taken under this law. We use Euclidean norms on vectors, Frobenius norms on matrices and the sum of squared norms for the squared norm on a product. Write
$$
 v_a=A_a e_a,\qquad A_a>0,\qquad \|e_a\|=1
 \quad(1\le a\le k).
$$
The $k\ge1$ teacher lines are distinct. The vectors $e_a$ need not be linearly independent. The student has $m\ge k$ rows $z_i\in\mathbb R^d$, with no restriction on their span. We write vectors as columns in formulas and stack their transposes to form matrices. Put
$$
 w_i=\|z_i\|z_i,\qquad r_i=\|z_i\|^2,\qquad
 u_i=z_i/\|z_i\|\quad(r_i>0),\qquad
 S=\sum_i r_i,\qquad A=\sum_a A_a .
$$
For $\phi_w(x)=|w^Tx|$ define
$$
 g=\sum_i\phi_{w_i}-\sum_a\phi_{v_a},\qquad
 L(Z)=F(\mathbf W)=\tfrac12\|g\|_2^2,\qquad \delta=\sqrt{2L}.
$$
Thus the trainable rows are $z_i$ and the matrix $\mathbf W$ has raw rows $w_i$. Taking means gives
$$
 |S-A|\le\delta/\mu,\qquad \mu=\mathbb E|X_1|=\sqrt{2/\pi}. \tag{1}
$$

At $w\ne0$ the derivative of $w\mapsto\phi_w$ into $L^2$ is the isometry
$$
 D_u h=\operatorname{sign}(u^TX)h^TX,\qquad u=w/\|w\|.
$$
Indeed, the remainder divided by the increment norm tends to zero off the hyperplane $w^TX=0$ and is bounded by $2\|X\|$. We take $\operatorname{sign}(0)=0$. The derivative of $z\mapsto\|z\|z$ at a nonzero row is $\sqrt r\,U_u$ with $U_u=I+uu^T$. At zero the row output has norm $\|z\|^2$ and derivative zero. Omit zero rows from sums involving directions or raw derivatives. With
$$
 d_i=\nabla_{w_i}F=D_{u_i}^*g,\qquad G^2=\sum_i r_i\|d_i\|^2
$$
we have, since $U_u^2=I+3uu^T$,
$$
 \nabla_{z_i}L=\sqrt{r_i}\,U_{u_i}d_i,\qquad
 \|\nabla_Z L\|^2=G^2+3\sum_i r_i(u_i^Td_i)^2,\qquad
 G\le\|\nabla_Z L\|\le2G\le2\sqrt S\,\delta . \tag{2}
$$

For a learned linear term write $y=b-b_*$ and $V=\sum_a v_a$. We shall also use the residual and loss
$$
 \beta=y+\rho\left(\sum_i w_i-V\right),\qquad
 \mathcal R=(\tau g,\beta)\in L^2\oplus\mathbb R^d,\qquad
 \mathcal E=\tfrac12\|\mathcal R\|^2=\tau^2 L+\tfrac12\|\beta\|^2. \tag{3}
$$
We use two choices of $(\tau,\rho)$, namely $(1,0)$ and $(1/2,1/2)$. The first describes absolute values with linear terms $b^Tx,b_*^Tx$ in student and teacher. The second describes ReLU with the same linear terms, since $s_+=(|s|+s)/2$, even and odd functions are orthogonal, and $\|\beta^TX\|_2=\|\beta\|$. The original absolute-value loss is the first case on $y=0$. Direct differentiation gives
$$
 \nabla_b\mathcal E=\beta,\qquad
 \nabla_{z_i}\mathcal E=\sqrt{r_i}\,U_{u_i}(\tau^2 d_i+\rho\beta). \tag{4}
$$
Again the gradient at a zero row is zero. We always train in the Euclidean coordinates $(Z,b)$ when $b$ is present.

## 2. Results

Fix $k$, length bounds $0<A_-\le A_+$ and a separation bound $0<\sigma\le1$. Assume
$$
 A_-\le A_a\le A_+,\qquad
 \sqrt{1-(e_a^Te_j)^2}\ge\sigma\quad(a\ne j).
$$
Use $\sigma=1$ for one line. All constants can be chosen uniformly for the data $k,A_-,A_+,\sigma$, independently of $m,d,b_*$. For an orthonormal system of teacher vectors only $k$ remains. We write $C$ for bounds that may vary from line to line. A subscript on an implicit bound indicates an additional fixed choice.

**Theorem (explicit constants).** Put
$$
 H=k/\sigma,\qquad l=\min(1,A_-),\qquad W=1+kA_+ .
$$
For the gradient inequalities of exponent $3/4$ and the upper training bounds in Theorems 1, 2 and 4, including absolute values with a learned linear term, one common choice of loss threshold, gradient constant and step threshold is
$$
 \boxed{\epsilon_0=2^{-584}l^2H^{-110},\qquad
 c=2^{-152}H^{-28}/\sqrt W,\qquad
 \eta_0=2^{-10}W^{-2}.}
$$
Their reciprocals are bounded by polynomials in $k,1/A_-,A_+,1/\sigma$, since $1/l\le1+1/A_-$ and $\sqrt W\le W$. The same step range applies to the lower rates. The constants for the lower rates, including the admissible initial radius, and those for the exceptional cases, including their small-loss thresholds, are not made explicit.

**Theorem 1 (gradient inequality).** For every $Z$ with $L\le\epsilon_0$,
$$
 \|\nabla_Z L\|\ge G\ge cL^{3/4}.
$$

**Theorem 2 (training).** From every start with $L(0)\le\epsilon_0$, gradient flow exists uniquely for all $t\ge0$. We use $t$ for flow time and $t=n\eta$ after $n$ gradient descent steps of any fixed size $0<\eta\le\eta_0$. Both methods satisfy, for positive initial loss,
$$
 L(t)\le [L(0)^{-1/2}+a t]^{-2},\qquad
 a=c^2/2\ \text{for flow},\qquad a=c^2/4\ \text{for descent}. \tag{5}
$$
A zero loss stays zero. Both paths converge to a fit with remaining length at most $8L(t)^{1/4}/c$. In particular $L(t)\le\max(L(0),a^{-2})/(1+t)^2$. For a target $\epsilon>0$ and positive initial loss it suffices to take
$$
 n=\left\lceil\frac{(\epsilon^{-1/2}-L(0)^{-1/2})_+}{a\eta}\right\rceil
$$
steps. A bound in iteration number alone may have a prefactor depending on $\eta$.

**Theorem 3 (optimality).** Suppose $d\ge2$ and $m\ge k+1$. For every teacher as above the smallest possible exponent in Theorem 1 is $3/4$, even in a neighbourhood of the fit with rows
$$
 Z_*=(\sqrt{A_a}e_a)_{a=1}^k
$$
and zero padding. This is a local assertion at that fit and a worst-case assertion over the sublevel.

There is a uniform $r_*>0$ such that for each $0<r_0\le r_*$ there is a unit $u_0$ for which flow from
$$
 Z(0)=(Z_*,\sqrt{r_0}u_0,0,\ldots,0)
$$
satisfies for all $t\ge0$
$$
 \frac{c_1}{(r_0^{-1}+t)^2}\le L(t)\le
 \frac{C_1}{(r_0^{-1}+t)^2},\qquad
 r_{k+1}(t)\ge\frac{1}{r_0^{-1}+C_2 t}. \tag{6}
$$
For each allowed constant step there is such a direction for descent at all $t=n\eta$. The direction may depend on the method, step and $r_0$. No assertion is made about the proportion of such directions. For $k\ge2$ all rows, and $b-b_*$ when a linear term is present, can stay in the teacher span. Rewriting the lower bound as $c'/(1+t)^2$ allows $c'=c_1\min(1,r_0)^2$. Dependence on the start is necessary already at $t=0$.

**Exceptional cases.** For sufficiently small loss the following stronger conclusions hold. At $m=k$ the optimal exponent is $1/2$ and loss decays exponentially. For $k=1$ this also holds at every width when the rows are confined to the teacher line, in particular in dimension one. For ReLU the displacement $b-b_*$ must lie on that line too. With unrestricted rows in dimension at least two and $m\ge2$ the slow examples apply even to a single teacher.

**Absolute values with a linear term.** Adding a learned linear term to the absolute-value student and a linear term to its teacher preserves these conclusions for the total loss (3). In the gradient comparison one uses $(G^2+\|y\|^2)^{1/2}$ and the full gradient. Take $b=b_*$ at the specified fit and in the slow starts.

**Theorem 4 (ReLU with a learned linear term).** For the student and teacher
$$
 f(x)=b^Tx+\sum_i\|z_i\|(z_i^Tx)_+,\qquad
 f_*(x)=b_*^Tx+\sum_a(v_a^Tx)_+
$$
the half mean square satisfies
$$
 \ell(Z,b)=\tfrac12\mathbb E(f(X)-f_*(X))^2
 =L(Z)/4+\|\beta\|^2/2,\qquad
 \beta=b-b_*+\tfrac12\left(\sum_iw_i-\sum_av_a\right).
$$
For $\ell\le\epsilon_0$ we have $\|\nabla_{(Z,b)}\ell\|\ge c\ell^{3/4}$. Theorem 2 holds with $\ell$ throughout. For $d\ge2$ and $m\ge k+1$ the exponent is optimal at the padded fit $(Z_*,b_*)$, and (6) holds with $\ell$ for starts of the indicated form with $b(0)=b_*$. The quantifiers on starts and steps are the same as in Theorem 3.

For the absolute-value model in the same trainable variables and loss normalization, Theorems 3 and 4 of the arXiv version of [1] state a local bound $\|\nabla_Z L\|\ge\kappa L$ and an iteration bound of order $1/\epsilon$ for fixed step and teacher data. For fixed data the ratio of our gradient lower bound to that bound is $(c/\kappa)L^{-1/4}$, which exceeds one for $0<L<(c/\kappa)^4$ where both apply. The iteration dependence in (5) is of order $1/\sqrt\epsilon$ for fixed step. Both loss thresholds are polynomial in the teacher data, in the sense that their reciprocals are bounded by polynomials in $k,1/A_-,A_+,1/\sigma$. Indeed the line angle used in [1] is at least its sine. We make no claim about which threshold is larger.

## 3. Controlling angular deviations

We first study $L$ alone. Assign each active row to a closest teacher line $a(i)$, breaking ties arbitrarily. For this part of the proof we may reverse row signs, an isometry preserving $L$ and $G$. Choose signs so that
$$
 c_i=u_i^Te_{a(i)}\ge0,\qquad s_i=\sqrt{1-c_i^2},\qquad M_2=\sum_i r_i s_i^2.
$$

### Interpolating values and spherical gradients

We seek one function $T$ of the Gaussian input whose pairing with $\phi_u$ vanishes at the teacher lines and dominates a fixed multiple of the squared distance to the nearest line. For unit $u,v$ use
$$
 s(u,v)=\sqrt{1-(u^Tv)^2}=\|uu^T-vv^T\|_{\rm op}.
$$
For distinct lines the difference of the projectors on their plane has trace zero and determinant $-s(u,v)^2$. For coincident lines it is zero. This proves the formula and hence the triangle inequality.

Choose the even degree
$$
 N=2\lceil256\sigma^{-2}\log(eH)\rceil,\qquad
 q_0=\sqrt{1-\sigma^2/4},\qquad \omega=q_0^{N-3}.
$$
Since $\log(eH)\le H$ and $N\ge512$, we have $N\le514H^3$ and
$\log\omega\le-(N-3)\sigma^2/8\le-N\sigma^2/16\le-32\log(eH)$. Thus
$$
 kN^3\omega\le514^3 H^{10}(eH)^{-32}\le2^{-10},
$$
using $H\ge1$ and $(8/3)^{32}>1024\cdot514^3$.

Use coefficient blocks $\zeta_a=(\lambda_a,b_a)$ with $b_a\perp e_a$, and norm $\|\zeta\|_{\max}=\max_a(|\lambda_a|+\|b_a\|)$. Define
$$
 F_a(u)=(e_a^Tu)^{N-1}(\lambda_a e_a+b_a)^Tu,\qquad
 P(u)=1-\sum_a F_a(u).
$$
Map $\zeta$ to the values and spherical gradients of $\sum_a F_a$ at all $e_j$, with the same norm on the resulting blocks. Writing $x=e_a^Tu$ and $v=\lambda_a e_a+b_a$, the spherical gradient of $F_a$ is
$$
 (I-uu^T)\big[(N-1)x^{N-2}(v^Tu)e_a+x^{N-1}v\big].
$$
The diagonal block is therefore the identity. For $s(u,e_a)\ge\sigma/2$ we have $|x|\le q_0$, so the absolute value and gradient norm cost at most $\omega\|v\|$ and $N\omega\|v\|$, respectively. In particular this holds at every other teacher. Writing $\|K\|_{\max\to\max}$ for the operator norm induced by the block norm, the map is $I+K$ with
$$
 \|K\|_{\max\to\max}\le k(1+N)\omega\le1/(512N^2).
$$
For $\zeta^0=((1,0))_a$ take $\zeta=(I+K)^{-1}\zeta^0$. The geometric series and its tail give
$$
 \|\zeta\|_{\max}\le2,\qquad
 \|\zeta-\zeta^0\|_{\max}\le2\|K\|_{\max\to\max}\le1/(256N^2).
$$
Hence $P$ and its spherical gradient vanish at all teachers. Evenness gives the same conclusion at their antipodes. For one teacher $K=0$ and $P(u)=1-(e_1^Tu)^N$. In dimension one this is identically zero on the sphere and all tangent spaces there are zero.

We claim that on the whole sphere
$$
 P(u)\ge\tfrac12\min_a s(u,e_a)^2.
$$
Outside the open caps of line radius $\sigma/2$, $P\ge1-2k\omega\ge1/2$. Inside a cap orient $u$ towards its centre $e_a$. For $\theta=\arcsin s(u,e_a)>0$ take the unit speed great circle arc $u(t)$ from $e_a$ to $u$. Its distance to the centre is $\sin t\le\sigma/2$, so all other lines stay at distance at least $\sigma/2$ throughout. For each block, along this arc write $x=e_j^Tu(t)$ and $y=(\lambda_j e_j+b_j)^Tu(t)$. Since $x''=-x$ and $y''=-y$,
$$
 (x^{N-1}y)''=(N-1)(N-2)x^{N-3}(x')^2y+
 2(N-1)x^{N-2}x'y'-Nx^{N-1}y .
$$
The absolute coefficients sum to $N^2$. Both $|x|$ and $|x'|$ are at most one, and $|y|$ and $|y'|$ are bounded by the coefficient block norm. For $j\ne a$ the remaining powers of $x$ supply a factor $\omega$.

Compare $P(u(t))$ with $1-\cos^N t$. The difference has zero initial value and derivative. The central block enters only through its change from $(1,0)$, so the absolute second derivative of the difference is at most
$$
 N^2\|\zeta-\zeta^0\|_{\max}+2kN^2\omega
 \le 1/256+1/(512N)\le1/64.
$$
Thus the error is at most $\theta^2/128\le(\pi^2/512)\sin^2\theta$, whereas $1-\cos^N\theta\ge\sin^2\theta$. This proves the claim at every positive distance in the cap. At its centre equality holds.

### A Gaussian test for the polynomial

Define the Hermite polynomials by $\exp(tx-t^2/2)=\sum_{n\ge0}H_n(x)t^n/n!$. For the standard normal density $\varphi$, expansion of $\varphi(x-t)$ gives $H_n\varphi=(-1)^n\varphi^{(n)}$. Integrating twice by parts on the two half-lines and expanding the density at zero gives
$$
 \alpha_N=\mathbb E[H_N(X_1)|X_1|]=2\varphi^{(N-2)}(0)
 =\mu(-1)^{N/2-1}(N-3)!! .
$$
For unit $e$ and $b\perp e$ consider
$$
 \exp\big(te^TX+s b^TX-(t^2+s^2\|b\|^2)/2\big).
$$
Conditioning on $u^TX$ for unit $u$ integrates out the independent transverse Gaussian. The result is the univariate generating function at $u^TX$ with parameter $t e^Tu+s b^Tu$. After pairing with $\phi_u$, its terms of total degree $N$ are $\alpha_N(t e^Tu+s b^Tu)^N/N!$. Comparing coefficients of $t^N$ and $t^{N-1}s$ gives
$$
 \begin{aligned}
 T_{e,\lambda,b}&=\lambda H_N(e^TX)+H_{N-1}(e^TX)b^TX,\\
 \mathbb E[T_{e,\lambda,b}\phi_u]&=\alpha_N(e^Tu)^{N-1}(\lambda e+b)^Tu .
 \end{aligned}
$$
In the mixed term both coefficients have denominator $(N-1)!$. Differentiation under the expectation is justified by Gaussian exponential moments.

The mean product of two univariate generating functions at the same normal is $\exp(ts)$, hence $\mathbb E H_j(X_1)^2=j!$. Independence and centring give
$$
 \|T_{e,\lambda,b}\|_2^2=\lambda^2N!+\|b\|^2(N-1)! .
$$
Using $(N-1)!!=N!/(2^{N/2}(N/2)!)$ and bounding the largest binomial coefficient below by the average gives
$$
 \frac{N!}{\alpha_N^2}=\frac{(N-1)^2}{\mu^2}\frac{2^N}{\binom N{N/2}}
 \le\frac{(N-1)^2(N+1)}{\mu^2}\le4N^4 .
$$
Take $T=1/\mu-\sum_a T_{e_a,\lambda_a,b_a}/\alpha_N$. Then $\mathbb E[T\phi_u]=P(u)$ and $\|T\|_2\le1/\mu+4kN^2\le8kN^2$. The teacher terms vanish, and all student masses are nonnegative. We obtain
$$
 \tfrac12 M_2\le\mathbb E[Tg]\le8kN^2\delta,\qquad
 M_2\le C_M\delta,\qquad C_M=16kN^2 . \tag{7}
$$

### A local test near each teacher hyperplane

For small tilts we need a coefficient tending to zero with the cutoff. Set
$$
 p_0=1/5000,\qquad t_*=p_0\sigma/(4k),\qquad C_s=10^6,\qquad C_t=4kC_s .
$$
We shall prove
$$
 \sum_{a(i)=a,\ t/2<s_i\le t}r_i\le C_s\delta t^{-3/2},\qquad
 \sum_{s_i\le b_0}r_i s_i^2\le C_t\sqrt{b_0}\,\delta
 \quad(0<t,b_0\le t_*). \tag{8}
$$
Write $X=xe_a+Y$ with $x=e_a^TX$ independent of $Y\in e_a^\perp$. For any $t>0$ define
$D_t=\{|e_j^TY|>2t\text{ for }j\ne a\}$. Each $e_j^TY$ for $j\ne a$ has standard deviation $s(e_j,e_a)\ge\sigma$. A union bound gives $\Pr(D_t^c)\le4kt/(\sigma\sqrt{2\pi})\le2kt/\sigma$.
For $B(x)=\mathbb E_Y[1_{D_t}g(xe_a+Y)]$, conditional Cauchy-Schwarz gives
$|B(x)|^2\le\Pr(D_t)\mathbb E_Y[1_{D_t}g^2]\le\mathbb E_Y[g^2]$, so $\|B\|_{L^2(\varphi)}\le\delta$.
Pair it in Lebesgue measure with $t^{-2}\psi''(x/t)$, where $\psi(y)=16(y-1)^2(2-y)^2$ on $[1,2]$ and zero elsewhere. The absolute pairing is at most
$$
 \delta\left(t^{-3}\int_1^2 |\psi''(y)|^2/\varphi(ty)\,dy\right)^{1/2}
 \le80\delta t^{-3/2}
$$
since $|\psi''|\le32$, $2t\le1$ and $\varphi(1)>1/5$. On $D_t$ teachers are affine on $[t,2t]$. The endpoint values and first derivatives of the bump vanish, so integrating twice by parts leaves only nonnegative student contributions
$2r_i|c|\mathbb E[1_{D_t}\psi(-u_i^TY/(tc))]$ for $c=u_i^Te_a\ne0$, zero otherwise. This follows from the slope jump at the root. Compact support and finite first moments justify averaging.

For a row assigned to $a$ in the shell, $c=c_i\ge\sqrt3/2$ and the unrestricted bump argument has standard deviation $s_i/(tc_i)$ in $[1/2,2]$. On $[5/4,7/4]$ its density is at least $\varphi(7/2)/2$, hence probability at least $\varphi(7/2)/4>p_0$. Indeed $\sqrt{2\pi}<13/5$ and $e^{49/8}<(68/25)^6(8/7)<470$. Removing $D_t^c$ leaves at least $p_0/2$, and $\psi\ge9/16$ there. Thus $80/[\sqrt3(9/16)(p_0/2)]\le C_s$ suffices. Sum the first estimate times $t^2$ over $t=b_0 2^{-j}$, $j\ge0$, and all groups, using $1/(1-2^{-1/2})<4$.
Rows of zero tilt contribute zero to the second bound. In dimension one all shells are empty.

## 4. Recovering the groups and finding a descent direction

### A quantitative cell inequality

For any matrix $B$ of $k$ rows set $f=\mathcal DB=\sum_j\operatorname{sign}(e_j^TX)B_j^TX$.
We claim
$$
 \|f\|_1\ge\nu\|B\|,\qquad h_c=\sigma/(32k),\qquad
 \nu=h_c^2/(60\sqrt k). \tag{9}
$$
Fix $a$, use the previous decomposition $X=xe_a+Y$, and restrict $Y$ to $D_{h_c}$, of probability at least $15/16$.
Write $B_a=\lambda e_a+v$ with $v\perp e_a$. For $|x|\le h_c$ and such $Y$,
$$
 f(xe_a+Y)=C(Y)+xD(Y)+\lambda|x|+\operatorname{sign}(x)v^TY
$$
almost everywhere, since other signs are fixed. On $[-1,1]$ use
$$
 P_o(z)=\operatorname{sign}(z)-3z/2,\qquad P_e(z)=|z|-1/2.
$$
Both have absolute value at most one and annihilate $1,z$ in Lebesgue measure. Parity separates the last two terms, with
$\int P_o\operatorname{sign}=1/2$ and $\int P_e|z|=1/6$ over this interval.
For each fixed $Y\in D_{h_c}$, $\int |f|\varphi(x)dx$ dominates $\varphi(1)$ times the absolute Lebesgue pairing on $[-h_c,h_c]$ with either $P_o(x/h_c)$ or $P_e(x/h_c)$. Taking the absolute value before averaging gives
$$
 \|f\|_1\ge \tfrac15\tfrac{h_c}2\mathbb E[1_{D_{h_c}}|v^TY|]\ge h_c\|v\|/20,
 \qquad
 \|f\|_1\ge \tfrac15\tfrac{h_c^2}6\Pr(D_{h_c})|\lambda|\ge h_c^2|\lambda|/32 .
$$
Indeed the excluded first moment is at most $\sqrt{\Pr(D_{h_c}^c)}\|v\|\le\|v\|/4$, while the full moment is $\mu\|v\|\ge3\|v\|/4$. Thus $\|B_a\|\le(20/h_c+32/h_c^2)\|f\|_1\le60h_c^{-2}\|f\|_1$. Summing squares proves (9), including $d=1$ where $v=0$.

### Group errors

Now take $B_a=\sum_{a(i)=a}r_i u_i-A_a e_a$. Adding and subtracting the signed linear forms gives
$$
 g=\mathcal D B+R,\qquad
 R=\sum_i r_i\big(\phi_{u_i}-\operatorname{sign}(e_{a(i)}^TX)u_i^TX\big)\ge0 .
$$
Conditioning on the teacher coordinate gives $\mathbb E R=\mu\sum_i r_i(1-c_i)\le\mu M_2$. Thus $\nu\|B\|\le\|g\|_1+\|R\|_1\le\delta+\mu M_2$ by (9). Using (7) and projecting each group onto $e_a$ gives
$$
 \|B\|\le C_B\delta,\qquad C_B=(1+\mu C_M)/\nu,\qquad
 \left|\sum_{a(i)=a}r_i-A_a\right|\le\|B_a\|+M_2. \tag{10}
$$
Pointwise, including on the hyperplanes,
$$
 g(x)\ge-\sum_a|B_a^Tx|. \tag{11}
$$

For any nonnegative integrable function $q$ of a projection onto a line or plane, positively homogeneous of degree one, we have
$$
 \mathbb E[|v^TX|q]\le C_P\|v\|\mathbb E q,\qquad C_P=3\mu. \tag{12}
$$
The independent transverse component costs at most $\mu\|v\|\mathbb E q$. Bound the parallel component by $\|v\|$ times the projected radius $R'$. Independence of radius and direction and homogeneity give $\mathbb E[R'q]/\mathbb E q=\mathbb E[(R')^2]/\mathbb E R'$ when $\mathbb E q>0$. This is $1/\mu$ on a line and $2\mu$ on a plane, the latter by integrating the density $s e^{-s^2/2}$ for $s>0$. Both are at most $2\mu$. Using these projections keeps the bound independent of $d$.

### The direction towards a fit

Choose in this order
$$
 C_Q=2\mu C_t C_P\sqrt k C_B,\quad b_0=\min(t_*,1/(4C_Q^2)),\quad
 D_0=C_B+C_M(1+b_0^{-2}),\quad
 \Delta=\min(1,A_-/(2D_0)).
$$
Suppose $\delta\le\Delta$. Keep $I_a=\{i:a(i)=a,\ s_i\le b_0\}$ with mass $R_a=\sum_{i\in I_a}r_i$. Discarded mass is at most $M_2/b_0^2$, hence $|R_a-A_a|\le D_0\delta\le A_a/2$ by (10).
Form $\mathbf W'$ with rows $w_i'=r_i(A_a/R_a)e_a$ on $I_a$ and zero elsewhere. This gives an absolute-value fit. Splitting at $e_a$ and using $\|u_i-e_a\|^2=2(1-c_i)\le2s_i^2$ gives
$$
 \begin{aligned}
 \sum_{r_i>0}\|w_i-w_i'\|^2/r_i
 &\le(b_0^{-2}+4)M_2+2\sum_a(R_a-A_a)^2/R_a\\
 &\le C_D\delta,\qquad C_D=(b_0^{-2}+4)C_M+2kD_0 .
 \end{aligned} \tag{13}
$$
Here we used $|R_a-A_a|\le A_a/2\le R_a$, so $(R_a-A_a)^2/R_a\le D_0\delta$.

The derivative of the student output along $\mathbf W-\mathbf W'$ on active rows is $g+Q$, where
$$
 Q=\sum_a\sum_{i\in I_a}r_i(A_a/R_a)q_i,\qquad
 q_i=\phi_{e_a}-\operatorname{sign}(u_i^TX)e_a^TX\ge0 .
$$
Indeed $D_{u_i}w_i=\phi_{w_i}$ and the targets sum in output to the teacher. Conditioning on the student coordinate now gives $\mathbb E q_i=\mu(1-c_i)\le\mu s_i^2$. Each $q_i$ depends only on the projection onto $\operatorname{span}\{u_i,e_a\}$. Applying (11) and (12) to each term, and using (10) and (8), gives
$$
 \mathbb E[gQ]\ge-C_P\sqrt k C_B\delta\,\mathbb E Q,\qquad
 \mathbb E Q\le2\mu C_t\sqrt{b_0}\,\delta .
$$
Here $A_a/R_a\le2$. The choice of $b_0$ gives
$$
 \mathbb E[gQ]\ge-C_Q\sqrt{b_0}\,\delta^2\ge-\delta^2/2 .
$$

Weighted Cauchy-Schwarz and (13) give
$$
 G\sqrt{C_D\delta}\ge\sum_{r_i>0}\langle d_i,w_i-w_i'\rangle
 =\delta^2+\mathbb E[gQ]\ge\delta^2/2 .
$$
Thus the direction towards the fit has negative derivative at positive loss. Dividing and using $\delta=\sqrt{2L}$ gives $G\ge c_L L^{3/4}$ with $c_L=2^{-1/4}/\sqrt{C_D}$. At zero loss the inequality is immediate.

### The gradient with a learned linear term

Restore the original signs. The absolute-value estimates are unchanged because $D_{-u}=-D_u$. For either choice in (3), $\mathcal E\le\Delta^2/8$ gives $\delta^2\le8\mathcal E\le\Delta^2$, $\|\beta\|\le1$ and, by (1),
$$
 S\le S_*:=kA_++1/\mu\le W+1\le2W .
$$
By (4), $\|\beta\|\le\|\nabla\mathcal E\|$ and
$$
 \tau^2 c_L L^{3/4}\le\tau^2\|\nabla L\|
 \le\|\nabla_Z\mathcal E\|+2\rho\sqrt S\,\|\beta\|
 \le(1+\sqrt{2W})\|\nabla\mathcal E\| .
$$
Subadditivity gives $\mathcal E^{3/4}\le L^{3/4}+\|\beta\|$, since $\|\beta\|^{3/2}\le\|\beta\|$. As $c_L\le1$, $\tau^{-2}\le4$ and $4(1+\sqrt{2W})+1\le16\sqrt W$, we obtain
$$
 \|\nabla\mathcal E\|\ge\frac{c_L}{16\sqrt W}\mathcal E^{3/4}. \tag{14}
$$
For $(1,0)$ put $G_y=(G^2+\|y\|^2)^{1/2}$. By (2), $G_y\le\|\nabla\mathcal E\|\le2G_y$. Also $c_L\mathcal E^{3/4}\le G+\|y\|\le2G_y$, so (14) holds with $G_y$ on the left. On $y=0$ this gives the bound for $G$.

### Polynomial bounds in the teacher data

Use $1\le k\le H$, $N\le514H^3$, $\mu<1$, $C_P<3$ and $C_t\le2^{22}H$. In sequence,
$$
 \begin{aligned}
 C_M&\le16\cdot514^2 H^7\le2^{23}H^7,\\
 \nu^{-1}&=60\cdot32^2 H^2\sqrt k\le2^{16}H^3,\\
 C_B&\le2^{24}H^7\cdot2^{16}H^3=2^{40}H^{10},\\
 C_Q&\le6\cdot2^{22+40}H^{12}\le2^{65}H^{12},\\
 b_0^{-1}&=\max(20000H,4C_Q^2)\le2^{132}H^{24},\\
 D_0&\le2^{40}H^{10}+2^{23+265}H^{55}\le2^{289}H^{55},\\
 C_D&\le(4+2k)D_0\le6kD_0\le2^{292}H^{56}.
 \end{aligned}
$$
Both entries in the minimum defining $\Delta$ are at least $2^{-290}lH^{-55}$, and $c_L\ge2^{-147}H^{-28}$. Thus
$$
 \Delta^2/8\ge2^{-583}l^2H^{-110}\ge\epsilon_0,\qquad
 c_L/(16\sqrt W)\ge2^{-151}H^{-28}/\sqrt W\ge c .
$$
This proves Theorem 1 and the gradient claims for both losses with a learned linear term.

## 5. Smoothness and training

We give a local Lipschitz bound for the gradient, including across zero rows. For unit $u,v$ let $U$ be the event of sign disagreement and $\theta$ their angle. Then
$$
 \Pr(U)=\theta/\pi\le\|u-v\|/2,\qquad
 \mathbb E[1_U(h^TX)^2]\le2\Pr(U)\|h\|^2. \tag{15}
$$
On their plane the angle is uniform and independent of radius, whose second moment is two. The two sectors have total angle $2\theta$, and $\theta/\pi\le\sin(\theta/2)$. Bound the planar component by the radius times the projected norm. The transverse component is independent and centred, so the mixed term vanishes. The collinear cases follow directly. Squaring the derivative difference, or pairing it with $\phi_w$ and using Cauchy-Schwarz on $U$, gives
$$
 \|D_u-D_v\|_{\rm op}^2\le8\Pr(U),\qquad
 \|(D_u^*-D_v^*)\phi_w\|\le4\Pr(U)\|w\|\le2\|u-v\|\|w\| . \tag{16}
$$

On $\|Z\|,\|\widetilde Z\|\le B_0$ the output derivative has norm at most $2B_0$ by rowwise Cauchy-Schwarz. Integrating on the segment bounds the output difference by $2B_0\|Z-\widetilde Z\|$. Changing just the residual in the gradient therefore costs at most $4B_0^2\|Z-\widetilde Z\|$. For a fixed residual $g_{\widetilde Z}$ put $D=B_0^2+A$. The map $p(u)=U_uD_u^*g_{\widetilde Z}$ has norm at most $2D$ and Lipschitz constant $6D$ by (16) and $\|uu^T-vv^T\|_{\rm op}\le2\|u-v\|$. For $s,t\ge0$ use
$$
 \|su-tv\|^2=(s-t)^2+st\|u-v\|^2.
$$
Splitting the difference $sp(u)-tp(v)$ using the smaller radius for the angular term gives a Lipschitz bound $8D$ for each row, including at zero. Summing in squares yields
$$
 \|\nabla L(Z)-\nabla L(\widetilde Z)\|\le12(B_0^2+A)\|Z-\widetilde Z\|. \tag{17}
$$

Write $W_\Sigma(Z)=\sum_i w_i$. Its derivative has blocks $\sqrt{r_i}U_{u_i}$ and norm at most $2B_0$. The same smaller-radius argument with $p(u)=U_u$ gives a Lipschitz bound $4$ for each block as a function of its row. Cauchy-Schwarz across rows thus bounds the operator norm of the derivative difference by $4\|Z-\widetilde Z\|$. On the ball $\|(Z,y)\|\le B_0$ we have
$$
 \|\beta\|\le D_b:=B_0+\rho(B_0^2+A),\qquad
 \|D\beta\|_{\rm op}\le1+2\rho B_0 .
$$
The derivative of $\beta$ has Lipschitz constant at most $4\rho$. Subtracting the products $(D\beta)^*\beta$ at two points and using (17) shows that the gradient of (3) has Lipschitz constant at most
$$
 K_0=12\tau^2(B_0^2+A)+(1+2\rho B_0)^2+4\rho D_b . \tag{18}
$$

On $\mathcal E\le\epsilon_0$ we have $\|Z\|^2\le S_*\le W+1$ and
$\|y\|\le1+\rho(S_*+kA_+)\le2W$. The product norm is at most $B_*=4W$. Use $B_0=2B_*=8W$ in (18). Then $B_0^2+A\le65W^2$, $1+2\rho B_0\le9W$ and $4\rho D_b\le16W+65W^2\le81W^2$, so
$$
 K_0\le(12\cdot65+81+81)W^2=942W^2\le1024W^2.
$$
On the sublevel,
$$
 \|\nabla_{z_i}\mathcal E\|\le2\|z_i\|(\tau^2\delta+\rho\|\beta\|)\le3\|z_i\|,
 \qquad\|\nabla\mathcal E\|\le3\sqrt{2W}+1 .
$$

Local Lipschitz continuity gives unique flow and continuous dependence on initial data. Since $\dot{\mathcal E}=-\|\nabla\mathcal E\|^2$, boundedness in the sublevel gives global continuation. A positive row norm stays at least $e^{-3t}$ times its starting value by the row bound. Zero rows remain zero by uniqueness.

Since $3\sqrt{2W}+1\le6W$, the stated $\eta_0=1/(1024W^2)$ satisfies $\eta_0\le\min(1/6,B_* /(3\sqrt{2W}+1),1/K_0)$. Every fractional update from the sublevel stays in the larger ball and retains at least half the norm of each active row. Integrating the Lipschitz estimate along the step gives
$$
 \mathcal E^+\le\mathcal E-\eta(1-K_0\eta/2)\|\nabla\mathcal E\|^2
 \le\mathcal E-\tfrac\eta2\|\nabla\mathcal E\|^2. \tag{19}
$$
Induction preserves the sublevel and zero rows. On $y=0$ for $(1,0)$ the two methods reduce exactly to training $L$.

At positive loss (14) gives $(\mathcal E^{-1/2})'\ge c^2/2$ in flow. Convexity of $x^{-1/2}$ and (19) give an increment at least $\eta\|\nabla\mathcal E\|^2/(4\mathcal E^{3/2})\ge\eta c^2/4$ for a step ending at positive loss. Integration or summation gives (5) with $\mathcal E$ throughout, since a fit has zero gradient. Solving this bound for $n$ gives the stated step count. The denominator before squaring is at least $(1+t)\min(\mathcal E(0)^{-1/2},a)$.

In flow $-(\mathcal E^{1/4})'\ge(c/4)\|\nabla\mathcal E\|$. For descent, concavity of $x^{1/4}$ gives
$$
 \mathcal E^{1/4}-(\mathcal E^+)^{1/4}
 \ge \tfrac{\eta}{8}\mathcal E^{-3/4}\|\nabla\mathcal E\|^2
 \ge \tfrac{c}{8}\eta\|\nabla\mathcal E\|
$$
from any positive loss. Thus the remaining length from any time or iterate is at most $8\mathcal E^{1/4}/c$. Completeness and continuity give convergence to a fit. This proves Theorem 2 and the upper training bounds for both models with linear terms, completing the proof of the explicit constants theorem.

## 6. The tangent space and sharpness of the exponent

Work with (3), taking the first $k$ rows and $y$ as the main parameters. Let $h=(h_Z,h_y)$ be their displacement from $(Z_*,0)$ and let $\mathcal R_0(h)$ be the residual without extra rows. For $T_a=\sqrt{A_a}U_{e_a}$ put
$$
 J_0 h_Z=\mathcal D((T_a h_{Z,a})_a),\qquad
 J h=D\mathcal R_0(0)h=
 \left(\tau J_0 h_Z,\ h_y+\rho\sum_a T_a h_{Z,a}\right),
 \qquad M=J^*J .
$$
By (9) and $\|\cdot\|_2\ge\|\cdot\|_1$,
$$
 \nu\sqrt{A_-}\|h_Z\|\le\|J_0 h_Z\|_2\le2\sqrt{kA_+}\|h_Z\|.
$$
The sum of the $T_a h_{Z,a}$ has norm at most $2\sqrt{kA_+}\|h_Z\|$. Thus $\|h_Z\|\le C\|Jh\|$ from the first component and $\|h_y\|\le C\|Jh\|$ from the second. There are uniform $0<\lambda\le\Lambda$ with $\lambda I\preceq M\preceq\Lambda I$. In particular
$$
 \|J\|_{\rm op}^2\le4kA_++1+4\rho^2 kA_+\le5W,
$$
by Cauchy-Schwarz on the second component. We take $\Lambda=1024W^2$ so that $\eta_0\Lambda=1$.

For $\|h\|\le\min(1,\sqrt{A_-}/2)$,
$$
 D\mathcal R_0(h)=J+O(\|h\|^{1/2}),\qquad
 \mathcal R_0(h)=Jh+O(\|h\|^{3/2}). \tag{20}
$$
Indeed normalization of each main row is Lipschitz there, since its norm is bounded below by $\sqrt{A_-}/2$. The derivative blocks of the raw row map are Lipschitz by Section 5. Multiplying by the sign derivatives and using (16) gives the first estimate in operator norm after summing over $k$ rows. Integration along the segment gives the second in the residual norm.

The residual contribution of an extra row $\sqrt r\,u$ is $r\Phi(u)$, where for arbitrary $w$ we put
$$
 \Phi(w)=(\tau\phi_w,\rho w),\qquad
 D\Phi(u)v=(\tau D_u v,\rho v)\quad(\|u\|=1).
$$
In particular $D\Phi(u)u=\Phi(u)$. Define
$$
 P_J=JM^{-1}J^*,\qquad a(u)=M^{-1}J^*\Phi(u),\qquad
 \xi(u)=(I-P_J)\Phi(u),\qquad \mathcal H(u)=\|\xi(u)\|^2 .
$$
The normal equations give $J^*\xi=0$ and $P_J$ is the orthogonal projection onto the range of $J$. Since $h_y$ is free, that range is $\operatorname{ran}J_0\oplus\mathbb R^d$. Hence, with $P_0$ the projection onto $\operatorname{ran}J_0$,
$$
 \xi(u)=(\tau(I-P_0)\phi_u,0),\qquad
 \mathcal H(u)=\langle\xi(u),\Phi(u)\rangle=\tau^2\|(I-P_0)\phi_u\|_2^2 . \tag{21}
$$
This eliminates the odd part in the projection while retaining its effect on the dynamics. For $(1,0)$ the $y$ component of $a(u)$ vanishes.

Suppose $d\ge2$. Choose a subspace $E$ containing the teachers, of dimension $\max(2,\dim\operatorname{span}\{e_a\})$. Both methods preserve rows and $y$ in $E$. Indeed reflection fixing $E$ preserves the loss when applied to all rows and $y$, by Gaussian invariance, and the gradient at a fixed point of the reflection is also fixed. The same reflection acts on residuals by changing the Gaussian argument and reflecting the vector component. It commutes with the tangent construction, so uniqueness of the least-squares solution gives $a(u)$ in $E$ row by row for $u\in E$. Equivalently, transverse tangent terms in the first component are orthogonal to functions of the projected Gaussian by conditional centring.

Let $\mathcal H_*$ be the maximum of $\mathcal H$ on the unit sphere of $E$. The continuous function $\mathcal H$ vanishes on teacher lines, where a radial tangent gives $\phi_u$. The polynomial test from Section 3 gives a quantitative bound elsewhere. The differentiable function
$$
 w\longmapsto\mathbb E[T\phi_w]=\|w\|P(w/\|w\|)\qquad(w\ne0)
$$
is nonnegative and vanishes at every teacher. Its derivative there is zero, so $T\perp\operatorname{ran}J_0$. By Cauchy-Schwarz and the norm bound in Section 3, $\mathcal H(u)\ge\tau^2P(u)^2/(8kN^2)^2$, positive off the teacher lines. On any unit circle in $E$ the fraction with $|e_a^Tu|>\cos(\pi/(4k))$ is at most $1/(2k)$, since the projection of $e_a$ onto the circle's plane has norm at most one. Some direction avoids all these arcs and has $P(u)\ge\sin^2(\pi/(4k))/2$. As $\tau\ge1/2$,
$$
 \mathcal H_*\ge h_*:=\frac{\sin^4(\pi/(4k))}{16(8kN^2)^2}>0 . \tag{22}
$$

To prove sharpness of the exponent take a maximizing $u$, main displacement $h=-ra(u)$ and one extra row $\sqrt r\,u$, with any remaining rows zero. The inverse bound on $M$ gives $\|a(u)\|\le C$. By (20),
$$
 \mathcal R=r\xi(u)+O(r^{3/2}),\qquad
 \nabla_h\mathcal E=(J+O(\sqrt r))^*\mathcal R=O(r^{3/2}).
$$
Here $J^*\xi=0$. The extra gradient is $\sqrt r\,U_u D\Phi(u)^*\mathcal R$, of norm at most $2\sqrt r\,\|\mathcal R\|$. By (22) the loss is bounded above and below by positive multiples of $r^2$. The gradient is therefore of order $r^{3/2}$ by (14) and the upper estimates. For every $\alpha<3/4$ the ratio $\|\nabla\mathcal E\|/\mathcal E^\alpha$ tends to zero as $r\downarrow0$. These points converge to the specified padded fit. For the absolute-value network they have $y=0$, so they also prove sharpness in the original coordinates.

## 7. A lower rate for the whole trajectory

We continue to use both choices in (3). Start with $h(0)=0$ and one extra row $\sqrt{r_0}u_0$ with $u_0$ on the unit sphere of $E$. Further rows stay zero. Write the moving row as $\sqrt r\,u$. The initial loss is $(\tau^2+\rho^2)r_0^2/2$. For all sufficiently small $r_0>0$, Section 5 bounds the total length by $C\sqrt{r_0}$ and keeps the extra row nonzero at finite times. Thus uniformly in $u_0$ and in time,
$$
 0<r\le C_R r_0,\qquad \|h\|\le C\sqrt{r_0}. \tag{23}
$$
In particular (20) applies. For every allowed step $\eta\Lambda\le1$ by Section 6.

The functions $a,\xi$ are bounded and Lipschitz on the sphere, since $\|\phi_u-\phi_v\|_2\le\|u-v\|$. With $P_u=I-uu^T$ the spherical gradient is
$$
 \nabla_S \mathcal H(u)=2P_u D\Phi(u)^*\xi(u). \tag{24}
$$
This follows by differentiating the squared norm and using $P_J\xi=0$. For $u\in E$ this gradient belongs to $E$ by reflection. It is bounded and Hölder continuous of exponent $1/2$ by (16). Extending $\mathcal H$ to $x\mapsto \mathcal H(x/\|x\|)$ near the sphere multiplies the spherical gradient by $1/\|x\|$ at the normalized direction. Integrating along short chords gives
$$
 \mathcal H(v)-\mathcal H(u)=\langle\nabla_S \mathcal H(u),v-u\rangle+O(\|v-u\|^{3/2}) . \tag{25}
$$

### Tracking the main parameters

Put $p=h+ra(u)$. We prove
$$
 \|h\|\le Cr,\qquad \|p\|\le Cr(e^{-\gamma t}+\sqrt r),\qquad \gamma=\lambda/2. \tag{26}
$$
The exponential term accounts for the initial displacement from the projected solution.

While $\|h\|\le Kr$ for a fixed $K$, (20) and $J^*\xi=0$ give
$$
 \mathcal R=Jp+r\xi(u)+O_K(r^{3/2}),\qquad
 \nabla_h\mathcal E=Mp+O_K(r^{3/2}),\qquad \|\mathcal R\|\le C_K r. \tag{27}
$$
Indeed $\|p\|\le(K+\sup\|a\|)r$ and the derivative error times the residual is $O_K(r^{3/2})$. Put $d_u=D\Phi(u)^*\mathcal R$ and $v=U_u d_u$. The extra gradient is $\sqrt r\,v$. Taking radial and tangential components in flow gives exactly
$$
 \dot r=-4r\langle\mathcal R,\Phi(u)\rangle,\qquad \dot u=-P_u d_u . \tag{28}
$$
In descent the new row is $\sqrt r(u-\eta v)$. Squaring and normalizing give
$$
 r^+/r=1-4\eta\langle\mathcal R,\Phi(u)\rangle+\eta^2\|v\|^2,\qquad
 u^+-u=-\eta P_u d_u+O_K(\eta^2 r^2). \tag{29}
$$
The derivative of normalization at $u$ is $P_u$ and its second derivative is uniformly bounded within distance $1/2$ of $u$, by differentiating $x/\|x\|$. Here $\eta\|v\|\le1/2$ by the row bound in Section 5.

Thus $|\dot r|\le C_Kr^2$ and $\|\dot u\|\le C_Kr$, with the same bounds times $\eta$ for step differences. The change in $ra(u)$ per unit time is $O_K(r^2)$ by the product rule and bounded derivative of $a$, or by differencing and using its Lipschitz bound. Hence
$$
 \dot p=-Mp+O_K(r^{3/2}),\qquad
 p^+=(I-\eta M)p+O_K(\eta r^{3/2})
$$
for the respective methods. Since $\eta\Lambda\le1$, the linear step satisfies $\|I-\eta M\|_{\rm op}\le1-\eta\lambda$.

For $s=1,3/2$ let $y_s=\|p\|/r^s$. In flow differentiation gives
$$
 D^+y_s\le(-\lambda+C_Kr)y_s+C_Kr^{3/2-s},
$$
where $D^+$ denotes the upper right derivative, using $\|\dot p\|$ for the norm derivative at zero. In descent $r^+/r\ge1-C_K\eta r$ gives, for small $r_0$ by (23),
$$
 y_s^+\le(1+C_K\eta r)\big[(1-\eta\lambda)y_s+C_K\eta r^{3/2-s}\big].
$$
This uses the bound on $h$ only at the old iterate. Fix a uniform bound $B\ge\sup\|a(u)\|$ from Section 6 and take $K=2B+2$. By decreasing $r_0$ uniformly, the two inequalities give
$$
 D^+y_s\le-\gamma y_s+C_K r^{3/2-s},\qquad
 y_s^+\le(1-\eta\gamma)y_s+C_K\eta r^{3/2-s}. \tag{30}
$$
First take $s=1$ and require $C_K\sqrt{C_Rr_0}\le\gamma$. Since $y_1(0)\le B$, integration with the exponential factor or induction gives $y_1\le B+1$. Thus $\|h\|/r\le2B+1<K$ at any proposed first exit in flow or at the next iterate. The bound holds for all time. For $s=3/2$ integration or summation of (30) now gives
$$
 y_{3/2}\le B r_0^{-1/2}e^{-\gamma t}+C_K/\gamma .
$$
Multiplying by $r^{3/2}$ and using $r/r_0\le C_R$ proves (26).

### Controlling the radius and angle

By (27) to (29) we have $|\dot r|\le Cr^2$ or $|r^+-r|\le C\eta r^2$. Taking $r_0$ small ensures $r^+\ge r/2$, so $1/r^+-1/r\le2C\eta$. The flow derivative of $1/r$ is bounded above by $C$. Both give
$$
 r(t)\ge(r_0^{-1}+C_2t)^{-1}. \tag{31}
$$
Put $E_t=e^{-\gamma t}+\sqrt r$. Equations (26) and (27) give $\mathcal R=r\xi+O(rE_t)$. From (24), (28) and (29),
$$
 \dot u=-\tfrac r2\nabla_S \mathcal H(u)+O(rE_t),\qquad
 (u^+-u)/\eta=-\tfrac r2\nabla_S \mathcal H(u)+O(rE_t)
$$
in the two cases, since $\eta r^2\le C r^{3/2}$. The leading term in the change of $\mathcal H$ per unit time is $-r\|\nabla_S \mathcal H\|^2/2$. The gradient is bounded and the remainder from (25) per unit time is $O(\sqrt\eta\,r^{3/2})$. Therefore
$$
 \frac{d}{dt}\mathcal H(u(t))\le C rE_t,\qquad \mathcal H(u^+)-\mathcal H(u)\le C\eta rE_t . \tag{32}
$$
Projection of (27) by $I-P_J$ removes the entire $Jp$ term even during the initial transient. In particular
$$
 \|\mathcal R\|\ge r\sqrt{\mathcal H(u)}-C r^{3/2}. \tag{33}
$$

Whenever $\mathcal H(u)\ge \mathcal H_*/2$, take $r_0$ small enough that $C\sqrt{C_Rr_0}\le\sqrt{h_*/2}/2$ in (33). Then $\mathcal E\ge h_*r^2/16$. The upper rate already proved, with the initial loss above, implies at every such time
$$
 r(t)\le C(r_0^{-1}+t)^{-1}. \tag{34}
$$
On any interval where $\mathcal H\ge \mathcal H_*/2$, the total increase between its endpoints is at most $C\sqrt{r_0}$ by (32). Indeed the integral of $r e^{-\gamma t}$ is bounded by $C_Rr_0/\gamma$ using (23), and the integral of $r^{3/2}$ on the interval is at most $C\int_0^\infty(r_0^{-1}+t)^{-3/2}\,dt=2C\sqrt{r_0}$ by (34). For descent the same estimates hold for sums weighted by $\eta$, with additional terms at most $C\eta_0(r_0+r_0^{3/2})$. For each decreasing majorant the left sum on the whole grid is at most its integral plus $\eta$ times its initial value. These estimates are uniform in the terminal time and step.

### Choosing one initial direction for all times

Fix any finite horizon $T$, a grid time for descent. The endpoint map $u_0\mapsto u(T)$ on the sphere of $E$ is continuous and homotopic to the identity by following the trajectories. In descent interpolate each update linearly before normalizing the extra row. Its norm stays positive throughout by Section 5. This gives a continuous homotopy also for descent.

We recall why such a sphere map is onto. If it missed a point it would contract to a constant by stereographic projection, so the identity would also contract. Such a contraction would give a continuous map from the closed unit ball to its sphere equal to the identity on the boundary, by following the contraction as the radius decreases from one to zero. To see the impossibility directly, write $j=\dim E\ge2$. Extend this map constantly along rays outside the ball and convolve with a smooth nonnegative kernel of integral one supported in a sufficiently small ball. Uniform continuity near the ball gives a smooth approximation $f$ within $1/4$ of the map on the ball. In a thin boundary collar the original map is within $1/4$ of $x$ by continuity and its boundary values. A smooth radial cutoff there interpolates $f$ to $x$ near the boundary, giving a smooth map $F$ equal to $x$ near the boundary and everywhere within $1/2$ of the original map. It never takes values of norm below $1/2$.

Choose a smooth nonnegative function $q$ of integral one supported in $\|x\|<1/2$ and set $Q(x)=\int_0^{x_1}q(s,x_2,\ldots,x_j)\,ds$. For any smooth map $F$ the exterior derivative of
$$
 Q(F)\,dF_2\wedge\cdots\wedge dF_j
$$
is $q(F)\det(DF)\,dx_1\wedge\cdots\wedge dx_j$, by the product rule and alternation. Its integral over the ball depends only on the boundary form by integration by parts. For the constructed $F$ this integral is zero, while for the identity it is one, with identical boundary forms. The contradiction proves that the endpoint map is onto.

Choose a preimage of a maximizer, so $\mathcal H(u(T))=\mathcal H_*$. If there were a value below $\mathcal H_*/2$, in flow start the final interval at the last equality with $\mathcal H_*/2$. In descent start at the grid point just after the last value below $\mathcal H_*/2$. The entering step increases $\mathcal H$ by at most $C\eta r_0$ by (23) and (32), even if it ends at $T$. On the final interval the increase is at most $C\sqrt{r_0}$ by (34) and the preceding estimates. Taking $r_0$ uniformly small makes the combined gain less than $h_*/2$, a contradiction.

For each horizon the initial directions keeping $\mathcal H\ge \mathcal H_*/2$ through that horizon form a nonempty closed set by continuity. These sets are nested as the horizon increases. Compactness of the sphere gives a common direction for an unbounded sequence of horizons, hence for all times. Only the inequality throughout the interval is imposed in this intersection. For this single start $\mathcal E\ge h_* r^2/16$ always. Together with (31) this proves the lower bound in (6), and (5) gives the upper bound. When $k\ge2$ the distinct lines span at least two dimensions, so $E$ can be the teacher span. For $(1,0)$ the whole path has $y=0$. This proves the claimed slow rates in Theorems 3 and 4.

## 8. Exact width and the one-dimensional restriction

At $m=k$ each retained group in Section 4 has positive mass for sufficiently small loss. There is exactly one active row per group and no other row. For $L$, after signs and permutation, (10) gives $\|\mathbf W-V_{\rm rows}\|\le C\delta$ with $V_{\rm rows}=(v_a)_a$. The inverse map $w\mapsto w/\sqrt{\|w\|}$ has derivative
$$
 \|w\|^{-1/2}(I-\widehat w\widehat w^T/2),\qquad \widehat w=w/\|w\|,
$$
bounded on the balls of radius $A_-/2$ about the teachers. Hence $\|Z-Z_*\|\le C\delta$. With $h_Z=Z-Z_*$, the first component of (20) for $(1,0)$ gives
$$
 \nabla L=J_0^*J_0 h_Z+O(\|h_Z\|^{3/2}),\qquad \delta\le C\|h_Z\|.
$$
The positive lower singular bound in Section 6 implies $\|\nabla L\|\ge c_e\sqrt L$ for small loss. This inequality is invariant under the signs and permutation used to prove it.

For one teacher and rows on its line, $g=(S-A_1)\phi_{e_1}$. Thus $\delta=|S-A_1|$, $G=\sqrt S\,\delta$ and $\nabla L=2(S-A_1)Z$ by (2). The line is invariant, and $S$ is bounded above and away from zero at small loss. This gives the same exponent at every width on the line.

For absolute values with a linear term the squared gradient adds $\|y\|^2$ and the dynamics in $Z$ are unchanged. More generally the estimates preceding (14) transfer $\|\nabla L\|\ge c_e\sqrt L$ to $\|\nabla\mathcal E\|\ge c_e'\sqrt{\mathcal E}$ wherever the former holds. Thus the exact-width conclusion applies also to ReLU, as does the one-teacher conclusion in dimension one. In higher dimensions for ReLU the line is invariant when the rows and $y$ all start on it, by reflection.

Taking a common $0<c_e\le1$ on a sufficiently small sublevel within $\mathcal E\le\epsilon_0$, the differential identity for the loss and (19) give respective decay factors $e^{-c_e^2t}$ and $(1-\eta c_e^2/2)^n$. The latter base is positive throughout $0<\eta\le\eta_0$. On the bounded sublevel (2) and (4) give $\|\nabla\mathcal E\|\le C\sqrt{\mathcal E}$. Rescaling the teacher rows of the padded fit slightly while fixing $b=b_*$ gives arbitrarily small positive losses in each case. This excludes every exponent below $1/2$ and completes the proofs.

## References

[1] M. Zhou, R. Ge, C. Jin. A Local Convergence Theory for Mildly Over-Parameterized Two-Layer Neural Network. COLT 2021, PMLR 134, arXiv:2102.02410.
