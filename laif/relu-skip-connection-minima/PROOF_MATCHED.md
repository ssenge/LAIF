# Orthonormal teachers at matched width

## Statements

Let $1\le k\le d$, $m\ge k$, $X\sim N(0,I_d)$, and let the teacher consist of $k$ orthonormal vectors, taken as the first $k$ coordinate vectors by orthogonal invariance. All student parameters are free. Write
$$
 F(W)=\tfrac12\mathbb E\left(\sum_{i=1}^m|w_i^TX|-\sum_{j=1}^k|X_j|\right)^2.
$$
Count the distinct unoriented lines of nonzero students and call their number $n$.

**Theorem 1.** Every local minimum with $n\le k$ has zero loss. In particular this holds for $m=k$ in all dimensions. The nonzero students at such a minimum lie on the teacher lines with total length one on each.

**Theorem 2.** In $\mathbb R^k$, any $k$ independent stationary rows with positive semidefinite Hessian are the signed coordinate vectors in some order.

The finite checks are in [`sim/certify_matched.py`](sim/certify_matched.py). All terminating decimals in the proofs denote rationals.

## Reductions and scalar facts

We use the rank theorem (Theorem 1) of [PROOF_ORTHONORMAL.md](PROOF_ORTHONORMAL.md) and its zero-row, confinement and merging lemmas. At a positive-loss local minimum these give nonzero rows spanning precisely the teacher space. The merged rows, formed by adding lengths on each line, are still a local minimum there, since displacements can be lifted by splitting in the original proportions. Thus $n\le k$ forces $n=k$ and independence. The kernel is twice continuously differentiable at nonzero rows by the kernel formulas there. Theorem 2 therefore suffices. For $k=1$ the result follows from optimizing total length. At zero loss continuity and full support give equality of outputs everywhere. Each line is detected by the jump of the normal derivative at a generic point of its perpendicular hyperplane, outside all other such hyperplanes. The jump is twice the total length. In dimension one the length conclusion follows directly.

For the rest of the matched proof take $k\ge2$ and the hypotheses of Theorem 2. Use the normalization $PF$ and the following notation.
$$
\begin{gathered}
 P=\pi/2,\quad \gamma=P-1,\quad s(t)=\sqrt{1-t^2},\quad \alpha(t)=\arcsin t,\quad
 \phi(t)=s(t)+t\alpha(t)-1,\quad T(t)=\alpha(t)-t=t b(t),\quad b(0)=0,\\
 w_i=r_i u_i,\quad \|u_i\|=1,\quad U=(u_i^T)_i,\quad G=UU^T,
 \quad R=\sum r_i,\quad \delta=k-R,\quad a=1+\delta/\gamma,\\
 A_i=\sum_l\phi(u_{il}),\quad D_i=\sum_l u_{il}^2 b(u_{il}),\quad
 Z_i=T(u_i)-D_i u_i,\quad V_i=\|Z_i\|^2,\\
 Q_i=\sum_{j\ne i}r_j G_{ij}^2,\quad O_i=\sum_{j\ne i}r_j G_{ij}\alpha(G_{ij}),\quad h_i=P r_i+O_i,
 \quad d_i=\sum_{j\ne i}G_{ij}^2.
\end{gathered}
$$
Vector functions act entrywise. By the radial and tangential kernel derivatives in the cited proof,
$$
 \gamma r_i=\delta+A_i-\sum_{j\ne i}r_j\phi(G_{ij}),\qquad
 Z_i=\sum_{j\ne i}r_j\alpha(G_{ij})u_j-O_i u_i. \tag{1}
$$
We record the details relevant to constants. For $p\in[0,1]$,
$$
 b(\sqrt p)=\sum_{l\ge1}c_l p^l,\quad
 \phi(\sqrt p)/p=1/2+\sum_{l\ge1}c_l p^l/(2l+2),\quad
 c_l=\binom{2l}l/(4^l(2l+1)).
$$
Integrate the binomial series and use continuity, with $\phi(\sqrt p)/p=1/2$ at $p=0$. Then $1/2\le A_i\le\gamma$, $T'\ge3b$ in the interior, $A_i\le.5+D_i/4$ and $2\phi(t)\le t\alpha(t)\le(P/\gamma)\phi(t)$. The last upper ratio follows by pairing indices in the cross product of the series at $p$ and 1, since the coefficient ratios increase. Summing (1) gives $(k+\gamma)\delta=\sum_i(\gamma-A_i)+\sum_{i\ne j}r_j\phi(G_{ij})\ge0$. Thus $a\ge1$, $r_i\le a$, $h_i\le Pa$, $Q_i\le O_i$ and $Q_i\le2\gamma(a-r_i)$. Indeed $\gamma r_i\le\delta+\gamma$ and $Q_i\le O_i$ since $t\alpha(t)\ge t^2$. Also $\frac12Q_i\le\sum_{j\ne i}r_j\phi(G_{ij})\le\delta+\gamma-\gamma r_i$ and $O_i\le(P/\gamma)\sum_{j\ne i}r_j\phi(G_{ij})\le P(a-r_i)$.

For one row let $x$ be its largest absolute coordinate, $p=x^2$, $B=b(x)$, $s=s(x)$, and
$$
 A_0=\phi(x)+(1-p)/2,\quad U_0=\min(.5+.071p,\phi(x)+\phi(s)),\quad
 V_0=B^2\begin{cases}1/4&p\le.5,\\p(1-p)&p>.5.\end{cases}
$$
Then $A_0\le A\le U_0$ by the series, using $\sum u_l^4\le p$ and combining the remaining squared coordinates by superadditivity of positive integer powers. With probabilities $u_l^2$, $D,V$ are the mean and variance of $b(u_l)$. Hence $pB\le D\le B$, $V\le D(B-D)\le V_0$. We use
$$
 V_0<.0975^2,\qquad A_0\ge.5+3.6V_0,\qquad A_0/\gamma-B\ge1-\gamma+23V_0. \tag{2}
$$
Details of all scalar certificates are given below. Also $t\alpha(t)-T(t)\ge\phi(t)/\gamma$ for $0\le t\le1$. The difference vanishes at both ends, its derivative starts at zero and its second derivative is $[1/(1+t)-(1/\gamma-1)]/s(t)$, changing sign once from positive to negative. Thus with $M_i=\sum_j r_j|T(G_{ij})|$, including the diagonal,
$$
 h_i-D_i-M_i\ge (\delta+A_i)/\gamma-D_i\ge a-\gamma+23V_i. \tag{3}
$$
The first inequality follows from $h_i-M_i=r_i+\sum_{j\ne i}r_j(|G_{ij}|\alpha(|G_{ij}|)-T(|G_{ij}|))$ and (1). The second is (2).

## The least eigenvalue exceeds .107

Let $\lambda=\lambda_{\min}(G)>0$, $v$ a unit eigenvector, $w_i'=v_i^2$, $S=\sum_i w_i'/r_i$. If all lengths are at least $r\ge0$, (1) and the eigenvector equation give
$$
 V_i\ge\lambda(O_i^2+rO_i)\ge\lambda r^2 d_i,\qquad
 (1-\lambda)^2 w_i'\le d_i(1-w_i'). \tag{4}
$$
Indeed squared coefficients in the row combination for $Z_i$ sum to at least $O_i^2+r O_i$, and the second bound is Cauchy-Schwarz.

Use the variation $v_i z$ with $z=U^Tv/\sqrt\lambda$, $t_i=u_i^Tz=\sqrt\lambda v_i$. By (3) of PROOF_ORTHONORMAL.md the contracted Hessian $H_{ij}=z^T(\nabla^2 PF)_{ij}z$ satisfies, with $c=G_{ij}$ for $i\ne j$,
$$
\begin{split}
 H_{ij}&=\alpha(c)+E_{ij},\qquad E_{ij}=[2t_it_j-c(t_i^2+t_j^2)]/s(c),\\
 r_i H_{ii}&\le Pr_i-(h_i-D_i)(1-t_i^2)+\sum_{j\ne i}r_j J_{ij},\qquad
 J_{ij}=(t_j-ct_i)^2/s(c).
\end{split} \tag{5}
$$
The inequality uses the teacher denominators $\le1$, with zero projected numerator at parallelism, and $B_i=1+D_i-h_i$ from (2) of PROOF_ORTHONORMAL.md. Subtract $G$ at cost $\lambda$ and charge $T(c)$ by $2|v_i v_j|\le w_i' r_j/r_i+w_j' r_i/r_j$. The diagonal $\gamma r_i$ is included in $M_i$. By (3), before adding the $J,E$ terms the bound is
$$
 \lambda+\sum_i\frac{w_i'}{r_i}\left[\gamma-a-23V_i+Pa\lambda w_i'\right]. \tag{6}
$$

Here is a useful coarse estimate. On any symmetric subset of pairs with $s(c)\ge s_0$ and $Q_i\le o a$, the $J$ contribution is at most $\lambda aS(1+\sqrt o)^2/s_0$, by the weighted triangle inequality applied to each row. The $E$ contribution is at most $\lambda aS(2+2\sqrt o)/s_0$. Indeed the first part uses $\sum_{i\ne j}w_i'w_j'\le1\le aS$ and the second uses
$$
 \sum_{i\ne j}|v_i|^3|c v_j|\le\sqrt S\sum_i|v_i|^3\sqrt{Q_i}
 \le S\max_i\sqrt{r_i Q_i}.
$$
For the full set one can subtract $\lambda\sum_i(w_i')^2/s_0$ from the $J$ bound by omitting the self term in $\sum_j r_j v_j^2$, and twice this amount from the $E$ bound.

*The range $\lambda\le.026$.*
For $i\ne j$ put $\theta_{ij}=w_i'r_j/r_i$. Then $\theta_{ij}\theta_{ji}=w_i'w_j'=v_i^2v_j^2$, so
$\theta_{ij}+\theta_{ji}\ge2|v_iv_j|$, and $\sum_{i\ne j}\theta_{ij}|T(G_{ij})|$ is the total charge for $T$ used to obtain (6).
For $\{i,j\}$ unordered put, with $c=G_{ij}$,
$$
\Gamma_{ij}=\theta_{ij}J_{ij}+\theta_{ji}J_{ji}+2v_iv_j\big(T(c)+E_{ij}\big)-(\theta_{ij}+\theta_{ji})\,|T(c)| .
$$
Write $\sum_{ij}v_iv_jH_{ij}=\sum_iv_i^2H_{ii}+\sum_{i\ne j}v_iv_j\,(G_{ij}+T(G_{ij})+E_{ij})$ (from $\alpha=G+T$), where $\sum_{i\ne j}v_iv_jG_{ij}=v^TGv-\sum_iv_i^2=\lambda-1$.
By (5) and $t_i^2=\lambda w_i'$,
$$
\sum_iv_i^2H_{ii}=\sum_i\frac{w_i'}{r_i}\,r_iH_{ii}\le P-\sum_i\frac{w_i'}{r_i}(h_i-D_i)+\lambda\sum_i\frac{(w_i')^2}{r_i}(h_i-D_i)+\sum_{i\ne j}\theta_{ij}J_{ij}.
$$
Now $P-1=\gamma=\sum_i(w_i'/r_i)\,\gamma r_i$ and $M_i=\gamma r_i+\sum_{j\ne i}r_j|T(G_{ij})|$, so
$$
\sum_i\frac{w_i'}{r_i}\gamma r_i-\sum_i\frac{w_i'}{r_i}(h_i-D_i)=-\sum_i\frac{w_i'}{r_i}(h_i-D_i-M_i)-\sum_{i\ne j}\theta_{ij}|T(G_{ij})|.
$$
Collecting the terms of each unordered pair gives the exact form (6a) of the bound (6), in which the
term $2v_iv_jT(G_{ij})$ of a pair is not yet bounded by $(\theta_{ij}+\theta_{ji})|T(G_{ij})|$:
$$
\sum_{ij}v_iv_jH_{ij}\le\lambda-\sum_i\frac{w_i'}{r_i}\big(h_i-D_i-M_i\big)+\lambda\sum_i\frac{(w_i')^2}{r_i}(h_i-D_i)+\sum_{\{i,j\}}\Gamma_{ij}.
\tag{6a}
$$
By (3), $h_i-D_i-M_i\ge a-\gamma\ge.429\,a$ (as $a\ge1$ and $\gamma<.571$), and $\sum_iw_i'/r_i=S\ge1/a$ because $r_i\le a$;
also $h_i\le Pa$, $w_i'\le1$ and $P<1.571$. Hence the first three terms of (6a) are at most $aS\,[-.429+(1+1.571)\lambda]$ (use $\lambda\le\lambda aS$).
It remains to bound $\sum_{\{i,j\}}\Gamma_{ij}$ by $aS\cdot\lambda\,(3+(3+4\sqrt{1.142}+1.142)/.866)$. Split the pairs by $|G_{ij}|$.

*Pairs with $|G_{ij}|<.5$.* Here $2v_iv_jT\le(\theta_{ij}+\theta_{ji})|T|$, so $\Gamma_{ij}\le\theta_{ij}J_{ij}+\theta_{ji}J_{ji}+2|v_iv_jE_{ij}|$. Since
$Q_i\le2\gamma(a-r_i)\le1.142\,a$ and $s(c)\ge.866$, the coarse estimate above (with $o=1.142$, $s_0=.866$) bounds the sum of these terms over all such
pairs by $\lambda aS\,(3+4\sqrt{1.142}+1.142)/.866$.

*Pairs with $|G_{ij}|\ge.5$.* Put $m_c=\min(.026,1-|c|)$. Then $t_i^2+t_j^2=\lambda(w_i'+w_j')\le\lambda\le m_c$: the first inequality holds because
$\sum w_i'=1$, and $\lambda\le1-|c|$ because $1-|c|$ is the smaller eigenvalue of the principal submatrix $\begin{pmatrix}1&c\\c&1\end{pmatrix}$ of $G$.

*Claim.* Let $c\in[.5,1)$, $T=T(c)$, $s=s(c)$, $m_c=\min(.026,1-c)$, and let $t_i,t_j$ be real with $t_i^2+t_j^2\le m_c$. Put
$J=(t_j-ct_i)^2/s$ and $E=[2t_it_j-c(t_i^2+t_j^2)]/s$. Then
$$
J+\big(|T+E|-2|t_it_j|\big)_+\le T+t_j^2. \tag{7}
$$
For $c\le-.5$ the same holds for the pair $(-c,\,t_i,\,-t_j)$ with $T=T(|c|)$; indeed $u_j\mapsto-u_j$ changes the signs of $c$, $t_j$ and $E$ and of $T(c)$ and leaves
$J$, $|T+E|$, $|t_it_j|$, $|T|$ and $t_j^2$ unchanged. So (7) holds for both orders $(i,j)$ and $(j,i)$ of every pair with $|G_{ij}|\ge.5$, with $|T(G_{ij})|$ for $T$ on the right.

*Proof of the claim.* There are three cases.
(a) $|T+E|\le2|t_it_j|$. Then the left side is $J$, and we need $J-t_j^2\le T$. The form $J-t_j^2=[c^2t_i^2-2ct_it_j+(1-s)t_j^2]/s$ is at most
$[(c^2+c)t_i^2+(1+c-s)t_j^2]/s$ (use $2|t_it_j|\le t_i^2+t_j^2$), and $c^2+c\ge1+c-s$ because $s\ge s^2=1-c^2$. So $J-t_j^2\le m_c(c^2+c)/s$.
(b) $T+E\ge0$ and $T+E>2|t_it_j|$. Then we need $J+E-2|t_it_j|\le t_j^2$. Now $J+E=[(c^2-c)t_i^2+(1-c)t_j^2+2(1-c)t_it_j]/s$ and
$(1-c)/s=\sqrt{(1-c)/(1+c)}\le1$, $c^2-c\le0$, so $J+E\le t_j^2+2|t_it_j|$.
(c) $T+E<0$ and $-T-E>2|t_it_j|$. Then we need $J-E-t_j^2-2|t_it_j|\le2T$. Now $J-E=(1+c)[t_j^2+ct_i^2-2t_it_j]/s$, so
$J-E-t_j^2-2|t_it_j|\le\frac{c^2+c}s\,t_i^2+\frac{1+c-s}s\,t_j^2+2\,\frac{1+c-s}s\,|t_it_j|\le m_c\Big[\frac{c^2+c}s+\frac{1+c-s}s\Big]=m_c\Big[\frac{(1+c)^2}s-1\Big],$
using that the largest eigenvalue of a $2\times2$ form with nonnegative entries is at most the larger diagonal entry plus the off-diagonal entry, and $(c^2+c)\ge(1+c-s)$ as in (a).
Cases (a) and (c) reduce the claim to the two inequalities
$$
m_c\,\frac{c^2+c}{s(c)}\le T(c),\qquad m_c\Big[\frac{(1+c)^2}{s(c)}-1\Big]\le2\,T(c),\qquad .5\le c<1. \tag{7a}
$$
These are the two numbers bounded by `spectrum`: $T$ is increasing ($T'=1/s-1\ge0$), the factors $(c^2+c)/s$ and $(1+c)^2/s$ are increasing, and $m_c\le\min(.026,1-x)$ on a cell $[x,y]$,
so on the cells $[i/10^4,(i+1)/10^4]$, $5000\le i<10^4$, it suffices to compare the lower bound of $T$ at the left end with the upper bounds of the increasing factors at the right end times $\min(.026,1-x)$. On the last cell $m_c\le1-c$ gives the bounds
$\sqrt{1-c}\,c\sqrt{1+c}\le2\sqrt{1-c}$ and $\sqrt{1-c}\,(1+c)^{3/2}\le4\sqrt{1-c}$, at most $.04$, against $T>.55$.

*The charge.* Let $|G_{ij}|\ge.5$ and put $x=|T+E_{ij}|$, $y=2|t_it_j|$, $\beta=2|v_iv_j|\le\theta_{ij}+\theta_{ji}$. Multiply (7) for $(i,j)$ by $\theta_{ij}$, for $(j,i)$ by $\theta_{ji}$, and add:
$$
\theta_{ij}J_{ij}+\theta_{ji}J_{ji}\le(\theta_{ij}+\theta_{ji})|T|+\theta_{ij}t_j^2+\theta_{ji}t_i^2-(\theta_{ij}+\theta_{ji})(x-y)_+ .
$$
Since $2v_iv_j(T+E)\le\beta x$,
$$
\Gamma_{ij}\le\theta_{ij}t_j^2+\theta_{ji}t_i^2+\beta x-(\theta_{ij}+\theta_{ji})(x-y)_+ .
$$
If $x\le y$ the last two terms are at most $\beta x\le\beta y$. If $x>y$ they are at most $\beta x-\beta(x-y)=\beta y$. Thus
$$
\Gamma_{ij}\le\theta_{ij}t_j^2+\theta_{ji}t_i^2+\beta y=\theta_{ij}t_j^2+\theta_{ji}t_i^2+4\lambda\, w_i'w_j' .
$$
Now $\sum_{i\ne j}\theta_{ij}t_j^2=\lambda\sum_i\frac{w_i'}{r_i}\sum_{j\ne i}r_jw_j'\le\lambda\,a\,S$ because $r_j\le a$ and $\sum_jw_j'=1$, and
$\sum_{\{i,j\}}4\lambda w_i'w_j'\le2\lambda(\sum_iw_i')^2=2\lambda\le2\lambda aS$ because $aS\ge1$. Hence the pairs with $|G_{ij}|\ge.5$ contribute at most $3\lambda aS$ in total.

*Conclusion.* Adding the three parts,
$$
\sum_{ij}v_iv_jH_{ij}\le aS\Big[-.429+\lambda\Big(1+1.571+3+\frac{3+4\sqrt{1.142}+1.142}{.866}\Big)\Big]\le aS\,[-.429+.026\cdot15.29]<-.031\,aS<0,
$$
contradicting positive semidefiniteness of the Hessian. Hence $\lambda>.026$.

For $.026\le\lambda\le.107$ the loop in `spectrum` uses intervals $[l,h]$ of width $.0001$. Start $r=0$. Twelve times set $o=(\sqrt{r^2+4(.0975)^2/l}-r)/2$ with the square root rounded up. Then $O_i\le o$ by (4). Minimize $3.6l w(w+r)-w/2$ on $[0,o]$ by clipping the vertex $1/(14.4l)-r/2$. Add $.5$ to this minimum, divide by $.571$, round down to six places for positive candidates and increase $r$ if this improves it. Indeed $\gamma r_i\ge\delta+.5+3.6V_i-O_i/2$, so the bound actually gives $r_i\ge a-1+r$. The check gives $r>.59$ throughout. Thus the three subtractions in the full coarse bound pay the $Pa$ correction in (6) since $3r_i>Pa$. Up to $.05$ take $s_0=\sqrt{1-o/r}$ rounded down, valid by $r c^2\le Q_i$. The check gives
$$
 h(1+(3+4\sqrt o+o)/s_0)<.429.
$$

On $[.05,.107]$ we have $r>.75$, $|c|<.52$, so take $s_0=.85$. Keep the leading $t_j^2$ in $J$ and $2t_it_j$ in $E$ without a denominator. They cost at most $3\lambda aS-3\lambda\sum_i(w_i')^2$. The remaining cost is at most
$$
 \frac{\lambda a}{s_0}\sum_i\frac{w_i'}{r_i}
 [4d_i+4\sqrt{d_i w_i'}].
$$
Indeed $1/s(c)-1\le c^2/s_0$. In $J$ the two squared terms cost at most $2d_i$ and the cross term $2\sqrt{d_i w_i'}$ using $\sum_{j\ne i}|c v_j|\le\sqrt{d_i}$. In $E$ the excess from the first numerator costs $2d_i$, and the other terms, ordered by symmetry, cost $2\sqrt{d_i w_i'}$, using $r_i\le a$. By (4) and $r_i\ge.75a$ the sum is paid by $23V_i$ rowwise since $(4+4/.893)/.85<23(.75)^2$. The resulting upper bound divided by $aS$ is $-.429+4(.107)<0$. This proves the claimed cutoff.

## Bounds used in both rotation arguments

Reusing the last iteration at $l=.107$ for every $\lambda>.107$ gives
$$
 r_i\ge a-.15\ge.85a,\quad 1\le a\le1.15,\quad
 O_i\le.096,\quad O_i\le V_i/.09,\quad
 .107 O_i(.85+O_i)\le V_i. \tag{8}
$$
For the upper bound on $a$ average the first bound and use $R\le k$.

In fact $|G_{ij}|<.24$ off the diagonal. For $c=G_{ij}$ with $i\ne j$, first $|c|\le\sqrt{.096/.85}<.337$, so $b(c)<.021$. Taking the dot product of (1) with $u_j$ gives
$$
 (r_j-O_i)|c|\le\sqrt{V_i}+1.021\sqrt{(Q_i-r_j c^2)(Q_j-r_i c^2)}.
$$
At $|c|\ge.24$ the right side is at most $.0975+1.021(.096-.85(.24)^2)$, below $.754(.24)$. Henceforth $b(c)\le.18c^2<.011$ and the same inequality yields
$$
 |c|\le 2.06\sqrt{V_i}/(.85-O_i), \tag{9}
$$
using $1+1.021\sqrt{.096/.09}<2.06$. Put $f_i=r_i+O_i$. By (1),
$$
 a-1+A_i/\gamma\le f_i\le a-1+A_i/\gamma+.14O_i. \tag{10}
$$
Indeed $\phi(c)/(c\alpha(c))$ is between $.5/1.011$ and $.5$ when $c\ne0$.

For any coordinate $e$ put $y_j=u_j\cdot e$, $Y_*=\sum_j r_j y_j^2$. Equation (1) in this coordinate, multiplied by $r_j y_j$ and summed, gives
$$
 Y_*^2\le\left\|\sum_j r_j y_j u_j\right\|^2
 \le\sum_j r_j y_j^2[f_j-D_j+b(y_j)+.0042].
$$
The error uses $\sum_{h\ne j}r_h|T(G_{jh})|\le.18(.24)Q_j<.0042$ and $2|y_jy_h|\le y_j^2+y_h^2$. Hence
$$
 Y_*\le a+.04,\qquad Y_*\le a\quad\text{if all } |y_j|\le.6. \tag{11}
$$
For the first use (10) and the scalar bound $(U_0-\gamma)/\gamma+(1-p)B+.14(.096)+.0042<.04$. For the second use $A_j\le.5+D_j/4$ and $b(.6)<.073$.

Fix row $i$, sign its largest entry positive and write $u=u_i$, $x=u\cdot e$, $p=x^2$, $s=s(x)$, $B=b(x)$, $c_j=u_j\cdot u$. Suppose $s>0$. A common rotation taking $u$ toward $(e-xu)/s$ leaves student interactions unchanged. At stationarity the second derivative of attraction $\sum_j r_j\sum_l\phi(u_{jl})$ must be nonpositive by the Hessian hypothesis. We obtain
$$
 r_i[s^3(1-s)+(3p-1)(D_i-pB)]
 \le (1-5p/3)_+\sum_{j\ne i}r_j y_j^2 b(y_j)+C_i,\qquad
 C_i=\sum_{j\ne i}r_j c_j T(u_j)\cdot u. \tag{12}
$$
Here are details. Subtract the constant quadratic part so each component contributes $T'\dot u_{jl}^2+T\ddot u_{jl}$ per unit length. An axis row has $Z_j=0$, so independence in (1) makes it orthogonal to every other row, and it is fixed by this rotation. Row $i$ gives at least $s(1-s)+3p(D_i-pB)/s^2-D_i$. For another row the velocity is $(c_j e-y_j u)/s$, acceleration $-[(c_j-xy_j)u+(y_j-xc_j)e]/s^2$. Stationarity under all rotations makes $\sum r_j u_jT(u_j)^T$ symmetric. Thus
$$
 \sum_{j\ne i}r_j y_j T(u_j)\cdot u=r_i x(B-D_i)+\sum_{j\ne i}r_j c_j T(y_j).
$$
Keeping only the first-coordinate velocity term of the other rows in coordinates with $e=e_1$, using $T'\ge3b$ and multiplying by $s^2$ gives the polynomial $3(c_j-2xy_j/3)^2+(5p/3-1)y_j^2$ multiplying $b(y_j)$. The symmetry term adds $r_i p(B-D_i)$, giving (12).

The following local bound is important for summing the rotations.
$$
 C_i\le V_i+\sum_{j\ne i}r_j c_j^2[D_j+f_i-f_j+.034]. \tag{13}
$$
Put $W=\sum_{j\ne i}r_j c_j u_j$. Replacing $c_j$ by $\alpha(c_j)$ gives $Z_i+O_i u$, of norm at most $.137$ by (8),(2) and orthogonality. The difference has norm at most $.18(.24)Q_i$. Thus $\|W\|^2\le V_i+O_i^2+.013Q_i$. Expand $T(u_j)$ by (1). The terms with both indices different from $i$ give $\|W\|^2-\sum_{j\ne i}r_j^2 c_j^2$ up to $.0042Q_i$ by the same symmetric error estimate as in (11). The term from index $i$ gives $r_i O_i$, and the remaining diagonal terms give $\sum r_j c_j^2(D_j-O_j)$. Replacing $(r_i+O_i)O_i$ by $f_i Q_i$ costs at most $(1.15+.096)(.18)(.24)^2 Q_i$. These errors sum to at most $.034Q_i$.

## Every row has an entry larger than .855 in magnitude

Call a row large if its maximum exceeds $.855$. No two large rows can use the same maximizing column, since their absolute inner product would exceed $2(.855)^2-1>.24$. Suppose there are other rows. Take $x$ maximal among all their entries in absolute value, in row $i$ and column $e$, as in (12).

First suppose $x\le.6$. We prove $\max_j|y_j|=x$. Row $i$ satisfies
$$
 \sqrt{V_i}\le B/2\le.0605x,\quad O_i<.015,\quad |c_j|\le2.47\sqrt{V_i}\ (j\ne i),\quad f_i\le a-.074.
$$
Indeed $b(.6)<.0726$, $b(x)/x$ increases, and (8) to (10) apply with $A_i\le.5+.071(.36)$.

The selected column cannot be the maximizing column of a large row $j$. Otherwise
$$
 |T(u_j)\cdot u|\ge x[.855(.199)-.2(.519)^3]>.142x
$$
since $b(.855)>.199$, its other entries have squared sum below $.519^2$ and $b(t)\le.2t^2$ there. But subtracting the two dot products from (1) gives
$$
 T(u_j)\cdot u=Z_i\cdot u_j+
 [D_j+f_i-f_j+(r_i-r_j)b(c_j)]c_j+
 \sum_{h\ne i,j} r_h G_{ih}G_{jh}[b(G_{jh})-b(G_{ih})].
$$
The bracket has magnitude below $.50$ since $a-\gamma\le f_j-D_j\le a+.014$ by (2),(10), $f_i\ge a-.15$ and $|r_i-r_j|\le.15$. The last sum costs at most $.011\sqrt{Q_i Q_j}<.012\sqrt{V_i}$ when $V_i>0$, and vanishes otherwise. This gives at most $(1.012+.50(2.47))(.0605)x<.142x$.

Now if $t=\max|y_j|>x$, the attaining row $j$ is large and $t<.519$. Denote its maximizing column by $e'$, with entries $z_h$. By (11)
$$
 \sum_{h\ne j}r_h z_h^2\le a+.04-(a-.15)(.855)^2<.46,\qquad Y_*\le a.
$$
All $|z_h|$ for $h\ne j$ are at most $.519$ by distinctness and $x<t$. Symmetry of $\sum r_h u_h T(u_h)^T$ gives
$$
 .85(.855)(.199-.052)t
 \le\sum_{h\ne j}r_h |z_h y_h|\,|b(z_h)-b(y_h)|.
$$
Here $b(.519)<.052$. When $|z_h|\ge |y_h|$ use $.2(.519)t z_h^2$. Otherwise, with $q=|z_h/y_h|$, use $q(.2-q^2/6)\le.085$ (maximize the cubic), giving $.085 t^2 y_h^2$. The total is at most $[.2(.519)(.46)+.085(.519)(1.15)]t$, a contradiction.

For $.6<x$ and $p<.6$, (9) gives $|y_j|\le.86$ for $j\ne i$. Indeed $|y_j|\le x|c_j|+s\sqrt{1-c_j^2}$, increasing in $|c_j|\le.24<x$. This bound is checked below. For $p\ge.6$ the coefficient of the column sum in (12) is zero.

In the entire range $x\le.855$, $A_i\le\gamma-.06\gamma$ by the scalar check. Hence $f_i\le a-.06+.14(.096)$, and (13) with $f_j-D_j\ge a-\gamma$ gives $C_i\le V_i+.56Q_i$. Define
$$
 o=\min\left(V_0/.09,(\sqrt{.85^2+4V_0/.107}-.85)/2\right),\qquad
 m=\begin{cases} B&x\le.6,\\ .205&x>.6.\end{cases}
$$
We have $Q_i\le o$ and $b(.86)<.205$. For $0<x\le.855$ the scalar check gives
$$
 .85[s^3(1-s)-(1-3p)_+ B(1-p)]>
 V_0+.56o+(1-5p/3)_+ m(1.04-.85p). \tag{14}
$$
This contradicts (12) after division by $a$, using $D_i-pB\le(1-p)B$, $r_i\ge.85a$ and (11). Thus all rows are large.

## Comparing all rows to the axes

Permute columns and sign rows so $u_{ii}=x_i>.855$. Write $p_i=x_i^2$, $B_i=b(x_i)$, $s_i=s(x_i)$, $H_i=2(1-x_i)$ (a squared distance). Put
$$
 A=\operatorname{diag}(\sqrt{r_i}),\quad V=AU,\quad L=V-A,\quad
 K=LL^T,\quad N=VV^T-A^2.
$$
Here the letters without subscripts denote matrices. The following trace inequality holds for arbitrary real square $V$ and diagonal $A$ as above.
$$
 \langle NV,L\rangle_F\ge .21\|N\|_F^2-\operatorname{tr}(A^2 K)/3.16. \tag{15}
$$
Indeed $VL^T+LV^T=N+K$, so the left side is $(\|N\|_F^2+\operatorname{tr}NK)/2$. In an orthonormal eigenbasis of $K$ take a unit eigenvector $v$ and write $h=v^TKv$, $r=v^TA^2v$, $n=v^TNv$. Drop the off-diagonal squares of $N$ in $.29\|N\|_F^2$. For $n\ge0$ the contribution $.29 n^2+nh/2$ is nonnegative. For $n<0$, write $n=-r(1-t^2)$ with $0\le t<1$. Then $h\le r(1+t)^2$ by the triangle inequality and $h>0$. Thus
$$
 -n/2-.29 n^2/h\le r[(1-t^2)/2-.29(1-t)^2]\le r/3.16
$$
by completing the square. Summing proves (15). Diagonalizing $K$ retains $\operatorname{tr}(A^2K)=\sum r_i^2 H_i$.

We tighten two constants. In the proof before (9) already $.754(.21)>.0975+1.021(.096-.85(.21)^2)$, so $|c|<.21$. Accordingly (13) holds with $.025$ replacing $.034$. In fact the combined coefficient of the three errors there is at most
$$
 .18(.21)[2(.137)+.18(.21)(.096)]+.18(.21)(.096)+(1.15+.096)(.18)(.21)^2<.025.
$$

Dot (1) with $e_i-u_i$, multiply by $r_i$ and sum. Its left side gives $\sum r_i x_i(B_i-D_i)$. The right side gives
$$
 -\langle NV,L\rangle_F+\sum_i r_i O_i(1-x_i)
 +\sum_{i\ne j}r_i r_j T(c)(u_{ji}-c),\qquad c=G_{ij}.
$$
The middle term here is nonnegative. In the last sum symmetrize to replace $u_{ji}-c$ by $-[c+(u_i-e_i)\cdot(u_j-e_j)]/2$. Thus the error per ordered pair before the length factors is at most
$$
 .09 c^2 |c|(\sqrt{H_i H_j}-|c|)_+\le.0225 c^2 H_i H_j.
$$
Since $H_j<.29$ and $O_i\le1.011 Q_i$, (15) gives
$$
 \sum_i r_i\{x_i(B_i-D_i)-r_i H_i/3.16+
 [.21-1.025(1-x_i)]Q_i\}\le0. \tag{16}
$$

For each row choose a nonnegative weight $w$ as specified below. Add to (16) the inequalities (12) with (13) tightened, moved to the left and multiplied by $r_i w_i$. Axis rows have $Q_i=O_i=V_i=0$ and use weight zero. With
$$
 J_i=x_i(B_i-D_i)-r_i H_i/3.16+
 w_i\{r_i[s_i^3(1-s_i)+(3p_i-1)(D_i-p_i B_i)]-V_i\},
$$
we arrive at
$$
 \sum_i r_i\{J_i+[.21-1.025(1-x_i)]Q_i\}
 \le\sum_{i\ne j}r_i r_j G_{ij}^2 w_i(D_j+.025+f_i-f_j). \tag{17}
$$

### Certificate for (17)

Here are the real inequalities behind the loop `dual`. In a cell of squared maxima $[p,q]$ use $x=\sqrt p,X=\sqrt q,H=\sqrt{1-p},s=\sqrt{1-q}$, with outward rounding. Let $b,B$ bound the row maximum's $b$ value below and above, $b_t$ bound $b(H)$ above, and set
$$
\begin{gathered}
 v=qB^2(1+X)/2,\quad
 D^+=qB+(1-p)b_t,\\
 l=(\phi(\sqrt p)+(1-p)/2)/.571,\qquad
 u=(\phi(\sqrt q)+\phi(\sqrt{1-p}))/(P_0-1),\quad u^+=u+.14(.096),
\end{gathered}
$$
where $P_0=1.57079632679$. Then $V_i\le vH_i$, $D_i\le D^+$, $l\le f_i-a+1\le u^+$ and $r_i\le a-1+u-.86Q_i$ by (10). Choose the weight at the exact left endpoint $x_0=\sqrt p$ by
$$
 w=\max(0,\min(1.085,\max(.58-6(x_0-.93),1.16-12(x_0-.855)),.37-22(x_0-.97))).
$$
All cells with irrational left root use zero, so the code can use the lower bracket $x$ throughout.

For a non-axis row put $t=(D_i-p_i B_i)/(1-p_i)\in[0,b_t]$. Define
$$
 \sigma=w[s(1-H)+(3p-1)t](1+x)/2-1/3.16,\qquad
 B_*=x(1+x)(b-t)/2-wv+\sigma(a-1+u).
$$
Here $b>b_t$. The code verifies $\sigma<0$ and $B_*>0$ at the endpoints of both $t$ and $a\in[1,1.15]$, enough by separate affinity. Dividing $J_i$ by $H_i$ and using the upper bound on $r_i$ in the negative coefficient gives
$$
 J_i\ge H_i[B_*-.86\sigma Q_i].
$$
In particular $J_i>0$. To convert the first term to a multiple of $Q_i$, (4) gives $.107Q_i(a-.15+Q_i)\le v H_i$. Let $o_i$ be the nonnegative root of $.107o_i(a-.15+o_i)=vH_i$. Monotonicity gives $Q_i\le o_i$, hence $Q_i/H_i\le o_i/H_i=v/[.107(a-.15+o_i)]$. For a lower bound on $o_i$ we must use the **smaller** squared distance. Accordingly the certificate uses
$$
 o_-=(\sqrt{1+4v\,2(1-X)/.107}-1)/2\le o_i.
$$
Hence $J_i+[.21-1.025(1-x_i)]Q_i\ge b_i^* Q_i$, where $b_i^*$ is the minimum over the four endpoint choices of
$$
 .21-1.025(1-x)+B_*\,.107(a-.15+o_-)/v-.86\sigma\,2(1-X).
$$
For fixed $t$ the product is concave in $a$ since $\sigma<0$, and for fixed $a$ it is affine in $t$. This justifies taking the corners. The bound also holds trivially for an axis in the last cell.

For every pair of cells with $w_i\ge w_j$, the certificate checks
$$
 b_i^*+b_j^*>w_i(D_j^++ .025)+w_j(D_i^++ .025)+(w_i-w_j)(u_i^+-l_j). \tag{18}
$$
Multiply by $r_i r_j G_{ij}^2$ and sum over unordered pairs. This contradicts (17) if any correlation is nonzero. If all vanish, any non-axis row still gives $J_i>0$, again impossible. Thus all rows are axes. Now (1) gives $r_i=a$ for all $i$, forcing $\delta=0$, which completes both theorems.

## Rational verification details

Run `python3 -B certify_matched.py` in `sim`. The checker uses only integers and fractions. The Machin identity $P=8\arctan(1/5)-2\arctan(1/239)$ follows by the tangent addition law with the indicated angles in the principal range before doubling. Twenty terms and the next-term bound give $P_0<P<P_1=1.57079632680$. In units of $10^{-14}$ a root is bounded by the integer square root of the floored scaled radicand (scale $10^{28}$) and its successor. For $p\le.5$ use Horner evaluation of $1+b(\sqrt p)$ through degree 50 with floors for coefficients and products. All accumulated rounding costs at most four units by geometric summation, and the tail is at most $.571\,2^{-51}$, covered together by six units. For $p>.5$ use $\alpha(\sqrt p)=P-\alpha(\sqrt{1-p})$. Endpoint zero is handled directly. The resulting bounds on $\phi,b$ follow by monotone operations on positive quantities. These rules also suffice for all fixed interior evaluations. The functions $b(t)/t^2,b(t)/t$ are increasing for positive $t$ by the series.

For (7a) the cells in correlation have width $.0001$ from $.5$ to 1. Use the left endpoint for the cap and the lower bound on $T$, the right endpoint for the other increasing factors. On the final cell bound the two products by $2\sqrt{1-c}$ and $4\sqrt{1-c}$. The spectral iteration uses the upper root throughout, so enlarging the interval for the minimum is safe.

For (2), (11), (14) the scalar loop covers $.1\le p\le.9996$ in steps of $.0001$. On $[p,q]$ evaluate $A_0$ at the left endpoint (its derivative in $p$ is $B/2$), bound $U_0$ by using $q$ in the increasing terms and $p$ in the complement, and use the upper $B$ at $q$ with the nonincreasing variance factor at $p$. In the column check $10^{-6}$ covers the replacement of $\gamma$ by $P_0-1$ in the denominator of a possibly negative term, since $P_1-P_0=10^{-11}$. For (14) take the lower endpoint of the sine interval for $s^3$ and the upper for the subtracted $s$, and bound each other factor separately. The bound from (9) is capped at $.24$ before bounding $|y_j|$ using the increasing function of $|c_j|$ above. The boundary $p=.36$ is included on the side using $B$ and the cell crossing $.855^2$ is tested in full.

For $p\le.1$, $B\le.177p$ by the series at $.1$, $A_0\ge.5+p^2/24$ and $U_0\le.5071$. These give (2), the column bound and $U_0<.94\gamma$. The left side of (14) divided by $p>0$ is at least $.85(.9)(.486-.177)$ since $s/(1+s)>.486$. The right side divided by $p$ is at most $(1+.56/.09)(.177)^2(.1)/4+1.04(.177)$. For $s\le.02$ use $V_0\le.327s^2$, $A_0\ge\gamma-P(1-x)\ge\gamma-.79s^2$, $\gamma-B=(\alpha(s)-P(1-x))/x\ge.98s$. These imply (2), and $U_0\le\gamma$ by superadditivity gives the column bound.

For (18) the mesh uses $x=.855,.8552,\ldots,.99$ followed by $p=1-s^2$ for $s=.141,.140,\ldots,0$. The 817 cells are closed. After computing lower bounds on the budgets, the checker rounds these and $l$ down and $D^+,u^+$ up at scale $10^7$. It verifies that weights are exact at that scale. The smallest checked integer gap is $55470400000$ at scale $10^{14}$. Neither the grid nor the conclusion uses a dimension bound.
