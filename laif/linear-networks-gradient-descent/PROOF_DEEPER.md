# Gradient descent on deeper linear networks: further cases

## 1. Statements

Use the notation of [P, Section 1]. For positive dimensions, real weights $W_i\in\mathbb R^{d_i\times d_{i-1}}$ and data $X\in\mathbb R^{d_0\times m_0}$, $Y\in\mathbb R^{d_N\times m_0}$, put

$$
 L(W)=\tfrac12|W_N\cdots W_1 X-Y|^2,\qquad
 W^+=W-\eta_k\nabla L(W),\qquad t_k=\sum_{i<k}\eta_i .
$$

Steps are numbered from one. The metric is the sum of the Frobenius inner products. Write $|\cdot|$ for the associated norm and $\|\cdot\|$ for operator norm. A superscript $+$ denotes the next iterate. All schedules are prescribed. For a bounded set $B$ of starts, almost every start in $B$ allows an exception contained in an ambient Lebesgue null set which may depend on the schedule.

Let $d=\operatorname{rank}X$. For $d>0$ take $U$ with orthonormal columns spanning $\operatorname{im}X$ and set

$$
 Z=U^TX,\qquad S=ZZ^T,\qquad Q_X=Z^TS^{-1/2},\qquad M=YQ_X .
$$

The effective target $M$ has full possible rank when $\operatorname{rank}M=\min(d_N,d)$. For $d=0$ take $M$ to have zero columns.

We use the following two sets of hypotheses.

* Under [P, Theorem 2] the data are arbitrary and $0<\eta_k<\eta_0(B)$ with $t_k\to\infty$, where $\eta_0(B)$ is given in [P, Section 1.1] and [P, Section 1.2, equation (1)].
* Under the hypotheses of [P, Theorem 1] at depth $N$, $X$ has full row rank. For some $\delta>0$ and $0\le\alpha<1$ we have $\|W_{i+1}^TW_{i+1}-W_iW_i^T\|\le\alpha\delta$ on $B$ for $1\le i<N$. With $L_B=\sup_B L$ and $B_\delta$ as in [P, Section 1] at this depth, the steps satisfy

$$
 0<\eta_k\le
 \frac{2(1-\alpha)\delta}{4L_B+(1-\alpha)\delta B_\delta}.
 \tag{L}
$$

In this second setting the steps are either constant or tend to zero with $\eta_k\ge c/k$ for some $c>0$.

**Corollary A.** Let $N=4$, with arbitrary widths and fixed $X\ne0$. For almost every $Y$ the effective target has full possible rank. For each such $Y$, almost every start in $B$ converges to a global minimizer under [P, Theorem 2] and, if $X$ has full row rank, also under the hypotheses of [P, Theorem 1] with $N=4$. The exceptional set of $Y$ is independent of $B$ and the steps. The bound (L) at depth four depends on $Y$.

**Proof.** Since $Z$ has full row rank, $S>0$ and $Q_X^TQ_X=I_d$. The linear map $Y\mapsto YQ_X$ is onto, since $Y=M_0Q_X^T$ gives any prescribed $M_0$. Thus a maximal minor of $YQ_X$ is a nonzero polynomial in $Y$. Rank failure is contained in its zero set, which is null [1, Section 2]. The rank condition involves only the data. At full possible rank $M$ has full row or full column rank, so [P, Theorem 3] gives both assertions on convergence. $\square$

**Theorem B.** Let $N\ge4$. For each prescribed schedule of [P, Theorem 2], almost every start in $B$ converges to a global minimizer in each of the following five cases. All five cases also hold under the hypotheses of [P, Theorem 1] at depth $N$, with the additional series condition in cases (4) and (5) unchanged.

In the lists below, distance counts edges between successive marked vertices. The distance condition is that every distance is at most two, with at most one exception, which may be three or four. The series condition is

$$
 \sum_{k\ge1}\eta_k^2(1+t_k)^{-2/(N-2)}<\infty .
 \tag{S}
$$

1. $M$ has positive full row or full column rank. Assume that at least one entry of the cyclic list $(\operatorname{rank}M,d_1,\ldots,d_{N-1})$ equals one, and mark these entries. The distance condition holds, including the return to the first mark. A sole mark has distance $N$ to itself.
2. $d_1=d_{N-1}=1$. Mark the ones in the linear list $(d_1,\ldots,d_{N-1})$. The distance condition holds between successive marks, with no return to the first mark. Data are arbitrary.
3. Every pair of consecutive hidden widths contains a one. Data are arbitrary.
4. $d_1=d_{N-1}=1$ and (S) holds. Data and intervening widths are arbitrary.
5. $\operatorname{rank}X=d_N=1$ and (S) holds. All hidden widths are arbitrary.

**Remark.** For $4\le N\le6$ and $d_1=d_{N-1}=1$, the linear distances sum to $N-2\le4$, so case (2) applies. For $N=5$ any two hidden marks give cyclic distances $(1,4)$ or $(2,3)$ up to order. Further marks only subdivide these distances. Thus with two hidden widths equal to one, case (1) applies for fixed $X\ne0$ and almost every $Y$ by the rank argument of Corollary A. For $X=0$ the loss is constant.

Cases (4) and (5) include square summable steps with divergent sum and also schedules such as $\eta_k=c/\sqrt{k}$ within the prescribed bounds. For $\eta_k=c k^{-a}$ with $c>0$, bounded steps and divergent sum require $0\le a\le1$. For $a<1$, integral comparison gives $1+t_k\asymp k^{1-a}$, so (S) holds exactly when

$$
 2a+\frac{2(1-a)}{N-2}>1,
 \qquad\text{equivalently}\qquad a>\frac{N-4}{2(N-3)} .
$$

Here $\asymp$ denotes two-sided bounds by positive constants. For $a=1$ square summability gives (S), also in agreement with the inequality. Constant steps fail (S) for every $N\ge4$.

## 2. Reduction for Theorem B

For $d=0$ the assertion is immediate. Otherwise work in the physical active tuple $\theta=(W_1U,W_2,\ldots,W_N)$. By [P, Section 1.1] and [1, Section 2],

$$
 L=c_X+\tfrac12|F-M|^2,\qquad
 F=W_N\cdots W_2(W_1U)S^{1/2},\qquad
 c_X=\tfrac12|Y(I-Q_XQ_X^T)|^2 .
$$

Indeed $Z=S^{1/2}Q_X^T$ and the two components of the error along $Q_XQ_X^T$ and its complement are orthogonal. The active step is Euclidean gradient descent. The complementary columns are fixed, so null sets in active space lift to null sets by integration over those columns. For $M=0$ use [P, Theorem 3]. Henceforth $M\ne0$. We may take $B$ nonempty and omit the trivial case $L_B=0$ in (L).

In both settings [P, Section 1.2] gives convergence to a critical point $q$, a finite upper bound $\bar\eta$ on the steps, $t_k\to\infty$ and, for some $\rho>0$,

$$
 L-L^+\ge\rho\eta_k a^2,\qquad a=|\nabla L(\theta)|,\qquad
 \bar\eta\|D^2L(q)\|<2 .
$$

For (L) use its right hand side as $\bar\eta$, so $\bar\eta B_\delta<2$ and $\rho=1-\bar\eta B_\delta/2$. For [P, Theorem 2] take $\bar\eta=\eta_0(B)$ and $\rho=1/2$. In particular $\sum_k\eta_k a_k^2<\infty$. Each step determinant is a polynomial equal to one at the origin since the nonconstant terms of $L$ have degrees $N$ and $2N$. By [P, Section 1.3, Lemma 1] finite pullbacks preserve nullity and we can discard starts converging to points with a negative Hessian eigenvalue. We can also discard eventual stationarity by the same section.

Call a nonglobal critical point bad. At every remaining bad positive semidefinite limit the retained rank $h=\operatorname{rank}F(q)$ is strictly below

$$
 R_\ast=\min(\operatorname{rank}M,d_1,\ldots,d_{N-1})
$$

by [P, Section 1.4]. In case (1) the minimum is one because a mark exists. In cases (2) and (4) we have $d_1=1$, in case (3) there is a hidden width one, and in case (5) $\operatorname{rank}M=1$. Thus $h=0$ and the residual widths are the original ones. In particular $F(q)=0$. Write $e=L(\theta)-L(q)>0$ along the nonstationary sequence and $r=|\theta-q|$.

### 2.1. The section and the limiting direction

In singular bases write $M=\operatorname{diag}(D,0)$ with $D$ positive diagonal of size $\operatorname{rank}M$. Denote the factors of $F$ in these bases by $X_i$, including the input scaling in $X_1$. Put

$$
 X_1=[A\ P],\qquad X_N=\begin{pmatrix}J\\ H\end{pmatrix},\qquad
 K=X_{N-1}\cdots X_2,\qquad \Psi=X_N K X_1 .
$$

The columns of $A$ and rows of $J$ correspond to $D$. Since $h=0$ these are invertible linear coordinates on the active space. In particular, repeated positive singular values require no choice of retained directions. The excess in these coordinates is

$$
 f_0=\tfrac12|\Psi|^2-\operatorname{tr}(ADJK).
$$

At $q$, [1, Section 3, Lemma 1] and [P, Section 4.1, equation (19)] give

$$
 K=0,\qquad J\,dK=0,\qquad dK\,A=0,\qquad
 D^2 f_0[\xi,\xi]=|H\,dK[\xi]P|^2 .
$$

Here and below an absent block gives zero in a product through its zero-dimensional space.

We recall how the test of [P, Section 3, Lemma 2] applies. Use the countable covers for each physical Hessian rank in [P, Section 4.1], considering in each chart only limits of the centre's rank. The section solves for the middle variables in the positive Hessian block by setting their partial derivatives to zero. The restriction of $f_0$ to it is nonconstant by [P, Section 4.1, Lemma 3]. At the limit its first and second derivatives vanish. With zero physical Hessian the section is the whole space. The determinant and step hypotheses were checked above.

Outside a null set, [P, Section 3, Lemma 2] and [P, Section 2, Theorem 4] give

$$
 a=o(r),\qquad a^2=o(e),\qquad
 \frac{\theta-q}{r}\longrightarrow z,\qquad
 e\sim l r^p,\qquad t_k\asymp r^{2-p}
$$

with $|z|=1$, $l>0$, $p>2$, where $\sim$ means a ratio tending to one. There are indices tending to infinity, called radial indices, with $a\sim pe/r$. At section points $\widetilde\theta$ at distance $O(a)$ from the iterates, equations (20) and (21) of [P, Section 4.2] give

$$
 \begin{aligned}
 f_0(\widetilde\theta)&\sim e,\qquad
 |\nabla_{\rm raw} f_0(\widetilde\theta)|=O(a),\\
 K(\widetilde\theta)&=rK_\ast'+o(r),\\
 \langle (f_0)_{X_i},X_i\rangle&=f_0+\tfrac12|\Psi|^2
 \end{aligned}
$$

for every middle slot $i$. The raw gradient uses all the independent coordinates before restricting to the section. The last identity follows by scaling one slot. Since $O(a)=o(r)$, $K_\ast'$ is also the limit of $K(\theta)/r$.

If $K_\ast'\ne0$, [P, Section 4.2, Lemma 4] gives a negative Hessian direction for the first nonconstant homogeneous Taylor term of the restricted function at the limiting section direction. Whenever such a direction exists, the test of [P, Section 3, Lemma 2] gives a null set of starts. In particular, when $D^2L(q)=0$ we can test the first nonconstant term of $L$ at $z$ directly. These nullity statements allow varying limits in the original countable charts.

In forming secants we always divide coordinate increments by the physical distance $r$. Under a smooth local diffeomorphism $\phi$, Taylor substitution gives $P_{\rm new}=P_{\rm old}\circ D\phi(q)^{-1}$ for the first nonconstant term and the limiting direction becomes $D\phi(q)z$. Thus the Hessians at the corresponding directions are congruent. We may choose coordinates at the individual limit to check the sign in the original test.

### 2.2. A local step bound

Whenever $D^2L(q)=0$, continuity gives an open ball about $q$ on which $\bar\eta\|D^2L\|\le1/2$. This works also under (L). All late step segments lie in this ball. Along such a segment, with $v=\nabla L(\theta)$ and $0\le s\le\eta_k$, we have

$$
 \frac{d}{ds}L(\theta-sv)
 =-\langle\nabla L(\theta-sv),v\rangle
 \le -|v|^2+\frac{s}{2\bar\eta}|v|^2\le-\tfrac12|v|^2 .
$$

Thus the excess is positive throughout the segment, since the excess decreases along the segment and is positive at its end point. For any two points in the ball the gradient difference has norm at most their distance divided by $2\bar\eta$, by integration on the chord. Thus for $\Phi_k(\theta)=\theta-\eta_k\nabla L(\theta)$ the triangle inequality gives

$$
 |\Phi_k(\theta_1)-\Phi_k(\theta_2)|
 \ge \left(1-\frac{\eta_k}{2\bar\eta}\right)|\theta_1-\theta_2|
 \ge \tfrac12|\theta_1-\theta_2| .
$$

In particular each step is injective on the ball.

## 3. Scalar chains

**Lemma.** A scalar chain is a product $G=T_s\cdots T_1$ of independent rectangular matrices with one-dimensional initial and final spaces. Other variables may be present. Suppose $G(q)=0$ and $G\ne0$ along a sequence tending to $q$ with increments divided by $r\to0^+$ tending to $z$. Assume

$$
 |\nabla G|\le C |G|/r \tag{1}
$$

along the sequence. Let $P$ be its first nonzero homogeneous Taylor term. For $s\le2$ we have $P(z)\ne0$. For $s\le4$ either $P(z)\ne0$ or $D^2P(z)$ takes both signs.

**Proof.** If $dG(q)\ne0$, then $|\nabla G|\ge c>0$ near $q$, so (1) gives $|G|\ge cr/C$ and the linear term is nonzero on $z$. Otherwise, if $T_1(q)\ne0$, choose a nonzero entry indexed by $i$ and use the column $b=T_2T_1$ in place of column $i$ of $T_2$. Keep $T_1$ and the remaining columns. The removed column is

$$
 T_2^{(i)}=\frac{b-\sum_{j\ne i}T_2^{(j)}(T_1)_j}{(T_1)_i}.
$$

The shortened chain has independent arrows. A nonzero last arrow is absorbed by the transposed operation. These changes have bounded inverse differentials locally, so (1) persists. The first nonzero Taylor term transforms by $P_{\rm new}=P_{\rm old}\circ D\phi(q)^{-1}$ and secants by $D\phi(q)$, so both alternatives, and the signs of the Hessian by congruence, are the same in the new variables. Each absorption lowers the length. At length one the differential is nonzero. We therefore reach the regular case or a chain whose two boundary arrows vanish at $q$.

Suppose all remaining arrows vanish. Put $Z_i=\lim T_i/r$ and, passing to a subsequence by (1), $G_i=\lim r\nabla_i G/G$. Scaling slot $i$ gives $\langle\nabla_i G,T_i\rangle=G$. The variations $R T_i,-T_{i+1}R$ in adjacent slots cancel in the product for every intermediate endomorphism $R$. Hence

$$
 \langle G_i,Z_i\rangle=1,\qquad
 \langle G_i,RZ_i\rangle=\langle G_{i+1},Z_{i+1}R\rangle .
$$

Since the second identity holds for all $R$, put

$$
 D_i=Z_iG_i^T=G_{i+1}^TZ_{i+1}\quad(1\le i<s),\qquad
 D_0=G_1^TZ_1=1,\qquad D_s=Z_sG_s^T .
$$

Then $D_i Z_i=Z_iD_{i-1}$. If $D_{i-1}v=v\ne0$, the identity $D_{i-1}=G_i^TZ_i$ implies $Z_i v\ne0$, and $D_i(Z_i v)=Z_i v$. Starting with $v=1$ gives $P(z)=Z_s\cdots Z_1\ne0$. This covers all remaining chains of length at most two.

Otherwise the length is three or four. Write $G=vTu$ or $G=vTRu$, with $v,u$ vanishing at $q$. Subscripts zero denote limiting matrices. If the intervening product $E$ at $q$ is nonzero, the leading term $\delta v E\delta u$ has a nonzero mixed Hessian and zero pure blocks. Reversing one variation gives both signs. The only other possibility is length four with $T_0R_0=0$ and at least one of $T_0,R_0$ nonzero. The first term is the cubic

$$
 \delta v(\delta T R_0+T_0\delta R)\delta u .
$$

It is nonzero since the two middle variations are independent. The scaling identities and (1) imply $|v|,|u|\ge r/C$, so $z_v,z_u$ are nonzero. If $R_0\ne0$, the Hessian on variations of $T,u$ has quadratic value $2z_v\xi_T R_0\xi_u$. Choose $\xi_u$ with nonzero image under $R_0$ and map that image by $\xi_T$ to a vector detected by $z_v$. If $T_0\ne0$, use $2\xi_v T_0\xi_R z_u$, mapping $z_u$ outside $\ker T_0$ and choosing a row detecting the result. In each test reversing one variation changes the sign. $\square$

**Products of chains.** Let $G$ be a product of scalar chains on disjoint slots, with all lengths at most two except possibly one of length three or four. Suppose $G(q)=0$, $G\ne0$ on the sequence and (1) holds for the product. For a factor $G_i$, differentiation in its own slots gives $\nabla_i G/G=\nabla_i G_i/G_i$, so (1) holds for every vanishing factor. The leading term $P$ is the product of their leading terms times the nonzero limiting factors, since a product of nonzero polynomials is nonzero.

If $P$ has degree $m\ge2$, then $D^2P(z)$ takes both signs. Indeed at most one leading factor can vanish at $z$. If one does, its Hessian takes both signs, and restriction to its slots multiplies that Hessian by a nonzero constant. Otherwise $D^2P(z)[z,z]=m(m-1)P(z)\ne0$ by differentiating $P(tz)$. In the original slots the polynomial is separately affine, so every pure slot block of its Hessian is zero. Some mixed block is therefore nonzero. Taking a sum and a difference of variations detecting this block gives both signs.

## 4. Full effective rank, case (1)

Use Section 2.1 and put $\tau=\operatorname{tr}(ADJK)$. Full rank means that $P$ or $H$ is absent. Thus $D^2 f_0(q)=0$ and the physical Hessian vanishes. Also $d\Psi(q)=X_N\,dK\,X_1=0$. Indeed $J\,dK=0$ and $dK\,A=0$, and the remaining block $H\,dK\,P$ is absent. Since $\Psi(q)=0$, the squared norm has zero first and second derivatives there. It follows from criticality and the zero Hessian that $\tau$ has order $m\ge3$. It is a nonzero polynomial since one can pass the first coordinate through every slot and use the first diagonal entry of $D$.

If $P$ is absent, put $R=KA$. Then $\nabla_J\tau=D R^T$, so $R$ has order at least $m-1$ and $\Psi=X_N R$. If $H$ is absent, put $R=JK$. Then $\nabla_A\tau=R^TD$ and $\Psi=RX_1$, with the same order bound. Thus $|\Psi|^2$ has order at least $2m-2>m$ and the first term of $f_0$ is $-\tau_m$, the negative of the degree $m$ term of $\tau$.

We also have $|\Psi|=O(a)$ at the iterates. For $P$ absent,

$$
 \nabla_J f_0=JRR^T-DR^T,\qquad
 \sigma_{\min}(D)|R|\le C a+|J||R|^2 ,
$$

where the constant accounts for the linear coordinates. Since $R\to0$ and $J$ is bounded, absorb the last term to get $|R|=O(a)$. For $H$ absent use $\nabla_A f_0=R^TRA-R^TD$ to get $\sigma_{\min}(D)|R|\le C a+|A||R|^2$, with the same conclusion. Now $a^2=o(e)$ gives $\tau\sim-e$, and boundedness of $d\Psi$ gives $|\nabla\tau|=O(a)$.

Replace $J$ by $J'=DJ$, an invertible linear change. The trace is that of the cyclic product with successive arrows $A,X_2,\ldots,X_{N-1},J'$ starting at dimension $\operatorname{rank}M$. Rotate the trace to start at a marked vertex, using $\operatorname{tr}(UV)=\operatorname{tr}(VU)$ for rectangular factors. At each subsequent mark the product since the preceding mark is a scalar. Hence $\tau$ is the product of the scalar chains between successive marks, including the chain across the original starting vertex when it lies inside a gap. Each arrow occurs once. For a sole mark this is one chain of length $N$. At radial indices $|\nabla\tau|=O(e/r)=O(|\tau|/r)$. Section 3 applies by the cyclic distance condition and gives both Hessian signs for $\tau_m$. The negative direction for $-\tau_m$ proves case (1) of Theorem B by Section 2.1.

## 5. Consecutive hidden widths, case (3)

Here the original widths suffice by Section 2. We first reduce the middle chain to independent matrix factors which all vanish at the limit. The new endpoints will be independent of these factors. We keep track of the original $K$ because the cubic test uses its first variation.

### 5.1. Independent factors

Mark every hidden vertex of width one. The first mark is vertex 1 or 2, the last is $N-1$ or $N-2$, and the gaps are at most two. Between successive marks there is one scalar arrow or a row times a column. Write the original product as

$$
 K=c\Big(\prod_i s_i\Big)\rho ,
$$

where $s_i$ are these scalars, $\rho=X_2$ is a row if the first mark is 2, and $c=X_{N-1}$ is a column if the last mark is $N-2$. An absent end is the scalar one and an empty product is one. The end arrows, when both present, are distinct even at depth four.

Keep every nonzero limiting scalar factor as a function of its original slots. If $s_i(q)=0$ and $ds_i(q)\ne0$, use $s_i$ as one coordinate, replacing an entry with nonzero partial derivative and retaining all other entries. This is locally invertible by the inverse function theorem. If $s_i(q)=0$ and $ds_i(q)=0$, the factor must be a row times a column. Differentiating in each shows that both vanish. Retain the two independent zero factors in their original order.

Keep a vanishing end row or column as a zero factor. For a row $\rho$ nonzero at $q$, replace one row of $X_1$ by $\rho X_1$, retaining $\rho$ and the other rows. A nonzero entry of $\rho$ allows recovery of the replaced row by subtraction and division. The column operation replaces one column of $X_N$ by $X_N c$ using a nonzero entry of $c$. Finally multiply the new first endpoint by the product of the nonvanishing scalars. Division recovers it since the scalar slots were retained. All these operations preserve $\Psi$ and hence its pairing with $\operatorname{diag}(D,0)$. The extra coordinates are passive in $f_0$.

Denote the new endpoints again by $[A\ P]$ and $[J^T\ H^T]^T$, and the remaining independent factors by $B_1,\ldots,B_n$ in order of application. With $\widehat K=B_n\cdots B_1$ we have

$$
 B_i(q)=0,\qquad
 \Psi=\begin{pmatrix}J\\H\end{pmatrix}\widehat K[A\ P],\qquad
 f_0=\tfrac12|\Psi|^2-\operatorname{tr}(ADJ\widehat K).
$$

At least one zero factor occurs. Otherwise the original $K(q)$ is a nonzero scalar times an outer product of nonzero end factors, contrary to Section 2.1. The original $K$ is recovered from $\widehat K$ by multiplying by the nonvanishing scalars and restoring any absorbed outer column on the left and row on the right. At the limit this multiplication is injective on variations of $\widehat K$ since each restored column has a left inverse and each restored row a right inverse.

### 5.2. The product of directions

Work at the section points of Section 2.1. The raw gradient bound in (20) of [P, Section 4.2] persists by boundedness of the inverse differential. Scaling $B_i$ gives (21) there in the new variables since $\Psi$ is linear in each $B_i$. The limits $Z_i=\lim B_i/r$ exist by smoothness and the section secant. Along radial indices take a subsequence on which $C_i=\lim (r/e)(f_0)_{B_i}$ exist, possible since $a=O(e/r)$. Then

$$
 \langle C_i,Z_i\rangle
 =\lim\frac{f_0+\tfrac12|\Psi|^2}{e}\ge1 .
$$

For $n=1$ this makes $Z_1\ne0$. Since $\widehat K(q)=0$, varying the absorbed multipliers contributes zero to the first variation of $K$. The injectivity above therefore gives $K_\ast'\ne0$ for the original product, so the cubic test of Section 2.1 applies. For $n\ge2$, $dK(q)=0$ since every differentiated product still contains a zero factor. The physical Hessian is zero and the section is the whole active space.

We claim $Z_n\cdots Z_1\ne0$. Let $E_i$ be the successive spaces, so $Z_i:E_{i-1}\to E_i$. For arbitrary endomorphisms $T_i$ of the internal spaces put $T_0=T_n=0$. The variations $T_iB_i-B_iT_{i-1}$ telescope in the product. Divide the resulting derivative identity for $f_0$ by $e$ and pass to the limit to get

$$
 \sum_{i=1}^n\langle C_i,T_i Z_i-Z_i T_{i-1}\rangle=0 .
$$

Suppose the product were zero. Let $U_0=E_0$ and $U_i=Z_i U_{i-1}$, so $U_n=0$. Choose complements $V_i$ of $U_i$ backwards, starting with $V_n=E_n$, such that $Z_iV_{i-1}\subset V_i$. Indeed, given $V_i$, decompose $Z_i v=u+w$ with $u\in U_i$, $w\in V_i$. Choose $u'\in U_{i-1}$ with $Z_i u'=u$. Then $v-u'$ represents the same class as $v$ modulo $U_{i-1}$ and maps into $V_i$. Lifting a basis of the quotient this way gives $V_{i-1}$. The projections $P_i$ onto $U_i$ along $V_i$ satisfy $P_i Z_i=Z_i P_{i-1}$, $P_0=I$, $P_n=0$. Taking $T_i=P_i$ only at internal vertices leaves just $\langle C_1,Z_1\rangle=0$, a contradiction.

### 5.3. The Hessian test

Let $A_0,J_0$ be the endpoint values at $q$ and $a_1,j$ their increments. The squared product has order at least $2n$. We use the fact that $\operatorname{tr}(C U E V)$ is nonzero for suitable independent variations $U,V$ whenever $C,E$ are nonzero. Indeed for $U=x y^T$, $V=z w^T$ it equals $(w^TCx)(y^TEz)$ and both factors can be chosen nonzero. Every consecutive subproduct of the $Z_i$ is nonzero since their whole product is nonzero.

* If $A_0DJ_0\ne0$, the term of degree $n$ is $-\operatorname{tr}(A_0DJ_0 B_n\cdots B_1)$. Test its mixed derivative in $B_n,B_1$ with intervening product $Z_{n-1}\cdots Z_2$, the identity for an empty product. The test is nonzero, so this is the leading term and $n=2$ would contradict the zero Hessian.
* If $A_0DJ_0=0$ and at least one endpoint block is nonzero, the term of degree $n+1<2n$ is $-\operatorname{tr}((a_1DJ_0+A_0Dj)B_n\cdots B_1)$. For $A_0\ne0$ test $j,B_1$ with $A_0D\ne0$ and $Z_n\cdots Z_2\ne0$. For $J_0\ne0$ test $a_1,B_n$ with $DJ_0\ne0$ and $Z_{n-1}\cdots Z_1\ne0$. Thus this term is nonzero and leading.
* If $A_0=J_0=0$, the term of degree $n+2$ contains $-\operatorname{tr}(a_1Dj B_n\cdots B_1)$. For $n>2$ the squared product has higher order. For $n=2$ the additional term is $\tfrac12|H(q)B_2B_1P(q)|^2$, independent of $a_1,j$. Testing $a_1,j$ with $D$ and $Z_n\cdots Z_1$ gives a nonzero mixed derivative, so the displayed degree is the first.

In every test the pure second derivatives in the indicated slots vanish. The mixed derivative gives both signs on a sum and a difference of the variations. By the coordinate invariance and nullity test of Section 2.1 this proves case (3).

## 6. Two scalar boundary widths, cases (2) and (4)

Return to physical active variables $\theta=(x,y)$, where $x=(v,w)$ consists of the last column weight $v=W_N$ and the transpose $w=(W_1U)^T$ of the first active row. Let $y$ consist of the middle weights. Put

$$
 K(y)=W_{N-1}\cdots W_2,\qquad
 C(x)=v^TM S^{1/2}w,\qquad B_0(x)=|v|^2 w^TSw .
$$

Here $K$ is scalar, $K(q_y)=0$ by Section 2.1, and $C$ is a nonzero bilinear form since $S$ is invertible and $M\ne0$. With $F=K v w^TS^{1/2}$,

$$
 e=\tfrac12 B_0 K^2-CK,\qquad
 K(B_0K-C)=e+\tfrac12 B_0 K^2\ge e>0 .
$$

In particular both factors on the left are nonzero and of the same sign. At radial indices,

$$
 |B_0K-C|\,|\nabla K|=|\nabla_y e|\le a
 \le C_\ast e/r\le C_\ast |K|\,|B_0K-C|/r ,
$$

and hence

$$
 |\nabla K|\le C_\ast |K|/r . \tag{2}
$$

If $dK(q_y)\ne0$, then $|K|\ge c r$ at radial indices. Since the section points differ from the physical points by $o(r)$ and $K$ has bounded differential locally, we get $K_\ast'\ne0$ and Section 2.1 excludes these tails up to a null set. Henceforth $dK(q_y)=0$, so $D^2L(q)=0$ by Section 2.1. By Section 2.2, $K$ has constant sign on all sufficiently late step segments, since $K=0$ would give $e=0$.

Let $m\ge2$ be the order of $K$ at $q_y$, with first term $P$, and $j\in\{0,1,2\}$ the order of $C$ at $q_x$, with first term $Q$ (possibly constant). Both polynomials are nonzero. The first term of $e$ is

$$
 -QP+\mathbf 1_{\{m=j=2\}}\tfrac12 B_0(q_x)P^2 . \tag{3}
$$

If $j=0$ then $D^2K(q_y)=0$ and $m\ge3$, since $D^2e(q)=-C(q_x)D^2K(q_y)$ on the middle variables has to vanish. To see (3), the product $CK$ starts in degree $m+j\le2m$, and the square contributes at this degree only if $m=j=2$. In that case the dependence of $QP$ on the endpoint increments prevents cancellation.

Write $z=(z_x,z_y)$ for the limiting secant. If $j=0$ then $Q(z_x)\ne0$. If $j=1$, the endpoint gradient

$$
 \nabla_x e=K(K\nabla B_0/2-\nabla C)
$$

has norm at least $c|K|$ late since $\nabla C(q_x)\ne0$. Thus $|K|\le c' e/r$ at radial indices, giving $|B_0K/2-C|=e/|K|\ge r/c'$. As $K=O(r^2)$ and $C/r\to Q(z_x)$, again $Q(z_x)\ne0$.

Suppose $m=2$. The nonzero quadratic $P$ has zero pure slot blocks since $K$ is separately linear. Its Hessian therefore takes both signs. For $j<2$ the middle Hessian of (3) is $-Q(z_x)D^2P$, which settles this case. For $j=2$ and $P(z_y)\ne0$, the endpoint Hessian is $-P(z_y)D^2Q$, which takes both signs since $Q$ is nonzero and bilinear. If $P(z_y)=0$, then $K/r^2\to0$, and division of (2) by $r$ along radial indices gives $\nabla P(z_y)=0$. Both terms of $D^2(P^2)=2\nabla P\nabla P^T+2P D^2P$ vanish there. Thus for $Q(z_x)\ne0$ the middle Hessian again takes both signs.

For $m>2$ in case (2), cut $K$ at all the marked vertices of the linear list. Its endpoints are marked, and each intervening chain has scalar ends and its own independent arrows. By (2) and Section 3, $D^2P(z_y)$ takes both signs. For $Q(z_x)\ne0$ the middle Hessian of (3) is again $-Q(z_x)D^2P(z_y)$. All these sign tests give nullity by Section 2.1.

This leaves $m>2$ with $Q(z_x)\ne0$ in case (4), treated in Section 8, and the following possibility common to (2) and (4),

$$
 j=2,\qquad Q(z_x)=0,\qquad C=o(r^2),\qquad K=o(r^2).
$$

Indeed $C/r^2\to Q(z_x)$ for $j=2$, and the last estimate follows from $m>2$ or from $m=2$ with $P(z_y)=0$.

## 7. Vanishing endpoint term on the limiting direction

Replace $K,C$ simultaneously by their negatives if necessary so that $K>0$ late. This leaves $e$ unchanged. Put $A=D^2 C$ (since $j=2$, $Aq_x=0$, so $q_x\in\ker A$). The symmetric matrix $A$ has positive and negative eigenvalues since the nonzero bilinear form takes both signs. Let $u$ be the orthogonal projection of $x$ onto $(\ker A)^\perp$. Then

$$
 \nabla C=Ax=Au,\qquad C=\tfrac12u^TAu,\qquad u(q_x)=0 .
$$

On this range $A$ is invertible. At radial indices the endpoint gradient and $e/K=B_0K/2-C$ give

$$
 |u|\le c_1(K+a/K)\le c_2\big(K+(K+|C|)/r\big).
$$

First $u=o(r)$ on these indices since $K,|C|=o(r^2)$. Next $|C|/r\le\|A\|(|u|/r)|u|/2$, so its contribution can be absorbed on the left. With $g=\nabla K$, equation (2) now gives at radial indices

$$
 |u|=O(K/r)=o(\sqrt K),\qquad |g|^2=O(K^2/r^2)=o(K). \tag{4}
$$

We extend these estimates to the entire tail before comparing trajectories.

### 7.1. The middle gradient

Set $\alpha=\eta_k(B_0K-C)>0$ and $H_\ast=D^2K(q_y)$. Then $\alpha\to0$ and

$$
 y^+=y-\alpha g,\qquad
 g^+=(I-\alpha(H_\ast+o(1)))g,\qquad
 K-K^+=(1+o(1))\alpha |g|^2 .
$$

Indeed the gradient formula uses the average Hessian on the middle segment and the scalar Taylor remainder is $O(\alpha^2|g|^2)$ there. Thus $K$ decreases late. Scaling any middle slot gives $\langle\nabla_{W_i}K,W_i\rangle=K>0$, so $g\ne0$. Also $g\to0$ since $dK(q_y)=0$. The bound $|g^+|\ge(1-c_3\alpha)|g|$ forces $\sum_k\alpha_k=\infty$. Otherwise the product of these lower bounds from a sufficiently late index would be positive, by $\log(1-s)\ge-2s$ for $0\le s\le1/2$.

We prove $|g^+|/|g|=1+o(\alpha)$. For $H_\ast=0$ this follows directly. Otherwise let $\gamma$ be its smallest nonzero absolute eigenvalue. In the recurrence for $g$ the error relative to $(I-\alpha H_\ast)g$ has norm at most $\varepsilon_k\alpha |g|$ with $\varepsilon_k\to0$. Use the orthogonal negative, zero and positive spectral spaces of $H_\ast$, omitting any empty component.

Fix $\delta>0$. Write $h$ for the negative component norm and $b$ for the norm of the other components together. For late steps,

$$
 h^+\ge(1+\gamma\alpha)h-\varepsilon_k\alpha|g|,\qquad
 b^+\le b+\varepsilon_k\alpha|g|.
$$

If $h\ge\delta b$, then $|g|\le(1+1/\delta)h$. Taking $\varepsilon_k(1+\delta)(1+1/\delta)\le\gamma/2$ gives $h^+\ge(1+\gamma\alpha/2)h$ and $h^+\ge\delta b^+$. Entry into this cone late would keep $h$ positive and increasing, contradicting $g\to0$. Thus the negative component is $o(|g|)$.

Now write $h$ for the positive component norm and $b$ for the remaining norm. For late steps the positive multipliers lie in $[0,1-\gamma\alpha]$, so

$$
 h^+\le(1-\gamma\alpha)h+\varepsilon_k\alpha|g|,\qquad
 b^+\ge b-\varepsilon_k\alpha|g|.
$$

If $h\le\delta b$, then $|g|\le(1+\delta)b$ and

$$
 h^+-\delta b^+\le
 \alpha b\big(-\gamma\delta+\varepsilon_k(1+\delta)^2\big)\le0
$$

eventually. If this cone is never entered on a late tail, then $|g|\le(1+1/\delta)h$ and $h^+\le(1-\gamma\alpha/2)h$ there. Squaring gives $h^2-(h^+)^2\ge(\gamma\alpha/2)h^2$ late, whence

$$
 \sum_{i\ge k}\alpha_i |g_i|^2\le c_4 |g_k|^2 .
$$

Here $g_i$ denotes the middle gradient $\nabla K(y_i)$ at time $i$. Summing the decrement of $K$ to its limit zero yields $K_k\le 2c_4|g_k|^2$, contradicting (4) along radial indices. Thus the cone is entered and preserved for each $\delta$, so the positive component is $o(|g|)$ too.

It follows that $H_\ast g=o(|g|)$, proving the claimed ratio. Given any $\epsilon>0$, eventually $|g|^2-|g^+|^2\le\epsilon\alpha |g|^2$. Sum to infinity and use $K-K^+\ge\alpha |g|^2/2$ to obtain $|g|^2\le2\epsilon K$. Consequently

$$
 |g|=o(\sqrt K) \tag{5}
$$

on the entire tail.

### 7.2. The endpoint projection

Put $b=\eta_k K$. Projecting the endpoint update gives

$$
 u^+=(I+bA)u+O(bK)
$$

since $\nabla B_0$ is bounded on the tail. For the norms $h_+,h_-$ on the positive and negative spaces of $A$ there are $c,D>0$ such that late

$$
 h_+^+\ge(1+cb)h_+-DbK,\qquad
 h_-^+\le(1-cb)h_-+DbK .
$$

Indeed $b\to0$ and we may use the smallest absolute nonzero eigenvalue for $c$. Since $K$ decreases, $h_+\le2DK/c$ late. A strict reverse inequality would persist with $h_+^+\ge(1+cb/2)h_+$, contradicting $u\to0$.

Fix $0<\delta\le1$. While $h_-\le\delta\sqrt K$, the bound on $h_+$ gives $|C|\le\|A\|(h_+^2+h_-^2)/2=O(K)$ uniformly in $\delta$. Hence $\alpha=O(b)$ and (5) with the decrement formula gives $K^+\ge K(1-o(b))$. For sufficiently late times $\sqrt{K^+/K}\ge1-cb/2$ and $D\sqrt K\le c\delta/2$, so

$$
 h_-^+\le(1-cb)\delta\sqrt K+DbK
 \le (1-cb/2)\delta\sqrt K\le\delta\sqrt{K^+}.
$$

Equation (4) gives an entry time this late for every $\delta$. Hence $h_-=o(\sqrt K)$ and $h_+=O(K)$, proving

$$
 |u|=o(\sqrt K),\qquad |C|=o(K),\qquad
 \sum_k\eta_k K_k=\infty . \tag{6}
$$

The last assertion follows from $\alpha=O(b)$ on the whole tail and $\sum_k\alpha_k=\infty$.

### 7.3. Expansion of differences

Fix the sign choice and a reference limit $q_0=(x_0,y_0)$ of the kind under consideration. Set

$$
 H_0=D^2 K(y_0),\qquad T=\operatorname{diag}(A,-B_0(x_0)H_0).
$$

The positive spectral space of $T$ is nonempty because of $A$. Let $\beta>0$ be its least positive eigenvalue. Write the difference of two states as $p'+z'$ in this space and its orthogonal complement. We compare states in a ball about $q_0$ satisfying

$$
 0<K_i\le\delta,\qquad |u_i|+|g_i|\le\delta\sqrt{K_i}\quad(i=1,2)
$$

where subscripts refer to the two states, $0<\delta\le1$ and $K_\ast=\max(K_1,K_2)$. In the ball require $\|D^2 K-H_0\|\le\epsilon$ and $|B_0-B_0(x_0)|\le\epsilon$. Bounds on all derivatives used below can first be fixed on a larger bounded ball.

Suppose $|z'|\le|p'|$. The chord length $d'$ is at most $\sqrt2|p'|$. The endpoint part of $p'$ has norm at most $|u_1-u_2|\le2\delta\sqrt{K_\ast}$. The middle part is zero if $B_0(x_0)=0$ or $H_0$ has no negative eigenvalues. Otherwise it is the projection onto the negative space of $H_0$. With $c_5$ the reciprocal of the smallest absolute negative eigenvalue, its norm is at most

$$
 c_5 |H_0(y_1-y_2)|
 \le c_5\big(2\delta\sqrt{K_\ast}+\epsilon d'\big),
$$

by integrating the Hessian to compute $g_1-g_2$. Use $c_5=0$ for the zero projection. With $\sqrt2 c_5\epsilon\le1/2$ we can absorb the term in $d'$ to obtain $d'\le c_6\delta\sqrt{K_\ast}$, with $c_6$ independent of further decreases in $\epsilon$. Along the chord, linearity of $u$ and boundedness of $D^2 K$ give $|u|+|g|=O(\delta\sqrt{K_\ast})$. Integrating $g$ from the endpoint with larger $K$ yields $K=K_\ast+O(\delta^2 K_\ast)$ throughout.

For the negative gradient field $V=-\nabla L$ the four blocks of its derivative are

$$
 \begin{aligned}
 (DV)_{xx}&=KA-\tfrac12 K^2D^2 B_0,\\
 (DV)_{xy}&=(Ax-K\nabla B_0)g^T,\\
 (DV)_{yx}&=g(Ax-K\nabla B_0)^T,\\
 (DV)_{yy}&=(C-B_0K)D^2K-B_0gg^T .
 \end{aligned}
$$

Indeed the negative gradient in these variables is

$$
 V=\big(KAx-\tfrac12K^2\nabla B_0,\ (C-B_0K)g\big).
$$

Subtract $K_\ast T$ from $DV$. The endpoint block has norm $O(|K-K_\ast|+K^2)$ and the mixed blocks have norm $O((|u|+|K|)|g|)$ since $Ax=Au$. For the middle block use $|C|\le\|A\||u|^2/2$ and the two bounds involving $\epsilon$. This gives

$$
 O\big(|u|^2+|g|^2+|K-K_\ast|+\epsilon K_\ast\big).
$$

Thus $\|DV-K_\ast T\|\le c_7K_\ast(\delta^2+\delta+\epsilon)$ on the chord, using $K_\ast\le\delta$. Choose $\epsilon$ and then $\delta$ small enough to make this at most $\beta K_\ast/(4\sqrt2)$ and to have $\bar\eta\delta\|T\|\le1$.

For a common step, integration on the chord shows that the new difference is $(I+\eta_k K_\ast T)(p'+z')$ up to an error of norm at most $\beta\eta_k K_\ast |p'|/4$. The linear part expands the positive space by at least $1+\beta\eta_k K_\ast$ and has norm at most one on its complement. Hence

$$
 |(p')^+|\ge(1+3\beta\eta_k K_\ast/4)|p'|,\qquad
 |(z')^+|\le(1+\beta\eta_k K_\ast/4)|p'| .
$$

This preserves the cone. For two tails obeying the restrictions forever and satisfying (6), $\sum_k\eta_k K_\ast=\infty$ since the maximum dominates either value at each step. The expansion factors have divergent product by $\log(1+s)\ge s/(1+s)$ for bounded $s\ge0$. Thus a nonzero difference in this cone would grow without bound inside a bounded ball.

For each sign take a countable subcover of the possible limits by the open balls just chosen. At each integer entry time and for each ball, consider the entry states staying there and satisfying the smallness restrictions forever with $\sum_k\eta_k K_k=\infty$ from that time. This set is Borel by continuity of finite iterates and countable tests on the partial sums. Two distinct points with the same complementary projection would start in the cone, which is impossible. Each fibre thus contains at most one point. Since the positive space has positive dimension, integration over the complementary projection gives measure zero. Equations (5) and (6) ensure eventual entry into one such set for each tail considered here. Finite pullbacks preserve nullity by Section 2. This finishes the common endpoint case and completes case (2).

## 8. The series condition, cases (4) and (5)

### 8.1. A scalar product inequality

For a scalar chain $G=T_s\cdots T_1$ of length $s\ge2$ in independent Euclidean matrix slots,

$$
 |G|^{s-1}\le\prod_{i=1}^s|\nabla_i G|\le|\nabla G|^s . \tag{7}
$$

Identify the one-dimensional end spaces and concatenate $s-1$ copies of the chain. For slot $i$ write $G=L_i T_i R_i$ with the products after and before that slot. Differentiating gives $\nabla_i G=(R_i L_i)^T$ by cyclicity of the trace. Thus a string of $s-1$ consecutive arrows starting just after slot $i$ has product $(\nabla_i G)^T$. The concatenation giving $G^{s-1}$ splits into $s$ such strings. The windows start at positions $k(s-1)+1$, $k=0,\ldots,s-1$, which are distinct modulo $s$, so each slot occurs exactly once as the omitted slot. Submultiplicativity of the Frobenius norm proves the first inequality and the second follows by bounding each partial norm by the total norm. In particular, if $G\ne0$ and $|\nabla G|\le C |G|/r$, then $|G|\ge C^{-s}r^s$.

### 8.2. A volume argument on tails

Write $\Delta L=\operatorname{tr}D^2L$ for the Laplacian in physical active variables. Consider tails as in Section 2 for which

$$
 D^2L(q)=0,\qquad p\le N,\qquad
 \sum_k\eta_k|\Delta L(\theta_k)|<\infty,\qquad G(q)=0 \tag{8}
$$

with $G$ a fixed nonzero polynomial. Under (S) their starts form a null set.

Indeed $t_k\asymp r_k^{2-p}$ implies

$$
 r_k^2=O\big((1+t_k)^{-2/(p-2)}\big)
      =O\big((1+t_k)^{-2/(N-2)}\big).
$$

Since the third derivative is bounded near $q$ and the Hessian vanishes at $q$, $\|D^2L(\theta_k)\|=O(r_k)$. Thus (S) gives

$$
 \sum_k\eta_k^2\|D^2L(\theta_k)\|^2<\infty .
$$

Cover the possible limits by countably many bounded open balls as in Section 2.2. Fix one ball $\mathcal B$ and an integer entry time $k_0$ from which all iterates stay in it. Each step $\Phi_k$ is injective on the ball and all eigenvalues of $\eta_k D^2L$ there have absolute value at most $1/2$. For $|s|\le1/2$ one has $\log(1-s)\ge-s-s^2$, by differentiating the difference. Applying this to each eigenvalue and writing $b$ for the active dimension gives

$$
 \log\det D\Phi_k(\theta_k)
 \ge -\eta_k|\Delta L(\theta_k)|-b\eta_k^2\|D^2L(\theta_k)\|^2 .
$$

By summability and the chain rule, the determinants of all finite compositions starting at $k_0$ have a positive lower bound along this tail. The bound can depend on the entry state.

For each positive integer $n$ take the set of entry states whose iterates stay in $\mathcal B$, converge to a zero of $G$ in $\overline{\mathcal B}$, and have all these determinants at least $1/n$. This is Borel. Convergence is the condition that for every positive integer $m$ there is an index after which all pairwise distances are less than $1/m$. Also $G(\theta_k)\to0$ is a countable test, and the finite maps and determinants are continuous. Let $O$ be an open neighbourhood of the compact set $\overline{\mathcal B}\cap\{G=0\}$. Restrict the entry set further to points whose iterates from time $l\ge k_0$ onward lie in $O$. The map to time $l$ is injective on the open set where the finite trajectory through time $l$ stays in $\mathcal B$, by stepwise injectivity there. Its derivative is invertible there. Change of variables on this open set shows that the restricted entry set has volume at most $n\,\operatorname{vol}(O)$, since its image lies in $O$ and its Jacobian determinant is at least $1/n$.

These restricted sets increase to the whole entry set as $l\to\infty$. The compact zero set is null since $G$ is a nonzero polynomial [1, Section 2], so $O$ can have arbitrarily small volume. This proves nullity for each $n$. Take the union over $n$, balls and integer entry times and use the finite pullback result of Section 2. This argument uses injectivity only after entry, so it applies in both step settings.

### 8.3. Completion of case (4)

By Section 6 it remains to consider $m>2$ and $Q(z_x)\ne0$. Then $|C|\asymp r^j$ since $C/r^j\to Q(z_x)$, whereas $K=O(r^m)=o(r^j)$. Consequently

$$
 e\asymp |K|r^j,\qquad |B_0K-C|\asymp r^j,\qquad
 |K|\asymp r^{p-j},\qquad p\ge m+j>2j .
$$

The lower bound on $p$ follows from $e=O(r^{m+j})$ and $e\sim l r^p$. Apply (7) to $K$ with $s=N-2$ at radial indices using (2). We get $|K|\ge c r^s$, hence $p-j\le s$ and $p\le s+j\le N$.

Set $\lambda=\eta_k(B_0K-C)$. This is bounded and has the sign of $K$. With $g=\nabla K$ the middle step is $y^+=y-\lambda g$. Since $m>2$, $D^2 K(q_y)=0$. The supremum of its norm on these step segments tends to zero, giving

$$
 K^+=K-\lambda |g|^2+o(1)\lambda^2|g|^2 .
$$

By the sign constancy in Section 6, for all sufficiently late steps

$$
 |K|-|K^+|\ge\tfrac12\eta_k|B_0K-C|\,|g|^2
             \ge c\eta_k r^j |g|^2 .
$$

For large dyadic $T=2^l$ sum over $T\le t_k<2T$. Throughout this block $r\asymp T^{-1/(p-2)}$ and $|K|=O(T^{-(p-j)/(p-2)})$. The decrements telescope to at most the initial $|K|$ of the block. Thus

$$
 \sum_{T\le t_k<2T}\eta_k |g_k|^2
 =O\big(T^{-(p-2j)/(p-2)}\big).
$$

The sum of steps in the block is at most $T+\bar\eta$, so

$$
 \sum_{T\le t_k<2T}\eta_k K_k^2
 =O\big(T^{1-2(p-j)/(p-2)}\big).
$$

The first exponent is negative since $p>2j$ and the second is $(2j-p-2)/(p-2)<0$. Both estimates are summable over dyadic blocks. The separate linearity of $K,C$ gives $\Delta K=\Delta C=0$. Since $K$ uses only middle variables and $B_0,C$ only endpoints, differentiation of the excess in Section 6 gives

$$
 \Delta L=B_0|\nabla K|^2+\tfrac12 K^2\Delta B_0 .
$$

The endpoint coefficients are bounded on the convergent tail. Hence $\sum_k\eta_k|\Delta L(\theta_k)|<\infty$. The physical Hessian vanishes by Section 6, and the polynomial $K$ vanishes at $q$ but is nonzero on a chain passing the first coordinate through every slot. Thus (8) holds with $G=K$. Section 8.2 completes case (4).

### 8.4. Case (5)

Now $d=d_N=1$ and $M\ne0$ is scalar. At the bad limits under consideration $F(q)=0$. Since both null blocks in Section 2.1 are absent, $D^2L(q)=0$. In physical coordinates $F$ is a scalar chain of length $N$ multiplied by the positive scalar $s_0=S^{1/2}$. We have

$$
 e=\tfrac12 F^2-MF\sim |M||F|,\qquad
 a=|F-M|\,|\nabla F| .
$$

Indeed $F\to0$ and $e>0$ fixes the sign of $-MF$ late. Since $|F-M|\ge|M|/2$ late, at radial indices $|\nabla F|\le2a/|M|=O(|F|/r)$. Apply (7) to $F/s_0$ in the physical slots. It follows that $|F|\ge c r^N$ at these indices, hence $p\le N$ by $e\sim l r^p$.

Separate linearity gives $\Delta F=0$ and $\Delta L=|\nabla F|^2$. Therefore on a late tail

$$
 \sum_k\eta_k|\Delta L(\theta_k)|
 \le \frac{4}{|M|^2}\sum_k\eta_k a_k^2<\infty
$$

by Section 2. The polynomial $F$ is nonzero by a first coordinate path. Section 8.2 with $G=F$ proves case (5). Restoring the fixed inactive columns as in Section 2 gives the conclusions in the full weight space and finishes Theorem B. $\square$

## References

[P] PROOF.md in this folder

[1] Linear networks of every depth with general widths, ../linear-networks-general-widths/PROOF.md
