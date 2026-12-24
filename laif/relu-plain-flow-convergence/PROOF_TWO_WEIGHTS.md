# Learning two orthogonal teachers with unequal weights

## Overview

The continuum starts uniformly in direction. In the plane the stationary measures with the inherited reflections form a finite set. In large dimension we project onto the teacher plane and bound the excess mass of a stationary measure by its second moment outside that plane. A comparison along selected initial directions turns this bound into a time estimate, even when the most favourable teacher changes. A comparison in the joint output space then gives polynomial width. A local gradient inequality gives convergence and permits small errors throughout training.

## 1. Models and results

Let $1\le k\le d$, let $e_1,\ldots,e_k$ be orthonormal in $\mathbb R^d$, and complete them to an orthonormal basis. Subscripts on a direction denote its coordinates in this basis. Let $a_i>0$ for $i\le k$, $a_i=0$ otherwise, $A=\sum_i a_i$ and $V=\sum_i a_i e_i$. Write $|\,\cdot\,|$ for Euclidean length or absolute value and $x_+=\max(x,0)$. Write $z_l$ for student rows and $\Theta$ for all student parameters, including a linear coefficient $b$ in ReLU. For $X\sim N(0,I_d)$ the student and teacher are
$$
\begin{array}{c|c|c}
 &f_\Theta(X)&f_*(X)\\ \hline
 \text{absolute values}&\sum_l |z_l|\,|z_l^TX|&\sum_i a_i|e_i^TX|\\
 \text{ReLU}& b^TX+\sum_l |z_l|(z_l^TX)_+&
 b_*^TX+\sum_i a_i(e_i^TX)_+
\end{array}                                                     \tag{1}
$$
where $b_*$ is arbitrary. Train all parameters $\Theta$ freely with the Euclidean metric, summing squared lengths over rows. In ReLU put $b(0)=b_0=b_*+V/2$. Terms involving this coefficient are omitted for absolute values. With independent copies $X_1,X_2,\ldots$ of $X$, put
$$
 \mathcal L=\tfrac12\mathbb E(f_\Theta-f_*)^2,\qquad
 \mathcal L_n=\tfrac1{2n}\sum_{\nu=1}^n(f_\Theta(X_\nu)-f_*(X_\nu))^2.
                                                               \tag{2}
$$
A fit means equality of the functions. Zero population loss implies this by continuity and full Gaussian support. Physical time is $s$, and a dot means differentiation in $s$. Population flow is $\dot\Theta=-\nabla\mathcal L$.

In the continuum replace the row sum by integration over uniform probability on $\mathbb S^{d-1}$, with the corresponding $L^2$ metric on rows and the Euclidean metric on $b$ when present. We use the continuous representative in the label variable for the uniform start. For $0<S_0<\infty$ start at $z(0,\omega)=\sqrt{S_0}\,\omega$. At finite width use independent $y_l\sim N(0,S_0 I_d/(md))$, $1\le l\le m$, independent of the input sequence. Use these same draws in both models. Absolute values start with the $m$ rows $y_l$. ReLU starts with the $2m$ rows $\pm y_l/\sqrt2$.

Let $\mathcal G_n(\Theta)$ consist of the vectors obtained by formally differentiating $\mathcal L_n$ in (2) with independent slope choices for each row and observation at a kink, in $[-1,1]$ for absolute values and $[0,1]$ for positive parts. A zero row has zero differential for its entire output. Empirical flows are absolutely continuous solutions of $\dot\Theta\in-\mathcal G_n(\Theta)$ almost everywhere. We also consider the inclusion with $\mathcal G_n$ replaced by the closed convex hull of limits of gradients at nearby differentiability points. Full batch descent uses $\Theta_{j+1}=\Theta_j-h_{\rm step}g_j$ with any $g_j\in\mathcal G_n(\Theta_j)$. All runs start as specified above. The ReLU pairs are imposed only at initialization.

Put $\mu=\sqrt{2/\pi}$ and let $\ell=1$ for absolute values and $\ell=1/2$ for ReLU. Use normalized time $t=\ell^2\mu^2s$. A prime on a trajectory means differentiation in $t$, and a prime on a scalar function means differentiation in its argument. For a row put $r=|z|^2$, $u=z/|z|$ when nonzero. Let $M$ be the direction measure weighted by $r$, omitting zero rows, and $S$ its mass. Write $\|\cdot\|_2$ for Gaussian $L^2$ norm. Define
$$
 \psi_u=|u^TX|/\mu,\quad F=\int\psi_v\,dM(v),\quad F_*=\sum_i a_i\psi_{e_i},
 \quad E=\tfrac12\|F-F_*\|_2^2,\quad h(u)=\langle F-F_*,\psi_u\rangle .
                                                               \tag{3}
$$
These definitions apply to every finite nonnegative measure, including zero. For such a measure a fit means $E=0$. The spherical gradient and Hessian are denoted by $\nabla_s$ and $\nabla_s^2$. A stationary measure satisfies $h=\nabla_s h=0$ on its support. A stationary non-fit has in addition $E>0$. Independent sign symmetry means invariance under every coordinate reflection in the adapted basis.

**Theorem 1 (polynomial width and samples).** Fix $B,\kappa\ge1$. Suppose $1\le k\le2$, $\kappa^{-1}\le a_i\le\kappa$ for $i\le k$, and $d^{-B}\le S_0\le Bd$. As $d\to\infty$ the following hold.

1. For each fixed $\eta>0$ the continuum reaches $E\le\eta$ within $O_{B,\kappa,\eta}(\log d)$ normalized time. For all sufficiently large $d$ its loss tends to zero.
2. There is $P=P(B,\kappa)>0$ such that at $m=\lceil d^P\rceil$, with probability $1-o(1)$ both population flows converge in parameters to exact fits. They reach physical losses at most $2^{-584}k^{-110}$ for absolute values and one quarter of this for ReLU in polynomial time.
3. Keep $P$ and $m=\lceil d^P\rceil$ from part 2. For each fixed $q>0$ there are $T,H,C>0$ depending only on $B,\kappa,q$. On one initialization event of probability $1-o(1)$, in both models every absolutely continuous trajectory on $[0,d^T]$ from the given start satisfying almost everywhere
$$
 \dot\Theta=-\nabla\mathcal L+\mathfrak e,\qquad
 |\mathfrak e_l|\le d^{-H}|z_l|,\qquad |\mathfrak e_b|\le d^{-H}       \tag{4}
$$
has $\mathcal L\le d^{-q}$ throughout $[d^T-1,d^T]$. Errors may depend on the whole trajectory. With joint probability $1-o(1)$, simultaneously for both models and every prefix $n\ge\lceil d^C\rceil$, every flow for either empirical inclusion has $\mathcal L\le d^{-q}$ at $d^T$, and every full batch descent with step $d^{-C}$ has this accuracy at index $\lfloor d^{C+T}\rfloor$. Both inclusions admit global solutions. A prescribed single-valued slope rule is covered for solutions that exist.

The failure bounds are uniform over admissible fixed data. The initialization event may depend on the population problem.

**Theorem 2 (all initial masses).** For two teachers of arbitrary positive weights the continuum loss tends to zero in $d=2$. For each $K\ge1$ there is $d_0(K)$ such that the same holds for all $d\ge d_0(K)$, all weights with $\max_{i\le k}a_i/\min_{i\le k}a_i\le K$ and all $0<S_0<\infty$. For $k=2$, each fixed $\kappa\ge1$ and each fixed $\eta>0$, there are constants $C_\eta,d_\eta$ depending only on $\kappa,\eta$ such that for every $d\ge d_\eta$, all $a_1,a_2\in[1/\kappa,\kappa]$ and all $0<S_0<\infty$ the continuum reaches $E\le\eta$ by normalized time
$$
 C_\eta(\log d+|\log S_0|).                                      \tag{5}
$$
One teacher gives continuum convergence in every dimension for every positive weight and finite positive initial mass.

Put $\alpha=\pi/2$, $\beta=\alpha-1$ and
$$
 J(q)=\sqrt{1-q^2}+q\arcsin q-1,\qquad
 G_i=2\beta a_i-2\int J(v_i)\,dM(v),\qquad G_*=\max_{i\le k}G_i .
                                                               \tag{6}
$$

**Theorem 3 (teacher poles).** For every $k$ and arbitrary positive teacher weights, at every independently sign-symmetric stationary non-fit each teacher $i$ attaining $G_*$ satisfies
$$
 \nabla_s h(e_i)=0,\qquad -2h(e_i)\ge4E/A,\qquad
 \nabla_s^2 h(e_i)\succeq \frac{2\beta E}{A(k+\beta)} I_{\rm tan}.     \tag{7}
$$
Here $I_{\rm tan}$ is the tangent identity. Thus the pole attracts nearby directions and gives positive radial growth in this fixed field. The opposite pole has the same properties. At fixed dimension the uniform continuum has limiting loss zero if one fixed teacher satisfies $G_*-G_i\to0$.

**Scope.** The continuum conclusions concern loss. The time bound (5) uses bounded absolute weights and a fixed positive tolerance. It gives no rate uniform as the tolerance tends to zero. The finite ReLU results in Theorem 1 use paired starts and a trained linear coefficient. The arbitrary mass conclusion supplies no polynomial width assertion outside the interval of Theorem 1. No convergence of empirical training as time tends to infinity is asserted. For fixed teachers and $0<\eta<A^2/8$, the time to reach $E\le\eta$ is unbounded as $S_0$ tends to zero. Indeed $2E\ge(S-A)^2$ by the mean, and (9) gives $S(t)\le S_0\exp(4(A+\beta a_{\max})t)$. General unequal weights in intermediate fixed dimensions for two teachers and general learning claims for more teachers are outside the results. Instantaneous maximization in (7) gives no persistence of a single maximizer. Antipodal symmetry alone is insufficient for (7).

## 2. Flow and teacher poles

Upper constants denoted by $C_0$ below may increase from line to line. In uniform estimates they depend only on the indicated fixed bounds. All logarithms are natural.

**Lemma 4 (field and mass).** The uniform continuum solution exists uniquely for all forward times and retains the independent signs and all rotations and reflections on the orthogonal complement of the teachers. Its physical loss is $\ell^2\mu^2 E$. Put $Q(u)=\int J(u\cdot v)\,dM(v)$. The even equations are
$$
\begin{aligned}
 h(u)&=S-A+Q(u)-\sum_i a_i J(u_i),\\
 u'&=-\nabla_s h(u),\qquad r'=-4rh(u),\qquad S'=-4\int h\,dM,\\
 2E&=\int h\,dM-\sum_i a_i h(e_i),\qquad
 -E'=\mathcal D=\int(4h^2+|\nabla_s h|^2)\,dM .
\end{aligned}                                                    \tag{8}
$$
For $a_{\max}=\max_i a_i$,
$$
 4S[A-(1+\beta)S]\le S'\le4S[A+\beta a_{\max}-S].                \tag{9}
$$

*Proof.* By parity and the positive part formula, the normalized loss $\mathcal L/(\ell^2\mu^2)$ is half the squared norm of
$$
 \left(F-F_*,\ \frac{\int r u+2(b-b_0)}{\mu}\right)              \tag{10}
$$
in $L^2\oplus\mathbb R^d$, omitting the second slot for absolute values. Here $\int r u$ denotes the row sum or label integral. For $\vartheta=\arccos(u\cdot v)$, the joint projections have the law of $R\cos x,R\cos(x-\vartheta)$ for a uniform angle independent of the planar Gaussian radius $R$, with $\mathbb E R^2=2$. This representation includes collinear directions. On $[-\alpha,\alpha]$ the second cosine is nonpositive to the left of $\vartheta-\alpha$ and nonnegative to its right. Integrating $[\cos\vartheta+\cos(2x-\vartheta)]/2$ with that sign and doubling gives the full period integral of the absolute product as $2[\sin\vartheta+(\alpha-\vartheta)\cos\vartheta]$. Hence $\langle\psi_u,\psi_v\rangle=1+J(u\cdot v)$, with $0\le J(q)\le\beta q^2$ by PROOF.md (1).

Differentiating $rh(u)$ at fixed residual gives the even row gradient $\sqrt r(2hu+\nabla_s h)$. Separating its components gives (8), using the residual paired with itself for the energy identity and the squared gradient for dissipation. Bounding $Q$ by $\beta S$ and the teacher sum by $\beta a_{\max}$ proves (9).

By PROOF.md (4), for $q=u\cdot v$, $w=v-qu$, the gradient and Hessian of $J(u\cdot v)$ on the sphere are
$$
 (\arcsin q)w,\qquad ww^T/|w|-q\arcsin(q) I_{\rm tan}.           \tag{11}
$$
The quotient extends by zero. The gradient is jointly Lipschitz and the Hessian is Lipschitz under parallel transport, since $\arcsin q=\alpha-\operatorname{dist}(u,v)$ and $ww^T/|w|$ is Lipschitz by its bounded derivative off zero. Thus the field and its first two spherical derivatives have bounds $C_0(S+A)$, also for the spatial Lipschitz constants. Multiplying a bounded Lipschitz angular factor by the radius or its square gives a locally Lipschitz row function through zero, by $|y||\widehat z-\widehat y|\le2|z-y|$ for unit normalizations of nonzero vectors. This covers the test and source slots and the odd derivative $|z|(I+uu^T)$, extended by zero. Hence the row equations are locally Lipschitz also in the supremum norm on continuous labels. Differentiation in Gaussian space is justified by domination by a constant times $|X|$ on bounded row sets and the nullity of nonzero row hyperplanes.

For the $L^2$ metric, write $\|\cdot\|_{\rm lab}$ for the row norm over labels. For two row functions $z,\tilde z$, the integrated change in each source term is bounded uniformly in the test direction by
$$
 C_0\int (|z|+|\tilde z|)|z-\tilde z|
 \le C_0(\|z\|_{\rm lab}+\|\tilde z\|_{\rm lab})\|z-\tilde z\|_{\rm lab}.
$$
The test factors grow at most linearly in the row length and are Lipschitz. Thus the gradient field is locally Lipschitz in the product metric as well. The loss is continuous there by the same source bound with an extra factor $|X|$ for the output. The identity expressing loss differences as integrals of the gradient along segments therefore extends from continuous rows to $L^2$ rows by density, giving the stated gradient in this metric.

Local existence and uniqueness follow by iteration. From (9),
$$
 \min(S_0,A/(1+\beta))\le S(t)\le\max(S_0,A+\beta a_{\max}),\qquad
 \int_0^t S\le (A+\beta a_{\max})t+\tfrac14\log(S_0/S(t)).        \tag{12}
$$
The last inequality integrates the upper logarithmic derivative. Equation (8) bounds log lengths on finite intervals, so the even solution continues globally. By uniqueness, applying any of the stated symmetries to both labels and rows preserves the solution. Opposite labels cancel the odd integral, so $b=b_0$ solves the full system with zero odd residual. The same cancellation holds for opposite finite pairs under exact population flow, by uniqueness and the oddness of the even row field in the test row.

For later use put $H_0=\log(2d)+|\log S_0|$. At bounded rank and compact positive weight bounds,
$$
 S(t)=O(1)\ (t\ge1),\qquad |\log S(t)|=O(H_0),\qquad
 \int_0^t(1+A+S)\le C_0(H_0+t).                                 \tag{13}
$$
Indeed above $2(A+\beta a_{\max})$ we have $S'\le-2S^2$, and the other bounds follow from (12). $\square$

**Lemma 5 (growth and curvature).** Put
$$
 B_i=\int v_i^2\,dM,\quad F_i=a_i-B_i,\quad \Lambda=2(A-S),\quad
 H_i=-2h(e_i)=\Lambda+G_i,\quad \bar H=\sum_i a_i H_i/A,\quad
 \Delta_i=G_*-G_i .
$$
For an independently sign-symmetric measure with $\bar H>0$, every teacher satisfies
$$
 G_*\ge\frac{\beta}{k+\beta}\bar H,\qquad H_i\ge\bar H-\Delta_i,\qquad
 \nabla_s^2h(e_i)\succeq
 \left(\tfrac12G_*-\frac{1+\beta}{2\beta}\Delta_i\right)I_{\rm tan}. \tag{14}
$$

*Proof.* We have $G_j\ge2\beta F_j$ and $\sum_{j\le k}F_j\ge A-S$, whence $G_*\ge\beta\Lambda/k$ and $\bar H\le\Lambda+G_*\le(1+k/\beta)G_*$. For $0<q<1$ put $D(q)=qJ'(q)/J(q)$. The series obtained by integrating the positive series of $\arcsin$ gives $J(q)=\sum_{n\ge1}c_n q^{2n}$ with $c_n>0$. Thus $D(q)$ is the mean of $2n$ with weights proportional to $c_n q^{2n}$. Its derivative in $\log q$ is their variance, so it increases to $(1+\beta)/\beta$ at one. Therefore
$$
 (1+\beta)a_i-\int v_i\arcsin(v_i)\,dM
 \ge \frac{1+\beta}{2\beta}G_i .
$$
Reflections give zero tangent gradient and diagonal tangent Hessian. By (11) its entry for $j\ne i$ is the left side above plus
$-a_j+\int v_j^2/\sqrt{1-v_i^2}\,dM\ge-F_j$, with quotient zero at the poles. Use $F_j\le G_* /(2\beta)$ for teachers and $F_j\le0$ otherwise. This proves (14). In dimension one the tangent assertions are vacuous. $\square$

**Proof of Theorem 3.** Equation (8) gives $A\bar H=4E+S'/2$ along the flow, and $A\bar H=4E$ at stationarity. This proves (7). For fixed data the speeds of directions and log masses are bounded by (8), (11), (12). Over a time increment $\delta$ of magnitude at most one the displacement of directions and relative change of masses are $O(|\delta|)$. Integrating the Lipschitz kernels in (8), (11) gives the same order of change in $h,\nabla_s h$ uniformly and hence in $\mathcal D$. Being integrable and uniformly continuous, $\mathcal D$ tends to zero. Also $|S'|\le2\sqrt{S\mathcal D}$.

If the limiting energy is positive and $\Delta_i\to0$ for a fixed teacher, (14) gives eventual uniform positive lower bounds for $H_i$ and the tangent Hessian at that pole. By (11) these extend to $-2h$ and the Hessian on a fixed small geodesic ball. Along each outward radius the first derivative starts at zero and increases, so angular descent keeps the ball invariant. At the finite time from which the bounds hold the pole label still lies at the pole. Continuity gives an open set of labels inside, of positive mass. Their masses grow at least exponentially by (8), contradicting (12). For a zero-dimensional sphere the pole itself has positive initial probability.

For the limitation on symmetry, take $d=k=2$, weights $(\sqrt3,2)$ and equal masses at the antipodal angles $x=\pi/6$ and $x+\pi$. Write $f_0(t)=\sin t+(\alpha-t)\cos t$ on $[0,\pi]$. This is $1+J(\cos t)$. Choose total mass $[\sqrt3 f_0(x)+2f_0(\alpha-x)]/\alpha$. Then $h=0$ there and the teacher derivative $-\sqrt3(\alpha-x)\sin x+2x\cos x$ vanishes, as does the student derivative. At either teacher the student derivative has nonzero magnitude $S|u_j\arcsin u_i|$ for $u=(\cos x,\sin x)$, $j\ne i$, and the teacher derivative is zero. This proves non-fit and excludes either teacher as an equilibrium. $\square$

## 3. Stationarity in the plane

**Lemma 6 (planar measures).** For two teachers in dimension two there are only finitely many independently sign-symmetric stationary measures. Every such non-fit has $S<A$.

*Proof.* Push the full student mass to angles modulo $\pi$, writing $M_{\rm p}$ for the resulting measure. Independent signs determine the lift uniquely since antipodal points have equal shares. Put $\sigma=M_{\rm p}-a_1\delta_0-a_2\delta_\alpha$. Then $h$ is convolution with the periodic extension of $f_0$ above. On $(0,\pi)$,
$$
 f_0'=-(\alpha-x)\sin x,\qquad f_0''+f_0=2\sin x,\qquad
 f_0'''=2\cos x+(\alpha-x)\sin x .
$$
The extension is $C^2$ with third derivative jump four. Hence in distributions
$$
 (\partial_x^2+1)^2 h=4\sigma .                                  \tag{15}
$$

If the student support has two or more angles in $[0,\alpha]$, take the least and greatest $p<q$. Both $h$ and $h'$ vanish at them. Restrict $h$ to $[p,q]$ and extend by zero. This function belongs to $H^2$ since the first derivative is continuous across the endpoints and its weak derivative is bounded. Periodic smoothing converges uniformly and in $H^2$, so it is a valid test in (15). Its measure pairing vanishes by stationarity and the positions of the teacher atoms. Thus $\int_p^q(h''+h)^2=0$, giving $h=0$ on $[p,q]$ by the initial data. Equation (15) excludes mass in $(p,q)$.

If $p>0$, the equation is homogeneous on $(0,p)$ with value and first two derivatives zero at $p$ and left third derivative $-4M_{\rm p}\{p\}$ by (15). The unique solution there is
$$
 h(x)=2M_{\rm p}\{p\}\,[\sin(p-x)-(p-x)\cos(p-x)] .
$$
It is nonnegative since $(\sin t-t\cos t)'=t\sin t$. If $q<\alpha$, the right third derivative at $q$ is $4M_{\rm p}\{q\}$, giving the same expression with $q$ in the mass and $x-q$ in the bracket. Hence $h(0),h(\alpha)\ge0$, also when an endpoint belongs to the support. Equation (8) gives $2E=-\sum_i a_i h(e_i)\le0$. A fit has $h\equiv0$, so (15) determines its projective measure uniquely.

Every nonempty orbit under signs meets $[0,\alpha]$ in exactly one projective point. Thus, apart from the empty measure and the fit, it remains to consider one orbit. On teacher axis $i$ the unique possible mass is $a_i+a_j/\alpha<A$ for the other teacher $j$. For an angle $0<x<\alpha$ the points $x,-x$ have half the total mass each. Define
$$
 T_0(x)=a_1 f_0(x)+a_2 f_0(\alpha-x),\qquad C_{\rm p}(x)=(\alpha+f_0(2x))/2 .
$$
Stationarity requires
$$
 S C_{\rm p}=T_0,\qquad S C_{\rm p}'/2=T_0',                               \tag{16}
$$
since the source at $x$ has zero derivative and the reflected source is fixed in taking the test derivative. The function $2T_0'C_{\rm p}-T_0 C_{\rm p}'$ extends analytically across both endpoints by using the sine and cosine formula on this single interval. If identically zero, $T_0^2/C_{\rm p}$ would be constant since $C_{\rm p},T_0>0$. The endpoint values force $a_1=a_2$. Then at zero both first derivatives vanish but $T_0''/T_0=(1-\alpha)/(1+\alpha)$ and $C_{\rm p}''/(2C_{\rm p})=-1$, a contradiction. Thus there are finitely many roots on the compact interval and (16) determines the mass.

To compare masses write $y=\alpha-x$, $s_x=\sin x$, $t_x=\cos x$. Then $C_{\rm p}=s_xt_x+yt_x^2+xs_x^2$ and $C_{\rm p}'/2=(x-y)s_xt_x$. The system for $(a_1/S,a_2/S)$ has rows $(s_x+yt_x,t_x+xs_x)$ and $(-ys_x,xt_x)$. Its determinant is $xy+\alpha s_xt_x$ and solving gives
$$
 \frac{a_1}{S}=\frac{yt_x(x+s_xt_x)}{xy+\alpha s_xt_x},\qquad
 \frac{a_2}{S}=\frac{xs_x(y+s_xt_x)}{xy+\alpha s_xt_x}.
$$
The numerator of $A/S-1$ is $xy(s_x+t_x-1)-s_xt_x[y(1-t_x)+x(1-s_x)]$. It is positive because $x>s_x$, $y>t_x$ and
$$
 \frac{1-t_x}{x}+\frac{1-s_x}{y}
 <\frac{s_x}{1+t_x}+\frac{t_x}{1+s_x}
 =\frac{2}{1+s_x+t_x}=\frac{s_x+t_x-1}{s_xt_x}.
$$
This proves the lemma, including the empty case. $\square$

**Corollary 7 (planar convergence).** The planar assertion of Theorem 2 holds.

*Proof.* By (12) the continuous measure trajectory lies in a weakly compact metrizable space of positive measures of bounded mass on the sphere. The intersection of the closures of its tails is nonempty, compact and connected since these are nested compact connected sets. Weak convergence gives uniform convergence of the fields and spherical gradients by continuity of the kernels and equicontinuity on a compact test sphere. Hence dissipation is continuous. Its decay proved in Theorem 3 makes each limit stationary, since the nonnegative continuous integrand must vanish on the support. Reflections also pass to limits. Lemma 6 forces a singleton limit set, hence convergence of the measure and all $G_i$. A maximizer of the limiting vector satisfies Theorem 3. $\square$

## 4. A scalar inequality

Use the exact constants
$$
 c=0.214,\qquad \delta=0.268,\qquad
 d_1(P)=c-0.031P^2-0.020P^3 .
$$
For $|x|\le1$ let $U(x)=\arcsin(x)/x$ with $U(0)=1$. For $0\le X\le1$ set $\mathcal U(X)=U(\sqrt X)$ and $g(X)=(1+c-\sqrt{1-X})/\mathcal U(X)$.

**Lemma 8 (series bound).** For $0\le P\le X\le1$,
$$
 Xg(P)-Pg(X)\le(X-P)d_1(P).                                    \tag{17}
$$

*Proof.* For $\theta=\arcsin\sqrt X$, integration gives
$$
 g(X)=(1+c)\int_0^1\cos(t\theta)\,dt-\tfrac12\int_0^2\cos(t\theta)\,dt .
$$
In $z=\sqrt X$ the integrand $f=\cos(t\arcsin z)$ satisfies $(1-z^2)f''-zf'+t^2 f=0$. From the constant coefficient one, each coefficient of $z^{2j+2}$ is the preceding even coefficient times $((2j)^2-t^2)/((2j+2)(2j+1))$. Thus for $n\ge1$ the coefficient of $X^n$ is a negative constant independent of $t$ times
$$
 p_n(t)=t^2\prod_{j=1}^{n-1}(1-t^2/(4j^2)).
$$
The products are bounded by four including $t^2$ on $[0,2]$, and the absolute prefactors are bounded by the recurrence. This permits integration term by term on compact subintervals of $0\le X<1$.

The ratio $\int_0^2 p_n/\int_0^1 p_n$ is nonincreasing because the added factor on $[1,2]$ never exceeds any of its values on $[0,1]$. For $n\ge3$ the factors after the first two have product between $\prod_{j=3}^\infty(1-1/j^2)=2/3$ by telescoping and one. Since $\int_0^1 p_3=367/1344$ and $\int_0^2 p_3=20/21$, the ratio is at least
$$
 1+\tfrac23\frac{20/21-367/1344}{367/1344}=\frac{2927}{1101}>2(1+c).
$$
The earlier ratios obey the same bound. Thus all coefficients of $g$ are nonnegative. Division by $\mathcal U(X)=1+X/6+3X^2/40+5X^3/112+\cdots$ gives constant $c$, quadratic coefficient $5681/180000>0.031$ and cubic coefficient $97231/7560000>0.010$. For $P<X$ the linear term drops out of the divided left side of (17), and a monomial of degree $n\ge2$ contributes
$-XP\sum_{j=0}^{n-2}X^{n-2-j}P^j\le-(n-1)P^n$.
This proves (17) in the interior, and continuity gives all endpoints and ties. $\square$

**Lemma 9 (two coordinates).** Suppose $x,y>0$, $x^2+y^2<1$, $v,w\ge0$, $v^2+w^2\le1$. With the source $(v,w)$ fixed put
$$
 Q_0=\tfrac12[J(xv+yw)+J(xv-yw)],\quad
 R_x=\partial_x Q_0/\arcsin x,\qquad R_y=\partial_y Q_0/\arcsin y .
$$
Then
$$
 Q_0+(c-J(x))R_x+(c-J(y))R_y\ge c-\delta(1-v^2-w^2).            \tag{18}
$$

*Proof.* By continuity in the source take $v,w>0$ and $v^2+w^2<1$. In this calculation put $X=x^2,Y=y^2,V_1=v^2,V_2=w^2,D_0=1-V_1-V_2$. Define
$$
 \lambda_1=\tfrac12[\arcsin(xv+yw)+\arcsin(xv-yw)],\qquad
 \lambda_2=\tfrac12[\arcsin(xv+yw)-\arcsin(xv-yw)] .
$$
Both are positive and $\lambda_1+\lambda_2<\alpha$. Write $\rho=\cos\lambda_1,\ \sigma=\cos\lambda_2,\ P=1-\rho^2,\ Q_1=1-\sigma^2$, exchanging coordinates so $\rho\le\sigma$. Thus $P+Q_1\le1$. Addition formulas give $xv=\sigma\sin\lambda_1$, $yw=\rho\sin\lambda_2$, and
$$
 XV_1=P\sigma^2,\quad YV_2=Q_1\rho^2,\qquad
 P\le V_1\le\sigma^2,\quad Q_1\le V_2\le\rho^2 .               \tag{19}
$$
Indeed $XV_1/V_1+YV_2/(1-V_1)\le1$ gives $(V_1-P)(V_1-\sigma^2)\le0$ on clearing denominators. Interchanging coordinates gives the other bound. Set $r_1=V_1/\sigma^2=P/X$, $r_2=V_2/\rho^2=Q_1/Y$, both at most one.

We have $1+Q_0=\rho\sigma+xv\lambda_1+yw\lambda_2$, $\partial_x Q_0=v\lambda_1$, $\partial_y Q_0=w\lambda_2$. Using $x\arcsin x+c-J(x)=1+c-\sqrt{1-X}$ and $v\lambda_1/x=\sigma r_1\mathcal U(P)$, and the corresponding $y$ identities, the left side of (18) plus one equals
$$
 \rho\sigma+\sigma r_1\mathcal U(P)g(X)+\rho r_2\mathcal U(Q_1)g(Y).
$$
Replacing $r_1g(X),r_2g(Y)$ by $g(P),g(Q_1)$ gives $(1+c)(\rho+\sigma)-\rho\sigma$. By (17) the replacement value exceeds the original by at most
$$
 h_1 d_1(P)R_1+h_2 d_1(Q_1)R_2,\quad
 h_1=\sigma^2-V_1,\quad h_2=\rho^2-V_2,\quad
 R_1=\mathcal U(P)/\sigma,\quad R_2=\mathcal U(Q_1)/\rho .
$$
Indeed $g(P)-r_1g(X)\le(1-r_1)d_1(P)$, and likewise for the second term. Since $t\cot t$ decreases on $(0,\alpha)$ by $\sin t\cos t<t$, $R_1/R_2=\lambda_1\cot\lambda_1/(\lambda_2\cot\lambda_2)\le1$. Both $R_i\ge1$. Write $m_0=\rho^2+\sigma^2-1$. By (19), $0\le h_i\le m_0$ and $h_1+h_2=m_0+D_0$, so $0\le D_0\le m_0$. As $d_1$ is positive decreasing and $P\ge Q_1$, assigning $m_0$ to the second coefficient and $D_0$ to the first bounds the difference above by
$$
 m_0(c R_2-0.031 Q_1^2)+D_0 d_1(P)R_1 .                       \tag{20}
$$

For $0\le u\le1$ the continuous function $\arccos u/\sqrt{1-u^2}$ with endpoint value one is convex. Indeed it equals
$$
 \int_0^\infty\frac{dt}{u+\cosh t}
 =2\int_0^1\frac{dz}{1+u+(1-u)z^2}
$$
by $z=\tanh(t/2)$ and integration of the rational function. At $0,0.7,1$ upper bounds are $1.571,1.12,1$. For the middle one the alternating cosine sum through degree eight at $0.796$ is less than $0.7$, and $0.796<1.12\sqrt{0.51}$. Thus the chords and $\sigma\ge1/\sqrt2$ give
$$
 \rho R_2\le1+0.4(1-\sigma),\qquad
 \sigma R_1\le L_0(\rho),\qquad
 L_0(u)=\begin{cases}1.571-0.64u&u<0.7,\\1.4-0.4u&u\ge0.7.\end{cases}
$$
The first line of $L_0$ gives $1.123$ at the junction when extended from below.

The replacement value minus $1+c$ is $c(\rho+\sigma-1)-(1-\rho)(1-\sigma)$. Subtract (20), add $\delta D_0$ and multiply by $\rho$. Using $\rho(\rho+\sigma-1)-m_0=(1-\sigma)(1+\sigma-\rho)$, the resulting lower bound for $\rho$ times the surplus in (18) is
$$
 (1-\sigma)Z+0.031\rho m_0Q_1^2
 -\rho D_0[d_1(P)L_0(\rho)/\sigma-\delta],\qquad
 Z=c(1+\sigma-\rho-0.4m_0)-\rho(1-\rho).
$$
Taking the worse endpoint of $0\le D_0\le m_0$, it suffices to prove
$$
 Z>0,\qquad (1-\sigma)Z\ge
 \rho m_0[d_1(P)L_0(\rho)/\sigma-\delta-0.031Q_1^2]_+.          \tag{21}
$$

### Integer bounds for (21)

Cover $0\le\rho\le\sigma\le1$ by closed squares of side $1/N$, $N=1000$, with lower corner $(i/N,j/N)$, $0\le i\le j<N$. Denote lower and upper endpoints by subscripts $-,+$. Skip a square only if $m_+=\rho_+^2+\sigma_+^2-1<0$. Every retained square has $\sigma_->0$. On it use the lower bound $z$ for $Z$ and upper bound $e$ for the expression inside the positive part,
$$
 z=c(1+\sigma_- -\rho_+-0.4m_+)-\rho_+(1-\rho_-),\quad
 e=d_1(1-\rho_+^2)L_0(\rho_-)/\sigma_- -\delta-0.031(1-\sigma_+^2)^2 .
$$
These follow by monotonicity of the separate factors, including the downward jump in $L_0$. For $z>0$ and $e\le0$ the second inequality of (21) follows even at $\sigma=1$. For $e>0$ bound its margin below by $(1-\sigma_+)z-\rho_+m_+e$.

Write $I=i+1$, $J_0=j+1$, $p=N^2-I^2$, $q=N^2-J_0^2$. Form
$$
\begin{aligned}
 M_0&=I^2+J_0^2-N^2,\qquad
 R_0=\begin{cases}1571N-640i&i<700,\\1400N-400i&i\ge700,\end{cases}\\
 Z_0&=214[5N(N+j-I)-2M_0]-5NI(N-i),\\
 E_0&=(214N^6-31p^2N^2-20p^3)R_0-(268N^4+31q^2)N^3j,\\
 W_0&=(N-J_0)Z_0N^7j-5IM_0E_0 .
\end{aligned}                                                    \tag{22}
$$
Here $M_0=N^2m_+$, $R_0=N^2 L_0(\rho_-)$, $Z_0=5N^3z$, $E_0=N^8je$. The lower margin is $W_0/(5N^{11}j)$. Enumerating the indicated pairs, keeping $M_0\ge0$ and comparing fractions by cross multiplication, gives

| Quantity | Exact value | Lower corner indices at minimum |
|---|---:|:---:|
| Retained squares | 107956 | |
| Retained with $M_0=0$ | 3 | |
| Retained with $E_0>0$ | 22654 | |
| Minimum $z$ | $30233636/(5N^3)$ | $(706,707)$ |
| Minimum lower margin for $E_0>0$ | $3359255030424637273469905571200000/(5N^{11}\cdot740)$ | $(740,740)$ |

Both minima are positive. This proves (21) and hence (18). $\square$

## 5. Projection and time estimates

For two teachers, let $\nu$ be a positive finite measure on the closed unit disk, invariant under both coordinate reflections. Its mass is $S$. Define
$$
\begin{aligned}
 \Omega(\nu)&=\int(1-|v|^2)\,d\nu(v),\\
 h_\nu(x)&=S-A+\int J(x\cdot v)\,d\nu(v)-\sum_{i=1}^2 a_i J(x_i),\\
 2E_\nu&=\int h_\nu\,d\nu-\sum_{i=1}^2 a_i h_\nu(e_i),\\
 \mathcal D_\nu&=\int[4h_\nu^2+|\nabla h_\nu|^2-(x\cdot\nabla h_\nu)^2]\,d\nu(x).
\end{aligned}                                                    \tag{23}
$$
Here $e_i$ in the disk denotes the corresponding coordinate vector. Use the ambient gradient given by $J'=\arcsin$, extended continuously to the boundary. Call $\nu$ stationary if $h_\nu=0$ on its support, with gradient zero at interior support points and tangential derivative zero at boundary support points. This is equivalent to $\mathcal D_\nu=0$ by nonnegativity and continuity of the integrand and strict positivity of $I-xx^T$ in the interior.

**Lemma 10 (stationary mass).** Every stationary disk measure satisfies
$$
 (1+c)(S-A)\le\delta \Omega(\nu).                                    \tag{24}
$$
If $\Omega(\nu)=0$ and $E_\nu>0$, then $S<A$.

*Proof.* If $\Omega(\nu)=0$, the support lies on the circle and Lemma 6 applies, with equality of the two energies by (8). At a fit $S=A$ by the mean. Now suppose $\Omega(\nu)>0$. This gives an interior support point $(x,y)$ with $x,y\ge0$ by symmetry. At the origin $h_\nu=0$ gives $S=A$. On the open first axis,
$$
 a_1=\int v_1\arcsin(xv_1)/\arcsin x\,d\nu,\qquad
 S-A=\int J(x|v_1|)\left(\frac{D(x|v_1|)}{D(x)}-1\right)\,d\nu\le0
$$
by the value equation and Lemma 5's increasing $D$, taking the integrand zero at $v_1=0$. Exchanging coordinates covers the second axis. For $x,y>0$, averaging the student term over signs gives $Q_0$ of Lemma 9 with $v,w$ the absolute source coordinates. The gradient equations give $\int R_x\,d\nu=a_1$, $\int R_y\,d\nu=a_2$. Thus the integral of the left side of (18) is $A-S+cA$ by the value equation. The right side integrates to $cS-\delta \Omega(\nu)$, proving (24). $\square$

For the rest of this section take $k=2$, $d\to\infty$ and weights in $[1/\kappa,\kappa]$. Write $n_\perp=d-2$, $u_o$ for the orthogonal complement component and $\nu_t$ for the projection of $M(t)$ onto the teacher plane. For every unit vector $w$ in the complement,
$$
 \int (v\cdot w)^2\,dM(v)=\Omega(\nu_t)/n_\perp\le S/n_\perp          \tag{25}
$$
by invariance and trace. In particular its absolute first moment is at most $S/\sqrt{n_\perp}$.

**Lemma 11 (direction ratios).** For a moving label with both teacher coordinates and its complementary projection nonzero, set $y=|u_o|$, $m_i=|u_i|$, $p_i=m_i/y$. For each teacher $j$,
$$
 (\log p_j)'\le F_j+C_0 m_j^2+C_0 S/\sqrt{n_\perp}.             \tag{26}
$$
For $i\ne j$ and $m_j\le d^{-2}$ put $v_*=\log p_i$, $\chi(v)=e^v/\sqrt{1+e^{2v}}$, $f_1(v)=\int_0^v U(\chi(w))^{-1}\,dw$. Then
$$
\begin{aligned}
 (f_1(v_*))'&\ge F_i-C_0(1+S)d^{-1/4},\\
 -2h(u)&\ge\Lambda+2J(\chi(v_*))F_i-C_0(1+S)d^{-1/4}.
\end{aligned}                                                    \tag{27}
$$

*Proof.* The time dependent angular field is Lipschitz on finite intervals. Reflections preserve coordinate hyperplanes and the subspace $u_o=0$, so uniqueness backwards prevents contact from outside. By signs we can use positive teacher coordinates. Write $w=u_o/y$ and $Q_i^{\rm der},Q_w^{\rm der}$ for the ambient derivatives of $Q$ along $e_i,w$. The radial projection term cancels from the angular log ratio, giving
$$
 (\log p_i)'=a_i U(m_i)-Q_i^{\rm der}/m_i+Q_w^{\rm der}/y .     \tag{28}
$$
In a reflected coordinate with test value $x>0$ and absolute source coordinate $z$, let $\tau$ be the dot product of the other components. The paired quotient integrates
$$
 \frac{z}{2x}\,[\arcsin(\tau+xz)-\arcsin(\tau-xz)].
$$
This lies between $z^2$ and $\alpha z$. The first bound uses $(\arcsin)'\ge1$ and the second uses the spherical distance between the test and its reflection, $2\arcsin x$, to bound the difference. Apply this also to reflection in $w^\perp$ and use (25). Thus $Q_i^{\rm der}/m_i\ge B_i$ and $0\le Q_w^{\rm der}/y\le\alpha S/\sqrt{n_\perp}$. Since $0\le U(x)-1\le\beta x^2$ by PROOF.md (1), this gives (26).

For $x=m_i$ omit the other products from $u\cdot v$. The resulting student quotient is $\int v_i^2 U(xv_i)\,dM\le B_i U(x)$ by the positive series of $U$. The omitted part has magnitude at most $d^{-2}+|w\cdot v|$. For $x\ge1/4$ restoration costs at most $C_0 S d^{-1/4}$, by (25), concavity of the square root and the uniform Hölder estimate of exponent $1/2$ for arcsine obtained by integrating $(1-q^2)^{-1/2}$ at the endpoints. For $x<1/4$ and $|w\cdot v|\le1/2$ use the paired formula. Its change from $\tau=0$ is bounded by $C_0|\tau|$ by writing the difference as an integral over $[-xz,xz]$ and using bounded second derivative of arcsine on $[-0.8,0.8]$ for large $d$. The exceptional mass is at most $4S/n_\perp$, and both quotients are bounded there by the reflection estimate. Consequently
$$
 Q_i^{\rm der}/m_i\le B_i U(x)+C_0 S d^{-1/4}.
$$
Now $\chi(v_*)=x/\sqrt{1-m_j^2}$ differs from $x$ by $O(d^{-4})$. The corresponding $U$ values differ by $O(d^{-2})$ by the series near zero and the arcsine estimate away from zero. Divide (28) by $U(\chi(v_*))\ge1$ to get the first bound of (27). For the second, $J(xv_i)\le v_i^2J(x)$ by the positive series. Restoring the omitted products costs $O(S(d^{-2}+n_\perp^{-1/2}))$ by Lipschitz continuity of $J$. Keep the teacher term at $i$, discard the other nonnegative contribution to $-2h$ and replace $x$ by $\chi(v_*)$. This proves (27). $\square$

**Lemma 12 (integrals from time zero).** Along any sequence of horizons $t_f$ with $t_f/H_0\to\infty$ put
$$
 L(t)=\int_0^t \Lambda,\qquad P_i(t)=\int_0^t F_i,\qquad
 C_{ji}(t)=\max_{0\le s\le t}\{P_j(s)-(P_i(s))_+\}.
$$
For $i\ne j$ uniformly on $0\le t\le t_f$,
$$
 2L(t)+4\beta P_i(t)\le C_{ji}(t)+o(t_f).                       \tag{29}
$$

*Proof.* By (13), while $m_j\le d^{-2}$ each integrated error in (26), (27) is at most $J_*=C_0(H_0+t_f)d^{-1/4}=o(t_f)$ with sufficiently large fixed $C_0$. Fix an end time $t\le t_f$. Select initial labels with positive $u_i$ and
$$
 d^{-1/2}\le p_i(0)\le2d^{-1/2},\qquad
 0<p_j(0)\le d^{-6}\exp(-C_{ji}(t)-3J_*).
$$
Their probability is at least $\exp(-C_{ji}(t)-3J_*-O(\log d))$. Indeed normalize a standard Gaussian vector, restricting its complement length to $[0.99,1.01]\sqrt d$, its $i$th normal to $[1.2,1.5]$ and the absolute $j$th normal to the interval from zero to half the indicated upper bound on $p_j(0)$, excluding zero. The first event has probability tending to one by the mean and variance of the squared length, the second has fixed positive probability, and the density on the last interval is bounded below. These restrictions are independent and imply the ratios for large $d$, since $C_{ji}\ge0$. Selection for a particular $t$ leaves the full field unchanged.

Up to first contact with $m_j=d^{-2}$ or time $t$, use $(v_*)_+\ge(f_1(v_*))_+$ and $f_1(v_*(0))\ge-\log d$ since $0<f_1'\le1$. As $y\le\min(1,1/p_i)$, at each such time $s$,
$$
 \log m_j(s)\le\log p_j(s)-(v_*(s))_+
 \le\log p_j(0)+P_j(s)-(P_i(s))_++\log d+2J_* .
$$
The upper bound is at most $-5\log d-J_*$, excluding contact.

Define $W(0)=0$, $W'(v)=2(\beta-J(\chi(v)))f_1'(v)$. This primitive is increasing with bounded derivative and bounded above since $1-\chi(v)=O(e^{-2v})$ at positive infinity and $J$ is Lipschitz. Multiplying the first inequality of (27) by $2(\beta-J(\chi(v_*)))$ gives
$$
 2J(\chi(v_*))F_i\ge2\beta F_i-(W(v_*))'-C_0(1+S)d^{-1/4}.
$$
As $W(v_*(0))\ge-O(\log d)$, the radial equation and the second inequality of (27) yield
$$
 \log(r(t)/S_0)\ge2L(t)+4\beta P_i(t)-O(\log d+J_*).
$$
Integrate the exponential lower bound over the selected labels. Comparing with $S(t)$ and using $|\log(S(t)/S_0)|=O(H_0)$ proves (29) with error $O(H_0+J_*)$ independent of $t$. No inverse polynomial lower bound on this probability is required. Lemma 15 estimates the output of the full continuum without requiring a draw in the selected set. $\square$

**Proposition 13 (entry for two teachers).** Bound (5) holds.

*Proof.* If the uniform bound fails, choose a sequence $d\to\infty$ on which the first entry time divided by $H_0$ tends to infinity, allowing infinite times. Choose finite $t_f$ strictly before entry with $t_f/H_0\to\infty$, and pass to converging weights. Use their positive limits in (23) for the limit argument.

After time one the projected measures lie in a fixed weakly compact metrizable space of reflection invariant measures by (13). At a full test direction with projection $x$, dropping the complementary product from $Q$ costs $O(S/\sqrt{n_\perp})$ by (25). In the ambient gradient the cost in vector norm is $O(S n_\perp^{-1/4})$ by the arcsine estimate, since each source vector has length one. After the omission the complementary gradient vanishes by reflection. The squared norm of the tangent projection of $(\nabla h_\nu(x),0)$ is $|\nabla h_\nu(x)|^2-(x\cdot\nabla h_\nu(x))^2$. Thus, including the vanishing change in teacher coefficients,
$$
 E(t)=E_{\nu_t}+o(1),\qquad \mathcal D(t)=\mathcal D_{\nu_t}+o(1)    \tag{30}
$$
uniformly for $t\ge1$. Both disk functionals are continuous since weak convergence gives uniform convergence of the fields and first derivatives by joint continuity on compact sets.

Consider the probability laws of $\nu_t$ for time uniform on $[1,t_f]$. Pass to any weak limit of these laws. The energy at one is bounded by (13) and (3), so $\int_1^{t_f}\mathcal D\le E(1)=O(1)$. By (30) the limiting law is supported on stationary measures with $E_\nu\ge\eta$, using also the vanishing mean of $(\eta-E_\nu)_+$. Lemma 10 gives zero mean there for $[(1+c)(S-A)-\delta \Omega(\nu)]_+$. Thus its time integral is $o(t_f)$, also with the varying weights by uniform convergence. Nonnegativity bounds every shorter integral by the same $o(t_f)$ error, which need not be $o(t)$ on a shorter interval ending at $t$. The first unit contributes $O(H_0)$ by (13).

Write $\Omega(t)=\Omega(\nu_t)$. From $F_1+F_2=A-S+\Omega(t)$ we obtain
$$
 \int_0^t \Omega(s)\,ds=P_1(t)+P_2(t)-L(t)/2,\qquad
 L(t)\ge-\lambda(P_1(t)+P_2(t))-o(t_f),\quad
 \lambda=\frac{2\delta}{1+c-\delta}.                            \tag{31}
$$
Indeed integration of (24) with the preceding error gives $-(1+c)L/2\le\delta\int \Omega+o(t_f)$. Here $\lambda=268/473<\beta$ and $4\beta-2\lambda>1$ by $\pi>3.14$.

Set $D_*=\max(C_{12}(t_f),C_{21}(t_f))$. If positive, choose indices and an attainment time with $P_i-(P_j)_+=D_*$. Then $P_i\ge D_*$ and $P_j\le P_i-D_*$. Applying (29) for $i$ at that time, with $C_{ji}\le D_*$, and then (31), gives
$$
 D_*+o(t_f)\ge(4\beta-4\lambda)P_i+2\lambda D_*
 \ge(4\beta-2\lambda)D_* .
$$
It follows that $D_*=o(t_f)$. At $t_f$ put $P_\Sigma=P_1+P_2$. Summing (29) and using (31) gives $(4\beta-4\lambda)P_\Sigma\le o(t_f)$. Nonnegativity of $\int \Omega$ and (31) give $(1+\lambda/2)P_\Sigma\ge-o(t_f)$. Hence $P_\Sigma=o(t_f)$, then $L(t_f)=o(t_f)$ by the same two bounds and $\int_0^{t_f}\Omega=o(t_f)$.

Removing the first unit again costs $O(H_0)$. Thus the limiting law is supported on $\Omega(\nu)=0$ and has mean $A-S$ zero. But every measure in its support has $E_\nu\ge\eta$ and therefore $A-S>0$ by Lemma 10. This contradiction proves (5). $\square$

## 6. From continuum entry to finite training

In the rest of the proof $k\le2$ and $a_i\in[1/\kappa,\kappa]$ for teacher indices. Write $Z$ for the array of finite rows, $\|Z\|$ for its Frobenius norm and $S_Z=\|Z\|^2$. All parameter and product space norms below are the corresponding Hilbert norms.

**Lemma 14 (finite loss threshold).** There exist $\epsilon_*,\gamma>0$ depending only on $\kappa$ such that in either model
$$
 \|\nabla\mathcal L\|\ge\gamma\mathcal L^{3/4}
 \quad\text{for }\mathcal L\le\epsilon_* .                       \tag{32}
$$
The exact finite population flow is unique and global. From any physical time $s_0$ in this sublevel the parameters converge to a fit and
$$
 \mathcal L(s)\le
 [\mathcal L(s_0)^{-1/2}+\gamma^2(s-s_0)/2]^{-2}
 \quad(s\ge s_0),                                               \tag{33}
$$
with value zero for zero starting loss.

*Proof.* Write $G=\sum_l |z_l||z_l^TX|$, $g=G-\sum_i a_i|e_i^TX|$, $\delta_g=\|g\|_2$ and $L_{\rm abs}=\delta_g^2/2$. By [PROOF_THRESHOLD_WEIGHTS.md](../relu-local-rate/PROOF_THRESHOLD_WEIGHTS.md) (1), for sufficiently small positive $\delta_g$ there is a row variation $\Delta$ with $\|g-DG[\Delta]\|_2\le0.8\delta_g$ and $\|\Delta\|^2\le C_0\sqrt k\,\delta_g$. Pairing with $g$ gives
$\|\nabla L_{\rm abs}\|\|\Delta\|\ge0.2\delta_g^2$, proving (32) for absolute values since $k\le2$. At zero the bound is automatic.

In ReLU put $\zeta=b-b_0+\tfrac12\sum_l|z_l|z_l$. We have $\mathcal L=L_{\rm abs}/4+|\zeta|^2/2$, $\nabla_b\mathcal L=\zeta$, and the odd row gradient norm is at most $\sqrt{S_Z}|\zeta|$ by the derivative in Lemma 4. In either model the mean residual is $\ell\mu(S_Z-A)$, giving
$$
 S_Z+|b-b_0|\le C_0(A+\sqrt{\mathcal L})                         \tag{34}
$$
by $|b-b_0|\le|\zeta|+S_Z/2$ when present. For sufficiently small $\epsilon_*$, $\delta_g\le\sqrt{8\epsilon_*}$ lies in the preceding range and $|\zeta|\le1$. Then
$\|\nabla L_{\rm abs}\|/4\le(1+\sqrt{S_Z})\|\nabla\mathcal L\|$
and $\mathcal L^{3/4}\le L_{\rm abs}^{3/4}+|\zeta|$, giving (32).

Local Lipschitz continuity follows as in Lemma 4. Loss decreases by $\dot{\mathcal L}=-\|\nabla\mathcal L\|^2$, so (34) gives global continuation. On the positive part of the sublevel,
$$
 \frac{d}{ds}\mathcal L^{-1/2}\ge\gamma^2/2,\qquad
 -\frac{d}{ds}\mathcal L^{1/4}\ge(\gamma/4)\|\dot\Theta\|.
$$
Integration gives (33) and finite remaining path length. At zero the gradient vanishes. Completeness and continuity give convergence to a fit. $\square$

**Lemma 15 (comparison at a deterministic time).** At fixed $d,S_0$ and each fixed finite time, exact population losses at the specified Gaussian starts converge in probability to the continuum loss as $m\to\infty$. In the range of Theorem 1, for a deterministic normalized time $t_0\le C_1\log(2d)$ with fixed $C_1$, there exist powers $P,H_1$ depending only on $B,\kappa,C_1$ such that for $m=\lceil d^P\rceil$ and $H\ge H_1$ the physical loss at $s=t_0/(\ell^2\mu^2)$ differs from the continuum loss by $o(1)$ on an event of probability $1-o(1)$, uniformly for all trajectories (4) up to that time and both models.

*Proof.* Let $\mathcal A(\Theta)$ be the student map with first component $F$ and second component $(\sum_l|z_l|z_l+2(b-b_0))/\mu$ when present. Its target is $(F_*,0)$. Write $\overline{\mathcal A}$ for the continuum output in this convention, $\mathcal R$ for its residual, and $S$ for continuum mass. Compare with the finite parameters $\Upsilon$ having the actual initial values and solving
$$
 \Upsilon'=-D\mathcal A(\Upsilon)^*\mathcal R(t).
$$
The coefficient stays at $b_0$. Write $\omega_l=y_l/|y_l|$ and $U_l=m|y_l|^2/S_0$. These are independent directions and mass factors, with $\omega_l$ uniform and $U_l$ distributed as $\chi_d^2/d$, of mean one and second moment at most three. By homogeneity of the fixed residual field each reference row in absolute values follows direction $u(t,\omega_l)$ with mass $r(t,\omega_l)U_l/m$. Each ReLU pair follows opposite directions with half this mass each. Thus the independent contributions, counted by draws, have mean summing to $\overline{\mathcal A}$ and zero odd part.

Put $I_0=\int_0^{t_0}(1+A+S)\,dt$ and $N(t)=\|\mathcal A(\Upsilon(t))-\overline{\mathcal A}(t)\|$. Equation (8) gives $r\le S_0\exp(C_0 I_0)$. Each draw contributes norm at most $C_0 r U_l/m$. Summing variances and integrating gives
$$
 \mathbb E\left[N(t_0)^2+\int_0^{t_0}N^2\,dt\right]
 \le C_0(1+t_0) S_0^2 e^{C_0 I_0}/m .                           \tag{35}
$$
The event $\sum_l U_l/m\le2$ has failure probability at most $2/m$ by the variance bound. On this event $S_Z(0)\le2S_0$ and $\mathcal L(0)\le C_0(S_0+A)^2$ by (10).

For (4) the physical loss satisfies
$$
 \dot{\mathcal L}\le-\tfrac12\|\nabla\mathcal L\|^2
                 +\tfrac12d^{-2H}(S_Z+1).                       \tag{36}
$$
On any interval up to $d^T$ with $2H>T+5$, (34) bounds $S_Z+|b-b_0|$ by $O_{B,\kappa}(d)$ up to first contact with $\mathcal L(0)+1$. The possible increase $O_{B,\kappa}(d^{T+1-2H})$ excludes contact, so this bound holds throughout. For the logarithmic comparison alone take a physical horizon at most $d$ for large $d$ and $H\ge4$. For fixed data and exact flow use (34) directly. Write $M_1$ for a bound on $\|Z\|$, fixed in the latter case and $C_0\sqrt d$ in the polynomial case.

Set $\Delta=\Theta-\Upsilon$ and $D_1=\|\Delta\|$, including the linear coefficient. For the fixed residual field $-D\mathcal A(\cdot)^*\mathcal R$ the Lipschitz constant is at most $C_0(S+A)$ by the test row formula in Lemma 4, uniformly over all rows by summing squares. The odd residual is zero. PROOF.md (16) gives the target-independent bounds
$$
 \|\mathcal A(\Theta)-\mathcal A(\Upsilon)-D\mathcal A(\Theta)\Delta\|
 \le C_0(\|Z\|^{1/2}D_1^{3/2}+D_1^2),\qquad
 \|D\mathcal A(\Theta)\|\le C_0(1+\|Z\|).                         \tag{37}
$$
Subtract the two equations. Besides the fixed field difference and the error, the pairing in $(D_1^2)'/2$ is
$-\langle D\mathcal A(\Theta)\Delta,\mathcal A(\Theta)-\overline{\mathcal A}\rangle$.
For vectors $a,b$ we have $-2\langle a,b\rangle=\|a-b\|^2-\|a\|^2-\|b\|^2$. Here the two vectors differ by at most $N$ plus the remainder in (37). Completing the negative square bounds this term by $C_0(N^2+M_1D_1^3+D_1^4)$. The error in normalized time has norm at most $C_0d^{-H}(1+M_1)$. Up to $D_1=1/(1+M_1)$ the last two powers are bounded by $2D_1^2$. Using the squared norm bound on the error and integrating the resulting linear inequality from $D_1(0)=0$ yields on every stopped interval
$$
 \sup D_1^2\le C_0e^{C_0 I_0}
 \left(\int_0^{t_0}N^2\,dt+t_0(1+M_1)^2d^{-2H}\right).          \tag{38}
$$
Omit the error term for exact flow. The negative square uses both output components, so no pairing is required along the trajectory being compared.

For fixed data (35) tends to zero, excluding the stop with probability tending to one by (38). By (37) integrated along the final segment the output error is at most $N(t_0)+C_0(1+M_1)D_1(t_0)$, hence tends to zero in probability. For logarithmic times $I_0=O_{B,\kappa,C_1}(\log(2d))$ by (13). By (35) and Markov's inequality, outside probability at most $1/d$ the left side inside its expectation is at most $d^{p_1}/m$ for some fixed $p_1$. Thus (38) and $N(t_0)^2$ are bounded by $d^{p_2}(m^{-1}+d^{-2H})$ for a fixed $p_2\ge p_1$ independent of $P,H$. Choose $P>p_2+10$, then $H_1\ge4$ with $2H_1>p_2+10$. This excludes the stop and gives output error $o(d^{-3})$. The continuum residual norm is $O(d)$ by (12), proving the loss assertion. Intersect the two events for the models. The estimates use the same reference for all errors. $\square$

**Corollary 16 (continuum convergence and exact finite training).** Theorem 2 and parts 1 and 2 of Theorem 1 hold.

*Proof.* If the continuum reaches physical loss strictly below $\epsilon_*$, apply Lemma 15 for fixed data at entry and any fixed later time. The two convergences in probability hold jointly. Finite loss at entry lies below $\epsilon_*$ with probability tending to one, so (33) passes to the two deterministic limits by continuity, including at zero. This proves convergence of continuum loss.

Put $\eta_*=\epsilon_*/8$. For two teachers take this tolerance in Proposition 13. This puts both physical losses below $\epsilon_*/4$ since $\ell^2\mu^2\le1$. The dimension cutoff is independent of $S_0$. To handle a ratio bound $K$, let $a_{\min}=\min_{i\le k}a_i$. Divide weights and mass by $a_{\min}$, rows by $\sqrt{a_{\min}}$ and energy by $a_{\min}^2$, and multiply normalized time by $a_{\min}$. Indeed the field in (8) divides by $a_{\min}$, giving the scaled equations. The corresponding ReLU linear start keeps the odd residual zero. The new weights lie in $[1,K]$, so use the preceding threshold in scaled units. This proves the large dimension part of Theorem 2, and Corollary 7 gives the plane. For one teacher use this same scaling and PROOF.md, Theorem I, for unit weight. Its logarithmic estimate applies with an enlarged fixed $B$ to $S_0/a_1$ for large $d$ in Theorem 1. In the scaled absolute value model use physical tolerance $\min(1/2,\mu^2\eta/\kappa^2)$, which ensures original $E\le\eta$ in both models. Clock conversion costs a bounded factor.

For the specified mass interval, (5) gives the logarithmic bound for each fixed $\eta$ in rank two. Use only $\eta_*$ to choose the deterministic first entry time $t_0$ for Lemma 15, with $C_1$ depending only on $B,\kappa$. Its width exponent therefore precedes every choice of $q$. On the event in that lemma both exact finite flows reach $\mathcal L\le\epsilon_*/2$. Lemma 14 gives parameter convergence, and (33) gives the stated two loss levels within bounded additional physical time for $k\le2$. $\square$

## 7. Perturbations and empirical training

**Lemma 17 (accuracy after entry).** With $P$ as in Corollary 16, the assertion of Theorem 1 for (4) holds.

*Proof.* Fix $q>0$ and choose $T>2+3q/2$. Choose $H\ge H_1$ with $2H>T+5$ and $H>2+3q/4$. On the event in Lemma 15 the loss is at most $\epsilon_*/2$ at physical time $t_0/(\ell^2\mu^2)$ in each model, where $t_0$ is the deterministic entry time in Corollary 16. Up to $d^T$ the mass and coefficient bound following (36) holds. For $a=d^{-q}/2$ and $a\le\mathcal L\le\epsilon_*$, (32) gives
$$
 \|\mathfrak e\|\le d^{-H}\sqrt{S_Z+1}\le\tfrac12\gamma a^{3/4}
 \le\tfrac12\|\nabla\mathcal L\|,\qquad
 \dot{\mathcal L}\le-\tfrac12\gamma^2 a^{3/2}                     \tag{39}
$$
almost everywhere for large $d$. From above $a$, integration excludes the upper endpoint and forces contact with $a$ within $O(a^{-3/2})$ additional time. From at or below $a$, any excursion above it would have a component starting at $a$ on which integration up to the upper endpoint or any earlier point contradicts increase. Thus the loss stays at most $a$ after reaching it. The physical comparison time is $O(\log d)$, so the whole last unit is covered. $\square$

**Lemma 18 (empirical velocities).** Both empirical inclusions admit global solutions and the smaller velocity sets are contained in the larger ones.

*Proof.* For fixed data the empirical loss is locally Lipschitz. The hyperplanes $z_l^T X_\nu=0$ from nonzero observations partition parameter space into finitely many cells. On each open full dimensional cell the ordinary gradient extends continuously to its closure since the whole row derivative vanishes at zero. At a differentiability point on a face each incident full dimensional cell gives the same gradient by testing directional derivatives in an open cone into the cell. Hence the smaller gradient set is the convex hull of these finitely many incident gradients and is upper semicontinuous by continuity on closed cells. The larger set is locally bounded with closed graph by compactness of the slope intervals, closed slope graphs and the derivative bound $2|z_l||X_\nu|$ at each observation. It is upper semicontinuous, compact valued and convex by affinity in the slopes. It contains every incident gradient and hence their convex hull. Zero observations contribute zero.

For either negative gradient set, on a closed ball around the initial point use a common speed bound and take Euler polygons with mesh tending to zero on a short interval that keeps them in the ball. A subsequence converges uniformly by equicontinuity. At a fixed time, upper semicontinuity places all velocities from a neighbourhood of the limiting point in the velocity set there enlarged by any given closed ball of positive radius about zero. For sufficiently short time intervals around that time and sufficiently fine polygons their starting points for those steps lie in the neighbourhood. Convexity places the corresponding difference quotients in the enlargement. Pass to the uniform limit, differentiate where possible and let the enlargement shrink to zero. This proves local existence.

Along an absolutely continuous solution each preactivation has derivative zero almost everywhere on its zero set. Indeed at differentiability points that are accumulation points of zeros this follows by difference quotients, and isolated zeros are countable. A zero row has zero output differential. The chain rule therefore gives the same derivative of $\mathcal L_n$ with every allowed gradient almost everywhere, in particular $\dot{\mathcal L}_n=-\|\dot\Theta\|^2$. The length up to time $s$ is at most $\sqrt{s\mathcal L_n(0)}$. A finite terminal time admits a limit and local continuation. $\square$

**Lemma 19 (uniform sampling).** For fixed $R,h_0>0$ there is $C_2$ depending only on $R,h_0,\kappa$ such that, with probability $1-o(1)$ over the inputs, for both models, every $n\ge\lceil d^{C_2}\rceil$, all parameters with $S_Z+|b-b_0|\le d^R$ and every $g_n\in\mathcal G_n(\Theta)$,
$$
 |(g_n-\nabla\mathcal L)_l|\le d^{-h_0}|z_l|,\qquad
 |(g_n-\nabla\mathcal L)_b|\le d^{-h_0}.                          \tag{40}
$$

*Proof.* For unit vectors $a,v,w$ let $F_a(X)$ be the absolute value, positive part or identity applied to $a\cdot X$. Let $s_v(X)$ be one, the sign or the positive argument indicator at $v\cdot X$, with arbitrary admissible slopes at zero separately at each observation. We first control empirical means of
$$
 F_a(X)(w\cdot X)s_v(X)                                         \tag{41}
$$
to accuracy $d^{-K_1}$ for fixed $K_1>0$, simultaneously for $n\ge n_0=\lceil d^{2K_1+16}\rceil$. At the population level a fixed choice at zero has no effect.

Truncate to $|X|\le d$. For $U_{\rm tail}=|X|^2{\bf1}_{|X|>d}$, the sum of its first two moments is at most $e^{-c_1d^2}$ for large $d$ and an absolute $c_1>0$, by $\mathbb E e^{|X|^2/4}=2^{d/2}$ and absorption of polynomial factors into $e^{|X|^2/8}$. For the centred independent sums of this envelope, bound the probability of crossing absolute level $2^j n_0 d^{-K_1-4}$ by time $2^{j+1}n_0$ by the terminal variance divided by the squared level. Indeed conditioning on the first crossing, the remaining increments have zero mean independently of the past. Summing for $j\ge0$ gives at most $4d^{2K_1+8}\mathbb E U_{\rm tail}^2/n_0=o(1)$. Thus all omitted empirical and population tails cost $O(d^{-K_1-4})$.

Use sphere nets of mesh $\xi=d^{-2K_1-12}$ and size at most $(1+2/\xi)^d$ by packing disjoint balls of radius $\xi/2$ around a maximal separated set. Fix one slope at zero on the nets. On the truncated ball replacement by net points changes (41) by at most
$$
 C_0\xi d^2+2d^2{\bf1}_{|v_{\rm net}\cdot X|\le d\xi}.
$$
Indeed a slope change needs the displayed band, of probability at most $C_0d\xi$ by the one-dimensional Gaussian density. This also covers all choices at a kink. For a variable $Y$ bounded by $d^2$ in absolute value, the logarithm of $\mathbb E\exp(\lambda(Y-\mathbb E Y))$ has value and derivative zero at zero. Its second derivative is the variance under the exponentially tilted probability, at most $d^4$. Thus the logarithm is at most $\lambda^2 d^4/2$. By independence and the exponential moment bound with $\lambda=\pm u/d^4$, the two-sided failure probability at tolerance $u$ for a mean of $n$ copies is at most $2\exp(-nu^2/(2d^4))$. Apply this to the truncated net products and the band indicators with $u=d^{-K_1-4}$. The union bound over the finitely many types, nets and all prefixes is at most
$$
 C_0(1+2/\xi)^{3d}\sum_{n\ge n_0}
 \exp(-c_1 n d^{-2K_1-12})=o(1)
$$
by the geometric sum and $n_0 d^{-2K_1-12}\ge d^4$, decreasing $c_1$ if necessary. Thus population and empirical replacement costs are $o(d^{-K_1})$, giving the asserted product accuracy.

For a nonzero row $z=|z|u$ the linear form obtained with the selected slope, evaluated on a unit vector $w$, is
$$
 |z|[(u\cdot w) F_u(X)+(w\cdot X)s_u(X)]                         \tag{42}
$$
with the matching feature and slope. For a fixed nonzero row this is the output derivative in direction $w$ almost surely under the population law. The first feature in brackets has the form $(u\cdot X)s_u(X)$ even at zero. The residual is a sum of features with absolute coefficient sum at most $S_Z+2A+|b-b_0|$ since $|b_0-b_*|\le A/2$. The coefficient derivative uses slope one. Expanding the products and taking the supremum over $w$ gives row error at most $2|z|(S_Z+2A+|b-b_0|)d^{-K_1}$ and coefficient error at most $(S_Z+2A+|b-b_0|)d^{-K_1}$. Zero rows have zero error. Take $K_1>h_0+R+4$ and $C_2=2K_1+16$. No union over parameters or widths is required. $\square$

**Lemma 20 (population velocities and interpolation).** On $S_Z+|b-b_0|\le d^4$, write $g_{\rm pop}=\nabla\mathcal L$. There is a polynomial bound $Q_2$ independent of width such that for two points in this region at distance $D_2$, denoting the second by tildes,
$$
\begin{aligned}
 |(g_{\rm pop})_l|&\le Q_2|z_l|,\qquad |(g_{\rm pop})_b|\le Q_2,\\
 |(g_{\rm pop}-\widetilde g_{\rm pop})_l|
 &\le Q_2(|z_l-\widetilde z_l|+|\widetilde z_l|D_2),\qquad
 |(g_{\rm pop}-\widetilde g_{\rm pop})_b|\le Q_2 D_2 .
\end{aligned}                                                    \tag{43}
$$
On the initialization event of Lemma 17 and the sampling event of Lemma 19 with $R=4,h_0=H+2$, for sufficiently large $C$ and every prefix $n\ge\lceil d^C\rceil$, all flows for either empirical inclusion and all linear interpolants of full batch descents with step $d^{-C}$ satisfy (4) up to physical time $d^T$.

*Proof.* The residual is bounded pointwise by $(S_Z+2A+|b-b_0|)|X|$. Its change is bounded by $C_0(1+d^2)D_2|X|$ by the row difference bound $(|z|+|\widetilde z|)|z-\widetilde z||X|$ and summation by the Cauchy-Schwarz inequality. For fixed rows, outside the null hyperplanes of the nonzero rows, the derivative in (42) is bounded by $2|z||X|$. Its change is at most
$$
 C_0|X|\left(|z-\widetilde z|+
 \min(|z|,|\widetilde z|){\bf1}_{\text{sign disagreement}}\right).
$$
Indeed the smaller length times the chord between unit directions is at most the row distance by the squared distance identity. Splitting the length, direction and slope differences in (42) gives the bound, with only the first term needed at a zero row. For nonzero rows the disagreement has probability angle divided by $\pi$ by rotational invariance, independent of $|X|$. The angle is at most $\pi/2$ times the chord. Integrating products with $\mathbb E|X|^2=d$ therefore gives (43), using the derivative difference against the first residual and the row derivative (42) at the second point against the residual difference. The linear coefficient uses simply $w\cdot X$.

Take $C\ge C_2$ from Lemma 19. Up to first exit from the region each empirical flow satisfies (4) by (40) and Lemma 18. The bound following (36) excludes exit by continuity, since the initial mass is at most $2Bd$ and the bound is $O_{B,\kappa}(d)$.

For descent let $h_{\rm step}=d^{-C}$. At any grid point in the region the total speed and the row speed divided by row length for nonzero rows are at most $d^{p_3}$ for a fixed $p_3$ by (40), (43) and $\sum_l |z_l|^2\le d^4$. Enlarge $p_3$ so $Q_2\le d^{p_3}$. A zero row has zero step. On a linear segment, displacement is at most $h_{\rm step}d^{p_3}$, with this same bound times starting length per row. Take $C>2p_3+H+4$. Row lengths then remain within a factor two of starting lengths. Up to first exit, (43) bounds the gradient change by $2h_{\rm step}d^{2p_3}$ times starting length per row and by $h_{\rm step}d^{2p_3}$ for the coefficient. Including the sampling error at the grid point gives (4), since
$$
 2d^{-H-2}+4h_{\rm step}d^{2p_3}\le d^{-H}
$$
for large $d$. Again (36) excludes exit. Interpolate through the first grid point at or beyond the horizon, using only the part up to the horizon. $\square$

**Conclusion of Theorem 1.** Choose $P$ by Corollary 16, then $T,H$ by Lemma 17 and $C$ by Lemmas 19 and 20. The intersection of the initialization and input events has probability $1-o(1)$ and is common to both models, all indicated prefixes and all choices of velocities. The estimates are uniform because the mass and weight bounds control every constant, the starting directions are uniform, and the linear target enters only through differences from $b_0$. Lemma 17 applies to each flow and interpolant. Finally
$$
 0\le d^T-d^{-C}\lfloor d^{C+T}\rfloor<d^{-C}\le1,
$$
so the stated grid point lies in the last unit. This proves the empirical assertion and completes the proof. $\square$
