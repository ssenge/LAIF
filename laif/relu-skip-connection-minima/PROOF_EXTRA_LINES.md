# Orthonormal teachers and wider students: rows on few coordinates

## Statements

Let $1\le k\le d$, $m\ge k$, $X\sim N(0,I_d)$, and
$$
 F(W)=\tfrac12\mathbb E\left(\sum_{i=1}^m|w_i^TX|-\sum_{j=1}^k|X_j|\right)^2 .
$$
By orthogonal invariance this covers any orthonormal teacher. Coordinates are taken along the teacher rows. Count distinct nonzero unoriented student lines and write $n$ for their number. Local minimality is meant in the full parameter space.

**Theorem 1 (one extra line).** For every $k$, there is no local minimum with $n=k+1$ in which each student line has at most two nonzero teacher coordinates. The pair of coordinates can vary from row to row.

**Theorem 2 (disjoint blocks).** Let $m\ge k$. If the teacher coordinates split into blocks of size one or two and each student line lies in the span of one block, every local minimum is an exact fit.

**Corollary (three dimensions).** For $k=3$ there is no local minimum with $n=4$ whose lines lie on the union of the three coordinate planes, and none with $n=4$ whose set of lines is invariant under all changes of coordinate signs.

## 1. Analytic reductions

By the zero-row, confinement, merging and rank results in [PROOF_ORTHONORMAL.md](PROOF_ORTHONORMAL.md), a positive-loss minimum with $m\ge k$ reduces to distinct positive-length rows spanning exactly the teacher space. If every line lies in a coordinate block or is perpendicular to it, the rows contained in the block span it, as one sees by projecting the full spanning set. It is stationary with positive semidefinite Hessian there. An exact fit uses only teacher lines by the derivative jumps across the corresponding perpendicular hyperplanes. We will work with the merged rows.

Write $w_i=r_i u_i$ with $\|u_i\|=1$, $G_{ij}=u_i^Tu_j$, $P=\pi/2$ and $s(c)=\sqrt{1-c^2}$. Put $\gamma=P-1$, $\alpha=\arcsin$, $\kappa(c)=s(c)+c\alpha(c)$, $\phi=\kappa-1$, $b(c)=\alpha(c)/c-1$ with $b(0)=0$, $R=\sum r_i$, $\delta=k-R$, $A_i=\sum_l\phi(u_{il})$. The kernel formulas give
$$
 \sum_j r_j\phi(G_{ij})=\delta+A_i,\qquad
 \sum_j r_j\alpha(G_{ij})u_{jl}=0\quad\text{if }u_{il}=0. \tag{1}
$$
We use $1/2\le A_i\le\gamma$, $t^2/2\le\phi(t)\le\gamma t^2$, and $\delta>-.071$. Indeed summing the radial equations with weights $r_i$ gives $R(k+\gamma)\ge R^2(1+1/(2k))$ by the trace inequality for $\sum r_i u_i u_i^T$. The scalar bounds follow from the positive series in [PROOF_MATCHED.md](PROOF_MATCHED.md).

An isolated coordinate block means that every line is contained in the block or perpendicular to it. Within a block only the radial equations feel the other blocks, through $\delta$. For an isolated single coordinate the length must be $1+\delta/\gamma$.

## 2. Planar blocks with arbitrary background

We give details because a constant contribution from the other coordinates changes the planar residual equation. Let an isolated block of two coordinates contain $N$ lines of total length $R_2$, spanning its plane.

### Two lines

We first show that for $N=2$, among stationary configurations as in Section 1, positive semidefiniteness of the Hessian leaves only the axes. Write
$$
 K(t)=\sin t+(P-t)\cos t\quad (0\le t\le\pi)
$$
extended with period $\pi$. The teacher attraction on $[0,P]$ is $K(t)+K(P-t)$ with derivative $-L(t)$, where
$$
 L(t)=(P-t)\sin t-t\cos t .
$$
On $[0,P/2]$, $L$ is concave, strictly positive inside and zero at both ends. In fact $L''=(t-2)\cos t+(t+2-P)\sin t\le0$, strictly inside. Its endpoint tangents give $L(t)\le\gamma t$ and $L(t)\le.31(P/2-t)$.

For acute line separation $d_0<P$, orient the shorter arc from the first line to the second in increasing angle. The attraction derivatives must be positive then negative, of magnitudes $r_2(P-d_0)\sin d_0$ and $r_1(P-d_0)\sin d_0$, by differentiating the mutual interaction. Thus the lines straddle a common teacher axis at distances $x,y\in(0,P/2)$ and $x+y=d_0$. This follows from the sign intervals of the derivative repeated with period $P$. Consequently
$$
 R_2(P-d_0)\sin d_0=L(x)+L(y)\le\min(\gamma d_0,.31(P-d_0)).
$$
But $R_2\ge .429/\gamma>.75$ by (1). The second bound forces $d_0<.43$, and the first now gives $R_2<.52$ using $\sin d_0\ge d_0(1-d_0^2/6)$. At right-angle separation the two attraction derivatives vanish, giving either the axes or the diagonals. At the diagonals a common planar rotation strictly increases attraction to second order by $L'(P/2)<0$, contradicting the Hessian test.

### More than two lines

**Planar lemma.** If $N>2$ and the rows are stationary, then $\delta\ne0$ and $R_2-2$ has the same strict sign as $\delta$.

Set $C=\delta+R_2-2$, the teacher length minus student length outside the plane. On the circle of length $\pi$ let
$$
 H(t)=K(t)+K(t-P)-\sum_i r_i K(t-t_i)+C,
$$
where the sum is planar. Stationarity gives $H=H'=0$ at the student knots $t_i$. The function is $C^2$. With $\mathcal L=(\partial_t^2+1)^2$, each open student gap satisfies
$$
 \mathcal LH=C+4\sum_{\text{interior teachers}}\delta_t,\qquad
 \int_0^\pi H=4\delta-(4-\pi)C. \tag{2}
$$
Here $\delta_t$ denotes a point mass. These follow from the jump 4 of $K'''$, the homogeneous equation between knots, and $\int_0^\pi K=4$. Teacher knots on gap boundaries do not enter the open-gap formula.

On a gap of length $l=2m<\pi$ use the tests
$$
 f_l(t)=\frac{l(l-t)\sin t-t\sin l\sin(l-t)}{l^2-\sin^2 l},\qquad
 w_l(t)=1-\frac{(1+m\cot m)\cos z+z\sin z}{\cos m+m/\sin m},\quad z=t-m .
$$
Direct differentiation gives $\mathcal L f_l=0$, $f_l(0)=f_l(l)=f_l'(l)=0$, $f_l'(0)=1$, and $\mathcal L w_l=1$ with $w_l=w_l'=0$ at both ends. Integration by parts, using the clamping of $H$, yields
$$
 H''(0)=C W_l+4\sum f_l(t),\quad H''(l)=C W_l+4\sum f_l(l-t),\quad
 \int_{\rm gap}H=C\int_0^l w_l+4\sum w_l(t), \tag{3}
$$
with local coordinates and sums over interior teachers. Here
$$
 W_l=\int_0^l f_l=w_l''(0)=\frac{m-\sin m\cos m}{m+\sin m\cos m}.
$$

We need the following bounds.
* $W_l$ strictly increases and $0<W_l\le l/\pi$. Indeed $\sin l/l$ strictly decreases and is at least $(\pi-l)/(\pi+l)$. For $l\le1$ use $1-l^2/6$, for $1\le l\le P$ use $2/\pi$, and for $P\le l<\pi$ use $\sin l\ge2(\pi-l)/\pi$.
* $f_l$ is positive inside and $f_l(t)>f_l(l-t)$ for $0<t<m$. Positivity follows by writing the numerator as $t(l-t)[l\,\mathrm{sinc}(t)-\sin l\,\mathrm{sinc}(l-t)]$ with $\mathrm{sinc}(t)=\sin t/t$. The difference has the sign of $(l-t)\sin t-t\sin(l-t)$.
* $0<w_l(t)\le w_l(m)\le 1-2/\pi$ inside. The maximum follows by differentiating in $z$ and using strict decrease of $z\cot z$. For the bound use
$$
 w_l(m)=\frac{(1-\cos m)(m-\sin m)}{m+\sin m\cos m}\le1-\sin m/m .
$$
* For $0<t\le m$,
$$
 w_l(t)\le .73 f_l(t). \tag{4}
$$
In fact $w_l/f_l$ is strictly increasing. If it took the same value $a$ at two interior points, $w_l-a f_l$ would have at least five zeros counting the endpoints with multiplicity (double at the right). Applying $\partial_t^2+1$ twice gives at least one zero by Rolle's theorem, contradicting $\mathcal L(w_l-a f_l)=1$. For this zero count use $D^2 y+y=((g^2(y/g)')')/g$ with $g=\cos(t-m)>0$ on the closed interval. The ratio tends to zero at the left endpoint, so injectivity implies increase. At the centre its value is $2\tan(m/2)(1-\sin m/m)\le2(1-2/\pi)<.73$.

There is at least one empty gap, meaning one with no interior teacher. Both teachers cannot be interior to the same gap. Otherwise all students lie strictly in a single quadrant between teachers. At the leftmost student the derivative of student interaction with respect to its angle is strictly positive, and at the rightmost strictly negative, since the total spread is less than $P$. The attraction cannot have those two derivative signs in that order within one quadrant. Thus each occupied gap has just one teacher.

If $C=0$, (3) and continuity of $H''$ prohibit neighbouring occupied and empty gaps. All gaps must be empty, and then $H$ vanishes by the clamped homogeneous equation (integrate against $H$ to get $\int(H''+H)^2=0$ on each gap). This contradicts the knot jumps since $N>2$.

For $C\ne0$, every occupied gap has an adjacent empty gap **at an endpoint within half its length of the teacher**. This is immediate unless the two occupied gaps are adjacent. In that case the remaining empty gaps form one chain, so their endpoint second derivatives are all equal by (3) and continuity. Let $x,y$ be the teacher distances from the common endpoint in the two occupied gaps. The difference between the common second derivative and the exterior value has the same sign in both gaps. By the comparison of $f_l$ with its reflection, $x,y$ must therefore both be below their respective half lengths, both equal, or both above. Since $x+y=P$ and the two lengths sum to less than $\pi$, both are above. This proves the assertion.

Orient each occupied gap from such an empty neighbour of length $c$, and denote its teacher coordinate by $t$. Then
$$
 4 f_l(t)=C(W_c-W_l),\qquad t\le l/2 .
$$
If $C<0$, (3) and (4) give
$$
 \pi C<\int H\le .73 |C|\sum_{\rm occupied}W_l\le .73 |C|<(4-\pi)|C| .
$$
The strict lower bound follows from $w_l<1$. If $C>0$ the same formulas give
$$
 0<\int H\le C(\pi-2)+.73 C\sum_{\rm occupied}W_c
 \le C(\pi-2+1.46)<\pi C ,
$$
allowing a repeated neighbour. By (2) these say $C<\delta<0$ or $0<\delta<C$, respectively. Since $R_2-2=C-\delta$, the lemma follows.

**Proof of Theorem 2.** Split any two-axis block consisting of just the teacher axes into singletons. By the two-line result all remaining planar blocks have more than two lines. If any exists then $\delta\ne0$, and every block's length minus its dimension has the strict sign of $\delta$, impossible since these differences sum to $-\delta$. With only singletons the length equations force $\delta=0$ and unit lengths. This proves Theorem 2.

## 3. The support graph for one extra line

Assume every row is supported on at most two coordinates. Form a simple graph on the teacher coordinates, joining two vertices if some line uses exactly those coordinates. Record its multiplicity as the number of such distinct lines. Axis rows count separately. Each connected component is an isolated block. By spanning, a component with $v$ vertices contains at least $v$ lines, hence at most $v+1$ when $n=k+1$.

If $ab$ has multiplicity one, $a$ and $b$ have the same closed neighbourhood. Indeed, for any other neighbour $c$ of $a$, test a row on $ac$ in coordinate $b$ in (1). The single $ab$ term is nonzero and the only possible cancellation is from $bc$. Interchange $a,b$ for the converse.

Partition a component into classes of equal closed neighbourhoods. Each class is a clique, and adjacent classes are joined completely with multiplicity at least two on each cross edge. If there are $h\ge2$ classes of sizes $s_i$, the cross edges alone give at least $2(v-1)$ lines. To see this take a spanning tree of the classes and sum $s_i s_j\ge1+(s_i-1)+(s_j-1)$ over its edges, obtaining at least $h-1+\sum_i(s_i-1)=v-1$ before doubling. Hence $v\le3$, and if $v=3$ there are no internal edges or axes and the component is a path with two lines on each edge.

With just one class the graph is complete, so $\binom v2\le v+1$ forces $v\le3$. We exclude a triangle as follows.

* With three lines, one per edge, the missing-coordinate equation for each row forces the other two contributions to have opposite signs. In particular the product of the three within-row coordinate sign products is negative. Sign coordinates and rows to write the lines cyclically as $a_i e_i-b_i e_{i+1}$ with $a_i,b_i>0$. This sign choice is consistent since the three required relative coordinate signs multiply to one. The missing-coordinate equations read
$$
 r_{i-1}a_{i-1}\alpha(b_{i-1}a_i)=r_{i+1}b_{i+1}\alpha(b_i a_{i+1}).
$$
Multiplying gives $\prod a_i=\prod b_i$, so the determinant vanishes, contradicting spanning.
* A fourth line on an axis is impossible by testing that axis in a neighbouring coordinate, which sees just one nonzero term. If the fourth line duplicates the support $ab$, each of the two $ab$ lines must balance the single $ac$ and $bc$ terms in coordinate $c$. The cancellation fixes the relative sign of its $a,b$ entries. The magnitude equation is $A\alpha(B x)=D\alpha(E\sqrt{1-x^2})$ for $x=|u_a|$ and fixed positive constants from the other two lines. Strict monotonicity permits only one $x$. This contradicts distinctness.

Thus the only component still to consider beyond Theorem 2 is a path on three vertices carrying exactly four lines.

## 4. Two pairs in overlapping planes

Call the central coordinate $e_0$ and the leaves $e_1,e_2$. Orient rows to have positive central coordinate. For any row on edge 2 with central magnitude $x$, the missing-coordinate equation in coordinate 1 is
$$
 A\alpha(a x)=B\alpha(b x),
$$
where $a,b$ are the central magnitudes on edge 1 and $A,B$ are the corresponding lengths times absolute leaf magnitudes. The two leaf signs must oppose. If $a\ne b$ the ratio is strictly monotone in $x>0$. Indeed the logarithmic derivative with respect to $\log x$ of $\alpha(a x)$ equals $\tan\theta/\theta$ with $\theta=\alpha(a x)$, strictly increasing in $\theta$. Hence either $a=b$ or the two central magnitudes on edge 2 agree.

In the latter case the missing-coordinate equation on edge 1 forces equal lengths on edge 2. The next step shows that **both** edges have equal magnitudes within each pair.

### Reflection of a two-line group

Suppose edge 2 is the equal pair and edge 1 is arbitrary. Let its two directions be at angles $x,-y$ from $e_0$, $0<x,y<P$, with lengths $r,s$. Put $a=\cos x$, $b=\cos y$. Let $z\in(0,1)$ be the common central magnitude of edge 2. Testing its missing coordinate gives
$$
 r\sin x\,\alpha(az)=s\sin y\,\alpha(bz). \tag{5}
$$
In addition stationarity under common rotation in the $e_0,e_1$ plane gives
$$
 rL(x)=sL(y). \tag{6}
$$
Indeed the rows on edge 2 have zero attraction derivative under this rotation, and student interactions are unchanged. Here $L$ is the function in Section 2 extended by its formula to $(0,P)$.

For fixed $0<z<1$ the quotient
$$
 \frac{L(x)}{\sin x\,\alpha(z\cos x)}
 =\frac{\alpha(\cos x)/\cos x-\alpha(\sin x)/\sin x}{\alpha(z\cos x)/\cos x}
$$
is strictly decreasing on $(0,P)$. To prove it put $a=\cos x$ and $h(a)=\alpha(a)/a$. The first term $h(a)/(z h(za))$ increases strictly with $a$ by the logarithmic derivative argument above. The subtracted term $h(\sqrt{1-a^2})/(z h(za))$ decreases strictly with $a$. Equations (5) and (6) thus give $x=y$ and $r=s$. Interchanging edges if necessary proves that both pairs are reflections with equal lengths. No reflection was assumed.

### Bounding the larger central coordinate

Write the two pairs as
$$
 \sqrt p\,e_0\pm\sqrt{1-p}\,e_1,\qquad
 \sqrt q\,e_0\pm\sqrt{1-q}\,e_2,
 \quad 1>p\ge q>0,
$$
with respective lengths $r,t$ per row. Define
$$
 A(p)=\phi(\sqrt p)+\phi(\sqrt{1-p}),\quad
 E(p)=\gamma+\phi(2p-1),\quad c=2\phi(\sqrt{pq}).
$$
Radial stationarity and differentiation in $p$ give
$$
 E(p)r+ct=\delta+A(p),\qquad cr+E(q)t=\delta+A(q), \tag{7}
$$
$$
 b(\sqrt p)-b(\sqrt{1-p})
 =2r\alpha(2p-1)+2tq[1+b(\sqrt{pq})]. \tag{8}
$$
For (8) the pair correlation is $2p-1$, all four cross correlations are $\sqrt{pq}$, and the attraction derivative per unit length is half the left side.

We use the elementary estimate
$$
 |b(\sqrt p)-b(\sqrt{1-p})|\le (\gamma/P)|\alpha(2p-1)|<.364|\alpha(2p-1)| \tag{9}
$$
where the last comparison is read as equality at $p=1/2$. Indeed set $\sqrt p=\sin\theta$ and $f(\theta)=\theta/\sin\theta$. The difference is $f(\theta)-f(P-\theta)$ and $\alpha(2p-1)=2\theta-P$. The centred secant slope of $f$ is maximal at the full interval because $f'$ is convex. For completeness $f$ has nonnegative even Taylor coefficients on $[0,P]$. Iterating $f(x)=f(x/2)\sec(x/2)$ gives a product of secants, whose nonnegative coefficients follow from $(\tan)'=1+\tan^2$ and $(\sec)'=\sec\tan$. The products converge coefficientwise to the Taylor series by the same identity and $f(x/2^j)\to1$ near zero. The radius is at least $\pi$ by the zeros of sine. Convexity of $f'$ makes the average of its two values at symmetric endpoints increase with the half width, and hence also its interval mean. This gives (9).

If $p=1/2$, (8) is impossible. For $p>1/2$, divide (8) by $\alpha(2p-1)$. The right side is at least $2r+2tq/P$. By (7), $2\gamma(r+tq)\ge .429$, so this is at least $.429/(P\gamma)>.47$, contradicting (9).

Now $q\le p<1/2$, so $E(q)\ge E(p)\ge\gamma$ and $c/E(q)\le 2pq\le.5$. With $h=1.166$ we have $(\delta+A(q))/(\delta+A(p))\le h$ by (1) and $\delta>-.071$. From (7),
$$
 t/r\le\frac{h-c/E(q)}{1-hc/E(q)}<1.60 .
$$
If $p\le.2$, the ratio bound improves to $1.21$ since $c/E(q)\le.08$. Then $c<.046$ and $r\ge.429/(1.142+.046\cdot1.21)>.358$. But (8) and (9) imply
$$
 (1-.364/(2r))\alpha(1-2p)
 \le (t/r) q [1+b(\sqrt{pq})].
$$
The left side exceeds $.643(1-.364/.716)>.31$ while the right side is below $1.21(.2)(1.01)<.245$. Here $\alpha(.6)>.643$ and $\alpha(.2)/.2<1.01$ follow from the positive arcsine series, using through degree 13 for the lower bound and bounding the tail after degree 3 by $.2^5/(1-.2^2)$ for the upper bound. Thus $.2<p<.5$.

### A negative rotation

Rotate all rows in the $e_0,e_1$ plane. The attraction second derivative divided by two is
$$
 r g(p)-t q b(\sqrt q),\qquad
 g(p)=\sqrt p+\sqrt{1-p}-\sqrt p\,\alpha(\sqrt p)-\sqrt{1-p}\,\alpha(\sqrt{1-p}).
$$
Indeed the first pair turns within the plane, while for each member of the second pair the central coordinate contributes $-\sqrt q\,\alpha(\sqrt q)$ and the initially zero coordinate contributes $q$. All other components are fixed. With $\sqrt p=\sin\theta$, $g=-L'(\theta)$ and is increasing up to $p=.5$ by the concavity already proved. Thus
$$
 g(p)\ge g(.2)=\frac{3-2P+\arctan(1/2)}{\sqrt5}>.14,\qquad
 q b(\sqrt q)\le \tfrac12(P/\sqrt2-1)<.056.
$$
The first strict bound follows even with $\arctan(1/2)\ge1/2-1/24$ and $P<1.571$. Since $1.60(.056)<.14$, the attraction has strictly positive second derivative. The student interactions are constant under this common rotation, so the Hessian of $PF$ has a negative direction at stationarity. This excludes the path, completing Theorem 1.

## 5. The dense sign orbit in dimension three

If every line lies on the union of the three coordinate planes, each line has at most two nonzero coordinates and Theorem 1 with $k=3$ applies. For the other assertion of the corollary let $\mathcal L$ be a set of four distinct lines of $\mathbb R^3$ that is invariant under the group $\mathcal G=\{\pm1\}^3$ of sign changes of the coordinates.
For a line $\mathbb R u$ let $I=\{l:u_l\ne0\}$ be its support. An element $\varepsilon\in\mathcal G$ maps $\mathbb R u$ to itself exactly if $\varepsilon u=\pm u$, that is, if $\varepsilon_l=\sigma$
for all $l\in I$ with one common $\sigma\in\{\pm1\}$ and $\varepsilon_l$ is arbitrary for $l\notin I$. The stabilizer has $2\cdot2^{3-|I|}$ elements, so the orbit of $\mathbb R u$ has
$8/2^{4-|I|}=2^{|I|-1}$ elements: one for $|I|=1$, two for $|I|=2$, four for $|I|=3$. All lines of an orbit have the same support. As $\mathcal L$ is a union of orbits and has four elements,
either it contains an orbit with $|I|=3$, and then $\mathcal L$ is this orbit, or all its lines have at most two nonzero coordinates. In the second case $n=4=k+1$ and
Theorem 1 applies. In the first case $\mathcal L=\{\mathbb R(\varepsilon_1x_1,\varepsilon_2x_2,\varepsilon_3x_3):\varepsilon\in\mathcal G\}$ with $x_1,x_2,x_3>0$; the eight sign vectors
give four lines because $\varepsilon$ and $-\varepsilon$ give the same line. This is the dense orbit treated next. Their lengths agree since the radial system with kernel $\kappa$ is invertible and invariant under the transitive group. Invertibility follows from linear independence of the absolute linear forms by derivative jumps on their distinct hyperplanes.

Let $p_1,p_2,p_3>0$ be their common squared coordinates and $r$ the length. The three off-diagonal correlations in a row have magnitudes $|2p_j-1|$. Varying the common squared coordinates with sum fixed, the student interaction term of $PF$ is $2r^2[P+\sum_j\kappa(2p_j-1)]$ and the attraction is $4r\sum_j\kappa(\sqrt{p_j})$. Thus
$$
 b(\sqrt{p_i})-b(\sqrt{p_j})
 =2r[\alpha(2p_i-1)-\alpha(2p_j-1)] .
$$
The slope of $b(\sqrt p)$ as a function of $\alpha(2p-1)$ is at most $1/2$. In the $\theta$ variable of (9) this follows from $f'=(\sin\theta-\theta\cos\theta)/\sin^2\theta\le1$ using $\theta\ge\sin\theta$ and $1-\cos\theta\le\sin\theta$. The radial equation gives $4Pr\ge3+1/2$, so all $p_i$ coincide. At $p_i=1/3$ any coordinate-plane rotation increases attraction to second order. Each row contributes per unit length $2p_i[1/\sqrt{1-p_i}-1-b(\sqrt{p_i})]>0$ by strict increase of the derivative of arcsine. This proves the corollary.
