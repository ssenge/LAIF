# Critical points and convergence for two orthogonal ReLU teachers

## Setting and statements

Let $`m\ge2`$, let $`x`$ have a rotation-invariant law on $`\mathbb R^2`$ with $`\mathbb E|x|^2=2`$, and put

```math
s(z)=\max(z,0),\qquad f^*(x)=s(x_1)+s(x_2),\qquad
f_W(x)=\sum_{i=1}^m s(w_i\cdot x),\qquad
R=f^*-f_W,\qquad L(W)=\tfrac12\mathbb E R^2 .
```

Write $`\langle g,h\rangle=\mathbb E[gh]`$ for functions of the input. For $`b\ne0`$ define the test force

```math
F_W(b)=\mathbb E[R(x)\mathbf{1}_{\{b\cdot x>0\}}x].
```

The subscript may be omitted. Define

```math
T=e_1+e_2,\qquad e=T/\sqrt2,\qquad f=(e_1-e_2)/\sqrt2,\qquad
s_0=\sqrt2(3/4+1/\pi),\qquad s_-=s_0-\sqrt2,\qquad
C_*=L(0)=\tfrac12(1+1/\pi).
```

The mass on a ray is the sum of the lengths of its rows.

A **critical point** satisfies $`F_W(w_i)=0`$ for each nonzero row. If there is a zero row we additionally require

```math
u\cdot F_W(u)\le0\qquad\text{for every unit vector }u.
```

An **absorbing solution** is locally absolutely continuous, satisfies $`\dot w_i=F_W(w_i)`$ almost everywhere while $`w_i\ne0`$, and keeps each row at zero once it reaches zero. Absorption imposes no test-force inequality at the stopped row.

**Theorem A (proved in Sections 1 to 9).** A critical point with a zero row or with two nonparallel rows is a global minimum. The global minima are precisely the splittings of the two teachers into rows on the positive coordinate rays with mass one on each, allowing zero rows.

**Theorem B (proved in Sections 10 to 15).** Suppose an absorbing solution tends to $`w_i=(s_0/m)e`$ for all $`i`$ as $`t\to-\infty`$, and at arbitrarily early times there are rows with $`w_i\cdot f>0`$ and rows with $`w_j\cdot f<0`$. Then its forward continuation converges as $`t\to+\infty`$ to a single global minimum. Limiting rows may be zero.

In particular this holds for every orbit with centered nontrivial incoming offsets. In the original row and time variables these are given by

```math
w_i(t)=(s_0/m)e+\exp(\lambda t)z_i f+o(\exp(\lambda t)),
\qquad \lambda=\frac{m\sqrt2}{\pi s_0},\qquad
\sum_i z_i=0,\qquad (z_i)_i\ne0 .
```

**Proposition C (proved in Section 10).** The complete list of nonglobal critical points with all rows nonzero is given by the following masses, with arbitrary positive splittings on the indicated rays and no other rows. Set $`a_+=3/4+1/\pi`$ and $`a_-=1/\pi-1/4`$.

```math
\begin{array}{c|c|c}
\text{mass on }e & \text{mass on }-e & L/L(0)\\ \hline
s_0 & 0 & 1-a_+^2/(1+1/\pi)\\
0 & s_- & 1-a_-^2/(1+1/\pi)\\
s_0 & s_- & 1-(a_+^2+a_-^2)/(1+1/\pi)
\end{array}
```

At every point on this list there is a straight line along which the second derivative of $`L`$ is strictly negative. Thus every local minimum with all rows nonzero is global.

## 1. Angular identities

**Proof of the identities.** Write $`u(t)=(\cos t,\sin t)`$, $`v(t)=u'(t)`$, $`T=e_1+e_2`$, $`D=T-\sum_i w_i`$. Averaging over rotations gives

```math
\mathbb E G(x)=\pi^{-1}\int_0^{2\pi}G(u(t))\,dt
```

for the degree-two positively homogeneous integrands here. In particular $`\mathbb E xx^\top=I`$, and zero loss implies pointwise equality by continuity and homogeneity. At a nonzero row the activation boundary away from the origin has probability zero. Local difference quotients of the squared loss integrand are bounded by $`C|x|^2`$, so $`-\nabla_{w_i}L=F(w_i)`$. At a zero row the right derivative is $`-\mathbb E[R\,s(u\cdot x)]=-u\cdot F(u)`$.

With $`R`$ fixed, positive rescaling of the argument preserves $`F`$. Write $`F(t)=F(u(t))`$, $`w_i=r_i u(t_i)`$ for nonzero rows, omitting zero rows from angular sums. Then

```math
\begin{aligned}
R(x)-R(-x)&=D\cdot x,\\
R(v(t))+R(-v(t))&=q(t)
=|\cos t|+|\sin t|-\sum_i r_i|\sin(t-t_i)|,\\
F(t)+F(t+\pi)&=\mathbb E[Rx]=D/2,\\
F(t)&=\pi^{-1}\int_{t-\pi/2}^{t+\pi/2}R(u(y))u(y)\,dy,
\qquad F'(t)=q(t)v(t)/\pi .
\end{aligned}
```

The third line follows from $`2\mathbb E[Rx]=\mathbb E[(R(x)-R(-x))x]=D`$, and the last by endpoint differentiation. Thus $`c_0=1/2,\ c_1=1/\pi`$. On the circle of lines $`\mathbb R/\pi\mathbb Z`$, each absolute sine has derivative jump $`2`$ at its zero and solves the homogeneous equation elsewhere. Hence

```math
q''+q=2\delta_0+2\delta_{\pi/2}-2\sum_i r_i\delta_{t_i}.
```

For $`a,b\ne0`$, take orthonormal coordinates with $`b/|b|=e_1,\ a=|a|u(g)`$, $`0\le g\le\pi`$. Integrating on the common active arc gives

```math
2\pi\mathbb E[s(a\cdot x)\mathbf{1}_{\{b\cdot x>0\}}x]
=2|a|\int_{g-\pi/2}^{\pi/2}\cos(t-g)u(t)\,dt
=|a|\sin g\, b/|b|+(\pi-g)a
```

by the product-to-sum identities. The derivative in the test angle of this single-teacher expectation is $`|a||\sin(t-\arg a)|v(t)/\pi`$ by the same endpoint differentiation, including at the two parallel directions.

Use the closed sectors $`\mathcal A=[0,\pi/2]`$, $`\mathcal B=[-\pi/2,0]`$ modulo $`\pi`$. On the displayed lift of $`\mathcal B`$, $`v(t)`$ is coordinatewise nonnegative, so

```math
q(t)=T\cdot v(t)-\sum_i|w_i\cdot v(t)|\le D\cdot v(t).
\tag{1}
```

## 2. Gaps between row lines

**Proof of Theorem A for nonzero rows.** Assume all rows are nonzero and stationary and at least two are nonparallel. Merge equal directions by adding lengths, preserving the function and all force equations. There are $`N\ge2`$ distinct lines. The gaps between consecutive lines have lengths in $`(0,\pi)`$. Throughout Sections 2 to 9, a teacher or row in a gap refers to its line modulo $`\pi`$ unless an orientation is specified.

On any interval of length less than $`\pi`$ with midpoint $`t_0`$, divide functions by $`\cos(t-t_0)>0`$ and use coordinate $`\tan(t-t_0)`$. A sinusoid $`a\cos t+b\sin t`$ becomes affine. Thus $`q`$ becomes convex on a gap, since only teacher terms can have interior corners. On either teacher sector it becomes concave, since only negative absolute values can have interior corners. In particular the positive set has at most two components on the circle, as a positive boundary point joins positive neighborhoods. There are at most four cyclic sign alternations, ignoring zeros.

Whenever the endpoint forces agree on a lift of an interval $`I`$,

```math
\int_I q(t)v(t)\,dt=0.
```

A continuous function on an interval of length less than $`\pi`$ with this zero vector moment either vanishes identically or has at least two sign alternations. Indeed a centered cosine tests a single sign, and a signed sine vanishing between the signs tests one alternation, even with a separating interval of zeros. Both tests are linear combinations of the components of $`v`$. For a function convex in the transformed coordinates the only nonzero possibility is therefore $`+,-,+`$, with strictly positive endpoints by convexity. On a gap with zero moment this nonzero alternative occurs exactly when a teacher line lies strictly inside, since an interior teacher gives a nonzero jump and otherwise the transform is affine.

If $`D=0`$, both orientations of every row line have zero force. A gap with $`q=0`$ then propagates to all gaps by continuity and the endpoint test. Otherwise every gap contains an interior teacher, forcing two gaps with a teacher in each. The two row lines separate the teachers, placing one in open $`\mathcal B`$, contrary to (1). Thus $`q=0`$ everywhere and $`2R(v)=q+D\cdot v=0`$, proving the claim in this case.

Suppose henceforth $`D\ne0`$. Opposite occupied directions would give $`D=0`$, so each line has a unique occupied direction. On an increasing lift mark a representative $`+`$ if occupied and $`-`$ otherwise. Its force is respectively $`0`$ or $`D/2`$. The marks reverse after $`\pi`$, so the number $`K`$ of gaps with a change of mark (switches) is odd. The other $`S=N-K`$ gaps are unchanged and have zero moment. Call an identically vanishing gap a zero gap.

Traverse a switch from an occupied unit vector $`U`$ to the negative of the next occupied vector. In the orthonormal basis of $`U`$ and the perpendicular pointing into the traversal, write the path as $`u(t)`$, $`0\le t\le h`$, and its derivative as $`v(t)`$. Integration of the force derivative gives

```math
D=\frac2\pi\int_0^h q(t)v(t)\,dt. \qquad\text{(switch moment)}
```

Here $`q`$ is evaluated at the line of the path vector. For clockwise traversal the negative angular speed changes the sign of the physical normal, as encoded by the path derivative. Reversing traversal uses $`-u(h-t)`$ with derivative $`v(h-t)`$, preserving the formula. Thus every zero gap is unchanged.

## 3. Endpoint signs at switches

Write $`s_h=\sin h,\ k_h=\cos h,\ \Delta=h^2-s_h^2`$. Integration yields

```math
M_h=\frac2\pi\int_0^h vv^\top dt
=\frac1\pi\begin{pmatrix}h-s_h k_h&-s_h^2\\-s_h^2&h+s_h k_h\end{pmatrix}.
```

Its eigenvalues $`(h\pm s_h)/\pi`$ lie strictly between zero and one since $`\sin h<h`$ and $`h+\sin h`$ increases to $`\pi`$. Put

```math
(A_h,B_h,L_h,J_h)=\frac{\pi}{\Delta}
(s_h^2,h-s_h k_h,h s_h,s_h-h k_h).
```

These are positive since $`s_h-h k_h=\int_0^h t\sin t\,dt>0`$. The endpoint rows $`v^\top M_h^{-1}`$ are $`(A_h,B_h)`$ and $`(-L_h,-J_h)`$. Thus $`B_h>1`$ by $`M_h^{-1}>I`$, and multiplication gives

```math
(B_h-1)L_h-A_h J_h=\frac{\pi(\pi-h)s_h}{\Delta}>0.
\tag{2}
```

For $`D=(d,p)`$ in the traversal basis, subtract $`v^\top M_h^{-1}D`$ from $`q`$. The result has zero moment and remains convex in transformed coordinates. Hence

```math
q(0)=A_hd+B_hp+\varepsilon_0,\qquad
q(h)=-L_hd-J_hp+\varepsilon_h,
```

with both errors positive for an interior teacher and both zero otherwise.

**First sign rule.** At a line in $`\mathcal B`$ incident to two switches, $`d=D\cdot U<0`$, both neighboring values of $`q`$ are positive, and both neighboring lines lie in open $`\mathcal A`$.

Indeed (1) gives $`q(0)\le |p|`$. Choose the side with $`p\ge0`$. Then $`A_hd+(B_h-1)p\le0`$, forcing $`d<0`$ even if $`p=0`$ since $`D\ne0`$. On either side, just $`d<0`$ and $`q(0)\le|p|`$ suffice for $`q(h)>0`$. For $`p\le0`$ this follows directly, and for $`p>0`$ substitution gives the positive lower bound $`((B_h-1)L_h-A_hJ_h)p/A_h`$.

In fact no other row line can belong to closed $`\mathcal B`$. If one does, follow that sector toward it to the first row. The resulting switch lies in $`\mathcal B`$, with $`h\le\pi/2`$. Its physical normals are either all nonnegative or all nonpositive.

* For nonnegative normals, $`p'=D\cdot v(h)\ge q(h)>0`$. Applying the start formula backwards gives $`A_h d'\le(1-B_h)p'<0`$ for $`d'=D\cdot(-u(h))`$. Thus $`D=(-d'v(0)-d v(h))/s_h`$ has positive dot product with every normal on the arc. Dotting the switch moment with $`D`$ and using (1) gives $`|D|^2\le D^\top M_hD<|D|^2`$.
* For nonpositive normals, $`0<q(h)\le-D\cdot v(h)`$, so $`-s_hd+k_hp<0`$. This excludes $`k_h=0`$ and forces $`p<0`$. But
  
```math
J_h\ge 2/h>1\qquad(0<h\le\pi/2),
  \tag{3}
```

  since $`s_h-hk_h\ge2h^3/(3\pi)`$ by the sine chord bound and $`\Delta\le h^4/3`$ by $`\sin h\ge h-h^3/6`$. Hence $`q(h)+D\cdot v(h)\ge-(L_h+s_h)d+(k_h-J_h)p>0`$, a contradiction.

**Second sign rule.** Two successive switches whose union has no teacher in its interior give signs $`-,+,-`$ at the three rows in order. Indeed the outer marks agree and the union has length less than $`\pi`$ since $`K\ge3`$. The only interior jump is negative at the common row. Apply the zero-moment test to $`-q`$, whose transformed graph has a single convex corner. Its negative minimum is at that corner. In particular three consecutive switches in one closed sector are impossible by overlapping pairs.

## 4. There is only one switch

Suppose $`K\ge3`$.

**No zero gap.** Project the switch moment perpendicular to $`D`$. The scalar test sinusoid has one zero modulo $`\pi`$, so every switch except possibly the one containing this zero strictly inside must have both signs of $`q`$ in its interior. A zero at a row exempts neither adjacent gap. Each unchanged gap contributes two more alternations. Thus $`2S+K-1\le4`$, leaving three cases.

* $`K=3,S=0`$. Starting a lift at any occupied row $`U`$, the next two marks are $`-,+`$ at local angles $`0<x<y<\pi`$. On the opposite switch the moment uses normals $`-v(t)`$ with dot product $`\sin t>0`$ against $`U`$.
  If a row is in open $`\mathcal B`$, choose it as $`U`$. By the first sign rule both others lie in open $`\mathcal A`$ with positive values. On their connecting gap the transformed function is affine and positive. The opposite moment gives $`D\cdot U>0`$, contradicting the first rule.
  Otherwise all three lie in closed $`\mathcal A`$. The second rule gives signs $`-,+,-`$ in sector order. Choose the middle row as $`U`$. Write $`q_{\rm mid}`$ for its value of $`q`$. On the two incident gaps of lengths $`g,h`$ there are no endpoint errors in the switch formulas. Eliminating the opposite perpendicular components gives
  
```math
(B_g+B_h)q_{\rm mid}=(B_gA_h+B_hA_g)D\cdot U,
```

  so $`D\cdot U>0`$. On the opposite gap transformed convexity and negative endpoints give $`q<0`$, so $`D\cdot U<0`$.
* $`K=5,S=0`$. By the first rule at most one row is in open $`\mathcal B`$. Four consecutive rows then lie in closed $`\mathcal A`$, violating the second rule.
* $`K=3,S=1`$. Both endpoints of the unchanged gap are positive. If both teachers are interior, all three switches lie in one sector. Otherwise the complementary chain of switches crosses the remaining teacher once, possibly at an endpoint. Traverse it from the $`\mathcal B`$ side to the $`\mathcal A`$ side, allowing a side of zero length. If an internal row lies in closed $`\mathcal B`$, the first internal row does too, adjoining the $`\mathcal B`$ end in violation of the first rule. Otherwise the two internal rows and the $`\mathcal A`$ end give two switches in closed $`\mathcal A`$, forcing a negative value at that end by the second rule.

**At least one zero gap.** A maximal run of zero gaps is bordered by switches, since a nonzero unchanged gap has positive endpoints. Each internal row of the run requires a teacher with matching unit row mass by the jump equation.

Each bordering switch requires a teacher in its interior or at the end touching the run. Indeed, start outward from the run. Without such a teacher the jump gives $`q(t)=-C\sin t`$ on the switch, $`C=2r>0`$ for the starting row length $`r`$. The far endpoint is negative, so the next gap also switches. Its starting basis is $`(-u(h),-v(h))`$. By the preceding moment the components of $`D`$ there are

```math
\frac{2C}{\pi}\int_0^h\sin t\sin(h-t)\,dt,\qquad
\frac{2C}{\pi}\int_0^h\sin t\cos(h-t)\,dt=\frac C\pi\sin^2h.
```

Both are positive, so the next start formula contradicts the negative value.

Index the switches cyclically. Each run lies between a different consecutive pair of switches. Two such pairs use at least three distinct switches since $`K\ge3`$. Distinct switches have disjoint interiors and cannot share an endpoint touching a zero gap. Thus two runs would need at least three teachers. The single run uses both teachers on its flanks, leaving none for internal rows or nonzero unchanged gaps. There is just one zero gap. The other $`K-2`$ switches beyond the flanks are consecutive with no teacher anywhere on their union, hence in one sector, so the second rule and parity force $`K=3`$.

The open zero gap lies in one open sector. Its two flanks meet the two sector boundaries strictly before reaching their far rows, possibly at the zero-gap ends themselves. Thus the other two rows are strictly in the opposite sector, even when the zero-gap ends are both axes. If the zero gap is in $`\mathcal A`$, these two adjacent rows violate the first rule.

For a zero gap in $`\mathcal B`$, exchange coordinates if needed so its actual angles satisfy $`-\pi/2\le a<b\le0`$. The remaining representatives $`0<c<d<\pi/2`$ have marks $`-,+`$. On $`[a,b]`$, (1) gives $`D\cdot v(t)\ge0`$. The outgoing start formula at $`b`$ with $`q(b)=0`$ forces $`D\cdot u(b)<0`$, and integration gives $`D\cdot u(a)\le D\cdot u(b)`$. At both ends the far-end calculation of the first rule now applies since $`q=0\le |p|`$. Hence $`q(c),q(d)>0`$ and $`q>0`$ between them since the transformed function is affine. The normals $`-v(t)`$ there have dot product $`\sin(t-b)>0`$ against $`u(b)`$, contradicting $`D\cdot u(b)<0`$.

This proves $`K=1`$.

## 5. The exterior arc

Cutting at the sole switch places the occupied directions on $`[a,b]`$ with both extremes occupied and $`0<h=b-a<\pi`$. All inner gaps are unchanged. The exterior arc $`E`$ of normals $`n=v(t)`$, $`b\le t\le a+\pi`$, has length $`\ell=\pi-h`$. For any row angle $`y\in[a,b]`$, $`u(y)\cdot v(t)=\sin(y-t)\le0`$, with strict inequality in the interior of $`E`$. Write $`Q(n)`$ on this arc for the even residual $`R(n)+R(-n)`$. With angular measure $`d\mu=2\,dt/\pi`$ and $`M_E=\int_E nn^\top d\mu`$, inactivity and the switch moment give

```math
Q(n)=q(t)=2f^*(n)-D\cdot n,\qquad
D=\int_E Q(n)n\,d\mu,\qquad (I+M_E)D=2\int_E f^*(n)n\,d\mu.
```

Dotting the last identity with $`D`$ and completing the square gives

```math
|D|^2=\int_E \bigl((f^*)^2-(f^*-D\cdot n)^2\bigr)d\mu
\le \|f^*\|_E^2:=\int_E(f^*)^2d\mu\le 2+2/\pi<3 .
\tag{4}
```

On the full circle each squared teacher contributes one and the cross term contributes $`(4/\pi)\int_0^{\pi/2}\sin t\cos t\,dt=2/\pi`$.

**Zero inner gap.** If one inner gap is zero, all are zero by continuity and the strictly positive endpoints of every nonzero unchanged gap. The jump equation on $`(a,b)`$ identifies internal rows exactly with internal teacher lines, each of mass one.

* Two internal teachers would cancel both absolute teacher terms in $`q`$, leaving strictly negative contributions from the extremes throughout $`(a,b)`$.
* For one internal teacher take its line horizontal by exchanging coordinates. The arc extends at most $`\pi/2`$ on either side of it. If the internal row is $`-e_1`$, all first coordinates are nonpositive and $`D_1\ge2`$, violating (4). If it is $`e_1`$, write $`a=-\alpha,b=\beta`$ with $`0<\alpha,\beta\le\pi/2`$. The normal angles on $`E`$ run from $`\pi/2+\beta`$ to $`3\pi/2-\alpha`$. Only the second teacher can be active, over length at most $`\pi/2`$ and height at most $`\cos\beta`$. Thus $`2\cos\beta=D\cdot v(b)\le |D|\le\cos\beta`$ by $`q(b)=0`$ and (4), forcing $`D=0`$.
* With no internal teacher only the extremes remain in a single closed quadrant. On their gap the student absolute sum is $`(w_b-w_a)\cdot v(t)`$. Equating coefficients with $`|v_1|+|v_2|`$ gives
  
```math
\begin{array}{c|c|c}
  \text{quadrant}& w_b-w_a &\text{consequence}\\ \hline
  \mathrm I & e_2-e_1 & w_a=e_1+z,\quad w_b=e_2+z,\quad z\ge0\\
  \mathrm{II} & -T & w_{b,1}\le-1\\
  \mathrm{III} & e_1-e_2 & w_{a,1}\le-1\\
  \mathrm{IV} & T & w_{a,2}\le-1
  \end{array}
```

  The last three rows force a component of $`D`$ to be at least two. In quadrant I, $`D=-2z`$ and the lengths are at least one, so $`z_2\ge\sin a,\ z_1\ge\cos b`$. On $`E`$ the positive supports of the two teachers are disjoint, of lengths $`a,\pi/2-b`$ and heights bounded by $`\sin a,\cos b`$, respectively. Thus (4) gives $`4|z|^2\le\sin^2 a+\cos^2 b\le |z|^2`$, again forcing $`D=0`$.

Hence every inner gap has an interior teacher and strictly positive endpoints. There are either two or three row lines.

## 6. Projection on an inner gap

On a gap of length $`h=\alpha+\beta`$, let $`e_L(\alpha,\beta),e_R(\alpha,\beta)`$ be the endpoint errors after subtracting the orthogonal projection of $`|\sin(t-\alpha)|`$, $`0\le t\le h`$, onto the sinusoids in angular $`L^2`$. On an unchanged gap all terms other than the teacher corners are sinusoids. Since $`q`$ has zero moment, its endpoint values are the sums of these errors over the teacher lines in the gap.

Put $`H=h/2,\ c=(\alpha-\beta)/2`$. On $`[-H,H]`$ cosine and sine are orthogonal with squared norms $`(h\pm\sin h)/2`$ in ordinary angular measure. Splitting at $`c`$ and integrating products gives

```math
\int_{-H}^H |\sin(x-c)|u(x)\,dx
=(\sin^2 H\cos c+c\sin c,\ \cos^2 H\sin c-c\cos c).
```

Subtracting the projected endpoint sum and difference from $`2\sin H\cos c`$ and $`-2\cos H\sin c`$ gives

```math
\begin{aligned}
e_L+e_R&=\frac{2(h\sin H\cos c-2c\sin c\cos H)}{h+\sin h},\\
e_R-e_L&=\frac{2(2c\cos c\sin H-h\cos H\sin c)}{h-\sin h}.
\end{aligned}
```

If either distance is zero both errors vanish. For $`\alpha,\beta>0`$ both are positive by the zero-moment test, and

```math
\operatorname{sgn}(e_R-e_L)=\operatorname{sgn}(\alpha-\beta)
```

since $`x\cot x`$ decreases strictly on $`(0,\pi/2)`$ by $`\sin x\cos x<x`$. Indeed for $`0<c<H`$ the difference numerator has the sign of $`c\cot c-H\cot H`$, and it is odd in $`c`$.

At fixed $`\alpha`$, write the projection as $`v^\top z_h`$. Differentiating $`M_h z_h=(2/\pi)\int_0^h|\sin(t-\alpha)|v(t)\,dt`$ gives $`M_h z_h'=(2/\pi)v(h)e_R`$. Thus $`de_L/dh=(2/\pi)J_he_R\ge0`$. Extending to $`h=\pi`$ in the sum and difference formulas, and reflecting for the right endpoint, gives

```math
0\le e_L\le 2(1-\alpha/\pi)\sin\alpha,\qquad
0\le e_R\le 2(1-\beta/\pi)\sin\beta .
\tag{5}
```

Put $`P=\pi/2`$. For a short gap we need the sharper estimate

```math
e_R(\alpha,\beta)<\cos\beta
\qquad(\alpha,\beta>0,\quad\alpha+\beta\le\pi/2).
\tag{6}
```

By reflection of the monotonicity just proved, extend the left end until the length is $`P`$, keeping $`\beta`$ fixed. Write $`x=P-\beta`$. Subtracting the sinusoid $`\sin(t-x)`$ leaves $`2\sin(x-t)`$ on $`[0,x]`$ and zero thereafter. Its unscaled $`v`$-moment is $`(x\cos x-\sin x,x\sin x)`$ by integration. Using $`v(P)^\top M_P^{-1}=-\pi(P,1)/(P^2-1)`$ for the right endpoint gives

```math
\frac{e_R(x,\beta)}{\sin x}
=\frac{2[x-P(1-x\cot x)]}{P^2-1}
\le\frac{2(x-Px^2/3)}{P^2-1}
\le\frac{3}{2P(P^2-1)}<1.
\tag{7}
```

Indeed $`1-x\cot x\ge x^2/3`$ since $`\sin x-x\cos x-x^2\sin x/3`$ starts at zero and has derivative $`x(\sin x-x\cos x)/3\ge0`$. Maximizing the quadratic gives the second bound. This proves (6).

## 7. Two directions bracketing one interior teacher line

Exchange coordinates to make this line horizontal. Its distances $`\alpha,\beta`$ from the extremes are positive and at most $`P`$, since the second teacher is not strictly inside. Thus the cases below include a second teacher at an endpoint.

**Correct orientation.** The angles are $`-\alpha,\beta`$. On $`E`$ only the second teacher can be active, on a portion of length $`P-\beta`$ with height at most $`\cos\beta`$. If $`\beta=P`$, (4) gives $`D=0`$. Otherwise $`|D|<\cos\beta`$ by (4). The initial and final normal angles are $`P+\beta,3P-\alpha`$, with teacher values $`\cos\beta,0`$. Hence

```math
e_R=2\cos\beta-D\cdot v(\beta)>\cos\beta,\qquad
e_L=-D\cdot n_{\rm final}<\cos\beta .
```

This contradicts (6) if $`h\le P`$, and gives $`\alpha>\beta`$ by the sign formula.

For $`h>P`$, put $`c=P-\beta`$, so $`\ell/2<c\le\ell<P`$. Use the initial normal and its positive tangent as basis. The unscaled teacher moment is

```math
\int_0^c\sin(c-t)u(t)\,dt=\tfrac12(c\sin c,\sin c-c\cos c).
```

The ratio of the second component to the first is $`\rho=1/c-\cot c`$. In this basis $`\pi(I+M_E)`$ has diagonal $`\pi+\ell\pm\sin\ell\cos\ell`$ and off-diagonal $`\sin^2\ell`$. Multiplying its adjugate on the left by $`u(\ell)^\top`$ gives

```math
((\pi+\ell)\cos\ell-\sin\ell,\,(\pi+\ell)\sin\ell).
```

Thus $`D\cdot n_{\rm final}>0`$ follows from

```math
\rho\ge c/3>\ell/6>1/(\pi+\ell)-\cot\ell .
\tag{8}
```

The first bound was proved in (7). For the last, $`\ell/6+\cot\ell-1/(\pi+\ell)`$ has negative derivative and value $`\pi/12-2/(3\pi)>0`$ at $`P`$. This contradicts $`e_L>0`$.

**Reversed orientation.** The angles are $`\pi-\alpha,\pi+\beta`$, so $`E`$ runs from $`\beta-P`$ to $`c=P-\alpha`$. At the final normal the activation is $`U=\sin\alpha+\cos\alpha`$. Here $`e_L=Q(n_{\rm final})\le U`$ since $`Q(n)=|n_1|+|n_2|-\sum_i|w_i\cdot n|`$ and $`e_L\le2\sin\alpha`$ by (5). Consequently $`|D|\ge 2U-e_L\ge\max(U,2\cos\alpha)`$. For $`\alpha\le\pi/6`$ this contradicts (4).

Otherwise $`0\le c<\pi/3`$. The squared first teacher contributes strictly less than one on $`E`$, since its active semicircle is only partly covered. Integrating the second square and cross term over $`[0,c]`$ gives

```math
\|f^*\|_E^2
<1+\frac{c-\sin c\cos c+2\sin^2c}{\pi}
\le 1+\sin(2c)=U^2 .
\tag{9}
```

At $`c=0`$ the weak comparison is equality. For $`0<c\le\pi/3`$, $`c/\sin(2c)+\tan c`$ increases since $`\sin x/x`$ decreases on $`(0,\pi)`$, and its maximum is $`2\pi/(3\sqrt3)+\sqrt3<\pi`$. This proves (9), contradicting (4).

## 8. Both teacher lines strictly inside

This exhausts the remaining cases, since with three directions each inner gap must contain one teacher strictly inside. In particular neither an extreme nor the middle row can then coincide with a teacher line. The arc of length less than $`\pi`$ selects one orientation of each axis.

If both are correct, $`f^*=0`$ on $`E`$, so $`D=0`$. If both are reversed, $`E`$ lies in quadrant I and $`f^*=T\cdot n`$ there. At its central normal $`n_0`$ every row projects strictly negatively, so $`D\cdot n_0>T\cdot n_0>0`$. But $`D=2(I+M_E)^{-1}M_ET`$. By symmetry $`n_0`$ has eigenvalue $`m_+=(\ell+\sin\ell)/\pi<1`$ for $`M_E`$, giving $`D\cdot n_0=2m_+ T\cdot n_0/(1+m_+)<T\cdot n_0`$.

For mixed orientations exchange coordinates so the selected axes are $`-e_2,e_1`$ in that order. Write

```math
a=-P-\alpha,\quad b=\beta,\quad \alpha,\beta>0,\quad
h=P+\alpha+\beta<\pi .
```

The exterior normals run from angle $`P+\beta`$ to $`\pi-\alpha`$. Only the second teacher is active. Thus $`|D|<\cos\beta`$ by (4) since $`\ell<P`$, and $`q(b)=2\cos\beta-D\cdot v(\beta)>\cos\beta`$.

**Three directions.** The middle angle is $`-\gamma`$ with $`0<\gamma<P`$. On $`E`$, $`Q(n)=(2e_2-D)\cdot n`$ has positive endpoints, hence is positive throughout since the transformed function is affine. Its moment places the angle $`\theta`$ of $`D`$ strictly between $`P+\beta`$ and $`\pi-\alpha`$, since the normals span an arc shorter than $`\pi`$ with positive weights. By (1), $`D\cdot v(-\gamma)\ge q(-\gamma)>0`$. The difference $`\theta-(P-\gamma)`$ lies in $`(0,\pi)`$ and exceeds $`\beta+\gamma`$, so positive cosine forces $`\beta+\gamma<P`$. Now $`q(b)=e_R(\gamma,\beta)<\cos\beta`$ by (6), impossible.

**Two directions.** Put $`H=h/2,\ z=\pi/4,\ c=(\alpha-\beta)/2,\ t=\tan c,\ s_h=\sin h,\ m_\pm=(\ell\pm\sin\ell)/\pi`$. The two centered teacher positions are $`c-z,c+z`$. Divide the endpoint sum and the right-minus-left difference by $`C=2\sqrt2\cos c\sin H`$. Adding the formulas of Section 6 gives respectively

```math
\frac{h-(2ct+P)\cot H}{h+s_h},\qquad
\frac{2c-Pt-ht\cot H}{h-s_h}.
```

Indeed the sums of $`y\sin y,y\cos y`$ over $`y=c\pm z`$ are $`\sqrt2(c\sin c+z\cos c),\sqrt2(c\cos c-z\sin c)`$.

On $`E`$ the moment equation gives $`Q(n)=2n^\top(I+M_E)^{-1}e_2`$. The middle normal has angle $`3\pi/4-c`$. In its basis with the positive tangent, $`M_E`$ is diagonal with entries $`m_+,m_-`$, and $`e_2`$ has components $`(\cos c+\sin c,-\cos c+\sin c)/\sqrt2`$. The right inner endpoint is the initial exterior normal, with components $`(\sin H,-\cos H)`$, and the left has $`(\sin H,\cos H)`$. Thus the same two normalized quantities are

```math
\frac{1+t}{1+m_+},\qquad \frac{\cot H(1-t)}{1+m_-}.
```

Equating differences gives, with $`B=(h-s_h)/(1+m_-)`$,

```math
2c-Pt=\cot H\,[B+(h-B)t].
```

If $`c\le0`$, the left side is nonpositive by convexity of tangent on $`[0,z]`$, which gives $`x=|t|\le4|c|/\pi\le1-2\ell/\pi`$. But $`s_h+hm_-\le\ell`$ since $`hm_-\le \ell-\sin\ell`$ and $`\sin h=\sin\ell`$. Hence

```math
(1+m_-)[B-(h-B)x]
=h-s_h-(s_h+hm_-)x
\ge \pi-3\ell+2\ell^2/\pi>0
\qquad(0<\ell<P).
\tag{10}
```

The last polynomial is $`(\pi-\ell)(1-2\ell/\pi)`$. This also excludes $`c=0`$.

If $`c>0`$, equating sums and dropping the strictly positive subtraction in the inner numerator yields

```math
t<\frac{h(1+m_+)}{h+s_h}-1
=\frac{\ell(h-s_h)}{\pi(h+s_h)}<\ell/\pi.
```

Thus $`2c-Pt\le(2-P)t<\ell/6`$ since $`\pi>3`$. On the other hand $`0<B<h,\ m_-<1/2,\ h-s_h>P-1>1/2`$, so

```math
\cot H\,[B+(h-B)t]\ge \tan(\ell/2)B>\ell/6 .
\tag{11}
```

This final contradiction excludes $`D\ne0`$ and proves the nonparallel case of Theorem A. $`\square`$

## 9. Zero rows and minima

**Proof of Theorem A with zero rows.** Testing the zero-row condition at $`e_1,e_2`$ and adding gives $`\mathbb E[Rf^*]\le0`$. Each nonzero row gives $`\mathbb E[R\,s(w_i\cdot x)]=w_i\cdot F(w_i)=0`$, and zero rows contribute nothing. Thus $`\mathbb E[Rf_W]=0`$, whence $`0\le\mathbb E R^2\le0`$. Pointwise equality follows from Section 1. $`\square`$

**Description of the minima.** Zero loss is attainable for $`m\ge2`$. At zero loss $`q=D=0`$. The jump equation puts all nonzero rows on the axes with total length one per axis, and $`D=0`$ gives signed sum one on each, excluding negative orientations. Conversely any such positive splitting of $`e_1,e_2`$, with arbitrary zero rows, realizes the teacher and satisfies both criticality conditions. In particular a critical point with a zero row requires $`m\ge3`$.

## 10. Polar equations and the collinear critical points

From now on use time $`t`$, angle $`a`$, and the orthonormal frame $`(e,f)`$. Write

```math
U(a)=e\cos a+f\sin a,\qquad V(a)=U'(a),\qquad h=\pi/4,\qquad
w_i=r_i U(a_i)=x_i e+y_i f .
```

In this frame the teachers have angles $`\pm h`$. Write $`F(a)=F_W(U(a))`$, $`F_f=F\cdot f`$, $`A=F\cdot U`$, $`B=F\cdot V`$. The angle $`0`$ tests the direction $`e`$. Section 1 applies in this frame, including its reversed orientation, since the averaging formula is invariant under reflection. In particular

```math
q(a)=|\sin(a-h)|+|\sin(a+h)|-\sum_i r_i|\sin(a-a_i)| .
```

Differentiating in the test angle at fixed $`W`$ and projecting the flow gives

```math
A'=B,\qquad B'=q/\pi-A,\qquad
\dot r_i=A(a_i),\qquad r_i\dot a_i=B(a_i)\quad(r_i>0).
```

For two moving rows, integration of the force derivative also gives

```math
\dot w_j-\dot w_i=\frac1\pi\int_{a_i}^{a_j}q(a)V(a)\,da .
```

These equations do not require angular order to be preserved. In fact, for two unequal lengths on $`e`$ and a third row $`rf`$, the common tangential force on the first two is $`-r/4`$ by Section 1. Their angular velocities differ, so their angles cross in the local solution through this configuration.

**Kernel and loss.** Define the even $`2\pi`$-periodic kernel and the teacher correlation by

```math
K(a)=\frac{\sin |a|+(\pi-|a|)\cos a}{\pi}\quad(|a|\le\pi),
\qquad P(a)=K(a-h)+K(a+h).
```

Dotting the closed form of Section 1 with the test unit vector gives
$`2\langle s(U(a)\cdot x),s(U(b)\cdot x)\rangle=K(a-b)`$.
Thus $`K(0)=1,\ K(\pi)=0,\ K(\pi/2)=1/\pi`$ give the stated $`C_*`$, and $`P(0)=s_0,\ P(\pi)=s_->0`$. Expanding the square gives

```math
H(r,a)=C_*-\tfrac12\sum_i r_iP(a_i)
       +\tfrac14\sum_{i,j}r_i r_j K(a_i-a_j)=L(W).
\tag{12}
```

The kernel expression extends $`H`$ to arbitrary real coefficients $`r_i`$. Since $`K'(a)=-(\pi-a)\sin a/\pi`$ on $`[0,\pi]`$, the periodic even extension has matching derivatives through order two at the seams. Its second derivative is locally Lipschitz by the bounded third derivatives on each piece. Consequently $`H`$ is $`C^2`$ with locally Lipschitz Hessian, as is $`L`$ in Cartesian charts away from zero rows.

**Proof of Proposition C.** The function $`P`$ is even and strictly decreasing from $`0`$ to $`\pi`$, with $`P'(a)<0`$ throughout the open interval. Indeed for $`0<a<h`$,

```math
\pi P'(a)=\sqrt2\{a\cos a-(\pi-h)\sin a\}<0
```

since $`\tan a>a`$ and $`\pi-h>1`$. On $`[h,\pi-h]`$ both summands have nonpositive derivative and at least one has negative derivative. For $`a=\pi-d,\ 0<d<h`$,

```math
\pi P'(a)=(h-d)\sin(h-d)-(h+d)\sin(h+d)<0
```

since $`b\sin b`$ increases strictly on $`[0,\pi/2]`$.

By Theorem A it suffices to classify collinear stationary configurations. On a ray of angle $`a`$ occupied with mass $`S`$, the same-ray contribution subtracted from the teacher force is $`S U(a)/2`$, and the opposite ray contributes zero by disjoint activation. The radial and tangential forces are therefore $`(P(a)-S)/2`$ and $`P'(a)/2`$. Thus each occupied ray must be $`e`$ or $`-e`$, with the corresponding mass in the table, and these conditions suffice. Neither ray is a teacher ray, so these points are nonglobal by Theorem A. By (12) the loss is $`C_*`$ minus one quarter of the sum of the squared occupied masses, giving all three ratios.

For the second derivative, perturb the rows along a straight line by $`\delta w_i=\eta_i f`$. Put $`a_0=\sqrt2/\pi`$. At either ray $`q=\sqrt2`$, so the change from varying the test direction alone is $`(a_0/r_i)\eta_i f`$, since the first variation of the unit direction is $`\eta_i f/r_i`$. Varying the residual at fixed test direction gives

```math
-\sum_j \eta_j\mathbb E[(f\cdot x)x
 \mathbf{1}_{\{w_j\cdot x>0\}}\mathbf{1}_{\{w_i\cdot x>0\}}]
=-\tfrac12 f\sum_{j\text{ on the ray of }i}\eta_j .
```

Differentiation under the expectation follows from the Lipschitz bound for $`s`$, and the last identity uses the half-plane second moment $`I/2`$. Since force is negative gradient, the second derivative is

```math
-a_0\sum_i\frac{\eta_i^2}{r_i}
+\tfrac12\sum_{\text{occupied rays }J}\left(\sum_{i\in J}\eta_i\right)^2 .
\tag{13}
```

For one ray choose two entries $`1,-1`$ and the rest zero. With both rays present take just one entry $`1`$ on the negative ray, all others zero. Its radius satisfies $`r_i\le s_-<2a_0`$, giving strict negativity even with only one row per ray. Differentiability at all nonzero rows makes stationarity necessary for a local minimum. This proves Proposition C. $`\square`$

Two loss comparisons will be useful. Write $`L_c=C_*-s_0^2/4`$ for the loss at the incoming collapse. With only one ray, even without stationarity,

```math
L=C_*-\tfrac14 P(a)^2+\tfrac14(S-P(a))^2\ge L_c
\tag{14}
```

since $`0\le P\le s_0`$. With no rows the loss is $`C_*>L_c`$. With both stationary rays the loss is $`L_c-s_-^2/4<L_c`$.

## 11. Absorption, incoming solutions and strict descent

**Proof of Theorem B.** We first establish continuation and strict descent. We then prove persistence of both transverse signs and convergence to a single configuration. Finally we use the transverse dynamics to exclude the two-ray limit.

**Forward continuation.** On each fixed set of nonzero rows the vector field is locally Lipschitz by (12), with stopped rows omitted. Up to the next hit of zero the chain rule gives

```math
-\dot L=\mathcal V^2,\qquad
\mathcal V^2=\sum_{i:\,r_i>0}|F_W(a_i)|^2=|\dot W|^2
\tag{15}
```

using the Euclidean product norm. For estimates we may take the input standard Gaussian by Section 1. Then

```math
\frac{\sum_i r_i}{\sqrt{2\pi}}=\mathbb E f_W
\le\|f_W\|_2\le\|f^*\|_2+\sqrt{2L},\qquad
|F_W(a)|\le \|R\|_2\sqrt{\mathbb E|x|^2}=2\sqrt L .
```

The first identity uses the mean of the positive part of a standard normal. Hence both positions and velocities are bounded forward from each fixed time. Every row has a limit at a finite maximal endpoint by the velocity bound. Local existence would continue the current system unless at least one more radius reached zero. At such a time freeze all hitting rows and restart the remaining system. The loss is continuous by the Lipschitz bound on $`s`$ in $`L^2`$, and there are at most $`m`$ hits counted by rows. This yields a unique forward continuation under absorption, locally absolutely continuous with (15) almost everywhere.

The strict indicator alone with vector field zero at the zero vector would allow other almost-everywhere continuations. For two masses $`\epsilon,s_0+\delta-\epsilon`$ on $`e`$, $`0<2\epsilon<\delta`$, both lose $`\delta(1-\exp(-t))/2`$ until the smaller hits zero at $`t_*`$, by the radial equation. Besides absorption one could start that row on $`-e`$ with mass $`s_-(1-\exp(-(t-t_*)/2))`$ for $`t>t_*`$. The positive row evolves identically in both cases since the gates are disjoint.

**Incoming offsets.** At the equal collapse $`W_c`$, the transverse linearization from (13) and its force calculation is

```math
\dot y_i=\lambda y_i-\tfrac12\sum_j y_j,\qquad \lambda=ma_0/s_0 .
```

The longitudinal linearization for deviations $`p_i=x_i-s_0/m`$ is $`\dot p_i=-\tfrac12\sum_j p_j`$, by the same half-plane moment and zero direction change. There are no mixed terms. Thus the symmetric linearization $`J`$ has largest eigenvalue $`\lambda>0`$ on centered transverse displacements. In variables $`n_i=mw_i,\ \tau=mt`$ the exponent is $`\lambda/m`$, and the transverse equation is $`\frac{d}{d\tau}(n_i\cdot f)=(a_0/s_0)(n_i\cdot f)-\tfrac12 m^{-1}\sum_j n_j\cdot f`$ at linear order.

For completeness every prescribed $`Z=(z_i f)_i`$ with $`\sum z_i=0`$ gives such an incoming orbit. For $`X=W-W_c`$ write $`\dot X=JX+N(X)`$. Local Lipschitz continuity of the Hessian gives

```math
|N(X)|\le C|X|^2,\qquad
|N(X)-N(Y)|\le C(|X|+|Y|)|X-Y|
```

in a small ball. On $`t\le t_0`$ use the complete space of continuous curves of finite norm $`\sup_{t\le t_0}\exp(-\lambda t)|X(t)|`$. On its closed ball of radius $`M=2|Z|+1`$ consider

```math
X\longmapsto \exp(\lambda t)Z+
\int_{-\infty}^t \exp((t-s)J)N(X(s))\,ds .
```

For sufficiently negative $`t_0`$ all values lie in the local coordinate domain. Since $`\|\exp(uJ)\|\le\exp(\lambda u)`$ for $`u\ge0`$, the integral has norm at most $`CM^2\exp(\lambda t_0)/\lambda`$ and Lipschitz constant at most $`2CM\exp(\lambda t_0)/\lambda`$. This gives a contraction into the ball. Its fixed point solves the equation with pointwise remainder $`O(\exp(2\lambda t))`$. Conversely variation of constants from time $`s\to-\infty`$ gives this integral equation for any solution with the stated asymptotic, by the same semigroup bound. This proves existence and uniqueness on the incoming tail, hence under forward absorption. A nonzero centered $`Z`$ has both signs, as required in Theorem B.

**Strict loss comparison.** For any orbit in Theorem B, integrating (15) from the incoming end gives at each finite time

```math
L_c-L(t)=\int_{-\infty}^t\mathcal V(s)^2\,ds>0 .
\tag{16}
```

Equality would force the curve to be constant throughout its past by absolute continuity, contradicting the two signs at arbitrarily early times. Thus $`L_\infty=\lim_{t\to\infty}L(t)`$ exists and $`0\le L_\infty<L_c`$, including in the presence of hits.

## 12. Persistence of both transverse signs

**Longitudinal estimate.** Put $`X=e\cdot x`$. Since $`K(a)-K(a+\pi)=\cos a`$ by the kernel formula and $`K\ge0`$, pairing with $`|X|=s(X)+s(-X)`$ gives

```math
\begin{aligned}
\sum_i|x_i|
&\le\sum_i r_i\big(K(a_i)+K(a_i+\pi)\big)
=2\langle f_W,|X|\rangle\\
&\le s_0+s_-+2\sqrt{2L_c}
=\sqrt2(1/2+2/\pi)+2\sqrt{1+1/\pi-(3/4+1/\pi)^2}\\
&<2.46<\sqrt2(1+h).
\end{aligned}
\tag{17}
```

Here $`2\langle f^*,|X|\rangle=P(0)+P(\pi)`$, $`\|X\|_2=1`$, and $`L\le L_c`$. The strict numerical bounds follow already from $`3.141<\pi<3.142`$ and $`1.414<\sqrt2<1.415`$, using $`3.142`$ in the subtracted square for the upper bound. The estimate holds for every configuration with $`L\le L_c`$.

**Force on the opposite side.** Suppose all $`y_i\ge0`$ and only assume the bound $`\sum_i|x_i|<\sqrt2(1+h)`$. Denote by $`H_f(a)`$ the teacher contribution alone to $`F_f(a)`$. At a lower test angle $`-a`$, $`0<a<\pi`$, put $`s_a=\sin a`$. Then

```math
-2\pi H_f(-a)\ge\sqrt2(1+h)s_a^2 .
\tag{18}
```

Indeed $`H_f(0)=0`$ by reflection in $`e`$, and the teacher part of $`q`$ on $`[0,\pi/2]`$ is $`\sqrt2\cos a`$ up to $`h`$ and $`\sqrt2\sin a`$ thereafter. Integrating the teacher part of $`F'_f=q\cos a/\pi`$ gives

```math
-\frac{2\pi}{\sqrt2}H_f(-a)=
\begin{cases}
a+\sin a\cos a,&0\le a\le h,\\
h+\sin^2 a,& h\le a\le\pi/2 .
\end{cases}
```

The first expression is at least $`2\sin^2 a`$ since $`a\ge\sin^2 a`$ and $`\cos a\ge\sin a`$ there. The second dominates $`(1+h)\sin^2 a`$. Reflection and the teacher antipodal identity $`H_f(a+\pi)=-H_f(a)`$ cover the remaining half.

A student row of radius $`r`$ and angle $`\beta\in[0,\pi]`$ contributes to $`2\pi F_f(-a)`$, with its residual sign included,

```math
r\{s_a\sin g-(\pi-g)\sin\beta\}\le r(s_a-\sin\beta)\sin g ,
```

where $`g`$ is its angle to the test vector and $`\pi-g\ge\sin g`$. If $`s_a<\sin\beta`$ this is nonpositive. Otherwise $`|\cos a|\le|\cos\beta|`$, hence

```math
\sin g=|\sin(a+\beta)|\le|\cos\beta|(s_a+\sin\beta).
```

In either case the contribution is at most $`r|\cos\beta|s_a^2`$. Summing and using (18) proves $`F_f(-a)<0`$ on the entire lower semicircle.

**Sign persistence.** Define $`N_\pm=\sum_i(\pm y_i)_+`$, where $`b_+=\max(b,0)`$. Reflect each row with negative $`y_i`$ into the upper half-plane. This leaves $`\sum_i|x_i|`$ unchanged, so the strict longitudinal bound from (17) still holds regardless of the reflected loss. At a fixed test angle the absolute change of transverse force is bounded by

```math
\mathbb E[2N_-|f\cdot x|^2]=2N_-
```

because $`s`$ is 1-Lipschitz. Thus $`\dot y_i\le 2N_-`$ whenever $`y_i<0`$. Absolute continuity gives

```math
\dot N_-\ge-2mN_-,\qquad \dot N_+\ge-2mN_+
\quad\text{almost everywhere},
\tag{19}
```

the second inequality by reflection of the whole configuration, which exchanges the teachers. Here the derivative of a positive part is the original derivative on its positive set and zero elsewhere almost everywhere, including after absorption. From any earlier time $`t_1`$ each quantity is bounded below by $`N_\pm(t_1)\exp(-2m(t-t_1))`$. The incoming sign hypothesis therefore gives **both signs at every finite time**.

## 13. Finite length and the possible limits

**Proof of convergence to a single configuration.** Take a forward tail after all finite-time hits. Omit stopped rows. By (14) and (16) at least two rows remain. Use their radii and angles on a product of bounded closed radial intervals and circles, allowing radius zero in the closure. The polar accumulation set is compact and nonempty. The extension $`H`$ in (12) equals $`L_\infty`$ there.

The finite-length estimate we need is

```math
E^\theta\le C\mathcal V,\qquad E=L-L_\infty,\qquad 0<\theta<1
```

on a tail.

The following continuity estimate for the forces is used below. For two configurations $`W`$ and $`\widetilde W`$,

```math
\sup_a|F_W(a)-F_{\widetilde W}(a)|
\le\sqrt2\,\|f_W-f_{\widetilde W}\|_2
\le\sqrt2\sum_i|w_i-\widetilde w_i|
\tag{20}
```

by the Cauchy-Schwarz inequality and the Lipschitz bound for $`s`$.

**Polar gradient inequality.** The estimate for $`E`$ follows in polar coordinates from the classical Łojasiewicz gradient inequality [2], with some care for zero coefficients and angle seams.
If $`G`$ is real analytic in a neighborhood of a critical point $`p`$, the inequality states that for some $`C>0,\ 0<\theta<1`$,

```math
|G(z)-G(p)|^\theta\le C|\nabla G(z)|
```

in a neighborhood of $`p`$. For a noncritical point this follows directly by bounding the gradient below and shrinking the neighborhood. For a constant function it is immediate.

In a bounded chart of lifted angles the arguments of $`K`$ in (12) meet only finitely many multiples of $`\pi`$. Cutting there gives finitely many pieces, each with a real analytic extension obtained by using its fixed sine and cosine formulas on the whole chart, including negative coefficients. At an accumulation point $`p`$ discard the pieces whose closures miss $`p`$ by shrinking the chart. Each remaining extension has value $`L_\infty`$ at $`p`$, and its gradient agrees with $`\nabla H`$ on the closure of its piece by the matching first derivatives. Applying the inequality to each extension gives it for $`H`$ near $`p`$, with the maximum constant and maximum exponent when $`|H-L_\infty|<1`$. Take a finite cover of the accumulation set and again use the maxima. The polar trajectory eventually stays in the union, since a sequence outside at times tending to infinity would have an accumulation point outside. This argument permits winding angles.

Along the trajectory the polar derivatives are $`-A(a_i)`$ and $`-r_iB(a_i)`$ by the chain rule. In particular

```math
|\nabla H|^2=\sum_i\big(A(a_i)^2+r_i^2 B(a_i)^2\big)
\le \max(1,\sup_{i,t}r_i^2)\mathcal V^2
```

on the bounded tail, with no division by a radius. This gives $`E^\theta\le C\mathcal V`$ for some $`\theta\in(0,1)`$.

**Finite length.** For $`E>0`$, (15) now gives

```math
-\frac{d}{dt}E^{1-\theta}
=(1-\theta)E^{-\theta}\mathcal V^2
\ge \frac{1-\theta}{C}\mathcal V .
```

If $`E`$ reaches zero, (15) forces a constant tail. In either case $`\int_{t_0}^\infty|\dot W|\,dt<\infty`$ for large $`t_0`$, so the Cartesian trajectory is Cauchy and converges to a single $`W_\infty`$.

The force converges uniformly in the test direction by (20). Continuity in the angle and finite dissipation imply zero force at each nonzero limiting row. Indeed a nonzero limiting velocity there would keep $`\mathcal V`$ bounded below on a tail.

**Reduction to two rays.** Discard all zero limiting rows, which changes neither the represented function nor the other forces. This reduction uses only stationarity of the nonzero rows. With two nonparallel remaining rows Theorem A applies at the reduced width. Equivalently one may split a remaining row into positive collinear pieces to restore the original width, preserving its zero force. With no remaining row or just one occupied ray, (14) and (16) contradict each other. Thus by Section 10 the only possible nonglobal limit has both rays $`e,-e`$ occupied with masses $`s_0,s_-`$. We now exclude that limit.

## 14. Directions at a hypothetical two-ray limit

Assume henceforth for contradiction that $`W_\infty`$ realizes the two-ray stationary configuration. Use subscripts $`\infty`$ for its directional forces. A surviving row means a row positive in radius after the last finite hit, even if its limiting radius is zero.

**Radial positivity.** At the limit all transverse coordinates are zero. Section 12 and reflection give $`F_{\infty,f}(a)>0`$ for $`0<a<\pi`$. At the two rays $`A_\infty=B_\infty=0`$. Away from $`\cos a=0`$,

```math
\left(\frac{A_\infty(a)}{\cos a}\right)'
=\frac{B_\infty(a)\cos a+A_\infty(a)\sin a}{\cos^2 a}
=\frac{F_{\infty,f}(a)}{\cos^2 a}.
```

Integration from $`0`$ gives a positive quotient on $`(0,\pi/2)`$, and integration back from $`\pi`$ gives a negative quotient on $`(\pi/2,\pi)`$. At $`\pi/2`$ one has $`A_\infty=F_{\infty,f}>0`$. Reflection now proves $`A_\infty(a)>0`$ for $`a\notin\pi\mathbb Z`$.

**Convergence of the directions.** At both rays $`B'_\infty=\sqrt2/\pi>0`$. For each sufficiently small $`\delta>0`$ the angular force therefore points strictly into the closed arcs

```math
[\delta,\pi-\delta],\qquad [\pi+\delta,2\pi-\delta]
```

at all four endpoints. The limiting radial force has a strictly positive minimum on their union. By (20), after a time depending on $`\delta`$ the inward signs persist and $`\dot r_i`$ is bounded below by half this minimum on the arcs. Since $`\dot a_i=B(a_i)/r_i`$ with $`r_i>0`$, a surviving row entering either arc then cannot exit. A first outward crossing would contradict the strict inward derivative at the boundary. Trapping would force unbounded growth of its radius. Consequently every surviving row stays in the two disjoint open ray neighborhoods on this tail. Continuity fixes the neighborhood for each row, and shrinking $`\delta`$ proves convergence of its direction to that ray, with no lower bound on its radius.

## 15. Transverse dynamics and completion of Theorem B

Partition the surviving indices into $`I_+,I_-`$ by the limiting directions $`e,-e`$. Let $`J`$ consist of those with $`r_i^\infty>0`$, and $`Z`$ of those with $`r_i^\infty=0`$. Write $`J_\sigma=J\cap I_\sigma,\ Z_\sigma=Z\cap I_\sigma`$. Both $`J_+`$ and $`J_-`$ are nonempty. Use $`y=(y_i)`$ on the surviving indices throughout this section.

**Exact equation.** Let $`g_{ij}\in[0,\pi]`$ be the angle between rows $`i,j`$. The closed form in Section 1 gives

```math
\begin{aligned}
\dot y_i&=d_i(t)y_i-\sum_j b_{ij}(t)y_j,\qquad
 b_{ij}=\frac{\pi-g_{ij}}{2\pi},\\
d_i(t)&=\frac1{r_i(t)}
\left(\frac{H_f(a_i)}{\sin a_i}
-\frac1{2\pi}\sum_j r_j\sin g_{ij}\right).
\end{aligned}
\tag{21}
```

Indeed $`y_i=r_i\sin a_i`$, and the first student term in the closed form is proportional to the test direction. The quotient is extended continuously at the two rays. There $`H_f=0`$, and its derivative is $`(\sqrt2/\pi)\cos a`$ by the teacher derivative formula. Thus the quotient tends to $`a_0=\sqrt2/\pi`$ at either ray. All $`\sin g_{ij}`$ tend to zero by Section 14, and all radii are bounded. Hence

```math
d_i(t)=\frac{a_0+o(1)}{r_i(t)},\qquad 0\le b_{ij}=b_{ji}\le\tfrac12,\qquad
b_{ij}\longrightarrow
\begin{cases}
1/2 & i,j\text{ in the same ray group},\\
0 & i,j\text{ in different ray groups}.
\end{cases}
\tag{22}
```

The error in the numerator tends to zero even for $`i\in Z`$.

**Spectrum on $`J`$.** The principal matrix on $`J`$ converges to $`M=M_+\oplus M_-`$, where

```math
M_\sigma=D_\sigma-\tfrac12\mathbf{1}\mathbf{1}^\top,\qquad
D_\sigma=\operatorname{diag}_{i\in J_\sigma}(a_0/r_i^\infty).
```

Congruence by $`D_\sigma^{-1/2}`$ gives the identity minus a rank-one matrix with sole nonzero eigenvalue $`\sum_{i\in J_\sigma}r_i^\infty/(2a_0)`$. As $`s_-<2a_0<s_0`$, the negative-ray block is positive definite, and the positive-ray block has exactly one negative eigenvalue $`-\gamma`$ with all others positive. Its eigenvector is proportional to $`(D_++\gamma I)^{-1}\mathbf{1}`$ by the eigenvalue equation. Choose the positive unit eigenvector there and extend by zeros on the other coordinates, calling the result $`v`$.

**Backward estimates.** Put $`Y(t)=\sup_{s\ge t}|y(s)|`$, finite and tending to zero. For $`i\in Z`$, $`k_i(t)=\inf_{s\ge t}d_i(s)\to+\infty`$. Integrate (21) with the scalar integrating factor from $`t`$ to a future time and send that time to infinity. The endpoint term vanishes by boundedness and $`k_i(t)>0`$ for large $`t`$. This gives

```math
y_i(t)=\int_t^\infty \exp\left(-\int_t^s d_i(u)\,du\right)
                 \sum_j b_{ij}(s)y_j(s)\,ds,\qquad
|y_i(t)|\le \frac{\sqrt m}{2k_i(t)}Y(t).
\tag{23}
```

In particular $`|y_Z(t)|\le o(1)Y(t)`$. On $`J`$ we may now write

```math
\dot y_J=M y_J+g(t),\qquad |g(t)|\le\epsilon(t)Y(t),\qquad
\epsilon(t)\downarrow0 .
\tag{24}
```

Indeed the error from the $`J`$-matrix is bounded by the norm of its difference from $`M`$ times $`Y(t)`$, and the coupling to $`Z`$ is bounded by a fixed constant times $`|y_Z(t)|`$ by (22). Take tail suprema of the resulting coefficients. If $`Z`$ is empty its error is zero.

Write $`\xi=v^\top y`$, and let $`Q`$ be orthogonal projection in the $`J`$-space onto $`v_J^\perp`$. If this space is nonzero, $`M`$ has a positive lower bound $`\kappa I`$ there. Integrating (24) backwards, using $`QM=MQ`$, yields

```math
Qy_J(t)=-\int_t^\infty\exp(-(s-t)M)Q g(s)\,ds,\qquad
|Qy_J(t)|\le\epsilon(t)Y(t)/\kappa .
```

The future endpoint term vanishes since the projected propagator has norm at most $`\exp(-\kappa(s-t))`$. For zero-dimensional complement the projection vanishes. Together with (23) this gives

```math
|y(t)-\xi(t)v|\le\delta(t)Y(t),\qquad \delta(t)\downarrow0 .
```

In the remaining direction $`\dot\xi=-\gamma\xi+v_J^\top g`$. Forward integration and the monotonicity of $`\epsilon,Y`$ give

```math
\sup_{s\ge t}|\xi(s)|\le|\xi(t)|+\epsilon(t)Y(t)/\gamma,\qquad
Y(t)\le|\xi(t)|+(\delta(t)+\epsilon(t)/\gamma)Y(t).
```

By (19), $`Y(t)>0`$ at every finite time. Thus $`\xi`$ is nonzero and of fixed sign on a tail, and

```math
y(t)=\xi(t)v+o(|\xi(t)|).
\tag{25}
```

**Contradiction.** Reflect across the diagonal if necessary so that $`\xi>0`$ on this tail. All $`i\in J_+`$ have $`y_i>0`$ eventually by (25). For $`i\in Z_+`$, (22) and (25) give

```math
\sum_j b_{ij}(t)y_j(t)
=\left(\tfrac12\sum_{j\in J_+}v_j+o(1)\right)\xi(t)>0
```

for all sufficiently large times. Formula (23) then gives $`y_i(t)>0`$ as well.

On $`I_-`$ write the equation as $`\dot y_{I_-}=M_-(t)y_{I_-}+h_-(t)`$, where $`M_-(t)`$ is the corresponding principal matrix of (21) and $`h_{-,i}=-\sum_{j\in I_+}b_{ij}y_j\le0`$. We have $`M_-(t)\ge cI`$ for some $`c>0`$ on a tail. In fact its $`J_-`$ block converges to $`M_->0`$, so is bounded below by $`2cI`$ for small enough $`c`$. On $`Z_-`$, if present, the least diagonal coefficient $`d_i`$ tends to infinity and the interaction matrix stays bounded. Thus this block is bounded below by $`K(t)I`$ with $`K(t)\to\infty`$. If the cross block has norm at most $`C`$, its adverse quadratic contribution on vectors $`u,z`$ is bounded in magnitude by $`2C|u||z|\le c|u|^2+(C^2/c)|z|^2`$, proving the claim.

Write $`y_{I_-}=p-n`$ for its disjoint nonnegative parts. The off-diagonal entries of $`M_-(t)`$ are nonpositive. Differentiating the squared negative part gives

```math
\tfrac12\frac d{dt}|n|^2
=n^\top M_-(t)n-n^\top M_-(t)p-n^\top h_-(t)
\ge c|n|^2 .
```

Since $`n\to0`$, this forces $`n=0`$ throughout the late tail. All surviving transverse coordinates would now be nonnegative and all absorbed ones zero, contradicting (19). This excludes the only remaining nonglobal limit. Sections 11 to 13 therefore give convergence to a single global minimum, proving Theorem B. $`\square`$

**Example with a zero limiting row.** For $`m=3`$ take offsets $`(1,0,-1)`$. Reflection in $`e`$ followed by exchange of rows 1 and 3 preserves the equations, absorption and the prescribed incoming asymptotic. Uniqueness from Section 11 fixes the whole orbit under this symmetry. Row 2 stays on the diagonal line. At a global minimum its only possible value on that line is zero by Theorem A.

## 16. The planar statements in dimension $`d\ge2`$

Let $`P_0=\operatorname{span}(e_1,e_2)\subset\mathbb R^d`$, use the same teachers, and take rows in $`P_0`$. For a standard Gaussian input put $`\rho=1`$, and for uniform input on the unit sphere put $`\rho=1/d`$. Then Theorem A holds for these configurations with the same criticality convention, Theorem B holds for planar absorbing solutions with exponent $`\rho\lambda`$ in the offset formula, and Proposition C holds with the same masses, loss ratios and negative directions.

**Proof.** The projection onto $`P_0`$ has rotation-invariant law with second moment $`2\rho`$, since the ambient covariance is $`\rho I_d`$ by symmetry and trace. The loss integrand depends only on this projection. For a nonzero planar test vector the force has vanishing perpendicular component by reflection of $`P_0^\perp`$. Applying the degree-two averaging formula to the planar components gives

```math
L_d(W)=\rho L(W),\qquad F_{d,W}(b)=\rho F_W(b)\quad(0\ne b\in P_0).
```

Thus $`c_0=\rho/2,\ c_1=\rho/\pi`$, the closed-form expectation is multiplied by $`\rho`$, and the geometric function $`q`$ and its jump equation are unchanged. Planar second derivatives are multiplied by $`\rho`$, as are the absolute losses. For the zero-row condition even testing only planar unit vectors suffices by Theorem A. Equality of the two functions on $`P_0`$ implies equality on all of $`\mathbb R^d`$ by projection, so all ambient tests then vanish. This proves the claims about criticality and minima for either planar or ambient tests at planar configurations.

Finally the flow in the plane is $`W_d(t)=W(\rho t)`$ for the normalized planar flow with matching time origin, including through absorption. The plane is invariant also for the ambient flow starting there at a finite time. Indeed the force is tangent there, and local uniqueness away from zero rows follows from local Lipschitz continuity. To see the latter, each teacher or student contribution for two nonzero vectors is given by the same scaled closed form in their span by rotation invariance and perpendicular reflection, extending to collinear pairs by choosing any plane through them. The angle $`g`$ is locally Lipschitz in the two nonzero vectors by the spherical triangle inequality and $`g\le(\pi/2)|u-v|`$ for unit vectors $`u,v`$ at angle $`g`$. This gives the required local bound, and the argument restarts on the remaining rows after each hit. The conclusions concern configurations and orbits in $`P_0`$. $`\square`$

## 17. Local minima with rows in $`\mathbb R^d`$

**Corollary D.** Let the input be standard Gaussian in $`\mathbb R^d`$ or uniform on the unit sphere, let $`d\ge2`$, $`m\ge2`$ and let the rows be arbitrary vectors in $`\mathbb R^d`$. Every local minimum $`W`$ of $`L`$ satisfies $`f_W=f^*`$.

The proof uses the following statement of [3] (Proposition 8, for the feature $`[z]_+`$), as stated there: for standard Gaussian input and any student width, at a local minimum of the loss over all real masses $`s_i`$ and unit directions $`v_i`$ that has all $`s_i\ge0`$, every $`v_i`$ with $`s_i>0`$ lies in the span of the teacher directions.

Proof. The loss for uniform input on the sphere is a constant multiple of the Gaussian loss, since $`(f_W-f^*)^2`$ is homogeneous of degree two. So let the input be standard Gaussian. If all rows are zero they lie in $`P_0`$. Otherwise keep the zero rows fixed. The nonzero rows form a local minimum of the loss of the smaller width. Near a nonzero row $`w_i`$ the map $`(s,v)\mapsto s v`$ is continuous, with $`s>0`$ near $`|w_i|`$, so $`(|w_i|,w_i/|w_i|)_i`$ is a local minimum in masses and directions. By the cited statement all nonzero rows lie in $`P_0`$, hence all rows of $`W`$ do.

A local minimum is critical, also at zero rows in the convention of Theorem A, since a decrease of first order in some direction of a zero row would contradict minimality. By Section 16 and Theorem A, $`f_W=f^*`$ if some row is zero or two rows are not parallel. In the remaining case all rows are nonzero and parallel, and by Proposition C the point is a global minimum or has a direction of strictly negative second derivative. The latter is impossible at a local minimum. $`\square`$

## References

1. B. Li, M. Li, D. Wu, T. Wang. Gradient Descent on Two ReLU Neurons: Global Landscape and Bifurcation Dynamics. arXiv:2610.42118.
2. S. Łojasiewicz. Ensembles semi-analytiques. Institut des Hautes Études Scientifiques, 1965.
3. J. P. Zimmermann, A. Balakin, M. Grillo, G. Loho. Removing spurious minima for planar features by skip connections. arXiv:2610.01728.
