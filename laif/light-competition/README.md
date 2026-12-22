# Competition for light with variable individual growth: finitely many coexisting species

1 December 2026, updated 22 December 2026

## Setting

The annual plant model of [1] describes competition for light under the perfect plasticity approximation. Each
year seeds germinate together. A plant of species $i$ has crown area $C = k_i(\omega t)^\gamma$ and height
$H = r_i(\omega t)^\delta$ at time $t$ of a season of length $T$. Here $r_i$ decreases with $k_i$ (the trade-off
between growing out and growing up), and $\omega$ is a random growth factor drawn independently for each plant.
At every time the tallest plants fill the canopy up to unit crown area per unit ground. A plant that drops out of
the canopy sets $f\,C$ seeds and dies, and plants still in the canopy at the end of the season set $f\,C(T)$ seeds.
A fraction $g$ of the seeds germinates in the next year. We write $F = fg$, $u = \log r$, and $K(u)$ for the crown
coefficient of trait $u$.

Without growth variation ($\omega \equiv 1$, the strict height hierarchy) the model in [1] supports an unlimited
number of coexisting species, and in the limit of a rich species pool a continuum of them. In [1] the growth factor
carries a parameter $\theta$, with variation vanishing as $\theta \to \infty$. Two conjectures are stated there,
with simulations in support. First, the infinite diversity of the strict hierarchy is structurally unstable under
any $\theta < \infty$. Second, small variation still supports large numbers of coexisting species. Theorem 1
proves the first for growth factors with analytic log-density and analytic trade-offs, and Theorem 3 the second for growth laws
without atoms that converge to one together with their $\gamma$-th moment, in the annual model. For two species, [1] states that with growth variation no two strategies can coexist unless they are
dissimilar by a finite amount, since an evolutionarily stable strategy emerges, and that the regions of
coexistence in its invasion plots never touch the diagonal. Theorem 4 shows that pairs of arbitrarily similar
species coexist near that strategy, one on each side of it, for every amount of lognormal variation in the model
above with seed set proportional to crown area; the region of coexistence is a cone with its tip on the diagonal.
The scripts show the same for gamma variation. The law of the growth factor in [1] is specified in its appendix. Theorem 5 extends the mutual invasion of arbitrarily similar types to every singular point of a community of any
size with lognormal growth, and one example splits a three-species community into four coexisting species, while
[1] conjectures that the limits to similarity stay positive in communities of more than two species. For each resident away from the singular strategy the limit to similarity is
positive, but it tends to zero as the resident approaches it, so no positive bound holds uniformly. Read as such a
uniform bound, the two-species statement of [1] hints at a possible gap.

## Results

| Result | Statement | Status |
|---|---|---|
| Lemma 1 | Per-capita growth $\lambda(u) = F\,K(u)\,J(u)$ with $J(u) = \mathbb E\big[\omega^\gamma \min\{1/B(e^{u}\omega^\delta),\,T^\gamma\}\big]$, where $B(\rho)$ is the crown coefficient of all plants taller than rank $\rho$ | Claim, checked against an individual-based simulation |
| Theorem 1 | If $\log\omega$ has a density that extends analytically to a strip (lognormal, or gamma of any shape $\theta$) and $K$ is real-analytic with $K \to 0$ at the tall end of the trade-off, then every equilibrium has finitely many species in every compact trait range | Claim; Lean for the analytic core |
| Theorem 2 | Lognormal growth factor, $\log\omega \sim N(0,\sigma^2)$, and power trade-off $k = c\,r^{-1/a}$: every equilibrium, stable or not and from any species pool in a fixed trait range, has at most $\dfrac{e^2R^2}{2\delta^2\sigma^2} + \dfrac{eR}{a} + 1.1$ species, where $R$ is given below | Claim; Lean for the arithmetic step |
| Theorem 3 | Annual model, growth factors $\omega_\nu$ without atoms, $\omega_\nu \to 1$ in probability and $\mathbb E[\omega_\nu^\gamma] \to 1$ (lognormal with $\sigma \to 0$, gamma of mean one with shape $\to \infty$): $n$ species with a positive equilibrium under the strict hierarchy, whose tallest species closes the canopy within the season, coexist at a locally stable equilibrium for all large $\nu$. For continuous strictly decreasing $K$ such sets exist for every $n$, in every trait interval around a trait with $FKT^\gamma = 1$ | Claim; Lean for the diagonal entries of the Jacobian |
| Theorem 4 | Lognormal growth factor, any $C^3$ trade-off: at every singular strategy $x^*$ of a monomorphic resident with a closed canopy, $s_{xx} + s_{yy} = \frac{2}{\delta^2\sigma^2}D(M) > 0$, where $D$ depends only on the canopy load $M$. Hence for every small $\varepsilon > 0$ the species $x^* \pm \varepsilon$ invade each other and coexist at a positive equilibrium. For the power trade-off a singular strategy exists for every $\sigma > 0$ | Claim; Lean for $G > 0$ (the sign of $D$) given the properties of the normal law; numerical for gamma growth factors |
| Theorem 5 | Communities of any size, lognormal growth factor, $C^2$ trade-off: at every singular point of a species $k$ in an equilibrium community with closed canopy, $s_{xx} + s_{yy} > 0$. Hence at every singular point the types $x_k \pm \varepsilon$ invade each other, and the community with species $k$ replaced by them has a positive equilibrium, for every small $\varepsilon > 0$. In one example under the power trade-off, a three-species community splits this way into four species at a stable equilibrium | Claim; numerical checks of every sign step; Lean for the mutual-invasion and intermediate value steps given an expansion with cubic remainder and the equilibrium family; stability of the split community is numerical |
| Theorem 6 | Forest model of [1] with the growth factor added (patches reset by disturbance, one cohort per patch as in [1], no tree deaths between disturbances except by leaving the canopy, seed set proportional to crown area while in the canopy, seed and juvenile survival common to all species), $\mathbb E[\tau^{\gamma+1}] < \infty$: per-capita growth is $F\,K(u)\int q(s - u)\,\Phi(B(e^s))\,ds$ with a nonincreasing bounded light response $\Phi$. Theorem 1 and the bound of Theorem 2 (with $T^\gamma$ replaced by $\Phi(0)$) hold for every such $\Phi$. Theorems 5 and 7 hold for periodic and for exponentially distributed disturbance, with a canopy that closes before the disturbance | Claim; numerical checks for periodic and exponential disturbance |
| Theorem 7 | Lognormal growth factor: a given finite set of traits has at most one vector of positive densities at which the community is an equilibrium with closed canopy, and the linearized equilibrium conditions are invertible there | Claim; $\det A > 0$ in 35 random communities of up to five species |

Together: for every amount of growth variation the number of coexisting species is finite and bounded uniformly over
species pools in a fixed trait range, and the bound grows without limit as the variation vanishes. Finitely many does
not mean well separated: at the singular strategy coexisting species can be arbitrarily similar.

### Lemma 1

Heights keep their order through the season, since $H = \rho\,t^\delta$ with rank $\rho = r\omega^\delta$. When the
law of $\omega$ has no atoms, the plants taller than rank $\rho$ have crown area $B(\rho)\,t^\gamma$ at time $t$,
with $B(\rho) = \sum_j N_j k_j\,\mathbb E[\omega^\gamma \mathbf 1\{r_j\omega^\delta > \rho\}]$. A plant of rank
$\rho$ therefore leaves the canopy at $t = B(\rho)^{-1/\gamma}$, or stays to the end of the season, and sets
$f k\omega^\gamma \min\{1/B(\rho), T^\gamma\}$ seeds.

### Theorem 1

With $s = u + \delta\log\omega$, $J(u) = \int q(s-u)\,E(s)\,ds$, where $E(s) = \min\{1/B(e^s), T^\gamma\}$ lies in
$[0, T^\gamma]$ and $q(x) = \delta^{-1}p(x/\delta)e^{\gamma x/\delta}$ with $p$ the density of $\log\omega$. If $p$
is analytic and integrable on a strip, so is $J$, and $h(u) = F K(u) J(u) - 1$ is real-analytic on the trade-off
interval. Species present at an equilibrium are zeros of $h$. If these zeros accumulated inside the interval, $h$
would vanish identically, but $F K(u) J(u) \le F K(u)\,T^\gamma\,\mathbb E[\omega^\gamma] \to 0$ at the tall end.
Zeros of a nonzero analytic function are isolated, so every compact trait range holds finitely many species.

### Theorem 2

For the lognormal law, $J$ is entire with $|J(u + i\eta)| \le J_{\max}\,e^{\eta^2/(2\delta^2\sigma^2)}$ and
$J_{\max} = T^\gamma\,\mathbb E[\omega^\gamma]$. Species traits are zeros of $g = F J - 1/K$, and
$1/K(u) = c^{-1}e^{u/a}$. Choose $u_0 \ge u_{\max}$ with $1/K(u_0) \ge 2FJ_{\max}$, so that
$|g(u_0)| \ge 1/(2K(u_0))$, and set $R = u_0 - u_{\min}$, where $[u_{\min}, u_{\max}]$ is the trait range of the
pool. Jensen's formula in the disc of radius $eR$ about $u_0$ bounds the number of zeros in $[u_{\min}, u_{\max}]$ by
$\log\big(e^{e^2R^2/(2\delta^2\sigma^2)} + 2e^{eR/a}\big) \le e^2R^2/(2\delta^2\sigma^2) + eR/a + \log 3$. The bound
does not depend on the equilibrium, and depends on the pool only through its lower trait end $u_{\min}$.

### Theorem 3

Let $A_j$ be the crown coefficient of the $j$ tallest species. Under the strict hierarchy the Jacobian of the annual map is
triangular, since taller species do not feel shorter ones. Its diagonal entries are $z/((1+z)\log(1+z)) \in (0,1)$ for
$j \ge 2$, where $z = N_jk_j/A_{j-1}$, and $1/(1+\log y) \in (0,1)$ for the tallest species, where $y = N_1k_1T^\gamma > 1$.
The equilibrium is therefore hyperbolic and stable, and it persists under $C^1$-small perturbations.

The assumptions give $\mathbb E|\omega_\nu^\gamma - 1| \to 0$. The crown mass above a plant of species $j$ with factor
$\omega$ then converges in $L^1$ to $A_{j-1} + m_j(1 - U)$, where $m_j = N_jk_j$: taller species contribute their full
crown mass and shorter species nothing, because the ranks of different species overlap with vanishing probability, and within
the species the share of plants with a larger factor is $1 - U$ with $U$ uniform on $[0,1]$, because the law has no atoms. The
crown mass is linear in the densities, and the light response is bounded and Lipschitz with a single kink, which the limit
meets with small probability. So the annual map and its first derivatives converge uniformly near the equilibrium to those
of the strict hierarchy.

Existence: start with a trait just below the one with $FKT^\gamma = 1$, and choose the next traits with
$FK(x_j) = (1 + \eta)A_{j-1}$. For small $\eta$ all $n$ traits lie in the given interval, and each step has exactly one
positive density.

### Theorem 4

Let a resident of trait $x$ (with $u = \log r$) sit at equilibrium with crown mass $m(x) = Nk$, and let $s(y, x)$ be
the log per-capita growth of a rare mutant $y$. With $\kappa = \log K$ and
$\psi(z, m) = \log\int q(t - z)\,\min\{1/(mG(t)), T^\gamma\}\,dt$, where $G(t) = \int_t^\infty q$, one has
$s(y, x) = \log F + \kappa(y) + \psi(y - x, m(x))$. Differentiating the equilibrium condition
$\kappa(x) + \psi(0, m(x)) + \log F = 0$ twice removes $\kappa''$, and at a singular point ($\kappa' = -\psi_z$)

$$s_{xx} + s_{yy} = 2\Big(\psi_{zz} - \frac{\psi_{zm}\,\psi_z}{\psi_m}\Big).$$

For lognormal $\omega$, $q$ is a multiple of a normal density with standard deviation $\tau = \delta\sigma$. In
standardized units the right side equals $\frac{2}{\tau^2}D(M)$ and depends only on the canopy load
$M = m\,\mathbb E[\omega^\gamma]\,T^\gamma$; the canopy closes within the season if and only if $M > 1$. Let
$\Phi$ and $\varphi$ be the standard normal distribution and density, $\rho = \varphi/(1 - \Phi)$ the normal hazard,
$L = -\log(1 - \Phi)$, $v_0 = L^{-1}(\log M)$, and $A(v_0) = \int_{-\infty}^{v_0} L$, $B(v_0) = \int_{-\infty}^{v_0}
(v_0 - v)L(v)\,dv$. Then $D(M) > 0$ if and only if

$$G(v_0) = 2L(v_0)B(v_0) - A(v_0)^2 + \rho(v_0)A(v_0) - L(v_0)^2 > 0.$$

With $r = \rho - v$ one has $\rho' = r\rho$, $G' = \rho\,(2B + rA - L)$, $(2B + rA - L)' = (2 + r')A + rL - \rho$ and
$\big((2 + r')A + rL - \rho\big)' = \rho''A + 2\rho'L$. The normal hazard is increasing and strictly convex: convexity
is equivalent to $\rho(v) > (3v + \sqrt{v^2 + 8})/4$, a bound proved in [4] for $v \ge 0$, trivial for $v \le -1$,
and checked on $[-1, 0]$ by a monotone certificate. All three functions tend to $0$ at $-\infty$, so each is positive,
and $G > 0$. Replacing $L$ by $\Phi$ makes $G$ vanish identically, so the sign comes from the curvature of
$-\log(1 - \Phi)$.

The singular strategy is itself uninvadable in all computed cases ($s_{yy} < 0$); the coexisting pairs straddle it.
Near $x^*$, $s(a, b) = \tfrac12(a - b)(s_{yy}a - s_{xx}b)$ up to third order in the deviations from $x^*$, so
$s(x^* - \varepsilon, x^* + \varepsilon)$ and $s(x^* + \varepsilon, x^* - \varepsilon)$ both equal
$\varepsilon^2(s_{xx} + s_{yy}) + O(\varepsilon^3) > 0$ [3]. A positive equilibrium of the pair follows from the
intermediate value theorem applied to the frequency of one species, with the total mass fixed by mean growth one.
For $k = c\,r^{-1/a}$ the selection gradient $-1/a + \psi_z(0, m(x))$ is negative where the canopy just closes and
tends to $+\infty$ at the short end, so a singular strategy exists.

### Theorem 5

Write the growth of a rare trait $y$ as $r(y, E)$, where $E = \min\{1/B, T^\gamma\}$ is the light environment of the
community at equilibrium, and let $E(x)$ be that environment when species $k$ sits at $x$ and all densities have
re-equilibrated. Then $s(y, x) = r(y, E(x))$ and $r(x, E(x)) = 0$. Differentiating the second identity twice gives
$s_{xx} = -r_{yy} - 2r_{yE}[E']$, so $s_{xx} + s_{yy} = -2f'(x)$ with $f(y) = r_E(y)[E']$, the first-order change of
the fitness landscape. In this model

$$f(y) = \frac{1}{J(y)}\int q(s - y)\,h(s)\,ds,\qquad h = \phi'(B)\,B',\qquad
B' = m_k\,q(\cdot - x_k) + \sum_i c_i\,G(\cdot - x_i),$$

where $c_i$ are the density changes that keep every species at growth one, so $f(x_i) = 0$ for all $n$ residents.
For lognormal $\omega$ the kernel $q(s - y)$ is Gaussian and extended totally positive [5]. The proof counts sign
changes.

1. $-\partial_s B' = \sum_i c_i\,q(\cdot - x_i) + m_k\,\partial_x q(\cdot - x_k)$, since $\partial_s G = -q$ and
   $\partial_s q(s - x) = -\partial_x q(s - x)$. By the Descartes rule for extended totally positive systems [5], its
   sign changes are at most those of the coefficient sequence ordered by height, in which the pair at $x_k$ counts as
   $(-, +)$ whatever the sign of $c_k$, because $m_k > 0$ (approximate $\partial_x q$ by a difference quotient). That
   is at most $n$. Since $B'(+\infty) = 0$, Rolle's theorem gives at most $n$ sign changes of $B'$, and $B'$ starts
   with the sign with which $-\partial_s B'$ starts.
2. $\phi' < 0$ where the canopy is closed and $\phi' = 0$ above, so $h$ has at most $n$ sign changes. The function
   $f$ has the $n$ zeros $x_i$, and the variation-diminishing property of the Gaussian kernel [5] bounds the zeros
   of $f$, with multiplicity, by the sign changes of $h$. Hence all counts equal $n$, the zeros of $f$ are simple, $B'$ has the
   sign arrangement of the coefficient sequence, and $h$ and $f$ have the opposite one, since $\phi' < 0$.
3. The coefficient sequence then alternates, so if species $k$ is the $j$-th shortest, $B'$ starts with sign $(-1)^j$
   and $f$ starts with sign $-(-1)^j$. After the $j$ zeros up to $x_k$, $f$ is negative just above $x_k$, so
   $f'(x_k) < 0$ and $s_{xx} + s_{yy} > 0$.

For one species this recovers the sign of Theorem 4 by a different route. The pair $x_k \pm \varepsilon$ then invades
each other with growth rates $\varepsilon^2(s_{xx} + s_{yy}) + o(\varepsilon^2)$.

Coexistence of the split community. Replace species $k$ by types $a$ at $x_k - \varepsilon$ and $b$ at
$x_k + \varepsilon$ with crown masses $pM$ and $(1 - p)M$, $p \in [0, 1]$, and keep the other residents. Consider the
$n$ equations "every other resident has growth one" and $p\log\lambda_a + (1 - p)\log\lambda_b = 0$, in the unknowns
$M$ and the other masses. At $\varepsilon = 0$ they do not depend on $p$ and are the equilibrium conditions of the
original community, whose linearization is invertible by Theorem 7. The implicit function theorem, applied uniformly on the compact
interval $p \in [0, 1]$, gives $\varepsilon_0 > 0$ and a solution continuous in $p$ for all $0 < \varepsilon < \varepsilon_0$.
Let $\Delta(p) = \log\lambda_a - \log\lambda_b$ along it. At $p = 0$ the solution is the original community with species
$k$ moved to $x_k + \varepsilon$, so $\Delta(0)$ is the invasion growth of $x_k - \varepsilon$ into it, which is
$\varepsilon^2(s_{xx} + s_{yy}) + o(\varepsilon^2) > 0$. Likewise $\Delta(1) < 0$. The intermediate value theorem gives
$p^* \in (0, 1)$ with $\Delta(p^*) = 0$. There both types have growth one, and all $n + 1$ masses are positive.

Numerically, the value is positive in each of 269 random communities (2 to 6 species,
$\sigma \in \{0.1, 0.2, 0.4, 0.8\}$, trade-off fitted to the community), and the sign $(-1)^j$ of step 3 holds in
all 233 of them whose linear system is well conditioned. The value is tiny when the light environment of species
$k$ is set almost entirely by the others. Under $k = e^{-u}$ with $\sigma = 0.4$ and $F = 4$, the tallest species of
the community $\{x, 0.2, -1.0\}$ is singular at $x^* = 1.27083$, where $s_{xx} + s_{yy} = 0.913$. Splitting it into
$x^* \pm \varepsilon$ gives four species at a stable equilibrium for $\varepsilon/\tau = 0.3$ down to $0.01$. So at every singular point of a community with lognormal
growth, two arbitrarily similar types invade each other, and in this example the split gives a stable community of
four species.

### Theorem 6

In the forest model of [1], disturbance kills all trees of a patch and the surviving seeds and juveniles germinate
together. As in [1], each patch holds one cohort. We assume that no tree dies between disturbances except by leaving the
canopy: with age-dependent mortality $S(t)$ the crown area above a rank would be $S(t)t^\gamma B$. Heights keep their order, a plant of rank $\rho$ is in the canopy until
$B(\rho)\,t^\gamma$ reaches one, and while in the canopy it sets seed at a rate proportional to its crown area
$k(\omega t)^\gamma$. If the patch is disturbed at age $\tau$, the plant sets
$f k\omega^\gamma \min\{\tau, B(\rho)^{-1/\gamma}\}^{\gamma + 1}/(\gamma + 1)$ seeds. Averaging over the patch lifetime,
and over any seed survival or initial density factor that acts on all species alike, gives
$\lambda(u) = F\,K(u)\int q(s - u)\,\Phi(B(e^s))\,ds$. For periodic disturbance ($\tau = t_0$), and for random
disturbance under the equilibrium seed-pool approximation of [1],
$\Phi(b) = \mathbb E\,[\min\{\tau, b^{-1/\gamma}\}^{\gamma + 1}]/(\gamma + 1)$, bounded by
$\Phi(0) = \mathbb E[\tau^{\gamma + 1}]/(\gamma + 1)$, which is finite when the disturbance interval has this moment. With
exact random disturbance and a seed mortality common to all species, the survival weight of a seed and the density
factor of its cohort enter the average as well. $\Phi$ is then still an average of nonincreasing functions of $b$
and is bounded, and only these two properties are used below. Species with different seed or juvenile mortality
are not covered.

The proofs above use only these properties of the light response:
- Theorem 1 uses boundedness.
- Theorem 2 uses the bound $|E| \le \Phi(0)$, so its constant $J_{\max}$ becomes $\mathbb E[\omega^\gamma]\,\Phi(0)$.
- Theorem 5 uses $\Phi' \le 0$, with $\Phi' < 0$ where the canopy closes before the patch is disturbed, and twice
  differentiable growth rates. A kink of $\Phi$, as at $b = t_0^{-\gamma}$ for periodic disturbance, is crossed
  transversally because $B$ is strictly decreasing, and the Gaussian average keeps the growth rates twice
  differentiable. In step 2 the weight $\Phi'(B) \le 0$ again cannot add sign changes. Equality of all counts forces
  $h$ to be nonzero on every sign interval of $B'$, so step 3 is unchanged.

The twice differentiable growth rates and $\Phi' < 0$ beyond the closing point hold for periodic disturbance and for
exponentially distributed $\tau$. Hence, with lognormal growth variation under these disturbances, every singular point of an
equilibrium community whose canopy closes before the disturbance admits pairs of arbitrarily similar types that invade each
other and have a joint equilibrium with the other species.

### Theorem 7

Let $m \ne \tilde m$ be two vectors of crown masses for the same traits $x_1 < \dots < x_n$, both at equilibrium, with
profiles $B$, $\tilde B$ and light environments $\Phi(B)$, $\Phi(\tilde B)$. Every species has growth one in both, so
$w = \Phi(B) - \Phi(\tilde B)$ satisfies $\int q(s - x_i)\,w(s)\,ds = 0$ for $i = 1, \dots, n$. The difference
$B - \tilde B = \sum_i (m_i - \tilde m_i)\,G(\cdot - x_i)$ has derivative $-\sum_i (m_i - \tilde m_i)\,q(\cdot - x_i)$, which for a
Gaussian $q$ is a positive function times a sum of $n$ exponentials and has at most $n - 1$ sign changes. Hence
$B - \tilde B$, and $w$ because $\Phi$ is nonincreasing, have at most $n - 1$ sign changes. The integral
$\int q(s - y)\,w(s)\,ds$ is a positive function of $y$ times a Laplace transform, so it has at most $n - 1$ zeros unless
$w = 0$. It has $n$ zeros, so $w = 0$, and where the canopy is closed $\Phi$ is strictly decreasing, which gives
$B = \tilde B$ there and $m = \tilde m$. The same argument with $w = \Phi'(B)\sum_i d_i\,G(\cdot - x_i)$ shows that
$A_{ij} = -\int q(s - x_i)\,\Phi'(B(s))\,G(s - x_j)\,ds$ is invertible.

## Scripts

`sim/check_finite.py` (fixed seeds, asserts):

- the seed formula of Lemma 1 against a time-stepped individual-based simulation with 600 000 plants, three random
  communities, relative error below 1.5%;
- the growth bound $|J(u+i\eta)| \le J_{\max}e^{\eta^2/(2\delta^2\sigma^2)}$ at 45 complex points for three random
  communities;
- Theorem 3 for five strict-hierarchy species at $\sigma = 0.04, 0.02, 0.01$: positive equilibrium, residual below
  $10^{-8}$, spectral radius of the Jacobian about 0.70, densities converging to the strict-hierarchy values.

`sim/pair.py` (asserts): for $k = 1/r$, $\gamma = 2$, $\delta = T = 1$ and $(\sigma, F) = (0.1, 2), (0.2, 20), (0.4, 4),
(0.8, 8)$ it finds the singular strategy, which is evolutionarily stable and convergence stable
($s_{yy} < 0 < s_{xx} + s_{yy}$), and solves the two-species equilibrium of $x^* \pm \varepsilon$ for
$\varepsilon/\tau = 0.1, 0.05, 0.02, 0.01$: both densities positive and the equilibrium stable, with spectral radius
below one. With the third argument `gamma` it does the same for $\omega$ gamma distributed with shape $1/\sigma^2$
and mean one, at $(\sigma, F) = (0.2, 20), (0.4, 4), (0.8, 8)$.

`sim/poly2.py` (asserts) evaluates $s_{xx} + s_{yy}$ by the formula of Theorem 5 on the 269 random communities, checks the sign of step 3, and checks the formula against finite differences of the full model
(one species: $1.4788$ against $1.4790$; four species: $0.0505$ against $0.0502$). `sim/triple.py` (asserts) builds
the four-species example: positive densities, residual below $10^{-10}$, spectral radius below one for every
$\varepsilon$.

`sim/forest.py` (asserts): forest model with periodic disturbance ($t_0 = 1$) and exponential disturbance (mean 1),
$\sigma = 0.2, 0.4, 0.8$: the singular strategy, $s_{xx} + s_{yy} > 0$ by finite differences and by the formula of
Theorem 5 (agreement to within $10^{-2}$ relative), and coexistence of $x^* \pm \varepsilon$ for
$\varepsilon/\tau = 0.1, 0.05, 0.02$, stable under the generation map $N \mapsto N\lambda(N)$ (the stability of the
age-structured forest dynamics is not checked).

`sim/check_similarity.py` (asserts): the closed form of $s_{xx} + s_{yy}$ against finite differences of the full model
(relative difference below $2 \cdot 10^{-3}$), $G > 0$ on a grid in $[-8, 100]$ at 60 digits, and the convexity
certificate on $[-1, 0]$.

`sim/check_invertible.py` (asserts, 30-digit arithmetic): $\det A > 0$ in 35 random communities of one to five species, and
$f'(x_k) < 0$ for each of their 114 species.

`sim/figure_data.py` (asserts): the closed form of Theorem 4 against finite differences ($1.47877$ against $1.47870$), equal
masses from 59 random starts for a three-species community, and the region of mutual invasion near the singular trait. It writes its data to the folder given as argument.

## Lean

`lean/LightCompetition/Finite.lean`, Lean 4 with Mathlib:

- `finite_zeros_of_analytic`: a function analytic on an open interval and nonzero at one point has finitely many
  zeros in every compact subinterval;
- `finite_coexisting` and `finite_coexisting_atTop`: the core of Theorem 1, for a trade-off on a bounded interval or
  a half-line. If $K \ge 0$ and $J \le J_{\max}$ are analytic and $K \to 0$ at the tall end, then
  $\{u \in [c,d] : F K(u) J(u) = 1\}$ is finite;
- `hierarchy_factor`: $0 < x/((1+x)\log(1+x)) < 1$ for $x > 0$ (stability in Theorem 3);
- `log_sum_le`: $\log(e^A + 2e^B) \le A + B + \log 3$ for $A, B \ge 0$ (last step of Theorem 2);
- `LightCompetition/Similarity.lean`: `similarity_term_pos` proves $2LB - A^2 + \rho A - L^2 > 0$ from the
  derivative relations $B' = A$, $A' = L$, $L' = \rho$, $\rho' = r\rho$, from $\rho > 0$, $r'' \ge 0$, $1 + r' > 0$
  and the limits at $-\infty$ (the sign step of Theorem 4); `pos_of_hasDerivAt_pos_tendsto` is the monotonicity
  lemma behind it, and `similarity_term_nonvacuous` with `similarity_term_pos_exp` gives an instance of all
  hypotheses;
- `LightCompetition/Coexist.lean`: `mutual_invasion_of_quadratic` shows that if
  $|s(a,b) - \tfrac12(a-b)(Aa - Db)| \le C(|a|+|b|)^3$ for $|a|, |b| \le \delta$ and $8C\varepsilon < A + D$ with
  $0 < \varepsilon \le \delta$, then $s(-\varepsilon, \varepsilon) > 0$ and $s(\varepsilon, -\varepsilon) > 0$ (mutual invasion
  in Theorems 4 and 5); `split_coexists` adds the intermediate value step: a function $\Delta$ continuous on $[0,1]$
  with $\Delta(0) = s(-\varepsilon,\varepsilon)$ and $\Delta(1) = -s(\varepsilon,-\varepsilon)$ vanishes at some $p \in (0,1)$
  (coexistence part of Theorem 5); `split_coexists_nonvacuous` gives an instance of all hypotheses;
- non-vacuity: `finite_coexisting_nonvacuous` gives concrete $K$, $J$, $F$ satisfying the hypotheses with a
  solution in the range, and `not_finite_of_constant` shows that the conclusion fails without $K \to 0$.

`axioms.txt` lists the axioms of each theorem: only `propext`, `Classical.choice` and `Quot.sound`.

Not formalized: Lemma 1, the analyticity of $J$, Jensen's formula and the growth estimate in Theorem 2, and the
perturbation argument of Theorem 3, the reduction of $s_{xx} + s_{yy}$ to $G$, the properties of the normal law used in
Theorem 4 (convexity of the hazard, the tail limits), the Taylor expansion and the implicit function theorem
that give the hypotheses of `split_coexists`, the sign-change argument of Theorem 5, and Theorems 6 and 7.

## Related work

The general principle that analytic fitness functions rule out the coexistence of infinitely many strategies goes
back to [2]. Theorems 1 to 3 apply it to the light competition model of [1] and make it quantitative there. The
condition $s_{xx} + s_{yy} > 0$ for coexistence of similar strategies near a singular point is the classical
mutual-invasibility criterion of adaptive dynamics [3]; Theorems 4 and 5 show that it holds in this model with lognormal growth, for all parameters and at every singular
point.

## References

[1] M. Detto, J. M. Levine, S. W. Pacala. Maintenance of high diversity in mechanistic forest dynamics models of
competition for light. Ecological Monographs.

[2] M. Gyllenberg, G. Meszéna. On the impossibility of coexistence of infinitely many strategies. Journal of
Mathematical Biology, 2005.

[3] S. A. H. Geritz, É. Kisdi, G. Meszéna, J. A. J. Metz. Evolutionarily singular strategies and the adaptive
growth and branching of the evolutionary tree. Evolutionary Ecology, 1998.

[4] M. R. Sampford. Some inequalities on Mill's ratio and related functions. Annals of Mathematical Statistics,
1953.

[5] S. Karlin. Total Positivity, Volume I. Stanford University Press, 1968.

## Use of AI

The proofs, scripts and Lean files were developed with Claude Opus 5.5 and Claude Opus 5.6.
