# Mean abundances in communities of many species with age classes and fluctuating environments

22 Dec 2026

## Result

| Result | Statement | Status |
|---|---|---|
| Theorem 1 | A community of $n$ species, each with any number of age or stage classes, in which density acts on the log growth rates through a matrix $A$ and equally on all classes of a species. The environment is arbitrary (seasons, noise, harvest pulses) and interactions may be delayed. If $A$ is Volterra-Lyapunov stable, every bounded solution has the long-run mean abundances $\bar x$ given by the linear complementarity problem $x\ge0$, $\gamma+Ax\le0$, $x_i(\gamma+Ax)_i=0$, where $\gamma_i$ is the growth rate of species $i$ without density dependence. Species $i$ has the long-run growth rate $(\gamma+A\bar x)_i$ | Discrete time: Lean. Continuous time and pulses: Claim (written proof below); simulations |
| Corollary | All species have positive mean abundance if and only if $-A^{-1}\gamma>0$, a simplicial cone in $\gamma$. Proportional culling plans with the same $\gamma$ give the same mean weighted abundances of all species, whatever the season and the age classes | The equivalence: Lean. Culling plans: Claim |

Previous result: for species without classes, white noise and Volterra-Lyapunov stable $A$, the same complementarity problem gives the long-run means [1]. The case of a constant environment is classical [2]. Conditions on the averages of the growth rates that imply
persistence of all species are known for nonautonomous Lotka-Volterra systems without classes [5, 6], and algebraic criteria for permanence that do not depend on the size and distribution of the delays are known for
Kolmogorov systems with periodic or autonomous Lotka-Volterra subsystems [7]. Theorem 1 gives the values of the long-run means and the set of surviving species, also when some species die out, and includes classes within the species. The proof works along each
single solution, so it needs no Markov property and no nondegenerate noise. Permanence, as in [5, 7], is a stronger form of coexistence than positive means and is not claimed.

## Setting

Species $i$ has a density vector $n_i(t)\ge0$ over its classes and the weighted density $N_i=c_i\cdot n_i$ with a vector $c_i$ of positive weights. For given matrices $L_i(t)$ (bounded, off-diagonal entries nonnegative) and finite signed measures $K_{ij}$ on $[0,h]$,

$$n_i'(t)=\Big[L_i(t)+\sum_j\int_0^hN_j(t-s)K_{ij}(ds)\Big]n_i(t),\qquad A_{ij}=K_{ij}([0,h]). \tag{1}$$

At a locally finite set of times, pulses $n_i\mapsto D_i(t)n_i$ with nonnegative matrices are allowed, for example a hunting season that removes given fractions of some age classes. Let $\Phi_i(t)$ be the solution operator of species $i$ without the density term.
In discrete time, $n_i(t+1)=\exp\big(\sum_j\sum_{s=0}^hK_{ij}(s)N_j(t-s)\big)L_i(t)n_i(t)$ with nonnegative $L_i(t)$ and $A_{ij}=\sum_sK_{ij}(s)$.

- (H1) $A$ is Volterra-Lyapunov stable: there are a positive diagonal matrix $\Theta$ and $\kappa>0$ with $z^\top\Theta Az\le-\kappa|z|^2$ for all $z$. This holds for every predator-prey web with self-limitation whose interaction graph has no cycles, and for weak competition [1, Section 6.1].
- (H2) For the initial condition considered, $\gamma_i=\lim_{t\to\infty}\frac1t\log c_i\cdot\Phi_i(t)n_i(0)$ exists in $\mathbb R$ for every $i$. In a periodic environment with a primitive period map it is the logarithm of the dominant Floquet multiplier per unit time.
- (H3) $\sup_{t\ge-h}N_i(t)<\infty$.

Since $-A$ is a P-matrix, the complementarity problem has exactly one solution $\bar x$ for every $\gamma$.

## Theorem 1

Under (H1) to (H3), $\frac1t\int_0^tN(s)\,ds\to\bar x$ and $\frac1t\log N_i(t)\to(\gamma+A\bar x)_i\le0$ for every $i$. In discrete time the integral is a sum.

*Proof.* **Identity.** The density term is a scalar for each species, so it commutes with $\Phi_i$. With $M(t)=\int_0^tN$ and (H3),

$$\log N_i(t)=\log c_i\cdot\Phi_i(t)n_i(0)+(AM(t))_i+O(1). \tag{2}$$

**Scaling limit.** The functions $u\mapsto M(uT)/T$ are nondecreasing and Lipschitz with a common constant. Let $T_k\to\infty$ be a sequence along which they converge locally uniformly on $[0,\infty)$ to $\mathcal M$, and let $\nu=\mathcal M'\ge0$. By (2), $\frac1{T_k}\log N_i(uT_k)\to y_i(u)=u\gamma_i+(A\mathcal M(u))_i$ locally uniformly on $(0,\infty)$, and
$y\le0$ by (H3). Where $y_i<0$, $N_i(uT_k)$ is exponentially small, so $\nu_i=0$ there.

**Averages.** Put $s=\log u$, $m(s)=\mathcal M(u)/u$ and $p(s)=y(u)/u=\gamma+Am\le0$, for $s\in\mathbb R$. Almost everywhere $m'=\nu-m$, $p'=A(\nu-m)$ and $\nu_ip_i=0$. Since $p_i$ is locally Lipschitz, $p_i'=0$ almost everywhere on $\{p_i=0\}$. Hence $\nu^\top\Theta p=0$ and $\nu^\top\Theta A(\nu-m)=0$ almost everywhere.

**Lyapunov function.** Let $V=-m^\top\Theta p=\sum_i\theta_im_i|p_i|\ge0$, which is bounded on $\mathbb R$. Then

$$V'=-(\nu-m)^\top\Theta p-m^\top\Theta A(\nu-m)=-V+(\nu-m)^\top\Theta A(\nu-m)\le-V .$$

So $V(s)\le e^{-(s-s_0)}V(s_0)$ for all $s_0<s$, and $s_0\to-\infty$ gives $V\equiv0$. Then $m(s)\ge0$, $\gamma+Am(s)\le0$ and $m_i(\gamma+Am)_i=0$, so $m(s)=\bar x$ for all $s$. The limit is the same for every sequence, which gives the first claim, and (2) gives the second. $\square$

**Remark.** The proof uses only $z^\top\Theta Az\le0$ and the uniqueness of the solution of the complementarity problem. Without uniqueness, the distance of $\frac1t\int_0^tN$ to the solution set tends to zero for every bounded solution. This includes conservative food webs without self-limitation, such as the classical undamped predator-prey cycle.

**Boundedness.** Assume (H1), no delays, continuous time, bounded $L_i$, and pulses with bounded matrices and gaps at least $\tau>0$. Then (H3) holds: $S=\sum_i\theta_iN_i$ satisfies $S'\le RS-\kappa'S^2$ between pulses, a pulse multiplies $S$ by at most a constant, and after time $\tau$ the bound no longer depends on the value at the pulse.

## Corollary

If all $\bar x_i>0$ then $\gamma+A\bar x=0$, so $\bar x=-A^{-1}\gamma$. Conversely, if $-A^{-1}\gamma>0$, it solves the complementarity problem. The set of $\gamma$ with coexistence is the open cone $-A(0,\infty)^n$, and the means are linear in $\gamma$ there.

*Harvest.* A cull that removes given fractions of the classes of species $i$ changes $L_i$ or the pulses of species $i$ only, so it changes $\gamma_i$ only. Two such plans with the same vector $\gamma$, the same weights $c_i$ and bounded solutions have the same long-run means of the weighted densities $N$ of all species. Head counts, the class composition, the yield and the densities at a fixed date in the year can differ. Fixed quotas in numbers of animals are not covered.

*Initial state.* If $\gamma$ does not depend on the initial state, all bounded solutions with every species present have the same long-run means. It can depend on it if the life cycle is reducible or periodic, for example for the two cohorts of a biennial species.

## Scope

Density must act equally on all classes of a species, through sums that are linear in the weighted densities. Mechanisms such as the storage effect or nonlinear averaging are absent in this class of models. The statement concerns time averages and long-run growth rates, not lower bounds on densities. With delays or in discrete time, boundedness is an assumption.

## Lean

`lean/StructuredLV/`, Lean 4 with Mathlib, only the standard axioms (`lean/axioms.txt`):

- `Basic.lean`: Volterra-Lyapunov stability `IsVL` (the form $\sum_i\theta_iz_i(Az)_i<0$ for $z\ne0$, equivalent to (H1) in finite dimension) and the complementarity problem `IsLCP`.
- `Limit.lean`: `lcp_unique` (the complementarity problem has at most one solution) and `limit_rigid` (a rescaled limit of the cumulative abundances is linear in time, with slope the solution). The argument is a variant of the proof above with a different Lyapunov function.
- `Main.lean`: `mean_abundance` (one density per species, given the growth identity) and `structured_community`, which is Theorem 1 in discrete time: any number of species and classes, nonnegative matrices $L_i(t)$ that may change arbitrarily with time, delays up to $h$, growth rates as in (H2), bounded densities as in (H3).
  A solution of the complementarity problem is part of the hypotheses. `coexistence_iff` is the equivalence in the corollary. `structured_community_nonvacuous` gives a species with two classes that meets all hypotheses, and a two-species complementarity problem in which one species is excluded.

Not formalized: continuous time with delay measures and pulses, the existence of a solution of the complementarity problem (classical for P-matrices), and the remarks on harvest and the initial state.

## Scripts

- `sim/scout.py`: 12 random communities of four species with three classes in discrete time with noise and seasons; the simulated means agree with $\bar x$ up to $2\cdot10^{-4}$.
- `sim/check.py`: 8 random communities with delays, seasons, noise and class-selective harvest pulses, four of them with delays up to six time units; agreement up to $7\cdot10^{-3}$ at time 8000. With long delays the densities can swing over many orders of magnitude, and the means converge at the rate of (range of $\log N$)$/T$.

The scripts test which species are excluded, the growth rates of the excluded species and the absence of drift in the others. They use discrete time.

## References

1. J. Ramirez Osorio. Coexistence and extinction in stochastic Lotka-Volterra systems with Volterra-Lyapunov stable interactions. arXiv:2610.28174.
2. Y. Takeuchi, N. Adachi. The existence of globally stable equilibria of ecosystems of the generalized Volterra type. *Journal of Mathematical Biology*, 1980.
3. J. Hofbauer, S. Sorin, Y. Viossat. Time average replicator and best-reply dynamics. *Mathematics of Operations Research*, 2009. The link between time averages and best-reply dynamics in games, related to the averages used above.
4. G. Roth, S. J. Schreiber. Persistence in fluctuating environments for interacting structured populations. *Journal of Mathematical Biology*, 2013. General persistence theory for structured populations.
5. S. Ahmad, A. C. Lazer. Average growth and total permanence in a competitive Lotka-Volterra system. *Annali di Matematica Pura ed Applicata*, 2005.
6. J. Li, J. Yan. Partial permanence and extinction in an N-species nonautonomous Lotka-Volterra competitive system. *Computers & Mathematics with Applications*, 2008.
7. Z. Hou. Permanence criteria for Kolmogorov systems with delays. *Proceedings of the Royal Society of Edinburgh: Section A Mathematics*, 2014.

## Use of AI

The results, the proofs and the text are products of an autoresearch workflow (LAIF) in which AI models, mostly from OpenAI, Anthropic and Google, searched for, derived, checked and wrote them. The author chose the problems and the checking rules, reviewed the claims, and is responsible for the content.
