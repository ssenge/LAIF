# Harmless life histories: when coexistence is stable whatever the ages at maturity, reproduction and interaction

24 Dec 2026

## Result

A community has $n$ species, for example trees, browsers and predators. The individuals of species $i$ are born in cohorts, survive, reproduce at certain ages, and act on other species at certain ages. The question is which communities have a stable equilibrium for **every** life history, that is, for every fertility schedule and every timing of the interactions.

Two kinds of limitation play opposite roles.

- **Within a cohort:** $q_i$ measures how strongly the recruits of one cohort limit each other (contest at recruitment, such as saplings that compete for light).
- **Between cohorts and species:** $G_{ij}$ is the total effect, gains plus burdens in absolute value, that one unit of recruits of species $j$ has on the log lifetime output of species $i$. The diagonal of $G$ holds the effects of a species on its own other cohorts.

The criterion is that $H=\mathrm{diag}(q)-G$ is an M-matrix (all principal minors nonnegative).

| Result | Statement | Status |
|---|---|---|
| Theorem A (a) | If $H$ is a nonsingular M-matrix, then for all growth rates and every life history of the class below, every solution converges to the unique saturated equilibrium. Species that cannot persist die out, all others approach their equilibrium | Claim |
| Theorem A (b) | If $H$ is not an M-matrix (contest linear in the exponent), every coexistence equilibrium is unstable for every life history in which each species reproduces once, at ages and lags that are rationally independent. The same holds with equal generation times, harm at half a generation and benefit at one generation | Claim |
| Theorem B | Local version for general recruitment curves: with overcompensation the contribution of a species is $1-\lvert1-S\rvert$, where $S$ is the strength of the limitation within the cohort. It is $S$ up to $S=1$, falls to 0 at $S=2$, and is negative beyond | Claim |
| Theorem C | The criterion stays exact for the linearization if all fertility schedules are fixed and only the timing of the interactions is free. The timings can be much longer than a generation | Claim |
| Theorem D | An extra mortality that hits all ages alike and depends on total numbers, however strong, does not make a community harmless that fails the criterion (linearization) | Claim |
| Theorem E | A sufficient condition for convergence if mortality also hits classes that go on to act on others | Claim |

Proofs: [proof.md](proof.md).

## Consequences

For pressures of the class of Theorem A, with "harmless" meaning stable for every life history:

- **Predator and prey:** harmless exactly if the product of burden and gain is at most $q_1q_2$. Without age classes such a pair with self-limitation is stable for every strength of the interaction.
- **Predator limited only by its food:** never harmless.
- **Tree, browser, predator:** harmless exactly if $x_1+x_2\le1$, where $x_k$ is the product of the two effects along link $k$ divided by the two values of $q$.
- **Food chains:** with $n$ species and equal links the bound is $x\le1/(4\cos^2(\pi/(n+1)))$. If every $x_k\le1/4$, a chain of any length is harmless.
- **Large random webs:** the limitation within cohorts has to grow like $nCm$ ($C$ connectance, $m$ mean interaction strength), compared with $\sigma\sqrt n$ for the unstructured random community matrix.
- **Culling:** a constant extra mortality of recruits before the contest, or a constantly reduced fertility, changes only the growth rates, so it neither creates nor destroys harmlessness. Culling at a rate that follows total numbers has, beyond the effect of its mean rate, no stabilizing effect that holds for all life histories.

## Setting

With $b_i(t)$ the recruits per unit time, the potential offspring are $B_i(t)=e^{r_i}\int\varphi_i(da)\,b_i(t-a)\,e^{\Lambda_i(t,a)}$, where $\varphi_i$ is any probability distribution of the ages at reproduction, and $\Lambda_i$ is linear in the past recruits of all species with arbitrary lags. Recruitment solves $b_ie^{Q_i(b_i)}=B_i$ with $Q_i$ of slope at least $q_i$. Every recruitment curve without overcompensation and without Allee effect has this form, for example Beverton-Holt.

The exact criterion covers interactions that act on fertility, on survival before recruitment, or on survival after the last age at which the victim itself acts on others. If predators kill young prey that would later have fed predators, $\Lambda_i$ is no longer linear and Theorem E applies. In one example the true limit for the product of the two links is $1/2$, where the direct effects alone would suggest 1.

## Scope

- Global convergence with overcompensation, Allee effects, and a sharp criterion in the setting of Theorem E are not covered.
- "Not harmless" does not mean that a typical community cycles. Close to the bound only very synchronous life cycles destabilize, in the examples with 128 to 4096 age classes per generation. Far from it a few classes are enough.
- Theorems B, C and D are statements about the linearization.

## Simulations

In `sim/`, seconds each:

- `check_stages.py`: 1500 random webs with random stage structure inside the criterion are stable; 60 webs 2 to 25 % outside become unstable with enough classes.
- `check_sim.py`: nonlinear webs inside the criterion converge, extinctions included; a predator-prey pair converges at 0.98 of the bound and cycles at 1.05.
- `check_generic.py`: explicit unstable roots for rationally independent ages, also with strong uniform mortality.
- `check_fixed.py`: Theorem C for 200 webs with fixed gamma-distributed fertility schedules.
- `check_extra.py`, `check_class_mortality.py`: Theorems B and E, the scaling for random webs, and the example with the limit $1/2$.
- `roots.py`, `check_sim_core.py`: functions used by the others.

## Relation to known results

For Lotka-Volterra equations with instantaneous self-limitation and delays between the species, weak diagonal dominance characterizes stability for all delays [1], with extensions to distributed delays, extinctions and all signs of the interactions [2, 3]. For multispecies difference equations with maturation delays a sufficient condition for local stability that depends on the delays only through survival is given in [4]; in [5] stability is carried over from undelayed to delayed systems. Linear difference equations with independent delays are treated in [6]. For one semelparous species the comparison of competition within and between classes decides stability near the extinction threshold [7]. Conditions under which age or stage structure has no effect at all are discussed in [9]. The methods here follow this line. To our knowledge new are the exact global criterion for communities with arbitrary life histories in the class above, the opposite roles of the two kinds of self-limitation in webs, and Theorems C and D.

## References

1. J. Hofbauer, J. W.-H. So. Diagonal dominance and harmless off-diagonal delays. Proc. Amer. Math. Soc. 128 (2000). doi:10.1090/S0002-9939-00-05564-7
2. T. Faria, J. J. Oliveira. Local and global stability for Lotka-Volterra systems with distributed delays and instantaneous negative feedbacks. J. Differential Equations (2008). doi:10.1016/j.jde.2007.12.005
3. T. Faria, Y. Muroya. Global attractivity and extinction for Lotka-Volterra systems with infinite delay and feedback controls. Proc. Roy. Soc. Edinburgh Sect. A (2015). doi:10.1017/S0308210513001194
4. G. R. Hosack, M. El-Hachem, N. J. Beeton. Stability of difference equations with interspecific density dependence, competition, and maturation delays. Bull. Math. Biol. (2025). doi:10.1007/s11538-025-01515-0
5. M. E. Fisher. Stability of a class of delay-difference equations. Nonlinear Analysis 8 (1984), 645-654.
6. D. Henrion, T. Vyhlídal. Positive trigonometric polynomials for strong stability of difference equations. Automatica (2012). doi:10.1016/j.automatica.2012.06.021
7. J. M. Cushing, S. M. Henson. Stable bifurcations in semelparous Leslie models. J. Biol. Dynamics (2012). doi:10.1080/17513758.2012.716085
8. D. Henry. Geometric Theory of Semilinear Parabolic Equations. Lecture Notes in Mathematics 840, Springer, 1981.
9. A. M. de Roos. When individual life history matters: conditions for juvenile-adult stage structure effects on population dynamics. Theoretical Ecology (2018). doi:10.1007/s12080-018-0374-3
