# Harmless life histories: when coexistence is stable whatever the ages at maturity, reproduction and interaction

24 Dec 2026

## Result

A community has $n$ species, for example trees, browsers and predators. The individuals of species $i$ are born in cohorts, survive, reproduce at certain ages, and act on other species at certain ages. The question is which communities have a stable equilibrium for **every** life history, that is, for every fertility schedule and every timing of the interactions, with the total effects $q$ and $G$ below held fixed.

Two kinds of limitation play opposite roles.

- **Within a cohort:** $q_i$ measures how strongly recruits of the same moment limit each other (contest at recruitment; with yearly breeding, seedlings of the same year). Competition between recruits of different ages belongs to $G_{ii}$.
- **Between cohorts and species:** $G_{ij}$ is the total effect, gains plus burdens in absolute value, of one unit of steady recruitment (recruits per unit time) of species $j$ on the log lifetime output of species $i$. $q_i$ is measured per the same unit of recruitment of species $i$. The diagonal of $G$ holds the effects of a species on its own other cohorts.

The criterion is that $H=\mathrm{diag}(q)-G$ is an M-matrix (all principal minors nonnegative).

| Result | Statement | Status |
|---|---|---|
| Theorem A (a) | If $H$ is a nonsingular M-matrix, then for all growth rates and every life history of the class below, every positive solution (no missing cohorts) converges to the unique saturated equilibrium, the one in which no absent species could invade. Species that cannot persist die out, all others approach their equilibrium | Claim |
| Theorem A (b) | If $H$ is not an M-matrix (for contest of the form $Q_i(b)=q_ib$, see Setting), every coexistence equilibrium is unstable for every life history in which each species reproduces once, at ages and lags that are rationally independent. The same holds with equal generation times, harm at half a generation and benefit at one generation | Claim |
| Theorem B | Local version for general recruitment curves. Let $1-S_i$ be the relative change of recruits per relative change of offspring at the equilibrium $b^*$. The criterion becomes that $\mathrm{diag}(1-\lvert1-S_i\rvert)-\mathrm{diag}(\lvert1-S_i\rvert)\,G\,\mathrm{diag}(b^*)$ is an M-matrix. The first term is $S_i$ up to $S_i=1$, falls to 0 at $S_i=2$, and is negative beyond (overcompensation is $S_i>1$) | Claim |
| Theorem C | The criterion stays exact for the linearization if all fertility schedules are fixed and only the timing of the interactions is free. The timings can be much longer than a generation | Claim |
| Theorem D | An extra mortality that hits all ages alike and depends on total numbers, however strong, does not make a community harmless that fails the criterion (linearization) | Claim |
| Theorem E | A sufficient condition for convergence if mortality also hits classes that go on to act on others | Claim |

Proofs: [proof.md](proof.md) (which also uses [8]). The case of Theorem E is made exact in the next section.

## Consequences

For pressures of the class of Theorem A, with contest linear in the exponent ($Q_i(b)=q_ib$) and no limitation between cohorts of the same species ($G_{ii}=0$; otherwise replace $q_i$ by $q_i-G_{ii}$, which must be positive). "Harmless" means stable for every life history with the given $q$ and $G$. The bounds are exact up to the boundary case of equality, where some life histories allow cycles that do not decay. For other recruitment curves the bounds are sufficient, strictly inside:

- **Predator and prey:** harmless exactly if the product of burden and gain is at most $q_1q_2$. In continuous time without age structure (constant birth and death rates, no delays) the coexistence equilibrium of such a pair with self-limitation is locally stable for every strength of the interaction.
- **Predator limited only by its food:** never harmless.
- **Tree, browser, predator:** harmless exactly if $x_1+x_2\le1$, where $x_k$ is the product of the two effects along link $k$ divided by the two values of $q$.
- **Food chains:** with $n$ species and equal links the bound is $x\le1/(4\cos^2(\pi/(n+1)))$. If every $x_k\le1/4$, a chain of any length is harmless.
- **Large random webs:** for independent random interactions with mean zero the limitation within cohorts has to grow like $nCm$ ($C$ the fraction of nonzero links, $m$ the mean absolute strength of a nonzero link), compared with $\sigma\sqrt n$ for the unstructured random community matrix ($\sigma$ the standard deviation of an entry, zeros included; equal $q$, equilibrium densities 1).
- **Culling:** a constant extra mortality of recruits before the contest, or a constantly reduced fertility, changes only the growth rates, so it neither creates nor destroys harmlessness. Culling at a rate that follows total numbers has, beyond the effect of its mean rate, no stabilizing effect on the linearization that holds for all life histories.

## Killing of animals that would later act on others

If browsed saplings, killed calves or eaten young would later have acted on others, been food or reproduced, the total effects have to be split. For each species $i$ and pressure $k$ let $a_{ik}$ be the gross effect of the pressure on the log lifetime output, $\gamma_{ki}$ the lifetime contribution of a recruit to the pressure, and $Z_{kl}$ the gross effect of pressure $l$ on the classes that produce pressure $k$, all at the equilibrium. Proofs: [class-mortality.md](class-mortality.md).

| Result | Statement | Status |
|---|---|---|
| Theorem 1 | If $\rho(Z)<1$ and $\mathrm{diag}(q)-a(I-Z)^{-1}\gamma$ is a nonsingular M-matrix, the equilibrium is locally stable for every timing with these totals. If the matrix condition fails strictly, some life history with the same totals and the same equilibrium is unstable. So the condition of Theorem E is sharp for general webs, with survival taken at the equilibrium | Claim |
| Theorem 3 | Global criterion: upper and lower limits satisfy a doubled system. If it has only the trivial solution, every positive solution converges for every timing (for bounded solutions, for example Beverton-Holt contest without survival gains). For yearly classes any other solution of the doubled system is an alternating solution of the web for some timing | Claim |
| Example 5 | Local stability for every timing does not imply global stability: a predator-prey web satisfies the criterion, but also has an attracting two-year alternation in which every second year class of the prey is missing | Claim |
| Theorem 4 | If every kill moves reproductive value from prey to predator at a constant rate, through the survival of the predator, a Lyapunov functional gives convergence for every strength of the interaction | Claim |
| Theorem 6 | Local and global criterion coincide for predator and prey if all prey that serve as food have suffered the same accumulated loss, for cannibalism with one acting stage, and for one species with Beverton-Holt contest | Claim |

Consequences, for contest $Q_i(b)=q_ib$ and fixed totals. Let $s_i=q_ib_i^*$, and let $p$ be the probability that a loss comes before the age at which the victim acts or serves as food (losses before the first breeding).

- **Predator and prey:** the limit for the product of burden and gain is $q_1q_2/(1+ps_1)$. Killing prey after they have served as food ($p=0$) gives back the bound $q_1q_2$.
- **Cannibalism:** the limit for total loss times pressure per recruit is $q/(1+ps)$.
- **Tree, browser, predator:** the condition is $x_1(1+p_1s_1)(1+p_3s_2R)+R<1$ with $R=x_2/(1-p_2s_2x_2)$. Predation of calves before they browse ($p_3=1$) is worse than predation of browsers that have finished browsing ($p_3=0$), at equal totals.
- **Which age is culled:** in the predator-prey webs of Theorem 6, a constant cull of old predators that no longer hunt always moves the web towards instability, as long as the predator persists. In one example the critical value rises from 0.40 to 1.35 (limit 1), while the same cull on young predators gives 0.86. For culls of young animals there is no general direction. If no mortality hits classes that go on to act, culling animals past their last acting age changes nothing, and an earlier cull at equal strength can only help.

## Setting

With $b_i(t)$ the recruits per unit time, the potential offspring are $B_i(t)=e^{r_i}\int\varphi_i(da)\,b_i(t-a)\,e^{\Lambda_i(t,a)}$, where $\varphi_i$ is any probability distribution of the ages at reproduction, and $\Lambda_i$ is linear in the past recruits of all species with arbitrary lags. Recruitment solves $b_ie^{Q_i(b_i)}=B_i$ with $Q_i$ of slope at least $q_i$. Every strictly increasing recruitment curve whose survival fraction falls with density, from a finite positive limit at low density, can be written as $be^{Q(b)}=B$ with $Q$ nondecreasing (the limit is absorbed in $r_i$). The assumption that the slope of $Q_i$ is at least $q_i>0$ is an additional condition. Beverton-Holt with capacity $K_i$ satisfies it with $q_i=1/K_i$.

The exact criterion covers interactions that act on fertility, on survival before recruitment, or on survival after the last age at which the victim itself acts on any species, its own included. Being food for a predator counts as acting. All pressures must be proportional to past recruits: a predator whose gain comes from prey that it removes over a range of ages, or before recruitment, is in general outside this class. If the total burden depends on the age of the mother, the criterion with the largest burden over these ages is sufficient. If predators kill young prey that would later have fed predators, $\Lambda_i$ is no longer linear and Theorem E applies. In one example the true limit for the product of the two links is $1/2$, where the direct effects alone would suggest 1.

## Scope

- Global convergence with overcompensation, Allee effects, satiation of predators and density-dependent maturation are not covered. With mortality of classes that go on to act, a general test for uniqueness of the doubled system is available only through Theorem E and Theorem 6.
- A state in which a year class is missing is not a positive solution. Whether positive solutions approach it has to be checked in each case, as in Example 5.
- If food consists of the killed prey themselves, the condition of Theorem 1 is sufficient. The limit is sharp when all kills come before feeding and the food value per kill may depend on age.
- "Not harmless" does not mean that a typical community cycles. In the examples 2 to 25 % outside the bound, 128 to 4096 age classes per generation were needed for the timing studied (up to 16384 with overcompensation). For a pair with both effects at five times the bound, between 2 and 60 classes were enough, depending on the strength of the limitation.
- Theorems B, C and D are statements about the linearization.

## Simulations

In `sim/`, seconds each:

- `check_stages.py`: 1500 random webs with random stage structure inside the criterion are stable; 60 webs 2 to 25 % outside (measured by the spectral radius of $\mathrm{diag}(q)^{-1}G$ at equilibrium densities 1) become unstable with enough classes.
- `check_sim.py`: nonlinear webs inside the criterion converge, extinctions included; a predator-prey pair with $q_1=q_2=1$ converges when burden and gain are both 0.98 and cycles when both are 1.05.
- `check_generic.py`: explicit unstable roots for rationally independent ages, also with strong uniform mortality.
- `check_fixed.py`: Theorem C for 200 webs with fixed gamma-distributed fertility schedules.
- `check_extra.py`, `check_class_mortality.py`: Theorems B and E, the scaling for random webs, and the example with the limit $1/2$.
- `roots.py`, `check_sim_core.py`: functions used by the others.
- `mortality_*.py`, for [class-mortality.md](class-mortality.md): the linear criterion against random timings (`local`), the doubled system (`doubled`), Example 5 (`bistable`), one species with Beverton-Holt contest (`scalar`), the Lyapunov functional (`passive`), food from killed prey (`tied`), and the formulas and the culling example (`corollaries`). Up to half a minute each.

## Relation to known results

For Lotka-Volterra equations with instantaneous self-limitation and delays between the species, weak diagonal dominance characterizes stability for all delays [1], with extensions to distributed delays, extinctions and all signs of the interactions [2, 3]. For multispecies difference equations with maturation delays a sufficient condition for local stability that depends on the delays only through survival is given in [4]. As described in [4], the results of [5] carry local and global stability of a multispecies system with one maturation delay per species over from the system without delays. For two species with strong enough self-regulation, delays in the other interactions cannot destabilize [10]. Linear difference equations with independent delays are treated in [6]. For one semelparous species the comparison of competition within and between classes decides stability near the extinction threshold [7]. Conditions under which age or stage structure has no effect at all are discussed in [9]. The methods here follow this line. For mixed monotone systems, doubled systems give sufficient conditions for global stability [11]; Volterra-type functionals for age-structured predator-prey models are used in [12, 13]. To our knowledge new are global convergence inside the criterion, with a matching instability result outside it, for communities with arbitrary life histories in the class above, the opposite roles of the two kinds of self-limitation in webs, Theorems C and D, and the results on mortality of classes that act on others.

## References

1. J. Hofbauer, J. W.-H. So. Diagonal dominance and harmless off-diagonal delays. Proc. Amer. Math. Soc. 128 (2000). doi:10.1090/S0002-9939-00-05564-7
2. T. Faria, J. J. Oliveira. Local and global stability for Lotka-Volterra systems with distributed delays and instantaneous negative feedbacks. J. Differential Equations (2008). doi:10.1016/j.jde.2007.12.005
3. T. Faria, Y. Muroya. Global attractivity and extinction for Lotka-Volterra systems with infinite delay and feedback controls. Proc. Roy. Soc. Edinburgh Sect. A (2015). doi:10.1017/S0308210513001194
4. G. R. Hosack, M. El-Hachem, N. J. Beeton. Stability of difference equations with interspecific density dependence, competition, and maturation delays. Bull. Math. Biol. (2025). doi:10.1007/s11538-025-01515-0
5. M. E. Fisher. Stability of a class of delay-difference equations. Nonlinear Analysis 8 (1984), 645-654. doi:10.1016/0362-546X(84)90009-9
6. D. Henrion, T. Vyhlídal. Positive trigonometric polynomials for strong stability of difference equations. Automatica (2012). doi:10.1016/j.automatica.2012.06.021
7. J. M. Cushing, S. M. Henson. Stable bifurcations in semelparous Leslie models. J. Biol. Dynamics (2012). doi:10.1080/17513758.2012.716085
8. D. Henry. Geometric Theory of Semilinear Parabolic Equations. Lecture Notes in Mathematics 840, Springer, 1981.
9. A. M. de Roos. When individual life history matters: conditions for juvenile-adult stage structure effects on population dynamics. Theoretical Ecology (2018). doi:10.1007/s12080-018-0374-3
10. K. Gopalsamy. Delayed responses and stability in two-species systems. ANZIAM Journal (1984). doi:10.1017/S0334270000004227
11. A. Al-Salman, Z. AlSharawi, S. Kallel. Extension, embedding and global stability in two dimensional monotone maps. Discrete Contin. Dyn. Syst. B (2020). doi:10.3934/dcdsb.2020096
12. C. Veil, M. Krstić, I. Karafyllis, M. L. Diagne, O. Sawodny. Stabilization of predator-prey age-structured hyperbolic PDE when harvesting both species is inevitable. IEEE Trans. Automat. Control (2025). doi:10.1109/TAC.2025.3589108
13. A. Perasso, Q. Richard. Asymptotic behavior of age-structured and delayed Lotka-Volterra models. SIAM J. Math. Anal. (2020). doi:10.1137/19M1261092
