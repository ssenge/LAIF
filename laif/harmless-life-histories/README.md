# Harmless life histories: when coexistence is stable whatever the ages at maturity, reproduction and interaction

24 Dec 2026

A one-page summary of what is proved, assumed and open: [overview.md](overview.md).

## Result

A community has $n$ species, for example trees, browsers and predators. The individuals of species $i$ are born in cohorts, survive, reproduce at certain ages, and act on other species at certain ages. The question is which communities have a stable equilibrium for **every** life history, that is, for every fertility schedule and every timing of the interactions, with the total effects $q$ and $G$ below held fixed.

Two kinds of limitation play opposite roles.

- **Within a cohort:** $q_i$ measures how strongly recruits of the same moment limit each other (contest at recruitment; with yearly breeding, seedlings of the same year). Competition between recruits of different ages belongs to $G_{ii}$.
- **Between cohorts and species:** $G_{ij}$ is the total effect, gains plus burdens in absolute value, of one unit of steady recruitment (recruits per unit time) of species $j$ on the log lifetime output of species $i$. $q_i$ is measured per the same unit of recruitment of species $i$. The diagonal of $G$ holds the effects of a species on its own other cohorts.

The criterion is that $H=\mathrm{diag}(q)-G$ is an M-matrix (all principal minors nonnegative).

| Result | Statement | Status |
|---|---|---|
| Theorem A (a) | If $H$ is a nonsingular M-matrix, then for all growth rates and every life history of the class below, every positive solution (no missing cohorts) converges to the unique saturated equilibrium, the one in which no absent species could invade. Species that cannot persist die out, all others approach their equilibrium | Proof.paper |
| Theorem A (b) | If $H$ is not an M-matrix (for contest of the form $Q_i(b)=q_ib$, see Setting), every coexistence equilibrium is unstable for every life history in which each species reproduces once, at ages and lags that are rationally independent. The same holds with equal generation times, harm at half a generation and benefit at one generation | Proof.paper |
| Theorem B | Local version for general recruitment curves. Let $1-S_i$ be the relative change of recruits per relative change of offspring at the equilibrium $b^*$. The criterion becomes that $\mathrm{diag}(1-\lvert1-S_i\rvert)-\mathrm{diag}(\lvert1-S_i\rvert)\,G\,\mathrm{diag}(b^*)$ is an M-matrix. The first term is $S_i$ up to $S_i=1$, falls to 0 at $S_i=2$, and is negative beyond (overcompensation is $S_i>1$) | Proof.paper |
| Theorem C | The criterion stays exact for the linearization if all fertility schedules are fixed and only the timing of the interactions is free. The timings can be much longer than a generation | Proof.paper |
| Theorem D | An extra mortality that hits all ages alike and depends on total numbers, however strong, does not make a community harmless that fails the criterion (linearization) | Proof.paper |
| Theorem E | A sufficient condition for convergence if mortality also hits classes that go on to act on others | Proof.paper |

Proofs: [proof.md](proof.md) (which also uses [8]). For the case of Theorem E the next section gives an exact local criterion.

## Consequences

For pressures of the class of Theorem A, with contest linear in the exponent ($Q_i(b)=q_ib$) and no limitation between cohorts of the same species ($G_{ii}=0$; otherwise replace $q_i$ by $q_i-G_{ii}$, which must be positive). "Harmless" means stable for every life history with the given $q$ and $G$. The bounds are exact up to the boundary case of equality, where some life histories allow cycles that do not decay. For other recruitment curves the bounds are sufficient, strictly inside:

- **Predator and prey:** harmless exactly if the product of burden and gain is at most $q_1q_2$. In continuous time without age structure (constant birth and death rates, no delays) the coexistence equilibrium of such a pair with self-limitation is locally stable for every strength of the interaction.
- **Predator limited only by its food:** never harmless.
- **Tree, browser, predator:** harmless exactly if $x_1+x_2\le1$, where $x_k$ is the product of the two effects along link $k$ divided by the two values of $q$.
- **Food chains:** with $n$ species and equal links the bound is $x\le1/(4\cos^2(\pi/(n+1)))$. If every $x_k\le1/4$, a chain of any length is harmless.
- **Large random webs:** for independent random interactions with mean zero the limitation within cohorts has to grow like $nCm$ ($C$ the fraction of nonzero links, $m$ the mean absolute strength of a nonzero link), compared with $\sigma\sqrt n$ for the unstructured random community matrix ($\sigma$ the standard deviation of an entry, zeros included; equal $q$, equilibrium densities 1).
- **Culling:** a constant extra mortality of recruits before the contest, or a constantly reduced fertility, changes only the growth rates, so it neither creates nor destroys harmlessness. Culling at a rate that follows total numbers has, beyond the effect of its mean rate, no stabilizing effect on the linearization that holds for all life histories.

## Killing of animals that would later act on others

If browsed saplings, killed calves or eaten young would later have acted on others or been food, the total effects have to be split. For each species $i$ and pressure $k$ let $a_{ik}$ be the gross effect of the pressure on the log lifetime output, $\gamma_{ki}$ the lifetime contribution of a recruit to the pressure, and $Z_{kl}$ the gross effect of pressure $l$ on the classes that produce pressure $k$, all at the equilibrium. Proofs: [class-mortality.md](class-mortality.md).

| Result | Statement | Status |
|---|---|---|
| Theorem 1 | If $\rho(Z)<1$ and $\mathrm{diag}(q)-a(I-Z)^{-1}\gamma$ is a nonsingular M-matrix, the equilibrium is locally stable for every timing with these totals. If the block matrix with rows $(\mathrm{diag}(q),-a)$ and $(-\gamma,I-Z)$ is not an M-matrix, for example if $\rho(Z)>1$, or if $\rho(Z)<1$ and the matrix above is not an M-matrix, some life history with the same totals and the same equilibrium is unstable. Here $q_i=Q_i'(b_i^*)>0$. So the condition of Theorem E, with survival taken at the equilibrium and effects averaged over mothers, is the exact local limit for free timing | Proof.paper |
| Theorem 3 | Global criterion: upper and lower limits satisfy a doubled system. If it has only the trivial solution, every positive solution converges to the same equilibrium for every timing that keeps the order and sizes of the events in each life, provided solutions of the web and increasing iterates of the doubled system are bounded (for example Beverton-Holt contest without survival gains). For yearly classes any other solution of the doubled system is an alternating solution of the web for some timing, possibly with a missing year class | Proof.paper |
| Example 5 | Local stability for every timing does not imply global stability: a predator-prey web satisfies the criterion, but also has an attracting two-year alternation in which every second year class of the prey is missing | Proof.paper |
| Theorem 4 | If every kill moves reproductive value from prey to predator at a constant rate, through the survival of the predator, and fertility does not depend on food, a Lyapunov functional is nonincreasing for every strength of the interaction. With strictly increasing $Q_i$ and births spread over ages with a bounded density, births converge to the positive equilibrium for every solution that is bounded and bounded away from 0 | Proof.paper |
| Theorem 6 | Local and global criterion coincide in three cases. (i) Predator and prey with $Q_i(b)=q_ib$ and food that raises fertility, if all prey that serve as food have suffered the same positive share of the total loss. (ii) Cannibalism with $Q(b)=qb$ and one acting stage after such a loss. (iii) One species with Beverton-Holt contest and losses between cohorts that do not change the survival of the acting classes. In all cases total losses, and in (i) gains, are the same for all mothers | Proof.paper |

Consequences, for contest $Q_i(b)=q_ib$, fixed totals and fixed equilibrium, with food that raises fertility. Limit means: strictly below, locally stable for every timing with these totals and this $p$; strictly above, unstable for some. Let $s_i=q_ib_i^*$. Draw one age from the loss rates per unit pressure of the victim and, independently, one from the ages at which it acts or serves as food (weighted by survival at the equilibrium). Then $p$ is the probability that the first is lower. All losses fall before the first breeding. If food raises the survival of the predator before it hunts, the limits are lower.

- **Predator and prey:** the limit for the product of burden and gain is $q_1q_2/(1+ps_1)$. Killing prey after they have served as food ($p=0$) gives back the bound $q_1q_2$.
- **Cannibalism:** the limit for total loss times pressure per recruit is $q/(1+ps)$.
- **Tree, browser, predator:** the condition is $p_2s_2x_2<1$ and $x_1(1+p_1s_1)(1+p_3s_2R)+R<1$ with $R=x_2/(1-p_2s_2x_2)$. Here $p_1$ compares browsing with the age at which trees serve as food, $p_2$ predation with the age at which browsers serve as food, and $p_3$ predation with the age at which browsers browse. Predation of calves before they browse ($p_3=1$) is worse than predation of browsers that have finished browsing ($p_3=0$), at equal totals, equilibrium, $p_1$ and $p_2$.
- **Which age is culled:** in the predator-prey webs of Theorem 6 (i), a constant cull of predators after their last hunting age and before they breed always moves the web towards instability, as long as the predator persists. In one example $\Psi$, the product of burden and gain times $(1+ps_1)/(q_1q_2)$ (limit 1), rises from 0.40 to 1.35, while the same cull of predators before they hunt gives 0.86. For culls of young animals there is no general direction. If the interactions themselves kill no classes that go on to act (the class of Theorem A), culling animals past their last acting age and before breeding lowers the growth rate but does not change whether the web is harmless. An earlier cull of equal strength can create harmlessness and cannot destroy it.

## Setting

With $b_i(t)$ the recruits per unit time, the potential offspring are $B_i(t)=e^{r_i}\int\varphi_i(da)\,b_i(t-a)\,e^{\Lambda_i(t,a)}$, where $\varphi_i$ is any probability distribution of the ages at reproduction, and $\Lambda_i$ is linear in the past recruits of all species with arbitrary lags. Recruitment solves $b_ie^{Q_i(b_i)}=B_i$ with $Q_i$ of slope at least $q_i$. Every strictly increasing recruitment curve whose survival fraction falls with density, from a finite positive limit at low density, can be written as $be^{Q(b)}=B$ with $Q$ nondecreasing (the limit is absorbed in $r_i$). The assumption that the slope of $Q_i$ is at least $q_i>0$ is an additional condition. Beverton-Holt with capacity $K_i$ satisfies it with $q_i=1/K_i$.

The exact criterion covers interactions that act on fertility, on survival before recruitment, or on survival after the last age at which the victim itself acts on any species, its own included. Being food for a predator counts as acting. All pressures must be proportional to past recruits: a predator whose gain comes from prey that it removes over a range of ages, or before recruitment, is in general outside this class. If the total burden depends on the age of the mother, the criterion with the largest burden over these ages is sufficient. If predators kill young prey that would later have fed predators, $\Lambda_i$ is no longer linear, and Theorem E and [class-mortality.md](class-mortality.md) apply. In one example the true limit for the product of the two links is $1/2$, where the direct effects alone would suggest 1.

## Scope

- Global convergence with overcompensation, Allee effects, satiation of predators and density-dependent maturation are not covered. With mortality of classes that go on to act, a general test for uniqueness of the doubled system is available only through Theorem E and Theorem 6.
- A state in which a year class is missing is not a positive solution. Whether positive solutions approach it has to be checked in each case, as in Example 5.
- If food consists of the killed prey themselves, the condition of Theorem 1 is sufficient. The limit for $p=1$ is approached when nearly all kills happen at ages where they give little food, and a few later kills give nearly all of it, so the food value per kill must be free to vary strongly with age.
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
- `persistence_sim.py`, `persistence_check.py`, `persistence_culling.py`, for [coexistence.md](coexistence.md): averages and persistence of chains, pairs and three competitors, the example with a lost year class, and the presence of a top predator at 15 fixed levels of extra mortality.
- `culling_check.py`, `culling_pairs.py`, for [culling.md](culling.md): the upper bound and the converse on random webs of one to three species, and two pairs in which time-varying culls win.
- `two_year_pulses.py`, `two_year_examples.py`, for [two-year-pulses.md](two-year-pulses.md): the best two-year pulses against births of period up to 6 with free lags in random pairs and of period 4 in random rings, the thresholds of the example, and a check that the model with the shares of a best pulse returns this pulse.
- `all_webs.py`, for [all-webs.md](all-webs.md): births of period up to 8 with free lags against the best two-year pulse, in the examples of the page and in random webs of one to four species with any number of influences.
- `food_species.py`, for [food-species.md](food-species.md): the bound $W$, the best constant cull and the best admissible two-year pulse for the examples of the page.
- `several_ages.py`, for [several-ages.md](several-ages.md): small pulses with odd periods, the examples of the page, and random checks of its inequalities.
- `holding.py`, for [holding-the-cull.md](holding-the-cull.md): the rule with and without errors on random webs, the examples of the page, and averages under fixed shares.
- `three_species_check.py`, for [three-species.md](three-species.md): the threshold example, averages of predator-prey pairs over random life histories, and the invasion conditions at equilibria for random webs with two mutually excluding species (none passes them all).

## Persistence without stability

Communities that fail the criterion can fluctuate, and may still keep all their species. The page [coexistence.md](coexistence.md) treats this question for the class of Theorem A with contest $Q_i(b)=q_ib$, with all ages and lags below some finite bound, which may be arbitrarily large. Let $C_{ij}$ be the net total effect of species $j$ on species $i$ (gains minus burdens), and assume that $\mathrm{diag}(q)$ minus the matrix of gains is a nonsingular M-matrix. This holds for every web in which gains go only up the web. *Permanent* means that births of all species finally stay above a positive bound, the same for all starts with all species present; it may depend on the life history.

| Result | Statement | Status |
|---|---|---|
| Averages | For every life history and every bounded positive solution, each limit $\bar x$ of the time averages of births satisfies $(\mathrm{diag}(q)-C)\bar x=r+J$ with $J\ge0$. If every species reproduces at one age only and births stay bounded away from 0, then $J=0$, also in cycles and chaos | Proof.paper |
| Food chains | Let no consumer be able to live without its food ($r_k<0$ for every species above the first), and let only neighbours in the chain affect each other. If the equilibrium value of the top species is positive, its long-run average is at least that value for every life history and every positive solution, and the averages of all species below have positive lower bounds that depend only on $r$, $q$ and the totals. In yearly time the chain is permanent for all life histories in which the breeding ages of each species have greatest common divisor 1 (breeding at age 1 only is included) exactly if that value is positive | Proof.paper |
| Two species | In yearly time, with $q_i$ above the total effect (gains plus burdens) of a species on its own other cohorts: if each species can invade the other at equilibrium, the pair is permanent for every life history in which the breeding ages of each species have greatest common divisor 1. If one invasion rate is negative, some positive starts lose that species, for every life history | Proof.paper |
| General webs | In yearly time: if finitely many strict linear inequalities, with coefficients computed from $r$, $q$ and the totals, have a common positive solution, the web is permanent for every life history in which the breeding ages of each species have greatest common divisor 1 | Proof.paper |

If the equilibrium value of the top species is negative, there are chains in which some life histories still keep it from some starts. In one example, with prey and predator breeding at age 2, one of the two year classes of both its prey and the species below dies out, averages move from $(1.25,0.25)$ to $(1,0.5)$, and the top predator survives although it could not invade the equilibrium.

**Three species.** The page [three-species.md](three-species.md) asks for which totals three species persist for every life history, in yearly time and with breeding ages of each species that have greatest common divisor 1. As above, $\mathrm{diag}(q)$ minus the matrix of gains is assumed to be a nonsingular M-matrix. The first row of the table also assumes that no species affects its own other cohorts, that each species has effects of one sign on each other species, and that no growth rate, alone or at the equilibrium of a single other species, is 0.

| Result | Statement | Status |
|---|---|---|
| Three species | Permanence for every life history is decided, up to equality, by conditions on single species, pairs and one cycle. They are those of the Lotka-Volterra system without age classes, except for a coexisting predator and prey with burden times gain at least $q_iq_j$, where the set of averages reachable by the pair enters | Proof.paper |
| Strong predator-prey pairs | Bounds on the averages of the pair for all life histories and, in an explicit range of parameters, the exact threshold for a third species that suffers from the pair without affecting it. It differs from the threshold at equilibrium | Proof.paper |
| Any number of species | If a set of species can have averages at which all absent species have negative growth rates, some life history has starts with all species present that lose these absent species | Proof.paper |

## Constant or time-varying culling

The page [culling.md](culling.md) asks whether a cull that varies in time (pulses, rotation, feedback) can have a larger long-run average yield than the best constant cull at its equilibrium. Culls may select species and ages, but must not hit animals that still act on others; there are prices $p_i$ and no costs. The contest is $Q_i(b)=q_ib$, the effects on a species do not depend on the age of the mother, and births are bounded. Let $w_i$ be the price times the share of animals left to breed under the best constant cull (for one breeding age per species and species that are partly culled; the page treats the other cases with shadow prices).

| Result | Statement | Status |
|---|---|---|
| Upper bound | If $\mathrm{diag}(w)H+H^{\top}\mathrm{diag}(w)$ is positive semidefinite and the first-order conditions hold, no time-varying cull has a larger average yield, whatever the lags of the interactions | Proof.paper |
| Converse | Near an interior best constant cull, in yearly time with one breeding age per species, there is a local condition, slightly weaker than the one above and exact up to its boundary case. If it holds strictly, all small pulses lose. If it fails, a small two-year pulse wins for some timing | Proof.paper |
| One species, one breeding age | Constant culling is optimal for every timing if and only if limitation within a cohort is at least the gross effect between cohorts, $q\ge g$ (with $r>0$ and $q$ above the net effect) | Proof.paper |
| Weak growth | For $r=\varepsilon\rho$ with small $\varepsilon$, one breeding age per species, an interior optimum and a positive definite symmetric part of $\mathrm{diag}(p)(\mathrm{diag}(q)-C)$, with $C$ the net effects (gains minus burdens): constant culling is optimal for every timing if the symmetric part of $\mathrm{diag}(p)H$ is positive definite, and not if it has a negative eigenvalue | Proof.paper |

Prices matter: a harmless web can yield more under a time-varying cull. In one harmless pair, removing every second year class once and then culling at constant shares yields 13 % more than the best constant cull at its equilibrium, for one timing of the interactions.

**Two years suffice.** The page [two-year-pulses.md](two-year-pulses.md) treats webs in which each species breeds at one age, is culled only just before breeding, and is acted on by at most one species, possibly by its own cohorts. In loops that consist of gains only, the product of the gains is assumed to be below the product of the self-limitations. The page [all-webs.md](all-webs.md) extends the test to any number of influences per species, with the assumption that $\mathrm{diag}(q)$ minus the matrix of gains is a nonsingular M-matrix.

| Result | Statement | Status |
|---|---|---|
| Two-year test | No cull yields more on average, for any timing, than the best value $V$ of an explicit function of births in two alternating years. So constant culling is optimal for every timing if $V$ is the yield of the best constant cull. If lags and breeding ages of two years are allowed, the converse holds, and $V$ is the exact supremum, if some best pulse needs no more parents than were born; this is always so if no species gains from another one or from its own cohorts | Proof.paper |
| Any number of influences | The two-year test holds, with the same condition for exactness, if any number of species act on each species. For webs of burdens only, such as any number of competitors, $V$ is always the exact supremum. If the species split into two groups with gains only within a group and burdens only between them, $V$ is attained by a constant | Proof.paper |
| Competitors | For two species that burden each other, without effects between cohorts of the same species, the best constant cull is optimal for every timing | Proof.paper |
| Predator and prey | The test is an inequality in two real numbers, exact under the condition of the first row. In an example constant culling is optimal for every timing up to a burden of 1.894; beyond it a cull that keeps predators only in every second year class yields more for some timing | Proof.paper; numbers of the example: Empirical.computed |
| Prey that limits the cull | The page [food-species.md](food-species.md) gives a smaller bound $W\le V$, in which each recruit has a value that depends on the size of its year class; for the webs of [two-year-pulses.md](two-year-pulses.md). For a predator and its prey, with lags and breeding ages of two years allowed, $W$ is the largest average yield of mixtures of two-year pulses in which the parents needed by the prey are dominated by its births in the increasing convex order. It is the exact supremum if this maximum is attained by a single pulse that is constant, has a year without births of one of the two species, or needs no more parents of the prey than were born. A value per recruit that does not depend on the year class can give a strictly larger bound, as in a computed example on the page | Proof.paper; numbers of the examples: Empirical.computed |
| Several breeding ages | The page [several-ages.md](several-ages.md) treats species with a fixed share of births at each of several ages. The two-year bound extends to them, with a shadow price of offspring. For one species with $q$ above the net effect between cohorts, a positive best constant yield and lags of one and two years allowed, in yearly time, constant culling is optimal for every timing if and only if $q\ge g$, unless the best constant cull takes every animal at one point of life. In that case it can be optimal for every history although $q<g$ | Proof.paper; numbers of the examples: Empirical.computed |
| Holding a best cull | The page [holding-the-cull.md](holding-the-cull.md), in yearly time with one breeding age per species and with the assumption on the gains of [all-webs.md](all-webs.md): leaving the parents needed for the target births, and culling none if there are too few animals, reaches every periodic target whose shares left to breed are at most one from exactly the starts in which the year classes it uses are present, for every timing. Repeating the shares of a best constant cull, with no reaction to the state, gives at least its yield on average, and repeating those of a best two-year pulse with shares of at most one gives exactly $V$, for the timing for which $V$ is exact; numbers can fall very low on the way | Proof.paper; numbers of the examples: Empirical.computed |

## Relation to known results

For Lotka-Volterra equations with instantaneous self-limitation and delays between the species, weak diagonal dominance characterizes stability for all delays [1], with extensions to distributed delays, extinctions and all signs of the interactions [2, 3]. For multispecies difference equations with maturation delays a sufficient condition for local stability that depends on the delays only through survival is given in [4]. As described in [4], the results of [5] carry local and global stability of a multispecies system with one maturation delay per species over from the system without delays. For two species with strong enough self-regulation, delays in the other interactions cannot destabilize [10]. Linear difference equations with independent delays are treated in [6], and delay-independent stability of linear difference equations with delays off the diagonal is characterized in [14], with an application to a discrete Lotka-Volterra equation. For one semelparous species the comparison of competition within and between classes decides stability near the extinction threshold [7]. For biennials, either coexistence of the year classes or a two-year cycle with a single year class is found, depending on impact and sensitivity of the age classes [15, 16]. Conditions under which age or stage structure has no effect at all are discussed in [9]. The methods here follow this line. For mixed monotone systems, doubled systems give sufficient conditions for global stability [11, 17]; Volterra-type functionals for age-structured predator-prey models are used in [12, 13]. To our knowledge new are global convergence inside the criterion, with a matching instability result outside it, for communities with arbitrary life histories in the class above, the opposite roles of the two kinds of self-limitation in webs, Theorems C and D, and, for mortality of classes that act on others, the exact local criterion at fixed totals, the converse for the doubled system, the condition on reproductive value and the effect of culling by age.

For persistence, average Lyapunov functions [18], invasion rates of structured populations [19, 20, 21] and results on harmless delays for permanence [22, 23, 24] are the closest results, together with work on year classes of interacting species that breed once [25, 26]; [coexistence.md](coexistence.md) states the relation. That time averages equal the equilibrium in persistent Lotka-Volterra systems is a classical law of Volterra. For culling, optimality of policies with a constant escapement for one species with a concave stock-recruitment curve [27] and pulse and periodic fishing in age-structured fisheries [28, 34] are the closest results; [culling.md](culling.md) states the relation. For Lotka-Volterra equations without age classes, sign structures that guarantee permanence whenever a positive equilibrium exists are characterized for up to three species [30].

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
14. D. T. Do, T. S. Doan, V. C. Le. A characterization of delay independent stability for linear off-diagonal delay difference equations. Systems & Control Letters (2022). doi:10.1016/j.sysconle.2022.105428
15. N. V. Davydova, O. Diekmann, S. A. van Gils. Year class coexistence or competitive exclusion for strict biennials? J. Math. Biol. 46 (2003), 95-131. doi:10.1007/s00285-002-0167-5
16. O. Diekmann, N. V. Davydova, S. A. van Gils. On a boom and bust year class cycle. J. Difference Equ. Appl. (2005). doi:10.1080/10236190412331335409
17. H. L. Smith. Global stability for mixed monotone systems. J. Difference Equ. Appl. 14 (2008), 1159-1164. doi:10.1080/10236190802332126
18. J. Hofbauer, V. Hutson, W. Jansen. Coexistence for systems governed by difference equations of Lotka-Volterra type. J. Math. Biol. 25 (1987), 553-570. doi:10.1007/BF00276199
19. J. Hofbauer, S. J. Schreiber. Robust permanence for interacting structured populations. J. Differential Equations (2010). doi:10.1016/j.jde.2009.11.010
20. S. Patel, S. J. Schreiber. Robust permanence for ecological equations with internal and external feedbacks. J. Math. Biol. (2018). doi:10.1007/s00285-017-1187-5
21. J. Hofbauer, S. J. Schreiber. Permanence via invasion graphs: incorporating community assembly into modern coexistence theory. J. Math. Biol. 85 (2022), 54. doi:10.1007/s00285-022-01815-2
22. Y. Saito, W. Ma, T. Hara. A necessary and sufficient condition for permanence of a Lotka-Volterra discrete system with delays. J. Math. Anal. Appl. 256 (2001), 162-174. doi:10.1006/jmaa.2000.7303
23. Y. Saito, T. Hara, W. Ma. Harmless delays for permanence and impersistence of a Lotka-Volterra discrete predator-prey system. Nonlinear Analysis 50 (2002), 703-715. doi:10.1016/S0362-546X(01)00778-7
24. S. Liu, L. Chen, R. P. Agarwal. Harmless and profitless delays in discrete competitive Lotka-Volterra systems. Applicable Analysis (2004). doi:10.1080/00036810310001643202
25. R. Kon. Age-structured Lotka-Volterra equations for multiple semelparous populations. SIAM J. Appl. Math. (2011). doi:10.1137/100794262
26. R. Kon. Permanence induced by life-cycle resonances: the periodical cicada problem. J. Biol. Dynamics (2011). doi:10.1080/17513758.2011.594098
27. W. J. Reed. Optimal escapement levels in stochastic and deterministic harvesting models. J. Environmental Economics and Management 6 (1979), 350-363. doi:10.1016/0095-0696(79)90014-7
28. O. Tahvonen. Economics of harvesting age-structured fish populations. J. Environmental Economics and Management (2009). doi:10.1016/j.jeem.2009.02.001
29. D. Ruelle. Characteristic exponents and invariant manifolds in Hilbert space. Ann. of Math. 115 (1982), 243-290. doi:10.2307/1971392
30. J. Hofbauer, R. Kon, Y. Saito. Qualitative permanence of Lotka-Volterra equations. J. Math. Biol. 57 (2008), 863-881. doi:10.1007/s00285-008-0192-0
31. J. Benhabib, K. Nishimura. Competitive equilibrium cycles. J. Economic Theory 35 (1985), 284-306.
32. A.-A. Yakubu, M. J. Fogarty. Periodic versus constant harvesting of discretely reproducing fish populations. J. Biological Dynamics (2009). doi:10.1080/17513750802454961
33. A. K. Supriatna, H. P. Possingham. Optimal harvesting for a predator-prey metapopulation. Bull. Math. Biol. (1998). doi:10.1006/bulm.1997.0005
34. A. O. Belyakov, V. M. Veliov. Constant versus periodic fishing: age structured optimal control approach. Math. Model. Nat. Phenom. (2014). doi:10.1051/mmnp/20149403
35. A. Farcas, A. G. Rossberg. Maximum sustainable yield from interacting fish stocks in an uncertain world: two policy choices and underlying trade-offs. ICES J. Marine Science (2016). doi:10.1093/icesjms/fsw113
36. E. Braverman, D. Franco. Stabilization of structured populations via vector target-oriented control. Bull. Math. Biol. (2017). doi:10.1007/s11538-017-0305-2
