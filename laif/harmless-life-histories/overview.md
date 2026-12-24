# Overview: stability, coexistence and culling for every life history

This page collects the main results of this folder. Exact statements, proofs and references are on the linked pages; the tables are in [README.md](README.md).

## The question

A community has any number of species, for example trees, browsers and predators. Its members are born in year classes (cohorts), survive, breed at certain ages, and help or harm other species and other cohorts of their own species at certain ages. The growth rates and the lifetime totals of these effects are fixed. The ages and time lags are free. Which statements about the community hold for **every** timing?

Besides the growth rates and, for culling, the prices, three quantities decide most of the answers:

- **q**: how strongly the members of one year class limit each other;
- **G**: the gross effects between year classes and species, gains plus burdens;
- **C**: the net effects, gains minus burdens.

G and C are matrices: row i, column j holds the effect of species j on species i, and the diagonal holds the effects of a species on its own other cohorts. Put H = diag(q) - G, where diag(q) has the values of q on its diagonal and zeros elsewhere. An M-matrix is, for matrices of this form, one with all principal minors nonnegative; it is nonsingular if its determinant is not zero. Roughly: limitation within year classes outweighs all other effects.

## Standing assumptions

- Members of the same year class compete at recruitment (contest), and survival falls with their number. The results on coexistence and culling take this effect as linear in the exponent: the survival factor is e^{-qb} for b recruits (linear contest). The first stability result also allows other increasing recruitment curves, if the limitation is everywhere at least as strong as q says.
- All other effects enter the exponent as well, are proportional to past births, and have the same total for mothers of every age. So the criteria do not cover predators that become satiated, or Allee effects of other forms.
- The interactions lower or raise fertility, survival before recruitment, or survival after the last age at which an animal itself acts on others (being food counts as acting). So they kill no recruited animal that would still have acted. The results on mortality of classes that still act are the exception.
- The environment is constant, except on [random-environments.md](random-environments.md) and for the errors and random births on [holding-the-cull.md](holding-the-cull.md) and [best-culls-attract.md](best-culls-attract.md). Space is not modelled.
- For culling: culls may select species and ages, but hit no animal that still acts on others or on its own cohorts. Species that breed at one age are culled just before breeding. Prices are positive and fixed, and there are no costs. The yield is the long-run average.

## What is proved

**Stability** ([proof.md](proof.md), [class-mortality.md](class-mortality.md))

- If H is a nonsingular M-matrix, then for all growth rates every solution with all year classes present converges to one equilibrium, which is the same for every life history. Species that cannot persist die out.
- If H is not an M-matrix, every equilibrium with all species is unstable for some life histories, among them all in which each species breeds once and the ages and lags are rationally independent (linear contest).
- So a predator that is limited only by its food is never stable for every life history. A food chain of any length, without effects between cohorts of the same species, is stable for every life history if the product of the two effects along each link is at most a quarter of the product of the two values of q.
- If animals are killed that would later have acted on others, there is a local criterion that is exact, up to equality, when the totals and the equilibrium are fixed and the timing is free. There is also a sufficient criterion for global convergence, and in three special cases the two coincide.

**Coexistence without stability** ([coexistence.md](coexistence.md), [three-species.md](three-species.md))

These results assume that the gains are not too strong: diag(q) minus the matrix of gains is a nonsingular M-matrix. This always holds if gains go only up the food web. Persistence is proved in yearly time, if the breeding ages of each species have no common divisor above 1. So a species that breeds at one age only must do so at age 1.

- Averages over time satisfy the equilibrium equations of a Lotka-Volterra system without age classes, up to a surplus that is never negative. The surplus is zero if each species breeds at one age and all births stay above a positive bound.
- A food chain in which no consumer can live without its food, and only neighbours affect each other, keeps all its species for every such life history exactly if the equilibrium value of the top species is positive.
- Two species, each with q above the total effect on its own other cohorts, persist together for every such life history if each can invade the other at equilibrium.
- For three species, persistence for every such life history is decided, up to equality, by conditions on single species, pairs and one cycle, if no species affects its own other cohorts and each effect has one sign. The conditions are explicit except for strongly coupled predator-prey pairs (burden times gain at least the product of the two values of q), where they involve the averages that the pair can reach.

**Culling** ([culling.md](culling.md), [two-year-pulses.md](two-year-pulses.md), [all-webs.md](all-webs.md), [food-species.md](food-species.md), [several-ages.md](several-ages.md), [holding-the-cull.md](holding-the-cull.md), [best-culls-attract.md](best-culls-attract.md), [random-environments.md](random-environments.md))

The question is whether a cull that varies in time can yield more than the best constant cull, for some timing.

- One species that breeds at one age, with positive growth rate and q above the net effect between cohorts: constant culling is best for every timing if and only if q is at least the gross effect between cohorts.
- Any number of species, each breeding at one age, with gains that are not too strong: no cull yields more than the best value of an explicit function of the births in two alternating years. For some timing this value is attained if a best such pulse needs no more parents than were born, and always if there are only burdens, as for competitors (lags and breeding ages of two years allowed).
- For a predator and its prey a smaller bound is exact in further cases.
- The two-year bound extends to species that breed at several ages, with the same limit on the gains. Constant culling can then be best from every start although q is below the gross effect. This is proved, under two explicit inequalities, for one species that burdens its own cohorts, first breeds at age 1, loses no value at this breeding and is best culled just after it.
- A stable community can still yield more under a cull that varies. In one example the gain is 13 %.
- For species that breed at one age, in yearly time and with gains that are not too strong, a simple rule steers the births to those of a best cull from every start in which the year classes used by that cull are present: leave the parents needed for the target births, and cull none if there are too few. For a best constant cull, or a best pulse that attains the two-year bound, leaving its shares unchanged already gives at least its yield on average, but numbers can fall very low on the way.
- In the same setting, repeating the shares of a best two-year pulse, if none of them exceeds one, brings the births back to it from every such start, if breeding ages and the lags of gains are even and the lags of burdens odd. The exception is a pulse inside a segment of equally good ones; then the births approach equally good pulses with the same shares, possibly different ones for groups of year classes that do not interact. A constant cull that is best for every timing, compared with all values of the two-year function, is not unstable for any timing. A stable one need not be best.
- Random growth rates (stationary, ergodic, bounded noise), in the same setting: a manager without a forecast of the growth factor, whose mean is 1, cannot exceed the two-year bound, for any timing. A manager who knows the noise can, up to a larger bound. For noise with mean zero in the growth rates, and if constant culling is best by a strict matrix criterion, the gain from knowing all births and all noise over repeating fixed shares is at most an explicit quadratic form in the standard deviations of the noise.

## Status

The statements above are Proof.paper: complete written proofs. The numbers of the culling examples, such as the 13 %, are Empirical.computed (numerical maximization), and the simulations of random communities on the linked pages are Empirical.simulated.

## Open

- An explicit global criterion for stability when animals are killed that would later have acted on others, beyond the three cases. The general criterion on [class-mortality.md](class-mortality.md) asks whether an auxiliary system has only one solution, and does not decide when another solution lacks a year class.
- Coexistence for four or more species, apart from food chains: the known sufficient and necessary conditions need not meet. For three species: which averages a strongly coupled predator-prey pair can reach.
- The largest yield when every best two-year pulse needs more parents of a food species than were born, outside the cases on [food-species.md](food-species.md).
- Several breeding ages, outside the cases on [several-ages.md](several-ages.md): the largest yield when odd and even ages occur together, and whether constant culling is best when q is below the gross effect and the best constant cull takes every animal at one point of life.
- The yield of culls that hit animals that still act, costs of effort, the exact largest yield in random environments when species or year classes affect each other, satiated predators, coexistence under other forms of competition, and space.
