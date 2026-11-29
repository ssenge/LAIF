# The browsing trap: collapse and recovery densities of browsers for tree regeneration

Written 25 Nov 2026.

**Setting.** A tree species has canopy share C and saplings in k height classes. Seeds fall on the free space
1 − C and enter class 1. Saplings advance at rate g, die at the background rate m, and escape from class k into the
canopy (efficiency e). The canopy dies at rate m_C. Browsers at density D have a Type II functional response, so the
per-sapling browse rate is φ = aD/(1 + a h N), with N the browsable saplings. Browsed saplings die at rate μφ. With
several tree species, each species has its own rates and a palatability π_i, and the browsers share their time over
all saplings.

Satiation of browsers creates an Allee effect: more saplings dilute the browsing per sapling. Allee effects driven
by satiated consumers are known [1], and a "browse trap" for plants held in small stages by browsers is described
in [2]. Here the densities at which regeneration collapses and recovers are given exactly.

## Results

| | Problem | Previous best bound | This folder | Status |
|---|---|---|---|---|
| Thm 1 | Browser densities of collapse and recovery of a tree species with k height classes | Allee effects from consumer satiation [1]; browse trap described in [2] | The equilibria form the explicit curve D(C). Recovery from the empty state needs D < D_r = ((e f g^k/m_C)^{1/k} − g − m)/(μ a), independent of the satiation h. The established state collapses at D_c = max_C D(C). Both states are stable for D_r < D < D_c, and the gap D_c − D_r grows with h | Lean: the branch equations and the recovery density. Claim: the fold and the bistability (stability of the positive branch: numerical). Numerical: ODE runs confirm both states |
| Thm 2 | Which tree species wins under browsing, and at which browser densities the composition changes | Resource-ratio theory for competition for shared factors [3] | With t = s^{1/k} (s the free space), each species has a straight invasion line in (t, Ψ). Species j invades a monoculture of i iff (A_j − A_i) t_i > B_j − B_i. Four regimes (exclusion either way, mutual invasion, alternative compositions) with explicit switch densities D_i(1 − t*^k) | Lean: parts 1 to 3 (invasion lines, criterion, regimes). Claim: part 4. Numerical: the invasion sign matches ODE runs in all tested cases, and the outcome changes at the predicted density whenever the crossing lies on the stable part of the branch |
| Prop. 1 | Effect of browsing that varies over decades at the same mean browser density | Fluctuation-dependent competition through nonlinear responses [4] | The species with the larger R_i E[P_i(D)] wins; the escape probability P_i is convex in D, and variability favours the species with the larger browsing share of its exit rate. In an example, constant browsing gives an unpalatable canopy and two-state browsing with the same mean a palatable one | Claim (time-scale limit). Numerical: ODE runs confirm the predicted winner in all tested cases |
| Obs. 1 | Composition with several tree species | | At the same browser density the final canopy can be a palatable species alone or an unpalatable species alone, depending on the initial state | Numerical |

## Statement

Write κ = m_C/(e f g^k) and O*(C) = ((1 − C)/κ)^{1/k}.

**Theorem 1 (Claim).** The positive equilibria are exactly the points (C, D(C)) with O*(C) ≥ g + m, where

D(C) = φ(C)(1 + a h N(C))/a,  φ(C) = (O*(C) − g − m)/μ,  N(C) = f C (1 − C)/O*(C) · Σ_{c=0}^{k−1} (g/O*(C))^c.

The empty state is stable for D > D_r = D(0+), and the positive branch exists up to D_c = max D(C). When D(C)
rises from C = 0, the branch folds back, so for D in (D_r, D_c) the stable empty state coexists with a positive
equilibrium. In the ODE runs this positive equilibrium is stable.

*Proof sketch.* At equilibrium each class has the same exit rate O = g + m + μφ. So n_c = n_1 (g/O)^{c−1}, and
n_1 = fC(1 − C)/O. Recruitment balance e g n_k = m_C C gives O = O*(C). Given C, this fixes φ, then N, and
then D from the functional response. The empty state has invasion rate e f g^k / (g + m + μ a D)^k − m_C, whose sign
change gives D_r. ∎

**Reading.** A species lost at browser density D_c returns only below D_r. Satiation (large h) does not change D_r,
but it raises D_c. The return of a lost species therefore needs a much lower browser density than the density at
which it was lost.

**Several species.** Let all species have k height classes, and write s = 1 − Σ C_i for the free space, t = s^{1/k}, and
Ψ = a D/(1 + a h Σ_j π_j N_j) for the satiated browse level, so that φ_i = π_i Ψ. Put

A_i = (e f_i g_i^k / m_{C,i})^{1/k} / π_i,  B_i = (g_i + m)/π_i.

**Theorem 2 (Claim).**
1. A rare species i grows exactly when A_i t − B_i > μ Ψ. A monoculture of species i lies on its own line,
   μ Ψ = A_i t_i − B_i. So species j invades it if and only if (A_j − A_i) t_i > B_j − B_i.
2. Two lines cross at most once, at t* = (B_j − B_i)/(A_j − A_i). Generically no three lines meet, so no three
   species have a common equilibrium.
3. Let A_j > A_i and 0 < t* < 1. Then j invades i iff t_i > t*, and i invades j iff t_j < t*. This gives four regimes:
   j excludes i (t_i, t_j > t*), i excludes j (t_i, t_j < t*), mutual invasion (t_i > t* > t_j), and alternative
   compositions decided by the initial state (t_i < t* < t_j).
4. On the part of the branch of species i where D(C) decreases, t_i increases with D. Its invasion status therefore
   changes exactly at the switch density D_i(1 − t*^k), with D_i the branch function of Theorem 1 for species i.

*Proof sketch.* A rare species does not change Ψ or s. Its reproduction number is e f_i g_i^k s/(m_{C,i} O_i^k) with
O_i = g_i + m + μ π_i Ψ, as in Theorem 1. It exceeds 1 iff O_i < (s/κ_i)^{1/k}, which is the line inequality. The rest
is the geometry of two lines. ∎

**Reading.** The species with the steeper line (more recruitment per unit palatability) wins where the canopy is
open, which is where browsing is heavy. The other species wins under a closed canopy. Between the switch densities,
two species can coexist, or the same browser density can hold either species.

**Variable browsing.** Let the browser density D vary on a time scale that is long against the sapling passage
time and short against the canopy lifetime, with no satiation (h = 0). Each cohort then escapes with probability
P_i(D) = (g_i/(g_i + m + μ a π_i D))^k, and the canopy averages over cohorts.

**Proposition 1 (Claim).** In this limit the species with the larger R_i E[P_i(D)], R_i = e f_i/m_{C,i}, excludes the
other. To second order in the variance of D,

E[P_i(D)] = P_i(D̄) (1 + ½ k(k + 1) (μ a π_i/O_i)² Var D),  O_i = g_i + m + μ a π_i D̄,

so variable browsing at the same mean favours the species with the larger browsing share μ a π_i/O_i of its exit
rate, which is the more palatable one at equal growth.

In the example of `sim/variability.py`, constant browsing at D̄ = 0.6 gives a canopy of the unpalatable species, and
browsing that alternates between 0 and 2D̄ every 40 years gives a canopy of the palatable species.

## Scope

- One canopy compartment per species, a fixed browser density, and no seed input from outside the stand.
- The parameters in the scripts are illustrative and not calibrated to a forest.

## Scripts

- `sim/trap.py`: the ODE model for any number of tree species.
- `sim/branch.py`: the curve D(C), D_r and D_c for k = 1, 2, 4, 8 and three satiation levels. It asserts both stable
  states at a density between D_r and D_c.
- `sim/ratio.py`: two species with random parameters. It asserts the invasion criterion of Theorem 2 against ODE
  runs, and the change of outcome at the switch density.
- `sim/variability.py`: Proposition 1. It asserts the reversal of the winner in the example and the predicted
  winner for random pairs, against ODE runs with two-state browsing.
- `sim/multi.py`: three species of different palatability. It asserts the two compositions at the same density.

## Lean

`lean/BrowsingTrap/Branch.lean`, built against Mathlib, standard axioms only (`lean/axioms.txt`):
- `class_formula`: at equilibrium, n_c = f C (1 − C) g^c / O^{c+1} for every height class c < k.
- `branch_exit_rate`: for C > 0, e f g^k (1 − C) = m_C O^k, so the exit rate is O*(C).
- `branch_saplings`: N = f C (1 − C)/O · Σ_{c<k} (g/O)^c.
- `branch_density`: φ = (O − g − m)/μ and D = φ (1 + a h N)/a.
- `recovery_threshold`: the invasion rate of the empty state is negative exactly when D > D_r, for every k ≥ 1; the
  satiation h does not enter.
`lean/BrowsingTrap/Ratio.lean` (Theorem 2, parts 1 to 3):
- `grows_iff`, `grows_iff_line`: a rare species grows exactly when its exit rate is below the k-th root of R s,
  which is the line inequality.
- `invades_iff`: invasion of a monoculture iff (A_j − A_i) t_i > B_j − B_i.
- `regimes`, `crossing_unique`: the two invasion conditions in terms of t*, and at most one crossing of two lines.
- Non-vacuity: an equilibrium exists for concrete parameters, the recovery threshold is crossed in both directions,
  and both invasion regimes occur.

Not formalized: the fold of D(C), the stability of the two states, Proposition 1 and Observation 1.

## Use of AI

Claude Opus 5.5 (Anthropic) was used throughout this research: to explore approaches, to develop and check
proofs, to write the scripts, and to draft the text.

## References

1. J. C. Gascoigne, R. N. Lipcius. Allee effects driven by predation. J. Appl. Ecol. (2004).
   doi:10.1111/j.0021-8901.2004.00944.x.
2. A. Palmerlee, K. Vaughn, T. Young. Escaping the browse trap: patterns of natural blue oak regeneration in grazed
   landscapes. Rangeland Ecol. Manage. (2025). doi:10.1016/j.rama.2024.11.005.
3. D. Tilman. Resource Competition and Community Structure. Princeton University Press (1982).
4. P. Chesson. Multispecies competition in variable environments. Theor. Popul. Biol. (1994).
