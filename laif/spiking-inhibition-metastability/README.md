# Memoryless extinction in a spiking network with inhibitory neurons

28 December 2026

Networks of spiking neurons can stay active for a very long time and then fall silent at a moment that cannot be predicted. For several models this is a theorem: the extinction time, divided by its mean, is asymptotically exponential. According to the survey [1] (Section 5) all rigorous results of this kind assume that every neuron excites the others, whereas about 20% of the neurons of a biological network are inhibitory. This page proves the memoryless law for the model on the complete graph [2] when a fixed fraction of the neurons is inhibitory and excitation outweighs inhibition (ap > bq). For starts in which all neurons have the same fixed potential it also gives the exact strength of inhibition up to which activity can last.

## Model

- N neurons, a fraction p excitatory and q = 1 − p inhibitory. Neuron i has a potential U_i, a real number.
- A neuron with U_i > 0 is active and spikes at rate 1. Its potential is then set to 0, and the potential of every other neuron changes by +a if the spiking neuron is excitatory and by −b if it is inhibitory (a, b > 0).
- Every neuron also loses its potential (is set to 0) at rate γ > 0.
- τ is the first time at which no neuron is active.

## Results

**1. Memoryless extinction.** Let ap > bq. For N → ∞, τ/E τ converges in law to an exponential variable with mean 1, uniformly over all starting states in which all but at most κN neurons have a potential of at least θN, where κ, θ > 0 are constants that depend only on p, a, b, γ. For these starts E τ grows exponentially in N. For N large, from every starting state the network reaches such a state or falls silent within time N⁴, except with probability e^(−N).

**2. The condition is sharp for equal starts.** Let all neurons start with the same fixed potential u > 0.
- If ap ≤ bq, the network falls silent within a time of order 1/N, with probability tending to 1 (N τ converges in law to a finite random time).
- If ap > bq, it falls silent at once with probability about ρ(u), and otherwise has the long memoryless lifetime of result 1. Here ρ(u) is the probability that a random walk with steps +a (probability p) and −b (probability q) ever reaches −u or less. For a = b, ρ(u) = (q/p)^⌈u/a⌉.

So with 20% inhibitory neurons and such a start, long activity is possible exactly if b < 4a, for every leak rate γ. The same balance point is known from mean-field calculations for related models in discrete time with a gradual firing function, in the limit of a steep function [3, 4].

**3. Inhibition shortens the lifetime exponentially.** For the starting states of result 1: without inhibition log E τ grows like N log((1+γ)/γ). With q > 0, ap > bq and r = 1/(1+γ),

lim sup (1/N) log E τ ≤ J = max over s ≥ 0 of [ −p log(1 − r + r e^(−as)) − q log(1 − r + r e^(bs)) ],

and J < p log((1+γ)/γ). As ap − bq → 0 with a, b, γ fixed, J behaves like (ap − bq)²/(2γ(a²p + b²q)).

**4. Better bounds for the growth rate.** Let 0 < q < 1 and ap > bq, and start as in result 1. The formulas for γ_c, J₂ and L are in Section 1 of [`proofs/RATE.md`](proofs/RATE.md).
- *Weak leakage.* J is not the exact rate if γ is below an explicit threshold γ_c, which is 1 for a = b: then lim sup (1/N) log E τ ≤ J₂ < J, with an explicit J₂. As γ → 0, J tends to infinity while J₂ stays bounded. For γ < γ_c the network can fall silent more cheaply in two phases than by the strategy behind J. First the sum of all inputs sent so far rises very slightly for a time T, so that all neurons that spike or leak in this time are reset at almost the same level of this sum. Then it falls very slightly, which makes all of these neurons inactive together; the others become inactive at their next spike or leak.
- *Every leak rate.* lim inf (1/N) log E τ ≥ L with an explicit L > 0.
- *Strong leakage.* Let N → ∞ first and then γ → ∞. The lim inf and the lim sup over N of γ · (1/N) log E τ both tend to max over s ≥ 0 of [p(1 − e^(−as)) − q(e^(bs) − 1)], which is 1 − 2√(pq) for a = b. γJ has the same limit, so J is asymptotically sharp.

| p = 0.8, a = b = 1 | γ = 0.01 | γ = 0.1 | γ = 0.3 | γ = 0.7 | γ = 1.3 |
|---|---|---|---|---|---|
| J | 2.324 | 1.027 | 0.530 | 0.267 | 0.151 |
| J₂ | 0.774 | 0.644 | 0.456 | 0.265 | 0.151 |
| L | 0.036 | 0.032 | 0.025 | 0.018 | 0.013 |

J and J₂ are upper bounds (rounded up), L is a lower bound (rounded down). At γ = 1.3 the computed J₂ equals J.

Proofs: [`proofs/PROOFS.md`](proofs/PROOFS.md) for results 1 to 3, [`proofs/RATE.md`](proofs/RATE.md) for result 4.

## Checks

`python sim/check.py main`, `rate` and `is` (NumPy, SciPy, Numba, one core, under a minute each) simulate the network.

- Memoryless law, 20% inhibitory, a = b = 1, γ = 2: the largest distance between the distribution of τ/E τ and the exponential law falls from 0.219 at N = 10 to 0.030 at N = 50.
- Early silence from u = 1, a = b = 1, γ = 0.5, N = 400: the simulated probability of silence before time 20 is 0.240 for p = 0.8 (ρ = 0.250), 0.651 for p = 0.6 (ρ = 0.667), and 1 for p = 0.5 and p = 0.4.
- Growth rate, p = 0.7, γ = 2, J = 0.0416: for N ≤ 140 the simulated slopes of log E τ lie between 0.041 and 0.058, so mostly above J. The bound concerns N → ∞. For the probability P of falling silent in one excursion from a typical state, importance sampling gives the estimated upper bounds 0.0638, 0.0571, 0.0491, 0.0450 for −(1/N) log P at N = 10³, 10⁴, 10⁵, 10⁶, which decrease towards J.
- Two-phase bound: `python sim/rate_bounds.py` computes J, J₂, L and γ_c, and `python sim/rate_check.py` tests the identities behind them. For the probability P of falling silent within time 60 from a state with all neurons active (p = 0.8, a = b = 1), importance sampling with `python sim/rate_is.py 0.8 γ` gives estimated upper bounds for −(1/N) log P. With the two-phase strategy they are below J for γ = 0.3 (0.503 at N = 10⁵, 0.483 at N = 10⁶, J ≈ 0.529) and for γ = 0.2 (0.596 at N = 10⁶, J ≈ 0.695). These are single runs, at N = 10⁵ the best over a small grid of tilts. For γ = 0.1 the estimates stay above J up to N = 10⁵.

## Scope

- Complete graph, threshold activation, weights that depend only on the type of the sending neuron. Potentials may become negative; a variant in which inhibition cannot push a potential below 0 is not covered.
- The results are limits for N → ∞, with p, a, b, γ fixed; limits in γ or ap − bq are taken after N → ∞. With inhibition, the exact growth rate is not determined for any fixed γ; in all computed cases L is well below J₂.
- For ap ≤ bq fast extinction is proved for starts with equal fixed potentials.
- The proofs are written proofs, not machine-checked.

## References

[1] M. André, K. de S. Laxa. The Pathwise Approach to Metastability and its Applications to Galves-Löcherbach Models. arXiv:2607.05652.

[2] M. André, L. Planche. The effect of graph connectivity on metastability in a stochastic system of spiking neurons. Stochastic Processes and their Applications 131, 2021. arXiv:1910.00055.

[3] M. Girardi-Schappo, L. Brochini, A. A. Costa, T. T. A. Carvalho, O. Kinouchi. Self-organized critical balanced networks: a unified framework. arXiv:1906.05624, 2019.

[4] G. Menesse, O. Kinouchi. Less is different: Why sparse networks with inhibition differ from complete graphs. Physical Review E 108, 024315, 2023. arXiv:2302.07927.

## Use of AI

The results, proofs and tests were produced with Claude Opus 5.6.
