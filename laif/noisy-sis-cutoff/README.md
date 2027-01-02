# Cutoff for the noisy SIS epidemic at every infection rate

Date: 2 January 2027

**Status.** Written proofs in [proofs/PROOFS.md](proofs/PROOFS.md), exact checks on small graphs in [sim/](sim/). Not formalized in Lean.

## Setting

Each vertex of a graph with n vertices is healthy or infected. An infected vertex recovers at rate κ. A healthy vertex becomes infected at rate a from outside, and at rate λ from each infected neighbour. The rates a, κ, λ > 0 are fixed and the degrees are at most Δ. Let D(t) be the total variation distance between the law at time t, started from the state x₀, and the stationary law. Let t_mix(ε) be the first time at which D(t) ≤ ε. There is cutoff from x₀ if t_mix(ε) and t_mix(1-ε) agree to first order for every fixed ε, and the difference of the two is the window.

In [1] the mixing time from the worst start is shown to be at most (log n + log(1/ε))/(a+κ-λΔ) if λΔ < a+κ. Cutoff with a bounded window is shown there if λ² times the sum of the squared degrees tends to 0, so λ has to vanish as n grows. The mixing time is then log n/(2(a+κ)) up to a bounded error.

In [2] it is shown that for every Markov process and every initial state the window is at most of order 1/γ, where γ is at least the Bakry-Émery curvature. So where the curvature of this model is positive, a bounded window is implied by [2]. On the cycles with 4 and 6 vertices and on K_{3,3} the computed curvature is positive for small λ and negative for large λ. For a = 0.2 and κ = 1 it is positive at λ = 0.3 and negative at λ = 1 (see [sim/curvature.py](sim/curvature.py)).

## Results

1. **Mixing time.** For every finite graph, every start and all rates, t_mix(ε) ≤ (log n + log(1/ε))/a. There is no condition on λ. For λΔ < κ the bound in [1] is smaller.
2. **Bounded window.** Trace the infection of a vertex w back in time until the first infection from outside that could have caused it. Let J be the largest value over v of the sum over w of the chance that this infection happens at v. The average over v is at most 1 on every graph. If J stays bounded as n grows, the window is bounded from every start, by an explicit constant that depends on a, κ, λ, Δ, J and ε only.
3. **Cutoff.** J is bounded, and there is cutoff with a bounded window from every sequence of starts, in the following cases.
   - Vertex-transitive graphs, for all a, κ, λ > 0. Here J ≤ 1. More generally J ≤ M if every orbit of the automorphism group has at least n/M vertices.
   - Graphs whose balls grow slower than exponentially, uniformly in the centre, such as boxes of a grid, for all a, κ, λ > 0.
   - All graphs with degrees at most Δ, if λΔ < a+κ, or if (Δ-1)λκ < (λ+a)(κ+a), or if λ is so large that (Δ-1)²κ < κ+a+λa/(κ+a). The second condition holds for every λ if (Δ-2)κ ≤ a.
4. **Lower bounds.** With constants that depend on the rates and on Δ, the mixing time is at least of order log n from the healthy state and from the fully infected state, for all rates, and from every start if λΔ ≤ min(a,κ)/50. From every start and for all rates it is at least of order log log n.

## Idea

The infection of a vertex at time s can be traced back along the contacts. These histories branch and overlap, and for large λ they can grow for a long time before an infection from outside settles the outcome.

The proof does not separate the histories. It uses the recoveries and outside infections just after time 0. Around each vertex v there is a short time interval in which no contact touches v, and in it these events are hidden. Changing the state of v at time 0 then changes only the law of what is hidden around v. For vertices that are far enough apart the resulting changes of the likelihood are martingale differences, so they are orthogonal. This gives a bound on the sum over v of the squared influence of v on any function of the state at time s, by its variance times the largest chance that the influence of a single vertex lasts until time s. Overlap at later times does no harm.

If J is bounded, this chance decays exponentially. Then the variance of the mean of a function contracts over a fixed time, and the distance to the stationary law falls from close to 1 to close to 0 in a bounded time.

## Scope

- Graphs without symmetry that grow exponentially are not covered at intermediate infection rates, outside the conditions in result 3.
- The time of the cutoff is not computed.
- From an arbitrary start the lower bound is of order log log n only, unless λ is small.
- The rates and Δ are fixed. The constants are large and not optimized.
- The checks are exact computations on graphs with at most 9 vertices. They test the inequalities and not the asymptotics. For the lower bounds from every start they cover the algebraic steps. The passage from a bias at single vertices to the distance D(t) is for large n only and rests on the written proof.
- Nothing on this page is formalized in Lean.

To our knowledge the results are new.

## Use of AI

Claude Opus 5.6 was used to find and write the proofs and scripts.

## Files

- [proofs/PROOFS.md](proofs/PROOFS.md): all statements with proofs
- [sim/check.py](sim/check.py): exact checks of the inequalities
- [sim/check_orthogonality.py](sim/check_orthogonality.py): the orthogonality step, J, the window, and the path bounds behind result 3
- [sim/check_lower_bound.py](sim/check_lower_bound.py): the action of the generator and the derivative bounds behind the lower bound of order log log n
- [sim/curvature.py](sim/curvature.py): the curvature on small graphs

## References

1. W. R. KhudaBukhsh, Y. Xiang. Mixing time and cutoff for the noisy SIS model on graphs. 2025. arXiv:2501.07738
2. F. Pedrotti, J. Salez. The local product condition implies cutoff. 2026. arXiv:2607.05345
