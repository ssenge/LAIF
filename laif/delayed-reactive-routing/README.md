# Reactive routing with delayed travel times against the system optimum

Posted 2026-12-08.

## Result

| Setting | Previous bound | Our bound | Status |
|---|---|---|---|
| Flows over time with point queues, two parallel links with free-flow time τ and capacity ν, constant inflow u; every particle takes the link whose travel time was smallest Δ time units earlier; mean travel time against the dynamic system optimum | Oscillation of shortest-path routing with delayed measurements [5]; oscillations beyond a bifurcation point for smooth route choice with delayed information, numerically and by linearization [1, 2, 6]; to our knowledge no exact gap to the system optimum | At full load u = 2ν the mean travel time exceeds the optimum by Δ in the limit, so the ratio tends to 1 + Δ/τ; for ν < u ≤ 2ν the excess lies between (u − ν)²Δ / (2u(2u − ν)) and Δ. With current travel times the same rule is optimal up to an arbitrarily small term | Claim; exact simulation; the cycle arithmetic in Lean |

In words: when route choice reacts to travel times that are Δ old, the inflow swings from one link to the other,
and queues of order uΔ build and drain in every swing. At full load each particle loses Δ on average, while the
system optimum loses almost nothing. So the ratio to central routing grows without bound as Δ/τ grows.

## Model

**Network and queues.** Two parallel links e = 1, 2 from s to t with free-flow times τ_1 = τ and τ_2 = τ + δ
(δ > 0 small) and the same capacity ν > 0. Each link has a point queue at its entrance: if f_e(θ) is the inflow
rate into link e at time θ and q_e(θ) its queue, then q_e' = f_e − ν while q_e > 0 and q_e' = max(f_e − ν, 0) while
q_e = 0. Queues are first in, first out, so a particle that enters link e at time θ reaches t at time
θ + τ_e + q_e(θ)/ν. These are the travel times of the point-queue model of flows over time; only the position of the
queue differs, and with it what is observed. The network is empty before time 0, and particles enter at the
constant rate u with ν < u ≤ 2ν, more than one link can carry and at most what both can carry.

**Delayed reactive routing.** c_e(θ) = τ_e + q_e(θ)/ν is the travel time of a particle that enters link e at time
θ, and g(θ) = c_1(θ) − c_2(θ). With information delay Δ > 0, all particles entering at time θ take link 1 if
g(θ − Δ) < 0 and link 2 if g(θ − Δ) > 0, as with a routing table of travel times that is Δ old. On
[kΔ, (k + 1)Δ] the inflows depend only on the past, so the flow is unique; ties occur only at isolated times. With
current travel times (Δ = 0) the rule is the instantaneous equilibrium: it sends the inflow to the faster link
and splits it at ties so that equal travel times stay equal. If queues sit at the exits instead and the rule reads
the current queues, these readings are about τ_e old, and the effective delay is Δ + τ_e.

**Measure.** m_T is the mean travel time of the particles that enter during [0, T]. The dynamic system optimum
minimizes this mean over all flows over time with the same inflow; OPT_T denotes its value. Every particle needs
at least τ, and sending rate ν to link 1 and u − ν ≤ ν to link 2 creates no queue, so
τ ≤ OPT_T ≤ τ + δ(u − ν)/u.

## Theorems

**Theorem 1 (full load).** Let u = 2ν. The total queue Q = q_1 + q_2 never decreases and tends to a value in
[2νΔ − νδ, 2νΔ + νδ]. Hence, as T → ∞, m_T tends to a value in [τ + Δ − δ/2, τ + Δ + 3δ/2], and

  liminf m_T / OPT_T ≥ (τ + Δ − δ/2) / (τ + δ/2),  limsup m_T / OPT_T ≤ (τ + Δ + 3δ/2) / τ.

As δ → 0 both tend to 1 + Δ/τ.

**Theorem 2 (any load).** Let ν < u ≤ 2ν. Then

  τ + (u − ν)²Δ / (2u(2u − ν)) − νδ/u − ε_T ≤ m_T ≤ τ + δ + Δ + νδ/u + ε'_T,

with ε_T, ε'_T → 0 as T → ∞, uniformly in δ ≤ 1. So liminf m_T / OPT_T ≥ 1 + (u − ν)²Δ / (2u(2u − ν)τ) − O(δ)
and limsup m_T / OPT_T ≤ 1 + (Δ + O(δ))/τ.

**Proposition 3 (current travel times).** With Δ = 0 the rule has m_T ≤ τ + δ.

So for every Δ > 0, for fixed u/ν, the excess of delayed reactive routing over the system optimum is Θ(Δ), and
the ratio is unbounded over instances with Δ/τ → ∞. With current travel times the same rule is optimal up to δ.

## Proof

**Rates.** While the inflow goes to link 1, q_1' = u − ν > 0, and q_2' = −ν if q_2 > 0 and 0 otherwise, so
d = q_1 − q_2 rises at a rate in [u − ν, u], and at rate u exactly if q_2 > 0. While it goes to link 2, d falls at
a rate in [u − ν, u]. Since g = d/ν − δ, the slope of g has absolute value in [(u − ν)/ν, u/ν] at all times.

**Zeros.** Let t_1 < t_2 < ... be the zeros of g. By induction, t_{k+1} − t_k > Δ, g > 0 on (t_k, t_{k+1}) for
odd k and g < 0 for even k, and the routing switches exactly at the times t_k + Δ. Before time 0, g = −δ < 0, so
the inflow goes to link 1 and g rises to its first zero t_1. Suppose g crosses 0 upwards at t_k and g < 0 on
(t_k − Δ, t_k). Then the inflow stays on link 1 during (t_k, t_k + Δ), so g rises to a peak P with
(u − ν)Δ/ν ≤ P ≤ uΔ/ν. From t_k + Δ on, the delayed value g(θ − Δ) is positive, so the inflow goes to link 2 and g
falls at rate at least (u − ν)/ν. It reaches 0 at t_{k+1}, after a fall of length at most Pν/(u − ν), and
t_{k+1} − Δ > t_k, so g > 0 on (t_{k+1} − Δ, t_{k+1}). The downward case is symmetric.

**Bounds on Q.** While both queues are positive, Q' = u − 2ν ≤ 0. Otherwise the link without inflow has an empty
queue, the other one grows at rate u − ν, and Q = |d| ≤ ν|g| + νδ. Each peak of |g| is at most uΔ/ν, and |g| ≤ δ
before t_1, so Q ≤ uΔ + νδ at all times. Also Q ≥ |d| ≥ ν|g| − νδ.

**Theorem 1.** For u = 2ν, Q' = 0 while both queues are positive and Q' = ν while the link without inflow is
empty, so Q never decreases, and since Q ≤ 2νΔ + νδ it converges. Let η > 0 and suppose Q < 2νΔ − νδ − η from
some time on. In a rise (t_k, t_k + Δ) after that time, νg grows at rate 2ν while both queues are positive and at
rate ν otherwise. It ends at most at Q + νδ < 2νΔ − η, so the link without inflow is empty for more than η/ν of
the rise, and Q grows by more than η. This happens in every cycle, which contradicts the bound on Q. So the limit
of Q lies in [2νΔ − νδ, 2νΔ + νδ]. A particle in a queue at time θ ≤ T entered before θ, and the particles entering
in [0, T] have left all queues by time T + Q_max/ν. So the total waiting time of the particles entering in [0, T]
lies between the integrals of Q over [0, T] and over [0, T + 2Δ + δ]. Dividing by the uT = 2νT particles gives a
mean waiting time that tends to a value in [Δ − δ/2, Δ + δ/2]. The free-flow time adds τ or τ + δ.

**Theorem 2.** By `cycle_length_le`, t_{k+1} − t_k ≤ Δ + uΔ/(u − ν) = Δ(2u − ν)/(u − ν). On (t_k, t_k + Δ),
|g(θ)| ≥ (u − ν)(θ − t_k)/ν, so the integral of |g| over a cycle is at least (u − ν)Δ²/(2ν), and by
`cycle_average` the time average of |g| over each cycle is at least (u − ν)²Δ/(2ν(2u − ν)). With Q ≥ ν|g| − νδ,
the waiting-time accounting of Theorem 1, and the partial cycles at both ends charged to ε_T, this gives the lower
bound. The first zero comes at t_1 = νδ/(u − ν), so ε_T does not depend on δ ≤ 1. The upper bound follows from
Q ≤ uΔ + νδ and the same accounting. `ratio_bound` turns the bounds into the ratios.

**Proposition 3.** With Δ = 0 the rule sends all particles to link 1 until q_1 = δν. From then on it keeps
c_1 = c_2 = τ + δ by sending ν to link 1 and u − ν to link 2, so no particle needs more than τ + δ.

## Checks

- `sim/relay.py` runs the delayed rule exactly in rational arithmetic. Events are the zeros of g, the switches
  t_k + Δ and the times when a queue empties. It covers 300 random instances with ν ≤ 6, ν < u ≤ 2ν (91 of them at
  u = 2ν), Δ up to 5, τ up to 12.5 and small δ, each for 30 cycle lengths. It asserts:
  - consecutive zeros are more than Δ apart and at most Δ(2u − ν)/(u − ν), and the routing switches at t_k + Δ;
  - Q ≤ uΔ + νδ at all times;
  - the per-cycle average of |g| of the proof of Theorem 2;
  - the lower bound of Theorem 2 for the lower estimate τ + (integral of Q over [0, T])/(uT) of the mean travel
    time, with the end cycles charged explicitly;
  - for u = 2ν, that Q never decreases and ends within the range of Theorem 1.
- `lean/StaleRouting/Relay.lean`:
  - `cycle_length_le` bounds the cycle length.
  - `cycle_average` is the arithmetic step from the integral over the rise to the per-cycle average.
  - `ratio_bound` turns bounds on m_T and OPT_T into a bound on the ratio.
  - `cycle_nonvacuous` and `ratio_bound_nonvacuous` show that the hypotheses can hold, with the bounds attained.
  - `lean/axioms.txt`: all of them use only propext, Classical.choice and Quot.sound.

## Scope

- **Not formalized:** the dynamics, that is, the rates, the induction over the zeros of g, the monotonicity
  argument of Theorem 1 and the waiting-time accounting. These are written proofs, checked numerically above. Lean
  covers the arithmetic steps.
- The instances are two parallel links with equal capacities and inflow ν < u ≤ 2ν. The bounds hold on this
  family and do not bound the ratio on other networks.
- The lower bound of Theorem 2 is not tight in its constant. In the simulations the excess is close to Δ at
  u = 2ν, as Theorem 1 states.
- The rule sends all particles entering at the same time to one link, as a best response does. Rules that split
  the inflow smoothly, as in [1, 2, 6], or that average information over time, behave differently.

## Files

- `README.md`: this page with the proofs.
- `sim/relay.py`: the exact simulation (Python 3, standard library only).
- `lean/StaleRouting/Relay.lean`, `lean/StaleRouting/Axioms.lean`, `lean/axioms.txt`: the Lean part.

## References

1. V. Krall, M. F. Burg, F. Pagenkopf, H. Wolf, M. Timme, M. Schröder. Obscuring digital route choice information
   prevents delay-induced congestion. arXiv:2105.11790.
2. K. Abe, T. Phung-Duc. Load balancing in parallel infinite-server queues with action delay via phase
   representation. arXiv:2607.27976.
3. S. Fischer, B. Vöcking. Adaptive routing with stale information. Theoretical Computer Science, 2009.
4. M. Mitzenmacher. How useful is old information? IEEE Transactions on Parallel and Distributed Systems, 2000.
5. D. P. Bertsekas. Dynamic behavior of shortest path routing algorithms for communication networks. IEEE
   Transactions on Automatic Control, 1982.
6. J. Pender, R. H. Rand, E. Wesson. Queues with choice via delay differential equations. International Journal of
   Bifurcation and Chaos, 2017.

## Use of AI

The theorem, the proofs, the checks and this page were produced with Claude Opus 5.5.
