# Cutoff for the noisy voter model from every initial state

Date: 2 January 2027

**Status.** Written proofs in [proofs/](proofs/), exact checks on small graphs in [sim/](sim/). Not formalized in Lean.

## Setting

Each vertex of a graph with n vertices has one of q ≥ 2 colours. At rate 1 a vertex is updated. With probability θ it takes a uniformly random colour, otherwise it copies the colour of a random neighbour. Here θ in (0,1] is fixed and the degrees are at most Δ. Let D(t) be the total variation distance between the law at time t, started from the state x₀, and the stationary law. Let t_mix(ε) be the first time at which D(t) ≤ ε. There is cutoff from x₀ if t_mix(ε) and t_mix(1-ε) agree to first order for every fixed ε, and the difference of the two is the window.

In [1] cutoff is shown from every sequence of initial states, with a formula for its time, if the balls of the graph grow slower than exponentially. For q = 2 and the worst initial state, cutoff with a bounded window is shown in [2] for all graphs with bounded degrees. Three questions are stated in [1]:

- Question 6.1: is there cutoff from every sequence of initial states on all connected graphs with bounded degrees, for instance on random regular graphs? Is the uniform random start as fast as the best fixed start?
- Question 6.2: is the window bounded for every sequence of initial states?
- Question 6.3: what happens on the sparse random graph G(n, d/n), whose degrees are not bounded?

In [3] it is shown that for every Markov process and every initial state the window is at most of order 1/γ, where γ is the local Poincaré constant, and that γ is at least the Bakry-Émery curvature. So where the curvature of the noisy voter model is positive, a bounded window is implied by [3]. This is so for θ close to 1. On the cycles with 4 and 6 vertices and on K_{3,3} the computed curvature is positive for θ = 0.9, zero for θ = 0.5 and negative for θ = 0.3 (see [sim/curvature.py](sim/curvature.py)).

## Results

1. **Bounded window.** For every graph without isolated vertices, every initial state, all 0 < θ ≤ 1 and 0 < ε < 1/2, t_mix(ε) - t_mix(1-ε) ≤ max(1, (1/θ)·log(8C₁/ε³)) with C₁ = 1435·q²·Δ²/θ³. The bound does not depend on n, on the initial state or on the shape of the graph.
2. **Lower bound.** From every initial state D(t) ≥ 1 - 4q²Δ²·e^(2(2-θ)t)/(θn). So the mixing time is at least log n/(2(2-θ)) up to a constant.
3. **Cutoff.** So there is cutoff with a bounded window from every sequence of initial states on all graphs with bounded degrees, including expanders and random regular graphs. This answers the first part of Question 6.1, and Question 6.2. Δ may also grow with n as long as log Δ is of smaller order than log n.
4. **Sparse random graphs.** For fixed d > 1 the model on the giant component of G(n, d/n) has cutoff from every initial state with high probability, with a window of order log log n. This answers the cutoff part of Question 6.3 on the giant component. For every d > 0 the whole graph G(n, d/n) also has cutoff from every initial state if isolated vertices only take random colours at rate θ.
5. **Random starts.** Result 1 also holds from every product law, with 2C₁ in place of C₁, and there is cutoff with a bounded window from the uniform random start for fixed Δ.
6. **The uniform random start is never slower than a fixed start.** For all graphs with bounded degrees, 0 < θ < 1 and q ≥ 2, the cutoff time from the uniform random start is at most the smallest cutoff time over all fixed starts, plus a constant that depends on q, Δ and θ only. This answers the second part of Question 6.1. In [1] it is shown if the balls grow slowly.
7. **Formula for the uniform start.** Let a(t)² be e^(-4θt) times the sum over all edges of the chance that two random walks from the two ends, each with jump rate 1-θ, are at neighbouring vertices at time 2t and have not met. Up to a bounded error the cutoff time from the uniform start is the first time at which a(t) ≤ 1. On random d-regular graphs with d ≥ 3 this gives (1+o(1))·log n/(4(1-(1-θ)ρ)) with ρ = 2√(d-1)/d, with high probability, by the bound on the second eigenvalue in [4]. That is smaller by a constant factor than the value log n/(4θ) for graphs with slowly growing balls.

## Idea

The main step is a bound on the influence of single vertices. If f takes values in [0,1] and P_s f(x) is its mean after time s from the state x, then the sum over all vertices v of the squared change of P_s f when v is recoloured is at most C₀·e^(-θs), at every state x.

To see this, reveal the times of the updates and the neighbours that would be copied, but hide whether each update is a copy or a random colour. Tracing back then splits the graph at time s into disjoint trees, one for each vertex at time 0. Given what is revealed, these trees are independent, and recolouring v changes the law on the tree of v only. The effects of different vertices are therefore orthogonal, and only the effect of one vertex has to be bounded. Its size is the chance that a tree contains a path of copies over the whole time.

The bound controls the variance of P_s f at every time and from every state. So a function that still sees a difference at time t + s is concentrated at time t, and the distance at time t is close to 1.

For result 6 the law of a single vertex is exact from the uniform start, and the distance comes from pairs of vertices whose histories would merge before time 0. A fixed start could try to make up for these pairs by a good choice of its colours. But the product it contributes for a pair is at most the product of the two biases of the single vertices. Near equilibrium the squared biases have a bounded sum, so the gain is of smaller order than the deficit.

## Scope

- The time of the cutoff from a fixed start is not computed. A formula is known from [1] if the balls grow slowly.
- Result 6 does not say which fixed start is the best, or whether its time agrees with that of the uniform start to first order.
- θ is fixed. The bounds grow as θ tends to 0. The constants are large and not optimized.
- The checks are exact computations on graphs with 2 to 8 vertices and two Monte Carlo tests. They test the inequalities and not the asymptotics.
- Nothing on this page is formalized in Lean.

To our knowledge the results are new.

## Use of AI

Claude Opus 5.6 was used to find and write the proofs and scripts.

## Files

- [proofs/PROOFS.md](proofs/PROOFS.md): results 1 to 5 with proofs
- [proofs/PROOFS_UNIFORM_START.md](proofs/PROOFS_UNIFORM_START.md): results 6 and 7 with proofs
- [sim/check.py](sim/check.py): exact checks of the inequalities
- [sim/check_lower_bound.py](sim/check_lower_bound.py): results 1, 2 and 5 from all states
- [sim/check_uniform.py](sim/check_uniform.py), [sim/check_gap.py](sim/check_gap.py), [sim/check_variance.py](sim/check_variance.py), [sim/check_second_moment.py](sim/check_second_moment.py): checks for results 6 and 7
- [sim/curvature.py](sim/curvature.py): the curvature on small graphs

## References

1. P. Caddeo, E. Lubetzky. The noisy voter model with general initial conditions. 2025. arXiv:2507.16188
2. J. T. Cox, Y. Peres, J. E. Steif. Cutoff for the noisy voter model. Annals of Applied Probability 26, 2016, 917-932. arXiv:1408.5122
3. F. Pedrotti, J. Salez. The local product condition implies cutoff. 2026. arXiv:2607.05345
4. J. Friedman. A proof of Alon's second eigenvalue conjecture and related problems. Memoirs of the American Mathematical Society 195, 2008. arXiv:cs/0405020
