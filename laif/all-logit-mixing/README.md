# Updating all players at once can be much slower than one at a time

Date: 2 January 2027

**Status.** Written proofs in [proofs/PROOFS.md](proofs/PROOFS.md), exact computations on small graphs in [sim/check.py](sim/check.py). Not formalized in Lean.

## Setting

The players sit on the n vertices of a connected graph and choose strategy 0 or 1. On every edge both players gain if they agree. A player who updates picks a strategy at random, with probability proportional to exp(β·gain), given the present choices of the neighbours. In the *one-logit* dynamics one uniformly chosen player updates per step. This is the Glauber dynamics of the Ising model. In the *all-logit* dynamics [1] all players update at once in every step. Both are reversible Markov chains, with different stationary distributions.

After its upper bound for the all-logit mixing time on a general graph, [1, Section 6.1] asks at which extent such bounds can be improved and, in particular, whether one can show that the mixing time of the all-logit cannot be longer than the mixing time of the one-logit. We compare the two chains on every graph.

Write t_one and t_all for the relaxation times, counted in steps, and Γ_one and Γ_all for their growth rates in β: t is of order e^(βΓ) up to a factor that depends only on n. The mixing times have the same growth rates. The payoff of agreement is 1 for both strategies, unless stated otherwise.

## Results

1. **Growth rates on every graph.** Γ_one ≤ Γ_all ≤ 2·Γ_one. On bipartite graphs the two are equal. The factor 2 is attained, for example by two triangles that share a vertex. The same inequalities hold for coordination games in which one strategy is risk dominant, also with different payoffs on the edges as long as all edges favour the same strategy.
2. **Every β on a fixed graph.** t_one/(n·16^n) ≤ t_all ≤ 32^n·t_one². The exponent 2 cannot be lowered.
3. **Answer on the complete graph.** Γ_one = ⌊n²/4⌋ and Γ_all = ⌈(n-1)²/2⌉. So for n ≥ 4 the all-logit dynamics is slower than the one-logit dynamics by a factor that is exponential in β·n², once β·n exceeds a constant. This holds for relaxation and mixing times.
4. **A precise comparison through the double cover.** Let G×K₂ be the graph with two copies of every vertex in which each edge uv of G becomes the two edges between different copies of u and v. Then t_one(G×K₂)/(2n) ≤ t_all(G) ≤ t_one(G×K₂)/2 for every β. For bipartite G this gives t_one/n ≤ t_all ≤ t_one, so there all-logit is never slower in relaxation time.
5. **Growth rates as cutwidths.** Γ_one is the cutwidth of G, and Γ_all is the cutwidth of G×K₂.
6. **Fixed β, growing graphs.** For every β > 0 there are constants D, A, c > 0 and graphs with degrees at most D and n → ∞ vertices on which one-logit has relaxation time at most A·n, while all-logit needs at least e^(c·n) steps. So no power of t_one times a polynomial in n bounds t_all. The mixing times differ in the same way, O(n²) against exponential.

## Idea

The stationary flow of all-logit from x to y is proportional to e^(-βK(x,y)), where K(x,y) counts the disagreements between the old choices x and the new choices y along the edges. This is the Ising energy of the pair (x, y) on G×K₂. So all-logit alternately resamples the two sides of the double cover.

For a pair (x, y) let a and b be the coordinatewise minimum and maximum. The energies satisfy H(a) + H(b) ≤ K(x,y). A route of all-logit from all-0 to all-1 therefore carries two routes of one-logit, and one of them has to cross the one-logit barrier. This gives Γ_one ≤ Γ_all. In the other direction, a pair x, y that differs in one vertex has K(x,y) = H(x) + H(y), which is at most twice the one-logit barrier.

For result 6, take a graph H with large degree and good expansion, replace each edge by a path of odd length, and hang triangles on every vertex of H. In G the triangles have no effect on the vertices of H. In the double cover each triangle becomes a hexagon that joins the two copies of its vertex, and the two copies lock together. A locked pair sees twice the coupling. The path length is chosen such that the single system is just disordered and mixes fast. The doubled one is then ordered and has to cross a barrier of order n.

On the complete graph one-logit passes a profile with n²/4 disagreeing edges. All-logit has to pass a pair in which about half of the players agree with each strategy before and after the step, and this costs about twice as much.

## Related work

- All-logit for local interaction games was introduced in [1], with the upper bound O(e^(2β(max{a,b}-min{c,d})·m)) for graphical coordination games with m edges and payoffs a, b for agreement and c, d for disagreement. For the Curie-Weiss model it shows a lower bound Ω(e^(βn(n-2))/4^n), where its β is half of ours. This has the growth rate of result 3 up to lower order terms. The comparison with one-logit is what is added here.
- That a parallel chain has a stationary distribution with a pair Hamiltonian, and that it corresponds to alternating updates on a doubled bipartite graph, is known for parallel Ising dynamics, see [2].
- Upper bounds on the mixing time of Glauber dynamics in terms of the cutwidth are known from [3].
- For the Ising model on the square lattice with a small magnetic field at low temperature, the review [5] compares the metastable states, critical configurations and exit times of synchronous and asynchronous dynamics. In example games with few players, [1] finds that the two mixing times agree asymptotically.

## Scope

- The factors 16^n and 32^n do not depend on β but are exponential in n. Results 1 and 2 are therefore informative for β large compared with a constant depending on the graph. Result 4 loses only a factor n.
- In result 6 the degree bound D depends on β, as it has to: for D·tanh(β/2) < 1 both chains are fast. The constant A is not computed and may be large. The expanding graphs are taken from [4].
- Edges that favour different strategies are not covered.
- Results 3, 5 and 6 are for equal payoffs of the two strategies.
- Nothing on this page is formalized in Lean.

To our knowledge the results are new.

## Use of AI

Claude Opus 5.6 was used to find and write the proofs and scripts.

## Files

- [proofs/PROOFS.md](proofs/PROOFS.md): all statements with proofs
- [sim/check.py](sim/check.py): exact barriers on all connected graphs with at most 6 vertices, and the inequalities for finite β
- [sim/check_hubs.py](sim/check_hubs.py): constants and inequalities for result 6, and a simulation

## References

1. V. Auletta, D. Ferraioli, F. Pasquale, P. Penna, G. Persiano. Logit dynamics with concurrent updates for local interaction potential games. Algorithmica, 2015. arXiv:1207.2908
2. V. Apollonio, R. D'Autilia, B. Scoppola, E. Scoppola, A. Troiani. Shaken dynamics: an easy way to parallel Markov chain Monte Carlo. Journal of Statistical Physics, 2022
3. N. Berger, C. Kenyon, E. Mossel, Y. Peres. Glauber dynamics on trees and hyperbolic graphs. Probability Theory and Related Fields 131, 311-340, 2005
4. J. Friedman. A proof of Alon's second eigenvalue conjecture and related problems. Memoirs of the American Mathematical Society 195, 2008
5. E. N. M. Cirillo, V. Jacquier, C. Spitoni. Metastability of synchronous and asynchronous dynamics. Entropy 24, 450, 2022. arXiv:2202.13223
