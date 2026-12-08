# Quantum satisfiability testing of unique games and equations over a finite group

Written 8 Dec 2026.

Let Γ be a finite group. An instance of EQ(Γ) has n variables with values in Γ and constraints x_v = g · x_u with g ∈ Γ. For an Abelian group written additively these are the equations x_v − x_u = g, for Γ = Z₂ they are the constraints of a signed graph, and for Γ = Z₂ with g = 1 on every edge they ask for a 2-colouring. Theorem 2 extends the results to unique games, whose constraints x_v = π(x_u) are graphs of arbitrary permutations of a finite set.

In the bounded-degree model with degree bound d, every variable v has d slots, every constraint sits in a slot of each of its two variables (a loop in one slot of its variable), and the query (v, i) returns the constraint in slot i of v, given by its two variables and its group element, or ⊥ if the slot is unused. An instance is ε-far from satisfiable if at least εdn constraints must be removed to make it satisfiable. A tester accepts every satisfiable instance with probability at least 2/3 and rejects every ε-far instance with probability at least 2/3. It is one-sided if it accepts every satisfiable instance with probability 1.

For |Γ| ≥ 2 the template EQ(Γ) is not solved by the basic linear programming relaxation (see the proof of Theorem 1), so every classical tester needs Ω(√n) queries for some d and ε [1]. Bipartiteness has a one-sided classical tester with Õ(√n) queries [2], balance of signed graphs reduces to bipartiteness [3], quantum testers for bipartiteness with Õ(n^{1/3}) queries are given in [4], and signed graphs have one by [5, Corollary 5]. Tolerant testers for unique games with a sublinear number of queries in the adjacency-list model are given in [9]; EQ(Γ) is a special case of unique games, whose constraints are graphs of permutations (Theorem 2), so these give two-sided classical testers for both. To our knowledge no one-sided tester and no quantum tester has been stated for EQ(Γ) with |Γ| ≥ 3 or for unique games over an alphabet of size at least 3.

The template EQ(Γ) has bounded width: the dual discriminator, which maps (a, b, c) to b if b = c and to a otherwise, is a majority operation, and it preserves every relation {(a, g · a) : a ∈ Γ}, since a bijection keeps the pattern of equalities among three values. A template with a majority polymorphism has bounded width [8]. So EQ(Γ) belongs to the bounded-width templates of Question 1.12 of [7], which asks whether all of them have satisfiability testers with a sublinear number of queries.

**Model.** Quantum query access to the instance through |v, i, z⟩ ↦ |v, i, z ⊕ O(v, i)⟩. Only queries are counted. O_{Γ,d,ε} hides factors that depend only on Γ, d and ε.

## Results

| Problem | Previous best bound | Ours |
|---|---|---|
| One-sided satisfiability testing of EQ(Γ), Γ a finite group with \|Γ\| ≥ 3, maximum degree d, constant ε | classical Ω(√n) [1]; quantum Ω(n^{1/3}/log n) [5, Theorem 6], both for some d and ε; two-sided classical testers with a sublinear number of queries from the tolerant testers for unique games of [9]; for \|Γ\| = 2, Õ(√n) classical [2, 3] and Õ(n^{1/3}) quantum [4], [5, Corollary 5] | quantum O_{Γ,d,ε}(n^{1/3} · polylog n) and classical O_{Γ,d,ε}(√n · polylog n), one-sided, for every d and ε; on rejection an unsatisfiable set of polylog n constraints (Theorem 1) |
| One-sided satisfiability testing of unique games UG(q): constraints x_v = π(x_u) with π a permutation of [q], q ≥ 3, loops allowed, maximum degree d, constant ε | classical Ω(√n) [1]; quantum Ω(n^{1/3}/log n) [5, Theorem 6], both for some d and ε; two-sided classical testers with a sublinear number of queries from the tolerant testers of [9]; for q = 2 (signed graphs), Õ(√n) classical one-sided [2, 3] and Õ(n^{1/3}) quantum [5, Corollary 5] | quantum O_{q,d,ε}(n^{1/3} · polylog n) and classical O_{q,d,ε}(√n · polylog n), one-sided, for every d and ε; on rejection an unsatisfiable set of polylog n constraints (Theorem 2) |

So, up to polylogarithmic factors, the one-sided query complexity of EQ(Γ) is Θ(√n) classically and Θ(n^{1/3}) for quantum testers, for the d and ε of the lower bounds. The quantum bound is below the classical lower bound Ω(√n) of [1].

## The labelled walk

Fix a seed variable s. A lazy walk of length L from s carries a label λ ∈ Γ, starting with λ = e. In each step at a variable v it picks a uniform j ∈ [2d]. If j ≤ d and slot j of v holds a constraint between v and another variable w, which reads x_w = h · x_v from the side of v, the walk moves to w and replaces λ by h · λ. Otherwise it stays at v and keeps λ. Every constraint in a used slot is taken with probability 1/(2d), as in the walk of [2].

**Certificate.** If a prefix of a walk from s ends at v with label λ, the constraints along it imply x_v = λ · x_s. If two prefixes end at the same variable with labels λ ≠ λ′, their constraints imply λ · x_s = λ′ · x_s, which no value of x_s satisfies, since λa = λ′a forces λ = λ′ in a group. So the at most 2L constraints on the two prefixes are unsatisfiable, whatever the coins of the walks.

**Collision test.** Run K walks of length L from s and report a pair of prefixes of two different walks that end at the same variable with different labels, if there is one.

## Theorem 1

**Theorem 1.** Let Γ be a finite group. For every d ≥ 1 and ε ∈ (0, 1] there is a quantum algorithm that, given n and query access to an instance of EQ(Γ) on n variables of maximum degree at most d, accepts every satisfiable instance with probability 1, rejects every ε-far instance with probability at least 2/3, and makes O_{Γ,d,ε}(n^{1/3} · polylog n) queries. A classical algorithm with the same guarantees makes O_{Γ,d,ε}(√n · polylog n) queries. When they reject, they output an unsatisfiable set of polylog n constraints. For |Γ| ≥ 2, EQ(Γ) is not solved by the basic linear programming relaxation.

*Proof.*
1. *Loops.* A constraint x_v = g · x_v is unsatisfiable on its own if g ≠ e and always holds if g = e. If at least εdn/2 constraints are loops with g ≠ e, a uniform slot of a uniform variable holds one with probability at least ε/2, and O(1/ε) classical queries, or O(ε^{-1/2}) quantum queries by amplitude amplification [6], find one. Otherwise remove all loops, which leaves an (ε/2)-far instance, and let the walk treat a loop like an unused slot. From here on the instance has no loops, and its constraint graph is a multigraph with maximum degree d.
2. *Soundness of the collision test, from [2] with labels.* The analysis of [2] uses the parity of a walk only as a label in Z₂ that each step changes by the label of the edge it takes (1 for every edge of a graph), and it goes through with a label in Γ:
   - The Markov chain of [2, Section 4.1] keeps one transition for each label of the contracted excursion outside H, as it keeps one for each parity there. Lemmas 4.1, 4.2 and 4.3 and Corollary 3 of [2] involve only the total transition probabilities and hold unchanged. Each used slot is one transition of probability 1/(2d), so parallel constraints need no change.
   - In [2, Lemma 4.4], give v ∈ S the value x_v = σ for a label σ that maximizes the probability q^σ_{s,v}(t) of reaching v at time t with label σ, and replace the second hypothesis by a bound on Σ_{v ∈ S} Σ_{σ < τ} q^σ_{s,v}(t) q^τ_{s,v}(t), for a fixed order of Γ. Then q^{x_v}_{s,v}(t) ≥ q_{s,v}(t)/|Γ| in place of q_{s,v}(t)/2. A constraint x_v = h · x_u violated by this assignment gives q^{h·x_u}_{s,v}(t) ≥ (1/(2d)) q^{x_u}_{s,u}(t − 1), with h · x_u ≠ x_v, and the claim inside the proof removes only lazy steps, in which the walk stays at its vertex and keeps its label; a self-transition of the chain that contracts an excursion outside H may carry another label and is not removed. The Chernoff bound in that claim needs t = Ω(log(|Γ|/ρ)), which holds for large n with the parameters of [2, Section 4.6]. So the bound on the number of violated constraints holds with its constant multiplied by |Γ|²/4.
   - In [2, Lemma 4.5] and Corollary 4, which concern pairs of different walks, the indicator of two walks that end at the same vertex of S with different parity becomes the indicator of two walks that end at the same vertex of S with different labels. Its expectation is 2 Σ_{v ∈ S} Σ_{σ < τ} q^σ_{s,v}(t) q^τ_{s,v}(t), and the variance bound by Chebyshev's inequality is unchanged. The map from walks in the graph to walks in the chain keeps the labels.
   - The assembly of [2, Section 4.6] then gives the statement of [2] with the constant c of Lemma 4.4 divided by |Γ|²/4, which multiplies the number of walks by at most |Γ|²/4: there are K = O_{Γ,ε}(√n · polylog n) and L = O_ε(polylog n) such that, if at most a fraction ε′/16 of the seeds s have Pr[the collision test finds a pair] > 0.1, the instance has an assignment that violates at most ε′dn constraints.
   With ε′ = ε/4, an (ε/2)-far instance has more than a fraction p₀ = ε/64 of seeds s for which K walks of length L find a pair with probability more than 0.1.
3. *Classical tester.* Repeat O(1/ε) times: pick a uniform seed and run the collision test, with one query per step. This makes O_{Γ,d,ε}(√n · polylog n) queries, and by step 2 it finds a pair with probability at least 2/3 on far instances.
4. *Quantum trial.* The coins are a uniform seed in [n] and uniform steps in [2d] for K walks of length L, held in a register in uniform superposition, which costs no queries. Each walk makes exactly L queries: a step with j > d or an unused slot still makes one query, whose answer is ignored. Apply Lemma T′ of [5] to the K walks, with value the list of (variable, label, constraint) along the walk, c = L, and the relation R that holds when two lists contain the same variable with different labels. With the flag F of Lemma T′, one trial makes O(L · K^{2/3}) queries and sets F = 1 with probability at least p₀ · 0.1 · (2/3) = ε/960 on far instances.
5. *Amplification and counting.* Amplitude amplification of the trial as in the proof of Theorem 1 of [5] uses O(ε^{-1/2}) trials and rejects with probability at least 2/3 on far instances. In total O(ε^{-1/2} · L · K^{2/3}) = O_{Γ,d,ε}(n^{1/3} · polylog n) queries, plus O(ε^{-1/2}) for step 1.
6. *One-sided error.* By item 2 of Lemma T′, F = 1 has nonzero amplitude only on branches whose stored lists contain two prefixes as in the certificate above. So every satisfiable instance is accepted with probability 1, and on rejection the two prefixes give at most 2L constraints.
7. *Linear programming.* For g ≠ e, the instance x₂ = x₁, x₃ = x₂, x₁ = g · x₃ on three distinct variables is unsatisfiable, since it forces x₁ = g · x₁. The uniform distribution on Γ for every variable, and for every constraint x_w = h · x_u the uniform distribution on the pairs (a, h · a), have uniform marginals, so they are a feasible solution of the basic linear programming relaxation. ∎

## Theorem 2 (unique games)

An instance of UG(q) has variables with values in [q] and constraints x_v = π(x_u), where π is a permutation of [q] and u = v is allowed. EQ(Γ) is UG(|Γ|) with the permutations a ↦ g · a, and every two-variable equation αx_v = βx_u + γ over Z_p with α, β ≠ 0 is a constraint of UG(p). UG(2) is the class of signed graphs with loops.

The walk of Theorem 1 now carries a permutation λ of [q], starting with the identity; a step along a constraint x_w = π(x_v) from v replaces λ by π ∘ λ, and a loop keeps the walk at v and applies its permutation. If x_s = a, a prefix ending at v with label λ forces x_v = λ(a).

**Test T_a.** For a start value a ∈ [q], run K walks of length L from s and report two prefixes of different walks that end at the same variable v with λ(a) ≠ λ′(a).

**Certificate.** If T_a reports a pair for every a ∈ [q], the at most 2qL constraints on the 2q prefixes are unsatisfiable: every assignment has x_s = a for some a, and the two prefixes reported for a then force two different values of x_v.

**Theorem 2.** For every q ≥ 2, d ≥ 1 and ε ∈ (0, 1] there is a quantum algorithm that, given n and query access to an instance of UG(q) on n variables of maximum degree at most d, accepts every satisfiable instance with probability 1, rejects every ε-far instance with probability at least 2/3, and makes O_{q,d,ε}(n^{1/3} · polylog n) queries. A classical algorithm with the same guarantees makes O_{q,d,ε}(√n · polylog n) queries. When they reject, they output an unsatisfiable set of polylog n constraints. For q ≥ 2, UG(q) has bounded width and is not solved by the basic linear programming relaxation.

*Proof.*
1. *Soundness, from [2] with labels.* Fix s and a start value a, and give a walk the label λ(a) ∈ [q]. Each step maps this label by a bijection that depends only on the constraint taken, and a lazy step keeps it. Step 2 of Theorem 1 used no other property of the group labels: in [2, Lemma 4.4], set x_v to a value b that maximizes the probability q^{a,b}_{s,v}(t) of reaching v at time t with label b; a constraint x_v = π(x_u) violated by this assignment gives q^{a,π(x_u)}_{s,v}(t) ≥ (1/(2d)) q^{a,x_u}_{s,u}(t − 1) with π(x_u) ≠ x_v. A loop at v is a transition from v to v of probability 1/(2d) that applies its permutation, and it enters this bound like any other constraint; the claim inside the proof removes only lazy steps. So [2, Lemmas 4.4 and 4.5] hold for the start value a with |Γ| replaced by q. In [2, Section 4.6], call s good if Pr[T_a reports a pair] ≤ 0.1 for some a, and use that a for the set S chosen at s; the other lemmas do not involve labels. Hence there are K = O_{q,ε}(√n · polylog n) and L = O_ε(polylog n) such that, if at most a fraction ε′/16 of the seeds are not good, the instance has an assignment that violates at most ε′dn constraints. With ε′ = ε/2, an ε-far instance has more than a fraction p₀ = ε/32 of seeds s with Pr[T_a reports a pair] > 0.1 for every a ∈ [q].
2. *Classical tester.* Repeat O(10^q/ε) times: pick a uniform seed and run T_a for every a ∈ [q] with independent coins; reject if all q report a pair. On far instances one repetition rejects with probability at least p₀ · 0.1^q.
3. *Quantum trial.* The coins are a uniform seed and, for each a, the steps of K walks, in uniform superposition. For each a, apply Lemma T′ of [5] to the K walks with the relation R_a that holds when two lists contain the same variable with labels λ, λ′ such that λ(a) ≠ λ′(a), and set good = F_0 ∧ … ∧ F_{q−1} with no queries. One trial makes O(q · L · K^{2/3}) queries, and on far instances Pr[good] ≥ p₀ · ((2/3) · 0.1)^q = (ε/32) · 15^{−q}, since different start values use independent coins.
4. *Amplification and one-sided error.* Amplitude amplification as in step 5 of Theorem 1 uses O(15^{q/2} ε^{−1/2}) trials, so O_{q,d,ε}(n^{1/3} · polylog n) queries in total. By item 2 of Lemma T′, good = 1 has nonzero amplitude only on branches that hold a pair for every a, which is the certificate above.
5. *Width and linear programming.* The dual discriminator preserves the graph of every permutation, as in the paragraph on bounded width above, so UG(q) has bounded width [8]. UG(q) contains EQ(Z_q), so step 7 of Theorem 1 gives an unsatisfiable instance with a feasible solution of the basic linear programming relaxation. ∎

## Scope

- All bounds count queries. No bound on the number of gates is stated. The exponent of the polylogarithmic factor and the dependence on Γ, d and ε are those of [2] with the changes of step 2, and are not made explicit here.
- Step 2 uses Lemmas 4.1 to 4.5, Corollaries 3 and 4 and Section 4.6 of [2] with a label in Γ in place of the parity, as described there. The lower bounds in the table are [1] and [5, Theorem 6], for the d and ε given there.
- Theorem 2 covers every two-variable constraint that is the graph of a permutation, for example x_v = 2x_u + 1 over Z₅. Two-variable constraints that are not bijections, such as 2x_v = x_u over Z₄ or the clauses of 2SAT, are not covered.

## Checks

- [sim/group_walk_check.py](sim/group_walk_check.py) runs the labelled walk tester for Γ = Z₃, Z₅ and the symmetric group S₃ (d = 3, L = 40).
  - On 20 planted satisfiable instances with 400 variables per group, 5 seeds each with 60 walks, it never rejects.
  - On random instances (unions of 3 random perfect matchings with uniform group elements) with 500, 2000 and 8000 variables, K = ⌈3√n⌉ walks find a pair for 30 of 30 seeds in every case. Every certificate is checked constraint by constraint against the instance and yields x_v = λ · x_s and x_v = λ′ · x_s with λ ≠ λ′.
  - For each group, 30 certificates on instances with 12 variables are unsatisfiable by exhaustive search over all assignments of their variables.
- [sim/ug_walk_check.py](sim/ug_walk_check.py) runs the test T_a for every start value on instances of UG(3) and UG(4) with 5% loops (d = 3, L = 40). Planted satisfiable instances with 400 variables (15 per q, 4 seeds each, 60 walks per start value) are never rejected. On random instances with uniform permutations and 500, 2000 and 8000 variables, K = ⌈3√n⌉ walks per start value reject 20 of 20 seeds in every case, and every reported prefix is recomputed constraint by constraint. On instances with 10 variables, 20 certificates per q are unsatisfiable by exhaustive search.
- These instances are expanders, on which walks mix fast; the instances that make the analysis of [2] necessary, with small cuts and slowly mixing parts, are not sampled.

**Not formalized:** Theorems 1 and 2 are Claims. It uses the analysis of [2] with the changes of step 2, Lemma T′ and the amplification step of [5], and [1], as stated there.

## References

1. Y. Yoshida. Optimal constant-time approximation algorithms and (unconditional) inapproximability results for every bounded-degree CSP. STOC 2011, pages 665-674.
2. O. Goldreich, D. Ron. A sublinear bipartiteness tester for bounded degree graphs. Combinatorica 19:335-373, 1999.
3. F. Adriaens, S. Apers. Testing properties of signed graphs. arXiv:2102.07587.
4. A. Ambainis, A. M. Childs, Y.-K. Liu. Quantum property testing for bounded-degree graphs. APPROX/RANDOM 2011, pages 365-376. arXiv:1012.3174.
5. [Quantum satisfiability testing of 2SAT and other bounded-degree CSPs](../quantum-2sat-testing/README.md): Lemma T′, the proof of Theorem 1 and Theorem 6.
6. M. Boyer, G. Brassard, P. Høyer, A. Tapp. Tight bounds on quantum searching. Fortschritte der Physik 46 (1998).
7. Y. Fei. Unbounded-width CSPs are untestable in a sublinear number of queries. APPROX/RANDOM 2026, LIPIcs 392, pages 31:1-31:9. arXiv:2510.27012.
8. T. Feder, M. Y. Vardi. The computational structure of monotone monadic SNP and constraint satisfaction: a study through Datalog and group theory. SIAM Journal on Computing 28(1):57-104, 1998.
9. Y. Yoshida. Tolerant testing for unique games. arXiv:2605.17760.
