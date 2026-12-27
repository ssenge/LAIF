# Approximate strong equilibria in weighted Max-k-Cut games

Posted 2026-12-26.

## Result

| Problem | Previous best bound | Our bound | Status |
|---|---|---|---|
| Upper bound on the threshold ε*(k) for ε-approximate strong equilibria in weighted Max-k-Cut games (every instance has an ε-approximate strong equilibrium for ε = ε*(k)) | ε*(k) ≤ 1/(k − 1), which reads 1/2 for k = 3 (a result of [1] as stated in [2]); as of v1 of [2] this is the best known upper bound and whether it can be improved is left open | Every maximum cut is a 1/(2k)-approximate strong equilibrium, for every k ≥ 2. Hence ε*(k) ≤ 1/(2k) and ε*(3) ≤ 1/6. The constant 1/6 is attained by a maximum cut of a 9-vertex instance, and no rule for choosing among maximum cuts gives a better constant | Proof.paper |
| Lower bound on ε*(3) | ε*(3) ≥ 1511/21770 ≈ 0.0694, from a 6-vertex instance in v1 of [2] | ε*(3) ≥ 31943/428795 ≈ 0.07449, from an 8-vertex instance; exact check of all colourings and deviations | Empirical.exhaustive |

The exact value of ε*(3) lies in [0.07449, 1/6]; it is not determined here.

## Model

A weighted graph on a finite vertex set V with non-negative edge weights w(x, y). Every vertex is a player and picks one of k colours. A colouring is a map s: V → {0, ..., k − 1}. The payoff of v is

u_v(s) = sum of w(v, x) over all x with s(x) ≠ s(v).

The cut weight of s is cut(s) = (1/2) · sum over v of u_v(s). A colouring of maximum cut weight is a maximum cut. It is a Nash equilibrium.

Let ε ≥ 0. A colouring s is an ε-approximate strong equilibrium if there is no non-empty coalition C and colouring s' that agrees with s outside C such that u_v(s') > (1 + ε) u_v(s) for every v in C. This is the definition used in [2]. A member whose old payoff is 0 therefore qualifies as soon as its new payoff is positive. Let ε*(k) be the smallest ε such that every k-colour game has an ε-approximate strong equilibrium (the minimum exists because there are finitely many colourings; for a fixed instance it is the minimum over colourings of the best deviation ratio minus 1).

For ε = 0 these are the strong equilibria of [1]. As stated in [2], reference [1] proves that every Nash equilibrium is a 1/(k − 1)-approximate strong equilibrium.

## Result 1: every maximum cut is a 1/(2k)-approximate strong equilibrium

**Theorem 1.** Let k ≥ 2 and let s be a maximum cut of a weighted graph. Then s is a 1/(2k)-approximate strong equilibrium. Consequently ε*(k) ≤ 1/(2k); in particular ε*(3) ≤ 1/6.

*Proof.* Let C be a coalition and s' a colouring agreeing with s outside C, and suppose u_v(s') > (1 + 1/(2k)) u_v(s) for all v in C. A member with s'(v) = s(v) can be removed from C without changing s', and C stays non-empty (if nobody changed colour, no payoff changes). So C is exactly the set of movers, those with s'(v) ≠ s(v). Put

U = sum over v in C of u_v(s), G = sum over v in C of (u_v(s') − u_v(s)).

Summing the assumption gives G > U/(2k) (also if U = 0). We show 2k·G ≤ U, which is a contradiction.

*Types and edge classes.* A vertex has type ij if s(v) = i and s'(v) = j. Movers have i ≠ j; the other vertices have type ii. Below i, j, l, m denote pairwise different colours. Every edge between two vertices falls into one of the following classes (the weight of a class is denoted by the same letter).

| class | types of the two ends | under s | under s' |
|---|---|---|---|
| a0 | ii, ij | uncut | cut |
| a1 | jj, ij | cut | uncut |
| a3 | ll, ij | cut | cut |
| b4 | ij, il | uncut | cut |
| b5 | ij, ji | cut | cut |
| b6 | ij, jl | cut | cut |
| b7 | ij, lj | cut | uncut |
| b8 | ij, lm | cut | cut |

The remaining edges join two non-movers or two movers of the same type. All colourings used below give vertices of the same type the same colour and never recolour non-movers, so such edges never change status. They add 0 to G, and add 0 to U as well (edges between two non-movers are not counted, edges between two movers of the same type are uncut under s). An edge between two movers is counted twice in U and in G. Hence

(1) U = a1 + a3 + 2(b5 + b6 + b7 + b8), G = a0 − a1 + 2·b4 − 2·b7.

*First comparison, with s'.* Since s is a maximum cut, cut(s') ≤ cut(s). Only the classes a0, a1, b4, b7 change status, so

(2) D := a0 − a1 + b4 − b7 ≤ 0.

*Second comparison, with random recolourings.* Fix a colour c. Let τ be a uniformly random injective map from the k − 1 colours other than c into all k colours; then τ(j) is uniform on the k colours for each j ≠ c. Define the colouring t_c from s as follows. A mover of type ic (it wants to enter c) gets colour c. A mover of type cj (it wants to leave c) gets colour τ(j). Every other vertex keeps its colour. Since s is a maximum cut, E[cut(t_c)] ≤ cut(s) for every c. Let E be the sum over c of E[cut(t_c) − cut(s)]; then E ≤ 0. The coefficient of every edge class in E is computed edge by edge; only the colours c that occur in the type of a moving end matter.

| class | coefficient in E |
|---|---|
| a0 | 2 − 1/k |
| a1 | −(1 + 1/k) |
| a3 | −1/k |
| b4 | 3 |
| b5 | −2/k |
| b6 | −2/k |
| b7 | −(1 + 2/k) |
| b8 | −2/k |

For example, for a0 (ends of type ii and ij, uncut under s): for c = j the mover goes to j and the edge is cut (+1); for c = i the mover goes to τ(j) and the edge is cut unless τ(j) = i (+(1 − 1/k)); other colours c do not move any end. The other rows are computed in the same way. Multiplying by k:

(3) k·E = (2k − 1)·a0 − (k + 1)·a1 − a3 + 3k·b4 − 2·b5 − 2·b6 − (k + 2)·b7 − 2·b8 ≤ 0.

*Conclusion.* By (1),

2k·G − U = 2k·a0 − (2k + 1)·a1 − a3 + 4k·b4 − 2·b5 − 2·b6 − (4k + 2)·b7 − 2·b8,

and by (2) and (3),

k·D + k·E = (3k − 1)·a0 − (2k + 1)·a1 − a3 + 4k·b4 − 2·b5 − 2·b6 − (2k + 2)·b7 − 2·b8.

The difference is (k·D + k·E) − (2k·G − U) = (k − 1)·a0 + 2k·b7 ≥ 0. Therefore 2k·G − U ≤ k·D + k·E ≤ 0. For k = 2 the classes with three or four different colours are empty and the argument is unchanged. ∎

Since a maximum cut exists in every game, ε*(k) ≤ 1/(2k) for all k ≥ 2, which is smaller than 1/(k − 1) for every k ≥ 3. For k = 2 every maximum cut is even a strong equilibrium (Lemma 2 of [2]).

**Sharpness for maximum cuts at k = 3.** The 9-vertex instance `sim/tight_maxcut9.json` has one vertex for each type ij in {0,1,2}^2. Over all 3^9 colourings the maximum cut weight is 30. The colouring s (first index of the type) has cut weight 30, and when the six vertices with i ≠ j switch to their second index, each of them raises its payoff from 6 to 7. So this maximum cut is not an ε-approximate strong equilibrium for any ε < 1/6, and the constant 1/(2k) cannot be improved for arbitrary maximum cuts at k = 3. Other colourings of this graph may still be stable, so this says nothing about ε*(3) itself.

**No rule for choosing a maximum cut gives a better constant.** Let W be the 9-vertex matrix, s as above, and T the complete tripartite graph with weight 1 between vertices whose s-colours differ (27 edges). For an integer M ≥ 1 take X = M·W + T. For every colouring t, cut_X(t) = M·cut_W(t) + cut_T(t) ≤ 30M + 27, with equality only if cut_W(t) = 30 and all 27 edges of T are cut. The latter means that t is a proper 3-colouring of the complete tripartite graph, so t is a renaming of s. Hence s is the only maximum cut of X up to renaming. Each of the six movers has payoff 6M + 6 under s and, in T, 4 of its 6 edges are cut under s', so its payoff under s' is 7M + 4; the factor is 1 + (M − 2)/(6M + 6). So the unique maximum cut of X is not an ε-approximate strong equilibrium for any ε < (M − 2)/(6M + 6), which tends to 1/6. An exact enumeration for M = 1000 confirms: the maximum cut weight is 30027, attained only by the renamings of s, and the movers go from 6006 to 7004, a factor 1 + 499/3003.

## Result 2: an 8-vertex instance with no ε-approximate strong equilibrium for ε < 0.07449

For an instance, let g be the minimum over colourings s of the maximum over colourings s' (not a renaming of s) of min over movers v of u_v(s')/u_v(s). If g > 1, every colouring has a deviation in which every mover gains the factor g, so there is no ε-approximate strong equilibrium for ε < g − 1, and ε*(3) ≥ g − 1.

The Max-3-Cut game on the weighted graph with vertices 0, ..., 7 and weight matrix

```
0       646002  1000000 110406  514760  7422    91402   672939
646002  0       781118  0       414635  46103   260866  446129
1000000 781118  0       154989  514760  53525   460738  672939
110406  0       154989  0       0       0       44584   133498
514760  414635  514760  0       0       0       414635  0
7422    46103   53525   0       0       0       46103   0
91402   260866  460738  44584   414635  46103   0       0
672939  446129  672939  133498  0       0       0       0
```

(`sim/inst8_best.json`) has g − 1 = 31943/428795 ≈ 0.0744948, computed in exact integer arithmetic over all 1094 colourings up to renaming and all 3^8 deviations of each. The 7-vertex instance `sim/inst7_best.json` gives g − 1 = 10676343/143770468 ≈ 0.0742596, and a coarser integer instance with largest weight 90 (`sim/inst7_D90.json`) gives g − 1 = 1/14 ≈ 0.0714.

## Checks

All scripts use Python 3 with the standard library only, from the folder `sim/`.

- `python3 check_table.py` recomputes the coefficient table of Result 1 for k = 3, 4, 5 with exact fractions, by enumerating all injective maps τ, and checks the final inequality 2k·G − U ≤ k·D + k·E for every edge class. It also checks the 9-vertex instance (maximum cut 30 over all 3^9 colourings, six movers going from payoff 6 to 7).
- `python3 verify.py inst8_best.json`, `inst7_best.json` and `inst7_D90.json` print the exact value g − 1 of Result 2 over all colourings and deviations.

## Not formalized

The proof of Theorem 1 is a written proof; there is no Lean proof. The coefficient table and the instances in Results 1 and 2 are checked by the exact scripts above.

## References

1. L. Gourvès, J. Monnot. The max k-cut game and its strong equilibria. Theory and Applications of Models of Computation (TAMC 2010), LNCS 6108, 234-246, doi:10.1007/978-3-642-13562-0_22.
2. Weighted Max-k-Cut games need not have strong equilibria. Preprint, version 1, 6 December 2026, doi:10.5281/zenodo.24887104.

## Use of AI

Claude Sonnet 5.5 and Claude Opus were used to find the instance and the proof, write the code and draft this text.
