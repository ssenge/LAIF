# Myopic sequential price of stability of broadcast games

Posted 2026-12-24.

## Result

| Problem | Previous best bound | Our bound | Status |
|---|---|---|---|
| Myopic sequential price of stability of the broadcast network design game (every node other than the target holds a player), equal cost sharing | 4/3 ≤ PoS ≤ 4 [1, Thm 6.2 of the journal version for the upper bound]; the lower bound 4/3 is the value on rings | At least 2: a family of broadcast instances on which every order of arrival ends in the same network, of cost 2n against OPT = 2 + (n − 1)(1 + η), so the ratio 2n/(2 + (n − 1)(1 + η)) tends to 2 | Proof.paper; exact rational checks for n = 3 to 6 |

The same instances have the optimum itself as a Nash equilibrium, so the ordinary price of stability is 1 there: the loss comes only from the myopic dynamics.

## Model

The model of [1], Sections 2 and 6. An undirected graph has edge costs c_e ≥ 0 and a common target t. Every terminal holds one player, who connects to t by a simple path. The cost of an edge is shared equally among the players whose path contains it. In myopic sequential play the players arrive one by one in an order π. A player who arrives picks a path minimising the sum of c_e/(x_e + 1) over its edges, where x_e is the number of players already present whose path contains e, as if no further player came, and never changes it. Ties may be broken in any way. The cost of the outcome is the total cost of the edges used by at least one player, and OPT is the cost of a cheapest tree connecting all terminals to t. The myopic sequential price of stability is the supremum over all instances of the cost of the outcome of the best order of arrival, with ties broken in the worst way, divided by OPT. In a broadcast game every node other than t holds a player.

## Theorem 1

Let n ≥ 3 and 0 < η < 1 − 2/n. The graph H(n, η) has the nodes t, v₁, …, v_n, one player at each v_i, the edges {t, v_i} of cost 2 for i = 1, …, n, and the edges {v₁, v_j} of cost 1 + η for j = 2, …, n. There are no other edges. Then:

1. For every order of arrival and every way of breaking ties, every player takes its edge {t, v_i}. The outcome costs 2n.
2. OPT = 2 + (n − 1)(1 + η), attained by the tree with the edges {t, v₁} and {v₁, v_j}.
3. The star of item 1 and the tree of item 2 are both Nash equilibria of the game with all n players.

Hence the myopic sequential price of stability of broadcast games is at least 2n/(2 + (n − 1)(1 + η)), which is increasing in n and tends to 2 when η → 0 and n → ∞. The value 2 is the supremum of the ratios of this family and is not attained by it. The ordinary price of stability of H(n, η) is 1.

### Proof

**Item 1.** By induction over the arrivals we show that every player present at the moment of an arrival uses its own edge {t, v_i} and no other edge is used. Let player j arrive. The edge {t, v_j} is unused, so the direct path has the value 2. Every other simple path P from v_j to t has at least two edges, and it ends with an edge {t, v_k} with k ≠ j, which is used by at most player k, so its share is at least 2/2 = 1. Its first edge leaves v_j and is not incident to t, so it is a hub edge {v₁, v_j} (if j ≠ 1) or {v₁, v_k} (if j = 1), which is unused and contributes 1 + η in full. Hence the value of P is at least (1 + η) + 1 = 2 + η > 2. The direct path is the unique minimiser, so ties play no role, and the induction closes.

**Item 2.** All nodes are terminals, so a cheapest tree is a minimum spanning tree. Kruskal's rule takes the n − 1 edges of cost 1 + η first, and they connect v₁, …, v_n. The cheapest remaining edge costs 2 and joins t to them. This gives 2 + (n − 1)(1 + η).

**Item 3.** In the star every player pays 2. A simple path of v_j (j ≠ 1) other than the direct one starts with the hub edge {v₁, v_j}, which nobody else uses, so it pays 1 + η for it; it continues with {v₁, t}, shared with player 1, for 1 (total 2 + η), or with {v₁, v_k} and {v_k, t} (k ≠ 1, j), for at least (1 + η) + 1 more (total above 2). A simple path of v₁ other than the direct one is v₁, v_k, t, which costs (1 + η) + 1 = 2 + η. So no deviation helps. In the tree, v₁ pays 2/n and v_j pays (1 + η) + 2/n, which is below 2 because η < 1 − 2/n. The direct edge of v_j is used by nobody else, so it costs 2. The path v_j, v₁, v_k, t costs (1 + η) + (1 + η)/2 + 2 > 2. For v₁, the path v₁, v_j, t costs (1 + η)/2 + 2 > 2 > 2/n. So no deviation helps. ∎

The numbers n = 3, 4, 5, 6 with η = 1/1000 are 1000/667, 8000/5003, 2500/1501, 800/467.

## A limit of star-type outcomes

**Proposition 2.** Let a broadcast game be given in which, in every order of arrival, the direct star (every player takes its own edge {t, v_j}, of cost d_j) is a possible outcome of myopic play. Then the star costs at most 2 · OPT.

*Proof.* Let {v_j, v_k} be an edge of cost c. Take an order in which k arrives before j. When j arrives, the path v_j, v_k, t has the value c + d_k/2, and j chooses its direct edge, so d_j ≤ c + d_k/2. With the roles exchanged, d_k ≤ c + d_j/2. If d_j ≥ d_k, then c ≥ d_j − d_k/2 ≥ d_j/2, and if d_k ≥ d_j, then c ≥ d_k − d_j/2 ≥ d_k/2. In both cases c ≥ max(d_j, d_k)/2. An edge {t, v_j} costs d_j ≥ d_j/2. Root an optimal spanning tree at t. Its parent edge of node v_j costs at least d_j/2, so OPT ≥ Σ d_j / 2. ∎

In broadcast games where the star is the outcome in every order, Theorem 1 is therefore the best possible family; the proposition says nothing about other outcomes.

## Remark: multicast games with nodes that hold no player

If one node h holds no player, the same mechanism gives a ratio that tends to 4, which is the upper bound of [1, Thm 6.2]. Let S(n, δ) have the nodes t, v₁, …, v_n (players) and h, the edges {t, v_i} of cost 4, the edges {h, v_i} of cost 1 + δ, and the edge {t, h} of cost 3. In every order every player takes its direct edge {t, v_i}: the direct path has the value 4; the path through h alone has the value 3 + (1 + δ) = 4 + δ, since {t, h} is unused; the path through h and another player's node v_k costs 2(1 + δ) + 4/2 = 4 + 2δ. The outcome costs 4n, while the tree through h costs 3 + n(1 + δ), so the ratio tends to 4n/(n + 3) and then to 4. The bound 4ρ/(ρ + 3) for the price of stability when the knowledge graph is chosen as a function of the instance appears in [2]; players with full knowledge of the earlier arrivals correspond to myopic play. The case of broadcast games, where every node holds a player, cannot use such a hub: Proposition 2 shows that outcomes of the star type are limited to 2 there. `sim/steiner_hub.py` checks S(n, δ) exactly for n = 2, …, 5.

## Checks

`sim/hub_family.py` and `sim/steiner_hub.py` (Python 3, standard library only, exact rational arithmetic) builds H(n, η) for n = 3, …, N, plays every order of arrival with every simple path, asserts that the minimiser is unique and is the direct edge at every step, recomputes OPT by Kruskal and, for n ≤ 6, by brute force over all edge subsets, asserts that the star and the tree are Nash equilibria, and asserts the ratio 2n/(2 + (n − 1)(1 + η)). Run with `python hub_family.py 6`.

## Not formalized

The statements above are not yet in Lean.

## References

1. A. Mamageishvili, M. Mihalák, S. Montemezzani. Improved bounds on equilibria solutions in the network design game. Int. J. Game Theory 47 (2018) 1113–1135; arXiv:1507.04222 (earlier version: Multicast network design game on a ring).
2. V. Bilò, A. Fanelli, M. Flammini, L. Moscardelli. When ignorance helps: graphical multicast cost sharing games. Theoret. Comput. Sci. 411 (2010) 660–671.

## Use of AI

Claude Sonnet 5.5 was used to find the construction and the proof, write the code and draft this text.
