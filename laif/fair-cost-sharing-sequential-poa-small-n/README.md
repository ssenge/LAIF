# Sequential price of anarchy of fair cost sharing games with few players

Posted 2026-12-25.

## Result

| Problem | Previous best bound | Our bound | Status |
|---|---|---|---|
| Sequential price of anarchy of fair cost sharing games with n = 2 players, arbitrary strategy sets (model below) | [2] states n + 1 − H_n ≤ SPoA ≤ n for fair cost sharing games, which reads 3/2 ≤ SPoA ≤ 2 at n = 2; the relation of the game model there to the model below is not claimed | Exactly 3/2: a two-player game with ratio 3/2 and an upper bound of 3/2 for all strategy sets | Proof.paper |
| Sequential price of anarchy of fair cost sharing games with n = 3 players, arbitrary strategy sets | [2] states n + 1 − H_n ≤ SPoA ≤ n, which reads 13/6 ≤ SPoA ≤ 3 at n = 3 (same remark) | At least 9/4: a three-player game with 6 resources and ratio 9/4; a tie-free variant has ratio 897/400 = 2.2425 | Empirical.exhaustive |
| Sequential price of anarchy of fair cost sharing games with n = 4 players, arbitrary strategy sets | [2] states n + 1 − H_n ≤ SPoA ≤ n, which reads 35/12 ≈ 2.917 to 4 at n = 4 (same remark) | At least 546334159/172300000 ≈ 3.1708: a four-player game with 17 resource types and a unique subgame perfect equilibrium | Empirical.exhaustive |

## Model

A finite set of resources R, resource r has cost c_r ≥ 0. Player i has a finite set S_i of strategies, each a subset of R (arbitrary set systems). In a profile, the cost of every used resource is shared equally by its users, and the social cost is the total cost of the used resources. OPT is the cheapest profile, assumed positive. The players choose one after the other in a fixed order, and the order is the one that maximises the ratio (worst order). The outcome is a subgame perfect equilibrium (backward induction), and every tie is allowed to break either way (weak inequalities, any off-path continuation). SPoA is the supremum, over games, orders and equilibria, of the social cost of the equilibrium divided by OPT. The sequential price of anarchy is from [1]. Since the player names are arbitrary, it is enough to consider the order 1, 2, ..., n.

The statements below are for this model. We do not claim a relation to bounds that are stated for other game models.

## Result 1: SPoA = 3/2 for two players

**Lower bound.** P1 has the single strategy {x} with c_x = 1. P2 has the strategies {x} and {y} with c_y = 1/2. OPT = 1 (P2 joins x). After P1 plays {x}, P2 pays 1/2 on either strategy, so choosing {y} is an equilibrium choice and the social cost is 3/2. With c_y = 1/2 − ε the choice is strict and the ratio is 3/2 − ε.

**Upper bound.** Let (a*, b*) be an equilibrium outcome, where a* is the strategy of P1 and b* = β(a*) for the reply function β of P2 (β(a) is a best reply of P2 to a for every a). Let (a_o, b_o) be an optimal profile and b' = β(a_o). Write c_1, c_2 for the costs of the players and c(·) for the cost of a set of resources. Three equilibrium inequalities hold:

1. c_2(a*, b*) ≤ c_2(a*, b'), because β(a*) is a best reply of P2 to a*;
2. c_2(a_o, b') ≤ c_2(a_o, b_o), because b' is a best reply of P2 to a_o;
3. c_1(a*, b*) ≤ c_1(a_o, b'), because P1 chooses a* knowing that P2 replies β.

Adding 1 and 3 gives the social cost C = c_1(a*, b*) + c_2(a*, b*) ≤ c_1(a_o, b') + c_2(a*, b'). Put X = c(a_o ∩ b'), Y = c(b' \ a_o) and A = c(a_o). Then c_1(a_o, b') = A − X/2, and c_2(a*, b') ≤ c(b') = X + Y, so C ≤ A + X/2 + Y. By inequality 2, X/2 + Y = c_2(a_o, b') ≤ c_2(a_o, b_o) = c(b_o \ a_o) + c(a_o ∩ b_o)/2. Hence

C ≤ A + c(b_o \ a_o) + c(a_o ∩ b_o)/2 = OPT + c(a_o ∩ b_o)/2 ≤ (3/2) OPT,

because c(a_o ∩ b_o) ≤ OPT. This holds for every strategy sets, so SPoA(2) = 3/2.

## Result 2: a three-player game with ratio 9/4

Order 1, 2, 3. Resource costs: c(r0) = 1/2, c(r1) = 1/8, c(r2) = 3/4, c(r3) = 1/4, c(r4) = 3/4, c(r5) = 3/4.

| Player | Strategies |
|---|---|
| P1 | {r4}, {r5} |
| P2 | {r3, r5}, {r2, r3} |
| P3 | {r0}, {r1, r5}, {r2, r3}, {r3, r5} |

OPT = 1, attained by P1 = {r5}, P2 = {r3, r5}, P3 = {r3, r5} (cost 3/4 + 1/4). The equilibrium outcome P1 = {r4}, P2 = {r2, r3}, P3 = {r0} has cost 3/4 + 3/4 + 1/4 + 1/2 = 9/4. Exhaustive enumeration of all subgame perfect equilibria with all ties gives 8 equilibrium outcomes and the worst has ratio exactly 9/4.

The ratio is also approached without ties: a variant of the game with 9 resources and margins of size 1/1000 (given in `sim/games.py`) has a unique subgame perfect equilibrium and ratio 897/400 = 2.2425 with OPT = 1.

## Result 3: a four-player game with ratio above 3.17

Order 1, 2, 3, 4, with 2, 3, 3 and 5 strategies. The game has 17 resource types and every comparison of the players is strict, so the subgame perfect equilibrium is unique and no tie rule enters. The data is in `sim/n4_game.json`: resource r belongs to strategy j of player p exactly when bit j of `strategy_masks[p]` is set, and `cost` is exact. Backward induction ends in the profile (0, 0, 2, 0) of cost 546334159/172300000 ≈ 3.1708, and OPT = 1. For comparison, n + 1 − H_n of [2] is 35/12 ≈ 2.917 at n = 4 (relation to the model here not claimed).

## Checks

`sim/games.py` (Python 3, standard library only, exact rational arithmetic) builds the games above, enumerates all subgame perfect equilibria of the sequential game with all tie-breaks (`sim/brute_game.py`), and asserts the ratios 3/2, 3/2 − 1/1000, 9/4 (with OPT = 1 and 8 equilibrium outcomes) and 897/400 (with a unique equilibrium outcome). `sim/n4_game.py` runs plain backward induction on the four-player game and asserts that every choice is strict, that OPT = 1 and that the ratio is 546334159/172300000.

## Not formalized

The statements above are not yet in Lean. The values for three and four players are not determined: only the lower bounds 9/4 and 546334159/172300000 are shown, and the best upper bounds we have are the ones stated in [2] (3 and 4).

## References

1. R. Paes Leme, V. Syrgkanis, É. Tardos. The curse of simultaneity. Innovations in Theoretical Computer Science (ITCS) 2012, 60–67.
2. V. Bilò, M. Flammini, G. Monaco, L. Moscardelli. Some anomalies of farsighted strategic behavior. Theory of Computing Systems (2013), doi:10.1007/s00224-013-9529-1.

## Use of AI

Claude Sonnet 5.5 was used to find the games and the proof, write the code and draft this text.
