# Two additive agents with unequal budgets: eight goods without a competitive equilibrium

*29 December 2026*

**Setting.** A finite set M of indivisible goods is divided between two agents. Agent i has a positive value v_i(g) for every good g and the additive value v_i(X) = Σ_(g∈X) v_i(g) for a bundle X. Agent 1 has the budget r > 0 and agent 2 the budget 1. A competitive equilibrium at the ratio r consists of prices p(g) ≥ 0 and a division of M into S for agent 1 and T for agent 2 such that

- p(S) ≤ r and p(T) ≤ 1,
- every bundle X with v_1(X) > v_1(S) costs p(X) > r,
- every bundle Y with v_2(Y) > v_2(T) costs p(Y) > 1.

**Question.** Is there an equilibrium for almost every ratio r, for all additive values v_1 and v_2? This is the case of two agents with different additive values and arbitrary unequal budgets, which is left open in [1] and, for five or more goods, in [3]. Existence is known for budgets that are close to equal but not equal, and for identical preferences at generic budgets [1]. For three and four goods it is known for almost all ratios, also for monotone preferences [2, 3]. For at most five goods and generic values it was proved with a computer for every r ≠ 1 [4], where the same is conjectured for every number of goods.

## Result

| | a₁ | a₂ | b | c₁ | c₂ | d | x | f |
|---|---|---|---|---|---|---|---|---|
| v_1 | 24 | 24 | 27 | 18 | 18 | 15 | 14 | 50 |
| v_2 | 24 | 24 | 27 | 18 | 18 | 15 | 14 | 64 |

**Theorem.** For these eight goods there is no competitive equilibrium for any budget ratio r with 2 ≤ r ≤ 17/8. The same holds for all real values that differ from these by less than 1/8 for every good and agent.

**Corollary.** For every m ≥ 8 there is a nonempty open set of pairs of additive values on m goods such that no competitive equilibrium exists for any r in [2, 17/8]. So existence for almost every ratio does not hold for two additive agents with eight or more goods, and Conjectures 6 and 7 of [4] do not hold for eight goods. After exchanging the agents the interval is [8/17, 1/2].

The cases of six and seven goods are not covered.

## Proof of the theorem

Let S, T and p be an equilibrium at the ratio r. Then p(M) = p(S) + p(T) ≤ r + 1. Let U = {x, f}. We have v_1(U) = 64 and v_2({f}) = 64.

**Two cases.** At least one of the following holds:

- (I) T = U or v_1(T) > v_1(U);
- (II) T = {f} or v_2(T) < v_2({f}).

First let f ∈ T. All goods other than f have a value of at least 14 for agent 1, and only x has the value 14. So T = {f}, or T = U, or v_1(T) > 50 + 14 = 64. Now let f ∉ T. Then v_1(T) = v_2(T). The values of a₁, a₂, b, c₁, c₂, d are divisible by 3, and 14 leaves the remainder 2. So the value of T leaves the remainder 0 or 2, whereas 64 leaves the remainder 1. Hence v_1(T) = v_2(T) ≠ 64, and one of the two inequalities holds.

**Case (I) gives r < 2.** First, p(U) ≤ 1. For T = U this is the budget of agent 2. Otherwise v_1(T) > v_1(U), so agent 1 prefers M∖U to S. Then p(M∖U) > r, and p(U) < r + 1 - r = 1.

Let A = {a₁, a₂, d} and B = {b, c₁, c₂}. Both have the value 63 < 64 ≤ v_1(T) for agent 1, so agent 1 prefers M∖A and M∖B to S. Hence p(M∖A) > r and p(M∖B) > r. The sets A, B and U form a partition of M, so the sum of these two prices is p(M) + p(U). Therefore 2r < p(M) + p(U) ≤ (r + 1) + 1, and r < 2.

**Case (II) gives r > 17/8.** Here v_2(T) ≤ 64. So agent 2 prefers every bundle of value above 64 to T, and every such bundle costs more than 1. This applies to the following 17 bundles, counted with multiplicity.

| Bundle | Multiplicity | Value v_2 |
|---|---|---|
| {c₁, c₂, d, x} | 5 | 65 |
| {a₁, a₂, c₁} | 2 | 66 |
| {a₁, a₂, c₂} | 2 | 66 |
| {a₁, b, c₁} | 1 | 69 |
| {a₂, b, c₂} | 1 | 69 |
| {a₁, b, x} | 3 | 65 |
| {a₂, b, d} | 3 | 66 |

Each of the seven goods other than f lies in exactly 8 of the 17 bundles. So 8·p(M∖{f}) > 17. If T = {f}, then r ≥ p(S) = p(M∖{f}) > 17/8. Otherwise v_2(T) < v_2({f}), so also p(f) > 1, and r + 1 ≥ p(M) > 17/8 + 1. In both cases r > 17/8.

Every division belongs to case (I) or (II), so there is no equilibrium for 2 ≤ r ≤ 17/8.

**Other values.** For the values in the table, the case distinction shows that every T satisfies T = U, T = {f}, v_1(T) > v_1(U) or v_2(T) < v_2({f}). Apart from this, the proof uses the values only through strict inequalities between the values of two bundles for the same agent. All values in the table are integers, so the two sides differ by at least 1. If each of the eight values of an agent changes by less than 1/8, the difference of two bundle values changes by less than 1, and all these inequalities remain true. ∎

## Proof of the corollary

The values allowed in the theorem form an open set, which gives the case m = 8. Now let m > 8. Take values v_1, v_2 of the theorem for which different bundles have different values, for each agent; this excludes only finitely many hyperplanes. Add m - 8 goods, and let E be the set of these goods. Give them positive values such that for each agent the total value of E is smaller than every difference between the values of two different bundles of M. Suppose that S, T and p are an equilibrium of the larger market at the ratio r. Then S∩M, T∩M and the prices of the goods in M are an equilibrium of the market on M at the ratio r. The budgets suffice, because prices are nonnegative. If X ⊆ M and v_1(X) > v_1(S∩M), then v_1(X) > v_1(S∩M) + v_1(E) ≥ v_1(S), so p(X) > r. The same argument applies to agent 2. By the theorem there is no such r in [2, 17/8]. All conditions on the values are strict inequalities, so they hold on an open set. This proves the first statement, and the second one follows from it.

Conjecture 7 of [4] says that for generic values, where different bundles have different values for each agent, an equilibrium exists at every r ≠ 1. Every nonempty open set of values contains generic ones, so the statement above contradicts it for m ≥ 8. The scaling v_i(M) = 1 used in [4] does not change the equilibria. Conjecture 6 of [4] implies existence for all but finitely many ratios [4, Theorem 5], so it does not hold in general either. For the exchange of the agents divide all prices and both budgets by r, so that the ratio becomes 1/r. ∎

## Computer check

The proof needs no computer. The program [sim/check_splits.py](sim/check_splits.py) confirms the theorem independently of it: for each of the 256 divisions of the eight goods it gives multipliers in rational numbers which show that the linear conditions on p and r have no solution with 2 ≤ r ≤ 17/8.

## Scope

- The theorem is about exact equilibria with additive values and two agents. It does not concern approximate equilibria.
- The interval [2, 17/8] is the one covered by the proof for these values. It is not claimed to be the widest one for other values.
- The proof is not formalized in Lean.

## References

1. M. Babaioff, N. Nisan, I. Talgam-Cohen. Competitive equilibrium with indivisible goods and generic budgets. Mathematics of Operations Research 46(1), 382-403, 2021. arXiv:1703.08150.
2. M. Babaioff, N. Nisan, I. Talgam-Cohen. Competitive equilibrium with generic budgets: beyond additive. arXiv:1911.09992, 2019.
3. E. Segal-Halevi. Competitive equilibrium for almost all incomes: existence and fairness. Autonomous Agents and Multi-Agent Systems 34(1), 26, 2020. arXiv:1705.04212.
4. T. Atashbar. Competitive equilibrium with unequal budgets for two agents with additive values: proved cases, counterexamples and an overlap conjecture. Hexagon preprint 2612.00630, version 1, 2026.
