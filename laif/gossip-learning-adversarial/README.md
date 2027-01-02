# Can agents without memory learn when the rewards keep changing?

2 January 2027. Status: written proofs, with numerical checks.

## Question

There are n agents and m actions. In each round every agent takes one action and sees its reward, and then it sees the action and the reward of one randomly chosen agent. The protocol is memoryless: the next action depends only on these two actions and rewards, and the rule is the same in all rounds (Property 1 in [1]). The regret R(T) is the difference between the total expected reward of the best fixed action in T rounds and the average total expected reward of the agents.

The rewards may change over time in an adversarial way. In [1, Theorem 2.10] a memoryless protocol with R(T) = O(√(T·log m)) is given for horizons T up to a constant times log n. In [1, Section 3] it is asked whether other memoryless protocols can have sublinear regret for longer horizons.

## Results

The protocol is the one of [1] with a small amount of exploration. The same exploration step, for the same reason, is used in [2], in a closely related protocol for rewards that are drawn at random with fixed means. There the average regret is bounded by a constant that depends on the adoption rule, for very large n, and options that change over time are named as an open direction. With probability γ an agent takes a uniformly random action. Otherwise it takes the action of the other agent with probability β times the reward of that agent, and keeps its own action if not. Rewards lie in [0, 1], and n is a multiple of m.

1. **Upper bound for every horizon.** For β ≤ 1/2 and γ = β·m/n, against every adversary that may react to the shares of the actions,

   R(T) ≤ (log m)/β + 2βT + 2·(m/n)·T.

   With the best β this is R(T) ≤ 2·√(2T·log m) + 2·(m/n)·T for every T. So the regret is O(√(T·log m)) for all T up to (n/m)²·log m, and the question is answered: yes. With β = m/(2n) the protocol does not depend on T, and the average regret R(T)/T is at most 3m/n + 2n·log m/(m·T) for every T.

2. **A limit for every memoryless protocol.** For two actions and even n, every protocol with Property 1, also one that is chosen for n and T, has R(T) ≥ T/(100n) for some fixed law of the rewards. So with n fixed, the average regret cannot go to zero. For two actions the smallest possible worst-case regret is of order √T + T/n for every T.

3. **A limit for copying protocols with many actions.** Take any protocol that explores uniformly with some probability and otherwise keeps its own action or copies the other agent, with a rule as in [1]. Against a suitable adversary its long-run average regret is at least a constant times m/n. So the term m/n in result 1 has the best possible order for such protocols. Without exploration the long-run average regret is at least 1/2.

## Idea

*Upper bound.* Let X be the number of agents on the best action. The proof follows the harmonic number H_X = 1 + 1/2 + ... + 1/X instead of the logarithm of the share. Its expected change in one round can be bounded from below with all randomness of the agents included. The small number of agents that arrive by exploration pays for the loss from randomness, and β·m/n is enough for that. No comparison with a process without noise is needed, and n need not be large.

*Limits.* With two actions, the number of agents on action 1 is a Markov chain with n + 1 states. Such a chain cannot tell two reward laws apart that differ by less than about 1/n. For many actions, a protocol with little exploration loses an action completely for long times, and a protocol with much exploration pays for it in every round.

## Scope

- The regret is the one of [1]: the best fixed action is compared in expectation. Bounds with high probability are not covered.
- Every agent can meet every other agent. Other graphs are not covered.
- Result 1 holds for rewards in [0, σ] with means at most 1 as well, with constants that depend on σ. If n is not a multiple of m, log m is replaced by a slightly different number.
- Result 3 is about protocols with parameters that do not depend on T. A lower bound of order m/n for all memoryless protocols with three or more actions is open.
- Agents must be able to name all m actions.
- The numerical checks use exact small cases and a simulation with n = 1000 and m = 4.
- Nothing on this page is formalized in Lean.

To our knowledge the results are new. Uniform exploration is a standard tool, and its use in this kind of protocol is from [2].

## Use of AI

Claude Opus 5.6 was used to find and write the proofs and scripts.

## Files

- [proofs/PROOFS.md](proofs/PROOFS.md): all statements with proofs
- [sim/check.py](sim/check.py): numerical checks

## References

1. J. Lazarsfeld, D. Alistarh. Simple opinion dynamics for no-regret learning. Theorem and section numbers are those of arXiv:2306.08670
2. L. E. Celis, P. M. Krafft, N. K. Vishnoi. A distributed learning dynamics in social groups. PODC 2017. arXiv:1705.03414
