# How much can adaptivity gain when an overflow costs everything?

## Problem
A knapsack has capacity 1. Each of n items has a known value v and a random size S with known law; sizes are independent. Items go in one at a time, and
the size of an item is seen when it is inserted. One may stop at any time and keep the total value, but if the total size ever exceeds 1, everything is lost
(the "risky", "fixed-set" or "blackjack" variant). An adaptive policy may use the sizes seen so far; a non-adaptive one fixes its set of items in advance.

Let mu = E min(S,1), w = v Pr(S <= 1), and let Phi be the fractional optimum: the largest sum of w x with 0 <= x <= 1 and sum of mu x at most 1.
ADAPT and ALG are the best expected values of adaptive and non-adaptive policies.

## Previous best bounds
- ADAPT <= 2 Phi, taken over from the variant in which only the overflowing item is lost [1, Theorem 3.1], [2, Proposition 2]. It was conjectured that
  ADAPT <= 1.5 Phi [2, Remark 2]. The same remark states 1 + 1/e as a lower bound for the constant, from a family of equal small items; that family by itself
  gives 3/e = 1.104 (PROOF.md, Section 6). One more item raises it to 1 + 1/e (PROOF.md, Section 4).
- Adaptivity gap ADAPT/ALG at most 8.47 [2, Theorem 1], before that 9.5 [1, Theorem 9.1]; at least 2 [2, Theorem 8].
- Policies that look at the knapsack only O~(1/eps) times reach ADAPT/(6.44 + eps) [2, Theorem 4].

## Result
1. ADAPT <= (1 + 1/e) Phi = 1.368 Phi, and the constant is best possible. This proves the conjecture, with the exact constant.
2. With raw values v in place of w in the fractional optimum, the exact constant is 3/e = 1.104.
3. If every item has effective value w <= g Phi (g <= 1), then ADAPT <= c(g) Phi with an explicit c(g) that rises from 3/e = 1.104 to 1 + 1/e = 1.368.
4. ALG >= 0.27 Phi. The best factor known so far was phi^-3 = 0.236, phi the golden ratio [2].
5. From 3 and 4, the adaptivity gap is at most c(0.27)/0.27 = 4.207. The same number bounds the gap between fully adaptive policies and policies with one look
   (before: 8.26 [2, Theorem 2]).
6. The adaptivity gap is at least 2.211: an explicit instance with eight items, computed in exact arithmetic (PROOF.md, Section 11.4). A six-item instance that can be checked by hand
   gives 2.086 (Section 11.2). Before: 2 [2, Theorem 8].
7. For every small eps, some policy that looks at the knapsack O((1/eps) log(1/eps)) times reaches ADAPT/(4 + O(sqrt eps)). If all mu are at most eps, the
   ratios are 4.415 with no look, 3.725 with one look and 3 with many looks, up to terms that vanish with eps.

## Idea of the proof
Follow two numbers while a policy runs: the scaled mean size inserted so far, m, and the actual size used, s. The function W(m,s) = 1 + (1-s) exp(-(1-m)/(1-s))
for m < 1, and m + 1 - s for m >= 1, cannot increase in expectation, whatever item is inserted, if it is set to 0 after an overflow. It starts at 1 + 1/e and
is at least m when the policy stops. So the scaled mean size that a policy can carry home is at most 1 + 1/e, which turns the policy into a fractional
solution. Other starting functions in the same scheme give result 3. For result 4, a set of items is split in two groups of similar mean; two independent sums
with means a and b stay below 1 with probability at least min{(1-a)(1-b), 1 - b/(1-a), 1 - a/(1-b)}, an inequality of the type studied in [3, 4]. That is better
than Markov's inequality for the whole set. The complete proof, with all cases, is in PROOF.md.

## Scope and limits
- Risky policies are compared with risky policies. The earlier bounds 9.5 and 8.47 also hold against the stronger adaptive optimum of the other variant.
- Result 7 counts looks at the knapsack. It says nothing about running time.
- Two older papers on this variant were not available to us in full: a 2014 article on adaptivity in the stochastic blackjack knapsack problem and a 2018 article with lower bounds for
  related variants. Reference [2] quotes the 2014 bounds as 11.66 in general, 8 for Bernoulli sizes and 1.5 for two items, and names 1.5 as the best earlier lower bound for the variant used here.
- The programs in sim/ recompute the instances behind result 6 in exact fractions (python3 sim/gap_instance.py, sim/gap8.py, sim/exact_gap.py, each about a second).
- To our knowledge the results are new.
- The adaptivity gap itself is still open, between 2.211 and 4.207. With Phi as the reference this route cannot go below about 3.7.

## References
[1] Approximating the stochastic knapsack problem: the benefit of adaptivity. Mathematics of Operations Research 33(4), 945-964, 2008.
[2] Stochastic knapsack: semi-adaptivity gaps and improved approximation. arXiv 2602.24042v2, 2026.
[3] Bounds for the distribution function of a sum of independent, identically distributed random variables. Ann. Math. Statist. 26(3), 439-449, 1955.
[4] On a Chebyshev-type inequality for sums of independent random variables. Ann. Math. Statist. 37(1), 248-259, 1966.
