# Near-winners in spatial voting: the exact constant in dimensions three and four

## Problem
Voters are points in R^d, and each voter prefers the closer of two proposals. A proposal that no other one beats by majority usually does not exist for d >= 2. So one gives the proposal p an advantage:
for a number beta <= 1, p is a *beta-plurality point* if for every other proposal q at least half of the voters v satisfy beta |p - v| <= |q - v|.
Let beta*(d) be the largest beta such that every finite set of voters in R^d has a beta-plurality point. How large is it?

## Previous best
- beta*(1) = 1 and beta*(2) = sqrt(3)/2 = 0.866 [1]. For every d >= 2, beta*(d) <= sqrt(3)/2 [1].
- d = 3: at least 1/sqrt(3) = 0.577 [1]. d >= 4: at least 0.557 [2].
- Closing the gap for d > 2 is named as one of the main open problems in [1]; beta*(d) = sqrt(3)/2 for every d >= 2 is conjectured in [2].
- In general metric spaces the constant is 1/2 [3]; that result gives nothing better for R^d.

## Result
1. beta*(3) = beta*(4) = sqrt(3)/2. This proves the conjecture in dimensions three and four.
2. beta*(d) >= sqrt(2/3) = 0.816 for every d.
3. For every d >= 2 the conjecture is equivalent to a finite statement about spherical caps: if unit vectors e_1, ..., e_m have 0 in their convex hull and some probability measure on the sphere gives
   mass above 1/2 to every cap {u : <u, e_i> >= c}, then c <= 1/2.
4. If a winning majority must be larger than a share tau of the voters, 1/2 <= tau < 1, the advantage 1/sqrt(2 - tau) is enough in every dimension, and sqrt(3)/2 is enough as soon as tau >= (d-1)/(d+1), d >= 2.

## Idea of the proof
For every point o take the smallest ball around o that holds more than half of the voters. A proposal p is a beta-plurality point exactly if beta times the distance from p to o is at most the radius of this ball, for every o.
Choose p so that the largest quotient of distance and radius is as small as possible. Then the critical balls pull p in directions that balance each other. Seen from p, each of these balls lies in a spherical cap, all caps
have the same opening angle, and each holds more than half of the voters. So any two caps meet, and some direction lies in caps of more than half of the total weight. Comparing the balance of the directions with these overlaps
bounds the opening angle. In dimensions three and four at most four or five caps matter, and a short case analysis gives the exact value.

## Scope and limits
- For d >= 5 the exact value is open; it lies between 0.816 and 0.866.
- A further paper on lower bounds in general metric spaces (arXiv 2606.07285, 2026) is known to us only as cited in [3]; it was not read.
- The results are about existence. How to find such a point quickly is not treated.
- The proofs are complete and short, and use no computer. Not peer reviewed. To our knowledge the results are new.

## Files
PROOF.md: complete proofs.

## References
[1] On beta-plurality points in spatial voting games. SoCG 2020; ACM Transactions on Algorithms 17, 2021. arXiv 2003.07513.
[2] Plurality in spatial voting games with constant beta. AAAI 2021; Discrete & Computational Geometry, 2024. arXiv 2005.04799.
[3] Optimally selecting representative agents from a metric space. arXiv 2608.29097, 2026.
