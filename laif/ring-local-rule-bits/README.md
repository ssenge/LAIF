# One fair bit per vertex beats QAOA on the ring of disagrees, and a better radius-2 rule

2026-12-26

Setting. Max-Cut on the cycle with n ≥ 2p + 2 vertices. Every vertex draws a private random label, applies one common rule to the labels within distance p, and outputs a bit; the value of a rule is the expected fraction of cut edges. Depth-p QAOA reaches (2p + 1)/(2p + 2) in this setting [2], and no rule can exceed (2p + 2)/(2p + 3) [1]. The model, the notation α_p^unr for the optimum over all rules, and the rules of [1] are used unchanged. A rule with q labels is a function f from [q]^(2p+1) to {0, 1}. With independent uniform labels its value is

  (number of words w in [q]^(2p+2) with f(w[:2p+1]) ≠ f(w[1:])) / q^(2p+2),

and q = 2^b labels correspond to b fair random bits per vertex. A rule with intervals of a uniform seed as labels is a rule of the model of [1].

## Results

| p | rule | value | QAOA | upper bound |
|---|---|---|---|---|
| 2 | 8 labels (3 bits) | 13901/16384 = 0.848450 | 0.833333 | 6/7 = 0.857143 |
| 3 | one bit | 113/128 = 0.882813 | 0.875000 | 8/9 |
| 4 | one bit | 465/512 = 0.908203 | 0.900000 | 10/11 |
| 5 | one bit | 945/1024 = 0.922852 | 0.916667 | 12/13 |
| 6 | one bit | 1911/2048 = 0.933105 | 0.928571 | 14/15 |
| 7 | one bit | 30777/32768 = 0.939240 | 0.937500 | 16/17 |
| 8 | one bit | 124017/131072 = 0.946175 | 0.944444 | 18/19 |

**Theorem 1.** For p = 2 there is a rule with 8 labels and value 13901/16384 = 0.848450. Hence 0.848450 ≤ α_2^unr ≤ 6/7. The previous best bound is 0.846181 [1].

**Theorem 2.** For every p from 2 to 8 there is a rule with one fair bit per vertex whose value exceeds (2p + 1)/(2p + 2). The exact values are listed above; for p = 2 the value is 27/32 [1]. Rules with b ≥ 2 bits beat QAOA as well, since a rule may ignore bits. Previously one-bit rules were known for p = 2 and p = 3 [1]. At p = 5 the value 945/1024 = 0.922852 is above the best rule value 0.922706 listed in [1], so 945/1024 ≤ α_5^unr ≤ 12/13.

**Theorem 3.** The one-bit values 27/32 (p = 2), 465/512 (p = 4) and 945/1024 (p = 5) are the maximum over all one-bit rules.

*Proof of Theorem 3.* Take uniform words w in [q]^(2p+2) and one extra uniform letter c. The periodic sequence with period w·c has 2p + 3 windows of length 2p + 2, which form a closed walk of odd length 2p + 3 in the de Bruijn graph, so at least one of its edges is uncut. Every window is uniform, so the number of cut words is at most q^(2p+2)(2p + 2)/(2p + 3). For q = 2 this gives the floors ⌊2^6·6/7⌋ = 54, ⌊2^10·10/11⌋ = 930 and ⌊2^12·12/13⌋ = 3780, which are the counts of the rules above. ∎

The values in Theorems 1 and 2 are exact counts: `sim/verify_rules.py` evaluates every rule table in `sim/rules/` with exact fractions, checks the odd-cycle bound and the order QAOA < value < (2p + 2)/(2p + 3), and compares the count formula with direct enumeration of all label assignments on the rings C_6 (p = 2, 8 labels) and C_8, C_9 (p = 3, one bit).

## Scope

- The rules come from a search; optimality is claimed only in Theorem 3. For p = 6, 7, 8 the one-bit optimum lies between the listed value and the odd-cycle floor.
- The upper bound at p = 2 stays at 6/7.
- The statements are relative to v1 of [1], including its Table I. At p = 3, 4, 7 the best rule listed in [1] is above the one-bit values here.
- No statement for all p is made. A record that is reported to claim two bits for every p was not accessible when this note was prepared.

## Files

- `sim/verify_rules.py`: exact verification of every statement above (a few seconds).
- `sim/rules/p{p}_q{q}.npy`: rule tables, an int8 array of length q^(2p+1), indexed by the base-q number of the labels of the 2p + 1 consecutive vertices (first label most significant).

## Use of AI

The rules, checks and text were produced with Claude Sonnet 5.5.

## References

1. V. Vijendran, D. E. Koh, S. M. Assad. Classical local algorithms beat QAOA on the ring of disagrees. arXiv:2612.06404 (2026).
2. The QAOA on the ring of disagrees. arXiv:2606.29562 (2026).
