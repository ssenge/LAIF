# Randomised online knapsack with removal: three fair bits, and the exact value of conflicting prefixes

## Problem
Items of size in (0,1] arrive one after the other. Each item is taken or refused at once; taken items may be thrown out later, but nothing comes back. The content must always fit into a
knapsack of size 1, and the goal is to fill it as much as possible. A randomised algorithm is c-competitive if on every input, fixed in advance, the expected final fill is at least OPT/c.

## Previous best
| random bits | best ratio | source |
|---|---|---|
| none | exactly 1.61803... | [1] |
| one fair bit | exactly sqrt(2) = 1.41421... (before: 10/7 [2]) | [4] |
| two fair bits | exactly 1.37965... | [4] |
| no limit | between 1.26958... [3] and 1.37965... [4] | |

## Result
1. **Three fair bits are enough for the ratio (sqrt(209) - 9)/4 = 1.364208... on all inputs** (expected fill at least 0.73302 OPT). The open range without a limit on the random bits shrinks to 1.26958... to 1.364208...
   Together with the lower bound 1.37965... for two bits, which is taken from the unrefereed preprint [4], this means that a third fair bit strictly helps, a question asked in [4].
2. For all inputs in which no two items fit together, except that the last item may be arbitrary, the best randomised ratio is exactly 2 - v = 1.26958..., where v solves
   v = 1 - phi + ln((1-phi)/(1-v)) and phi = 0.61803... is the golden section. A simple online rule reaches it without knowing the length or the sizes of the input.
3. The value in 2 stays the same if the prefix is followed by up to two arbitrary items. The published lower bound gets the closed form 2 - v and a short proof.

## Idea of the proof
**Three bits.** Three bits select one of eight deterministic rules, and it is enough to bound the sum of the eight loads. All rules stop together as soon as this sum is large enough for ever. With four rules there is one
decision that is tight in both directions: when a light item meets heavy items that do not fit with it, should a second rule keep the light item or the largest heavy item? With eight rules both answers are
played at the same time: three rules keep the smallest heavy item, two the largest, three the light one. The rest is a case analysis with six kinds of states; items of size below about 0.267 are added at the end.
**Conflicting prefixes.** The rule holds one item. If M is the largest item so far, an item of size at most a is held with probability f(1-M)/(1-a), f = 1/(2-v). When a new item arrives, probability only has to move to that item,
so the rule can be followed online; summation by parts turns the claim into one inequality whose worst case contains the golden section and v.

## Scope and limits
- The value without a limit on the random bits stays open (1.26958... to 1.364208...). We do not claim that 1.364208... is best possible for three bits; PROOF.md names the cases that limit this rule.
- Result 1 builds on the four-rule algorithm of [4], a recent unrefereed preprint: the common stop, most of the states and the treatment of small items come from there. The statement that the third bit strictly helps also uses the lower bound of [4], whose proof we did not check line by line. The ratio 1.364208... itself does not depend on it.
- Result 3 says that an input that beats 1.26958... with a conflicting prefix needs at least three further items.
- PROOF.md contains complete proofs by hand. Two programs support them and are not part of them. Both use the rounded constants 0.733, 0.6821 and 0.4162 (ratio 1000/733 = 1.36426) instead of the exact ones:
  sim/eight_bags_check.cpp runs the eight rules in exact integer arithmetic (all inputs up to 60 items on the grids 1/N, N = 11 to 25, and a random search for bad inputs on fine grids), sim/check_constants.py checks the numerical inequalities of section 3.
  No violation was found. One of the six kinds of states, state T, does not occur on these small grids; it was tested only by the random search.
- The journal version of [2] was not read; its bound is quoted from a report version and from [4].
- To our knowledge the results are new. Not peer reviewed.

## Files
- PROOF.md: complete proofs.
- sim/eight_bags_check.cpp, sim/check_constants.py: supporting checks, see above.

## References
[1] Removable online knapsack problems. ICALP 2002, 293-305.
[2] Randomized algorithms for online knapsack problems. Theoretical Computer Science 562, 395-405, 2015. doi 10.1016/j.tcs.2014.10.017
[3] Improved results for knapsack with removal. MFCS 2026, LIPIcs 386, article 51. doi 10.4230/LIPIcs.MFCS.2026.51
[4] The exact value of two fair bits for removable online knapsack. Preprint, 25 December 2026. doi 10.5281/zenodo.25629209
