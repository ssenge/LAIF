# Selling ad slots by the next bid: the exact efficiency loss of pure equilibria

## Problem
**The auction.** A page has n ad slots. Slot k gets a_k clicks, a_1 >= a_2 >= ... >= a_n >= 0. Each of n advertisers has a value per click, v_1 >= v_2 >= ... >= v_n >= 0, and names a bid. The highest bidder gets the first slot, the second highest the second slot, and so on.
Each advertiser pays per click the bid of the next lower one (nothing in the last slot). This is the *generalised second price auction*, long used for search ads.

**No overbidding.** Nobody bids more than the own value per click. Bidding more never helps, and without this rule there are artificial equilibria that are arbitrarily bad [1].

**Equilibrium.** The bids form a *pure equilibrium* if every advertiser names one fixed bid and nobody gains by changing it alone. All values and click rates are known to everybody.

**Price of anarchy.** The welfare of an outcome is the sum of clicks times value. It is largest when slots and advertisers are matched in order of rate and value. In an equilibrium the order can be wrong. The price of anarchy is the largest possible ratio
between the best welfare and the welfare of a pure equilibrium. How large is it for n slots?

## Previous best
- Two slots and two advertisers: exactly 5/4. Three and three: exactly 1.25913 [3, Lemma 6], between 1.259133 and 1.259134 in [1, Theorem 4.2 and Appendix B.1].
- Any number of slots: at most (61 + 7 sqrt 217)/128 = 1.28216... [1, Theorem 4.1 and Appendix B.2], and, for three or more slots, at least the value for three slots.
- Four slots: 1.259 [2, Theorem 1]. For five or more slots, 1.259 was shown for the order (2, 3, ..., n, 1) only, in which the strongest advertiser has the last slot and all others stand one place higher [3, Lemma 7; 2, Theorem 2]. [2] calls the proof in [3] not rigorous and gives another.
- [3, Section 4] conjectures that the value for three slots is the right one for every n >= 3, and that this order is a worst one.

## Result
For every n >= 3 the price of anarchy of pure equilibria is exactly

    r = 1.2591334158...,   where r - 1 is the only root of z^4 + z^3 - 22 z^2 - 87 z + 24 between 0 and 1.

So more than three slots do not make pure equilibria worse. The order (2, 3, ..., n, 1) reaches this value for every n, so both parts of the conjecture in [3] are true. It is not the only worst order: for n > 3, (2, 3, 1, 4, ..., n) reaches it too.
As in [1], advertisers may also differ in how often their ads are clicked (quality factors), and equal bids may be ordered by any rule.

## Idea of the proof
Take a smallest counterexample and remove a few slots together with the advertisers in them. What remains need not be an equilibrium, but its prices still satisfy the inequalities that are used, so the removal must cost the best welfare more than r times the welfare removed.
Three kinds of removals are enough: one slot; the first slot together with the slot of the strongest advertiser; these two and one more slot. If all of them fail, a counting argument finds advertisers far behind their place, and the prices they see lead to a contradiction.
The bound 1.28216 in [1] uses only that nobody wants to move up. Here the wish not to move down is used as well. Together they give an inequality between three slots that contains no prices, and this is the main new tool.

## Scope and limits
- Pure equilibria, complete information, no overbidding, and click numbers that are a product of a slot factor and an advertiser factor. Mixed equilibria and Bayesian equilibria (incomplete information) are not treated.
- The proof is computer-assisted. The case analysis is written out by hand; it ends in eight inequalities in 2 to 5 real variables, which are checked in exact integer interval arithmetic by two separately written programs.
- Not peer reviewed. To our knowledge the result is new.
- A public collection of formal proofs has one entry on auctions (lean4human, 21 December 2026, not peer reviewed). It treats a different question, a threshold for revenue-optimal deterministic auctions, and does not touch the statement here.
- [2] was read in full, [1] in the parts on the model and on pure equilibria, except for some cases in the proof of its Theorem 4.1; its parts on mixed, Bayesian and learning outcomes were not read. [3] was read in its Section 4 on pure equilibria. In [2] the proof for four slots is written out for one order and called similar for the others; the proof here does not use it.

## Files
- PROOF.md: complete proof.
- sim/verify.cpp: check of the eight inequalities. `c++ -O2 -std=c++17 -o verify sim/verify.cpp`, then `./verify A0`, and in the same way C1, C2, J1, J2, B1, B2a, B2b; a few seconds in total.
- sim/verify_independent.py: a second check, written separately from the text of PROOF.md (numpy is needed). `python3 sim/verify_independent.py` runs all eight.
- sim/constant.py: exact check of the constant and of equilibria with the order (2, 3, ..., n, 1) for n = 3 to 8.

## References
[1] Bounding the inefficiency of outcomes in generalized second price auctions. Journal of Economic Theory 156, 2015. arXiv 1201.6429.
[2] Pure price of anarchy for generalized second price auction. arXiv 1305.5404, 2013.
[3] Improved social welfare bounds for GSP at equilibrium. arXiv 1011.3268, 2010.
