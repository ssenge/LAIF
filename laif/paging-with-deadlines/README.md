# Paging with deadlines: exact values for k + 2 pages and for one cache slot

Status: complete written proofs. Not peer reviewed. To our knowledge the results are new.

## Problem
A cache holds k pages. Fetching a page costs 1. A request names a page and has a deadline: the page must be in the cache at some moment between the arrival and the deadline. A deterministic online algorithm is
rho-competitive if its cost is at most rho times the optimal offline cost plus a constant. It is non-clairvoyant if it learns a deadline only when it expires, and clairvoyant if it learns the deadline on arrival.

## Previous best
- k + 1 pages: the ratio is exactly k [1].
- At least k + 2 pages: every deterministic algorithm has ratio at least k + 1/2, also with known deadlines, and a FIFO rule (evict the page that was fetched first), which is non-clairvoyant, has ratio at most k + 1 [1]. Closing the gap is named as an open question in [1].

## Result
1. **Exactly k + 2 pages, k >= 2: the ratio is k + 1/2**, for clairvoyant and for non-clairvoyant algorithms. New is the algorithm; the lower bound is from [1]. FIFO has ratio exactly k + 1 there (short proof in PROOF.md, Section 1), so it is not optimal.
2. **k = 1, four or more pages: every deterministic non-clairvoyant algorithm has ratio at least 2 = k + 1.** So the FIFO rule of [1] is optimal here, and the value is exactly 2.
3. **k = 1, three pages: the ratio is exactly 5/3**, with a four-state algorithm that is non-clairvoyant and a five-state adversary that works against clairvoyant algorithms.

## Idea of the proof
1. The algorithm keeps a small summary of the offline costs: a number B and a set of offline states that can still have cost B; all others cost at least B + 1, some at least B + 2 or B + 3. There are 13 shapes of
   such summaries. A potential function shows that on average at most k + 1/2 fetches are paid per unit of B. In some states the algorithm fetches both missing pages at once.
2. The adversary compares the online algorithm with a few offline schedules at the same time. For every schedule one number e measures how far it is ahead of ratio 2. Six simple situations are enough: in each of them
   the adversary has a page whose expiry leads to one of the six situations again, whatever the algorithm does. So some schedule never falls behind.
3. Small tables of offline costs with a potential function; every line can be checked by hand.

## Scope and limits
- To our knowledge the results are new. Not peer reviewed.
- Open: k + 3 or more pages for k >= 2 (between k + 1/2 and k + 1), and k = 1 with known deadlines on four or more pages.
- Computed only by our own solver (computer-assisted, exact integers, not proved by hand): for k = 1 and 4 pages with known deadlines the value lies in [13/7, 15/8], and for k = 2 and 5 pages, with known or unknown deadlines, it is at most 11/4 (at least 5/2 by [1]). These values were computed twice with the same solver, but not independently. So for one slot and 4 pages it helps to know the deadlines.
- Result 2 covers k = 1 only, and only deterministic algorithms that do not know deadlines in advance.
- Paging with delay, where an open request costs money until it is served, is not treated.
- The proofs do not depend on the programs in sim/. As a check, the case list of result 1 was tested for k = 2 to 7 with every allowed choice, the algorithm was run on 121,291 inputs against an exact optimum, the adversary of result 2 was tested for 4 to 7 pages, and both tables of result 3 were tested line by line, without a violation.
- Literature: [1] was read in full. Two neighbouring preprints on randomised, weighted paging with delay (arXiv 2610.24655, arXiv 2610.30430) were seen as abstracts only.

## Files
- PROOF.md: model, theorems and complete proofs (Sections 2 to 5: result 1; Section 6: result 2; Section 7: result 3), numerical values and the list of checks (Section 8).
- sim/table.py, sim/game.py, sim/events.py: checks of result 1 (they use sim/alg.py and sim/mean.py).
- sim/check2.py, sim/k1.py, sim/check3.py: checks of results 2 and 3.
- sim/game_solver.cpp: exact values of small games.

## References
[1] Two Holes Make a Difference: Deterministic Paging with Delay and Deadlines. arXiv 2610.18767, October 2026.
