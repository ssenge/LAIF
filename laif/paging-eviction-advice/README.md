# Paging with eviction advice: strict consistency forces robustness 2

Posted 2026-12-26.

## Result

| Question | Value | Status |
|---|---|---|
| Robustness of a randomized paging algorithm with one eviction-advice bit per request (cache size 2, three pages) that is strictly consistent: its expected cost is at most OPT on every sequence whose advice is correct | at least 2, for every sequence length T ≥ 2 | Proof.paper; the LP below gives exactly 2 for T = 2, ..., 6 |
| The same for every cache size k ≥ 2 (k + 1 pages) | at least 2, for every sequence length T ≥ k | Proof.paper |
| The same with additive consistency slack β, cache size 2: expected cost at most OPT + β on every sequence with correct advice | exact LP values below, lower bounds on the robustness for the stated length T | Empirical.computed |

The table of exact values is for cache size 2 and three pages; the bound 2 is proved for every cache size.

## Model

Pages 0, 1, 2; the cache holds two pages and starts as {0, 1}. Request t is a page q_t together with an advice
a_t, one of the two pages different from q_t. The advice is correct for a sequence q_1, ..., q_s if, for every t ≤ s,
the page a_t is requested no earlier after time t than the other page different from q_t (a page that is never requested
again counts as requested at infinity, so ties are allowed). A randomized algorithm sees the requests and advices up to
time t, then serves request t; it pays 1 for a fault. Lazy algorithms suffice. OPT is the offline optimum.
The algorithm is strictly consistent if its expected cost is at most OPT on every sequence with correct advice, and
β-consistent if the bound is OPT + β. Its robustness is the smallest c such that its expected cost is at most c·OPT
on every sequence of every advice.

## Theorem. A strictly consistent algorithm has robustness at least 2 (sequences of length 2 suffice)

Let the first request be page 2 with advice 0. Both pages 0 and 1 may be requested next.

- Sequence (2, then 1), with advice (0, b), b any page other than 1. The advice is correct (page 1 is requested at
  time 2, page 0 never). OPT = 1: evict 0 at time 1, then page 1 is a hit. Strict consistency gives expected cost at
  most 1, so the algorithm must evict page 0 at time 1 with probability 1: at time 1 it has seen only (2, advice 0).
- Sequence (2, then 0), with the same first request and advice. Here the advice 0 is wrong. OPT = 1: evict 1 at
  time 1, then page 0 is a hit. The algorithm evicted 0 with probability 1 at time 1 (it cannot tell the two
  sequences apart yet), so it faults again at time 2: cost 2 against OPT = 1.

Hence the robustness is at least 2. ∎

## Theorem for every cache size k ≥ 2

The model is the same with k + 1 pages 0, ..., k, a cache of k pages starting as {0, ..., k − 1}, and the advice a_t one of the
k pages different from q_t (the page predicted to be requested last; the same ties rule). A strictly consistent algorithm
has robustness at least 2 on sequences of length k.

Let the first request be page k with advice a, where a is a page of {0, ..., k − 1}, and let b_1, ..., b_{k−1} be the other
pages of {0, ..., k − 1}.

- Sequence (k, b_1, ..., b_{k−1}), advice a at time 1 and a correct advice at every later time. The advice a is correct
  (a is never requested again). OPT = 1: evict a at time 1, and all later requests are hits. Strict consistency bounds the
  expected cost by 1. If the algorithm evicts a page b_j at time 1, it faults at time j + 1, so the expected cost is at least
  1 + Pr[evicts a page other than a], and the algorithm must evict a at time 1 with probability 1. At time 1 it has seen only (k, advice a).
- Sequence (k, a). OPT = 1 (evict any other page). The algorithm has evicted a, so it faults at time 2: cost 2.

Hence the robustness is at least 2. ∎

The exact LP below (the same game, solved over all sequences of length T) returns exactly 2 for T = 2, 3, 4, 5, 6 with
β = 0, which agrees with the theorem.

## Table: exact values of the finite-length game

The game is a linear program over all request-advice sequences of length at most T (the number of sequences is
6^T), with the algorithm as a flow over the cache states. Entry: the smallest c such that some randomized algorithm has
expected cost at most c·OPT on every sequence of length at most T and at most OPT + β on every sequence of length at
most T with correct advice. Each entry is a lower bound on the robustness for sequences of any length. Values are
computed by HiGHS in floating point and identified as the rationals shown.

| β \ T | 4 | 5 | 6 | 7 |
|---|---|---|---|---|
| 0 | 2 | 2 | 2 | n/a |
| 0.5 | n/a | n/a | 13/8 | n/a |
| 0.75 | n/a | n/a | 25/16 | n/a |
| 1 | 3/2 | 3/2 | 59/39 | 29/19 |
| 1.5 | 3/2 | 3/2 | 3/2 | n/a |
| 2 | 3/2 | 3/2 | 3/2 | n/a |

Without the consistency constraint the same LP gives exactly 3/2 = H₂ for T = 2, ..., 5, the known value for
randomized paging with two slots.

## Files

- `sim/paging_lp.py`: the LP game. `python paging_lp.py T cons beta` prints the value for horizon T; `cons = 1`
  adds the consistency constraint with slack `beta`, `cons = 0` drops it.

## Scope

The model has one advice bit per request, lazy algorithms and the three-page universe. The table lists finite lengths
T; the entries are valid lower bounds for every longer length and are not claimed to be the limit.
