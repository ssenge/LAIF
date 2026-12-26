# Randomized online bin stretching with two bins: a stretching factor of 39/32

Posted 2026-12-26.

## Result

| Question | Result | Status |
|---|---|---|
| Best expected stretching factor of a randomized online algorithm for bin stretching with m = 2 bins and real item sizes | at most 39/32 = 1.21875 (previous upper bound 5/4 [1]); the known lower bound is 7/6 | Proof.paper for the argument that a finite table covers all real inputs; the table itself is checked by two independent programs (the finite part) |

The best deterministic ratio for m = 2 is 4/3 and the best randomized upper bound known to us was 5/4 [1], which also shows that no mixture of two
deterministic algorithms goes below 29/24 = 1.2083. So the randomized value for m = 2 lies in [7/6, 39/32].

Scope. Two bins, real item sizes. The lower bound is not improved. Two related texts could not be consulted in full: the 2025 SSRN version of [1]
(not accessible) and the 2025 doctoral thesis of its first author (abstract only).

## Problem

Items with real sizes arrive one by one; the whole input is promised to fit into two bins of size 1 offline. Each item must be placed into a bin when it arrives.
The cost is the maximum bin load, so a ratio of 39/32 means a maximum load of at most 39/32 for every such input. A randomized algorithm is a distribution over
deterministic algorithms; the adversary fixes the input in advance (oblivious).

## The algorithm

Three deterministic policies A, B, C are run with probabilities 1/2, 1/3, 1/6 (weights 3, 2, 1). The policies are given by a finite strategy table (`table/s80.bin.gz`):
the key is a state of the three policies, the value says where each policy puts the next item class. The expected maximum load of the mixture is the
weighted sum of the three final maximum loads, and the table guarantees at most 39/32 on every input.

## Why a finite table covers every real input

Take one unit to be G = 80/3 times smaller than a bin, so a bin has G = 80/3 units, and write the sum of the weights as W = 6.

- **Item classes.** An item of real size x (in units) has the class ⌊x⌋ in {0, ..., 26}.
- **Bin codes.** A bin has code 0 if it is truly empty and code v ≥ 1 if its load lies in [v − 1, v). A load with code v plus an item of class i has code v + i or v + i + 1 (the
  carry is 0 or 1); an empty bin receives the code i + 1 exactly. The search tries every carry pattern.
- **Shared carries.** Policies with identical history have identical real loads in the same bin, so they have the same carry (they share a group). Policies with different
  history are treated as having independent carries, which can only help the adversary; the choices are pruned only by the common total volume T: the largest sum of lower ends
  is at most T and below the smallest sum of upper ends, and T ≤ 2G.
- **Offline feasibility.** Replacing sizes by their floors, a real packing into two unit bins gives a packing of the floors into two bins of size ⌊G⌋ = 26. So only inputs whose floors
  fit into two bins of size 26 are considered; this excludes no real input. Only the set of achievable bin-1 floor-volumes and the total matter for the state.
- **Null moves.** An item of class 0 that changes no code and no group leaves the state and the guarantee unchanged; every other item strictly progresses, so the game is finite.
- **Closing a state.** A state is closed when Σ wᵢ cᵢ ≤ S = 585, where cᵢ is a guaranteed final maximum load of policy i alone (in units of 1/3). Two rules give such a guarantee for a policy
  whose bins have codes X and Y (upper ends X⁺, Y⁺, lower ends X⁻, Y⁻): (a) put everything that remains into Y: the final maximum is at most max(X⁺, 2G − X⁻);
  (b) fill X until its load is in [2G − C, C] and send the first item that overshoots C to Y: this works for every C ≥ Y⁺ + G, 3C ≥ 4G − Y⁻ and C ≥ X⁺. Every state that is not closed
  satisfies the bound itself (its largest value is 581 ≤ 585).
- **The bound.** The expected maximum load is at most S/(3·W·G) with the unit 1/3: 585/(3 · 6 · 80/3) = 39/32.
- **Online.** The state depends only on the items seen so far, and each policy can simulate the other two, so the mixture is an online algorithm. The oblivious adversary fixes one sequence for
  all three policies, so the expectation is the weighted sum of the three final maxima.

The non-integer capacity G = 80/3 matters: the integer capacity 18 gives 1.2778 and 37/2 gives 1.2432 for two equal policies, against 1.2364 at G = 55/2.

## Files and checks

- `src/search.cpp`: the search that builds the table. `g++ -O2 -o search src/search.cpp; DUMP=s80.bin ./search 80/3 585 3 2 1` writes the table of 277,176 states.
- `src/check.cpp`: an independent checker with its own transition and feasibility code. `g++ -O2 -std=c++17 -o check src/check.cpp; ./check verify s80.bin 80 3 585 0 0 3 2 1`
  checks the whole table: 277,176 states, 5,441,714 moves, 22,622,708 transitions, 20,395,288 closed leaves, largest closed value 585, no violations (about 10 seconds).
  With S = 584 the same program reports 669,434 violations, so it detects failures.
- `src/verify.py`: a second independent check in Python that can be run in parts; `src/simulate.py`: random real-valued plays.
- `./check sim s80.bin 80 3 585 <seed> <seconds> 3 2 1` plays real-valued inputs by local search over adversarial sequences (sizes at class boundaries, many tiny items, exactly full bins):
  8.6 million plays, no violation; the worst expected load found is 1.218750, equal to the bound.
- Two policies with probability 1/2 each give 1.23636 (79,105 states), also checked.

## References

[1] Computational bounds on randomized algorithms for online bin stretching, arXiv:2405.19071.
