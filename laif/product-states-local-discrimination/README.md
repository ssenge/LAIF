# Product states that separated parties cannot identify optimally

## Problem
Take N quantum states psi_1, ..., psi_N, any two of which have the same real overlap s. Each of k parties receives one system, and the k systems are in different states from the list. All ordered choices are equally likely. Which choice was made? The parties want to guess with the smallest probability of error (minimum-error discrimination).

The systems are never entangled, that is, each party's system has a state of its own. Still, a joint measurement on all systems might do better than parties who only measure their own system and exchange classical messages (LOCC: local operations and classical communication). A 2026 paper [1] conjectures, for 0 < s < 1, that this is always so: for all N >= 3 and 2 <= k <= N, LOCC is strictly worse. This is the minimum-error half of its Conjecture 14. The other half concerns unambiguous discrimination, where a party may answer "don't know" but must never be wrong; there the conjecture says that LOCC is as good as a joint measurement, and gives the optimal probability.

## Previous best
- [1] proves the minimum-error half for (N,k) = (3,2) and gives numerical evidence for (3,3), (4,2), (4,3). It also suggests that LOCC stays worse if the parties form two groups in any way; its numerics cover one party against the rest.
- The unambiguous half was settled by others [2], [3]. It is not treated here.
- For two copies of one of three symmetric qubit states (the case s = -1/2, but with repeated instead of different states) it is known that separable measurements reach the joint optimum and LOCC does not [4].

## Result
Separable measurements are those built from projectors on product vectors. They include every LOCC measurement with any number of rounds, so a gap for them is a gap for LOCC. Results 1 to 3 hold for -1/(N-1) < s < 1, s not 0, which contains the range of [1] and adds negative overlaps. For s = 0 there is no difference.
1. **Two groups of parties.** Let the parties form two groups, each measuring jointly inside the group.
   - One party against all others: separable measurements between the groups are strictly worse than a joint measurement, for all N >= 3, 2 <= k <= N and all s in the range.
   - At least two parties in both groups (k >= 4): the same for all s in the range except possibly finitely many values for each N and k. For N = k = 4 there is no exception (computer-assisted, exact root isolation).
2. **Size of the gap.** For (3,2) and small s the gap between the joint and the best separable measurement is at least (1/1500 + o(1)) s^4.
3. **Stability.** The strict gap for one party against all others survives small changes of the states and their probabilities, with an explicit condition in terms of the gap.
4. **The end point of the range.** At s = -1/(N-1) the states become linearly dependent. For (3,2) separable measurements then reach the joint optimum, about 0.64414. So for separable measurements the range of s is sharp for (3,2). For (3,3) with three separate parties they remain strictly worse there.
5. **Corollary: the conjecture.** With all parties apart, result 1 gives the minimum-error half of Conjecture 14 of [1]: for all N >= 3, 2 <= k <= N and 0 < s < 1, LOCC is strictly worse than the best joint measurement.

## Idea of the proof
- The best joint measurement is known: it is built from the square root of the matrix of overlaps. A separable measurement that did equally well would have to contain product vectors with prescribed overlaps with all the states.
- For N > k these overlaps fix the factor of one party completely. The vectors of the best measurement would then be product vectors, and a short argument shows that they are not.
- For N = k the overlaps alone are not enough. Testing the measurement on tuples with repeated states gives a further condition: a diagonal block of the square root would have to be proportional to the square root of the block. Comparing two eigenvectors of this block, the constant one and the one given by the signs of permutations, rules this out for every s.
- The set of separable measurements is closed, so the strict inequality survives the limit of infinitely many rounds.

## Scope and limits
- Open: whether the exceptional values in 1 exist; a sharp constant for the gap and explicit bounds beyond (3,2); the end point beyond 4, including whether LOCC reaches the optimum for (3,2) there.
- A Zenodo record of December 2026 (24701992) announced a strict gap for fully separable measurements.
- How far the sources were read: [1] in the sections on minimum-error discrimination and on the general family; [2] in part (description of the result); [3] abstract, conclusions and the passages on minimum-error discrimination, which it lists as open; [4] and the Zenodo record are known to us from summaries only.
- To our knowledge the results are new. All results are proved by hand, except the case N = k = 4 in result 1, which uses a computation. Not peer reviewed.

## Files
- PROOF.md: complete proofs and open points.
- sim/check.py: identities and examples for one party against all others (numpy, sympy; a few seconds).
- sim/check_ext.py: computation for N = k = 4 and checks for the other groupings, the gap and the end point (numpy, sympy, mpmath; under a minute).
- sim/gap_numerics.py: numerical lower bound on the gap for (3,2), about 0.12 s^4 for small s (numpy, cvxpy; a few seconds).

## References
- [1] Quantum nonlocality without entanglement and state discrimination measures. Quantum 10, 2174 (2026), doi 10.22331/q-2026-07-23-2174. arXiv 2506.20560.
- [2] Formal proof of the unambiguous half, GitHub, the-omega-institute/trureturing, pull request 21327 (2026).
- [3] Unambiguous discrimination of quantum sequences with non-repeating elements. arXiv 2612.40653 (2026).
- [4] When do local operations and classical communication suffice for two-qubit state discrimination? IEEE Trans. Inf. Theory (2014), doi 10.1109/TIT.2013.2295356. arXiv 1308.1737.
