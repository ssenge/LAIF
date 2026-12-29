# When do correlations between qubit thermometers help?

## Problem
N qubits (two-level systems) serve as thermometers. Each one relaxes independently towards the temperature of a surrounding bath, and after some time t all are measured. The quantum Fisher information F (QFI) says how precisely the temperature can be found: the larger F, the smaller the best possible error.

The qubits may be prepared in a correlated state. Does that help? The fair comparison is with uncorrelated qubits that look the same one by one, that is, with the product of the reduced states (the states of the single qubits). Let
- R = F(correlated)/F(product) at a fixed time,
- gain = the same ratio when each side is measured at its own best time.

## Previous best
- [1] introduces this comparison and reports numerical evidence, for several families of states (among them GHZ states, that is superpositions of "all in the ground state" and "all excited", their mixtures, and squeezed spin states), that quantum correlations always increase F when the reduced states are the same. The introduction of [1] words this for correlations in general.
- [1] also notes that correlations give no advantage at equilibrium and that entanglement (correlation that no mixture of product states can produce) can be detrimental for a related channel, citing [2]. It proves that F grows at most linearly with N in this setting.
- [3] studies another family of channels (random unitary channels with two branches), for which GHZ type states reach an F growing like N^2. For channels of full rank, such as the relaxation studied here at positive temperature, it recalls that only linear growth is possible. It does not compare with the product of the reduced states.
- [4] studies two qubits that lose coherence without exchanging energy with the bath (pure dephasing). With a separate bath for each qubit, a product state with coherence gives the best value found over all times. The states compared there have different reduced states, so this is a different question.
- [5] treats one qubit with energy-diagonal states for the same type of relaxation (with a decay rate that does not depend on temperature) and writes F as (derivative of the mean energy)^2 / (energy variance), also before equilibrium. The one-qubit formula used in point 3 below is of this form.
- [6] shows that for uncorrelated light modes a joint measurement can beat separate ones if only Gaussian measurements are allowed. This concerns restricted measurements, not correlations in the state.

## Result
1. **The rule at late times.** Let every reduced state be diagonal in energy. Two things decide: *pair coherences* (off-diagonal elements between 01 and 10 or between 00 and 11 for a pair of qubits) and the sum C of the covariances of the excitation numbers of all pairs. If some pair coherence is present, correlations help at all late times (R > 1). If there is none, positive C hurts (R < 1) and negative C helps. For two qubits this gives a complete if-and-only-if criterion. C = 0 is not decided by this rule for three or more qubits. "Late" depends on the state and on the temperature.
2. **Early times.** Every entangled pure state has R > 1 at early times.
3. **Best time, maximally mixed reduced states.** The gain is never below 1. This covers the GHZ state and its mixture with the identity.
4. **Exceptions with few qubits.** In the examples below the loss is at most two percent; the largest loss found for four qubits is 6 percent, where F is very small.
   - Five qubits in a thermal mixture of GHZ type from [1] (mixing 3/4, excited population 1/25, on average 3/2 quanta in the bath): R = 0.988 near the peak of F.
   - Two entangled qubits: R = 0.987, at 87 percent of the peak value of F.
   - At the best time the gain is also below 1 for entangled states: at most 0.996 for a pure five-qubit state, 0.99 and 0.998 for two mixtures from [1], 0.995 for the two-qubit state (computer-assisted: interval arithmetic, that is computation with guaranteed error bounds, over all times).
   - GHZ states of three or more qubits have R < 1 at late times at every temperature. By point 3 this can only happen where F is below its equilibrium value, so it matters in principle rather than in practice.
5. **Many qubits.** R is never below 1/N, and this order is reached: at every temperature and every time there are separable (not entangled) and entangled states with R at most a constant times 1/N, and beyond a time that depends on the temperature also pure ones. The gain can also become arbitrarily small, first N large, then the bath hot, also with entangled states (the entangled mixed states used here are the separable ones with a GHZ-type part of weight 1/N; the loss comes from the classical correlations).

In points 2 and 3 the numerical evidence of [1] that correlations help becomes a theorem. It does not extend to all correlated states: point 1 gives a rule for late times, point 4 exact counterexamples.

## Idea of the proof
- For 1: expand F around equilibrium. A covariance enters at first order with a minus sign: positively correlated qubits partly repeat the same information. A pair coherence enters squared and cannot hurt.
- For 2: the bath kicks an entangled pure state out of its one-dimensional space at a rate that depends on temperature. This gives F of order t, while the product has only order t^2.
- For 3: a maximally mixed qubit never carries more information than at equilibrium, and every state reaches the equilibrium value in the end.
- For 5: let all qubits share one hidden random bias. The measured data then depend on the temperature only through one random number, so F stays bounded however many qubits there are, while F of the product grows like N. For pure states, random phases do the same job; a fourth-moment estimate shows that the relaxation removes their coherences.

## Scope and limits
- The claim studied is worded in [1] once for quantum correlations and once for correlations in general. The two-qubit and five-qubit examples in 4 are entangled and concern both wordings.
- Open: a late-time rule when the reduced states have coherence (as for squeezed spin states, where we only have numerical examples with R down to 0.9985); the exact minimum of R for given N; the exact parameter region with gain below 1.
- A temperature-dependent shift of the qubit energies is left out, as in [1]. The rule in 1 does not depend on it; some constants and examples do.
- How far the sources were read: [1] main text and Appendices A to C; [3], [4] and [5] main text and conclusions, the supplement of [3] in parts; [6] main text and the statements of its propositions, not the proofs; [2] is cited from [1] and was not read. None of [3] to [6] contains or contradicts the results above. [7] to [9] were read in the abstract, introduction and conclusions and searched for overlap; they treat other settings: decay rates of qubits that decay independently or collectively [7], a probe that is correlated with its environment at the start [8], and probes in thermal equilibrium [9].
- To our knowledge the results are new. Not peer reviewed.

## Files
- PROOF.md: complete proofs, table of examples, the families of [1] one by one, open points.
- sim/check.py: exact arithmetic for the fixed-time examples, floating cross-checks, and the certificate (numpy, scipy, sympy, mpmath; about 20 seconds).
- sim/certify.py: interval arithmetic for the statements about the best time.

## References
- [1] Nonequilibrium thermometry via an ensemble of initially correlated qubits. Phys. Rev. A (2026), doi 10.1103/bb24-kfrz. arXiv 2507.03471.
- [2] Estimation of a generalized amplitude-damping channel. Phys. Rev. A 70, 012317 (2004).
- [3] Heisenberg-scaling precision of parameter estimation with uncorrelated non-unitary encoding. arXiv 2612.31149.
- [4] Two-qubit quantum probes for the temperature of an Ohmic environment. arXiv 1912.02442.
- [5] Versatile probe state preparation via generalized measurements for quantum sensing and thermometry. arXiv 2605.11942.
- [6] Gaussian Fisher Information Is Superadditive. arXiv 2610.02625.
- [7] Precision measurements at the interface between unitary and non-unitary encoding. arXiv 2606.10529.
- [8] Surpassing thermal-state limit in thermometry via non-completely positive quantum encoding. arXiv 2604.17537.
- [9] Low-Temperature Quantum Metrology from Spectral and Geometric Structures. arXiv 2612.26324.
