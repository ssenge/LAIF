# The memory envelope of complex synapses at early times

**28 December 2026.** Status: written proofs ([proofs/PROOFS.md](proofs/PROOFS.md)) and numerical checks (`sim/check.py`). The bounds of results 1 and 2 at early times and the two examples are also proved in Lean, see below.

## Question

A synapse has M internal states and a weak (-1) or strong (+1) weight. Potentiation and depression events arrive at rate r, and each event moves the state at random with one of two fixed transition matrices. N synapses store a memory at time 0, and later events overwrite it. How large can the signal-to-noise ratio SNR(t) of the memory be at time t, over all such synapses?

In [1] it was proved that SNR(t) ≤ √N e^{-rt/(M-1)} for t ≤ (M-1)/r and SNR(t) ≤ √N (M-1)/(e r t) later. The tightness of this envelope for times less than order M/r was stated there as an open question, together with the expectation that a further constraint is at work.

## Results

The model and the formula for SNR(t) are those of [1]. Let t be measured in units of 1/r.

1. **Balanced events, early times.** If potentiation and depression are equally likely, the maximum of SNR(t) over all synapses with any number M ≥ 2 of states is √N e^{-t} for every t ≤ ln 2. The synapse with two states reaches it, so more states do not help. For every t > ln 2 some synapse with finitely many states exceeds √N e^{-t}.
2. **Any balance.** The maximum over all synapses and all potentiation probabilities is √N e^{-t} for every t ≤ ln(27/16) = 0.523. For every t > 11/16 a synapse with three states and potentiation probability 2/3 exceeds this value.
3. **The further constraint.** For every number of states and all t, SNR(t) ≤ √N E|Σ_k c_k (s_k - E s_k)|, where s_k = ±1 are the signs of the past events and c_k = e^{-t} t^k/k!. Here E is the expectation, s_0 is the newest event, and the potentiation probability is fixed. The right side is the supremum over all finite synapses.
4. **All times.** SNR(t) ≤ √N (e^{-2t} I_0(2t))^{1/2}, with I_0 the modified Bessel function, which behaves as √N (4πt)^{-1/4} for large t, whatever the number of states. For M ≥ 6 this is strictly below the envelope of [1] for all 0 < t ≤ M - 1, and for large M up to a time of order M^{4/3}. In [1] the envelope is described as tight at late times, longer than O(M/r), where models come close to it. The bound here suggests that, for large M, this starts at times of order M^{4/3} or later. Together with the envelope of [1], the minimum of the two is an envelope for all t.

So the envelope of [1] is not tight at early times for M ≥ 3, and result 1 gives the exact one up to t = ln 2 for balanced events.

## Idea

The weight of a synapse is a (random) function of the signs of the past events, and SNR(t)/√N is the covariance of the weight with Σ_k c_k s_k: the memory is k events old with probability c_k. The weight lies in [-1, 1], so the covariance is at most the mean absolute value of the centred sum. For balanced events and c_0 = e^{-t} ≥ 1/2 the newest event decides the sign of the sum, and the mean absolute value is c_0.

## Scope

- As in [1], the noise term is √N, without the correction for unbalanced events. For balanced events or weights that are on average 0 there is no correction.
- The maximum for a given M ≥ 3 is open for t > ln 2 with balanced events. The exact switching time over all balances is open and lies between 0.523 and 0.6875.
- The comparison is with the envelope of [1]. Memory lifetimes of particular models of complex synapses are studied in [2] and [3], and the recall of memories from such synapses in [4].

## Lean

`lean/SynapseEnvelope/Main.lean` works with a synapse with any finite set of states, weights in [-1, 1] and any stationary distribution. `snr t` is SNR(t)/√N, defined with the matrix exponential as in [1, equation (3)], for r = 1.

- `hasSum_snr`: the memory curve is the sum over k of the probability of k events times the coefficient a_k of the proofs.
- `snr_le`: for potentiation probability p, `snr t` ≤ e^{-t} whenever e^{-t} is at least 1/2, 4p²(1-p) and 4p(1-p)².
- `snr_le_of_balanced`: for p = 1/2 this gives the bound for 0 ≤ t ≤ ln 2.
- `snr_le_of_le`: for every p it gives the bound for 0 ≤ t ≤ ln(27/16).
- `snr_two`: the synapse with two states has `snr t` = e^{-t} for all t.
- `snr_three`, `exp_lt_snr_three`: the synapse with three states has `snr t` = (16/27)(1 + t)e^{-t}, which exceeds e^{-t} for t > 11/16.

The Lean proof compares the newest event with one older event at a time. `lean/axioms.txt` lists the axioms: `propext`, `Classical.choice` and `Quot.sound`.

Not formalized: that for balanced events every t > ln 2 has a synapse above √N e^{-t} (second part of result 1), the synapses with exactly M > 2 states that reach the bound, results 3 and 4, and the comparison with the envelope of [1].

## References

1. S. Lahiri, S. Ganguli, "A memory frontier for complex synapses", Advances in Neural Information Processing Systems 26, 2013.
2. T. Elliott, "Mean first passage memory lifetimes by reducing complex synapses to simple synapses", Neural Computation, 2017. doi:10.1162/neco_a_00956.
3. T. Elliott, "The impact of sparse coding on memory lifetimes in simple and complex models of synaptic plasticity", Biological Cybernetics, 2022. doi:10.1007/s00422-022-00923-y.
4. C. Savin, P. Dayan, M. Lengyel, "Optimal recall from bounded metaplastic synapses: predicting functional adaptations in hippocampal area CA3", PLoS Computational Biology, 2014. doi:10.1371/journal.pcbi.1003489.
