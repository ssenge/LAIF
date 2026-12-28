# The memory envelope of complex synapses

**28 December 2026.** Status: written proofs ([proofs/PROOFS.md](proofs/PROOFS.md)) and numerical checks (`sim/check.py`). The bounds of results 1 and 2 at early times, the two examples, the bound for M states (result 5) and the bound on the lifetime (result 7) are also proved in Lean, see below.

## Question

A synapse has M internal states and a weak (-1) or strong (+1) weight. Potentiation and depression events arrive at rate r, and each event moves the state at random with one of two fixed transition matrices. N synapses store a memory at time 0, and later events overwrite it. How large can the signal-to-noise ratio SNR(t) of the memory be at time t, over all such synapses?

In [1] it was proved that SNR(t) ≤ √N e^{-rt/(M-1)} for t ≤ (M-1)/r and SNR(t) ≤ √N (M-1)/(e r t) later. The tightness of this envelope for times less than order M/r was stated there as an open question, together with the expectation that a further constraint is at work.

## Results

The model and the formula for SNR(t) are those of [1]: SNR(t) = √N · 2pq π(P - D) e^{rt(pP + qD - I)} w, with potentiation probability p, q = 1 - p, transition matrices P (potentiation) and D (depression), stationary distribution π of pP + qD, weight vector w, and identity matrix I. Let t be measured in units of 1/r.

1. **Balanced events, early times.** If potentiation and depression are equally likely, the maximum of SNR(t) over all synapses with any number M ≥ 2 of states is √N e^{-t} for every t ≤ ln 2. The synapse with two states reaches it, so more states do not help. For every t > ln 2 some synapse with finitely many states exceeds √N e^{-t}.
2. **Any balance.** The maximum over all synapses and all potentiation probabilities is √N e^{-t} for every t ≤ ln(27/16) = 0.523. For every t > 11/16 a synapse with three states and potentiation probability 2/3 exceeds this value.
3. **The further constraint.** For every number of states and all t, SNR(t) ≤ √N E|Σ_k c_k (s_k - E s_k)|, where s_k = ±1 are the signs of the past events and c_k = e^{-t} t^k/k!. Here E is the expectation, s_0 is the newest event, and the potentiation probability is fixed. The right side is the supremum over all finite synapses.
4. **All times.** SNR(t) ≤ √N (e^{-2t} I_0(2t))^{1/2}, with I_0 the modified Bessel function, which behaves as √N (4πt)^{-1/4} for large t, whatever the number of states. For M ≥ 6 this is strictly below the envelope of [1] for all 0 < t ≤ M - 1.
5. **M states.** SNR(t) ≤ √N (2 ln M/t)^{1/2} for all t > 0. For M ≥ 62 this is below the envelope of [1] for M - 1 ≤ t < (M - 1)²/(2e² ln M); result 4 covers the earlier times. So the envelope of [1] is not tight up to a constant factor at any times t = t(M) that tend to infinity with M and are o(M²/ln M). In [1] the envelope is described as tight at late times, longer than O(M/r), where models come close to it; by the bound here, for large M tightness up to a constant factor at such late times is possible only from times of order at least M²/ln M on. Together with [1], the minimum of all these bounds is an envelope for all t.
6. **The order of the maximum.** Let ε > 0 be fixed. For t ≥ max(16, 60^{2/ε}) and M ≥ t^{1/2+ε}, the supremum of SNR(t)/√N over all synapses with M states is min((ln M/t)^{1/2}, t^{-1/4}) up to constant factors that depend only on ε. For t ≥ 1 and all M ≥ 2⌈(32t)^{1/2}⌉ it lies between constant multiples of t^{-1/2} and (ln M/t)^{1/2}.
7. **Lifetime.** If the lifetime is the last time with SNR(t) ≥ 1, it is at most 2N ln M in units of 1/r. The bound of [1] is √N (M - 1)/e, so the linear growth in M there can continue only up to M of order √N ln N.

So the envelope of [1] is not tight at early times for M ≥ 3, and result 1 gives the exact one up to t = ln 2 for balanced events.

## Idea

The weight of a synapse is a (random) function of the signs of the past events, and SNR(t)/√N is the covariance of the weight with Σ_k c_k s_k: the memory is k events old with probability c_k. The weight lies in [-1, 1], so the covariance is at most the mean absolute value of the centred sum. For balanced events and c_0 = e^{-t} ≥ 1/2 the newest event decides the sign of the sum, and the mean absolute value is c_0.

For M states, the information that the state holds about an event cannot grow while further events arrive, and the state holds at most ln M in total about independent events. So it holds at most ln M/(k+1) about the event of age k. For the lower bounds, a random walk on about √t states keeps the sign of the recent drift for a time t, and a queue of about ln M stored signs of a shorter walk, on about (t/ln M)^{1/2} states, moved on by a random clock with few states, gives the factor (ln M)^{1/2}, as long as ln M is at most of order t^{1/2}.

## Scope

- As in [1], the noise term is √N, without the correction for unbalanced events. For balanced events or weights that are on average 0 there is no correction.
- The exact maximum for a given M ≥ 3 is open for t > ln 2 with balanced events. Its order is open, by a factor of at most order (ln M)^{1/2}, when M is t^{1/2+o(1)} and at least 2⌈(32t)^{1/2}⌉, for example 12 t^{1/2} for large t. For times beyond order M² only upper bounds are given. The exact switching time over all balances is open and lies between 0.523 and 0.6875.
- The comparison is with the envelope of [1]. For models in which the weight is a linear superposition of past events, it is shown in [5] that t^{-1/2} is the slowest power-law decay with bounded weights, and that it maximizes the area between the log-log plot of the SNR and the retrieval threshold. The bounds here hold for every synapse of the model of [1] with M states. Memory lifetimes of particular models of complex synapses are studied in [2] and [3], and the recall of memories from such synapses in [4].

## Lean

`lean/SynapseEnvelope/Main.lean` works with a synapse with any finite set of states, weights in [-1, 1] and any stationary distribution. `snr t` is SNR(t)/√N, defined with the matrix exponential as in [1, equation (3)], for r = 1.

- `hasSum_snr`: the memory curve is the sum over k of the probability of k events times the coefficient a_k of the proofs.
- `snr_le`: for potentiation probability p, `snr t` ≤ e^{-t} whenever e^{-t} is at least 1/2, 4p²(1-p) and 4p(1-p)².
- `snr_le_of_balanced`: for p = 1/2 this gives the bound for 0 ≤ t ≤ ln 2.
- `snr_le_of_le`: for every p it gives the bound for 0 ≤ t ≤ ln(27/16).
- `snr_two`: the synapse with two states has `snr t` = e^{-t} for all t.
- `snr_three`, `exp_lt_snr_three`: the synapse with three states has `snr t` = (16/27)(1 + t)e^{-t}, which exceeds e^{-t} for t > 11/16.

The proof of `snr_le` in Lean compares the newest event with one older event at a time.

`lean/SynapseEnvelope/States.lean` treats a given number M of states.

- `sq_cov_le_log`: a_k² ≤ 2 ln M/(k + 1).
- `snr_le_states`: `snr t` ≤ (2 ln M (1 - e^{-t})/t)^{1/2} for all t > 0.
- `lifetime_le`: if √N · `snr t` ≥ 1, then t ≤ 2N ln M.

This proof uses an exponential moment bound for the signs in place of mutual information: for a state z with π(z) > 0, the sum over any finite number of events of (E[s_k | z] - E s_k)² is at most 2 ln(1/π(z)).

`lean/axioms.txt` lists the axioms: `propext`, `Classical.choice` and `Quot.sound`.

Not formalized: the reading of a_k and of E[s_k | z] as expectations over random events (Lean defines them by matrix formulas), that for balanced events every t > ln 2 has a synapse above √N e^{-t} (second part of result 1), the synapses with exactly M > 2 states that reach the bound, results 3 and 4, the comparison with the envelope of [1], the lower bounds in result 6, and the remark on the growth in M in result 7.

## References

1. S. Lahiri, S. Ganguli, "A memory frontier for complex synapses", Advances in Neural Information Processing Systems 26, 2013.
2. T. Elliott, "Mean first passage memory lifetimes by reducing complex synapses to simple synapses", Neural Computation, 2017. doi:10.1162/neco_a_00956.
3. T. Elliott, "The impact of sparse coding on memory lifetimes in simple and complex models of synaptic plasticity", Biological Cybernetics, 2022. doi:10.1007/s00422-022-00923-y.
4. C. Savin, P. Dayan, M. Lengyel, "Optimal recall from bounded metaplastic synapses: predicting functional adaptations in hippocampal area CA3", PLoS Computational Biology, 2014. doi:10.1371/journal.pcbi.1003489.
5. M. K. Benna, S. Fusi, "Computational principles of synaptic memory consolidation", Nature Neuroscience 19, 2016. doi:10.1038/nn.4401.
