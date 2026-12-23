# Exact equality of two firing patterns with O(√n) spiking neurons

23 December 2026

Two groups of n input neurons show the patterns X and Y. Are they equal? In spiking networks every neuron is excitatory or inhibitory, and the inputs are excitatory. So a neuron cannot subtract Y from X directly. In [1] this problem is relaxed: the network has to tell X = Y from patterns that differ in at least εn places.

A test of exact equality follows from the construction in [1] too. Its neuro-RAM reads one bucket of √n inputs digit by digit, and after O(√n) rounds its decoding neurons hold all bits of this bucket [1, Appendix A, Lemmas 29 and 30]. Two such networks, one for X and one for Y, can compare the patterns bucket by bucket. The result here is a faster test: with fair coins, exact equality needs O(√n) auxiliary neurons and O(√n log n) rounds.

| Problem | Previous best bound | Here | Status |
|---|---|---|---|
| Exact equality, O(√n) auxiliary neurons | O(n) rounds, implied by the construction of [1] | O(√n log n) rounds with high probability (Corollary 3) | Proof.paper |
| Exact equality, O(√n) rounds | O(n^{3/4}) auxiliary neurons, implied by the construction of [1] | O(√n log n) auxiliary neurons with high probability (Corollary 3) | Proof.paper |
| X = Y against at least εn differences, with high probability, O(√n) rounds | O(√n · log n / ε) auxiliary neurons [1] | Exact equality with O(√n log n) auxiliary neurons, for every ε (Corollary 3) | Proof.paper |

To our knowledge the bounds of Corollary 3 are new. Theorem 1 is a test without random choices, with the read-out idea of [1] and an explicit number of neurons, and it is the basis for Theorem 2.

## Model

The model is that of [1]. The network works in rounds. All neurons except the inputs are off in round 0, and the inputs show X and Y in every round. A neuron u with bias b(u) ≥ 0 has the potential s = Σ w(v, u) − b(u) over the neurons v that fired in the round before, and it fires with probability 1/(1 + e^{−s/λ}), where λ = Θ(1/log n). Every neuron has only outgoing weights ≥ 0 or only outgoing weights ≤ 0, and inputs and outputs are excitatory. *Auxiliary* neurons are all neurons except the inputs and the output. "With high probability" means with probability at least 1 − n^{−c} for a constant c of choice.

**Gates.** We use neurons with integer weights and an integer threshold T ≥ 1, which fire if and only if the weighted sum is at least T. With doubled weights and the bias 2T − 1 the potential is an odd integer, which is positive if and only if the gate has to fire. So a gate is wrong with probability at most n^{−c'}, where c' grows as the constant in λ gets smaller. So over any fixed polynomial number of rounds no gate of a network of polynomial size is wrong, with high probability. The theorems below are stated for exact gates and fair coins. In the model with the sigmoid they hold for every polynomial number of rounds up to an additional error probability of n^{−c}. A *coin* is a neuron with bias 0 and no incoming edges. It fires with probability 1/2 in every round.
A neuron that would need outgoing weights of both signs is replaced by two copies with the same incoming edges. This is never done with inputs, outputs or coins.

## Theorem 1

*For 1 ≤ b ≤ n and M = ⌈n/b⌉ there is a network of threshold gates with 5M + 8b + 16 auxiliary neurons whose output fires from round M(4b + 5) + 6 on if X ≠ Y, and never fires if X = Y. With b = ⌈√n⌉ this is O(√n) neurons and O(n) rounds. More generally, for 1 ≤ q ≤ M there is one with O(n/b + qb) neurons and O(n/q + b) rounds.*

For example, O(n^{3/4}) neurons are enough for O(√n) rounds (b = n^{1/4}, q = √n).

## Theorem 2

*Let n be large enough, and let t be an integer with log₂ n ≤ t ≤ √n. There is a network with O(n/t) auxiliary neurons whose output never fires if X = Y, and for every D ≥ 1 it fires from round O(Dt) on with probability at least 1 − 3^{−D} if X ≠ Y.*

**Corollary 3.** *Exact equality can be tested with high probability by O(√n) auxiliary neurons in O(√n log n) rounds, and by O(√n log n) auxiliary neurons in O(√n) rounds.*

*Proof.* Take t = ⌊√n⌋ and D = O(log n) in Theorem 2, or O(log n) copies of this network with D = 1 and one output for all of them. ∎

## Idea

A neuron can read a whole number: if input i has the weight r_i, the inputs X add S(X) = Σ r_i X_i to its potential. An inhibitory register subtracts a threshold, so the neuron shows whether S(X) is at least this threshold. A second neuron does the same for Y. A binary search that uses the same thresholds for both finds S(X) digit by digit, and S(X) = S(Y) if and only if the two neurons agree in every step. The register needs only as many neurons as S has digits, and it can be used for many functions S one after the other.

## The common part

Let S_0, ..., S_{M−1} be functions S_j(X) = Σ_i r_{j,i} X_i with integers r_{j,i} ≥ 0 and S_j(X) < 2^B for all X. The network has the following parts.

- *Start.* A neuron `on` with weight 1 from all inputs and threshold 1, a neuron `on'` that repeats it one round later, and a neuron `start` with weight 1 from `on`, weight −1 from `on'` and threshold 1. If some input is on, `start` fires in round 2 and in no other round. If all inputs are off, no gate ever fires, and the output is right.
- *Ring.* Neurons τ_0, ..., τ_{4B+4}, each of which fires one round after the one before, and τ_0 also after τ_{4B+4}. One turn of the ring is a *cycle*.
- *Selection.* Neurons σ_0, ..., σ_{M−1}. In a cycle exactly one of them is on, from the round in which τ_0 fires until τ_{4B} has fired.
- *Register.* Neurons ρ_0, ..., ρ_{B−1} with self-loops of weight 2 and threshold 2. The number in the register is R = Σ 2^q ρ_q. It is 0 at the start of a cycle, since τ_{4B} resets all ρ_q with weight −4.
- *Comparison.* For every j a gate c_j with threshold 2^B, weight 2^B from σ_j, weights r_{j,i} from the inputs X_i, weights −2^q from ρ_q, and weight −2^q from τ_{4(B−1−q)} for all q. A gate c'_j is defined in the same way for Y. An OR gate C reads all c_j, and an OR gate C' reads all c'_j.
- *Digits.* For every q a gate with threshold 2 and weight 1 from C and from τ_{4(B−1−q)+2}. It switches ρ_q on, with weight 2.
- *Output.* A gate `see` fires one round after τ_{4d+1} for d = 0, ..., B − 1. One gate fires if `see` and C fire and C' does not, and one gate fires if `see` and C' fire and C does not. The output z has weight 1 and threshold 1 for both of them and for itself.

**Lemma 4.** *Let j be selected in a cycle. If S_j(X) = S_j(Y), the cycle does not switch the output on. If S_j(X) ≠ S_j(Y), the output is on from the end of the cycle.*

*Proof.* If σ_j is off, c_j and c'_j do not fire, since S_j < 2^B. Let digit q be treated, for q = B − 1, ..., 0, and let τ_{4(B−1−q)} fire in round u. By induction the register contains in round u the digits q + 1, ..., B − 1 of S_j(X), and all other ρ are off. In round u + 1 the gate c_j fires if and only if S_j(X) ≥ R + 2^q, that is, if digit q of S_j(X) is 1. C shows this in round u + 2, the digit gate in round u + 3, and ρ_q is on from round u + 4 if the digit is 1. In this round the next digit begins.
C' shows in round u + 2 whether S_j(Y) ≥ R + 2^q, and `see` fires in this round too. If S_j(X) = S_j(Y), C and C' agree at all these times, and the output gates do not fire. Otherwise let q be the first digit from the top in which the numbers differ. Then R contains the common digits before it, and exactly one of C, C' fires. So an output gate fires in round u + 3 and z from round u + 4 on. At other times `see` is off, so C and C' do not matter. ∎

For the last digit u + 4 is the round of τ_{4B}. So the four rounds after it are left for resetting the register and for changing the selection.

## Proof of Theorem 1

Let S_j(X) = Σ_i 2^i X_{jb+i} over 0 ≤ i < b with jb + i < n. Then B = b, and X = Y if and only if S_j(X) = S_j(Y) for all j.

*Selection.* The σ_j have self-loops of weight 2 and threshold 2, and σ_0 and τ_0 are switched on by `start`. Gates a_j with threshold 2 and weight 1 from σ_j and τ_{4B} switch σ_j off (weight −2) and σ_{j+1} on (weight 2, index modulo M). They fire one round after τ_{4B}, and the selection has changed one round later, before τ_0 fires again. (For M = 1 the gate a_0 gets the weight 4 in place of 2 for switching on.)

By Lemma 4 the output is on after M cycles if and only if X ≠ Y, and it never fires if X = Y. The first cycle starts in round 3, so M(4b + 5) + 6 rounds are enough.

*Size.* There are the three neurons of the start; the ring with 4b + 5 neurons and copies of the b neurons τ_{4d} and of τ_{4b}; M neurons σ_j; M gates a_j with copies; 2M comparisons; C and C' with copies; b neurons ρ_q with copies; b digit gates; `see` and two output gates. The sum is 3 + (5b + 6) + M + 2M + 2M + 4 + 2b + b + 3 = 5M + 8b + 16.

*q copies.* The ring and the selection are used by q registers together. Each register has its own C, C', digit gates and output gates and serves at most ⌈M/q⌉ of the functions, and the selection has ⌈M/q⌉ neurons. This gives O(M + qb) neurons and ⌈M/q⌉ cycles of O(b) rounds. ∎

## Proof of Theorem 2

**Lemma 5.** *Let t ≥ 6 and M ≥ 10n/t. There are integers 0 ≤ r_{j,i} < 2^t for 0 ≤ j < M, 0 ≤ i < n such that for all X ≠ Y fewer than M/3 of the functions S_j have S_j(X) = S_j(Y).*

*Proof.* Choose all r_{j,i} independently and uniformly. Let Z = X − Y, a vector with entries −1, 0, 1 that is not 0. For fixed j the probability of Σ_i r_{j,i} Z_i = 0 is at most 2^{−t}, since for fixed other values at most one value of r_{j,i} with Z_i ≠ 0 fits. The probability that this happens for at least M/3 of the j is at most 2^M · 2^{−tM/3}. There are fewer than 3^n < 2^{1.59 n} vectors Z. For t ≥ 6 we have M(t/3 − 1) ≥ Mt/6 ≥ 1.66 n. So with positive probability there is no bad Z. ∎

Let M be the power of two with 10n/t ≤ M < 20n/t, and take functions from Lemma 5. Then S_j(X) < n 2^t, so B = t + ⌈log₂ n⌉ = O(t) digits are enough.

*Selection.* There are log₂ M neurons y_p with self-loops of weight 2 and threshold 2. They are reset by τ_{4B} with weight −2. A gate `load` fires after τ_{4B+1} and after `start`, and for every p a gate with threshold 2 and weight 1 from `load` and from a coin of its own switches y_p on, with weight 2. So y_p is on or off with probability 1/2 each, independently for all p and all cycles, from two rounds after `load` on. For every j the gate σ_j fires if and only if `on` fires and the digits y are those of j: it has weight 1 from `on` and from the y_p that belong to the digits 1 of j, weight −1 from the others, and threshold one more than the number of digits 1. In place of τ_0, the neuron τ_{4B+2} is switched on by `start`, so that the first selection is ready when τ_0 fires.
After τ_{4B+1} the neuron `load` fires together with τ_{4B+2}, the y are ready with τ_{4B+4}, and σ_j is right one round later, when τ_0 fires.

In every cycle j is uniform and independent of the other cycles. By Lemmas 4 and 5 a cycle with X ≠ Y switches the output on with probability more than 2/3. After D cycles, which take O(DB) = O(Dt) rounds, it is off with probability at most 3^{−D}. If X = Y it never fires. The network has O(M + B) = O(n/t + t) = O(n/t) neurons. ∎

## Remark: random weights

If the weights may be chosen at random once, independently of the inputs, as in the model of [2], then one function is enough. With M = 1 and random integers 0 ≤ r_i < 2^t for t = ⌈c log₂ n⌉ we have S(X) ≠ S(Y) with probability at least 1 − n^{−c} for fixed X ≠ Y. This gives O(log n) auxiliary neurons and O(log n) rounds for one test.

## Scope

- The weights go up to about 2^b in Theorem 1 and 2^{O(t)} in Theorem 2. For b or t of order √n they are exponential in √n, as in [1].
- The weights of Theorem 2 exist by Lemma 5 and are not given explicitly. Those of Theorem 1 are explicit.

Not formalized: Theorems 1 and 2.

## Numerical check

`sim/equality.py <seed> <seconds>` builds the networks from threshold gates, checks that no bias is negative, that every neuron has one sign and that the inputs have no inhibitory edges, and starts with all neurons off. For n = 4 all 256 pairs were tested. For n = 36, 100 and 400 with b = √n, 2,140 pairs were tested, most of the different ones with one or two differences, and all answers were right, with 94, 146 and 276 auxiliary neurons. For random functions with n = 64 and 128 functions, one of 703 different pairs was not seen in one cycle, and there was no wrong alarm.

`sim/sigmoid.py <seed> <seconds>` repeats these tests with the sigmoid of the model: a neuron with threshold T and weighted sum s has the potential 2s − 2T + 1 and fires with probability 1/(1 + e^{−pot/λ}), independently in every round. A gate error is a neuron that does not do what the exact gate does. The first rows are for the networks that take the blocks one after the other. The last ones are for one cycle of the network with 128 random functions, in which a difference may not be seen.

| Network | 1/λ | Pairs | Right | Gate errors in all runs |
|---|---|---|---|---|
| n = 36 | 12 | 3,686 | 3,665 | 217 |
| n = 36 | 16 | 3,857 | 3,857 | 6 |
| n = 36 | 20 | 3,911 | 3,911 | 0 |
| n = 100 | 12 | 521 | 516 | 127 |
| n = 100 | 16 | 519 | 519 | 1 |
| n = 100 | 20 | 511 | 511 | 0 |
| Random functions, n = 64 | 12 | 1,076 | 1,072 | 52 |
| Random functions, n = 64 | 16 | 1,095 | 1,092 | 2 |
| Random functions, n = 64 | 20 | 1,106 | 1,105 | 0 |

For n = 36 and n = 100 every wrong answer came in a run with a gate error. For the random functions 3, 3 and 1 differences were not seen, and there was one false alarm, for 1/λ = 12, in a run with a gate error.

## References

1. N. Lynch, C. Musco, M. Parter. Neuro-RAM unit with applications to similarity testing and compression in spiking neural networks. DISC 2017. arXiv:1706.01382.
2. Y. Hitron, C. Musco, M. Parter. Spiking neural networks through the lens of streaming algorithms. DISC 2020, LIPIcs 179, 10. arXiv:2010.01423.
