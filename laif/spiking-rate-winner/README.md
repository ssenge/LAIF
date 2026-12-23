# The most active of n inputs with few auxiliary spiking neurons

23 December 2026

In a non-binary winner-take-all problem, n input neurons fire at random with different rates, and a spiking network has to select an input whose rate is within a constant factor of the highest one. In [1, Section 6.1.2] a solution with O(n log n) auxiliary neurons is stated [2], and it is said that Ω(n log n) may in fact be necessary in the basic model, since a short firing history has to be recorded for each input. The networks below need fewer auxiliary neurons. They test groups of inputs in turns with common clocks, and for each group they keep only the binary number of spikes.

Two points differ from [1]. The networks of Theorems 1, 2 and 4 start with all neurons off, while [1] asks for convergence from every initial state. For inputs with firing rates, no network of any size can, from every initial state, reach a winner within a bounded time and then keep it (Theorem 5). A network with O(log n + log(1/r_min)) auxiliary neurons works from every initial state for polynomially many rounds, if the winner may change once (Theorem 6). Its winner is at first only known to have a rate above r*/64, and the outputs need not show the winner in two of every D rounds, unless n more neurons are used. And the n output neurons, which are not counted as auxiliary, also read the inputs during the computation, so outputs fire before a winner is selected.

| | Previous best bound | Here | Status |
|---|---|---|---|
| Auxiliary neurons for an input with a rate within a constant factor of the highest rate r* | O(n log n) [1, 2], rounds not stated in [1] | O(A log log n + log n + log(1/r_min)) with O((n/A) · log n / r*) rounds, for every 1 ≤ A ≤ n (Theorem 1) | Proof.paper |
| Choice of input i with probability r_i / Σ r_j, a variant suggested in [1] | none stated | O(log n) auxiliary neurons and O(n / Σ r_j) expected rounds (Theorem 2) | Proof.paper |
| Choice of k inputs whose rates are at least a quarter of the k-th highest rate r_(k), a variant suggested in [1] | none stated | O(log n + log(1/r_min)) auxiliary neurons for every k, O(n log n / r_(k)) rounds (Theorem 4) | Proof.paper |
| Every initial state, one winner within t_c rounds that does not change for t_s ≥ 2t_c rounds, error δ < 1/4 | not stated in [1] for firing rates | impossible for every size (Theorem 5) | Proof.paper |
| Every initial state, at most one later change of the winner in n^c rounds, rate above r*/64 | not stated in [1] | O(log n + log(1/r_min)) auxiliary neurons, O(n log(n/r_min) / r_min) rounds; outputs read in 2 of D rounds, or n more neurons (Theorem 6) | Proof.paper |

Here r_min is a known lower bound for r*, and in Theorem 4 for r_(k). Theorems 1, 2 and 4 are for a start with all neurons off. Let r_min be at least 1/poly(n). Then A = 1 gives O(log n) auxiliary neurons with O(n log n / r*) rounds, and A = n / log n gives a sublinear number, O(n log log n / log n), with only O(log² n / r*) rounds. To our knowledge the bounds are new.

The time that is needed to select the k highest rates from random spike trains was studied in [4]. With a decision error δ every circuit needs at least ((1 − δ) log(k(n − k) + 1) − 1) T_R time slots, where T_R measures the difficulty of the instance, and a circuit with O((log(1/δ) + log k(n − k)) T_R) slots is given there. That circuit selects exactly the k highest rates. It has no neurons besides the inputs and outputs, but its model is a different one: every output neuron remembers its last m steps, where m is of the order of the decision time, and evaluates the number of spikes in them. It is noted in [4] that a chain of hidden neurons at each neuron can replace this memory. In the model of this page, where a neuron has no memory, such chains take Θ(nm) auxiliary neurons for the n outputs. The theorems on this page are about the number of auxiliary neurons, and their networks with few auxiliary neurons need more rounds, since they test the inputs in turns.

*Remark (one counter for each input).* For O(log n / r*) rounds a simple race is enough. Every input has its own binary counter up to h = Θ(log n), and the first input that reaches h wins, with the smallest index in case of a tie. By Chernoff's bound the input with rate r* reaches h within 2h/r* samples, and no input with a rate of at most r*/4 does, with high probability. This takes O(n log log n) auxiliary neurons and no r_min.

## Model

The model is that of [1]. The network works in rounds. A neuron u with bias b(u) ≥ 0 has the potential s = Σ w(v, u) − b(u) over the neurons v that fired in the round before, and it fires with probability 1/(1 + e^{−s/λ}), where λ = Θ(1/log n). Every neuron has only outgoing weights ≥ 0 or only outgoing weights ≤ 0. There are n input neurons and n output neurons, all excitatory, and the inputs have no incoming edges. All other neurons are *auxiliary*, and they are counted. All neurons except the inputs are off in round 0.

Input i fires in every round with probability r_i, independently of all other inputs and rounds [1, Section 6.1.2]. Let r* = max r_i > 0. The network has *selected* input i in round t if from round t on output i fires in every round and no other output fires.

**Gates.** We use neurons with integer weights and an integer threshold T ≥ 1, which fire if and only if the weighted sum is at least T. With doubled weights and the bias 2T − 1 the potential is an odd integer, positive if and only if the gate has to fire. So a gate is wrong with probability at most n^{−c'}, where c' grows as the constant in λ gets smaller. A *coin* is a neuron with bias 0 and no incoming edges, which fires with probability 1/2 in every round. The theorems are stated for exact gates and fair coins. In the model with the sigmoid, let r* (in Theorem 2 the sum Σ r_j, in Theorem 4 the rate r_(k)) be at least 1/poly(n). Then the theorems hold up to an additional error probability of n^{−c}, and the selected outputs stay the only ones for every polynomial number of rounds.
A neuron that would need outgoing weights of both signs is replaced by two copies with the same incoming edges. This is never done with inputs, outputs or coins.

## Theorem 1

*Let 1 ≤ A ≤ n, c > 0 and 2^{−n} ≤ r_min ≤ 1. There is a network with O(A log log n + log n + log(1/r_min)) auxiliary neurons that for all rates with r\* ≥ r_min selects an input i with r_i > r\*/4 within O((n/A) · log n / r\*) rounds, with probability at least 1 − n^{−c}.*

(n is assumed to be large enough that log log n ≥ 1. The constants depend on c.)

## Theorem 2

*Let n be a power of two. There is a network with O(log n) auxiliary neurons that selects exactly one input, and this is input i with probability exactly r_i / Σ_j r_j. The expected number of rounds is O(n / Σ_j r_j).*

## The algorithm of Theorem 1

Divide the inputs into A blocks of at most 2^ν inputs, where 2^ν is the smallest power of two that is at least n/A. The input at position p of block a is called (a, p). Let m = 2^μ be a power of two with μ ≥ 2, of order log n, and K = ⌈log₂(1/r_min)⌉.

The algorithm has *stages* k = 0, 1, ..., K, and each stage has 2^ν *windows*, one for each position p. A window of stage k consists of m 2^k samples: in each of them the inputs (a, p) of all blocks are read in the same round, and for every block a counter counts the spikes of its input. If at the end of a window some counter is at least 3m/4, the algorithm stops, and the winner is (a, p) for the first such block a. Otherwise the counters are set to 0, and the next window begins. After stage K the last stage is repeated.

**Lemma 3.** *With m ≥ 32((c + 1) ln n + ln(K + 1)) the algorithm stops with a winner of rate > r\*/4 in a stage k ≤ k₀ = ⌈log₂(1/r\*)⌉, with probability at least 1 − n^{−c}.*

*Proof.* Consider a window of stage k and an input with rate r. The number of its spikes is binomial with mean m 2^k r. If r ≥ 2^{−k}, the mean is at least m, and by Chernoff's bound the number is below 3m/4 with probability at most e^{−m/32}. If r ≤ 2^{−k−1}, the mean is at most m/2, and the number is at least 3m/4 with probability at most e^{−m/24}.
In the stages 0, ..., k₀ ≤ K there are at most (K + 1) n pairs of a stage and an input. So with probability at least 1 − (K + 1) n e^{−m/32} ≥ 1 − n^{−c} none of these errors would occur in them.
Then the input with the rate r* ≥ 2^{−k₀} passes in stage k₀ at the latest, and a winner of a stage k ≤ k₀ has a rate above 2^{−k−1} ≥ 2^{−k₀−1} > r*/4, since 2^{−k₀} > r*/2. ∎

The number of samples up to the end of stage k₀ is at most Σ_{k ≤ k₀} 2^ν m 2^k < 2^{ν+1} m 2^{k₀} < 2^{ν+2} m / r*. This is O((n/A) log n / r*), since K ≤ n gives m = O(log n).

## The network of Theorem 1

A stored bit is an auxiliary neuron with a self-loop of weight 2 and threshold 2. It is switched on by a gate with weight 2 to it, and off by a gate with weight −2. Both gates fire at fixed times under conditions, and never both at the same time.

- *Start.* A neuron `on` with weight 1 from all inputs and from itself and threshold 1. In the round after it has fired for the first time, a gate with weight 1 from `on` and weight −1 from a neuron that repeats `on` one round later fires once and starts the ring.
- *Ring.* Twelve neurons ρ_0, ..., ρ_11, which fire one after the other in a circle. One turn is a *slot*, and each slot takes one sample.
- *Registers.* The position p (ν bits), the time T inside the window (μ + K bits), the stage in unary (bits s_1, ..., s_K, where s_1, ..., s_k are on in stage k), for each block a counter of μ + 1 bits, a bit `done`, and for each block a bit F_a.
- *Outputs.* A gate S fires after ρ_0 if `done` is off. The output of input i = (a, p) has weight 1 from input i, weight 1 from S, weight 2 from F_a, weight 2 from the bits of the position register that are 1 in p, weight −2 from its other bits, and threshold 2 + 2|p|, where |p| is the number of digits 1 of p. If the register shows p, the output fires if and only if F_a is on, or S and input i have fired. Otherwise the register contributes at most 2|p| − 2. S and F_a are never on together, since F_a is switched on one round after `done`, and S fires only at the start of a slot and only while `done` is off. So the other terms add at most 3, and the output does not fire.
- *Counters.* For each block an OR gate reads its outputs. If it fires at the time of the sample and the counter is below 3m/4, the counter is increased by 1. A counter with bits b_0, b_1, ... is increased by switching b_q on if b_q is off and b_0, ..., b_{q−1} are on, and off if b_0, ..., b_q are on. This takes two gates for each bit and O(1) rounds.
- *End of a window.* The window ends if the first μ bits of T and those bits μ + l − 1 with s_l on are all 1, that is, if T = m 2^k − 1. One gate tests this: it has weight 1 from the bits of T, weight −1 from the s_l, weight 1 from `on` and threshold μ + 1. The other bits of T are 0. For each block one threshold gate tests whether the counter is 3m/4.
  At a fixed time of the slot one of three things happens, unless `done` is on. If the window has not ended, T is increased by 1. If it has ended and some counter is 3m/4, `done` is switched on, and F_a for the first such block a: for each a one gate has weight 1 from the test of block a, weight −1 from the tests of the blocks before it, and threshold 1. If it has ended and there is no such counter, T and the counters are set to 0, the position is increased by 1, and if the position was 2^ν − 1, the next bit s_l is switched on.

After `done` is on, S stays off, and the position and the F_a do not change. So exactly the output of the winner fires in every round.

*Size.* Each block has O(μ) = O(log log n) neurons, and everything else needs O(ν + μ + K) = O(log n + log(1/r_min)). Every slot has 12 rounds. The start takes O(1) rounds after the first spike of an input, and a spike occurs within O(log n / r*) rounds with probability at least 1 − n^{−c}. Together with Lemma 3 this proves Theorem 1. ∎

## Proof of Theorem 2

In every slot the network draws a uniform position i from log₂ n coins, reads input i in one round, and stops if it has fired. A slot selects input i with probability r_i / n, so given that a slot stops, the winner is i with probability r_i / Σ_j r_j. The slots are independent of each other, since each uses its own coins and one round of the inputs. The number of slots has mean n / Σ_j r_j.

The network has the start, a ring of nine neurons, the position register, `done`, S and the outputs as above, with `done` in place of F_a. An OR gate of the outputs switches `done` on. If `done` is off, each bit of the register is overwritten once in every slot by a coin, which is first repeated by a gate, so that only this gate and never the coin is split into two copies. This needs O(log n) auxiliary neurons. The start depends on the first spike of any input, but the first sample is taken in a later round, so the samples are independent of it. The start takes 1/(1 − Π_j(1 − r_j)) rounds on average, which is O(1 + 1/Σ_j r_j). ∎

## Selecting k inputs

In [1, Section 6.1.2] it is called interesting to understand the network size and the time for selecting k inputs with the highest or near-highest rates. Let r_(k) be the k-th highest rate. The network has *selected* a set W of inputs in round t if from round t on exactly the outputs of W fire in every round.

**Theorem 4.** *Let n ≥ 2 be a power of two, 1 ≤ k ≤ n, c > 0 and 2^{−n} ≤ r_min ≤ 1. There is a network with O(log n + log(1/r_min)) auxiliary neurons that for all rates with r_(k) ≥ r_min selects k inputs with rates above r_(k)/4 within O(n log n / r_(k)) rounds, with probability at least 1 − n^{−c}.*

The number of auxiliary neurons does not grow with k. The set of the winners is stored by the outputs themselves, which have self-loops. The inputs are tested one after the other, which gives the factor n in the number of rounds.

*Algorithm.* It is that of Theorem 1 with A = 1, with two changes. An input that reaches 3m/4 spikes in its window is a winner, and the algorithm goes on until there are k winners. Later windows of a winner are passed without counting.

*Correctness.* Let k₀ = ⌈log₂(1/r_(k))⌉ ≤ K. As in Lemma 3, with probability at least 1 − n^{−c} there is no error in the stages 0, ..., k₀. Then each of the at least k inputs with a rate of at least r_(k) ≥ 2^{−k₀} becomes a winner in stage k₀ at the latest, unless there are k winners before. A winner of a stage k' ≤ k₀ has a rate above 2^{−k'−1} ≥ 2^{−k₀−1} > r_(k)/4. The number of samples is at most 2nm2^{k₀} < 4nm/r_(k).

*Network.* The start, the ring, the position register with ν = log₂ n bits, the time in the window, the stages and the counter are those of Theorem 1. A register with ⌊log₂ k⌋ + 1 bits holds the number w of winners. While w < k, the following happens in each slot. The outputs have the threshold 2ν + 1.

- *Reading.* For each bit of the position register one of two gates fires, one for the value 1 and one for the value 0. Output i has weight 2 from the ν gates that agree with the digits of i, weight 1 from input i, and weight 2ν + 1 from itself. So an output that is off goes on if and only if it is the output of the present position and its input has fired, since all others get at most 2(ν − 1) + 1. An output that is on stays on.
- *Counting.* One gate with weight 1 from all outputs, weight −2^b from bit b of the register for w, and threshold 1 tests whether more than w outputs are on. This is the case if and only if the present position belongs to no winner and its input has fired. We call this a hit. At a hit the counter is increased by 1.
- *Switching off.* If the counter was below 3m/4 − 1 at a hit, the output of the present position is switched off again. For this, 2ν gates with the position and one more gate fire in the same round. Output i has weight −2 from the ν gates that agree with the digits of i, and weight 2(ν − 1) from the additional gate. An output that is on and does not belong to the present position gets at least 2ν + 1 − 2(ν − 1) + 2(ν − 1) = 2ν + 1 and stays on. The output of the present position gets at most 2ν + 1 + 1 − 2ν + 2(ν − 1) = 2ν and goes off. An output that is off gets at most 2(ν − 1) + 1 and stays off.
- *A new winner.* If the counter was 3m/4 − 1 at a hit, nothing is switched off, and w is increased by 1. So the output of the present position stays on, and there are no more hits in its later samples.

The spikes of the inputs in other rounds do no harm, since an output that is off then gets at most 1 or 2(ν − 1) + 1. When w = k, one gate that tests this blocks all reading, and the k outputs of the winners stay on. The outputs have only positive outgoing weights, to themselves and to the counting gate. All parts together have O(ν + log m + K + log k) = O(log n + log(1/r_min)) auxiliary neurons, and a slot takes 13 rounds. ∎

## Every initial state

In [1, Definition 2.7] a network has to converge from every initial state: with probability at least 1 − δ there is a round t ≤ t_c such that the outputs are fixed and valid in the rounds t, ..., t + t_s. The networks above start with all neurons off. For inputs with firing rates a network that starts anywhere cannot reach a winner within a bounded time and then keep it, whatever its size is.

**Theorem 5.** *Let n ≥ 2, 0 < δ < 1/4, t_c ≥ 1 and t_s ≥ 2t_c, and call an output valid if its input has a rate of at least a·r\*, for some fixed a > 0. There is no network of the model with the following property: for every initial state and all rates with r\* ≥ 1/2, with probability at least 1 − δ there is a round t ≤ t_c such that in the rounds t, ..., t + t_s exactly one output fires, always the same one, and it is valid.*

*Proof.* Suppose there is such a network. For s ∈ [0, 1] let input 1 have the rate 1 − s, input 2 the rate s, and all others the rate 0. A state is the set of the neurons that are not inputs and fire. For a state x let A_x(s) be the probability that in round t_c after the start in x exactly output 1 fires, and let M(s) = max_x A_x(s). There are finitely many states, and each A_x is a polynomial in s, so M is continuous.
For s = 0 only output 1 is valid, so M(0) ≥ 1 − δ. For s = 1 output 1 is not valid, so M(1) ≤ δ. Hence there is an s with M(s) = 1/2. Fix it, and a state x with A_x(s) = 1/2.
Start in x. If the outputs are fixed in the rounds t, ..., t + t_s for some t ≤ t_c, they are the same in the rounds t_c and 2t_c, since 2t_c ≤ t_s. So exactly output 1 fires in both of these rounds with probability at least 1/2 − δ > 1/4. On the other hand, the rounds after t_c depend on the past only through the state in round t_c, and from every state exactly output 1 fires t_c rounds later with probability at most M(s) = 1/2. So the probability is at most 1/2 · 1/2 = 1/4, a contradiction. ∎

This is a probabilistic form of a known continuity argument for decisions that have to be made in bounded time [3]. It does not concern [1], where the inputs always fire or never fire, and it does not concern networks with one fixed initial state, as in Theorems 1, 2 and 4. So from an arbitrary state at least one later change of the winner has to be allowed. The next theorem shows that one change is enough. The round in which it happens is not bounded.

**Theorem 6.** *Let n ≥ 2 be a power of two, c > 0, 2^{−n} ≤ r_min ≤ 1, and let D ≥ 12 be a constant. There is a network with O(log n + log(1/r_min)) auxiliary neurons and a time t_0 = O(n log(n/r_min) / r_min) such that for every initial state and all rates with r\* ≥ r_min the following holds with probability at least 1 − n^{−c} in all rounds from t_0 to t_0 + n^c. There is a winner of rate > r\*/64. It changes at most once, and then the new one has a rate > r\*/4. In D − 2 of every D rounds in a row exactly the output of the winner fires, and in the other two rounds at most one output fires.*

*With n more auxiliary neurons, exactly the output of the winner fires in every round.*

For r_min ≥ 1/poly(n) this is t_0 = O(n log n / r_min). The price compared with Theorem 1 for A = 1 is the time bound with r_min in place of r\*, the two rounds in which the outputs read, and the possible change of the winner.

*Algorithm.* The algorithm of Theorem 1 with A = 1 is repeated for ever. One run up to its winner is an *epoch*. A register H holds the current winner h. In each sample the network also reads input h, and a second counter counts its spikes in the present window. It is set to 0 with the first counter. An epoch ends when a window ends in which the input at position p has reached 3m/4 spikes. If then the counter of h is below m/16, H is set to p. In any case position, stage, time and both counters are set to 0, and the next epoch begins.

**Lemma 7.** *Let an epoch begin with all these registers at 0, with any h, and let r\* ≥ r_min and m ≥ 32. With probability at least 1 − 2(K + 1)n e^{−m/96} it ends after less than 4nm/r\* samples, and h is kept if its rate r_h is above r\*/4, h is replaced if r_h ≤ r\*/64, and a new winner has a rate above r\*/4.*

*Proof.* As in Lemma 3, with probability at least 1 − (K + 1)n e^{−m/32} no window up to stage k₀ gives a wrong answer for the input that it tests: rates of at least 2^{−k} pass in stage k, and rates of at most 2^{−k−1} do not. Then the epoch ends in a stage k ≤ k₀ with a winner of rate > r\*/4, and this rate is also > 2^{−k−1}. So r\* > 2^{−k−1}. If k > 0, no input passed in stage k − 1, so r\* < 2^{−k+1}, and this also holds for k = 0.
Now consider the number of spikes of h in the window with stage k and any position. It is binomial with mean m2^k r_h, and h does not depend on the spikes in this epoch. If the mean is at least m/8, it is below m/16 with probability at most e^{−m/64}. If the mean is at most m/32, it is at least m/16 with probability at most e^{−m/96}. With probability at least 1 − (K + 1)n e^{−m/96} neither happens in a window up to stage k₀. If r_h > r\*/4, then r_h > 2^{−k−3} and the mean is above m/8 in the last window, so h is kept. If r_h ≤ r\*/64, then r_h < 2^{−k−5} and the mean is below m/32, so h is replaced. The two error probabilities add up to at most 2(K + 1)n e^{−m/96}. ∎

*Network.* Compared with Theorem 1 there are these changes.

- *Ring.* The ring has D neurons. Its first neuron has weight 1 from `on`, weight −1 from the ring neurons ρ_0, ..., ρ_{D−2}, and threshold 1. So it fires only if no other spike is on its way. Spikes that are in the ring at the beginning have left it after D rounds. Once the first neuron has fired in a round t ≥ 2, exactly one spike runs around the ring, and this is the case at most D + 2 rounds after `on` fires.
- *Lines.* For each digit q of a position there are two neurons, one for the value 1 and one for the value 0, and exactly one of them fires. In one round of each slot they show the position p, and in all other rounds they show h. A neuron e fires in all rounds except two rounds of each slot: the one in which the lines show p, and the one after it.
- *Outputs.* Output i has weight 2 from the ν lines that agree with the digits of i, weight 1 from e, weight 1 from input i, and threshold 2ν + 1. So it fires if and only if the lines show i, and e or input i has fired. If e is on, exactly output h fires. In the other two rounds output p or output h fires if its input has fired, and no other one. One OR gate of the outputs is used at these two times to increase the two counters.
- *Registers.* All registers consist of stored bits, and every combination of their values is allowed. The stage is increased by switching on s_1 and every s_{q+1} for which s_q is on. The counters are increased only as long as they are below 3m/4 and m/16. The decision is made in round D − 3 of a slot, and all stored bits have their new values when the next slot begins.
- *With n more neurons.* The outputs have weight 1 from the ν lines for h alone and threshold ν. The lines for the two reading rounds are separate, and n auxiliary neurons with weight 2 from them, weight 1 from one input each and threshold 2ν + 1 read the inputs.

*Proof of Theorem 6.* The two copies of a gate that needs weights of both signs have the same incoming edges, so they agree after one round. From every initial state `on` fires within O(log n / r\*) rounds, with probability at least 1 − n^{−c}/4, and from then on it stays on. O(D) rounds later the ring has one spike, and the network carries out the algorithm from some values of the registers.

*The first epoch.* The end of a window is tested by comparing the number of ones of T with μ plus the number l of ones among s_1, ..., s_K. T is increased by 1 in each slot, and if all its bits are 1, the test is true. So every window ends after at most m2^K samples, also the first one, and all later ones start with T = 0 and take m2^l samples. After each pass through the positions, s_1 and all s_{q+1} with s_q on are switched on, so l grows unless it is K. So the first, incomplete pass, all passes with l < K and one complete pass with l = K take at most 3nm2^K < 6nm/r_min samples. In the last of these passes an input with rate r\* ≥ 2^{−K} passes its test with probability at least 1 − e^{−m/32}. So the first epoch has ended by then.

*Later epochs.* They begin with all registers except H at 0. Let t_0 be a bound for the end of the second epoch, which is O(nm/r_min) by the first step and Lemma 7. There are at most t_0 + n^c epochs up to round t_0 + n^c. Let m ≥ 32 be the smallest power of two that is at least a large enough multiple of log n + log(1/r_min). This is not circular, since log t_0 = O(log(n/r_min) + log m). Given the rounds before the j-th epoch begins, h is fixed and the later spikes of the inputs are independent of them, so Lemma 7 applies to it. By the union bound over all j ≤ t_0 + n^c it holds for all these epochs with probability at least 1 − n^{−c}/2, and the counters still have O(log m) bits. Consider any round from t_0 to t_0 + n^c. Then h has a rate above r\*/64. If its rate is above r\*/4, it is never replaced. Otherwise it may be replaced at the end of some epoch, by a winner of rate above r\*/4, which is then never replaced.

*Size.* Each register has O(ν + μ + K) bits with O(1) gates for each bit, and there are 2ν lines and D ring neurons. ∎

With the sigmoid and r_min ≥ 1/poly(n), a gate error brings the network into some state, and from every state it is right again t_0 rounds later with high probability, which includes that no further gate error occurs in between. So the network of Theorem 6 also recovers from gate errors.

## Scope

- In these networks the product of the number of blocks and the number of rounds is of the order n log n / r*, and in Theorem 4 the number of rounds is of the order n log n / r_(k). No lower bound is claimed.
- The rates do not change over time.
- The networks of Theorems 1, 2 and 4 start with all neurons off. Theorem 6 holds for every initial state.

Not formalized: Theorems 1, 2, 4, 5 and 6.

## Numerical check

`sim/winner.py <seed> <seconds>` builds the networks from threshold gates, checks that no bias is negative and that every neuron has one sign, and starts with all neurons off. For Theorem 1 with (A, n) = (1, 8), (2, 8), (8, 8), (1, 32), (4, 32), (32, 32) the network chose the same winner as the algorithm on the same spikes in each of 1,572 runs, with 96, 115, 245, 105, 178 and 922 auxiliary neurons. The algorithm alone was run 116,969 times for n = 256 and m = 256, with all rates except the highest one below a quarter of it, and always chose the right input. The windows of the networks (m = 8 and 16) are shorter than Lemma 3 asks for, so these runs test the wiring and not the error probability. For Theorem 2 with n = 8 the frequencies of the winners were compared with r_i / Σ r_j by a chi-square test.

`sim/k_winners.py <seed> <seconds>` does the same for Theorem 4. For (n, k) = (8, 2), (8, 5), (16, 3), (32, 4) the network with 107, 111, 122 and 135 auxiliary neurons selected the same k winners as the algorithm on the same spikes in each of 1,769 runs, and they stayed the only outputs that fired. The algorithm alone, with n = 256, k = 10, windows of m = 512 and all other rates equal to a quarter of the k highest ones, was right in each of 4,976 runs.

`sim/stable.py <seed> <seconds>` tests the network of Theorem 6 from random initial states, in which every neuron fires with probability 0, 0.1, 0.5 or 0.9. As soon as the ring has one spike, all registers were compared with the algorithm in every slot and the outputs in every round, for 40,000 rounds in each run, with μ = 5. For (n, D) = (4, 12), (8, 12), (16, 20) and for (8, 12) with n more neurons, the networks have 128, 142, 165 and 161 auxiliary neurons, and all 224 runs agree. The algorithm alone was run for n = 256 and m = 2,048 with 12,099 initial winners and 362,970 epochs. After each epoch the winner had a rate above r\*/64, and after the first epoch it changed at most once in each run.

`sim/sigmoid.py <seed> <seconds>` repeats these tests with the sigmoid of the model: a neuron with threshold T and weighted sum s has the potential 2s − 2T + 1 and fires with probability 1/(1 + e^{−pot/λ}), independently in every round. A gate error is a neuron that does not do what the exact gate does. A run is right if the outputs are those of the algorithm on the same spikes (Theorems 1 and 4), or if exactly one output fires and stays the only one (Theorem 2).

| Network | Runs, right for 1/λ = 12 | 1/λ = 16 | 1/λ = 20 | Gate errors for 1/λ = 12, 16, 20 |
|---|---|---|---|---|
| Theorem 1, A = 1, n = 8 | 92, 74 | 257, 255 | 254, 254 | 174, 3, 0 |
| Theorem 1, A = 4, n = 32 | 65, 58 | 106, 105 | 103, 103 | 65, 2, 0 |
| Theorem 4, n = 8, k = 5 | 44, 31 | 133, 133 | 167, 167 | 118, 3, 0 |
| Theorem 4, n = 16, k = 3 | 83, 66 | 243, 243 | 500, 500 | 121, 1, 0 |
| Theorem 2, n = 8 | 11,537, 11,526 | 8,757, 8,757 | 8,349, 8,349 | 132, 1, 0 |
| Theorem 6, n = 8 | 267, 1 | 48, 44 | 48, 48 | 395, 4, 0 |

Every wrong run had a gate error. For Theorem 6 a run has 20,000 rounds from a random initial state and counts as right only if every register and every output agrees with the algorithm in all rounds, so almost every gate error makes a run wrong.

The network of Theorem 6 continues after a gate error. The next table is for one run of 400,000 rounds from a random state for each λ, with n = 8 and n more neurons, so that the outputs are read in every round. It counts the rounds after the first 20,000 in which it is not true that exactly one output fires and that its input has a rate above r\*/64.

| 1/λ | Gate errors | Rounds without exactly one right output | Phases of such rounds |
|---|---|---|---|
| 8 | 9,967 | 2,078 | 2,048 |
| 10 | 1,367 | 275 | 273 |
| 12 | 188 | 47 | 47 |
| 16 | 3 | 0 | 0 |

The other tests on this page use exact gates and fair coins.

## References

1. N. Lynch, C. Musco, M. Parter. Winner-take-all computation in spiking neural networks. arXiv:1904.12591, 2019.
2. N. Lynch, C. Musco, M. Parter. Spiking neural networks: an algorithmic perspective. Workshop on Biological Distributed Algorithms (BDA), 2017.
3. L. Lamport. Buridan's principle. Foundations of Physics 42(8), 1056-1066, 2012.
4. L. Su, C.-J. Chang, N. Lynch. Spike-based winner-take-all computation: fundamental limits and order-optimal circuits. arXiv:1904.10399, 2019.
