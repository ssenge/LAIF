# Long computations with assemblies of neurons

24 December 2026

In the assembly model of [1] a brain area has n neurons, in each step the k neurons with the largest input fire, and connections between neurons that fire one after the other become stronger. It is shown in [1] (Theorem 7) that a constant number of areas can simulate computations with space O(√n), and it is asked there (Section 6, question 6) for simulations with more space. In [4] computations on O(n/k) bits of memory are stated. In [2] (Theorem 7) a computation of time T is simulated by ten areas with n ≥ 2T² neurons each, that is, for T up to order √n.

Here a constant number of areas simulates every computation of time T up to order n²/(k² ln n). For k = polylog(n) this is n² up to logarithms. A computation of time T can use up to T tape cells, so the space can be as large as this for machines with this time bound.

| Simulation of a Turing machine by O(1) areas of n neurons | Previous best bound | Here |
|---|---|---|
| Time of the machine | T ≤ √(n/2) [2] | T ≤ cn²/(k² ln n) (Theorem 1) |
| Space of the machine | O(n/k) bits [4], O(√n) [1], without a bound for the time | up to T cells, for machines of time T ≤ cn²/(k² ln n) (Theorem 1) |
| Steps of the network | O(T) [2] | O(T ln T) (Theorem 1) |
| Control | interneurons that act on areas [2], program outside [1] | program outside (Theorem 1), finite automaton that acts on areas and connections (Theorem 2) |

The result complements the one of [5]: there the weights fade, and the time may be any polynomial in n, but each step of the machine costs a full sweep over the tape; here the weights never fade, the time is limited, and each step of the machine costs O(ln n) steps of the network on average.

In Theorem 1 the control is a program outside of the network, as in [1]. In [2] it is done by interneurons in the network. For inputs of length at most T, Theorem 2 gives the same bounds as Theorem 1 with a fixed finite automaton as the control, which can be built from a constant number of interneurons. It needs no clock and no counters outside and does not know T. Different from [2], it also enables and disables connections.

## Model

**Areas.** There is a constant number of areas with n neurons each. Every edge inside an area, and every edge from one area to another one that we use, is present with probability p, independently. All weights are 1 at the start. Each area is divided into g parts of n' = ⌊n/g⌋ neurons, where g is a constant. In each step the k neurons with the largest input among the neurons of an area that are not inhibited fire. Ties are broken by a random order that is drawn anew in every step. If i fires at time t, j fires at time t + 1 and the connection is enabled, the weight of the edge from i to j is multiplied by 1 + β. The weights never become smaller.

**Program.** As in [1], a program outside of the network can, in every step, inhibit parts of areas, enable or disable the connections between two areas or inside an area, and read which part of an area contains the majority of the firing neurons. It has a finite number of states, a clock and a constant number of counters with O(ln T) bits each, and it knows T. It can read the first T + 1 symbols of the input in any order.

**Outside input.** The program can present a new stimulus: k stimulus neurons, which have not been used before, fire and have new random edges to an area, with probability p each.

**Assumptions.** 0 < c_0 < 1, 0 < p ≤ 1/2, k ≤ n^{1−c_0}, pk ≥ (ln n)^5, and B_0β\* ≤ β ≤ Bβ\* with β\* = (√2 − 1)√(2(1 − p) ln(n/k)/(pk)), where B_0 is a large constant that depends on c_0 and g, and B ≥ B_0 is a constant. "Whp" means with probability 1 − o(1) as n → ∞.

**Theorem 1.** *For every one-tape Turing machine there are a constant number of areas, a constant g and a constant c > 0 such that the following holds for all T with 2 ≤ T ≤ cn²/(k² ln n). For every input on which the machine stops within T steps, the network with its program simulates the run in O(T ln T) steps, whp: it reads the right symbol in every step of the machine and reaches the right final state.*

Status: Proof.paper, with simulations of one and two stacks at small sizes and of the schedule of Theorem 2. Not formalized in Lean.

## Idea

The tape is kept as two stacks, as in [2]. A cell is a set of k neurons in the part of an area that belongs to its symbol, so a symbol is read from the place where the set fires. A cell is linked to the cell below by stronger edges. Random sets of k neurons overlap in few neurons, and one area can hold about (n/k)² such links, because every link uses about pk² of its pn² edges.

There is one difficulty. If the machine moves to and fro, many new cells are linked to the same old cell. After about n/k links the old cell gets input from nearly every set. We therefore renew cells from time to time: after step t the top 4·2^{v(t)} cells are taken off and put back as new sets, where 2^{v(t)} is the largest power of 2 that divides t. Then every set gets at most a constant number of links.

## The stacks

**One stack.** It has three areas H_0, H_1, H_2, with connections from H_i to H_{i+1} (indices modulo 3) and inside each area. The cell at height h is a set of k neurons in the area H_i with i ≡ −h modulo 3, in the part of its symbol. The set of the top cell fires, and the other areas of the stack are silent. In every step all areas are inhibited that are not mentioned below, and all connections are disabled that are not mentioned.

**Push of a symbol σ.** Let the top set X fire in H_i at time t. A new stimulus with edges to H_{i−1} fires at the times t and t + 1. In H_{i−1}, which is silent at time t, only the part of σ is not inhibited from time t + 1 on; in H_i no part is inhibited. The connections from the stimulus to H_{i−1}, inside H_{i−1}, inside H_i and from H_{i−1} to H_i are enabled. At time t + 3 the area H_i is inhibited, and the next operation on this stack starts then. If the stack is empty, there is no set X, and H_i stays inhibited.

**Pop.** Let the top set Y fire in H_{i−1} at time t. The area H_i is not inhibited, with all of its parts, and the connections from H_{i−1} to H_i and inside H_i are enabled. At time t + 1 the area H_{i−1} is inhibited. The program reads the part in which H_i fires, which gives the symbol of the new top cell; it always keeps the symbol of the top cell of each stack in its state. If Y is the only cell of the stack, which the program knows from its counters, H_i stays inhibited, and after time t the stack is silent.

**Four stacks.** The stacks L and R hold the tape to the left and to the right of the head, and the scanned cell is the top of R. The stacks U and U' are used for the renewal. All stacks have their own areas, so there are twelve. In the beginning 6T blank cells are pushed on L and on R at the same time. Then the first min(T + 1, |w|) symbols of the input w are pushed on R, the first symbol last, and at the same time as many blank cells on L. The machine cannot reach more symbols of the input within T steps. While a stack is not used, the area of its top set is not inhibited and the connections inside this area are enabled, so the top set fires on by its inner edges.

**Step t of the machine.** The program pops the scanned symbol from R and applies the transition of the machine: for a move to the right it pushes the new symbol on L; for a move to the left it pushes the new symbol on R, pops a symbol from L and pushes it on R. So the height of L and of R changes by exactly 1, and each top set waits for a constant number of steps only.

**Renewal after step t.** Let d(t) = 4·2^{v(t)}. The program pops d(t) cells from L and pushes each of them on U, and then moves them back in the same way. It does the same with R and U' at the same time. Here d(t) ≤ 4T, and L and R always have at least 5T cells, so they never become empty. After that U and U' are empty, and all of their areas are inhibited. The first cell of the next renewal is a new set. When the machine stops, all areas are inhibited.

**Lemma 1.** *Over the whole run at most C_0T ln T + C_0T sets are made, with an absolute constant C_0. Every set X gets links from at most C_0 different sets, takes part in at most C_0 pushes and pops, and fires in at most C_0 steps.*

Proof. For a = 0, 1, ... there are at most T/2^a steps t ≤ T with v(t) = a, so Σ_t d(t) ≤ 4T(log_2 T + 1). At most 14T + 2 sets are made in the beginning. This gives the number of sets. In the beginning every set gets at most one link. A set in U or U' is made once, gets at most one link and is removed. Let X be a set in L or R. While it is made, at most one other set is put on it in the same renewal. Let the depth of X be its position from the top after a step of the machine and before the renewal, where the top has depth 1. If a set is put directly on X in a step of the machine, then the depth of X after this step is at most 3, and X is renewed at once.

So it remains to count the renewals after which a new set is put on X while X stays. This happens after step t exactly if the depth of X is d(t) + 1. Let t be such a step, a = v(t) and t' = t + 2^a. Then 2^{a+1} divides t'. If X still exists after step t', its depth is at most 4·2^a + 1 + 2^a ≤ 8·2^a ≤ d(t'), so it is renewed. For t < u < t' we have v(u) < a, so d(u) + 1 ≤ 2·2^a + 1, but the depth of X is larger than 4·2^a + 1 − 2^a = 3·2^a + 1. So there is no other such renewal between t and t'. Hence X gets at most one link in this way. The number of pops that lead to X is at most the number of links. A set fires only as a top set. Each push or pop takes at most 3 steps. While X is a top set, the stack of X is used again after a constant number of steps: this holds in the steps of the machine by their description, and in the beginning and in the renewals because L and R, and U and U', are used at the same time. So the number of steps in which X fires is bounded, too. ∎

## Proof of Theorem 1

**The ideal run.** Suppose that every pop leads to exactly the set that is stored below. Then the sequence of all pushes and pops, with their symbols, is determined by the machine, its input and the clock. For each push let the set A_l, l = 1, ..., m, be the k neurons of the prescribed part with the most edges from the new stimulus. Since these edges are new, the sets A_1, ..., A_m are independent, each is uniformly random among the k-sets of its part, and they are independent of all edges inside and between the areas. By Lemma 1 and ln T ≤ 2 ln n we have m ≤ 4C_0T ln n for large n, so M := mk²/n'² is as small as we like if c is small.

We show that whp the ideal run is what really happens.

**Notation.** Let λ = √(2 ln(n/k)), s = √(p(1 − p)k) and β = bλs/(pk), so b = (√2 − 1)β/β\* is at least a large constant, and β ≤ C(ln n)^{−2}. Let e(O, j) be the number of edges from a set O to j. In the ideal run the edges from a neuron i of an area to a neuron j can be strengthened for two reasons: i and j are in the same set A_l (inner edges), or i ∈ A_l and j ∈ A_{l'}, where A_l is linked to A_{l'} (link edges). By Lemma 1 each pair of sets strengthens an edge at most R times, with an absolute constant R.

**Bounds.** Whp the following holds for all sets A = A_l of the ideal run and all neurons j, where j is in the area of A or in the next area.

1. |e(A, j) − pk| ≤ C_1λs, where C_1 depends on c_0 only. This is Chernoff's bound.
2. For all i ≠ j the number c_{ij} of sets A_{l'} that contain i and j, and the number c'_{ij} of linked pairs (A_l, A_{l'}) with i ∈ A_l and j ∈ A_{l'}, are at most C ln n/ln ln n.
3. The sum Q of c_{ij} over the edges from A to j, without the set A itself, and the sum Q' of c'_{ij} over the edges from A to j, without the pair of A itself, are at most CpkM + o(pk).

For c_{ij} and Q this is proved in [3] (proof of Theorem 4), with n' in place of n. For the links we divide the linked pairs into at most C_0 classes such that in each class every set is the target of at most one pair. Every set is the source of at most one pair, and i and j are in two different areas. So in one class c'_{ij} is a sum of independent bits with probability (k/n')², and its mean is at most M. This gives bound 2. For Q' fix j and one class, and let J be the set of the pairs in it whose target contains j. Whp |J| ≤ 2mk/n' + C ln n. The sources of these pairs are in the area before the one of j, so given J they are still independent uniform sets. So the sum of |A_l ∩ A| over the pairs in J, without A itself, has a mean of at most |J|k²/n' ≤ 2kM + o(k), and by Chernoff's bound it is whp at most 4kM + o(k). The edges are independent of the sets, so by Bernstein's inequality Q' ≤ CpkM + o(pk).

**Old boosts are small.** By bound 2 and β ≤ C(ln n)^{−2} the weight of an edge is at most 1 + 2βR(c_{ij} + c'_{ij}). So by bound 3, for every j ∉ A the edges from A to j have, without the effect of the set A and its own link, a sum of weights between e(A, j) and e(A, j) + βpk/8, if c is small and n is large. For j ∈ A only the lower bound is used.

**Induction.** Suppose that up to some step the real run is the ideal run. We look at the next step.

- *First step of a push.* The new set in H_{i−1} gets input from the new stimulus only, since H_{i−1} was silent. So it is A_l. In H_i the set X gets input from itself only. Its inner edges were strengthened at least once, when X was made. So its neurons have an input of at least (1 + β)(pk − C_1λs), and all others at most pk + C_1λs + βpk/8. Since βpk = bλs with a large b, X fires again.
- *Second step of a push.* A neuron j of A_l has the input (1 + β)X_j + e(A_l, j) or more, where X_j is the number of its edges from the stimulus, and a neuron outside at most X_{j'} + e(A_l, j') + βpk/8, with X_{j'} ≤ X_j and X_j ≥ pk. So A_l fires again. In H_i the set X has the advantage βpk − O(λs) from its inner edges. The edges from A_l give pk ± C_1λs to every neuron. The old boosts of the edges from X and from A_l give at most βpk/4 more to the neurons outside of X. So X fires again, and the edges from A_l to X are strengthened. The inner edges of A_l are strengthened too. At the end of the push A_l fires once more, by its inner edges.
- *Pop.* The edges from Y to the set X below were strengthened at least once. So the neurons of X have an input of at least (1 + β)(pk − C_1λs), and all others at most pk + C_1λs + βpk/8. So X fires, and the program reads its part.
- *Waiting.* The top set of a stack that is not used fires on by its inner edges, as in the first step of a push. This happens in at most C_0 steps for each set, by Lemma 1.

So the real run is the ideal run, and the program reads the right symbols. Each push and pop takes a constant number of steps, so there are O(T ln T) steps. ∎

## Control inside the network

In Theorem 1 the program has a clock and counters, and it knows T. Now we replace it by a fixed finite automaton, as interneurons can form it, and keep all counters in the network.

**Model.** The areas, the parts, the plasticity and the assumptions are as above. The control is a finite automaton which depends on the Turing machine only, not on n, k, p, β, T or the input. In each step it sees for each area which part, if any, contains the majority of the firing neurons, and it inhibits parts of areas and enables or disables the connections between two areas or inside an area. It can be built from a constant number of threshold units with a constant delay, where the thresholds that detect a majority depend on k. In [2] interneurons inhibit and disinhibit areas; that they also act on connections is an additional assumption here.

The stimuli from outside do not depend on the computation. Time is divided into slots of a constant length. In each slot one new stimulus fires, always in the same two steps of the slot, with new random edges to all areas, and an area that does not need it does not get it, since the connection is disabled. In the beginning the symbols of the input w are shown to the automaton, one in each slot, the last symbol first, and then an end mark. We assume |w| ≤ T.

**Theorem 2.** *For every one-tape Turing machine there are a constant number of areas, a constant g, a finite automaton and a constant c > 0 such that the following holds for all T with 2 ≤ T ≤ cn²/(k² ln n). For every input w with |w| ≤ T on which the machine stops within T steps, the network with this automaton as its control simulates the run in O(T ln T) steps, whp.*

**The stacks.** There are eight stacks: L, R, U, U' as before, C and C' for the number t of the step, and D and D' for the length of a renewal. The lowest cell of a stack carries a mark in its symbol. So the automaton knows when a stack becomes empty, and it keeps in its state which stacks are empty, and the symbol and the area of each top cell. The operations are done one after the other, one in each slot. If a symbol is popped from L or R while the stack is empty, nothing fires and the automaton takes a blank. So there are no blank cells in the beginning. While the input is shown, its symbols are pushed on R.

**Step t.** C holds the binary number t − 1 with the lowest bit on top.

1. *Step of the machine*, as in Theorem 1.
2. *Counting.* All cells of C are moved to C', and on the way 1 is added, with the carry in the state of the automaton. For each bit 1 that becomes 0 a cell 0 is pushed on D. These are v(t) cells. If a carry is left when C is empty, a cell 1 is pushed on C'. Two more cells 0 are pushed on D. Then all cells are moved back to C. So C holds t, and D holds the number 0 with v(t) + 2 bits.
3. *Renewal.* In each round one cell of L is moved to U and one cell of R to U', and 1 is added to D: the cells 1 on top of D are popped, and for each of them a cell is pushed on D'; the next cell 0 is replaced by 1; then the cells of D' are popped, and for each a cell 0 is pushed on D. If there is no cell 0, then D is empty, D' is emptied, and the rounds end. This happens in round 2^{v(t)+2} = d(t). Then the cells of U and U' are moved back to L and R, one of each in a round, until U and U' are empty. These are also rounds of the renewal.
4. *Sweep.* In each round of 3 one more operation pair is done for the counter C: its cells are moved one by one to C', and when C is empty, one by one back, and so on. After the renewal the cells of C' are moved back to C.

**Lemma 2.** *Over the whole run at most C_0'T ln T sets are made, with an absolute constant C_0'. Every set gets links from at most C_0' different sets, takes part in at most C_0' pushes and pops, and fires in at most C_0' ln n steps.*

Proof. *Number.* In step t there are O(1) operations in 1, O(ln T) in 2, and O(d(t)) in the moves of 3 and 4 between L, U, R, U', C and C'. The number D goes from 0 to its overflow in d(t) rounds, and the j-th lowest bit changes in at most d(t)/2^{j−1} + 1 of them, so D needs O(d(t)) operations. At the end of 4 there are O(ln T) operations. The sum over t is O(T ln T), since Σ_t d(t) ≤ 4T(log_2 T + 1). Every operation makes at most one set.

*Links.* For L and R think of infinitely many blank cells below the real ones. Then the count in the proof of Lemma 1 holds without change, where a blank cell below becomes a real set when it is moved. While the input is loaded, every set gets at most one link. A set in U, U' or D' gets at most one link, since these stacks are filled and then emptied. The same holds for C', which is filled until C is empty and then emptied; at the end of 4 it is emptied from any state. A set X in C gets one link after it is made. The set on it is popped only when C is swept or counted, and then X is popped next, unless the renewal ends just then. In this case X gets one more link, and then the counting in the next step pops all of C. A set X in D that holds bit j is made when bit j is written, and it is popped when the bits 1, ..., j − 1 are all 1 and the next addition comes, or when the renewal ends. Bit j is written again after at most 2^{j−1} rounds, and bit j − 1 is written once in 2^{j−2} rounds. So X gets at most a constant number of links. The number of pops that lead to a set is at most the number of its links.

*Firing.* It is enough to bound the time in which one stack is not used while it is not empty. For L, R, U and U' this is at most the time of part 2, of the end of part 4, or of one round. Each of these has O(ln T) operations. Each move of the sweep pops a cell from one of C and C' and pushes it on the other one, so both are used in every round of the renewal. Outside of the rounds they wait only during part 1, during part 2 or at the end of part 4, which have O(ln T) operations. D is used in every round until it overflows and is empty after that, and in part 2 it waits for O(ln T) operations at most, and D' is used only within a round. So each time a set becomes a top set, it waits for O(ln T) = O(ln n) steps, and this happens a constant number of times. ∎

**Proof of Theorem 2.** The ideal run is defined as before. The sets A_1, ..., A_m are again independent, uniformly random in their parts, and independent of the edges, and m ≤ 2C_0'T ln n, so M = mk²/n'² is as small as we like. Lemma 2 takes the place of Lemma 1. The number of links is bounded by a constant again. What changes is the number R of times that one set or one link strengthens an edge.

A link strengthens an edge only in the pushes and pops between its two sets, so at most a constant number R_0 of times. Let r_l be the number of steps in which A_l fires, so its inner edges are strengthened at most r_l times. By Lemma 2 r_l ≤ C ln n. In each step at most nine sets fire, one for each stack and the new set of a push, so Σ_l r_l ≤ C T ln n. Let q_{ij} be the sum of r_l over the sets A_l that contain i and j. By bound 2 q_{ij} ≤ C(ln n)²/ln ln n, so β(q_{ij} + R_0c'_{ij}) is at most C/ln ln n, and the weight of an edge is at most 1 + 2β(q_{ij} + R_0c'_{ij}).

It remains to bound the sum Q_r of q_{ij} over the edges from A to j, where j is a fixed neuron outside of A. The numbers r_l are given by the ideal run and do not depend on the sets. The sum of r_l|A_l ∩ A| over the l with j ∈ A_l is a sum of independent terms. The mean of this sum is at most

 Σ_l r_l(k/n')(k²/n') ≤ C(T ln n)k³/n'², which is Cg²·c·k for T ≤ cn²/(k² ln n).

By Chernoff's bound |A_l ∩ A| ≤ 2k²/n' + C ln n whp for all l, so each term is at most C ln n(k²/n' + ln n), and by Bernstein's inequality the sum is whp at most twice its mean plus C(ln n)²(k²/n' + ln n). This is C'ck + o(k), since k ≥ (ln n)^5 and k/n' ≤ gn^{−c_0} up to a constant. The edges are independent of the sets, and q_{ij} ≤ C(ln n)², so Bernstein's inequality gives Q_r ≤ C'cpk + o(pk) + C(ln n)³ whp. This is C'cpk + o(pk), since pk ≥ (ln n)^5. So the old boosts are small as before, if c is small, and the induction in the proof of Theorem 1 holds word for word, with O(ln n) steps of waiting.

By the induction the automaton sees the right symbols, so it does the operations of the ideal run. It needs no number that grows with T. Each slot has a constant length, so there are O(T ln T) steps. ∎

## Simulations

The schedule of Theorem 2 is executed symbolically, without neurons, for T = 10², 10³, 10⁴ and 10⁵ and five patterns of head moves. In all runs the automaton reads the right symbols and every renewal has 4·2^{v(t)} cells. A set gets at most 2 links, it is a top set for at most 9 log₂ T operations, and there are at most 43·T log₂ T operations, where log₂ T is rounded up.

The other simulations are about Theorem 1.

The first simulation shows the effect of the links alone. It has one stack with three areas of n = 10⁴ neurons, k = 100, p = 1/2, without parts and without edges inside the areas, one run for each row. The machine pushes and pops at random. A pop makes the k neurons with the largest input fire, and errors are carried on. The run stops when a set shares less than half of its neurons with the stored one. The renewal in this simulation is a weaker one, with v(t) + 1 cells.

| b | Renewal | Links until the first loss | in units of (n/k)² | Most links to one set |
|---|---|---|---|---|
| 3 | no | 1647 | 0.16 | 52 |
| 3 | yes | 3511 | 0.35 | 7 |
| 5 | no | 1647 | 0.16 | 52 |
| 5 | yes | 3695 | 0.36 | 7 |

At this size the renewal costs more operations than it saves: the loss comes at operation 1400 and 1472 with it, and at operation 3329 without it. For the rule 4·2^{v(t)} the largest number of links that a set gets in renewals is 2. This is checked over all sequences of up to 4096 operations by dynamic programming.

The second simulation has the full dynamics of a push, with the edges inside the areas, for one stack without parts and without renewal, with p = 1/2 and b = 3. N cells are pushed, then all are popped. The table shows three runs for each row:

| n | k | 1 + β | Cells | n/(2k) | Pops with less than half of the right set | Smallest overlap |
|---|---|---|---|---|---|---|
| 6000 | 60 | 2.18 | 15 | 50 | 0, 7, 12 of 14 | 0 |
| 6000 | 60 | 2.18 | 30 | 50 | 3, 17, 21 of 29 | 0 |
| 20000 | 200 | 1.64 | 30 | 50 | 0, 0, 0 of 29 | 0.98 |
| 20000 | 400 | 1.42 | 30 | 25 | 0, 0, 0 of 29 | 0.99 |
| 20000 | 400 | 1.42 | 60 | 25 | 0, 0, 0 of 59 | 0.97 |

For small k the factor 1 + β is large, and new sets drift to neurons that are in many old sets.

The third simulation has the stacks L and U with the full dynamics, two symbols in two parts, and the renewal of 4·2^{v(t)} cells, for n = 10⁴, k = 250, p = 1/2, b = 3 and 1 + β = 1.52. The operations on L are random pushes and pops, two runs for each row:

| Weights | T | Cells made | Symbols read wrongly |
|---|---|---|---|
| as in the model | 2 | 35 | 7, 12 of 35 |
| as in the model | 4 | 86 | 23, 26 of 86 |
| each edge strengthened at most once | 2 | 35 | 0, 0 of 35 |
| each edge strengthened at most once | 4 | 85 | 0, 0 of 85 |

In these runs a set fires in up to 9 steps, so its inner edges get weights up to (1 + β)⁹ ≈ 43. In Theorem 1 this factor goes to 1, since β ≤ C(ln n)^{−2}. If each edge is strengthened at most once, all symbols are read correctly. So at these sizes the errors come from the growth of the weights and not from the program or the timetable.

The assumption pk ≥ (ln n)^5 is not satisfied at any of these sizes, and the simulations do not show the order of Theorem 1.

Run: `python sim/automaton.py`, `python sim/stack.py`, `python sim/inner_edges.py`, `python sim/renewal.py` and `python sim/links.py`

## Scope

- In Theorem 1 the control is outside of the network, with a clock and a constant number of counters. In Theorem 2 it is a finite automaton. The stimuli for new cells come from outside in both.
- The time of the machine is bounded, since the weights never fade. A machine with small space and a longer running time is not covered.
- An area has parts that can be inhibited separately but share one selection of the k neurons with the largest input.
- Every new cell uses a new stimulus from outside, and in Theorem 2 one is shown in every slot. In total these are O(kT ln T) stimulus neurons, which are not counted among the n neurons of the areas. They carry no information about the tape, since their edges are random and each stimulus is used once.

## References

[1] C. H. Papadimitriou, S. S. Vempala. Random projection in the brain and computation with assemblies of neurons. ITCS 2019, LIPIcs 124, article 57. doi:10.4230/LIPIcs.ITCS.2019.57

[2] M. Dabagia, C. H. Papadimitriou, S. S. Vempala. Computation with sequences of assemblies in a model of the brain. arXiv:2306.03812

[3] The capacity of a brain area for assemblies of neurons. [spiking-assembly-capacity](../spiking-assembly-capacity/)

[4] C. H. Papadimitriou, S. S. Vempala, D. Mitropolsky, M. Collins, W. Maass. Brain computation by assemblies of neurons. PNAS 117 (2020), 14464-14472. doi:10.1073/pnas.2001893117

[5] More memory for assemblies of neurons, with weights that fade. [spiking-assembly-fading](../spiking-assembly-fading/)
