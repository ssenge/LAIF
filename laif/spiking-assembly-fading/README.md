# More memory for assemblies of neurons, with weights that fade

24 December 2026

In the assembly model of [1] a brain area has n neurons, in each step the k neurons with the largest input fire, and connections between neurons that fire one after the other become stronger. Weights that are not used fade back to 1. It is shown in [1] (Theorem 7) that a constant number of areas can simulate computations with space O(√n), and in [2] computations on O(n/k) bits of memory are stated. It is asked in [1] (Section 6, question 6) for simulations with more space than √n.

Here a constant number of areas simulates every Turing machine with space up to order (n/k)², for every polynomial running time. New random stimuli from outside are used to write, and the rate of the fading is adapted to the space.

| Simulation of a Turing machine by O(1) areas of n neurons | Previous best bound | Here |
|---|---|---|
| Space | O(n/k) bits [2], O(√n) [1] | cn²/k² cells, for time up to n^C with any constant C (Theorem 1) |

The result complements the one of [3]: there the weights never fade, the machine may run for a time of order n²/(k² ln n) only, and each of its steps costs O(ln n) steps of the network on average; here the weights fade, the machine may run for any polynomial time, and each of its steps costs a full sweep over the tape.

As in [1], a program outside of the network does the control.

## Model

**Areas.** There is a constant number of areas with n neurons each. Every edge from one area to another one that we use is present with probability p, independently. All weights are 1 at the start. Each area, except for the start areas below, is divided into g parts of n' = ⌊n/g⌋ neurons, where g is a constant. In each step the k neurons with the largest input among the neurons of an area that are not inhibited fire. The input of a neuron is the sum of the weights of its edges from the neurons that fired in the step before, over the enabled connections. A disabled connection carries no input, and its weights only fade. Ties are broken by a random order that is drawn anew in every step.

**Plasticity and fading.** In every step first every weight w becomes max{w/(1 + β_0), 1}. Then, if i fires at time t, j fires at time t + 1 and the connection is enabled, the weight of the edge from i to j is multiplied by 1 + β. This is the rule of [1] (Section 5.1). Here 0 < β_0 < β, and β_0 may be chosen.

**Program.** As in [1], a program outside of the network can, in every step, inhibit parts of areas, enable or disable connections, and read which part of an area contains the majority of the firing neurons. It has a finite number of states and a constant number of counters with O(ln n) bits. It can read the input.

**Outside input.** A stimulus consists of k neurons with new random edges to an area, with probability p each. The program can show three *start stimuli* z_0, z_1, z_2 whenever it wants. It can also show *new stimuli*. A new stimulus is shown in three consecutive steps and never again. So the stimuli cannot be used as a memory.

**Assumptions.** 0 < c_0 < 1, C > 0, 0 < p ≤ 1/2, k ≤ n^{1−c_0}, pk ≥ (ln n)^5, and B_0β\* ≤ β ≤ Bβ\* with β\* = (√2 − 1)√(2(1 − p) ln(n/k)/(pk)), where B_0 is a large constant that depends on c_0, C and g, and B ≥ B_0 is a constant. "Whp" means with probability 1 − o(1) as n → ∞.

**Theorem 1.** *For every one-tape Turing machine and every C > 0 there are a constant number of areas, a constant g and a constant c > 0 such that the following holds for all s ≤ cn²/k² and T ≤ n^C. For a suitable β_0 and every input on which the machine uses at most s cells and stops within T steps, the network with its program simulates the run in O(T(s + 1)) steps, whp: it reads the right symbols in every step of the machine and reaches the right final state.*

The number of areas is 18. For k = polylog(n) the space is n² up to logarithms.

Status: Proof.paper, with a simulation of the weights. Not formalized in Lean.

## Idea

The tape is a chain of sets of k neurons, one for each cell, where each set makes the next one fire. For every step of the machine the old chain is read once from the beginning to the end, and at the same time a new chain with the changed symbols is written. So every link is needed only for the time of one sweep, and it may fade after that. At every time only the links of the last few sweeps are present. These are O(s) links between random sets, and there is room for about (n/k)² of them.

New sets are used in every sweep. So an edge that belongs to two links gets its strengthenings from both only for a short time, and the weights between the sets stay bounded by a factor that goes to 1.

## The construction

**Tape.** We add a constant number of blank cells, such that s is at least a large constant, and a mark on the cell under the head. So a cell has one of g values, a symbol with or without mark. In the following the symbol of a cell means this value. The head may be at any place. S = s + 10 is the length of a sweep. We choose β_0 with (1 + β_0)^S = 1 + β. So a weight 1 + β fades to 1 in S steps. We say that a weight (1 + β)^u has u *units*: each strengthening adds one unit, and each step takes away 1/S, but not below 0.

**Areas.** There are three groups of areas, G_0, G_1, G_2. Each group has a start area Z and five areas H_0, ..., H_4. There are connections from Z to H_1 and from H_i to H_{i+1}, indices modulo 5. The start stimulus z_g has edges to the start area of G_g, and it is only used there. The start area has no parts, and it is not inhibited when the set Z_g has to fire. The set that fires when z_g is shown for the first time is called Z_g.

**Chain.** Sweep w uses the group with index w modulo 3. Its chain is Z_g = A_0, A_1, ..., A_s, where A_i is a set of k neurons in the area H_i, i modulo 5, in the part of the symbol of cell i.

**Writing.** Let a be the first time of the sweep. The new stimulus for A_i is shown at the times a + i, a + i + 1, a + i + 2, and in the area of A_i only the part of its symbol is not inhibited at the times a + i + 1, a + i + 2, a + i + 3. So A_i fires at these three times. In the same way z_g is shown at the times a, a + 1, a + 2. The connection to the area of A_i from the area of A_{i−1} is enabled for the steps from a + i + 1 to a + i + 2 and from a + i + 2 to a + i + 3, and disabled in the step from a + i to a + i + 1. So the first set of the stimulus is chosen by the stimulus alone, and the link from A_{i−1} to A_i gets two units.

**Reading.** Let a' be the first time of the next sweep. The program shows z_g at the time a' − 5 once. So Z_g fires at the time a' − 4. The set A_i fires at the time a' − 4 + i: at this time the area of A_i is not inhibited, with all of its parts, and the connection from the area of A_{i−1} is enabled for this step. The program reads the part. All areas are inhibited when they are not mentioned.

**One step of the machine.** When cell i of the new chain gets its stimulus at the time a' + i, the cells up to i + 3 of the old chain are read. So the program knows whether the head is at cell i − 1, i or i + 1, and with a constant number of stored symbols it knows the new symbol and the mark of cell i. If the machine stops, the program stops. The first chain is written from the input in the same way.

**Lemma 1.** *Every link gets two units when it is written and one unit when it is read. When a link is read, it has at least 1 − 20/S units from its writing. When the first link of a chain, from Z_g to A_1, is written or read, the earlier links of Z_g have at most 20/S units left in total. Every new stimulus and every set A_i belongs to one sweep only. In every step each area contains at most one set that is prescribed to fire.*

Proof. The first statement is the timetable. A link is written at the times up to a + i + 3 and read at the time a' − 4 + i with a' = a + S. In between it loses at least (S − 10)/S and at most (S + 10)/S units. So after the reading it has at most 2 + 10/S units left, and it is not used again. A group is used again 3S steps after the beginning of its last sweep, and the first link was read at most S steps after this beginning. So 2S steps later it has at most 10/S units left. The edges of earlier first links have 0 units, also if they belong to several of these links: between the times just before the first strengthening in two consecutive uses of the group there are 3S steps, which take away 3 units, and at most 3 units are added. So an edge that had 0 units at the first of these times has 0 units at the second one. The last statement: A_i and A_{i+5} are in the same area, and their firing times, a + i + 1 to a + i + 3 and five steps later, are disjoint. The writing of a chain ends at the time a + s + 3 < a' − 4, before its reading begins, and its reading ends before a' + S, which is before the group is used again at the time a + 3S. ∎

## Proof of Theorem 1

**The ideal run.** Suppose that every reading gives the right symbols. Then the symbols of all chains are determined by the machine and its input. Let A_i be the k neurons with the most edges from its new stimulus among the neurons of the prescribed part, and Z_g the k neurons with the most edges from z_g. All of these sets are independent and uniformly random k-sets of their parts, and they are independent of all edges between the areas. We show that whp the ideal run is what really happens.

**Notation.** λ = √(2 ln(n/k)), s_0 = √(p(1 − p)k), β = bλs_0/(pk). So b is at least a large constant, and β ≤ C'(ln n)^{−2}. e(O, j) is the number of edges from O to j. M = sk²/n'², which is as small as we like if c is small. There are at most n^{C+3} sets. Each set A_i fires at a constant number of times, and the three sets Z_g fire at most 4(T + 1) times in total. So for large n there are at most n^{C+5} choices of a set A, a time t at which A fires, and a neuron j. We take all constants so large that each of the following events fails with probability at most n^{−C−10} for one choice. C_1, C_2, ... are constants that depend on c_0, C and g, but not on b and c.

**Bound 1.** |e(A, j) − pk| ≤ C_1λs_0 for all sets A of the ideal run and all neurons j of the next area. This is Chernoff's bound, since A is independent of the edges. In the same way every set A_i and Z_g consists of neurons with at least pk edges from its stimulus, since whp more than k neurons of each part have so many.

**Bound 2.** Fix a set A of the ideal run in an area H, a time t at which A fires, and a neuron j of the next area H'. For i ∈ A let W_i be the number of units that the edge from i to j has at time t from all links of the ideal run except the links that start in A, if the edge exists. Then W_i ≤ C_2 ln n for all i, and the sum of W_i over the i ∈ A with an edge to j is at most C_2Mpk + o(pk).

Proof. First let H be one of the areas H_0, ..., H_4. For u ≥ 0 let N_i(u) be the number of links that do not start in A, whose source contains i and whose target contains j, and which were strengthened at least once in the last u steps before t. Each link gives at most 3 units. If W_i > 0, let u be the time since W_i was last 0. In this time at most 3N_i(u) units came in, and at least (u − 1)/S units faded. So

 W_i ≤ 3N_i(u) and 3N_i(u) ≥ (u − 1)/S. (1)

Let u_h = 2^hS for h ≥ 2. If u_{h−1} < u ≤ u_h for some h ≥ 3, then N_i(u_h) ≥ N_i(u) ≥ 2^{h−1}/4. So in all cases

 W_i ≤ 3N_i(u_2) + Σ_{h ≥ 3} 3N_i(u_h)·1[N_i(u_h) ≥ 2^{h−1}/4]. (2)

Let J be the set of these links for u = u_h, for all i ∈ H together, so the links from H to H' whose target contains j. In u steps the links of at most u/S + 4 chains are strengthened, with s links each, so |J| is a sum of independent bits with mean at most (2^h + 4)sk/n'. Whp |J| ≤ 2(2^h + 4)sk/n' + C_3 ln n. Given J, the sources of these links are independent uniform k-sets, since they are in the area H and not in H'. So N_i(u_h) is a sum of |J| independent bits with mean at most ν_h = |J|k/n' ≤ 2(2^h + 4)M + o(1/ln n). If M is small, then P(N_i(u_h) ≥ x) ≤ (eν_h/x)^x for x ≥ 2^{h−1}/4, which is at most (C_4M + o(1))^{2^{h−1}/4}. So whp the terms with 2^h ≥ C_5 ln n are 0. Then u ≤ C_5S ln n, and (1) gives W_i ≤ 3N_i(C_5S ln n) ≤ C_2 ln n whp. The expected value of the right side of (2) is at most C_6M + o(1).

For different i the numbers N_i(u_h) are negatively associated, since each source is a uniform k-set and the sources are independent. We replace N_i(u_h) by min{N_i(u_h), C_2 ln n}, which whp changes nothing. The terms in (2) are nondecreasing functions of these numbers, so for each h the terms for i ∈ A are negatively associated, too. Here A is independent of the sources, because its own links are left out. The edges from A to j are independent of all sets. So by Bernstein's inequality, for each of the O(ln ln n) values of h, the sum over the i ∈ A with an edge to j is at most twice its mean plus C_7(ln n)², and the sum of all means is at most (C_6M + o(1))pk. Since pk ≥ (ln n)^5, this gives the bound.

If H is a start area, then A = Z_g for all chains, and all links from the neurons in H start in A. So W_i = 0. ∎

**Old boosts are small.** By Bound 2 and β ≤ C'(ln n)^{−2}, the weight of an edge from i to j is at most 1 + 2β(W_i + u), where u ≤ 4 is the number of units from the links that start in A. (For A = Z_g these are the last links to a set A_1, see Lemma 1.) So the edges from A to a neuron j have, without the units of the links that start in A, a sum of weights between e(A, j) and e(A, j) + βpk/16, if c is small and n is large.

**Induction.** Suppose that the real run is the ideal run up to some step. The weights are then those of the ideal run. We look at the next step.

- *Start sets.* When z_g is shown for the first time, Z_g fires by definition. The edges from z_g to Z_g get three units in a writing and one in a reading, and they lose three units in the 3S steps between two writings. So after the first step they always have more than 0 units. They grow in the course of time, which does no harm, since z_g has no other task than to make Z_g fire. All other edges of z_g have weight 1. A neuron of Z_g has at least as many edges from z_g as any other one, so Z_g fires whenever z_g is shown.
- *First step of a new stimulus.* The area gets input from the new stimulus only. So A_i fires.
- *Second and third step of a new stimulus.* Let X_j be the number of edges from the stimulus to j. In A_i the edges from the stimulus have at least 1 − 1/S units. A neuron j ∈ A_i has an input of at least (1 + β(1 − 2/S))X_j + pk − C_1λs_0 with X_j ≥ pk. The edges from A_{i−1} give a neuron outside of A_i at most pk + C_1λs_0 + βpk/16, and if i = 1 at most (21/S)βpk more, by the last links of Z_g and Lemma 1. So with X_{j'} ≤ X_j for j' outside of A_i the difference is at least βpk(1 − 23/S − 1/16) − 2C_1λs_0 > 0, since βpk = bλs_0 and b is large. So A_i fires again.
- *Reading.* A_{i−1} fires, and its link to A_i has at least 1 − 20/S units. A neuron of A_i has an input of at least pk − C_1λs_0 + β(1 − 21/S)(pk − C_1λs_0), and any other one at most pk + C_1λs_0 + βpk/16, or (21/S)βpk more if i = 1. So exactly the neurons of A_i fire, and the program reads the part of A_i.

So the real run is the ideal run for all of the at most T + 1 sweeps. Each sweep has S = s + 10 steps. ∎

## Simulation of the weights

The simulation follows the units on the edges between two consecutive areas of a group, with the timetable above, for links between random sets. The selection of the k neurons with the largest input is not simulated. The noise is the sum of Bound 2 divided by pk, for p = 1/2; it is the largest value over 20 random sets and all neurons j, measured after every fifth sweep of the group. A link that is just read has the value 1. The two numbers are for the first and the second half of the run:

| M | n' | k | Sweeps of the group | Most units on an edge | Largest noise |
|---|---|---|---|---|---|
| 0.01 | 1000 | 10 | 100 | 4.6, 4.7 | 0.85, 0.87 |
| 0.1 | 1000 | 10 | 100 | 7.9, 7.7 | 1.52, 1.73 |
| 0.1 | 3000 | 100 | 100 | 7.8, 10.3 | 0.57, 0.62 |
| 0.1 | 6000 | 200 | 60 | 10.2, 8.0 | 0.55, 0.51 |
| 0.02 | 6000 | 200 | 60 | 7.8, 7.8 | 0.35, 0.37 |
| 0.02 | 12000 | 400 | 40 | 7.8, 5.1 | 0.30, 0.31 |

The noise does not grow with the time, and it is smaller for larger k. The proof uses a noise of at most 1/32, which is not reached at these sizes, so the simulation does not show the order of Theorem 1.

Run: `python sim/units.py`

## Scope

- The control is outside of the network, as in [1]. It has a finite number of states and a constant number of counters.
- Every new cell of a chain uses a new stimulus from outside, O(Ts) stimuli in total. Their neurons are not counted among the n neurons of the areas. Each one is used in three consecutive steps only.
- The time is polynomial in n. An unbounded number of steps is not covered, since each step has a small probability of an error.
- β_0 depends on s. It is about β/s.
- An area has parts that can be inhibited separately but share one selection of the k neurons with the largest input.

## References

[1] C. H. Papadimitriou, S. S. Vempala. Random projection in the brain and computation with assemblies of neurons. ITCS 2019, LIPIcs 124, article 57. doi:10.4230/LIPIcs.ITCS.2019.57

[2] C. H. Papadimitriou, S. S. Vempala, D. Mitropolsky, M. Collins, W. Maass. Brain computation by assemblies of neurons. PNAS 117 (2020), 14464-14472. doi:10.1073/pnas.2001893117

[3] Long computations with assemblies of neurons. [spiking-assembly-tape](../spiking-assembly-tape/)
