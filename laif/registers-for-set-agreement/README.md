# Two, three and four registers for set agreement: how many processes are too many

Posted 22 Dec 2026, three and four registers added 23 Dec 2026. Status: Claim, with complete written proofs: Theorem 1 below, Theorem 2 in [anonymous-processes.md](anonymous-processes.md), Theorem 3 in [many-processes.md](many-processes.md), Theorems 4 and 5 in [three-registers.md](three-registers.md), Theorem 6 in [four-registers.md](four-registers.md), Theorem 7 in [four-registers-identifiers.md](four-registers-identifiers.md), Theorem 8 in [five-processes.md](five-processes.md). Theorem 1 is also proved in Lean for protocols on the snapshot object, see [Lean](#lean).

## Result

In k-set agreement, n processes start with one input each. Every output must be the input of some process, and at most k different values may be output. The processes are asynchronous and communicate through shared multi-writer registers of unbounded size. A protocol is obstruction-free if, from every reachable configuration, every undecided process that runs alone eventually outputs a value.

**Theorem 1.** Let k ≥ 1 and n ≥ k + 1 + ⌈k/2⌉, and let the input set have at least n values. Every deterministic obstruction-free protocol for k-set agreement among n processes uses at least 3 registers.

**Theorem 2.** Let k ≥ 1 and n ≥ k + 1 + ⌈k/3⌉, and let the input set have at least 5 · (4^26 + n) values, possibly infinitely many. Every deterministic anonymous obstruction-free protocol for k-set agreement among n processes uses at least 3 registers. Anonymous means that the processes have no identifiers and run the same code.

**Theorem 3.** Let k ≥ 1 and 3n ≥ 4k + 333, and let the input set have at least n values. Every deterministic obstruction-free protocol for k-set agreement among n processes uses at least 3 registers.

Theorem 3 is stronger than Theorem 1 for k = 663 and for all k ≥ 665. The processes may have identifiers in both.

For 1 ≤ k < n, the general lower bound of [1, Corollary 33] is ⌊(n − 1)/k⌋ + 1 registers. It gives at least 3 registers exactly when n ≥ 2k + 1.

| k | [1]: n at least | Theorem 1: n at least | Theorem 2 (anonymous): n at least | k + 2 |
|---|---|---|---|---|
| 2 | 5 | 4 | 4 | 4 |
| 3 | 7 | 6 | 5 | 5 |
| 4 | 9 | 7 | 7 | 6 |
| 6 | 13 | 10 | 9 | 8 |
| 12 | 25 | 19 | 17 | 14 |

Protocols with n − k + 1 registers are known, and they are anonymous [2]. So 2 registers are enough for n = k + 1, and 3 registers are enough for n = k + 2. Hence the exact number is 3 for n = 4, k = 2 with at least 4 input values, and for anonymous processes also for n = 5, k = 3, where 9 input values are enough:

**Theorem 8.** Let the input set have at least 9 values. Every deterministic anonymous obstruction-free protocol for 3-set agreement among 5 processes uses at least 3 registers.

The main step of its proof also holds for processes with identifiers: in every deterministic obstruction-free protocol with 2 registers whose outputs are always inputs, 5 processes with different inputs, which all write to the same register first when each runs alone from the start, can output 4 different values. The proof is in [five-processes.md](five-processes.md), and [sim/winners.py](sim/winners.py) confirms its counting step by listing all 2^20 cases.

In [1, Section 6] it is conjectured that n − k + 1 is the right number for all n and k, which would put the threshold for 3 registers at n = k + 2.

### Three registers

**Theorem 4.** Let k ≥ 1, let n ≥ 5k/2 + 1 for even k and n ≥ (5k + 3)/2 for odd k, and let the input set have at least 6(n − 1) + 3k + 1 values. Every deterministic anonymous obstruction-free protocol for k-set agreement among n processes uses at least 4 registers.

**Theorem 5.** Let k ≥ 1 and 2n ≥ 5k + 4, and let the input set have at least n values. Every deterministic obstruction-free protocol for k-set agreement among n processes, with or without identifiers, uses at least 4 registers.

The general bound of [1, Corollary 33] gives at least 4 registers exactly when n ≥ 3k + 1. Theorem 4 improves this for every k ≥ 2, and Theorem 5 improves it for every k ≥ 4. The two thresholds differ by at most one, and Theorem 5 needs neither anonymity nor more than n input values.

| k | [1]: n at least | Theorem 4 (anonymous): n at least | Theorem 5: n at least | k + 3 |
|---|---|---|---|---|
| 2 | 7 | 6 |  | 5 |
| 3 | 10 | 9 |  | 6 |
| 4 | 13 | 11 | 12 | 7 |
| 5 | 16 | 14 | 15 | 8 |
| 12 | 37 | 31 | 32 | 15 |
| 20 | 61 | 51 | 52 | 23 |
| 100 | 301 | 251 | 252 | 103 |

An empty cell means that Theorem 5 does not improve the bound of [1]. The last column is the threshold that the conjecture of [1, Section 6] would give. The script [sim/packing.py](sim/packing.py) checks the counting step in the proof of Theorem 5 for all small type counts.

### Four registers

**Theorem 6.** Let k ≥ 1, let n ≥ 7k/2 + 2 for even k and n ≥ (7k + 3)/2 for odd k, and let the input set have at least 17(16⌊k/2⌋ + 300) + 1 values. Every deterministic anonymous obstruction-free protocol for k-set agreement among n processes uses at least 5 registers.

The general bound of [1, Corollary 33] gives at least 5 registers exactly when n ≥ 4k + 1. Theorem 6 improves this for every k ≥ 3.

| k | [1]: n at least | Theorem 6 (anonymous): n at least | k + 4 |
|---|---|---|---|
| 3 | 13 | 12 | 7 |
| 4 | 17 | 16 | 8 |
| 5 | 21 | 19 | 9 |
| 10 | 41 | 37 | 14 |
| 20 | 81 | 72 | 24 |
| 100 | 401 | 352 | 104 |

The last column is the threshold that the conjecture of [1, Section 6] would give.

**Theorem 7.** For every ε > 0 there is a constant C(ε) with the following property. Let k ≥ 1 and n ≥ (7/2 + ε)k + C(ε), and let the input set have at least n values. Every deterministic obstruction-free protocol for k-set agreement among n processes, with or without identifiers, uses at least 5 registers.

For ε < 1/2, Theorem 7 improves the bound n ≥ 4k + 1 of [1, Corollary 33] for all sufficiently large k. The constant C(ε) is very large, and no explicit value is given.

**Corollary (with [1, Section 5]).** The bounds of Theorems 1, 3, 5 and 7 also hold for protocols with nondeterministic solo termination, which include randomized wait-free protocols. This condition means that from every reachable configuration every undecided process has some finite solo execution in which it outputs a value. By [1, Section 5], each such protocol can be turned into a deterministic obstruction-free protocol for the same task with the same number of registers.

**Limits.** Theorems 1 to 3 and 8 exclude 2 registers, Theorems 4 and 5 exclude 3, Theorems 6 and 7 exclude 4, and none of them excludes 5 or more. Theorems 1, 3, 5 and 7 need as many input values as processes. If n is larger than the smallest number of processes allowed by one of these theorems, then that smallest number of input values is enough, since the other processes can stay idle. Smaller input sets are not covered, and Theorems 2, 4, 6 and 8 need larger ones. Processes with identifiers are not covered for n = 5, k = 3.

## Model

The two registers are replaced by a snapshot object with two components R1 and R2, on which a process can update one component or scan both at once. This only makes protocols more powerful, since a read is a scan whose other entry is ignored. As in [1], we may assume that every process alternates scans and updates, starts with a scan and outputs only after a scan. Write p(x) for process p with input x. The components are empty at the start.

A process that runs alone from the start outputs its own input, since it cannot distinguish the execution from one in which all inputs are equal to its own. More generally, if some processes, with the same own inputs, could do and see the same in an execution in which all inputs are in a set S, then their outputs are in S by validity.

**Lemma U.** Let H be a reachable configuration and p, q, t three processes without output. Suppose that in every continuation from H in which only p, q and t move, at most one value is output during that continuation. Then there is a value v such that every output in every such continuation is v. In particular, p, q and t have the same solo output from H.

This is a two-component form of the simulation of [1, Section 4]. A direct proof is in [anonymous-processes.md](anonymous-processes.md#2-univalence). It does not use anonymity.

## Proof of Theorem 1

Suppose a protocol for n processes with two components satisfies validity and obstruction-freedom. We construct an execution with at least ⌊(2n + 1)/3⌋ different outputs. This is at least k + 1 for n ≥ k + 1 + ⌈k/2⌉, so the protocol does not solve k-set agreement.

### Types

Give the n processes pairwise different inputs, and keep these inputs fixed for the whole proof. When a process runs alone from the start with its input, it outputs at its first scan, or its first update goes to R1 or to R2, and in each case it does or does not update the other component later.

- A process is *immediate* if it outputs at its first scan.
- Otherwise its *side* is the component of its first update. It is *crossing* if its solo run also updates the other component, and *one-sided* if not.

In the execution below, all processes first scan the empty memory. A process is *ready on* Rj if its next step is an update to Rj and all it has done so far is a part of its solo run from the empty memory. After its first scan, a process that is not immediate is ready on its side. A crossing process that runs alone until just before its first update to the other component is ready on that component, provided that this component was empty during the run and that the first update of the process has erased whatever was in the component of its side.

### A block: three processes, two outputs

Let z(b) be ready on R1 and q(e) be ready on R2. Whatever the memory is, let both do their updates, one directly after the other. Now the memory holds only a value of z and a value of q, and nobody in this block has seen anything from outside the block. Let Y be the solo output of z from here. It is b or e.

- If Y = b, take a third process u(d) that is ready on R1. Running alone, it first overwrites the value of z. From then on it sees only values that come from the inputs e and d, so it outputs e or d.
- If Y = e, take a third process v(d) that is ready on R2. Running alone, it first overwrites the value of q. From then on it sees only values that come from the inputs b and d, so it outputs b or d.

In both cases z and the third process have different solo outputs. By Lemma U there is a continuation of z, q and the third process with two different outputs. We stop as soon as the second value is output. Both outputs are in {b, e, d}. What z(b) and q(e) have done before these two updates is a fixed part of their solo runs, so their states, their pending updates and Y are known in advance. The third process and its preparation can therefore be chosen before the execution starts, and a process that is not chosen stays free for later use.

In the same way, two processes ready on R1 and R2 give a block with one output: both do their updates, and one of them runs alone and outputs one of their two inputs.

All inputs are different, so blocks without a common process have no common output, and none of their outputs is the input of a process outside the block.

### Choosing the blocks

Let i be the number of immediate processes. If all processes are immediate, they output n different values. Otherwise consider the remaining processes.

As long as each side has at least two unused processes, take z, u from side R1 and q, v from side R2, all ready after their first scan. Form a block from z, q and one of u, v as above. The other one stays unused. Let g be the number of these *mixed* blocks. Each of them starts with at least four unused processes and uses three, so at least one process is left.

Now one side has at most one unused process. For the rest of the construction, call the side with more unused processes R1 and the other one R2, together with their components, and break a tie arbitrarily. The mixed blocks chosen so far stay as they are. So side R1 has at least one unused process and side R2 has at most one. Let d be the number of unused one-sided processes on side R1.

- If d > 0, reserve these d processes for solo runs, and let h = d.
- If d = 0, reserve one crossing process of side R1 for a solo run, and let h = 1.

Let r be the number of processes that are left. All of them are crossing processes of side R1, except for at most one process of side R2. Form ⌊r/3⌋ blocks with three processes, and one block with two processes if the remainder is 2. If the remainder is 1, one process stays idle after its first scan. In each block z is a process of side R1 that is ready after its first scan. The process q is the process of side R2, if it is still unused, and otherwise a crossing process of side R1 that will be made ready on R2. If there is an unused process of side R2, it is used in the first of these blocks if r ≥ 2, and it stays idle if r = 1. In each block with three processes, the third process is a crossing process of side R1. It is ready on R1 after its first scan, and it can be made ready on R2, so it can play the role of u or of v.

### The execution

1. All processes scan the empty memory. The immediate processes output their inputs. The memory stays empty.
2. The crossing processes of side R1 that have to be ready on R2 run alone, one after the other, until they are. Each of them first overwrites R1. During this step R2 is empty.
3. The h reserved processes run alone, one after the other. If they are one-sided, each of them overwrites R1, sees only its own values and outputs its input, and R2 stays empty. If there is only one reserved crossing process, it also overwrites R1, sees only its own values and outputs its input.
4. The blocks follow one after the other, first the mixed ones. Each starts with one update to R1 and one to R2, so it erases everything that was there, and its processes have seen nothing of the other processes.

### The count

If not all processes are immediate, their number is n = i + 3g + h + r. The outputs of different parts are different, since their inputs are. Their number is

i + 2g + h + ⌊2r/3⌋ = ⌊(2n + i + h)/3⌋ ≥ ⌊(2n + 1)/3⌋,

since h ≥ 1. If all processes are immediate, there are n outputs. ∎

**The smallest case with k ≥ 2.** For n = 4 and k = 2 the construction gives at least 3 different outputs, for example with one solo run and one block with three processes.

## Lean

[`lean/`](lean/) contains a proof of Theorem 1 in Lean 4 with Mathlib. It uses the standard axioms only ([`lean/axioms.txt`](lean/axioms.txt)), and no other result is assumed.

The model is the one described above: n processes with identifiers alternate scans of a snapshot object with two components and updates of one component, start with a scan and output only after a scan. A protocol is deterministic and fixed before the inputs and the schedule, local states and stored values are arbitrary, and executions are finite schedules.

- `lemmaU`: Lemma U, for every obstruction-free protocol and every reachable configuration.
- `outputs`: for pairwise different inputs, every obstruction-free and valid protocol has an execution with at least ⌊(2n + 1)/3⌋ different outputs.
- `theorem1`: if n ≥ k + 1 + ⌈k/2⌉ and there are at least n input values, no protocol on two components is obstruction-free, valid and k-agreeing.
- `four_processes`: the case n = 4, k = 2.
- `all_conditions`: for k = n there is a protocol with all three properties, so they do not exclude each other.

That a protocol with two registers gives a protocol on the snapshot object is the argument in [Model](#model), and it is not part of the Lean proof.

## Not covered

- New lower bounds of 6 or more registers, the values of n between the conjectured thresholds and the bounds of the theorems, and input sets smaller than described above.
- In Lean: Theorems 2 to 8, the corollary, and the step from registers to the snapshot object.

## References

1. F. Ellen, R. Gelashvili, L. Zhu. Revisionist simulations: a new approach to proving space lower bounds. SIAM Journal on Computing, 2024. doi:10.1137/20m1322923. arXiv:1711.02455.
2. Z. Bouzid, M. Raynal, P. Sutra. Anonymous obstruction-free (n, k)-set agreement with n − k + 1 atomic read/write registers. Distributed Computing 31(2), 1-19.

## Use of AI

The proofs and the text were produced with Claude Opus 5.6 and further AI models, under the direction of the author.
