# Two-value agreement among four processes needs three registers

Posted 22 Dec 2026. Status: Claim, with a complete written proof below. It adapts the simulation of [1, Section 4].

## Result

In k-set agreement, n processes start with one input each. Every output must be the input of some process, and at most k different values may be output. The processes are asynchronous and communicate through shared multi-writer registers of unbounded size. A protocol is obstruction-free if, from every reachable configuration, every undecided process that runs alone eventually outputs a value.

**Theorem.** Let the inputs come from a set with at least 769 values, possibly infinite. Every obstruction-free protocol for 2-set agreement among 4 processes uses at least 3 registers.

Protocols with n − k + 1 registers are known [2], so 3 is the exact number. For 1 ≤ k < n, the general lower bound of [1, Corollary 33] is ⌊(n − 1)/k⌋ + 1, which gives 2 here. The two bounds meet for k = 1 and for k = n − 1, and n = 4, k = 2 is the smallest case in which they differ. In [1, Section 6] it is conjectured that n − k + 1 is the right number for all n and k.

**Corollary (with [1, Section 5]).** The same bound holds for protocols with nondeterministic solo termination, which include randomized wait-free protocols, since each of them can be turned into an obstruction-free protocol with the same registers [1].

**Limits.** The theorem covers n = 4, k = 2 only. The processes have identifiers and are deterministic. The proof uses the size of the input set, and smaller input sets are not covered.

## Model for the proof

The m registers are replaced by a snapshot object with m components, on which a process can update one component or scan all of them at once. This only makes protocols more powerful, since a read is a scan whose other entries are ignored. As in [1], every process alternates scans and updates, starts with a scan and outputs only after a scan.

Suppose a protocol for n = 4, k = 2 with two components R1 and R2 exists. Write p(x) for process p with input x. The two components are empty at the start.

## Step 1: a hidden output

Consider a configuration in which u(a) has only scanned the empty memory, u is about to update a component that contains the only entry in memory, if there is one, no other process has input a, two other processes are about to update R1 and R2, and nobody has seen a value of u. Let u run alone. It sees only its own values, as in its solo run from the start, so it outputs a. Then let the two other processes do their updates. These overwrite both components, so the memory and the states of the other three processes are as if u had not moved after its first scan.

The other three processes therefore never output a: they cannot distinguish the execution from one in which u has a different input and does no update, and validity applies there. Since at most two values may be output, **from here on the other three processes output at most one value** in every continuation.

## Step 2: the output of a third process is fixed by a pair

Let H be a reachable configuration and p, q, t three processes without output, where p is about to scan. Suppose that in every continuation from H in which only p, q and t move, at most one value is output during that continuation.

The simulation of [1, Section 4], with a covering simulator for the ordered pair (p, q) and a direct simulator for t, lets two simulators simulate three processes on two components. The covering simulator gets the smaller identifier. The simulation is stated in [1] from initial configurations. To start it at H, the simulated memory gets the contents of H and the simulated processes get their states in H. A process that is about to update gets an additional scan first, whose result is ignored and which is removed when the simulated execution is read off. The induction that yields the simulated execution and the argument for termination only use that the simulated configurations are reachable, and that solo runs end. The two simulators then form a wait-free protocol from registers, and their outputs always agree by the assumption on H.

Let Y be the output of the covering simulator when it runs alone. **Then t, running alone from H, also outputs Y.** Otherwise the two simulators would solve consensus: each publishes a proposal, then runs the simulation. An output equal to that of the second simulator's solo run selects the second proposal, and every other output selects the first. This is wait-free consensus for two processes from registers, which is impossible [3, 4].

When the covering simulator runs alone, each of its block updates is atomic and returns the memory as it was just before. Hence **Y depends only on the states of p and q in H, on their order, and on the memory in H.** It does not depend on t or on the history of H. It is also the output of an execution from H in which only p and q move.

## Step 3: normal form

**Every process, with every input, does an update after its first scan of the empty memory.** Suppose p(x) outputs at this scan instead. Its output is x, since it cannot tell the execution from one in which all inputs are x, and the memory stays empty. Let the others be r(b), s(b), t(c) with x, b, c distinct. They cannot notice p, so they never output x and output at most one value. In Step 2 for the pair (r, s), Y = b by validity. But t running alone outputs c, a contradiction.

For each process and input, consider the component of its first update, and whether its solo run from the empty memory ever updates the other component. For the four processes together there are at most 4^4 = 256 patterns. By the pigeonhole principle, among 769 inputs there are four with the same pattern. All inputs below are from such a set, on which both properties depend only on the process, and at most four distinct inputs are used at a time. Let f(p) be the component of the first update of p.

In all executions below, every process does its first scan before any update. A process is *fresh* from this scan until its first update. A process is only advanced while the component other than f(p) is empty. It is *advanced* if it ran alone from a fresh state, updated only the component f(p), and is now about to update the other component for the first time. It stays advanced until it does this update, even if another process updates that component in the meantime. Its first update overwrites f(p), so it has seen no value except its own.

## Step 4: f = R1 for at least three processes

By symmetry between R1 and R2, this covers every case except two processes with each value of f, which is Step 5.

**Names.** The processes can be named u, z, w, q such that f(u) = f(z) = f(w) = R1, q can be made ready, meaning that it is about to update R2 and has seen no value except its own, and w can be advanced.

- If f(q) = R2, a fresh q is ready. Suppose w(c), running alone, outputs c with updates to R1 only. Then the fresh z(d) overwrites R1, sees only its own values and outputs d. Then the fresh u and q update R1 and R2 and erase everything, and u running alone outputs its own input or that of q. With four distinct inputs these are three values, a contradiction.
- If f = R1 for all four, suppose that two processes output with updates to R1 only when they run alone. Run one, then the other, then a third process, with distinct inputs. Each of them first overwrites R1 and then sees only its own values, so three values are output, a contradiction. So at least three processes can be advanced. Two of them are q and w, and q is ready when it is advanced.

**The configuration J.** Let a, b, e be distinct inputs, and let w have input b. First make q(e) ready. R2 is still empty, and R1 is empty or holds a value of q. This value is erased by the first update of any of u, z, w before they look. Let J be the memory and the states of z and q after z(b) does its first update, to R1, and then q(e) does its update to R2.

**First history.** After q is ready, u(a) runs alone and outputs a. Then z(b) and q(e) do their updates, and J is reached with w fresh. By Step 1, z, q and w output at most one value from here. By Step 2, w running alone outputs Y(J).

This output is e. To see this, replace z(b) by z(e) and call the result J′. An execution from J′ in which only z and q move looks to them like one in which all inputs are e, so by validity every output is e. Hence Y(J′) = e, and w running alone outputs e from J′. The first step of w overwrites R1, the only component in which J and J′ may differ, and z does not move. So w outputs e from J as well, and Y(J) = e.

**Second history.** After q is ready, w(b) runs alone until it is advanced. Then u(a) runs alone, overwrites R1, sees only its own values and outputs a. Then z(b) and q(e) do their updates. The memory and the states of z and q are the same as in J, so the covering simulator for (z, q) has the same solo output Y(J) = e. By Step 1, z, q and w output at most one value from here, so by Step 2 w running alone outputs e.

But w is about to update R2. Its update erases the value of q, and from then on w sees only the first value of z(b) and its own values. The same happens in an execution in which all inputs are b, so w outputs b. This is a contradiction.

## Step 5: two processes with each value of f

Let f(u) = f(z) = R1 and f(v) = f(q) = R2. All processes are fresh, and a, b, e are distinct. Let J be the memory and the states of z and q after the first updates of z(b) and q(e).

**First history.** Before these updates u(a) runs alone and outputs a, and v is fresh, with an input different from a. As in Step 4, v running alone from J outputs Y(J). Its first update erases the value of q(e), so it outputs the same as with q(b) in place of q(e). In that case Y = b by validity. Hence Y(J) = b.

**Second history.** Before these updates v(a) runs alone and outputs a, and u is fresh, with an input different from a. The first update of u erases the value of z(b), so u outputs the same as with z(e) in place of z(b). In that case Y = e by validity. Hence Y(J) = e.

The memory and the states of z and q in J are the same in both histories, so Y(J) is the same. This is a contradiction, which proves the theorem. ∎

**Where four processes are used.** One process has the hidden output, and Step 2 needs three more. For 3 processes and k = 2, protocols with 2 registers exist [2].

## Not covered

- Other values of n and k, and small input sets.
- There is no Lean formalization. The augmented snapshot object and the correctness of the simulation are used from [1].

## References

1. F. Ellen, R. Gelashvili, L. Zhu. Revisionist simulations: a new approach to proving space lower bounds. SIAM Journal on Computing, 2024. doi:10.1137/20m1322923. arXiv:1711.02455.
2. Z. Bouzid, M. Raynal, P. Sutra. Anonymous obstruction-free (n, k)-set agreement with n − k + 1 atomic read/write registers. Distributed Computing 31(2), 1-19.
3. M. J. Fischer, N. A. Lynch, M. S. Paterson. Impossibility of distributed consensus with one faulty process. Journal of the ACM 32(2), 374-382, 1985.
4. M. C. Loui, H. H. Abu-Amara. Memory requirements for agreement among unreliable asynchronous processes. Advances in Computing Research 4, 163-183, 1987.

## Use of AI

The proof and the text were produced with Claude Opus 5.6 and further AI models, under the direction of the author.
