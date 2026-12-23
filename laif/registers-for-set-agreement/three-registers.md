# Set agreement with three registers

**Theorem 4.** Let $k\ge 1$. No deterministic anonymous obstruction-free protocol with three registers solves $k$-set agreement among $n$ processes when

```math
n\ge
\begin{cases}
5k/2+1 & \text{if }k\text{ is even},\\
5(k+1)/2 & \text{if }k\text{ is odd},
\end{cases}
```

and the input set has at least $10(n-1)+1$ values.

## 1. Model and conventions

The processes are asynchronous. In Sections 1 to 7 they have no identifiers and run the same deterministic code. Section 8 treats processes with identifiers. Each starts with one input. Validity requires every output to be an input. Agreement permits at most $k$ distinct outputs in an execution. Obstruction-freedom requires every undecided process running alone from a reachable configuration eventually to decide.

Replace the three multi-writer registers of unbounded size by a snapshot object with three components. A scan returns all components atomically. An update replaces one component without reading memory. This suffices to simulate registers. Initially every component contains $\bot$.

We may assume that processes alternate scans and updates, start with a scan and decide only after a scan. Insert ignored scans where necessary and simulate consecutive scans locally using the same view. These transformations preserve correctness and solo termination.

A pending update has its component and contents determined. A process *covers* a component if its next step is an update to that component. Consecutive updates displayed together have no intervening scans.

We identify processes with their inputs when the inputs are distinct. A subscript denotes an actual written record.

Outputs are bounded by validity as follows. Suppose that the steps of some processes can be omitted from an execution such that all other processes keep their states and observations. Let the omitted processes stay idle and give them inputs of the others. Then every output of the others is an input of the others. This applies in particular to processes whose records are overwritten before anybody else observes them. A process running alone from the start decides its own input.

## 2. Univalence

**Lemma $U_m$.** Let $H$ be a reachable configuration of a deterministic obstruction-free protocol with $m$ components. Suppose that in every continuation by specified $m+1$ undecided processes at most one distinct value is output during the continuation. Then every output in every such continuation has the same value.

We use $m=2,3$. The proof works for every $m\ge1$ and requires neither anonymity nor validity.

**Proof.** We give a covering simulation in the spirit of [1, Section 4]. As in Section 1, assume that scans and updates alternate.

One simulator directly executes $t$. The other simulates $p_1,\ldots,p_m$ and is called the covering simulator.

Allow the covering simulator an atomic block update of distinct components, returning the preceding memory. There is one additional permitted response. If the immediately preceding simulator step was a blind update by $t$, the block may return the memory immediately before that update instead. The block itself always takes effect on the current memory.

The other operations of the simulators are scans and single updates. A single update of the covering simulator is a block with one component. The older memory may be returned only if that update by $t$ was made after $H$ and is the very last step of the simulation before the block. The prescribed part uses single updates and ignores the responses. These operations are used only by the simulators. We prove their required impossibility below.

The covering simulator first executes any prescribed finite schedule of its processes, stopping at the first decision. It then uses the following recursive procedure $C(j)$ on its first $j$ processes. The procedure returns a decision or leaves these processes covering $j$ distinct components.

For $C(1)$ run $p_1$ until it decides or covers a component.

For $C(j)$, with $j>1$, repeatedly call $C(j-1)$. Return any decision obtained. Otherwise let $S$ be the set of covered components.

If $S$ has not occurred before in this call of $C(j)$, perform the pending updates as a block, save the returned memory for $S$ and repeat.

If $S$ has occurred before, let $M$ be its saved memory. Locally simulate $p_j$ from its state at the beginning of this call and memory $M$ until it decides or covers a component outside $S$.

This solo execution can be inserted immediately before the earlier block on $S$, or immediately before the adjacent direct update if the earlier response used that option. All its writes are to $S$. The intervening direct update, if any, is blind. The block erases all the inserted writes. Every simulated process therefore retains its observations.

The inserted process has otherwise taken no steps during this call. If it decides, return its decision. Otherwise it now covers a component outside the current $S$, as required.

Every block made during a call belongs to exactly one innermost call, and this call uses at most one of its blocks for one insertion, just before it returns. So no block receives two insertions. An insertion does not change the memory after its block.

The reconstruction works recursively. Insertions within a completed subcall concern blocks performed within that subcall. A block saved by its caller follows the subcall and is available for the caller's insertion. The returned memories are private information of the simulator. They need not be returned by any operation of the reconstructed protocol.

There are only $\binom{m}{j-1}$ possible sets $S$. Induction and obstruction-freedom therefore give termination of each call after finitely many covering simulator steps.

If $C(m)$ returns a full cover, locally perform the pending updates and run $p_1$ to decision. These updates and this solo execution can be appended after all direct steps of any finite simulation prefix containing the covering simulator's decision. The cover replaces the entire memory.

Thus both simulator outputs occur together in a legal continuation from $H$ and agree. The covering simulator terminates if it keeps taking steps. If the direct simulator keeps taking steps, eventually the covering simulator makes no further shared steps, so the direct simulator terminates too.

We show that the simulators' solo outputs coincide. Otherwise some simulator configuration admits two different outputs. Follow configurations with this property while possible. An infinite path contradicts termination. Hence there is such a configuration whose successors each admit only one value, with different values among the successors.

Two possible responses to the same covering step leave identical memory and direct state. Running the direct simulator alone therefore equates their values. We may consequently compare the two simulators' next steps using ordinary preceding memories except where specified.

In all comparisons below, the memory and the state of the simulator that continues are the same, and it continues alone with ordinary responses. A local step and any step of the other simulator, or two scans, can be made in either order. A scan followed by the other simulator's update is indistinguishable to the updater from its update alone. In these comparisons choose ordinary responses and continue the appropriate simulator alone.

For a direct update and a covering block on disjoint components, both orders leave identical memory and direct state. Run the direct simulator alone.

If the direct update targets a component of the block, compare the block alone with the direct update followed by the block returning the memory before the direct update. The covering simulator has identical state and memory in both cases. Continue it alone with ordinary responses.

Each case contradicts the different successor values.

Choose the prescribed schedule to be $p_1$'s solo execution from $H$. Thus $p_1$ and $t$ have equal solo outputs. By symmetry all $m+1$ solo outputs coincide.

The argument applies after every decision-free prefix. A step preserves the stepping process's own solo output, hence the common solo output until the first decision. That decision has the common value. The agreement assumption fixes every later decision. ∎

## 3. Types and preparation

Classify each input by its solo execution from empty memory. The process decides immediately, or it has a first updated component and either a second distinct updated component or none.

There are $1+3\cdot3=10$ types. By anonymity and the pigeonhole principle we can give the $n$ processes distinct inputs of one type.

All processes first scan empty memory. Immediate processes decide their inputs. If the common type uses only $X$ solo, run the processes successively. Each first overwrites $X$, sees only itself and decides its input. Either case gives $n$ outputs.

Otherwise name the first two distinct components $X,Y$ and the remaining component $Z$. Write memory in this order.

Every process is initially ready on $X$. Any number can be prepared independently on $Y$ by running them successively until their first pending update to $Y$. Each first overwrites $X$ and sees only its own records. Memory remains $(*,\bot,\bot)$, where $*$ denotes an arbitrary entry.

All choices of preparation below can be made in advance.

## 4. Five processes, two outputs

Prepare $a,x$ on $X$, $b,y$ on $Y$ and $t$ on either $X$ or $Y$. Assume $Z$ is empty.

Execute the updates of $a,b$, giving $(a_0,b_0,\bot)$.

Let $a,b,t$ execute a virtual two-component protocol. Supply $\bot$ for $Z$ in scans. A real decision is a virtual decision. When a process $u$ first covers $Z$, freeze it and give it the provisional decision $F(u)$.

Define $F(u)$ as its solo output after the hypothetical pending updates of $x,y,u$, giving $(x_0,y_0,u_Z)$. This is a reachable continuation of the corresponding real prefix. The calculation terminates and depends only on the frozen state and the fixed reserve updates.

The virtual protocol is deterministic and obstruction-free. A solo run reaches a real decision or the first pending update to $Z$.

Let $v$ be $a$'s virtual solo output. Then

```math
v\in\lbrace a,b,x,y\rbrace.
```

Only $a,b$ have supplied records that $a$ can observe in the prefix. The hypothetical completion adds only $x,y$.

**Case 1.** Suppose $v\in\lbrace a,b\rbrace$. Prepare $t$ on the component holding that input. Its first update erases the only record carrying it. Neither its virtual prefix nor its hypothetical completion can observe that input. Its virtual solo output differs from $v$.

Provisional decisions are virtual only: a frozen process takes no step. Lemma $U_2$ gives a prefix with two different virtual decisions, and the prefix stops there.

- Two real decisions suffice.
- For one real and one provisional decision by $u$, execute the pending updates of $x,y,u$ and finish $u$ alone.
- For two provisional decisions by $u,w$, execute the pending updates of $x,y,u$, giving $(x_0,y_0,u_Z)$. All four processes $x,y,u,w$ are undecided. The solo output of $u$ is $F(u)$. The solo run of $w$ begins by overwriting $Z$, so its output is $F(w)$. Lemma $U_3$ gives two different real outputs.

**Case 2.** Suppose $v\in\lbrace x,y\rbrace$. This decision is provisional. Execute $a$'s calculated prefix and then the pending updates of $x,y,a$, giving $(x_0,y_0,a_Z)$.

Prepare $t$ on the component holding $v$. Its first update erases the only record carrying $v$, since $a$ was frozen before observing either reserve. Its solo output differs from $a$'s. Apply Lemma $U_3$ to $a,x,y,t$.

In both cases the virtual prefix leaves $Z$ empty. Every required completion starts by overwriting all three components before any scan, so it can be deferred even if another block subsequently changes $Z$.

Every real output belongs to the five inputs by comparison with the block executed independently.

## 5. Six processes, three outputs

Prepare $p,a$ on $X$, $q,b$ on $Y$ and $c$ on either. Run a sixth process $r$, which has only made its initial scan of the empty memory, alone until it decides or first covers $Z$. It overwrites $X$ before scanning again, sees only itself and leaves $(*,*,\bot)$.

Execute the updates of $a,b$, giving $(a_0,b_0,\bot)$. Call $a,b,c$ active and $p,q,r$ reserves.

Suppose that neither preparation of $c$ permits three distinct outputs in one execution.

### The reserve has decided

If $r$ decided, its output is $r$. The active cover erased its records. None of the five survivors can output $r$, so they must agree.

The solo output of $a$ belongs to $\lbrace a,b\rbrace$ and is independent of $c$'s preparation. Prepare $c$ to erase that input. Its solo output differs. Apply Lemma $U_3$ to $a,b,c,p$, a contradiction.

### The reserves cover all components

Otherwise the pending reserve updates give $(p_X,q_Y,r_Z)$ after any active execution. Let $w$ be $p$'s solo output after this cover. It belongs to $\lbrace p,q,r\rbrace$, since the reserves have seen only themselves before the cover.

Let $i$ be the component written by the owner of $w$.

The active processes must agree in every active execution. Two different active outputs, necessarily active inputs, followed by the reserve cover and $p$'s solo decision would give three values.

If $i=X$ or $i=Y$, prepare $c$ on $i$. Run $a$ alone to decision $d\in\lbrace a,b\rbrace$, then perform the reserve cover.

The four undecided survivors $p,q,r,c$ cannot output $d$. The reserves have seen no active information and $c$ has seen only itself. They must therefore agree. But $p$ solos to $w$, whereas $c$ first erases the only record carrying $w$ and cannot output it. This contradicts Lemma $U_3$.

### The winner is on $Z$

It remains that $i=Z$.

Suppose an active process $t$ covers $Z$. In all active executions that leave $t$ in this local state, the decisions of the other active processes, made before or after $t$ stopped, have a single possible value $d$. It is determined by $t$'s local state for the fixed reserve preparation.

Indeed, suppose two active histories with identical state of $t$ permit different such decisions $d,e$. Perform the reserve cover after each. The four undecided survivors $p,q,r,t$ have identical states and memory.

Any two distinct outputs in a survivor continuation must be exactly $\lbrace d,e\rbrace$, since otherwise one history gives three values. Identify $d,e$ in the output alphabet. Lemma $U_3$ now gives univalence after this identification.

Yet $p$ solos to $w$, and $t$ first erases the only record carrying $w$. Its state contains only active information. It cannot output $w$, and both identified values are active inputs. This is a contradiction.

The value $d$ exists by running another active process alone, or using an earlier active decision.

Simulate the active triple on $X,Y$, supplying $\bot$ for $Z$. Replace the first pending update to $Z$ by the decision $d$ just defined. Leave the corresponding real process suspended.

This virtual protocol is deterministic and obstruction-free. It satisfies agreement. A provisional decision agrees with every real decision while its owner remains stopped. For two provisional decisions, the third active process's earlier real decision or its real solo continuation witnesses equality. This continuation is available even if the third process has itself been suspended.

Lemma $U_2$ gives virtual univalence.

The virtual solo output of $a$ belongs to $\lbrace a,b\rbrace$ and is the same for both preparations of $c$. If provisional, it is witnessed by running $b$ alone while $a$ remains stopped. In this history neither has observed $c$.

With $c$ prepared on $X$, its virtual solo output belongs to $\lbrace b,c\rbrace$. Its first update erases $a$'s record. The process $b$ has not scanned since its own update, has not seen $a$, and can witness a provisional decision.

With $c$ prepared on $Y$, its virtual solo output belongs to $\lbrace a,c\rbrace$. Its first update erases $b$'s record, and $a$, which has not scanned since its own update, is the witness.

Univalence for the two preparations requires a common member of

```math
\lbrace a,b\rbrace,\qquad
\lbrace b,c\rbrace,\qquad
\lbrace a,c\rbrace.
```

There is none. Thus some preparation and one execution give three distinct real outputs. All belong to the six inputs. ∎

## 6. Order of execution

Choose disjoint blocks and their preparations beforehand. Use at most one six-process block.

1. All processes scan $(\bot,\bot,\bot)$.
2. Perform every required preparation on $Y$. Memory is $(*,\bot,\bot)$.
3. If there is a six-process block, advance its $r$ until decision or readiness on $Z$. Memory is $(*,*,\bot)$.
4. Execute all five-process virtual prefixes successively. Each starts with $(a_0,b_0,\bot)$ after its first two updates and leaves $(*,*,\bot)$.
5. Execute the six-process block, if present, starting with its active updates giving $(a_0,b_0,\bot)$. Its earlier decision by $r$, if any, counts once.
6. Execute the deferred five-process completions. Each starts with $(x_0,y_0,u_Z)$ after three consecutive updates. Blocks already having two real outputs need no completion.

Every block reproduces its independent states and observations. No foreign record is scanned. Distinct blocks have disjoint input sets and hence disjoint output sets.

## 7. Count

For even $k=2h$, take one six-process block and $h-1$ five-process blocks. They give

```math
6+5(h-1)=5k/2+1
```

processes and $3+2(h-1)=k+1$ distinct outputs.

For odd $k=2h+1$, take $h+1$ five-process blocks. They use $5(k+1)/2$ processes and give $2(h+1)=k+1$ distinct outputs.

Any unused processes remain idle after their initial scans. This contradicts agreement and proves Theorem 4. ∎

## 8. Processes with identifiers

**Theorem 5.** Let $k\ge 1$. No deterministic obstruction-free protocol with three registers solves $k$-set agreement among $n$ processes with identifiers when $2n\ge 5k+19$ and there are at least $n$ input values.

**Proof.** Fix distinct inputs. The code of a process may now depend on its identifier, so the types of Section 3 differ between processes. All choices below are made before the execution starts. Section 2 does not use anonymity.

### Blocks

*Five-process block on a pair of components.* Section 4 uses only that $a,x$ are ready on one component of the pair, $b,y$ on the other, that $t$ can be chosen ready on either, that all five have seen only themselves, and that the third component is empty during the virtual prefix. It needs no assumption on types. It consumes three writers of one component and two of the other, and which of the two has three writers is determined by the calculation.

*Clean block.* Let $x,y,z$ be ready on the three components, having seen only themselves. Their updates give $(x_0,y_0,z_0)$. The solo output of $x$ from this configuration is then the input of one of them. Let $t$ be a fourth process, ready on the component written by that process, having seen only itself. Its first update erases the only record carrying this input, so its solo output differs. All four are undecided, and Lemma $U_3$ gives two distinct outputs. Two available candidates on each component suffice for the choice. The block starts by overwriting all three components.

### Choice of the blocks

Processes that decide in their first scan give individual outputs. Sort the others by their first updated component, and call a process free while it is not assigned.

1. While every component has at least two free processes that update it first, take a clean block of such processes. Then some component, called $C$, has at most one. Discard that process. Call the other components $A,B$.
2. While $A$ and $B$ both have at least three free processes that update them first, take a five-process block on $A,B$. Call these blocks *provisional*. Exchange the names $A,B$ if necessary, so that at most two free processes start on $B$.
3. Let $b$ be the number of free processes that start on $B$. Among the free processes that start on $A$, let $h$ be the number of those that update only $A$ in their solo runs, and $u$, $v$ the numbers of those whose second distinct component is $B$, $C$. Repeat the following while $v\ge2$ and $h+u+v\ge4$. If $b\le1$, dissolve one provisional block and return its five processes to the free ones, or leave the loop if there is none. Then take a clean block with two processes counted by $v$ as candidates for $C$, two other processes that start on $A$ as candidates for $A$, and two that start on $B$ as candidates for $B$. Unused candidates stay free.
4. If provisional blocks remain, discard the free processes that start on $B$. If at most three free processes start on $A$, discard them. Otherwise $v\le1$. Discard the process counted by $v$, let the $h$ processes decide individually, and divide the $u$ processes into five-process blocks on $A,B$, discarding at most four.
5. If no provisional block remains, discard the free processes that start on $B$ and let the $h$ processes decide individually. While $u\ge2$, $v\ge2$ and $u+v\ge6$, take a clean block with two candidates for $B$ counted by $u$, two for $C$ counted by $v$ and two others counted by $u$ or $v$ for $A$. Afterwards at most five of these processes remain, or one of the two classes has at most one process. In the first case discard them. In the second case discard the small class and divide the other into five-process blocks on $A$ and its second component, discarding at most four.

Dissolving a provisional block changes $(h+u+v,b)$ by $(2,3)$ or $(3,2)$. It happens only for $b\le1$ and leaves $2\le b\le4$, while $v$ and $h+u+v$ do not decrease. So the clean block of the same round exists. It uses at least one process that starts on $B$. Each round assigns four processes to a clean block for good, so the loop ends, and then $b\le3$.

The discarded processes are at most one in step 1, at most three that start on $B$, and at most five that start on $A$, together at most nine. All five-process blocks use the same pair of components, one of which is $A$: if a provisional block remains, the pair is $A,B$, and otherwise all of them come from step 5.

### Execution

Name the pair of the five-process blocks $X,Y$ with $X=A$, and the third component $Z$. If there is no such block, take $X=A$.

1. All processes scan the empty memory.
2. Advance those processes that start on $X$ and are needed on their second component. Each first overwrites $X$ and stops before its first update to another component. Memory is $(*,\bot,\bot)$.
3. Run the $h$ processes that decide individually by step 4 or 5 of the choice, one after the other. Each first overwrites $X$, updates only $X$ and decides its own input. Memory is $(*,\bot,\bot)$.
4. Execute the virtual prefixes of all five-process blocks. Each starts with the updates of $a,b$ and leaves $Z$ empty.
5. Execute the clean blocks.
6. Execute the deferred completions of the five-process blocks. Each starts by overwriting all three components.

As in Section 6, no process sees a record of another block, so outputs of different blocks are distinct.

### Count

Let $f,g,s,d$ be the numbers of five-process blocks, clean blocks, individual decisions and discarded processes. The number of processes is $n=5f+4g+s+d$ and the number of distinct outputs is $D=2f+2g+s$. Hence

```math
5D-2n=2g+3s-2d\ge-18.
```

For $2n\ge5k+19$ this gives $5D\ge5k+1$, so $D\ge k+1$. Surplus processes are allowed, since the choice of the blocks uses all $n$ processes. ∎

## 9. Comparison and limits

The general lower bound of [1, Corollary 33] is $\lfloor(n-1)/k\rfloor+1$ registers. It excludes three registers precisely when $n\ge3k+1$.

| $k$ | [1], minimum $n$ | Theorem 4, minimum $n$ |
|---|---:|---:|
| 1 | 4 | 5 |
| 2 | 7 | 6 |
| 3 | 10 | 10 |
| 4 | 13 | 11 |
| 5 | 16 | 15 |
| 6 | 19 | 16 |

Theorem 4 improves this threshold for every positive even $k$ and every odd $k\ge5$. It matches it for $k=3$ and is weaker for $k=1$.

Theorem 5 improves the threshold $3k+1$ exactly for $k\ge19$, for processes with identifiers and with only $n$ input values. For example, it excludes three registers from $n=57$ on for $k=19$, and from $n=260$ on for $k=100$, where the general bound gives $n=58$ and $n=301$.

The improvement for smaller $k$ in Theorem 4 uses anonymity and the stated size of the input set. If $N$ is the minimum number of processes in Theorem 4, then $10(N-1)+1$ input values suffice for every $n\ge N$, by leaving surplus processes idle.

For these $n$ and input sets the theorem gives a lower bound of four registers. It does not settle the exact space requirement in general. Anonymous protocols with $n-k+1$ registers are known [2], so three registers suffice when $n=k+2$. The intervening cases remain outside this proof.

## 10. Script

`sim/packing.py` checks the choice of the blocks in Section 8 on 200 000 random cases with up to 70 processes, with random or rule-based choices of the winning components: all candidates exist, all five-process blocks use one pair, at most nine processes are discarded, and $5D-2n\ge-18$. It does not check the lemmas.

## References

1. F. Ellen, R. Gelashvili, L. Zhu. Revisionist simulations: a new approach to proving space lower bounds. SIAM Journal on Computing, 2024. doi:10.1137/20M1322923. arXiv:1711.02455.
2. Z. Bouzid, M. Raynal, P. Sutra. Anonymous obstruction-free $(n,k)$-set agreement with $n-k+1$ atomic read/write registers. arXiv:1507.00474.
