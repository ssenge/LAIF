# Set agreement with three registers

**Theorem 4.** Let $k\ge1$ and put

```math
N=
\begin{cases}
5h+1 & \text{if }k=2h,\\
5h+4 & \text{if }k=2h+1.
\end{cases}
```

No deterministic anonymous obstruction-free protocol with three registers solves $k$-set agreement among $n\ge N$ processes if the input set has at least $6(N-1)+3k+1$ values.

## 1. Model and conventions

The processes are asynchronous. In Sections 1 to 7 they have no identifiers and run the same deterministic code. Section 8 treats processes with identifiers. Each starts with one input. Validity requires every output to be an input. Agreement permits at most $k$ distinct outputs in an execution. Obstruction-freedom requires every undecided process running alone from a reachable configuration eventually to decide.

Replace the three multi-writer registers of unbounded size by a snapshot object with three components. A scan returns all components atomically. An update replaces one component without reading memory. This suffices to simulate registers. Initially every component contains $\bot$.

We may assume that processes alternate scans and updates, start with a scan and decide only after a scan. Insert ignored scans where necessary and simulate consecutive scans locally using the same view. These transformations preserve correctness and solo termination.

A pending update has its component and contents determined. A process *covers* a component if its next step is an update to that component. Consecutive updates displayed together have no intervening scans. In a displayed memory, $*$ denotes arbitrary contents, possibly $\bot$.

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

There are six ordered types with two distinct components. If any contains at least $N$ inputs, give $N$ processes distinct inputs of this type.

Otherwise at least $3k+1$ inputs remain among the immediate type and the three types updating only one component solo.

Let $i$ count the immediate inputs and let $j$ be the largest of the three remaining counts. Then

```math
3(i+j)\ge i+3j\ge3k+1.
```

Thus $i+j\ge k+1$. Choose $k+1$ distinct inputs from the immediate type and this largest type. All their processes first scan empty memory. The immediate processes decide their inputs. Run the others successively. Each first overwrites the same component, sees only itself and decides its input. This contradicts agreement.

We may therefore assume that the $N$ chosen inputs have the same first two distinct components $X,Y$. Name the remaining component $Z$. Write memory in this order.

Every chosen process first scans empty memory and is ready on $X$. Any number can be prepared independently on $Y$ by running them successively until their first pending update to $Y$. Each first overwrites $X$ and sees only its own records. Memory remains $(*,\bot,\bot)$.

All choices of preparation can be made in advance.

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

### Four processes, two terminal outputs

Prepare $a,x$ on $X$ and $b,y$ on $Y$. Each has seen only itself. Suppose memory is $(*,*,\bot)$.

Perform the pending updates of $a,b$, giving

```math
(a_0,b_0,\bot).
```

All four processes are undecided. The solo output of $a$ belongs to $\lbrace a,b\rbrace$.

If it is $a$, the pending update of $x$ erases its only record. The record of $b$ contains no information about $a$. The solo output of $x$ therefore differs from $a$.

If it is $b$, the pending update of $y$ erases its only record. The record of $a$ contains no information about $b$. The solo output of $y$ therefore differs from $b$.

In either case Lemma $U_3$ gives a continuation of the four processes with two distinct outputs. Both belong to their four inputs.

### Execution

Choose disjoint five-process blocks and one terminal block. The terminal block has six processes for even $k$ and four for odd $k$.

1. All processes scan $(\bot,\bot,\bot)$.
2. Perform every required preparation on $Y$. Memory is $(*,\bot,\bot)$.
3. For a six-process terminal block, advance its $r$ until decision or readiness on $Z$. Memory is $(*,*,\bot)$.
4. Execute the five-process virtual prefixes successively. Each starts with the updates of $a,b$ giving $(a_0,b_0,\bot)$ and leaves $(*,*,\bot)$.
5. Execute the terminal block, starting with its updates of $a,b$ giving $(a_0,b_0,\bot)$. For the six-process block count the earlier decision of $r$, if any, once.
6. Execute every required five-process completion. Each starts with three consecutive updates giving $(x_0,y_0,u_Z)$.

No process scans a foreign record. Each block reproduces its independent states and observations. Its outputs belong to its own inputs. Distinct blocks therefore give disjoint sets of outputs.

## 7. Count

For $k=2h$, take $h-1$ five-process blocks and one six-process terminal block. They use

```math
5(h-1)+6=5h+1
```

processes and give $2(h-1)+3=k+1$ distinct outputs.

For $k=2h+1$, take $h$ five-process blocks and one four-process terminal block. They use

```math
5h+4
```

processes and give $2h+2=k+1$ distinct outputs.

Surplus processes remain idle after their initial scans. This contradicts agreement and proves Theorem 4. ∎

## 8. Processes with identifiers

**Theorem 5.** Let $k\ge1$. No deterministic obstruction-free protocol with three registers solves $k$-set agreement among $n$ processes with identifiers when $2n\ge5k+4$ and there are at least $n$ input values.

**Proof.** Fix distinct inputs. Classify each process by its solo execution as in Section 3. The types may differ between processes. Lemma $U_m$ does not require anonymity.

All choices of blocks, their members and their preparations are made before the execution starts. A process is free until assigned to a block or an individual decision. A process starts on a component if its first update is to that component.

### Blocks

In the following descriptions every writer is undecided, ready to update the specified component and has seen only itself. A writer may have made its initial scan only, or have been prepared on its second distinct component.

*Clean block.* Take writers $x,y,z$ on the three components. Their updates replace the entire memory by $(x_0,y_0,z_0)$. The solo output of $x$ belongs to $\lbrace x,y,z\rbrace$. Call the component written by the owner of this output the winning component.

Take a fourth writer $t$ on the winning component. Its first update erases the only record carrying the winning input. The other two records contain no information about that input, so $t$'s solo output differs from $x$'s. All four processes are undecided. Lemma $U_3$ gives two distinct outputs.

Two candidates on each component suffice. Choose the first three writers before calculating the winner and take the fourth writer from the two candidates on the winning component. The unused candidates remain free.

*Five-process block.* Use components $A,B$ with $C$ empty. Take $a,x$ on $A$ and $b,y$ on $B$. The fifth writer $t$ must be available on either component, with the choice made after the calculation of Section 4. Different candidates may supply the two choices.

We recall why this works with identifiers. The updates of $a,b$ give $(a_0,b_0,\bot)$. In the virtual protocol on $A,B$, supply $\bot$ for $C$. Replace the first pending update of a process $u$ to $C$ by its provisional decision $F(u)$, its solo output after the hypothetical updates of $x,y,u$ giving $(x_0,y_0,u_C)$. Leave the real process suspended. A real decision is also a virtual decision.

The virtual protocol is deterministic and obstruction-free. The virtual solo output $w$ of $a$ belongs to $\lbrace a,b,x,y\rbrace$ and is independent of the choice of $t$.

If $w\in\lbrace a,b\rbrace$, choose $t$ on the component holding $w$. Its first update erases the only record carrying $w$. Neither its virtual execution nor its hypothetical completion can observe $w$. The three undecided virtual processes $a,b,t$ therefore have different solo outputs among them. Lemma $U_2$ gives two distinct virtual decisions.

Two real decisions suffice. For one real and one provisional decision by $u$, perform the updates of $x,y,u$ and finish $u$ alone. For two different provisional decisions by $u,v$, perform the updates of $x,y,u$. The four processes $x,y,u,v$ are undecided. The solo output of $u$ is $F(u)$, and $v$ first overwrites $C$, so its solo output is $F(v)$. Apply Lemma $U_3$.

If $w\in\lbrace x,y\rbrace$, it is provisional. Execute $a$'s virtual solo prefix and perform the updates of $x,y,a$, giving $(x_0,y_0,a_C)$. Choose $t$ on the component holding $w$. Its first update erases the only record carrying $w$, since $a$ has not observed either reserve. The four undecided processes $a,x,y,t$ have different solo outputs among them. Apply Lemma $U_3$.

Thus the block uses three writers on one component and two on the other. The calculation determines which component has three writers. Its virtual prefix leaves $C$ empty. Every required completion starts with three consecutive updates replacing the entire memory.

### Terminal blocks

We use at most one terminal block. The following three possibilities suffice.

*Two writers on each of $A,B$.* Memory is $(*,*,\bot)$. Take $a,x$ on $A$ and $b,y$ on $B$. Perform the updates of $a,b$, giving $(a_0,b_0,\bot)$. The solo output of $a$ belongs to $\lbrace a,b\rbrace$. If it is $a$, the first update of $x$ erases its only record. If it is $b$, the first update of $y$ does so. In either case the erasing writer has seen only itself and cannot output the erased input in its solo execution. All four processes are undecided. Lemma $U_3$ gives two distinct outputs.

*One writer on each of $A,B$.* Memory is $(*,*,\bot)$. Perform the updates of the two writers $a,b$, giving $(a_0,b_0,\bot)$. Run $a$ alone to decision. Its output belongs to $\lbrace a,b\rbrace$.

*Four processes starting on $A$.* Memory is $(*,\bot,\bot)$. Take four processes $a,x,y,z$ that have made only their initial scans. Perform the update of $a$, giving $(a_0,\bot,\bot)$. Its solo output is $a$. The first update of $x$ erases the only record of $a$, giving $(x_0,\bot,\bot)$, so its solo output is $x$. All four processes are undecided. Lemma $U_3$ gives two distinct outputs.

In each case no preceding record is visible after the indicated initial updates. The outputs belong to the inputs of the terminal block.

### Choice of the blocks

Assign individual decisions to the processes that decide in their initial scans.

1. While every component has at least two free processes starting on it, take a clean block using such processes. Call a component with the fewest remaining starters $C$. Let $c\le1$ be their number. Keep them free.
2. While each of the other two components has at least three free processes starting on it, take a five-process block using such processes. Call these blocks *provisional*. Name the two components $A,B$ so that at least as many free processes start on $A$ as on $B$.

Write $b$ for the number of free processes starting on $B$. Among the free processes starting on $A$, let $h$ count those updating only $A$ solo, and let $u,v$ count those whose second distinct component is $B,C$, respectively. Put $p=h+u+v$. Initially $p\ge b$ and $b\le2$.

Repeat the following while $v\ge2$.

- If $b<2$ and a provisional block remains, dissolve the last such block, return its five processes to the free ones and continue with the cases below.
- If $b\ge2$ and $p\ge4$, take a clean block. Use two processes counted by $v$ as candidates for $C$, two other processes starting on $A$ as candidates for $A$, and two starting on $B$ as candidates for $B$. Repeat the loop.
- If $b\ge2$ and $p<4$, take the terminal block with two writers on each of $A,B$, using their starting components. End the choice.
- Otherwise $b\le1$ and no provisional block remains. If $u\le1$, exchange $B,C$, exchanging also $u,v$ and $b,c$. Leave the loop.
- If $u\ge2$ and $p\ge6$, take a clean block. Use two processes counted by $u$ as candidates for $B$, two counted by $v$ as candidates for $C$, and two other processes starting on $A$ as candidates for $A$. Repeat the loop.
- In the remaining case $u,v\ge2$ and $4\le p\le5$. Take the terminal block of four processes starting on $A$. End the choice.

A dissolution adds $(2,3)$ or $(3,2)$ to $(p,b)$. Before it, $p\ge v\ge2$ and $b\le1$. Afterwards $p\ge4$, $v\ge2$ and $2\le b\le4$. Hence the next clean block exists and uses at least one process starting on $B$. Each repetition assigns four processes permanently to a clean block. The loop terminates, and $b\le3$ at the end of every repetition.

The exchange of $B,C$ is made only when no provisional block remains and both $b,c$ are at most one. Earlier clean blocks keep their actual components and preparations.

If a terminal block has already been chosen, leave all other free processes unused. Otherwise $v\le1$. Assign the $h$ processes individual decisions.

While $u\ge3$ and $u+b\ge5$, take a five-process block on $A,B$. Use processes starting on $B$ in preference to preparing processes counted by $u$ on $B$.

Such a block can be formed as follows. For the four fixed writers take two processes counted by $u$ on $A$ and two writers on $B$, using $\min(b,2)$ starters on $B$. A fifth writer on $A$ is available since

```math
u-2-\max(0,2-b)\ge1.
```

For the fifth writer on $B$ use another starter on $B$ if available, or prepare the same remaining candidate on $B$. Thus either choice is possible. If the block uses $j$ writers on $B$, it consumes $\min(b,j)$ starters on $B$ and $5-\min(b,j)$ processes counted by $u$.

All remaining five-process blocks now use the same pair $A,B$.

For the last remainder put $a=u+v$ and $r=a+b$. Take

```math
t=\min\bigl(2,a,\lfloor r/2\rfloor\bigr)
```

outputs. For $t=2$ take the terminal block with two writers on each of $A,B$. For $t=1$ take the terminal block with one writer on each. For $t=0$ take no terminal block.

To supply the $t$ writers on $B$, use $\min(b,t)$ starters on $B$ and prepare $\max(0,t-b)$ processes counted by $u$. If $b<t$, then $a\ge2t-b$ and $v\le1$, so $u\ge t-b$. At least $t$ processes starting on $A$ remain available for $A$. Leave all unused processes idle.

The count below replaces the last choices in two exceptional cases. These replacements are made before any preparation or execution. A dissolved block contributes neither a virtual prefix nor a completion.

### Execution

Write memory in the final order $A,B,C$. The only preparations needed are of processes starting on $A$ for their second distinct component. This holds also for clean blocks chosen before an exchange of $B,C$.

1. All processes scan $(\bot,\bot,\bot)$. Those deciding immediately give their own inputs. Memory is $(\bot,\bot,\bot)$.
2. Make all required preparations successively. Each process first overwrites $A$, sees only itself and stops before its first update to another component. Memory after each preparation is $(*,\bot,\bot)$. In particular, preparing a writer on $C$ does not write $C$.
3. Run the processes assigned individual decisions on $A$ successively. Each first overwrites $A$, sees only itself and decides its own input. Memory after each is $(*,\bot,\bot)$.
4. Execute the virtual prefixes of all five-process blocks successively. Each starts with the updates of $a,b$, giving $(a_0,b_0,\bot)$, and leaves $(*,*,\bot)$. Suspend every provisional decision without performing its pending update.
5. Execute the terminal block, if present. A block using $A,B$ starts with its two updates giving $(a_0,b_0,\bot)$. A block of four processes starting on $A$ occurs only when no provisional block remains and no further five-process block was chosen. Its starting memory is therefore $(*,\bot,\bot)$, and its first update gives $(a_0,\bot,\bot)$. After the terminal execution memory may be arbitrary. In the exceptional cases of the count the terminal block has three further writers, one on each component. Immediately after the terminal execution perform their three updates and run one of them alone to decision.
6. Execute the clean blocks successively. Each starts with three updates giving $(x_0,y_0,z_0)$ in the order of its components. Memory after each block may be arbitrary.
7. Execute every required five-process completion. Each starts with three updates giving $(x_0,y_0,u_C)$. Memory after each completion may be arbitrary.

Every block reproduces its independent states and observations. No process scans a record of another block. By validity and the omission argument of Section 1, outputs of different blocks belong to disjoint sets of inputs.

### Count

Let $f,g,s$ count the retained five-process blocks, clean blocks and individual decisions. Let $m$ count the remaining processes, including the terminal block and unused processes. Let $t$ count the outputs taken from the terminal block, or zero if there is none.

Initially use the choices described above. Write $D$ for the guaranteed number of distinct outputs. Then

```math
n=5f+4g+s+m,\qquad D=2f+2g+s+t.
```

Put $P=2g+3s$. The excess is

```math
5D-2n=P+5t-2m.
```

For either early termination of the loop, $m=p+b+c$. In the first case $2\le p\le3$, $2\le b\le3$ and $c\le1$. In the second case $4\le p\le5$ and $b,c\le1$.

For the last remainder put $a=u+v$ and $r=a+b$. Then $m=r+c$. Since $u\le2$ or $u+b\le4$, and $v\le1$, we have $r\le6$.

If $b=3$, a clean block following a dissolution must have been taken, since initially $b\le2$. Thus $g\ge1$.

Suppose $b\ge2$ in the last remainder. No five-process block was taken after the loop, since such a block leaves at most one starter on $B$. No exchange was made either. Before the individual decisions there was at least one free starter on $A$. Indeed, initially $p\ge b$, and each clean block using starters on $B$ takes at most three of at least four starters on $A$. The other kind of clean block requires $b\le1$ and no provisional block. Hence $a=0$ and $b\ge2$ imply $s\ge1$.

The following bounds hold before the terminal replacements.

| Case | $m$ | $t$ | Lower bound on $P$ | Lower bound on $5D-2n$ |
|---|---:|---:|---:|---:|
| Early termination on $A,B$, $b\le2$ | $\le6$ | 2 | 0 | $-2$ |
| Early termination on $A,B$, $b=3$ | $\le7$ | 2 | 2 | $-2$ |
| Early termination on $A$ | $\le7$ | 2 | 0 | $-4$ |
| $r\le1$ | $\le2$ | 0 | 0 | $-4$ |
| $a=0,\ b=2$ | $\le3$ | 0 | 3 | $-3$ |
| $a=0,\ b=3$ | $\le4$ | 0 | 5 | $-3$ |
| $a\ge1,\ 2\le r\le3$ | $\le4$ | 1 | 0 | $-3$ |
| $a=1,\ b=3$ | $\le5$ | 1 | 2 | $-3$ |
| $a\ge2,\ 4\le r\le5$ | $\le6$ | 2 | 0 | $-2$ |
| $r=6$ | $\le7$ | 2 | 2 | $-2$ |

The last row uses $r=6\Rightarrow(u,v,b)=(2,1,3)$.

An excess of $-4$ therefore requires $g=s=0$ and one of the following two cases.

#### Five starters on $A$ and one each on $B,C$

Here $(p,b,c)=(5,1,1)$. The possible triples $(h,u,v)$ are

```math
(1,2,2),\quad(0,3,2),\quad(0,2,3).
```

There is no retained provisional block at this termination. No further five-process block has been chosen.

In each case keep four starters $a,x,y,z$ on $A$. Reserve the fifth starter $p_A$ and the starters $p_B,p_C$ on their respective first components. All seven have made only their initial scans and are undecided.

Memory is $(\bot,\bot,\bot)$. Perform the update of $a$, giving $(a_0,\bot,\bot)$. Its solo output is $a$. The first update of $x$ gives $(x_0,\bot,\bot)$ and its solo output is $x$. Apply Lemma $U_3$ to $a,x,y,z$ to obtain two distinct outputs.

The three reserves remain undecided. Perform their pending updates consecutively, giving

```math
((p_A)_0,(p_B)_0,(p_C)_0).
```

Run $p_A$ alone to decision. Its output belongs to the three reserve inputs and differs from both terminal outputs.

Thus seven processes give three outputs.

#### One starter inside $A,B$ and one on $C$

Here $r=c=1$. The numerical possibilities for $(u,v,b,c)$ are

```math
(1,0,0,1),\quad(0,1,0,1),\quad(0,0,1,1).
```

At least one five-process block exists. Otherwise, without an exchange, the choice of a least populated component $C$ with $c=1$ requires at least one starter on each of $A,B$. With an exchange the new $u$ is at least two. Both contradict $r=1$.

Dissolve the last five-process block. Distinguish the two ways in which it was chosen.

**Provisional block.** No exchange or subsequent five-process block occurred. No individual decision or clean block removed a process. Immediately before this provisional block there were six free starters on $A,B$. Each side had at least three, so each had exactly three.

After its choice the names $A,B$ were assigned with $p\ge b$. Thus the remaining starter was on $A$. The dissolved block supplied two starters on $A$ and three on $B$.

**Block chosen after the loop.** Let $d$ be the number of starters on $B$ used by the dissolved block. Before its choice $b\le2$, since $g=0$. The block used every remaining starter on $B$, since it used at least two writers there. Hence the remaining starter was on $A$.

The dissolved block supplied $5-d$ starters on $A$ whose second distinct component is $B$. Prepare $3-d$ of these on $B$. The other two stay on $A$.

Consequently $(0,0,1,1)$ is impossible. The following table gives every remaining possibility. The spare starter on $A$ may have second component $B$ or $C$ in every row.

| Dissolved block | Starters on $A,B$ including the spare | Preparations from $A$ to $B$ | Writers on $A,B,C$ |
|---|---|---:|---|
| Provisional | $(3,3)$ | 0 | $(3,3,1)$ |
| After the loop, $d=2$ | $(4,2)$ | 1 | $(3,3,1)$ |
| After the loop, $d=1$ | $(5,1)$ | 2 | $(3,3,1)$ |
| After the loop, $d=0$ | $(6,0)$ | 3 | $(3,3,1)$ |

In each row perform the indicated preparations together with all other preparations, before any virtual prefix. Each prepared writer first overwrites $A$, sees only itself and stops before updating $B$. Memory remains $(*,\bot,\bot)$.

Name the resulting writers $a,x,p_A$ on $A$, $b',y,p_B$ on $B$ and $p_C$ on $C$. All seven are undecided and have seen only themselves.

Execute all retained five-process virtual prefixes. Memory is $(*,*,\bot)$. Perform the pending updates of $a,b'$, giving

```math
(a_0,b'_0,\bot).
```

The solo output of $a$ belongs to $\lbrace a,b'\rbrace$. The pending update of $x$ or $y$ erases its only record. The erasing writer has a different solo output. All four processes $a,b',x,y$ are undecided. Lemma $U_3$ gives two distinct outputs among these four inputs.

The three reserves remain undecided. Perform their updates consecutively, giving

```math
((p_A)_0,(p_B)_0,(p_C)_0).
```

Run $p_A$ alone to decision. Its output belongs to the reserve inputs, which are disjoint from the four terminal inputs.

Finally execute the deferred completions of all retained five-process blocks. Each first overwrites the entire memory.

In every row the seven processes give three distinct outputs. No foreign record is scanned.

#### Conclusion

In either exceptional case the contribution of the seven processes is

```math
5\cdot3-2\cdot7=1.
```

All other retained five-process blocks contribute zero. Every remaining case in the table has excess at least $-3$.

Consequently

```math
5D-2n\ge-3.
```

For $2n\ge5k+4$ this gives $5D\ge5k+1$, so $D\ge k+1$, contradicting agreement. ∎

## 9. Comparison and limits

The general lower bound of [1, Corollary 33] is $\lfloor(n-1)/k\rfloor+1$ registers. It excludes three registers precisely when $n\ge3k+1$.

| $k$ | [1], minimum $n$ | Theorem 4, minimum $n$ | Theorem 5, minimum $n$ |
|---|---:|---:|---:|
| 1 | 4 | 4 | 5 |
| 2 | 7 | 6 | 7 |
| 3 | 10 | 9 | 10 |
| 4 | 13 | 11 | 12 |
| 5 | 16 | 14 | 15 |
| 6 | 19 | 16 | 17 |
| 7 | 22 | 19 | 20 |
| 8 | 25 | 21 | 22 |

Theorem 4 improves this threshold for every $k\ge2$ and matches it for $k=1$. It uses anonymity and the stated size of the input set. The size $6(N-1)+3k+1$ suffices for every $n\ge N$, by leaving surplus processes idle.

Theorem 5 improves the threshold $3k+1$ exactly for $k\ge4$, for processes with identifiers and with only $n$ input values. For example, it excludes three registers from $n=12$ on for $k=4$, and from $n=252$ on for $k=100$, where the general bound gives $n=13$ and $n=301$.

For the stated $n$ and input sets the theorems give a lower bound of four registers. They do not settle the exact space requirement in general. Anonymous protocols with $n-k+1$ registers are known [2], so three registers suffice when $n=k+2$. The intervening cases remain outside this proof.

## 10. Script

`sim/packing.py` checks the choice of the blocks in Section 8 for all 293 930 vectors of type counts with at most 12 processes that do not decide immediately, and for all choices of the winning components and of the majority sides. All 85 combinations of terminal counts allowed by the proof occur, including the exceptional cases, and the minimum of $5D-2n$ is $-3$. The candidates are selected in one fixed order. The script does not check the lemmas, and larger counts rest on the table in Section 8.

## References

1. F. Ellen, R. Gelashvili, L. Zhu. Revisionist simulations: a new approach to proving space lower bounds. SIAM Journal on Computing, 2024. doi:10.1137/20M1322923. arXiv:1711.02455.
2. Z. Bouzid, M. Raynal, P. Sutra. Anonymous obstruction-free $(n,k)$-set agreement with $n-k+1$ atomic read/write registers. arXiv:1507.00474.
