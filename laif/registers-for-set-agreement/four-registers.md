# Set agreement among anonymous processes with four registers

**Theorem 6.** No deterministic anonymous obstruction-free protocol with four registers solves $k$-set agreement among $n\ge N_4(k)$ processes, where

```math
N_4(2h)=7h+2\quad(h\ge1),\qquad
N_4(2h+1)=7h+5\quad(h\ge0),
```

provided the input set has at least $17(16\lfloor k/2\rfloor+300)+1$ values.

## 1. Model and univalence

The processes are asynchronous, have no identifiers and run the same code. Each starts with one input. Every output must be an input and at most $k$ different outputs may occur in one execution. From every reachable configuration an undecided process running alone eventually decides.

Four initially empty multi-writer registers of unbounded size can be simulated by a snapshot object. A scan reads all four components atomically. An update blindly replaces one component. We can start with a scan, alternate scans and updates and decide only after scans. Insert ignored scans and simulate consecutive scans locally from the same view. This preserves correctness and solo termination.

A process *covers* a component when its next step is an update there. Its record is already determined. A cover writes the indicated components consecutively without intervening scans. We denote empty entries by $\bot$, arbitrary entries by $*$ and records by their writers with subscripts.

Use distinct inputs and name processes by their inputs. If some processes can be omitted without changing the others' observations, leave them idle and give them inputs of the others. Validity then confines the others' outputs to their own inputs. In particular a solo execution from the start returns the process's input.

**Lemma $U_m$** ([three-registers.md](three-registers.md), Section 2). From a reachable configuration of a deterministic obstruction-free protocol on $m$ components, consider continuations by $m+1$ specified undecided processes. If each continuation produces at most one distinct output during that continuation, all outputs in all such continuations coincide.

The lemma requires neither anonymity nor validity. We use $m=3,4$.

## 2. Preparation

Classify a solo execution from empty memory by immediate decision or by its first updated component and its second distinct updated component, if any. There are $1+4\cdot4=17$ types. Put $h=\lfloor k/2\rfloor$. We have $16h+301$ candidate inputs of one type. We select the actual inputs before execution.

All selected processes first scan empty memory. Immediate decisions give individual outputs. If the type uses only $X$, run the processes successively. Each overwrites $X$ before scanning again and decides its own input.

Otherwise let $X,Y$ be the first two distinct components. Prepare all required $Y$ writers successively up to their first pending update there. Each first overwrites $X$ and sees only itself. Memory remains $(*,\bot,\bot,\bot)$. The rest still cover $X$. Call these independent writers singletons.

Order the candidates arbitrarily. Open an increasing pair $x,y$ by their singleton updates on $X,Y$ respectively, giving

```math
(x_0,y_0,\bot,\bot).
```

Consider their next scans. Use fixed tie breaking throughout.

* A decision gives a *cheap decision* belonging to the pair by omission.
* If both scans lead outside $X,Y$, take both scans. They give either *different exits* on the two outside components or an *immediate common exit* on one component $Z$.
* If neither decides and at least one stays inside, freeze one such writer, the secondary, after its scan leaves it covering an inside component $I$. Call the other inside component $J$. Run the other writer, the primary, to decision or first readiness outside. In the latter case call its target $Z$. Now advance the secondary to decision or first readiness outside. Either decision is cheap. Different targets give different exits. Two targets $Z$ give a *convertible pair*. Here we may also leave the secondary on $I$ throughout, with exactly the same primary state on $Z$.

Solo termination justifies the stopping rules. Preparation leaves $(*,*,\bot,\bot)$ and exposes only pair inputs. In common and convertible cases call the remaining component $W$.

## 3. Selecting inputs

Colour increasing pairs by cheap decision, different exits, immediate common exit with its $Z$, or convertible pair with its $I,Z$ and primary position. This takes at most $1+1+2+8=12$ colours.

Among any 301 candidates take the first 24 as rows and the last 277 as columns. In each column at least 12 row pairs have equal colours, since a colour occurring $d>0$ times gives at least $d-1$ pairs. There are only $12\binom{24}{2}$ choices of row pair and colour. Two columns therefore repeat a choice. These two rows and two columns give four cross pairs of one colour.

Remove such quartets successively $4h+1$ times. At least $h+1$ quartets have the same alternative when we group cheap decisions together, different exits together, and both kinds of common target by $Z$ alone.

Use one quartet per block and a separate one for the extra pair when needed. Unused candidates supply all additional singletons. Only cross pairs within a quartet need the same colour. No Ramsey bound is needed.

## 4. Two outputs with a common target

An ordinary block has seven processes. A terminal block for two outputs has five. All preparations finish with $Z,W$ empty. At execution only $W$ need be empty.

Write triples in $I,J,Z$ order, taking $I=X,J=Y$ for immediate exits. An opening triple $A=(a,b,c)$ gives memory

```math
(a_I,b_J,c_Z,\bot).
```

The terminal block runs directly on four components. The ordinary block has a reserve triple $R=(d,e,f)$ and a spare $v$. Run $a,b,c,v$ virtually on three components, supplying $\bot$ for $W$.

A real decision counts as a virtual decision. At first readiness on $W$ freeze the writer $u$ and count as its provisional decision $F(u)$ its solo output after the hypothetical cover $R,u$ giving

```math
(d_I,e_J,f_Z,u_W).
```

This continuation is reachable. The calculation uses only the frozen state and fixed reserve records. The virtual protocol is deterministic and obstruction-free, since a solo run reaches decision or readiness on $W$.

Stop at two different virtual decisions.

* Two real decisions suffice.
* For one real and one provisional decision perform the defining cover and solo for the provisional one.
* For two provisional values $F(u)\ne F(w)$ perform $R,u$. The five processes $d,e,f,u,w$ are undecided. The solo of $w$ begins by overwriting $W$, so the two solos give $F(u),F(w)$. Lemma $U_4$ gives two different real outputs.

Every completion starts with a full cover and can be deferred.

### Comparisons

For each block size separately suppose no allowed execution gives two different outputs. All writers below are undecided after preparation and after the opening updates.

In an ordinary block $U_3$ gives a common virtual output for the opening writers and spare. In a terminal block $U_4$ gives a common real output for all five. Denote an opening writer's solo value by $D$. It depends only on the indicated opening and reserve states. We can change preparations of unused writers between calculations.

* To displace an opening writer, let the spare overwrite its component and run an unchanged opening writer alone. The memory is the displayed opening memory with just that entry replaced. Univalence equates the two calculations. In the terminal case the fifth writer may stay idle throughout the comparison.
* To displace a reserve writer, follow the same opening solo. A real decision already gives equality. Otherwise perform $R,u$ at the freeze. The undecided five are $d,e,f,u,v$. Compare $u$ alone with $v$ overwriting the displaced entry followed by $u$ alone. The second memory is the displayed completion memory with that one substitution. Lemma $U_4$ gives equality.

If all inside positions are independent singletons and both $Z$ positions come from one pair (just one position for the terminal block), $D$ belongs to that pair.

Indeed, omission leaves only these inputs. For any winning inside singleton prepare a further singleton on its component. For an opening winner the spare's solo first erases the only record carrying the winner, even allowing for a provisional completion.

For a reserve winner the calculation must be provisional. After $R,u$ the spare's solo erases the winner before scanning, and $u$ had seen no reserves before freezing. Either solo differs by omission, contradicting the corresponding univalence.

The terminal five include the unused partner. These eraser preparations are chosen before execution.

## 5. Immediate common exit

Take a row $a$, a column $b$ and a spare $t$ from the quartet. The remaining four processes (two terminally) are fixed inside singletons. Write $D(p,q)$ for the calculation with $p$ opening and $q$ reserved on $Z$, or $D(p)$ terminally.

For three coexisting $Z$ writers all six ordered choices give equal values. We may change either position to the unused writer by Section 4, for instance

```math
(p,q),(r,q),(r,p),(q,p),(q,r),(p,r).
```

Terminally all three single choices agree by opening replacement.

Freeze $a,b$ after their opening scans. By Section 4 the winner is $a$ or $b$. We may choose $t$ after calculating it since $t$ was unused.

If $a$ wins, take the other row as $t$. Freeze $a$, let $t$ overwrite $X$ and freeze $t$. Freeze $b$ either just before the overwrite or just after it, calling the latter state $b'$.

Memory changes from $(a_0,b_0,\bot,\bot)$ to $(t_0,b_0,\bot,\bot)$. The states of $a,t$ coincide across histories. Thus

```math
a=D(a,b)=D(a,t)=D(b',t),
\qquad\text{or terminally}\qquad a=D(a)=D(t).
```

The last calculation excludes $a$ by omission.

If $b$ wins, take the other column as $t$. Freeze $b$, overwrite $Y$ with $t$ and freeze $t$. Freeze $a$ before or after the overwrite, giving $a$ or $a'$. The new memory is $(a_0,t_0,\bot,\bot)$. Now

```math
b=D(a,b)=D(t,b)=D(t,a'),
\qquad\text{or terminally}\qquad b=D(a)=D(t).
```

Again the last calculation excludes the winner. This proves both block sizes.

## 6. Convertible pairs

Name the two primaries $p,q$ and the two secondaries $s,t$ according to the quartet colour. Each primary can be paired with either secondary. Write $P=(p,s)$ and $Q=(q,t)$ in role order.

Use $p,q$ for the prepared primary states, $s_i,t_i$ for the stopped secondaries on $I$ and $s_z,t_z$ for the advanced states on $Z$. Write $j,d,e$ for independent singletons, normally on $J,I,J$ respectively.

Every ordinary comparison in this section uses exactly $p,s,q,t,j,d,e$. Every terminal comparison uses $p,s,q,t,j$.

For every row read an opening $a,b,c$ as memory $(a_I,b_J,c_Z,\bot)$ and a reserve $d,e,f$ as completion memory $(d_I,e_J,f_Z,u_W)$. The replacement column names the spare and the writer it displaces. The overwrite changes just the displaced entry.

All seven or five are undecided at opening. In ordinary reserve comparisons the five at the full cover are precisely the listed reserve, the frozen opening writer and the incoming spare.

### Exchanging the pairs

Prepare $P$ then $Q$ independently before opening. The table specifies both secondary stops, including the spare's preparation.

| Stops | Opening | Reserve | Replacement |
|---|---|---|---|
| $s_z,t_i$ | $t_i,j,p$ | $d,e,s_z$ | $q$ displaces $s_z$ |
| $s_i,t_i$ | $t_i,j,p$ | $d,e,q$ | $s_i$ displaces $t_i$ |
| $s_i,t_z$ | $s_i,j,p$ | $d,e,q$ | $t_z$ displaces $p$ |

Between successive rows only the unused secondary changes preparation. The primary is unchanged.

Terminally prepare both with stops $s_i,t_i$.

| Opening | Replacement | Idle |
|---|---|---|
| $t_i,j,p$ | $q$ displaces $p$ | $s_i$ |
| $t_i,j,q$ | $s_i$ displaces $t_i$ | $p$ |

It remains to show that the first calculation belongs to $P$ and the last, after replacement, to $Q$.

### Removing the outside secondary

We give the comparisons for the first endpoint. For the last exchange $p,s$ with $q,t$ throughout, including preparation order, and interchange the two ordinary $Z$ positions. Inside positions stay fixed. The target $K$ below is determined separately for each endpoint.

Thus for the last endpoint the ordinary opening ends in $t_z$ and the reserve in $q$. When a mixed writer replaces $t_z$, it replaces the opening $Z$ entry.

Use two preparations, called $B$ and $C$. Write $[q,t]$ for the memory with their singleton records in their original $X,Y$ positions and both outside components empty, irrespective of role order.

* In $B$ open $[q,t]$ and let only $t$ scan, giving $t_i$. Overwrite $t$'s original component with $s$, giving $[q,s]$.
* In $C$ start directly with $[q,s]$. Keep $t$ as an independent singleton on the component indicated below.

In both preparations let $q$ scan $[q,s]$ and stop immediately. Call this state $r$ and its target $K$. It covers $I,J$ or $Z$, since the primary of this cross pair either stays inside on its first scan or immediately covers $Z$.

Now overwrite $q$'s original component with $p$, giving $[p,s]$. Neither $p$ nor $s$ has scanned a foreign record. Finish $P$ normally with the indicated stop.

All these scans precede every block opening. In particular $r$ is identical in $B,C$ and has never seen $t$.

For the next tables the ordinary reserve is always $d,e,s_z$ unless explicitly changed. Terminally omit the reserve, stop $s$ on $I$ and include it as the idle fifth writer unless otherwise specified. A singleton subscript indicates its chosen component.

If $K=I$ or $K=J$ use the following rows for that target in order.

| Target | Preparation | Opening | Replacement |
|---|---|---|---|
| $I$ | $B$ | $t_i,j,p$ | $r$ displaces $t_i$ |
| $I$ | $C$ | $r,j,p$ | $t_I$ displaces $r$ |
| $J$ | $B$ | $t_i,j,p$ | $r$ displaces $j$ |
| $J$ | $B$ | $t_i,r,p$ | $j_I$ displaces $t_i$ |
| $J$ | $C$ | $j_I,r,p$ | $t_J$ displaces $r$ |

Here $t_I$ is a singleton, distinct in state from $t_i$. In the $J$ case the displaced $j$ is prepared afresh on $I$ in the second calculation.

If $K=Z$ use these ordinary comparisons.

| Preparation | Opening | Reserve | Replacement |
|---|---|---|---|
| $B$ | $t_i,j,p$ | $d,e,s_z$ | $r$ displaces $s_z$ |
| $B$ | $t_i,j,p$ | $d,e,r$ | $s_i$ displaces $t_i$ |
| $C$ | $s_i,j,p$ | $d,e,r$ | $t_I$ displaces $s_i$ |
| $C$ | $t_I,j,p$ | $d,e,r$ | $s_z$ displaces $r$ |

Terminally use the following comparisons for $K=Z$.

| Preparation | Opening | Replacement | Idle |
|---|---|---|---|
| $B$ | $t_i,j,p$ | $r$ displaces $p$ | $s_i$ |
| $B$ | $t_i,j,r$ | $s_i$ displaces $t_i$ | $p$ |
| $C$ | $s_i,j,r$ | $t_I$ displaces $s_i$ | $p$ |
| $C$ | $t_I,j,r$ | $p$ displaces $r$ | $s_i$ |

In every table the next calculation uses exactly the states left in the indicated positions by the comparison. Switching to $C$ occurs only once $t_i$ has disappeared. Changing the stop of $s$ occurs only while its state is unused.

At the end prepare $P$ alone, with the same inside singletons and $q$ free as the singleton eraser of Section 4. This preserves the calculation and forces its value into $P$.

The exchanged tables force the other endpoint into $Q$, a contradiction since the pairs are disjoint.

## 7. Other alternatives and terminal reserves

### Different exits

An ordinary block uses two disjoint cross pairs and singleton writers $x,y$ on $X,Y$. Prepare both pairs. Open with $x,y$ and the first pair $z,w$ on $Z,W$, giving

```math
(x_X,y_Y,z_Z,w_W).
```

The solo of $x$ returns one of these four inputs.

If the first pair wins, overwrite both outside records with the second pair and run $x$ alone. The result excludes the first pair. Apply $U_4$ to the five undecided processes $x,y,z$ and both second-pair writers, leaving $w$ idle after opening.

If an inside singleton wins, use a fresh singleton on its component in place of the second pair. The solo of this fresh singleton erases the winner and differs. Use $x,y,z,w$ and the singleton for $U_4$. The original calculation is independent of the second pair.

Thus at most six processes suffice.

For two terminal outputs take five singletons, two on $X$, two on $Y$ and one more on $X$. Before any full cover, open with one on each inside component, giving $(x_X,y_Y,\bot,\bot)$. The solo of $x$ returns $x$ or $y$. The corresponding spare erases the winner and solos differently. Apply $U_4$ to all five.

For three outputs prepare an additional cross pair on $Z,W$ and two singletons on $X,Y$. After the five run, execute this four-process cover and finish its $X$ writer alone.

### Immediate common exit or convertible pair

For two terminal outputs use the five of Section 5 or 6.

For three add two singletons on $X,Y$ and a disjoint pair prepared last with both writers on $Z$, advancing the convertible secondary during preparation.

Immediately run one pair member alone to decision or first readiness on $W$. Its first update is on $Z$. It sees only pair information and leaves $(*,*,*,\bot)$.

A decision supplies the extra output. Otherwise its partner still covers $Z$. After the five run, execute the two singleton updates, the partner's $Z$ update and the pending $W$ update before any scan. Finish the singleton $X$ writer alone.

In either case omission confines the extra output to the four additional inputs.

### Cheap decisions

Each ordinary or two-output terminal block uses two disjoint cross pairs. For three terminal outputs use a third pair from the extra quartet. Run each pair through its cheap decision before opening the next. No reserve is needed.

## 8. Execution and count

Choose the witnessing schedules in advance.

1. All selected processes scan empty memory.
2. Perform all singleton preparations on $Y$, including those for pair members.
3. Perform the pair and mixed preparations of every block, each starting by replacing $X,Y$.
4. For three terminal outputs prepare the extra reserve last, including the advance towards $W$ when required.
5. Run all ordinary virtual prefixes, each replacing $X,Y,Z$ before scanning and leaving $W$ empty.
6. Execute the terminal opening and its continuation, then the extra full reserve if pending.
7. Run all deferred completions and ordinary full covers. Each begins by replacing all four entries.

In the different-exit case there are no virtual prefixes. Cheap decisions follow their separate order above.

Thus each block reproduces its independent observations. By omission its outputs belong to its own inputs. The blocks and extra reserve are disjoint.

| $k$ | Ordinary blocks | Terminal outputs | Processes at most |
|---|---|---|---|
| $2h$ | $h-1$ | $3$ | $7(h-1)+9=7h+2$ |
| $2h+1$ | $h$ | $2$ | $7h+5$ |

At most $h+1$ quartets are needed, and the candidate pool more than covers the singleton positions. Surplus processes stay idle.

The resulting $k+1$ distinct outputs contradict agreement. ∎

## 9. Comparison and limits

The general lower bound of [1, Corollary 33] is $\lfloor(n-1)/k\rfloor+1$ registers. It excludes four registers precisely when $n\ge4k+1$.

| $k$ | [1], minimum $n$ | Theorem 6, minimum $n$ |
|---|---:|---:|
| 1 | 5 | 5 |
| 2 | 9 | 9 |
| 3 | 13 | 12 |
| 4 | 17 | 16 |
| 5 | 21 | 19 |
| 6 | 25 | 23 |
| 8 | 33 | 30 |
| 10 | 41 | 37 |
| 20 | 81 | 72 |
| 100 | 401 | 352 |

Theorem 6 improves this threshold for every $k\ge3$ and matches it for $k\le2$. It uses anonymity and the stated size of the input set, which may be infinite. For processes with identifiers and $n$ input values see [four-registers-identifiers.md](four-registers-identifiers.md).

Anonymous protocols with $n-k+1$ registers are known [2], so four registers suffice when $n=k+3$. The intervening cases remain outside this proof.

## References

1. F. Ellen, R. Gelashvili, L. Zhu. Revisionist simulations: a new approach to proving space lower bounds. SIAM Journal on Computing, 2024. doi:10.1137/20M1322923. arXiv:1711.02455.
2. Z. Bouzid, M. Raynal, P. Sutra. Anonymous obstruction-free $(n,k)$-set agreement with $n-k+1$ atomic read/write registers. arXiv:1507.00474.
