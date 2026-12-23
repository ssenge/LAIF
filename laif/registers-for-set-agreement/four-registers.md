# Set agreement among anonymous processes with four registers

**Theorem 6.** Let $k\ge1$. No deterministic anonymous obstruction-free protocol with four registers solves $k$-set agreement among $n$ processes when

```math
n\ge 7k/2+19
```

and the input set is sufficiently large as a function of $n$.

## 1. Model and conventions

The processes are asynchronous, have no identifiers and run the same deterministic code. Each starts with one input. Validity requires every output to be an input. Agreement permits at most $k$ distinct outputs in an execution. Obstruction-freedom requires every undecided process running alone from a reachable configuration eventually to decide.

Replace the four multi-writer registers of unbounded size by a snapshot object with four components. A scan returns all components atomically. An update replaces one component without reading memory. This suffices to simulate registers. Initially every component contains $\bot$.

We may assume that scans and updates alternate, that processes start with a scan and that decisions occur only after scans. Insert ignored scans where necessary and simulate consecutive scans locally using the same view.

A process *covers* a component if its next step is an update to that component. A pending update has its component and contents determined. Consecutive updates displayed together have no intervening scans. Subscripts denote actual written records.

We use distinct inputs and identify processes with their inputs.

Suppose some processes can be omitted from an execution without changing the states and observations of the others. Leave the omitted processes idle and give them inputs of the others. By validity every output of the others belongs to their inputs. We call this the omission argument.

In particular, a process running alone from the start decides its own input.

## 2. Univalence

**Lemma $U_m$.** Let $H$ be a reachable configuration of a deterministic obstruction-free protocol with $m$ components. Suppose that in every continuation by specified $m+1$ undecided processes at most one distinct value is output during the continuation. Then every output in every such continuation has the same value.

This is Lemma $U_m$ of [three-registers.md](three-registers.md), Section 2. Its proof there works for every $m\ge1$ and uses neither anonymity nor validity. We use $m=3,4$, also after identifying some outputs.

## 3. Preparation

Classify inputs by their solo executions from empty memory. There are $1+4\cdot4=17$ types, according to immediate decision or the first updated component and the second distinct updated component, if any.

Take inputs of one type. All processes first scan empty memory.

Immediate decisions give individual outputs. If the common type uses only $X$, run the processes successively. Each first overwrites $X$, sees only itself and decides its input.

Otherwise name the first two distinct components $X,Y$. Prepare any required singleton writers on $Y$ successively until their first pending update there. Each first overwrites $X$ and sees only itself. Memory remains $(*,\bot,\bot,\bot)$, where $*$ denotes an arbitrary entry. The remaining writers cover $X$.

Take an ordered pair $x,y$, where $x$ still covers $X$ and $y$ has been prepared on $Y$ as above. Open the pair by the consecutive updates of $x$ and $y$, giving

```math
(x_0,y_0,\bot,\bot).
```

Neither has seen the other. Consider their next scans of this memory.

**Case 1.** If either decides, execute that scan. Its output belongs to $\lbrace x,y\rbrace$. This costs two processes.

**Case 2.** Suppose neither decides and one becomes ready on $X$ or $Y$. Call this component $I$ and the other original component $J$. Execute that scan and stop its owner.

Run the other process until decision or first readiness outside $X,Y$. A decision costs two processes. Otherwise call its target $Z$ and the remaining component $W$.

Memory is $(*,*,\bot,\bot)$. Both writers have seen at most their pair's information. We have an $I,Z$ pair.

Alternatively advance the stopped writer until decision or first readiness outside $X,Y$. This gives a cheap decision, a $Z,W$ pair or a $Z,Z$ pair. Memory remains $(*,*,\bot,\bot)$.

In the last alternative call the original $Z$ writer *primary* and the other *secondary*. The primary state is unchanged whether the secondary stops on $I$ or advances to $Z$.

**Case 3.** If both next scans leave $X,Y$ for different components, execute both scans. They give a $Z,W$ pair with memory $(x_0,y_0,\bot,\bot)$.

**Case 4.** If both leave for the same component $Z$, execute both scans. They give two $Z$ writers with the same unchanged memory.

Both writers in Cases 3 and 4 have scanned the opening pair and nothing foreign.

Fix the choices in Case 2 deterministically, preferring a cheap decision whenever available. By Ramsey's theorem we may assume that every increasing pair has the same alternative, including the component names and the assignments of writers. The input bound is given in Section 8.

## 4. Labels and virtual decisions

For a preparation pair identify its two inputs in the output alphabet. Its label is the pair itself. Each singleton has its own label. The protocol and all written records remain unchanged.

Different labels have disjoint sets of real inputs. Thus two decisions with different labels are different real decisions. Decisions with the same label may coincide or differ.

Initially consider blocks in which every writer comes from a different preparation group. A writer may have seen both inputs of its own group. Consequently its pending record carries information from at most that group.

Let $A$ and $R$ be opening and reserve covers of $X,Y,Z$. Write their updates as $A_X,A_Y,A_Z$ and $R_X,R_Y,R_Z$. Let $t$ be a spare.

Perform $A$, giving

```math
(A_X,A_Y,A_Z,\bot).
```

Run the three opening writers and $t$ virtually on $X,Y,Z$, supplying $\bot$ for $W$.

A real decision gives its label. At first readiness on $W$ freeze $u$ and give it the provisional label $F(u)$ of its solo output after the hypothetical consecutive updates of $R,u$, giving

```math
(R_X,R_Y,R_Z,u_W).
```

The calculation depends only on the frozen state and the fixed reserve updates. It is reachable and terminates. The virtual protocol is deterministic and obstruction-free.

The four virtual participants are initially undecided. Different virtual solo outputs therefore give two different virtual decisions by Lemma $U_3$.

Stop at two different labels.

- Two real decisions suffice.
- For one real and one provisional decision perform the defining completion of the latter.
- For two provisional decisions by $u,v$ perform $R,u$. The five processes $R_X,R_Y,R_Z,u,v$, named here by their updates, are undecided. The solo output of $u$ has label $F(u)$. The solo execution of $v$ first overwrites $W$ and gives $F(v)$. Lemma $U_4$ gives two different real labels.

Every required completion overwrites all four components before scanning.

The same argument applies when opening and reserve writers have shared preparation histories, provided the indicated frozen states coexist. Independence is needed for the omission arguments below.

## 5. Pairs supplying different components

Suppose preparation supplies $Z,W$ pairs.

Take singleton writers on $X,Y$ and writers on $Z,W$ from different pairs. Their updates give

```math
(x_0,y_0,z_0,w_0).
```

Calculate $x$'s solo output label. It belongs to one of these four groups by omission.

Choose a fifth writer from another group covering the winning component. Its first update erases the only record carrying the winning label. Its solo output differs.

All five are undecided. Lemma $U_4$ gives two different real labels.

This uses at most three pair roles and three singleton roles.

## 6. A convertible secondary writer

Suppose preparation supplies a primary $Z$ writer and a secondary writer selectable on $I$ or $Z$.

Use four different pairs for the two primary $Z$ writers and the two secondary $I$ writers of $A,R$. Supply both $J$ writers individually. Keep a third singleton available.

Calculate the virtual solo output label $v$ of the opening $I$ writer. By omission it belongs to one of the six groups.

If $v$ belongs to an opening writer on $I$ or $J$, prepare the singleton spare there. Its first update erases the only record carrying $v$. Its virtual solo output differs, including any hypothetical completion. Apply Section 4.

If $v$ belongs to a reserve writer on $I$ or $J$, the decision is provisional. Execute the calculated prefix and then the cover $R,u_W$ with the frozen writer $u$, which has not scanned since and has seen no reserve information. Prepare the spare on the winning component. Its solo execution from this configuration begins by erasing the only record carrying $v$. Apply Lemma $U_4$ to the three reserve writers, the frozen writer and the spare, all undecided after the cover.

### The winner is on $Z$

Replace the opening $I$ writer $a$ by the fresh singleton $s$ on $I$. Keep all other writers and reserves fixed. Calculate $s$'s virtual solo label $v'$ after the modified opening.

If $v'\ne v$, retain the original opening and use $s$ as spare. Its first update overwrites $a$'s record. The resulting memory and its own state are exactly those of the modified calculation. Hence its virtual solo label is $v'$. Apply Section 4.

Suppose $v'=v$. Use the modified opening. In the preparation of its own pair, before any other pair is opened, advance the displaced secondary writer $a$ to $Z$.

This changes neither its primary partner's state nor any other selected writer's state. Its preparation writes only to $X,Y$, which the opening replaces. The calculation of $v'$ is therefore unchanged.

The spare $a$ knows at most its own pair. Its label differs from the winning $Z$ label, since the four pair roles are distinct.

If the opening $Z$ writer wins, $a$ first erases its record and has a different virtual solo label. Apply Section 4.

If the reserve $Z$ writer wins, execute $s$'s calculated prefix and the reserve cover with $s_W$. Neither $s_W$ nor the other reserve records carries the winning label. The solo execution of the spare from this configuration begins by erasing it. Apply Lemma $U_4$ to the three reserve writers, $s,a$, all undecided.

Thus four pair roles and three singletons suffice in every case.

## 7. Both scans immediately cover $Z$

Here use seven distinct inputs without identifying any outputs.

Take singleton covers $A,R$ of $X,Y$, a pair $a,b$ on $X,Y$ and a seventh singleton $t$ selectable on either component.

Suppose no such preparation and execution gives two different real outputs.

For two coexisting frozen $Z$ writers $p,q$ perform $A,p$, giving

```math
(A_X,A_Y,p_Z,\bot).
```

Run the opening $X$ writer alone virtually. Use $R,q$ as reserve. Call the resulting real or provisional value $D(p,q)$.

A real decision ends the calculation. Otherwise freeze the opening writer $u$ on $W$, perform the hypothetical cover

```math
(R_X,R_Y,q_Z,u_W)
```

and take $u$'s solo output.

Thus $D$ depends only on the two frozen states and the fixed singleton covers. Earlier memory is overwritten. The unused frozen writers take no steps. Obstruction-freedom gives existence and determinism gives uniqueness.

### Three coexisting frozen writers

Let $p,q,r$ coexist on $Z$.

After $A,p$ the four undecided virtual participants are the two opening writers, $p,r$. The reserves are the two reserve writers and $q$.

Two different virtual decisions would give two real outputs by Section 4. Lemma $U_3$ therefore gives virtual univalence.

Compare the opening $X$ writer's solo execution with the continuation in which $r$ first overwrites $p_Z$ and the opening $X$ writer then runs alone. Hence

```math
D(p,q)=D(r,q).
```

Next compare $D(r,q)$ and $D(r,p)$. Their calculations up to decision or readiness on $W$ coincide.

A real decision gives equality immediately. Otherwise perform $R,q,u$, where $u$ is the frozen opening writer. Select the following five undecided processes: the two reserve writers, $q,u,p$.

Lemma $U_4$ gives univalence. Compare $u$'s solo execution with $p$ overwriting $q_Z$ followed by $u$ running alone. Thus $D(r,q)=D(r,p)$.

Permuting the three writers gives

```math
D(p,q)=D(r,q)=D(r,p)=D(q,p)
=D(q,r)=D(p,r).
```

### The original pair

Choose $a<t<b$ in the homogeneous input order. Open $a,b$ on $X,Y$ and freeze both by their next scans.

By omission $D(a,b)$ belongs to these two inputs or the four singleton cover inputs.

An opening singleton winner can be erased by preparing $t$ on its component. Apply Section 4 with the two opening writers, $a,t$ active and the two reserve writers and $b$ reserved.

A reserve singleton winner requires a provisional decision. Execute the prefix and its defining cover, and no further scan. From this configuration the solo execution of $t$ begins by erasing the winning record. Apply Lemma $U_4$ to the two reserve writers, $b$, the frozen opening writer and $t$.

Both alternatives contradict the supposition. Hence $D(a,b)\in\lbrace a,b\rbrace$.

Suppose it equals $a$. The calculation is independent of the unused $t$.

Freeze $a$. Compare two histories.

1. Freeze $b$, then let $t$ overwrite $X$ and freeze by its next scan.
2. Let $t$ overwrite $X$, then freeze $b$ and $t$ by their next scans.

Before the overwrite memory is $(a_0,b_0,\bot,\bot)$. Afterwards it is $(t_0,b_0,\bot,\bot)$.

Homogeneity makes all three writers cover $Z$. The frozen states of $a,t$ coincide across histories. Write $b'$ for the second state of $b$.

The triple equality gives

```math
a=D(a,b)=D(a,t)=D(b',t).
```

Neither $b'$ nor $t$ has observed $a$. Omission excludes $a$ from the last calculation.

If $b$ wins, use $t$ on $Y$, freeze $b$ first and compare freezing $a$ before and after $t$ overwrites $Y$. Write $a'$ for the second state of $a$. Then

```math
b=D(a,b)=D(t,b)=D(t,a'),
```

and neither $a'$ nor $t$ has observed $b$. Omission excludes $b$ from the last calculation.

This contradiction gives two real outputs with seven processes.

## 8. Ramsey selection and packing

Put $B=\lceil(k+1)/2\rceil$.

For Section 7 take $B$ disjoint seven-process blocks, choosing three increasing inputs for $a,t,b$ in each.

For Sections 5 and 6 consider eleven increasing inputs. Use the first eight as four successive preparation pairs and the last three as singletons. Unused roles are allowed.

A template is a finite assignment of roles. The execution itself is kept separately for each tuple and is not part of the template. Fix a successful template for each tuple, including the assignment of component roles, secondary preparations and two distinct winning labels. Choose witnesses deterministically. Only the roles of the winners matter, not which member of a pair decides which real value.

There are finitely many colours, bounded independently of $n$ and the protocol, since there are eleven positions and finitely many component assignments, preparation alternatives and winning roles. Let $L$ be the number of these templates, including dummy roles. Let $P$ be the finite number of pair alternatives in Section 3, including orientations.

Writing $R_j(s;c)$ for the ordinary finite Ramsey number, a sufficient input bound is

```math
17\bigl(R_2(R_{11}(n;L);P)-1\bigr)+1.
```

First select the solo type, then the pair alternative, then the block template. In cases needing no further selection use a constant colouring.

Number the four pair roles in tuple order. Give opposite parities to two roles that use the same member of a pair. In Section 6 these are the two primary roles and the two secondary roles. In Section 5 these are two $Z$ roles or two $W$ roles. All blocks use the same template, hence the same roles and the same winning roles.

If both winners are pair roles give them opposite parities too. These constraints form a matching with at most one additional edge, so are consistent.

Choose strictly increasing offsets $e_1,\ldots,e_4$ of the prescribed parities between $0$ and $7$.

Prepare a pool of $2B+6$ successive ordered pairs. In block $i$, for $0\le i<B$, use pair

```math
2i+e_j
```

for role $j$, numbering pairs from zero. Give each block three private singleton inputs above the entire pool.

Every tuple has the required order. Each supplied writer is used at most once. In particular each secondary writer has at most one required preparation. Primary states are independent of that choice.

Winning pair indices are distinct across blocks by the parity constraint. Singleton winners are private. Consequently the selected $2B$ real outputs are distinct, even though different blocks may use different writers of the same preparation pair.

The cost is at most

```math
2(2B+6)+3B=7B+12.
```

## 9. Order of execution and count

Choose all preparations and witnesses beforehand.

1. All processes scan $(\bot,\bot,\bot,\bot)$.
2. Perform all required $Y$ preparations. Memory is $(*,\bot,\bot,\bot)$.
3. Perform all pair preparations, including the selected histories of Section 7. Each opens by replacing $X,Y$ and leaves $(*,*,\bot,\bot)$.
4. Execute all required virtual prefixes. Each opens by replacing $X,Y,Z$ and leaves $(*,*,*,\bot)$.
5. Execute all full-cover blocks and deferred completions. Each replaces all four components before any scan.

A prefix already giving two real outputs needs no completion. Every selected history reproduces its independent observations.

If the common type decides immediately or updates only $X$, Section 3 gives $n>k$ distinct outputs. If the homogeneous alternative is a cheap decision, then $k+1$ disjoint pairs give $k+1$ outputs with $2(k+1)$ processes. Otherwise the blocks cost at most

```math
7\left\lceil\frac{k+1}{2}\right\rceil+12
\le 7k/2+19.
```

Processes outside all selected preparations remain idle after their initial scans. We obtain at least $k+1$ distinct real outputs, contradicting agreement. ∎

## 10. Comparison and limits

The general lower bound of [1, Corollary 33] is $\lfloor(n-1)/k\rfloor+1$ registers. It excludes four registers precisely when $n\ge4k+1$. Theorem 6 improves this threshold exactly for $k\ge38$. For example, it excludes four registers from $n=152$ on for $k=38$, and from $n=369$ on for $k=100$, where the general bound gives $n=153$ and $n=401$.

Theorem 6 uses anonymity and a large input set. The Ramsey number of Section 8 is a sufficient size. The input set may be infinite. Anonymous protocols with $n-k+1$ registers are known [2], so four registers suffice when $n=k+3$. The values of $n$ between these bounds are not covered by Theorem 6.

## References

1. F. Ellen, R. Gelashvili, L. Zhu. Revisionist simulations: a new approach to proving space lower bounds. SIAM Journal on Computing, 2024. doi:10.1137/20M1322923. arXiv:1711.02455.
2. Z. Bouzid, M. Raynal, P. Sutra. Anonymous obstruction-free $(n,k)$-set agreement with $n-k+1$ atomic read/write registers. arXiv:1507.00474.
