# Set agreement among anonymous processes with two registers

Sections 1 to 9 treat 3-set agreement among five processes. Section 10 chains the construction and proves Theorem 2 for all k.

**Theorem (five processes).** For a sufficiently large finite or infinite input set, there is no deterministic anonymous obstruction-free protocol for 3-set agreement among five processes using a two-component multi-writer snapshot.

## Definitions

A scan returns both components atomically. An update replaces one component without reading memory. Both components are initially empty.

Validity requires every output to be an input. In Sections 1 to 9, agreement permits at most three distinct outputs in an execution. Obstruction-freedom requires every undecided process running alone from a reachable configuration eventually to decide. Anonymity means that processes with identical inputs and identical observations behave identically.

We may assume that processes alternate scans and updates, start with a scan and decide only after a scan, inserting an ignored initial scan when necessary. Consecutive scans can be simulated locally using the same view. Between consecutive updates, and before a decision following an update, insert an ignored scan. These transformations preserve correctness and solo termination.

A process is **fresh** after its initial scan of the empty memory and before its first update. It is **advanced** if, starting fresh, it has updated only its first component and is about to update the other component for the first time, having seen only its own records.

A **pending update** is an update whose component and contents are already determined. A writer is **unscanned** after its update until its next scan.

An **anchor** is a writer whose independently prepared update is held fixed while other writers, called **challengers**, prepare updates against it. We name their respective components the anchor component and the challenger component.

An output $a$ is **hidden** from the survivors if their states and memory are unchanged in an execution in which the deciding process has a different input and nobody has input $a$. By validity the survivors cannot output $a$ in any continuation in which only they move.

A configuration is **univalent for $v$** for specified processes if every output in every continuation by those processes is $v$.

Write $P\to v$ for a solo run through decision $v$. A pending update of a process **wins** if the process, running alone from the current memory and beginning with this update, decides its own input. We also call this a pending solo win. Letters denoting updates also denote their records in memory. All displayed blocks of pending updates are performed without intervening scans.

## 1. Homogeneous inputs

**Lemma 1.** For every desired finite size, a sufficiently large input set contains an input family of this size on which every process first updates $R_1$ and eventually updates $R_2$ in its solo execution from empty memory, after possibly exchanging component names.

**Proof.** Classify inputs according to whether the process decides at its first scan, or according to its first component and whether it eventually updates the other component solo. There are five classes.

Four distinct inputs in the first class give four decisions without changing memory. Four in a class using only one component also give four decisions. Let all four scan empty, then run them successively. Each first update erases the preceding process's records, so each sees only itself and decides its own input.

The pigeonhole principle proves the claim. Fix such a homogeneous family $D$ of size at least $4^{26}$. An input set of size $5\cdot4^{26}$ suffices. ∎

Unless otherwise specified, all processes first scan empty. Any number of advanced processes can be prepared successively, since each overwrites $R_1$ before scanning again and $R_2$ remains empty.

After these preparations a fresh process $A(a)$ can run alone and decide $a$. Two independently pending updates to different components then erase its entire execution. Nobody else has seen $a$, and no other participant has input $a$.

## 2. Univalence

**Lemma U** (a two-component form of the covering simulation of [1, Section 4]). Suppose that in every continuation of a reachable configuration $H$ by three undecided processes $p,q,t$ at most one distinct value is output. Then $H$ is univalent for them.

**Proof.** We give the two-component simulation explicitly.

One simulator directly executes $t$. Another simulates $p,q$. Besides ordinary scans and blind updates, only the latter is given an atomic operation that updates one component and returns the entire preceding memory. This stronger operation is an assumption in favour of the simulators, and we show directly that two such simulators cannot behave as they would have to.

First allow the latter simulator to execute any prescribed finite schedule of $p,q$, stopping at the first decision. Otherwise it continues with $p$, saving the preceding memory at each update, until $p$ decides or is about to update a component it has already updated during this second part.

In the latter case let $r$ be that component and $M$ the memory immediately before its earlier update. Locally simulate $q$, from its state at the beginning of the second part and memory $M$, until it decides or is about to update the other component.

This solo execution can be inserted immediately before the earlier update to $r$. All its writes are erased by that update. Every observation of the simulated processes remains valid. The memory returned to the simulator itself need not be the preceding memory in the reconstructed execution.

If $q$ decides, return its output. Otherwise $p,q$ now cover both components. Locally perform their two pending updates and run $p$ to decision. For every finite prefix of the simulation that contains the decision of the covering simulator, these steps can be appended after all directly simulated steps of the prefix, since the two updates overwrite both components.

Thus the simulators' outputs occur together in a legal execution and agree. The prescribed schedule is finite, and the second part contains at most two updates before a component repeats. The inserted solo run and the final solo run end by obstruction-freedom, since they start from reachable configurations. So the covering simulator ends after finitely many of its own steps. After its last shared operation the direct simulator runs alone, so it ends as well if it keeps taking steps.

Their solo outputs must coincide. Otherwise the simulation has configurations admitting two different outputs. Follow such configurations from one to the next while possible. An infinite path of them contradicts termination, so there is one without a successor of the same kind. Its two possible next steps lead to different univalent configurations.

Local steps commute with all steps of the other simulator. Two scans commute. A scan followed by the other simulator's update is indistinguishable to the updater from its update alone. For updates to different components, either order gives identical memory and identical direct-simulator state, and we let the direct simulator run alone. For updates to the same component, performing the covering update first and the direct update second is indistinguishable to the direct simulator from its update alone. In every case a solo continuation contradicts the different valences.

Choose the prescribed schedule to be $p$'s entire solo execution from $H$. Hence $p$'s and $t$'s solo outputs coincide. By symmetry all three coincide.

The same argument applies after every decision-free prefix. A step by one process preserves its own solo output and therefore preserves the common solo output. The first decision must equal that value, and the assumption of one value per continuation fixes every later decision. ∎

**Lemma V.** Suppose the same configuration of three undecided survivors, with identical states and identical memory, is reachable after a hidden output $a$ and a further output $b$, and also after hidden $a$ and a further output $d$, where $a,b,d$ are distinct. All survivor outputs coincide modulo identifying $b,d$. With three distinct possible further outputs, all different from $a$, genuine univalence holds.

**Proof.** Two distinct outputs in one continuation by the survivors must be exactly $\lbrace b,d\rbrace$. Otherwise one history gives four outputs. Apply Lemma U after identifying $b,d$. With three possible further outputs no pair of distinct survivor outputs is possible. ∎

## 3. Independently prepared pairs

Write $X_b$ for the first update of a fresh writer and $E_e$ for the pending first $R_2$ update of an advanced writer.

**Lemma 2.** Two processes starting from empty memory cannot produce distinct outputs on inputs from $D$.

**Proof.** Suppose they produce $a,d$. Give the remaining processes $P,Q,T$ inputs $b,e,x$ from $D\setminus\lbrace a,d\rbrace$. Prepare $Q$ advanced and $T$ either fresh or advanced.

Replay the two-process execution, moving only the scans before its first update to the time before these preparations. Its first update erases the preparation records. Execute $X_b,E_e$, leaving $(X_b,E_e)$.

Both outputs are hidden. The three survivors have seen only themselves, so Lemma U gives univalence.

The common value equals $P$'s solo output and is independent of $T$'s preparation. Fresh $T$ overwrites $X_b$, making this value independent of $b$. Advanced $T$ overwrites $E_e$, making it independent of $e$.

But when $b=e$, $P$ must output $b$, by comparison with an execution having only input $b$. This contradicts constancy. ∎

**Lemma 3.** Every independently prepared pair $(X_d,E_e)$ is univalent for its two unscanned writers.

**Proof.** Choose distinct auxiliary inputs $a,b,c$ outside $\lbrace d,e\rbrace$. Prepare both advanced writers. Execute

```math
A\to a,\qquad X_b,E_c.
```

The two writers $B,C$ have seen only themselves. Their configuration is reproducible from empty memory.

If either writer decides its own input solo, run it to decision and execute $X_d,E_e$. The three survivors have seen neither decided input. Lemma U gives the result.

Otherwise $B$ solos to $c$ and $C$ to $b$. Along $B$'s solo run, $C$'s solo output must become $c$ by Lemma 2. Its first change occurs at an update $W$.

Immediately before $W$, compare the executions

```math
\begin{aligned}
 C\to b,\quad W,\quad X_d,E_e,\\
 W,\quad C\to c,\quad X_d,E_e.
\end{aligned}
```

Both leave $(X_d,E_e)$. The blind update leaves $B$ in identical states. The target writers have seen only themselves.

Lemma V identifies $b,c$. Target-only outputs belong to $\lbrace d,e\rbrace$, by comparison with their independent preparation from empty memory. They therefore genuinely coincide. ∎

## 4. Fixing the anchor and challengers

Order $D$. Color each unordered pair $x<y$ by the winning components in the two assignments $(x,y),(y,x)$ of Lemma 3.

There are four colors. Successively choose 25 vertices, each time retaining a largest monochromatic neighborhood among the remaining vertices. The initial size guarantees these choices. Seven chosen vertices have the same retained color and form a homogeneous set.

The winner is consequently always the $R_1$ writer, always the $R_2$ writer, always the larger input, or always the smaller input.

In the first two cases choose the winning component as challenger component. In the last two choose either component and an extreme anchor input $c$ so that five other inputs beat it. Reserve the seventh input $a$ for the hidden decision.

Five challengers for one anchor are enough for the rest of the proof.

Write memory in challenger-component, anchor-component order. Denote the independently prepared updates by $U_i,V_c$. Thus $(U_i,V_c)$ is univalent for $i$.

All remaining executions in Sections 5 to 9 use exactly $A,C,I,J,K$, with distinct inputs unless a duplicate is explicitly specified. Prepare all advanced writers first, run $A\to a$, and install $U_i,V_c$ as required. The output $a$ remains hidden.

## 5. The first crossing

**Lemma 4.** Every challenger $I$ running alone from $(U_i,V_c)$ reaches an anchor-component update $Y_i$ before deciding.

**Proof.** Otherwise $I\to i$ leaves $(H,V_c)$. Execute $U_j$. Both $a,i$ are hidden from $C,J,K$.

Yet $J$ solos to $j$, while independently prepared $K$ overwrites $U_j$ and solos to $k$. This contradicts Lemma U. ∎

Let $L_i$ be the last challenger-component update preceding $Y_i$. These preparations can be performed in any order against unchanged $V_c$. Each sees only itself and $c$.

**Lemma 5.** After deleting at most one challenger value,

```math
L_i=U_i,\qquad
 J\text{ solos to }i\text{ from }(U_j,Y_i)
 \quad(i\ne j).
```

**Proof.** Let $s_j(Y_i)$ be $J$'s solo output after $L_j,Y_i$.

Prepare $J$ immediately before $L_j$, then $I,K$ before $Y_i,Y_k$ in either order. The unscanned anchor sees the last preparer's memory and decides $i$ or $k$, since the univalence of $(U_i,V_c)$ in Lemma 3 covers the further steps of $I$, and likewise for $K$. Execute $L_j,Y_i$.

The identical survivors have memory $(L_j,Y_i)$, with $Y_k$ pending. Lemma V equates $s_j(Y_i)$ and $s_j(Y_k)$ modulo $i\sim k$.

Give $K$ input $j$. By anonymity its pending $Y_j$ over $L_j$ restores its uninterrupted solo execution, giving $j$. Hence $s_j(Y_i)\in\lbrace i,j\rbrace$. The preceding comparison shows that each reader $j$ either always retains $j$ or always adopts $i$.

Suppose two readers $j,k$ retain. Prepare them before $L_j,L_k$, then prepare $I$ before $Y_i$. Run $C$ from $(L_i,V_c)$ toward $i$.

At the first update $T$ destroying either reader's pending solo win, say $J$'s, instead execute

```math
K\to k,\qquad L_j,Y_i.
```

The survivors $C,I,J$ have seen neither $a$ nor $k$. Lemma U forces $j$, even after $T$. But $T$ necessarily targets the anchor component, so $L_j,T$ gives precisely the view destroying $J$'s win.

If neither win is destroyed, execute $C\to i,\ K\to k,\ L_j,Y_i,\ J\to j$. The outputs are $a,i,k,j$.

Finally, if $L_j$ is a later update than $U_j$, preparing $J$ last before $L_j$ permits the additional anchor decision $j$ in the first comparison. Three histories force genuine univalence, so $s_j(Y_i)=s_j(Y_k)$. This common value lies in $\lbrace i,j\rbrace \cap\lbrace k,j\rbrace =\lbrace j\rbrace$, so $j$ retains.

Delete the exceptional retaining reader, if there is one. At least four challengers remain. ∎

## 6. Mixed configurations

**Lemma 6.** From $(U_k,Y_i)$, for $i\ne k$, the unscanned writers and unscanned anchor are univalent for $i$.

**Proof.** Prepare $I$ before $Y_i$. Run another challenger $J\to j$, then execute $U_k,Y_i$.

The survivors $C,I,K$ have seen neither $a$ nor $j$. Lemma 5 gives $K$'s solo output $i$. Lemma U proves the claim. ∎

**Lemma 7.** With $Y_i,Y_j$ independently pending against $U_k$, every continuation by $I,J$ beginning with either update outputs only $i,j$.

**Proof.** Prepare $I,J$ in either order. Let $C$ decide the last preparer's input, then execute $U_k,Y_i$. Lemmas V and 6 restrict all outputs to $\lbrace i,j\rbrace$. Interchange $i,j$ for the other order. The local state of inactive $K$ is immaterial. ∎

**Lemma 8.** The anchor running from $(U_k,V_c)$ must reach an update $W_k$ replacing $U_k$.

**Proof.** Prepare $Y_i,Y_j$ in either order. Let $C$ decide $i$ or $j$, then execute $U_k,Y_i$.

If $C$ could decide $k$ without replacing $U_k$, execute $U_k$ before that solo run and $Y_i$ afterwards. The same survivor configuration has three possible prior decisions.

Lemma V gives genuine univalence. Yet $I$ solos to $i$, and $J$ overwrites $Y_i$ and solos to $j$, by Lemma 6. ∎

## 7. The second crossing

Fix one remaining challenger $k$. Prepare all three $Y$'s with $K$ last. Memory is $(U_k,V_c)$. From here on this is the common start: $K$ has executed $U_k$ and scanned $(U_k,V_c)$ once, and every later preparation of $K$ begins with its pending update $Y_k$.

**Lemma 9.** From the common start, each challenger $x\in\lbrace i,j,k\rbrace$ running alone must reach a challenger-component update $Z_x$ after executing $Y_x$ and before deciding.

**Proof.** If $I$ decides without replacing $U_k$, it decides $i$ by Lemma 6. Execute $Y_j$. The survivors $C,J,K$ have seen neither $a$ nor $i$. But $J$ solos to $j$ and $K$ executes $Y_k$ and solos to $k$, contradicting Lemma U.

Suppose instead $K\to k$ leaves $U_k$ intact. This run of $K$ comes first in every execution of the rest of this proof. Prepare $J$ before $Z_j$. Execute $C\to j,\ Z_j,Y_i$. Lemma 7 excludes $k$ from the writers' outputs. Since $a,k,j$ have occurred, each of them must decide $j$ when it runs alone.

If $I$ prepares another anchor-component update $B_i$ before $Z_i$, prepare $J$ before $Z_j$ and $I$ before $B_i$ in either order. The anchor decides $i$ or $j$. After the identical cover $Z_j,B_i$, Lemma 7 excludes $k$. The history with anchor decision $i$ forces the solo outputs of both writers to be $i$, and the other history forces both to be $j$, although the states of the two writers and the memory are the same. Thus $Z_i$ is the next update of $I$ after $Y_i$.

Prepare $Z_j$, then $Z_i$, leaving $(U_k,Y_i)$. Run $C$ toward $i$. If it never replaces $Y_i$, execute $Z_j$ after its decision. Then $J$, running alone, must decide $j$ as above.

Otherwise stop before its first replacement $T$. Execute $Z_j,\ J\to j,\ Z_i,T$. Neither $I$ nor $C$ observed the intervention. Their states and the memory are those of the continuation of $(U_k,Y_i)$ in which $I$ stops before $Z_i$, $C$ stops before $T$, and then $Z_i,T$ are executed. Lemma 6 gives $i$.

Both executions give $a,k,i,j$. ∎

## 8. Second-level winners

Let $B_x$ be the last anchor-component update preceding $Z_x$. These preparations are independently reorderable against $U_k$. Each sees only its own records and information from $c,k$. By Lemmas 3 and 6 the unscanned anchor decides the last preparer's value.

**Lemma 10.** After deleting at most one further value other than $k$, for distinct remaining $i,j\ne k$,

```math
B_i=Y_i,\qquad
 (Z_j,Y_i)\text{ gives }j\text{ to both writers},\qquad
 (Z_k,Y_i)\text{ gives }k\text{ to }I.
```

**Proof.** Let $q_i$ be $I$'s solo output from $(Z_k,B_i)$.

Prepare $I$ before $B_i$, then $J,K$ before $Z_j,Z_k$ in either order. Let $C$ decide $j$ or $k$. Execute $Z_j,B_i$.

Lemma V equates all survivor outputs modulo $j\sim k$. Lemma 7 puts the two writers' outputs in $\lbrace i,j\rbrace$. Indeed, replay only $I,J$ from the common start, without the later preparation of $K$ and the solo run of $C$. Each preparation that contains an update begins by overwriting the anchor component, and the final cover overwrites both components before either writer scans again, so the states of both writers and the final memory are the same. Executing pending $Z_k$ gives $q_i$. Thus $q_i\in\lbrace i,j,k\rbrace$. Varying $j$ gives $q_i\in\lbrace i,k\rbrace$.

If $B_i$ is a later update than $Y_i$, prepare $I$ last before $B_i$, permitting the third anchor decision $i$. Genuine univalence and variation of $j$ force $q_i=i$.

Suppose $q_i=i,q_j=j$. Prepare $I,J$ before $B_i,B_j$, then $K$ before $Z_k$. Run $C$ from $(U_k,B_k)$ toward $k$.

At its first update $T$ destroying, say, $I$'s pending solo win, instead execute

```math
J\to j,\qquad B_i,Z_k.
```

The survivors $C,I,K$ have seen neither $a$ nor $j$. Lemma U forces $i$ even after $T$, contradicting the loss, since $T$ targets the challenger component.

If both wins persist, $C\to k,\ J\to j,\ B_i,Z_k,\ I\to i$ gives four outputs.

Delete the exceptional reader, if there is one. At least two values besides $k$ remain. Now $q_i=k$, so the first comparison forces both writers at $(Z_j,Y_i)$ to decide $j$. ∎

## 9. Contradiction

**Lemma 11.** From $(Z_i,Y_k)$, writer $K$ solos to $k$.

**Proof.** Prepare all three $Y$'s with $K$ last. Advance $C$ to $W_k$, leaving $(U_k,H)$. Execute $Y_i$ and prepare $Z_i$.

Execute

```math
Y_j,\qquad J\to j,\qquad W_k,Y_k.
```

Lemma 6 gives $j$. Survivors $C,I,K$ have seen neither $a$ nor $j$.

The states of $C,K$ and the memory are those of the continuation of $(U_k,V_c)$ in which $K$ stops before $Y_k$, $C$ stops before $W_k$, and then $W_k,Y_k$ are executed. Lemma 3 forces $k$. Lemma U forces $k$ even after $Z_i$, leaving $(Z_i,Y_k)$. ∎

**Lemma 12.** The same solo execution gives $i$.

**Proof.** From $(U_k,Y_i)$, the unscanned anchor must replace $Y_i$. Otherwise prepare $Z_j,Z_k$ in either order. The anchor can decide $j,k$ before the cover $Y_i,Z_j$, or $i$ after $Y_i$ but before $Z_j$.

Three histories force genuine univalence. Yet $I$ solos to $j$ from $(Z_j,Y_i)$, and after pending $Z_k$ it solos to $k$, by Lemma 10.

Now prepare $Z_j$, then $Z_i$, leaving $(U_k,Y_i)$, with $Y_k$ pending. Advance $C$ to its first replacement $T$ of $Y_i$, leaving $(H,Y_i)$.

Execute

```math
Z_j,\qquad J\to j,\qquad Z_i,T.
```

Lemma 10 gives $j$. Neither $I$ nor $C$ observed the intervening execution. As in the proof of Lemma 9, their states and the memory are those of a continuation of $(U_k,Y_i)$, and Lemma 6 forces $i$.

Survivors $C,I,K$ have seen neither $a$ nor $j$. Lemma U therefore forces $i$ even after $Y_k$.

Memory is now $(Z_i,Y_k)$, with precisely the state of $K$ in Lemma 11. Hence $K$'s solo output is both $i$ and $k$, a contradiction. ∎

The argument applies to all four winner patterns. Therefore the assumed anonymous obstruction-free protocol cannot exist. ∎

## 10. Chaining blocks

**Theorem 2.** For $k\ge 1$ and sufficiently large input sets, no deterministic anonymous obstruction-free protocol using two components solves $k$-set agreement among $n$ processes when

```math
n\ge k+1+\lceil k/3\rceil.
```

**Proof.** Put $N=4^{26}$. An input set of size $5(N+n)$ suffices.

Classify inputs as in Lemma 1. Some class contains at least $N+n$ inputs. If its processes decide immediately or use only one component solo, the construction of Lemma 1 gives $k+1$ distinct outputs using $k+1$ processes. Otherwise exchange components if necessary and let $D$ be this homogeneous family.

The following block lemmas use only validity, obstruction-freedom and anonymity on such a family. The participants may be a subset of the $n$ processes. All other processes remain idle.

### Preparations and covers

An execution is **independently prepared** if all its participants first scan empty and each is then left fresh or advanced. Advance the designated processes successively. Each first overwrites $R_1$ before scanning again, and $R_2$ remains empty. Thus every participant has exactly its corresponding solo state, independently of the others.

A **covered execution** consists of an independent preparation followed by $X_b,E_e$ without intervening scans and an arbitrary continuation by the participants. The two updates may equivalently be executed in reverse order. They leave memory $(X_b,E_e)$ and both writers unscanned.

Every output belongs to the participants' inputs. Indeed, the idle processes could all have been given any one of these inputs.

### Three processes

**Block lemma 1.** On any subset of $D$ of size at least $N$, three processes have a covered execution with at least two distinct outputs.

**Proof.** Suppose otherwise. Prepare $P(b),Q(e),T(x)$ with $P$ fresh, $Q$ advanced and $T$ either fresh or advanced. Execute $X_b,E_e$.

Lemma U gives univalence. The common value is $P$'s solo output, independent of $T$'s preparation. Fresh $T$ overwrites $X_b$ before scanning, making this value independent of $b$. Advanced $T$ similarly makes it independent of $e$.

For $b=e$, however, $P$ solos to $b$ by validity. This contradicts constancy. ∎

### Four processes

**Block lemma 2.** On any subset of $D$ of size at least $N$, four processes have a covered execution with at least three distinct outputs.

**Proof.** Suppose every covered four-process execution on this subset has at most two distinct outputs.

We check Lemmas 2 to 12 with $A$ deleted. In Lemmas 4 to 12 the letter $k$ again denotes a challenger input.

Lemma U is unchanged. Whenever one output is hidden from three undecided survivors, they have at most one further value and Lemma U applies.

For Lemma V omit $a$ altogether. If identical survivors and memory are reachable after decision $b$ or decision $d$, two distinct continuation outputs must be exactly $\lbrace b,d\rbrace$. Lemma U applies after identifying them. Three distinct possible prior decisions give genuine univalence.

**Lemma 2.** The revised statement is that every covered execution of two processes with inputs in the chosen subset outputs at most one value. If a pair produces two values, independently prepare another pair on disjoint inputs $d,e$ at the outset. Execute the first pair's cover and continuation, then execute $X_d,E_e$. Memory becomes $(X_d,E_e)$, and the second pair's first solo decision belongs to $\lbrace d,e\rbrace$. This gives three values in a covered four-process execution.

**Lemma 3.** Choose only $b,c$ outside $\lbrace d,e\rbrace$, distinct from each other. Begin with $X_b,E_c$. An own-input decision followed by $X_d,E_e$ hides that decision from three survivors. Otherwise the change at $W$ follows from the covered-pair version of Lemma 2. The two histories ending in $X_d,E_e$ have prior decisions $b,c$. The revised Lemma V suffices since target-only outputs belong to $\lbrace d,e\rbrace$.

The coloring argument is unchanged. Choose five challengers and an anchor. No input need be reserved for $A$.

All subsequent executions use $C,I,J,K$. After the independent preparation, $V_c$ and the first $U_x$ are executed consecutively, in either order, before either writer scans again. They form the cover. This holds also when preparing a challenger before a later pending update. All subsequent schedules therefore remain covered.

**Lemma 4.** After $I\to i$ and $U_j$, only $i$ needs hiding. Lemma U contradicts the solo outputs $j,k$.

**Lemma 5.** The anchor decisions $i,k$ give the revised Lemma V, including the duplicate-input comparison. A later $L_j$ permits the third decision $j$ as before. In the first-loss argument $L_j,Y_i$ hides $k$ from $C,I,J$. Lemma U still forces $j$ after $T$. Persistent wins give the three forbidden outputs $i,k,j$.

**Lemma 6.** The updates $U_k,Y_i$ hide $j$ from $C,I,K$. Lemmas 5 and U give univalence for $i$.

**Lemma 7.** The two possible anchor decisions $i,j$ and Lemma 6 give the same restriction to $\lbrace i,j\rbrace$ by the revised Lemma V.

**Lemma 8.** Failure to replace $U_k$ permits the third anchor decision $k$. Genuine univalence still contradicts the solo outputs $i,j$.

**Lemma 9.** In the first case $Y_j$ hides $i$, so Lemma U still gives the contradiction. In the second case the prior decisions $k,j$ exhaust the two allowed values. Lemma 7 excludes $k$, forcing $j$. The alternative anchor decisions likewise force incompatible values after $Z_j,B_i$. Both final executions give $k,i,j$.

**Lemma 10.** The anchor decisions $j,k$ give the same identification, and a later $B_i$ permits the third decision $i$. The deductions about $q_i$ are unchanged. In the first-loss argument $B_i,Z_k$ hides $j$. Persistent wins give $k,j,i$.

**Lemma 11.** The updates $W_k,Y_k$ hide $j$ from $C,I,K$. Lemmas 3 and U still force $k$ after $Z_i$.

**Lemma 12.** The three possible anchor decisions still force replacement of $Y_i$. The updates $Z_i,T$ hide $j$ from $C,I,K$. Lemmas 6 and U still force $i$ after $Y_k$.

Thus the identical state of $K$ and memory $(Z_i,Y_k)$ give incompatible solo outputs $i,k$. ∎

### Chaining lemma

A fresh solo decision followed by any sequence of covered blocks on disjoint processes and pairwise disjoint input sets yields the sum of their numbers of distinct outputs.

Choose all block executions beforehand. At the very start let **every** participant scan empty, including the initial solo writer. Perform **all** independent advancements for all blocks now. Memory becomes $(H,\bot)$, where $H$ may be empty.

The fresh solo writer overwrites $H$, sees only itself and decides its input. Thereafter each block starts as follows.

```math
(M_1,M_2)
\xrightarrow{X_b}(X_b,M_2)
\xrightarrow{E_e}(X_b,E_e).
```

No scan intervenes. Every later block has remained stationary since its independent preparation and has seen nothing of earlier blocks. Immediately after its cover its memory and participant states coincide with those of its chosen execution. Replay its continuation exactly. Its outputs therefore belong to its own input set. Disjointness proves the sum assertion. ∎

### Count

Write $n=1+4q+r$, with $0\le r<4$. Use one initial solo writer and $q$ four-process blocks. For $r=2$ append a covered pair with one solo decision. For $r=3$ append a three-process block. Leave any unused process idle.

Choose each block from inputs that are used neither by the initial solo writer nor by earlier blocks. At most $n$ inputs are removed, leaving at least $N$ available at every choice.

The number of distinct outputs is at least

```math
1+3q+\max(0,r-1)
=\left\lfloor\frac{3n+1}{4}\right\rfloor.
```

This is at least $k+1$ precisely when $n\ge k+1+\lceil k/3\rceil$, contradicting agreement. ∎

## Where five processes and two components are used

One hidden output, one further output and three undecided survivors for Lemma U make five processes. With three components, Lemma U needs four survivors, and two updates no longer erase the memory. This fits the known anonymous protocol with three registers [2].

## References

1. F. Ellen, R. Gelashvili, L. Zhu. Revisionist simulations: a new approach to proving space lower bounds. SIAM Journal on Computing, 2024. doi:10.1137/20m1322923. arXiv:1711.02455.
2. Z. Bouzid, M. Raynal, P. Sutra. Anonymous obstruction-free (n, k)-set agreement with n − k + 1 atomic read/write registers. Distributed Computing 31(2), 1-19.
