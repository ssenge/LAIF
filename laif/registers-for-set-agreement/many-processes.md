# Set agreement among many processes with identifiers and two registers

**Theorem 3.** Let $k\ge1$, $3n\ge4k+333$ and let there be at least $n$ input values. No deterministic obstruction-free protocol for $n$ processes with identifiers solves $k$-set agreement using two multi-writer registers.

## 1. Conventions

Suppose otherwise. Fix distinct inputs, one per name. Use the definitions and Lemma U of [anonymous-processes.md](anonymous-processes.md). Allow atomic scans of both components, initially empty, alternating with blind updates. Decisions follow scans. Solo runs terminate. Validity requires every output to be an input. Thus if observations can be reproduced using only inputs in $S$, outputs belong to $S$, since idle names can receive inputs in $S$ too.

All names scan empty. Immediate deciders output their inputs. Other names are fresh writers on their first component. Those reaching the opposite component solo are crossing, the others one-sided. We may advance selected crossing writers from one side successively to just before their first opposite update. Each first overwrites its starting component and thereafter sees only itself against an empty component. Each ready writer, fresh or advanced, therefore has its own solo state.

A covered block starts with two ready updates on opposite components. From arbitrary memory these leave just their records, both writers unscanned. Only block members continue. Their outputs belong to their inputs by replaying their preparations alone.

Letters denoting updates also denote records. Preparing an update stops immediately before it. Adjacent updates have no intervening scans. Each replaces just its component. $H$ denotes an unspecified record, possibly changing. In $P\to v$ only $P$ runs until it decides $v$. Its scans see the starting records where they have not been overwritten yet, and its own replacements elsewhere. The final memory is unspecified unless stated. Stationary names see nothing.

## 2. Pairs

Take two pools of 330 distinct ready writers each, one per component, prepared together. We prove that four names give three distinct outputs or eight give six in a covered block. Suppose neither is possible.

When one decision is hidden from three survivors in a covered quartet, they can produce at most one further value per continuation, hence are univalent by U.

We also use Lemma V in the following form. If identical survivor states and memory follow either decision $b$ or $d$, two distinct continuation outputs must be exactly $\lbrace b,d\rbrace$. Apply U with these values identified. Three different possible prior decisions give genuine univalence.

A covered pair cannot decide differently. A disjoint ready pair could then cover both records and decide a third value solo.

In fact every opposite pair is univalent for its writers. For target updates $D,E$ on distinct components choose two other names with opposite updates $B,F$ and inputs $b,f$. Install $(B,F)$. An own-input solo decision followed by $D,E$ hides that decision from the other unscanned auxiliary and both targets at $(D,E)$.

Otherwise the first writer solos to $f$, the second to $b$. Along the first solo the second's solo result must change to $f$ by pair agreement. At the first changing update $W$, let the second decide immediately before or immediately after $W$, then install $(D,E)$. The first writer has identical state by blindness. The targets saw only themselves. V identifies $b,f$, irrelevant to target-only outputs. This proves univalence.

Some component wins at least half the pairs. Counting sets of five beaten opponents per winner and averaging over such sets gives five anchors with at least

```math
330\binom{165}{5}/\binom{330}{5}>9
```

common winning challengers, by discrete convexity. Keep ten.

Write memory in challenger, anchor order. Fix anchor $C(c)$ with update $V_c$. Challenger $I(i)$ wins at $(U_i,V_c)$, and similarly for other names. Here $k$ locally denotes $K$'s input. Install $V_c$ together with the first challenger update in every experiment.

## 3. Readers

Each $I$ solo reaches an anchor update $Y_i$. Otherwise $I\to i$ leaves $(H,V_c)$ and $U_j$ hides $i$ at $(U_j,V_c)$. Yet $J$ solos to $j$ and $K$ overwrites with $U_k$ and solos to $k$, contradicting U.

Write $L_i$ for the last update before $Y_i$. Preparations to $Y_i$ leave $(L_i,V_c)$ and can be reordered since each starts with $U_i$ and sees only itself and $c$. Unscanned $C$ solos to the last preparer's input by pair univalence.

Let $s_j(i)$ be $J$'s solo result after $L_j,Y_i$. Prepare $L_j$, then $Y_i,Y_k$ in either order. Let $C$ decide $i$ or $k$, then execute $L_j,Y_i$. At identical $(L_j,Y_i)$, pending $Y_k$ gives $(L_j,Y_k)$. Thus V equates $s_j(i),s_j(k)$ modulo $i\sim k$.

Validity puts $s_j(i)$ in $\lbrace i,j,c\rbrace$. If it is $j$ or $c$, comparison with every other preparer forces that same value. Otherwise every result is the preparer's input. Thus a reader always retains its own input, always returns $c$, or always adopts the preparer's input.

Two retainers $J,K$ are impossible. Prepare $L_j,L_k,Y_i$ in that order. From $(L_i,V_c)$ run $C$ towards $i$. Both pending updates initially win since each overwrites the first component.

At the first update $T$ destroying either win, say $J$'s, pause before it. It must change the second component. Execute $K\to k,L_j,Y_i$. This hides $k$ at $(L_j,Y_i)$ from $C,I,J$. Retention and U force $j$ even after $T$, yet $(L_j,T)$ reproduces the lost win.

If both persist, $C\to i,K\to k,L_j,Y_i,J\to j$ gives three outputs.

## 4. Excluding adoption

Suppose $K$ adopts. Then $L_k=U_k$. Otherwise preparing $K$ last before $L_k$ in the reader comparison permits a third anchor decision $k$ at the same $(L_k,Y_i)$ with $Y_j$ pending. V contradicts adoption of $i,j$.

We specialize Lemmas 6 to 12 to distinct names. Take arbitrary other challengers $I,J$.

**Mixed configurations.** Prepare $Y_i$, run $J\to j$ starting with $U_j$ against $V_c$, then execute $U_k,Y_i$. At $(U_k,Y_i)$, $C,I,K$ have seen no $j$. Adoption and U force $i$.

Prepare $Y_i,Y_j$ in either order. Run $C\to i$ or $C\to j$, then $U_k,Y_i$. V and the mixed solo of $I$ restrict all survivor outputs to $\lbrace i,j\rbrace$. Interchanging $I,J$ proves this restriction for their runs beginning with either pending update against $U_k$.

If $C$ could decide without replacing $U_k$ from $(U_k,V_c)$, execute $U_k,C\to k,Y_i$ instead. V would force genuine univalence despite $I$'s solo $i$ and $J$'s solo $j$ beginning with $Y_j$. Denote that necessary replacement by $W_k$.

**Second crossing.** Prepare all three $Y$'s with $K$ last, leaving $(U_k,V_c)$ and $C$ unscanned. Each writer starting with $Y_x$ must reach a first challenger update $Z_x$.

Indeed, if $I\to i$ leaves $(U_k,H)$, then $Y_j$ hides $i$ at $(U_k,Y_j)$ despite solo wins by $J,K$, the latter starting with $Y_k$. Likewise for $J$.

Suppose $K\to k$ leaves $(U_k,H)$. Until this supposition is contradicted, every experiment begins with this run of $K$ deciding $k$.

Preparing $Z_j$ starts with $Y_j$, erasing $H$, so $C$ solos to $j$ by mixed univalence. Execute $C\to j,Z_j,Y_i$. At $(Z_j,Y_i)$ both writers must return $j$ since the mixed restriction excludes $k$. Their observations replay without $K$'s solo and $C$'s decision because the cover erases the latter.

If the last anchor update $B_i$ before $Z_i$ follows $Y_i$, prepare $B_i,Z_j$ in either order. Each sees only itself and $c,k$ against unchanged $U_k$. The last preparer determines $C$'s decision $i$ or $j$ by mixed univalence. Execute $Z_j,B_i$. The mixed restriction again excludes $k$, forcing incompatible decisions $i,j$ at identical $(Z_j,B_i)$. Thus $B_i=Y_i$.

Prepare $Z_j$, then $Z_i$, leaving $(U_k,Y_i)$. If $C\to i$ preserves $Y_i$, then $Z_j$ restores $(Z_j,Y_i)$ and $J\to j$. Otherwise pause $C$ before its first replacement $T$ at $(H,Y_i)$. Execute $Z_j,J\to j,Z_i,T$. Neither $C$ nor $I$ saw the interruption. At $(Z_i,T)$ their states reproduce the mixed continuation omitting $J$, forcing $i$. Both cases give $k,i,j$.

**Second-level winners.** Return to the three pending $Y$'s. Write $B_x$ for the last anchor update before $Z_x$. Preparations to $Z_x$ overwrite the second component first, see only own information and $c,k$, and leave $(U_k,B_x)$. Unscanned $C$ decides $x$ by mixed or pair univalence.

Let $q_i$ be $I$'s solo at $(Z_k,B_i)$. Prepare $B_i$, then $Z_j,Z_k$ in either order. Let $C$ decide $j$ or $k$, then execute $Z_j,B_i$.

At $(Z_j,B_i)$ the writers' outputs belong to $\lbrace i,j\rbrace$ by the mixed restriction, replaying without $K$'s later preparation and $C$'s solo. Pending $Z_k$ gives $q_i$, hence V puts it in $\lbrace i,j,k\rbrace$.

Substitute a different winning name and input for $J$. Neither $I$ nor $K$ saw $J$, so $q_i\in\lbrace i,k\rbrace$. If $B_i$ follows $Y_i$, preparing $B_i$ last adds prior decision $i$. Genuine univalence and the same substitution force $q_i=i$.

If $q_i=i,q_j=j$, prepare $B_i,B_j,Z_k$. Run $C$ towards $k$ from $(U_k,B_k)$. Both pending updates win at first, since each overwrites $B_k$ and restores the continuation of its writer from the mixed configuration against $U_k$. At the first loss of a pending win, say $I$'s, pause before the challenger update $T$. Execute $J\to j,B_i,Z_k$. At $(Z_k,B_i)$ nobody remaining saw $j$. U forces $i$ even at $(T,B_i)$ after $T$, contradicting the loss. Persistent wins give $C\to k,J\to j,B_i,Z_k,I\to i$.

So at most one name $x\ne k$ has $q_x=x$. Choose two names $I,J$ with $q_i\ne i$ and $q_j\ne j$. Thus $B_i=Y_i$, $q_i=k$, and the comparison modulo $j\sim k$ forces both writers at $(Z_j,Y_i)$ to return $j$.

**Contradiction.** From the three pending $Y$'s advance $C$ to before $W_k$, leaving $(U_k,H)$. Prepare $Z_i$, then execute $Y_j,J\to j,W_k,Y_k$. The mixed solo from $(U_k,Y_j)$ is hidden. At $(W_k,Y_k)$, $C,K$ reproduce their pair continuation. U forces $k$ even after $Z_i$ at $(Z_i,Y_k)$.

Yet $C$ must replace $Y_i$ from the mixed configuration. Otherwise prepare $Z_j,Z_k$ in either order. Let $C$ decide $j$ or $k$ before $Y_i,Z_j$, or $i$ between them. At identical $(Z_j,Y_i)$ V contradicts $I$'s solos $j$ and, after $Z_k$, $k$.

Prepare $Z_j,Z_i$ in order and pause $C$ before that replacement $T$ at $(H,Y_i)$. Execute $Z_j,J\to j,Z_i,T$. Again $(Z_i,T)$ restores the mixed continuation forcing $i$. Since $C,I,K$ saw no $j$, U forces $i$ after $Y_k$. This gives the same $K$ state and $(Z_i,Y_k)$ as before, a contradiction.

Delete the possible retainer for each anchor. At least five common challengers remain, all constant readers.

## 5. The anchor's first update

Prepare $L_j$ before installing $U_i$ against $V_c$. If unscanned $C$ decides on scanning $(U_i,V_c)$, it returns $i$ and changes nothing. Prepare $Y_i$, then execute $K\to k,L_j,Y_i,J\to c$. The solo starts with $U_k$ against $V_c$ and the cover leaves $(L_j,Y_i)$, giving three outputs.

If $C$ instead prepares a challenger update $W$, pause it there and repeat through $L_j,Y_i$. Nobody remaining saw $k$. Constancy and U force $c$ even after $W$. But $(W,Y_i)$ reproduces the pair continuation preparing $W$, preparing and executing $Y_i$, then executing $W$, forcing $i$. Thus the first update is an anchor update $T_i^c$.

If $L_i$ follows $U_i$, prepare $Y_j$, install $U_i$, prepare $T_i^c$ by scanning $(U_i,V_c)$, then advance $I$ to before $L_i$. Execute $K\to k,L_i,Y_j,T_i^c$. Again $V_c$ persisted until $K$ started. At $(L_i,Y_j)$ hidden $k$ forces $c$ by constancy and U. Yet $(L_i,T_i^c)$ restores the winning pair. Thus $L_i=U_i$.

Prepare both $Y_i,T_i^c$ by scans of $(U_i,V_c)$. Execute $K\to k,U_j,Y_i,T_i^c$. At $(U_j,Y_i)$ hidden $k$ forces $c$ as before. Hence at $(U_j,T_i^c)$ the unscanned $J,C$ still force $c$.

## 6. Transferring an output

Let $C_0,\ldots,C_4$ be the five anchors and $X_0,\ldots,X_4$ five of the remaining common challengers, with inputs $c_r$ and $x_r$. We abbreviate the updates of the pair $X_r,C_r$ to $U_r,V_r,Y_r,T_r$.

Install $(U_r,V_r)$, prepare $T_r$, then run $X_r\to x_r$. Cover with $(U_s,V_s)$, prepare $T_s$ and optionally $Y_s$ by scans alone. Execute $T_r$.

From $(U_s,T_r)$, $C_r$ solos to $c_r$ by the preceding result with $X_s$ as challenger. It must reach a challenger update $Z_{rs}$. Otherwise after decision it leaves $(U_s,H)$ and $T_s$ restores $(U_s,T_s)$ for $C_s\to x_s$, giving three outputs.

Pause before $Z_{rs}$ at $(U_s,H)$. If $X_s$ remained unscanned it now solos to $c_r$ by the same forced continuation. If prepared, it starts with $Y_s$, restoring $(U_s,Y_s)$ and deciding $x_s$.

Neither anchor observes this solo. Execute $Z_{rs},T_s$. Their states and $(Z_{rs},T_s)$ coincide across histories. Each anchor's solo result lies in

```math
\lbrace x_r,c_r\rbrace\cap\lbrace x_r,x_s\rbrace
=\lbrace x_r\rbrace.
```

## 7. Eight names

Chain pairs $0,1,2,3$ in order, stopping each transfer after $X_s$ decides. Keep $Z_{rs}$ pending and use $T_s$ in the next transfer, so that $Z_{01},Z_{12},Z_{23},T_3$ are pending at the end. Only the first transfer contains the initial run $X_0\to x_0$. Each later transfer starts at its cover, with $T_r$ already pending and $X_r$ finished. The next cover erases the entire solo. Thus besides $x_0$ we independently choose one output from each

```math
D_r=\lbrace c_r,x_{r+1}\rbrace,\qquad r=0,1,2.
```

Execute $Z_{12},T_3$. At $(Z_{12},T_3)$, $C_1,C_2,C_3$ have identical states across choices, with $Z_{23}$ pending. Each has seen only its pair and possibly the next challenger. Omitting pair zero preserves their views by preparing $T_1$ directly and omitting the first transfer and $X_1$'s decision. Thus validity excludes $x_0$.

Identify the two members of each $D_r$. Two distinct continuation classes in one run would yield six outputs by choosing earlier decisions avoiding both representatives. U with relabelled outputs therefore forces one class.

Executing $Z_{23}$ restores $(Z_{23},T_3)$ giving $x_2$ by transfer. Hence $C_1$ solos into $D_1$. Shifting indices by one gives the corresponding conclusion for $C_2$ at $(Z_{23},T_4)$.

Now chain only $1,2,3$, with the initial run $X_1\to x_1$. Cover with $(U_4,V_4)$, prepare $T_4$, run $X_4\to x_4$. Execute

```math
Z_{12},T_3,\ C_1\to v,\qquad
Z_{23},T_4,\ C_2\to w.
```

The covers restore exactly the two compared memories and solo states. Neither $C_2$ nor $C_4$ saw the first solo. Thus $v\in D_1,w\in D_2$. Choose the earlier flexible decisions opposite $v,w$. Together with $x_1,x_4$ these give six distinct outputs from eight names, a contradiction.

## 8. Assembly

Give the processes pairwise distinct inputs. The side of a writer is the component of its first update. All blocks are chosen before the execution starts. By Section 2, whenever two pools of 330 unused writers on opposite components are available, all fresh or with advanced writers from one common side only, one of the two kinds of block can be formed from them: 4 names with 3 distinct outputs, or 8 names with 6 distinct outputs. We call these the large blocks. Only the names that take part are used up.

**Choice of the blocks.**

1. While each side has at least 330 unused writers, form a large block from 330 fresh writers of each side. When this stops, let $B$ be a side with fewer than 330 unused writers and $A$ the other side. If both sides have fewer than 330, let $A$ be a side with at least as many unused writers as the other.
2. While side $A$ has at least 666 unused crossing writers, form a large block from 330 fresh ones and 330 advanced ones. If this happens at least once, at least $666-8=658$ crossing writers of side $A$ remain.
3. Now side $A$ has at most 665 unused crossing writers. Let $M$ be the number of all unused writers of side $A$. If $M>665$, reserve $M-665$ one-sided writers of side $A$ for solo runs. There are enough of them, and exactly 665 writers of side $A$ remain.
4. At most $665+329=994$ writers remain, and we call their number $r$. If $r\ge1$, apply the construction in the proof of Theorem 1 in [README.md](README.md) to them. It yields at least $\lfloor(2r+1)/3\rfloor$ distinct outputs.

**Direction of the advancements.** Suppose that Step 2 formed a block or Step 3 reserved a writer. Then at least 658 writers of side $A$ remain for Step 4. The mixed blocks with three processes in the proof of Theorem 1 are formed while both sides have at least two unused writers. Each uses at least one of the at most 329 writers of side $B$, so there are at most 328 of them, and they use at most 656 writers of side $A$. Hence at least two writers of side $A$ and at most one writer of side $B$ are left after them. So the rest of that construction also advances only crossing writers of side $A$, and its solo runs are runs of writers of side $A$. If Step 2 formed no block and Step 3 reserved no writer, then only Step 4 uses advanced writers or solo runs, and any orientation is allowed.

**Execution.**

1. All processes scan the empty memory. Immediate deciders output their inputs. The memory stays empty.
2. All selected advancements are made, one after the other. Each begins by overwriting the component of side $A$, and the other component stays empty.
3. The reserved one-sided writers run alone, one after the other. Each first overwrites the component of side $A$, then sees only its own values, outputs its input, and leaves the other component empty.
4. The solo runs of Step 4 follow. They are runs of one-sided writers of that side, or a single run of a crossing writer. Each of them outputs its own input.
5. All blocks follow, one after the other. Each begins with one update to each component before any new scan, so it erases everything that was there, and none of its members has seen anything of the other blocks. Hence its chosen execution can be replayed.

If only Step 4 uses advanced writers or solo runs, read this with the side from which that construction advances in place of $A$.

**Count.** Outputs of different blocks and of different solo runs are distinct, since all inputs are distinct. Let $b$ be the total number of distinct outputs. A large block contributes at most $0$ to $3n-4b$. An immediate or reserved process contributes $3-4=-1$. The writers of Step 4 contribute at most

```math
\max_{0\le r\le994}\left(3r-4\left\lfloor\frac{2r+1}{3}\right\rfloor\right)=332,
```

and the maximum is attained at $r=992$. So $3n-4b\le332$. Since $3n\ge4k+333$, we get $4b\ge4k+1$ and thus $b\ge k+1$, which contradicts agreement. $\square$

## References

The definitions, Lemma U and Lemma V are in [anonymous-processes.md](anonymous-processes.md). The references are listed in [README.md](README.md).
