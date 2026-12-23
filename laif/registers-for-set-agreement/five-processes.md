# Five processes and two registers

**Theorem 8.** Let the input set have at least 9 values. Every deterministic anonymous obstruction-free protocol for 3-set agreement among 5 processes uses at least 3 registers. With the known anonymous protocols using $n-k+1$ registers (see [reference 2](README.md#references)), the number is exactly 3.

**Common start.** With or without identifiers, a deterministic valid obstruction-free protocol on two components admits four different decisions on any assignment of five distinct inputs on which all five first update the same component.

## 1. Preparations and covered quartets

Use the [model](README.md#model) and [Lemmas U and V](anonymous-processes.md#2-univalence). Fix the assignment. A writer is one-sided if its solo from empty memory uses only its starting component. Otherwise it crosses. Section 9 deals with one-sided writers. Until then all five cross. Suppose at most three values occur in any execution on this assignment.

All scan empty. Leave each writer before its first update or advance it to just before its first opposite update. Advance them successively. Each overwrites the starting component before scanning again and sees only its own records against an empty component. Thus each has its solo state.

For any four writers make these choices independently. Leave the fifth fresh and run it alone after the advancements. It too overwrites first, sees only itself and decides its input. Start the quartet with two pending updates to opposite components, a **cover**. This erases the entire solo. The quartet can reproduce its states and memory without the fifth writer. Hence by validity every quartet output belongs to the quartet's inputs, since absent names can be given those inputs too. Every such covered quartet therefore has at most two different outputs. We can repeat the construction with a different quartet each time.

All updates are blind. Write $I$ for the writer with input $i$. Use either component order $(X,Y)$. Write $U_i,V_i$ for the alternative independent updates of $I$ on $X,Y$. Letters also denote records. Preparing an update runs its writer alone up to but excluding that update. An executed update leaves its writer unscanned until its next scan. Listed updates have no intervening scans. A pending writer has already scanned to determine its update. Only stated writers move. All quartet members remain undecided except where decisions are specified.

In $I\to v$ only $I$ runs through decision $v$. Each scan sees the starting records except where replaced by its own updates. Unspecified final records are arbitrary, denoted by $H$ where needed. A solo result asserted at a configuration describes a possible continuation. In comparing solos only the writer's state and memory matter.

If a decision is hidden from three survivors, meaning their states and memory replay without its input, validity excludes it thereafter. U gives univalence, one value throughout all their continuations. If the same three undecided states and memory follow either of two distinct decisions, V gives univalence modulo identifying those values. Three possible prior decisions give genuine univalence. The hidden fifth decision is understood throughout.

When a solo is hidden by a cover, omitting the solo and the deciding writer's independent preparation preserves the survivors' observations. Earlier preparations by the omitted writer must likewise be erased before any survivor scans them.

## 2. Pair univalence

A covered pair cannot output two values. Two other independently prepared writers could then cover both components and one could decide a third value by replay of their pair alone.

For a target $(U_i,V_c)$ use two auxiliary names $B,F$. Install $(U_b,V_f)$. If either unscanned writer solos to its own input, take that decision and execute $U_i,V_c$. The other auxiliary has never scanned the pair. The decision is hidden from it and both targets, so U suffices.

Otherwise $B$ solos to $f$ and $F$ to $b$. Along the former solo the stationary $F$'s solo result must become $f$ by pair agreement. Stop before the first changing update $W$ of $B$. Compare

```math
F\to b,\ W,\ U_i,V_c
\qquad\text{and}\qquad
W,\ F\to f,\ U_i,V_c.
```

Blindness leaves $B$ identical and unscanned. V identifies $b,f$, irrelevant to target-only outputs in $\lbrace i,c\rbrace$. Thus the two unscanned target writers are univalent. Call the value the winner.

Fix anchor $C$ on $Y$. Write $W_c$ for the challengers $i$ winning at $(U_i,V_c)$. In each fresh experiment install $V_c$ together with the first executed $U$ before either writer scans again. Until moved explicitly $C$ stays unscanned. A winning pair is **immediate** if each writer's first scan of it prepares a $Y$-update.

## 3. Two or three winners and a loser

**Strong lemma.** If $2\le |W_c|\le3$, every winning pair at $C$ is immediate.

Take winners $I,J$ and a third challenger $K$. Write $h$ for the winner at $(U_k,V_c)$. Here choose a loser, so $h=c$. The argument through the proof of immediacy also works for $h=k$, as needed in Section 4.

Each winner $I$ reaches a first $Y$-update $Y_i$ running from its pair. Otherwise $I\to i$ leaves $(H,V_c)$ and $U_j$ hides $i$ from $C,J,K$. At $(U_j,V_c)$, $J$ solos to $j$ and $K$ starting with $U_k$ solos to $h$, contradicting U. If $K$ wins too, the same argument applies to it with $I,J$ as the other winners.

Let $L_i$ be the last $X$-update before $Y_i$, possibly $U_i$ itself. Preparations to $Y_i$ leave $(L_i,V_c)$. They can be reordered since each starts with $U_i$ and scans only its own records against $V_c$. The unscanned anchor solos to the last preparer's input by pair univalence. The same applies to any partial preparation after $U_i$ and before $Y_i$.

### A reader

For $R=U_k$ compare $K$'s solos at $(R,Y_i),(R,Y_j)$ just after $R$. Prepare $Y_i,Y_j$ in either order. Let $C$ decide $i$ or $j$, then execute $R,Y_i$. Survivors $K,I,J$ are identical with $Y_j$ pending. Executing it changes $(R,Y_i)$ to $(R,Y_j)$. V equates the results modulo $i\sim j$. By replay without $J$ the first belongs to $\lbrace k,c,i\rbrace$, and similarly for the second. Thus they coincide in $\lbrace k,c\rbrace$ or respectively equal $i,j$. Call the latter adoption.

If the scan of $(U_k,V_c)$ prepares another $X$-update, take that pending update as $R$ instead. Prepare it before the other two preparations for the same comparison. Preparing it last leaves $(U_k,V_c)$ and adds prior decision $h$. V now gives genuine equality in $\lbrace k,c\rbrace$.

### Excluding adoption when the next step is a decision or a $Y$-update

Suppose $K$ adopts at $U_k$. Prepare $Y_i$, run $J\to j$ starting with $U_j$ against $V_c$, then execute $U_k,Y_i$. At $(U_k,Y_i)$, unscanned $C,I,K$ have seen no $j$. Adoption and U force $i$. Call this mixed univalence. In particular $C$ and $I$ can use it with any inactive state of $K$. It holds also with $i,j$ exchanged.

In the first reader comparison $I$ therefore solos to $i$. V restricts every survivor output to $\lbrace i,j\rbrace$. In particular, with $Y_i,Y_j$ pending against $U_k$, continuations by $I,J$ starting with either update give only these values. Use the comparison with that update first. The previous $Y$ record and inactive states are immaterial.

From $(U_k,V_c)$ the unscanned $C$ must reach an $X$-update $W_k$. Otherwise after preparing $Y_i,Y_j$ execute $U_k,C\to h,Y_i$. Since $U_k$ persists, this adds a third history to the comparison. Genuine univalence contradicts $I$'s solo $i$ and $J$'s solo $j$ starting with $Y_j$.

Prepare $Y_i,Y_j$, execute $U_k$ and let $K$ scan $(U_k,V_c)$. It decides $h$ or prepares $Y_k$. In the latter case its solo starting with $Y_k$ gives $h$ by pair univalence.

### If $K$ can decide leaving $U_k$ untouched

Take this decision first, including the case of decision on the scan. Memory is $(U_k,H)$, $C$ unscanned and $Y_i,Y_j$ pending. Each of $I,J$ starting with its pending update must reach an $X$-update $Z_i,Z_j$ respectively. Otherwise $I\to i$ leaves $(U_k,H)$ and $Y_j$ restores $(U_k,Y_j)$ for $J\to j$, giving $h,i,j$.

Write $B_i$ for the last $Y$-update before $Z_i$, similarly for $J$. Preparing $Z_j$ leaves $(U_k,B_j)$, so $C$ solos to $j$ by mixed univalence. Execute $C\to j,Z_j,Y_i$. Both writers at $(Z_j,Y_i)$ must solo to $j$. Indeed $h,j$ have occurred and the restriction to $\lbrace i,j\rbrace$ applies by omitting $C$'s erased solo.

If $B_i$ follows $Y_i$, prepare $B_i,Z_j$ in either order. Each preparation starts by overwriting $Y$ against unchanged $U_k$. The last preparer determines $C$'s decision $i$ or $j$. After it execute $Z_j,B_i$. Again the restriction excludes $h$, forcing incompatible solo results $i,j$ at identical $(Z_j,B_i)$. Thus $B_i=Y_i$.

Prepare $Z_j$, then $Z_i$, leaving $(U_k,Y_i)$. Run $C$ towards $i$. If it decides preserving $Y_i$, execute $Z_j$ and obtain $j$ from $J$ as above. Otherwise pause before its first $Y$-update $T$ at $(H,Y_i)$. Execute

```math
Z_j,\ J\to j,\ Z_i,T.
```

At $(Z_i,T)$ the unscanned $I,C$ reproduce their mixed continuation omitting $J$'s intervention, so $C$ solos to $i$. Either way three values occur.

### If $K$ must replace $U_k$

Return to $(U_k,V_c)$ with all three $Y$-updates pending and $C$ unscanned. Let $Z_k$ be the first subsequent $X$-update in $K$'s solo. Again $Z_i,Z_j$ must exist. Otherwise $I\to i$ preserves $U_k$ and $Y_j$ hides $i$ from $C,J,K$ at $(U_k,Y_j)$. But $J$ solos to $j$ and $K$ beginning with $Y_k$ to $h$, violating U.

For each $x$ let $B_x$ be its last $Y$-update before $Z_x$. Preparations to $Z_x$ reorder freely, each starting with $Y_x$ and leaving $(U_k,B_x)$. The unscanned $C$ then solos to $i,j,h$ for $x=i,j,k$ respectively by mixed or pair univalence.

Let $q_i$ be $I$'s solo at $(Z_k,B_i)$ just after $B_i$. Prepare $B_i$, then $Z_j,Z_k$ in either order. Let $C$ decide $j$ or $h$, then execute $Z_j,B_i$. At $(Z_j,B_i)$ both writers' solos lie in $\lbrace i,j\rbrace$. Replay their preparations and cover alone from the three pending updates, omitting $K$'s later moves and $C$'s solo.

Pending $Z_k$ now gives the comparison with $q_i$. The solo of $I$ at $(Z_j,B_i)$ is $i$ or $j$, and by V $q_i$ agrees with it modulo $j\sim h$. So $q_i$ lies in $\lbrace i,j,h\rbrace$. Replay $I,K$ without $J$ from the outset, preparing $Y_i$ then $Y_k$, then $B_i,Z_k$ and executing $Z_k,B_i$. Validity excludes $j$. If $B_i$ follows $Y_i$, preparing $B_i$ last adds prior decision $i$, so genuine univalence forces $q_i=i$.

Suppose $q_i=i,q_j=j$. Prepare $B_i,B_j,Z_k$. Run $C$ from $(U_k,B_k)$ towards $h$. Both pending $B_i,B_j$ initially give their writers solo wins since each restores its mixed continuation. A first update $T$ destroying either win, say $I$'s, must target $X$ since $B_i$ overwrites $Y$. Pause just before it and execute

```math
J\to j,\ B_i,Z_k.
```

At $(Z_k,B_i)$, $C,I,K$ saw no $j$. The initial preparation of $K$ erased $J$'s first records and the preparation of $Z_k$ erased any later $Y$ records before $C$ scanned. U and $q_i=i$ force $i$ even after $T$. But $(T,B_i)$ gives $I$ exactly the solo view after the loss. If both wins persist, $C\to h,J\to j,B_i,Z_k,I\to i$ gives three values.

Thus choose $I$ with $q_i=h$. Then $B_i=Y_i$ and the comparison modulo $j\sim h$ forces both writers at $(Z_j,Y_i)$ to solo to $j$.

From the three pending updates advance $C$ to before $W_k$, leaving $(U_k,H)$. Prepare $Z_i$, then execute

```math
Y_j,\ J\to j,\ W_k,Y_k.
```

Mixed univalence gives $j$. At $(W_k,Y_k)$ the unscanned $C,K$ reproduce their pair continuation, forcing $h$. Since $j$ is hidden from $C,I,K$, U forces $h$ even after pending $Z_i$. Thus $K$ solos to $h$ at $(Z_i,Y_k)$.

Yet from $(U_k,Y_i)$ the unscanned $C$ must replace $Y_i$. Otherwise prepare $Z_j,Z_k$ in either order from the three pending updates. Let $C$ decide $j$ or $h$ before $Y_i,Z_j$, or $i$ between them. The identical survivors at $(Z_j,Y_i)$ have $Z_k$ pending. V contradicts $I$'s solo $j$ there and $q_i=h$ after $Z_k$.

Instead prepare $Z_j,Z_i$ in order, leaving $(U_k,Y_i)$ with $Y_k$ pending. Pause $C$ before its first replacement $T$ at $(H,Y_i)$. Execute $Z_j,J\to j,Z_i,T$. At $(Z_i,T)$ the unscanned $I,C$ reproduce the mixed continuation forcing $i$. As $j$ is hidden from $C,I,K$, U forces $i$ after $Y_k$. This gives the identical $K$ state and $(Z_i,Y_k)$, a contradiction. This excludes adoption in the stated cases.

### Immediacy

We have a pending $X$-update $R$ of $K$ giving the same solo result $v\in\lbrace c,k\rbrace$ at $(R,Y_i),(R,Y_j)$. Prepare $R$, install $U_i$ against $V_c$ and let $C$ scan. If it decides $i$, prepare $Y_i$ and execute $J\to j,R,Y_i,K\to v$, three values. Here and below $J$ starts with $U_j$ against unchanged $V_c$.

If $C$ prepares an $X$-update $W$, repeat through $R,Y_i$. At $(R,Y_i)$ hidden $j$ and U force $v$ for $C,I,K$ even after $W$. Yet $(W,Y_i)$ restores the pair continuation of $C,I$ forcing $i$. Thus $C$ prepares a $Y$-update $T_i$. Repeat through $R,Y_i$ with $T_i$ pending. U again forces $v$, so both $K,C$ solo to $v$ after $T_i$ at $(R,T_i)$.

If $L_i$ follows $U_i$, prepare $R$, execute $U_i$, prepare $T_i$ by $C$'s scan and advance $I$ to before $L_i$. Execute $J\to j,L_i,T_i$. At $(L_i,T_i)$ the restored pair forces $i$. Hidden $j$ and U force $i$ even after $R$, contradicting $K$'s result at $(R,T_i)$. Thus $L_i=U_i$.

This proves immediacy for either winner and hence the strong lemma. The argument for $I$ needs only the indicated reading against $I$, with a distinct winning solo from the remaining challenger.

## 4. Three or four winners

For winning $J$ define its reading of another winner $I$ as its solo output just after $L_j,Y_i$ at $(L_j,Y_i)$. Compare two other winners $I,K$ by preparing $L_j$, then $Y_i,Y_k$ in either order. Let $C$ decide $i$ or $k$, then execute $L_j,Y_i$. At $(L_j,Y_i)$ with $Y_k$ pending, V equates the readings modulo $i\sim k$. The first lies in $\lbrace i,j,c\rbrace$ by replay without $K$. Thus a reader always returns $c$ (a constant reader), always retains $j$, or always adopts the other winner's input.

Adoption is impossible. If $L_j$ follows $U_j$, preparing $L_j$ last adds prior decision $j$, forcing equal readings. Otherwise the first pair scan prepares $Y_j$, and Section 3 excludes adoption with $J$ as reader and $h=j$.

Suppose $J,K$ both retain. Prepare $L_j,L_k,Y_i$ and run $C$ from $(L_i,V_c)$ towards $i$. Both pending updates initially restore their writers' winning pair continuations. At the first update $T$ destroying either win, say $J$'s, pause before it. It targets $Y$ since $L_j$ overwrites $X$. Execute $K\to k,L_j,Y_i$. At $(L_j,Y_i)$ hidden $k$, retention and U force $j$ for $C,I,J$ even after $T$. But $(L_j,T)$ reproduces the lost win. Persistent wins give $C\to i,K\to k,L_j,Y_i,J\to j$.

Thus at least all but one are constant. For a constant reader $J$ and another winner $I$, take a third winner $K$. Apply the immediacy argument with reader $J$, $R=L_j$, $v=c$ and intervening solo $K\to k$. It gives immediacy for $I$ and $C$'s solo $c$ at $(L_j,T_i)$. There are at least two constant readers, so each can use another. In particular $L_j=U_j$.

## 5. Overlap

Let $J$ be constant at $C$ with at least three winners. Suppose $J$ also wins immediately at another anchor $D$. Choose another immediate winner $I$ at $C$ distinct from $D$. Name a third winner $K$ at $C$, distinct from $I,J$. It may be $D$.

In the quartet $C,I,J,K$ prepare $Y_i,T_i$ by both scans of $(U_i,V_c)$. Execute $K\to k,U_j,T_i$. At $(U_j,T_i)$, $C,J$ are unscanned and $I$ has $Y_i$ pending. Hidden $k$, Section 4 and U give univalence for $c$.

Now use $C,I,J,D$. Prepare $Y_i,T_i$ as before and run $I\to i$. Install $(U_j,V_d)$. Have $D$ scan to prepare $T_d$ and optionally $J$ scan to prepare $Y_j^d$, both targeting $Y$. Execute $T_i$. At $(U_j,T_i)$, $C$ solos to $c$. It must reach an $X$-update $Z$. Otherwise it leaves $(U_j,H)$ and prepared $J$ restores $(U_j,Y_j^d)$ for decision $j$, giving $i,c,j$.

Pause $C$ before $Z$ at $(U_j,H)$. Unscanned $J$ now solos to $c$ by the first quartet's univalence. Prepared $J$ solos to $j$ starting with $Y_j^d$. Take that solo and execute $Z,T_d$. The unscanned $C,D$ have identical states and memory $(Z,T_d)$ in both histories. Thus $C$'s solo lies in

```math
\lbrace i,c\rbrace\cap\lbrace i,j\rbrace=\lbrace i\rbrace.
```

Repeat both histories leaving $Y_i$ pending instead of deciding $i$. The cover $U_j,V_d$ makes all subsequent observations identical. Now $C,D,I$ survive after decision $c$ or $j$. V forces the singleton class of $i$ by $C$'s unchanged solo. But executing $Y_i$ leaves $(Z,Y_i)$, where $C$ must solo to $c$ by the first quartet. Indeed there $C$ can run to $Z$ and execute it followed directly by $Y_i$. This contradiction excludes the overlap.

## 6. Counting

Sections 2 to 5 use only that the two updates of each writer are prepared independently and target different components. They therefore hold with $X$ and $Y$ exchanged.

Put $M_{ic}=1$ for $i\in W_c$, zero otherwise, including the diagonal. The opposite orientation has off-diagonal entries $1-M_{ci}$ and zero diagonal. In each orientation impose the following necessary constraints, marking only the indicated winners. Constant marks are included among immediate marks.

| Winners | Immediate | Constant |
|---|---|---|
| 0 or 1 | 0 | 0 |
| 2 | 2 | 0 |
| 3 | 3 | 2 |
| 4 | 3 | 3 |

No constant mark may be immediate in another column by Section 5. There are always two other marked immediate winners at its own anchor, so one avoids $D$.

The size of a column is its sum. Call a column with at least three winners large. Two large columns must each have size three, since three constant marks would leave only two names available for the other column. Their four distinct constant marks exclude any further column of size at least two. Thus two or more large columns give total at most nine.

The two orientation totals sum to twenty. Consider one with total $s\ge10$. If it has a large column $c$ of size $d$, all others have size at most two. Their combined deficit from two is $d+8-s$. At most this many of the $d-1$ marked constants can be winners in another column, since only singleton columns can use them. Hence at least

```math
(d-1)-(d+8-s)=s-9
```

constants occur only at $c$.

Each such name $i$ gives an opposite column with exactly the three winners outside $\lbrace i,c\rbrace$. Two such columns share two winners, impossible since each needs two constants avoiding the other column's three immediate winners. Thus $s\le10$. Without a large column this bound holds anyway, so both totals equal ten.

If there is a large column $c$, a constant $i$ occurring only there gives the unique opposite large column $i$. Apply the same reasoning in reverse. A constant occurring only at $i$ must be $c$, the unique original large column. Yet $i$ beats $c$ in the original orientation, so $c$ cannot beat $i$ in reverse.

Thus neither orientation has a large column. Every column in each has size two, so every row and column of $M$ sums to two.

[`winners.py`](sim/winners.py) enumerates the same constraints on all $2^{20}$ matrices. Exactly 216 survive.

## 7. Forced second-level responses

Fix anchor $C$, winners $D,E$ and loser $B$. Every pair is immediate in its winning orientation. Thus $B$'s scan of $(U_b,V_c)$ prepares an $X$-update $R$. Write $Y_d,Y_e$ for the winners' updates on $Y$ and $T_d$ for $C$'s update on $Y$ prepared at $(U_d,V_c)$. We claim

```math
B\text{ solos to }c\text{ at }(R,Y_d).\tag{1}
```

Prepare $R,Y_d,Y_e$ in any order. Each preparation installs its $U$ and scans against $V_c$. Let $C$ decide the last pair's winner $c,d$ or $e$, then execute $R,Y_d$. At $(R,Y_d)$ the identical survivors $B,D,E$ have $Y_e$ pending. V gives genuine univalence. Thus $B$'s solos there and after $Y_e$ coincide. Omitting the unused winner in each replay puts the result in

```math
\lbrace b,c,d\rbrace\cap\lbrace b,c,e\rbrace=\lbrace b,c\rbrace.
```

Instead leave $U_e$ pending. Prepare $R,Y_d$ in either order, let $C$ decide $c$ or $d$, then execute $R,Y_d$. V equates $B$'s result with $E$'s starting with $U_e$ modulo $c\sim d$. At $(U_e,Y_d)$, $E$'s solo replays without $B$ and belongs to $\lbrace e,c,d\rbrace$. This excludes $b$, proving (1).

We also have

```math
B\text{ solos to }c\text{ at }(R,T_d).\tag{2}
```

Prepare $R$, then install $U_d$ and have $D,C$ scan $(U_d,V_c)$ to prepare $Y_d,T_d$. Execute $E\to e$ beginning with $U_e$ against $V_c$, then $R,Y_d$. At $(R,Y_d)$, hidden $e$, (1) and U force $c$ for $B,D,C$ even after pending $T_d$. This proves (2). Both statements hold with components exchanged.

## 8. Contradiction

Choose any $b$, then $c\ne b$ with $M_{bc}=0$. Choose $d$ with $M_{dc}=1$. Of the two ones in row $b$ choose a column $a\ne d$. The four names are distinct. Use these updates.

| Update | Writer | Scan | Target |
|---|---|---|---|
| $S$ | $A$ | $(U_b,V_a)$ | $Y$ |
| $R$ | $B$ | $(U_b,V_c)$ | $X$ |
| $P$ | $C$ | $(U_b,V_c)$ | $X$ |
| $Q$ | $D$ | $(U_d,V_c)$ | $Y$ |

By (1), $B$ solos to $c$ at $(R,Q)$. By (2) in reverse, $A$ solos to $b$ at $(R,S)$. Indeed at anchor $B$ the winner is $C$, the loser $A$, and the anchor response to $C$ is $R$.

Install $(U_b,V_a)$ and let only $A$ scan to prepare $S$. Execute $V_c$ and let $B$ scan to prepare $R$. Optionally let $C$ scan to prepare $P$. Execute $U_d$ and have $D$ scan $(U_d,V_c)$ to prepare $Q$.

* If prepared, $C$ executes $P$, restoring $(P,V_c)$ from its pair with $B$, and solos to $c$.
* Otherwise unscanned $C$ solos to $d$ from $(U_d,V_c)$.

After either decision execute $R,S$. At $(R,S)$, $A,B$ are identically unscanned with $Q$ pending for $D$. Yet $A$ solos to $b$ and after $Q$ at $(R,Q)$, $B$ solos to $c$. V identifies only $c,d$, a contradiction.

## 9. From nine inputs to five processes

First finish the common start statement. Let $t$ count one-sided writers. A pair means a cover followed by one writer's solo. A triple uses the [three-process block](README.md#a-block-three-processes-two-outputs) giving two values. Use crossing writers for the blocks, one fresh and one advanced, with the third ready on whichever side the block requires.

| $t$ | Execution |
|---|---|
| 4 or 5 | Four one-sided solos |
| 3 | Three one-sided solos, then a pair |
| 2 | Two one-sided solos, then a triple |
| 1 | One one-sided solo, one crossing solo, then a triple |
| 0 | Sections 1 to 8 |

Choose the block first. All scan empty and the required advancements precede all solos. Each one-sided solo overwrites first, sees only itself and leaves the opposite component empty. A crossing solo comes last and likewise sees only itself. Each solo decides its input. The block cover erases both components' previous contents before either writer scans. Its outputs belong to its own inputs. This gives four values.

For anonymous processes choose nine distinct inputs. The first action after scanning empty depends only on the input. If none decides, five start on one component. If one decides, assign that input and four other distinct inputs. All scan empty and immediate deciders give their own values. For the remaining $r\le4$ writers we need $r-1$ further values.

For $r\le1$ nothing is needed. For $r=2$ take one solo. For $r=3$ two one-sided writers on the same side suffice. Otherwise reserve a solo on a majority side, leaving an opposite pair if both sides occur, or leaving a crossing writer to advance for a pair if all start alike. In the latter case at most one of the three is one-sided, and it takes the solo if present, so the two others cross.

For $r=4$ and two on each side, choose the triple from the four fresh writers as in the block lemma. Run the unused writer solo first, then the triple. Otherwise at least three start alike. If at least three on that side are one-sided, run them alone. If exactly two, use their solos followed by a pair, with one advancement beforehand if necessary. Otherwise reserve the sole one-sided majority writer if present, or any majority writer, for a solo.

The remaining triple has two crossing majority writers and either a fresh opposite writer or another crossing majority writer. Thus one majority writer can take either role for the third participant. In every case use the preparation and execution order above. This proves Theorem 8. $\square$

## 10. Scope

Two components allow atomic scans and hence simulate two registers. The common start result uses ordinary validity over all assignments, including assignments with repeated inputs. It leaves mixed starts with identifiers open. Nine is a sufficient input count for the anonymous conclusion.
