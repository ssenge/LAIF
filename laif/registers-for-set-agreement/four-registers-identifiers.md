# Set agreement with four registers for processes with identifiers

**Theorem 7.** For every $\varepsilon>0$ there is a constant $C_\varepsilon$ such that no deterministic obstruction-free protocol with four registers solves $k$-set agreement among $n$ processes with identifiers when

```math
n\ge (7/2+\varepsilon)k+C_\varepsilon
```

and the input set has at least $n$ values.

## 1. Model and preparations

The processes are asynchronous. Their deterministic programmes may depend on their identifiers. Validity requires every output to be an input. Agreement permits at most $k$ distinct outputs in an execution. Obstruction-freedom requires every undecided process running alone from a reachable configuration eventually to decide.

As in [four-registers.md](four-registers.md), Section 1, use a snapshot object with four initially empty components. A scan reads all components atomically. An update replaces one component without reading memory. This suffices to simulate four registers. We may assume that scans and updates alternate, that the first operation is a scan and that decisions occur only after scans.

A process *covers* a component if its next operation is an update there. Its component and record are already determined.

Fix distinct inputs, one per process. If some processes can be omitted from an execution without changing the observations of the others, leave them idle and give them inputs of the others. Validity then confines the outputs of the others to their own inputs. This is the omission argument. In particular, a process running alone from the start decides its own input.

We use Lemma $U_m$ of [three-registers.md](three-registers.md), Section 2.

**Lemma $U_m$.** Suppose that in every continuation from a reachable configuration by specified $m+1$ undecided processes using $m$ components at most one distinct value is output during the continuation. Then every output in every such continuation has the same value.

The lemma requires neither anonymity nor validity. It applies also after identifying some values in the output alphabet. We use its contrapositive, often by exhibiting two different solo outputs.

Classify each process by its solo execution from empty memory. It decides before updating, or has a first updated component and a second distinct updated component, if any. There are $17$ types.

All selected processes first scan empty memory. A process starting on $X$ can supply a writer on $X$ immediately. If its second distinct component is $Y$, it can also supply a writer on $Y$. Run it until its first pending update there. It first overwrites $X$, sees only itself and leaves all other components empty. Such preparations can be performed successively.

Call either writer a *singleton writer*. A process using only $X$ solo can instead run to decision in the same manner.

Write $XY$ for $\lbrace X,Y\rbrace$ and similarly for larger component sets.

## 2. Blocks and their requirements

A block uses a specified set of processes and guarantees a specified number of distinct outputs from their inputs.

Besides initial empty scans, its execution consists of stages. A stage on $S$ begins by overwriting every component of $S$ before any scan, assumes the components outside $S$ empty and updates only components of $S$. A final stage overwriting all four components may subsequently run without restriction.

The nonempty proper sets $S$ used in this way are the *requirements* of the block. We allow redundant requirements. They form a chain under inclusion. Stages with the same requirement retain their prescribed order. In every block, each process takes part in stages in nondecreasing order of requirement size.

For example, preparing a singleton on $Y$ from $X$ requires $X$. Using a starter directly requires no preparation. An individual decision confined to $X$ requires $X$.

An order of the four components is compatible with a block if every requirement is an initial segment of the order. Full covers impose no requirement.

Disjoint blocks compatible with one order can be executed together. Perform their initial scans, then their stages in increasing order of requirement size, then their final stages. Each stage restores its own starting memory before scanning. Hence every block reproduces its independent observations. Omission gives disjoint sets of outputs.

Fix $\eta>0$. Choose a positive integer $b$ with $6/b\le\eta$ and put

```math
d=7/2+\eta,\qquad M=\max(14,7b+12).
```

We construct blocks with at most $M$ processes and at most $d$ processes per guaranteed output.

## 3. Covers and virtual decisions

The arguments of this section use no equality of programmes.

A preparation group consists of a singleton or a pair prepared together. Identify the inputs of each pair in the output alphabet, giving each group its own label. Different labels guarantee different real outputs.

For a full cover take four writers from different groups, each having observed information from at most its own group. Perform their updates consecutively. Calculate the first writer's solo output label. By omission it belongs to one of the four groups.

Take a fifth writer from a fresh group on the component holding the winning group's record. Its first update erases the only record carrying that group's information. Its solo output therefore has a different label. All five are undecided immediately after the cover. Lemma $U_4$ gives two different labels.

For a triple $XYZ$, take an opening cover $A$, a reserve cover $R$ and a spare writer $t$. Perform $A$, giving

```math
(A_X,A_Y,A_Z,\bot).
```

Run the three opening writers and $t$ virtually on $XYZ$, supplying $\bot$ for the remaining component $W$. A real decision gives its label. At first readiness on $W$ freeze the writer $u$ and give it the provisional label $F(u)$ of its solo output after the hypothetical consecutive updates of $R,u$, giving

```math
(R_X,R_Y,R_Z,u_W).
```

This calculation is reachable and depends only on the frozen state and fixed reserve updates. The virtual protocol is deterministic and obstruction-free.

Different virtual solo labels give two different virtual decisions by Lemma $U_3$. Stop when two different labels have appeared.

Two real decisions suffice. For one real and one provisional decision perform the defining completion of the latter. For two provisional decisions by $u,v$ perform $R,u$. The three reserves and $u,v$ are undecided. The solo output of $u$ has label $F(u)$, whereas $v$ first overwrites $W$ and gives $F(v)$. Apply Lemma $U_4$.

Every completion starts by overwriting all four components and can be deferred.

In particular, independent singleton supplies on $XYZ$ give two outputs with seven processes. Calculate the virtual solo output of an opening writer. If an opening input wins, choose the spare on its component. Its first update erases that input, so its virtual solo output differs.

If a reserve input wins, the calculated decision is provisional. Execute its prefix and defining cover, stopping before the frozen writer scans. Choose the spare on the winning component. The frozen writer has seen no reserve information. The spare erases the winning record and has a different solo output. Apply Lemma $U_4$ to the three reserves, the frozen writer and the spare.

The requirement is $XYZ$ besides singleton preparations. Four independent singleton supplies give two outputs with five processes by the full-cover argument.

## 4. Two component supplies

Suppose sufficiently many independent singleton writers are available on $X,Y$. Their preparations, if any, must have compatible requirements properly contained in $XY$.

The two supplies may come from different populations, with arbitrary identifiers and programmes.

Open a pair $x,y$ by their consecutive updates, giving

```math
(x_0,y_0,\bot,\bot).
```

Neither writer has observed the other before the opening.

Consider their next scans. If either next scan gives a decision, take it. Otherwise, if a writer becomes ready on an inside component $I$, stop it there. Run the other to decision or first readiness outside $XY$. In the latter case the stopped writer can likewise be advanced to decision or first readiness outside $XY$.

Thus the alternatives are a decision, writers covering different outside components, or two writers capable of covering the same outside component $Z$. In the last case either both leave immediately on their opening scans, or one of them, the *secondary*, has stopped on an inside component $I$ and can be left there or advanced to $Z$. The other is the *primary*. Advancing the secondary does not change the primary's state.

All preparation writes are confined to $XY$. Both writers have seen information from at most their pair.

### Ramsey selection

Form ordered columns, each containing a distinct candidate for $X$ and a distinct candidate for $Y$, with all candidates disjoint. For column indices $i<j$ use the $X$ candidate of $i$ and the $Y$ candidate of $j$.

Colour each increasing pair of indices by its alternative, component names and assignments of writers, fixing choices deterministically. There are boundedly many colours. Finite Ramsey selection gives as many homogeneous columns as any prescribed constant requires.

A decision gives one output with two processes.

For different outside components take a full cover with singleton writers on $X,Y$ and outside writers from distinct pairs, as in Section 3. The erasing spare needs at most one further pair or singleton. This uses at most three pair roles and three singleton roles.

For a selectable secondary write $J$ for the other inside component. The opening and reserve covers of $IJZ$ use two primary $Z$ writers and two secondary $I$ writers from four distinct pairs, and two singleton $J$ writers.

Calculate the opening $I$ writer's virtual solo label. A winner on $I$ or $J$ is handled by a singleton spare on its component, as in Section 3 above.

For a winner on $Z$, replace the opening $I$ writer $a$ by a fresh singleton $s$ on $I$ and recalculate. If the label changes, use the original opening with $s$ as spare. Its first update reproduces the modified opening.

If the label stays the same, use the modified opening and advance the displaced secondary $a$ to $Z$ during its pair preparation. This preserves its primary's state and the modified calculation. The displaced pair differs from the winning group. Thus $a$ can erase the winning record, either in the opening or after the defining reserve cover. The virtual or real univalence argument gives two labels.

This uses four pair roles and three singleton roles.

### Immediate common exit

The argument is that of [four-registers.md](four-registers.md), Section 5. We give it here for writers with different programmes.

Take two singleton covers $A,R$ of $XY$ and an increasing triple of other columns $i<j<l$. Let $a$ be the $X$ candidate of $i$, $b'$ the $Y$ candidate of $l$, and $t_X,t_Y$ the two candidates of $j$. Only one spare candidate participates.

Suppose no such execution gives two outputs with seven processes. Use real inputs as labels.

For coexisting frozen writers $p,q$ on $Z$, let $D(p,q)$ be the virtual solo output of the opening $X$ writer after $A,p$, with reserve $R,q$. This depends only on the frozen states and the fixed singleton covers.

For three coexisting frozen writers $p,q,r$, virtual univalence after $A,p$, with $r$ active as spare, gives

```math
D(p,q)=D(r,q).
```

Indeed $r$ can overwrite $p_Z$ before the opening $X$ writer runs.

Also $D(r,q)=D(r,p)$. Their prefixes coincide. If provisional, perform the defining cover $R,q,u$ with frozen opening writer $u$. Apply Lemma $U_4$ to the two reserves, $q,u,p$, comparing $u$'s solo execution with $p$ overwriting $q_Z$ first.

Permuting the three writers equates all six ordered choices.

Open $a,b'$ and freeze both. An opening or reserve singleton winner in $D(a,b')$ can be erased using the appropriate spare candidate, as in Section 3. Hence the winner is $a$ or $b'$.

If $a$ wins, freeze $a$ first. Compare freezing $b'$ before and after $t_X$ overwrites $X$. Freeze $t_X$ after its update in both histories. Homogeneity of $(a,b')$ and $(t_X,b')$ gives three writers on $Z$ in both histories. The states of $a,t_X$ coincide. Writing $b''$ for the second state of $b'$, the triple equalities give

```math
a=D(a,b')=D(a,t_X)=D(b'',t_X).
```

Neither of the last two frozen states has observed $a$. Omission is a contradiction.

If $b'$ wins, freeze it first and compare freezing $a$ before and after $t_Y$ overwrites $Y$. Homogeneity of $(a,b')$ and $(a,t_Y)$ gives the symmetric contradiction.

Thus seven processes give two outputs.

### Packing the pair roles

For the different-exit and selectable-secondary cases we pack the roles by column indices.

On eleven increasing columns use the first eight for four successive ordered pairs and the last three for singleton positions, choosing the appropriate candidate of each column. Allow dummy positions. Colour by a successful assignment of roles, secondary preparations and two winning labels, recording positions only. The execution witnessing the assignment is kept separately.

The number of colours is bounded independently of the programmes. A further Ramsey selection gives a constant-sized homogeneous sequence sufficient for the following construction.

Number the four pair roles in order. Require opposite parities for roles using the same member of a pair and for the two winning pair roles if both winners are pairs. The first constraints form a matching. Adding at most one edge preserves bipartiteness.

Choose increasing offsets $e_1,\ldots,e_4$ of the prescribed parities between zero and seven. Prepare $2b+6$ successive ordered pairs. In repetition $i$, with $0\le i<b$, use pair

```math
2i+e_j
```

for role $j$, numbering from zero. Give each repetition three private singleton columns above the pair pool.

Every chosen tuple has the required order. Each member of a pair is used at most once. A primary's state is independent of the selected secondary preparation. All winning pair indices are distinct, and singleton winners are private.

The cost for $2b$ distinct outputs is at most

```math
2(2b+6)+3b=7b+12.
```

Unused candidates cost nothing.

All these blocks require $XY$, possibly $XYZ$, and the singleton preparations. Whenever $XYZ$ is required here, the homogeneous pair supply also provides independent pairs with both writers ready on $Z$.

## 5. Unions of requirements

Retain with each requirement its supply of writers.

A singleton requirement has starters on its component. A two-component requirement has singleton writers on both components. A triple requirement has either three singleton supplies or two singleton supplies and pairs prepared on those two components supplying both writers on the third.

The supplies for a requirement use only its proper predecessors as preparations.

Suppose two constructions have incomparable requirements $S,T$ whose proper predecessors together form a chain contained in $S\cap T$.

Construct a block using the supplies of $S,T$ on $S\cup T$.

If the union has size two, both requirements are singletons. Apply Section 4 with starters.

If it has size three, neither requirement is a triple. There are singleton supplies on all three components. Apply Section 3.

For a union of size four, at most two components need pair supplies. If two do, both pair preparations use the same two components, since both predecessor sets lie in the intersection.

Take a full cover from distinct groups and a fresh erasing writer as in Section 3. With at most one pair-supplied component this costs at most seven processes.

With two pair-supplied components the only larger cost is eight, comprising two singletons and three pairs. Select two different winning groups. At least one of the three pairs is outside these groups.

Its unused partner is undecided, still covers the same component and has observed information from at most its own pair. Use it in another full cover with otherwise fresh groups. The other three positions require two singletons and one pair. The erasing spare costs at most another pair. Thus at most six additional processes suffice.

The second cover erases the entire preceding memory. By omission its outputs belong to its own groups, which exclude the first two selected winners.

Consequently fourteen processes give four distinct outputs. All pair preparations precede both full covers.

The union construction inherits only the necessary proper predecessors of $S,T$. Every other requirement it introduces has size strictly larger than both $|S|$ and $|T|$.

All supply bounds are absolute constants once $b$ is fixed. More explicitly, in Section 4 choose the Ramsey targets large enough to retain at least $40$ disjoint preparation pairs whenever a triple is supplied by pairs, in addition to the stated packing needs. Each full-cover construction uses fewer than $20$ groups, and each process used excludes at most one pair of each supply. Supplies with overlapping candidate pools therefore admit disjoint choices by taking the groups successively. Singleton supplies can likewise be retained with arbitrarily large constant size.

It follows that there is a constant $H$, independent of the number of populations, sufficient for every construction above when each population consists of at least $H$ processes of one solo type. Alternative calculations may reuse candidates. Only the processes of a single resulting block need be disjoint.

## 6. Compatible proportions

Take finitely many disjoint populations, each consisting of at least $H$ processes of one solo type. Associate one coordinate with each population.

A block has a normalized count vector obtained by dividing its population counts by its total number of processes.

**Lemma.** Every vector of population proportions is a convex combination of normalized count vectors of available blocks compatible with one component order.

**Proof.** Start with the simplex of population proportions. At each original vertex choose a block from its population alone. Use an individual decision or Section 4 with starters and prepared second-component writers.

Record at every vertex its block, requirements, supplies and normalized count vector.

Whenever an edge has incomparable requirements $S,T$ at its endpoints, choose such a conflict minimizing lexicographically over all edges

```math
(\max(|S|,|T|),\min(|S|,|T|)).
```

Every proper predecessor of $S$ is comparable with $T$ by minimality. It cannot contain $T$, so lies in $S\cap T$. The symmetric assertion holds for predecessors of $T$. The predecessors are mutually comparable, again by minimality.

Subdivide the edge by inserting its midpoint and subdivide every incident simplex accordingly. At the new vertex place the union construction of Section 5.

Its inherited requirements have size strictly below the smaller conflicting size. Its other requirements have size strictly above the larger conflicting size.

Every neighbour of the new vertex was an endpoint or adjacent to both endpoints. A conflict involving an inherited requirement and such a neighbour was already present at an endpoint. Its priority cannot equal the selected priority because the inherited requirement is smaller than both selected sizes. Minimality excludes an earlier priority. A conflict involving a new larger requirement has later priority.

Thus no conflict of equal or earlier priority is introduced. The number of edges carrying a conflict of the selected priority therefore drops by at least one. Each priority is exhausted in finitely many subdivisions, and there are finitely many priorities.

In the resulting triangulation the requirements in each simplex form a chain, since every two vertices of a simplex are adjacent.

Map each vertex to its normalized count vector and extend affinely over each simplex. This continuous map $f$ preserves every original face. Indeed every new block uses only populations represented at its endpoints.

For completeness, take an interior point $y$ of the original simplex. On arbitrarily fine triangulations label each vertex $x$ by a coordinate $i$ with $f_i(x)\ge y_i$. Such a coordinate exists since both vectors sum to one. Face preservation makes this a Sperner labelling.

Sperner's lemma gives a fully labelled simplex in each triangulation. By compactness and vanishing mesh, a subsequence converges to a point $x$ satisfying $f_i(x)\ge y_i$ for every $i$. Equality follows by summation. The image is closed, so it includes the boundary too.

Hence $f$ is onto. A preimage of the prescribed proportions lies in a simplex whose vertex blocks have a common compatible order. Its barycentric coordinates give the required combination. ∎

## 7. A finite partition

We now obtain disjoint blocks despite arbitrary differences between processes of the same solo type.

Fix $0<\delta<1/4$. For each of the $24$ component orders and each $1\le r\le M$, form the relation on ordered $r$-tuples of distinct processes that admit a compatible block guaranteeing at least $r/d$ distinct outputs. Let $L=24M$.

For a partition of the processes, call a product of $r$ classes *robust* for its relation if every product of subsets of relative size at least $\delta$ in the respective classes contains a successful tuple. Classes may repeat.

For every $\rho>0$ there is a partition into boundedly many classes, refining solo types, such that for each relation the proportion of tuples lying in products that contain a successful tuple but are not robust is at most $\rho$. Proportions are taken among all $n^r$ ordered tuples.

Indeed, for each relation take the proportion of tuples lying in products containing a successful tuple. Sum these quantities over the relations. The sum is at most $L$ and cannot increase under refinement.

If the assertion fails for a relation, choose an empty subproduct witnessing failure of robustness in every offending product. Refine all classes simultaneously by all the subsets used. Each empty subproduct has relative size at least $\delta^r$. The sum therefore decreases by more than $\rho\delta^M$.

With $q$ classes a refinement uses at most $Mq^M$ subsets for the chosen relation, so produces at most $q2^{Mq^M}$ classes. Starting with at most $17$ classes, the number of rounds and the final number of classes are bounded independently of $n$.

## 8. Fractional packing

For each order introduce a nonnegative variable $z_P$ for every robust product $P$ of that order. Write $r_P$ for its arity and $a_{CP}$ for the multiplicity of class $C$ in it.

Maximize

```math
\sum_P r_Pz_P
```

subject to

```math
\sum_P a_{CP}z_P\le |C|
```

for every class $C$.

Suppose every order has optimum below $(1-\delta)n$. Linear programming duality gives, for each order $\pi$, nonnegative class prices $p^\pi_C$ satisfying

```math
\sum_C |C|p^\pi_C<(1-\delta)n,
\qquad
\sum_C a_{CP}p^\pi_C\ge r_P
```

for every robust product of that order.

Prices can be truncated at $M$ since every right-hand side is at most $M$.

Round each price upwards to a multiple of $\delta/4$. Group processes by solo type and their vector of $24$ rounded prices. There are at most

```math
K=17(\lceil4M/\delta\rceil+1)^{24}
```

groups. Put $\tau=\delta/(4K)$ and discard groups smaller than $\tau n$. Fewer than $\delta n/4$ processes are discarded.

For each order the sum of rounded prices on the retained processes is below $(1-3\delta/4)n$. Their mean is therefore strictly below one.

The constants can be chosen in the following order. First fix $b,M,H,\delta,K,\tau$. Put $Q=KH$ and choose $\rho>0$ so small that

```math
LQ^M\rho\tau^{-M}<1/4.
```

Use Section 7 with this $\rho$ before solving the linear programmes.

From each retained group sample $H$ processes independently and uniformly with replacement. For any specified ordered selection of $r$ distinct sample positions, the probability of falling in an offending product for a specified relation is at most $\rho\tau^{-r}$, by comparison with uniform sampling from all processes.

A union bound over the relations and positions gives probability below $1/4$ of any such event. The probability of a repeated process is at most $Q^2/(2\tau n)$, also below $1/4$ for sufficiently large $n$.

Choose a sample with neither defect. Every successful tuple in it belongs to a robust product for its relation.

Apply Section 6 to the sampled populations, prescribing the proportions of the corresponding retained groups in the original population.

The resulting blocks have one common order $\pi$. Each has average rounded price at least one for $\pi$, by robustness and the dual inequalities. Rounded prices are constant within each population. The convex combination therefore gives average rounded price at least one on the retained processes.

This contradicts the strict upper bound above. Consequently some order has fractional optimum at least $(1-\delta)n$.

## 9. Realization and count

Fix that order and a maximizing solution. Replace each $z_P$ by

```math
\lfloor(1-\delta)z_P\rfloor.
```

The number of products is bounded by a constant depending only on the partition bound and $M$. The resulting integer demands cover at least

```math
(1-\delta)^2n-O_{\eta,\delta}(1)
```

processes.

Realize the demanded blocks successively. In every class the total demand is at most $(1-\delta)|C|$. Hence at each choice the unused subset of every required class has relative size at least $\delta$.

Robustness supplies a successful tuple in the product of these unused subsets. Even for repeated classes its entries are distinct by the definition of the relation. Remove its processes and continue.

The resulting disjoint blocks are compatible with one order. Execute them as in Section 2. Their distinct outputs number at least

```math
\frac{(1-\delta)^2n-O_{\eta,\delta}(1)}{7/2+\eta}.
```

Choose $\eta>0$ and then $\delta>0$ sufficiently small that

```math
\frac{7/2+\eta}{(1-\delta)^2}<7/2+\varepsilon.
```

A sufficiently large constant $C_\varepsilon$ absorbs the bounded rounding loss and the lower bound on $n$ required for sampling. The displayed number of outputs then exceeds $k$ whenever

```math
n\ge(7/2+\varepsilon)k+C_\varepsilon.
```

This contradicts agreement.

Throughout the proof Ramsey colours describe actual candidates and finite assignments of roles. No comparison changes an identifier or assumes equal programmes. Omission changes only the inputs of idle processes. The fixed $n$ distinct input values suffice. ∎

## 10. Scope

The constant $C_\varepsilon$ depends only on $\varepsilon$. It comes from Ramsey numbers and from the partition of Section 7, is very large, and no explicit value is given. The theorem improves the threshold $n\ge4k+1$ of [1, Corollary 33] for $\varepsilon<1/2$ and all sufficiently large $k$. It needs only $n$ input values and covers processes with and without identifiers. For anonymous processes and input sets of size linear in $k$, Theorem 6 in [four-registers.md](four-registers.md) has the threshold $7k/2+2$ for even $k$ and $(7k+3)/2$ for odd $k$. Protocols with $n-k+1$ registers are known [2], so four registers suffice for $n=k+3$.

## References

1. F. Ellen, R. Gelashvili, L. Zhu. Revisionist simulations: a new approach to proving space lower bounds. SIAM Journal on Computing, 2024. doi:10.1137/20M1322923. arXiv:1711.02455.
2. Z. Bouzid, M. Raynal, P. Sutra. Anonymous obstruction-free $(n,k)$-set agreement with $n-k+1$ atomic read/write registers. arXiv:1507.00474.
