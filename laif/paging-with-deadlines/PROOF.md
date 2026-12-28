# Paging with deadlines on k + 2 pages: the exact deterministic ratio

PROVED = complete proof in this file. NUMERICAL = exact integer computation of a finite game.

## 1. Model and statement
Cache of k pages, universe V. A request (p, a, d) must be served: p is in the cache at some moment of [a, d]. Fetching a page costs 1,
evicting is free, several moves may happen at one instant. Online and offline algorithm start with the same full cache. At equal times:
requests arrive, the offline algorithm moves, the online algorithm moves, deadlines expire. An online algorithm is non-clairvoyant if a
deadline becomes known only when it expires. ALG is rho-competitive if ALG <= rho OPT + const on every input.
Known [1]: for |V| >= k+2 every deterministic (even clairvoyant) algorithm has ratio >= k + 1/2; deadline-triggered FIFO has ratio at most k + 1.

**Theorem 1 (PROVED).** Let k >= 2 and |V| = k + 2. There is a deterministic non-clairvoyant algorithm with ALG <= (k + 1/2) OPT
on every input. Together with the lower bound of [1], the deterministic competitive ratio of paging with deadlines on k + 2 pages is
exactly k + 1/2, for clairvoyant and for non-clairvoyant algorithms.

For k = 1 the statement is false: the value for three pages is 5/3 (Theorem 3 in Section 7).

**Remark (FIFO, PROVED).** Deadline-triggered FIFO has ratio exactly k + 1 on k + 2 or more pages, for every k >= 1. So by Theorem 1 it is not optimal on k + 2 pages for k >= 2.
*Proof.* Upper bound: [1, Theorem 4.3]. Lower bound: use k + 2 pages f_1, ..., f_{k-1}, a, b, c, and let one request expire at each step 0, 1, 2, ... Round n consists of the k + 1 steps from T_n = n(k+1) on; the pages that expire are A_n, B_n, f_1, ..., f_{k-1} in this order, where
A_n runs through a, c, b, a, c, b, ... and B_n = A_{n-1} (B_0 = b). Any k + 1 consecutive steps have different pages. Name the pages such that the cache at the start is c, f_1, ..., f_{k-1}, in the order in which FIFO evicts them. A request for a page is released right after FIFO has evicted it; those for a and b are released at the start.
Then before each step the cache of FIFO consists of the k pages before the present one in the sequence c, f_1, ..., f_{k-1}, A_0, B_0, f_1, ... So FIFO fetches at every step, and a page fetched at step i is evicted at step i + k, before its next request expires.
Offline: always keep f_1, ..., f_{k-1}, and one more page. This page is A_n from just before step T_n until just after step T_{n+1} - 1; then it is replaced by A_{n+1}, before step T_{n+1}.
All deadlines are met: FIFO evicts A_{n+1} at step T_n (the request for A_0 is open from the start), so its request is open when the offline schedule fetches it, and it expires at step T_{n+1}. FIFO evicts A_n at step T_n + k = T_{n+1} - 1, so its new request, which expires at step T_{n+1} + 1 as B_{n+1}, is released while the offline schedule still holds A_n.
(The first request for b = B_0 is served by fetching b once at the start, before A_0.) So the offline schedule pays 1 per round, apart from a constant, and FIFO pays k + 1. QED

## 2. Windows, states, levels
The algorithm acts only when a pending request expires ("step"). H = the two pages missing in its cache (holes). If a request for p in H
expires at time t, it arrived after the last eviction of p by the algorithm (or p has been missing from the start): a request that arrives while p is cached
is served at once. So the offline algorithm has p in its cache at some moment after that eviction and up to t. We use only this
consequence, so all lower bounds on OPT below stay valid whatever else is requested. Requests expiring at the same time are handled one
after the other.

Offline algorithm: w.l.o.g. its cache is always full, so it has exactly two holes X, and it moves by swaps "fetch f in X, evict z not in X",
cost 1. State (X, A): A = set of pages p in X ∩ H that were in the offline cache at some moment after the last online eviction of p.
Pages of A are *clean* (c), pages of (X ∩ H) \ A are *dirty* (d), pages of X \ H are *neutral* (n). "Nonclean" = dirty or neutral. Rules:
- (swap) fetch f, evict z: X becomes X - f + z; z is clean if z in H, else neutral.
- (expiry of p in H) states with p dirty are impossible from now on.
- (online fetch of p) p in X becomes neutral. (online eviction of x) x in X becomes dirty.
We write {p d, z} for "X = {p, z}, p dirty", and so on; z without a letter means: any status that z can have.

*Level function.* Let B be a number and g a function of the state with values 0, 1, 2, 3. We say g is *valid* for B if every offline
schedule that respected all expiries so far and is now in state (X, A) has cost >= B + g(X, A).
**Lemma 2.** Let g be valid, and suppose that no swap leads from a state with g = i to a state with g >= i + 2. Then g stays valid
under offline swaps. *Proof.* After the swap the cost is >= B + i + 1 >= B + g(new state). QED
We call such g *closed*. Each type below is given by the list of states with level 0 and by claims "level >= 2", "level >= 3"; every state that
is not listed has level 1. When the online algorithm makes a step, we pass to a new type with number B' = B or B + 1, and we have to check
for every surviving state: g(old) >= g'(new) + (B' - B). (*)

## 3. The types
Potential Phi is attached to each type. A step with f online fetches that passes from B to B' has to satisfy
      2 f + Phi(new) <= Phi(old) + (2k + 1)(B' - B).      (**)
Phi = 1 at the start and Phi >= 1 always, so summing (**) gives 2 ALG <= (2k+1) B <= (2k+1) OPT, which is Theorem 1.
In the table s, l, m, ... are pages, L, L0, Q are sets of pages; "no nonclean page in L" means that
every page of X ∩ L is clean. H is the hole pair of the online algorithm.

| type | H | level 0 | level >= 2 | level >= 3 | Phi |
|---|---|---|---|---|---|
| D(u,v) | u, v | {u d, v d} | any clean page | {u c, v c} | 1 |
| K(Q), \|Q\| >= 3 | in Q | X in Q, no clean page | no nonclean page in Q | | 2\|Q\| - 2 |
| K(v,x), Q = {v,x} | v older, x younger | {v d, x d} | no nonclean page in Q; {v d, x c} | {v c, x c} | 2 |
| S(s; L; L0) | s, l with l in L | {s d, y}, y in L nonclean | {s c, y} with y clean or not in L0; s not in X and no nonclean page in L; if L = {l}: {s d, l c} | if L = {l}: {s c, l c} | 2\|L\| - sigma |
| P(l,m) | l, m | m not clean and X contains a dirty page (l d or m d) | {l c, m c} | | 2k + 3 |
| P'(l,m;s) | l, m | as P, but not {m d, s} | {l c, m c} | | 2k + 2 |
| T(m; L; l*; s) | m, y with y in L | {m d, z}, z in L nonclean | {m c, z} with z = l* or z clean or z not in L + s; m not in X and no nonclean page in L; if L = {l*}: {m d, l* c} | | 2\|L\| |
| R(m; L; s) | m, x with x in L - s | {m d, z}, z in L nonclean; {m c, s} | | | 2\|L\| + 1 |
| N(y,q; m,s) | y, q | {y d, z} with z not q c; {q d, z} with z != m; {m, s} | {y c, q c} | | 2k + 3 |
| W(c; L; p,s) | c, x with x in L - s | {c d, z}, z in L nonclean; {p, s} | no nonclean page in L + c + p | | 2\|L\| + 1 |
| E(p,s;x) | x, s | {p, s d} | {s c, z}, any z | | 3 |

Side conditions. S: L0 in L in V - s; sigma = 1 if L0 != L, else 0 (pages of L - L0 are called starred). If sigma = 1 and |L| >= 2, then the
hole l is chosen so that L - l still contains a starred page. T: l* in L, s not in L, and y != l* if |L| >= 2. R: s in L, |L| >= 2, m not in L.
W: s in L, |L| >= 2, c not in L, and either p not in L + c, or p in L, |L| >= 3 and x != p. In R, W the page s is neutral
(cached online), in W also p.
In N, "{y d, z} with z not q c" contains {y d, q d}, and "{q d, z}, z != m" contains z = y clean. In P the pair {l d, m c} is not level 0,
{m d, l c} is.

**Lemma 3 (PROVED).** All types are closed.
*Proof.* A swap keeps one page of X with its status, and the new page is clean or neutral.
D: from {u d, v d} no clean page arises, because the evicted page is not in H. {u c, v c} is reached only from {u c, f} or {v c, f}, level >= 2.
K: from level 0 one nonclean page of Q stays. If Q = {v, x}: {v d, x c} is not reached from {v d, x d}, since x must be fetched first; {v c, x c} is
reached only from {v c, f} with f != x, or {x c, f} with f != v, and these have no nonclean page in Q.
S: from {s d, y} we reach {s d, z} and {y, z} with y in L nonclean; if L = {l} then z != l in the first case. {s c, l c} with L = {l} is reached only from
{l c, f}, f != s, or {s c, f}, f != l, so f not in L0; both have level >= 2.
P, P', N: {l c, m c} (resp. {y c, q c}) is reached only from {l c, f}, f != m, or {m c, f}, f != l. These are not of level 0 (for N: {q c, f} with f != y and
{y c, f} with f != q are not in the list, because {m, s} contains neither y nor q).
T: from {m d, z} we reach {m d, w}, where w = l* c is impossible if L = {l*}, and {z, w} with z in L nonclean.
R has no claims. W: from {c d, z} and {p, s} one of the nonclean pages c, z, p, s (all in L + c + p) stays.
E: the page s is never clean after a swap from {p, s d}, since s must be fetched first. QED

At the start H = X = {u, v}, no window has been visited, and the offline cost is 0: type D(u,v) with B = 0, Phi = 1.

## 4. The algorithm and the steps for k >= 3
For every type and every hole that may expire we state the online action ("evict x" means: fetch the expired page into the place of x), the new type, and the check of
(*) and (**). "Any x" means any page that is cached before the step, apart from the pages named as exceptions; the checks hold for each such choice. K(Q) with two pages always means the type K(v,x), whose
holes are ordered (older, younger); for |Q| >= 3 the order of the holes plays no role. "Survivors" are the states in which the expired page is not dirty; if it is in X, it was clean and is neutral now. A page that is evicted
online in this step is never clean in the new type. If B' = B + 1, then (*) says: old level 0 has no survivors, new level 1 needs old level >= 2, new
level >= 2 needs old level >= 3. If B' = B: new level 1 needs old level >= 1, new level >= 2 needs old level >= 2. New level 3 occurs only for D, K(v,x) and S with |L| = 1. In each case a page just evicted would have to be
clean, so no state has new level 3 after a step.

**D(u,v)**, u expires (v is symmetric). Evict any x. New: K(V - u), holes v (older), x; B' = B + 1.
New level >= 1: u in X (was clean: old >= 2) or v clean (old >= 2). New level >= 2: no nonclean page in V - u, so X = {u, v c}: old 3. (|V - u| = k+1 >= 3.)
(**): 2 + 2k = 1 + (2k+1). OK.

**K(Q), |Q| >= 3**, holes u, v; u expires. Evict x in Q - u - v. New: K(Q - u), v older, x younger, B' = B.
New level >= 1: v clean, or X not in Q, or u in X and then u was clean: old >= 1. New level >= 2: no nonclean page in Q - u, and u, if in X, was clean: old >= 2.
The extra claims for |Q - u| = 2 concern x clean: no such state. (**): 2 + 2(|Q|-1) - 2 = 2|Q| - 2. OK.

**K(v,x)**, the younger page x expires. Evict any y (not x). New: S(v; V-v-x; V-v-x), B' = B + 1. New level 0 {v d, z}, z != x: old level 1. The other survivors:
{v d, x c}: old >= 2; {v c, z}: old >= 2, and {v c, x c}: old 3; v not in X: no nonclean page in Q, old >= 2. New level >= 2: only {v, x} both clean
(v not in X would need X in {x}): old 3. (**): 2 + 2k = 1 + (2k+1) <= 2 + (2k+1). OK.
The older page v expires. Evict y != v, x. New: S(x; V-x; V-x-v), sigma = 1, starred page v is not the hole y. B' = B + 1. New level 0 {x d, z}, all z: fine.
Other survivors: {x c, z}: old >= 2, {x c, v c}: old 3; x not in X: v, if in X, was clean: old >= 2. New level >= 2: only {x c, v}: old 3.
(**): 2 + 2(k+1) - 1 = 2 + (2k+1). OK.

**S(s; L; L0)**, holes s, l.
(a) l expires, |L| >= 2. Evict x in L - l; if sigma = 1 and |L - l| >= 2, choose x such that a starred page remains in L - l - x. New: S(s; L-l; L0-l), B' = B.
Old level 0 survivors {s d, y}, y != l, are new level 0. New level >= 2: {s c, y}, y not in L0 - l: if y = l, it was clean, so old >= 2, else y not in L0: old >= 2;
s not in X and no nonclean page in L - l: l was clean if in X: old >= 2. Claims for a one-page set concern x clean: no state. By the choice of l, sigma does not drop.
(**): 2 + 2(|L|-1) - sigma = 2|L| - sigma. OK.
(b) l expires, L = {l}. Evict any x != s, l. New: S(s; V-s-l; V-s-l), B' = B + 1. New level 0 {s d, z}, z != l: old >= 1. Other survivors: {s d, l c}: old >= 2;
{s c, z}, z != l: z not in L0: old >= 2; {s c, l c}: old 3; s not in X: l not nonclean: old >= 2. New level >= 2: only {s c, l c}: old 3.
(**): 2 + 2k = 1 + (2k+1) <= 2 - sigma + (2k+1). OK.
(c) s expires; B' = B + 1. States of old level 0 have s dirty and do not survive.
(c1) L = {l}. Evict any x != s, l. If l in L0: new S(l; V-l; V-l-s), starred page s is not the hole. If l not in L0: new S(l; V-l-s; V-l-s).
New level 0: {l d, z} (z != s in the second case): old >= 1. Other survivors: {l d, s c} in the second case: l not in L0, old >= 2; {l c, z}, z != s, and
all X without s, l: no nonclean page in L: old >= 2; {s c, z}, z != l: z not in L0: old >= 2; {s c, l c}: old 3. New level >= 2: only {l c, s c}: old 3.
(**): first case 2 + 2k + 1 = 2 + (2k+1), Phi(old) = 2; second case 2 + 2k = 1 + (2k+1), Phi(old) = 1. OK.
(c2) |L| >= 3. Fetch s and l, evict two other pages. New: K(V): every survivor is of level 0, no claims. (**): 4 + 2k + 2 = 5 + (2k+1) <= 2|L| - sigma + (2k+1). OK.
(c3) L = {l, m}, sigma = 0. Evict m. New: P(l,m). New level 1 states: m not in X (m is dirty if in X) and l not in X or clean. Then no page of L is nonclean in X:
if s not in X: old >= 2; if s in X, s was clean and the other page is l clean or not in L0: old >= 2. New level >= 2: none (m clean). (**): 2 + 2k + 3 = 4 + (2k+1). OK.
(c4) L = {l, m}, sigma = 1. By the choice of l, m is starred. Evict m. New: P'(l,m;s). As in (c3), and {m d, s}: it was {s c, m} with m not in L0: old >= 2.
(**): 2 + 2k + 2 = 3 + (2k+1). OK.

**P(l,m)**, l expires. Evict any y != l, m. New: S(m; V-m; V-m-l), starred page l is not the hole; B' = B. New level >= 1: m clean, or m not in X; in the second case
l is not dirty. So X had no dirty page or m was clean: old >= 1. New level >= 2: {m c, l c}: old >= 2 (m not in X cannot happen: X would lie in the clean pages).
(**): 2 + 2k + 1 = 2k + 3. OK.
**P(l,m), P'(l,m;s)**, m expires. Evict any y != l, m. New: S(l; V-l-m; V-l-m), B' = B. New level >= 1: {l d, m c}: old >= 1; l clean or not in X, m not dirty: no dirty
page, old >= 1. New level >= 2: {l c, m c}: old >= 2. (**): 2 + 2k <= 2k + 2. OK.
**P'(l,m;s)**, l expires. Evict y != l, m, s. New: T(m; V-m-s; l* = l; s), B' = B, |L| = k >= 2. New level >= 1: {m d, s}: old >= 1; m clean: old >= 1; m not in X:
no dirty page: old >= 1. New level >= 2: {m c, l}: l was clean: old >= 2; nothing else (y is not clean; X without m meets L in a nonclean page). (**): 2 + 2k = 2k + 2. OK.

**T(m; L; l*; s)**, holes m, y.
(a) y expires, |L| >= 2, so y != l*. Evict x in L - y, x != l* if |L - y| >= 2. New: T(m; L-y; l*; s), B' = B. Old level 0 survivors stay level 0.
New level >= 2: {m c, y}: y was clean: old >= 2; {m c, l*}, {m c, z} with z not in L + s: old >= 2; m not in X and no nonclean page in L - y: y was clean if in X: old >= 2.
(**): 2 + 2(|L|-1) = 2|L|. OK.
(b) L = {l*}, l* expires. Evict x != m, l*, s. New: R(m; V-m-l*; s), B' = B + 1. Survivors that are not of new level 0: {m d, l* c}: old >= 2; {m c, z}, z != s: z = l* or
z not in L + s: old >= 2; m not in X: l* clean if in X: old >= 2. (**): 2 + 2k + 1 = 2 + (2k+1). OK.
(c) m expires, B' = B + 1. If |L| >= 3: fetch m and y, evict two other pages, new K(V), as in (c2): 4 + 2k + 2 <= 2|L| + (2k+1). OK.
If L = {l*}: evict x != m, l*, s. New: W(c = l*; V-l*-m; p = m, s), p not in L + c. Survivors that are not of new level 0: {m c, l*}: old >= 2; {l* c, z}, z != m: old >= 2;
{m c, z}, z != s, l*: old >= 2; X without m, l*: old >= 2. New level >= 2: L + c + p = V, both pages would be clean: none. (**): 2 + 2k + 1 = 2 + (2k+1). OK.
If L = {y, l*}: evict l*. New: N(y, l*; m, s). Survivors that are not of new level 0: {l* d, m}: it was {m c, l*}: old >= 2; {y c, z} with z != l*: old >= 2 (if z = m by "z clean",
otherwise no nonclean page in L); X without y, l*: {m c, z}, z != s, or m not in X: old >= 2. New level >= 2: none. (**): 2 + 2k + 3 = 4 + (2k+1). OK.

**N(y,q; m,s)**, k >= 3; B' = B.
y expires: evict x != y, q, m, s (k - 2 >= 1 choices). New: W(c = q; V-q-m; p = m, s), p not in L + c. Survivors that are not of new level 0: {q d, m}: old >= 1; q clean: old >= 1;
q not in X: y is not dirty, X != {m, s}: old >= 1. New level >= 2: L + c + p = V: none. (**): 2 + 2k + 1 = 2k + 3. OK.
q expires: evict x != y, q, m, s. New: W(c = y; V-y-q; p = m, s), p in L, |L| = k >= 3. Survivors that are not of new level 0: {y d, q c}: old >= 1; y clean: old >= 1; y not in X:
q is not dirty, X != {m, s}: old >= 1. New level >= 2: no nonclean page in V - q: {y c, q c}: old >= 2. (**): 2 + 2k + 1 = 2k + 3. OK.

**W(c; L; p,s)**, holes c, x; B' = B.
x expires. New level >= 1 is always fine, because an old level 0 survivor stays level 0. In every case a state without a nonclean page in L - x + c + p had x clean or not in X: old >= 2.
 - p not in L, |L| >= 3: evict x' in L - x - s. New: W(c; L-x; p,s). (**): 2 + 2(|L|-1) + 1. OK.
 - p not in L, L = {x, s}: evict s. New: S(s; {c, p}; empty set), holes s and c, both leaves starred, sigma = 1. New level 0: {s d, c d}, {s d, p}. New level >= 2: s clean: none;
   s not in X and no nonclean page in {c, p}: x clean if in X, so no nonclean page in L + c + p: old >= 2. (**): 2 + 3 = 5 = 2|L| + 1. OK.
 - p in L, |L| >= 4: evict x' in L - x - s - p. New: W(c; L-x; p,s). OK as above.
 - p in L, L = {x, p, s}: evict p. New: K({c, p, s}), holes c, p. (**): 2 + 4 <= 7. OK.
c expires. The only survivor of level 0 is {p, s}. Evict s. New: E(p,s;x). s is not clean. (**): 2 + 3 <= 2|L| + 1. OK.

**R(m; L; s)**, holes m, x; B' = B.
x expires, |L| >= 3: evict x' in L - x - s. New: R(m; L-x; s). OK.
x expires, L = {x, s}: all survivors of level 0 have X = {m, s}. Fetch m (evict s), fetch x (evict m). New: D(m,s): both pages are dirty if in X, so the claims concern no state.
(**): 4 + 1 = 5 = 2|L| + 1. OK.
m expires: the only survivor of level 0 is {m, s}. Evict s. New: E(m,s;x). (**): 2 + 3 <= 2|L| + 1. OK.

**E(p,s;x)**, holes x, s.
x expires: evict p. New: D(s,p), B' = B. s clean: old >= 2; p is not clean. (**): 2 + 1 = 3. OK.
s expires: fetch s and x, evict two other pages. New: K(V - s), B' = B + 1. If s in X, then s was clean: old >= 2. All other survivors are of new level 0. No state lacks a nonclean
page in V - s. (**): 4 + 2k = 3 + (2k+1). OK.

All pages that are evicted are cached at that time and are not the page just fetched, except in R with L = {x, s}, where the order of the fetches is given. All types reached are in the
table. This proves Theorem 1 for k >= 3.

## 5. The case k = 2
Only N needs an extra page, so N(y,q; m,s) with V = {y, q, m, s} is treated here; B' = B in both steps, Phi(N) = 7.
q expires: evict s. New: K({y, m, s}). New level >= 1: {y d, q c}, y clean, or {q c, m}, {q c, s}: old >= 1. New level >= 2: {y c, q c}: old >= 2. (**): 2 + 4 <= 7. OK.
y expires: evict s. New type Y with c = q, Phi = 5: holes c, s; level 0: {c d, y}, {c d, s d}, {m, s d}; level >= 2: {c c, y}, {c c, s c}, {m, s c}.
Entry: {c c, y}: y was clean: old >= 2; the other claims concern s clean; {c d, m}, {c c, m}, {c c, s}, {y, m}, {y, s}: old >= 1. (**): 2 + 5 = 7. OK.
Closed: {c c, y} is reached from {y, m}, {y, s}, {c c, m}, {c c, s}; {c c, s c} from {c c, .}, {s c, .}; {m, s c} from {m, c}, {m, y}, {s c, .}: none of them has level 0.
Steps of Y (cached: y, m), B' = B. New type Z(a,b; r,t), V = {a, b, r, t}, Phi = 3: holes a, b; level 0: {a d, b d};
level >= 2: b clean (any partner), {a c, b}, {a c, t}, {r, t}. So the level 1 states are {a d, r}, {a d, t}, {b d, r}, {b d, t}, {a c, r}.
s expires in Y: evict y. New: Z(c,y; m,s). The only survivor of level 0 is {c d, y}: new level 0. New level >= 2: y is not clean; {c c, y}: old >= 2; {c c, s}, {m, s}: s was clean:
old >= 2. (**): 2 + 3 = 5. OK.
c expires in Y: evict m. New: Z(s,m; y,c). The only survivor of level 0 is {m, s d}: new level 0. New level >= 2: m is not clean; {s c, m}: old >= 2; {s c, c}: c was clean: old >= 2;
{y, c}: c was clean: old >= 2. (**): 2 + 3 = 5. OK.
Closed (Z): from {a d, b d} a swap keeps a d or b d and brings a cached page r or t: level 1. No state of the list for level >= 2 is reached.
Steps of Z, B' = B + 1 (the level 0 state does not survive):
a expires: evict r. New: P'(b, r; t). Old level 1 survivors {b d, r}, {b d, t}, {a, r}: in the new type {b d, r d}, {b d, t}, {a, r d}: level 0. All others have old level >= 2, and
no new claim >= 2 applies, because r is not clean. (**): 2 + 6 = 3 + 5. OK.
b expires: evict r. New: P'(a, r; t). Old level 1 survivors {a d, r}, {a d, t}, {a c, r}: new {a d, r d}, {a d, t}, {a c, r d}: level 0. All others: old >= 2. (**): 2 + 6 = 3 + 5. OK.
For k = 2 the other steps of Section 4 need no page that does not exist: W occurs only with p not in L and |L| = 2. This proves Theorem 1. QED

## 6. One cache slot, at least four pages, non-clairvoyant algorithms: the ratio is 2
**Theorem 2 (PROVED).** Let k = 1 and |V| = n >= 4. Every deterministic non-clairvoyant online algorithm for paging with deadlines has competitive ratio at least 2. Since FIFO has ratio at most k + 1 = 2 [1],
the value is exactly 2.

*Lazy algorithms.* Let ALG' execute the moves of ALG later: ALG' moves only when a request expires that it has not served; then it executes the next moves of ALG up to the visit that serves this request, and stops
there. It serves every request in time: if ALG serves a request r during visit j of its page sequence, then ALG' cannot leave visit j before ALG does, because ALG' only repeats moves that ALG has made and is never ahead of ALG. So ALG' is still at visit j when r arrives or later, or it has not
reached visit j yet and goes there at the deadline of r at the latest. ALG' is non-clairvoyant (a deadline is announced when it expires, also if ALG' has served the request) and costs at most as much as ALG. So we may assume: when a request for page u expires, ALG visits a set T of other pages (not its
present page) and then u, stays at u, and pays at least |T| + 1 (it may visit a page twice). Between such steps it does not move.

*The input.* Step i = 1, 2, ... takes place at time i + 1/2. A = A_i is the page of ALG before step i, the other n - 1 pages are the holes. At the integer time i every hole without an open request gets a request
(open = not yet served by ALG). At step i the adversary chooses a hole u, and the open request for u expires. The requests that ALG serves early (for the pages of T) get one common, very late deadline at the end of the input;
ALG does not learn this, because it is non-clairvoyant. After N steps the input ends.
An offline schedule therefore has to be at u at some time between the release of the open request for u and the expiry, for every step; all other requests are served by one tour through all pages at the end, for at most n.

*States of an offline schedule.* C = set of the holes at which the schedule has been since their open request was released. The schedule is of kind **h** before step i if it is at A_i and stays there
up to time i + 1; otherwise it is of kind **n**, and it is free to move between time i and time i + 1/2. Moves in step i, where u expires:
 (add) kind n: visit a hole p not in C. Cost 1, p joins C.
 (hold) kind n, u not in C: go to u before the expiry and stay there up to time i + 2. Cost 1, the new kind is h.
 (skip) kind n, u not in C: go to u before the expiry. Cost 1, the new kind is n.
 (use) kind h, u in C: stay at A_i up to time i + 1. At this time a request for A_i is released, so A_i joins C. Cost 0, u leaves C, the new kind is n.
In (hold) and (skip) A_i becomes a hole that is not in C. In every case the pages of T leave C, because they get new requests at time i + 1.
Let   e = ALG - 2 (offline cost) + 2 |C| + (2 for kind h, 1 for kind n).   Then e changes as follows:
 - (add): 0. (hold): +1 - 2 + 1 = 0. (skip): +1 - 2 = -1. (use): +1 - 2 + 2 - 1 = 0.
 - every page of T that is in C: +1 - 2 = -1; every page of T that is not in C: +1.

We write (n; C) >= s for "there is an offline schedule of kind n with this set C and e >= s", the same for h. Six situations:

| situation | meaning (all named pages are different holes) |
|---|---|
| F | (n; empty) >= 0 |
| H(c) | (h; c) >= 0 and (n; empty) >= -1 |
| N(p, z) | (n; p) >= 0 and (h; z) >= -1 |
| Q(p, a) | (h; p) >= 0 and (n; a) >= -1 |
| M(p) | (n; p) >= 1 |
| K(p) | (h; p) >= 1 |

**Lemma 4.** In each situation the adversary has a choice of u such that after the step, for every T, again one of the six situations holds.
*Proof.* A is the page of ALG before the step, a hole after it. t = |T|.
F: u arbitrary. If there is a hole c not in T + u: add c and hold gives (h; c) >= t; skip gives (n; empty) >= t - 1. So H(c). Otherwise t = n - 2 >= 2, and skip gives (n; empty) >= t - 1 >= 1: F.
H(c): u = c. Use gives (n; A) >= t. If there is a hole d not in T + u: (n; empty) >= -1 with add d and hold gives (h; d) >= t - 1. So N(A, d). Otherwise t = n - 2 >= 2: M(A).
N(p, z): u = z.
 - p not in T: (n; p) with hold gives (h; p) >= t; (h; z) with use gives (n; A) >= t - 1. So Q(p, A).
 - p in T: (h; z) with use gives (n; A) >= -1 + t. If there is a hole w not in T + u: (n; p) with add w and hold gives (h; w) >= -1 + (t - 1) = t - 2. So N(A, w), because t >= 1. Otherwise t = n - 2 >= 2: M(A).
Q(p, a): u = p. (h; p) with use gives (n; A) >= t.
 - a not in T: (n; a) with hold gives (h; a) >= t - 1. So N(A, a).
 - a in T: t >= 1, so M(A).
M(p): u = v, any hole different from p.
 - p not in T: hold gives (h; p) >= 1 + t. So K(p).
 - p in T: skip gives (n; empty) >= 1 - 1 - 1 + (t - 1) = t - 2. If there is a hole w not in T + u: add w and hold gives (h; w) >= 1 - 1 + (t - 1) = t - 1. So H(w), because t >= 1. Otherwise t = n - 2 >= 2: F.
K(p): u = p. Use gives (n; A) >= 1 + t. So M(A). QED

*End of the proof.* At the start ALG and the offline schedule are at the same page, so (n; empty) has e = 1: situation F. By Lemma 4 the adversary can go on for N steps, and after them there is a schedule with e >= 0 and |C| <= 1. Its
cost is at most (ALG + 2 + 2)/2. With the tour at the end OPT <= ALG/2 + n + 2. ALG >= N is as large as we like, so no ratio below 2 is possible. QED

Four pages are needed: for three pages the ratio is 5/3 (Theorem 3), for two pages it is 1 [1]. So for k = 1 the values for non-clairvoyant algorithms are complete: 1, 5/3, 2, 2, 2, ... for n = 2, 3, 4, 5, 6, ...

*Remark (paging with delay).* For k = 1 a threshold rule in the sense of [1] has only one page to evict, so it is delta-FIFO for some delta, and Theorem 6.1 of [1] gives ratio at least 2k + 2 = 4 for every delta, already on
three pages; Theorem 1.2 of [1] gives exactly 4 for delta = 1. So Theorem 2 says nothing new about threshold rules with delay. With deadlines an algorithm may serve pages early (the sets T). On three pages this lowers the ratio from 2 to 5/3; on four or more pages, without knowledge of the deadlines, it does not help.

## 7. One cache slot and three pages: the ratio is 5/3
**Theorem 3 (PROVED).** Let k = 1 and |V| = 3. The deterministic competitive ratio is exactly 5/3, for clairvoyant and for non-clairvoyant algorithms.

*Upper bound.* The algorithm is at page x; the other pages are its holes. As in Section 2 it acts only when a request expires, and for a hole p the window of p starts at the last online eviction of p. We write c(z | A) for a
lower bound on the cost of an offline schedule that is at page z now and was at every page of A during the current window of that page. There are four states, with a potential V. In "beta" and "gamma" o is
the older hole and e the hole evicted last; in "delta" the holes are called f and g; alpha is symmetric in its holes p, q.

| state | V | c(x), c(x\|p), c(x\|q), c(x\|pq) | c(p\|p), c(p\|pq) | c(q\|q), c(q\|pq) |
|---|---|---|---|---|
| alpha (p, q) | 0 | 0, 2, 2, 3 | 1, 2 | 1, 2 |
| beta (p = o, q = e) | 2 | 0, 1, 2, 3 | 1, 2 | 1, 2 |
| gamma (p = o, q = e) | 4 | 0, 1, 1, 2 | 1, 1 | 0, 2 |
| delta (p = f, q = g) | 3 | 0, 1, 2, 2 | 0, 2 | 1, 1 |

An offline move to a page r costs 1 and adds r to A (if r is a hole); in every row no such move leads to a number that is larger by more than 1, so the bounds stay valid. When p expires, only the schedules with p in A
survive. Then the algorithm moves, and the windows of the pages that it leaves start again. B counts the units that are taken out of c.
 - alpha, p expires: go to p. B + 1. New state beta with o = q, e = x. Potential: 3 - 5 + 2 = 0.
 - beta, o expires: go to o. B + 1. New state gamma with old hole e, new hole x. 3 - 5 + 4 = 2.
 - beta, e expires: go to e. B + 1. New state beta with old hole o, new hole x. 3 - 5 + 2 = 0 <= 2.
 - gamma, o expires: go to e, then to o. B + 1. New state delta with f = x, g = e. 6 - 5 + 3 = 4.
 - gamma, e expires: go to e. B + 0. New state alpha. 3 + 0 = 3 <= 4.
 - delta, f expires: go to f. B + 0. New state alpha. 3 + 0 = 3.
 - delta, g expires: go to f, then to g. B + 1. New state alpha. 6 - 5 + 0 = 1 <= 3.
In every line 3 (online cost) - 5 (increase of B) + V(new) <= V(old). The start is alpha with V = 0, and V >= 0, so 3 ALG <= 5 B <= 5 OPT.
The new rows follow from the old ones. Example gamma, o expires: the survivors are x with o visited (1; with e also visited 2), o (1; also with e visited 1), e (2). After the visit to e and the move to o all windows of e
and x start again: at o: 0, at x: 0, at e: 1; then x visited and at o: 1, e visited and at o: 2, both: 2, e visited and at x: 2, x visited and at e: 1. This is delta with f = x, g = e. The other six are checked in the same way.
(`sim/check3.py` tests all lines in exact integers, also those of the lower bound; all checks passed.)

*Lower bound.* The online algorithm may be taken as lazy: it moves only when a request expires, visits some other pages on the way and ends at the expired page (later moves can wait until the next expiry).
At the start both servers are at x, which is exactly the row I. Both holes always have an open request. y is the hole that expires first, z the other one. Now c(p; S) is an upper bound for the cost of an offline schedule that is at p, has met all deadlines so far and has served
the open requests in S. The five states, with a potential Z:

| state | Z | c( . ; none) at x, y, z | c( . ; y) | c( . ; z) | c( . ; yz) |
|---|---|---|---|---|---|
| I | 6 | 0 1 1 | 2 1 2 | 2 2 1 | 3 2 2 |
| II | 4 | 0 1 1 | 1 1 2 | 2 2 1 | 3 2 2 |
| III | 2 | 1 1 0 | 1 1 2 | 1 1 0 | 2 1 2 |
| IV | 0 | 0 1 0 | 0 1 1 | 1 1 0 | 2 1 1 |
| V | 3 | 1 0 1 | 1 0 1 | 2 2 1 | 2 2 1 |

When y expires, the online algorithm goes to y directly (cost 1) or through z (cost 2). Directly: x gets a new request that expires after the open request of z. Through z: x and z get new requests that expire before the old
request of z does, so a schedule that serves the new request of z also serves the old one; the new request of x expires first. Deadlines in these gaps can be fixed at the arrival, so the online algorithm may be
clairvoyant. D = increase of the smallest offline number in the step:

| state | directly to y | through z to y |
|---|---|---|
| I | D = 1, new II: 3 - 5 = 4 - 6 | D = 1, new I: 6 - 5 >= 6 - 6 |
| II | D = 1, new III: 3 - 5 = 2 - 4 | D = 1, new V: 6 - 5 >= 3 - 4 |
| III | D = 1, new IV: 3 - 5 = 0 - 2 | D = 1, new V: 6 - 5 = 3 - 2 |
| IV | D = 0, new III: 3 >= 2 - 0 | D = 0, new V: 6 >= 3 - 0 |
| V | D = 0, new I: 3 = 6 - 3 | D = 0, new I: 6 >= 6 - 3 |

In all cases 3 (online cost) - 5 D >= Z(new) - Z(old), so 3 ALG >= 5 OPT - const (at the end of the input the two open requests cost the offline schedule at most 2 more), and ALG is as large as we like. Example II, directly: the schedules that served y have cost 1, 1, 2 at x, y, z, and 3, 2, 2 if z was
served too. After D = 1 is taken out: at the new online page y: 0, at z: 1, at x: 0, and with z served 1, 1, 2 at y, z, x; with the new request of x served 0 at x and 1 at y and z; with both served 1 at z and 2 at x and y.
This is at most the row III. The ten new rows, after D is taken out; the names of the pages are the same in all direct steps and in all steps through z:

| step | new x, y, z | none | y | z | yz | row |
|---|---|---|---|---|---|---|
| I, directly | y, z, x | 0 1 1 | 1 1 2 | 2 2 1 | 3 2 2 | = II |
| I, through z | y, x, z | 0 1 1 | 2 1 2 | 2 2 1 | 3 2 2 | = I |
| II, directly | y, z, x | 0 1 0 | 1 1 2 | 1 1 0 | 2 1 2 | <= III |
| II, through z | y, x, z | 0 0 1 | 1 0 1 | 2 2 1 | 2 2 1 | <= V |
| III, directly | y, z, x | 0 1 0 | 0 1 1 | 1 1 0 | 2 1 1 | = IV |
| III, through z | y, x, z | 0 0 1 | 1 0 1 | 2 2 1 | 2 2 1 | <= V |
| IV, directly | y, z, x | 1 1 0 | 1 1 2 | 1 1 0 | 2 1 2 | = III |
| IV, through z | y, x, z | 1 0 1 | 1 0 1 | 2 2 1 | 2 2 1 | = V |
| V, directly | y, z, x | 0 1 1 | 2 1 2 | 2 2 1 | 3 2 2 | = I |
| V, through z | y, x, z | 0 1 1 | 2 1 2 | 2 2 1 | 3 2 2 | = I |

"<=" means that no number is larger than in the row of the table; this is enough, since the numbers are upper bounds. A longer way of the online algorithm costs more and leads to the same state as the way through z if it visits z, and as the direct way if it does not. QED

## 8. Numerical values (computer-assisted)
The values in this table that are not marked with a theorem were computed only by our own solver, with exact integers on finite games. There is no proof by hand and no independent computation of them.
| k | pages | clairvoyant algorithms | non-clairvoyant algorithms |
|---|---|---|---|
| 1 | 3 | 5/3 (Theorem 3) | 5/3 (Theorem 3) |
| 1 | 4 | in [13/7, 15/8] | 2 (Theorem 2) |
| 2, 3, 4 | k + 2 | k + 1/2 (Theorem 1) | k + 1/2 (Theorem 1) |
| 2 | 5 | in [5/2, 11/4]; 5/2 is the bound of [1] | in [5/2, 11/4]; 5/2 is the bound of [1] |

So for k = 1 and 4 pages it helps to know the deadlines, and for k = 2 and 5 pages FIFO (ratio 3, remark in Section 1) is not optimal.
Both ends of the interval [13/7, 15/8] and the bound 11/4 were computed a second time with the same solver.
The values in the rows of the theorems were also computed in this way for the listed k and agree with the theorems.
Program: sim/game_solver.cpp (compile with g++).

**Checks of the proofs.** The proofs do not depend on them; no violation was found.
- sim/table.py (with sim/alg.py): all types of Sections 3 to 5 up to renaming, all offline states, every choice that the text allows: side conditions, Lemma 3, (*) and (**) for k = 2 to 7.
- sim/game.py: the algorithm of Theorem 1 against every sequence of expiries, with the exact offline cost: k = 2, 3, 4 with every allowed choice, k = 5, 6, 7 with one fixed choice. The largest ratio of a cycle is exactly k + 1/2.
- sim/events.py: 121,291 inputs with real arrival times and deadlines for k = 2, 3, 5, 7 against an exact offline optimum: 2 ALG - (2k+1) OPT was never positive.
- sim/check2.py: every case of Lemma 4 for 4, 5, 6 and 7 pages (88, 296, 896 and 2528 cases).
- sim/k1.py: the adversary of Theorem 2 for 4 pages with every set T, and both parts of Theorem 3. sim/check3.py: both tables of Section 7, line by line.

## References
[1] arXiv 2610.18767v1 (October 2026), Two Holes Make a Difference: Deterministic Paging with Delay and Deadlines. Used: Theorem 1.3 (lower bound k + 1/2), Theorem 4.3 (FIFO); Theorems 1.2 and 6.1 only in the remark at the end of Section 6.
