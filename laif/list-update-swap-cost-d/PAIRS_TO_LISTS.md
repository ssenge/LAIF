# From one pair of items to the whole list

Every item remembers one or more places in the list and one mark. For a single pair of items there is a randomized rule whose probabilities depend only on the mark of the requested item. Its expected cost for the pair, plus the change of a potential, is at most R times the growth of the pair's optimum. Since the probabilities are the same for all pairs with the requested item, the best single action does at least as well for the whole list, and the algorithm becomes deterministic. P^d denotes the model in which every exchange of neighbours costs d.

## Setting
A list of n items, fixed. Serving a request to z costs the position of z (full cost) or the number of items ahead of z
(partial cost). After the access the algorithm may exchange adjacent items; every exchange costs the integer d >= 1.
There are no free exchanges, no insertions, no deletions. Online and offline start with the same list.

Certificate (cert_<d>.json, compressed with gzip for d >= 5): K, a set of M marks, for every mark m a probability row c_m over actions (src, m') with
src in {-1,..,K}^(K+1), a rational R, and a rational function Phi on pair states. `sim/check_cert.py` verifies exactly that
each row is a probability distribution and that for every pair state s reachable from s0 by actions of positive
probability and every request z in {0,1}:

    (*)  sum_{(src,m')} c_{m(z)}(src,m') [ cost(s,z,src) + Phi(T s) - Phi(s) ] <= R * inc(s,z).

Here m(z) is the mark of z in s, T s the next state and inc(s,z) the increase of the pair's offline optimum.

## 0. The algorithm
The online algorithm keeps a token list: the tokens (x,0..K) of all items x. Token (x,0) is the item x; the others are
markers with no cost and no existence in the real list. The real list is the order of the tokens (x,0). Initially the
items are in the given order x_1..x_n, the K+1 tokens of each item are adjacent, and all marks are 0.
An action (src,m') for z replaces every token (z,t), in its place, by the tokens (z,i) with src[i] = t, puts the tokens
with src[i] = -1 at the very front, and sets the mark of z to m'. Every token (z,i) gets exactly one place. The relative
order of tokens of one item that end up at the same place is irrelevant (Lemma 1).
For every pair {x,y}, with x initially ahead of y (x is label 0, y label 1), the algorithm also keeps
e_xy = w(y first) - w(x first), where w is the offline work function of the two-item list; initially e_xy = d.
The pair state s_xy consists of the projection of the token list to x and y, e_xy, and the two marks.

On a request to z: access z; update e_zy for all y; choose, among the actions with c_{m(z)} > 0, one that minimises

    sum_{y != z} [ cost(s_zy, z, src) + Phi(T s_zy) ]

(ties by a fixed order); apply it. The choice depends on past and present requests only and uses no randomness.

## 1. Projection
**Lemma 1.** In a token list, permuting tokens of one item that are adjacent in the projection to {x,y} changes neither
the order of items, nor any cost, nor any later projection up to the same permutations.
Proof. Costs depend only on which of (x,0), (y,0) is first; a permutation inside a run of one item's tokens does not move
one of them across a token of the other. An action replaces each token of z, in place, by a set of z tokens or removes it,
and adds tokens at the front; so runs that agree as sets before the action agree as sets after it. ∎

So a pair state is well defined with each run sorted, which is what the checker does.

**Lemma 2.** Applying an action for z in {x,y} to the whole token list and projecting to {x,y} gives the same result as
projecting and then applying the action. Applying an action for z outside {x,y} leaves the projection, the two marks and
e_xy unchanged.
Proof. The action only removes and inserts tokens of z, at places of z's own old tokens or at the very front. The front of
the whole list is the front of every projection. No other tokens change their relative order. ∎

Consequently the action for z is one and the same for all pairs that contain z (it is read from z's mark alone), and every
pair state evolves exactly as in the two-item system of the checker. It starts in s0 = (x tokens, y tokens; e = d; marks
0,0). Since only actions of positive probability are used, it stays in the set of states on which (*) was checked.

## 2. Legality of the moves
The token list changes only in tokens of z, so in the real list only z moves: to an earlier place, to the front, to a later
place (where a marker of z is), or not at all. Moving z past k items takes k adjacent exchanges and costs d*k, made
after the access, which P^d allows (equivalently: just before the next access). No free exchange is used, forwards moves
are paid too. These k exchanges change the order of exactly the k pairs {z,y} passed, so the real cost is the sum over y
of d*[order of {z,y} changed], as charged in cost().

## 3. Decomposition of costs
For any strategy, online or offline: the partial access cost of z is sum_y [y ahead of z], and each adjacent exchange
changes the order of exactly one pair. Hence partial cost = sum over pairs {x,y} of (accesses to one of x,y with the
other ahead) + d*(exchanges of x and y). In particular the algorithm's partial cost on request t is
sum_{y != z} cost(s_zy, z, src).

**Offline.** The summand of pair {x,y} for an optimal offline strategy on the whole list is the cost of a feasible offline
strategy for the two-item list {x,y} on the subsequence of requests to x and y, from the same initial order. So
OPT(sigma) >= sum_{x<y} OPT_xy(sigma).

**The pair optimum.** Exchanges may be placed after accesses (the ones before the first access are in the initial work
function (0,d)). With f in {0,1} the item in front and z the requested one: v(f) = w(f) + [z != f], w'(f) = min(v(f),
v(1-f) + d). With e = w(1) - w(0) and rel = e for z = 0, -e for z = 1 (so rel = w(other) - w(z first), in [-d,d] and an
integer): min w' - min w = [rel < 0], and the new value of rel is min(rel+1, d). This is wf() in the checker (also tested
there against brute force and against this recursion). Hence inc is the increase of min w, and since min w = 0 at the
start, the sum of inc over the run of pair {x,y} equals OPT_xy(sigma). The integrality of d is used here: a real d would
need other increments and a different state set.

## 4. Derandomization and telescoping
Fix a request to z. Add (*) over all y != z. All these inequalities use the same row c_{m(z)}, since m(z) belongs to z:

    sum_a c_{m(z)}(a) * sum_y [ cost_a(s_zy) + Phi(T_a s_zy) - Phi(s_zy) ] <= R * sum_y inc(s_zy,z).

A weighted average is at least the minimum, so the action chosen in Section 0 satisfies

    sum_y [ cost(s_zy) + Phi(s'_zy) - Phi(s_zy) ] <= R * sum_y inc(s_zy,z).

(Phi of the old states is the same for all actions.) Put Psi = sum_{x<y} Phi(s_xy). Pairs without z keep their state
(Lemma 2), cost nothing in the decomposition and have inc = 0. So for every request:
(partial cost) + Delta Psi <= R * (sum of inc). Summing over sigma,

    ALG_partial(sigma) <= R * sum_{x<y} OPT_xy(sigma) + Psi_start - Psi_end <= R * OPT_partial(sigma) + B_n,

    B_n = n(n-1)/2 * (Phi(s0) - min Phi).

Phi takes finitely many values, so B_n depends on n, d and the certificate only, not on sigma. It grows with n^2: the
algorithm is R-competitive, with an additive constant for each fixed list length.

## 5. Partial to full cost
ALG_full = ALG_partial + |sigma| and OPT_full = OPT_partial + |sigma| (the same offline strategies are optimal). Since
R >= 1, ALG_full <= R*OPT_partial + |sigma| + B_n <= R*OPT_full + B_n.

## Conclusion
If check_cert.py accepts cert_<d>.json then for every n there is a constant B_n such that the deterministic online
algorithm of Section 0 has cost at most R*OPT + B_n on every request sequence on a list of n items in P^d. ∎
