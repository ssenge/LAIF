# The eps-biased walk reaches stationary probability c p^(1-eps) on every network

## Setting
Finite connected network with at least one edge: symmetric weights W(x,y) >= 0 (loops allowed, W(x,x) counted once), d(x) = sum_y W(x,y),
P = W/d, pi = d/sum d, p = pi(v). Write e for eps in (0,1), and s = 1-e. Admissible kernels: Q = sP + eK with K any
stochastic kernel supported on the edges. lam* = max over admissible Q of the stationary probability of v
(Q is irreducible, since Q >= sP). Randomized K gives nothing extra: by the Markov chain tree theorem the
stationary probability of v is a ratio of two functions that are affine in each row of K separately, so row by row
an extreme point (one neighbour) is at least as good. Unweighted graphs are the case W in {0,1}.

Put q = (1-e)^(1/e). Then 0 < q < 1/exp(1), because ln(1-e) < -e.

## Statements
**Theorem 1 (all networks).** lam* >= ((1-q)/2)^e p^(1-e). In particular lam* >= c p^(1-e) with the universal
constant c = (1-1/exp(1))/2 > 0.316. The bound is achieved by an explicit reversible strategy.
No universal constant above 1/2 is possible: on K2 lam* = p = 1/2, so c <= 2^(-e) there, and e may tend to 1.
(Numerically the minimum of ((1-q)/2)^e over e is 0.4966, and it is at least 0.863 * 2^(-e).)

**Corollary 2 (constant 2^(-e) for small p).** Let v have no loop and k = q/(1-q). Then
lam* >= 2^(-e) p^(1-e) / [ (2p)^s + k^e (1-2p)^s ]. So lam* >= 2^(-e) p^(1-e) whenever
(2p)^s + k^e (1-2p)^s <= 1. (Numerically this holds for all e once p <= 0.083.)

**Theorem 3 (trees, sharp).** If the network is a tree, possibly with loops, then lam* >= 2^(-e) p^(1-e) for all p
and e. Equality holds at K2, where lam* = p = 1/2.

## Proof of Theorem 1
**Step 1, a function that grows by at most 1/q.** Let g(x) = sum_{t>=0} q^t P^t(x,v) and u = min(g,1).
- 0 < u <= 1 by connectedness, and u(v) = 1 since g(v) >= 1.
- qPg = g - 1_v <= g. Hence Pu <= min(Pg, 1) <= min(g/q, 1/q) = u/q.
- By stationarity of pi, sum_x pi(x) g(x) = p sum_t q^t = p/(1-q). So sum pi u <= p/(1-q).

**Step 2, a scalar inequality.** For r > 0: (r^e - 1)_+ <= (e/s) q r.
For r > 1 maximize r^(-s) - r^(-1). The derivative vanishes at r^e = 1/s, r = 1/q, and the value there is
q(1/s - 1) = q e/s. For r <= 1 the left side is 0.

**Step 3, the strategy.** Let F(x,y) = max(u(x),u(y))^e. Apply Step 2 to r = u(y)/u(x), average over P(x,.) and use
Step 1:

  sum_y P(x,y) F(x,y) = u(x)^e (1 + sum_y P(x,y)(r^e-1)_+) <= u(x)^e (1 + (e/s) q (1/q)) = u(x)^e / s.   (1)

Let C(x,y) = pi(x)P(x,y)F(x,y), m(x) = sum_y C(x,y) and Q(x,y) = C(x,y)/m(x). Since pi(x)P(x,y) is symmetric, so is C.
Thus Q is a reversible chain with stationary measure m. It is admissible: by (1), m(x) <= pi(x)u(x)^e/s, hence

  Q(x,y) = pi(x)P(x,y)F(x,y)/m(x) >= pi(x)P(x,y)u(x)^e/m(x) >= s P(x,y),

so K = (Q - sP)/e is a stochastic kernel supported on the edges.

**Step 4, the mass.** m(v) = p, because u(v) = 1 = max u. Since pi(x)P(x,y) is a probability measure on ordered
pairs with both marginals pi, Jensen for the concave power e gives

  sum_x m(x) = E[max(u(x),u(y))^e] <= (E[u(x)+u(y)])^e <= (2p/(1-q))^e.

Therefore lam* >= m(v)/sum m >= p ((1-q)/(2p))^e = ((1-q)/2)^e p^(1-e). Finally q < 1/exp(1) and e < 1 give
((1-q)/2)^e >= (1-1/exp(1))/2. QED

## Proof of Corollary 2
With no loop at v the ordered pairs that contain v have measure 2p, and F = 1 on them. On the remaining pairs,
of measure 1-2p, E[max(u(x),u(y)); rest] <= 2 sum_{x != v} pi(x)u(x) <= 2(p/(1-q) - p) = 2pk, using g(v) >= 1.
Jensen (Hoelder) on the rest gives sum m <= 2p + (1-2p)^s (2pk)^e = (2p)^e [ (2p)^s + k^e (1-2p)^s ].
Divide m(v) = p by this. QED

## Proof of Theorem 3
Root the tree at v. For u != v scale the parent edge of u to weight 1. Let w_i be the weights of the edges to its
children, w = sum w_i, and l the loop weight. Let T(u) be the mean time from u to its parent, A = 1+T.
For the controller who always picks the parent (from v: any neighbour) write T', A'.

**Recursion.** One step gives T = 1 + w + l + sum w_i T_i, and (1+ew+el) T' = 1 + w + l + s sum w_i T_i'. Hence

  A/2 = 1 + l/2 + sum w_i A_i/2,   A'/2 = [1 + ew + (1+e)l/2 + s sum w_i A_i'/2] / (1+ew+el).

In particular A >= 2. **Claim: A'/2 <= (A/2)^s.** Induct from the leaves. Let a >= 1 be the w-mean of A_i/2. By
Jensen the w-mean of (A_i/2)^s is at most a^s. With x = l/2 the claim follows from

  1 + ew + (1+e)x + s w a^s <= (1+ew+2ex)(1+x+wa)^s   for w, x >= 0, a >= 1.   (2)

- *Monotone in a.* The a-derivative of right minus left is s w [ (1+ew+2ex)(1+x+wa)^(-e) - s a^(-e) ]. It is >= 0,
  since ((1+x+wa)/a)^e <= (1+x+w)^e <= 1+ex+ew (Bernoulli), and s <= 1. So a = 1 suffices.
- *a = 1.* Put z = x+w. Bernoulli gives (1+z)^s = (1+z)/(1+z)^e >= (1+z)/(1+ez). So it is enough that
  (1+ez+ex)(1+z) >= (1+z+ex)(1+ez). The difference is ex(1+z) - ex(1+ez) = s e x z >= 0.

**Root.** Let W_0 = d(v), with child weights w_i and loop weight l_0. The return times satisfy
1/p = (l_0 + sum w_i A_i)/W_0, and since a controller at v can do at least as well as one step of P,
1/lam* <= (l_0 + sum w_i A_i')/W_0. Use A_i' <= 2^e A_i^s and, for the loop, 1 <= 2^e * 1^s. Jensen gives
1/lam* <= 2^e (1/p)^s. QED

## Limits
- Not shown: the constant 2^(-e) for networks with cycles and p above the range of Corollary 2. There Theorem 1 gives 2^(-e) up to the factor (1-q)^e, numerically at least 0.863.
- The values 0.4966, 0.863 and 0.083 come from a grid in floating point. The constant 0.316 is proved.

## Checks
sim/check.py (one core, seconds) asserts on 6000 random networks every line of Steps 1, 3 and 4, admissibility and
stationarity of Q, the bounds of Theorem 1 and Corollary 2, and that Q does not beat the exact optimum from sim/brw.py.
It also asserts Step 2 and (2) on grids, and the tree recursion (rational arithmetic) against linear algebra.
