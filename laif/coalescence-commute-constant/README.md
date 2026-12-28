# Coalescing random walks: the mean coalescence time is less than 0.7626 times the maximal commute time

*26 December 2026*

**Question.** Start a walk from every state of a finite irreducible reversible continuous-time Markov chain with n ≥ 2 states. The walks move independently, and walks that meet move together from then on. Let C be the time until one walk is left. It has the law of the consensus time of the voter model started with all opinions different. Let t_com be the largest commute time, that is, the maximum over x, y of the mean time from x to y plus the mean time from y to x. In [1] it was proved that EC ≤ (1 - (2/3) Σ π_x³)·t_com < t_com, where π is the stationary law, and it was asked whether EC ≤ ½(1 - 1/n)·t_com always holds, or at least EC ≤ ½·t_com. The complete graph shows that no constant below ½ is possible.

## 1. Results

**Theorem 1.** For every finite irreducible reversible chain

EC < c\*·t_com, where 1/c\* = ∫₀^∞ e^(-v/2) (1+v)^(-1/2) dv = √(2πe)·erfc(1/√2), so c\* = 0.762567...

The same bound holds for the mean consensus time of the voter model from arbitrary initial opinions.

| Best constant K in EC ≤ K·t_com for all reversible chains | before [1] | here |
|---|---|---|
| upper bound | 1 | 0.7626 |
| lower bound | ½ | |

The bound of [1] with the sum Σ π_x³ is the smaller one when this sum exceeds 0.3562, that is, when a few states carry most of the stationary mass.

Since t_com is at most twice the largest mean hitting time t_hit, this gives EC < 1.5252·t_hit. That EC is at most a universal constant times t_hit was proved in [2]; the constant 2 is from [1].

**Voter models on graphs.** Every bound in [1] that uses t_com improves by the factor c\*. For connected simple graphs with N vertices and all types different at the start, the mean number of steps to consensus is at most (0.11298 + o(1))·N⁴ under death-birth updating (before: 4/27 + o(1)) and at most (0.19065 + o(1))·N⁴ under birth-death updating (before: 1/4 + o(1)). These are the bounds t_com ≤ (4/27 + o(1))·N³ and t_com ≤ (1/4 + o(1))·N³ of [1], multiplied by c\*·N.

**Theorem 2.** For each n ≥ 3 the conjectured sharp inequality EC ≤ ½(1 - 1/n)·t_com holds for all chains close to the complete graph with uniform stationary law, with equality only there.

**Theorem 3.** For birth-death chains with states 1, ..., n and any rates, EC ≤ E₁H_n·E_nH₁/t_com ≤ ¼·t_com.

**Theorem 4.** If every walk jumps at the same rate to a state chosen with a fixed law, independently of its present state, then EC ≤ ½(1 - 1/n)·t_com. The bound holds phase by phase: the mean time with exactly k walks is at most t_com/(2k(k-1)).

**Theorem 7.** If the stationary law is uniform and the conductances are products, c(x,y) = λ a_x a_y for x ≠ y with λ > 0 and any a_x > 0, then EC ≤ ½(1 - 1/n)·t_com, for n ≥ 3 with equality only if all a_x are equal. The same bound holds for star graphs with any conductances and uniform stationary law.

Theorems 3, 4 and 7 and bounds for single phases (Propositions 5, 6 and 8) are proved in [`SPECIAL_CHAINS.md`](SPECIAL_CHAINS.md).

**A stronger inequality that fails.** Let r be the largest value of ½ Σ μ_x μ_y R(x,y) over probability vectors μ, with R(x,y) the commute time of x and y. Then r ≤ ½(1 - 1/n)·t_com, so EC ≤ r would imply the sharp inequality. But for the stationary law (0.43, 0.43, 0.14) and conductances c₁₂ = 0.22, c₁₃ = c₂₃ = 1 one has EC/r = 1.0006 (exact rational computation).

**The idea.** Place the states in a Euclidean space so that the squared distance of two states is their commute time. The smallest ball around these points has squared radius at most ½(1 - 1/n)·t_com. The proof in [1] follows the set of states that hold one opinion with a potential made of an electrical energy and an entropy. Here the energy is measured from the centre of the ball and passed through a concave function, which charges for sets whose mean position is far from the centre. The best such function solves a linear differential equation, and c\* comes from its solution.

## 2. Setting

The chain has generator Q on the set V with |V| = n ≥ 2 and stationary law pi. Conductances are c(x,y) = pi_x Q(x,y) = c(y,x), and
Lf(x) = Σ_y c(x,y)(f(x) - f(y)). For functions rho, sigma with sum 0 let E(rho, sigma) = Σ rho_x f_x, where Lf = sigma, and E(rho) = E(rho, rho). This is a positive definite bilinear form. By the commute time identity

R(x,y) = E(delta_x - delta_y) = E_x H_y + E_y H_x, and T = t_com = max R.

```text
For 0 <= x <= 1 let
    c* = 1 / int_0^inf e^{-v/2} (1+v)^{-1/2} dv,    h^(x) = c* int_0^inf e^{-v/2} (1+xv)^{-1/2} dv.
```

## 3. Proof of Theorem 1

**The smallest ball.**

```text
For a probability vector mu put V(mu) = (1/2) sum mu_x mu_y R(x,y). Let mu maximize V, r = V(mu), S = supp mu.
The first-order conditions are: (R mu)(x) <= 2r for all x, with equality on S.
Put xi_x = delta_x - mu and <x,y> = E(xi_x, xi_y). Expanding E(rho) = -(1/2) sum rho rho R for sum rho = 0 gives

    |xi_x|^2 = (R mu)(x) - r <= r, equality on S;   <x,y> = (|xi_x|^2 + |xi_y|^2 - R(x,y))/2.

Also 0 < r <= (T/2)(1 - sum mu_x^2) <= (T/2)(1-1/n) < T/2, since R(x,x) = 0 and R <= T.

Lemma 1. <x,y> >= r - T/2 for all x, y in V.
Proof. Fix u and let g(x) = <x,u>. The function x -> E(delta_x - mu, delta_u - mu) satisfies Lg = delta_u - mu.
So Lg >= 0 off S. If g attains its minimum at a point x off S, then Lg(x) <= 0, hence Lg(x) = 0 and all neighbours of x are
minimizers too. By irreducibility the minimum over V is attained on S. Applying this in both arguments, the minimum of
<x,y> over V x V is attained at some z, z' in S. There <z,z'> = r - R(z,z')/2 >= r - T/2. QED
```

**The profile.**

```text
For 0 <= s <= 1/2 let h(s) = h^(1-2s) and F(y) = -T J((r-y)/T), J(s) = (1/2) int_0^s h. From the integral:
- h is smooth and h' > 0 on [0,1/2], h(0) = 1, h(1/2) = 2c*. So 1 <= h <= 2c*.
- (1-s) h - (1/2)(1-2s)^2 h' = c*.  (*)
  Proof of (*): in x = 1-2s it reads (1+x)h^/2 + x^2 dh^/dx = c*. With z = 1/x + v we have
  h^ = c* x^{-1/2} e^{1/(2x)} int_{1/x}^inf e^{-z/2} z^{-1/2} dz for x > 0; differentiate. At x = 0, h^ = 2c*.

Lemma 2. For s in [0,1/2] and w <= 1: h(s)(w-s) - (1/2) h'(s)(w-2s)^2 <= c*. For s < 1/2 and w < 1 the inequality is strict.
Proof. The derivative in w is h - h'(w-2s) >= h - h'(1-2s), and by (*), for s < 1/2, the right side is (2c*-h)/(1-2s) > 0.
At w = 1 the value is c* by (*). For s = 1/2 the left side is at most 2c*(w-1/2) <= c*. QED
```

**The potential.** Let A_t be the set of states that hold a given opinion at time t in the voter model, where the state x replaces its opinion by that of y at rate Q(x,y). Let G be the generator of A_t.

```text
For A != V let q = 1 - pi(A), let nu be pi conditioned on V \ A, m_A = sum_x nu_x xi_x, f(m) = F(|m|^2), and

    Psi(A) = q ( f(m_A) - f(m_0) ) - c* T q ln q,    m_0 = sum_x pi_x xi_x,    Psi(V) = 0.

Then Psi(empty) = 0. All means m used below lie in the convex hull of the xi_x, so |m|^2 <= r and
s(m) := (r-|m|^2)/T lies in [0,1/2).

Lemma 3. For m in this hull and u in V, D^2 f(m)[xi_u - m, xi_u - m] <= c* T.
Proof. Let w = (2r - 2<m,xi_u>)/T. Lemma 1 averaged over m gives w <= 1. With v = xi_u - m and s = s(m),
|v|^2 = |xi_u|^2 - 2<m,xi_u> + |m|^2 <= T(w-s) and <m,v> = -T(w-2s)/2. Since F'(|m|^2) = h(s)/2 >= 0 and
F''(|m|^2) = -h'(s)/(2T),
D^2 f[v,v] = 2F'|v|^2 + 4F''<m,v>^2 <= T[ h(w-s) - (1/2)h'(w-2s)^2 ] <= c* T. QED

Proposition 4. G Psi(A) <= -mu(A) for every A != V, where G generates the set A_t of holders of one opinion.
Proof. Trivial for A empty. Otherwise move the mass of one state gradually, as in [1].
If u in A leaves, put t = q+d, 0 <= d <= pi_u, m_d = (q m_A + d xi_u)/t. Then phi(d) = t(f(m_d) - f(m_0)) - c*T t ln t runs
from Psi(A) to Psi(A \ u). Since dm_d/dd = (xi_u - m_d)/t, a direct computation gives
phi'' = (1/t)( D^2 f(m_d)[xi_u - m_d] - c*T ) <= 0 by Lemma 3.
If v outside A joins, put t = q-d and m_d = (q m_A - d xi_v)/t. This is again a mean of the xi_x under a probability vector on
V \ A, and the same formula gives phi'' <= 0. If V \ A = {v}, then d < q, m_d = xi_v, and phi -> 0 = Psi(V) as d -> q.
So both increments are at most mass times slope at d = 0. With h = h(s(m_A)) and grad f(m_A) = h m_A, the slopes are
h<m_A,xi_u> + k for u leaving and -h<m_A,xi_v> - k for v joining, with the same number k.
State u leaves at rate sum_{v not in A} c(u,v)/pi_u and v joins at rate sum_{u in A} c(u,v)/pi_v. Hence, with g(x) = <m_A,xi_x>,

    G Psi(A) <= h sum_{u in A, v not in A} c(u,v)(g(u)-g(v)) = h sum_{u in A} Lg(u).

Now g = sum_y nu_y E(xi_y, xi_.), so Lg = nu - mu, and nu(A) = 0. So G Psi(A) <= -h mu(A) <= -mu(A). QED
```

**Summation.**

```text
Start with all opinions different; A^x_t holds the opinion of x. Before consensus no block is V and sum_x mu(A^x_t) = 1.
After consensus every block is empty or V. So 1{t<C} = sum_x mu(A^x_t) 1{A^x_t != V}. By Dynkin's formula (finite chain, absorbed in
{empty, V}, where Psi = 0), EC <= sum_x Psi({x}).

Let phi_x(d) = (1-d)(f(m_d) - f(m_0)), m_d = (m_0 - d xi_x)/(1-d), 0 <= d <= p = pi_x. Then phi_x(0) = 0,
phi_x'(0) = <grad f(m_0), m_0 - xi_x>, phi_x'' <= c*T/(1-d), and

    phi_x(p) <= p phi_x'(0) + c*T int_0^p (p-d)/(1-d) dd = p phi_x'(0) + c*T( p + (1-p) ln(1-p) ).

So Psi({x}) <= pi_x phi_x'(0) + c* T pi_x. Since sum_x pi_x (m_0 - xi_x) = 0, summing gives EC <= c* T.
Strictness: for d in [0,p) the point m_d contains xi_x with weight at least (p-d)/(1-d) > 0, and |xi_x|^2 >= 0 > r - T/2, so w < 1 in Lemma 3;
also s(m_d) < 1/2. By Lemma 2, phi_x'' < c*T/(1-d) there, so the inequality is strict.

Arbitrary opinions with blocks B_1, ..., B_k (k >= 2): the same computation with the segment that removes the mean of xi over B_i from m_0.
Its second derivative is D^2 f(m_d)[b - m_d]/(1-d) with b a mean of the xi_x, and Lemma 3 holds for b, because |b|^2 <= r and Lemma 1 is
bilinear. QED
```

## 4. Proof of Theorem 2

```text
Theorem 2. For each n >= 3 there is a neighbourhood of (all conductances equal, pi uniform) in which EC <= (1/2)(1-1/n) t_com,
with equality only if all conductances are equal and pi is uniform.
Proof. Scale so that the mean conductance is 1; write c = 1 + a with sum a = 0, pi = 1/n + b with sum b = 0. EC is analytic and invariant under permutations.
Its derivative in a at (0,0) is a permutation-invariant linear form on {sum a = 0}, hence 0. So EC(a,b) <= EC(0,b) + K|a|(|a|+|b|).
Proposition 7.3 of [1] gives EC(0,b) <= (1/2)(1 - sum pi^2) T_0 = E_0 - (T_0/2)|b|^2, with T_0 = 2/n, E_0 = (1/2)(1-1/n)T_0.
R does not depend on pi. The map c -> R is a local diffeomorphism (R determines L), so its derivative R'(a) is nonzero for a != 0; its mean is an invariant linear form,
so 0. Hence max R'(a) >= k|a| with k > 0, and T >= T_0 + k|a| - K'|a|^2. So (1/2)(1-1/n)T - EC >= k_1|a| + k_2|b|^2 - K''|a|(|a|+|b|), which is
positive for small (a,b) != 0. QED
```

## 5. Files

- `sim/lib.py` computes EC, commute times and the smallest ball by linear algebra.
- `sim/check_potential.py` tests every step of the proof of Theorem 1 on random chains with 2 to 6 states, for all sets A.
- `sim/check_n3.py` computes the example with EC > r in exact fractions.
- `sim/check_special.py` compares Theorems 3, 4 and 7 and the bound for the first phase with exact values for chains with up to 5 states.

The scripts support the proofs; no proof depends on them.

## 6. Scope

The proofs are not formalized. For general reversible chains the inequality EC ≤ ½·t_com and the sharp form for n ≥ 4 are open; the sharp form for n ≤ 3, and for equal conductances between all states with any stationary law, is in [1], there even with Σ π_x² in place of 1/n.

## References

1. Z. Loevseth. The mean coalescence time of reversible random walks is less than the maximal commute time. Hexagon preprint 2612.06349, 2026.
2. R. I. Oliveira. On the coalescence time of reversible random walks. Transactions of the American Mathematical Society 364(4), 2109-2128, 2012. arXiv:1009.0664.
