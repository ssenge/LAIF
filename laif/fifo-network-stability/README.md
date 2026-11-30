# Global stability of first-in first-out traffic networks on acyclic graphs

Posted 2026-11-30.

## Result

| Network class | Previous best result | Our result | Status |
|---|---|---|---|
| Acyclic networks, FIFO junctions, strictly feasible constant demand | The free-flow equilibrium attracts every trajectory on polytrees [1]; with a directed cycle it need not [2] | Not on every acyclic network: on an 8-link network with two crossed diverges a compact set of states that no trajectory leaves stays at distance at least 3.69 from the free-flow equilibrium (Theorem 3). Every trajectory converges on every network with a Lyapunov certificate found by linear programming, which includes every polytree and networks with parallel paths, also when the splits converge over time (Theorem 2) | Theorem 3: Claim, computer-assisted with interval arithmetic. Theorem 2: Claim, Lean for its pointwise inequality |

## Model

The link model of [1], a cell transmission model with one cell per link. A finite directed acyclic graph has
junctions and links; entry links bring traffic in. Link l holds x_l ∈ [0, x̄_l] vehicles, sends at most its
demand φ_l(x_l) (strictly increasing, Lipschitz, φ_l(0) = 0) and accepts at most its supply s_l(x_l) (strictly
decreasing, Lipschitz, s_l(x̄_l) = 0); its capacity is the value where the two cross. A junction v passes

  y_v = min( Σ_{k into v} φ_k(x_k), min_{l out of v} s_l(x_l)/β_l ),

shared among its in-links in proportion to their demand; out-link l receives β_l y_v, with fixed splits β_l > 0
that are the same for every in-link of the junction. A full out-link therefore blocks all traffic of its junction
(first in, first out). An entry link accepts min(d_l, s_l(x_l)) from its constant demand d_l. The equilibrium
flows are f^e_l = d_l on entries and f^e_l = β_l Σ_{k into tail(l)} f^e_k otherwise; the demand is strictly
feasible if f^e_l is below the capacity of every link, and then x^e_l = φ_l^{-1}(f^e_l) is the free-flow
equilibrium. Sustained oscillations are also known in diverge-merge networks whose demand equals the capacity of
the network [3]; here the demand stays strictly below every capacity.

## Theorems

**Lemma 3.** On every acyclic network with strictly feasible demand, x^e is the only equilibrium.

**Theorem 2 (Lyapunov certificate).** Assume f^e_l > 0 on every link. Give every junction v a non-decreasing
step function P_v of the demand ratio φ_k(x_k)/f^e_k of its in-links k, negative below 1 and positive above 1,
with a jump at the ratio h_k where the supply of k equals f^e_k. If at every junction v that is not a sink

- Σ_{l out of v} β_l P_{head(l)}(h_l −) < P_v(1+),
- Σ_{l out of v} β_l P_{head(l)}(0+) > P_v(1−),
- β_l P_{head(l)}(h_l +) + Σ_{l' out of v, l' ≠ l} β_{l'} P_{head(l')}(0+) > sup P_v for every l out of v,

then L(x) = Σ_k ∫_{x^e_k}^{x_k} P_{head(k)}(φ_k(s)/f^e_k) ds never increases along a trajectory, and every
trajectory converges to x^e. The same holds when the splits β_l(t) vary continuously over time, stay positive
and converge to splits that satisfy the conditions. On every polytree the conditions can be met, which gives an
explicit Lyapunov function for the setting of [1]. The conditions are strict linear inequalities in the levels of
the step functions: `sim/certE.py` solves them by linear programming and verifies each inequality in rational
arithmetic; on random acyclic networks it certifies 3 of 40.

**Theorem 3 (crossed diverges).** Two entries with demand 1 feed junctions u1 and u2. Junction u1 sends the share
0.1 to v1 and 0.9 to v2, junction u2 sends 0.1 to v2 and 0.9 to v1, and v1 and v2 each lead out of the network
by one link. With φ_l(x) = g_l (1 − e^{−v_l x}) and s_l(x) = w_l (x̄_l − x):

| links | g | v | w | x̄ | f^e | capacity |
|---|---|---|---|---|---|---|
| entries | 6 | 1 | 1 | 8 | 1 | 5.505 |
| u1 → v1, u2 → v2 | 1.13 · 0.1 · 1.15 | 3 | 0.1 | −ln(1 − 1/1.13)/3 + 1.15 | 0.1 | 0.115 |
| u1 → v2, u2 → v1 | 14 | 1 | 2 | 8 | 0.9 | 12.054 |
| exit links | 3 | 1 | 1 | −ln(1 − 1.05/3) + 1.05 | 1 | 1.05 |

The demand is strictly feasible, and there is a compact set of states that no trajectory leaves, on which one of
the two entries always holds more than 1 vehicle, at distance at least 3.69 from x^e in the maximum norm. So x^e
does not attract every trajectory, although it is locally stable and the network is acyclic.

Numerically, the trajectory from x^e with a full first entry settles on a periodic orbit of period 141.66, on
which 1.718 vehicles per unit time leave the network against a demand of 2: 14% of the demand is turned away for
ever. While the queue of one entry discharges, its large branch nearly fills the merge it shares with the small
branch of the other diverge. That small branch fills up and blocks the other diverge, whose entry queue grows
until the first queue is empty and the roles swap.

The proofs are in [PROOFS.md](PROOFS.md); the computer-assisted part of Theorem 3 is described in
[sim/CERT.md](sim/CERT.md).

## Consequence for distributed routing

In the price-based distance-vector routing of [routing](../routing/), the link prices depend on planned flows
only, so the splits converge whatever the traffic does. With spillback and first-in first-out junctions in the
model above, on every network whose limit splits satisfy the conditions of Theorem 2 the traffic therefore
converges to the planned flows from every initial state. On the network of Theorem 3 with limit splits 0.1 and
0.9, one initial queue keeps the traffic away from free flow for ever.

## Checks

- **Computer-assisted proof** (`sim/certify.py`, about 75 s on one core, prints PASS): a tube of time-dependent
  boxes with outward-rounded interval arithmetic carries a box on the section x_{e1} = 0.4 into its mirror image
  on x_{e2} = 0.4, using the mixed monotonicity of the model and the symmetry of the network. The interval code of
  the vector field is compared with the plain code of `sim/cex.py` along the way.
- **Scripts**: `sim/cex.py` integrates the network of Theorem 3 with a fourth-order Runge-Kutta method at two step
  sizes and with the Euler code of `sim/major.py`, and asserts the period, the distance to x^e, the outflow and the
  return of 12 perturbed starts to the same orbit. `sim/certE.py` builds the certificate of Theorem 2 and checks
  dL/dt ≤ 0 on sampled states.
- **Lean** (`lean/`, Lean v4.36.0-rc1, Mathlib d875a8de5222, only the standard axioms, output in `lean/axioms.txt`).
  `FifoNetwork/Lyapunov.lean`: the pointwise inequality of Theorem 2 at one state, for any finite network.
  - `pivot`: at a junction with throttling factor λ ≥ 1, prices at least P° on in-links whose demand ratio exceeds
    λ and at most P° on those below give Σ_k (p_k − P°) e_k ≥ 0, with e_k the outflow minus the equilibrium flow.
  - `junction_term_le`, `junction_term_nonpos`: the junction term q E − Σ_k p_k e_k is at most (q − P°) E.
  - `regroup`: Σ_l p_l F_l equals the sum of the entry terms and of the junction terms.
  - `lyap_nonpos`: non-positive entry and junction terms give Σ_l p_l F_l ≤ 0.
  - `pivot_satisfiable`, `lyap_nonpos_satisfiable`: the hypotheses hold on concrete instances with a non-zero
    excess and a non-zero vector field.
- **Not formalized:** the case analysis that bounds each junction term by the conditions, the limit-set argument,
  the polytree construction, the converging splits, Lemma 3, and Theorem 3 (computer-assisted).

## Files

- `PROOFS.md`: proofs of Lemma 3 and Theorem 2.
- `sim/certify.py`, `sim/CERT.md`: the computer-assisted proof of Theorem 3 (Python 3, mpmath).
- `sim/cex.py`, `sim/major.py`, `sim/certE.py`: the numerical checks (Python 3, numpy, scipy).
- `lean/`: Lean 4 project with Mathlib (`lake exe cache get`, then `lake build`); `FifoNetwork/Axioms.lean` prints
  the axioms of every theorem.

## References

1. S. Coogan, M. Arcak. Stability of traffic flow networks with a polytree topology. Automatica 66, 2016.
2. E. Lovisari, G. Como, A. Rantzer, K. Savla. Stability analysis and control synthesis for dynamical
   transportation networks. arXiv:1410.5956, 2014.
3. W.-L. Jin. Stability and bifurcation in network traffic flow: a Poincaré map approach. arXiv:1307.7671, 2013.

## Use of AI

Claude Opus 5.5 and Claude Fable 5.2 were used to develop the proofs, write the code and the Lean files, and draft this text.
