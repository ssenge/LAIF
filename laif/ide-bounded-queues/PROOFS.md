# Proofs

This page proves Theorems 1 and 2 of the [README](README.md). Model and notation follow [1] and [2] of the README
(Vickrey point queues, single sink).

## 1. Setting

Network: directed graph G = (V, E) with a sink t, edge e = vw with transit
time τ_e > 0 and capacity ν_e > 0, constant network inflow rates u_v ≥ 0 at the nodes v ≠ t,
lasting for ever, U := Σ_v u_v. A feasible flow has edge inflow rates f⁺_e and outflow rates f⁻_e
(cumulative F⁺_e, F⁻_e) with

- (2) flow conservation Σ_{e∈δ⁺(v)} f⁺_e(θ) − Σ_{e∈δ⁻(v)} f⁻_e(θ) = u_v for v ≠ t,
- (5) queues at capacity: f⁻_e(θ+τ_e) = ν_e if q_e(θ) > 0 and min{f⁺_e(θ), ν_e} otherwise,
  where q_e(θ) = F⁺_e(θ) − F⁻_e(θ+τ_e).

Current travel time c_e = τ_e + q_e/ν_e, labels ℓ_t = 0, ℓ_v = min_{e=vw} (c_e + ℓ_w); e = vw is
active if ℓ_v = c_e + ℓ_w. The flow is an IDE if f⁺_e(θ) > 0 only for active e. (Edges leaving t
are never active, so they carry no flow.) Nodes from which t cannot be reached have label ∞ and never receive
flow, so we delete them and assume that t is reachable from every node.

Volume in the network: V(θ) := Σ_e (F⁺_e(θ) − F⁻_e(θ)) = U·θ − (volume that has reached t).
It satisfies Σ_e q_e ≤ V ≤ Σ_e q_e + Σ_e ν_e τ_e, so "queues bounded" and "V bounded" are the
same statement.

Cut condition. For Z ⊆ V with t ∈ Z let δ⁻(Z) be the edges entering Z and U(V∖Z) the inflow
outside Z.

- weak: ν(δ⁻(Z)) ≥ U(V∖Z) for all such Z;
- strict: γ := min { ν(δ⁻(Z)) − U(V∖Z) : t ∈ Z, U(V∖Z) > 0 } > 0.

For a single source s with rate u and minimum s-t cut capacity κ: weak is u ≤ κ, strict is
u < κ, and γ = κ − u.

## 2. Results

**Theorem 1 (bounded queues below the min cut).** Let the network be an arbitrary single-sink
network (cycles allowed, several sources allowed) with constant inflow rates satisfying the
strict cut condition; for one source: u < κ. Then there is a constant B, depending only on the
network and the inflow rates, such that every IDE flow satisfies V(θ) ≤ B for all θ. In
particular all queue lengths of all IDE flows are bounded by B.

**Theorem 2 (the boundary case).** Under the weak cut condition (one source: u ≤ κ) every IDE
flow satisfies V(θ) = o(θ): queue lengths grow sublinearly and the long-run throughput at the
sink equals U.

The proof is non-constructive (a compactness argument); it gives no explicit B.

## 3. Fluid IDE (the scaling limit)

Let I be a compact interval. A *fluid IDE* on I is a family of Lipschitz functions
(A_e, D_e, q_e)_{e∈E} on I (arrivals into the queue, departures from the queue, queue) with

- (F1) q_e ≥ 0 and q_e(σ) − q_e(σ') = (A_e(σ) − A_e(σ')) − (D_e(σ) − D_e(σ'));
- (F2) A_e, D_e are non-decreasing, D_e' ≤ ν_e a.e., and D_e' = ν_e a.e. on {q_e > 0};
- (F3) Σ_{e∈δ⁺(v)} A_e' = Σ_{e∈δ⁻(v)} D_e' + u_v a.e. for v ≠ t, and A_e is constant for e ∈ δ⁺(t);
- (F4) with fluid labels λ_t = 0, λ_v(σ) := min over v-t paths P of Σ_{e∈P} q_e(σ)/ν_e:
  A_e is constant on every interval on which e = vw is fluid-inactive, i.e.
  λ_v < q_e/ν_e + λ_w.

This is the Vickrey model with all transit times zero and the IDE condition; v := Σ_e q_e is
its volume.

**Lemma 1 (scaling limits are fluid IDE).** Let f^n be IDE flows of the same network, b_n ≥ 0
times, M_n → ∞ scales and I = [α, β] with b_n + M_n α ≥ 0. Assume
sup_n sup_{σ∈I} V^n(b_n + M_n σ)/M_n < ∞. Put

  A^n_e(σ) := (F⁺_e(b_n+M_nσ) − F⁺_e(b_n+M_nα))/M_n,
  D^n_e(σ) := (F⁻_e(b_n+M_nσ+τ_e) − F⁻_e(b_n+M_nα+τ_e))/M_n,
  q^n_e(σ) := q_e(b_n+M_nσ)/M_n

(all for the flow f^n). Then a subsequence converges uniformly on I to a fluid IDE, and
V^n(b_n + M_n σ)/M_n → v(σ) = Σ_e q_e(σ) uniformly.

*Proof.* Rates are bounded: f⁻_e ≤ ν_e by (5), hence f⁺_e ≤ ρ := U + Σ_e ν_e by (2). So A^n_e,
D^n_e, q^n_e are ρ-Lipschitz (2ρ for q), A^n, D^n vanish at α and q^n_e(α) is bounded by
assumption. By Arzelà-Ascoli a subsequence converges uniformly; the limits are Lipschitz.

(F1) holds for every n exactly (definition of q_e) and passes to the limit; q ≥ 0 too.

(F2) D^n_e is non-decreasing and ν_e-Lipschitz; this passes to the limit. If q_e(σ₀) > 0 in the
limit, then by uniform convergence q^n_e > 0 on a neighbourhood J of σ₀ for large n, so by (5)
D^n_e has slope exactly ν_e on J, and so has the limit. Hence D_e' = ν_e on the open set
{q_e > 0}.

(F3) Integrating (2) over [b_n+M_nα, b_n+M_nσ] and dividing by M_n gives
Σ_{δ⁺(v)} A^n_e(σ) = Σ_{δ⁻(v)} (F⁻_e(b_n+M_nσ) − F⁻_e(b_n+M_nα))/M_n + u_v(σ−α). The sum on the
right differs from Σ_{δ⁻(v)} D^n_e(σ) by at most 2 Σ_e ν_e τ_e / M_n → 0. So the integrated
form of (F3) holds in the limit, and differentiating gives (F3). For e ∈ δ⁺(t), A^n_e ≡ 0.

(F4) The rescaled labels ℓ^n_v(b_n+M_nσ)/M_n = min_P Σ_{e∈P} (τ_e/M_n + q^n_e(σ)/ν_e) (minimum
over simple v-t paths) converge uniformly to λ_v(σ). Let e = vw be fluid-inactive at σ₀. By
continuity of the limit and uniform convergence there are a neighbourhood J of σ₀ and N such
that for n ≥ N and σ ∈ J the edge e is inactive in f^n at time b_n+M_nσ. By the IDE condition
A^n_e is constant on J for n ≥ N, hence A_e is constant on J. Any interval of fluid-inactivity
is covered by such J.

Volume: V = Σ_e q_e + Σ_e (F⁻_e(·+τ_e) − F⁻_e(·)) and the second sum lies in [0, Σ ν_e τ_e]. ∎

**Lemma 2 (drift of the fluid volume).** Let (A, D, q) be a fluid IDE on I, v = Σ_e q_e,
ν_min := min_e ν_e. For almost every σ ∈ I with v(σ) > 0:

  v'(σ) = U(V∖Z) − Σ { ν_e : q_e(σ) > 0, head of e in Z },   Z := {x ∈ V : λ_x(σ) = 0},

and therefore
- under the weak cut condition v'(σ) ≤ 0;
- under the strict cut condition v'(σ) ≤ −δ with δ := min(γ, ν_min) > 0.

*Proof.* Fix σ outside the null set where some derivative fails to exist, (F2) or (F3) fails, or
q_e(σ) = 0 but q_e'(σ) ≠ 0 for some e (a Lipschitz function has derivative 0 almost everywhere
on each of its level sets). Write a_e := A_e'(σ), d_e := D_e'(σ).

Classification of edges e = xy at σ.
1. q_e > 0: d_e = ν_e by (F2).
2. q_e = 0: then q_e' = 0, so a_e = d_e by (F1).
3. x ∈ Z and (y ∉ Z or q_e > 0): then λ_x = 0 < q_e/ν_e + λ_y, the edge is fluid-inactive at σ
   and, by continuity, on a neighbourhood; by (F4) a_e = 0.
4. x ∉ Z and y ∈ Z: then q_e > 0, since q_e = 0 would give λ_x ≤ λ_y = 0.

Let E₀ := {e = xy : x, y ∈ Z, q_e = 0}. Summing (F3) over x ∈ Z∖{t}: by 3 the left side is
Σ_{e∈E₀, tail≠t} a_e, and edges of E₀ with tail t have a_e = 0 by (F3), so the left side is
Σ_{e∈E₀} a_e = Σ_{e∈E₀} d_e by 2. The right side is Σ_{head ∈ Z∖{t}} d_e + U(Z); by 4 an edge
with head in Z is either in E₀ or has q_e > 0, so the right side is
Σ_{e∈E₀, head≠t} d_e + Σ_{q_e>0, head∈Z∖{t}} ν_e + U(Z). Cancelling,

  Σ_{e∈E₀, head=t} d_e = Σ_{q_e>0, head∈Z∖{t}} ν_e + U(Z).

(This identity is linear, so it also holds if the zero-queue edges inside Z contain cycles.)
The rate into the sink is Σ_{head=t} d_e = Σ_{e∈E₀, head=t} d_e + Σ_{q_e>0, head=t} ν_e
= U(Z) + Σ_{q_e>0, head∈Z} ν_e. Summing (F1) over all edges and (F3) over all v ≠ t gives
v' = U − Σ_{head=t} d_e, which is the displayed formula.

Bounds. If U(V∖Z) > 0, then by 4 the queued edges with head in Z contain δ⁻(Z), so
v' ≤ U(V∖Z) − ν(δ⁻(Z)), which is ≤ 0 (weak) or ≤ −γ (strict). If U(V∖Z) = 0, then v' ≤ 0, and
if v(σ) > 0 there is a queued edge with head in Z: among the edges with q_e > 0 take e* = xy with
λ_y minimal; if λ_y > 0, a path from y attaining λ_y contains an edge x'y' with q > 0 and
λ_{y'} < λ_y, a contradiction. So v' ≤ −ν_min. ∎

## 4. Proof of Theorem 1

Suppose there are IDE flows f^n of the network with sup_θ V^n(θ) → ∞ (a single flow with
unbounded V is the special case f^n = f). Pick M_n → ∞ with M_n < sup V^n and let b_n be the
first time with V^n(b_n) = M_n (V^n is continuous, V^n(0) = 0). Then V^n ≤ M_n on [0, b_n].
Since V^n grows at rate at most U, b_n ≥ M_n/U. Take I = [−a, 0] with a := 1/(2U), so
b_n + M_n σ ≥ 0 on I and V^n(b_n+M_nσ)/M_n ≤ 1 there.

By Lemma 1 a subsequence converges to a fluid IDE on I with volume v, where v(0) = 1, v ≤ 1 on
I, and v(σ) ≥ 1 − U|σ| ≥ 1/2 > 0 on I (again because V^n grows at rate at most U). By Lemma 2,
v' ≤ −δ a.e. on I, hence v(−a) ≥ v(0) + δa = 1 + δa > 1, contradicting v ≤ 1. ∎

## 5. Proof of Theorem 2

Let f be an IDE flow and θ_n → ∞. Apply Lemma 1 with b_n = 0, M_n = θ_n, I = [0, 1]; the
assumption holds since V(θ) ≤ Uθ. The limit volume v is Lipschitz with v(0) = 0, v ≥ 0, and by
Lemma 2 (weak cut condition) v' ≤ 0 a.e. on {v > 0}; on {v = 0} also v' = 0 a.e. So v ≡ 0, i.e.
V(θ_n)/θ_n → 0 along the subsequence. As the sequence was arbitrary, V(θ)/θ → 0. ∎

## 6. Remarks

- **u = κ.** Around times of record volume the fluid limit has v' = 0, so by Lemma 2 the source lies outside Z at
  almost every time, δ⁻(Z) is a minimum cut, every edge of δ⁻(Z) carries a positive queue at fluid scale, and no
  other queued edge ends in Z. Unbounded growth would therefore have to come from effects of the order of the
  transit times, as in the instance of Theorem 4.5 of [2], where the gains per cycle are 2^{-k}.
- **Time-varying inflow.** The argument uses only that the inflow over long windows stays below what the strict
  cut condition allows; an extension to bounded measurable inflow rates with a uniform margin is plausible but
  not written out here.
- **Table 1 of [2].** In the row θ = 4k+2 the queue q_vt should, as far as we can see, read 3 − 2^{1−k}: the
  neighbouring rows and Figure 4 of [2] force this value, and `sim/ide_sim.py` reproduces all other entries.
