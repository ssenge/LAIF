import Mathlib
import U12N_Hyp

/-!
# Theorem 21(a): approximate search SVP on module lattices of conductor c reduces to Module-SIS over Z[zeta_c]

Lean: cost model with named primitive costs. The primitives are one call of the oracle for `MSIS_{d,m,q,beta}` with
success probability at least `delta` (unit cost, one per trial), one draw of a uniform tuple of `M/qM` with the test
`gcd(det, q) = 1` (cost `dc`), one discrete Gaussian sample (cost `sc`) and one arithmetic operation (unit cost).

`theorem21a` states, for every conductor `c >= 3`, every modulus `q >= 2` and `q >= C beta (nd)^{1/2} log(nd)`:
`zeta` is an isometry; the draw loop of generators fails with probability at most `1/100`; the output of the
algorithm consists, with probability at least `1 - 2^{-nd}`, of linearly independent vectors `v_i` of `L` with
`L' ⊆ span{v_i : |v_i| <= C beta (nd)^{1/2} eta_eps(L')}` for every sublattice `L' ≠ 0` and `eps = (delta/(nd m))^C`,
and they approximate the filtration by minima of `L` within `C beta (nd log(nd m/delta))^{1/2}`; the cost of the run
is at most an explicit polynomial in the size `s`.

The steps that the general conductor and the general modulus change are proved in `U12N_Steps`: the stability of
the largest smooth sublattice, the dilations (Lemma 23), the action of the ring (Lemma 24), the generators of
`M/qM` (Lemma 22 with Lemma 13(b)), the lower bound for `q` and the count of operations. The results of [7] that
hold for every lattice enter as `ThmAa` and `ThmACost`; the two steps that are our own statements extending
[7, Proposition 10.7] and [7, Proposition 10.10] to general conductor enter as `ModuleDilateReduce` and `ModuleTrial`.
-/

open Finset Matrix Polynomial
open CycF CycH CycJ

namespace U12N

/-- **Theorem 21(a).** Let `E` be a Euclidean space of dimension `D = n d`, `n = phi(c)`, with orthonormal
coordinates `coord`; `Z` the matrix of the isometry `zeta` (orthogonal, `Phi_c(Z) = 0`), of which `T` is the action on
`E` with inverse `U`; `L` a module lattice (`zeta L = L`) and `eta` the smoothing parameter, unchanged by `zeta`.
`V = M/qM` is free of rank `k` over the finite ring `A = R_q` (Lemma 22), and `h13` is Lemma 13(b) for `A`.
`Dm` and `out` are the randomness and the output of the algorithm, `plan` its count of primitive operations,
`dc` and `sc` the costs of a draw and of a sample, all bounded by polynomials in the size `s`. -/
theorem theorem21a
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {A V : Type*} [CommRing A] [Fintype A] [AddCommGroup V] [Module A V] [Fintype V]
    {Ω : Type*} [Fintype Ω]
    {c n d D : ℕ} (hc : 3 ≤ c) (hn : n = Nat.totient c) (hD : D = n * d) (hD2 : 2 ≤ D)
    (hdim : Module.finrank ℝ E = D)
    (coord : E ≃ₗ[ℝ] (Fin D → ℝ)) (hcoord : ∀ x, ‖x‖ ^ 2 = nsq (coord x))
    (Z : Matrix (Fin D) (Fin D) ℝ) (hZ : Zᵀ * Z = 1) (hΦ : aeval Z (cyclotomic c ℝ) = 0)
    (T U : E →ₗ[ℤ] E) (hTZ : ∀ x, coord (T x) = Z *ᵥ coord x) (hUT : ∀ x, T (U x) = x)
    (L : Submodule ℤ E) (hLT : L.map T ≤ L) (hLU : L.map U ≤ L)
    (ηE : ℝ → Submodule ℤ E → ℝ) (hηT : ∀ ε S, ηE ε (S.map T) = ηE ε S)
    (hηU : ∀ ε S, ηE ε (S.map U) = ηE ε S)
    {k : ℕ} (e : V ≃ₗ[A] (Fin k → A))
    {C Cd β δ q w : ℝ} {m s : ℕ}
    (hC : 2 ≤ C) (hCd : 3 ≤ Cd) (hβ : 1 ≤ β) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) (hm : 1 ≤ m) (hq2 : 2 ≤ q)
    (hq : C * β * Real.sqrt D * Real.log D ≤ q)
    (hw : w ≤ Real.logb 2 c + 1) (hcn : (c : ℝ) ≤ 2 * (n : ℝ) ^ 2)
    (h13 : Lemma13b A k (Real.exp (-(4 * w)) / (2 * Real.sqrt (Real.log (2 * q)))))
    (hns : n ≤ s) (hDs : D ≤ s) (hlq : Real.log (2 * q) ≤ s) (hlm : Real.log (m / δ) ≤ s)
    {Reduce Strong : Prop}
    (Dm : CycH.Dist Ω) (out : Ω → Fin D → E) (plan : Plan) (dc sc : ℕ)
    {ct et cs es ca ea cd ed csc esc : ℕ}
    (hdraws : plan.draws ≤ ⌈Tdraw Cd w q δ m D⌉₊)
    (hdc : dc ≤ cd * (s + 1) ^ ed) (hsc : sc ≤ csc * (s + 1) ^ esc)
    (hDil : ModuleDilateReduce Reduce (DilationFacts c Z) (SmoothStable ηE L T))
    (hTrial : ModuleTrial Strong (DrawFail A V k Cd w q δ m D) (QBoundOK β q D) (ActionFacts c Z))
    (hA : ThmAa Reduce Strong Dm L ηE C β δ D m q out)
    (hAcost : ThmACost Reduce Strong plan s ct et cs es ca ea) :
    (∀ x, ‖T x‖ = ‖x‖) ∧
    DrawFail A V k Cd w q δ m D ∧
    QBoundOK β q D ∧
    (1 - (1 / 2 : ℝ) ^ D ≤ Dm.pr (fun ω => GoodOutMin L ηE C β δ D m (out ω))) ∧
    (plan.cost dc sc ≤ ct * (s + 1) ^ et *
      (128 * ⌈2 * Cd * Real.exp 4⌉₊ * (s + 1) ^ 14 * (cd * (s + 1) ^ ed) +
        cs * (s + 1) ^ es * (csc * (s + 1) ^ esc) + 1 + ca * (s + 1) ^ ea)) ∧
    CycJ.PolyBd (fun s' : ℕ => ct * (s' + 1) ^ et *
      (128 * ⌈2 * Cd * Real.exp 4⌉₊ * (s' + 1) ^ 14 * (cd * (s' + 1) ^ ed) +
        cs * (s' + 1) ^ es * (csc * (s' + 1) ^ esc) + 1 + ca * (s' + 1) ^ ea)) := by
  have hc0 : 0 < c := by omega
  have hdil : DilationFacts c Z := dilationFacts hZ (pow_eq_one_of_cyc hc0 hΦ) hc0
  have hact : ActionFacts c Z := actionFacts hc0 hZ hΦ
  have hsm : SmoothStable ηE L T := smoothStable_of ηE L T U hUT hηT hηU hLT hLU
  have hdraw : DrawFail A V k Cd w q δ m D := draw_step e h13 hq2 hCd hD2 hm hδ0 hδ1
  have hqb : QBoundOK β q D := qBound_step hC (by linarith) hD2 hq
  have hRed : Reduce := hDil hdil hsm
  have hStr : Strong := hTrial hdraw hqb hact
  have hout : Dm.pr (fun ω => ¬ GoodOutMin L ηE C β δ D m (out ω)) ≤ (1 / 2 : ℝ) ^ D :=
    hA hRed hStr hq
  obtain ⟨ht, hs', ha⟩ := hAcost hRed hStr
  have hdr : plan.draws ≤ 128 * ⌈2 * Cd * Real.exp 4⌉₊ * (s + 1) ^ 14 :=
    hdraws.trans (tdraw_nat_le (c := (c : ℝ)) (by linarith) (by exact_mod_cast (by omega : 1 ≤ c))
      hcn hw hq2 hm hδ0 hδ1 hns hDs hlq hlm)
  refine ⟨?_, hdraw, hqb, ?_, plan_cost_le ht hs' ha hdr hdc hsc, costBound_poly ct et cs es ca ea (128 * ⌈2 * Cd * Real.exp 4⌉₊) 14 cd ed csc esc⟩
  · intro x
    have h : ‖T x‖ ^ 2 = ‖x‖ ^ 2 := by
      rw [hcoord (T x), hcoord x, hTZ x, orth_mulVec_nsq hZ]
    have h' := (sq_eq_sq_iff_abs_eq_abs _ _).mp h
    rwa [abs_of_nonneg (norm_nonneg _), abs_of_nonneg (norm_nonneg _)] at h'
  · have h1 := Dm.pr_add_compl (fun ω => GoodOutMin L ηE C β δ D m (out ω))
    linarith

end U12N
