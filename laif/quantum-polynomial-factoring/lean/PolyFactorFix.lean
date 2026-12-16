import Mathlib
import PolyFactor
import PolyFactorMain
namespace PolyFactor
open Polynomial

variable {K : Type*} [Field K] [Fintype K] [DecidableEq K]

/-! ## Order finding with a per-`n` bound (no monotonicity of `lam` needed) -/

/-- Quantum order finding of a power of the Frobenius map modulo a polynomial of degree `m ≤ n`, with `ℓ` bits,
inside the factorization of a polynomial of degree `n`: for every `n` the cost function `ordf n` is bounded by
`C · lam n · ℓ · m` for `m ≤ n`. Here `ordf` depends on `n`, so no relation between different `n` is assumed
([1, Algorithm 1 and its analysis, together with Proposition 8] of the README). -/
def OrderFindingBoundN (C : ℝ) (lam : ℕ → ℝ) (ordf : ℕ → ℕ → ℕ → ℝ) : Prop :=
  ∀ n ℓ m : ℕ, m ≤ n → ordf n ℓ m ≤ C * lam n * ℓ * m

/-- A bound with `ordf` independent of `n` gives the per-`n` bound. -/
theorem orderFindingBoundN_of_old {C : ℝ} {lam : ℕ → ℝ} {ordf : ℕ → ℕ → ℝ}
    (h : OrderFindingBound C lam ordf) : OrderFindingBoundN C lam (fun _ => ordf) :=
  fun n ℓ m hm => h n ℓ m hm

/-- Non-vacuity: the per-`n` bound holds, with equality, for any nonnegative-or-not `lam` (no monotonicity). -/
theorem orderFindingBoundN_hold (C : ℝ) (lam : ℕ → ℝ) :
    OrderFindingBoundN C lam (fun n ℓ m => C * lam n * ℓ * m) :=
  fun _ _ _ _ => le_rfl

/-- The per-`n` bound is not implied by dropping `n`: for a non-monotone `lam`, no single `ordf` that realizes the
cost `lam n · ℓ · m` at every `n` exists, although `OrderFindingBoundN` holds for these costs. -/
theorem orderFindingBoundN_not_old :
    ∃ lam : ℕ → ℝ, OrderFindingBoundN 1 lam (fun n ℓ m => lam n * ℓ * m) ∧
      ¬ ∃ ordf : ℕ → ℕ → ℝ, ∀ n ℓ m, ordf ℓ m = lam n * ℓ * m := by
  refine ⟨fun n => if n = 0 then 2 else 1, fun n ℓ m _ => by simp, ?_⟩
  rintro ⟨ordf, h⟩
  have h1 := h 0 1 1
  have h2 := h 1 1 1
  rw [h1] at h2
  simp at h2

/-- Cost of one node of degree `node.sum`, with `n`-dependent order finding. -/
def nodeCostN (ordf : ℕ → ℕ → ℕ → ℝ) (fac : ℕ → ℝ) (n t : ℕ) (node : List ℕ) : ℝ :=
  ordf n (ell n t) node.sum + fac n

/-- Cost of the algorithm with `n`-dependent order finding. -/
def algCostN (ext : ℕ → ℕ → ℝ) (ordf : ℕ → ℕ → ℕ → ℝ) (fac : ℕ → ℝ) (n t : ℕ)
    (levels : List (List (List ℕ))) : ℝ :=
  ext n t + (levels.map fun lv => (lv.map (nodeCostN ordf fac n t)).sum).sum

/-- Cost of one valid level: at most `lam n · (C_o · ℓ · n + C_f · (n / t) · n)`. -/
theorem level_cost_leN {n t : ℕ} (ht : 0 < t) {Co Cf : ℝ} {lam : ℕ → ℝ} {ordf : ℕ → ℕ → ℕ → ℝ}
    {fac : ℕ → ℝ} (hCo : 0 ≤ Co) (hCf : 0 ≤ Cf) (hlam : 0 ≤ lam n)
    (ho : OrderFindingBoundN Co lam ordf) (hf : FactorBound Cf lam fac)
    {lv : List (List ℕ)} (hv : ValidLevel n t lv) :
    (lv.map (nodeCostN ordf fac n t)).sum ≤
      Co * lam n * ell n t * n + Cf * lam n * ((n / t : ℕ) : ℝ) * n := by
  have hnode : ∀ node ∈ lv, nodeCostN ordf fac n t node ≤
      Co * lam n * ell n t * node.sum + Cf * lam n * n := by
    intro node hnd
    have hsub : node.sum ≤ n := by
      have : node.sum ≤ lv.flatten.sum := by
        rw [List.sum_flatten]; exact List.le_sum_of_mem (List.mem_map_of_mem hnd)
      exact this.trans hv.2
    exact add_le_add (ho n _ _ hsub) (hf n)
  refine (sum_map_le lv _ _ hnode).trans ?_
  rw [List.sum_map_add]
  have e1 : (lv.map fun node => Co * lam n * ell n t * (node.sum : ℝ)).sum =
      Co * lam n * ell n t * (lv.flatten.sum : ℝ) := by
    rw [sum_map_mul, sum_map_sum_cast]
  rw [e1, sum_map_const]
  have hflat : (lv.flatten.sum : ℝ) ≤ n := by exact_mod_cast hv.2
  have hlen : (lv.length : ℝ) ≤ ((n / t : ℕ) : ℝ) := by exact_mod_cast level_length_le ht hv
  have hc1 : 0 ≤ Co * lam n * ell n t := by positivity
  have hc2 : 0 ≤ Cf * lam n * n := by positivity
  have := mul_le_mul_of_nonneg_left hflat hc1
  have := mul_le_mul_of_nonneg_right hlen hc2
  nlinarith

/-- Cost bound of the recursion with `n`-dependent order finding. -/
theorem algCost_leN {γ Cx Co Cf : ℝ} {lam : ℕ → ℝ} {ext : ℕ → ℕ → ℝ} {ordf : ℕ → ℕ → ℕ → ℝ}
    {fac : ℕ → ℝ} (hCo : 0 ≤ Co) (hCf : 0 ≤ Cf) (hlam : ∀ n, 0 ≤ lam n)
    (hx : ExtractionBound γ Cx lam ext) (ho : OrderFindingBoundN Co lam ordf) (hf : FactorBound Cf lam fac)
    {n t D : ℕ} (ht : 1 ≤ t) (htn : t ≤ n) {levels : List (List (List ℕ))}
    (hD : levels.length ≤ D) (hv : ∀ lv ∈ levels, ValidLevel n t lv) :
    algCostN ext ordf fac n t levels ≤
      Cx * lam n * n * (t : ℝ) ^ γ +
        D * (Co * lam n * ell n t * n + Cf * lam n * ((n / t : ℕ) : ℝ) * n) := by
  unfold algCostN
  refine add_le_add (hx n t ht htn) ?_
  have hlev : ∀ lv ∈ levels, (lv.map (nodeCostN ordf fac n t)).sum ≤
      Co * lam n * ell n t * n + Cf * lam n * ((n / t : ℕ) : ℝ) * n :=
    fun lv hl => level_cost_leN (by omega) hCo hCf (hlam n) ho hf (hv lv hl)
  refine (sum_map_le levels _ _ hlev).trans ?_
  rw [sum_map_const]
  have hD' : (levels.length : ℝ) ≤ D := by exact_mod_cast hD
  have hc : 0 ≤ Co * lam n * ell n t * n + Cf * lam n * ((n / t : ℕ) : ℝ) * n := by
    have := hlam n; positivity
  exact mul_le_mul_of_nonneg_right hD' hc

theorem total_costN {γ Cx Co Cf : ℝ} {lam : ℕ → ℝ} {ext : ℕ → ℕ → ℝ} {ordf : ℕ → ℕ → ℕ → ℝ}
    {fac : ℕ → ℝ} (hγ : 0 ≤ γ) (hCx : 0 ≤ Cx) (hCo : 0 ≤ Co) (hCf : 0 ≤ Cf) (hlam : ∀ n, 0 ≤ lam n)
    (hx : ExtractionBound γ Cx lam ext) (ho : OrderFindingBoundN Co lam ordf) (hf : FactorBound Cf lam fac)
    {n t : ℕ} (hn : 2 ≤ n) (ht : t = ⌈(n : ℝ) ^ (1 / (1 + γ))⌉₊)
    {levels : List (List (List ℕ))} (hD : levels.length ≤ Nat.log 2 n + 1)
    (hv : ∀ lv ∈ levels, ValidLevel n t lv) :
    algCostN ext ordf fac n t levels ≤
      lam n * (n : ℝ) ^ (1 + γ / (1 + γ)) * ((Cx * 2 ^ γ + Co + Cf) * ((Nat.log 2 n : ℝ) + 2) ^ 2) := by
  set N : ℝ := (n : ℝ) with hN
  have hN1 : 1 ≤ N := by rw [hN]; exact_mod_cast (by omega : 1 ≤ n)
  have hN0 : 0 < N := by linarith
  set a : ℝ := 1 / (1 + γ) with ha
  have h1γ : 0 < 1 + γ := by linarith
  have ha0 : 0 < a := by positivity
  have ha1 : a ≤ 1 := by rw [ha, div_le_one h1γ]; linarith
  have hNa1 : 1 ≤ N ^ a := Real.one_le_rpow hN1 ha0.le
  have hNaN : N ^ a ≤ N := by
    calc N ^ a ≤ N ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hN1 ha1
      _ = N := Real.rpow_one N
  have hNa0 : 0 < N ^ a := by linarith
  have htge : N ^ a ≤ t := by rw [ht]; exact Nat.le_ceil _
  have htle2 : (t : ℝ) ≤ 2 * N ^ a := by
    have := Nat.ceil_lt_add_one (by positivity : 0 ≤ N ^ a)
    rw [ht]; linarith
  have ht1 : 1 ≤ t := by
    have : (1 : ℝ) ≤ t := hNa1.trans htge
    exact_mod_cast this
  have htn : t ≤ n := by
    rw [ht]; exact Nat.ceil_le.2 hNaN
  have hmain := algCost_leN hCo hCf hlam hx ho hf ht1 htn hD hv
  have hP1 : N * (N ^ a) ^ γ = N ^ (1 + γ / (1 + γ)) := balance_left hN0 hγ
  have hP2 : N ^ (2 : ℝ) / N ^ a = N ^ (1 + γ / (1 + γ)) := balance_right hN0 hγ
  set P : ℝ := N ^ (1 + γ / (1 + γ)) with hP
  have hP0 : 0 ≤ P := by positivity
  have hq : N / N ^ a * N = P := by
    rw [← hP2]; rw [Real.rpow_two]; ring
  have hq1 : 1 ≤ N / N ^ a := by rw [le_div_iff₀ hNa0]; linarith
  have htpos : (0 : ℝ) < t := by linarith
  have hdiv : (((n / t : ℕ)) : ℝ) ≤ N / N ^ a :=
    (Nat.cast_div_le).trans (div_le_div_of_nonneg_left hN0.le hNa0 htge)
  have hLpos : (0 : ℝ) ≤ (Nat.log 2 n : ℝ) := Nat.cast_nonneg _
  have hell : (ell n t : ℝ) ≤ N / N ^ a * ((Nat.log 2 n : ℝ) + 2) := by
    unfold ell
    push_cast
    have hd0 : (0 : ℝ) ≤ ((n / t : ℕ) : ℝ) := Nat.cast_nonneg _
    nlinarith
  have htg : (t : ℝ) ^ γ ≤ 2 ^ γ * (N ^ a) ^ γ := by
    rw [← Real.mul_rpow (by norm_num) hNa0.le]
    exact Real.rpow_le_rpow htpos.le htle2 hγ
  have hlamn := hlam n
  have hD' : (levels.length : ℝ) ≤ (Nat.log 2 n : ℝ) + 1 := by exact_mod_cast hD
  refine hmain.trans ?_
  have hT1 : Cx * lam n * N * (t : ℝ) ^ γ ≤ Cx * lam n * 2 ^ γ * P := by
    calc Cx * lam n * N * (t : ℝ) ^ γ ≤ Cx * lam n * N * (2 ^ γ * (N ^ a) ^ γ) :=
          mul_le_mul_of_nonneg_left htg (by positivity)
      _ = Cx * lam n * 2 ^ γ * (N * (N ^ a) ^ γ) := by ring
      _ = _ := by rw [hP1]
  have hT2 : Co * lam n * ell n t * N + Cf * lam n * ((n / t : ℕ) : ℝ) * N ≤
      lam n * P * (Co * ((Nat.log 2 n : ℝ) + 2) + Cf) := by
    have e1 : Co * lam n * (ell n t : ℝ) * N ≤ Co * lam n * (N / N ^ a * ((Nat.log 2 n : ℝ) + 2)) * N := by
      apply mul_le_mul_of_nonneg_right _ hN0.le
      exact mul_le_mul_of_nonneg_left hell (by positivity)
    have e2 : Cf * lam n * ((n / t : ℕ) : ℝ) * N ≤ Cf * lam n * (N / N ^ a) * N := by
      apply mul_le_mul_of_nonneg_right _ hN0.le
      exact mul_le_mul_of_nonneg_left hdiv (by positivity)
    have e3 : Co * lam n * (N / N ^ a * ((Nat.log 2 n : ℝ) + 2)) * N + Cf * lam n * (N / N ^ a) * N
        = lam n * P * (Co * ((Nat.log 2 n : ℝ) + 2) + Cf) := by
      rw [← hq]; ring
    linarith
  have hc : 0 ≤ lam n * P * (Co * ((Nat.log 2 n : ℝ) + 2) + Cf) := by positivity
  have hT3 : (((Nat.log 2 n + 1 : ℕ)) : ℝ) * (Co * lam n * ell n t * N + Cf * lam n * ((n / t : ℕ) : ℝ) * N) ≤
      ((Nat.log 2 n : ℝ) + 1) * (lam n * P * (Co * ((Nat.log 2 n : ℝ) + 2) + Cf)) := by
    push_cast
    refine mul_le_mul le_rfl hT2 ?_ (by positivity)
    have : 0 ≤ Co * lam n * (ell n t : ℝ) * N + Cf * lam n * ((n / t : ℕ) : ℝ) * N := by positivity
    exact this
  have h2γ : 0 ≤ Cx * 2 ^ γ := by positivity
  set L : ℝ := (Nat.log 2 n : ℝ) with hL
  set u : ℝ := lam n * P with hu
  have hu0 : 0 ≤ u := by positivity
  have k1 : (L + 1) * (Co * (L + 2) + Cf) ≤ (Co + Cf) * (L + 2) ^ 2 := by
    obtain ⟨a1, a2, -⟩ := aux_arith hLpos
    have b1 := mul_le_mul_of_nonneg_left a1 hCo
    have b2 := mul_le_mul_of_nonneg_left a2 hCf
    calc (L + 1) * (Co * (L + 2) + Cf) = Co * ((L + 1) * (L + 2)) + Cf * (L + 1) := by ring
      _ ≤ Co * (L + 2) ^ 2 + Cf * (L + 2) ^ 2 := add_le_add b1 b2
      _ = _ := by ring
  have k2 : Cx * 2 ^ γ ≤ Cx * 2 ^ γ * (L + 2) ^ 2 := by
    obtain ⟨-, -, this⟩ := aux_arith hLpos
    have := mul_le_mul_of_nonneg_left this h2γ
    linarith
  push_cast at hT3
  calc _ ≤ Cx * lam n * 2 ^ γ * P + (L + 1) * (lam n * P * (Co * (L + 2) + Cf)) := by
        have := add_le_add hT1 hT3
        push_cast
        rw [← hN]
        linarith
    _ = u * (Cx * 2 ^ γ + (L + 1) * (Co * (L + 2) + Cf)) := by rw [hu]; ring
    _ ≤ u * ((Cx * 2 ^ γ + Co + Cf) * (L + 2) ^ 2) := by
        apply mul_le_mul_of_nonneg_left _ hu0
        linarith
    _ = _ := by rw [hu]

/-! ## Theorem 1 with per-`n` order finding and positive divisor sets -/

/-- **Theorem 1 (reduction), per-`n` order finding, positive elements of `S` and `T`.** Same conclusions as
`theorem1`; the order-finding hypothesis is `OrderFindingBoundN` and every element of `S` and `T` is positive. -/
theorem theorem1N {γ Cx Co Cf : ℝ} {lam : ℕ → ℝ} {ext : ℕ → ℕ → ℝ} {ordf : ℕ → ℕ → ℕ → ℝ} {fac : ℕ → ℝ}
    (hγ : 0 ≤ γ) (hCx : 0 ≤ Cx) (hCo : 0 ≤ Co) (hCf : 0 ≤ Cf) (hlam : ∀ n, 0 ≤ lam n)
    (hx : ExtractionBound γ Cx lam ext) (ho : OrderFindingBoundN Co lam ordf) (hfb : FactorBound Cf lam fac)
    (f : K[X]) (hf : f.Monic) (hsq : Squarefree f) {n t : ℕ} (hn : 2 ≤ n) (hdeg : f.natDegree ≤ n)
    (ht : t = ⌈(n : ℝ) ^ (1 / (1 + γ))⌉₊) (S T : Finset ℕ)
    (_hS : ∀ s ∈ S, 0 < s) (_hT : ∀ s ∈ T, 0 < s)
    (hcov : DivisorCover t (S.image (fun s : ℕ => (s : ℤ))) (T.image (fun s : ℕ => (s : ℤ))))
    {levels : List (List (List ℕ))} (hD : levels.length ≤ Nat.log 2 n + 1)
    (hv : ∀ lv ∈ levels, ValidLevel n t lv) :
    (∃ h : K[X], f = smallPart f S T * h ∧ h.Monic ∧ Squarefree h ∧
      (∀ p : K[X], Irreducible p → p ∣ h → t < p.natDegree) ∧
      (UniqueFactorizationMonoid.normalizedFactors h).card ≤ n / t ∧
      ∃ L : ℕ, L < 2 ^ ell n t ∧ 0 < L ∧ ∀ a : AdjoinRoot h, a ^ (Fintype.card K ^ L) = a) ∧
    algCostN ext ordf fac n t levels ≤
      lam n * (n : ℝ) ^ (1 + γ / (1 + γ)) * ((Cx * 2 ^ γ + Co + Cf) * ((Nat.log 2 n : ℝ) + 2) ^ 2) := by
  have htpos : 0 < t := by
    rw [ht]
    apply Nat.ceil_pos.2
    have : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
    positivity
  exact ⟨reduction_correct f hf hsq htpos hdeg S T hcov,
    total_costN hγ hCx hCo hCf hlam hx ho hfb hn ht hD hv⟩

/-- Alias with the old order-finding hypothesis: `theorem1` follows from `theorem1N` when `S`, `T` are positive. -/
theorem theorem1_of_N {γ Cx Co Cf : ℝ} {lam : ℕ → ℝ} {ext : ℕ → ℕ → ℝ} {ordf : ℕ → ℕ → ℝ} {fac : ℕ → ℝ}
    (hγ : 0 ≤ γ) (hCx : 0 ≤ Cx) (hCo : 0 ≤ Co) (hCf : 0 ≤ Cf) (hlam : ∀ n, 0 ≤ lam n)
    (hx : ExtractionBound γ Cx lam ext) (ho : OrderFindingBound Co lam ordf) (hfb : FactorBound Cf lam fac)
    (f : K[X]) (hf : f.Monic) (hsq : Squarefree f) {n t : ℕ} (hn : 2 ≤ n) (hdeg : f.natDegree ≤ n)
    (ht : t = ⌈(n : ℝ) ^ (1 / (1 + γ))⌉₊) (S T : Finset ℕ)
    (hS : ∀ s ∈ S, 0 < s) (hT : ∀ s ∈ T, 0 < s)
    (hcov : DivisorCover t (S.image (fun s : ℕ => (s : ℤ))) (T.image (fun s : ℕ => (s : ℤ))))
    {levels : List (List (List ℕ))} (hD : levels.length ≤ Nat.log 2 n + 1)
    (hv : ∀ lv ∈ levels, ValidLevel n t lv) :
    algCostN ext (fun _ => ordf) fac n t levels ≤
      lam n * (n : ℝ) ^ (1 + γ / (1 + γ)) * ((Cx * 2 ^ γ + Co + Cf) * ((Nat.log 2 n : ℝ) + 2) ^ 2) :=
  (theorem1N hγ hCx hCo hCf hlam hx (orderFindingBoundN_of_old ho) hfb f hf hsq hn hdeg ht S T hS hT hcov hD hv).2

/-! ## Non-vacuity -/

/-- `rest_correct` and `reduction_correct` applied to `f = X ^ 2 + X + 1` over `F_2`, `t = 1`, `g = 1`, `h = f`:
`f` is monic, squarefree, irreducible of degree `2`, the rest has the bounded number of factors, and there is
`L < 2 ^ ell 2 1` with `a ^ (2 ^ L) = a` on `F_2[X] / (f)`. -/
theorem rest_correct_content_rest' :
    let f : (ZMod 2)[X] := X ^ 2 + X + 1
    f.Monic ∧ Squarefree f ∧ Irreducible f ∧ f.natDegree = 2 ∧
    (UniqueFactorizationMonoid.normalizedFactors f).card = 1 ∧
    (f.Monic ∧ Squarefree f ∧ (∀ p : (ZMod 2)[X], Irreducible p → p ∣ f → 1 < p.natDegree) ∧
      (UniqueFactorizationMonoid.normalizedFactors f).card ≤ 2 / 1 ∧
      ∃ L : ℕ, L < 2 ^ ell 2 1 ∧ 0 < L ∧ ∀ a : AdjoinRoot f, a ^ (Fintype.card (ZMod 2) ^ L) = a) := by
  intro f
  obtain ⟨hmon, hsq, hirr, hdeg, hcard⟩ := rest_correct_content_rest
  refine ⟨hmon, hsq, hirr, hdeg, hcard, ?_⟩
  have h1 : (1 : (ZMod 2)[X]).Monic := monic_one
  have hfg : f = 1 * f := (one_mul f).symm
  exact rest_correct f 1 f hmon hsq h1 hfg (n := 2) (t := 1) one_pos (by rw [hdeg])
    (fun p hp hpf hpt => by
      exfalso
      have hfp : f ∣ p := hp.dvd_symm hirr hpf
      have := natDegree_le_of_dvd hfp hp.ne_zero
      have hd2 : f.natDegree = 2 := hdeg
      omega)

/-- All hypotheses of `theorem1N` hold jointly for `f = X` over `F_2`, `n = 4`, `t = 2`, `γ = 1`, `S = {3}`,
`T = {1}` (so `t = ⌈4 ^ (1/2)⌉ = 2` and the covering condition holds), one level with one node of three-fold degree
`3`, and cost functions equal to their bounds; the conclusion of `theorem1N` holds for this instance. -/
theorem theorem1N_content :
    ∃ (n t : ℕ) (S T : Finset ℕ) (levels : List (List (List ℕ))),
      (X : (ZMod 2)[X]).Monic ∧ Squarefree (X : (ZMod 2)[X]) ∧ 2 ≤ n ∧ (X : (ZMod 2)[X]).natDegree ≤ n ∧
      t = ⌈(n : ℝ) ^ (1 / (1 + (1 : ℝ)))⌉₊ ∧ (∀ s ∈ S, 0 < s) ∧ (∀ s ∈ T, 0 < s) ∧
      DivisorCover t (S.image (fun s : ℕ => (s : ℤ))) (T.image (fun s : ℕ => (s : ℤ))) ∧
      levels.length ≤ Nat.log 2 n + 1 ∧ (∀ lv ∈ levels, ValidLevel n t lv) ∧
      ExtractionBound 1 1 (fun _ => 1) (fun n t => (n : ℝ) * (t : ℝ) ^ (1 : ℝ)) ∧
      OrderFindingBoundN 1 (fun _ => 1) (fun _ ℓ m => (ℓ : ℝ) * m) ∧
      FactorBound 1 (fun _ => 1) (fun n => (n : ℝ)) ∧
      ((∃ h : (ZMod 2)[X], (X : (ZMod 2)[X]) = smallPart X S T * h ∧ h.Monic ∧ Squarefree h ∧
        (∀ p : (ZMod 2)[X], Irreducible p → p ∣ h → t < p.natDegree) ∧
        (UniqueFactorizationMonoid.normalizedFactors h).card ≤ n / t ∧
        ∃ L : ℕ, L < 2 ^ ell n t ∧ 0 < L ∧ ∀ a : AdjoinRoot h, a ^ (Fintype.card (ZMod 2) ^ L) = a) ∧
      algCostN (fun n t => (n : ℝ) * (t : ℝ) ^ (1 : ℝ)) (fun _ ℓ m => (ℓ : ℝ) * m) (fun n => (n : ℝ)) n t levels ≤
        (fun _ => (1 : ℝ)) n * (n : ℝ) ^ (1 + (1 : ℝ) / (1 + 1)) *
          ((1 * 2 ^ (1 : ℝ) + 1 + 1) * ((Nat.log 2 n : ℝ) + 2) ^ 2)) := by
  have h4 : (4 : ℝ) ^ (1 / (1 + (1 : ℝ))) = 2 := by
    rw [show (4 : ℝ) = 2 ^ (2 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]
    norm_num
  have ht : (2 : ℕ) = ⌈((4 : ℕ) : ℝ) ^ (1 / (1 + (1 : ℝ)))⌉₊ := by
    rw [Nat.cast_ofNat, h4]; simp
  have hcov : DivisorCover 2 (({3} : Finset ℕ).image (fun s : ℕ => (s : ℤ)))
      (({1} : Finset ℕ).image (fun s : ℕ => (s : ℤ))) := by
    intro d hd hd2
    refine ⟨3, by simp, 1, by simp, by norm_num, ?_⟩
    interval_cases d <;> norm_num
  have hlev : ValidLevel 4 2 [List.replicate (4 / (2 + 1)) (2 + 1)] :=
    validLevel_exists (by norm_num)
  have hs := hyps_hold 1
  have hx : ExtractionBound 1 1 (fun _ => 1) (fun n t => (n : ℝ) * (t : ℝ) ^ (1 : ℝ)) := hs.1
  have ho : OrderFindingBoundN 1 (fun _ => 1) (fun _ ℓ m => (ℓ : ℝ) * m) :=
    orderFindingBoundN_of_old hs.2.1
  have hf : FactorBound 1 (fun _ => 1) (fun n => (n : ℝ)) := hs.2.2
  have hmain := theorem1N (K := ZMod 2) (γ := 1) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (fun _ => by norm_num) hx ho hf (X : (ZMod 2)[X]) monic_X irreducible_X.squarefree (n := 4) (t := 2)
    (by norm_num) (by simp) ht {3} {1} (by simp) (by simp) hcov
    (levels := [[List.replicate (4 / (2 + 1)) (2 + 1)]]) (by simp [Nat.log])
    (by intro lv hl; simp only [List.mem_singleton] at hl; subst hl; exact hlev)
  refine ⟨4, 2, {3}, {1}, [[List.replicate (4 / (2 + 1)) (2 + 1)]], monic_X, irreducible_X.squarefree,
    by norm_num, by simp, ht, by simp, by simp, hcov, by simp [Nat.log],
    by intro lv hl; simp only [List.mem_singleton] at hl; subst hl; exact hlev, hx, ho, hf, hmain⟩

/-- The cost conclusion of `theorem1N` fails without the extraction hypothesis: with `C_x = C_o = C_f = 0`, no
levels and extraction cost `1`, the cost is `1` while the bound is `0`. -/
theorem theorem1N_cost_needs_extraction :
    ¬ (algCostN (fun _ _ => (1 : ℝ)) (fun _ _ _ => (0 : ℝ)) (fun _ => (0 : ℝ)) 4 2 [] ≤
      (fun _ => (1 : ℝ)) 4 * ((4 : ℕ) : ℝ) ^ (1 + (1 : ℝ) / (1 + 1)) *
        ((0 * 2 ^ (1 : ℝ) + 0 + 0) * ((Nat.log 2 4 : ℝ) + 2) ^ 2)) := by
  simp [algCostN]

#print axioms orderFindingBoundN_of_old
#print axioms orderFindingBoundN_hold
#print axioms orderFindingBoundN_not_old
#print axioms level_cost_leN
#print axioms algCost_leN
#print axioms total_costN
#print axioms theorem1N
#print axioms theorem1_of_N
#print axioms rest_correct_content_rest'
#print axioms theorem1N_content
#print axioms theorem1N_cost_needs_extraction

end PolyFactor
