import Mathlib
import U05X_Fixed

/-!
# The extraction cost in the cost model

The cited statements of other papers on the primitive costs, in the polylogarithmic form in which they are
stated there, are the named hypotheses `RingPolylog`, `ModCompPolylog`, `PowerPolylog`,
`MultipointPolylog`, `DdfPolylog`. They are statements of other papers or classical facts. They are stronger
than the weak forms `n ^ o(1)` of `U05C2.Cited` in the polylogarithmic factor only, so they are not implied by
`Cited P`; they are used only to compare the call cost with the bound of `U05W`. The bound
of Corollary 2 (`U05X_Main`) needs `Cited P` alone.

* `primitives_wired`: the named primitive costs of `U05W` hold for the primitives of `P`.
* `extraction_cost_wired`: the preparatory step and the recursion cost of the extraction, for the primitives of
  `P`, obey the bound of `U05W.smallExtraction_cost`.
* `callCostFixed_le_extraction`: the cost of one call is bounded by the preparatory step and the cost of one
  interval product of `U05W`.
-/

namespace U05X
open U05C2

/-- [3] and [2, Theorem 4.4]: multiplication, division with remainder and gcd of polynomials of degree `d ≤ n`
over `F_q` cost `Cr d (log₂ n + 2) ^ e (log q + 2) ^ e`. -/
def RingPolylog (P : Prims) (Cr : ℝ) (e : ℕ) : Prop :=
  ∀ n d : ℕ, ∀ L : ℝ, 1 ≤ d → d ≤ n → 2 ≤ L →
    0 ≤ P.Cmul d L ∧ P.Cmul d L ≤ Cr * d * U05W.PL n ^ e * L ^ e

/-- [3] and [2, Proposition 1.2]: modular composition modulo a polynomial of degree `d ≤ n` costs
`Cm d (log₂ n + 2) ^ e (log q + 2) ^ e`. -/
def ModCompPolylog (P : Prims) (Cm : ℝ) (e : ℕ) : Prop :=
  ∀ n d : ℕ, ∀ L : ℝ, 1 ≤ d → d ≤ n → 2 ≤ L →
    0 ≤ P.Cmc d L ∧ P.Cmc d L ≤ Cm * d * U05W.PL n ^ e * L ^ e

/-- [2, Lemma 4.2]: `X ^ q mod f` for `deg f = d` costs `Cf d (log q + 2) ^ e`. -/
def PowerPolylog (P : Prims) (Cf : ℝ) (e : ℕ) : Prop :=
  ∀ d : ℕ, ∀ L : ℝ, 1 ≤ d → 2 ≤ L → 0 ≤ P.Cfrob d 1 L ∧ P.Cfrob d 1 L ≤ Cf * d * L ^ e

/-- [2, proof of Lemma 4.3], classical subproduct tree and multipoint evaluation: `N ≤ n` points cost
`Cmp N (log₂ n + 2) ^ e` ring operations. -/
def MultipointPolylog (P : Prims) (Cmp : ℝ) (e : ℕ) : Prop :=
  ∀ n N : ℕ, 1 ≤ N → N ≤ n → 0 ≤ P.Rops N ∧ P.Rops N ≤ Cmp * N * U05W.PL n ^ e

/-- [2, Theorem 4.8]: the distinct degree factorization of a squarefree polynomial of degree `d ≤ n` whose
irreducible degrees divide an integer below `2 ^ B` costs `C3 B d (log₂ n + 2) ^ e (log q + 2) ^ e`. -/
def DdfPolylog (P : Prims) (C3 : ℝ) (e : ℕ) : Prop :=
  ∀ n d B : ℕ, ∀ L : ℝ, 1 ≤ d → d ≤ n → 1 ≤ B → 2 ≤ L →
    0 ≤ P.Cddf d n B L ∧ P.Cddf d n B L ≤ C3 * B * d * U05W.PL n ^ e * L ^ e

section
variable (P : Prims) {α β : ℝ} {prep : ℕ → ℕ → ℝ} (D : DivisorData α β prep)

/-- The number of ring operations of the interval product of a call. -/
noncomputable def opsOf (t : ℕ) : ℝ := P.Rops (sizeProg D t) + 4 * sizeProg D t + 4

/-- The cost function of one ring operation for the model of `U05W`, extended by the bound outside `1 ≤ x ≤ n`. -/
noncomputable def ringF (n : ℕ) (L Cr : ℝ) (e : ℕ) : ℕ → ℝ :=
  fun x => if 1 ≤ x ∧ x ≤ n then P.Cmul x L else Cr * x * U05W.PL n ^ e * L ^ e

/-- The cost function of an interval product node. -/
noncomputable def c2F (n : ℕ) (L ops : ℝ) : ℕ → ℝ :=
  fun x => if 1 ≤ x ∧ x ≤ n then ops * P.Cmul x L else 0

/-- The cost function of a leaf (distinct degree factorization). -/
noncomputable def c3F (t n : ℕ) (L : ℝ) : ℕ → ℝ :=
  fun x => if 1 ≤ x ∧ x ≤ n then P.Cddf x n (bitB D t) L else 0

variable {P D}

theorem bitB_le {t : ℕ} : (bitB D t : ℝ) ≤ 2 * ((t : ℝ) ^ (α + D.η1 t) + 1) := by
  unfold bitB
  push_cast
  set M := (t : ℝ) ^ (α + D.η1 t) with hM
  have hM0 : 0 ≤ M := Real.rpow_nonneg (Nat.cast_nonneg _) _
  have hl : (1 : ℝ) / 2 ≤ Real.log 2 := by have := Real.log_two_gt_d9; linarith
  have hl0 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h1 : M / Real.log 2 ≤ 2 * M := by
    rw [div_le_iff₀ hl0]; nlinarith
  have h2 := Nat.ceil_lt_add_one (show 0 ≤ M / Real.log 2 by positivity)
  linarith

theorem primitives_wired {t n e : ℕ} {L Cr Cm Cf C3 Cmp : ℝ}
    (ht0 : D.t0 ≤ t) (hn1 : 1 ≤ n) (hL : 2 ≤ L) (hNn : sizeProg D t ≤ n)
    (hCr : 0 ≤ Cr) (hCm : 0 ≤ Cm) (hCf : 0 ≤ Cf) (hC3 : 0 ≤ C3) (hCmp : 0 ≤ Cmp)
    (hring : RingPolylog P Cr e) (hmc : ModCompPolylog P Cm e) (hpow : PowerPolylog P Cf e)
    (hmp : MultipointPolylog P Cmp e) (hdd : DdfPolylog P C3 e) :
    U05W.RingOpCost (ringF P n L Cr e) Cr e n L ∧
    U05W.OpCount (opsOf P D t) (Cmp + 8) e n ((toWL (D.S t)).length : ℝ) ((toWL (D.T t)).length : ℝ)
      (U05W.setSize (toWL (D.S t)) : ℝ) (U05W.setSize (toWL (D.T t)) : ℝ) ∧
    U05W.Prop2Cost (c2F P n L (opsOf P D t)) (ringF P n L Cr e) (opsOf P D t) ∧
    U05W.Prop3Cost (c3F P D t n L) (2 * C3) e n L ((t : ℝ) ^ (α + D.η1 t)) ∧
    U05W.ModCompCost (P.Cmc n L) Cm e n n L ∧ U05W.PowerCost (P.Cfrob n 1 L) Cf e n L ∧
    U05W.Lemma42Cost (prepFixed P D t n L) (P.Cmc n L) (P.Cfrob n 1 L) (toWL (D.S t)) (toWL (D.T t)) := by
  have hpl := U05W.one_le_PL n
  have hL0 : (0 : ℝ) ≤ L := by linarith
  have hPe : (1 : ℝ) ≤ U05W.PL n ^ e := one_le_pow₀ hpl
  have hLe : (0 : ℝ) ≤ L ^ e := by positivity
  have hM0 : 0 ≤ (t : ℝ) ^ (α + D.η1 t) := Real.rpow_nonneg (Nat.cast_nonneg _) _
  have hsh := D.shape t ht0
  have hS1 : ∀ p ∈ D.S t, 1 ≤ p.2.2 := fun p hp => (hsh p (List.mem_append_left _ hp)).2
  have hT1 : ∀ p ∈ D.T t, 1 ≤ p.2.2 := fun p hp => (hsh p (List.mem_append_right _ hp)).2
  have hN1 : 1 ≤ sizeProg D t := by
    unfold sizeProg
    have := lenProd_pos (D.S t) hS1
    omega
  obtain ⟨hR0, hR1⟩ := hmp n (sizeProg D t) hN1 hNn
  have hops0 : 0 ≤ opsOf P D t := by unfold opsOf; positivity
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, le_of_eq rfl⟩
  · intro x
    unfold ringF
    split_ifs with h
    · exact hring n x L h.1 h.2 hL
    · exact ⟨by positivity, le_rfl⟩
  · refine ⟨hops0, ?_⟩
    rw [setSize_toWL _ hS1, setSize_toWL _ hT1, toWL_length, toWL_length]
    have hc : (1 : ℝ) ≤ ((D.S t).length : ℝ) + (D.T t).length := by
      have := numProg_pos D ht0
      unfold numProg at this
      exact_mod_cast this
    have hN : (((lenProd (D.S t) : ℕ) : ℝ) + (lenProd (D.T t) : ℕ)) = (sizeProg D t : ℝ) := by
      unfold sizeProg; push_cast; ring
    rw [hN]
    have hN0 : (1 : ℝ) ≤ sizeProg D t := by exact_mod_cast hN1
    unfold opsOf
    have e1 : P.Rops (sizeProg D t) ≤ Cmp * (sizeProg D t) * U05W.PL n ^ e := hR1
    have e2 : 4 * (sizeProg D t : ℝ) + 4 ≤ 8 * (sizeProg D t) * U05W.PL n ^ e := by nlinarith
    have e3 : (Cmp + 8) * (sizeProg D t : ℝ) * U05W.PL n ^ e ≤
        (Cmp + 8) * (((D.S t).length : ℝ) + (D.T t).length) * (sizeProg D t) * U05W.PL n ^ e := by
      have : 0 ≤ (Cmp + 8) * (sizeProg D t : ℝ) * U05W.PL n ^ e := by positivity
      nlinarith
    nlinarith
  · intro x
    unfold c2F ringF
    split_ifs with h
    · exact le_rfl
    · have : 0 ≤ Cr * x * U05W.PL n ^ e * L ^ e := by positivity
      exact mul_nonneg hops0 this
  · intro x
    unfold c3F
    split_ifs with h
    · obtain ⟨_, hd⟩ := hdd n x (bitB D t) L h.1 h.2 (bitB_pos D t) hL
      have hB := bitB_le (D := D) (t := t)
      have : C3 * (bitB D t : ℝ) * x * U05W.PL n ^ e * L ^ e ≤
          C3 * (2 * ((t : ℝ) ^ (α + D.η1 t) + 1)) * x * U05W.PL n ^ e * L ^ e := by
        gcongr
      nlinarith
    · have : 0 ≤ 2 * C3 * ((t : ℝ) ^ (α + D.η1 t) + 1) * x * U05W.PL n ^ e * L ^ e := by positivity
      linarith
  · exact hmc n n L hn1 le_rfl hL
  · exact hpow n L hn1 hL

/-- The extraction cost for the primitives of `P`: the preparatory step plus the recursive splitting of the
interval product (any splitting rule `s`, any `k ≤ |S||T|` pairs, any root degree `d0 ≤ n`) obeys the bound of
`U05W.smallExtraction_cost`, with the exponents `max (η1 t) 0`, `max (η3 t) 0`, `max (η2 t) 0` of the divisor
data at `t` and the constants of the named primitive costs. -/
theorem extraction_cost_wired {t n e k d0 : ℕ} {L Cr Cm Cf C3 Cmp : ℝ} (s : ℕ → U05W.Node → ℕ)
    (hα : 0 ≤ α) (hβ : 0 ≤ β) (ht0 : D.t0 ≤ t) (ht : 1 ≤ t) (htn : t ≤ n) (hd0 : d0 ≤ n) (hL : 2 ≤ L)
    (hNn : sizeProg D t ≤ n)
    (hk : k ≤ lenProd (D.S t) * lenProd (D.T t))
    (hCr : 0 ≤ Cr) (hCm : 0 ≤ Cm) (hCf : 0 ≤ Cf) (hC3 : 0 ≤ C3) (hCmp : 0 ≤ Cmp)
    (hring : RingPolylog P Cr e) (hmc : ModCompPolylog P Cm e) (hpow : PowerPolylog P Cf e)
    (hmp : MultipointPolylog P Cmp e) (hdd : DdfPolylog P C3 e) :
    prepFixed P D t n L + U05W.totalCost (c2F P n L (opsOf P D t)) (c3F P D t n L) s d0 k ≤
      ((⌈2 * (β + max (D.η3 t) 0)⌉₊ + 1) * (4 * (Cmp + 8) * Cr + 2 * (2 * C3)) + (18 * Cm + Cf)) * n *
        (t : ℝ) ^ (max α β + (max (max (D.η1 t) 0) (max (D.η3 t) 0) + max (D.η2 t) 0)) *
        U05W.PL n ^ (2 * e + 1) * L ^ e := by
  have hn1 : 1 ≤ n := ht.trans htn
  obtain ⟨hr, ho, h2, h3, hcm, hcf, hl⟩ :=
    primitives_wired (P := P) (D := D) ht0 hn1 hL hNn hCr hCm hCf hC3 hCmp hring hmc hpow hmp hdd
  have ht' : (1 : ℝ) ≤ t := by exact_mod_cast ht
  have hM0 : 0 ≤ (t : ℝ) ^ (α + D.η1 t) := Real.rpow_nonneg (Nat.cast_nonneg _) _
  have hsh := D.shape t ht0
  have hS1 : ∀ p ∈ D.S t, 1 ≤ p.2.2 := fun p hp => (hsh p (List.mem_append_left _ hp)).2
  have hT1 : ∀ p ∈ D.T t, 1 ≤ p.2.2 := fun p hp => (hsh p (List.mem_append_right _ hp)).2
  have hsz := D.size t ht0
  have hlens := D.lens t ht0
  have hcnt := D.count t ht0
  have mono : ∀ {a b : ℝ}, a ≤ b → (t : ℝ) ^ a ≤ (t : ℝ) ^ b := fun h =>
    Real.rpow_le_rpow_of_exponent_le ht' h
  exact U05W.smallExtraction_cost (S := toWL (D.S t)) (T := toWL (D.T t)) (M := (t : ℝ) ^ (α + D.η1 t))
    (ea := max (D.η1 t) 0) (eb := max (D.η3 t) 0) (ec := max (D.η2 t) 0) (s := s) (d0 := d0) (k := k)
    ht htn hd0 hL hα hβ (le_max_right _ _) (le_max_right _ _) (le_max_right _ _) hM0
    (mono (by linarith [le_max_left (D.η1 t) 0]))
    (toWL_bound _ hS1 hsz.1) (toWL_bound _ hT1 hsz.2)
    (by rw [setSize_toWL _ hS1]; exact hlens.1.trans (mono (by linarith [le_max_left (D.η3 t) 0])))
    (by rw [setSize_toWL _ hT1]; exact hlens.2.trans (mono (by linarith [le_max_left (D.η3 t) 0])))
    (by rw [toWL_length]; exact hcnt.1.trans (mono (le_max_left _ _)))
    (by rw [toWL_length]; exact hcnt.2.trans (mono (le_max_left _ _)))
    (by rw [setSize_toWL _ hS1, setSize_toWL _ hT1]; exact hk)
    (by positivity) hCr (by positivity) hCm hCf hr ho h2 h3 hcm hcf hl

/-- The cost of one call is bounded by the preparatory step and one interval product of `U05W`:
`callCostFixed` is at most the bound of `U05W.prep_cost` plus the per-degree bound of `U05W.nodeCost_le` times
the degree, plus the cost of the gcd and the division. -/
theorem callCostFixed_le_extraction {t n e : ℕ} {L Cr Cm Cf C3 Cmp : ℝ}
    (hα : 0 ≤ α) (hβ : 0 ≤ β) (ht0 : D.t0 ≤ t) (ht : 1 ≤ t) (hn1 : 1 ≤ n) (hL : 2 ≤ L)
    (hNn : sizeProg D t ≤ n)
    (hCr : 0 ≤ Cr) (hCm : 0 ≤ Cm) (hCf : 0 ≤ Cf) (hC3 : 0 ≤ C3) (hCmp : 0 ≤ Cmp)
    (hring : RingPolylog P Cr e) (hmc : ModCompPolylog P Cm e) (hpow : PowerPolylog P Cf e)
    (hmp : MultipointPolylog P Cmp e) (hdd : DdfPolylog P C3 e) :
    callCostFixed P D t n L ≤
      (18 * Cm + Cf) * n * (t : ℝ) ^ (max α β + (max (max (D.η1 t) 0) (max (D.η3 t) 0) + max (D.η2 t) 0)) *
        U05W.PL n ^ e * L ^ e +
      ((Cmp + 8) * (((toWL (D.S t)).length : ℝ) + (toWL (D.T t)).length) *
          ((U05W.setSize (toWL (D.S t)) : ℝ) + (U05W.setSize (toWL (D.T t)) : ℝ)) * U05W.PL n ^ e *
          (Cr * U05W.PL n ^ e * L ^ e) +
        2 * C3 * (((t : ℝ) ^ (α + D.η1 t)) + 1) * U05W.PL n ^ e * L ^ e) * n +
      2 * (Cr * n * U05W.PL n ^ e * L ^ e) := by
  obtain ⟨hr, ho, h2, h3, hcm, hcf, hl⟩ :=
    primitives_wired (P := P) (D := D) ht0 hn1 hL hNn hCr hCm hCf hC3 hCmp hring hmc hpow hmp hdd
  have ht' : (1 : ℝ) ≤ t := by exact_mod_cast ht
  have hM0 : 0 ≤ (t : ℝ) ^ (α + D.η1 t) := Real.rpow_nonneg (Nat.cast_nonneg _) _
  have hsh := D.shape t ht0
  have hS1 : ∀ p ∈ D.S t, 1 ≤ p.2.2 := fun p hp => (hsh p (List.mem_append_left _ hp)).2
  have hT1 : ∀ p ∈ D.T t, 1 ≤ p.2.2 := fun p hp => (hsh p (List.mem_append_right _ hp)).2
  have hsz := D.size t ht0
  have hlens := D.lens t ht0
  have hcnt := D.count t ht0
  have mono : ∀ {a b : ℝ}, a ≤ b → (t : ℝ) ^ a ≤ (t : ℝ) ^ b := fun h =>
    Real.rpow_le_rpow_of_exponent_le ht' h
  have hp := U05W.prep_cost (S := toWL (D.S t)) (T := toWL (D.T t)) (M := (t : ℝ) ^ (α + D.η1 t))
    (ea := max (D.η1 t) 0) (eb := max (D.η3 t) 0) (ec := max (D.η2 t) 0) (e := e) (n := n)
    ht hL hα hβ (le_max_right _ _) (le_max_right _ _) (le_max_right _ _) hM0
    (mono (by linarith [le_max_left (D.η1 t) 0]))
    (toWL_bound _ hS1 hsz.1) (toWL_bound _ hT1 hsz.2)
    (by rw [setSize_toWL _ hS1]; exact hlens.1.trans (mono (by linarith [le_max_left (D.η3 t) 0])))
    (by rw [setSize_toWL _ hT1]; exact hlens.2.trans (mono (by linarith [le_max_left (D.η3 t) 0])))
    (by rw [toWL_length]; exact hcnt.1.trans (mono (le_max_left _ _)))
    (by rw [toWL_length]; exact hcnt.2.trans (mono (le_max_left _ _)))
    hCm hCf hcm hcf hl
  have hnode := U05W.nodeCost_le (c2F P n L (opsOf P D t)) (c3F P D t n L) (ringF P n L Cr e)
    (lm := (t : ℝ) ^ (α + D.η1 t)) hr ho h2 h3 hCr (by positivity) (by positivity) (by linarith) hM0
    (Nat.cast_nonneg _) (Nat.cast_nonneg _) (Nat.cast_nonneg _) (Nat.cast_nonneg _) ⟨n, 0, 2⟩
  have hroot : U05W.nodeCost (c2F P n L (opsOf P D t)) (c3F P D t n L) ⟨n, 0, 2⟩ =
      opsOf P D t * P.Cmul n L := by
    unfold U05W.nodeCost c2F
    simp [hn1]
  rw [hroot] at hnode
  obtain ⟨_, hmul⟩ := hring n n L hn1 le_rfl hL
  unfold callCostFixed nodeFixed
  have hnd : (P.Rops (sizeProg D t) + 4 * sizeProg D t + 4) * P.Cmul n L = opsOf P D t * P.Cmul n L := rfl
  simp only [] at hnode
  nlinarith [hp, hnode, hmul]
