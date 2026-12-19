import Mathlib
import UnitriHSPMain
import U03F_Main

/-!
# Explicit instances for all primes and separated cost hypotheses for `U₄(F_p)`

This module provides:
1. An injective oracle `injHide p` hiding `⊥` and a concrete primitive record `tablePrims p m`
   for every prime `p ≥ 5`, instantiating `U03F.algBox_spec` and the polynomial bound with
   explicit exponent `κ = 2`.
2. An explicit counterexample at `p = 7`, `m = 6 * ell 7 = 18` where replacing `cap` by `100`
   preserves `PrimsSpec` while violating the explicit query bound.
3. Separated reduction and amplification hypotheses `HSPReductionS` ([1, Proposition 2]) and
   `BBHT_src` ([4, Theorem 3]), the resulting theorem `unitriangular_hsp_src`, and instances at
   `p = 5` separating them from the shared-budget and zero-overhead forms.
-/

namespace U03Q

open UnitriHSP hiding algBox exists_prims tablePrims tablePrims_spec
open U03T1
open U03F
open QueryModel

attribute [local instance] Classical.propDecidable

instance fact_prime_seven : Fact (Nat.Prime 7) := ⟨by norm_num⟩

/-! ### Injective hiding function and primitive records for every prime `p ≥ 5` -/

/-- The cardinality of `U₄(F_p)` is `p ^ 6`. -/
theorem card_U4 (p : ℕ) [Fact p.Prime] : Fintype.card (U4 p) = p ^ 6 := by
  let e : U4 p ≃ ZMod p × ZMod p × ZMod p × ZMod p × ZMod p × ZMod p :=
    { toFun := fun g => (g.b1, g.z, g.c2, g.b2, g.c1, g.a)
      invFun := fun x => ⟨x.1, x.2.1, x.2.2.1, x.2.2.2.1, x.2.2.2.2.1, x.2.2.2.2.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [Fintype.card_congr e]
  simp only [Fintype.card_prod, ZMod.card]
  ring

/-- `|U₄(F_p)| = p ^ 6 ≤ 2 ^ (6 * ell p)`. -/
theorem card_U4_le_card_bits (p : ℕ) [Fact p.Prime] :
    Fintype.card (U4 p) ≤ Fintype.card (Fin (6 * ell p) → Bool) := by
  rw [card_U4, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
  have h : p ≤ 2 ^ ell p := Nat.le_pow_clog (by norm_num) p
  calc p ^ 6 ≤ (2 ^ ell p) ^ 6 := Nat.pow_le_pow_left h 6
    _ = 2 ^ (6 * ell p) := by rw [← pow_mul, mul_comm]

/-- An injective function from `U₄(F_p)` into bitstrings of length `6 * ell p`. -/
noncomputable def injHide (p : ℕ) [Fact p.Prime] : U4 p → (Fin (6 * ell p) → Bool) :=
  fun g => (Fintype.equivFin (Fin (6 * ell p) → Bool)).symm
    (Fin.castLE (card_U4_le_card_bits p) (Fintype.equivFin (U4 p) g))

/-- `injHide p` is injective. -/
theorem injHide_injective (p : ℕ) [Fact p.Prime] : Function.Injective (injHide p) :=
  ((Fintype.equivFin _).symm.injective).comp
    ((Fin.castLE_injective (card_U4_le_card_bits p)).comp (Fintype.equivFin (U4 p)).injective)

/-- `injHide p` hides the trivial subgroup `⊥`. -/
theorem injHide_hides (p : ℕ) [Fact p.Prime] : Hides (injHide p) ⊥ := by
  intro x y
  rw [(injHide_injective p).eq_iff, Subgroup.mem_bot, inv_mul_eq_one]

/-- `injHide p` is non-constant for every prime `p`. -/
theorem injHide_not_const (p : ℕ) [Fact p.Prime] :
    injHide p (1 : U4 p) ≠ injHide p ⟨1, 0, 0, 0, 0, 0⟩ := by
  intro h
  have h1 := injHide_injective p h
  have h2 : (0 : ZMod p) = 1 := congrArg U4.b1 h1
  exact zero_ne_one h2

/-- Concrete primitive record for any prime `p` and label length `m`, using the table reduction,
the 5-generator solvers, exact search, `uu = 5`, and `cap = capOf 1 p`. -/
noncomputable def tablePrims (p : ℕ) [Fact p.Prime] (m : ℕ) : Prims p m where
  red f := ⟨Law.pure (RedOut.done (tableList f)), 0, 0⟩
  W10 g := ⟨Law.pure (smallGenList g), 0, 0⟩
  W01 g := ⟨Law.pure (smallGenList g), 0, 0⟩
  W11 g := ⟨Law.pure (smallGenList g), 0, 0⟩
  qs := exactSearch
  uu := 5
  cap := capOf 1 p

/-- `tablePrims p m` satisfies `PrimsSpec` with `C = 1` for every prime `p ≥ 5`. -/
theorem tablePrims_spec {p : ℕ} [Fact p.Prime] {m : ℕ} (hp : 5 ≤ p) :
    PrimsSpec (tablePrims p m) 1 where
  w10 := smallGenSolver_spec
  w01 := smallGenSolver_spec
  w11 := smallGenSolver_spec
  hC := le_rfl
  qs := (UnitriHSP.tablePrims_spec (p := 5) (m := 0) le_rfl).qs
  cap := (capOf_bounds 1 le_rfl hp).1

/-- For every `p ≥ 5`, `6 * ell p ≤ 12 * lam p ^ (1 : ℝ)`. -/
theorem six_mul_ell_le {p : ℕ} [Fact p.Prime] (hp : 5 ≤ p) :
    ((6 * ell p : ℕ) : ℝ) ≤ 12 * lam p ^ (1 : ℝ) := by
  have hel := (ell_bounds hp).2
  rw [Real.rpow_one]
  push_cast
  linarith

/-- The table reduction satisfies `CitedR cm km 1 0` for any label-length parameters `cm, km`. -/
theorem nonvac_citedR_of (cm km : ℝ) : CitedR cm km 1 0 := by
  intro p _ _ m _
  refine ⟨fun f => ⟨Law.pure (RedOut.done (tableList f)), 0, 0⟩, ?_, ?_⟩
  · intro f
    simp only [Real.rpow_zero, mul_one]
    exact ⟨by norm_num, by norm_num⟩
  · intro f H hf
    exact table_red hf

/-- The 5-generator solver satisfies `CitedB cm km 5 0` for any label-length parameters `cm, km`. -/
theorem nonvac_citedB_of (cm km : ℝ) : CitedB cm km 5 0 := by
  intro p _ _ m _ u w _
  refine ⟨fun g => ⟨Law.pure (smallGenList g), 0, 0⟩, 5, by omega, ?_, ?_, ?_⟩
  · simp only [Real.rpow_zero, mul_one]; norm_num
  · intro g; exact ⟨by norm_num, by norm_num⟩
  · exact smallGenSolver_spec

/-- Explicit instance of `algBox_spec` for every prime `p ≥ 5`: with `m = 6 * ell p > 0`,
`injHide p` hiding `⊥`, and `tablePrims p m`, `algBox 1 1 unitPrim (tablePrims p m) (injHide p)`
has law `algLaw`, success probability at least `76 / 100`, and the explicit query and gate
bounds of `algBox_spec`. -/
theorem algBox_spec_nonvac_all (p : ℕ) [Fact p.Prime] (hp : 5 ≤ p) :
    let m := 6 * ell p
    0 < m ∧
    (m : ℝ) ≤ 12 * lam p ^ (1 : ℝ) ∧
    Hides (injHide p) ⊥ ∧
    injHide p (1 : U4 p) ≠ injHide p ⟨1, 0, 0, 0, 0, 0⟩ ∧
    PrimsSpec (tablePrims p m) 1 ∧
    (algBox 1 1 unitPrim (tablePrims p m) (injHide p)).law =
      algLaw (tablePrims p m) (injHide p) ∧
    76 / 100 ≤ (algLaw (tablePrims p m) (injHide p)).pr
      (fun L => Subgroup.closure {x | x ∈ L} = ⊥) ∧
    (algBox 1 1 unitPrim (tablePrims p m) (injHide p)).q ≤
      1 * lam p ^ (0 : ℝ) + 9 * (5 * lam p ^ (0 : ℝ)) * (15 * 1 * Real.sqrt p + 3) ∧
    (algBox 1 1 unitPrim (tablePrims p m) (injHide p)).g ≤
      1 * lam p ^ (0 : ℝ) + 3 * (5 * lam p ^ (0 : ℝ)) + 1 +
      9 * (5 * lam p ^ (0 : ℝ)) * Prim.vconst 1 1 (ell p : ℝ) m +
      (4 + 14 * 1) * (5 * lam p ^ (0 : ℝ)) * Prim.vconst 1 1 (ell p : ℝ) m *
        (15 * 1 * Real.sqrt p) := by
  intro m
  have hm_pos : 0 < m := by
    have h1 : 0 < ell p := Nat.clog_pos (by norm_num) (by omega)
    omega
  have hm_le : (m : ℝ) ≤ 12 * lam p ^ (1 : ℝ) := six_mul_ell_le hp
  have hspec : PrimsSpec (tablePrims p m) 1 := tablePrims_spec hp
  have hmain := algBox_spec_of_prims (p := p) (m := m) (cR := 1) (kR := 0) (cB := 5) (kB := 0)
    (C := 1) (cmul := 1) (cdm := 1) (cS := 1)
    (by norm_num) le_rfl le_rfl le_rfl unitPrim (tablePrims p m) hp hspec
    (fun _ => by simp only [tablePrims, Real.rpow_zero, mul_one]; exact ⟨by norm_num, by norm_num⟩)
    (fun g H hg => table_red hg)
    (by show 1 ≤ 5; omega)
    (by simp only [tablePrims, Real.rpow_zero, mul_one]; norm_num) rfl
    (injHide p) ⊥ (injHide_hides p)
  exact ⟨hm_pos, hm_le, injHide_hides p, injHide_not_const p, hspec,
    hmain.1, hmain.2.1, hmain.2.2.1, hmain.2.2.2⟩

/-- Simultaneous instantiation of `CitedR 12 1 1 0`, `CitedB 12 1 5 0`, `CitedQ 1`, and
`U03F.algBox_spec` for every prime `p ≥ 5` on `m = 6 * ell p` and `injHide p` hiding `⊥`. -/
theorem algBox_spec_cited_all :
    CitedR 12 1 1 0 ∧ CitedB 12 1 5 0 ∧ CitedQ 1 ∧
    ∃ P : ∀ (p : ℕ) [Fact p.Prime] (m : ℕ), Prims p m,
      ∀ (p : ℕ) [Fact p.Prime], 5 ≤ p →
        let m := 6 * ell p
        0 < m ∧
        Hides (injHide p) ⊥ ∧
        PrimsSpec (P p m) 1 ∧
        (algBox 1 1 unitPrim (P p m) (injHide p)).law = algLaw (P p m) (injHide p) ∧
        76 / 100 ≤ (algLaw (P p m) (injHide p)).pr
          (fun L => Subgroup.closure {x | x ∈ L} = ⊥) ∧
        (algBox 1 1 unitPrim (P p m) (injHide p)).q ≤
          1 * lam p ^ (0 : ℝ) + 9 * (5 * lam p ^ (0 : ℝ)) * (15 * 1 * Real.sqrt p + 3) ∧
        (algBox 1 1 unitPrim (P p m) (injHide p)).g ≤
          1 * lam p ^ (0 : ℝ) + 3 * (5 * lam p ^ (0 : ℝ)) + 1 +
          9 * (5 * lam p ^ (0 : ℝ)) * Prim.vconst 1 1 (ell p : ℝ) m +
          (4 + 14 * 1) * (5 * lam p ^ (0 : ℝ)) * Prim.vconst 1 1 (ell p : ℝ) m *
            (15 * 1 * Real.sqrt p) := by
  refine ⟨nonvac_citedR_of 12 1, nonvac_citedB_of 12 1, nonvac_citedQ, ?_⟩
  obtain ⟨P, hP⟩ := algBox_spec 12 1 1 0 5 0 1 1 1 1
    (by norm_num) (by norm_num) (by norm_num) le_rfl (by norm_num) le_rfl
    le_rfl le_rfl le_rfl unitPrim (nonvac_citedR_of 12 1) (nonvac_citedB_of 12 1) nonvac_citedQ
  refine ⟨P, fun p _ hp => ?_⟩
  intro m
  have hm_pos : 0 < m := by
    have h1 : 0 < ell p := Nat.clog_pos (by norm_num) (by omega)
    omega
  obtain ⟨hspec, -, -, hmain⟩ := hP p hp m (six_mul_ell_le hp)
  obtain ⟨hlaw, hpr, hq, hg⟩ := hmain (injHide p) ⊥ (injHide_hides p)
  exact ⟨hm_pos, injHide_hides p, hspec, hlaw, hpr, hq, hg⟩

/-! ### Explicit cap violation at `p = 7` and polynomial bound with `κ = 2` -/

/-- `ell 7 = 3`. -/
theorem ell_seven : ell 7 = 3 := by
  unfold ell
  have h1 : Nat.clog 2 7 ≤ 3 := (Nat.clog_le_iff_le_pow (by norm_num)).mpr (by norm_num)
  have h2 : 2 < Nat.clog 2 7 := (Nat.lt_clog_iff_pow_lt (by norm_num)).mpr (by norm_num)
  omega

/-- Explicit arithmetic at `p = 7`, `m = 6 * ell 7 = 18`: replacing `cap` in `tablePrims 7 m` by
`100` preserves `PrimsSpec`, fixes the declared query count at `4635`, and violates the explicit
query bound `1 * lam 7 ^ 0 + 9 * (5 * lam 7 ^ 0) * (15 * 1 * √7 + 3) ≤ 2161`. -/
theorem algBox_cap_fail_7 :
    let m := 6 * ell 7
    let f := injHide 7
    let P_bad : Prims 7 m := { tablePrims 7 m with cap := 100 }
    let qBound : ℝ :=
      1 * lam 7 ^ (0 : ℝ) + 9 * (5 * lam 7 ^ (0 : ℝ)) * (15 * 1 * Real.sqrt 7 + 3)
    m = 18 ∧
    Hides f ⊥ ∧
    PrimsSpec (tablePrims 7 m) 1 ∧
    (algBox 1 1 unitPrim (tablePrims 7 m) f).q ≤ qBound ∧
    PrimsSpec P_bad 1 ∧
    (algBox 1 1 unitPrim P_bad f).q = 4635 ∧
    ¬ ((algBox 1 1 unitPrim P_bad f).q ≤ qBound) := by
  intro m f P_bad qBound
  have hm18 : m = 18 := by rw [show m = 6 * ell 7 from rfl, ell_seven]
  obtain ⟨-, -, -, -, hgood_spec, -, -, hgood_q, -⟩ := algBox_spec_nonvac_all 7 (by omega)
  have hbad_spec : PrimsSpec P_bad 1 :=
    { w10 := hgood_spec.w10
      w01 := hgood_spec.w01
      w11 := hgood_spec.w11
      hC := le_rfl
      qs := hgood_spec.qs
      cap := by
        show 10 * (1 * Real.sqrt (27 * ((7 : ℕ) : ℝ) / 13)) ≤ 100
        have hsqrt : Real.sqrt (27 * ((7 : ℕ) : ℝ) / 13) ≤ 10 := by
          rw [Real.sqrt_le_left (by norm_num)]
          norm_num
        linarith }
  have hbad_q : (algBox 1 1 unitPrim P_bad f).q = 4635 := by
    simp only [algBox, P_bad, tablePrims]
    norm_num
  have hbound_le : qBound ≤ 2161 := by
    have hsqrt7 : Real.sqrt 7 ≤ 3 := by
      rw [Real.sqrt_le_left (by norm_num)]
      norm_num
    simp only [qBound, Real.rpow_zero, mul_one]
    linarith
  have hgood_q' : (algBox 1 1 unitPrim (tablePrims 7 m) f).q ≤ qBound := by
    simpa only [qBound, Nat.cast_ofNat] using hgood_q
  refine ⟨hm18, injHide_hides 7, hgood_spec, hgood_q', hbad_spec, hbad_q, ?_⟩
  linarith

/-- Explicit polynomial-bound instance of Theorem 1 for every prime `p ≥ 5`: on `injHide p`
hiding `⊥` with `m = 6 * ell p > 0`, `algBox` achieves success probability at least `76 / 100`
with declared query and gate counts at most `240000 * √p * lam p ^ (2 : ℝ)`. -/
theorem theorem1_hsp_nonvac (p : ℕ) [Fact p.Prime] (hp : 5 ≤ p) :
    let m := 6 * ell p
    0 < m ∧
    Hides (injHide p) ⊥ ∧
    injHide p (1 : U4 p) ≠ injHide p ⟨1, 0, 0, 0, 0, 0⟩ ∧
    (algBox 1 1 unitPrim (tablePrims p m) (injHide p)).law =
      algLaw (tablePrims p m) (injHide p) ∧
    76 / 100 ≤ (algLaw (tablePrims p m) (injHide p)).pr
      (fun L => Subgroup.closure {x | x ∈ L} = ⊥) ∧
    (algBox 1 1 unitPrim (tablePrims p m) (injHide p)).q ≤
      240000 * Real.sqrt p * lam p ^ (2 : ℝ) ∧
    (algBox 1 1 unitPrim (tablePrims p m) (injHide p)).g ≤
      240000 * Real.sqrt p * lam p ^ (2 : ℝ) := by
  intro m
  obtain ⟨hm_pos, -, hhid, hnc, -, hlaw, hpr, hq, hg⟩ := algBox_spec_nonvac_all p hp
  have hlam : 1 ≤ lam p := lam_ge_one hp
  have hel := ell_bounds hp
  have hpR : (5 : ℝ) ≤ p := by exact_mod_cast hp
  have hs : 1 ≤ Real.sqrt p := Real.one_le_sqrt.mpr (by linarith)
  have hL2_eq : lam p ^ (2 : ℝ) = lam p ^ 2 := by
    rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  have hL2 : 1 ≤ lam p ^ 2 := by nlinarith
  have hm_cast : (m : ℝ) = 6 * (ell p : ℝ) := by
    show ((6 * ell p : ℕ) : ℝ) = 6 * (ell p : ℝ)
    push_cast
    rfl
  have hv_le : Prim.vconst 1 1 (ell p : ℝ) m ≤ 172 * lam p ^ 2 := by
    unfold Prim.vconst
    rw [hm_cast]
    have hell2 : (ell p : ℝ) ^ 2 ≤ 4 * lam p ^ 2 := by nlinarith
    have hL_le : lam p ≤ lam p ^ 2 := by nlinarith
    nlinarith
  have hv0 : 0 ≤ Prim.vconst 1 1 (ell p : ℝ) m := by
    unfold Prim.vconst
    have : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    nlinarith [hel.1]
  have hq' : (algBox 1 1 unitPrim (tablePrims p m) (injHide p)).q ≤
      240000 * Real.sqrt p * lam p ^ (2 : ℝ) := by
    rw [hL2_eq]
    simp only [Real.rpow_zero, mul_one] at hq
    nlinarith
  have hg' : (algBox 1 1 unitPrim (tablePrims p m) (injHide p)).g ≤
      240000 * Real.sqrt p * lam p ^ (2 : ℝ) := by
    rw [hL2_eq]
    simp only [Real.rpow_zero, mul_one] at hg
    have hvs : Prim.vconst 1 1 (ell p : ℝ) m * Real.sqrt p ≤ 172 * lam p ^ 2 * Real.sqrt p :=
      mul_le_mul_of_nonneg_right hv_le (by linarith)
    nlinarith
  exact ⟨hm_pos, hhid, hnc, hlaw, hpr, hq', hg'⟩

/-! ### Separated reduction hypothesis `HSPReductionS` -/

/-- Reduction of [1, Proposition 2 with Section 4.4 and Propositions 3, 5, 6, 7, 8]:
given solvers for `F_p⁴ ⋊ Z_p` and the order `p⁵` Heisenberg group of cost at most `Bs`,
the reduction outputs a valid residual stage with probability at least `9 / 10` and cost at
most `Br + k * Bs`, separating its own overhead `Br` from `k` solver calls. -/
def HSPReductionS {p : ℕ} [Fact p.Prime] {S : Type}
    (red : Reduction p S) (Br : ℝ) (k : ℕ) : Prop :=
  ∀ a b Bs, HSP_FpmZp a Bs → HSP_Heisenberg b Bs → ∀ f H, Hides f H →
    (red a b f).cost ≤ Br + (k : ℝ) * Bs ∧ 9 / 10 ≤ (red a b f).prob (ValidStage H)

/-- `HSPReductionS red Br k` implies `HSPReduction red B` whenever `Br + k * B ≤ B`. -/
theorem HSPReduction_of_S {p : ℕ} [Fact p.Prime] {S : Type}
    {red : Reduction p S} {Br B : ℝ} {k : ℕ}
    (hS : HSPReductionS red Br k) (hle : Br + (k : ℝ) * B ≤ B) :
    HSPReduction red B := by
  intro a b ha hb f H hf
  obtain ⟨hc, hp⟩ := hS a b B ha hb f H hf
  exact ⟨hc.trans hle, hp⟩

/-- With a separate target budget `B'` satisfying `Br + k * B ≤ B'`, `HSPReductionS red Br k`
bounds the reduction cost by `B'` on solvers of budget `B`. -/
theorem HSPReduction_of_S_split {p : ℕ} [Fact p.Prime] {S : Type}
    {red : Reduction p S} {Br B B' : ℝ} {k : ℕ}
    (hS : HSPReductionS red Br k) (hle : Br + (k : ℝ) * B ≤ B') :
    ∀ a b, HSP_FpmZp a B → HSP_Heisenberg b B → ∀ f H, Hides f H →
      (red a b f).cost ≤ B' ∧ 9 / 10 ≤ (red a b f).prob (ValidStage H) := by
  intro a b ha hb f H hf
  obtain ⟨hc, hp⟩ := hS a b B ha hb f H hf
  exact ⟨hc.trans hle, hp⟩

/-- For nonnegative overhead `0 ≤ Br` and positive solver budget `0 < B`, the shared-budget
inequality `Br + k * B ≤ B` holds if and only if `(k = 0 ∧ Br ≤ B) ∨ (k = 1 ∧ Br = 0)`. -/
theorem budget_condition_iff {Br B : ℝ} {k : ℕ} (hBr : 0 ≤ Br) (hB : 0 < B) :
    Br + (k : ℝ) * B ≤ B ↔ (k = 0 ∧ Br ≤ B) ∨ (k = 1 ∧ Br = 0) := by
  constructor
  · intro h
    cases k with
    | zero =>
      left
      simp only [Nat.cast_zero, zero_mul, add_zero] at h
      exact ⟨rfl, h⟩
    | succ k' =>
      cases k' with
      | zero =>
        right
        change Br + ((1 : ℕ) : ℝ) * B ≤ B at h
        rw [Nat.cast_one, one_mul] at h
        exact ⟨rfl, by linarith⟩
      | succ k'' =>
        have hk : (2 : ℝ) ≤ ((Nat.succ (Nat.succ k'') : ℕ) : ℝ) := by
          exact_mod_cast (show 2 ≤ Nat.succ (Nat.succ k'') by omega)
        have hmul : 2 * B ≤ ((Nat.succ (Nat.succ k'') : ℕ) : ℝ) * B :=
          mul_le_mul_of_nonneg_right hk hB.le
        linarith
  · rintro (⟨rfl, hle⟩ | ⟨rfl, rfl⟩)
    · simp only [Nat.cast_zero, zero_mul, add_zero]; exact hle
    · simp only [Nat.cast_one, one_mul, zero_add, le_rfl]

/-- Total cost bound for `algorithm` under `HSPReductionS` and `BBHT_unknown`. -/
theorem algorithm_cost_S {p : ℕ} [Fact p.Prime] {S : Type}
    {red : Reduction p S} {a b : Solver p S} {amp : Amplifier p}
    {Br Bs C : ℝ} {k : ℕ} {E : ℕ → ℕ → ℝ}
    (hr : HSPReductionS red Br k) (ha : HSP_FpmZp a Bs)
    (hb : HSP_Heisenberg b Bs) (hamp : BBHT_unknown amp C E)
    {f : U4 p → S} {H : Subgroup (U4 p)} (hf : Hides f H) :
    (algorithm red a b amp Bs f).cost ≤
      (Br + (k : ℝ) * Bs) + (E (p - 1) 1 * (2 * Bs) + 2 * Bs) := by
  have hBs : 0 ≤ Bs := (Prog.nonneg _).trans (hb (fun x => f x.val)).1
  have hred := (hr a b Bs ha hb f H hf).1
  exact Prog.cost_bind _ _ hred (finish_cost ha hamp hBs)

/-! ### Amplification with preparation and reflection overhead `BBHT_src` -/

/-- Amplitude amplification with unknown success probability [4, Theorem 3]: each application of
`A` or `A⁻¹` charges both the test cost `D` and the per-iteration overhead `R` for state
preparation over the `p - 1` candidates and the two reflections (gates `O(log p)`). -/
def BBHT_src {p : ℕ} [Fact p.Prime] (amp : Amplifier p) (C : ℝ) (E : ℕ → ℕ → ℝ) (R : ℝ) : Prop :=
  (∀ N M : ℕ, 1 ≤ M → M ≤ N → E N M ≤ C * Real.sqrt ((N : ℝ) / M)) ∧
  (∀ (test : (ZMod p)ˣ → Prog Bool) (D : ℝ), 0 ≤ D → (∀ r, (test r).cost ≤ D) →
    (amp test).cost ≤ E (Fintype.card (ZMod p)ˣ) 1 * (D + R)) ∧
  ∀ test target, Reliable test target → 9 / 10 ≤ (amp test).prob (· = target)

/-- Setting `R = 0` in `BBHT_src` implies `BBHT_unknown`. -/
theorem BBHT_unknown_of_src {p : ℕ} [Fact p.Prime] {amp : Amplifier p} {C : ℝ}
    {E : ℕ → ℕ → ℝ} (h : BBHT_src amp C E 0) : BBHT_unknown amp C E := by
  refine ⟨h.1, ?_, h.2.2⟩
  intro test D hD hcost
  simpa only [add_zero] using h.2.1 test D hD hcost

/-- `BBHT_src` at `R = 0` is equivalent to `BBHT_unknown`. -/
theorem BBHT_src_zero_iff {p : ℕ} [Fact p.Prime] {amp : Amplifier p} {C : ℝ}
    {E : ℕ → ℕ → ℝ} : BBHT_src amp C E 0 ↔ BBHT_unknown amp C E := by
  constructor
  · exact BBHT_unknown_of_src
  · intro h
    refine ⟨h.1, ?_, h.2.2⟩
    intro test D hD hcost
    simpa only [add_zero] using h.2.1 test D hD hcost

/-- At `p = 5`, `Five.amplify` satisfies `BBHT_src` with `C = 4`, `E = Five.calls`, and
explicit positive overhead `R = 1`. -/
theorem amplify_BBHT_src_five : BBHT_src Five.amplify 4 Five.calls 1 := by
  refine ⟨Five.amplify_valid.1, ?_, Five.amplify_valid.2.2⟩
  intro test D hD hcost
  have h0 := Five.amplify_valid.2.1 test D hD hcost
  have hE0 : 0 ≤ Five.calls (Fintype.card (ZMod 5)ˣ) 1 := by
    unfold Five.calls
    positivity
  have hle : Five.calls (Fintype.card (ZMod 5)ˣ) 1 * D ≤
      Five.calls (Fintype.card (ZMod 5)ˣ) 1 * (D + 1) :=
    mul_le_mul_of_nonneg_left (by linarith) hE0
  exact h0.trans hle

/-- An amplifier at `p = 5` that charges a fixed additive state-preparation and reflection
overhead `rCost` on top of the test queries. -/
noncomputable def amplifyWithOverhead (rCost : ℝ) : Amplifier 5 := fun test =>
  (Prog.point (Five.select test)).post id ((∑ r, (test r).cost) + rCost)

/-- `amplifyWithOverhead 1` satisfies `BBHT_src` with `C = 4`, `E = Five.calls`, `R = 1`,
while `BBHT_src (amplifyWithOverhead 1) C E 0` is false for every `C` and `E` on a zero-cost
test. -/
theorem amplifyWithOverhead_spec :
    BBHT_src (amplifyWithOverhead 1) 4 Five.calls 1 ∧
    ∀ C E, ¬ BBHT_src (amplifyWithOverhead 1) C E 0 := by
  constructor
  · refine ⟨fun _ _ _ _ => le_rfl, ?_, ?_⟩
    · intro test D hD hc
      have hsum : (∑ r, (test r).cost) ≤ ∑ _r : (ZMod 5)ˣ, D :=
        Finset.sum_le_sum (fun r _ => hc r)
      rw [Finset.sum_const, Finset.card_univ, candidate_count, nsmul_eq_mul] at hsum
      have h4 : Real.sqrt 4 = 2 := by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
      change 0 + max ((∑ r, (test r).cost) + 1) 0 ≤ _
      rw [zero_add, candidate_count]
      apply max_le
      · norm_num [Five.calls, h4] at hsum ⊢
        linarith
      · unfold Five.calls
        positivity
    · intro test target ht
      simp [amplifyWithOverhead, Prog.prob, Prog.post, Prog.point, Five.select_eq ht]
      norm_num
  · intro C E h
    have h0 := h.2.1 (fun _ => Prog.point false) 0 le_rfl (fun _ => le_rfl)
    have hcost : (amplifyWithOverhead 1 (fun _ => Prog.point false)).cost = 1 := by
      change 0 + max ((∑ _r : (ZMod 5)ˣ, (0 : ℝ)) + 1) 0 = 1
      simp only [Finset.sum_const_zero]
      norm_num
    rw [hcost] at h0
    norm_num at h0

/-! ### Main theorem `unitriangular_hsp_src` and `p = 5` instances -/

/-- Success probability of the finishing stage under `BBHT_src`. -/
theorem finish_success_src {p : ℕ} [Fact p.Prime] {S : Type}
    {a : Solver p S} {amp : Amplifier p} {Bs C R : ℝ} {E : ℕ → ℕ → ℝ}
    (hp : 5 ≤ p) (ha : HSP_FpmZp a Bs) (hamp : BBHT_src amp C E R)
    {H : Subgroup (U4 p)} (stage : Stage p S) (hs : ValidStage H stage) :
    81 / 100 ≤ (finish a amp Bs stage).prob (· = H) := by
  cases stage with
  | done L =>
    change L = H at hs
    change 81 / 100 ≤ (Prog.point L).prob (· = H)
    rw [Prog.prob_point (P := fun x => x = H) hs]
    norm_num
  | search f K decode =>
    obtain ⟨T, hf, hr, hd⟩ := hs
    obtain ⟨t, ht, hrec⟩ := correct_choice hp hr
    have ham := hamp.2.2 _ _ (trial_reliable ha hf ht)
    rw [show (81 : ℝ) / 100 = 9 / 10 * (9 / 10) by norm_num]
    refine Prog.prob_bind _ (recover a Bs f K decode) (· = t) (· = H) (by norm_num) ham ?_
    intro y hy
    subst y
    cases t with
    | none =>
      change K = T at hrec
      change 9 / 10 ≤ (Prog.point (decode K)).prob (· = H)
      rw [hrec, Prog.prob_point (P := fun x => x = H) hd]
      norm_num
    | some r =>
      change T ≤ line r at hrec
      refine (runAt_success ha hf r).trans ?_
      apply Prog.prob_post
      rintro _ rfl
      rw [output_correct hrec, hd]

/-- Success probability of `algorithm` under `HSPReductionS` and `BBHT_src`. -/
theorem algorithm_success_src {p : ℕ} [Fact p.Prime] {S : Type}
    {red : Reduction p S} {a b : Solver p S} {amp : Amplifier p}
    {Br Bs C R : ℝ} {k : ℕ} {E : ℕ → ℕ → ℝ}
    (hp : 5 ≤ p) (hr : HSPReductionS red Br k) (ha : HSP_FpmZp a Bs)
    (hb : HSP_Heisenberg b Bs) (hamp : BBHT_src amp C E R)
    {f : U4 p → S} {H : Subgroup (U4 p)} (hf : Hides f H) :
    2 / 3 ≤ (algorithm red a b amp Bs f).prob (· = H) := by
  have hstage := (hr a b Bs ha hb f H hf).2
  exact le_trans (show (2 : ℝ) / 3 ≤ 81 / 100 * (9 / 10) by norm_num)
    (Prog.prob_bind _ (finish a amp Bs) (ValidStage H) (· = H) (by norm_num)
      hstage (finish_success_src hp ha hamp))

/-- Expected cost bound of the finishing stage under `BBHT_src`. -/
theorem finish_cost_src {p : ℕ} [Fact p.Prime] {S : Type}
    {a : Solver p S} {amp : Amplifier p} {Bs C R : ℝ} {E : ℕ → ℕ → ℝ}
    (ha : HSP_FpmZp a Bs) (hamp : BBHT_src amp C E R)
    (hBs : 0 ≤ Bs) (stage : Stage p S) :
    (finish a amp Bs stage).cost ≤ E (p - 1) 1 * (2 * Bs + R) + 2 * Bs := by
  have hcap : ∀ test : (ZMod p)ˣ → Prog Bool, (∀ r, (test r).cost ≤ 2 * Bs) →
      (amp test).cost ≤ E (p - 1) 1 * (2 * Bs + R) := by
    intro test htest
    simpa only [candidate_count] using hamp.2.1 test (2 * Bs) (by positivity) htest
  cases stage with
  | done L =>
    have h := hcap (fun _ => Prog.point false) (fun _ => show (0 : ℝ) ≤ 2 * Bs by positivity)
    exact add_nonneg ((Prog.nonneg _).trans h) (by positivity)
  | search f K decode =>
    have hrun : ∀ r, (runAt a f r).cost ≤ Bs :=
      fun r => (ha _ (line_split 1) (restrictOracle f r)).1
    refine Prog.cost_bind (amp (trial a Bs f K)) (recover a Bs f K decode)
      (hcap (trial a Bs f K) ?_) ?_
    · intro r
      exact Prog.cost_post _ _ (hrun r)
    · intro t
      cases t with
      | none => change (0 : ℝ) ≤ 2 * Bs; positivity
      | some r => exact Prog.cost_post _ _ (hrun r)

/-- Total cost bound of `algorithm` under `HSPReductionS` and `BBHT_src`. -/
theorem algorithm_cost_src {p : ℕ} [Fact p.Prime] {S : Type}
    {red : Reduction p S} {a b : Solver p S} {amp : Amplifier p}
    {Br Bs C R : ℝ} {k : ℕ} {E : ℕ → ℕ → ℝ}
    (hr : HSPReductionS red Br k) (ha : HSP_FpmZp a Bs)
    (hb : HSP_Heisenberg b Bs) (hamp : BBHT_src amp C E R)
    {f : U4 p → S} {H : Subgroup (U4 p)} (hf : Hides f H) :
    (algorithm red a b amp Bs f).cost ≤
      (Br + (k : ℝ) * Bs) + (E (p - 1) 1 * (2 * Bs + R) + 2 * Bs) := by
  have hBs : 0 ≤ Bs := (Prog.nonneg _).trans (hb (fun x => f x.val)).1
  have hred := (hr a b Bs ha hb f H hf).1
  exact Prog.cost_bind _ _ hred (finish_cost_src ha hamp hBs)

/-- Theorem 1 with separated reduction overhead `Br`, `k` solver calls, solver budget `Bs`, and
amplification per-iteration overhead `R`: if `Br`, `Bs`, and `R` are each at most
`c₀ * (log p) ^ k₀`, the algorithm recovers `H` with probability at least `2 / 3` and total
cost at most `(3 * C + k + 3) * c₀ * √p * (log p) ^ k₀`. -/
theorem unitriangular_hsp_src {p : ℕ} [Fact p.Prime] {S : Type}
    {red : Reduction p S} {a b : Solver p S} {amp : Amplifier p}
    {Br Bs C R : ℝ} {k : ℕ} {E : ℕ → ℕ → ℝ}
    (hp : 5 ≤ p) (c₀ k₀ : ℝ) (hC : 0 ≤ C) (hc₀ : 0 ≤ c₀)
    (hr : HSPReductionS red Br k)
    (ha : HSP_FpmZp a Bs)
    (hb : HSP_Heisenberg b Bs)
    (hamp : BBHT_src amp C E R)
    (hBr : Br ≤ c₀ * Real.log p ^ k₀)
    (hBs : Bs ≤ c₀ * Real.log p ^ k₀)
    (hR : R ≤ c₀ * Real.log p ^ k₀)
    (f : U4 p → S) (H : Subgroup (U4 p)) (hf : Hides f H) :
    let alg := algorithm red a b amp Bs f
    2 / 3 ≤ alg.prob (· = H) ∧
    alg.cost ≤ (3 * C + (k : ℝ) + 3) * c₀ * Real.sqrt p * Real.log p ^ k₀ := by
  refine ⟨algorithm_success_src hp hr ha hb hamp hf, (algorithm_cost_src hr ha hb hamp hf).trans ?_⟩
  have hE0 : 0 ≤ E (p - 1) 1 := by
    have hD : (0 : ℝ) ≤ max 0 (1 - R) := le_max_left _ _
    have hDR : (1 : ℝ) ≤ max 0 (1 - R) + R := by linarith [le_max_right (0 : ℝ) (1 - R)]
    have hamp0 := hamp.2.1 (fun _ => Prog.point false) (max 0 (1 - R)) hD (fun _ => hD)
    rw [candidate_count] at hamp0
    have hnn : 0 ≤ E (p - 1) 1 * (max 0 (1 - R) + R) := (Prog.nonneg _).trans hamp0
    rcases lt_or_ge (E (p - 1) 1) 0 with hlt | hge
    · linarith [mul_neg_of_neg_of_pos hlt (by linarith : (0 : ℝ) < max 0 (1 - R) + R)]
    · exact hge
  set B0 : ℝ := c₀ * Real.log p ^ k₀
  have hp1 : 1 ≤ (p : ℝ) := by exact_mod_cast (show 1 ≤ p by omega)
  have hB0 : 0 ≤ B0 := mul_nonneg hc₀ (Real.rpow_nonneg (Real.log_nonneg hp1) k₀)
  have hE_mul : E (p - 1) 1 * (2 * Bs + R) ≤ 3 * (E (p - 1) 1 * B0) := by
    have h1 : E (p - 1) 1 * (2 * Bs + R) ≤ E (p - 1) 1 * (3 * B0) :=
      mul_le_mul_of_nonneg_left (by linarith) hE0
    linarith
  have htot := hsp_total_cost C c₀ k₀ hC hc₀ E hamp.1 p hp
  have hroot : B0 ≤ B0 * Real.sqrt p := by
    have := mul_le_mul_of_nonneg_left (Real.one_le_sqrt.mpr hp1) hB0
    simpa only [mul_one] using this
  have hkB : (k : ℝ) * Bs ≤ (k : ℝ) * B0 :=
    mul_le_mul_of_nonneg_left hBs (Nat.cast_nonneg k)
  have hkroot : (k : ℝ) * B0 ≤ (k : ℝ) * (B0 * Real.sqrt p) :=
    mul_le_mul_of_nonneg_left hroot (Nat.cast_nonneg k)
  calc (Br + (k : ℝ) * Bs) + (E (p - 1) 1 * (2 * Bs + R) + 2 * Bs)
      ≤ (B0 + (k : ℝ) * B0) + (3 * (E (p - 1) 1 * B0) + 2 * B0) := by linarith
    _ ≤ ((k : ℝ) + 3) * (B0 * Real.sqrt p) + 3 * (C * c₀ * Real.sqrt p * Real.log p ^ k₀) := by
      have : (B0 + (k : ℝ) * B0) + 2 * B0 ≤ ((k : ℝ) + 3) * (B0 * Real.sqrt p) := by linarith
      linarith
    _ = (3 * C + (k : ℝ) + 3) * c₀ * Real.sqrt p * Real.log p ^ k₀ := by
      simp only [B0]; ring

/-- Zero-overhead table reduction at `p = 5`. -/
noncomputable def reduction0 {S : Type} : Reduction 5 S := fun _ _ f =>
  Prog.point (Five.stageFor f (Five.fiber ⊤ (fun x => f x.val)))

/-- `reduction0` satisfies `HSPReductionS` with overhead `0` and `0` solver calls. -/
theorem reduction0_valid {S : Type} : HSPReductionS (reduction0 (S := S)) 0 0 := by
  intro _ _ _ _ _ f H hf
  have ho : HidesOn ⊤ (fun x => f x.val) H := ⟨le_top, fun x y => hf x.val y.val⟩
  have hv : ValidStage H (Five.stageFor f H) := by
    unfold Five.stageFor
    split
    next h => exact ⟨H, hf, h, rfl⟩
    next => rfl
  constructor
  · simp [reduction0, Prog.point]
  · simp [reduction0, Prog.point, Prog.prob, Five.fiber_eq ho, hv]
    norm_num

/-- A reduction at `p = 5` that invokes the Heisenberg solver once and then outputs the same
stage as `Five.reduction` (carrying own overhead `5 ^ 6`). -/
noncomputable def redCall {S : Type} : Reduction 5 S := fun a b f =>
  (b (heisenberg 5) (fun x => f x.val)).bind fun _ => Five.reduction a b f

/-- `redCall` satisfies `HSPReductionS` with overhead `5 ^ 6` and `1` solver call. -/
theorem redCall_valid {S : Type} : HSPReductionS (redCall (S := S)) (5 ^ 6) 1 := by
  intro a b Bs _ hb f H hf
  have hcost_red : (Five.reduction a b f).cost = 5 ^ 6 := by
    norm_num [Five.reduction, Prog.post, Prog.point]
  have hprob_red : 9 / 10 ≤ (Five.reduction a b f).prob (ValidStage H) :=
    (Five.reduction_valid (S := S) Five.table Five.table
      (fun A _ => Five.table_solves A) (Five.table_solves _) f H hf).2
  constructor
  · change (b (heisenberg 5) (fun x => f x.val)).cost +
      (b (heisenberg 5) (fun x => f x.val)).avg (fun _ => (Five.reduction a b f).cost) ≤
      5 ^ 6 + ((1 : ℕ) : ℝ) * Bs
    rw [Prog.const, hcost_red, Nat.cast_one, one_mul]
    linarith [(hb (fun x => f x.val)).1]
  · change 9 / 10 ≤ (b (heisenberg 5) (fun x => f x.val)).avg
      (fun _ => (Five.reduction a b f).prob (ValidStage H))
    rw [Prog.const]
    exact hprob_red

/-- `redCall` violates the shared-budget hypothesis `HSPReduction redCall (5 ^ 6)`:
when invoked with `Five.table` (cost `5 ^ 6`), its cost is `2 * 5 ^ 6 > 5 ^ 6`. -/
theorem redCall_fails_old :
    (redCall Five.table Five.table Five.oracle).cost = 2 * (5 : ℝ) ^ 6 ∧
    ¬ HSPReduction (redCall (S := Five.Labels)) (5 ^ 6) := by
  have hcost : (redCall Five.table Five.table Five.oracle).cost = 2 * (5 : ℝ) ^ 6 := by
    change (Five.table (heisenberg 5) (fun x => Five.oracle x.val)).cost +
      (Five.table (heisenberg 5) (fun x => Five.oracle x.val)).avg
        (fun _ => (Five.reduction Five.table Five.table Five.oracle).cost) = _
    rw [Prog.const]
    norm_num [Five.table, Five.reduction, Prog.post, Prog.point]
  refine ⟨hcost, ?_⟩
  intro hOld
  have h := (hOld Five.table Five.table (fun A _ => Five.table_solves A)
    (Five.table_solves _) Five.oracle Five.hidden Five.hides).1
  rw [hcost] at h
  norm_num at h

/-- Explicit `p = 5` instance of `unitriangular_hsp_src` on `Five.oracle` hiding `Five.hidden`,
together with the separation witnessed by `redCall` (which satisfies `HSPReductionS` with
`Br = 5 ^ 6`, `k = 1`, and violates `HSPReduction` at budget `5 ^ 6`). -/
theorem unitriangular_hsp_src_content :
    HSPReductionS (reduction0 (S := Five.Labels)) 0 0 ∧
    HSP_FpmZp (Five.table (S := Five.Labels)) (5 ^ 6) ∧
    HSP_Heisenberg (Five.table (S := Five.Labels)) (5 ^ 6) ∧
    BBHT_src Five.amplify 4 Five.calls 1 ∧
    Hides Five.oracle Five.hidden ∧
    2 / 3 ≤ (algorithm reduction0 Five.table Five.table Five.amplify (5 ^ 6) Five.oracle).prob
      (· = Five.hidden) ∧
    (algorithm reduction0 Five.table Five.table Five.amplify (5 ^ 6) Five.oracle).cost ≤
      (3 * 4 + (0 : ℝ) + 3) * (5 ^ 6) * Real.sqrt 5 * Real.log 5 ^ (0 : ℝ) ∧
    HSPReductionS (redCall (S := Five.Labels)) (5 ^ 6) 1 ∧
    (redCall Five.table Five.table Five.oracle).cost = 2 * (5 : ℝ) ^ 6 ∧
    ¬ HSPReduction (redCall (S := Five.Labels)) (5 ^ 6) := by
  have hmain := unitriangular_hsp_src (p := 5) (S := Five.Labels)
    (red := reduction0) (a := Five.table) (b := Five.table) (amp := Five.amplify)
    (Br := 0) (Bs := 5 ^ 6) (C := 4) (R := 1) (k := 0) (E := Five.calls)
    le_rfl (5 ^ 6) 0 (by norm_num) (by norm_num)
    reduction0_valid (fun A _ => Five.table_solves A) (Five.table_solves _)
    amplify_BBHT_src_five
    (by simp only [Real.rpow_zero, mul_one]; norm_num)
    (by simp only [Real.rpow_zero, mul_one]; norm_num)
    (by simp only [Real.rpow_zero, mul_one]; norm_num)
    Five.oracle Five.hidden Five.hides
  exact ⟨reduction0_valid, fun A _ => Five.table_solves A, Five.table_solves _,
    amplify_BBHT_src_five, Five.hides, hmain.1,
    by simpa only [Nat.cast_zero, Nat.cast_ofNat] using hmain.2,
    redCall_valid, redCall_fails_old.1, redCall_fails_old.2⟩

end U03Q
