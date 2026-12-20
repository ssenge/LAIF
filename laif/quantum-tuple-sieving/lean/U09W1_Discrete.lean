import Mathlib
import TupE
/-! # Discrete operation counts for the nested search programs

For a family `g d N S c` of search costs (dimension `d`, `N` candidates, `S` marked elements, check cost `c`)
the discrete cost `Prog.costD g d P` of a program `P` is defined by: `pre c` costs `2^(c d)`, a search costs
`g d (2^(n d)) (2^(s d)) (cost of the check)`, sequential composition adds, and `l` repetitions cost
`ceil (2^(l d))` times the cost of the body.

`GroverD g` is the cost bound for finding all marked elements (named hypothesis). `costD_le_exp` shows that
`Prog.cost M0` is the exponent of this count up to `2^(eps d)`.

A search always costs at least one operation: the bound `GroverD` constrains `g` only from above, and the
nested checks need `1 <= costD`, so the lower bound `GroverPos g` is a second named hypothesis. Without it the
bookkeeping statement is false (see `no_lower_bound_counterexample`). -/
namespace U09W1

open TupE Filter

/-- Discrete cost of a program for the search cost family `g`. -/
noncomputable def _root_.TupE.Prog.costD (g : ℕ → ℝ → ℝ → ℝ → ℝ) (d : ℕ) : TupE.Prog → ℝ
  | .pre c => (2 : ℝ) ^ (c * (d : ℝ))
  | .grover n s q => g d ((2 : ℝ) ^ (n * (d : ℝ))) ((2 : ℝ) ^ (s * (d : ℝ))) (TupE.Prog.costD g d q)
  | .seq a b => TupE.Prog.costD g d a + TupE.Prog.costD g d b
  | .rep l q => (⌈(2 : ℝ) ^ (l * (d : ℝ))⌉₊ : ℝ) * TupE.Prog.costD g d q

/-- Well-formed programs: nonnegative exponents, `0 <= s <= n` for every search, well-formed checks. -/
def _root_.TupE.Prog.WF : TupE.Prog → Prop
  | .pre c => 0 ≤ c
  | .grover n s q => 0 ≤ s ∧ s ≤ n ∧ TupE.Prog.WF q
  | .seq a b => TupE.Prog.WF a ∧ TupE.Prog.WF b
  | .rep l q => 0 ≤ l ∧ TupE.Prog.WF q

/-- HYPOTHESIS (classical, search of all marked elements): there are `C > 0` and `k` such that for every
dimension `d`, `N >= 1`, `1 <= S <= N` and check cost `c >= 1` the cost of the search is at most
`C (d+1)^k sqrt (N S) c`. Source: BBHT (quant-ph/9605034) Theorem 3 (expected number of iterations of the search
with unknown number `t <= 3N/4` of marked elements is at most `(9/2) sqrt (N/t)`), applied `O(1)` times per
marked element to find all `t` of them in `O(sqrt (N t))` iterations; two-oracle search [1, Section 2.3.3]. -/
def GroverD (g : ℕ → ℝ → ℝ → ℝ → ℝ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∃ k : ℕ, ∀ (d : ℕ) (N S c : ℝ), 1 ≤ N → 1 ≤ S → S ≤ N → 1 ≤ c →
    g d N S c ≤ C * ((d : ℝ) + 1) ^ k * Real.sqrt (N * S) * c

/-- HYPOTHESIS (a search costs at least one operation) on the range of `GroverD`. -/
def GroverPos (g : ℕ → ℝ → ℝ → ℝ → ℝ) : Prop :=
  ∀ (d : ℕ) (N S c : ℝ), 1 ≤ N → 1 ≤ S → S ≤ N → 1 ≤ c → 1 ≤ g d N S c

/-- The model with search cost exponent `(n + s)/2 + c` and sequential maximum. -/
noncomputable def M0 : Model := ⟨fun n s c => (n + s) / 2 + c, fun _ => 0, fun _ _ _ => 0, fun _ _ => 0⟩

lemma M0_grover : GroverRule M0 := fun _ _ _ _ _ _ => rfl

/-- Cost exponent of the bookkeeping. -/
noncomputable def costExp (P : TupE.Prog) : ℝ := TupE.Prog.cost M0 P

lemma cost_M0_pre (c : ℝ) : TupE.Prog.cost M0 (.pre c) = c := rfl
lemma cost_M0_grover (n s : ℝ) (q : TupE.Prog) :
    TupE.Prog.cost M0 (.grover n s q) = (n + s) / 2 + TupE.Prog.cost M0 q := rfl
lemma cost_M0_seq (a b : TupE.Prog) :
    TupE.Prog.cost M0 (.seq a b) = max (TupE.Prog.cost M0 a) (TupE.Prog.cost M0 b) := rfl
lemma cost_M0_rep (l : ℝ) (q : TupE.Prog) : TupE.Prog.cost M0 (.rep l q) = l + TupE.Prog.cost M0 q := rfl

lemma costExp_nonneg : ∀ P : TupE.Prog, P.WF → 0 ≤ TupE.Prog.cost M0 P
  | .pre c, h => h
  | .grover n s q, h => by
      rw [cost_M0_grover]
      have := costExp_nonneg q h.2.2
      linarith [h.1, h.2.1]
  | .seq a b, h => by
      rw [cost_M0_seq]; exact le_trans (costExp_nonneg a h.1) (le_max_left _ _)
  | .rep l q, h => by
      rw [cost_M0_rep]; have := costExp_nonneg q h.2; linarith [h.1]

lemma two_rpow_add (x y : ℝ) : (2 : ℝ) ^ (x + y) = (2 : ℝ) ^ x * (2 : ℝ) ^ y :=
  Real.rpow_add (by norm_num) x y

lemma one_le_two_rpow {x : ℝ} (h : 0 ≤ x) : 1 ≤ (2 : ℝ) ^ x :=
  Real.one_le_rpow (by norm_num) h

lemma two_rpow_mono {x y : ℝ} (h : x ≤ y) : (2 : ℝ) ^ x ≤ (2 : ℝ) ^ y :=
  Real.rpow_le_rpow_of_exponent_le (by norm_num) h

/-- `sqrt (2^(a d) 2^(b d)) = 2^((a+b)/2 d)`. -/
lemma sqrt_two_rpow (a b d : ℝ) :
    Real.sqrt ((2 : ℝ) ^ (a * d) * (2 : ℝ) ^ (b * d)) = (2 : ℝ) ^ ((a + b) / 2 * d) := by
  rw [← two_rpow_add, Real.sqrt_eq_rpow, ← Real.rpow_mul (by norm_num)]
  congr 1; ring

/-! ## Lower bound and nonnegativity -/

theorem costD_one_le {g : ℕ → ℝ → ℝ → ℝ → ℝ} (hp : GroverPos g) (d : ℕ) :
    ∀ P : TupE.Prog, P.WF → 1 ≤ P.costD g d
  | .pre c, h => by
      simp only [TupE.Prog.costD]
      exact one_le_two_rpow (mul_nonneg h (Nat.cast_nonneg _))
  | .grover n s q, h => by
      simp only [TupE.Prog.costD]
      have hn : 0 ≤ n := le_trans h.1 h.2.1
      exact hp d _ _ _ (one_le_two_rpow (mul_nonneg hn (Nat.cast_nonneg _)))
        (one_le_two_rpow (mul_nonneg h.1 (Nat.cast_nonneg _)))
        (two_rpow_mono (mul_le_mul_of_nonneg_right h.2.1 (Nat.cast_nonneg _)))
        (costD_one_le hp d q h.2.2)
  | .seq a b, h => by
      simp only [TupE.Prog.costD]
      have := costD_one_le hp d a h.1
      have := costD_one_le hp d b h.2
      linarith
  | .rep l q, h => by
      simp only [TupE.Prog.costD]
      have h1 : (1 : ℝ) ≤ (⌈(2 : ℝ) ^ (l * (d : ℝ))⌉₊ : ℝ) := by
        have : 1 ≤ ⌈(2 : ℝ) ^ (l * (d : ℝ))⌉₊ := Nat.one_le_ceil_iff.mpr (by positivity)
        exact_mod_cast this
      exact one_le_mul_of_one_le_of_one_le h1 (costD_one_le hp d q h.2)

/-- (1) The discrete cost of a well-formed program is nonnegative (indeed at least one). -/
theorem costD_nonneg {g : ℕ → ℝ → ℝ → ℝ → ℝ} (hp : GroverPos g) (P : TupE.Prog) (hP : P.WF) (d : ℕ) :
    0 ≤ P.costD g d := le_trans zero_le_one (costD_one_le hp d P hP)

/-! ## Absorbing polynomial factors -/

lemma poly_le_exp (C : ℝ) (k : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ d : ℕ in atTop, C * ((d : ℝ) + 1) ^ k ≤ (2 : ℝ) ^ (δ * (d : ℝ)) := by
  have hr : (1 : ℝ) < (2 : ℝ) ^ δ := Real.one_lt_rpow (by norm_num) hδ
  have h0 := (tendsto_add_atTop_iff_nat 1).mpr (tendsto_pow_const_div_const_pow_of_one_lt k hr)
  have h1 := h0.const_mul (|C| * (2 : ℝ) ^ δ)
  rw [mul_zero] at h1
  have h2 := h1.eventually (gt_mem_nhds (show (0 : ℝ) < 1 by norm_num))
  filter_upwards [h2] with d hd
  have hpos : (0 : ℝ) < ((2 : ℝ) ^ δ) ^ d := by positivity
  have e1 : ((2 : ℝ) ^ δ) ^ (d + 1) = ((2 : ℝ) ^ δ) ^ d * (2 : ℝ) ^ δ := pow_succ _ _
  have e2 : (2 : ℝ) ^ (δ * (d : ℝ)) = ((2 : ℝ) ^ δ) ^ d := by
    rw [Real.rpow_mul (by norm_num : (0:ℝ) ≤ 2), Real.rpow_natCast]
  rw [e2]
  simp only [Nat.cast_add, Nat.cast_one, e1] at hd
  have hr0 : (0 : ℝ) < (2 : ℝ) ^ δ := by positivity
  have : |C| * ((d : ℝ) + 1) ^ k < ((2 : ℝ) ^ δ) ^ d := by
    have h3 : |C| * (2 : ℝ) ^ δ * (((d : ℝ) + 1) ^ k / (((2 : ℝ) ^ δ) ^ d * (2 : ℝ) ^ δ)) =
        |C| * ((d : ℝ) + 1) ^ k / ((2 : ℝ) ^ δ) ^ d := by
      field_simp
    rw [h3, div_lt_one hpos] at hd
    exact hd
  calc C * ((d : ℝ) + 1) ^ k ≤ |C| * ((d : ℝ) + 1) ^ k :=
        mul_le_mul_of_nonneg_right (le_abs_self C) (by positivity)
    _ ≤ _ := this.le

lemma two_le_ev {δ : ℝ} (hδ : 0 < δ) : ∀ᶠ d : ℕ in atTop, (2 : ℝ) ≤ (2 : ℝ) ^ (δ * (d : ℝ)) := by
  filter_upwards [eventually_ge_atTop ⌈1 / δ⌉₊] with d hd
  have h1 : 1 / δ ≤ (d : ℝ) := le_trans (Nat.le_ceil _) (by exact_mod_cast hd)
  have h2 : 1 ≤ δ * (d : ℝ) := by
    have := mul_le_mul_of_nonneg_left h1 hδ.le
    rwa [mul_one_div_cancel hδ.ne'] at this
  calc (2 : ℝ) = (2 : ℝ) ^ (1 : ℝ) := (Real.rpow_one 2).symm
    _ ≤ _ := two_rpow_mono h2

/-! ## The bookkeeping theorem -/

theorem costD_le_exp_ev {g : ℕ → ℝ → ℝ → ℝ → ℝ} (hg : GroverD g) (hp : GroverPos g) :
    ∀ P : TupE.Prog, P.WF → ∀ eps : ℝ, 0 < eps →
      ∀ᶠ d : ℕ in atTop, P.costD g d ≤ (2 : ℝ) ^ ((TupE.Prog.cost M0 P + eps) * (d : ℝ))
  | .pre c, h, eps, he => by
      refine Filter.Eventually.of_forall fun d => ?_
      simp only [TupE.Prog.costD, cost_M0_pre]
      exact two_rpow_mono (mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg _))
  | .grover n s q, h, eps, he => by
      obtain ⟨C, hC, k, hk⟩ := hg
      have hn : 0 ≤ n := le_trans h.1 h.2.1
      have hq0 := costExp_nonneg q h.2.2
      have ih := costD_le_exp_ev ⟨C, hC, k, hk⟩ hp q h.2.2 (eps / 2) (by linarith)
      filter_upwards [ih, poly_le_exp C k (show 0 < eps / 2 by linarith)] with d hd hpoly
      simp only [TupE.Prog.costD, cost_M0_grover]
      set Q := q.costD g d with hQ
      have hQ1 : 1 ≤ Q := costD_one_le hp d q h.2.2
      have hd0 : (0 : ℝ) ≤ d := Nat.cast_nonneg _
      have hA : 1 ≤ (2 : ℝ) ^ (n * (d : ℝ)) := one_le_two_rpow (mul_nonneg hn hd0)
      have hB : 1 ≤ (2 : ℝ) ^ (s * (d : ℝ)) := one_le_two_rpow (mul_nonneg h.1 hd0)
      have hBA : (2 : ℝ) ^ (s * (d : ℝ)) ≤ (2 : ℝ) ^ (n * (d : ℝ)) :=
        two_rpow_mono (mul_le_mul_of_nonneg_right h.2.1 hd0)
      refine le_trans (hk d _ _ _ hA hB hBA hQ1) ?_
      rw [sqrt_two_rpow]
      have hs : (0 : ℝ) ≤ (2 : ℝ) ^ ((n + s) / 2 * (d : ℝ)) := by positivity
      have hQ0 : 0 ≤ Q := by linarith
      calc C * ((d : ℝ) + 1) ^ k * (2 : ℝ) ^ ((n + s) / 2 * (d : ℝ)) * Q
          ≤ (2 : ℝ) ^ (eps / 2 * (d : ℝ)) * (2 : ℝ) ^ ((n + s) / 2 * (d : ℝ)) *
              (2 : ℝ) ^ ((TupE.Prog.cost M0 q + eps / 2) * (d : ℝ)) := by
            apply mul_le_mul (mul_le_mul_of_nonneg_right hpoly hs) hd (by linarith) (by positivity)
        _ = _ := by
            rw [← two_rpow_add, ← two_rpow_add]; congr 1; ring
  | .seq a b, h, eps, he => by
      have ia := costD_le_exp_ev hg hp a h.1 (eps / 2) (by linarith)
      have ib := costD_le_exp_ev hg hp b h.2 (eps / 2) (by linarith)
      filter_upwards [ia, ib, two_le_ev (show 0 < eps / 2 by linarith)] with d hda hdb h2
      simp only [TupE.Prog.costD, cost_M0_seq]
      have hd0 : (0 : ℝ) ≤ d := Nat.cast_nonneg _
      set mx := max (TupE.Prog.cost M0 a) (TupE.Prog.cost M0 b) with hmx
      have e1 : (2 : ℝ) ^ ((TupE.Prog.cost M0 a + eps / 2) * (d : ℝ)) ≤ (2 : ℝ) ^ ((mx + eps / 2) * (d : ℝ)) :=
        two_rpow_mono (mul_le_mul_of_nonneg_right (by have := le_max_left (TupE.Prog.cost M0 a) (TupE.Prog.cost M0 b); linarith) hd0)
      have e2 : (2 : ℝ) ^ ((TupE.Prog.cost M0 b + eps / 2) * (d : ℝ)) ≤ (2 : ℝ) ^ ((mx + eps / 2) * (d : ℝ)) :=
        two_rpow_mono (mul_le_mul_of_nonneg_right (by have := le_max_right (TupE.Prog.cost M0 a) (TupE.Prog.cost M0 b); linarith) hd0)
      have hp0 : (0 : ℝ) < (2 : ℝ) ^ ((mx + eps / 2) * (d : ℝ)) := by positivity
      calc a.costD g d + b.costD g d ≤ 2 * (2 : ℝ) ^ ((mx + eps / 2) * (d : ℝ)) := by linarith
        _ ≤ (2 : ℝ) ^ (eps / 2 * (d : ℝ)) * (2 : ℝ) ^ ((mx + eps / 2) * (d : ℝ)) :=
            mul_le_mul_of_nonneg_right h2 hp0.le
        _ = _ := by rw [← two_rpow_add]; congr 1; ring
  | .rep l q, h, eps, he => by
      have ih := costD_le_exp_ev hg hp q h.2 (eps / 2) (by linarith)
      filter_upwards [ih, two_le_ev (show 0 < eps / 2 by linarith)] with d hd h2
      simp only [TupE.Prog.costD, cost_M0_rep]
      have hd0 : (0 : ℝ) ≤ d := Nat.cast_nonneg _
      have hl : 1 ≤ (2 : ℝ) ^ (l * (d : ℝ)) := one_le_two_rpow (mul_nonneg h.1 hd0)
      have hceil : (⌈(2 : ℝ) ^ (l * (d : ℝ))⌉₊ : ℝ) ≤ 2 * (2 : ℝ) ^ (l * (d : ℝ)) := by
        have := Nat.ceil_lt_add_one (show (0 : ℝ) ≤ (2 : ℝ) ^ (l * (d : ℝ)) by positivity)
        linarith
      have hQ0 : 0 ≤ q.costD g d := le_trans zero_le_one (costD_one_le hp d q h.2)
      calc (⌈(2 : ℝ) ^ (l * (d : ℝ))⌉₊ : ℝ) * q.costD g d
          ≤ (2 * (2 : ℝ) ^ (l * (d : ℝ))) * (2 : ℝ) ^ ((TupE.Prog.cost M0 q + eps / 2) * (d : ℝ)) :=
            mul_le_mul hceil hd hQ0 (by positivity)
        _ ≤ ((2 : ℝ) ^ (eps / 2 * (d : ℝ)) * (2 : ℝ) ^ (l * (d : ℝ))) *
              (2 : ℝ) ^ ((TupE.Prog.cost M0 q + eps / 2) * (d : ℝ)) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h2 (by positivity)) (by positivity)
        _ = _ := by rw [← two_rpow_add, ← two_rpow_add]; congr 1; ring

/-- (2) The cost exponent `Prog.cost M0` bounds the discrete cost up to `2^(eps d)`. -/
theorem costD_le_exp {g : ℕ → ℝ → ℝ → ℝ → ℝ} (hg : GroverD g) (hp : GroverPos g) (P : TupE.Prog)
    (hP : P.WF) (eps : ℝ) (heps : 0 < eps) :
    ∃ D0 : ℕ, ∀ d ≥ D0, P.costD g d ≤ (2 : ℝ) ^ ((TupE.Prog.cost M0 P + eps) * (d : ℝ)) :=
  Filter.eventually_atTop.mp (costD_le_exp_ev hg hp P hP eps heps)

/-! ## Non-vacuity -/

/-- The search family `sqrt (N S) c`. -/
noncomputable def gSqrt : ℕ → ℝ → ℝ → ℝ → ℝ := fun _ N S c => Real.sqrt (N * S) * c

lemma gSqrt_D : GroverD gSqrt :=
  ⟨1, one_pos, 0, fun d N S c _ _ _ _ => by simp [gSqrt]⟩

lemma gSqrt_pos : GroverPos gSqrt := fun d N S c hN hS _ hc => by
  simp only [gSqrt]
  exact one_le_mul_of_one_le_of_one_le (Real.one_le_sqrt.mpr (one_le_mul_of_one_le_of_one_le hN hS)) hc

/-- One-level program: exponent `1/2`, discrete cost `2^(d/2)`. -/
def progOne : TupE.Prog := .grover 1 0 (.pre 0)

lemma progOne_WF : progOne.WF := by simp [progOne, TupE.Prog.WF]

lemma progOne_exp : TupE.Prog.cost M0 progOne = 1 / 2 := by
  simp [progOne, cost_M0_grover, cost_M0_pre]

lemma progOne_costD (d : ℕ) : progOne.costD gSqrt d = (2 : ℝ) ^ ((1 / 2 : ℝ) * (d : ℝ)) := by
  simp only [progOne, TupE.Prog.costD, gSqrt, sqrt_two_rpow]
  simp

theorem nonvac_one_level (eps : ℝ) (heps : 0 < eps) :
    ∃ D0 : ℕ, ∀ d ≥ D0, progOne.costD gSqrt d ≤ (2 : ℝ) ^ ((1 / 2 + eps) * (d : ℝ)) := by
  have := costD_le_exp gSqrt_D gSqrt_pos progOne progOne_WF eps heps
  rwa [progOne_exp] at this

/-- A two-level nested program: a search over `2^(2d)` candidates with `2^d` marked ones, whose check
builds a table of size `2^d` and runs the one-level search. Cost exponent `3/2 + 1`. -/
def progTwo : TupE.Prog := .grover 2 1 (.seq (.pre 1) progOne)

lemma progTwo_WF : progTwo.WF := by
  simp [progTwo, TupE.Prog.WF, progOne_WF]

lemma progTwo_exp : TupE.Prog.cost M0 progTwo = 5 / 2 := by
  simp only [progTwo, cost_M0_grover, cost_M0_seq, cost_M0_pre, progOne_exp]
  rw [max_eq_left (by norm_num)]; norm_num

theorem nonvac_two_level (eps : ℝ) (heps : 0 < eps) :
    ∃ D0 : ℕ, ∀ d ≥ D0, progTwo.costD gSqrt d ≤ (2 : ℝ) ^ ((5 / 2 + eps) * (d : ℝ)) := by
  have := costD_le_exp gSqrt_D gSqrt_pos progTwo progTwo_WF eps heps
  rwa [progTwo_exp] at this

/-! ## Failing case: a search without the square root -/

/-- The search family `N S c` (no square root). -/
noncomputable def gLin : ℕ → ℝ → ℝ → ℝ → ℝ := fun _ N S c => N * S * c

lemma gLin_pos : GroverPos gLin := fun d N S c hN hS _ hc => by
  simp only [gLin]
  exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hN hS) hc

lemma gLin_not_D : ¬ GroverD gLin := by
  rintro ⟨C, hC, k, hk⟩
  set N : ℝ := max 1 (C + 1) with hN
  have hN1 : 1 ≤ N := le_max_left _ _
  have hNC : C + 1 ≤ N := le_max_right _ _
  have h := hk 0 N N 1 hN1 hN1 le_rfl le_rfl
  simp only [gLin, Nat.cast_zero, zero_add, one_pow, mul_one, one_mul] at h
  rw [Real.sqrt_mul_self (by linarith)] at h
  nlinarith

lemma progLin_exp : TupE.Prog.cost M0 (.grover 1 1 (.pre 0)) = 1 := by
  simp [cost_M0_grover, cost_M0_pre]

lemma progLin_costD (d : ℕ) : (TupE.Prog.grover 1 1 (.pre 0)).costD gLin d = (2 : ℝ) ^ (2 * (d : ℝ)) := by
  simp only [TupE.Prog.costD, gLin]
  simp only [zero_mul, Real.rpow_zero, mul_one, one_mul]
  rw [← two_rpow_add]; congr 1; ring

/-- The exponent bound fails for the search family without square root. -/
theorem lin_exponent_fails :
    ¬ ∃ D0 : ℕ, ∀ d ≥ D0,
      (TupE.Prog.grover 1 1 (.pre 0)).costD gLin d ≤
        (2 : ℝ) ^ ((TupE.Prog.cost M0 (.grover 1 1 (.pre 0)) + 1 / 2) * (d : ℝ)) := by
  rintro ⟨D0, hD⟩
  have h := hD (D0 + 1) (Nat.le_add_right _ _)
  rw [progLin_costD, progLin_exp] at h
  have h2 := (Real.rpow_le_rpow_left_iff (show (1 : ℝ) < 2 by norm_num)).mp h
  have : (0 : ℝ) < ((D0 + 1 : ℕ) : ℝ) := by positivity
  nlinarith

/-! ## Why the lower bound hypothesis is needed -/

/-- A family satisfying `GroverD` for which a search with a check of cost `< 1` is expensive and a search with a
check of cost exactly one is free. -/
noncomputable def gBad : ℕ → ℝ → ℝ → ℝ → ℝ := fun d N S c =>
  if c = 1 then 0 else if 1 < c then Real.sqrt (N * S) * c else (2 : ℝ) ^ ((10 : ℝ) * (d : ℝ))

lemma gBad_D : GroverD gBad := by
  refine ⟨1, one_pos, 0, fun d N S c hN hS _ hc => ?_⟩
  simp only [gBad]
  by_cases h1 : c = 1
  · simp only [h1, if_true]; positivity
  · have : 1 < c := lt_of_le_of_ne hc (Ne.symm h1)
    simp [h1, this]

/-- Without `GroverPos` the bookkeeping statement is false: a nested search whose inner search costs `0` and
whose outer check has cost `0 < 1` costs `2^(10 d)`, although the exponent is `0`. -/
theorem no_lower_bound_counterexample :
    GroverD gBad ∧ (TupE.Prog.grover 0 0 (.grover 0 0 (.pre 0))).WF ∧
    ¬ ∃ D0 : ℕ, ∀ d ≥ D0,
      (TupE.Prog.grover 0 0 (.grover 0 0 (.pre 0))).costD gBad d ≤
        (2 : ℝ) ^ ((TupE.Prog.cost M0 (.grover 0 0 (.grover 0 0 (.pre 0))) + 1) * (d : ℝ)) := by
  refine ⟨gBad_D, by simp [TupE.Prog.WF], ?_⟩
  rintro ⟨D0, hD⟩
  have h := hD (D0 + 1) (Nat.le_add_right _ _)
  simp only [TupE.Prog.costD, gBad, zero_mul, Real.rpow_zero, cost_M0_grover, cost_M0_pre] at h
  norm_num at h
  have : (0 : ℝ) < (D0 : ℝ) + 1 := by positivity
  push_cast at h
  linarith

end U09W1
