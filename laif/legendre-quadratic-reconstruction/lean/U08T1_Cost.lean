import Mathlib
import LegendreRecon
import LegF
import LegCirc

/-!
# Theorem 1: operation count of the circuit

The circuit of Theorem 1 is the program: prepare the uniform state, query the oracle (one call for a
real character, two for a non-real character: compute the value, apply the phase, uncompute), apply the
coherent map `x ↦ (h x, r x)`, measure the rank, Fourier transform, multiply by `χ`, inverse Fourier
transform, measure. This module counts its operations and combines the count with the exact output
distribution of `LegCirc`.

The classical primitives enter as named hypotheses on the cost functions `d, L ↦ cost`, where `d` is the
degree of `h` and `L` the bit length of `q`: randomized root finding for degree `d` over `F_q` in
`poly(d, L)` field operations, the Fourier transform over `F_q` in `poly(L)` gates, the phase `χ(k)` in
`poly(L)` gates, the preparation of the uniform state in `poly(L)` gates.
-/

open Polynomial

namespace U08T1

/-- A cost function `(d, L) ↦ ℕ` is polynomially bounded: `cost d L ≤ C (d + L + 1)^k`. -/
def PolyBounded (g : ℕ → ℕ → ℕ) : Prop := ∃ C k : ℕ, ∀ d L, g d L ≤ C * (d + L + 1) ^ k

theorem PolyBounded.add {g g' : ℕ → ℕ → ℕ} (hg : PolyBounded g) (hg' : PolyBounded g') :
    PolyBounded (fun d L => g d L + g' d L) := by
  obtain ⟨C, k, h⟩ := hg
  obtain ⟨C', k', h'⟩ := hg'
  refine ⟨C + C', max k k', fun d L => ?_⟩
  have h1 : (d + L + 1) ^ k ≤ (d + L + 1) ^ max k k' := Nat.pow_le_pow_right (by omega) (le_max_left _ _)
  have h2 : (d + L + 1) ^ k' ≤ (d + L + 1) ^ max k k' := Nat.pow_le_pow_right (by omega) (le_max_right _ _)
  calc g d L + g' d L ≤ C * (d + L + 1) ^ k + C' * (d + L + 1) ^ k' := Nat.add_le_add (h d L) (h' d L)
    _ ≤ C * (d + L + 1) ^ max k k' + C' * (d + L + 1) ^ max k k' :=
        Nat.add_le_add (Nat.mul_le_mul_left _ h1) (Nat.mul_le_mul_left _ h2)
    _ = (C + C') * (d + L + 1) ^ max k k' := by ring

theorem polyBounded_const (c : ℕ) : PolyBounded (fun _ _ => c) :=
  ⟨c, 0, fun _ _ => by simp⟩

/-- Operations of the circuit. -/
inductive Op
  | prepare      -- uniform state on the field register
  | query        -- one call to the oracle `x ↦ χ(f x)`
  | rootMap      -- coherent map `x ↦ (h x, rank of x among the roots of h X - h x)`
  | measureRank
  | fourier
  | charPhase    -- multiplication by `χ(k)`
  | invFourier
  | measureOut
  deriving DecidableEq

/-- The cost (number of elementary operations) of the non-query operations, as functions of the degree `d`
of `h` and the bit length `L` of `q`. A query costs one call. -/
structure Costs where
  prepare : ℕ → ℕ → ℕ
  rootMap : ℕ → ℕ → ℕ
  fourier : ℕ → ℕ → ℕ
  charPhase : ℕ → ℕ → ℕ

/-- Cost of one operation. -/
def Op.cost (c : Costs) (d L : ℕ) : Op → ℕ
  | .prepare => c.prepare d L
  | .query => 0
  | .rootMap => c.rootMap d L
  | .measureRank => L
  | .fourier => c.fourier d L
  | .charPhase => c.charPhase d L
  | .invFourier => c.fourier d L
  | .measureOut => L

/-- The program of Theorem 1: one oracle call for a real character, two otherwise. -/
def program (real : Bool) : List Op :=
  [.prepare] ++ (if real then [.query] else [.query, .query]) ++
    [.rootMap, .measureRank, .fourier, .charPhase, .invFourier, .measureOut]

/-- Number of oracle calls. -/
def oracleCalls (real : Bool) : ℕ := (program real).count .query

/-- Total number of non-query operations. -/
def totalCost (c : Costs) (real : Bool) (d L : ℕ) : ℕ := ((program real).map (Op.cost c d L)).sum

theorem oracleCalls_real : oracleCalls true = 1 := by decide
theorem oracleCalls_nonreal : oracleCalls false = 2 := by decide

/-- The number of oracle calls is at most `2` for every character. -/
theorem oracleCalls_le (real : Bool) : oracleCalls real ≤ 2 := by cases real <;> decide

theorem totalCost_eq (c : Costs) (real : Bool) (d L : ℕ) :
    totalCost c real d L = c.prepare d L + c.rootMap d L + 2 * c.fourier d L + c.charPhase d L + 2 * L := by
  cases real <;> simp [totalCost, program, Op.cost] <;> ring

/-- Hypothesis (classical): coherent randomized root finding for a polynomial of degree `d` over `F_q`
costs `poly(d, log q)` operations. -/
def RootFindingCost (c : Costs) : Prop := PolyBounded c.rootMap

/-- Hypothesis (classical): the Fourier transform over `F_q` costs `poly(log q)` gates. -/
def FourierCost (c : Costs) : Prop := PolyBounded c.fourier

/-- Hypothesis (classical): the phase `χ(k)` and the preparation of the uniform state cost
`poly(log q)` gates. -/
def PhaseCost (c : Costs) : Prop := PolyBounded c.charPhase ∧ PolyBounded c.prepare

/-- Total cost of the program is polynomial in `d` and `L`, whatever the character. -/
theorem totalCost_poly (c : Costs) (hR : RootFindingCost c) (hF : FourierCost c) (hP : PhaseCost c) :
    ∃ C k : ℕ, ∀ (real : Bool) (d L : ℕ), totalCost c real d L ≤ C * (d + L + 1) ^ k := by
  have h : PolyBounded (fun d L => c.prepare d L + c.rootMap d L + (c.fourier d L + c.fourier d L)
      + c.charPhase d L + (L + L)) :=
    (((hP.2.add hR).add (hF.add hF)).add hP.1).add
      ⟨2, 1, fun d L => by show L + L ≤ 2 * (d + L + 1) ^ 1; rw [pow_one]; omega⟩
  obtain ⟨C, k, hk⟩ := h
  refine ⟨C, k, fun real d L => ?_⟩
  rw [totalCost_eq]
  have := hk d L
  simp only at this
  omega

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

/-- A character is real when it takes real values. -/
def IsRealChar (χ : MulChar F ℂ) : Prop := ∀ x, (χ x).im = 0

open Classical in
/-- **Theorem 1, circuit and running time.** Let `F` be a finite field with `q` elements, `χ` a nontrivial
multiplicative character, `ψ` a primitive additive character, `h ∈ F[X]` of degree `1 ≤ d < q`, `D ∈ F`.
Under the cost hypotheses on the classical primitives there is a coherent rank map `r` (a labelling of the
roots) such that the circuit built from it
* is norm preserving, and calls the oracle once if `χ` is real and twice otherwise,
* uses at most `C (d + L + 1)^k` further operations, `L = ⌈log₂ q⌉`, with `C, k` depending only on the
  cost functions,
* outputs `D` with probability exactly `Σ_{j<d} |H_j ∖ {D}|² / q²`, which is at least `(1 - d/q)² / d`. -/
theorem theorem1_circuit (c : Costs) (hR : RootFindingCost c) (hF : FourierCost c) (hP : PhaseCost c)
    (χ : MulChar F ℂ) (hχ : χ ≠ 1) (ψ : AddChar F ℂ) (hψ : ψ.IsPrimitive)
    (h : F[X]) (hd : 1 ≤ h.natDegree) (hq : h.natDegree < Fintype.card F) (D : F) :
    ∃ C k : ℕ, ∃ r : F → Fin h.natDegree, LegCirc.RankLabelling h r ∧
      LegCirc.nrm (LegCirc.stateFinal χ ψ h r D) = 1 ∧
      oracleCalls (decide (IsRealChar χ)) = (if IsRealChar χ then 1 else 2) ∧
      totalCost c (decide (IsRealChar χ)) h.natDegree (Nat.clog 2 (Fintype.card F)) ≤
        C * (h.natDegree + Nat.clog 2 (Fintype.card F) + 1) ^ k ∧
      ∑ j : Fin h.natDegree, Complex.normSq (LegCirc.stateFinal χ ψ h r D (D, ((j, false), false))) =
        ∑ j ∈ Finset.range h.natDegree, ((LegF.rankDiff h D j).card : ℝ) ^ 2 / (Fintype.card F : ℝ) ^ 2 ∧
      (1 - (h.natDegree : ℝ) / Fintype.card F) ^ 2 / h.natDegree ≤
        ∑ j : Fin h.natDegree, Complex.normSq (LegCirc.stateFinal χ ψ h r D (D, ((j, false), false))) := by
  obtain ⟨r, hr⟩ := LegCirc.exists_rankLabelling h hd
  obtain ⟨C, k, hk⟩ := totalCost_poly c hR hF hP
  refine ⟨C, k, r, hr, LegCirc.stateFinal_nrm χ ψ hψ h r hr, ?_, hk _ _ _, ?_, ?_⟩
  · by_cases hre : IsRealChar χ
    · simp [hre, oracleCalls_real]
    · simp [hre, oracleCalls_nonreal]
  · rw [LegCirc.circuit_success χ hχ ψ hψ h hd hq r hr D]
    exact LegF.success_exact χ hχ ψ hψ h hd hq D
  · rw [LegCirc.circuit_success χ hχ ψ hψ h hd hq r hr D]
    exact LegF.theorem1 χ hχ ψ hψ h hd hq D

/-! ### Non-vacuity -/

/-- Cost functions that satisfy all three hypotheses. -/
def polyCosts : Costs where
  prepare := fun _ L => L
  rootMap := fun d L => d * d * L * L + d
  fourier := fun _ L => L * L
  charPhase := fun _ L => L * L

theorem polyCosts_hyps : RootFindingCost polyCosts ∧ FourierCost polyCosts ∧ PhaseCost polyCosts := by
  have key : ∀ (g : ℕ → ℕ → ℕ) (k : ℕ), (∀ d L, g d L ≤ (d + L + 1) ^ k) → PolyBounded g :=
    fun g k hg => ⟨1, k, fun d L => by simpa using hg d L⟩
  refine ⟨key _ 4 fun d L => ?_, key _ 2 fun d L => ?_, key _ 2 fun d L => ?_, key _ 1 fun d L => ?_⟩
  · simp only [polyCosts]; nlinarith [Nat.zero_le d, Nat.zero_le L, Nat.zero_le (d * L), pow_succ (d + L + 1) 3,
      Nat.zero_le (d * d), Nat.zero_le (L * L)]
  · simp only [polyCosts]; nlinarith [Nat.zero_le d, Nat.zero_le L]
  · simp only [polyCosts]; nlinarith [Nat.zero_le d, Nat.zero_le L]
  · simp only [polyCosts]; nlinarith [Nat.zero_le d, Nat.zero_le L]

/-- A concrete instance: over `ZMod 5`, `h = X²`, `D = 0`, a nontrivial character and a primitive additive
character, all hypotheses hold and the circuit succeeds with probability exactly `8/25`. -/
theorem theorem1_circuit_content :
    ∃ (χ : MulChar (ZMod 5) ℂ) (ψ : AddChar (ZMod 5) ℂ) (h : (ZMod 5)[X]),
      χ ≠ 1 ∧ ψ.IsPrimitive ∧ 1 ≤ h.natDegree ∧ h.natDegree < Fintype.card (ZMod 5) ∧
      (RootFindingCost polyCosts ∧ FourierCost polyCosts ∧ PhaseCost polyCosts) ∧
      ∃ r : ZMod 5 → Fin h.natDegree, LegCirc.RankLabelling h r ∧
        ∑ j : Fin h.natDegree, Complex.normSq (LegCirc.stateFinal χ ψ h r 0 (0, ((j, false), false))) = 8 / 25 := by
  obtain ⟨χ, ψ, h, r, h1, h2, h3, h4, h5, -, h7⟩ := LegCirc.circuit_content
  exact ⟨χ, ψ, h, h1, h2, h3, h4, polyCosts_hyps, r, h5, h7⟩

/-- The cost `2^L` is not polynomially bounded. -/
theorem not_polyBounded_exp : ¬ PolyBounded (fun _ L => 2 ^ L) := by
  rintro ⟨C, k, h⟩
  have ht := tendsto_pow_const_div_const_pow_of_one_lt k (one_lt_two : (1 : ℝ) < 2)
  have ht1 := (Filter.tendsto_add_atTop_iff_nat 1).2 ht
  have hlt := (ht1.const_mul (2 * ((C : ℝ) + 1))).eventually (gt_mem_nhds (by simp : (2 * ((C : ℝ) + 1)) * 0 < 1))
  obtain ⟨n, hn⟩ := hlt.exists
  have h1 : (2 : ℝ) ^ n ≤ C * ((n : ℝ) + 1) ^ k := by
    have := h 0 n
    simp only [zero_add] at this
    exact_mod_cast this
  have hp : (0 : ℝ) < 2 ^ (n + 1) := by positivity
  rw [← mul_div_assoc, div_lt_one hp] at hn
  push_cast at hn
  have hpos : (0 : ℝ) ≤ ((n : ℝ) + 1) ^ k := by positivity
  rw [pow_succ] at hn
  nlinarith

/-- Without the polynomial bound on root finding the cost conclusion fails: with a root-finding cost of
`2^L` operations no bound `C (d + L + 1)^k` holds. -/
theorem theorem1_cost_fails_without_rootfinding_bound :
    ∃ c : Costs, FourierCost c ∧ PhaseCost c ∧ ¬ RootFindingCost c ∧
      ¬ ∃ C k : ℕ, ∀ (real : Bool) (d L : ℕ), totalCost c real d L ≤ C * (d + L + 1) ^ k := by
  refine ⟨{ polyCosts with rootMap := fun _ L => 2 ^ L }, polyCosts_hyps.2.1, polyCosts_hyps.2.2,
    not_polyBounded_exp, ?_⟩
  rintro ⟨C, k, h⟩
  apply not_polyBounded_exp
  refine ⟨C, k, fun d L => ?_⟩
  have := h true d L
  rw [totalCost_eq] at this
  exact le_trans (by simp only; omega) this

end U08T1
