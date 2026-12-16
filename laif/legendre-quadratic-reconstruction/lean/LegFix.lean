import Mathlib
import LegG
import LegMain

/-! # Decoder cost, non-vacuity and concrete instances

New module; the existing modules are unchanged.

Cost.  In `LegG`, `KuperbergAt` bounds the number `N` of coset states; the number `T` is a free
natural number that is not related to the decoder, so only `N` (and, through `N`, the number of rounds and oracle
calls) is bounded there.  Here an abstract cost model `CostModel` is added: a predicate `impl p N D T` saying that the
decoder `D` (a POVM family on `N` qubits) can be run with cost at most `T`, monotone in `T`.  The dihedral hypothesis is
restated with this predicate (`KuperbergCostAt`, `KuperbergCostDHSP`), and the cost statement `theorem2_cost_model`
returns a decoder with `impl p N Dec T`, so that `T` in the bound `2 m N + Q1 + T` is the cost of the decoder of the
statement.  The cost model itself is a parameter: no claim is made about how a concrete machine realises `impl`.

Non-vacuity of the changed statements: `KuperbergCostAt` holds at `2` and `3` in a cost model that requires cost at
least `1` (and fails there for cost `0` and in the empty model); `theorem2_instance_17` is the conclusion of
`theorem2` at `p = 17`, `s = 0`, `D = 1`, `Q1 = 0`, `θ = 1`; `theorem3_even_content_nontrivial`
and `theorem3_odd_content_nontrivial` use `q = 241` and `q = 8419`, where the failure bound is below `1`.
-/

open Finset Polynomial
open scoped Matrix ComplexOrder

namespace LegFix

open LegG LegModel

/-! ### Cost model for decoders -/

/-- An abstract cost model: `impl p N D T` says that the decoder `D` on `N` qubits can be run with cost at most
`T`; larger budgets are allowed. -/
structure CostModel where
  impl : ∀ (p N : ℕ) [NeZero p], Decoder p N → ℕ → Prop
  mono : ∀ (p N : ℕ) [NeZero p] (D : Decoder p N) (T T' : ℕ), impl p N D T → T ≤ T' → impl p N D T'

/-- Dihedral property at `p` with cost: `N ≤ 2^{C √(log₂ p)}` coset states, a decoder of cost at most `T ≤ 2^{C √(log₂ p)}`
in the cost model `K`, success probability at least `1/2` for every shift. -/
def KuperbergCostAt (K : CostModel) (C : ℝ) (p : ℕ) [NeZero p] : Prop :=
  ∃ (N T : ℕ) (D : Decoder p N), (N : ℝ) ≤ (2 : ℝ) ^ (C * Real.sqrt (Real.logb 2 p)) ∧
    (T : ℝ) ≤ (2 : ℝ) ^ (C * Real.sqrt (Real.logb 2 p)) ∧ K.impl p N D T ∧
    ∀ t : ZMod p, 1 / 2 ≤ dihedralSuccess D t

/-- The dihedral hidden subgroup algorithm with decoder cost (the hypothesis of the cited result [5, Thm. 1.1] with the
cost of the decoder as part of the statement): a constant `C > 0` with `KuperbergCostAt K C p` for all primes `p ≥ 3`. -/
def KuperbergCostDHSP (K : CostModel) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ (p : ℕ) [Fact p.Prime], 3 ≤ p → KuperbergCostAt K C p

/-- The cost version implies the version of `LegG` (forget the cost witness). -/
theorem KuperbergCostDHSP.toDHSP {K : CostModel} (h : KuperbergCostDHSP K) : KuperbergDHSP := by
  obtain ⟨C, hC, h⟩ := h
  refine ⟨C, hC, fun p _ hp => ?_⟩
  obtain ⟨N, T, D, hN, hT, -, hs⟩ := h p hp
  exact ⟨N, T, D, hN, hT, hs⟩

/-- **Theorem 2 with decoder cost.**  As `LegG.theorem2_cost`, from `WeilBound` and `KuperbergCostDHSP K`, and the
decoder of the statement satisfies `K.impl p N Dec T` for the same `T` that enters the cost bound
`E[rounds] (2 m N + Q1 + T) ≤ 2^{C' √(log₂ p)}`. -/
theorem theorem2_cost_model (K : CostModel) (hW : WeilBound) (hK : KuperbergCostDHSP K) (C1 : ℝ) :
    ∃ C' : ℝ, 0 < C' ∧ ∀ (p : ℕ) [Fact p.Prime], 17 ≤ p → ∀ (s D : ZMod p), D ≠ 0 →
      ∀ (Q1 : ℕ) (θ : ℝ), (Q1 : ℝ) ≤ (2 : ℝ) ^ (C1 * Real.sqrt (Real.logb 2 p)) →
        (1 - 2 / (p : ℝ)) ^ 2 / 2 ≤ θ → θ ≤ 1 →
        ∃ (m N T : ℕ) (Dec : Decoder p N), K.impl p N Dec T ∧
          (m : ℝ) ≤ 200 * (Real.log p + 1) + 1 ∧
          2 * ((univ : Finset (Fin m → ZMod p)).filter fun A =>
            ¬ Function.Injective (LegendreRecon.f0 (fun y => quadraticChar (ZMod p) y) s D A)).card ≤ p ^ m ∧
          (∀ A : Fin m → ZMod p,
            Function.Injective (LegendreRecon.f0 (fun y => quadraticChar (ZMod p) y) s D A) →
            1 / 2 ≤ processSuccess (LegendreRecon.f0 (fun y => quadraticChar (ZMod p) y) s D A) Dec (2 * s)) ∧
          1 / 16 ≤ roundSuccess s D m Dec θ ∧ roundSuccess s D m Dec θ ≤ 1 ∧
          expectedRounds (roundSuccess s D m Dec θ) * (2 * m * N + Q1 + T) ≤
            (2 : ℝ) ^ (C' * Real.sqrt (Real.logb 2 p)) := by
  obtain ⟨C, hC, hKp⟩ := hK
  refine ⟨max C C1 + 11, by positivity, ?_⟩
  intro p _ hp17 s D hD Q1 θ hQ1 hθ hθ1
  obtain ⟨N, T, Dec, hN, hT, hI, hsucc⟩ := hKp p (by omega)
  have hp0 : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have hpR : (17 : ℝ) ≤ p := by exact_mod_cast hp17
  set m : ℕ := ⌈200 * (Real.log p + 1)⌉₊ with hmdef
  have hm_ge : 200 * (Real.log p + 1) ≤ m := Nat.le_ceil _
  have hm_le : (m : ℝ) ≤ 200 * (Real.log p + 1) + 1 := by
    have := Nat.ceil_lt_add_one (a := 200 * (Real.log p + 1)) (by
      have : 0 ≤ Real.log p := Real.log_nonneg (by linarith)
      linarith)
    linarith
  have hbad := injective_offsets hW hp17 s hD m hm_ge
  have hgood : ∀ A : Fin m → ZMod p,
      Function.Injective (LegendreRecon.f0 (fun y => quadraticChar (ZMod p) y) s D A) →
      1 / 2 ≤ processSuccess (LegendreRecon.f0 (fun y => quadraticChar (ZMod p) y) s D A) Dec (2 * s) := by
    intro A hA
    rw [process_success_eq _ hA]
    exact hsucc _
  have hθ14 : 1 / 4 ≤ θ := by
    have h1 : (1 : ℝ) / 2 ≤ (1 - 2 / (p : ℝ)) ^ 2 := by
      have h2 : 2 / (p : ℝ) ≤ 2 / 17 := by
        apply div_le_div_of_nonneg_left (by norm_num) (by norm_num) hpR
      nlinarith
    linarith
  have hθ0 : 0 ≤ θ := by linarith
  have hρ1 : 1 / 16 ≤ roundSuccess s D m Dec θ := by
    have := roundSuccess_ge s D m Dec θ hθ0 hbad hgood
    linarith
  have hρ2 := roundSuccess_le_one s D m Dec θ hθ0 hθ1
  refine ⟨m, N, T, Dec, hI, hm_le, hbad, hgood, hρ1, hρ2, ?_⟩
  set ρ := roundSuccess s D m Dec θ
  have hρ0 : 0 < ρ := by linarith
  rw [expectedRounds_eq hρ0 hρ2]
  set L := Real.logb 2 p
  set Cm := max C C1
  have hLnn : 0 ≤ Real.sqrt L := Real.sqrt_nonneg _
  have hX : ∀ c : ℝ, c ≤ Cm → (2 : ℝ) ^ (c * Real.sqrt L) ≤ (2 : ℝ) ^ (Cm * Real.sqrt L) := fun c hc =>
    Real.rpow_le_rpow_of_exponent_le (by norm_num) (mul_le_mul_of_nonneg_right hc hLnn)
  set X := (2 : ℝ) ^ (Cm * Real.sqrt L)
  have hNX : (N : ℝ) ≤ X := hN.trans (hX C (le_max_left _ _))
  have hTX : (T : ℝ) ≤ X := hT.trans (hX C (le_max_left _ _))
  have hQX : (Q1 : ℝ) ≤ X := hQ1.trans (hX C1 (le_max_right _ _))
  have hX0 : 0 ≤ X := by positivity
  have hmpoly := cost_poly_le p (by omega) m hm_le
  have hinv : 1 / ρ ≤ 16 := by
    rw [div_le_iff₀ hρ0]; linarith
  have hcost0 : (0 : ℝ) ≤ 2 * m * N + Q1 + T := by positivity
  calc 1 / ρ * (2 * (m : ℝ) * N + Q1 + T) ≤ 16 * (2 * (m : ℝ) * N + Q1 + T) :=
        mul_le_mul_of_nonneg_right hinv hcost0
    _ ≤ 16 * (2 * (m : ℝ) * X + X + X) := by
        have : (2 * (m : ℝ) * N) ≤ 2 * (m : ℝ) * X :=
          mul_le_mul_of_nonneg_left hNX (by positivity)
        linarith
    _ = X * (16 * (2 * (m : ℝ) + 2)) := by ring
    _ ≤ X * (2 : ℝ) ^ (11 * Real.sqrt L) := mul_le_mul_of_nonneg_left hmpoly hX0
    _ = (2 : ℝ) ^ ((Cm + 11) * Real.sqrt L) := by
        rw [← Real.rpow_add (by norm_num)]; congr 1; ring

/-! ### Non-vacuity of the cost model -/

/-- The cost model in which a decoder costs at least one step. -/
def posModel : CostModel where
  impl := fun _ _ _ _ T => 1 ≤ T
  mono := fun _ _ _ _ T T' h hle => le_trans h hle

/-- The empty cost model: no decoder is implementable. -/
def emptyModel : CostModel where
  impl := fun _ _ _ _ _ => False
  mono := fun _ _ _ _ _ _ h _ => h

/-- The cost bound of `KuperbergCostAt` is an actual restriction: in `posModel` cost `0` is impossible. -/
theorem posModel_cost_zero_fails (p N : ℕ) [NeZero p] (D : Decoder p N) : ¬ posModel.impl p N D 0 := by
  simp [posModel]

/-- The hypothesis depends on the cost model: it fails in the empty model at every prime. -/
theorem kuperbergCostAt_empty_fails (C : ℝ) (p : ℕ) [NeZero p] : ¬ KuperbergCostAt emptyModel C p := by
  rintro ⟨N, T, D, -, -, h, -⟩
  exact h

/-- `KuperbergCostAt` holds at `p = 3` in `posModel` (the trine decoder, cost `1`). -/
theorem kuperbergCostAt_three : KuperbergCostAt posModel 1 3 := by
  have h0 : (1 : ℝ) ≤ (2 : ℝ) ^ (1 * Real.sqrt (Real.logb 2 (3 : ℕ))) :=
    Real.one_le_rpow (by norm_num) (by positivity)
  exact ⟨1, 1, trineDecoder, by simpa using h0, by simpa using h0, le_rfl, trine_success⟩

/-- `KuperbergCostAt` holds at `p = 2` in `posModel` (the guessing decoder on no qubits, cost `1`). -/
theorem kuperbergCostAt_two : KuperbergCostAt posModel 1 2 := by
  have h0 : (0 : ℝ) ≤ (2 : ℝ) ^ (1 * Real.sqrt (Real.logb 2 (2 : ℕ))) := (Real.rpow_pos_of_pos (by norm_num) _).le
  have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ (1 * Real.sqrt (Real.logb 2 (2 : ℕ))) :=
    Real.one_le_rpow (by norm_num) (by positivity)
  refine ⟨0, 1, guessDecoder 2 0, by simpa using h0, by simpa using h1, le_rfl, fun t => ?_⟩
  rw [dihedralSuccess_guess]; norm_num

/-! ### Concrete instance of Theorem 2 -/

/-- **Concrete instance of the conclusion of `LegMain.theorem2`** at `p = 17`, `s = 0`, `D = 1`, `Q1 = 0`, `θ = 1`:
assuming `WeilBound` and `KuperbergDHSP`, there are `C' > 0`, a number `m` of offsets, `N` coset states and a decoder
`Dec` on `N` qubits such that all conclusions of the theorem hold for these values, with the explicit cost bound
`E[rounds] (2 m N + T) ≤ 2^{C' √(log₂ 17)}`.  The side hypotheses of the theorem hold at these values
(`LegG.theorem2_cost_side_hyps`). -/
theorem theorem2_instance_17 (hW : WeilBound) (hK : KuperbergDHSP) :
    have : Fact (Nat.Prime 17) := ⟨by norm_num⟩
    ∃ C' : ℝ, 0 < C' ∧ ∃ (m N T : ℕ) (Dec : Decoder 17 N),
      (m : ℝ) ≤ 200 * (Real.log (17 : ℕ) + 1) + 1 ∧
      2 * ((univ : Finset (Fin m → ZMod 17)).filter fun A =>
        ¬ Function.Injective (LegendreRecon.f0 (fun y => quadraticChar (ZMod 17) y) 0 1 A)).card ≤ 17 ^ m ∧
      (∀ A : Fin m → ZMod 17,
        Function.Injective (LegendreRecon.f0 (fun y => quadraticChar (ZMod 17) y) 0 1 A) →
        1 / 2 ≤ processSuccess (LegendreRecon.f0 (fun y => quadraticChar (ZMod 17) y) 0 1 A) Dec (2 * 0)) ∧
      1 / 16 ≤ roundSuccess 0 1 m Dec 1 ∧ roundSuccess 0 1 m Dec 1 ≤ 1 ∧
      expectedRounds (roundSuccess 0 1 m Dec 1) * (2 * m * N + (0 : ℕ) + T) ≤
        (2 : ℝ) ^ (C' * Real.sqrt (Real.logb 2 (17 : ℕ))) := by
  haveI : Fact (Nat.Prime 17) := ⟨by norm_num⟩
  obtain ⟨C', hC', h⟩ := LegMain.theorem2 hW hK 0
  obtain ⟨h1, h2, h3⟩ := theorem2_cost_side_hyps 0 17 (by norm_num)
  obtain ⟨m, N, T, Dec, hr⟩ := h 17 le_rfl 0 1 one_ne_zero 0 1 (by simpa using h1) h2 h3
  exact ⟨C', hC', m, N, T, Dec, hr⟩

/-- The same instance with the decoder cost: under `WeilBound` and `KuperbergCostDHSP K`, the decoder of the
instance at `p = 17` satisfies `K.impl 17 N Dec T`. -/
theorem theorem2_cost_instance_17 (K : CostModel) (hW : WeilBound) (hK : KuperbergCostDHSP K) :
    have : Fact (Nat.Prime 17) := ⟨by norm_num⟩
    ∃ C' : ℝ, 0 < C' ∧ ∃ (m N T : ℕ) (Dec : Decoder 17 N), K.impl 17 N Dec T ∧
      1 / 16 ≤ roundSuccess 0 1 m Dec 1 ∧
      expectedRounds (roundSuccess 0 1 m Dec 1) * (2 * m * N + (0 : ℕ) + T) ≤
        (2 : ℝ) ^ (C' * Real.sqrt (Real.logb 2 (17 : ℕ))) := by
  haveI : Fact (Nat.Prime 17) := ⟨by norm_num⟩
  obtain ⟨C', hC', h⟩ := theorem2_cost_model K hW hK 0
  obtain ⟨h1, h2, h3⟩ := theorem2_cost_side_hyps 0 17 (by norm_num)
  obtain ⟨m, N, T, Dec, hi, -, -, -, h6, -, h8⟩ := h 17 le_rfl 0 1 one_ne_zero 0 1 (by simpa using h1) h2 h3
  exact ⟨C', hC', m, N, T, Dec, hi, h6, h8⟩

/-! ### Theorem 3: non-vacuity with a failure bound below 1 -/

open LegMain in
/-- Even case, `q = 241`, `M = 60`, `δ = 1/2`: the hypotheses hold and the conclusion is `failure ≤ 1/2 + 120/241 < 1`. -/
theorem theorem3_even_content_nontrivial :
    have : Fact (Nat.Prime 241) := ⟨by norm_num⟩
    ∃ (χ : MulChar (ZMod 241) ℂ) (ψ : AddChar (ZMod 241) ℂ),
      χ ≠ 1 ∧ χ.IsQuadratic ∧ ψ.IsPrimitive ∧ (2 : ZMod 241) ≠ 0 ∧ Even 2 ∧ 2 ≤ 2 ∧
      (1 : Matrix (Fin 2) (Fin 2) (ZMod 241)).IsSymm ∧ IsUnit (1 : Matrix (Fin 2) (Fin 2) (ZMod 241)).det ∧
      (1 : ZMod 241) ≠ 0 ∧ (62 : ℝ) ≤ Fintype.card (ZMod 241) ∧
      (8 * ((2 + 2 * (2 + 1) / 2 : ℕ) : ℝ) + 16 * Real.log (1 / (1 / 2 : ℝ)) ≤ (60 : ℕ)) ∧
      runsExp (runProb ψ (1 : Matrix (Fin 2) (Fin 2) (ZMod 241)) (0 : Fin 2 → ZMod 241) 1) 60
          (fun l => if Good (1 : Matrix (Fin 2) (Fin 2) (ZMod 241)) (0 : Fin 2 → ZMod 241) 1 χ l then 0 else 1) ≤
        1 / 2 + 2 * (60 : ℕ) / Fintype.card (ZMod 241) ∧
      (1 / 2 + 2 * (60 : ℕ) / Fintype.card (ZMod 241) : ℝ) < 1 := by
  have hp : Fact (Nat.Prime 241) := ⟨by norm_num⟩
  have hring : ringChar (ZMod 241) ≠ 2 := by rw [ZMod.ringChar_zmod_n]; norm_num
  obtain ⟨hχ, hq, -⟩ := LegendreRecon.gauss_hypotheses hring
  have hψ : (ZMod.stdAddChar (N := 241) : AddChar (ZMod 241) ℂ).IsPrimitive := ZMod.isPrimitive_stdAddChar 241
  have h2 : (2 : ZMod 241) ≠ 0 := fun h => by
    have := (ZMod.natCast_eq_zero_iff 2 241).1 (by exact_mod_cast h); omega
  have hcard : (62 : ℝ) ≤ Fintype.card (ZMod 241) := by rw [ZMod.card]; norm_num
  have hlog : Real.log (1 / (1 / 2 : ℝ)) ≤ 1 := by
    have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 1 / (1 / 2))
    norm_num at this ⊢; linarith
  have hM : (8 * ((2 + 2 * (2 + 1) / 2 : ℕ) : ℝ) + 16 * Real.log (1 / (1 / 2 : ℝ)) ≤ (60 : ℕ)) := by
    norm_num; norm_num at hlog; linarith
  refine ⟨_, ZMod.stdAddChar (N := 241), hχ, hq, hψ, h2, even_two, le_rfl, Matrix.isSymm_one, by simp,
    one_ne_zero, hcard, hM, ?_, ?_⟩
  · exact theorem3_even _ hχ hq _ hψ h2 even_two le_rfl 1 Matrix.isSymm_one (by simp) one_ne_zero 0 hcard
      (1 / 2) (by norm_num) (by norm_num) 60 hM
  · rw [ZMod.card]; norm_num

open LegMain in
/-- Odd case, `q = 8419`, `M = 300`, `δ = 1/2`: the hypotheses hold and the conclusion is `failure ≤ 1/2 + 4200/8419 < 1`. -/
theorem theorem3_odd_content_nontrivial :
    have : Fact (Nat.Prime 8419) := ⟨by norm_num⟩
    ∃ (χ : MulChar (ZMod 8419) ℂ) (ψ : AddChar (ZMod 8419) ℂ),
      χ ≠ 1 ∧ χ.IsQuadratic ∧ ψ.IsPrimitive ∧ (2 : ZMod 8419) ≠ 0 ∧ Even 2 ∧ 2 ≤ 2 ∧
      (1 : Matrix (Fin 3) (Fin 3) (ZMod 8419)).IsSymm ∧ IsUnit (1 : Matrix (Fin 3) (Fin 3) (ZMod 8419)).det ∧
      (1 : ZMod 8419) ≠ 0 ∧
      LegOdd.Generic (1 : Matrix (Fin 3) (Fin 3) (ZMod 8419)) (0 : Fin 3 → ZMod 8419) 1
        (fun i => Pi.single i 1) 2 ∧
      (62 : ℝ) ≤ Fintype.card (ZMod 8419) ∧
      (8 * (numUnknowns 2 : ℝ) + 16 * Real.log (7 / (1 / 2 : ℝ)) ≤ (300 : ℕ)) ∧
      LegOdd.oddFail χ ψ (1 : Matrix (Fin 3) (Fin 3) (ZMod 8419)) (0 : Fin 3 → ZMod 8419) 1
          (fun i => Pi.single i 1) 2 300 ≤ 1 / 2 + 14 * (300 : ℕ) / Fintype.card (ZMod 8419) ∧
      (1 / 2 + 14 * (300 : ℕ) / Fintype.card (ZMod 8419) : ℝ) < 1 := by
  have n2a : (2 : ZMod 8419) ≠ 1 := by decide
  have n2b : (2 : ZMod 8419) ≠ -1 := by decide
  have n3a : (2 + 1 : ZMod 8419) ≠ 1 := by decide
  have n3b : (2 + 1 : ZMod 8419) ≠ -1 := by decide
  have hp : Fact (Nat.Prime 8419) := ⟨by norm_num⟩
  have hring : ringChar (ZMod 8419) ≠ 2 := by rw [ZMod.ringChar_zmod_n]; norm_num
  obtain ⟨hχ, hq, -⟩ := LegendreRecon.gauss_hypotheses hring
  have hψ : (ZMod.stdAddChar (N := 8419) : AddChar (ZMod 8419) ℂ).IsPrimitive := ZMod.isPrimitive_stdAddChar 8419
  have h2 : (2 : ZMod 8419) ≠ 0 := fun h => by
    have := (ZMod.natCast_eq_zero_iff 2 8419).1 (by exact_mod_cast h); omega
  have hcard : (62 : ℝ) ≤ Fintype.card (ZMod 8419) := by rw [ZMod.card]; norm_num
  have hlog : Real.log (7 / (1 / 2 : ℝ)) ≤ 13 := by
    have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 7 / (1 / 2))
    norm_num at this ⊢; linarith
  have hM : (8 * (numUnknowns 2 : ℝ) + 16 * Real.log (7 / (1 / 2 : ℝ)) ≤ (300 : ℕ)) := by
    have : numUnknowns 2 = 5 := by decide
    rw [this]; norm_num; norm_num at hlog; linarith
  have hQ : ∀ i : Fin 3, LegE.Qstar (1 : Matrix (Fin 3) (Fin 3) (ZMod 8419)) (Pi.single i 1) ≠ 0 := by
    intro i; fin_cases i <;> simp [LegE.Qstar]
  have hDH : ∀ b : ZMod 8419, b ≠ 1 ∧ b ≠ -1 → ∀ i : Fin 3, LegE.DH (1 : Matrix (Fin 3) (Fin 3) (ZMod 8419)) 0 1 (Pi.single i 1) b ≠ 0 := by
    intro b hb i
    have hQ1 : LegE.Qstar (1 : Matrix (Fin 3) (Fin 3) (ZMod 8419)) (Pi.single i 1) = 1 := by
      fin_cases i <;> simp [LegE.Qstar]
    simp only [LegE.DH, hQ1, dotProduct_zero, add_zero, div_one]
    intro h
    have : (b - 1) * (b + 1) = 0 := by linear_combination -h
    rcases mul_eq_zero.1 this with h | h
    · exact hb.1 (sub_eq_zero.1 h)
    · exact hb.2 (eq_neg_of_add_eq_zero_left h)
  have hg : LegOdd.Generic (1 : Matrix (Fin 3) (Fin 3) (ZMod 8419)) (0 : Fin 3 → ZMod 8419) 1
      (fun i => Pi.single i 1) 2 :=
    { ind := by
        have := (Pi.basisFun (ZMod 8419) (Fin 3)).linearIndependent
        convert this using 1
        ext i j; simp [Pi.basisFun_apply]
      Q := hQ
      D00 := hDH 2 ⟨n2a, n2b⟩ 0
      D01 := hDH (2 + 1) ⟨n3a, n3b⟩ 0
      D10 := hDH 2 ⟨n2a, n2b⟩ 1
      D11 := hDH (2 + 1) ⟨n3a, n3b⟩ 1 }
  refine ⟨_, ZMod.stdAddChar (N := 8419), hχ, hq, hψ, h2, even_two, le_rfl, Matrix.isSymm_one, by simp,
    one_ne_zero, hg, hcard, hM, ?_, ?_⟩
  · exact theorem3_odd _ hχ hq _ hψ h2 even_two le_rfl 1 Matrix.isSymm_one (by simp) one_ne_zero 0 _ 2 hg hcard
      (1 / 2) (by norm_num) (by norm_num) 300 hM
  · rw [ZMod.card]; norm_num

end LegFix

#print axioms LegFix.theorem2_cost_model
#print axioms LegFix.KuperbergCostDHSP.toDHSP
#print axioms LegFix.kuperbergCostAt_two
#print axioms LegFix.kuperbergCostAt_three
#print axioms LegFix.kuperbergCostAt_empty_fails
#print axioms LegFix.posModel_cost_zero_fails
#print axioms LegFix.theorem2_instance_17
#print axioms LegFix.theorem2_cost_instance_17
#print axioms LegFix.theorem3_even_content_nontrivial
#print axioms LegFix.theorem3_odd_content_nontrivial
