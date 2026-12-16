import Mathlib
import LegA
import LegB
import LegE
import LegF
import LegG
import LegWhole
import LegModel
import LegOdd

/-! # Assembly of Theorems 1 to 3 with non-vacuity

Uses `LegF.theorem1`, `LegG.theorem2_cost` (with `LegG.WeilBound`, `LegG.KuperbergDHSP`), and for Theorem 3 `LegB`, `LegA`, `LegWhole`, `LegE`, `LegModel`, `LegOdd`.

Statements
  Hypotheses (named, `def ... : Prop`, never axioms), both defined in LegG:
    `LegG.WeilBound`      Weil/Schmidt bound for the quadratic character (Thm. 2C of Schmidt; Lidl-Niederreiter 5.41).
    `LegG.KuperbergDHSP`  Kuperberg's dihedral hidden subgroup algorithm (SIAM J. Comput. 35 (2005), Thm. 1.1).
  Theorem 1  `theorem1`        success probability >= (1 - d/q)^2 / d (exact formula sum_j |H_j \ {D}|^2/q^2 in LegF).
  Theorem 2  `theorem2`        cost 2^{C' sqrt(log2 p)} assuming WeilBound and KuperbergDHSP.
  Theorem 3  `theorem3_even`   n even: M independent runs of the exact one-run distribution (LegModel.runProb:
                               nonzero flag, direction k0, line outcome w, as computed in LegB), a deterministic
                               linear solve for (s, M), and the output f_hat; failure <= delta + 2M/q
                               for q >= 62 and M >= 8 d + 16 ln(1/delta), d = n + n(n+1)/2.
  Theorem 3  `theorem3_odd`    n = m+1 odd (m even): hyperplane reduction (LegE); phase 1 estimates s from the
                               centres of the restrictions to four hyperplanes (two normals, two offsets), phase 2
                               runs three hyperplanes through -s' and recovers C = A/D from three restricted
                               Gram matrices; for every generic choice of normals and offset (independent normals,
                               Q*(nu_i) != 0, D_H != 0 at the four phase-1 hyperplanes) the failure probability is
                               <= delta + 14 M/q for q >= 62, M >= 8 d + 16 ln(7/delta), d = m + m(m+1)/2.
                               SCOPE: the probability over the random choice of (nu, beta) being generic is not
                               formalized; `Generic` is an explicit hypothesis.
-/

namespace LegMain

open LegModel

/-! ### Theorem 1 -/

/-- **Theorem 1 (hidden constant term).** For `f = h - D` with `h` known of degree `1 ≤ d < q`, `χ` a nontrivial
multiplicative character and `ψ` a primitive additive character, the success probability of the algorithm
(rank register, amplitude of the outcome `D`; the exact value is `Σ_j |H_j ∖ {D}|² / q²`, see `LegF.success_exact`)
is at least `(1 - d/q)² / d`. -/
theorem theorem1 {F : Type*} [Field F] [Fintype F] [DecidableEq F] (χ : MulChar F ℂ) (hχ : χ ≠ 1)
    (ψ : AddChar F ℂ) (hψ : ψ.IsPrimitive) (h : Polynomial F) (hd : 1 ≤ h.natDegree)
    (hq : h.natDegree < Fintype.card F) (D : F) :
    (1 - (h.natDegree : ℝ) / Fintype.card F) ^ 2 / h.natDegree ≤ LegF.successProb χ ψ h D :=
  LegF.theorem1 χ hχ ψ hψ h hd hq D

/-- Non-vacuity of Theorem 1: the hypotheses hold in `ZMod 5` with `h = X²`, `D = 0`, where the probability is
exactly `8/25`, and the conclusion fails without `d < q` (`ZMod 3`, `h = X⁵ - X`). -/
theorem theorem1_content :
    (∃ (χ : MulChar (ZMod 5) ℂ) (ψ : AddChar (ZMod 5) ℂ) (h : Polynomial (ZMod 5)),
      χ ≠ 1 ∧ ψ.IsPrimitive ∧ 1 ≤ h.natDegree ∧ h.natDegree < Fintype.card (ZMod 5) ∧
      LegF.successProb χ ψ h 0 = 8 / 25 ∧
      (1 - (h.natDegree : ℝ) / Fintype.card (ZMod 5)) ^ 2 / h.natDegree ≤ LegF.successProb χ ψ h 0) ∧
    (∀ (χ : MulChar (ZMod 3) ℂ) (ψ : AddChar (ZMod 3) ℂ),
      LegF.successProb χ ψ (Polynomial.X ^ 5 - Polynomial.X : Polynomial (ZMod 3)) 0 <
        (1 - ((Polynomial.X ^ 5 - Polynomial.X : Polynomial (ZMod 3)).natDegree : ℝ) / Fintype.card (ZMod 3)) ^ 2 /
          (Polynomial.X ^ 5 - Polynomial.X : Polynomial (ZMod 3)).natDegree) :=
  ⟨LegF.theorem1_content, fun χ ψ => LegF.theorem1_fails_without_degree_bound χ ψ⟩

/-! ### Theorem 2 -/

/-- **Theorem 2 (all squarefree monic quadratics over `F_p`), assuming `WeilBound` and `KuperbergDHSP`.**
The cost of the restart loop (offsets, coset states, Kuperberg decoder, Theorem 1 step with candidate test)
is at most `2^{C' √(log₂ p)}`, with injectivity of `f₀` for all but a `1/2` fraction of offset tuples, uniform
labels (exactly), and success probability `≥ 1/16` per round. See `LegG.theorem2_cost`. -/
theorem theorem2 (hW : LegG.WeilBound) (hK : LegG.KuperbergDHSP) (C1 : ℝ) :
    ∃ C' : ℝ, 0 < C' ∧ ∀ (p : ℕ) [Fact p.Prime], 17 ≤ p → ∀ (s D : ZMod p), D ≠ 0 →
      ∀ (Q1 : ℕ) (θ : ℝ), (Q1 : ℝ) ≤ (2 : ℝ) ^ (C1 * Real.sqrt (Real.logb 2 p)) →
        (1 - 2 / (p : ℝ)) ^ 2 / 2 ≤ θ → θ ≤ 1 →
        ∃ (m N T : ℕ) (Dec : LegG.Decoder p N),
          (m : ℝ) ≤ 200 * (Real.log p + 1) + 1 ∧
          2 * ((Finset.univ : Finset (Fin m → ZMod p)).filter fun A =>
            ¬ Function.Injective (LegendreRecon.f0 (fun y => quadraticChar (ZMod p) y) s D A)).card ≤ p ^ m ∧
          (∀ A : Fin m → ZMod p,
            Function.Injective (LegendreRecon.f0 (fun y => quadraticChar (ZMod p) y) s D A) →
            1 / 2 ≤ LegG.processSuccess (LegendreRecon.f0 (fun y => quadraticChar (ZMod p) y) s D A) Dec (2 * s)) ∧
          1 / 16 ≤ LegG.roundSuccess s D m Dec θ ∧ LegG.roundSuccess s D m Dec θ ≤ 1 ∧
          LegG.expectedRounds (LegG.roundSuccess s D m Dec θ) * (2 * m * N + Q1 + T) ≤
            (2 : ℝ) ^ (C' * Real.sqrt (Real.logb 2 p)) :=
  LegG.theorem2_cost hW hK C1

/-- Non-vacuity of Theorem 2: the side hypotheses are satisfiable (`Q₁ = 0`, `θ = 1`), the statement of
`KuperbergAt` holds at the primes `2` and `3` (so the hypothesis `KuperbergDHSP` is not contradictory at small
primes), the conclusion of `WeilBound` holds for linear `f` and fails for the square `f = X²` (so the
hypothesis "not `c g²`" is needed), and the injectivity bound fails with no offsets. -/
theorem theorem2_content :
    (∀ (C1 : ℝ) (p : ℕ), 17 ≤ p → ((0 : ℕ) : ℝ) ≤ (2 : ℝ) ^ (C1 * Real.sqrt (Real.logb 2 p)) ∧
        (1 - 2 / (p : ℝ)) ^ 2 / 2 ≤ 1 ∧ (1 : ℝ) ≤ 1) ∧
    LegG.KuperbergAt 1 2 ∧ LegG.KuperbergAt 1 3 ∧
    (∀ (p : ℕ) [Fact p.Prime], p ≠ 2 → ∀ c : ZMod p,
      |∑ a : ZMod p, (quadraticChar (ZMod p) ((Polynomial.X + Polynomial.C c : Polynomial (ZMod p)).eval a) : ℝ)| ≤
        ((1 : ℝ) - 1) * Real.sqrt p) ∧
    (∀ (p : ℕ) [Fact p.Prime], p ≠ 2 →
      ¬ |∑ a : ZMod p, (quadraticChar (ZMod p) ((Polynomial.X ^ 2 : Polynomial (ZMod p)).eval a) : ℝ)| ≤
        ((1 : ℝ) - 1) * Real.sqrt p) :=
  ⟨fun C1 p hp => LegG.theorem2_cost_side_hyps C1 p hp, LegG.kuperbergAt_two, LegG.kuperbergAt_three,
    fun p _ hp c => LegG.weil_linear hp c, fun p _ hp => LegG.weil_square_fails hp⟩

/-! ### Theorem 3, n even -/

/-- **Theorem 3 (quadrics in `n ≥ 2` variables), `n` even.** Let `F` be a finite field of odd characteristic with
`q ≥ 62` elements, `χ` its quadratic character (any nontrivial quadratic `χ`), `ψ` a primitive additive character,
`f(x) = (x + s)ᵀ A (x + s) - D` with `A` symmetric invertible and `D ≠ 0`. One run measures a sample `(k₀, w)`
with the exact probabilities `LegModel.runProb` (nonzero flag with probability `N/qⁿ`, direction `k₀` of the
Fourier measurement, outcome `w` of the transform of the line state; all computed from the dual formula `(★)`
in `LegA`, `LegB`), or is discarded. The classical post-processing `LegModel.recover` solves the sampled
equations `w² + 2 w (k₀·s') + k₀ᵀ M' k₀ = 0` for `(s', M')` (`M'` symmetric) and the output
`f̂(x) = c ((x + s')ᵀ (s' s'ᵀ - M')⁻¹ (x + s') - 1)` uses one classical query `χ(f(-s'))` to fix `χ(c)`.
For `M ≥ 8 d + 16 ln(1/δ)` independent runs, `d = n + n(n+1)/2`, the probability that the solve does not return
`(s, s sᵀ - D A⁻¹)` or the output does not satisfy `χ(f̂) = χ(f)` on all of `Fⁿ` is at most `δ + 2M/q`.
Queries: `M + 1 = O(n² + log(1/δ))`. The time bound and the quantum circuits are not formalised. -/
theorem theorem3_even {F : Type*} [Field F] [Fintype F] [DecidableEq F] (χ : MulChar F ℂ) (hχ : χ ≠ 1)
    (hq : χ.IsQuadratic) (ψ : AddChar F ℂ) (hψ : ψ.IsPrimitive) (h2 : (2 : F) ≠ 0) {n : ℕ} (hn : Even n)
    (hn2 : 2 ≤ n) (A : Matrix (Fin n) (Fin n) F) (hA : A.IsSymm) (hdet : IsUnit A.det) {D : F} (hD : D ≠ 0)
    (s : Fin n → F) (hq62 : (62 : ℝ) ≤ Fintype.card F) (δ : ℝ) (hδ : 0 < δ) (hδ1 : δ ≤ 1) (M : ℕ)
    (hM : 8 * ((n + n * (n + 1) / 2 : ℕ) : ℝ) + 16 * Real.log (1 / δ) ≤ M) :
    runsExp (runProb ψ A s D) M (fun l => if Good A s D χ l then 0 else 1) ≤ δ + 2 * M / Fintype.card F :=
  even_failure χ hχ hq ψ hψ h2 hn hn2 A hA hdet hD s hq62 δ hδ hδ1 M hM

/-- With `M = ⌈8 d + 16 ln(1/δ)⌉` runs: `M ≤ 8 d + 16 ln(1/δ) + 1 = O(n² + log(1/δ))` and the failure probability is
at most `δ + (16 d + 32 ln(1/δ) + 2)/q = δ + O((n² + log(1/δ))/q)`. -/
theorem theorem3_even_explicit {F : Type*} [Field F] [Fintype F] [DecidableEq F] (χ : MulChar F ℂ) (hχ : χ ≠ 1)
    (hq : χ.IsQuadratic) (ψ : AddChar F ℂ) (hψ : ψ.IsPrimitive) (h2 : (2 : F) ≠ 0) {n : ℕ} (hn : Even n)
    (hn2 : 2 ≤ n) (A : Matrix (Fin n) (Fin n) F) (hA : A.IsSymm) (hdet : IsUnit A.det) {D : F} (hD : D ≠ 0)
    (s : Fin n → F) (hq62 : (62 : ℝ) ≤ Fintype.card F) (δ : ℝ) (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    ∃ M : ℕ, (M : ℝ) ≤ 8 * ((n + n * (n + 1) / 2 : ℕ) : ℝ) + 16 * Real.log (1 / δ) + 1 ∧
      runsExp (runProb ψ A s D) M (fun l => if Good A s D χ l then 0 else 1) ≤
        δ + (16 * ((n + n * (n + 1) / 2 : ℕ) : ℝ) + 32 * Real.log (1 / δ) + 2) / Fintype.card F := by
  have hlog : 0 ≤ Real.log (1 / δ) := Real.log_nonneg (by rw [le_div_iff₀ hδ]; linarith)
  set B : ℝ := 8 * ((n + n * (n + 1) / 2 : ℕ) : ℝ) + 16 * Real.log (1 / δ) with hB
  have hB0 : 0 ≤ B := by positivity
  refine ⟨⌈B⌉₊, ?_, ?_⟩
  · have := Nat.ceil_lt_add_one hB0; linarith
  · have h := theorem3_even χ hχ hq ψ hψ h2 hn hn2 A hA hdet hD s hq62 δ hδ hδ1 ⌈B⌉₊ (Nat.le_ceil B)
    have hM : (⌈B⌉₊ : ℝ) ≤ B + 1 := (Nat.ceil_lt_add_one hB0).le
    have hq0 : (0 : ℝ) < Fintype.card F := by linarith
    refine h.trans ?_
    have : 2 * (⌈B⌉₊ : ℝ) / Fintype.card F ≤ (16 * ((n + n * (n + 1) / 2 : ℕ) : ℝ) + 32 * Real.log (1 / δ) + 2) / Fintype.card F := by
      apply div_le_div_of_nonneg_right _ hq0.le
      rw [hB] at hM; linarith
    linarith

/-- Without enough runs the conclusion fails: with `M = 0` the solve cannot return the pair, so the failure
probability is `1 > δ + 0` for `δ < 1`. -/
theorem theorem3_even_fails_without_runs {F : Type*} [Field F] [Fintype F] [DecidableEq F] (χ : MulChar F ℂ)
    (ψ : AddChar F ℂ) {n : ℕ} (hn1 : 1 ≤ n) (A : Matrix (Fin n) (Fin n) F) (s : Fin n → F) (D : F) :
    runsExp (runProb ψ A s D) 0 (fun l => if Good A s D χ l then 0 else 1) = 1 := by
  rw [runsExp_zero]
  have hnone : recover ([] : List (Outcome n F)) = none := by
    classical
    unfold recover
    rw [dif_neg]
    rintro ⟨u, hu, huniq⟩
    have h0 : (0 : Wsp n F) ∈ eqSol ([] : List (Outcome n F)) := ⟨Matrix.isSymm_zero, by simp⟩
    have h1 : ((fun _ => 1 : Fin n → F), (0 : Matrix (Fin n) (Fin n) F)) ∈ eqSol ([] : List (Outcome n F)) :=
      ⟨Matrix.isSymm_zero, by simp⟩
    have e0 := huniq _ h0
    have e1 := huniq _ h1
    have := congrArg Prod.fst (e1.trans e0.symm)
    have := congrFun this ⟨0, hn1⟩
    simp at this
  have : ¬ Good A s D χ [] := fun h => by have h1 := h.1; rw [hnone] at h1; simp at h1
  simp [this]

/-! ### Non-vacuity of Theorem 3, n even -/

/-- The hypotheses of `theorem3_even` hold together: `F = ZMod 67` (`q = 67 ≥ 62`), `n = 2`, `A = 1`, `D = 1`,
`s = 0`, `χ` the quadratic character, `ψ` the standard primitive character, `δ = 1/2`, `M = 60`; and the conclusion
then reads `failure ≤ 1/2 + 120/67`. -/
theorem theorem3_even_content :
    have : Fact (Nat.Prime 67) := ⟨by norm_num⟩
    ∃ (χ : MulChar (ZMod 67) ℂ) (ψ : AddChar (ZMod 67) ℂ),
      χ ≠ 1 ∧ χ.IsQuadratic ∧ ψ.IsPrimitive ∧ (2 : ZMod 67) ≠ 0 ∧ Even 2 ∧ 2 ≤ 2 ∧
      (1 : Matrix (Fin 2) (Fin 2) (ZMod 67)).IsSymm ∧ IsUnit (1 : Matrix (Fin 2) (Fin 2) (ZMod 67)).det ∧
      (1 : ZMod 67) ≠ 0 ∧ (62 : ℝ) ≤ Fintype.card (ZMod 67) ∧
      (8 * ((2 + 2 * (2 + 1) / 2 : ℕ) : ℝ) + 16 * Real.log (1 / (1 / 2 : ℝ)) ≤ (60 : ℕ)) ∧
      runsExp (runProb ψ (1 : Matrix (Fin 2) (Fin 2) (ZMod 67)) (0 : Fin 2 → ZMod 67) 1) 60
          (fun l => if Good (1 : Matrix (Fin 2) (Fin 2) (ZMod 67)) (0 : Fin 2 → ZMod 67) 1 χ l then 0 else 1) ≤
        1 / 2 + 2 * (60 : ℕ) / Fintype.card (ZMod 67) := by
  have hp : Fact (Nat.Prime 67) := ⟨by norm_num⟩
  have hring : ringChar (ZMod 67) ≠ 2 := by rw [ZMod.ringChar_zmod_n]; norm_num
  obtain ⟨hχ, hq, -⟩ := LegendreRecon.gauss_hypotheses hring
  have hψ : (ZMod.stdAddChar (N := 67) : AddChar (ZMod 67) ℂ).IsPrimitive := ZMod.isPrimitive_stdAddChar 67
  have h2 : (2 : ZMod 67) ≠ 0 := fun h => by
    have := (ZMod.natCast_eq_zero_iff 2 67).1 (by exact_mod_cast h); omega
  have hcard : (62 : ℝ) ≤ Fintype.card (ZMod 67) := by rw [ZMod.card]; norm_num
  have hlog : Real.log (1 / (1 / 2 : ℝ)) ≤ 1 := by
    have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 1 / (1 / 2))
    norm_num at this ⊢; linarith
  have hM : (8 * ((2 + 2 * (2 + 1) / 2 : ℕ) : ℝ) + 16 * Real.log (1 / (1 / 2 : ℝ)) ≤ (60 : ℕ)) := by
    norm_num; norm_num at hlog; linarith
  refine ⟨_, ZMod.stdAddChar (N := 67), hχ, hq, hψ, h2, even_two, le_rfl, Matrix.isSymm_one, by simp,
    one_ne_zero, hcard, hM, ?_⟩
  exact theorem3_even _ hχ hq _ hψ h2 even_two le_rfl 1 Matrix.isSymm_one (by simp) one_ne_zero 0 hcard
    (1 / 2) (by norm_num) (by norm_num) 60 hM

/-! ### Theorem 3, odd `n` -/

/-- **Theorem 3 (`n = m + 1` odd, `m` even, `m ≥ 2`).** For every generic choice of three normals and an offset,
the two-phase hyperplane algorithm with `M` rounds per phase outputs a correct `f̂` (`OutOK`: the estimated centre
`s'` and matrix `C'` satisfy `χ(c((x+s')ᵀC'(x+s') - 1)) = χ(f(x))` for the admissible `c`) except with probability
at most `δ + 14 M / q`, provided `q ≥ 62` and `M ≥ 8 (m + m(m+1)/2) + 16 ln(7/δ)`. -/
theorem theorem3_odd {F : Type*} [Field F] [Fintype F] [DecidableEq F] (χ : MulChar F ℂ) (hχ : χ ≠ 1)
    (hq : χ.IsQuadratic) (ψ : AddChar F ℂ) (hψ : ψ.IsPrimitive) (h2 : (2 : F) ≠ 0) {m : ℕ}
    (hm : Even m) (hm2 : 2 ≤ m) (A : Matrix (Fin (m + 1)) (Fin (m + 1)) F) (hA : A.IsSymm)
    (hdet : IsUnit A.det) {D : F} (hD : D ≠ 0) (s : Fin (m + 1) → F) (ν : Fin 3 → Fin (m + 1) → F) (β : F)
    (hg : LegOdd.Generic A s D ν β) (hq62 : (62 : ℝ) ≤ Fintype.card F) (δ : ℝ) (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (M : ℕ) (hM : 8 * (numUnknowns m : ℝ) + 16 * Real.log (7 / δ) ≤ M) :
    LegOdd.oddFail χ ψ A s D ν β M ≤ δ + 14 * M / Fintype.card F :=
  LegOdd.odd_failure χ ψ A s D ν hχ hq hψ h2 hm hm2 hA hdet hD β hg hq62 δ hδ hδ1 M hM

/-- Non-vacuity of `theorem3_odd`: `F = ZMod 67`, `n = 3`, `A = 1`, `D = 1`, `s = 0`, normals the standard basis,
`β = 2`, `δ = 1/2`, `M = 300`; all hypotheses hold and the conclusion reads `failure ≤ 1/2 + 14·300/67`. -/
theorem theorem3_odd_content :
    have : Fact (Nat.Prime 67) := ⟨by norm_num⟩
    ∃ (χ : MulChar (ZMod 67) ℂ) (ψ : AddChar (ZMod 67) ℂ),
      χ ≠ 1 ∧ χ.IsQuadratic ∧ ψ.IsPrimitive ∧ (2 : ZMod 67) ≠ 0 ∧ Even 2 ∧ 2 ≤ 2 ∧
      (1 : Matrix (Fin 3) (Fin 3) (ZMod 67)).IsSymm ∧ IsUnit (1 : Matrix (Fin 3) (Fin 3) (ZMod 67)).det ∧
      (1 : ZMod 67) ≠ 0 ∧
      LegOdd.Generic (1 : Matrix (Fin 3) (Fin 3) (ZMod 67)) (0 : Fin 3 → ZMod 67) 1
        (fun i => Pi.single i 1) 2 ∧
      (62 : ℝ) ≤ Fintype.card (ZMod 67) ∧
      (8 * (numUnknowns 2 : ℝ) + 16 * Real.log (7 / (1 / 2 : ℝ)) ≤ (300 : ℕ)) ∧
      LegOdd.oddFail χ ψ (1 : Matrix (Fin 3) (Fin 3) (ZMod 67)) (0 : Fin 3 → ZMod 67) 1
          (fun i => Pi.single i 1) 2 300 ≤ 1 / 2 + 14 * (300 : ℕ) / Fintype.card (ZMod 67) := by
  have n2a : (2 : ZMod 67) ≠ 1 := by decide
  have n2b : (2 : ZMod 67) ≠ -1 := by decide
  have n3a : (2 + 1 : ZMod 67) ≠ 1 := by decide
  have n3b : (2 + 1 : ZMod 67) ≠ -1 := by decide
  have hp : Fact (Nat.Prime 67) := ⟨by norm_num⟩
  have hring : ringChar (ZMod 67) ≠ 2 := by rw [ZMod.ringChar_zmod_n]; norm_num
  obtain ⟨hχ, hq, -⟩ := LegendreRecon.gauss_hypotheses hring
  have hψ : (ZMod.stdAddChar (N := 67) : AddChar (ZMod 67) ℂ).IsPrimitive := ZMod.isPrimitive_stdAddChar 67
  have h2 : (2 : ZMod 67) ≠ 0 := fun h => by
    have := (ZMod.natCast_eq_zero_iff 2 67).1 (by exact_mod_cast h); omega
  have hcard : (62 : ℝ) ≤ Fintype.card (ZMod 67) := by rw [ZMod.card]; norm_num
  have hlog : Real.log (7 / (1 / 2 : ℝ)) ≤ 13 := by
    have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 7 / (1 / 2))
    norm_num at this ⊢; linarith
  have hM : (8 * (numUnknowns 2 : ℝ) + 16 * Real.log (7 / (1 / 2 : ℝ)) ≤ (300 : ℕ)) := by
    have : numUnknowns 2 = 5 := by decide
    rw [this]; norm_num; norm_num at hlog; linarith
  have hQ : ∀ i : Fin 3, LegE.Qstar (1 : Matrix (Fin 3) (Fin 3) (ZMod 67)) (Pi.single i 1) ≠ 0 := by
    intro i; fin_cases i <;> simp [LegE.Qstar]
  have hDH : ∀ b : ZMod 67, b ≠ 1 ∧ b ≠ -1 → ∀ i : Fin 3, LegE.DH (1 : Matrix (Fin 3) (Fin 3) (ZMod 67)) 0 1 (Pi.single i 1) b ≠ 0 := by
    intro b hb i
    have hQ1 : LegE.Qstar (1 : Matrix (Fin 3) (Fin 3) (ZMod 67)) (Pi.single i 1) = 1 := by
      fin_cases i <;> simp [LegE.Qstar]
    simp only [LegE.DH, hQ1, dotProduct_zero, add_zero, div_one]
    intro h
    have : (b - 1) * (b + 1) = 0 := by linear_combination -h
    rcases mul_eq_zero.1 this with h | h
    · exact hb.1 (sub_eq_zero.1 h)
    · exact hb.2 (eq_neg_of_add_eq_zero_left h)
  have hg : LegOdd.Generic (1 : Matrix (Fin 3) (Fin 3) (ZMod 67)) (0 : Fin 3 → ZMod 67) 1
      (fun i => Pi.single i 1) 2 :=
    { ind := by
        have := (Pi.basisFun (ZMod 67) (Fin 3)).linearIndependent
        convert this using 1
        ext i j; simp [Pi.basisFun_apply]
      Q := hQ
      D00 := hDH 2 ⟨n2a, n2b⟩ 0
      D01 := hDH (2 + 1) ⟨n3a, n3b⟩ 0
      D10 := hDH 2 ⟨n2a, n2b⟩ 1
      D11 := hDH (2 + 1) ⟨n3a, n3b⟩ 1 }
  refine ⟨_, ZMod.stdAddChar (N := 67), hχ, hq, hψ, h2, even_two, le_rfl, Matrix.isSymm_one, by simp,
    one_ne_zero, hg, hcard, hM, ?_⟩
  exact theorem3_odd _ hχ hq _ hψ h2 even_two le_rfl 1 Matrix.isSymm_one (by simp) one_ne_zero 0 _ 2 hg hcard
    (1 / 2) (by norm_num) (by norm_num) 300 hM

end LegMain

#print axioms LegMain.theorem1
#print axioms LegMain.theorem1_content
#print axioms LegMain.theorem2
#print axioms LegMain.theorem2_content
#print axioms LegMain.theorem3_even
#print axioms LegMain.theorem3_even_explicit
#print axioms LegMain.theorem3_even_fails_without_runs
#print axioms LegMain.theorem3_even_content
#print axioms LegMain.theorem3_odd
#print axioms LegMain.theorem3_odd_content
