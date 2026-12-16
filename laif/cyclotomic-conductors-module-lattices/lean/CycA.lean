import Mathlib
set_option linter.unusedSimpArgs false
set_option linter.deprecated false
/-! Lemma 1, Theorem 1 (conductor 2^a m) and Proposition 2

Statements:
* `CycA.lemma1`: a module lattice of conductor `2^a * m` (`a ≥ 2`, `m` odd) and rank `k` gives, with the
  same Euclidean lattice and the isometry `ζ^m`, a module lattice of conductor `2^a`
  (ring `Z[y]/(y^(2^(a-1)) + 1)`) and rank `k * φ m`; the ring degree is `n' = 2^(a-1)` and
  `Λ` has `ℤ`-rank `k * φ(c) = (k φ m) * n'`.  `CycA.lemma1_matrix`: the matrix of `ζ^m` is the
  `m`-th power of that of `ζ`.
* `CycA.theorem1`: hypotheses `OneTheoremAB` (Theorems A, B of [1] at conductor `2^a`, abstract output
  predicate `ABSpec.Computed`) and `CanFiltCanonical` (the canonical filtration is determined by the
  Euclidean lattice and is fixed by isometries) imply the statements for conductor `c = 2^a m`
  at `(n', k') = (2^(a-1), k φ m)`, with `k' n' = k n` and the terms of the filtration
  `ℤ[ζ_c]`-submodules.
* `CycA.prop2`: scale table of Proposition 2, from `Remark239` ([1, Remark 23.9]) and `WriteCost`.

-/
open Polynomial

namespace CycA

/-! ### Algebra of the cyclotomic polynomials -/

theorem cyclotomic_two_pow (j : ℕ) : cyclotomic (2 ^ (j + 1)) ℤ = X ^ (2 ^ j) + 1 := by
  rw [cyclotomic_prime_pow_eq_geom_sum Nat.prime_two]
  simp [Finset.sum_range_succ, add_comm]

/-- `Φ_c ∣ X^(c/2) + 1` for `c = 2^a m`, `a ≥ 1`, `m` odd (`c/2 = 2^(a-1) m`). -/
theorem cyclotomic_dvd_pow_add_one (a m : ℕ) (hm : Odd m) :
    cyclotomic (2 ^ (a + 1) * m) ℤ ∣ X ^ (2 ^ a * m) + 1 := by
  have hm0 : 0 < m := hm.pos
  have hc : 0 < 2 ^ (a + 1) * m := by positivity
  set c := 2 ^ (a + 1) * m with hcdef
  have hξ : IsPrimitiveRoot (Complex.exp (2 * Real.pi * Complex.I / c)) c := by
    have := Complex.isPrimitiveRoot_exp c hc.ne'
    simpa using this
  set ξ := Complex.exp (2 * Real.pi * Complex.I / c)
  rw [cyclotomic_eq_minpoly hξ hc]
  apply minpoly.isIntegrallyClosed_dvd (hξ.isIntegral hc)
  have hN : (2 ^ a * m) < c := by
    rw [hcdef, pow_succ]; nlinarith [pow_pos (two_pos : 0 < 2) a]
  have hne : ξ ^ (2 ^ a * m) ≠ 1 := fun h => by
    have := hξ.pow_eq_one_iff_dvd _ |>.1 h
    exact absurd (Nat.le_of_dvd (by positivity) this) (by omega)
  have hsq : (ξ ^ (2 ^ a * m)) ^ 2 = 1 := by
    rw [← pow_mul]
    have : 2 ^ a * m * 2 = c := by rw [hcdef, pow_succ]; ring
    rw [this]; exact hξ.pow_eq_one
  have hprod : (ξ ^ (2 ^ a * m) - 1) * (ξ ^ (2 ^ a * m) + 1) = 0 := by
    linear_combination hsq
  have := (mul_eq_zero.1 hprod).resolve_left (sub_ne_zero.2 hne)
  simp [this]

theorem totient_two_pow_mul (a m : ℕ) (hm : Odd m) :
    Nat.totient (2 ^ (a + 1) * m) = 2 ^ a * Nat.totient m := by
  have hcop : Nat.Coprime (2 ^ (a + 1)) m :=
    Nat.Coprime.pow_left _ (Nat.coprime_two_left.2 hm)
  rw [Nat.totient_mul hcop, Nat.totient_prime_pow Nat.prime_two (Nat.succ_pos a)]
  simp

/-! ### Euclidean lattices and module lattices -/

/-- A Euclidean lattice: a free `ℤ`-module of finite rank with a symmetric positive definite
bilinear form with rational values. -/
structure EucLat where
  Λ : Type
  [acg : AddCommGroup Λ]
  B : Λ →ₗ[ℤ] Λ →ₗ[ℤ] ℚ
  symm : ∀ x y, B x y = B y x
  pos : ∀ x, x ≠ 0 → 0 < B x x
  [free : Module.Free ℤ Λ]
  [fin : Module.Finite ℤ Λ]

attribute [instance] EucLat.acg EucLat.free EucLat.fin

/-- A module lattice of conductor `c` and rank `k` ([1, Definition 9.3] for `c = 2^a`): a Euclidean
lattice of `ℤ`-rank `k φ(c)` with an isometry `ζ` with `Φ_c(ζ) = 0`. -/
structure ModLat (L : EucLat) (c k : ℕ) where
  ζ : Module.End ℤ L.Λ
  iso : ∀ x y, L.B (ζ x) (ζ y) = L.B x y
  root : aeval ζ (cyclotomic c ℤ) = 0
  rank : Module.finrank ℤ L.Λ = k * Nat.totient c

theorem iso_pow {L : EucLat} {c k : ℕ} (M : ModLat L c k) (n : ℕ) (x y : L.Λ) :
    L.B ((M.ζ ^ n) x) ((M.ζ ^ n) y) = L.B x y := by
  induction n generalizing x y with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', Module.End.mul_apply, Module.End.mul_apply, M.iso, ih]

theorem pow_root {L : EucLat} {a m k : ℕ} (hm : Odd m) (M : ModLat L (2 ^ (a + 1) * m) k) :
    (M.ζ ^ m) ^ (2 ^ a) + 1 = 0 := by
  have h := congrArg (fun p => aeval M.ζ p) (cyclotomic_dvd_pow_add_one a m hm).choose_spec
  simp only [map_mul, M.root, zero_mul, map_add, map_pow, aeval_X, map_one] at h
  rw [← pow_mul, mul_comm m (2 ^ a)]; simpa using h

/-- Lemma 1: `(Λ, ζ^m)` is a module lattice of conductor `2^a` and rank `k φ(m)`, with the same
Euclidean lattice. -/
def restrict (L : EucLat) (a m k : ℕ) (hm : Odd m) (M : ModLat L (2 ^ (a + 1) * m) k) :
    ModLat L (2 ^ (a + 1)) (k * Nat.totient m) where
  ζ := M.ζ ^ m
  iso := iso_pow M m
  root := by
    rw [cyclotomic_two_pow]; simpa using pow_root hm M
  rank := by
    rw [M.rank, totient_two_pow_mul a m hm, Nat.totient_prime_pow Nat.prime_two (Nat.succ_pos a)]
    simp; ring

theorem restrict_ζ (L : EucLat) (a m k : ℕ) (hm : Odd m) (M : ModLat L (2 ^ (a + 1) * m) k) :
    (restrict L a m k hm M).ζ = M.ζ ^ m := rfl

/-- The matrix of `ζ^m` in any basis is the `m`-th power of the matrix of `ζ`. -/
theorem lemma1_matrix {L : EucLat} {ι : Type*} [Fintype ι] [DecidableEq ι] (a m k : ℕ) (hm : Odd m)
    (M : ModLat L (2 ^ (a + 1) * m) k) (b : Module.Basis ι ℤ L.Λ) :
    LinearMap.toMatrix b b (restrict L a m k hm M).ζ = (LinearMap.toMatrix b b M.ζ) ^ m := by
  rw [restrict_ζ]
  exact (LinearMap.toMatrixAlgEquiv b).map_pow M.ζ m


/-- Lemma 1 in the notation of the README: `c = 2^a m`, `a ≥ 2`, `m` odd, `n' = 2^(a-1)`. -/
theorem lemma1 {L : EucLat} (a m k : ℕ) (ha : 2 ≤ a) (hm : Odd m) (M : ModLat L (2 ^ a * m) k) :
    ∃ M' : ModLat L (2 ^ a) (k * Nat.totient m), M'.ζ = M.ζ ^ m ∧
      Module.finrank ℤ L.Λ = (k * Nat.totient m) * 2 ^ (a - 1) := by
  obtain ⟨b, rfl⟩ : ∃ b, a = b + 1 := ⟨a - 1, by omega⟩
  refine ⟨restrict L b m k hm M, rfl, ?_⟩
  rw [(restrict L b m k hm M).rank, Nat.totient_prime_pow Nat.prime_two (Nat.succ_pos b)]
  simp

/-! ### Theorem 1 -/

/-- Abstract output predicates of Theorems A and B of [1].  `CanFilt L F`: `F` is the canonical
filtration of the Euclidean lattice `L` ([1, Section 9.2]); `Computed L n' k' s`: the statements
of Theorems A and B of [1] (filtration computed, SVP, SIVP, CVP solved within the factors of
[1, Theorem B]) hold for the Euclidean lattice `L` read as a module lattice of ring degree `n'`
and rank `k'`, within `s` steps; `Steps n' k'` is the step bound of [1] for `(n', k')`.
No machine model is fixed: the outputs enter only through these predicates. -/
structure ABSpec where
  CanFilt : (L : EucLat) → (ℕ → Submodule ℤ L.Λ) → Prop
  Computed : EucLat → ℕ → ℕ → ℕ → Prop
  Steps : ℕ → ℕ → ℕ

/-- Hypothesis: Theorems A and B of [1] for module lattices over the power-of-two ring
`Z[y]/(y^(n') + 1)`, `n' = 2^(a-1)`, `a ≥ 2` ([1, Theorems A, B]). -/
def OneTheoremAB (S : ABSpec) : Prop :=
  ∀ (L : EucLat) (a k' : ℕ), 2 ≤ a → ∀ _M : ModLat L (2 ^ a) k',
    S.Computed L (2 ^ (a - 1)) k' (S.Steps (2 ^ (a - 1)) k')

/-- Hypothesis: the canonical filtration is fixed by every isometry of the Euclidean lattice
([1, Section 9.2, Definition 15.6 and Lemma 15.7]: it is defined by the Euclidean lattice alone). -/
def CanFiltCanonical (S : ABSpec) : Prop :=
  ∀ (L : EucLat) (F : ℕ → Submodule ℤ L.Λ), S.CanFilt L F →
    ∀ φ : L.Λ ≃ₗ[ℤ] L.Λ, (∀ x y, L.B (φ x) (φ y) = L.B x y) → ∀ i, (F i).map (φ : L.Λ →ₗ[ℤ] L.Λ) = F i

/-- `ζ` is invertible as `ζ^N = -1`. -/
noncomputable def zetaEquiv {L : EucLat} {c k : ℕ} (M : ModLat L c k) (N : ℕ) (hN : 1 ≤ N)
    (h : M.ζ ^ N + 1 = 0) : L.Λ ≃ₗ[ℤ] L.Λ :=
  LinearEquiv.ofLinear M.ζ (-(M.ζ ^ (N - 1)))
    (by
      have : M.ζ * -(M.ζ ^ (N - 1)) = 1 := by
        rw [mul_neg, ← pow_succ', Nat.sub_add_cancel hN, eq_neg_of_add_eq_zero_left h, neg_neg]
      exact this)
    (by
      have : -(M.ζ ^ (N - 1)) * M.ζ = 1 := by
        rw [neg_mul, ← pow_succ, Nat.sub_add_cancel hN, eq_neg_of_add_eq_zero_left h, neg_neg]
      exact this)

theorem mem_of_zeta_stable {L : EucLat} {c k : ℕ} (M : ModLat L c k) (F : Submodule ℤ L.Λ)
    (hF : ∀ x ∈ F, M.ζ x ∈ F) (p : ℤ[X]) (x : L.Λ) (hx : x ∈ F) : aeval M.ζ p x ∈ F := by
  have hpow : ∀ n : ℕ, ∀ y ∈ F, (M.ζ ^ n) y ∈ F := by
    intro n
    induction n with
    | zero => intro y hy; simpa using hy
    | succ n ih => intro y hy; rw [pow_succ, Module.End.mul_apply]; exact ih _ (hF _ hy)
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simpa [map_add] using F.add_mem hp hq
  | monomial n r =>
    simp only [aeval_monomial, Module.End.mul_apply]
    have : (algebraMap ℤ (Module.End ℤ L.Λ)) r ((M.ζ ^ n) x) = r • (M.ζ ^ n) x := by simp
    rw [this]; exact F.smul_mem r (hpow n x hx)

/-- Theorem 1 (conductors `2^a m`): Theorems A, B of [1] at `(n', k') = (2^(a-1), k φ(m))`
give the statements for conductor `c`; `k' n' = k n`; the terms of the canonical filtration
are `ℤ[ζ_c]`-submodules. -/
theorem theorem1 (S : ABSpec) (hAB : OneTheoremAB S) (hC : CanFiltCanonical S)
    (a m k : ℕ) (ha : 2 ≤ a) (hm : Odd m) (M : ModLat L (2 ^ a * m) k) :
    S.Computed L (2 ^ (a - 1)) (k * Nat.totient m) (S.Steps (2 ^ (a - 1)) (k * Nat.totient m)) ∧
    2 ^ (a - 1) * (k * Nat.totient m) = k * Nat.totient (2 ^ a * m) ∧
    2 ^ (a - 1) ≤ Nat.totient (2 ^ a * m) ∧
    (∀ F, S.CanFilt L F → ∀ i, ∀ p : ℤ[X], ∀ x ∈ F i, aeval M.ζ p x ∈ F i) := by
  obtain ⟨b, rfl⟩ : ∃ b, a = b + 1 := ⟨a - 1, by omega⟩
  have htot := totient_two_pow_mul b m hm
  have hm0 : 0 < Nat.totient m := Nat.totient_pos.2 hm.pos
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact hAB L (b + 1) _ ha (restrict L b m k hm M)
  · rw [htot]; simp; ring
  · rw [htot]; simp; exact hm0
  · intro F hF i p x hx
    have hN : (M.ζ) ^ (2 ^ b * m) + 1 = 0 := by
      have h := congrArg (fun p => aeval M.ζ p) (cyclotomic_dvd_pow_add_one b m hm).choose_spec
      simp only [map_mul, M.root, zero_mul, map_add, map_pow, aeval_X, map_one] at h
      simpa using h
    have h1 : 1 ≤ 2 ^ b * m := Nat.one_le_iff_ne_zero.2 (by have := hm.pos; positivity)
    refine mem_of_zeta_stable M (F i) ?_ p x hx
    intro y hy
    have hfix := hC L F hF (zetaEquiv M _ h1 hN) (fun x y => M.iso x y) i
    rw [← hfix]
    exact ⟨y, hy, rfl⟩

/-! ### Content lemmas for Theorem 1: a module lattice of conductor 12 -/

/-- Matrix of `ζ_12 = i * ω` on the basis `1, ω, i, iω` of `Z[i] ⊗ Z[ω]`. -/
def Z12 : Matrix (Fin 4) (Fin 4) ℤ := !![0, 0, 0, 1; 0, 0, -1, 1; 0, -1, 0, 0; 1, -1, 0, 0]

theorem cyclotomic_twelve : cyclotomic 12 ℤ = X ^ 4 - X ^ 2 + 1 := by
  have h := cyclotomic_expand_eq_cyclotomic Nat.prime_two (n := 6) (by norm_num) ℤ
  have e : (12 : ℕ) = 6 * 2 := by norm_num
  rw [e, ← h, cyclotomic_six]
  simp only [map_add, map_sub, map_pow, expand_X, map_one]
  ring

theorem Z12_root : Z12 ^ 4 - Z12 ^ 2 + 1 = 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Z12, pow_succ, Matrix.mul_apply, Fin.sum_univ_four, Matrix.one_apply]

/-- The Euclidean form on `Z[ζ_12]`: two hexagonal lattices. -/
def form12 (x y : Fin 4 → ℤ) : ℤ :=
  2 * x 0 * y 0 - x 0 * y 1 - x 1 * y 0 + 2 * x 1 * y 1 +
  2 * x 2 * y 2 - x 2 * y 3 - x 3 * y 2 + 2 * x 3 * y 3

def euc12 : EucLat where
  Λ := Fin 4 → ℤ
  B := LinearMap.mk₂ ℤ (fun x y => ((form12 x y : ℤ) : ℚ))
    (by intro x x' y; simp [form12]; ring)
    (by intro c x y; simp [form12]; ring)
    (by intro x y y'; simp [form12]; ring)
    (by intro c x y; simp [form12]; ring)
  symm := by intro x y; simp [form12]; ring
  pos := by
    intro x hx
    simp only [LinearMap.mk₂_apply, form12]
    have : x 0 ≠ 0 ∨ x 1 ≠ 0 ∨ x 2 ≠ 0 ∨ x 3 ≠ 0 := by
      by_contra h
      push Not at h
      apply hx; ext i; fin_cases i <;> simp [h.1, h.2.1, h.2.2.1, h.2.2.2]
    have key : 0 < form12 x x := by
      unfold form12
      rcases this with h | h | h | h <;>
        nlinarith [sq_nonneg (x 0 - x 1), sq_nonneg (x 2 - x 3), sq_pos_of_ne_zero h,
          sq_nonneg (x 0), sq_nonneg (x 1), sq_nonneg (x 2), sq_nonneg (x 3)]
    exact_mod_cast key

theorem Z12_iso (x y : Fin 4 → ℤ) : form12 (Z12.mulVec x) (Z12.mulVec y) = form12 x y := by
  simp [form12, Z12, Matrix.mulVec, dotProduct, Fin.sum_univ_four]
  ring

theorem Z12_aeval : aeval (Matrix.toLinAlgEquiv' Z12 : Module.End ℤ (Fin 4 → ℤ))
    (cyclotomic (2 ^ 2 * 3) ℤ) = 0 := by
  have e : (2 ^ 2 * 3 : ℕ) = 12 := by norm_num
  rw [e, cyclotomic_twelve, Polynomial.aeval_algHom_apply]
  have h0 : aeval Z12 (X ^ 4 - X ^ 2 + 1 : ℤ[X]) = 0 := by simpa using Z12_root
  rw [h0, map_zero]

noncomputable def mod12 : ModLat euc12 (2 ^ 2 * 3) 1 where
  ζ := Matrix.toLinAlgEquiv' Z12
  iso := by
    intro x y
    show ((form12 (Z12.mulVec x) (Z12.mulVec y) : ℤ) : ℚ) = (form12 x y : ℚ)
    exact congrArg (fun z : ℤ => (z : ℚ)) (Z12_iso x y)
  root := Z12_aeval
  rank := by
    show Module.finrank ℤ (Fin 4 → ℤ) = 1 * Nat.totient (2 ^ 2 * 3)
    rw [Module.finrank_fintype_fun_eq_card]
    simp
    decide

/-- Specification in which everything holds. -/
def specTrue : ABSpec where
  CanFilt := fun L F => F = fun _ => (⊥ : Submodule ℤ L.Λ)
  Computed := fun _ _ _ _ => True
  Steps := fun _ _ => 0

/-- Specification in which no lattice is ever solved. -/
def specFalse : ABSpec where
  CanFilt := fun L F => F = fun _ => (⊥ : Submodule ℤ L.Λ)
  Computed := fun _ _ _ _ => False
  Steps := fun _ _ => 0

theorem specTrue_hyp : OneTheoremAB specTrue ∧ CanFiltCanonical specTrue := by
  refine ⟨fun _ _ _ _ _ => trivial, ?_⟩
  intro L F hF φ _ i
  rw [hF]; simp

theorem specFalse_canon : CanFiltCanonical specFalse := by
  intro L F hF φ _ i
  rw [hF]; simp

/-- Content of Theorem 1: the hypotheses hold in an instance (with a module lattice of
conductor `12 = 2^2 * 3` at hand, `k = 1`, `k' = 2`, `n' = 2`), and the conclusion fails
when `OneTheoremAB` is dropped. -/
theorem theorem1_content :
    (OneTheoremAB specTrue ∧ CanFiltCanonical specTrue ∧
      specTrue.Computed euc12 (2 ^ (2 - 1)) (1 * Nat.totient 3)
        (specTrue.Steps (2 ^ (2 - 1)) (1 * Nat.totient 3))) ∧
    (CanFiltCanonical specFalse ∧ ¬ OneTheoremAB specFalse ∧
      ¬ specFalse.Computed euc12 (2 ^ (2 - 1)) (1 * Nat.totient 3)
        (specFalse.Steps (2 ^ (2 - 1)) (1 * Nat.totient 3))) := by
  refine ⟨⟨specTrue_hyp.1, specTrue_hyp.2, trivial⟩, specFalse_canon, ?_, fun h => h⟩
  intro h
  have := theorem1 specFalse h specFalse_canon 2 3 1 le_rfl (by decide) mod12
  exact this.1

#print axioms lemma1
#print axioms theorem1
#print axioms theorem1_content

/-! ### Examples of Theorem 1: `φ(m)` and `k'` -/

theorem phi_examples :
    Nat.totient 3 = 2 ∧ Nat.totient 9 = 6 ∧ Nat.totient 5 = 4 ∧ Nat.totient 17 = 16 ∧
    Nat.totient 257 = 256 ∧ Nat.totient 65537 = 65536 ∧ Nat.totient 15 = 8 := by
  have h257 : Nat.Prime 257 := by norm_num
  have h65537 : Nat.Prime 65537 := by norm_num
  refine ⟨by decide, by decide, by decide, by decide, ?_, ?_, by decide⟩
  · simpa using Nat.totient_prime h257
  · simpa using Nat.totient_prime h65537

/-- Rank used in [1]: `k' = k φ(m)`. -/
theorem rank_used (k : ℕ) :
    k * Nat.totient 3 = 2 * k ∧ k * Nat.totient 9 = 6 * k ∧ k * Nat.totient 15 = 8 * k := by
  refine ⟨?_, ?_, ?_⟩ <;> [rw [show Nat.totient 3 = 2 by decide]; rw [show Nat.totient 9 = 6 by decide];
    rw [show Nat.totient 15 = 8 by decide]] <;> ring

/-! ### Proposition 2 -/

/-- An execution of the algorithm of Theorem A of [1] on a module lattice of ring degree `n` and
rank `k`: the largest `ℤ`-rank of a lattice on which the Gaussian sampler is called, and the
number of steps. -/
structure Run where
  n : ℕ
  k : ℕ
  rank : ℕ
  steps : ℕ

/-- Hypothesis [1, Remark 23.9]: in every terminating execution the Gaussian sampler is called on
a lattice of rank over `ℤ` greater than `n^(52 k^2)`. -/
def Remark239 (Term : Run → Prop) : Prop :=
  ∀ r, Term r → r.n ^ (52 * r.k ^ 2) < r.rank

/-- Cost model: writing down one vector of a lattice of `ℤ`-rank `ρ` takes at least `ρ` steps. -/
def WriteCost (Term : Run → Prop) : Prop :=
  ∀ r, Term r → r.rank ≤ r.steps

/-- Scale arithmetic: for `n = 2^e` and `52 k² e = E` every terminating run has more than `2^E`
steps. -/
theorem prop2_scale (Term : Run → Prop) (h1 : Remark239 Term) (h2 : WriteCost Term)
    (e k E : ℕ) (hE : 52 * k ^ 2 * e = E) (r : Run) (hr : Term r) (hn : r.n = 2 ^ e)
    (hk : r.k = k) : 2 ^ E ≤ r.steps := by
  have := h1 r hr
  rw [hn, hk, ← pow_mul, mul_comm e, hE] at this
  exact (this.le).trans (h2 r hr)

/-- Rows of the table: `(n = 2^e, k, E)`. -/
def table : List (ℕ × ℕ × ℕ) :=
  [(8, 5, 10400), (8, 7, 20384), (8, 9, 33696), (8, 9, 33696), (8, 12, 59904), (8, 16, 106496),
   (9, 2, 1872), (10, 2, 2080)]

/-- The exponents of the table are `52 k² e`. -/
theorem table_arith : ∀ x ∈ table, 52 * x.2.1 ^ 2 * x.1 = x.2.2 := by decide

/-- Module ranks `k = d + m + 1` for Module-LWE with `d` = module rank and `m` samples. -/
theorem table_rank :
    2 + 2 + 1 = 5 ∧ 3 + 3 + 1 = 7 ∧ 4 + 4 + 1 = 9 ∧ 4 + 4 + 1 = 9 ∧ 5 + 6 + 1 = 12 ∧
    7 + 8 + 1 = 16 := by decide

/-- Proposition 2: every row of the table. -/
theorem prop2 (Term : Run → Prop) (h1 : Remark239 Term) (h2 : WriteCost Term) :
    ∀ x ∈ table, ∀ r : Run, Term r → r.n = 2 ^ x.1 → r.k = x.2.1 → 2 ^ x.2.2 ≤ r.steps := by
  intro x hx r hr hn hk
  exact prop2_scale Term h1 h2 x.1 x.2.1 x.2.2 (table_arith x hx) r hr hn hk

/-- Content of Proposition 2, for every `n = 2^e` and `k`: a run satisfying both hypotheses
exists, and without the hypotheses the conclusion fails.  (The ML-KEM-512 row is `e = 8`, `k = 5`.) -/
theorem prop2_content (e k : ℕ) :
    (∃ r : Run, r.n = 2 ^ e ∧ r.k = k ∧ 2 ^ (52 * k ^ 2 * e) ≤ r.steps ∧
      Remark239 (fun r' => r' = r) ∧ WriteCost (fun r' => r' = r)) ∧
    (∃ (Term : Run → Prop) (r : Run), Term r ∧ r.n = 2 ^ e ∧ r.k = k ∧
      ¬ 2 ^ (52 * k ^ 2 * e) ≤ r.steps) := by
  have e1 : (2 ^ e) ^ (52 * k ^ 2) = 2 ^ (52 * k ^ 2 * e) := by
    rw [← pow_mul, mul_comm e]
  refine ⟨⟨⟨2 ^ e, k, 2 ^ (52 * k ^ 2 * e) + 1, 2 ^ (52 * k ^ 2 * e) + 1⟩, rfl, rfl,
    Nat.le_succ _, ?_, ?_⟩,
    ⟨fun r => r = ⟨2 ^ e, k, 0, 0⟩, ⟨2 ^ e, k, 0, 0⟩, rfl, rfl, rfl, ?_⟩⟩
  · intro r hr; subst hr; show (2 ^ e) ^ (52 * k ^ 2) < 2 ^ (52 * k ^ 2 * e) + 1
    rw [e1]; exact Nat.lt_succ_self _
  · intro r hr; subst hr; exact le_rfl
  · show ¬ 2 ^ (52 * k ^ 2 * e) ≤ 0
    exact fun h => (pow_pos (by norm_num : 0 < 2) _).ne' (Nat.le_zero.1 h)

#print axioms prop2
#print axioms prop2_content

end CycA
