import Mathlib
import MlweB
import MlweC
import U11M3_Main
import U11M7_Interface
import U11N9_Main

/-!
# Concrete cyclotomic parameters and module lattices

Constructs concrete cyclotomic solver parameters and standard module lattices `ℤ^{P.n}` for
`O = ℤ[x]/(x^{P.N} + 1)`:

* `stdModLat P`: the integer lattice `ℤ^{P.n}` as an `O`-module lattice, with unit Gram-Schmidt
  norms (`norm_gramSchmidt_stdModLat`);
* `par16` (`c = 32`, `N = φ(32) = 16`, rank `d = 1`, dimension `n = 16`, prime `q = 257`),
  `par16_c16` (`c = 16`, `N = φ(16) = 8`, rank `d = 2`, dimension `n = 16`, prime `q = 257`),
  and `par8` (`c = 16`, `N = φ(16) = 8`, rank `d = 1`, dimension `n = 8`, prime `q = 257`);
* `lat16`, `lat16_c16`, `lat8`, and `R_val = 2^15`;
* conductor validity (`MlweC.Cond`), primality of `q`, contraction bounds `contr ≤ 1 / 2`,
  exact round count `U11N9.roundCount = 2` at `r0 = 2 q`, and `U11M7.Discr` bounds.
-/

noncomputable section

open Real

namespace U11NV

/-! ## Standard `O`-module lattice `ℤ^{P.n}` -/

lemma sg_int {N : ℕ} [NeZero N] (c : Fin N) : ∃ s : ℤ, MlweM.sg c = s := by
  unfold MlweM.sg
  split_ifs
  · exact ⟨-1, by simp⟩
  · exact ⟨1, by simp⟩

/-- The standard integer lattice `ℤ^{P.n}` viewed as an `O`-module lattice for
`O = ℤ[x]/(x^{P.N} + 1)`. When `P.d = 1`, this is the rank-one ring-of-integers lattice `O`. -/
def stdModLat (P : MlweC.Par) [NeZero P.N] : U11M3.ModLat P where
  r := P.n
  b := fun i => EuclideanSpace.single i (1 : ℝ)
  indep := by
    have h := (EuclideanSpace.basisFun (Fin P.n) ℝ).toBasis.linearIndependent
    have e : (fun i : Fin P.n => (EuclideanSpace.single i (1 : ℝ) : U11M3.En P.n)) =
        ⇑(EuclideanSpace.basisFun (Fin P.n) ℝ).toBasis := by
      ext i : 1
      simp [EuclideanSpace.basisFun_apply]
    rw [e]
    exact h
  ratl := fun i j => ⟨if i = j then 1 else 0, by
    by_cases h : i = j <;> simp [h, eq_comm]⟩
  inv := by
    intro v hv
    rw [U11M3.mem_lat_single] at hv ⊢
    intro i
    obtain ⟨z, hz⟩ :=
      hv (finProdFinEquiv ((finProdFinEquiv.symm i).1 - 1, (finProdFinEquiv.symm i).2))
    obtain ⟨s, hs⟩ := sg_int (finProdFinEquiv.symm i).1
    exact ⟨s * z, by simp [U11M3.xmulBlock, hz, hs]⟩

/-- Gram-Schmidt orthogonalization fixes the standard basis of `stdModLat P`. -/
lemma gramSchmidt_stdModLat (P : MlweC.Par) [NeZero P.N] :
    InnerProductSpace.gramSchmidt ℝ (stdModLat P).b = (stdModLat P).b :=
  InnerProductSpace.gramSchmidt_of_orthogonal ℝ
    (EuclideanSpace.orthonormal_single (𝕜 := ℝ) (ι := Fin P.n)).2

/-- Every Gram-Schmidt vector of `stdModLat P` has Euclidean norm `1`. -/
lemma norm_gramSchmidt_stdModLat (P : MlweC.Par) [NeZero P.N] (j : Fin (stdModLat P).r) :
    ‖InnerProductSpace.gramSchmidt ℝ (stdModLat P).b j‖ = 1 := by
  rw [gramSchmidt_stdModLat]
  exact (EuclideanSpace.orthonormal_single (𝕜 := ℝ) (ι := Fin P.n)).1 j

/-- Discretization bound on `stdModLat P` reduces to `4 √n r ≤ R`. -/
lemma discr_stdModLat (P : MlweC.Par) [NeZero P.N] (R : ℕ) (r : ℝ)
    (h : 4 * Real.sqrt (P.n : ℝ) * r ≤ (R : ℝ)) :
    U11M7.Discr (stdModLat P) R r := by
  intro j
  rw [norm_gramSchmidt_stdModLat, mul_one]
  exact h

/-! ## Concrete cyclotomic parameters and lattices -/

/-- Prime modulus `q = 257`. -/
theorem prime_257 : Nat.Prime 257 := by norm_num

/-- Discretization modulus `R = 2^15 = 32768`. -/
def R_val : ℕ := 2 ^ 15

lemma R_val_pos : 0 < R_val := by norm_num [R_val]

lemma totient_32 : Nat.totient 32 = 16 := by
  simpa using MlweC.totient_two_pow 4

lemma totient_16 : Nat.totient 16 = 8 := by
  simpa using MlweC.totient_two_pow 3

/-- Rank-one cyclotomic parameters at conductor `32`: `N = φ(32) = 16`, `d = 1`, `n = 16`,
prime modulus `q = 257`, `α = δ = 1 / 2`. -/
def par16 : MlweC.Par where
  N := 16
  d := 1
  k := 1
  m := 1
  q := 257
  ℓ := 1
  α := 1 / 2
  δ := 1 / 2

instance : NeZero par16.N := ⟨by decide⟩

/-- Rank-two cyclotomic parameters at conductor `16`: `N = φ(16) = 8`, `d = 2`, `n = 16`,
prime modulus `q = 257`, `α = δ = 1 / 2`. -/
def par16_c16 : MlweC.Par where
  N := 8
  d := 2
  k := 2
  m := 1
  q := 257
  ℓ := 1
  α := 1 / 2
  δ := 1 / 2

instance : NeZero par16_c16.N := ⟨by decide⟩

/-- Rank-one cyclotomic parameters at conductor `16`: `N = φ(16) = 8`, `d = 1`, `n = 8`,
prime modulus `q = 257`, `α = δ = 1 / 2`. -/
def par8 : MlweC.Par where
  N := 8
  d := 1
  k := 1
  m := 1
  q := 257
  ℓ := 1
  α := 1 / 2
  δ := 1 / 2

instance : NeZero par8.N := ⟨by decide⟩

/-- Rank-one ring-of-integers lattice `ℤ[x]/(x^16 + 1)` embedded as `ℤ^16`. -/
def lat16 : U11M3.ModLat par16 := stdModLat par16

/-- Rank-two module lattice `(ℤ[x]/(x^8 + 1))^2` embedded as `ℤ^16`. -/
def lat16_c16 : U11M3.ModLat par16_c16 := stdModLat par16_c16

/-- Rank-one ring-of-integers lattice `ℤ[x]/(x^8 + 1)` embedded as `ℤ^8`. -/
def lat8 : U11M3.ModLat par8 := stdModLat par8

theorem par16_n : par16.n = 16 := by norm_num [par16, MlweC.Par.n]

theorem par16_c16_n : par16_c16.n = 16 := by norm_num [par16_c16, MlweC.Par.n]

theorem par8_n : par8.n = 8 := by norm_num [par8, MlweC.Par.n]

theorem par16_cond : MlweC.Cond 32 par16 := by
  refine ⟨by norm_num, ?_, ?_⟩
  · change 16 = Nat.totient 32
    exact totient_32.symm
  · refine ⟨by norm_num [par16], by norm_num [par16], by norm_num [par16], by norm_num [par16],
      by norm_num [par16, MlweC.Par.n], by norm_num [par16], by norm_num [par16],
      by norm_num [par16], by norm_num [par16], by norm_num [par16]⟩

theorem par16_c16_cond : MlweC.Cond 16 par16_c16 := by
  refine ⟨by norm_num, ?_, ?_⟩
  · change 8 = Nat.totient 16
    exact totient_16.symm
  · refine ⟨by norm_num [par16_c16], by norm_num [par16_c16], by norm_num [par16_c16],
      by norm_num [par16_c16], by norm_num [par16_c16, MlweC.Par.n], by norm_num [par16_c16],
      by norm_num [par16_c16], by norm_num [par16_c16], by norm_num [par16_c16],
      by norm_num [par16_c16]⟩

theorem par8_cond : MlweC.Cond 16 par8 := by
  refine ⟨by norm_num, ?_, ?_⟩
  · change 8 = Nat.totient 16
    exact totient_16.symm
  · refine ⟨by norm_num [par8], by norm_num [par8], by norm_num [par8], by norm_num [par8],
      by norm_num [par8, MlweC.Par.n], by norm_num [par8], by norm_num [par8],
      by norm_num [par8], by norm_num [par8], by norm_num [par8]⟩

/-! ## Contraction factor, round count, and discretization bounds -/

/-- Step function `r ↦ 1 / sw C1 (kappa Ce P) P (r / q)`. -/
def stepOf (C1 Ce : ℝ) (P : MlweC.Par) (r : ℝ) : ℝ :=
  1 / MlweC.sw C1 (MlweC.kappa Ce P) P (r / (P.q : ℝ))

/-- Constant inverse-width function `r ↦ 1 / (contr * q)`. -/
def sOfConst (C1 Ce : ℝ) (P : MlweC.Par) (_r : ℝ) : ℝ :=
  1 / (MlweB.contr C1 (P.n : ℝ) (MlweC.kappa Ce P) P.α (P.q : ℝ) * (P.q : ℝ))

/-- Upper bound `MlweC.kappa C P ≤ 3` for any basic parameter set with `n ≤ 16`, `m = ℓ = 1`,
`α = δ = 1 / 2`, and `0 ≤ C ≤ 2`. -/
lemma kappa_le_three {P : MlweC.Par} (hB : MlweC.Basic P) (hn : P.n ≤ 16)
    (hm : P.m = 1) (hℓ : P.ℓ = 1) (hα : P.α = 1 / 2) (hδ : P.δ = 1 / 2)
    {C : ℝ} (hC0 : 0 ≤ C) (hC2 : C ≤ 2) :
    MlweC.kappa C P ≤ 3 := by
  have hX_pos : 0 < MlweC.X P := lt_trans zero_lt_one (MlweC.basic_X_gt hB).2
  have hlog4_lt : Real.log 4 < 2 := by
    have h4 : Real.log 4 = 2 * Real.log 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
      norm_num
    linarith [Real.log_two_lt_d9]
  have hlog4_pos : 0 < Real.log 4 := Real.log_pos (by norm_num)
  have hX_lt : MlweC.X P < 64 := by
    unfold MlweC.X
    rw [hm, hα, hδ]
    simp only [Nat.cast_one, mul_one]
    have h24 : (2 : ℝ) / (1 / 2 : ℝ) = 4 := by norm_num
    rw [h24, div_lt_iff₀ (by norm_num : (0 : ℝ) < 1 / 2)]
    have hn' : (P.n : ℝ) ≤ 16 := by exact_mod_cast hn
    have hn0 : (0 : ℝ) ≤ (P.n : ℝ) := Nat.cast_nonneg _
    nlinarith
  have hlogX_lt : Real.log (MlweC.X P) < 4.2 := by
    have h1 : Real.log (MlweC.X P) < Real.log 64 := Real.log_lt_log hX_pos hX_lt
    have h64 : Real.log 64 = 6 * Real.log 2 := by
      rw [show (64 : ℝ) = 2 ^ 6 by norm_num, Real.log_pow]
      norm_num
    linarith [Real.log_two_lt_d9]
  have hksq : MlweC.kappaSq C P ≤ 9 := by
    rw [MlweC.kappaSq_eq hB, hℓ, Nat.cast_one, Real.log_one, add_zero]
    have hlogX_pos := MlweC.logX_pos hB
    nlinarith
  unfold MlweC.kappa
  calc Real.sqrt (MlweC.kappaSq C P)
      ≤ Real.sqrt 9 := Real.sqrt_le_sqrt hksq
    _ = 3 := by rw [show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]

/-- Theorem 5(a) parameter condition `2 √n κ(2) ≤ α q` for `n ≤ 16`, `q = 257`, `α = δ = 1/2`. -/
lemma thm5a_hyp_of {P : MlweC.Par} (hB : MlweC.Basic P) (hn : P.n ≤ 16)
    (hm : P.m = 1) (hℓ : P.ℓ = 1) (hα : P.α = 1 / 2) (hδ : P.δ = 1 / 2) (hq : P.q = 257) :
    2 * Real.sqrt (P.n : ℝ) * MlweC.kappa 2 P ≤ P.α * (P.q : ℝ) := by
  have hκ : MlweC.kappa 2 P ≤ 3 := kappa_le_three hB hn hm hℓ hα hδ (by norm_num) le_rfl
  have hκ0 : 0 ≤ MlweC.kappa 2 P := MlweC.kappa_nonneg 2 P
  have hsn : Real.sqrt (P.n : ℝ) ≤ 4 := by
    calc Real.sqrt (P.n : ℝ)
        ≤ Real.sqrt 16 := Real.sqrt_le_sqrt (by exact_mod_cast hn)
      _ = 4 := by rw [show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hsn0 : 0 ≤ Real.sqrt (P.n : ℝ) := Real.sqrt_nonneg _
  rw [hα, hq]
  norm_num
  nlinarith

/-- Positivity and upper bound `contr ≤ 1 / 2` for `C1 = Ce = 1`, `n ≤ 16`, `q = 257`. -/
lemma contr_bounds_of {P : MlweC.Par} (hB : MlweC.Basic P) (hn : P.n ≤ 16)
    (hm : P.m = 1) (hℓ : P.ℓ = 1) (hα : P.α = 1 / 2) (hδ : P.δ = 1 / 2) (hq : P.q = 257) :
    0 < MlweB.contr 1 (P.n : ℝ) (MlweC.kappa 1 P) P.α (P.q : ℝ) ∧
    MlweB.contr 1 (P.n : ℝ) (MlweC.kappa 1 P) P.α (P.q : ℝ) ≤ 1 / 2 := by
  have hκpos : 0 < MlweC.kappa 1 P := MlweC.kappa_pos hB one_pos
  have hκle : MlweC.kappa 1 P ≤ 3 := kappa_le_three hB hn hm hℓ hα hδ (by norm_num) (by norm_num)
  have hnpos : (0 : ℝ) < (P.n : ℝ) := by
    exact_mod_cast (lt_of_lt_of_le (by norm_num : 0 < 2) hB.2.2.2.2.1)
  have hsn : Real.sqrt (P.n : ℝ) ≤ 4 := by
    calc Real.sqrt (P.n : ℝ)
        ≤ Real.sqrt 16 := Real.sqrt_le_sqrt (by exact_mod_cast hn)
      _ = 4 := by rw [show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hsq2 : Real.sqrt 2 ≤ 2 := by
    calc Real.sqrt 2
        ≤ Real.sqrt (2 ^ 2) := Real.sqrt_le_sqrt (by norm_num)
      _ = 2 := Real.sqrt_sq (by norm_num)
  have hαpos : 0 < P.α := by rw [hα]; norm_num
  have hqpos : (0 : ℝ) < (P.q : ℝ) := by rw [hq]; norm_num
  refine ⟨by unfold MlweB.contr; positivity, ?_⟩
  unfold MlweB.contr
  rw [div_le_iff₀ (mul_pos hαpos hqpos)]
  rw [hα, hq]
  norm_num
  have hsn0 : 0 ≤ Real.sqrt (P.n : ℝ) := Real.sqrt_nonneg _
  have hsq20 : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg _
  have h1 : Real.sqrt 2 * Real.sqrt (P.n : ℝ) ≤ 8 := by nlinarith
  nlinarith

/-- Exact round count `roundCount = 2` at initial radius `r0 = 2 * q`. -/
lemma roundCount_two_of {P : MlweC.Par} (hB : MlweC.Basic P) (hn : P.n ≤ 16)
    (hm : P.m = 1) (hℓ : P.ℓ = 1) (hα : P.α = 1 / 2) (hδ : P.δ = 1 / 2) (hq : P.q = 257) :
    U11N9.roundCount (MlweB.contr 1 (P.n : ℝ) (MlweC.kappa 1 P) P.α (P.q : ℝ))
      (P.q : ℝ) (2 * (P.q : ℝ)) = 2 := by
  obtain ⟨hct0, hct_half⟩ := contr_bounds_of hB hn hm hℓ hα hδ hq
  have hct1 : MlweB.contr 1 (P.n : ℝ) (MlweC.kappa 1 P) P.α (P.q : ℝ) < 1 := by linarith
  have hqpos : (0 : ℝ) < (P.q : ℝ) := by rw [hq]; norm_num
  have hmax : max (2 * (P.q : ℝ)) (P.q : ℝ) = 2 * (P.q : ℝ) := max_eq_left (by linarith)
  symm
  refine U11N9.roundCount_eq_of_spec hct0 hct1 hqpos (l := 2) (by omega) ?_ ?_
  · rw [hmax]
    rw [show (2 : ℕ) - 1 = 1 from rfl, pow_one]
    nlinarith
  · intro j hj
    have hj0 : j = 0 := by omega
    subst hj0
    rw [hmax]
    simp only [pow_zero, one_mul]
    linarith

/-- `stepOf 1 1 P r = contr * r`. -/
lemma stepOf_eq_contr_mul {P : MlweC.Par} (hB : MlweC.Basic P) (r : ℝ) :
    stepOf 1 1 P r = MlweB.contr 1 (P.n : ℝ) (MlweC.kappa 1 P) P.α (P.q : ℝ) * r := by
  unfold stepOf MlweB.contr
  rw [MlweC.inv_sw_radius hB.2.2.2.2.2.2.1 hB.2.2.2.1 r]
  ring

/-- `sOfConst 1 1 P` satisfies `hspos`, `hlo`, `hDiscr_step` (for `hi = 4`), and `hDiscr_sqrt2`
on `stdModLat P` with `R = R_val = 2^15`. -/
lemma sOf_and_discr_of {P : MlweC.Par} [NeZero P.N] (hB : MlweC.Basic P) (hn : P.n ≤ 16)
    (hm : P.m = 1) (hℓ : P.ℓ = 1) (hα : P.α = 1 / 2) (hδ : P.δ = 1 / 2) (hq : P.q = 257) :
    (∀ r, (P.q : ℝ) ≤ r → 0 < sOfConst 1 1 P r) ∧
    (∀ r, (P.q : ℝ) ≤ r →
      1 / sOfConst 1 1 P r ≤ (P.q : ℝ) * (stepOf 1 1 P r / (P.q : ℝ))) ∧
    (∀ r, (P.q : ℝ) ≤ r →
      ∀ σ, stepOf 1 1 P r / (P.q : ℝ) ≤ σ → σ ≤ 4 →
        U11M7.Discr (stdModLat P) R_val ((P.q : ℝ) * σ)) ∧
    (∀ r, (P.q : ℝ) ≤ r →
      U11M7.Discr (stdModLat P) R_val (Real.sqrt 2 / sOfConst 1 1 P r)) := by
  obtain ⟨hct0, hct_half⟩ := contr_bounds_of hB hn hm hℓ hα hδ hq
  have hqpos : (0 : ℝ) < (P.q : ℝ) := by rw [hq]; norm_num
  have hsn : Real.sqrt (P.n : ℝ) ≤ 4 := by
    calc Real.sqrt (P.n : ℝ)
        ≤ Real.sqrt 16 := Real.sqrt_le_sqrt (by exact_mod_cast hn)
      _ = 4 := by rw [show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hsn0 : 0 ≤ Real.sqrt (P.n : ℝ) := Real.sqrt_nonneg _
  have hsq2 : Real.sqrt 2 ≤ 2 := by
    calc Real.sqrt 2
        ≤ Real.sqrt (2 ^ 2) := Real.sqrt_le_sqrt (by norm_num)
      _ = 2 := Real.sqrt_sq (by norm_num)
  have hRval : (R_val : ℝ) = 32768 := by norm_num [R_val]
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro r _
    unfold sOfConst
    positivity
  · intro r hr
    unfold sOfConst
    rw [one_div_one_div, mul_div_cancel₀ _ hqpos.ne', stepOf_eq_contr_mul hB r]
    exact mul_le_mul_of_nonneg_left hr hct0.le
  · intro r _ σ _ hσhi
    refine discr_stdModLat P R_val ((P.q : ℝ) * σ) ?_
    rw [hq, hRval]
    have hqσ : ((257 : ℕ) : ℝ) * σ ≤ 257 * 4 := by norm_num; linarith
    have h1 : 4 * Real.sqrt (P.n : ℝ) * (((257 : ℕ) : ℝ) * σ) ≤
        4 * Real.sqrt (P.n : ℝ) * (257 * 4) :=
      mul_le_mul_of_nonneg_left hqσ (by positivity)
    nlinarith
  · intro r _
    refine discr_stdModLat P R_val (Real.sqrt 2 / sOfConst 1 1 P r) ?_
    unfold sOfConst
    rw [one_div, div_inv_eq_mul]
    have hmul : Real.sqrt 2 *
        (MlweB.contr 1 (P.n : ℝ) (MlweC.kappa 1 P) P.α (P.q : ℝ) * (P.q : ℝ)) =
        (Real.sqrt 2 * MlweB.contr 1 (P.n : ℝ) (MlweC.kappa 1 P) P.α (P.q : ℝ)) * (P.q : ℝ) := by
      ring
    rw [hmul]
    have hsq2ct : Real.sqrt 2 * MlweB.contr 1 (P.n : ℝ) (MlweC.kappa 1 P) P.α (P.q : ℝ) ≤ 1 := by
      nlinarith [Real.sqrt_nonneg (2 : ℝ)]
    have h2 : (Real.sqrt 2 * MlweB.contr 1 (P.n : ℝ) (MlweC.kappa 1 P) P.α (P.q : ℝ)) * (P.q : ℝ) ≤
        (P.q : ℝ) := by
      nlinarith
    have h3 : 4 * Real.sqrt (P.n : ℝ) *
        ((Real.sqrt 2 * MlweB.contr 1 (P.n : ℝ) (MlweC.kappa 1 P) P.α (P.q : ℝ)) * (P.q : ℝ)) ≤
        4 * Real.sqrt (P.n : ℝ) * (P.q : ℝ) :=
      mul_le_mul_of_nonneg_left h2 (by positivity)
    have h4 : 4 * Real.sqrt (P.n : ℝ) * (P.q : ℝ) ≤ (R_val : ℝ) := by
      rw [hq, hRval]
      norm_num
      nlinarith
    exact h3.trans h4

/-- `log 80 < 5`, used for `hN1` at `ε0 = 1 / 16` and `f0 = 1 / 1000`. -/
lemma log_80_lt_five : Real.log 80 < 5 := by
  have he : (5 / 2 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
  have hpow : (80 : ℝ) < Real.exp 5 := by
    have h1 : (80 : ℝ) < (5 / 2 : ℝ) ^ 5 := by norm_num
    have h2 : (5 / 2 : ℝ) ^ 5 ≤ Real.exp 1 ^ 5 := pow_le_pow_left₀ (by norm_num) he.le 5
    have h3 : Real.exp 1 ^ 5 = Real.exp 5 := by
      rw [← Real.exp_nat_mul]
      norm_num
    linarith
  have hlog := Real.log_lt_log (by norm_num : (0 : ℝ) < 80) hpow
  rwa [Real.log_exp] at hlog

/-- `log 80000 < 16`, used for `SlotConcLink.hk_err` at `N_err = 2`, `f0 = 1 / 1000`, `κ_err = 4`. -/
lemma log_80000_lt_sixteen : Real.log 80000 < 16 := by
  have he : (5 / 2 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
  have hpow : (80000 : ℝ) < Real.exp 16 := by
    have h1 : (80000 : ℝ) < (5 / 2 : ℝ) ^ 16 := by norm_num
    have h2 : (5 / 2 : ℝ) ^ 16 ≤ Real.exp 1 ^ 16 := pow_le_pow_left₀ (by norm_num) he.le 16
    have h3 : Real.exp 1 ^ 16 = Real.exp 16 := by
      rw [← Real.exp_nat_mul]
      norm_num
    linarith
  have hlog := Real.log_lt_log (by norm_num : (0 : ℝ) < 80000) hpow
  rwa [Real.log_exp] at hlog

end U11NV

end
