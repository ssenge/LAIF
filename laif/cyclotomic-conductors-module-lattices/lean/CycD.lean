import Mathlib
/-! # Prime conductors, Lemmas 16 and 17, Theorems 15 and 18


## Statements
* `CycD.lemma16`: Gaussian periods `η_i` of `K = Q(ζ_p)` (`PeriodData`: `g` primitive root, `H` of index `N`
  containing `-1`, `f = |H|`): `f N = p - 1`; Gram matrix of `(η_i)` for `Tr_{F/Q} = Tr_{K/Q}/f` equals `pI - fJ`;
  `det = p^(N-1)`; inverse `(I + fJ)/p`; quadratic form `≥ |x|²`; `|σ(η_i)| ≤ f`; `Σ η_i = -1`;
  `Tr_{F/Q}(η_i) = -1`; dual family `(η_j - f)/p`.  Non-vacuity: `lemma16_content_top`,
  `lemma16_fails_without_minus_one`.
* `CycD.lemma16b_cF2` (hypothesis `CondDiscFormula`, the conductor-discriminant formula `[5, Thm 3.11]`):
  `rd_F / N_F = p^(1-1/N_F)/N_F`; `cF2_le` (`≤ p/N_F`), `cF2_ratio`, `cF2_ratio_bounds` (Lemma 16(d)).
  Non-vacuity: `condDisc_K`, `lemma16b_content`.
* `CycD.prime_above_p` (Lemma 16(c), ring-theoretic core: `𝔭` maximal, `R/𝔭 ≅ F_p`); `prime_above_p_content`.
* `CycD.index_one_of_disc_eq` (Lemma 16(a), last step: equal discriminants give index 1).
* Lemma 17: `CycD.lemma17_place` (`σ_v T = d² T'_{v'}`), `lemma17_symm`, `lemma17_bounds`,
  `lemma17_integral`, `p_dual_integral` (`d = p`); non-vacuity `lemma17_content`.
* `CycD.theorem15` (hypothesis `PrimeConductorAlgorithm`): chain with prime quotients `≤ P((p-1)/2)`,
  `r ≤ (p-1)/2 < p`, the statements of Theorem 3 with `m*`, and `ln m* ≤ C((k+r)² ln 2n + (k+r)⁴ ln 2) + ln 2`.
  Non-vacuity: `theorem15_content`, `example701_chain`, `example701_mstar`.
* `CycD.theorem18` (hypothesis `FiltrationTransfer`): constants `τ_p²`, `ν_p²`, `μ_p²`, Gram matrix of the power
  basis; `numbers701`; non-vacuity `theorem18_content`.

## Scope
The algorithmic content of Theorem 15 (items 1 to 10 of its proof, built on Theorem 3 and on results of the
source paper) and the transfer of Theorems 10 and 11 in Theorem 18 enter only as the named hypotheses
`PrimeConductorAlgorithm` and `FiltrationTransfer`; the conductor-discriminant formula enters as
`CondDiscFormula`.  The identification of `R` with `O_F` (periods are a `Z`-basis of `O_F`) is not formalised;
its arithmetic core is `index_one_of_disc_eq`. -/
open Matrix
namespace CycD

/-- All-ones matrix `J`. -/
def J (N : ℕ) : Matrix (Fin N) (Fin N) ℚ := Matrix.of fun _ _ => 1

/-- Trace Gram matrix of the periods: `p I - f J`. -/
def gramP (p f N : ℕ) : Matrix (Fin N) (Fin N) ℚ := (p : ℚ) • (1 : Matrix (Fin N) (Fin N) ℚ) - (f : ℚ) • J N

lemma J_eq (N : ℕ) : J N = replicateCol (Fin 1) (fun _ : Fin N => (1:ℚ)) * replicateRow (Fin 1) (fun _ : Fin N => (1:ℚ)) := by
  ext i j; simp [J, Matrix.mul_apply]

lemma J_mul_J (N : ℕ) : J N * J N = (N : ℚ) • J N := by
  ext i j; simp [J, Matrix.mul_apply]

/-- Lemma 16(a)/(b): `det (pI - fJ) = p^(N-1)` when `p = f N + 1`. -/
lemma det_gramP (p f N : ℕ) (hN : 1 ≤ N) (hp : p = f * N + 1) :
    (gramP p f N).det = (p : ℚ) ^ (N - 1) := by
  have hp0 : (p : ℚ) ≠ 0 := by rw [hp]; positivity
  have h1 : gramP p f N = (p : ℚ) • (1 + replicateCol (Fin 1) (fun _ : Fin N => -(f / p : ℚ)) *
      replicateRow (Fin 1) (fun _ : Fin N => (1:ℚ))) := by
    unfold gramP
    ext i j
    simp [J, Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply]
    split_ifs <;> field_simp <;> ring
  have hd := det_one_add_replicateCol_mul_replicateRow (ι := Fin 1) (fun _ : Fin N => -((f:ℚ) / p)) (fun _ : Fin N => (1:ℚ))
  rw [h1, det_smul]
  erw [hd]
  simp only [Fintype.card_fin, dotProduct, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have : (p : ℚ) = f * N + 1 := by rw [hp]; push_cast; ring
  obtain ⟨M, rfl⟩ : ∃ M, N = M + 1 := ⟨N - 1, by omega⟩
  simp only [Nat.add_sub_cancel]
  rw [pow_succ]
  field_simp
  rw [this]; push_cast; ring

/-- Inverse of the Gram matrix. -/
lemma gramP_inv (p f N : ℕ) (hp : p = f * N + 1) :
    gramP p f N * (((p : ℚ)⁻¹) • (1 + (f : ℚ) • J N)) = 1 := by
  have hp0 : (p : ℚ) ≠ 0 := by rw [hp]; positivity
  have : (p : ℚ) = f * N + 1 := by rw [hp]; push_cast; ring
  unfold gramP
  rw [Matrix.mul_smul]
  have e : ((p : ℚ) • (1 : Matrix (Fin N) (Fin N) ℚ) - (f : ℚ) • J N) * (1 + (f : ℚ) • J N)
      = (p : ℚ) • 1 := by
    simp only [sub_mul, Matrix.smul_mul, Matrix.mul_smul, mul_add, Matrix.one_mul, Matrix.mul_one, J_mul_J]
    ext i j
    simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    rw [this]; ring
  rw [e, smul_smul, inv_mul_cancel₀ hp0, one_smul]


lemma gramP_mulVec (p f N : ℕ) (x : Fin N → ℚ) (i : Fin N) :
    (gramP p f N).mulVec x i = (p : ℚ) * x i - (f : ℚ) * ∑ j, x j := by
  simp [gramP, J, Matrix.mulVec, dotProduct, Matrix.one_apply, sub_mul, Finset.sum_sub_distrib, Finset.mul_sum]

/-- Lemma 16(a): the quadratic form of `pI - fJ` is at least the squared norm when `p = f N + 1`
(least eigenvalue `1`). -/
lemma gramP_quad_ge (p f N : ℕ) (hp : p = f * N + 1) (x : Fin N → ℚ) :
    ∑ i, x i * x i ≤ x ⬝ᵥ (gramP p f N).mulVec x := by
  have hq : x ⬝ᵥ (gramP p f N).mulVec x = (p : ℚ) * ∑ i, x i * x i - (f : ℚ) * (∑ i, x i) ^ 2 := by
    simp only [dotProduct, gramP_mulVec, mul_sub, Finset.sum_sub_distrib]
    have e1 : ∑ i, x i * ((p : ℚ) * x i) = (p : ℚ) * ∑ i, x i * x i := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl (fun i _ => by ring)
    have e2 : ∑ i, x i * ((f : ℚ) * ∑ j, x j) = (f : ℚ) * (∑ i, x i) ^ 2 := by
      rw [← Finset.sum_mul]; ring
    rw [e1, e2]
  have hcs : (∑ i, x i) ^ 2 ≤ (N : ℚ) * ∑ i, x i * x i := by
    have := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (Fin N))) (f := x)
    simpa [sq] using this
  have hpn : (p : ℚ) = f * N + 1 := by rw [hp]; push_cast; ring
  have hf : (0 : ℚ) ≤ f := by positivity
  rw [hq, hpn]
  nlinarith [mul_le_mul_of_nonneg_left hcs hf]


/-! ### Lemma 16(b), (d): the constants `c_F` -/

/-- `c_F^2 = p^(1 - 1/N_F) / N_F` (root discriminant of `F` divided by the degree, `|Δ_F| = p^(N_F-1)`). -/
noncomputable def cF2 (p N : ℕ) : ℝ := (p : ℝ) ^ (1 - 1 / (N : ℝ)) / N

/-- Lemma 16(b): `c_F^2 ≤ p / N_F`. -/
lemma cF2_le (p N : ℕ) (hp : 1 ≤ p) (hN : 1 ≤ N) : cF2 p N ≤ (p : ℝ) / N := by
  unfold cF2
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  apply div_le_div_of_nonneg_right _ hN'.le
  have h1 : (1 : ℝ) ≤ p := by exact_mod_cast hp
  calc (p : ℝ) ^ (1 - 1 / (N : ℝ)) ≤ (p : ℝ) ^ (1 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le h1 (by linarith [show (0:ℝ) < 1 / N from by positivity])
    _ = p := Real.rpow_one _

/-- Lemma 16(d), exact value: for `N' ∣ N`, `c_{F'}^2 / c_F^2 = (N/N') p^(1/N - 1/N')`. -/
lemma cF2_ratio (p N N' : ℕ) (hp : 1 ≤ p) (hN : 1 ≤ N) (hN' : 1 ≤ N') :
    cF2 p N' / cF2 p N = ((N : ℝ) / N') * (p : ℝ) ^ (1 / (N : ℝ) - 1 / (N' : ℝ)) := by
  unfold cF2
  have h1 : (0 : ℝ) < p := by exact_mod_cast hp
  have hNp : (0 : ℝ) < N := by exact_mod_cast hN
  have hNp' : (0 : ℝ) < N' := by exact_mod_cast hN'
  have e : (p : ℝ) ^ (1 - 1 / (N' : ℝ)) = (p : ℝ) ^ (1 - 1 / (N : ℝ)) * (p : ℝ) ^ (1 / (N : ℝ) - 1 / (N' : ℝ)) := by
    rw [← Real.rpow_add h1]; ring_nf
  rw [e]
  have : (0 : ℝ) < (p : ℝ) ^ (1 - 1 / (N : ℝ)) := Real.rpow_pos_of_pos h1 _
  field_simp

/-- Lemma 16(d): the ratio lies between `[F:F']/p` and `[F:F']` when `N' ∣ N`. -/
lemma cF2_ratio_bounds (p N N' : ℕ) (hp : 1 ≤ p) (hN : 1 ≤ N) (hN' : 1 ≤ N') (hdvd : N' ∣ N) :
    ((N : ℝ) / N') / p ≤ cF2 p N' / cF2 p N ∧ cF2 p N' / cF2 p N ≤ (N : ℝ) / N' := by
  rw [cF2_ratio p N N' hp hN hN']
  have h1 : (1 : ℝ) ≤ p := by exact_mod_cast hp
  have h0 : (0 : ℝ) < p := by linarith
  have hr : (0 : ℝ) < (N : ℝ) / N' := by positivity
  have hle : N' ≤ N := Nat.le_of_dvd (by omega) hdvd
  have hle' : (N' : ℝ) ≤ N := by exact_mod_cast hle
  have hNp : (0 : ℝ) < N := by exact_mod_cast hN
  have hNp' : (0 : ℝ) < N' := by exact_mod_cast hN'
  have hinv : 1 / (N : ℝ) ≤ 1 / (N' : ℝ) := one_div_le_one_div_of_le hNp' hle'
  have hinv1 : 1 / (N' : ℝ) ≤ 1 := by rw [div_le_one hNp']; exact_mod_cast hN'
  have hinv0 : (0 : ℝ) ≤ 1 / (N : ℝ) := by positivity
  constructor
  · have : (p : ℝ)⁻¹ ≤ (p : ℝ) ^ (1 / (N : ℝ) - 1 / (N' : ℝ)) := by
      rw [← Real.rpow_neg_one]
      exact Real.rpow_le_rpow_of_exponent_le h1 (by linarith)
    calc (N : ℝ) / N' / p = (N / N') * (p : ℝ)⁻¹ := by rw [div_eq_mul_inv]
      _ ≤ _ := mul_le_mul_of_nonneg_left this hr.le
  · have : (p : ℝ) ^ (1 / (N : ℝ) - 1 / (N' : ℝ)) ≤ 1 := by
      calc _ ≤ (p : ℝ) ^ (0 : ℝ) := Real.rpow_le_rpow_of_exponent_le h1 (by linarith)
        _ = 1 := Real.rpow_zero _
    calc (N : ℝ) / N' * (p : ℝ) ^ (1 / (N : ℝ) - 1 / (N' : ℝ)) ≤ (N / N') * 1 :=
          mul_le_mul_of_nonneg_left this hr.le
      _ = _ := mul_one _


/-! ### Theorem 18: constants of the conductor `p` -/

/-- Normalised Gram matrix of the power basis of `Z[ζ_p]`, `n = p - 1`:
`(1 + 1/n) I - (1/n) J`. -/
def powGram (n : ℕ) : Matrix (Fin n) (Fin n) ℚ :=
  (1 + 1 / (n : ℚ)) • (1 : Matrix (Fin n) (Fin n) ℚ) - (1 / (n : ℚ)) • J n

/-- Theorem 18 (proof): the inverse of the power-basis Gram matrix is `(I + J) n/(n+1)`. -/
lemma powGram_inv (n : ℕ) (hn : 1 ≤ n) :
    powGram n * (((n : ℚ) / (n + 1)) • (1 + J n)) = 1 := by
  have hn0 : (n : ℚ) ≠ 0 := by positivity
  have hn1 : (n : ℚ) + 1 ≠ 0 := by positivity
  unfold powGram
  rw [Matrix.mul_smul]
  have e : ((1 + 1 / (n : ℚ)) • (1 : Matrix (Fin n) (Fin n) ℚ) - (1 / (n : ℚ)) • J n) * (1 + J n)
      = (1 + 1 / (n : ℚ)) • 1 := by
    simp only [sub_mul, Matrix.smul_mul, Matrix.mul_smul, mul_add, Matrix.one_mul, Matrix.mul_one, J_mul_J]
    ext i j
    simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    field_simp
    ring
  rw [e, smul_smul]
  have : (n : ℚ) / (n + 1) * (1 + 1 / (n : ℚ)) = 1 := by field_simp
  first | rw [this, one_smul] | (rw [mul_comm, this, one_smul])

/-- Diagonal entries of the inverse Gram matrix are `2n/(n+1)`. -/
lemma powGram_inv_diag (n : ℕ) (i : Fin n) :
    (((n : ℚ) / (n + 1)) • (1 + J n)) i i = 2 * n / (n + 1) := by
  simp [J, Matrix.one_apply]; ring

/-- Largest eigenvalue bound: the quadratic form of `powGram n` is at most `(1 + 1/n) |x|²`. -/
lemma powGram_quad_le (n : ℕ) (x : Fin n → ℚ) :
    x ⬝ᵥ (powGram n).mulVec x ≤ (1 + 1 / (n : ℚ)) * ∑ i, x i * x i := by
  have hq : x ⬝ᵥ (powGram n).mulVec x = (1 + 1 / (n : ℚ)) * ∑ i, x i * x i - (1 / (n : ℚ)) * (∑ i, x i) ^ 2 := by
    have hm : ∀ i, (powGram n).mulVec x i = (1 + 1 / (n : ℚ)) * x i - (1 / (n : ℚ)) * ∑ j, x j := by
      intro i
      simp [powGram, J, Matrix.mulVec, dotProduct, Matrix.one_apply, sub_mul, Finset.sum_sub_distrib,
        Finset.mul_sum]
    simp only [dotProduct, hm, mul_sub, Finset.sum_sub_distrib]
    have e1 : ∑ i, x i * ((1 + 1 / (n : ℚ)) * x i) = (1 + 1 / (n : ℚ)) * ∑ i, x i * x i := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl (fun i _ => by ring)
    have e2 : ∑ i, x i * ((1 / (n : ℚ)) * ∑ j, x j) = (1 / (n : ℚ)) * (∑ i, x i) ^ 2 := by
      rw [← Finset.sum_mul]; ring
    rw [e1, e2]
  rw [hq]
  have : (0 : ℚ) ≤ (1 / (n : ℚ)) * (∑ i, x i) ^ 2 := by positivity
  linarith

/-- `τ_p² = p/(p-1)`. -/
noncomputable def tau2 (p : ℕ) : ℝ := (p : ℝ) / ((p : ℝ) - 1)
/-- `ν_p² = p^((p-2)/(p-1))/(p-1)` (root discriminant of `Q(ζ_p)` over the degree). -/
noncomputable def nu2 (p : ℕ) : ℝ := (p : ℝ) ^ (((p : ℝ) - 2) / ((p : ℝ) - 1)) / ((p : ℝ) - 1)
/-- `μ_p² = 2(p-1)/p`. -/
noncomputable def mu2 (p : ℕ) : ℝ := 2 * ((p : ℝ) - 1) / p

/-- `τ_p² / ν_p² = p^(1/(p-1))`, i.e. `τ_p/ν_p = p^(1/(2(p-1)))`. -/
lemma tau2_div_nu2 (p : ℕ) (hp : 2 ≤ p) : tau2 p / nu2 p = (p : ℝ) ^ (1 / ((p : ℝ) - 1)) := by
  unfold tau2 nu2
  have h0 : (0 : ℝ) < p := by positivity
  have h2 : (2 : ℝ) ≤ p := by exact_mod_cast hp
  have h1 : (0 : ℝ) < (p : ℝ) - 1 := by linarith
  have e : (p : ℝ) ^ (1 / ((p : ℝ) - 1)) * (p : ℝ) ^ (((p : ℝ) - 2) / ((p : ℝ) - 1)) = p := by
    rw [← Real.rpow_add h0]
    have : 1 / ((p : ℝ) - 1) + ((p : ℝ) - 2) / ((p : ℝ) - 1) = 1 := by field_simp; ring
    rw [this, Real.rpow_one]
  have hpos : (0 : ℝ) < (p : ℝ) ^ (((p : ℝ) - 2) / ((p : ℝ) - 1)) := Real.rpow_pos_of_pos h0 _
  field_simp
  linarith [e]

/-- `μ_p² τ_p² = 2`. -/
lemma mu2_mul_tau2 (p : ℕ) (hp : 2 ≤ p) : mu2 p * tau2 p = 2 := by
  unfold mu2 tau2
  have h2 : (2 : ℝ) ≤ p := by exact_mod_cast hp
  have h1 : (0 : ℝ) < (p : ℝ) - 1 := by linarith
  have h0 : (0 : ℝ) < p := by positivity
  field_simp


/-! ### Lemma 17: descent of forms with a Z-basis (place-wise form) -/

section Lemma17
variable {Ω ι V : Type*} [Fintype Ω] [Fintype ι] [DecidableEq Ω]
  [AddCommGroup V] [Module ℝ V]

/-- Duality of the bases at all places: `Σ_j σ_v(b*_j) σ_w(b_j) = δ_{vw}`. Here `B w j = σ_w(b_j)`
and `Bs v j = σ_v(b*_j)`. -/
def DualAtPlaces (B Bs : Ω → ι → ℝ) : Prop :=
  ∀ v w, ∑ j, Bs v j * B w j = if v = w then 1 else 0

/-- The module `(Res M)_{v'} = ⊕_{w ∈ S} M_w`, as functions on the set `S` of places above `v'`. -/
abbrev ResMod (S : Finset Ω) (V : Type*) := {w // w ∈ S} → V

/-- Multiplication of `x ∈ (Res M)_{v'}` by `b_j`: the component at `w` is multiplied by `σ_w(b_j)`. -/
def actB (S : Finset Ω) (B : Ω → ι → ℝ) (j : ι) (x : ResMod S V) : ResMod S V :=
  fun w => B w.1 j • x w

/-- The vector with the single component `a` at the place `v`. -/
def extAt (S : Finset Ω) (v : {w // w ∈ S}) (a : V) : ResMod S V := Pi.single v a

/-- The form `σ_v T(x, y) = d² Σ_{j,l} T'(b_j x, b_l y) σ_v(b*_j) σ_v(b*_l)`. -/
def descForm (S : Finset Ω) (B Bs : Ω → ι → ℝ) (d : ℝ) (T' : ResMod S V →ₗ[ℝ] ResMod S V →ₗ[ℝ] ℝ)
    (v : Ω) (x y : ResMod S V) : ℝ :=
  d ^ 2 * ∑ j, ∑ l, Bs v j * Bs v l * T' (actB S B j x) (actB S B l y)

lemma sum_actB (S : Finset Ω) (B Bs : Ω → ι → ℝ) (hd : DualAtPlaces B Bs) (v : {w // w ∈ S})
    (x : ResMod S V) : ∑ j, Bs v.1 j • actB S B j x = extAt S v (x v) := by
  funext w
  simp only [Finset.sum_apply, Pi.smul_apply, actB, smul_smul, extAt]
  rw [← Finset.sum_smul, hd v.1 w.1]
  by_cases h : v = w
  · subst h; simp
  · have : v.1 ≠ w.1 := fun e => h (Subtype.ext e)
    simp [this, Pi.single_apply, Ne.symm h]

/-- Lemma 17, place formula: `σ_v T(x, y) = d² T'_{v'}(x_v, y_v)`. -/
theorem lemma17_place (S : Finset Ω) (B Bs : Ω → ι → ℝ) (hd : DualAtPlaces B Bs) (d : ℝ)
    (T' : ResMod S V →ₗ[ℝ] ResMod S V →ₗ[ℝ] ℝ) (v : {w // w ∈ S}) (x y : ResMod S V) :
    descForm S B Bs d T' v.1 x y = d ^ 2 * T' (extAt S v (x v)) (extAt S v (y v)) := by
  unfold descForm
  congr 1
  rw [← sum_actB S B Bs hd v x, ← sum_actB S B Bs hd v y]
  simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun l _ => ?_
  ring

/-- Lemma 17: symmetry is inherited from `T'`. -/
theorem lemma17_symm (S : Finset Ω) (B Bs : Ω → ι → ℝ) (hd : DualAtPlaces B Bs) (d : ℝ)
    (T' : ResMod S V →ₗ[ℝ] ResMod S V →ₗ[ℝ] ℝ) (hsym : ∀ x y, T' x y = T' y x)
    (v : {w // w ∈ S}) (x y : ResMod S V) :
    descForm S B Bs d T' v.1 x y = descForm S B Bs d T' v.1 y x := by
  rw [lemma17_place S B Bs hd d T' v, lemma17_place S B Bs hd d T' v, hsym]

/-- Lemma 17: sandwich bounds. If `c1 h' ≤ T' ≤ c2 h'` on the vectors supported at `v`, and
`h'(a at v) = h_v(a)/r'`, then `(d² c1/r') h_v ≤ σ_v T ≤ (d² c2/r') h_v`. -/
theorem lemma17_bounds (S : Finset Ω) (B Bs : Ω → ι → ℝ) (hd : DualAtPlaces B Bs) (d c1 c2 r' : ℝ)
    (T' : ResMod S V →ₗ[ℝ] ResMod S V →ₗ[ℝ] ℝ) (h' : ResMod S V → ℝ) (hv : V → ℝ)
    (hr : 0 < r') (v : {w // w ∈ S})
    (hh : ∀ a : V, h' (extAt S v a) = hv a / r')
    (hlo : ∀ a : V, c1 * h' (extAt S v a) ≤ T' (extAt S v a) (extAt S v a))
    (hhi : ∀ a : V, T' (extAt S v a) (extAt S v a) ≤ c2 * h' (extAt S v a))
    (x : ResMod S V) :
    d ^ 2 * c1 / r' * hv (x v) ≤ descForm S B Bs d T' v.1 x x ∧
      descForm S B Bs d T' v.1 x x ≤ d ^ 2 * c2 / r' * hv (x v) := by
  rw [lemma17_place S B Bs hd d T' v]
  have hd2 : 0 ≤ d ^ 2 := sq_nonneg d
  have h1 := hlo (x v); have h2 := hhi (x v); rw [hh] at h1 h2
  constructor
  · calc d ^ 2 * c1 / r' * hv (x v) = d ^ 2 * (c1 * (hv (x v) / r')) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left h1 hd2
  · calc _ ≤ d ^ 2 * (c2 * (hv (x v) / r')) := mul_le_mul_of_nonneg_left h2 hd2
      _ = _ := by ring

end Lemma17

/-- Lemma 17, integrality: if `T'(b_j x, b_l y) ∈ O'`, `O' ⊆ O` and `d b*_j ∈ O`, then
`T(x,y) = Σ_{j,l} T'(b_j x, b_l y) (d b*_j)(d b*_l) ∈ O`. -/
lemma lemma17_integral {A : Type*} [CommRing A] {ι : Type*} [Fintype ι] (O' O : Subring A)
    (hsub : O' ≤ O) (t : ι → ι → A) (ht : ∀ j l, t j l ∈ O') (bs : ι → A) (d : A)
    (hdb : ∀ j, d * bs j ∈ O) :
    ∑ j, ∑ l, t j l * (d * bs j) * (d * bs l) ∈ O :=
  O.sum_mem fun j _ => O.sum_mem fun l _ => O.mul_mem (O.mul_mem (hsub (ht j l)) (hdb j)) (hdb l)


/-! ### Lemma 16(a): traces of roots of unity in `K = Q(ζ_p)` -/

section Periods
variable (p : ℕ) [hp : Fact p.Prime] {K : Type*} [Field K] [CharZero K] [IsCyclotomicExtension {p} ℚ K]

/-- `Tr_{K/Q}(ξ) = -1` for a primitive `p`-th root of unity `ξ`. -/
lemma trace_primitive (ξ : K) (hξ : IsPrimitiveRoot ξ p) : Algebra.trace ℚ K ξ = -1 := by
  have hpos : 0 < p := hp.out.pos
  let pb := hξ.powerBasis ℚ
  have h1 : Algebra.trace ℚ K pb.gen = -(minpoly ℚ pb.gen).nextCoeff := PowerBasis.trace_gen_eq_nextCoeff_minpoly pb
  have hg : pb.gen = ξ := IsPrimitiveRoot.powerBasis_gen ℚ hξ
  rw [hg] at h1
  rw [h1, ← Polynomial.cyclotomic_eq_minpoly_rat hξ hpos, Polynomial.cyclotomic_prime ℚ p]
  have hp2 := hp.out.two_le
  have hdeg : (∑ i ∈ Finset.range p, (Polynomial.X : Polynomial ℚ) ^ i).natDegree = p - 1 := by
    rw [← Polynomial.cyclotomic_prime ℚ p, Polynomial.natDegree_cyclotomic, Nat.totient_prime hp.out]
  have hc := map_sum (Polynomial.lcoeff ℚ (p - 1 - 1)) (fun i => (Polynomial.X : Polynomial ℚ) ^ i) (Finset.range p)
  simp only [Polynomial.lcoeff_apply] at hc
  rw [Polynomial.nextCoeff, if_neg (by omega), hdeg, hc]
  simp only [Polynomial.coeff_X_pow]
  rw [Finset.sum_eq_single (p - 1 - 1)]
  · simp
  · intro b _ hb; simp [Ne.symm hb]
  · intro h; exfalso; apply h; simp; omega

/-- `Tr_{K/Q}(ζ^a)` is `p - 1` if `p ∣ a` and `-1` otherwise. -/
lemma trace_zeta_pow (ζ : K) (hζ : IsPrimitiveRoot ζ p) (a : ℕ) :
    Algebra.trace ℚ K (ζ ^ a) = if p ∣ a then ((p : ℚ) - 1) else -1 := by
  split_ifs with h
  · obtain ⟨c, rfl⟩ := h
    rw [pow_mul, hζ.pow_eq_one, one_pow]
    have := Algebra.trace_algebraMap (R := ℚ) (S := K) (1 : ℚ)
    rw [map_one] at this
    rw [this, IsCyclotomicExtension.Rat.finrank p K, Nat.totient_prime hp.out, nsmul_eq_mul]
    have := hp.out.one_le
    push_cast [Nat.cast_sub this]; ring
  · apply trace_primitive p
    exact hζ.pow_of_coprime a ((Nat.Prime.coprime_iff_not_dvd hp.out).2 h).symm


/-- Data of Lemma 16: `g` is a primitive root modulo `p`, `H` the subgroup of index `N = N_F` of
`(Z/pZ)^*`, containing `-1` (this is `F ⊆ E`). Then `f = |H| = (p-1)/N`. -/
def PeriodData (g : (ZMod p)ˣ) (H : Subgroup (ZMod p)ˣ) (N : ℕ) : Prop :=
  (∀ u, u ∈ Subgroup.zpowers g) ∧ H.index = N ∧ (-1 : (ZMod p)ˣ) ∈ H

/-- `ζ^a` for `a ∈ Z/pZ` (well defined as `ζ^p = 1`). -/
def eZ (ζ : K) (a : ZMod p) : K := ζ ^ a.val

lemma eZ_add (ζ : K) (hζ : IsPrimitiveRoot ζ p) (a b : ZMod p) : eZ p ζ (a + b) = eZ p ζ a * eZ p ζ b := by
  unfold eZ
  rw [← pow_add, ZMod.val_add]
  conv_rhs => rw [← Nat.div_add_mod (a.val + b.val) p, pow_add, pow_mul, hζ.pow_eq_one, one_pow, one_mul]

lemma trace_eZ (ζ : K) (hζ : IsPrimitiveRoot ζ p) (a : ZMod p) :
    Algebra.trace ℚ K (eZ p ζ a) = if a = 0 then ((p : ℚ) - 1) else -1 := by
  unfold eZ
  rw [trace_zeta_pow p ζ hζ]
  have : p ∣ a.val ↔ a = 0 := by
    rw [← ZMod.natCast_eq_zero_iff, ZMod.natCast_zmod_val]
  simp only [this]

lemma norm_eZ (σ : K →+* ℂ) (ζ : K) (hζ : IsPrimitiveRoot ζ p) (a : ZMod p) : ‖σ (eZ p ζ a)‖ = 1 := by
  unfold eZ
  apply Complex.norm_eq_one_of_pow_eq_one (n := p)
  · rw [← map_pow, ← pow_mul, mul_comm, pow_mul, hζ.pow_eq_one, one_pow, map_one]
  · exact hp.out.ne_zero

/-- For `PeriodData`, `g^k ∈ H` iff `N ∣ k` (integer exponents). -/
lemma zpow_mem_iff (g : (ZMod p)ˣ) (H : Subgroup (ZMod p)ˣ) (N : ℕ) (hd : PeriodData p g H N) (k : ℤ) :
    g ^ k ∈ H ↔ (N : ℤ) ∣ k := by
  obtain ⟨hgen, hidx, -⟩ := hd
  have hq : orderOf (QuotientGroup.mk g : (ZMod p)ˣ ⧸ H) = N := by
    rw [← hidx, Subgroup.index, orderOf_eq_card_of_forall_mem_zpowers]
    intro x
    obtain ⟨u, rfl⟩ := QuotientGroup.mk_surjective x
    obtain ⟨m, hm⟩ := Subgroup.mem_zpowers_iff.1 (hgen u)
    exact Subgroup.mem_zpowers_iff.2 ⟨m, by rw [← hm]; simp⟩
  rw [← QuotientGroup.eq_one_iff, QuotientGroup.mk_zpow, ← hq, orderOf_dvd_iff_zpow_eq_one]


open Classical in
/-- The Gaussian period `η_i = Σ_{h ∈ H} ζ^{g^i h}`. -/
noncomputable def eta (ζ : K) (g : (ZMod p)ˣ) (H : Subgroup (ZMod p)ˣ) (i : ℕ) : K :=
  ∑ h : H, eZ p ζ ((g ^ i * (h : (ZMod p)ˣ) : (ZMod p)ˣ) : ZMod p)

/-- Two products `g^i h = c g^j h'` with `h, h', c ∈ H`, `i, j < N` force `i = j` and `h = c h'`. -/
lemma coset_rel (g : (ZMod p)ˣ) (H : Subgroup (ZMod p)ˣ) (N : ℕ) (hd : PeriodData p g H N)
    (i j : ℕ) (hi : i < N) (hj : j < N) (h h' c : (ZMod p)ˣ) (hh : h ∈ H) (hh' : h' ∈ H) (hc : c ∈ H)
    (e : g ^ i * h = c * (g ^ j * h')) : i = j ∧ h = c * h' := by
  have e1 : g ^ ((i : ℤ) - j) = (c * h') / h := by
    rw [_root_.zpow_sub, zpow_natCast, zpow_natCast, ← div_eq_mul_inv, div_eq_div_iff_mul_eq_mul]
    calc g ^ i * h = c * (g ^ j * h') := e
      _ = c * h' * g ^ j := by rw [mul_comm (g ^ j) h', mul_assoc]
  have hmem : g ^ ((i : ℤ) - j) ∈ H := by
    rw [e1]; exact H.div_mem (H.mul_mem hc hh') hh
  have hdiv := (zpow_mem_iff p g H N hd _).1 hmem
  have hij : i = j := by
    have h1 : ((i : ℤ) % N) = ((j : ℤ) % N) := (Int.modEq_iff_dvd.2 hdiv).symm
    rw [Int.emod_eq_of_lt (by positivity) (by exact_mod_cast hi),
      Int.emod_eq_of_lt (by positivity) (by exact_mod_cast hj)] at h1
    exact_mod_cast h1
  refine ⟨hij, ?_⟩
  subst hij
  have : g ^ i * h = g ^ i * (c * h') := by rw [e]; rw [mul_left_comm]
  exact mul_left_cancel this


open Classical in
/-- Counting the pairs `(h, h')` with `g^i h + g^j h' = 0`: it is `f` if `i = j` and `0` otherwise. -/
lemma count_pairs (g : (ZMod p)ˣ) (H : Subgroup (ZMod p)ˣ) (N : ℕ) (hd : PeriodData p g H N)
    (i j : ℕ) (hi : i < N) (hj : j < N) :
    (∑ h : H, ∑ h' : H, (if ((g ^ i * (h : (ZMod p)ˣ) : (ZMod p)ˣ) : ZMod p) +
        ((g ^ j * (h' : (ZMod p)ˣ) : (ZMod p)ˣ) : ZMod p) = 0 then (1 : ℚ) else 0))
      = if i = j then (Nat.card H : ℚ) else 0 := by
  have hm1 := hd.2.2
  have key : ∀ h h' : H, (((g ^ i * (h : (ZMod p)ˣ) : (ZMod p)ˣ) : ZMod p) +
        ((g ^ j * (h' : (ZMod p)ˣ) : (ZMod p)ˣ) : ZMod p) = 0) ↔
      (g ^ i * (h : (ZMod p)ˣ) = (-1) * (g ^ j * (h' : (ZMod p)ˣ))) := by
    intro h h'
    rw [← eq_neg_iff_add_eq_zero]
    constructor
    · intro e; apply Units.ext; simpa using e
    · intro e; have := congrArg (fun u : (ZMod p)ˣ => (u : ZMod p)) e; simpa using this
  by_cases hij : i = j
  · subst hij
    simp only [if_true]
    have : ∀ h : H, (∑ h' : H, (if (((g ^ i * (h : (ZMod p)ˣ) : (ZMod p)ˣ) : ZMod p) +
        ((g ^ i * (h' : (ZMod p)ˣ) : (ZMod p)ˣ) : ZMod p) = 0) then (1 : ℚ) else 0)) = 1 := by
      intro h
      rw [Finset.sum_eq_single (⟨(-1) * (h : (ZMod p)ˣ), H.mul_mem hm1 h.2⟩ : H)]
      · rw [if_pos]; rw [key]; simp only [neg_mul, one_mul, mul_neg, mul_one, neg_neg]
      · intro h' _ hne
        rw [if_neg]; rw [key]; intro e
        apply hne
        obtain ⟨-, e2⟩ := coset_rel p g H N hd i i hi hi h h' (-1) h.2 h'.2 hm1 e
        apply Subtype.ext; simp only; rw [e2]; simp
      · simp
    simp only [this, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
    simp [Nat.card_eq_fintype_card]
  · rw [if_neg hij]
    apply Finset.sum_eq_zero; intro h _; apply Finset.sum_eq_zero; intro h' _
    rw [if_neg]; rw [key]; intro e
    exact hij (coset_rel p g H N hd i j hi hj h h' (-1) h.2 h'.2 hm1 e).1


open Classical in
/-- Lemma 16(a): `Tr_{K/Q}(η_i η_j) = p f δ_{ij} - f²`, with `f = |H|`. -/
theorem trace_eta_mul (ζ : K) (hζ : IsPrimitiveRoot ζ p) (g : (ZMod p)ˣ) (H : Subgroup (ZMod p)ˣ) (N : ℕ)
    (hd : PeriodData p g H N) (i j : ℕ) (hi : i < N) (hj : j < N) :
    Algebra.trace ℚ K (eta p ζ g H i * eta p ζ g H j) =
      (p : ℚ) * (Nat.card H) * (if i = j then 1 else 0) - (Nat.card H : ℚ) ^ 2 := by
  unfold eta
  rw [Finset.sum_mul_sum, map_sum]
  simp_rw [map_sum, ← eZ_add p ζ hζ, trace_eZ p ζ hζ]
  have e : ∀ h h' : H, (if (((g ^ i * (h : (ZMod p)ˣ) : (ZMod p)ˣ) : ZMod p) +
        ((g ^ j * (h' : (ZMod p)ˣ) : (ZMod p)ˣ) : ZMod p) = 0) then ((p : ℚ) - 1) else -1) =
      -1 + (p : ℚ) * (if (((g ^ i * (h : (ZMod p)ˣ) : (ZMod p)ˣ) : ZMod p) +
        ((g ^ j * (h' : (ZMod p)ˣ) : (ZMod p)ˣ) : ZMod p) = 0) then (1 : ℚ) else 0) := by
    intro h h'; split_ifs <;> ring
  simp_rw [e, Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [count_pairs p g H N hd i j hi hj]
  simp [Nat.card_eq_fintype_card]
  split_ifs <;> ring


/-- `f N = p - 1` for `f = |H|`. -/
lemma card_mul_N (g : (ZMod p)ˣ) (H : Subgroup (ZMod p)ˣ) (N : ℕ) (hd : PeriodData p g H N) :
    Nat.card H * N = p - 1 := by
  have := Subgroup.card_mul_index H
  rw [hd.2.1, Nat.card_eq_fintype_card (α := (ZMod p)ˣ), ZMod.card_units p] at this
  exact this

open Classical in
/-- `Tr_{K/Q}(η_i) = -f`. -/
lemma trace_eta (ζ : K) (hζ : IsPrimitiveRoot ζ p) (g : (ZMod p)ˣ) (H : Subgroup (ZMod p)ˣ) (i : ℕ) :
    Algebra.trace ℚ K (eta p ζ g H i) = -(Nat.card H : ℚ) := by
  unfold eta
  rw [map_sum]
  have : ∀ h : H, Algebra.trace ℚ K (eZ p ζ ((g ^ i * (h : (ZMod p)ˣ) : (ZMod p)ˣ) : ZMod p)) = -1 := by
    intro h; rw [trace_eZ p ζ hζ, if_neg (Units.ne_zero _)]
  rw [Finset.sum_congr rfl (fun h _ => this h)]
  simp [Nat.card_eq_fintype_card]

open Classical in
/-- Lemma 16(a): `|σ(η_i)| ≤ f` at every place. -/
lemma norm_eta_le (σ : K →+* ℂ) (ζ : K) (hζ : IsPrimitiveRoot ζ p) (g : (ZMod p)ˣ)
    (H : Subgroup (ZMod p)ˣ) (i : ℕ) : ‖σ (eta p ζ g H i)‖ ≤ (Nat.card H : ℝ) := by
  unfold eta
  rw [map_sum]
  refine (norm_sum_le _ _).trans ?_
  simp [norm_eZ p σ ζ hζ, Nat.card_eq_fintype_card]

/-- `Σ_{a ∈ Z/pZ} ζ^a = 0`. -/
lemma sum_eZ_all (ζ : K) (hζ : IsPrimitiveRoot ζ p) : ∑ a : ZMod p, eZ p ζ a = 0 := by
  have h := hζ.geom_sum_eq_zero hp.out.one_lt
  rw [← h]
  refine Finset.sum_nbij ZMod.val (fun a _ => Finset.mem_range.2 (ZMod.val_lt a)) (fun a _ b _ e => ZMod.val_injective p e)
    (fun k hk => ⟨(k : ZMod p), Finset.mem_univ _, ZMod.val_cast_of_lt (Finset.mem_range.1 hk)⟩) (fun a _ => rfl)

/-- `Σ_{u ∈ (Z/pZ)^*} ζ^u = -1`. -/
lemma sum_eZ_units (ζ : K) (hζ : IsPrimitiveRoot ζ p) : ∑ u : (ZMod p)ˣ, eZ p ζ (u : ZMod p) = -1 := by
  have h0 := sum_eZ_all p ζ hζ
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : ZMod p))] at h0
  have h1 : eZ p ζ 0 = 1 := by simp [eZ]
  have h2 : ∑ a ∈ Finset.univ.erase (0 : ZMod p), eZ p ζ a = ∑ u : (ZMod p)ˣ, eZ p ζ (u : ZMod p) := by
    symm
    refine Finset.sum_bij (fun u _ => (u : ZMod p)) (fun u _ => by simp) (fun u _ v _ e => Units.ext e)
      (fun a ha => ⟨Units.mk0 a (by simpa using ha), Finset.mem_univ _, rfl⟩) (fun _ _ => rfl)
  rw [h1, h2] at h0
  linear_combination h0

open Classical in
/-- Lemma 16(b): `Σ_{i<N} η_i = Tr_{K/Q}(ζ) = -1`. -/
theorem sum_eta (ζ : K) (hζ : IsPrimitiveRoot ζ p) (g : (ZMod p)ˣ) (H : Subgroup (ZMod p)ˣ) (N : ℕ)
    (hd : PeriodData p g H N) : ∑ i ∈ Finset.range N, eta p ζ g H i = -1 := by
  rw [← sum_eZ_units p ζ hζ, Finset.sum_range]
  unfold eta
  rw [← Fintype.sum_prod_type']
  refine Fintype.sum_bijective (fun x : Fin N × H => g ^ (x.1 : ℕ) * (x.2 : (ZMod p)ˣ)) ?_ _ _ (fun x => by simp)
  rw [Fintype.bijective_iff_injective_and_card]
  constructor
  · intro x y e
    obtain ⟨h1, h2⟩ := coset_rel p g H N hd x.1 y.1 x.1.2 y.1.2 x.2 y.2 1 x.2.2 y.2.2 H.one_mem (by simpa using e)
    refine Prod.ext (Fin.ext h1) (Subtype.ext (by simpa using h2))
  · rw [Fintype.card_prod, Fintype.card_fin, ZMod.card_units p, ← Nat.card_eq_fintype_card,
      mul_comm, card_mul_N p g H N hd]


open Classical in
/-- The dual period `(η_j - f)/p`. -/
noncomputable def etaDual (ζ : K) (g : (ZMod p)ˣ) (H : Subgroup (ZMod p)ˣ) (j : ℕ) : K :=
  ((p : ℚ)⁻¹) • (eta p ζ g H j - ((Nat.card H : ℚ)) • (1 : K))

open Classical in
/-- Lemma 16(b): `((η_j - f)/p)_j` is the basis dual to `(η_i)` for `Tr_{F/Q} = Tr_{K/Q} / f`:
`Tr_{K/Q}(η_i (η_j - f)/p) / f = δ_{ij}`. -/
theorem dual_basis (ζ : K) (hζ : IsPrimitiveRoot ζ p) (g : (ZMod p)ˣ) (H : Subgroup (ZMod p)ˣ) (N : ℕ)
    (hd : PeriodData p g H N) (i j : ℕ) (hi : i < N) (hj : j < N) :
    Algebra.trace ℚ K (eta p ζ g H i * etaDual p ζ g H j) / (Nat.card H : ℚ) = if i = j then 1 else 0 := by
  have hf : (0 : ℚ) < Nat.card H := by
    have := card_mul_N p g H N hd
    have hp2 := hp.out.two_le
    exact_mod_cast Nat.pos_of_ne_zero (fun h0 => by rw [h0] at this; omega)
  have hp0 : (p : ℚ) ≠ 0 := by exact_mod_cast hp.out.ne_zero
  unfold etaDual
  rw [mul_smul_comm, map_smul, mul_sub, map_sub, mul_smul_comm, mul_one, map_smul,
    trace_eta_mul p ζ hζ g H N hd i j hi hj, trace_eta p ζ hζ g H i]
  generalize (Nat.card H : ℚ) = f at *
  split_ifs
  · simp only [smul_eq_mul]; field_simp; ring
  · simp only [smul_eq_mul]; field_simp; ring


/-- `PeriodData` for `N = 1`, `H = (Z/pZ)^*` (the field `F = Q`). -/
lemma periodData_top (hp5 : True) : ∃ g : (ZMod p)ˣ, PeriodData p g ⊤ 1 := by
  haveI : Fact p.Prime := hp
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := (ZMod p)ˣ)
  exact ⟨g, fun u => hg u, by simp, Subgroup.mem_top _⟩

end Periods

/-! ### Lemma 16(c): the prime above `p` (ring-theoretic core) -/

section PrimeAbove

/-- Lemma 16(c): let `R` be a commutative ring spanned over `Z` by elements `η_i`, with `p` prime,
`f` an integer, and `𝔭 = pR + Σ_i (η_i - f)R` a proper ideal. Then `𝔭` is maximal and `R/𝔭 ≅ F_p`. -/
theorem prime_above_p {R : Type*} [CommRing R] {ι : Type*} [Fintype ι] (p : ℕ) [Fact p.Prime]
    (η : ι → R) (f : ℤ) (hspan : ∀ x : R, ∃ c : ι → ℤ, x = ∑ i, (c i : R) * η i)
    (𝔭 : Ideal R) (h𝔭 : 𝔭 = Ideal.span (insert (p : R) (Set.range fun i => η i - (f : R))))
    (hne : 𝔭 ≠ ⊤) : 𝔭.IsMaximal ∧ Nonempty ((R ⧸ 𝔭) ≃+* ZMod p) := by
  haveI : Nontrivial (R ⧸ 𝔭) := Ideal.Quotient.nontrivial_iff.2 hne
  have hpz : ((Int.castRingHom (R ⧸ 𝔭)) (p : ℤ)) = 0 := by
    simp only [eq_intCast, Int.cast_natCast]
    rw [← map_natCast (Ideal.Quotient.mk 𝔭), Ideal.Quotient.eq_zero_iff_mem, h𝔭]
    exact Ideal.subset_span (Set.mem_insert _ _)
  haveI : CharP (R ⧸ 𝔭) p := (CharP.charP_iff_prime_eq_zero (Fact.out : p.Prime)).2 (by simpa using hpz)
  let φ : ZMod p →+* R ⧸ 𝔭 := ZMod.castHom (dvd_refl p) (R ⧸ 𝔭)
  have hinj : Function.Injective φ := φ.injective
  have hsurj : Function.Surjective φ := by
    intro y
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective y
    obtain ⟨c, hc⟩ := hspan x
    refine ⟨((∑ i, c i * f : ℤ) : ZMod p), ?_⟩
    have hη : ∀ i, Ideal.Quotient.mk 𝔭 (η i) = Ideal.Quotient.mk 𝔭 (f : R) := by
      intro i
      rw [Ideal.Quotient.eq, h𝔭]
      exact Ideal.subset_span (Set.mem_insert_of_mem _ ⟨i, rfl⟩)
    have : φ ((∑ i, c i * f : ℤ) : ZMod p) = ((∑ i, c i * f : ℤ) : R ⧸ 𝔭) := by
      simp [φ]
    rw [this, hc]
    simp only [map_sum, map_mul, map_intCast, hη]
    push_cast
    rfl
  let e : ZMod p ≃+* (R ⧸ 𝔭) := RingEquiv.ofBijective φ ⟨hinj, hsurj⟩
  have hfield : IsField (R ⧸ 𝔭) := MulEquiv.isField (Field.toIsField (ZMod p)) e.symm.toMulEquiv
  exact ⟨Ideal.Quotient.maximal_of_isField _ hfield, ⟨e.symm⟩⟩

end PrimeAbove

/-! ### Lemma 16(a): the lattice of periods has index 1 once the discriminants agree -/

/-- If a sublattice with Gram matrix `GΛ = P G Pᵀ` has the same nonzero Gram determinant as the lattice
with Gram matrix `G`, then `P` is unimodular, so the two lattices coincide. -/
lemma index_one_of_disc_eq {ι : Type*} [Fintype ι] [DecidableEq ι] (P G GΛ : Matrix ι ι ℤ)
    (hG : GΛ = P * G * P.transpose) (hdet : GΛ.det = G.det) (hne : G.det ≠ 0) : IsUnit P.det := by
  have h1 : GΛ.det = P.det * G.det * P.det := by
    rw [hG, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose]
  have h2 : P.det * P.det = 1 := by
    have : (P.det * P.det) * G.det = 1 * G.det := by
      calc (P.det * P.det) * G.det = GΛ.det := by rw [h1]; ring
        _ = 1 * G.det := by rw [hdet, one_mul]
    exact mul_right_cancel₀ hne this
  exact ⟨⟨P.det, P.det, h2, h2⟩, rfl⟩


/-! ### Lemma 16(b): discriminant and `c_F` (conductor-discriminant formula as hypothesis) -/

/-- Hypothesis (conductor-discriminant formula, [5, Theorem 3.11] of the README, with the fact that every nontrivial character of a subfield of `Q(ζ_p)` has conductor `p`):
every subfield `F` of `Q(ζ_p)` has `|Δ_F| = p^([F:Q] - 1)`. -/
def CondDiscFormula : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (F : IntermediateField ℚ (CyclotomicField p ℚ)),
    |NumberField.discr F| = (p : ℤ) ^ (Module.finrank ℚ F - 1)

/-- Lemma 16(b): under the conductor-discriminant formula, `rd_F / N_F = p^(1 - 1/N_F) / N_F`,
that is `c_F² = cF2 p N_F`. -/
theorem lemma16b_cF2 (hcd : CondDiscFormula) (p : ℕ) [Fact p.Prime]
    (F : IntermediateField ℚ (CyclotomicField p ℚ)) (N : ℕ) (hN : Module.finrank ℚ F = N) (hN1 : 1 ≤ N) :
    NumberField.rootDiscr F / N = cF2 p N := by
  have hp0 : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have hd := hcd p F
  rw [hN] at hd
  unfold NumberField.rootDiscr cF2
  rw [hN, hd]
  have : ((((p : ℤ) ^ (N - 1) : ℤ)) : ℝ) = ((p : ℝ) ^ (N - 1 : ℕ) : ℝ) := by push_cast; rfl
  rw [this, ← Real.rpow_natCast, ← Real.rpow_mul hp0.le]
  congr 2
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN1
  push_cast [Nat.cast_sub hN1]
  field_simp

/-- Satisfiability of the discriminant hypothesis at `F = Q(ζ_p)` itself: `|Δ_K| = p^(p-2)`, `p` odd. -/
lemma condDisc_K (p : ℕ) [hp : Fact p.Prime] (hodd : p ≠ 2) :
    |NumberField.discr (CyclotomicField p ℚ)| = (p : ℤ) ^ (Module.finrank ℚ (CyclotomicField p ℚ) - 1) := by
  haveI : NeZero p := ⟨hp.out.ne_zero⟩
  haveI : NeZero (p : ℚ) := ⟨by exact_mod_cast hp.out.ne_zero⟩
  haveI hcyc : IsCyclotomicExtension {p} ℚ (CyclotomicField p ℚ) := CyclotomicField.isCyclotomicExtension p ℚ
  haveI : IsCyclotomicExtension {p ^ 1} ℚ (CyclotomicField p ℚ) := by
    rw [pow_one]; exact hcyc
  have h := IsCyclotomicExtension.Rat.discr_prime_pow p 1 (CyclotomicField p ℚ)
  have hfr : Module.finrank ℚ (CyclotomicField p ℚ) = p - 1 := by
    rw [IsCyclotomicExtension.Rat.finrank p (CyclotomicField p ℚ), Nat.totient_prime hp.out]
  rw [hfr]
  have h' : NumberField.discr (CyclotomicField p ℚ) = (-1) ^ ((p ^ 1).totient / 2) * (p : ℤ) ^ (p ^ (1 - 1) * ((p - 1) * 1 - 1)) := h
  rw [h', abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, abs_pow, Int.abs_natCast]
  congr 1
  simp only [Nat.sub_self, pow_zero, one_mul, mul_one]


/-! ### The chain of divisors and the step bound `r = P(N)` (Theorem 15, notation) -/

/-- `P(N)`: the largest prime factor of `N` (`0` for `N = 1`). -/
def bigP (N : ℕ) : ℕ := N.primeFactors.sup id

/-- The chain `N_i = (product of the first i prime factors of N)` of divisors of `N`. -/
def chainDeg (N i : ℕ) : ℕ := (N.primeFactorsList.take i).prod

lemma chainDeg_zero (N : ℕ) : chainDeg N 0 = 1 := by simp [chainDeg]

lemma chainDeg_last (N : ℕ) (hN : N ≠ 0) : chainDeg N N.primeFactorsList.length = N := by
  simp [chainDeg, Nat.prod_primeFactorsList hN]

lemma le_bigP {N q : ℕ} (hq : q ∈ N.primeFactorsList) : q ≤ bigP N := by
  have hN : N ≠ 0 := by rintro rfl; simp at hq
  unfold bigP
  exact Finset.le_sup (f := id) (Nat.mem_primeFactors.2 ⟨(Nat.prime_of_mem_primeFactorsList hq), (Nat.dvd_of_mem_primeFactorsList hq), hN⟩)

/-- Each step of the chain: `N_i ∣ N_{i+1}` with prime quotient `r_{i+1} ≤ P(N)`. -/
lemma chainDeg_step (N i : ℕ) (hi : i < N.primeFactorsList.length) :
    chainDeg N i ∣ chainDeg N (i + 1) ∧ (chainDeg N (i + 1) / chainDeg N i).Prime ∧
      chainDeg N (i + 1) / chainDeg N i ≤ bigP N := by
  have hmem : N.primeFactorsList[i] ∈ N.primeFactorsList := List.getElem_mem hi
  have hprime : (N.primeFactorsList[i]).Prime := Nat.prime_of_mem_primeFactorsList hmem
  have hsucc : chainDeg N (i + 1) = chainDeg N i * N.primeFactorsList[i] := by
    unfold chainDeg
    rw [List.take_succ_eq_append_getElem hi, List.prod_append]
    simp
  have hpos : 0 < chainDeg N i := by
    unfold chainDeg
    apply List.prod_pos
    intro a ha
    exact (Nat.prime_of_mem_primeFactorsList (List.mem_of_mem_take ha)).pos
  refine ⟨⟨_, hsucc⟩, ?_, ?_⟩ <;> rw [hsucc, Nat.mul_div_cancel_left _ hpos]
  · exact hprime
  · exact le_bigP hmem

/-- Chain of Theorem 15: `1 = N_0 ∣ N_1 ∣ ... ∣ N_t = N` with prime quotients at most `P(N)`. -/
theorem chain_exists (N : ℕ) (hN : N ≠ 0) :
    ∃ (t : ℕ) (D : ℕ → ℕ), D 0 = 1 ∧ D t = N ∧
      ∀ i < t, D i ∣ D (i + 1) ∧ (D (i + 1) / D i).Prime ∧ D (i + 1) / D i ≤ bigP N :=
  ⟨N.primeFactorsList.length, chainDeg N, chainDeg_zero N, chainDeg_last N hN, fun i hi => chainDeg_step N i hi⟩

/-- The example `p = 701`: `N = 350`, chain `1, 2, 10, 50, 350`, `r = 7`. -/
lemma example701_chain : (List.range 5).map (chainDeg 350) = [1, 2, 10, 50, 350] ∧ bigP 350 = 7 := by
  constructor
  · decide +kernel
  · decide +kernel


/-! ### The parameter `m*` of Theorem 15 -/

/-- Real form of `m*`: `(2n)^(C (k+r)²) · 2^(C (k+r)⁴)`. -/
noncomputable def mstarReal (C : ℝ) (n k r : ℕ) : ℝ :=
  (2 * (n : ℝ)) ^ (C * ((k : ℝ) + r) ^ 2) * (2 : ℝ) ^ (C * ((k : ℝ) + r) ^ 4)

/-- `m* = ⌈(2n)^(C (k+r)²) 2^(C (k+r)⁴)⌉`. -/
noncomputable def mstar (C : ℝ) (n k r : ℕ) : ℕ := ⌈mstarReal C n k r⌉₊

/-- `ln m*` has the form `C ((k+r)² ln 2n + (k+r)⁴ ln 2)` before rounding. -/
lemma log_mstarReal (C : ℝ) (n k r : ℕ) (hn : 1 ≤ n) :
    Real.log (mstarReal C n k r) = C * ((k : ℝ) + r) ^ 2 * Real.log (2 * n) + C * ((k : ℝ) + r) ^ 4 * Real.log 2 := by
  have h2n : (0 : ℝ) < 2 * n := by positivity
  unfold mstarReal
  rw [Real.log_mul (Real.rpow_pos_of_pos h2n _).ne' (Real.rpow_pos_of_pos two_pos _).ne',
    Real.log_rpow h2n, Real.log_rpow two_pos]

/-- Rounding costs at most `ln 2`: `ln m* ≤ ln (real value) + ln 2` when the real value is `≥ 1`. -/
lemma log_mstar_le (C : ℝ) (n k r : ℕ) (h1 : 1 ≤ mstarReal C n k r) :
    Real.log (mstar C n k r : ℝ) ≤ Real.log (mstarReal C n k r) + Real.log 2 := by
  unfold mstar
  have hc : (⌈mstarReal C n k r⌉₊ : ℝ) ≤ 2 * mstarReal C n k r := by
    have := Nat.ceil_lt_add_one (a := mstarReal C n k r) (by linarith)
    linarith
  have hpos : (0 : ℝ) < ⌈mstarReal C n k r⌉₊ := by
    exact_mod_cast Nat.ceil_pos.2 (by linarith)
  calc Real.log (⌈mstarReal C n k r⌉₊ : ℝ) ≤ Real.log (2 * mstarReal C n k r) := Real.log_le_log hpos hc
    _ = Real.log 2 + Real.log (mstarReal C n k r) := Real.log_mul (by norm_num) (by linarith)
    _ = _ := by ring

/-- Example `p = 701` (`n = 700`, rank parameter `3`): with `r = 7` the exponent form is
`C (100 ln 1400 + 10⁴ ln 2) ≤ C (100 ln 1400 + 10⁴)`, and this is smaller than the form for `r = 701`,
`C (704² ln 1400 + 704⁴ ln 2)`. -/
lemma example701_mstar (C : ℝ) (hC : 0 < C) :
    Real.log (mstarReal C 700 3 7) ≤ C * (100 * Real.log 1400 + 10 ^ 4) ∧
      Real.log (mstarReal C 700 3 7) < Real.log (mstarReal C 700 3 701) := by
  have hl2 : Real.log 2 < 1 := by
    have := Real.log_two_lt_d9; linarith
  have hl2p : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hl : 0 < Real.log 1400 := Real.log_pos (by norm_num)
  rw [log_mstarReal C 700 3 7 (by norm_num), log_mstarReal C 700 3 701 (by norm_num)]
  norm_num
  constructor
  · nlinarith [mul_pos hC hl2p, mul_lt_mul_of_pos_left hl2 hC]
  · nlinarith [mul_pos hC hl, mul_pos hC hl2p]


/-! ### Theorem 18: `ν_p² = rd_K / n` and the numbers for `p = 701` -/

/-- Theorem 18 (proof): `ν_p² = rd_K / n` for `K = Q(ζ_p)`, `p` an odd prime. -/
lemma nu2_eq_rootDiscr (p : ℕ) [hp : Fact p.Prime] (hodd : p ≠ 2) :
    nu2 p = NumberField.rootDiscr (CyclotomicField p ℚ) / ((p : ℝ) - 1) := by
  haveI : NeZero p := ⟨hp.out.ne_zero⟩
  haveI : NeZero (p : ℚ) := ⟨by exact_mod_cast hp.out.ne_zero⟩
  haveI hcyc : IsCyclotomicExtension {p} ℚ (CyclotomicField p ℚ) := CyclotomicField.isCyclotomicExtension p ℚ
  have hfr : Module.finrank ℚ (CyclotomicField p ℚ) = p - 1 := by
    rw [IsCyclotomicExtension.Rat.finrank p (CyclotomicField p ℚ), Nat.totient_prime hp.out]
  have hd := condDisc_K p hodd
  rw [hfr] at hd
  have h2 : 2 ≤ p := hp.out.two_le
  have hp3 : 3 ≤ p := by have := hp.out.eq_one_or_self_of_dvd 2; omega
  have hp0 : (0 : ℝ) < p := by positivity
  unfold nu2 NumberField.rootDiscr
  rw [hfr, hd]
  have : ((((p : ℤ) ^ (p - 1 - 1) : ℤ)) : ℝ) = ((p : ℝ) ^ (p - 1 - 1 : ℕ) : ℝ) := by push_cast; rfl
  rw [this, ← Real.rpow_natCast, ← Real.rpow_mul hp0.le]
  have e1 : (((p - 1 - 1 : ℕ) : ℝ)) * ((((p - 1 : ℕ) : ℝ))⁻¹) = ((p : ℝ) - 2) / ((p : ℝ) - 1) := by
    have : ((p - 1 - 1 : ℕ) : ℝ) = (p : ℝ) - 2 := by
      rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; push_cast; ring
    have h' : ((p - 1 : ℕ) : ℝ) = (p : ℝ) - 1 := by rw [Nat.cast_sub (by omega)]; push_cast; ring
    rw [this, h', div_eq_mul_inv]
  rw [e1]

/-- `x = 701^(1/700)` satisfies `x^700 = 701`. -/
lemma pow701 : ((701 : ℝ) ^ (1 / (700 : ℝ))) ^ 700 = 701 := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
  norm_num

lemma x701_bounds : 1.0094 < (701 : ℝ) ^ (1 / (700 : ℝ)) ∧ (701 : ℝ) ^ (1 / (700 : ℝ)) < 1.00941 := by
  have hx := pow701
  have hxpos : 0 < (701 : ℝ) ^ (1 / (700 : ℝ)) := Real.rpow_pos_of_pos (by norm_num) _
  have q1 : ((10094 : ℚ) / 10000) ^ 700 < 701 := by decide +kernel
  have q2 : (701 : ℚ) < ((100941 : ℚ) / 100000) ^ 700 := by decide +kernel
  have r1 : ((10094 : ℝ) / 10000) ^ 700 < 701 := by
    have := (Rat.cast_lt (K := ℝ)).2 q1; push_cast at this; exact this
  have r2 : (701 : ℝ) < ((100941 : ℝ) / 100000) ^ 700 := by
    have := (Rat.cast_lt (K := ℝ)).2 q2; push_cast at this; exact this
  have e1 : (1.0094 : ℝ) = 10094 / 10000 := by norm_num
  have e2 : (1.00941 : ℝ) = 100941 / 100000 := by norm_num
  constructor
  · by_contra h
    have h := not_lt.1 h
    rw [e1] at h
    have := pow_le_pow_left₀ hxpos.le h 700
    rw [hx] at this
    linarith
  · by_contra h
    have h := not_lt.1 h
    rw [e2] at h
    have := pow_le_pow_left₀ (by norm_num) h 700
    rw [hx] at this
    linarith

/-- `ν_701² = 701^(699/700)/700 = 701/(700 x)`, `x = 701^(1/700)`. -/
lemma nu2_701 : nu2 701 = 701 / (700 * (701 : ℝ) ^ (1 / (700 : ℝ))) := by
  unfold nu2
  have hx : (701 : ℝ) ^ ((699 : ℝ) / 700) * (701 : ℝ) ^ (1 / (700 : ℝ)) = 701 := by
    rw [← Real.rpow_add (by norm_num)]
    norm_num
  have hxpos : 0 < (701 : ℝ) ^ (1 / (700 : ℝ)) := Real.rpow_pos_of_pos (by norm_num) _
  have e : (((701 : ℕ) : ℝ) - 2) / (((701 : ℕ) : ℝ) - 1) = (699 : ℝ) / 700 := by norm_num
  rw [e]
  have : (((701 : ℕ) : ℝ) - 1) = 700 := by norm_num
  rw [this]
  field_simp
  push_cast
  linarith

/-- Numbers of the text for `p = 701`: `ν_701 ≈ 0.99604` and `τ_701/ν_701 ≈ 1.00469`
(rigorous enclosures). -/
theorem numbers701 :
    0.9960 < Real.sqrt (nu2 701) ∧ Real.sqrt (nu2 701) < 0.9961 ∧
      1.0046 < Real.sqrt (tau2 701 / nu2 701) ∧ Real.sqrt (tau2 701 / nu2 701) < 1.0048 := by
  obtain ⟨hl, hu⟩ := x701_bounds
  have hr : tau2 701 / nu2 701 = (701 : ℝ) ^ (1 / (700 : ℝ)) := by
    have := tau2_div_nu2 701 (by norm_num)
    norm_num at this ⊢
    exact this
  rw [hr, nu2_701]
  set x := (701 : ℝ) ^ (1 / (700 : ℝ)) with hxdef
  have hx0 : 0 < x := by linarith
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [Real.lt_sqrt (by norm_num), lt_div_iff₀ (by positivity)]
    nlinarith
  · rw [Real.sqrt_lt' (by norm_num), div_lt_iff₀ (by positivity)]
    nlinarith
  · rw [Real.lt_sqrt (by norm_num)]
    nlinarith
  · rw [Real.sqrt_lt' (by norm_num)]
    nlinarith


/-! ### Main theorems -/

open Classical in
/-- Lemma 16(a), Gram matrix of the periods for `Tr_{F/Q} = Tr_{K/Q}/f`: it is `p I - f J`. -/
theorem gram_periods_eq (p : ℕ) [hp : Fact p.Prime] {K : Type*} [Field K] [CharZero K]
    [IsCyclotomicExtension {p} ℚ K] (ζ : K) (hζ : IsPrimitiveRoot ζ p) (g : (ZMod p)ˣ)
    (H : Subgroup (ZMod p)ˣ) (N : ℕ) (hd : PeriodData p g H N) :
    (Matrix.of fun i j : Fin N => Algebra.trace ℚ K (eta p ζ g H i * eta p ζ g H j) / (Nat.card H : ℚ))
      = gramP p (Nat.card H) N := by
  have hf : (0 : ℚ) < Nat.card H := by
    have := card_mul_N p g H N hd
    have hp2 := hp.out.two_le
    exact_mod_cast Nat.pos_of_ne_zero (fun h0 => by rw [h0] at this; omega)
  ext i j
  rw [Matrix.of_apply, trace_eta_mul p ζ hζ g H N hd i j i.2 j.2]
  simp only [gramP, J, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, Matrix.of_apply]
  by_cases h : i = j
  · simp [h]; field_simp
  · have h' : ¬ ((i : ℕ) = j) := fun e => h (Fin.ext e)
    simp [h, h']; field_simp


/-- **Lemma 16 (Gaussian periods), parts (a), (b), proved without the conductor-discriminant formula.**
For `K = Q(ζ_p)`, `g` a primitive root, `H` the subgroup of index `N` containing `-1`, `f = |H|`:
`f N = p - 1`; the Gram matrix of `(η_i)` for `Tr_{F/Q}` is `pI - fJ` with determinant `p^(N-1)`, inverse
`(I + fJ)/p` and least eigenvalue `≥ 1`; `|σ(η_i)| ≤ f` at all places; `Σ η_i = -1`, `Tr_{F/Q}(η_i) = -1`
(i.e. `Tr_{K/Q} η_i = -f`); and `((η_j - f)/p)_j` is the dual family. -/
theorem lemma16 (p : ℕ) [hp : Fact p.Prime] {K : Type*} [Field K] [CharZero K]
    [IsCyclotomicExtension {p} ℚ K] (ζ : K) (hζ : IsPrimitiveRoot ζ p) (g : (ZMod p)ˣ)
    (H : Subgroup (ZMod p)ˣ) (N : ℕ) (hd : PeriodData p g H N) :
    Nat.card H * N = p - 1 ∧
    (Matrix.of fun i j : Fin N => Algebra.trace ℚ K (eta p ζ g H i * eta p ζ g H j) / (Nat.card H : ℚ))
      = gramP p (Nat.card H) N ∧
    (1 ≤ N → (gramP p (Nat.card H) N).det = (p : ℚ) ^ (N - 1)) ∧
    gramP p (Nat.card H) N * (((p : ℚ)⁻¹) • (1 + (Nat.card H : ℚ) • J N)) = 1 ∧
    (∀ x : Fin N → ℚ, ∑ i, x i * x i ≤ x ⬝ᵥ (gramP p (Nat.card H) N).mulVec x) ∧
    (∀ (σ : K →+* ℂ) (i : ℕ), ‖σ (eta p ζ g H i)‖ ≤ (Nat.card H : ℝ)) ∧
    ∑ i ∈ Finset.range N, eta p ζ g H i = -1 ∧
    (∀ i : ℕ, Algebra.trace ℚ K (eta p ζ g H i) / (Nat.card H : ℚ) = -1) ∧
    (∀ i j : ℕ, i < N → j < N →
      Algebra.trace ℚ K (eta p ζ g H i * etaDual p ζ g H j) / (Nat.card H : ℚ) = if i = j then 1 else 0) := by
  have hcard := card_mul_N p g H N hd
  have hf : (0 : ℚ) < Nat.card H := by
    have hp2 := hp.out.two_le
    exact_mod_cast Nat.pos_of_ne_zero (fun h0 => by rw [h0] at hcard; omega)
  have hpe : p = Nat.card H * N + 1 := by have := hp.out.two_le; omega
  refine ⟨hcard, gram_periods_eq p ζ hζ g H N hd, fun hN => det_gramP p _ N hN hpe,
    gramP_inv p _ N hpe, fun x => gramP_quad_ge p _ N hpe x,
    fun σ i => norm_eta_le p σ ζ hζ g H i, sum_eta p ζ hζ g H N hd, fun i => ?_,
    fun i j hi hj => dual_basis p ζ hζ g H N hd i j hi hj⟩
  rw [trace_eta p ζ hζ g H i]
  field_simp


/-- Non-vacuity of Lemma 16 (the hypotheses hold): for `N = 1`, `H = (Z/pZ)^*`, `F = Q`, there is a
primitive root `g` with `PeriodData`, and the formula gives `Tr(η_0²) = p - 1` (here `η_0 = -1`). -/
lemma lemma16_content_top (p : ℕ) [hp : Fact p.Prime] {K : Type*} [Field K] [CharZero K]
    [IsCyclotomicExtension {p} ℚ K] (ζ : K) (hζ : IsPrimitiveRoot ζ p) :
    ∃ g : (ZMod p)ˣ, PeriodData p g ⊤ 1 ∧
      Algebra.trace ℚ K (eta p ζ g ⊤ 0 * eta p ζ g ⊤ 0) = (p : ℚ) - 1 := by
  obtain ⟨g, hg⟩ := periodData_top p trivial
  refine ⟨g, hg, ?_⟩
  have h := trace_eta_mul p ζ hζ g ⊤ 1 hg 0 0 (by norm_num) (by norm_num)
  have hc : Nat.card (⊤ : Subgroup (ZMod p)ˣ) = p - 1 := by
    rw [Subgroup.card_top, Nat.card_eq_fintype_card, ZMod.card_units p]
  rw [h, hc]
  have := hp.out.one_le
  push_cast [Nat.cast_sub this]
  ring

/-- Non-vacuity of Lemma 16 (the formula can fail without the hypothesis `-1 ∈ H`): for `p = 5`,
`H = {1}`, `N = 4` the formula `Tr(η_0²) = p f - f² = 4` is false: `Tr(ζ²) = -1`. -/
lemma lemma16_fails_without_minus_one :
    haveI : NeZero (5 : ℕ) := ⟨by norm_num⟩
    ∃ (ζ : CyclotomicField 5 ℚ), IsPrimitiveRoot ζ 5 ∧
      Algebra.trace ℚ (CyclotomicField 5 ℚ) (ζ ^ 2) = -1 ∧ (-1 : ℚ) ≠ 5 * 1 - 1 ^ 2 := by
  haveI : NeZero (5 : ℕ) := ⟨by norm_num⟩
  haveI : Fact (Nat.Prime 5) := ⟨by norm_num⟩
  haveI : NeZero ((5 : ℕ) : ℚ) := ⟨by norm_num⟩
  haveI hcyc : IsCyclotomicExtension {5} ℚ (CyclotomicField 5 ℚ) := CyclotomicField.isCyclotomicExtension 5 ℚ
  have hζ := IsCyclotomicExtension.zeta_spec 5 ℚ (CyclotomicField 5 ℚ)
  refine ⟨IsCyclotomicExtension.zeta 5 ℚ (CyclotomicField 5 ℚ), hζ, ?_, by norm_num⟩
  rw [trace_zeta_pow 5 _ hζ 2, if_neg (by norm_num)]


/-! ### Theorem 15 (prime conductors) -/

lemma bigP_le (N : ℕ) : bigP N ≤ N := by
  unfold bigP
  refine Finset.sup_le fun q hq => ?_
  obtain ⟨hqp, hqd, hN⟩ := Nat.mem_primeFactors.1 hq
  exact Nat.le_of_dvd (Nat.pos_of_ne_zero hN) hqd

lemma one_le_mstarReal (C : ℝ) (hC : 0 ≤ C) (n k r : ℕ) (hn : 1 ≤ n) : 1 ≤ mstarReal C n k r := by
  unfold mstarReal
  have h2n : (1 : ℝ) ≤ 2 * n := by
    have : (1 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  apply one_le_mul_of_one_le_of_one_le
  · exact Real.one_le_rpow h2n (by positivity)
  · exact Real.one_le_rpow (by norm_num) (by positivity)

/-- Hypothesis (Theorem 15, proof, items 1 to 10, and Theorem 3 of the source): the algorithmic
statements (a), (b) of Theorem 3 for module lattices of prime conductor `p` and rank `k`, along any tower
of `Q(ζ_p)^+` whose steps have degree at most `r ≥ P((p-1)/2)`, hold with `m = m*`.
`Holds p k r m` is the (abstract) statement "(a) and (b) of Theorem 3 hold for conductor `p`, rank `k`,
chain parameter `r` and bound `m`"; it is not defined here, since it is a statement about algorithms. -/
def PrimeConductorAlgorithm (Holds : ℕ → ℕ → ℕ → ℕ → Prop) (C : ℝ) : Prop :=
  ∀ p k r : ℕ, p.Prime → 5 ≤ p → bigP ((p - 1) / 2) ≤ r → Holds p k r (mstar C (p - 1) k r)

/-- **Theorem 15 (prime conductors), number-theoretic and arithmetic content.** For a prime `p ≥ 5`, with
`N = (p-1)/2` and `r = P(N)`: there is a chain `1 = N_0 ∣ ... ∣ N_t = N` with prime quotients at most `r`,
`r ≤ N < p`; the statements of Theorem 3 hold with `m*` (assuming `PrimeConductorAlgorithm`); and
`ln m* ≤ C((k+r)² ln 2n + (k+r)⁴ ln 2) + ln 2`, `n = p - 1`. -/
theorem theorem15 (Holds : ℕ → ℕ → ℕ → ℕ → Prop) (C : ℝ) (hC : 0 ≤ C)
    (hAlg : PrimeConductorAlgorithm Holds C) (p k : ℕ) (hp : p.Prime) (h5 : 5 ≤ p) :
    (∃ (t : ℕ) (D : ℕ → ℕ), D 0 = 1 ∧ D t = (p - 1) / 2 ∧
      ∀ i < t, D i ∣ D (i + 1) ∧ (D (i + 1) / D i).Prime ∧ D (i + 1) / D i ≤ bigP ((p - 1) / 2)) ∧
    bigP ((p - 1) / 2) ≤ (p - 1) / 2 ∧ (p - 1) / 2 < p ∧
    Holds p k (bigP ((p - 1) / 2)) (mstar C (p - 1) k (bigP ((p - 1) / 2))) ∧
    Real.log (mstar C (p - 1) k (bigP ((p - 1) / 2)) : ℝ) ≤
      C * ((k : ℝ) + bigP ((p - 1) / 2)) ^ 2 * Real.log (2 * ((p - 1 : ℕ) : ℝ)) +
        C * ((k : ℝ) + bigP ((p - 1) / 2)) ^ 4 * Real.log 2 + Real.log 2 := by
  have hN : (p - 1) / 2 ≠ 0 := by omega
  refine ⟨chain_exists _ hN, bigP_le _, by omega, hAlg p k _ hp h5 le_rfl, ?_⟩
  have h1 := one_le_mstarReal C hC (p - 1) k (bigP ((p - 1) / 2)) (by omega)
  have := log_mstar_le C (p - 1) k (bigP ((p - 1) / 2)) h1
  rw [log_mstarReal C (p - 1) k _ (by omega)] at this
  linarith

/-- Non-vacuity of Theorem 15: the hypothesis is satisfiable (take `Holds` trivial), fails for the
empty statement `Holds = False` (so it is not implied by the other facts), and for `p = 701` the chain
is `1, 2, 10, 50, 350` with `r = 7`. -/
lemma theorem15_content (C : ℝ) :
    PrimeConductorAlgorithm (fun _ _ _ _ => True) C ∧
    ¬ PrimeConductorAlgorithm (fun _ _ _ _ => False) C ∧
    ((List.range 5).map (chainDeg 350) = [1, 2, 10, 50, 350] ∧ bigP 350 = 7) := by
  refine ⟨fun _ _ _ _ _ _ => trivial, fun h => ?_, example701_chain⟩
  exact h 5 0 (bigP ((5 - 1) / 2)) (by norm_num) le_rfl le_rfl


/-! ### Theorem 18 (Module-LWE, Module-SIS and NTRU over `Z[ζ_p]`) -/

/-- `τ_p² = 1 + 1/n = p/(p-1)`: the value of the largest eigenvalue of the power-basis Gram matrix. -/
lemma tau2_eq (p : ℕ) (hp : 2 ≤ p) : tau2 p = (((1 + 1 / (((p - 1 : ℕ)) : ℚ) : ℚ)) : ℝ) := by
  unfold tau2
  have h2 : (2 : ℝ) ≤ p := by exact_mod_cast hp
  have h1 : (0 : ℝ) < (p : ℝ) - 1 := by linarith
  push_cast [Nat.cast_sub (by omega : 1 ≤ p)]
  field_simp
  ring

lemma powGram_mulVec (n : ℕ) (x : Fin n → ℚ) (i : Fin n) :
    (powGram n).mulVec x i = (1 + 1 / (n : ℚ)) * x i - (1 / (n : ℚ)) * ∑ j, x j := by
  simp [powGram, J, Matrix.mulVec, dotProduct, Matrix.one_apply, sub_mul, Finset.sum_sub_distrib,
    Finset.mul_sum]

/-- The largest eigenvalue `1 + 1/n` of `powGram n` is attained (`n ≥ 2`). -/
lemma powGram_eigen (n : ℕ) (hn : 2 ≤ n) :
    ∃ x : Fin n → ℚ, x ≠ 0 ∧ (powGram n).mulVec x = (1 + 1 / (n : ℚ)) • x := by
  let a : Fin n := ⟨0, by omega⟩
  let b : Fin n := ⟨1, by omega⟩
  have hab : a ≠ b := by simp [a, b, Fin.ext_iff]
  refine ⟨Pi.single a 1 - Pi.single b 1, ?_, ?_⟩
  · intro h
    have := congrFun h a
    simp [Pi.single_apply, hab] at this
  · ext i
    have hs : ∑ j, ((Pi.single a (1:ℚ) - Pi.single b 1 : Fin n → ℚ) j) = 0 := by
      simp [Finset.sum_sub_distrib]
    have hm := powGram_mulVec n (Pi.single a (1:ℚ) - Pi.single b 1) i
    rw [hm, hs]
    simp

/-- Hypothesis (Theorem 18, proof): the proofs of Theorems 10 and 11 of the source use the conductor only
through the algorithm for canonical filtrations (`Alg c`) and Lemmas 12 to 14; hence `Alg c` implies
`Thm1011 c` for every conductor `c`. -/
def FiltrationTransfer (Alg Thm1011 : ℕ → Prop) : Prop := ∀ c, Alg c → Thm1011 c

/-- **Theorem 18, constants.** For a prime `p ≥ 5`, `n = p - 1`, `K = Q(ζ_p)`: the Gram matrix of the power
basis is `(1 + 1/n) I - J/n`, with largest eigenvalue `1 + 1/n = τ_p²` (attained), inverse `(I + J) n/(n+1)` with
diagonal `2n/(n+1)`; `ν_p² = rd_K / n` and `τ_p²/ν_p² = p^(1/(p-1))` (so `τ_p/ν_p = p^(1/(2(p-1)))`);
`μ_p² τ_p² = 2`. Together with `FiltrationTransfer`, the algorithm of Theorem 15 gives Theorems 10, 11. -/
theorem theorem18 (Alg Thm1011 : ℕ → Prop) (hT : FiltrationTransfer Alg Thm1011)
    (hAlg : ∀ p, p.Prime → 5 ≤ p → Alg p) (p : ℕ) [hp : Fact p.Prime] (h5 : 5 ≤ p) :
    Thm1011 p ∧
    tau2 p = (((1 + 1 / (((p - 1 : ℕ)) : ℚ) : ℚ)) : ℝ) ∧
    (∀ x : Fin (p - 1) → ℚ, x ⬝ᵥ (powGram (p - 1)).mulVec x ≤ (1 + 1 / (((p - 1 : ℕ)) : ℚ)) * ∑ i, x i * x i) ∧
    (∃ x : Fin (p - 1) → ℚ, x ≠ 0 ∧ (powGram (p - 1)).mulVec x = (1 + 1 / (((p - 1 : ℕ)) : ℚ)) • x) ∧
    powGram (p - 1) * ((((p - 1 : ℕ) : ℚ) / ((p - 1 : ℕ) + 1)) • (1 + J (p - 1))) = 1 ∧
    (∀ i : Fin (p - 1), ((((p - 1 : ℕ) : ℚ) / ((p - 1 : ℕ) + 1)) • (1 + J (p - 1))) i i
      = 2 * ((p - 1 : ℕ) : ℚ) / (((p - 1 : ℕ) : ℚ) + 1)) ∧
    nu2 p = NumberField.rootDiscr (CyclotomicField p ℚ) / ((p : ℝ) - 1) ∧
    tau2 p / nu2 p = (p : ℝ) ^ (1 / ((p : ℝ) - 1)) ∧
    mu2 p * tau2 p = 2 := by
  have h2 : 2 ≤ p := by omega
  refine ⟨hT p (hAlg p hp.out h5), tau2_eq p h2, fun x => powGram_quad_le _ x,
    powGram_eigen _ (by omega), powGram_inv _ (by omega), fun i => powGram_inv_diag _ i,
    nu2_eq_rootDiscr p (by omega), tau2_div_nu2 p h2, mu2_mul_tau2 p h2⟩

/-- Non-vacuity of Theorem 18: its hypotheses hold for a trivial instance, the conclusion carries content
(`τ_5/ν_5 ≠ 1`, so the formula `p^(1/(2(p-1)))` is not a trivial identity), and for `p = 701` the
numbers `ν_701 ≈ 0.99604`, `τ_701/ν_701 ≈ 1.00469` are enclosed by `numbers701`. -/
lemma theorem18_content :
    FiltrationTransfer (fun _ => True) (fun _ => True) ∧
    ¬ FiltrationTransfer (fun _ => True) (fun _ => False) ∧
    tau2 5 / nu2 5 ≠ 1 := by
  refine ⟨fun _ _ => trivial, fun h => h 0 trivial, ?_⟩
  rw [tau2_div_nu2 5 (by norm_num)]
  have : (1 : ℝ) < (5 : ℕ) := by norm_num
  have h := Real.one_lt_rpow (x := ((5 : ℕ) : ℝ)) this (z := 1 / (((5 : ℕ) : ℝ) - 1)) (by norm_num)
  exact ne_of_gt h


open Classical in
/-- Lemma 16(b), consequence used in Lemma 17 with `d = p`: `p (η_j - f)/p = η_j - f` lies in every
subring containing `η_j`, so `d = p` satisfies `d b*_j ∈ O`. -/
lemma p_dual_integral (p : ℕ) [hp : Fact p.Prime] {K : Type*} [Field K] [CharZero K]
    (ζ : K) (g : (ZMod p)ˣ) (H : Subgroup (ZMod p)ˣ) (j : ℕ) (O : Subring K)
    (hη : eta p ζ g H j ∈ O) : (p : K) * etaDual p ζ g H j ∈ O := by
  have hp0 : (p : K) ≠ 0 := by exact_mod_cast hp.out.ne_zero
  have : (p : K) * etaDual p ζ g H j = eta p ζ g H j - (Nat.card H : K) := by
    unfold etaDual
    simp only [Rat.smul_def, mul_one, Rat.cast_inv, Rat.cast_natCast]
    field_simp
  rw [this]
  exact O.sub_mem hη (natCast_mem O _)


/-! ### Non-vacuity lemmas for Lemma 16(b), (c) and Lemma 17 -/

/-- Non-vacuity of Lemma 17: duality holds for the one-place instance, and fails when the dual family is `0`. -/
lemma lemma17_content :
    DualAtPlaces (fun (_ : Unit) (_ : Unit) => (1 : ℝ)) (fun _ _ => 1) ∧
    ¬ DualAtPlaces (fun (_ : Unit) (_ : Unit) => (1 : ℝ)) (fun _ _ => 0) := by
  refine ⟨fun v w => by simp, fun h => ?_⟩
  have := h () ()
  simp at this

/-- Non-vacuity of Lemma 16(b): `c_F² = 1` for `F = Q`, and the ratio bounds are an instance with `p = 5`,
`[F : F'] = 2`. -/
lemma lemma16b_content :
    cF2 5 1 = 1 ∧ (2 : ℝ) / 5 ≤ cF2 5 1 / cF2 5 2 ∧ cF2 5 1 / cF2 5 2 ≤ 2 := by
  have h1 : cF2 5 1 = 1 := by simp [cF2]
  have h := cF2_ratio_bounds 5 2 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  refine ⟨h1, ?_⟩
  norm_num at h
  exact ⟨by linarith [h.1], by linarith [h.2]⟩

/-- Non-vacuity of Lemma 16(c): for `R = Z`, `η = 1`, `f = 1` the ideal is `pZ`, with `Z/pZ ≅ F_p`. -/
lemma prime_above_p_content (p : ℕ) [hp : Fact p.Prime] :
    (Ideal.span (insert (p : ℤ) (Set.range fun _ : Unit => (1 : ℤ) - ((1 : ℤ) : ℤ))) : Ideal ℤ).IsMaximal ∧
      Nonempty ((ℤ ⧸ (Ideal.span (insert (p : ℤ) (Set.range fun _ : Unit => (1 : ℤ) - ((1 : ℤ) : ℤ))) : Ideal ℤ)) ≃+* ZMod p) := by
  have hne : (Ideal.span (insert (p : ℤ) (Set.range fun _ : Unit => (1 : ℤ) - ((1 : ℤ) : ℤ))) : Ideal ℤ) ≠ ⊤ := by
    intro h
    have hle : (Ideal.span (insert (p : ℤ) (Set.range fun _ : Unit => (1 : ℤ) - ((1 : ℤ) : ℤ))) : Ideal ℤ)
        ≤ Ideal.span {(p : ℤ)} := by
      rw [Ideal.span_le]
      rintro x (rfl | ⟨_, rfl⟩)
      · exact Ideal.subset_span rfl
      · simp
    rw [h, top_le_iff, Ideal.span_singleton_eq_top, Int.isUnit_iff] at hle
    have := hp.out.one_lt
    omega
  exact prime_above_p (R := ℤ) (ι := Unit) p (fun _ => (1 : ℤ)) 1
    (fun x => ⟨fun _ => x, by simp⟩) _ rfl hne


end CycD

#print axioms CycD.lemma16
#print axioms CycD.lemma16b_cF2
#print axioms CycD.prime_above_p
#print axioms CycD.index_one_of_disc_eq
#print axioms CycD.lemma17_place
#print axioms CycD.lemma17_symm
#print axioms CycD.lemma17_bounds
#print axioms CycD.lemma17_integral
#print axioms CycD.p_dual_integral
#print axioms CycD.cF2_ratio_bounds
#print axioms CycD.theorem15
#print axioms CycD.theorem18
#print axioms CycD.numbers701
#print axioms CycD.lemma16_content_top
#print axioms CycD.lemma16_fails_without_minus_one
#print axioms CycD.theorem15_content
#print axioms CycD.theorem18_content
#print axioms CycD.lemma16b_content
#print axioms CycD.prime_above_p_content
#print axioms CycD.lemma17_content
#print axioms CycD.example701_mstar
#print axioms CycD.example701_chain
