import Mathlib
import CycF
import U12L25_Ldl
/-! Lemma 25 (four copies in `Q^{4nd}`).

A module lattice of conductor `c` and rank `d` has `Z`-rank `N = d φ(c)`. In a `Z`-basis it is given by a
rational positive definite Gram matrix `G` and an integer matrix `Z` (the action of `ζ`) with
`Zᵀ G Z = G` and `Φ_c(Z) = 0`.  For every rational `S` with `Sᵀ S = G ⊗ I₄` the lattice `S Z^{4N}`
with `M = S (Z ⊗ I₄) S⁻¹` is a module lattice of conductor `c` in `Q^{4N}` which is isometric to the
orthogonal sum of four copies of `(Λ, ζ)`; such `S` exists. -/
open Matrix Finset Polynomial
open scoped Kronecker
namespace U12L25

/-- Integer matrix `Z` reduced to `Q`. -/
abbrev toQ {ι : Type*} (Z : Matrix ι ι ℤ) : Matrix ι ι ℚ := Z.map (Int.cast : ℤ → ℚ)

lemma toQ_aeval {ι : Type*} [Fintype ι] [DecidableEq ι] (Z : Matrix ι ι ℤ) (p : Polynomial ℤ) :
    Polynomial.aeval (toQ Z) (p.map (Int.castRingHom ℚ)) = (aeval Z p).map (Int.cast : ℤ → ℚ) := by
  have := Polynomial.aeval_algHom_apply ((Int.castRingHom ℚ).mapMatrix.toIntAlgHom) Z p
  have h2 := Polynomial.aeval_map_algebraMap (R := ℤ) (A := ℚ) (toQ Z) p
  rw [algebraMap_int_eq] at h2
  rw [h2]
  exact this


lemma conj_pow {ι : Type*} [Fintype ι] [DecidableEq ι] (S K S' : Matrix ι ι ℚ) (h1 : S * S' = 1) (h2 : S' * S = 1) (n : ℕ) :
    (S * K * S') ^ n = S * K ^ n * S' := by
  induction n with
  | zero => simp [h1]
  | succ n ih =>
    rw [pow_succ, ih, pow_succ]
    calc S * K ^ n * S' * (S * K * S') = S * K ^ n * (S' * S) * K * S' := by simp only [Matrix.mul_assoc]
      _ = S * (K ^ n * K) * S' := by rw [h2, Matrix.mul_one]; simp only [Matrix.mul_assoc]

lemma kron_pow {N : ℕ} (Y : Matrix (Fin N) (Fin N) ℚ) (n : ℕ) :
    (Y ⊗ₖ (1 : Matrix (Fin 4) (Fin 4) ℚ)) ^ n = (Y ^ n) ⊗ₖ (1 : Matrix (Fin 4) (Fin 4) ℚ) := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ, ih, ← Matrix.mul_kronecker_mul, pow_succ, Matrix.mul_one]

lemma toQ_kron {N : ℕ} (Z : Matrix (Fin N) (Fin N) ℤ) :
    toQ (Z ⊗ₖ (1 : Matrix (Fin 4) (Fin 4) ℤ)) = (toQ Z) ⊗ₖ (1 : Matrix (Fin 4) (Fin 4) ℚ) := by
  ext ⟨i, k⟩ ⟨j, l⟩
  by_cases h : k = l <;> simp [kronecker_apply, Matrix.one_apply, h]

/-- `Z^c = 1` from `Φ_c(Z) = 0`. -/
lemma pow_c_eq_one {N c : ℕ} (hc : 0 < c) (Z : Matrix (Fin N) (Fin N) ℤ)
    (hZ : Polynomial.aeval Z (cyclotomic c ℤ) = 0) : Z ^ c = 1 := by
  obtain ⟨q, hq⟩ := cyclotomic.dvd_X_pow_sub_one c ℤ
  have := congrArg (Polynomial.aeval Z) hq
  simp only [map_mul, hZ, zero_mul, map_sub, map_pow, aeval_X, map_one] at this
  exact sub_eq_zero.mp this

/-- **Lemma 25 (four copies in `Q^{4nd}`).** Let `(Λ, ζ)` be a module lattice of conductor `c` and
rank `d` (so `N = d φ(c)`) with rational Gram matrix `G` of a `Z`-basis, `ζ` acting on that basis by the integer
matrix `Z`.  Then a rational matrix `S` with `Sᵀ S = G ⊗ I₄` exists, and for every such `S`: `S` is
invertible; `M = S (Z ⊗ I₄) S⁻¹` is rational, orthogonal, `Φ_c(M) = 0` and `M^c = 1`; `M` maps the lattice
`S Z^{4N}` into itself, acting on it by the integer matrix `Z ⊗ I₄`; and the columns `S e_{(i,k)}` form a
basis of `Q^{4N}` whose Gram matrix is `G` on each copy `k` and zero between different copies, with `M`
acting on the copy `k` as `ζ` acts on `Λ`. -/
theorem lemma25 (c d N : ℕ) (hc : 0 < c) (hN : N = d * Nat.totient c)
    (G : Matrix (Fin N) (Fin N) ℚ) (hG : RatPosDef G) (Z : Matrix (Fin N) (Fin N) ℤ)
    (hiso : (toQ Z)ᵀ * G * toQ Z = G) (hroot : Polynomial.aeval Z (cyclotomic c ℤ) = 0) :
    (∃ S : Matrix (Fin N × Fin 4) (Fin N × Fin 4) ℚ, Sᵀ * S = G ⊗ₖ (1 : Matrix (Fin 4) (Fin 4) ℚ)) ∧
    ∀ S : Matrix (Fin N × Fin 4) (Fin N × Fin 4) ℚ, Sᵀ * S = G ⊗ₖ (1 : Matrix (Fin 4) (Fin 4) ℚ) →
      IsUnit S.det ∧
      (S * (toQ Z ⊗ₖ (1 : Matrix (Fin 4) (Fin 4) ℚ)) * S⁻¹)ᵀ *
        (S * (toQ Z ⊗ₖ (1 : Matrix (Fin 4) (Fin 4) ℚ)) * S⁻¹) = 1 ∧
      Polynomial.aeval (S * (toQ Z ⊗ₖ (1 : Matrix (Fin 4) (Fin 4) ℚ)) * S⁻¹) (cyclotomic c ℚ) = 0 ∧
      (S * (toQ Z ⊗ₖ (1 : Matrix (Fin 4) (Fin 4) ℚ)) * S⁻¹) ^ c = 1 ∧
      (∀ x : Fin N × Fin 4 → ℤ,
        (S * (toQ Z ⊗ₖ (1 : Matrix (Fin 4) (Fin 4) ℚ)) * S⁻¹) *ᵥ (S *ᵥ (fun r => (x r : ℚ))) =
          S *ᵥ (fun r => ((((Z ⊗ₖ (1 : Matrix (Fin 4) (Fin 4) ℤ)) *ᵥ x) r : ℤ) : ℚ))) ∧
      (∀ i j k l, ∑ r, S r (i, k) * S r (j, l) = if k = l then G i j else 0) ∧
      (∀ i k r, (S * (toQ Z ⊗ₖ (1 : Matrix (Fin 4) (Fin 4) ℚ)) * S⁻¹ * S) r (i, k) =
        ∑ j, S r (j, k) * (toQ Z) j i) := by
  obtain ⟨U, dd, hU, hU1, hd, hGU⟩ := ldl_exists N G hG
  have hGu : IsUnit G.det := CycF.G_isUnit G U dd hU hU1 hd hGU
  have hp : Polynomial.aeval (toQ Z) (cyclotomic c ℚ) = 0 := by
    have := toQ_aeval Z (cyclotomic c ℤ)
    rw [map_cyclotomic] at this
    rw [this, hroot]; ext i j; simp
  refine ⟨CycF.exists_S G U dd hd hGU, fun S hS => ?_⟩
  obtain ⟨hu, horth, hint, hpoly⟩ := CycF.conj_properties G (toQ Z) hGu hiso S hS (cyclotomic c ℚ) hp
  have hZc : (toQ Z) ^ c = 1 := by
    have h3 : toQ (Z ^ c) = (toQ Z) ^ c := ((Int.castRingHom ℚ).mapMatrix).map_pow Z c
    rw [← h3, pow_c_eq_one hc Z hroot]; ext i j; by_cases h : i = j <;> simp [toQ, Matrix.one_apply, h]
  have h1 : S * S⁻¹ = 1 := Matrix.mul_nonsing_inv S hu
  have h2 : S⁻¹ * S = 1 := Matrix.nonsing_inv_mul S hu
  have hQK := toQ_kron Z
  generalize hK : toQ Z ⊗ₖ (1 : Matrix (Fin 4) (Fin 4) ℚ) = K at horth hpoly hint ⊢
  refine ⟨hu, horth, hpoly, ?_, ?_, ?_, ?_⟩
  · rw [conj_pow S K S⁻¹ h1 h2, ← hK, kron_pow, hZc]; simp [h1]
  · intro x
    have e1 : (S * K * S⁻¹) *ᵥ (S *ᵥ (fun r => (x r : ℚ))) = S *ᵥ (K *ᵥ (fun r => (x r : ℚ))) := by
      rw [mulVec_mulVec, mulVec_mulVec, Matrix.mul_assoc, h2, Matrix.mul_one]
    rw [e1]; congr 1
    ext r
    rw [← hK, ← hQK]; simp only [mulVec, dotProduct, toQ, Matrix.map_apply]
    push_cast; rfl
  · intro i j k l
    have := congrFun (congrFun hS (i, k)) (j, l)
    rw [Matrix.mul_apply] at this
    simp only [transpose_apply, kronecker_apply, Matrix.one_apply] at this
    rw [this]; split_ifs <;> simp
  · intro i k r
    have := congrFun (congrFun hint r) (i, k)
    rw [this]
    rw [← hK]; simp only [Matrix.mul_apply, kronecker_apply, Matrix.one_apply, Fintype.sum_prod_type]
    simp


/-- Gram matrix of `Z[ζ_3]` in the basis `1, ζ` (determinant `3/4`, not a square). -/
def G3 : Matrix (Fin 2) (Fin 2) ℚ := !![1, -1/2; -1/2, 1]
/-- Multiplication by `ζ_3` in the basis `1, ζ`. -/
def Z3 : Matrix (Fin 2) (Fin 2) ℤ := !![0, -1; 1, -1]

/-- Non-vacuity: all hypotheses of `lemma25` hold for `c = 3`, `d = 1`, `N = 2`. -/
theorem lemma25_hyps_satisfiable :
    RatPosDef G3 ∧ (toQ Z3)ᵀ * G3 * toQ Z3 = G3 ∧
      Polynomial.aeval Z3 (cyclotomic 3 ℤ) = 0 ∧ (2 : ℕ) = 1 * Nat.totient 3 ∧ G3.det = 3 / 4 := by
  refine ⟨⟨?_, ?_⟩, ?_, ?_, ?_, ?_⟩
  · ext i j; fin_cases i <;> fin_cases j <;> simp [G3]
  · intro x hx
    simp only [dotProduct, mulVec, Fin.sum_univ_two, G3]
    simp
    have : ¬ (x 0 = 0 ∧ x 1 = 0) := fun h => hx (by ext i; fin_cases i <;> simp [h.1, h.2])
    by_contra hneg
    push_neg at hneg
    apply this
    constructor <;> nlinarith [sq_nonneg (x 0 - x 1), sq_nonneg (x 0), sq_nonneg (x 1)]
  · ext i j; fin_cases i <;> fin_cases j <;>
      simp [G3, Z3, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num
  · have h3 : (3 : ℕ).Prime := by norm_num
    rw [Polynomial.cyclotomic_prime ℤ 3]
    simp only [map_sum, Finset.sum_range_succ, Finset.sum_range_zero, zero_add, map_pow, aeval_X]
    ext i j; fin_cases i <;> fin_cases j <;> simp [Z3, pow_succ, Matrix.mul_apply, Fin.sum_univ_two]
  · simp [Nat.totient_prime (by norm_num : (3 : ℕ).Prime)]
  · simp [G3, Matrix.det_fin_two]; norm_num

/-- Without the isometry hypothesis the conclusion fails: for `G = 1`, `S = 1`, `Z = Z3`
(a root of `Φ_3`, not an isometry of `G = 1`), the conjugate of `Z ⊗ I₄` by `S` is not orthogonal. -/
theorem lemma25_isometry_needed :
    Polynomial.aeval Z3 (cyclotomic 3 ℤ) = 0 ∧
    ¬ ((toQ Z3)ᵀ * (1 : Matrix (Fin 2) (Fin 2) ℚ) * toQ Z3 = 1) ∧
    ((1 : Matrix (Fin 2 × Fin 4) (Fin 2 × Fin 4) ℚ)ᵀ * 1 =
      (1 : Matrix (Fin 2) (Fin 2) ℚ) ⊗ₖ (1 : Matrix (Fin 4) (Fin 4) ℚ)) ∧
    ¬ ((1 * (toQ Z3 ⊗ₖ (1 : Matrix (Fin 4) (Fin 4) ℚ)) * (1 : Matrix (Fin 2 × Fin 4) (Fin 2 × Fin 4) ℚ)⁻¹)ᵀ *
        (1 * (toQ Z3 ⊗ₖ (1 : Matrix (Fin 4) (Fin 4) ℚ)) * (1 : Matrix (Fin 2 × Fin 4) (Fin 2 × Fin 4) ℚ)⁻¹) = 1) := by
  refine ⟨lemma25_hyps_satisfiable.2.2.1, ?_, ?_, ?_⟩
  · intro h
    have := congrFun (congrFun h 1) 1
    simp [Z3, Matrix.mul_apply, Fin.sum_univ_two] at this
  · simp
  · intro h
    have := congrFun (congrFun h ((1 : Fin 2), (0 : Fin 4))) ((1 : Fin 2), (0 : Fin 4))
    simp [Z3, Matrix.mul_apply, kronecker_apply, Matrix.one_apply, Fintype.sum_prod_type,
      Fin.sum_univ_two, Fin.sum_univ_four] at this

end U12L25
