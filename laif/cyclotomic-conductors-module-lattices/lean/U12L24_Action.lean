import Mathlib
import U12L24_Spec
import U12L24_Norm

open Polynomial Matrix
open scoped Matrix.Norms.L2Operator

namespace U12L24

/-- The setting of the lemma: a conductor `c ≥ 3`, a rank `d ≥ 1`, and a rational orthogonal matrix
`ζ` of size `D = φ(c) d` with `Φ_c(ζ) = 0`. -/
structure Setting (c d D : ℕ) where
  hD : D = Nat.totient c * d
  hc : 3 ≤ c
  hd : 1 ≤ d
  Z : Matrix (Fin D) (Fin D) ℚ
  orth : Zᵀ * Z = 1
  root : aeval Z (cyclotomic c ℤ) = 0

variable {c d D : ℕ}

/-- Elements `y` of `R = ℤ[ζ_c]` are represented by integer polynomials `p` (`y = p(ζ_c)`). The
matrix `M(y)` of `y` on `ℚ^{nd}`. -/
noncomputable def Setting.M (S : Setting c d D) (p : ℤ[X]) :
    Matrix (Fin D) (Fin D) ℚ := aeval S.Z p

/-- The same matrix with real entries. -/
noncomputable def Setting.Mr (S : Setting c d D) (p : ℤ[X]) :
    Matrix (Fin D) (Fin D) ℝ :=
  (S.M p).map (fun x : ℚ => (x : ℝ))

/-- Complex conjugation on `R`: `ζ_c ↦ ζ_c^{-1} = ζ_c^{c-1}`. -/
noncomputable def conj (c : ℕ) (p : ℤ[X]) : ℤ[X] := p.comp (X ^ (c - 1))

/-- The squared canonical norm `(1/n) Σ_σ |σ(y)|²` of `y ∈ R`. -/
noncomputable def cnormSq (c : ℕ) (p : ℤ[X]) : ℝ :=
  (1 / (Nat.totient c : ℝ)) * ∑ ξ ∈ primitiveRoots c ℂ, ‖aeval ξ p‖ ^ 2

/-- The canonical norm of `y ∈ R`. -/
noncomputable def cnorm (c : ℕ) (p : ℤ[X]) : ℝ := Real.sqrt (cnormSq c p)

/-- The norm of `z ∈ R^m`. -/
noncomputable def znorm (c : ℕ) {m : ℕ} (z : Fin m → ℤ[X]) : ℝ :=
  Real.sqrt (∑ i, cnormSq c (z i))

section
variable (S : Setting c d D)

theorem Setting.zpow : S.Z ^ c = 1 := by
  have h := cyclotomic.dvd_X_pow_sub_one c ℤ
  obtain ⟨q, hq⟩ := h
  have := congrArg (fun p => aeval S.Z p) hq
  simp only [map_mul, S.root, zero_mul, map_sub, map_pow, aeval_X, map_one] at this
  exact sub_eq_zero.mp this

theorem Setting.Zt_eq : S.Zᵀ = S.Z ^ (c - 1) := by
  have h1 : S.Z * S.Z ^ (c - 1) = 1 := by
    rw [← pow_succ', Nat.sub_add_cancel (by have := S.hc; omega)]; exact S.zpow
  calc S.Zᵀ = S.Zᵀ * (S.Z * S.Z ^ (c - 1)) := by rw [h1, mul_one]
    _ = S.Z ^ (c - 1) := by rw [← mul_assoc, S.orth, one_mul]

theorem transpose_aeval (A : Matrix (Fin d) (Fin d) ℚ) (p : ℤ[X]) :
    (aeval A p)ᵀ = aeval Aᵀ p := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simp [hp, hq, Matrix.transpose_add]
  | monomial n a =>
    simp [aeval_monomial, Matrix.transpose_pow]
    exact (Int.cast_commute _ _).symm

theorem Setting.M_conj (p : ℤ[X]) : S.M (conj c p) = (S.M p)ᵀ := by
  unfold Setting.M conj
  rw [transpose_aeval, S.Zt_eq, aeval_comp]
  simp


/-- The matrix `ζ` with complex entries. -/
noncomputable def Setting.Zc : Matrix (Fin D) (Fin D) ℂ :=
  S.Z.map (fun x : ℚ => (x : ℂ))

theorem map_aeval {n : ℕ} (f : ℚ →+* ℂ) (A : Matrix (Fin n) (Fin n) ℚ) (p : ℤ[X]) :
    (aeval A p).map f = aeval (A.map f) p := by
  have := Polynomial.aeval_algHom_apply (f.mapMatrix (m := Fin n)).toIntAlgHom A p
  exact this.symm

theorem Setting.Mc_eq (p : ℤ[X]) :
    (S.M p).map (fun x : ℚ => (x : ℂ)) = aeval S.Zc p := by
  exact map_aeval (algebraMap ℚ ℂ) S.Z p

theorem Setting.star_Zc : star S.Zc * S.Zc = 1 := by
  have h : star S.Zc = S.Zᵀ.map (Rat.castHom ℂ) := by
    ext i j; simp [Setting.Zc, Matrix.star_apply]
  have h2 : S.Zc = S.Z.map (Rat.castHom ℂ) := rfl
  rw [h, h2, ← Matrix.map_mul, S.orth]
  ext i j; simp [Matrix.one_apply]; split_ifs <;> simp

theorem Setting.root_c : aeval S.Zc (cyclotomic c ℂ) = 0 := by
  have h0 : (S.M (cyclotomic c ℤ)).map (fun x : ℚ => (x : ℂ)) = 0 := by
    unfold Setting.M; rw [S.root]; simp
  rw [S.Mc_eq] at h0
  rw [← map_cyclotomic c (Int.castRingHom ℂ)]
  have := aeval_map_algebraMap (R := ℤ) ℂ S.Zc (cyclotomic c ℤ)
  simpa using this.trans h0

include S in
theorem Setting.neZero_c : NeZero c := ⟨by have := S.hc; omega⟩

include S in
theorem Setting.neZero_D : NeZero D :=
  ⟨by rw [S.hD]; exact Nat.mul_ne_zero (Nat.totient_pos.mpr (by have := S.hc; omega)).ne' (by have := S.hd; omega)⟩

theorem Setting.primitive_mem_spectrum {ξ : ℂ} (hξ : ξ ∈ primitiveRoots c ℂ) :
    ξ ∈ spectrum ℂ S.Zc := by
  have := S.neZero_c
  have := S.neZero_D
  have hpos : 0 < c := Nat.pos_of_ne_zero (NeZero.ne c)
  obtain ⟨ξ0, h0⟩ := spectrum.nonempty S.Zc
  have hprim0 : IsPrimitiveRoot ξ0 c :=
    (mem_primitiveRoots hpos).mp (spectrum_sub_primitiveRoots _ S.root_c h0)
  have hcm : S.Zc.charpoly = S.Z.charpoly.map (algebraMap ℚ ℂ) := by
    have h := Matrix.charpoly_map S.Z (algebraMap ℚ ℂ)
    have e : S.Zc = S.Z.map (algebraMap ℚ ℂ) := by ext i j; simp [Setting.Zc]
    rw [e]; exact h
  have hroot0 : IsRoot (S.Z.charpoly.map (algebraMap ℚ ℂ)) ξ0 := by
    have := (Matrix.mem_spectrum_iff_isRoot_charpoly).mp h0
    rwa [hcm] at this
  have hmin : cyclotomic c ℚ = minpoly ℚ ξ0 := cyclotomic_eq_minpoly_rat hprim0 hpos
  have hdvd : cyclotomic c ℚ ∣ S.Z.charpoly := by
    rw [hmin]
    apply minpoly.dvd ℚ ξ0
    rw [aeval_def, eval₂_eq_eval_map]; exact hroot0
  obtain ⟨q, hq⟩ := hdvd
  have hξ' : IsPrimitiveRoot ξ c := (mem_primitiveRoots hpos).mp hξ
  have hcyc : IsRoot ((cyclotomic c ℚ).map (algebraMap ℚ ℂ)) ξ := by
    rw [map_cyclotomic]; exact (isRoot_cyclotomic_iff (n := c) (R := ℂ)).mpr hξ'
  rw [Matrix.mem_spectrum_iff_isRoot_charpoly, hcm, hq, Polynomial.map_mul]
  show eval ξ _ = 0
  rw [eval_mul, hcyc.eq_zero, zero_mul]

theorem Setting.Mr_conj (p : ℤ[X]) : S.Mr (conj c p) = (S.Mr p)ᵀ := by
  unfold Setting.Mr
  rw [S.M_conj, Matrix.transpose_map]

theorem Setting.Mr_norm_eq (p : ℤ[X]) :
    ‖S.Mr p‖ = ‖aeval S.Zc (p.map (algebraMap ℤ ℂ))‖ := by
  rw [aeval_map_algebraMap, ← S.Mc_eq, ← norm_map_ofReal]
  congr 1

theorem aeval_eq_eval_map (ξ : ℂ) (p : ℤ[X]) : aeval ξ p = eval ξ (p.map (algebraMap ℤ ℂ)) := by
  rw [aeval_def, eval₂_eq_eval_map]

theorem Setting.exists_norm_eq (p : ℤ[X]) :
    ∃ ξ ∈ primitiveRoots c ℂ, ‖S.Mr p‖ = ‖aeval ξ p‖ := by
  have := S.neZero_c
  have := S.neZero_D
  obtain ⟨ξ, hξ, h⟩ := exists_spectrum_norm_eq S.Zc S.star_Zc (p.map (algebraMap ℤ ℂ))
  exact ⟨ξ, spectrum_sub_primitiveRoots _ S.root_c hξ, by rw [S.Mr_norm_eq, h, aeval_eq_eval_map]⟩

theorem Setting.sigma_le_norm (p : ℤ[X]) {ξ : ℂ} (hξ : ξ ∈ primitiveRoots c ℂ) :
    ‖aeval ξ p‖ ≤ ‖S.Mr p‖ := by
  have := S.neZero_c
  have := S.neZero_D
  rw [S.Mr_norm_eq, aeval_eq_eval_map]
  exact norm_eval_le_opnorm S.Zc _ (S.primitive_mem_spectrum hξ)

theorem Setting.norm_le_of_sigma (p : ℤ[X]) {B : ℝ} (h : ∀ ξ ∈ primitiveRoots c ℂ, ‖aeval ξ p‖ ≤ B) :
    ‖S.Mr p‖ ≤ B := by
  obtain ⟨ξ, hξ, e⟩ := S.exists_norm_eq p
  rw [e]; exact h ξ hξ

theorem sigma_le_sqrt (hc : 0 < c) (p : ℤ[X]) {ξ : ℂ} (hξ : ξ ∈ primitiveRoots c ℂ) :
    ‖aeval ξ p‖ ≤ Real.sqrt (Nat.totient c) * cnorm c p := by
  have hn : (0 : ℝ) < Nat.totient c := by exact_mod_cast Nat.totient_pos.mpr hc
  have h1 : ‖aeval ξ p‖ ^ 2 ≤ ∑ ξ ∈ primitiveRoots c ℂ, ‖aeval ξ p‖ ^ 2 :=
    Finset.single_le_sum (f := fun ξ => ‖aeval ξ p‖ ^ 2) (fun _ _ => by positivity) hξ
  have h2 : ∑ ξ ∈ primitiveRoots c ℂ, ‖aeval ξ p‖ ^ 2 = (Nat.totient c : ℝ) * cnormSq c p := by
    unfold cnormSq; field_simp
  rw [cnorm, ← Real.sqrt_mul hn.le]
  calc ‖aeval ξ p‖ = Real.sqrt (‖aeval ξ p‖ ^ 2) := (Real.sqrt_sq (norm_nonneg _)).symm
    _ ≤ _ := Real.sqrt_le_sqrt (by rw [← h2]; exact h1)

/-- `y ↦ M(y)` as a ring homomorphism. -/
noncomputable def Setting.Mhom : ℤ[X] →+*
    Matrix (Fin D) (Fin D) ℝ :=
  (Rat.castHom ℝ).mapMatrix.comp (aeval S.Z : ℤ[X] →ₐ[ℤ] _).toRingHom

theorem Setting.Mr_eq_Mhom (p : ℤ[X]) : S.Mr p = S.Mhom p := rfl

theorem aeval_conj (hc : 0 < c) (p : ℤ[X]) {ξ : ℂ} (hξ : ξ ∈ primitiveRoots c ℂ) :
    aeval ξ (conj c p) = star (aeval ξ p) := by
  have hξ' : IsPrimitiveRoot ξ c := (mem_primitiveRoots hc).mp hξ
  have h1 : ξ ^ (c - 1) = star ξ := by
    have hn : ‖ξ‖ = 1 := hξ'.norm'_eq_one hc.ne'
    have h2 : ξ * ξ ^ (c - 1) = 1 := by
      rw [← pow_succ', Nat.sub_add_cancel hc]; exact hξ'.pow_eq_one
    have h3 : ξ * star ξ = 1 := by
      have := Complex.mul_conj ξ
      rw [Complex.normSq_eq_norm_sq, hn] at this
      simpa using this
    exact mul_left_cancel₀ (hξ'.ne_zero hc.ne') (h2.trans h3.symm)
  unfold conj
  rw [aeval_comp]
  simp only [aeval_X_pow, aeval_X]
  rw [h1]
  have := Polynomial.aeval_algHom_apply ((starRingEnd ℂ).toIntAlgHom) ξ p
  simpa using this

/-- `Σ_z = Σ_i M(z_i) M(z_i)^T`. -/
noncomputable def Setting.Sig {m : ℕ} (z : Fin m → ℤ[X]) :
    Matrix (Fin D) (Fin D) ℝ :=
  ∑ i, S.Mr (z i) * (S.Mr (z i))ᵀ

theorem Setting.Sig_eq {m : ℕ} (z : Fin m → ℤ[X]) :
    S.Sig z = S.Mr (∑ i, z i * conj c (z i)) := by
  unfold Setting.Sig
  rw [Setting.Mr_eq_Mhom, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_mul, ← Setting.Mr_eq_Mhom, ← Setting.Mr_eq_Mhom, S.Mr_conj]

theorem Setting.Sig_symm {m : ℕ} (z : Fin m → ℤ[X]) : (S.Sig z)ᵀ = S.Sig z := by
  unfold Setting.Sig
  rw [Matrix.transpose_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Matrix.transpose_mul, Matrix.transpose_transpose]

theorem Setting.Sig_posSemidef {m : ℕ} (z : Fin m → ℤ[X]) : (S.Sig z).PosSemidef := by
  unfold Setting.Sig
  induction (Finset.univ : Finset (Fin m)) using Finset.induction_on with
  | empty => simpa using Matrix.PosSemidef.zero
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    refine Matrix.PosSemidef.add ?_ ih
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.posSemidef_self_mul_conjTranspose (S.Mr (z a))

theorem Setting.Sig_norm_le {m : ℕ} (z : Fin m → ℤ[X]) :
    ‖S.Sig z‖ ≤ (Nat.totient c : ℝ) * znorm c z ^ 2 := by
  have hc : 0 < c := by have := S.hc; omega
  rw [S.Sig_eq]
  refine S.norm_le_of_sigma _ fun ξ hξ => ?_
  have e : aeval ξ (∑ i, z i * conj c (z i)) = ((∑ i, ‖aeval ξ (z i)‖ ^ 2 : ℝ) : ℂ) := by
    rw [map_sum]; push_cast
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_mul, aeval_conj hc _ hξ]
    exact Complex.mul_conj' _
  rw [e, Complex.norm_real, Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ => by positivity)]
  have hn : (0 : ℝ) < Nat.totient c := by exact_mod_cast Nat.totient_pos.mpr hc
  have hz : znorm c z ^ 2 = ∑ i, cnormSq c (z i) := by
    unfold znorm
    rw [Real.sq_sqrt (Finset.sum_nonneg fun i _ => by unfold cnormSq; positivity)]
  rw [hz, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  have h1 : ‖aeval ξ (z i)‖ ^ 2 ≤ ∑ ξ ∈ primitiveRoots c ℂ, ‖aeval ξ (z i)‖ ^ 2 :=
    Finset.single_le_sum (f := fun ξ => ‖aeval ξ (z i)‖ ^ 2) (fun _ _ => by positivity) hξ
  have h2 : ∑ ξ ∈ primitiveRoots c ℂ, ‖aeval ξ (z i)‖ ^ 2 = (Nat.totient c : ℝ) * cnormSq c (z i) := by
    unfold cnormSq; field_simp
  rwa [← h2]

/-- Frobenius norm of a real matrix with `nd` rows and `m` columns. -/
noncomputable def fnorm {n m : ℕ} (X : Matrix (Fin n) (Fin m) ℝ) : ℝ :=
  Real.sqrt (∑ k, ∑ i, X k i ^ 2)

/-- `X z = Σ_i M(z_i) (X e_i)` for `X ∈ R^{nd} ⊗ R^m` (a real `nd × m` matrix) and `z ∈ R^m`. -/
noncomputable def Setting.act {m : ℕ}
    (X : Matrix (Fin D) (Fin m) ℝ) (z : Fin m → ℤ[X]) :
    Fin D → ℝ :=
  ∑ i, S.Mr (z i) *ᵥ (fun k => X k i)

theorem vnorm_sum_le {n : ℕ} {ι : Type*} (s : Finset ι) (f : ι → Fin n → ℝ) :
    vnorm (∑ i ∈ s, f i) ≤ ∑ i ∈ s, vnorm (f i) := by
  unfold vnorm
  rw [map_sum]
  exact norm_sum_le _ _

theorem Setting.opnorm_le_sqrt (p : ℤ[X]) :
    ‖S.Mr p‖ ≤ Real.sqrt (Nat.totient c) * cnorm c p := by
  have hc : 0 < c := by have := S.hc; omega
  exact S.norm_le_of_sigma p fun ξ hξ => sigma_le_sqrt hc p hξ

theorem Setting.act_norm_le {m : ℕ} (X : Matrix (Fin D) (Fin m) ℝ) (z : Fin m → ℤ[X]) :
    vnorm (S.act X z) ≤ Real.sqrt (Nat.totient c) * znorm c z * fnorm X := by
  have hn := Real.sqrt_nonneg (Nat.totient c : ℝ)
  unfold Setting.act
  refine (vnorm_sum_le _ _).trans ?_
  have h1 : ∀ i, vnorm (S.Mr (z i) *ᵥ (fun k => X k i)) ≤
      Real.sqrt (Nat.totient c) * (cnorm c (z i) * vnorm (fun k => X k i)) := fun i =>
    (mulVec_vnorm_le _ _).trans (by
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (S.opnorm_le_sqrt _) (vnorm_nonneg _))
  refine (Finset.sum_le_sum fun i _ => h1 i).trans ?_
  rw [← Finset.mul_sum, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ hn
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin m))
    (fun i => cnorm c (z i)) (fun i => vnorm (fun k => X k i))
  have ha : ∑ i, cnorm c (z i) ^ 2 = znorm c z ^ 2 := by
    unfold znorm cnorm
    rw [Real.sq_sqrt (Finset.sum_nonneg fun i _ => by unfold cnormSq; positivity)]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Real.sq_sqrt (by unfold cnormSq; positivity)]
  have hb : ∑ i, vnorm (fun k => X k i) ^ 2 = fnorm X ^ 2 := by
    unfold fnorm
    rw [Real.sq_sqrt (Finset.sum_nonneg fun k _ => Finset.sum_nonneg fun i _ => by positivity),
      Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [vnorm_sq]; simp
  rw [ha, hb] at hcs
  refine le_of_pow_le_pow_left₀ two_ne_zero
    (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)) ?_
  rw [mul_pow]
  exact hcs

end

end U12L24
