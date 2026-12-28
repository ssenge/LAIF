import LatentRotation.Defs

/-! # Energy matrices, orthogonal matrices and signed permutations -/

open MeasureTheory ProbabilityTheory Matrix Finset

namespace LatentRotation

variable {Ω R K : Type*} [MeasurableSpace Ω] [Fintype R] [Fintype K]

/-- The quadratic form `u' G u`. -/
def quad (G : Matrix K K ℝ) (u : K → ℝ) : ℝ := ∑ k, ∑ l, u k * u l * G k l

/-- The root mean square criterion written with the matrices `G_r`. -/
noncomputable def crit (G : R → Matrix K K ℝ) (U : Matrix K K ℝ) : ℝ := ∑ r, ∑ i, √(quad (G r) fun k => U k i)

/-- What is used of a matrix `E[D_r' D_r]`. -/
structure IsGram (G : Matrix K K ℝ) : Prop where
  nonneg : ∀ u, 0 ≤ quad G u
  diag : ∀ k, 0 ≤ G k k
  symm : ∀ k l, G k l = G l k
  zero : ∀ k l, G k k = 0 → G k l = 0

variable {μ : Measure Ω} {D : Ω → Matrix R K ℝ}

theorem int_bilin (h : SqInt μ D) (r : R) (u v : K → ℝ) :
    ∫ z, (∑ k, D z r k * u k) * (∑ l, D z r l * v l) ∂μ = ∑ k, ∑ l, u k * v l * energy μ D r k l := by
  have i1 : ∀ k l, Integrable (fun z => u k * v l * (D z r k * D z r l)) μ :=
    fun k l => ((h r k).integrable_mul (h r l)).const_mul _
  have e : ∀ z, (∑ k, D z r k * u k) * (∑ l, D z r l * v l) = ∑ k, ∑ l, u k * v l * (D z r k * D z r l) := fun z => by
    rw [sum_mul_sum]
    exact sum_congr rfl fun k _ => sum_congr rfl fun l _ => by ring
  simp_rw [e]
  rw [integral_finsetSum _ fun k _ => integrable_finsetSum _ fun l _ => i1 k l]
  refine sum_congr rfl fun k _ => ?_
  rw [integral_finsetSum _ fun l _ => i1 k l]
  exact sum_congr rfl fun l _ => integral_const_mul _ _

theorem int_sq (h : SqInt μ D) (r : R) (u : K → ℝ) :
    ∫ z, (∑ k, D z r k * u k) ^ 2 ∂μ = quad (energy μ D r) u := by
  simp_rw [sq]
  exact int_bilin h r u u

theorem rms_eq_crit (h : SqInt μ D) (U : Matrix K K ℝ) : rms μ D U = crit (energy μ D) U :=
  sum_congr rfl fun r _ => sum_congr rfl fun i _ => congrArg Real.sqrt (int_sq h r fun k => U k i)

theorem ae_zero (h : SqInt μ D) {r : R} {k : K} (h0 : energy μ D r k k = 0) : ∀ᵐ z ∂μ, D z r k = 0 := by
  have h1 : ∫ z, D z r k * D z r k ∂μ = 0 := h0
  rw [integral_eq_zero_iff_of_nonneg (fun z => mul_self_nonneg _) ((h r k).integrable_mul (h r k))] at h1
  filter_upwards [h1] with z hz
  exact mul_self_eq_zero.1 hz

theorem energy_isGram (h : SqInt μ D) (r : R) : IsGram (energy μ D r) where
  nonneg u := by rw [← int_sq h]; exact integral_nonneg fun z => sq_nonneg _
  diag k := integral_nonneg fun z => mul_self_nonneg _
  symm k l := integral_congr_ae (ae_of_all _ fun z => mul_comm _ _)
  zero k l h0 := by
    have : ∫ z, D z r k * D z r l ∂μ = ∫ _, (0 : ℝ) ∂μ :=
      integral_congr_ae ((ae_zero h h0).mono fun z hz => by simp [hz])
    exact this.trans (by simp)

theorem not_active_iff (h : SqInt μ D) (r : R) (k : K) : ¬ Active μ D r k ↔ energy μ D r k k = 0 :=
  ⟨fun hn => le_antisymm (not_lt.1 hn) ((energy_isGram h r).diag k), fun h0 => by simp [Active, h0]⟩

/-! ## Dependence on the Jacobian almost everywhere -/

section Congr

variable {D' : Ω → Matrix R K ℝ} (hD : ∀ᵐ z ∂μ, D z = D' z)
include hD

theorem energy_congr : energy μ D = energy μ D' :=
  funext fun _ => Matrix.ext fun _ _ => integral_congr_ae (hD.mono fun z hz => by simp only [hz])

theorem rms_congr : rms μ D = rms μ D' :=
  funext fun _ => sum_congr rfl fun _ _ => sum_congr rfl fun _ _ =>
    congrArg Real.sqrt (integral_congr_ae (hD.mono fun z hz => by simp only [hz]))

theorem l1_congr : l1 μ D = l1 μ D' :=
  funext fun _ => integral_congr_ae (hD.mono fun z hz => by simp only [hz])

theorem sd_congr : sd μ D = sd μ D' :=
  funext fun _ => sum_congr rfl fun _ _ => sum_congr rfl fun _ _ =>
    congrArg Real.sqrt (variance_congr (hD.mono fun z hz => by simp only [hz]))

theorem sqInt_congr (h : SqInt μ D') : SqInt μ D := fun r k =>
  (h r k).ae_eq (hD.mono fun z hz => by simp only [hz])

theorem A1_congr (h : A1 μ D') : A1 μ D := by
  unfold A1 Active at *
  rwa [energy_congr hD]

theorem A2_congr (h : A2 μ D') : A2 μ D := by
  intro r c h1 h2
  refine h r c (by unfold Active at *; rwa [energy_congr hD] at h1) ?_
  filter_upwards [h2, hD] with z h3 h4
  rwa [← h4]

end Congr

/-- (A2) says that `G_r` is positive definite on the span of the active latents. -/
theorem A2_iff (h : SqInt μ D) : A2 μ D ↔
    ∀ r (c : K → ℝ), (∀ k, ¬ Active μ D r k → c k = 0) → c ≠ 0 → 0 < quad (energy μ D r) c := by
  have key : ∀ r (c : K → ℝ), quad (energy μ D r) c = 0 ↔ ∀ᵐ z ∂μ, ∑ k, D z r k * c k = 0 := by
    intro r c
    have hm : MemLp (fun z => ∑ k, D z r k * c k) 2 μ :=
      memLp_finsetSum _ fun k _ => by simpa only [mul_comm] using (h r k).const_mul (c k)
    rw [← int_sq h, integral_eq_zero_iff_of_nonneg (fun z => sq_nonneg _) hm.integrable_sq]
    refine ⟨fun h1 => h1.mono fun z hz => ?_, fun h1 => h1.mono fun z hz => ?_⟩
    · exact pow_eq_zero_iff two_ne_zero |>.1 hz
    · simp [hz]
  constructor
  · intro h2 r c hc hne
    refine lt_of_le_of_ne ((energy_isGram h r).nonneg c) fun h0 => hne (h2 r c hc ((key r c).1 h0.symm))
  · intro h2 r c hc h0
    by_contra hne
    exact (h2 r c hc hne).ne' ((key r c).2 h0)

/-! ## Orthogonal matrices -/

variable [DecidableEq K] {U : Matrix K K ℝ}

theorem col_mul (hU : U ∈ orthogonalGroup K ℝ) (i j : K) : ∑ k, U k i * U k j = if i = j then 1 else 0 := by
  have h := congrFun (congrFun ((mem_orthogonalGroup_iff' _ _).1 hU) i) j
  simpa only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply] using h

theorem row_mul (hU : U ∈ orthogonalGroup K ℝ) (k l : K) : ∑ i, U k i * U l i = if k = l then 1 else 0 := by
  have h := congrFun (congrFun ((mem_orthogonalGroup_iff _ _).1 hU) k) l
  simpa only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply] using h

theorem col_sq (hU : U ∈ orthogonalGroup K ℝ) (i : K) : ∑ k, U k i ^ 2 = 1 := by
  simpa [sq] using col_mul hU i i

theorem row_sq (hU : U ∈ orthogonalGroup K ℝ) (k : K) : ∑ i, U k i ^ 2 = 1 := by
  simpa [sq] using row_mul hU k k

theorem mem_orth_of (h : ∀ i j, ∑ k, U k i * U k j = if i = j then 1 else 0) : U ∈ orthogonalGroup K ℝ := by
  rw [mem_orthogonalGroup_iff']
  ext i j
  simpa only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply] using h i j

/-- Every orthogonal matrix has a permutation with nonzero entries. -/
theorem exists_perm (hU : U ∈ orthogonalGroup K ℝ) : ∃ σ : Equiv.Perm K, ∀ i, U (σ i) i ≠ 0 := by
  by_contra h
  push Not at h
  have h0 : U.det = 0 := by
    rw [det_apply]
    refine sum_eq_zero fun σ _ => ?_
    obtain ⟨i, hi⟩ := h σ
    rw [prod_eq_zero (f := fun i => U (σ i) i) (mem_univ i) hi, smul_zero]
  have h1 := congrArg Matrix.det ((mem_orthogonalGroup_iff _ _).1 hU)
  rw [det_mul, h0, zero_mul, det_one] at h1
  exact zero_ne_one h1

theorem signed_of (hU : U ∈ orthogonalGroup K ℝ) (σ : Equiv.Perm K) (h : ∀ k i, k ≠ σ i → U k i = 0) :
    IsSignedPerm U := by
  refine ⟨σ, fun i => U (σ i) i, fun i => ?_, fun k i => ?_⟩
  · have h1 := col_sq hU i
    rw [sum_eq_single (σ i) (fun k _ hk => by rw [h k i hk]; simp) (by simp)] at h1
    exact sq_eq_one_iff_of_ne_zero' h1
  · split_ifs with hk
    · rw [hk]
    · exact h k i hk
where
  sq_eq_one_iff_of_ne_zero' {x : ℝ} (h : x ^ 2 = 1) : x = 1 ∨ x = -1 := by
    have : (x - 1) * (x + 1) = 0 := by linear_combination h
    rcases mul_eq_zero.1 this with h | h
    · left; linarith
    · right; linarith

theorem IsSignedPerm.orth (h : IsSignedPerm U) : U ∈ orthogonalGroup K ℝ := by
  obtain ⟨σ, s, hs, hU⟩ := h
  refine mem_orth_of fun i j => ?_
  simp_rw [hU]
  rw [sum_eq_single (σ i) (fun k _ hk => by rw [if_neg hk, zero_mul]) (by simp), if_pos rfl]
  by_cases hij : i = j
  · subst hij
    rw [if_pos rfl, if_pos rfl]
    rcases hs i with h | h <;> rw [h] <;> norm_num
  · rw [if_neg hij, if_neg fun h => hij (σ.injective h), mul_zero]

theorem one_signed : IsSignedPerm (1 : Matrix K K ℝ) :=
  ⟨1, fun _ => 1, fun _ => Or.inl rfl, fun _ _ => by rw [Matrix.one_apply]; rfl⟩

theorem one_orth : (1 : Matrix K K ℝ) ∈ orthogonalGroup K ℝ := one_signed.orth

/-- The root mean square criterion has the same value at all signed permutations. -/
theorem crit_signed (G : R → Matrix K K ℝ) (h : IsSignedPerm U) : crit G U = ∑ r, ∑ i, √(G r i i) := by
  obtain ⟨σ, s, hs, hU⟩ := h
  refine sum_congr rfl fun r _ => ?_
  rw [← Equiv.sum_comp σ fun i => √(G r i i)]
  refine sum_congr rfl fun i _ => congrArg Real.sqrt ?_
  unfold quad
  simp_rw [hU]
  rw [sum_eq_single (σ i) (fun k _ hk => sum_eq_zero fun l _ => by rw [if_neg hk]; ring) (by simp),
    sum_eq_single (σ i) (fun l _ hl => by rw [if_neg hl]; ring) (by simp), if_pos rfl]
  rcases hs i with h | h <;> rw [h] <;> ring

end LatentRotation
