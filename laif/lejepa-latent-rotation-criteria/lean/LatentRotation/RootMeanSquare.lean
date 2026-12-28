import LatentRotation.Energy

/-! # Theorem 2: the root mean square criterion for diagonal energy matrices -/

open MeasureTheory ProbabilityTheory Matrix Finset

namespace LatentRotation

variable {Ω R K : Type*} [MeasurableSpace Ω] [Fintype R] [Fintype K]

/-- The criterion for diagonal matrices `G_r = diag (a_rk²)`. -/
noncomputable def F0 (a : R → K → ℝ) (U : Matrix K K ℝ) : ℝ := ∑ r, ∑ i, √(∑ k, U k i ^ 2 * a r k ^ 2)

theorem sq_dev (u a : K → ℝ) (hu : ∑ k, u k ^ 2 = 1) (m : ℝ) :
    ∑ k, u k ^ 2 * (a k - m) ^ 2 = ∑ k, u k ^ 2 * a k ^ 2 - 2 * m * ∑ k, u k ^ 2 * a k + m ^ 2 := by
  have h : ∀ k, u k ^ 2 * (a k - m) ^ 2 = u k ^ 2 * a k ^ 2 - 2 * m * (u k ^ 2 * a k) + m ^ 2 * u k ^ 2 :=
    fun k => by ring
  simp_rw [h, sum_add_distrib, sum_sub_distrib, ← mul_sum, hu]
  ring

theorem jens_le (u a : K → ℝ) (hu : ∑ k, u k ^ 2 = 1) :
    ∑ k, u k ^ 2 * a k ≤ √(∑ k, u k ^ 2 * a k ^ 2) := by
  have h := sq_dev u a hu (∑ k, u k ^ 2 * a k)
  have h2 : 0 ≤ ∑ k, u k ^ 2 * (a k - ∑ k, u k ^ 2 * a k) ^ 2 :=
    sum_nonneg fun k _ => mul_nonneg (sq_nonneg _) (sq_nonneg _)
  exact Real.le_sqrt_of_sq_le (by nlinarith)

theorem jens_eq_iff (u a : K → ℝ) (ha : ∀ k, 0 ≤ a k) (hu : ∑ k, u k ^ 2 = 1) :
    √(∑ k, u k ^ 2 * a k ^ 2) = ∑ k, u k ^ 2 * a k ↔ ∀ k l, u k ≠ 0 → u l ≠ 0 → a k = a l := by
  have hm : 0 ≤ ∑ k, u k ^ 2 * a k := sum_nonneg fun k _ => mul_nonneg (sq_nonneg _) (ha k)
  have h := sq_dev u a hu (∑ k, u k ^ 2 * a k)
  have hS : 0 ≤ ∑ k, u k ^ 2 * a k ^ 2 := sum_nonneg fun k _ => by positivity
  constructor
  · intro he
    have h1 := Real.sq_sqrt hS
    rw [he] at h1
    have h2 : ∑ k, u k ^ 2 * (a k - ∑ k, u k ^ 2 * a k) ^ 2 = 0 := by rw [h]; linarith
    rw [sum_eq_zero_iff_of_nonneg fun k _ => mul_nonneg (sq_nonneg _) (sq_nonneg _)] at h2
    have h3 : ∀ k, u k ≠ 0 → a k = ∑ k, u k ^ 2 * a k := fun k hk => by
      have h4 := (mul_eq_zero.1 (h2 k (mem_univ k))).resolve_left (pow_ne_zero 2 hk)
      linarith [pow_eq_zero_iff two_ne_zero |>.1 h4]
    exact fun k l hk hl => (h3 k hk).trans (h3 l hl).symm
  · intro he
    have h3 : ∀ k, u k ≠ 0 → a k = ∑ k, u k ^ 2 * a k := fun k hk => by
      have : ∀ l, u l ^ 2 * a l = u l ^ 2 * a k := fun l => by
        by_cases hl : u l = 0
        · simp [hl]
        · rw [he k l hk hl]
      simp_rw [this, ← sum_mul, hu, one_mul]
    have h2 : ∑ k, u k ^ 2 * (a k - ∑ k, u k ^ 2 * a k) ^ 2 = 0 := sum_eq_zero fun k _ => by
      by_cases hk : u k = 0
      · simp [hk]
      · rw [← h3 k hk]; ring
    have h4 : ∑ k, u k ^ 2 * a k ^ 2 = (∑ k, u k ^ 2 * a k) ^ 2 := by linarith
    rw [h4, Real.sqrt_sq hm]

variable [DecidableEq K] {U : Matrix K K ℝ}

theorem F0_sub (hU : U ∈ orthogonalGroup K ℝ) (a : R → K → ℝ) :
    F0 a U - ∑ r, ∑ i, a r i = ∑ r, ∑ i, (√(∑ k, U k i ^ 2 * a r k ^ 2) - ∑ k, U k i ^ 2 * a r k) := by
  simp_rw [F0, sum_sub_distrib]
  congr 1
  refine sum_congr rfl fun r _ => ?_
  rw [sum_comm]
  exact sum_congr rfl fun k _ => by rw [← sum_mul, row_sq hU, one_mul]

theorem F0_ge (hU : U ∈ orthogonalGroup K ℝ) (a : R → K → ℝ) : ∑ r, ∑ i, a r i ≤ F0 a U := by
  have h := F0_sub hU a
  have h2 : 0 ≤ ∑ r, ∑ i, (√(∑ k, U k i ^ 2 * a r k ^ 2) - ∑ k, U k i ^ 2 * a r k) :=
    sum_nonneg fun r _ => sum_nonneg fun i _ => sub_nonneg.2 (jens_le _ _ (col_sq hU i))
  linarith

theorem F0_eq_iff (hU : U ∈ orthogonalGroup K ℝ) (a : R → K → ℝ) (ha : ∀ r k, 0 ≤ a r k) :
    F0 a U = ∑ r, ∑ i, a r i ↔ ∀ i k l, U k i ≠ 0 → U l i ≠ 0 → ∀ r, a r k = a r l := by
  have hn : ∀ r i, 0 ≤ √(∑ k, U k i ^ 2 * a r k ^ 2) - ∑ k, U k i ^ 2 * a r k :=
    fun r i => sub_nonneg.2 (jens_le _ _ (col_sq hU i))
  rw [← sub_eq_zero, F0_sub hU, sum_eq_zero_iff_of_nonneg fun r _ => sum_nonneg fun i _ => hn r i]
  have h1 : (∀ r ∈ univ, ∑ i, (√(∑ k, U k i ^ 2 * a r k ^ 2) - ∑ k, U k i ^ 2 * a r k) = 0) ↔
      ∀ r i, √(∑ k, U k i ^ 2 * a r k ^ 2) = ∑ k, U k i ^ 2 * a r k := by
    refine ⟨fun h r i => ?_, fun h r _ => sum_eq_zero fun i _ => sub_eq_zero.2 (h r i)⟩
    exact sub_eq_zero.1 ((sum_eq_zero_iff_of_nonneg fun i _ => hn r i).1 (h r (mem_univ r)) i (mem_univ i))
  rw [h1]
  constructor
  · exact fun h i k l hk hl r => (jens_eq_iff (fun k => U k i) (a r) (ha r) (col_sq hU i)).1 (h r i) k l hk hl
  · exact fun h r i => (jens_eq_iff (fun k => U k i) (a r) (ha r) (col_sq hU i)).2 fun k l hk hl => h i k l hk hl r

theorem quad_diag {G : Matrix K K ℝ} (hG : ∀ k l, k ≠ l → G k l = 0) (u : K → ℝ) :
    quad G u = ∑ k, u k ^ 2 * G k k :=
  sum_congr rfl fun k _ => by
    rw [sum_eq_single k (fun l _ hl => by rw [hG k l hl.symm, mul_zero]) (by simp)]; ring

section

variable {G : R → Matrix K K ℝ} (hG : ∀ r, IsGram (G r)) (hd : ∀ r k l, k ≠ l → G r k l = 0)
include hG hd

theorem crit_eq_F0 (U : Matrix K K ℝ) : crit G U = F0 (fun r k => √(G r k k)) U :=
  sum_congr rfl fun r _ => sum_congr rfl fun i _ => congrArg Real.sqrt <| by
    rw [quad_diag (hd r)]
    exact sum_congr rfl fun k _ => by rw [Real.sq_sqrt ((hG r).diag k)]

theorem crit_minimizer_iff (hU : U ∈ orthogonalGroup K ℝ) :
    IsMinimizer (crit G) U ↔ ∀ i k l, U k i ≠ 0 → U l i ≠ 0 → ∀ r, G r k k = G r l l := by
  have h1 : (∀ i k l, U k i ≠ 0 → U l i ≠ 0 → ∀ r, G r k k = G r l l) ↔ crit G U = ∑ r, ∑ i, √(G r i i) := by
    rw [crit_eq_F0 hG hd, F0_eq_iff hU _ fun r k => Real.sqrt_nonneg _]
    simp_rw [Real.sqrt_inj ((hG _).diag _) ((hG _).diag _)]
  have hge : ∀ V ∈ orthogonalGroup K ℝ, ∑ r, ∑ i, √(G r i i) ≤ crit G V := fun V hV => by
    rw [crit_eq_F0 hG hd]; exact F0_ge hV _
  rw [h1]
  constructor
  · intro h
    refine le_antisymm ?_ (hge U hU)
    rw [← crit_signed G one_signed]
    exact h.2 1 one_orth
  · exact fun h => ⟨hU, fun V hV => h.le.trans (hge V hV)⟩

theorem crit_groups (hU : IsMinimizer (crit G) U) :
    ∃ σ : Equiv.Perm K, ∀ i k, U k i ≠ 0 → ∀ r, G r k k = G r (σ i) (σ i) := by
  obtain ⟨σ, hσ⟩ := exists_perm hU.1
  exact ⟨σ, fun i k hk r => (crit_minimizer_iff hG hd hU.1).1 hU i k (σ i) hk (hσ i) r⟩

theorem crit_correct (h : ∀ k l, (∀ r, G r k k = G r l l) → k = l) : Correct (crit G) := by
  intro U
  constructor
  · intro hU
    obtain ⟨σ, hσ⟩ := crit_groups hG hd hU
    refine signed_of hU.1 σ fun k i hk => ?_
    by_contra h0
    exact hk (h k (σ i) (hσ i k h0))
  · intro hU
    refine (crit_minimizer_iff hG hd hU.orth).2 ?_
    obtain ⟨σ, s, hs, hU⟩ := hU
    have h1 : ∀ i k, U k i ≠ 0 → k = σ i := fun i k hk => by
      by_contra hn
      exact hk (by rw [hU, if_neg hn])
    intro i k l hk hl r
    rw [h1 i k hk, h1 i l hl]

/-- If two latents have the same energies in all rows, a reflection that mixes them is a minimizer. -/
theorem crit_mixed {k l : K} (hkl : k ≠ l) (h : ∀ r, G r k k = G r l l) : ¬ AllMinimizersSigned (crit G) := by
  intro hall
  set v : K → ℝ := fun j => if j = k then 3 / 5 else if j = l then 4 / 5 else 0 with hv
  set V : Matrix K K ℝ := Matrix.of fun i j => (if i = j then 1 else 0) - 2 * v i * v j with hV
  have hvk : v k = 3 / 5 := by simp [hv]
  have hvl : v l = 4 / 5 := by simp [hv, hkl.symm]
  have hv0 : ∀ j, j ≠ k → j ≠ l → v j = 0 := fun j h1 h2 => by simp [hv, h1, h2]
  have hvv : ∑ j, v j * v j = 1 := by
    rw [← sum_subset (subset_univ {k, l}) fun j _ hj => by
      simp only [mem_insert, mem_singleton, not_or] at hj
      rw [hv0 j hj.1 hj.2, zero_mul], sum_pair hkl, hvk, hvl]
    norm_num
  have hVo : V ∈ orthogonalGroup K ℝ := by
    refine mem_orth_of fun i j => ?_
    have e : ∀ m, V m i * V m j = (if m = i then (if m = j then 1 else 0) else 0) - (if m = i then 2 * v m * v j else 0)
        - (if m = j then 2 * v m * v i else 0) + 4 * v i * v j * (v m * v m) := fun m => by
      simp only [hV, Matrix.of_apply]
      split_ifs <;> ring
    simp_rw [e, sum_add_distrib, sum_sub_distrib, ← mul_sum, hvv, sum_ite_eq', mem_univ, if_true]
    ring
  have hVm : IsMinimizer (crit G) V := by
    refine (crit_minimizer_iff hG hd hVo).2 ?_
    have hs : ∀ i m, V m i ≠ 0 → m = i ∨ ((m = k ∨ m = l) ∧ (i = k ∨ i = l)) := by
      intro i m hm
      by_contra hn
      push Not at hn
      refine hm ?_
      simp only [hV, Matrix.of_apply, if_neg hn.1]
      by_cases h1 : m = k ∨ m = l
      · have h2 := hn.2 h1
        rw [hv0 i h2.1 h2.2]; ring
      · push Not at h1
        rw [hv0 m h1.1 h1.2]; ring
    have hc : ∀ m, m = k ∨ m = l → ∀ r, G r m m = G r k k := by
      rintro m (rfl | rfl) r
      · rfl
      · exact (h r).symm
    intro i m n hm hn r
    rcases hs i m hm with h1 | h1 <;> rcases hs i n hn with h2 | h2
    · rw [h1, h2]
    · rw [h1, hc i h2.2 r, hc n h2.1 r]
    · rw [h2, hc i h1.2 r, hc m h1.1 r]
    · rw [hc m h1.1 r, hc n h2.1 r]
  obtain ⟨σ, s, hs, hU⟩ := hall V hVm
  have h1 := hU k k
  have h2 : V k k = 7 / 25 := by simp only [hV, Matrix.of_apply, if_true, hvk]; norm_num
  rw [h2] at h1
  split_ifs at h1
  · rcases hs k with h | h <;> rw [h] at h1 <;> norm_num at h1
  · norm_num at h1

end

/-! ## Theorem 2 -/

variable {μ : Measure Ω} {D : Ω → Matrix R K ℝ}

theorem rms_eq (h : SqInt μ D) : rms μ D = crit (energy μ D) := funext (rms_eq_crit h)

/-- **Theorem 2**, minimizers: if all `G_r` are diagonal, an orthogonal `U` minimizes the root mean square criterion if
and only if each of its columns is supported on latents with the same energies in every row. -/
theorem rms_minimizer_iff (h : SqInt μ D) (hd : ∀ r k l, k ≠ l → energy μ D r k l = 0)
    (hU : U ∈ orthogonalGroup K ℝ) :
    IsMinimizer (rms μ D) U ↔ ∀ i k l, U k i ≠ 0 → U l i ≠ 0 → ∀ r, energy μ D r k k = energy μ D r l l := by
  rw [rms_eq h]; exact crit_minimizer_iff (energy_isGram h) hd hU

/-- **Theorem 2**, groups: a minimizer is, up to a permutation `σ` of the columns, block diagonal with one block for
each group of latents with equal energies. A latent that is alone in its group is found individually. -/
theorem rms_groups (h : SqInt μ D) (hd : ∀ r k l, k ≠ l → energy μ D r k l = 0) (hU : IsMinimizer (rms μ D) U) :
    ∃ σ : Equiv.Perm K, (∀ i k, U k i ≠ 0 → ∀ r, energy μ D r k k = energy μ D r (σ i) (σ i)) ∧
      ∀ i, (∀ k, (∀ r, energy μ D r k k = energy μ D r (σ i) (σ i)) → k = σ i) → ∀ k, k ≠ σ i → U k i = 0 := by
  rw [rms_eq h] at hU
  obtain ⟨σ, hσ⟩ := crit_groups (energy_isGram h) hd hU
  refine ⟨σ, hσ, fun i hi k hk => ?_⟩
  by_contra h0
  exact hk (hi k (hσ i k h0))

/-- **Theorem 2**, uniqueness: if all `G_r` are diagonal, all minimizers are signed permutations if and only if no two
latents have the same energies in all rows, and then the minimizers are exactly the signed permutations. -/
theorem rms_correct_iff (h : SqInt μ D) (hd : ∀ r k l, k ≠ l → energy μ D r k l = 0) :
    (AllMinimizersSigned (rms μ D) ↔ ∀ k l, (∀ r, energy μ D r k k = energy μ D r l l) → k = l) ∧
      (Correct (rms μ D) ↔ ∀ k l, (∀ r, energy μ D r k k = energy μ D r l l) → k = l) := by
  rw [rms_eq h]
  have h1 := crit_correct (energy_isGram h) hd
  have h2 : AllMinimizersSigned (crit (energy μ D)) → ∀ k l, (∀ r, energy μ D r k k = energy μ D r l l) → k = l := by
    intro ha k l hkl
    by_contra hne
    exact crit_mixed (energy_isGram h) hd hne hkl ha
  exact ⟨⟨h2, fun h3 U hU => (h1 h3 U).1 hU⟩, ⟨fun h3 => h2 fun U hU => (h3 U).1 hU, h1⟩⟩

end LatentRotation
