import LatentRotation.Commutator
import LatentRotation.Robust
import LatentRotation.StdDev
import LatentRotation.TwoLatents
import LatentRotation.Exists
import LatentRotation.Contrast

/-! # Worlds that satisfy all hypotheses of the theorems -/

open MeasureTheory ProbabilityTheory Matrix Finset
open scoped Matrix.Norms.L2Operator

namespace LatentRotation

/-- The standard normal law of the plane. -/
noncomputable abbrev gauss2 : Measure (Fin 2 → ℝ) := Measure.pi fun _ : Fin 2 => gaussianReal 0 1

/-- `n` variables `|z₁| + 3/4 |z₂|`, and `z₁`, `z₂`. -/
noncomputable abbrev absW (n : ℕ) : (Fin 2 → ℝ) → Fin n ⊕ (Fin 1 ⊕ Fin 1) → ℝ :=
  world (fun t => |t|) (fun _ => 1) (3 / 4) (fun _ => 1) fun _ => 1

/-- `n` variables `max(z₁, 0) + max(z₂, 0)`, and `z₁`, `z₂`. -/
noncomputable abbrev reluW (n : ℕ) : (Fin 2 → ℝ) → Fin n ⊕ (Fin 1 ⊕ Fin 1) → ℝ :=
  world (fun t => max t 0) (fun _ => 1) 1 (fun _ => 1) fun _ => 1

theorem omega_val : √(1 + (3 / 4 : ℝ) ^ 2) = 5 / 4 := by
  rw [show (1 + (3 / 4 : ℝ) ^ 2) = (5 / 4) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]

/-- Theorem 1, first case. -/
theorem instance_l1_correct : Correct (l1 gauss2 (jac (absW 1))) :=
  l1_correct (fun _ => gauss_symm) (fun _ => one_pos) (by norm_num) (by norm_num) (fun _ => one_ne_zero)
    (by rw [omega_val]; norm_num)

/-- Theorem 1, second case: 20 variables `|z₁| + 3/4 |z₂|`. All minimizers have the angle `arctan (3/4)`. -/
theorem instance_l1_fails : (∀ U, IsMinimizer (l1 gauss2 (jac (absW 20))) U → NearestAngle U (Real.arctan (3 / 4))) ∧
    ∃ U, IsMinimizer (l1 gauss2 (jac (absW 20))) U :=
  l1_fails (fun _ => gauss_symm) (fun _ => one_pos) (by norm_num) (by norm_num) (fun _ => one_ne_zero)
    (by rw [omega_val]; norm_num)

theorem absW_assumptions (n : ℕ) : SqInt gauss2 (jac (absW n)) ∧ A1 gauss2 (jac (absW n)) ∧ A2 gauss2 (jac (absW n)) :=
  (abs_assumptions (fun _ => gauss_symm) (fun _ => one_pos) (by norm_num) (fun _ => one_ne_zero)
    fun _ => one_ne_zero).2.2

theorem instance_rms_correct (n : ℕ) : Correct (rms gauss2 (jac (absW n))) :=
  abs_rms_correct (fun _ => gauss_symm) (fun _ => one_pos) (by norm_num) (fun _ => one_ne_zero) fun _ => one_ne_zero

theorem absW_diagonal (n : ℕ) : ∀ r k l, k ≠ l → energy gauss2 (jac (absW n)) r k l = 0 :=
  abs_diagonal fun _ => gauss_symm

/-- Theorem 2: its hypotheses hold in the world above, and the identity is a minimizer. -/
theorem instance_theorem2 (n : ℕ) :
    IsMinimizer (rms gauss2 (jac (absW n))) 1 ∧
      ∀ k l, (∀ r, energy gauss2 (jac (absW n)) r k k = energy gauss2 (jac (absW n)) r l l) → k = l :=
  ⟨(rms_minimizer_iff (absW_assumptions n).1 (absW_diagonal n) one_orth).2 fun i k l hk hl r => by
      have h : ∀ m, (1 : Matrix (Fin 2) (Fin 2) ℝ) m i ≠ 0 → m = i := fun m hm => by
        by_contra hne
        exact hm (Matrix.one_apply_ne hne)
      rw [h k hk, h l hl],
    (rms_correct_iff (absW_assumptions n).1 (absW_diagonal n)).2.1 (instance_rms_correct n)⟩

theorem rot35 : rot (4 / 5) (3 / 5) ∈ orthogonalGroup (Fin 2) ℝ := rot_orth (by norm_num)

/-- Proposition 3: a world in which the matrices `H_r` commute. -/
theorem instance_commute (n : ℕ) (r s : Fin n ⊕ (Fin 1 ⊕ Fin 1)) :
    energy gauss2 (fun z => jac (absW n) z * (rot (4 / 5) (3 / 5))ᵀ) r
        * energy gauss2 (fun z => jac (absW n) z * (rot (4 / 5) (3 / 5))ᵀ) s
      = energy gauss2 (fun z => jac (absW n) z * (rot (4 / 5) (3 / 5))ᵀ) s
        * energy gauss2 (fun z => jac (absW n) z * (rot (4 / 5) (3 / 5))ᵀ) r :=
  (diagonal_iff_commute (absW_assumptions n).1 (absW_assumptions n).2.1 (absW_assumptions n).2.2 rot35).1
    (absW_diagonal n) r s

/-- Proposition 3: a world with (A1) and (A2) in which they do not commute. -/
theorem instance_not_commute : ¬ ∀ r s : Fin 1 ⊕ (Fin 1 ⊕ Fin 1),
    energy gauss2 (fun z => jac (reluW 1) z * (rot (4 / 5) (3 / 5))ᵀ) r
        * energy gauss2 (fun z => jac (reluW 1) z * (rot (4 / 5) (3 / 5))ᵀ) s
      = energy gauss2 (fun z => jac (reluW 1) z * (rot (4 / 5) (3 / 5))ᵀ) s
        * energy gauss2 (fun z => jac (reluW 1) z * (rot (4 / 5) (3 / 5))ᵀ) r := by
  have h := relu_assumptions (B := Fin 1) (C := Fin 1) (ν := fun _ => gaussianReal 0 1) (fun _ => gauss_symm) 1
    (β := fun _ => 1) (γ := fun _ => 1) (fun _ => one_ne_zero) fun _ => one_ne_zero
  intro hc
  have h1 := (diagonal_iff_commute h.2.1 h.2.2.1 h.2.2.2 rot35).2 hc (Sum.inl 0) 0 1 (by decide)
  rw [energy_congr ((relu_jac (ν := fun _ => gaussianReal 0 1) 1 (fun _ : Fin 1 => 1) fun _ : Fin 1 => 1).mono
      fun z hz => hz.2),
    sJ_energy (fun _ => gauss_symm) (measurable_deriv _) relu_twoVal (fun _ : Fin 1 => 1) 1 (fun _ : Fin 1 => 1)
      fun _ : Fin 1 => 1] at h1
  simp [sJ] at h1

/-- Proposition 5: `ℓ1` is correct and the root mean square fails for 18 variables, and is correct for 17. -/
theorem instance_relu : Correct (l1 gauss2 (jac (reluW 18))) ∧
    ¬ AllMinimizersSigned (rms gauss2 (jac (reluW 18))) ∧ Correct (rms gauss2 (jac (reluW 17))) := by
  obtain ⟨h1, h2⟩ := reluConst_bounds
  have a := relu_world (B := Fin 1) (C := Fin 1) 18 (β := fun _ => 1) (γ := fun _ => 1) fun _ => one_ne_zero
  have b := relu_world (B := Fin 1) (C := Fin 1) 17 (β := fun _ => 1) (γ := fun _ => 1) fun _ => one_ne_zero
  refine ⟨a.1, fun h => ?_, b.2.2.2 ?_⟩
  · have h3 := a.2.1.1 h
    norm_num at h3
    linarith
  · norm_num
    linarith

/-! ## Theorem 4: a linear world with one variable that depends on both latents -/

/-- `x = (z₁/100 + z₂/100, z₁, z₂)`. -/
noncomputable def linD : Matrix (Fin 3) (Fin 2) ℝ := !![1 / 100, 1 / 100; 1, 0; 0, 1]

/-- The error of the Jacobian. -/
noncomputable def linE : Matrix (Fin 3) (Fin 2) ℝ := !![0, 0; 0, 1 / 1000; 0, 0]

section Linear

variable {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]

theorem lin_sq (A : Matrix (Fin 3) (Fin 2) ℝ) : SqInt μ fun _ => A := fun _ _ => memLp_const _

theorem lin_energy (A : Matrix (Fin 3) (Fin 2) ℝ) (r : Fin 3) (k l : Fin 2) :
    energy μ (fun _ => A) r k l = A r k * A r l := by
  simp [energy]

theorem lin_amp (r : Fin 3) (k : Fin 2) : amp μ (fun _ => linD) r k = linD r k := by
  have h : 0 ≤ linD r k := by fin_cases r <;> fin_cases k <;> simp [linD]
  rw [amp, lin_energy, Real.sqrt_mul_self h]

theorem lin_kap0 : kap μ (fun _ => linD) 0 ≤ 1 := by
  have h : corr (energy μ (fun _ => linD) 0) = (Equiv.swap (0 : Fin 2) 1).permMatrix ℝ := by
    have a : ∀ k, √(energy μ (fun _ => linD) 0 k k) = 1 / 100 := fun k => by
      have := lin_amp μ 0 k
      rw [amp] at this
      rw [this]; fin_cases k <;> simp [linD]
    ext k l
    simp only [corr, Matrix.of_apply, a, lin_energy]
    fin_cases k <;> fin_cases l <;> simp [linD, Equiv.Perm.permMatrix, PEquiv.toMatrix_apply]
  rw [kap, h]
  exact permMatrix_l2_opNorm_le _

theorem lin_kap (r : Fin 3) (hr : r ≠ 0) : kap μ (fun _ => linD) r = 0 := by
  have h : corr (energy μ (fun _ => linD) r) = 0 := by
    ext k l
    simp only [corr, Matrix.of_apply, lin_energy, Matrix.zero_apply]
    fin_cases r
    · exact absurd rfl hr
    all_goals fin_cases k <;> fin_cases l <;> simp [linD]
  rw [kap, h, norm_zero]

theorem lin_sig : 2 ≤ sig (amp μ fun _ => linD) := by
  have ha : amp μ (fun _ => linD) = fun r k => linD r k := funext fun r => funext fun k => lin_amp μ r k
  rw [ha]
  have m : ∀ r : Fin 3, r ≠ 0 → 1 ≤ minAct fun k => linD r k := by
    intro r hr
    have hne : Nonempty {j // 0 < linD r j} := by
      fin_cases r
      · exact absurd rfl hr
      · exact ⟨⟨0, by simp [linD]⟩⟩
      · exact ⟨⟨1, by simp [linD]⟩⟩
    refine le_ciInf fun j => ?_
    obtain ⟨j, hj⟩ := j
    fin_cases r
    · exact absurd rfl hr
    all_goals fin_cases j <;> simp [linD] at hj ⊢
  have m1 := m 1 (by decide)
  have m2 := m 2 (by decide)
  have hne : Nonempty {p : Fin 2 × Fin 2 // p.1 ≠ p.2} := ⟨⟨(0, 1), by decide⟩⟩
  refine le_ciInf fun p => ?_
  obtain ⟨⟨k, l⟩, hkl⟩ := p
  have s1 : ¬ (0 < linD 1 k ↔ 0 < linD 1 l) := by
    fin_cases k <;> fin_cases l <;> simp [linD] at hkl ⊢
  have s2 : ¬ (0 < linD 2 k ↔ 0 < linD 2 l) := by
    fin_cases k <;> fin_cases l <;> simp [linD] at hkl ⊢
  have s0 : 0 < linD 0 k ↔ 0 < linD 0 l := by
    fin_cases k <;> fin_cases l <;> simp [linD]
  simp only [sep, Fin.sum_univ_three]
  rw [if_pos s0, if_neg s1, if_neg s2]
  linarith

theorem two_pow : (2 : ℝ) ^ (3 / 2 : ℝ) < 2.83 := by
  obtain ⟨-, b2, -, -⟩ := sqrt_bounds
  have : (2 : ℝ) ^ (3 / 2 : ℝ) = 2 * √2 := by
    rw [Real.sqrt_eq_rpow, show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add (by norm_num), Real.rpow_one]
  rw [this]; linarith

/-- Theorem 4 (a): the correlation in the first row is 1, and all minimizers are signed permutations. -/
theorem instance_robust : Correct (rms μ fun _ => linD) := by
  refine rms_robust (lin_sq μ linD) (lt_of_lt_of_le ?_ (lin_sig μ))
  have h0 : ⨆ k, amp μ (fun _ => linD) 0 k = 1 / 100 := by
    simp_rw [lin_amp]
    have : ∀ k, linD 0 k = 1 / 100 := fun k => by fin_cases k <;> simp [linD]
    simp_rw [this]
    exact ciSup_const
  rw [Fin.sum_univ_three, h0, lin_kap μ 1 (by decide), lin_kap μ 2 (by decide), zero_mul, zero_mul, add_zero, add_zero,
    Fintype.card_fin]
  have h1 := lin_kap0 μ
  have h2 : 0 ≤ kap μ (fun _ => linD) 0 := norm_nonneg _
  have h3 := two_pow
  have h4 : (0 : ℝ) < (2 : ℝ) ^ (3 / 2 : ℝ) := by positivity
  push_cast
  nlinarith

end Linear

/-- Theorem 4 (b) with 200 anchors: all hypotheses hold, and a minimizer exists. -/
theorem instance_noisy : ∃ (η : Fin 3 → ℝ) (ε : ℝ) (U : Matrix (Fin 2) (Fin 2) ℝ),
    (∀ r, η r = √(∑ _a : Fin 200, ∑ k, linE r k ^ 2) / √((200 : ℕ) : ℝ)) ∧
      ε = √(Fintype.card (Fin 2)) * ∑ r, (kap (anchors 200) (fun _ => linD) r
        * √(∑ k, amp (anchors 200) (fun _ => linD) r k ^ 2) + 2 * η r) ∧
      ε < sig (amp (anchors 200) fun _ => linD) / 8 ∧ IsMinimizer (rms (anchors 200) fun _ => linD + linE) U ∧
      ∃ P : Matrix (Fin 2) (Fin 2) ℝ, IsSignedPerm P ∧
        (∀ k i, P k i = 0 → |U k i| ≤ 3.42 * ε / sig (amp (anchors 200) fun _ => linD)) ∧
        ∀ k i, P k i ≠ 0 → 0 < P k i * U k i := by
  obtain ⟨U, hU⟩ := exists_minimizer (lin_sq (anchors 200) (linD + linE))
  set η : Fin 3 → ℝ := fun r => √(∑ _a : Fin 200, ∑ k, linE r k ^ 2) / √((200 : ℕ) : ℝ) with hη
  have hε : √(Fintype.card (Fin 2)) * ∑ r, (kap (anchors 200) (fun _ => linD) r
        * √(∑ k, amp (anchors 200) (fun _ => linD) r k ^ 2) + 2 * η r) < sig (amp (anchors 200) fun _ => linD) / 8 := by
    have hs := lin_sig (anchors 200)
    have e : ∀ r, η r = √(∑ k, linE r k ^ 2) := fun r => by
      simp only [hη]
      rw [← Real.sqrt_div (sum_nonneg fun a _ => sum_nonneg fun k _ => sq_nonneg _), sum_const, card_univ,
        Fintype.card_fin, nsmul_eq_mul, mul_div_cancel_left₀ _ (by norm_num)]
    have e0 : η 0 = 0 := by rw [e]; simp [linE]
    have e1 : η 1 = 1 / 1000 := by
      rw [e, show ∑ k, linE 1 k ^ 2 = (1 / 1000) ^ 2 by simp [linE, Fin.sum_univ_two], Real.sqrt_sq (by norm_num)]
    have e2 : η 2 = 0 := by rw [e]; simp [linE]
    have a0 : √(∑ k, amp (anchors 200) (fun _ => linD) 0 k ^ 2) ≤ 0.015 := by
      simp_rw [lin_amp]
      refine Real.sqrt_le_iff.2 ⟨by norm_num, ?_⟩
      simp [linD, Fin.sum_univ_two]
      norm_num
    rw [Fin.sum_univ_three, lin_kap _ 1 (by decide), lin_kap _ 2 (by decide), e0, e1, e2, Fintype.card_fin]
    have h1 := lin_kap0 (anchors 200)
    have h2 : 0 ≤ kap (anchors 200) (fun _ => linD) 0 := norm_nonneg _
    have h3 := mul_le_mul h1 a0 (Real.sqrt_nonneg _) zero_le_one
    obtain ⟨-, b2, -, -⟩ := sqrt_bounds
    have h4 := Real.sqrt_nonneg (2 : ℝ)
    push_cast
    have h5 : √2 * (kap (anchors 200) (fun _ => linD) 0 * √(∑ k, amp (anchors 200) (fun _ => linD) 0 k ^ 2) + 2 * 0
        + (0 * √(∑ k, amp (anchors 200) (fun _ => linD) 1 k ^ 2) + 2 * (1 / 1000))
        + (0 * √(∑ k, amp (anchors 200) (fun _ => linD) 2 k ^ 2) + 2 * 0)) ≤ √2 * 0.017 :=
      mul_le_mul_of_nonneg_left (by linarith) h4
    linarith
  exact ⟨η, _, U, fun r => rfl, rfl, hε, hU,
    rms_noisy (fun _ => linD) (fun _ => linE) (fun r => rfl) rfl hε hU⟩

/-! ## Proposition 6 -/

/-- `x = (|z₁|, |z₂|)`. -/
noncomputable def absφ (r i : Fin 2) : ℝ → ℝ := if r = i then fun t => |t| else fun _ => 0

theorem gauss_ne : ∀ᵐ t ∂(gaussianReal 0 1), t ≠ 0 := compl_mem_ae_iff.2 (measure_singleton 0)

theorem absφ_ac (r i : Fin 2) : LocallyAC (absφ r i) := by
  unfold absφ
  split_ifs
  · exact locallyAC_of_lipschitz (c := 1) (lipschitzWith_one_norm (E := ℝ))
  · exact locallyAC_of_lipschitz (c := 0) (LipschitzWith.const _)

theorem absφ_memLp (r i : Fin 2) : MemLp (deriv (absφ r i)) 2 (gaussianReal 0 1) := by
  refine MemLp.of_bound (measurable_deriv _).aestronglyMeasurable 1 ?_
  filter_upwards [gauss_ne] with t ht
  unfold absφ
  split_ifs
  · rcases abs_twoVal t ht with ⟨h, _⟩ | ⟨h, _⟩ <;> rw [h] <;> simp
  · simp

theorem abs_var : Var[deriv fun t : ℝ => |t|; gaussianReal 0 1] = 1 := by
  have hm : Measurable (deriv fun t : ℝ => |t|) := measurable_deriv _
  have hL : MemLp (deriv fun t : ℝ => |t|) 2 (gaussianReal 0 1) := absφ_memLp 0 0
  have h1 : ∫ t, deriv (fun t : ℝ => |t|) t ∂(gaussianReal 0 1) = 0 := by
    have h := integral_map (μ := gaussianReal 0 1) (φ := fun t : ℝ => -t) measurable_neg.aemeasurable
      (f := deriv fun t : ℝ => |t|) hm.aestronglyMeasurable
    rw [gauss_symm] at h
    have h2 : ∫ t, deriv (fun t : ℝ => |t|) (-t) ∂(gaussianReal 0 1)
        = ∫ t, -deriv (fun t : ℝ => |t|) t ∂(gaussianReal 0 1) := by
      refine integral_congr_ae ?_
      filter_upwards [gauss_ne] with t ht
      rcases abs_twoVal t ht with ⟨h, h'⟩ | ⟨h, h'⟩ <;> rw [h, h'] <;> norm_num
    rw [h2, integral_neg] at h
    linarith
  rw [variance_eq_integral hm.aemeasurable, h1]
  have h2 : ∫ t, (deriv (fun t : ℝ => |t|) t - 0) ^ 2 ∂(gaussianReal 0 1) = ∫ _, (1 : ℝ) ∂(gaussianReal 0 1) := by
    refine integral_congr_ae ?_
    filter_upwards [gauss_ne] with t ht
    rcases abs_twoVal t ht with ⟨h, _⟩ | ⟨h, _⟩ <;> rw [h] <;> norm_num
  rw [h2]; simp

/-- Proposition 6 for `x = (|z₁|, |z₂|)` and standard normal `z`. -/
theorem instance_sd : Correct (sd gauss2 (jac (additive absφ))) := by
  refine (sd_correct_iff (ν := fun _ : Fin 2 => gaussianReal 0 1)
    (fun _ => gaussianReal_absolutelyContinuous 0 one_ne_zero) absφ_ac fun r i => absφ_memLp r i).2.2 fun k l h => ?_
  by_contra hkl
  have h1 := h k
  have e1 : absφ k k = fun t => |t| := if_pos rfl
  have e2 : absφ k l = fun _ => 0 := if_neg hkl
  rw [e1, e2, abs_var] at h1
  simp [variance_eq_integral aemeasurable_const] at h1

/-- Proposition 6, last sentence: `x = |z₁|`, where `z₂` acts only through an affine function (it is absent), and the
criterion is still correct. -/
theorem instance_sd_affine : Correct (sd gauss2 (jac (additive fun _ : Fin 1 => absφ 0))) ∧
    ∀ _r : Fin 1, ∃ p q : ℝ, absφ 0 1 = fun t => p * t + q := by
  refine ⟨(sd_correct_iff (ν := fun _ : Fin 2 => gaussianReal 0 1) (φ := fun _ : Fin 1 => absφ 0)
    (fun _ => gaussianReal_absolutelyContinuous 0 one_ne_zero) (fun _ i => absφ_ac 0 i) fun _ i => absφ_memLp 0 i).2.2
    fun k l h => ?_, fun _ => ⟨0, 0, ?_⟩⟩
  · have h1 := h 0
    have e1 : absφ 0 0 = fun t => |t| := if_pos rfl
    have e2 : absφ 0 1 = fun _ => 0 := if_neg (by decide)
    have v2 : Var[deriv (absφ 0 1); gaussianReal 0 1] = 0 := by
      rw [e2]; simp [variance_eq_integral aemeasurable_const]
    have v1 : Var[deriv (absφ 0 0); gaussianReal 0 1] = 1 := by rw [e1]; exact abs_var
    have hk : k = 0 ∨ k = 1 := by omega
    have hl : l = 0 ∨ l = 1 := by omega
    rcases hk with rfl | rfl <;> rcases hl with rfl | rfl
    · rfl
    · exact absurd (v1.symm.trans (h1.trans v2)) one_ne_zero
    · exact absurd (v1.symm.trans (h1.symm.trans v2)) one_ne_zero
    · rfl
  · funext t
    simp [absφ]

/-! ## Failing sides of Theorem 2 and Proposition 6 -/

/-- Theorem 2, failing side: the only variable is `x = |z₁| + |z₂|`. All `G_r` are diagonal, both latents have the same
energy, and the root mean square has a minimizer that is not a signed permutation. -/
theorem instance_theorem2_fails :
    (∀ r k l, k ≠ l → energy gauss2 (jac (world (fun t => |t|) (fun _ : Fin 1 => 1) 1 (fun _ : Fin 0 => 1)
      fun _ : Fin 0 => 1)) r k l = 0) ∧
    ¬ AllMinimizersSigned (rms gauss2 (jac (world (fun t => |t|) (fun _ : Fin 1 => 1) 1 (fun _ : Fin 0 => 1)
      fun _ : Fin 0 => 1))) := by
  have hJ := (abs_jac (ν := fun _ => gaussianReal 0 1) (fun _ : Fin 1 => 1) 1 (fun _ : Fin 0 => 1)
    fun _ : Fin 0 => 1).mono fun z hz => hz.2
  have hS := sqInt_congr hJ (sJ_sqInt (fun _ => gauss_symm) (measurable_deriv _) abs_twoVal (fun _ : Fin 1 => 1) 1
    (fun _ : Fin 0 => 1) fun _ : Fin 0 => 1)
  have hd : ∀ r k l, k ≠ l → energy gauss2 (jac (world (fun t => |t|) (fun _ : Fin 1 => 1) 1 (fun _ : Fin 0 => 1)
      fun _ : Fin 0 => 1)) r k l = 0 := abs_diagonal fun _ => gauss_symm
  refine ⟨hd, fun h => absurd ((rms_correct_iff hS hd).1.1 h 0 1 fun r => ?_) (by decide)⟩
  have hE := sJ_energy (ν := fun _ => gaussianReal 0 1) (fun _ => gauss_symm) (measurable_deriv _) abs_twoVal
    (fun _ : Fin 1 => 1) 1 (fun _ : Fin 0 => 1) fun _ : Fin 0 => 1
  rw [energy_congr hJ]
  refine (hE r 0 0).trans (Eq.trans ?_ (hE r 1 1).symm)
  rcases r with r | r | r
  · simp [sJ]
  · exact r.elim0
  · exact r.elim0

/-- Proposition 6, failing side: for `x = |z₁| + |z₂|` both variances are 1. -/
theorem instance_sd_fails : ¬ AllMinimizersSigned (sd gauss2 (jac (additive fun (_ : Fin 1) (_ : Fin 2) => absφ 0 0))) :=
  fun h => absurd ((sd_correct_iff (ν := fun _ : Fin 2 => gaussianReal 0 1)
    (φ := fun (_ : Fin 1) (_ : Fin 2) => absφ 0 0) (fun _ => gaussianReal_absolutelyContinuous 0 one_ne_zero)
    (fun _ _ => absφ_ac 0 0) fun _ _ => absφ_memLp 0 0).1.1 h 0 1 fun _ => rfl) (by decide)

/-! ## Proposition 7 -/

/-- Proposition 7 (a): two variables `|z₁| + |z₂|`, and `z₁`, `z₂`, with standard normal `z`. -/
theorem instance_contrast_harms :
    contrast gauss2 (jac (world (fun t => |t|) (fun _ : Fin 2 => 1) 1 (fun _ : Fin 1 => 1) fun _ : Fin 1 => 1))
        (rot √(1 / 2) √(1 / 2))
      < contrast gauss2 (jac (world (fun t => |t|) (fun _ : Fin 2 => 1) 1 (fun _ : Fin 1 => 1) fun _ : Fin 1 => 1)) 1 ∧
    Correct (rms gauss2 (jac (world (fun t => |t|) (fun _ : Fin 2 => 1) 1 (fun _ : Fin 1 => 1) fun _ : Fin 1 => 1))) := by
  have h := contrast_harms (ν := fun _ => gaussianReal 0 1) (B := Fin 1) (C := Fin 1) (fun _ => gauss_symm) 2
    (β := fun _ => 1) (γ := fun _ => 1) (fun _ => one_ne_zero) (fun _ => one_ne_zero) (fun _ => by simp)
    (fun _ => by simp) (by
      obtain ⟨b1, -, -, -⟩ := sqrt_bounds
      refine lt_of_eq_of_lt (b := 2 / √2) (by norm_num) ?_
      rw [div_lt_iff₀ (by linarith)]
      push_cast
      linarith)
  exact ⟨h.2.2.1, h.2.2.2.2⟩

theorem jac_linear {R K : Type*} [Fintype R] [Fintype K] [DecidableEq K] (A : Matrix R K ℝ) (z : K → ℝ) :
    jac (fun z => A *ᵥ z) z = A := by
  have e : (fun z : K → ℝ => A *ᵥ z) = ⇑(LinearMap.toContinuousLinearMap (Matrix.mulVecLin A)) := rfl
  ext r k
  simp only [jac, Matrix.of_apply]
  rw [e, ContinuousLinearMap.fderiv]
  change (A *ᵥ Pi.single k 1) r = _
  simp

/-- Proposition 7 (b) for a linear world `x = A z` with orthogonal nonzero columns. -/
theorem contrast_linear_iff {R K : Type*} [Fintype R] [Fintype K] [DecidableEq K] (A : Matrix R K ℝ)
    (μ : Measure (K → ℝ)) [IsProbabilityMeasure μ] (h : ∀ k l, k ≠ l → ∑ r, A r k * A r l = 0)
    (hne : ∀ k, ∃ r, A r k ≠ 0) :
    ((∀ U, IsContrastMin μ (jac fun z => A *ᵥ z) U → IsSignedPerm U) ↔ ∀ k l, colSq A k = colSq A l → k = l) ∧
      ((∀ U, IsContrastMin μ (jac fun z => A *ᵥ z) U ↔ IsSignedPerm U) ↔
        ∀ k l, colSq A k = colSq A l → k = l) := by
  have e : jac (fun z => A *ᵥ z) = fun _ => A := funext (jac_linear A)
  rw [e]
  have hc : (∀ k l, (∀ᵐ _z ∂μ, colSq A k = colSq A l) → k = l) ↔ ∀ k l, colSq A k = colSq A l → k = l :=
    ⟨fun g k l hk => g k l (ae_of_all _ fun _ => hk), fun g k l hk => by
      obtain ⟨_, hz⟩ := hk.exists
      exact g k l hz⟩
  have h2 := contrast_correct_iff (μ := μ) (D := fun _ : K → ℝ => A) (fun _ _ => aemeasurable_const)
    (ae_of_all _ fun _ => h) (ae_of_all _ fun _ => hne)
  exact ⟨h2.1.trans hc, h2.2.trans hc⟩

/-- `x = (z₁, 2 z₂)`. -/
noncomputable def diagA : Matrix (Fin 2) (Fin 2) ℝ := !![1, 0; 0, 2]

/-- Proposition 7 (b), correct side: `x = (z₁, 2 z₂)`, columns of the lengths 1 and 2. -/
theorem instance_contrast_correct (U : Matrix (Fin 2) (Fin 2) ℝ) :
    IsContrastMin gauss2 (jac fun z => diagA *ᵥ z) U ↔ IsSignedPerm U := by
  have h1 : ∀ k l, k ≠ l → ∑ r, diagA r k * diagA r l = 0 := by
    simp [Fin.forall_fin_two, Fin.sum_univ_two, diagA]
  have h2 : ∀ k, ∃ r, diagA r k ≠ 0 := Fin.forall_fin_two.2 ⟨⟨0, by simp [diagA]⟩, ⟨1, by simp [diagA]⟩⟩
  have c0 : colSq diagA 0 = 1 := by simp [colSq, Fin.sum_univ_two, diagA]
  have c1 : colSq diagA 1 = 4 := by norm_num [colSq, Fin.sum_univ_two, diagA]
  refine (contrast_linear_iff diagA gauss2 h1 h2).2.2 (fun k l hz => ?_) U
  have hk : k = 0 ∨ k = 1 := by omega
  have hl : l = 0 ∨ l = 1 := by omega
  rcases hk with rfl | rfl <;> rcases hl with rfl | rfl
  · rfl
  · rw [c0, c1] at hz; norm_num at hz
  · rw [c0, c1] at hz; norm_num at hz
  · rfl

/-- Proposition 7 (b), failing side: `x = (z₁, z₂)`, two columns of length 1. -/
theorem instance_contrast_fails : ¬ ∀ U, IsContrastMin gauss2 (jac fun z => (1 : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ z) U →
    IsSignedPerm U := by
  have h1 : ∀ k l, k ≠ l → ∑ r, (1 : Matrix (Fin 2) (Fin 2) ℝ) r k * (1 : Matrix (Fin 2) (Fin 2) ℝ) r l = 0 := by
    simp [Fin.forall_fin_two, Fin.sum_univ_two]
  have h2 : ∀ k, ∃ r, (1 : Matrix (Fin 2) (Fin 2) ℝ) r k ≠ 0 := fun k => ⟨k, by simp⟩
  have c : colSq (1 : Matrix (Fin 2) (Fin 2) ℝ) 0 = colSq (1 : Matrix (Fin 2) (Fin 2) ℝ) 1 := by
    simp [colSq, Fin.sum_univ_two]
  intro h
  exact absurd ((contrast_linear_iff 1 gauss2 h1 h2).1.1 h 0 1 c) (by decide)

end LatentRotation
