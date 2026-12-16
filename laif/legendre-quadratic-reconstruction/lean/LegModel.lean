import Mathlib
import LegA
import LegB
import LegE
import LegWhole

set_option linter.unusedSectionVars false
set_option linter.style.longLine false

noncomputable section

namespace LegModel

open Finset Matrix

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

/-- A direction: a nonzero vector whose first nonzero coordinate is `1`. -/
def IsDir {n : ℕ} (k : Fin n → F) : Prop := ∃ i, k i = 1 ∧ ∀ j < i, k j = 0

instance {n : ℕ} : DecidablePred (IsDir (F := F) (n := n)) := fun k => by unfold IsDir; infer_instance

/-- The set of directions. -/
def dirs (n : ℕ) (F : Type*) [Field F] [Fintype F] [DecidableEq F] : Finset (Fin n → F) :=
  univ.filter fun k => IsDir k

theorem exists_lead {n : ℕ} (k : Fin n → F) (hk : k ≠ 0) : ∃ i, k i ≠ 0 ∧ ∀ j < i, k j = 0 := by
  classical
  have : ∃ i, k i ≠ 0 := by
    by_contra h; exact hk (funext fun i => by by_contra hi; exact h ⟨i, hi⟩)
  obtain ⟨i, hi, hmin⟩ := wellFounded_lt.has_min {i | k i ≠ 0} this
  exact ⟨i, hi, fun j hj => by by_contra hc; exact hmin j hc hj⟩

theorem IsDir.ne_zero {n : ℕ} {k : Fin n → F} (h : IsDir k) : k ≠ 0 := by
  obtain ⟨i, hi, -⟩ := h
  intro h0; rw [h0] at hi; simp at hi

theorem IsDir.smul_lead {n : ℕ} {k0 : Fin n → F} (h : IsDir k0) {l : F} (hl : l ≠ 0) {i : Fin n}
    (hi : k0 i = 1) (hj : ∀ j < i, k0 j = 0) : (l • k0) i = l ∧ ∀ j < i, (l • k0) j = 0 := by
  refine ⟨by simp [hi], fun j hj' => by simp [hj j hj']⟩

/-- The index of the first nonzero coordinate is unique. -/
theorem lead_unique {n : ℕ} {k : Fin n → F} {i i' : Fin n} (hi : k i ≠ 0) (hi' : ∀ j < i, k j = 0)
    (hj : k i' ≠ 0) (hj' : ∀ j < i', k j = 0) : i = i' := by
  rcases lt_trichotomy i i' with h | h | h
  · exact absurd (hj' i h) hi
  · exact h
  · exact absurd (hi' i' h) hj

theorem smul_dir_injective {n : ℕ} {k0 k0' : Fin n → F} (h0 : IsDir k0) (h0' : IsDir k0') {l l' : F}
    (hl : l ≠ 0) (hl' : l' ≠ 0) (h : l • k0 = l' • k0') : k0 = k0' ∧ l = l' := by
  obtain ⟨i, hi, hj⟩ := h0
  obtain ⟨i', hi', hj'⟩ := h0'
  have a1 := IsDir.smul_lead ⟨i, hi, hj⟩ hl hi hj
  have a2 := IsDir.smul_lead ⟨i', hi', hj'⟩ hl' hi' hj'
  have e : i = i' := by
    refine lead_unique (k := l • k0) (i := i) (i' := i') (by rw [a1.1]; exact hl) a1.2
      (by rw [h, a2.1]; exact hl') (fun j hj'' => by rw [h]; exact a2.2 j hj'')
  subst e
  have hll : l = l' := by rw [← a1.1, ← a2.1, h]
  subst hll
  exact ⟨smul_right_injective _ hl h, rfl⟩

/-- Every nonzero vector is a nonzero multiple of a direction. -/
theorem exists_dir {n : ℕ} {k : Fin n → F} (hk : k ≠ 0) : ∃ k0, IsDir k0 ∧ ∃ l : F, l ≠ 0 ∧ k = l • k0 := by
  obtain ⟨i, hi, hj⟩ := exists_lead k hk
  refine ⟨(k i)⁻¹ • k, ⟨i, ?_, fun j hj' => by simp [hj j hj']⟩, k i, hi, ?_⟩
  · simp [inv_mul_cancel₀ hi]
  · ext j; simp; rw [← mul_assoc, mul_inv_cancel₀ hi, one_mul]

/-- Summing over directions and nonzero multiples is summing over nonzero vectors. -/
theorem sum_dirs {n : ℕ} (g : (Fin n → F) → ℝ) :
    ∑ k0 ∈ dirs n F, ∑ l ∈ univ.erase (0 : F), g (l • k0) = ∑ k ∈ univ.erase (0 : Fin n → F), g k := by
  rw [← Finset.sum_product']
  refine Finset.sum_bij (fun p _ => p.2 • p.1) ?_ ?_ ?_ ?_
  · rintro ⟨k0, l⟩ hp
    simp only [dirs, mem_product, mem_filter, mem_univ, true_and, mem_erase] at hp ⊢
    refine ⟨?_, trivial⟩
    intro h
    have := smul_eq_zero.mp h
    rcases this with h | h
    · exact hp.2.1 h
    · exact hp.1.ne_zero h
  · rintro ⟨k0, l⟩ hp ⟨k0', l'⟩ hp' h
    simp only [dirs, mem_product, mem_filter, mem_univ, true_and, mem_erase] at hp hp'
    obtain ⟨a, b⟩ := smul_dir_injective hp.1 hp'.1 hp.2.1 hp'.2.1 h
    simp [a, b]
  · intro k hk
    simp only [mem_erase, mem_univ, and_true] at hk
    obtain ⟨k0, h0, l, hl, rfl⟩ := exists_dir hk
    exact ⟨(k0, l), by simp [dirs, h0, hl], rfl⟩
  · intro p _; rfl

/-! ### The exact output distribution of one run (NOTES D4) -/

section Model

variable (ψ : AddChar F ℂ) {n : ℕ} (A : Matrix (Fin n) (Fin n) F) (s : Fin n → F) (D : F)

/-- Probability that the measured direction of `k` (after the Fourier transform over `Fⁿ`) is `k₀`:
`Σ_{λ ≠ 0} P(λ k₀)` (NOTES D4 (3)). -/
def dirMass (k0 : Fin n → F) : ℝ := ∑ l ∈ univ.erase (0 : F), LegB.probK ψ A D (l • k0)

/-- Probability that one run is kept and outputs the sample `(k₀, w)`: the nonzero flag (probability
`N / qⁿ`), the direction `k₀`, and the outcome `w` of the Fourier transform of the line state (D4 (1)-(4)). -/
def someProb (p : (Fin n → F) × F) : ℝ :=
  if IsDir p.1 then
    ((LegB.nzCount A s D : ℝ) / (Fintype.card F : ℝ) ^ n) * dirMass ψ A D p.1 *
      LegB.lineProb ψ (LegB.lineCoef ψ A D s p.1) p.2
  else 0

/-- One run: `some (k₀, w)` with probability `someProb`, `none` (flag zero, `k = 0`) otherwise. -/
def runProb : Option ((Fin n → F) × F) → ℝ
  | some p => someProb ψ A s D p
  | none => 1 - ∑ p, someProb ψ A s D p

theorem dirMass_nonneg (k0 : Fin n → F) : 0 ≤ dirMass ψ A D k0 := by
  unfold dirMass LegB.probK
  exact sum_nonneg fun l _ => div_nonneg (Complex.normSq_nonneg _) (LegB.normN_pos ψ A).le

theorem lineNorm_nonneg (c : F → ℂ) : 0 ≤ LegB.lineNorm c :=
  sum_nonneg fun l _ => Complex.normSq_nonneg _

theorem lineProb_nonneg (c : F → ℂ) (w : F) : 0 ≤ LegB.lineProb ψ c w :=
  div_nonneg (Complex.normSq_nonneg _) (mul_nonneg (by positivity) (lineNorm_nonneg c))

/-- The line norm is `N` times the direction mass. -/
theorem lineNorm_eq (k0 : Fin n → F) :
    LegB.lineNorm (LegB.lineCoef ψ A D s k0) = LegB.normN ψ A D * dirMass ψ A D k0 := by
  unfold LegB.lineNorm dirMass LegB.probK LegB.lineCoef
  rw [mul_sum]
  refine sum_congr rfl fun l _ => ?_
  rw [Complex.normSq_mul, LegB.normSq_psi, mul_one]
  have := (LegB.normN_pos ψ A (D := D)).ne'
  field_simp

theorem sum_lineProb_mul (hψ : ψ.IsPrimitive) (k0 : Fin n → F) :
    dirMass ψ A D k0 * ∑ w, LegB.lineProb ψ (LegB.lineCoef ψ A D s k0) w = dirMass ψ A D k0 := by
  by_cases h : dirMass ψ A D k0 = 0
  · rw [h]; ring
  · have hn : LegB.lineNorm (LegB.lineCoef ψ A D s k0) ≠ 0 := by
      rw [lineNorm_eq]; exact mul_ne_zero (LegB.normN_pos ψ A).ne' h
    rw [LegB.lineProb_sum ψ hψ _ hn, mul_one]

theorem sum_dirMass : ∑ k0 ∈ dirs n F, dirMass ψ A D k0 = 1 - 1 / LegB.normN ψ A D := by
  unfold dirMass
  rw [sum_dirs (fun k => LegB.probK ψ A D k)]
  have h1 : ∑ k, LegB.probK ψ A D k = 1 := by
    unfold LegB.probK
    rw [← sum_div]
    exact div_self (LegB.normN_pos ψ A).ne'
  rw [← sum_erase_add _ _ (mem_univ (0 : Fin n → F))] at h1
  rw [LegB.probK_zero] at h1
  linarith

theorem nz_le (A : Matrix (Fin n) (Fin n) F) (s : Fin n → F) (D : F) :
    (LegB.nzCount A s D : ℝ) ≤ (Fintype.card F : ℝ) ^ n := by
  unfold LegB.nzCount
  have := Finset.card_filter_le (univ : Finset (Fin n → F)) (fun x => LegB.fval A s D x ≠ 0)
  have h2 : (univ : Finset (Fin n → F)).card = Fintype.card F ^ n := by simp
  rw [h2] at this
  exact_mod_cast this

theorem sum_someProb (hψ : ψ.IsPrimitive) :
    ∑ p, someProb ψ A s D p =
      ((LegB.nzCount A s D : ℝ) / (Fintype.card F : ℝ) ^ n) * (1 - 1 / LegB.normN ψ A D) := by
  rw [Fintype.sum_prod_type]
  have : ∀ k0 : Fin n → F, ∑ w, someProb ψ A s D (k0, w) =
      if IsDir k0 then ((LegB.nzCount A s D : ℝ) / (Fintype.card F : ℝ) ^ n) * dirMass ψ A D k0 else 0 := by
    intro k0
    by_cases h : IsDir k0
    · simp only [someProb, h, if_true]
      rw [← mul_sum, mul_assoc, sum_lineProb_mul ψ A s D hψ k0]
    · simp [someProb, h]
  simp_rw [this]
  rw [← sum_filter, ← mul_sum]
  congr 1
  exact sum_dirMass ψ A D

theorem someProb_nonneg (p : (Fin n → F) × F) : 0 ≤ someProb ψ A s D p := by
  unfold someProb
  split_ifs
  · exact mul_nonneg (mul_nonneg (div_nonneg (Nat.cast_nonneg _) (by positivity)) (dirMass_nonneg ψ A D _))
      (lineProb_nonneg ψ _ _)
  · exact le_rfl

theorem one_sub_inv_le_one : 1 - 1 / LegB.normN ψ A D ≤ 1 := by
  have := (LegB.normN_pos ψ A (D := D))
  have : 0 ≤ 1 / LegB.normN ψ A D := by positivity
  linarith

theorem one_sub_inv_nonneg : 0 ≤ 1 - 1 / LegB.normN ψ A D := by
  have h1 := LegB.one_le_normN ψ A D
  have : 1 / LegB.normN ψ A D ≤ 1 := by rw [div_le_one (by linarith)]; exact h1
  linarith

theorem sum_someProb_le_one (hψ : ψ.IsPrimitive) : ∑ p, someProb ψ A s D p ≤ 1 := by
  rw [sum_someProb ψ A s D hψ]
  have hc : (LegB.nzCount A s D : ℝ) / (Fintype.card F : ℝ) ^ n ≤ 1 := by
    rw [div_le_one (by positivity)]; exact nz_le A s D
  have h0 : 0 ≤ (LegB.nzCount A s D : ℝ) / (Fintype.card F : ℝ) ^ n := by positivity
  calc _ ≤ 1 * 1 := mul_le_mul hc (one_sub_inv_le_one ψ A D) (one_sub_inv_nonneg ψ A D) zero_le_one
    _ = 1 := one_mul 1

theorem runProb_nonneg (hψ : ψ.IsPrimitive) (o : Option ((Fin n → F) × F)) : 0 ≤ runProb ψ A s D o := by
  cases o with
  | none => simp only [runProb]; linarith [sum_someProb_le_one ψ A s D hψ]
  | some p => exact someProb_nonneg ψ A s D p

theorem runProb_sum (hψ : ψ.IsPrimitive) : ∑ o, runProb ψ A s D o = 1 := by
  rw [Fintype.sum_option]
  simp [runProb]

/-- The true unknown matrix `M = s sᵀ - D A⁻¹` of NOTES D4 (eq). -/
def Mtrue : Matrix (Fin n) (Fin n) F := Matrix.vecMulVec s s - D • A⁻¹

/-- A sample `(k₀, w)` is correct if it satisfies the equation `w² + 2 w (k₀·s) + k₀ᵀ M k₀ = 0` (D4 (eq)). -/
def Corr (p : (Fin n → F) × F) : Prop :=
  p.2 ^ 2 + 2 * p.2 * (p.1 ⬝ᵥ s) + p.1 ⬝ᵥ (Mtrue A s D *ᵥ p.1) = 0

instance (p : (Fin n → F) × F) : Decidable (Corr A s D p) := by unfold Corr; infer_instance

theorem corr_iff (p : (Fin n → F) × F) :
    Corr A s D p ↔ (p.2 + p.1 ⬝ᵥ s) ^ 2 = D * LegB.Qstar A p.1 := by
  unfold Corr Mtrue
  have := LegB.peak_equation A D s p.1 p.2
  constructor
  · intro h; linear_combination this + h
  · intro h; linear_combination -this + h

theorem dirMass_eq_zero_of_nonsq (k0 : Fin n → F) (h : ¬∃ y : F, y ^ 2 = D * LegB.Qstar A k0) :
    dirMass ψ A D k0 = 0 := by
  unfold dirMass
  refine sum_eq_zero fun l hl => ?_
  have hl0 : l ≠ 0 := ne_of_mem_erase hl
  unfold LegB.probK
  rw [LegB.Rk_nonsquare ψ A D _ ?_]
  · simp
  · rintro ⟨y, hy⟩
    rw [LegB.Qstar_smul] at hy
    exact h ⟨y / l, by field_simp; linear_combination hy⟩

/-- Sum of a sparse function over `univ` equals the sum over a subset carrying its support. -/
theorem sum_le_of_subset {α : Type*} [Fintype α] [DecidableEq α] (g : α → ℝ) (hg : ∀ a, 0 ≤ g a)
    (E : Finset α) (P : α → Prop) [DecidablePred P] (hP : ∀ a, ¬ P a → a ∈ E) :
    ∑ a, (if P a then 0 else g a) ≤ ∑ a ∈ E, g a := by
  calc ∑ a, (if P a then 0 else g a) ≤ ∑ a, (if a ∈ E then g a else 0) := by
        refine sum_le_sum fun a _ => ?_
        by_cases h : P a
        · simp only [h, if_true]; split_ifs <;> simp [hg]
        · simp [h, hP a h]
    _ = ∑ a ∈ E, g a := by rw [sum_ite_mem]; simp

theorem wrong_line (hψ : ψ.IsPrimitive) (h2 : (2 : F) ≠ 0) (hD : D ≠ 0) (k0 : Fin n → F) :
    dirMass ψ A D k0 *
        ∑ w, (if Corr A s D (k0, w) then 0 else LegB.lineProb ψ (LegB.lineCoef ψ A D s k0) w) ≤
      2 / Fintype.card F * dirMass ψ A D k0 := by
  have hq : (0 : ℝ) < Fintype.card F := LegB.card_pos_real
  have hdm := dirMass_nonneg ψ A D k0
  by_cases hr : ∃ r : F, r ≠ 0 ∧ r ^ 2 = D * LegB.Qstar A k0
  · obtain ⟨r, hr0, hr⟩ := hr
    obtain ⟨hne, -, -, -, hoth, hca, hcb⟩ := LegB.line_two_roots ψ hψ h2 s k0 hr hr0
    have : ∑ w, (if Corr A s D (k0, w) then 0 else LegB.lineProb ψ (LegB.lineCoef ψ A D s k0) w) ≤
        2 / Fintype.card F := by
      rw [← hoth]
      refine sum_le_of_subset _ (lineProb_nonneg ψ _) _ (fun w => Corr A s D (k0, w)) ?_
      intro w hw
      simp only [mem_erase, mem_univ, and_true]
      constructor
      · rintro rfl; exact hw ((corr_iff A s D _).2 hcb)
      · rintro rfl; exact hw ((corr_iff A s D _).2 hca)
    calc _ ≤ dirMass ψ A D k0 * (2 / Fintype.card F) := mul_le_mul_of_nonneg_left this hdm
      _ = _ := mul_comm _ _
  · by_cases hQ : LegB.Qstar A k0 = 0
    · obtain ⟨hnorm, hp, -, -⟩ := LegB.line_isotropic ψ hψ h2 s k0 hQ (A := A) (D := D)
      have hq2 : (2 : ℝ) < Fintype.card F := by exact_mod_cast LegB.card_gt_two h2
      have hn0 : LegB.lineNorm (LegB.lineCoef ψ A D s k0) ≠ 0 := by rw [hnorm]; linarith
      have hsum := LegB.lineProb_sum ψ hψ _ hn0
      have : ∑ w, (if Corr A s D (k0, w) then 0 else LegB.lineProb ψ (LegB.lineCoef ψ A D s k0) w) ≤
          2 / Fintype.card F := by
        calc _ ≤ ∑ w ∈ univ.erase (-(k0 ⬝ᵥ s)), LegB.lineProb ψ (LegB.lineCoef ψ A D s k0) w := by
              refine sum_le_of_subset _ (lineProb_nonneg ψ _) _ (fun w => Corr A s D (k0, w)) ?_
              intro w hw
              simp only [mem_erase, mem_univ, and_true]
              rintro rfl
              exact hw ((corr_iff A s D _).2 (by simp [hQ]))
          _ = 1 - (Fintype.card F - 1) / Fintype.card F := by
              rw [← hp, ← hsum, sum_erase_eq_sub (mem_univ _)]
          _ ≤ 2 / Fintype.card F := by
              rw [show (1 : ℝ) - (Fintype.card F - 1) / Fintype.card F = 1 / Fintype.card F by field_simp; ring]
              exact div_le_div_of_nonneg_right (by norm_num) hq.le
      calc _ ≤ dirMass ψ A D k0 * (2 / Fintype.card F) := mul_le_mul_of_nonneg_left this hdm
        _ = _ := mul_comm _ _
    · have hns : ¬∃ y : F, y ^ 2 = D * LegB.Qstar A k0 := by
        rintro ⟨y, hy⟩
        refine hr ⟨y, ?_, hy⟩
        rintro rfl
        exact hQ ((mul_eq_zero.mp (by simpa using hy.symm)).resolve_left hD)
      rw [dirMass_eq_zero_of_nonsq ψ A D k0 hns]; simp

/-- (D4 (4)) A kept sample violates the equation with probability at most `2/q`. -/
theorem wrong_prob_le (hψ : ψ.IsPrimitive) (h2 : (2 : F) ≠ 0) (hD : D ≠ 0) :
    ∑ p, (if Corr A s D p then 0 else someProb ψ A s D p) ≤ 2 / Fintype.card F := by
  have hq : (0 : ℝ) < Fintype.card F := LegB.card_pos_real
  rw [Fintype.sum_prod_type]
  set c : ℝ := (LegB.nzCount A s D : ℝ) / (Fintype.card F : ℝ) ^ n with hc
  have hc1 : c ≤ 1 := by rw [hc, div_le_one (by positivity)]; exact nz_le A s D
  have hc0 : 0 ≤ c := by positivity
  have key : ∀ k0 : Fin n → F, ∑ w, (if Corr A s D (k0, w) then 0 else someProb ψ A s D (k0, w)) ≤
      if IsDir k0 then c * (2 / Fintype.card F) * dirMass ψ A D k0 else 0 := by
    intro k0
    by_cases h : IsDir k0
    · simp only [h, if_true]
      have e : ∀ w, (if Corr A s D (k0, w) then 0 else someProb ψ A s D (k0, w)) =
          c * dirMass ψ A D k0 * (if Corr A s D (k0, w) then 0 else LegB.lineProb ψ (LegB.lineCoef ψ A D s k0) w) := by
        intro w; by_cases hw : Corr A s D (k0, w) <;> simp [hw, someProb, h, hc]
      simp_rw [e]
      rw [← mul_sum, mul_assoc]
      have := wrong_line ψ A s D hψ h2 hD k0
      calc c * (dirMass ψ A D k0 * _) ≤ c * (2 / Fintype.card F * dirMass ψ A D k0) :=
            mul_le_mul_of_nonneg_left this hc0
        _ = _ := by ring
    · simp only [h, if_false]
      exact le_of_eq (sum_eq_zero fun w _ => by simp [someProb, h])
  calc _ ≤ ∑ k0 : Fin n → F, (if IsDir k0 then c * (2 / Fintype.card F) * dirMass ψ A D k0 else 0) :=
        sum_le_sum fun k0 _ => key k0
    _ = c * (2 / Fintype.card F) * ∑ k0 ∈ dirs n F, dirMass ψ A D k0 := by
        rw [mul_sum, dirs, sum_filter]
    _ = c * (2 / Fintype.card F) * (1 - 1 / LegB.normN ψ A D) := by rw [sum_dirMass]
    _ ≤ 2 / Fintype.card F := by
        have h1 := one_sub_inv_le_one ψ A D
        have h0 := one_sub_inv_nonneg ψ A D
        have : 0 ≤ 2 / (Fintype.card F : ℝ) := by positivity
        calc c * (2 / Fintype.card F) * (1 - 1 / LegB.normN ψ A D) ≤ 1 * (2 / Fintype.card F) * 1 :=
              mul_le_mul (mul_le_mul_of_nonneg_right hc1 this) h1 h0 (by positivity)
          _ = _ := by ring

/-! ### The linear system in the unknowns `(s, M)` -/

/-- Ambient space of the unknowns `(s', M')`. -/
abbrev Wsp (n : ℕ) (F : Type*) [Field F] := (Fin n → F) × Matrix (Fin n) (Fin n) F

/-- The linear form of a sample `(k₀, w)`: `(s', M') ↦ 2 w (k₀·s') + k₀ᵀ M' k₀`
(the left side of NOTES D4 (eq) minus the constant `w²`). -/
def ell (p : (Fin n → F) × F) : Wsp n F →ₗ[F] F where
  toFun v := 2 * p.2 * (p.1 ⬝ᵥ v.1) + p.1 ⬝ᵥ (v.2 *ᵥ p.1)
  map_add' v v' := by
    simp only [Prod.fst_add, Prod.snd_add, dotProduct_add, Matrix.add_mulVec]; ring
  map_smul' c v := by
    simp only [Prod.smul_fst, Prod.smul_snd, dotProduct_smul, Matrix.smul_mulVec, smul_eq_mul,
      RingHom.id_apply]; ring

theorem ell_apply (p : (Fin n → F) × F) (v : Wsp n F) :
    ell p v = 2 * p.2 * (p.1 ⬝ᵥ v.1) + p.1 ⬝ᵥ (v.2 *ᵥ p.1) := rfl

/-- Unknowns with symmetric matrix part. -/
def Usym (n : ℕ) (F : Type*) [Field F] : Submodule F (Wsp n F) where
  carrier := {v | v.2.IsSymm}
  add_mem' := by
    intro a b ha hb
    show (a.2 + b.2).IsSymm
    exact Matrix.IsSymm.add ha hb
  zero_mem' := Matrix.isSymm_zero
  smul_mem' := by
    intro c a ha
    show (c • a.2).IsSymm
    exact Matrix.IsSymm.smul ha c

theorem mem_Usym {v : Wsp n F} : v ∈ Usym n F ↔ v.2.IsSymm := Iff.rfl

/-- The true solution `(s, s sᵀ - D A⁻¹)`. -/
def uTrue : Wsp n F := (s, Mtrue A s D)

theorem uTrue_mem (hA : A.IsSymm) : uTrue A s D ∈ Usym n F := by
  rw [mem_Usym]
  show (Mtrue A s D).IsSymm
  unfold Mtrue
  refine Matrix.IsSymm.sub ?_ (Matrix.IsSymm.smul hA.inv D)
  ext i j; simp [Matrix.vecMulVec_apply, mul_comm]

theorem corr_iff_ell (p : (Fin n → F) × F) : Corr A s D p ↔ ell p (uTrue A s D) = -p.2 ^ 2 := by
  unfold Corr
  rw [ell_apply]
  show _ ↔ 2 * p.2 * (p.1 ⬝ᵥ s) + p.1 ⬝ᵥ (Mtrue A s D *ᵥ p.1) = _
  constructor <;> intro h <;> linear_combination h

end Model

section Drop

variable (ψ : AddChar F ℂ) {n : ℕ} (A : Matrix (Fin n) (Fin n) F) (s : Fin n → F) (D : F)

/-- A direction `k₀` is good for `v = (s', M')` if `Q*(k₀) ≠ 0`, `D Q*(k₀)` is a square, and
`k₀` is not in the cone `k₀·s' = 0, k₀ᵀ M' k₀ = 0` (NOTES D5). -/
def GoodDir (v : Wsp n F) (k0 : Fin n → F) : Prop :=
  LegB.Qstar A k0 ≠ 0 ∧ (∃ y : F, y ^ 2 = D * LegB.Qstar A k0) ∧
    ¬(k0 ⬝ᵥ v.1 = 0 ∧ k0 ⬝ᵥ (v.2 *ᵥ k0) = 0)

instance (v : Wsp n F) (k0 : Fin n → F) : Decidable (GoodDir A D v k0) := by unfold GoodDir; infer_instance

theorem goodDir_smul (v : Wsp n F) (k0 : Fin n → F) {l : F} (hl : l ≠ 0) :
    GoodDir A D v (l • k0) ↔ GoodDir A D v k0 := by
  unfold GoodDir
  rw [LegB.Qstar_smul]
  have hl2 : l ^ 2 ≠ 0 := pow_ne_zero 2 hl
  have e1 : (l • k0) ⬝ᵥ v.1 = l * (k0 ⬝ᵥ v.1) := by rw [smul_dotProduct, smul_eq_mul]
  have e2 : (l • k0) ⬝ᵥ (v.2 *ᵥ (l • k0)) = l ^ 2 * (k0 ⬝ᵥ (v.2 *ᵥ k0)) := by
    rw [Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul]; ring
  rw [e1, e2]
  have c1 : l ^ 2 * LegB.Qstar A k0 ≠ 0 ↔ LegB.Qstar A k0 ≠ 0 := by simp [hl2]
  have c2 : (∃ y : F, y ^ 2 = D * (l ^ 2 * LegB.Qstar A k0)) ↔ ∃ y : F, y ^ 2 = D * LegB.Qstar A k0 := by
    constructor
    · rintro ⟨y, hy⟩; exact ⟨y / l, by field_simp; linear_combination hy⟩
    · rintro ⟨y, hy⟩; exact ⟨l * y, by linear_combination l ^ 2 * hy⟩
  have c3 : (l * (k0 ⬝ᵥ v.1) = 0 ∧ l ^ 2 * (k0 ⬝ᵥ (v.2 *ᵥ k0)) = 0) ↔
      (k0 ⬝ᵥ v.1 = 0 ∧ k0 ⬝ᵥ (v.2 *ᵥ k0) = 0) := by simp [hl, hl2]
  rw [c1, c2, c3]

theorem good_line (hψ : ψ.IsPrimitive) (h2 : (2 : F) ≠ 0) (hD : D ≠ 0) (v : Wsp n F) (k0 : Fin n → F)
    (hk : GoodDir A D v k0) :
    ((Fintype.card F : ℝ) - 2) / (2 * Fintype.card F) ≤
      ∑ w, (if ell (k0, w) v = 0 then 0 else LegB.lineProb ψ (LegB.lineCoef ψ A D s k0) w) := by
  obtain ⟨hQ, ⟨y, hy⟩, hcone⟩ := hk
  have hy0 : y ≠ 0 := by
    rintro rfl
    exact mul_ne_zero hD hQ (by simpa using hy.symm)
  obtain ⟨hne, -, hpa, hpb, -, -, -⟩ := LegB.line_two_roots ψ hψ h2 s k0 hy hy0 (A := A) (D := D)
  have h4 : (2 : F) * 2 ≠ 0 := mul_ne_zero h2 h2
  have hab : ell (k0, y - k0 ⬝ᵥ s) v ≠ 0 ∨ ell (k0, -y - k0 ⬝ᵥ s) v ≠ 0 := by
    by_contra hcon
    push Not at hcon
    obtain ⟨ha, hb⟩ := hcon
    rw [ell_apply] at ha hb
    simp only at ha hb
    have h3 : (2 * 2 * y) * (k0 ⬝ᵥ v.1) = 0 := by linear_combination ha - hb
    have h5 : k0 ⬝ᵥ v.1 = 0 := by
      rcases mul_eq_zero.mp h3 with h | h
      · exact absurd h (mul_ne_zero h4 hy0)
      · exact h
    refine hcone ⟨h5, ?_⟩
    rw [h5] at ha
    simpa using ha
  have hnn : ∀ w, 0 ≤ (if ell (k0, w) v = 0 then 0 else LegB.lineProb ψ (LegB.lineCoef ψ A D s k0) w) :=
    fun w => by split_ifs; exact le_rfl; exact lineProb_nonneg ψ _ _
  rcases hab with h | h
  · calc _ = (if ell (k0, y - k0 ⬝ᵥ s) v = 0 then 0 else LegB.lineProb ψ (LegB.lineCoef ψ A D s k0) (y - k0 ⬝ᵥ s)) := by
          rw [if_neg h, hpa]
      _ ≤ _ := single_le_sum (fun w _ => hnn w) (mem_univ _)
  · calc _ = (if ell (k0, -y - k0 ⬝ᵥ s) v = 0 then 0 else LegB.lineProb ψ (LegB.lineCoef ψ A D s k0) (-y - k0 ⬝ᵥ s)) := by
          rw [if_neg h, hpb]
      _ ≤ _ := single_le_sum (fun w _ => hnn w) (mem_univ _)

end Drop

section Drop2

variable (χ : MulChar F ℂ) (hχ : χ ≠ 1) (hq : χ.IsQuadratic) (ψ : AddChar F ℂ) (hψ : ψ.IsPrimitive)
  (h2 : (2 : F) ≠ 0) {n : ℕ} (hn : Even n) (hn1 : 1 ≤ n) (A : Matrix (Fin n) (Fin n) F) (hA : A.IsSymm)
  (hdet : IsUnit A.det) {D : F} (hD : D ≠ 0) (s : Fin n → F)

include hχ hq hψ h2 hn hn1 hA hdet hD s in
theorem normN_ge_pow : (Fintype.card F : ℝ) ^ (n - 1) * ((Fintype.card F : ℝ) - 2) ≤ LegB.normN ψ A D := by
  have h := LegB.normN_ge χ hχ hq ψ hψ h2 hn A hA hdet hD s
  have hq0 : (0 : ℝ) < Fintype.card F := LegB.card_pos_real
  have : (Fintype.card F : ℝ) ^ n = (Fintype.card F : ℝ) ^ (n - 1) * Fintype.card F := by
    rw [← pow_succ]; congr 1; omega
  rw [this] at h
  have e : (Fintype.card F : ℝ) ^ (n - 1) * Fintype.card F - 2 * ((Fintype.card F : ℝ) ^ (n - 1) * Fintype.card F) / Fintype.card F =
      (Fintype.card F : ℝ) ^ (n - 1) * ((Fintype.card F : ℝ) - 2) := by field_simp
  rwa [e] at h

include hχ hq hψ h2 hn hn1 hA hdet hD s in
theorem mass_good (v : Wsp n F) (hv : v.2.IsSymm) (hv0 : v ≠ 0) :
    1 - 10 / ((Fintype.card F : ℝ) - 2) ≤ ∑ k0 ∈ dirs n F, (if GoodDir A D v k0 then dirMass ψ A D k0 else 0) := by
  have hq2 : (2 : ℝ) < Fintype.card F := by exact_mod_cast LegB.card_gt_two h2
  have hqn : (0 : ℝ) < (Fintype.card F : ℝ) ^ (n - 1) := by positivity
  have hN := normN_ge_pow χ hχ hq ψ hψ h2 hn hn1 A hA hdet hD s
  have hNpos := LegB.normN_pos ψ A (D := D)
  set N := LegB.normN ψ A D with hNdef
  set g : (Fin n → F) → ℝ := fun k => if GoodDir A D v k then LegB.probK ψ A D k else 0 with hg
  -- step 1: direction sum equals sum of g
  have h1 : ∑ k0 ∈ dirs n F, (if GoodDir A D v k0 then dirMass ψ A D k0 else 0) = ∑ k, g k := by
    have e1 : ∀ k0 ∈ dirs n F, (if GoodDir A D v k0 then dirMass ψ A D k0 else 0) =
        ∑ l ∈ univ.erase (0 : F), g (l • k0) := by
      intro k0 _
      unfold dirMass
      by_cases hk : GoodDir A D v k0
      · rw [if_pos hk]
        refine sum_congr rfl fun l hl => ?_
        simp only [hg, goodDir_smul A D v k0 (ne_of_mem_erase hl), hk, if_true]
      · rw [if_neg hk]
        refine (sum_eq_zero fun l hl => ?_).symm
        simp only [hg, goodDir_smul A D v k0 (ne_of_mem_erase hl), hk, if_false]
    rw [sum_congr rfl e1, sum_dirs g]
    have h0 : g 0 = 0 := by simp [hg, GoodDir, LegB.Qstar]
    rw [← sum_erase_add _ _ (mem_univ (0 : Fin n → F)), h0, add_zero]
  rw [h1]
  -- step 2: pointwise bound
  have hcone := LegendreRecon.rank_cone_bound h2 hn1 v.1 v.2 hv (by
    by_contra hcon; push Not at hcon; exact hv0 (Prod.ext hcon.1 hcon.2))
  have hiso := LegendreRecon.rank_cone_bound h2 hn1 (0 : Fin n → F) A⁻¹ hA.inv (Or.inr (by
    intro h0
    have : (A * A⁻¹) = 1 := Matrix.mul_nonsing_inv _ hdet
    rw [h0, Matrix.mul_zero] at this
    have hi := congrFun (congrFun this ⟨0, hn1⟩) ⟨0, hn1⟩
    simp at hi))
  have hcard_iso : ((univ.filter fun k : Fin n → F => LegB.Qstar A k = 0).card : ℝ) ≤ 2 * (Fintype.card F : ℝ) ^ (n - 1) := by
    have : (univ.filter fun k : Fin n → F => LegB.Qstar A k = 0) =
        univ.filter fun k : Fin n → F => k ⬝ᵥ (0 : Fin n → F) = 0 ∧ k ⬝ᵥ (A⁻¹ *ᵥ k) = 0 := by
      ext k; simp only [mem_filter, mem_univ, true_and, dotProduct_zero]; rfl
    rw [this]; exact_mod_cast hiso
  have hcard_cone : ((univ.filter fun k : Fin n → F => k ⬝ᵥ v.1 = 0 ∧ k ⬝ᵥ (v.2 *ᵥ k) = 0).card : ℝ) ≤
      2 * (Fintype.card F : ℝ) ^ (n - 1) := by exact_mod_cast hcone
  have hpt : ∀ k, LegB.probK ψ A D k ≤ g k + (if LegB.Qstar A k = 0 then 1 / N else 0) +
      (if (k ⬝ᵥ v.1 = 0 ∧ k ⬝ᵥ (v.2 *ᵥ k) = 0) then 4 / N else 0) := by
    intro k
    have a1 : 0 ≤ g k := by simp only [hg]; split_ifs; exact div_nonneg (Complex.normSq_nonneg _) hNpos.le; exact le_rfl
    have a2 : (0 : ℝ) ≤ (if LegB.Qstar A k = 0 then 1 / N else 0) := by split_ifs <;> positivity
    have a3 : (0 : ℝ) ≤ (if (k ⬝ᵥ v.1 = 0 ∧ k ⬝ᵥ (v.2 *ᵥ k) = 0) then 4 / N else 0) := by split_ifs <;> positivity
    by_cases hk : GoodDir A D v k
    · have : g k = LegB.probK ψ A D k := by simp [hg, hk]
      linarith
    · by_cases hQ : LegB.Qstar A k = 0
      · rw [LegB.probK_isotropic ψ A D k hQ]; simp only [hQ, if_true]; linarith
      · by_cases hc : (k ⬝ᵥ v.1 = 0 ∧ k ⬝ᵥ (v.2 *ᵥ k) = 0)
        · simp only [hc, and_self, if_true]
          have := LegB.probK_le ψ A (D := D) k
          linarith
        · have hns : ¬∃ y : F, y ^ 2 = D * LegB.Qstar A k := fun hy => hk ⟨hQ, hy, hc⟩
          rw [LegB.probK_nonsquare ψ A D k hns]; linarith
  have hsum := sum_le_sum (s := (univ : Finset (Fin n → F))) (fun k _ => hpt k)
  have hone : ∑ k, LegB.probK ψ A D k = 1 := by
    unfold LegB.probK; rw [← sum_div]; exact div_self hNpos.ne'
  have s1 : ∑ k : Fin n → F, (if LegB.Qstar A k = 0 then 1 / N else 0) =
      ((univ.filter fun k : Fin n → F => LegB.Qstar A k = 0).card : ℝ) * (1 / N) := by
    rw [← sum_filter, sum_const, nsmul_eq_mul]
  have s2 : ∑ k : Fin n → F, (if (k ⬝ᵥ v.1 = 0 ∧ k ⬝ᵥ (v.2 *ᵥ k) = 0) then 4 / N else 0) =
      ((univ.filter fun k : Fin n → F => k ⬝ᵥ v.1 = 0 ∧ k ⬝ᵥ (v.2 *ᵥ k) = 0).card : ℝ) * (4 / N) := by
    rw [← sum_filter, sum_const, nsmul_eq_mul]
  rw [hone, sum_add_distrib, sum_add_distrib, s1, s2] at hsum
  have hb1 : ((univ.filter fun k : Fin n → F => LegB.Qstar A k = 0).card : ℝ) * (1 / N) ≤
      2 * (Fintype.card F : ℝ) ^ (n - 1) * (1 / N) := mul_le_mul_of_nonneg_right hcard_iso (by positivity)
  have hb2 : ((univ.filter fun k : Fin n → F => k ⬝ᵥ v.1 = 0 ∧ k ⬝ᵥ (v.2 *ᵥ k) = 0).card : ℝ) * (4 / N) ≤
      2 * (Fintype.card F : ℝ) ^ (n - 1) * (4 / N) := mul_le_mul_of_nonneg_right hcard_cone (by positivity)
  have hfin : 10 * (Fintype.card F : ℝ) ^ (n - 1) / N ≤ 10 / ((Fintype.card F : ℝ) - 2) := by
    rw [div_le_div_iff₀ hNpos (by linarith)]
    nlinarith
  have : 10 * (Fintype.card F : ℝ) ^ (n - 1) / N = 2 * (Fintype.card F : ℝ) ^ (n - 1) * (1 / N) +
      2 * (Fintype.card F : ℝ) ^ (n - 1) * (4 / N) := by ring
  linarith

/-- Numerics of NOTES D5: for `q ≥ 62`, `(1 - 2/q)(1 - 10/(q-2))(q-2)/(2q) ≥ 1/4`. -/
theorem drop_numeric (q : ℝ) (hq : 62 ≤ q) :
    1 / 4 ≤ (1 - 2 / q) * (((q - 2) / (2 * q)) * (1 - 10 / (q - 2))) := by
  have h0 : 0 < q := by linarith
  have h1 : 0 < q - 2 := by linarith
  have e : (1 - 2 / q) * (((q - 2) / (2 * q)) * (1 - 10 / (q - 2))) = (q - 2) * (q - 12) / (2 * q ^ 2) := by
    field_simp; ring
  rw [e, div_le_div_iff₀ (by norm_num) (by positivity)]
  nlinarith

include hχ hq hψ h2 hn hn1 hA hdet hD s in
/-- (NOTES D5) Per-run drop probability: for every nonzero `v = (s', M')` with `M'` symmetric, a run outputs a
sample whose linear form is nonzero on `v` with probability at least `1/4`, for `q ≥ 62`. -/
theorem drop_prob (hq62 : (62 : ℝ) ≤ Fintype.card F) (v : Wsp n F) (hv : v.2.IsSymm) (hv0 : v ≠ 0) :
    1 / 4 ≤ ∑ p, (if ell p v = 0 then 0 else someProb ψ A s D p) := by
  have hq2 : (2 : ℝ) < Fintype.card F := by linarith
  have hq0 : (0 : ℝ) < Fintype.card F := by linarith
  set c : ℝ := (LegB.nzCount A s D : ℝ) / (Fintype.card F : ℝ) ^ n with hc
  have hc1 : 1 - 2 / (Fintype.card F : ℝ) ≤ c := by
    have h := LegB.normN_ge χ hχ hq ψ hψ h2 hn A hA hdet hD s
    rw [LegB.normN_eq_nzCount χ hχ hq ψ hψ h2 hn A hA hdet hD s] at h
    rw [hc, le_div_iff₀ (by positivity)]
    have : (1 - 2 / (Fintype.card F : ℝ)) * (Fintype.card F : ℝ) ^ n =
        (Fintype.card F : ℝ) ^ n - 2 * (Fintype.card F : ℝ) ^ n / Fintype.card F := by field_simp
    rw [this]; exact h
  have hc0 : 0 ≤ c := by positivity
  set K : ℝ := ((Fintype.card F : ℝ) - 2) / (2 * Fintype.card F) with hK
  have hK0 : 0 ≤ K := by rw [hK]; apply div_nonneg <;> linarith
  rw [Fintype.sum_prod_type]
  have key : ∀ k0 : Fin n → F, (if IsDir k0 then (if GoodDir A D v k0 then c * K * dirMass ψ A D k0 else 0) else 0) ≤
      ∑ w, (if ell (k0, w) v = 0 then 0 else someProb ψ A s D (k0, w)) := by
    intro k0
    by_cases hd : IsDir k0
    · simp only [hd, if_true]
      have e : ∀ w, (if ell (k0, w) v = 0 then 0 else someProb ψ A s D (k0, w)) =
          c * dirMass ψ A D k0 * (if ell (k0, w) v = 0 then 0 else LegB.lineProb ψ (LegB.lineCoef ψ A D s k0) w) := by
        intro w; by_cases hw : ell (k0, w) v = 0 <;> simp [hw, someProb, hd, hc]
      simp_rw [e]
      rw [← mul_sum]
      by_cases hg : GoodDir A D v k0
      · simp only [hg, if_true]
        have := good_line ψ A s D hψ h2 hD v k0 hg
        have hdm := dirMass_nonneg ψ A D k0
        calc c * K * dirMass ψ A D k0 = c * dirMass ψ A D k0 * K := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_left this (mul_nonneg hc0 hdm)
      · simp only [hg, if_false]
        exact mul_nonneg (mul_nonneg hc0 (dirMass_nonneg ψ A D k0))
          (sum_nonneg fun w _ => by split_ifs; exact le_rfl; exact lineProb_nonneg ψ _ _)
    · simp only [hd, if_false]
      exact sum_nonneg fun w _ => by split_ifs; exact le_rfl; exact someProb_nonneg ψ A s D _
  have h1 := sum_le_sum (s := (univ : Finset (Fin n → F))) (fun k0 _ => key k0)
  have h2' : ∑ k0 : Fin n → F, (if IsDir k0 then (if GoodDir A D v k0 then c * K * dirMass ψ A D k0 else 0) else 0) =
      c * K * ∑ k0 ∈ dirs n F, (if GoodDir A D v k0 then dirMass ψ A D k0 else 0) := by
    rw [dirs, sum_filter, mul_sum]
    refine sum_congr rfl fun k0 _ => ?_
    by_cases hd : IsDir k0 <;> by_cases hg : GoodDir A D v k0 <;> simp [hd, hg]
  have hm := mass_good χ hχ hq ψ hψ h2 hn hn1 A hA hdet hD s v hv hv0
  have hnum := drop_numeric (Fintype.card F) hq62
  have hcK : (1 - 2 / (Fintype.card F : ℝ)) * K ≤ c * K := mul_le_mul_of_nonneg_right hc1 hK0
  calc (1 : ℝ) / 4 ≤ (1 - 2 / (Fintype.card F : ℝ)) * (K * (1 - 10 / ((Fintype.card F : ℝ) - 2))) := hnum
    _ ≤ c * K * (1 - 10 / ((Fintype.card F : ℝ) - 2)) := by
        have h3 : 0 ≤ 1 - 10 / ((Fintype.card F : ℝ) - 2) := by
          rw [sub_nonneg, div_le_one (by linarith)]; linarith
        calc _ = ((1 - 2 / (Fintype.card F : ℝ)) * K) * (1 - 10 / ((Fintype.card F : ℝ) - 2)) := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_right hcK h3
    _ ≤ c * K * ∑ k0 ∈ dirs n F, (if GoodDir A D v k0 then dirMass ψ A D k0 else 0) :=
        mul_le_mul_of_nonneg_left hm (mul_nonneg hc0 hK0)
    _ = _ := h2'.symm
    _ ≤ _ := h1

end Drop2

/-! ### Independent runs -/

section Iid

variable {Ω : Type*} [Fintype Ω]

/-- Expectation of `g` (a function of the list of outcomes) under `m` independent runs with outcome
distribution `μ`: `Σ_{ω : Fin m → Ω} (∏ i, μ (ω i)) g (ω 0, …, ω (m-1))`. -/
def runsExp (μ : Ω → ℝ) (m : ℕ) (g : List Ω → ℝ) : ℝ :=
  ∑ ω : Fin m → Ω, (∏ i, μ (ω i)) * g (List.ofFn ω)

theorem runsExp_zero (μ : Ω → ℝ) (g : List Ω → ℝ) : runsExp μ 0 g = g [] := by
  simp [runsExp]

theorem runsExp_succ (μ : Ω → ℝ) (m : ℕ) (g : List Ω → ℝ) :
    runsExp μ (m + 1) g = ∑ x, μ x * runsExp μ m (fun l => g (x :: l)) := by
  unfold runsExp
  rw [← (Fin.consEquiv (fun _ : Fin (m + 1) => Ω)).sum_comp, Fintype.sum_prod_type]
  refine sum_congr rfl fun x _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun ω _ => ?_
  simp only [Fin.consEquiv, Equiv.coe_fn_mk, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ, List.ofFn_succ]
  ring

theorem runsExp_mono {μ : Ω → ℝ} (hμ : ∀ x, 0 ≤ μ x) (m : ℕ) {g g' : List Ω → ℝ}
    (h : ∀ l, l.length = m → g l ≤ g' l) : runsExp μ m g ≤ runsExp μ m g' := by
  unfold runsExp
  refine sum_le_sum fun ω _ => ?_
  exact mul_le_mul_of_nonneg_left (h _ (by simp)) (prod_nonneg fun i _ => hμ _)

theorem runsExp_add (μ : Ω → ℝ) (m : ℕ) (g g' : List Ω → ℝ) :
    runsExp μ m (fun l => g l + g' l) = runsExp μ m g + runsExp μ m g' := by
  unfold runsExp; rw [← sum_add_distrib]; exact sum_congr rfl fun _ _ => by ring

theorem runsExp_const_mul (μ : Ω → ℝ) (m : ℕ) (c : ℝ) (g : List Ω → ℝ) :
    runsExp μ m (fun l => c * g l) = c * runsExp μ m g := by
  unfold runsExp; rw [mul_sum]; exact sum_congr rfl fun _ _ => by ring

theorem runsExp_one {μ : Ω → ℝ} (h1 : ∑ x, μ x = 1) (m : ℕ) : runsExp μ m (fun _ => 1) = 1 := by
  induction m with
  | zero => simp [runsExp]
  | succ m ih => rw [runsExp_succ]; simp only [ih, mul_one]; exact h1

end Iid

/-! ### The solution space of the sampled equations and the rank potential -/

section Rank

variable {n : ℕ}

/-- Outcome of one run: a kept sample `(k₀, w)` or `none` (discarded run). -/
abbrev Outcome (n : ℕ) (F : Type*) [Field F] := Option ((Fin n → F) × F)

/-- The linear form of an outcome (zero for a discarded run). -/
def ellO : Outcome n F → Wsp n F →ₗ[F] F
  | some p => ell p
  | none => 0

/-- Solution space of the homogeneous system of the samples `l`, inside the symmetric unknowns. -/
def Vsol (l : List (Outcome n F)) : Submodule F (Wsp n F) :=
  Usym n F ⊓ ⨅ o ∈ l, LinearMap.ker (ellO o)

theorem mem_Vsol {l : List (Outcome n F)} {v : Wsp n F} :
    v ∈ Vsol l ↔ v.2.IsSymm ∧ ∀ o ∈ l, ellO o v = 0 := by
  simp [Vsol, Submodule.mem_inf, Submodule.mem_iInf, mem_Usym, LinearMap.mem_ker]

theorem Vsol_congr {l l' : List (Outcome n F)} (h : ∀ o, o ∈ l ↔ o ∈ l') : Vsol l = Vsol l' := by
  ext v; rw [mem_Vsol, mem_Vsol]; simp only [h]

theorem Vsol_cons_le (x : Outcome n F) (l : List (Outcome n F)) : Vsol (x :: l) ≤ Vsol l := by
  intro v hv
  rw [mem_Vsol] at hv ⊢
  exact ⟨hv.1, fun o ho => hv.2 o (List.mem_cons_of_mem _ ho)⟩

theorem Vsol_cons_lt (x : Outcome n F) (l : List (Outcome n F)) {v : Wsp n F} (hv : v ∈ Vsol l)
    (hx : ellO x v ≠ 0) : Vsol (x :: l) < Vsol l := by
  refine lt_of_le_of_ne (Vsol_cons_le x l) fun h => ?_
  have : v ∈ Vsol (x :: l) := by rw [h]; exact hv
  rw [mem_Vsol] at this
  exact hx (this.2 x (List.mem_cons_self))

/-- The potential `2^{dim V} (8/7)^{|l|}` (zero when `V = 0`). -/
def pot (l : List (Outcome n F)) : ℝ :=
  if 0 < Module.finrank F (Vsol l) then (2 : ℝ) ^ Module.finrank F (Vsol l) * (8 / 7 : ℝ) ^ l.length else 0

theorem pot_nonneg (l : List (Outcome n F)) : 0 ≤ pot l := by
  unfold pot; split_ifs <;> positivity

theorem pot_perm (x : Outcome n F) (l l0 : List (Outcome n F)) : pot (x :: (l ++ l0)) = pot (l ++ x :: l0) := by
  unfold pot
  rw [Vsol_congr (l' := l ++ x :: l0) (by intro o; simp only [List.mem_cons, List.mem_append]; tauto)]
  simp only [List.length_cons, List.length_append]
  congr 3

/-- One step of the supermartingale: if every nonzero symmetric `v` is hit by a fresh outcome with
probability at least `1/4`, the expected potential does not increase. -/
theorem pot_step (μ : Outcome n F → ℝ) (hμ0 : ∀ x, 0 ≤ μ x) (hμ1 : ∑ x, μ x = 1)
    (hdrop : ∀ v : Wsp n F, v.2.IsSymm → v ≠ 0 → 1 / 4 ≤ ∑ x, (if ellO x v = 0 then 0 else μ x))
    (l : List (Outcome n F)) : ∑ x, μ x * pot (x :: l) ≤ pot l := by
  by_cases hpos : 0 < Module.finrank F (Vsol l)
  · have hne : Vsol l ≠ ⊥ := by
      intro h; rw [h] at hpos; simp at hpos
    obtain ⟨v, hv, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
    have hvl := (mem_Vsol.1 hv)
    set f := Module.finrank F (Vsol l) with hf
    set T : ℝ := (2 : ℝ) ^ f * (8 / 7 : ℝ) ^ (l.length + 1) with hT
    have hT0 : 0 ≤ T := by positivity
    have hpt : ∀ x, pot (x :: l) ≤ (if ellO x v = 0 then 1 else 1 / 2) * T := by
      intro x
      have hle : Module.finrank F (Vsol (x :: l)) ≤ f := Submodule.finrank_mono (Vsol_cons_le x l)
      unfold pot
      by_cases hx : ellO x v = 0
      · simp only [hx, if_true, one_mul]
        split_ifs with h
        · rw [hT]; simp only [List.length_cons]
          exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hle) (by positivity)
        · exact hT0
      · simp only [hx, if_false]
        split_ifs with h
        · have hlt := Submodule.finrank_lt_finrank_of_lt (Vsol_cons_lt x l hv hx)
          have : (2 : ℝ) ^ Module.finrank F (Vsol (x :: l)) * 2 ≤ (2 : ℝ) ^ f := by
            rw [← pow_succ]; exact pow_le_pow_right₀ (by norm_num) hlt
          rw [hT]; simp only [List.length_cons]
          nlinarith [pow_pos (by norm_num : (0 : ℝ) < 8 / 7) (l.length + 1), pow_pos (by norm_num : (0 : ℝ) < 2) (Module.finrank F (Vsol (x :: l)))]
        · exact mul_nonneg (by norm_num) hT0
    have hd := hdrop v hvl.1 hv0
    calc ∑ x, μ x * pot (x :: l) ≤ ∑ x, μ x * ((if ellO x v = 0 then 1 else 1 / 2) * T) :=
          sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (hpt x) (hμ0 x)
      _ = T * (∑ x, μ x - (1 / 2) * ∑ x, (if ellO x v = 0 then 0 else μ x)) := by
          have e : ∀ x, μ x * ((if ellO x v = 0 then 1 else 1 / 2) * T) =
              T * (μ x - (1 / 2) * (if ellO x v = 0 then 0 else μ x)) := by
            intro x; split_ifs <;> ring
          simp_rw [e]
          rw [← mul_sum, sum_sub_distrib, ← mul_sum]
      _ ≤ T * (1 - 1 / 8) := by
          rw [hμ1]; exact mul_le_mul_of_nonneg_left (by linarith) hT0
      _ = pot l := by
          unfold pot; rw [if_pos hpos, hT]; rw [pow_succ]; ring
  · have h0 : Module.finrank F (Vsol l) = 0 := by omega
    have : ∀ x, pot (x :: l) = 0 := by
      intro x
      have hle : Module.finrank F (Vsol (x :: l)) ≤ Module.finrank F (Vsol l) :=
        Submodule.finrank_mono (Vsol_cons_le x l)
      unfold pot; rw [if_neg (by omega)]
    simp only [this, mul_zero, sum_const_zero]
    unfold pot; rw [if_neg hpos]

theorem pot_claim (μ : Outcome n F → ℝ) (hμ0 : ∀ x, 0 ≤ μ x) (hμ1 : ∑ x, μ x = 1)
    (hdrop : ∀ v : Wsp n F, v.2.IsSymm → v ≠ 0 → 1 / 4 ≤ ∑ x, (if ellO x v = 0 then 0 else μ x))
    (m : ℕ) : ∀ l0 : List (Outcome n F), runsExp μ m (fun l => pot (l ++ l0)) ≤ pot l0 := by
  induction m with
  | zero => intro l0; rw [runsExp_zero]; simp
  | succ m ih =>
    intro l0
    rw [runsExp_succ]
    calc _ ≤ ∑ x, μ x * pot (x :: l0) := by
          refine sum_le_sum fun x _ => mul_le_mul_of_nonneg_left ?_ (hμ0 x)
          have e : (fun l : List (Outcome n F) => pot ((x :: l) ++ l0)) = fun l => pot (l ++ x :: l0) := by
            funext l; rw [List.cons_append]; exact pot_perm x l l0
          rw [e]; exact ih (x :: l0)
      _ ≤ pot l0 := pot_step μ hμ0 hμ1 hdrop l0

end Rank

/-! ### Correctness of the recovered data -/

section Output

variable {n : ℕ} (A : Matrix (Fin n) (Fin n) F) (s : Fin n → F) (D : F)

/-- A discarded run is never wrong; a kept sample is correct if it satisfies the equation (D4 (eq)). -/
def CorrO : Outcome n F → Prop
  | some p => Corr A s D p
  | none => True

instance (o : Outcome n F) : Decidable (CorrO A s D o) := by
  cases o <;> simp only [CorrO] <;> infer_instance

/-- The sampled equation of an outcome: `2 w (k₀·s') + k₀ᵀ M' k₀ = -w²`. -/
def EqO : Outcome n F → Wsp n F → Prop
  | some p, u => ell p u = -p.2 ^ 2
  | none, _ => True

/-- The unknowns `(s', M')` (symmetric `M'`) satisfying all sampled equations. -/
def eqSol (l : List (Outcome n F)) : Set (Wsp n F) := {u | u.2.IsSymm ∧ ∀ o ∈ l, EqO o u}

/-- The classical linear solve: the unique solution of the sampled equations, if it is unique. -/
def recover (l : List (Outcome n F)) : Option (Wsp n F) := by
  classical exact if h : ∃! u, u ∈ eqSol l then some h.choose else none

theorem recover_eq (hA : A.IsSymm) {l : List (Outcome n F)} (hcorr : ∀ o ∈ l, CorrO A s D o)
    (hV : Vsol l = ⊥) : recover l = some (uTrue A s D) := by
  classical
  have hmem : uTrue A s D ∈ eqSol l := by
    refine ⟨(mem_Usym).1 (uTrue_mem A s D hA), fun o ho => ?_⟩
    cases o with
    | none => trivial
    | some p => exact (corr_iff_ell A s D p).1 (hcorr _ ho)
  have huniq : ∀ u ∈ eqSol l, u = uTrue A s D := by
    intro u hu
    have : u - uTrue A s D ∈ Vsol l := by
      rw [mem_Vsol]
      refine ⟨Matrix.IsSymm.sub hu.1 ((mem_Usym).1 (uTrue_mem A s D hA)) |> fun h => ?_, fun o ho => ?_⟩
      · exact h
      · cases o with
        | none => simp [ellO]
        | some p =>
          have h1 : ell p u = -p.2 ^ 2 := hu.2 _ ho
          have h2 : ell p (uTrue A s D) = -p.2 ^ 2 := hmem.2 _ ho
          simp only [ellO, map_sub, h1, h2, sub_self]
    rw [hV] at this
    exact sub_eq_zero.1 (by simpa using this)
  have hex : ∃! u, u ∈ eqSol l := ⟨uTrue A s D, hmem, fun u hu => huniq u hu⟩
  unfold recover
  rw [dif_pos hex]
  congr 1
  exact huniq _ hex.choose_spec.1

/-- The output `f̂(x) = c ((x + s')ᵀ B⁻¹ (x + s') - 1)` with `B = s' s'ᵀ - M'` (NOTES D6). -/
def fhat (u : Wsp n F) (c : F) (x : Fin n → F) : F :=
  c * (((x + u.1) ⬝ᵥ ((Matrix.vecMulVec u.1 u.1 - u.2)⁻¹ *ᵥ (x + u.1))) - 1)

/-- A run of the algorithm is good if the linear solve returns `(s, s sᵀ - D A⁻¹)` and the output
`f̂`, built with any `c ≠ 0` with `χ(c) = χ(-1) χ(f(-s))` (one classical query: `f(-s) = -D`), satisfies
`χ(f̂(x)) = χ(f(x))` for every `x`. -/
def Good (χ : MulChar F ℂ) (l : List (Outcome n F)) : Prop :=
  recover l = some (uTrue A s D) ∧
    ∀ c : F, c ≠ 0 → χ c = χ (-1) * χ (LegB.fval A s D (-s)) →
      ∀ x : Fin n → F, χ (fhat (uTrue A s D) c x) = χ (LegB.fval A s D x)

noncomputable instance (χ : MulChar F ℂ) (l : List (Outcome n F)) : Decidable (Good A s D χ l) :=
  Classical.propDecidable _

theorem output_good (χ : MulChar F ℂ) (hq : χ.IsQuadratic) (hdet : IsUnit A.det) (hD : D ≠ 0) :
    ∀ c : F, c ≠ 0 → χ c = χ (-1) * χ (LegB.fval A s D (-s)) →
      ∀ x : Fin n → F, χ (fhat (uTrue A s D) c x) = χ (LegB.fval A s D x) := by
  intro c hc hcq x
  have hf : LegB.fval A s D (-s) = -D := by
    unfold LegB.fval; simp
  have hcD : χ c = χ D := by
    rw [hcq, hf, show -D = (-1) * D by ring, map_mul, ← mul_assoc,
      LegendreRecon.chi_mul_self χ hq (by simp : (-1 : F) ≠ 0), one_mul]
  have hB : Matrix.vecMulVec s s - Mtrue A s D = D • A⁻¹ := by unfold Mtrue; abel
  unfold fhat uTrue
  simp only
  rw [hB]
  exact LegendreRecon.output_equiv χ hq A hdet hD c hc hcD s x

theorem good_of (χ : MulChar F ℂ) (hq : χ.IsQuadratic) (hA : A.IsSymm) (hdet : IsUnit A.det) (hD : D ≠ 0)
    {l : List (Outcome n F)} (hcorr : ∀ o ∈ l, CorrO A s D o) (hV : Vsol l = ⊥) : Good A s D χ l :=
  ⟨recover_eq A s D hA hcorr hV, output_good A s D χ hq hdet hD⟩

/-- Indicator that some outcome in the list is a wrong sample. -/
def anyWrong (l : List (Outcome n F)) : ℝ := if ∃ o ∈ l, ¬ CorrO A s D o then 1 else 0

theorem anyWrong_cons (x : Outcome n F) (l : List (Outcome n F)) :
    anyWrong A s D (x :: l) ≤ anyWrong A s D l + (if CorrO A s D x then 0 else 1) := by
  unfold anyWrong
  by_cases h : ∃ o ∈ l, ¬ CorrO A s D o
  · have h' : ∃ o ∈ x :: l, ¬ CorrO A s D o := by
      obtain ⟨o, ho, hc⟩ := h; exact ⟨o, List.mem_cons_of_mem _ ho, hc⟩
    simp only [h, h', if_true]; split_ifs <;> norm_num
  · by_cases hx : CorrO A s D x
    · have h' : ¬ ∃ o ∈ x :: l, ¬ CorrO A s D o := by
        rintro ⟨o, ho, hc⟩
        rcases List.mem_cons.1 ho with rfl | ho
        · exact hc hx
        · exact h ⟨o, ho, hc⟩
      simp [h, h', hx]
    · have h' : ∃ o ∈ x :: l, ¬ CorrO A s D o := ⟨x, List.mem_cons_self, hx⟩
      simp [h, h', hx]

theorem wrong_union (μ : Outcome n F → ℝ) (hμ0 : ∀ x, 0 ≤ μ x) (hμ1 : ∑ x, μ x = 1) (ε : ℝ)
    (hw : ∑ x, (if CorrO A s D x then 0 else μ x) ≤ ε) (m : ℕ) :
    runsExp μ m (anyWrong A s D) ≤ m * ε := by
  induction m with
  | zero => simp [runsExp_zero, anyWrong]
  | succ m ih =>
    rw [runsExp_succ]
    have hx : ∀ x, runsExp μ m (fun l => anyWrong A s D (x :: l)) ≤
        runsExp μ m (anyWrong A s D) + (if CorrO A s D x then 0 else 1) := by
      intro x
      calc runsExp μ m (fun l => anyWrong A s D (x :: l))
          ≤ runsExp μ m (fun l => anyWrong A s D l + (if CorrO A s D x then 0 else 1) * 1) :=
            runsExp_mono hμ0 m fun l _ => by simpa using anyWrong_cons A s D x l
        _ = runsExp μ m (anyWrong A s D) + (if CorrO A s D x then 0 else 1) * 1 := by
            rw [runsExp_add, runsExp_const_mul μ m _ (fun _ => 1), runsExp_one hμ1]
        _ = _ := by ring
    calc _ ≤ ∑ x, μ x * (runsExp μ m (anyWrong A s D) + (if CorrO A s D x then 0 else 1)) :=
          sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (hx x) (hμ0 x)
      _ = runsExp μ m (anyWrong A s D) * ∑ x, μ x + ∑ x, (if CorrO A s D x then 0 else μ x) := by
          rw [mul_sum, ← sum_add_distrib]
          refine sum_congr rfl fun x _ => ?_
          split_ifs <;> ring
      _ ≤ m * ε + ε := by rw [hμ1, mul_one]; linarith
      _ = _ := by push_cast; ring

end Output

/-! ### Number of unknowns -/

section Dim

variable (n : ℕ)

/-- The number of unknowns of NOTES D4: `d = n + n (n+1) / 2` (the vector `s` and the upper triangle of `M`). -/
def numUnknowns (n : ℕ) : ℕ := n + n * (n + 1) / 2

theorem card_upper : Fintype.card {p : Fin n × Fin n // p.1 ≤ p.2} = n * (n + 1) / 2 := by
  rw [← Fintype.card_congr (Sym2.sortEquiv (α := Fin n)), Sym2.card, Fintype.card_fin,
    Nat.choose_two_right]
  simp only [Nat.add_sub_cancel]
  rw [mul_comm]

/-- The space of unknowns `(s, M)` with `M` symmetric has dimension at most `d = n + n(n+1)/2`. -/
theorem finrank_Usym_le : Module.finrank F (Usym n F) ≤ numUnknowns n := by
  let φ : Usym n F →ₗ[F] (Fin n → F) × ({p : Fin n × Fin n // p.1 ≤ p.2} → F) :=
    { toFun := fun u => (u.1.1, fun t => u.1.2 t.1.1 t.1.2)
      map_add' := fun u v => by ext <;> simp
      map_smul' := fun c u => by ext <;> simp }
  have hinj : Function.Injective φ := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro u hu
    have h1 : u.1.1 = 0 := congrArg Prod.fst hu
    have h2 : ∀ t : {p : Fin n × Fin n // p.1 ≤ p.2}, u.1.2 t.1.1 t.1.2 = 0 := fun t => congrFun (congrArg Prod.snd hu) t
    have hs : u.1.2.IsSymm := u.2
    apply Subtype.ext
    refine Prod.ext h1 ?_
    ext i j
    rcases le_total i j with h | h
    · exact h2 ⟨(i, j), h⟩
    · have := h2 ⟨(j, i), h⟩
      have e : u.1.2 j i = u.1.2 i j := by
        have := congrFun (congrFun hs i) j
        simpa [Matrix.transpose_apply] using this
      simpa [e] using this
  have := LinearMap.finrank_le_finrank_of_injective hinj
  simp only [Module.finrank_prod, Module.finrank_fintype_fun_eq_card, Fintype.card_fin, card_upper] at this
  exact this

end Dim

/-! ### The failure probability of `M` runs, n even -/

section Even

variable (χ : MulChar F ℂ) (hχ : χ ≠ 1) (hq : χ.IsQuadratic) (ψ : AddChar F ℂ) (hψ : ψ.IsPrimitive)
  (h2 : (2 : F) ≠ 0) {n : ℕ} (hn : Even n) (hn2 : 2 ≤ n) (A : Matrix (Fin n) (Fin n) F) (hA : A.IsSymm)
  (hdet : IsUnit A.det) {D : F} (hD : D ≠ 0) (s : Fin n → F)

include hχ hq hψ h2 hn hn2 hA hdet hD in
/-- **Theorem 3, n even, failure bound.** Over `M` independent runs, with `q ≥ 62` and
`M ≥ 8 d + 16 ln(1/δ)`, `d = n + n(n+1)/2`, the algorithm fails with probability at most `δ + 2M/q`. -/
theorem even_failure (hq62 : (62 : ℝ) ≤ Fintype.card F) (δ : ℝ) (hδ : 0 < δ) (hδ1 : δ ≤ 1) (M : ℕ)
    (hM : 8 * (numUnknowns n : ℝ) + 16 * Real.log (1 / δ) ≤ M) :
    runsExp (runProb ψ A s D) M (fun l => if Good A s D χ l then 0 else 1) ≤ δ + 2 * M / Fintype.card F := by
  have hn1 : 1 ≤ n := by omega
  have hq0 : (0 : ℝ) < Fintype.card F := by linarith
  set μ : Outcome n F → ℝ := runProb ψ A s D with hμ
  have hμ0 : ∀ x, 0 ≤ μ x := runProb_nonneg ψ A s D hψ
  have hμ1 : ∑ x, μ x = 1 := runProb_sum ψ A s D hψ
  have hdrop : ∀ v : Wsp n F, v.2.IsSymm → v ≠ 0 → 1 / 4 ≤ ∑ x, (if ellO x v = 0 then 0 else μ x) := by
    intro v hv hv0
    rw [Fintype.sum_option]
    simpa [ellO, hμ, runProb] using drop_prob χ hχ hq ψ hψ h2 hn hn1 A hA hdet hD s hq62 v hv hv0
  have hw : ∑ x, (if CorrO A s D x then 0 else μ x) ≤ 2 / Fintype.card F := by
    rw [Fintype.sum_option]
    simpa [CorrO, hμ, runProb] using wrong_prob_le ψ A s D hψ h2 hD
  -- pointwise decomposition of the failure indicator
  have hpt : ∀ l : List (Outcome n F), (if Good A s D χ l then (0 : ℝ) else 1) ≤
      anyWrong A s D l + (if 0 < Module.finrank F (Vsol l) then 1 else 0) := by
    intro l
    by_cases hg : Good A s D χ l
    · rw [if_pos hg]
      have : 0 ≤ anyWrong A s D l := by unfold anyWrong; split_ifs <;> norm_num
      have : (0 : ℝ) ≤ (if 0 < Module.finrank F (Vsol l) then 1 else 0) := by split_ifs <;> norm_num
      linarith
    · rw [if_neg hg]
      by_contra hcon
      push Not at hcon
      have haw : 0 ≤ anyWrong A s D l := by unfold anyWrong; split_ifs <;> norm_num
      have hi0 : (0 : ℝ) ≤ (if 0 < Module.finrank F (Vsol l) then 1 else 0) := by split_ifs <;> norm_num
      have h1 : ¬ ∃ o ∈ l, ¬ CorrO A s D o := by
        intro h
        have : anyWrong A s D l = 1 := by unfold anyWrong; rw [if_pos h]
        linarith
      have h2' : ¬ 0 < Module.finrank F (Vsol l) := by
        intro h; rw [if_pos h] at hcon; linarith
      push Not at h1
      exact hg (good_of A s D χ hq hA hdet hD h1 (Submodule.finrank_eq_zero.1 (by omega)))
  have hA1 := wrong_union A s D μ hμ0 hμ1 (2 / Fintype.card F) hw M
  -- Markov / supermartingale part
  set ind : List (Outcome n F) → ℝ := fun l => if 0 < Module.finrank F (Vsol l) then 1 else 0 with hind
  have hind_le : ∀ l : List (Outcome n F), l.length = M →
      ind l ≤ (1 / 2 * (7 / 8 : ℝ) ^ M) * pot l := by
    intro l hl
    unfold pot
    by_cases hp : 0 < Module.finrank F (Vsol l)
    · simp only [hind, hp, if_true, hl]
      have h8 : (7 / 8 : ℝ) ^ M * (8 / 7 : ℝ) ^ M = 1 := by rw [← mul_pow]; norm_num
      have h2f : (2 : ℝ) ≤ (2 : ℝ) ^ Module.finrank F (Vsol l) := by
        calc (2 : ℝ) = 2 ^ 1 := by norm_num
          _ ≤ _ := pow_le_pow_right₀ (by norm_num) hp
      have e : (1 / 2 * (7 / 8 : ℝ) ^ M) * ((2 : ℝ) ^ Module.finrank F (Vsol l) * (8 / 7 : ℝ) ^ M) =
          1 / 2 * (2 : ℝ) ^ Module.finrank F (Vsol l) * ((7 / 8 : ℝ) ^ M * (8 / 7 : ℝ) ^ M) := by ring
      rw [e, h8]; linarith
    · simp only [hind, hp, if_false]; positivity
  have hS : runsExp μ M ind ≤ (1 / 2 * (7 / 8 : ℝ) ^ M) * (2 : ℝ) ^ Module.finrank F (Usym n F) := by
    calc runsExp μ M ind ≤ runsExp μ M (fun l => (1 / 2 * (7 / 8 : ℝ) ^ M) * pot l) :=
          runsExp_mono hμ0 M hind_le
      _ = (1 / 2 * (7 / 8 : ℝ) ^ M) * runsExp μ M pot := runsExp_const_mul μ M _ pot
      _ ≤ (1 / 2 * (7 / 8 : ℝ) ^ M) * pot [] := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          have := pot_claim μ hμ0 hμ1 hdrop M []
          simpa using this
      _ ≤ _ := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          unfold pot
          have hV : Vsol ([] : List (Outcome n F)) = Usym n F := by
            ext v; rw [mem_Vsol]; simp [mem_Usym]
          rw [hV]; simp only [List.length_nil, pow_zero, mul_one]
          split_ifs
          · exact le_rfl
          · positivity
  have hd := finrank_Usym_le (F := F) n
  have hnum := LegendreRecon.markov_chernoff_numeric (numUnknowns n) δ hδ hδ1 M hM
  have hpow : (2 : ℝ) ^ Module.finrank F (Usym n F) ≤ (2 : ℝ) ^ numUnknowns n :=
    pow_le_pow_right₀ (by norm_num) hd
  calc runsExp μ M (fun l => if Good A s D χ l then 0 else 1)
      ≤ runsExp μ M (fun l => anyWrong A s D l + ind l) := runsExp_mono hμ0 M fun l _ => hpt l
    _ = runsExp μ M (anyWrong A s D) + runsExp μ M ind := runsExp_add μ M _ _
    _ ≤ M * (2 / Fintype.card F) + (1 / 2 * (7 / 8 : ℝ) ^ M) * (2 : ℝ) ^ numUnknowns n := by
        have : (1 / 2 * (7 / 8 : ℝ) ^ M) * (2 : ℝ) ^ Module.finrank F (Usym n F) ≤
            (1 / 2 * (7 / 8 : ℝ) ^ M) * (2 : ℝ) ^ numUnknowns n :=
          mul_le_mul_of_nonneg_left hpow (by positivity)
        linarith
    _ ≤ M * (2 / Fintype.card F) + δ := by
        have : (1 / 2 * (7 / 8 : ℝ) ^ M) * (2 : ℝ) ^ numUnknowns n ≤ (2 : ℝ) ^ numUnknowns n * (7 / 8 : ℝ) ^ M := by
          have : 0 ≤ (2 : ℝ) ^ numUnknowns n * (7 / 8 : ℝ) ^ M := by positivity
          nlinarith
        linarith
    _ = _ := by ring

end Even

end LegModel
