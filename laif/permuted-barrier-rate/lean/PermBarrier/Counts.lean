import Mathlib

/-!
# Moments of the type counts
-/

open MeasureTheory

namespace PermBarrier

/-- The law of `N` independent uniform types. -/
noncomputable def typeLaw (N M : ℕ) : Measure (Fin N → Fin M) :=
  Measure.pi fun _ => ProbabilityTheory.uniformOn (Set.univ : Set (Fin M))

/-- The number of neurons of type `j`: one plus the number of `T i` equal to `j`. -/
def cnt {N M : ℕ} (T : Fin N → Fin M) (j : Fin M) : ℕ := 1 + (Finset.univ.filter fun i => T i = j).card

/-- The average of a function on a finite type. -/
private noncomputable def av {α : Type*} [Fintype α] (f : α → ℝ) : ℝ := (∑ x, f x) / Fintype.card α

section Av

variable {α β : Type*} [Fintype α] [Fintype β]

private lemma av_add (f g : α → ℝ) : av (fun x => f x + g x) = av f + av g := by
  simp only [av, Finset.sum_add_distrib, add_div]

private lemma av_sub (f g : α → ℝ) : av (fun x => f x - g x) = av f - av g := by
  simp only [av, Finset.sum_sub_distrib, sub_div]

private lemma av_const_mul (c : ℝ) (f : α → ℝ) : av (fun x => c * f x) = c * av f := by
  simp only [av, ← Finset.mul_sum, mul_div_assoc]

private lemma av_mul_const (c : ℝ) (f : α → ℝ) : av (fun x => f x * c) = av f * c := by
  simp only [av, ← Finset.sum_mul, div_mul_eq_mul_div]

private lemma av_const [Nonempty α] (c : ℝ) : av (fun _ : α => c) = c := by
  have : (Fintype.card α : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  simp [av, this]

private lemma av_mono {f g : α → ℝ} (h : ∀ x, f x ≤ g x) : av f ≤ av g :=
  div_le_div_of_nonneg_right (Finset.sum_le_sum fun x _ => h x) (Nat.cast_nonneg _)

private lemma av_equiv (e : β ≃ α) (f : α → ℝ) : av (fun x => f (e x)) = av f := by
  simp only [av, Fintype.card_congr e, Equiv.sum_comp e f]

private lemma av_prod (f : α × β → ℝ) : av f = av fun a => av fun b => f (a, b) := by
  simp only [av, Fintype.sum_prod_type, Fintype.card_prod, Nat.cast_mul, ← Finset.sum_div,
    div_div, mul_comm]

private lemma av_succ (N : ℕ) (f : (Fin (N + 1) → α) → ℝ) :
    av f = av fun a => av fun T : Fin N → α => f (Fin.cons a T) := by
  rw [← av_equiv (Fin.consEquiv fun _ => α) f, av_prod]
  rfl

variable [Nonempty α] {g : α → ℝ}

private lemma av_sum_one (hg : av g = 0) (N : ℕ) : av (fun T : Fin N → α => ∑ i, g (T i)) = 0 := by
  induction N with
  | zero => simp [av]
  | succ N ih =>
    rw [av_succ]
    simp only [Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, av_add, av_const, ih, hg, add_zero]

private lemma av_sum_two (hg : av g = 0) (N : ℕ) :
    av (fun T : Fin N → α => (∑ i, g (T i)) ^ 2) = N * av (fun a => g a ^ 2) := by
  induction N with
  | zero => simp [av]
  | succ N ih =>
    rw [av_succ]
    have h : ∀ a, av (fun T : Fin N → α => (∑ i, g (Fin.cons (α := fun _ => α) a T i)) ^ 2)
        = g a ^ 2 + N * av (fun a => g a ^ 2) := by
      intro a
      have e : ∀ T : Fin N → α, (∑ i, g (Fin.cons (α := fun _ => α) a T i)) ^ 2
          = g a ^ 2 + 2 * g a * (∑ i, g (T i)) + (∑ i, g (T i)) ^ 2 := by
        intro T
        simp only [Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ]
        ring
      simp only [e, av_add, av_const, av_const_mul, av_sum_one hg, ih, mul_zero, add_zero]
    simp only [h, av_add, av_const]
    push_cast
    ring

private lemma av_sum_four (hg : av g = 0) (h1 : ∀ a, |g a| ≤ 1) (N : ℕ) :
    av (fun T : Fin N → α => (∑ i, g (T i)) ^ 4)
      ≤ N * av (fun a => g a ^ 2) + 3 * (N * av (fun a => g a ^ 2)) ^ 2 := by
  set q := av (fun a => g a ^ 2) with hq
  have h4 : av (fun a => g a ^ 4) ≤ q := by
    refine av_mono fun a => ?_
    have : g a ^ 2 ≤ 1 := (sq_le_one_iff_abs_le_one _).2 (h1 a)
    nlinarith [sq_nonneg (g a)]
  induction N with
  | zero => simp [av]
  | succ N ih =>
    rw [av_succ]
    set m := av (fun T : Fin N → α => (∑ i, g (T i)) ^ 4) with hm
    set c := av (fun T : Fin N → α => (∑ i, g (T i)) ^ 3) with hc
    have h : ∀ a, av (fun T : Fin N → α => (∑ i, g (Fin.cons (α := fun _ => α) a T i)) ^ 4)
        = g a ^ 4 + 6 * (N * q) * g a ^ 2 + 4 * c * g a + m := by
      intro a
      have e : ∀ T : Fin N → α, (∑ i, g (Fin.cons (α := fun _ => α) a T i)) ^ 4
          = g a ^ 4 + 4 * g a ^ 3 * (∑ i, g (T i)) + 6 * g a ^ 2 * (∑ i, g (T i)) ^ 2
            + 4 * g a * (∑ i, g (T i)) ^ 3 + (∑ i, g (T i)) ^ 4 := by
        intro T
        simp only [Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ]
        ring
      simp only [e, av_add, av_const, av_const_mul, av_sum_one hg, av_sum_two hg, ← hq, ← hm,
        ← hc]
      ring
    simp only [h, av_add, av_const, av_const_mul, hg, ← hq]
    have hq0 : 0 ≤ q := by
      have : av (fun _ : α => (0 : ℝ)) ≤ q := av_mono fun a => sq_nonneg (g a)
      rwa [av_const] at this
    push_cast
    nlinarith [sq_nonneg q]

end Av

/-- The centred indicator of type `j`. -/
private noncomputable def cg {M : ℕ} (j a : Fin M) : ℝ := (if a = j then 1 else 0) - (M : ℝ)⁻¹

/-- The difference of the indicators of type `j`. -/
private noncomputable def dg {M : ℕ} (j : Fin M) (a : Fin M × Fin M) : ℝ :=
  (if a.1 = j then 1 else 0) - (if a.2 = j then 1 else 0)

private lemma av_ind {M : ℕ} (j : Fin M) : av (fun a => if a = j then (1 : ℝ) else 0) = (M : ℝ)⁻¹ := by
  simp [av]

private lemma av_cg {M : ℕ} (j : Fin M) : av (cg j) = 0 := by
  have : Nonempty (Fin M) := ⟨j⟩
  unfold cg
  simp only [av_sub, av_const, av_ind, sub_self]

private lemma av_cg_sq {M : ℕ} (j : Fin M) :
    av (fun a => cg j a ^ 2) = (M : ℝ)⁻¹ * (1 - (M : ℝ)⁻¹) := by
  have : Nonempty (Fin M) := ⟨j⟩
  have e : ∀ a, cg j a ^ 2
      = (1 - 2 * (M : ℝ)⁻¹) * (if a = j then 1 else 0) + ((M : ℝ)⁻¹) ^ 2 := by
    intro a
    unfold cg
    split <;> ring
  simp only [e, av_add, av_const, av_const_mul, av_ind]
  ring

private lemma av_dg {M : ℕ} (j : Fin M) : av (dg j) = 0 := by
  have : Nonempty (Fin M) := ⟨j⟩
  have e : ∀ a b : Fin M, dg j (a, b)
      = (if a = j then 1 else 0) - (if b = j then 1 else 0) := fun a b => rfl
  rw [av_prod]
  simp only [e, av_sub, av_const, av_ind, sub_self]

private lemma av_dg_sq {M : ℕ} (j : Fin M) :
    av (fun a => dg j a ^ 2) = 2 * ((M : ℝ)⁻¹ * (1 - (M : ℝ)⁻¹)) := by
  have : Nonempty (Fin M) := ⟨j⟩
  have e : ∀ a b : Fin M, dg j (a, b) ^ 2
      = (if a = j then 1 else 0) + (if b = j then 1 else 0)
        - 2 * ((if a = j then 1 else 0) * (if b = j then 1 else 0)) := by
    intro a b
    unfold dg
    dsimp only
    split <;> split <;> ring
  rw [av_prod]
  simp only [e, av_add, av_sub, av_const, av_const_mul, av_mul_const, av_ind]
  ring

private lemma abs_dg {M : ℕ} (j : Fin M) (a : Fin M × Fin M) : |dg j a| ≤ 1 := by
  unfold dg
  split <;> split <;> norm_num

private lemma abs_cg {M : ℕ} (j a : Fin M) : |cg j a| ≤ 1 := by
  have h0 : (0 : ℝ) ≤ (M : ℝ)⁻¹ := by positivity
  have h1 : (M : ℝ)⁻¹ ≤ 1 := Nat.cast_inv_le_one M
  unfold cg
  rw [abs_le]
  split <;> constructor <;> linarith

private lemma cnt_cast {N M : ℕ} (T : Fin N → Fin M) (j : Fin M) :
    (cnt T j : ℝ) = 1 + ∑ i, if T i = j then (1 : ℝ) else 0 := by
  unfold cnt
  rw [Finset.sum_boole]
  push_cast
  rfl

private lemma cnt_eq {N M : ℕ} (T : Fin N → Fin M) (j : Fin M) :
    (cnt T j : ℝ) = (1 + N * (M : ℝ)⁻¹) + ∑ i, cg j (T i) := by
  rw [cnt_cast]
  simp only [cg, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul]
  ring

private lemma cnt_sub {N M : ℕ} (T T' : Fin N → Fin M) (j : Fin M) :
    (cnt T j : ℝ) - cnt T' j = ∑ i, dg j (T i, T' i) := by
  simp only [cnt_cast, dg, Finset.sum_sub_distrib]
  ring

private lemma typeLaw_singleton {N M : ℕ} (T : Fin N → Fin M) :
    typeLaw N M {T} = ((M : ENNReal)⁻¹) ^ N := by
  have h : ∀ a : Fin M, ProbabilityTheory.uniformOn (Set.univ : Set (Fin M)) {a} = (M : ENNReal)⁻¹ := by
    intro a
    rw [ProbabilityTheory.uniformOn_univ]
    simp
  unfold typeLaw
  rw [Measure.pi_singleton]
  simp [h]

private instance typeLaw_finite (N M : ℕ) : IsFiniteMeasure (typeLaw N M) := by
  unfold typeLaw
  infer_instance

private lemma typeLaw_real_singleton {N M : ℕ} (T : Fin N → Fin M) :
    (typeLaw N M).real {T} = (Fintype.card (Fin N → Fin M) : ℝ)⁻¹ := by
  simp [measureReal_def, typeLaw_singleton, inv_pow]

private lemma integral_typeLaw {N M : ℕ} (f : (Fin N → Fin M) → ℝ) :
    ∫ T, f T ∂(typeLaw N M) = av f := by
  rw [integral_fintype .of_finite]
  simp only [typeLaw_real_singleton, smul_eq_mul, av, ← Finset.mul_sum, div_eq_inv_mul]

private lemma integral_typeLaw_prod {N M : ℕ} (f : (Fin N → Fin M) × (Fin N → Fin M) → ℝ) :
    ∫ p, f p ∂((typeLaw N M).prod (typeLaw N M)) = av f := by
  rw [integral_fintype .of_finite]
  have h : ∀ p : (Fin N → Fin M) × (Fin N → Fin M), ((typeLaw N M).prod (typeLaw N M)).real {p}
      = (Fintype.card ((Fin N → Fin M) × (Fin N → Fin M)) : ℝ)⁻¹ := by
    rintro ⟨a, b⟩
    rw [← Set.singleton_prod_singleton, measureReal_prod_prod, typeLaw_real_singleton,
      typeLaw_real_singleton, Fintype.card_prod, Nat.cast_mul, mul_inv]
  simp only [h, smul_eq_mul, av, ← Finset.mul_sum, div_eq_inv_mul]

private lemma av_pair {N M : ℕ} (F : ℝ → ℝ) (j : Fin M) :
    av (fun p : (Fin N → Fin M) × (Fin N → Fin M) => F ((cnt p.1 j : ℝ) - cnt p.2 j))
      = av (fun U : Fin N → Fin M × Fin M => F (∑ i, dg j (U i))) := by
  rw [← av_equiv (Equiv.arrowProdEquivProdArrow (Fin N) (fun _ => Fin M) (fun _ => Fin M))]
  congr 1
  funext U
  rw [cnt_sub]
  rfl

private lemma kappa_eq {N M : ℕ} (hM : 1 ≤ M) : ((M : ℝ) + N) / M = 1 + N * (M : ℝ)⁻¹ := by
  have : (M : ℝ) ≠ 0 := by positivity
  field_simp

theorem cnt_sq {N M : ℕ} (hM : 1 ≤ M) (j : Fin M) :
    ∫ T, (cnt T j : ℝ) ^ 2 ∂(typeLaw N M) ≤ 2 * (((M : ℝ) + N) / M) ^ 2 := by
  have : Nonempty (Fin M) := ⟨j⟩
  rw [integral_typeLaw, kappa_eq hM]
  set p := (M : ℝ)⁻¹ with hp
  have hp0 : 0 ≤ p := by positivity
  have e : ∀ T : Fin N → Fin M, (cnt T j : ℝ) ^ 2 = (1 + N * p) ^ 2
      + 2 * (1 + N * p) * (∑ i, cg j (T i)) + (∑ i, cg j (T i)) ^ 2 := by
    intro T
    rw [cnt_eq, ← hp]
    ring
  simp only [e, av_add, av_const, av_const_mul, av_sum_one (av_cg j), av_sum_two (av_cg j),
    av_cg_sq, ← hp]
  have hN : (0 : ℝ) ≤ N * p := by positivity
  nlinarith [mul_nonneg hN hp0, sq_nonneg (N * p)]

/-- The count is rarely below half of its mean. -/
theorem cnt_small {N M : ℕ} (hM : 1 ≤ M) (j : Fin M) :
    (typeLaw N M).real {T | (cnt T j : ℝ) < ((M : ℝ) + N) / M / 2} ≤ 64 * ((M : ℝ) / (M + N)) ^ 2 := by
  have : Nonempty (Fin M) := ⟨j⟩
  have hr : (M : ℝ) / (M + N) = (((M : ℝ) + N) / M)⁻¹ := (inv_div _ _).symm
  rw [hr, kappa_eq hM]
  set p := (M : ℝ)⁻¹ with hp
  set k := 1 + (N : ℝ) * p with hk
  have hp0 : 0 ≤ p := by positivity
  have hp1 : p ≤ 1 := Nat.cast_inv_le_one M
  have hNp : (0 : ℝ) ≤ N * p := by positivity
  have hk1 : 1 ≤ k := by linarith
  have hk0 : 0 < k := by linarith
  set A := {T : Fin N → Fin M | (cnt T j : ℝ) < k / 2}
  have hA : (typeLaw N M).real A = av (A.indicator 1) := by
    rw [← integral_typeLaw, integral_indicator_one A.toFinite.measurableSet]
  rw [hA]
  have h1 : av (A.indicator 1)
      ≤ av (fun T : Fin N → Fin M => 16 / k ^ 4 * (∑ i, cg j (T i)) ^ 4) := by
    refine av_mono fun T => ?_
    by_cases hT : T ∈ A
    · rw [Set.indicator_of_mem hT]
      have hT' : (cnt T j : ℝ) < k / 2 := hT
      rw [cnt_eq, ← hp, ← hk] at hT'
      have h2 : k / 2 ≤ -(∑ i, cg j (T i)) := by linarith
      have h3 := pow_le_pow_left₀ (by positivity) h2 4
      rw [Even.neg_pow (by decide)] at h3
      rw [Pi.one_apply, div_mul_eq_mul_div, one_le_div (by positivity)]
      nlinarith
    · rw [Set.indicator_of_notMem hT]
      positivity
  have h4 := av_sum_four (av_cg j) (abs_cg j) N
  rw [av_cg_sq, ← hp] at h4
  have hv : (N : ℝ) * (p * (1 - p)) ≤ k := by nlinarith [mul_nonneg hNp hp0]
  have hv0 : 0 ≤ (N : ℝ) * (p * (1 - p)) :=
    mul_nonneg (Nat.cast_nonneg _) (mul_nonneg hp0 (by linarith))
  have h5 : av (fun T : Fin N → Fin M => (∑ i, cg j (T i)) ^ 4) ≤ 4 * k ^ 2 := by
    have := pow_le_pow_left₀ hv0 hv 2
    nlinarith
  rw [av_const_mul] at h1
  refine h1.trans ((mul_le_mul_of_nonneg_left h5 (by positivity)).trans (le_of_eq ?_))
  field_simp
  ring

/-- The expected difference of two independent counts is at least of the order of the square root of the mean. -/
theorem cnt_diff_lower {N M : ℕ} (hM : 2 ≤ M) (hN : M ≤ N) (j : Fin M) :
    Real.sqrt (((M : ℝ) + N) / M) / 3 ≤
      ∫ p, |(cnt p.1 j : ℝ) - cnt p.2 j| ∂((typeLaw N M).prod (typeLaw N M)) := by
  have hM1 : 1 ≤ M := by omega
  have : Nonempty (Fin M) := ⟨j⟩
  rw [integral_typeLaw_prod, av_pair (fun x => |x|), kappa_eq hM1]
  set p := (M : ℝ)⁻¹ with hp
  have hp0 : 0 ≤ p := by positivity
  have hp2 : p ≤ 1 / 2 := by
    rw [hp, one_div]
    exact inv_anti₀ two_pos (by exact_mod_cast hM)
  have hNp : 1 ≤ (N : ℝ) * p := by
    rw [hp, ← div_eq_mul_inv, one_le_div (by positivity)]
    exact_mod_cast hN
  set v := (N : ℝ) * (2 * (p * (1 - p))) with hv
  have hv1 : (N : ℝ) * p ≤ v := by
    have : 0 ≤ (N : ℝ) * p * (1 - 2 * p) := mul_nonneg (by positivity) (by linarith)
    rw [hv]
    nlinarith
  have hv2 : 1 ≤ v := hNp.trans hv1
  have h2 := av_sum_two (av_dg j) N
  have h4 := av_sum_four (av_dg j) (abs_dg j) N
  rw [av_dg_sq, ← hp, ← hv] at h2 h4
  set s := Real.sqrt (12 * v) with hs
  have hs0 : 0 < s := Real.sqrt_pos.2 (by linarith)
  have hs2 : s ^ 2 = 12 * v := Real.sq_sqrt (by linarith)
  set c := 3 * Real.sqrt 3 / 2 with hc
  have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have h30 : 0 ≤ Real.sqrt 3 := Real.sqrt_nonneg _
  have hc0 : 0 ≤ c := by positivity
  have pw : ∀ x : ℝ, c / s * x ^ 2 - c / s ^ 3 * x ^ 4 ≤ |x| := by
    intro x
    set t := |x| / s with ht
    have ht0 : 0 ≤ t := by positivity
    have hx : |x| = t * s := by rw [ht]; field_simp
    have e2 : x ^ 2 = (t * s) ^ 2 := by rw [← hx, sq_abs]
    have e4 : x ^ 4 = (t * s) ^ 4 := by rw [← hx, Even.pow_abs (by decide)]
    have key : c * (t - t ^ 3) ≤ 1 := by
      have : 0 ≤ (Real.sqrt 3 * t - 1) ^ 2 * (Real.sqrt 3 * t + 2) :=
        mul_nonneg (sq_nonneg _) (by positivity)
      have e : (Real.sqrt 3 * t - 1) ^ 2 * (Real.sqrt 3 * t + 2) = 2 - 2 * (c * (t - t ^ 3)) := by
        rw [hc]
        linear_combination (Real.sqrt 3 * t ^ 3) * h3
      linarith
    have e : c / s * x ^ 2 - c / s ^ 3 * x ^ 4 = c * (t - t ^ 3) * (t * s) := by
      rw [e2, e4]
      field_simp
    rw [e, hx]
    exact mul_le_of_le_one_left (by positivity) key
  have h5 := av_mono (α := Fin N → Fin M × Fin M) fun U => pw (∑ i, dg j (U i))
  rw [av_sub, av_const_mul, av_const_mul, h2] at h5
  refine le_trans ?_ h5
  have h6 : av (fun U : Fin N → Fin M × Fin M => (∑ i, dg j (U i)) ^ 4) ≤ 4 * v ^ 2 := by
    nlinarith
  refine le_trans ?_ (sub_le_sub_left (mul_le_mul_of_nonneg_left h6 (by positivity)) _)
  have e : c / s * v - c / s ^ 3 * (4 * v ^ 2) = Real.sqrt 3 * v / s := by
    have : s ^ 3 = 12 * v * s := by rw [pow_succ, hs2]
    have hv0 : v ≠ 0 := by positivity
    rw [this, hc]
    field_simp
    ring
  rw [e, div_le_div_iff₀ (by norm_num) hs0, hs, ← Real.sqrt_mul (by positivity)]
  have e' : Real.sqrt 3 * v * 3 = Real.sqrt (27 * v ^ 2) := by
    rw [eq_comm, Real.sqrt_eq_iff_eq_sq (by positivity) (by positivity)]
    linear_combination (-9 * v ^ 2) * h3
  rw [e']
  apply Real.sqrt_le_sqrt
  have : 1 + (N : ℝ) * p ≤ 2 * v := by linarith
  nlinarith [mul_le_mul_of_nonneg_right this (show 0 ≤ 12 * v by linarith)]

/-- Fourth moment of the relative excess of one count over the other. -/
theorem cnt_excess_upper : ∃ C : ℝ, 0 < C ∧ ∀ (N M : ℕ) (_ : 1 ≤ M) (j : Fin M),
    ∫ p, (((cnt p.1 j - cnt p.2 j : ℕ) : ℝ) ^ 4 / (cnt p.1 j : ℝ) ^ 4 + 1 / (cnt p.1 j : ℝ) ^ 2)
      ∂((typeLaw N M).prod (typeLaw N M)) ≤ C * ((M : ℝ) / (M + N)) ^ 2 := by
  refine ⟨400, by norm_num, fun N M hM j => ?_⟩
  have : Nonempty (Fin M) := ⟨j⟩
  have hsmall := cnt_small (N := N) hM j
  have hr : (M : ℝ) / (M + N) = (((M : ℝ) + N) / M)⁻¹ := (inv_div _ _).symm
  rw [hr, kappa_eq hM] at hsmall ⊢
  set p := (M : ℝ)⁻¹ with hp
  set k := 1 + (N : ℝ) * p with hk
  have hp0 : 0 ≤ p := by positivity
  have hp1 : p ≤ 1 := Nat.cast_inv_le_one M
  have hNp : (0 : ℝ) ≤ N * p := by positivity
  have hk1 : 1 ≤ k := by linarith
  have hk0 : 0 < k := by linarith
  set A := {T : Fin N → Fin M | (cnt T j : ℝ) < k / 2}
  have hA : (typeLaw N M).real A = av (A.indicator 1) := by
    rw [← integral_typeLaw, integral_indicator_one A.toFinite.measurableSet]
  rw [hA] at hsmall
  rw [integral_typeLaw_prod]
  have pw : ∀ q : (Fin N → Fin M) × (Fin N → Fin M),
      ((cnt q.1 j - cnt q.2 j : ℕ) : ℝ) ^ 4 / (cnt q.1 j : ℝ) ^ 4 + 1 / (cnt q.1 j : ℝ) ^ 2
        ≤ 16 / k ^ 4 * ((cnt q.1 j : ℝ) - cnt q.2 j) ^ 4 + 4 / k ^ 2
          + 2 * A.indicator 1 q.1 := by
    intro q
    have hb : 1 ≤ cnt q.2 j := Nat.le_add_right _ _
    have ha : 1 ≤ cnt q.1 j := Nat.le_add_right _ _
    have ha' : (1 : ℝ) ≤ cnt q.1 j := by exact_mod_cast ha
    have ha0 : (0 : ℝ) < cnt q.1 j := by linarith
    have hD : ((cnt q.1 j - cnt q.2 j : ℕ) : ℝ) ≤ cnt q.1 j := by
      exact_mod_cast Nat.sub_le _ _
    have hD4 : ((cnt q.1 j - cnt q.2 j : ℕ) : ℝ) ^ 4 ≤ ((cnt q.1 j : ℝ) - cnt q.2 j) ^ 4 := by
      rcases le_total (cnt q.2 j) (cnt q.1 j) with h | h
      · rw [Nat.cast_sub h]
      · rw [Nat.sub_eq_zero_of_le h, Nat.cast_zero, zero_pow (by norm_num)]
        exact Even.pow_nonneg (by decide) _
    by_cases hq : q.1 ∈ A
    · rw [Set.indicator_of_mem hq, Pi.one_apply]
      have t1 : ((cnt q.1 j - cnt q.2 j : ℕ) : ℝ) ^ 4 / (cnt q.1 j : ℝ) ^ 4 ≤ 1 := by
        rw [div_le_one (by positivity)]
        exact pow_le_pow_left₀ (Nat.cast_nonneg _) hD 4
      have t2 : 1 / (cnt q.1 j : ℝ) ^ 2 ≤ 1 := by
        rw [div_le_one (by positivity)]
        exact one_le_pow₀ ha'
      have t3 : 0 ≤ 16 / k ^ 4 * ((cnt q.1 j : ℝ) - cnt q.2 j) ^ 4 :=
        mul_nonneg (by positivity) (Even.pow_nonneg (by decide) _)
      have t4 : 0 ≤ 4 / k ^ 2 := by positivity
      linarith
    · rw [Set.indicator_of_notMem hq, mul_zero, add_zero]
      have h : k / 2 ≤ (cnt q.1 j : ℝ) := not_lt.1 hq
      have hk2 : 0 < k / 2 := by linarith
      have t1 : ((cnt q.1 j - cnt q.2 j : ℕ) : ℝ) ^ 4 / (cnt q.1 j : ℝ) ^ 4
          ≤ 16 / k ^ 4 * ((cnt q.1 j : ℝ) - cnt q.2 j) ^ 4 := by
        have e : 16 / k ^ 4 * ((cnt q.1 j : ℝ) - cnt q.2 j) ^ 4
            = ((cnt q.1 j : ℝ) - cnt q.2 j) ^ 4 / (k / 2) ^ 4 := by
          field_simp
          ring
        rw [e]
        exact div_le_div₀ (Even.pow_nonneg (by decide) _) hD4 (by positivity)
          (pow_le_pow_left₀ hk2.le h 4)
      have t2 : 1 / (cnt q.1 j : ℝ) ^ 2 ≤ 4 / k ^ 2 := by
        have e : 4 / k ^ 2 = 1 / (k / 2) ^ 2 := by
          field_simp
          ring
        rw [e]
        exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_left₀ hk2.le h 2)
      linarith
  refine (av_mono pw).trans ?_
  have h1 : av (fun q : (Fin N → Fin M) × (Fin N → Fin M) => A.indicator (M := ℝ) 1 q.1)
      = av (A.indicator 1) := by
    rw [av_prod]
    simp only [av_const]
  rw [av_add, av_add, av_const_mul, av_const_mul, av_const, h1, av_pair (fun x => x ^ 4)]
  have h4 := av_sum_four (av_dg j) (abs_dg j) N
  rw [av_dg_sq, ← hp] at h4
  have hv : (N : ℝ) * (2 * (p * (1 - p))) ≤ 2 * k := by nlinarith [mul_nonneg hNp hp0]
  have hv0 : 0 ≤ (N : ℝ) * (2 * (p * (1 - p))) :=
    mul_nonneg (Nat.cast_nonneg _) (mul_nonneg two_pos.le (mul_nonneg hp0 (by linarith)))
  have h5 : av (fun U : Fin N → Fin M × Fin M => (∑ i, dg j (U i)) ^ 4) ≤ 14 * k ^ 2 := by
    have := pow_le_pow_left₀ hv0 hv 2
    nlinarith
  have h6 : 16 / k ^ 4 * av (fun U : Fin N → Fin M × Fin M => (∑ i, dg j (U i)) ^ 4)
      ≤ 224 * (k⁻¹) ^ 2 := by
    refine (mul_le_mul_of_nonneg_left h5 (by positivity)).trans (le_of_eq ?_)
    field_simp
    ring
  have h7 : 4 / k ^ 2 = 4 * (k⁻¹) ^ 2 := by rw [inv_pow, div_eq_mul_inv]
  have h8 : 0 ≤ (k⁻¹) ^ 2 := sq_nonneg _
  linarith

end PermBarrier
