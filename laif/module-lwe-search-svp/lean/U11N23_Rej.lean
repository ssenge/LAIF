import Mathlib
import U11N3_FinProb

/-!
# Rejection sampling and finite-space statistical distance bounds

Formalizes the truncated rejection-sampling analysis of [1, Section 21.2, Conditioning on
acceptance] and finite-space product statistical distance inequalities:

* `prodWeight`: independent product weight on `Fin T → Exp`;
* `rejSample`: returns the first accepting output among `T` trials, or `fallback` if all `T`
  trials reject;
* `rejSample_prob` and `rejSample_prob_sub_le`: exact law identity and `(1 / 2) ^ T` statistical
  distance bound when acceptance probability is at least `1 / 2`;
* `rejSample_pair_prob_sub_le`: `2 * (1 / 2) ^ T` statistical distance bound for two independent
  rejection-sampled accepting experiments;
* `rejTrials N0 = Nat.clog 2 (32 * N0)` and `mul_half_pow_rejTrials_le`: `N0 * (1 / 2) ^ T ≤ 1/32`;
* `prob_mixture_sub_le`, `prob_pi_sub_le_sum`, `prob_pi_const_sub_le`: mixture averaging and
  `b`-fold product subadditivity for finite probability weights;
* product-space marginal identities (`finLaw_prod_fst`, `finLaw_prod_snd`, `sum_smul_prod_fst`,
  `sum_smul_prod_snd`, `sum_mul_prod_fst`, `sum_mul_prod_snd`).
-/

noncomputable section

open Finset Classical MeasureTheory Real
open scoped ENNReal

namespace U11N23

/-! ## Product weights and truncated rejection sampling -/

/-- Independent product weight `∏ t, w (xs t)` on `Fin T → Exp`. -/
def prodWeight {Exp : Type*} (T : ℕ) (w : Exp → ℝ) (xs : Fin T → Exp) : ℝ :=
  ∏ t : Fin T, w (xs t)

lemma prodWeight_nonneg {Exp : Type*} (T : ℕ) {w : Exp → ℝ} (hw : ∀ x, 0 ≤ w x)
    (xs : Fin T → Exp) : 0 ≤ prodWeight T w xs :=
  Finset.prod_nonneg fun t _ => hw (xs t)

lemma prodWeight_sum {Exp : Type*} [Fintype Exp] (T : ℕ) {w : Exp → ℝ} (hw : ∑ x, w x = 1) :
    ∑ xs : Fin T → Exp, prodWeight T w xs = 1 := by
  unfold prodWeight
  have h := Finset.prod_univ_sum (fun _ : Fin T => (Finset.univ : Finset Exp))
    (fun (_ : Fin T) (x : Exp) => w x)
  rw [Fintype.piFinset_univ] at h
  rw [← h]
  simp [hw]

lemma prodWeight_succ {Exp : Type*} (T : ℕ) (w : Exp → ℝ) (x₀ : Exp) (xs : Fin T → Exp) :
    prodWeight (T + 1) w (Fin.cons x₀ xs) = w x₀ * prodWeight T w xs := by
  unfold prodWeight
  rw [Fin.prod_univ_succ]
  simp

/-- Truncated rejection sampler over `T` trials: returns the value of the first trial with
acceptance bit `true`, or `fallback` if all `T` trials reject. -/
def rejSample {α : Type*} : (T : ℕ) → α → (Fin T → α × Bool) → α
  | 0, fallback, _ => fallback
  | T + 1, fallback, f =>
    if (f 0).2 then (f 0).1
    else rejSample T fallback (fun i => f i.succ)

/-- Exact event probability under `T`-trial truncated rejection sampling from i.i.d. trials with
positive acceptance probability `p = U11Q.prob w (acc · = true)`. -/
theorem rejSample_prob {Exp α : Type*} [Fintype Exp]
    (T : ℕ) (w : Exp → ℝ) (_hw_nn : ∀ x, 0 ≤ w x) (hw_sum : ∑ x, w x = 1)
    (acc : Exp → Bool) (f : Exp → α) (fallback : α)
    (hacc : 0 < U11Q.prob w (fun x => acc x = true))
    (E : α → Prop) :
    U11Q.prob (prodWeight T w)
      (fun xs => E (rejSample T fallback (fun t => (f (xs t), acc (xs t))))) =
      (1 - (1 - U11Q.prob w (fun x => acc x = true)) ^ T) *
        U11Q.prob (U11N3.fiberWeight w (fun x => acc x = true)) (fun x => E (f x)) +
      (1 - U11Q.prob w (fun x => acc x = true)) ^ T * U11Q.ind (E fallback) := by
  set p : ℝ := U11Q.prob w (fun x => acc x = true)
  set q : ℝ := 1 - p
  set c : ℝ := U11Q.prob (U11N3.fiberWeight w (fun x => acc x = true)) (fun x => E (f x))
  set d : ℝ := U11Q.ind (E fallback)
  induction T with
  | zero =>
    unfold U11Q.prob prodWeight rejSample
    simp only [Fin.prod_univ_zero, one_mul, pow_zero, sub_self, zero_mul, zero_add]
    have hcard : (Finset.univ : Finset (Fin 0 → Exp)).card = 1 := by
      rw [Finset.card_univ, Fintype.card_fun, Fintype.card_fin, pow_zero]
    rw [Finset.sum_const, hcard, one_nsmul]
  | succ T ih =>
    unfold U11Q.prob
    rw [← Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (T + 1) => Exp)), Fintype.sum_prod_type]
    have hinner : ∀ x₀ : Exp,
        ∑ xs : Fin T → Exp,
            prodWeight (T + 1) w (Fin.cons x₀ xs) *
              U11Q.ind (E (rejSample (T + 1) fallback
                (fun t => (f ((Fin.cons x₀ xs : Fin (T + 1) → Exp) t),
                  acc ((Fin.cons x₀ xs : Fin (T + 1) → Exp) t))))) =
          w x₀ * U11Q.ind (acc x₀ = true ∧ E (f x₀)) +
            w x₀ * U11Q.ind (¬ acc x₀ = true) * ((1 - q ^ T) * c + q ^ T * d) := by
      intro x₀
      by_cases h : acc x₀ = true
      · have hsimp : ∀ xs : Fin T → Exp,
            prodWeight (T + 1) w (Fin.cons x₀ xs) *
              U11Q.ind (E (rejSample (T + 1) fallback
                (fun t => (f ((Fin.cons x₀ xs : Fin (T + 1) → Exp) t),
                  acc ((Fin.cons x₀ xs : Fin (T + 1) → Exp) t))))) =
              (w x₀ * U11Q.ind (E (f x₀))) * prodWeight T w xs := fun xs => by
          rw [prodWeight_succ]
          have hrej : rejSample (T + 1) fallback
              (fun t => (f ((Fin.cons x₀ xs : Fin (T + 1) → Exp) t),
                acc ((Fin.cons x₀ xs : Fin (T + 1) → Exp) t))) = f x₀ := by
            simp [rejSample, h]
          rw [hrej]
          ring
        simp_rw [hsimp, ← Finset.mul_sum, prodWeight_sum T hw_sum, mul_one]
        simp [U11Q.ind, h]
      · have hsimp : ∀ xs : Fin T → Exp,
            prodWeight (T + 1) w (Fin.cons x₀ xs) *
              U11Q.ind (E (rejSample (T + 1) fallback
                (fun t => (f ((Fin.cons x₀ xs : Fin (T + 1) → Exp) t),
                  acc ((Fin.cons x₀ xs : Fin (T + 1) → Exp) t))))) =
              w x₀ * (prodWeight T w xs *
                U11Q.ind (E (rejSample T fallback (fun i => (f (xs i), acc (xs i)))))) := fun xs => by
          rw [prodWeight_succ]
          have hrej : rejSample (T + 1) fallback
              (fun t => (f ((Fin.cons x₀ xs : Fin (T + 1) → Exp) t),
                acc ((Fin.cons x₀ xs : Fin (T + 1) → Exp) t))) =
              rejSample T fallback (fun i => (f (xs i), acc (xs i))) := by
            simp [rejSample, h]
          rw [hrej]
          ring
        simp_rw [hsimp, ← Finset.mul_sum]
        change w x₀ * U11Q.prob (prodWeight T w)
            (fun xs => E (rejSample T fallback (fun t => (f (xs t), acc (xs t))))) = _
        rw [ih]
        simp [U11Q.ind, h]
    have hrewrite :
        ∑ x₀ : Exp, ∑ xs : Fin T → Exp,
            prodWeight (T + 1) w (Fin.consEquiv (fun _ : Fin (T + 1) => Exp) (x₀, xs)) *
              U11Q.ind (E (rejSample (T + 1) fallback
                (fun t => (f (Fin.consEquiv (fun _ : Fin (T + 1) => Exp) (x₀, xs) t),
                  acc (Fin.consEquiv (fun _ : Fin (T + 1) => Exp) (x₀, xs) t))))) =
          (∑ x₀ : Exp, w x₀ * U11Q.ind (acc x₀ = true ∧ E (f x₀))) +
            (∑ x₀ : Exp, w x₀ * U11Q.ind (¬ acc x₀ = true)) * ((1 - q ^ T) * c + q ^ T * d) := by
      simp_rw [Fin.consEquiv_apply, hinner, Finset.sum_add_distrib, ← Finset.sum_mul]
    rw [hrewrite]
    have hfirst : ∑ x₀ : Exp, w x₀ * U11Q.ind (acc x₀ = true ∧ E (f x₀)) = p * c := by
      change U11Q.prob w (fun x => acc x = true ∧ E (f x)) = p * c
      rw [U11N3.prob_and_eq_mul_fiberWeight w hacc, mul_comm]
    have hsecond : ∑ x₀ : Exp, w x₀ * U11Q.ind (¬ acc x₀ = true) = q := by
      have hsub : ∀ x₀ : Exp,
          w x₀ * U11Q.ind (¬ acc x₀ = true) = w x₀ - w x₀ * U11Q.ind (acc x₀ = true) := fun x₀ => by
        rw [U11Q.ind_not]; ring
      simp_rw [hsub, Finset.sum_sub_distrib, hw_sum]
      rfl
    rw [hfirst, hsecond]
    have hpq : p = 1 - q := by simp [q]
    rw [hpq, pow_succ]
    ring

/-- Statistical distance bound `(1 / 2) ^ T` for `T`-trial rejection sampling when the acceptance
probability is at least `1 / 2`. -/
theorem rejSample_prob_sub_le {Exp α : Type*} [Fintype Exp]
    (T : ℕ) (w : Exp → ℝ) (hw_nn : ∀ x, 0 ≤ w x) (hw_sum : ∑ x, w x = 1)
    (acc : Exp → Bool) (f : Exp → α) (fallback : α)
    (hacc : 1 / 2 ≤ U11Q.prob w (fun x => acc x = true))
    (E : α → Prop) :
    |U11Q.prob (prodWeight T w)
        (fun xs => E (rejSample T fallback (fun t => (f (xs t), acc (xs t))))) -
      U11Q.prob (U11N3.fiberWeight w (fun x => acc x = true)) (fun x => E (f x))| ≤
      (1 / 2 : ℝ) ^ T := by
  have hacc_pos : 0 < U11Q.prob w (fun x => acc x = true) := by linarith
  rw [rejSample_prob T w hw_nn hw_sum acc f fallback hacc_pos E]
  set q : ℝ := 1 - U11Q.prob w (fun x => acc x = true)
  set c : ℝ := U11Q.prob (U11N3.fiberWeight w (fun x => acc x = true)) (fun x => E (f x))
  set d : ℝ := U11Q.ind (E fallback)
  have hp_le1 : U11Q.prob w (fun x => acc x = true) ≤ 1 := U11Q.prob_le_one hw_nn hw_sum _
  have hq_nn : 0 ≤ q := by linarith
  have hq_le : q ≤ 1 / 2 := by linarith
  have hc_nn : 0 ≤ c := U11Q.prob_nonneg (U11N3.fiberWeight_nonneg hw_nn _) _
  have hc_le1 : c ≤ 1 :=
    U11Q.prob_le_one (U11N3.fiberWeight_nonneg hw_nn _) (U11N3.fiberWeight_sum hacc_pos) _
  have hd_nn : 0 ≤ d := U11Q.ind_nonneg _
  have hd_le1 : d ≤ 1 := U11Q.ind_le_one _
  have hdiff : (1 - q ^ T) * c + q ^ T * d - c = q ^ T * (d - c) := by ring
  rw [hdiff, abs_mul, abs_of_nonneg (pow_nonneg hq_nn T)]
  have habs_le : |d - c| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
  calc q ^ T * |d - c| ≤ q ^ T * 1 := mul_le_mul_of_nonneg_left habs_le (pow_nonneg hq_nn T)
    _ = q ^ T := mul_one _
    _ ≤ (1 / 2 : ℝ) ^ T := pow_le_pow_left₀ hq_nn hq_le T

/-- Statistical distance bound `2 * (1 / 2) ^ T` for two independent `T`-trial rejection-sampled
experiments against two independent conditional draws. -/
theorem rejSample_pair_prob_sub_le {Exp α : Type*} [Fintype Exp]
    (T : ℕ) (w : Exp → ℝ) (hw_nn : ∀ x, 0 ≤ w x) (hw_sum : ∑ x, w x = 1)
    (acc : Exp → Bool) (f : Exp → α) (fallback : α)
    (hacc : 1 / 2 ≤ U11Q.prob w (fun x => acc x = true))
    (E : α × α → Prop) :
    |U11Q.prob (fun y : (Fin T → Exp) × (Fin T → Exp) => prodWeight T w y.1 * prodWeight T w y.2)
        (fun y => E (rejSample T fallback (fun t => (f (y.1 t), acc (y.1 t))),
          rejSample T fallback (fun t => (f (y.2 t), acc (y.2 t))))) -
      U11Q.prob (fun y : Exp × Exp =>
          U11N3.fiberWeight w (fun x => acc x = true) y.1 *
            U11N3.fiberWeight w (fun x => acc x = true) y.2)
        (fun y => E (f y.1, f y.2))| ≤
      2 * (1 / 2 : ℝ) ^ T := by
  have hacc_pos : 0 < U11Q.prob w (fun x => acc x = true) := by linarith
  set wR := prodWeight T w
  set wC := U11N3.fiberWeight w (fun x => acc x = true)
  set rF : (Fin T → Exp) → α := fun xs => rejSample T fallback (fun t => (f (xs t), acc (xs t)))
  set P11 : ℝ := U11Q.prob (fun y : (Fin T → Exp) × (Fin T → Exp) => wR y.1 * wR y.2)
    (fun y => E (rF y.1, rF y.2))
  set P21 : ℝ := U11Q.prob (fun y : Exp × (Fin T → Exp) => wC y.1 * wR y.2)
    (fun y => E (f y.1, rF y.2))
  set P22 : ℝ := U11Q.prob (fun y : Exp × Exp => wC y.1 * wC y.2)
    (fun y => E (f y.1, f y.2))
  have hstep1 : |P11 - P21| ≤ (1 / 2 : ℝ) ^ T := by
    have hP11 : P11 = ∑ ys : Fin T → Exp, wR ys * U11Q.prob wR (fun xs => E (rF xs, rF ys)) := by
      unfold P11 U11Q.prob
      rw [Fintype.sum_prod_type, Finset.sum_comm]
      refine Finset.sum_congr rfl fun ys _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun xs _ => by ring
    have hP21 : P21 = ∑ ys : Fin T → Exp, wR ys * U11Q.prob wC (fun x => E (f x, rF ys)) := by
      unfold P21 U11Q.prob
      rw [Fintype.sum_prod_type, Finset.sum_comm]
      refine Finset.sum_congr rfl fun ys _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ => by ring
    rw [hP11, hP21, ← Finset.sum_sub_distrib]
    calc |∑ ys : Fin T → Exp,
            (wR ys * U11Q.prob wR (fun xs => E (rF xs, rF ys)) -
              wR ys * U11Q.prob wC (fun x => E (f x, rF ys)))|
        ≤ ∑ ys : Fin T → Exp,
            |wR ys * (U11Q.prob wR (fun xs => E (rF xs, rF ys)) -
              U11Q.prob wC (fun x => E (f x, rF ys)))| := by
          simpa only [mul_sub] using Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ ys : Fin T → Exp, wR ys * (1 / 2 : ℝ) ^ T := by
          refine Finset.sum_le_sum fun ys _ => ?_
          rw [abs_mul, abs_of_nonneg (prodWeight_nonneg T hw_nn ys)]
          exact mul_le_mul_of_nonneg_left
            (rejSample_prob_sub_le T w hw_nn hw_sum acc f fallback hacc (fun u => E (u, rF ys)))
            (prodWeight_nonneg T hw_nn ys)
      _ = (1 / 2 : ℝ) ^ T := by
          rw [← Finset.sum_mul, prodWeight_sum T hw_sum, one_mul]
  have hstep2 : |P21 - P22| ≤ (1 / 2 : ℝ) ^ T := by
    have hP21 : P21 = ∑ x : Exp, wC x * U11Q.prob wR (fun ys => E (f x, rF ys)) := by
      unfold P21 U11Q.prob
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun ys _ => by ring
    have hP22 : P22 = ∑ x : Exp, wC x * U11Q.prob wC (fun y => E (f x, f y)) := by
      unfold P22 U11Q.prob
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun y _ => by ring
    rw [hP21, hP22, ← Finset.sum_sub_distrib]
    calc |∑ x : Exp,
            (wC x * U11Q.prob wR (fun ys => E (f x, rF ys)) -
              wC x * U11Q.prob wC (fun y => E (f x, f y)))|
        ≤ ∑ x : Exp,
            |wC x * (U11Q.prob wR (fun ys => E (f x, rF ys)) -
              U11Q.prob wC (fun y => E (f x, f y)))| := by
          simpa only [mul_sub] using Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ x : Exp, wC x * (1 / 2 : ℝ) ^ T := by
          refine Finset.sum_le_sum fun x _ => ?_
          rw [abs_mul, abs_of_nonneg (U11N3.fiberWeight_nonneg hw_nn _ x)]
          exact mul_le_mul_of_nonneg_left
            (rejSample_prob_sub_le T w hw_nn hw_sum acc f fallback hacc (fun v => E (f x, v)))
            (U11N3.fiberWeight_nonneg hw_nn _ x)
      _ = (1 / 2 : ℝ) ^ T := by
          rw [← Finset.sum_mul, U11N3.fiberWeight_sum hacc_pos, one_mul]
  have htri : |P11 - P22| ≤ |P11 - P21| + |P21 - P22| := by
    have heq : P11 - P22 = (P11 - P21) + (P21 - P22) := by ring
    rw [heq]
    exact abs_add_le _ _
  linarith

/-- Rejection-sampling trial count `⌈log_2(32 N_0)⌉` [1, Section 21.2]. -/
def rejTrials (N0 : ℕ) : ℕ := Nat.clog 2 (32 * N0)

/-- For every `N0 ≥ 1`, `N0 * (1 / 2) ^ (rejTrials N0) ≤ 1 / 32`. -/
theorem mul_half_pow_rejTrials_le {N0 : ℕ} (_hN0 : 1 ≤ N0) :
    (N0 : ℝ) * (1 / 2 : ℝ) ^ rejTrials N0 ≤ 1 / 32 := by
  have hclog : 32 * N0 ≤ 2 ^ rejTrials N0 := Nat.le_pow_clog (by norm_num : 1 < 2) (32 * N0)
  have hclogR : 32 * (N0 : ℝ) ≤ (2 : ℝ) ^ rejTrials N0 := by exact_mod_cast hclog
  have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ rejTrials N0 := by positivity
  have hinv : (1 / 2 : ℝ) ^ rejTrials N0 = ((2 : ℝ) ^ rejTrials N0)⁻¹ := by
    rw [one_div, inv_pow]
  rw [hinv, ← div_eq_mul_inv, div_le_div_iff₀ hpow_pos (by norm_num : (0 : ℝ) < 32)]
  linarith

/-! ## Mixture averaging and product subadditivity for finite probability weights -/

/-- Averaging a conditional statistical-distance bound over a finite mixture parameter `a : P`. -/
theorem prob_mixture_sub_le {P Ω₁ Ω₂ : Type*} [Fintype P] [Fintype Ω₁] [Fintype Ω₂]
    (p : P → ℝ) (hp_nn : ∀ a, 0 ≤ p a) (hp_sum : ∑ a, p a = 1)
    (w₁ : P → Ω₁ → ℝ) (w₂ : P → Ω₂ → ℝ)
    (E₁ : P → Ω₁ → Prop) (E₂ : P → Ω₂ → Prop) {δ : ℝ}
    (hδ : ∀ a, |U11Q.prob (w₁ a) (E₁ a) - U11Q.prob (w₂ a) (E₂ a)| ≤ δ) :
    |U11Q.prob (fun y : P × Ω₁ => p y.1 * w₁ y.1 y.2) (fun y => E₁ y.1 y.2) -
      U11Q.prob (fun y : P × Ω₂ => p y.1 * w₂ y.1 y.2) (fun y => E₂ y.1 y.2)| ≤ δ := by
  have h1 : U11Q.prob (fun y : P × Ω₁ => p y.1 * w₁ y.1 y.2) (fun y => E₁ y.1 y.2) =
      ∑ a : P, p a * U11Q.prob (w₁ a) (E₁ a) := by
    unfold U11Q.prob
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => by ring
  have h2 : U11Q.prob (fun y : P × Ω₂ => p y.1 * w₂ y.1 y.2) (fun y => E₂ y.1 y.2) =
      ∑ a : P, p a * U11Q.prob (w₂ a) (E₂ a) := by
    unfold U11Q.prob
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => by ring
  rw [h1, h2, ← Finset.sum_sub_distrib]
  calc |∑ a : P, (p a * U11Q.prob (w₁ a) (E₁ a) - p a * U11Q.prob (w₂ a) (E₂ a))|
      ≤ ∑ a : P, |p a * (U11Q.prob (w₁ a) (E₁ a) - U11Q.prob (w₂ a) (E₂ a))| := by
        simpa only [mul_sub] using Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ a : P, p a * δ := by
        refine Finset.sum_le_sum fun a _ => ?_
        rw [abs_mul, abs_of_nonneg (hp_nn a)]
        exact mul_le_mul_of_nonneg_left (hδ a) (hp_nn a)
    _ = δ := by rw [← Finset.sum_mul, hp_sum, one_mul]

/-- Subadditivity of finite-space statistical distance across a `b`-fold product. -/
theorem prob_pi_sub_le_sum {α : Type*} :
    ∀ {b : ℕ} {Ω₁ Ω₂ : Fin b → Type*} [∀ i, Fintype (Ω₁ i)] [∀ i, Fintype (Ω₂ i)]
      (w₁ : ∀ i, Ω₁ i → ℝ) (w₂ : ∀ i, Ω₂ i → ℝ)
      (_hw₁_nn : ∀ i x, 0 ≤ w₁ i x) (_hw₁_sum : ∀ i, ∑ x, w₁ i x = 1)
      (_hw₂_nn : ∀ i y, 0 ≤ w₂ i y) (_hw₂_sum : ∀ i, ∑ y, w₂ i y = 1)
      (f₁ : ∀ i, Ω₁ i → α) (f₂ : ∀ i, Ω₂ i → α)
      (δ : Fin b → ℝ)
      (_hδ : ∀ i (E : α → Prop),
        |U11Q.prob (w₁ i) (fun x => E (f₁ i x)) - U11Q.prob (w₂ i) (fun y => E (f₂ i y))| ≤ δ i)
      (A : (Fin b → α) → Prop),
      |U11Q.prob (fun x : ∀ i, Ω₁ i => ∏ i, w₁ i (x i)) (fun x => A (fun i => f₁ i (x i))) -
        U11Q.prob (fun y : ∀ i, Ω₂ i => ∏ i, w₂ i (y i)) (fun y => A (fun i => f₂ i (y i)))| ≤
        ∑ i : Fin b, δ i
  | 0, Ω₁, Ω₂, _, _, w₁, w₂, _, _, _, _, f₁, f₂, δ, _, A => by
    have h1 :
        U11Q.prob (fun x : ∀ i : Fin 0, Ω₁ i => ∏ i, w₁ i (x i))
          (fun x => A (fun i => f₁ i (x i))) = U11Q.ind (A Fin.elim0) := by
      unfold U11Q.prob
      have huniq : ∀ x : ∀ i : Fin 0, Ω₁ i,
          (∏ i, w₁ i (x i)) * U11Q.ind (A (fun i => f₁ i (x i))) = U11Q.ind (A Fin.elim0) := by
        intro x
        have heq : (fun i : Fin 0 => f₁ i (x i)) = Fin.elim0 := funext fun i => i.elim0
        rw [Fin.prod_univ_zero, one_mul, heq]
      simp_rw [huniq]
      have hcard : (Finset.univ : Finset (∀ i : Fin 0, Ω₁ i)).card = 1 := by
        rw [Finset.card_univ, Fintype.card_pi, Fin.prod_univ_zero]
      rw [Finset.sum_const, hcard, one_nsmul]
    have h2 :
        U11Q.prob (fun y : ∀ i : Fin 0, Ω₂ i => ∏ i, w₂ i (y i))
          (fun y => A (fun i => f₂ i (y i))) = U11Q.ind (A Fin.elim0) := by
      unfold U11Q.prob
      have huniq : ∀ y : ∀ i : Fin 0, Ω₂ i,
          (∏ i, w₂ i (y i)) * U11Q.ind (A (fun i => f₂ i (y i))) = U11Q.ind (A Fin.elim0) := by
        intro y
        have heq : (fun i : Fin 0 => f₂ i (y i)) = Fin.elim0 := funext fun i => i.elim0
        rw [Fin.prod_univ_zero, one_mul, heq]
      simp_rw [huniq]
      have hcard : (Finset.univ : Finset (∀ i : Fin 0, Ω₂ i)).card = 1 := by
        rw [Finset.card_univ, Fintype.card_pi, Fin.prod_univ_zero]
      rw [Finset.sum_const, hcard, one_nsmul]
    rw [h1, h2, sub_self, abs_zero, Fin.sum_univ_zero]
  | b + 1, Ω₁, Ω₂, _, _, w₁, w₂, hw₁_nn, hw₁_sum, hw₂_nn, hw₂_sum, f₁, f₂, δ, hδ, A => by
    let W₁' : (∀ i : Fin b, Ω₁ i.succ) → ℝ := fun x' => ∏ i : Fin b, w₁ i.succ (x' i)
    let W₂' : (∀ i : Fin b, Ω₂ i.succ) → ℝ := fun y' => ∏ i : Fin b, w₂ i.succ (y' i)
    have hW₁'_nn : ∀ x', 0 ≤ W₁' x' := fun x' =>
      Finset.prod_nonneg fun i _ => hw₁_nn i.succ (x' i)
    have hW₁'_sum : ∑ x' : ∀ i : Fin b, Ω₁ i.succ, W₁' x' = 1 := by
      dsimp only [W₁']
      have h := Finset.prod_univ_sum (fun i : Fin b => (Finset.univ : Finset (Ω₁ i.succ)))
        (fun i x => w₁ i.succ x)
      rw [Fintype.piFinset_univ] at h
      rw [← h]
      simp [hw₁_sum]
    let f₁' : (∀ i : Fin b, Ω₁ i.succ) → (Fin b → α) := fun x' i => f₁ i.succ (x' i)
    let f₂' : (∀ i : Fin b, Ω₂ i.succ) → (Fin b → α) := fun y' i => f₂ i.succ (y' i)
    set P11 : ℝ :=
      U11Q.prob (fun x : ∀ i, Ω₁ i => ∏ i, w₁ i (x i)) (fun x => A (fun i => f₁ i (x i)))
    set P21 : ℝ :=
      ∑ y₀ : Ω₂ 0, ∑ x' : ∀ i : Fin b, Ω₁ i.succ,
        (w₂ 0 y₀ * W₁' x') * U11Q.ind (A (Fin.cons (f₂ 0 y₀) (f₁' x')))
    set P22 : ℝ :=
      U11Q.prob (fun y : ∀ i, Ω₂ i => ∏ i, w₂ i (y i)) (fun y => A (fun i => f₂ i (y i)))
    have hP11_eq :
        P11 = ∑ x' : ∀ i : Fin b, Ω₁ i.succ,
          W₁' x' * U11Q.prob (w₁ 0) (fun x₀ => A (Fin.cons (f₁ 0 x₀) (f₁' x'))) := by
      unfold P11 U11Q.prob
      rw [← Equiv.sum_comp (Fin.consEquiv Ω₁), Fintype.sum_prod_type, Finset.sum_comm]
      refine Finset.sum_congr rfl fun x' _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun x₀ _ => ?_
      simp only [Fin.consEquiv_apply, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ]
      have hcons : (fun i : Fin (b + 1) => f₁ i (Fin.cons x₀ x' i)) =
          Fin.cons (f₁ 0 x₀) (f₁' x') := by
        funext i; refine Fin.cases ?_ ?_ i <;> simp [f₁']
      rw [hcons]
      dsimp only [W₁']
      ring
    have hP21_a :
        P21 = ∑ x' : ∀ i : Fin b, Ω₁ i.succ,
          W₁' x' * U11Q.prob (w₂ 0) (fun y₀ => A (Fin.cons (f₂ 0 y₀) (f₁' x'))) := by
      unfold P21 U11Q.prob
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun x' _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun y₀ _ => by ring
    have hP21_b :
        P21 = ∑ y₀ : Ω₂ 0,
          w₂ 0 y₀ * U11Q.prob W₁' (fun x' => A (Fin.cons (f₂ 0 y₀) (f₁' x'))) := by
      unfold P21 U11Q.prob
      refine Finset.sum_congr rfl fun y₀ _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun x' _ => by ring
    have hP22_eq :
        P22 = ∑ y₀ : Ω₂ 0,
          w₂ 0 y₀ * U11Q.prob W₂' (fun y' => A (Fin.cons (f₂ 0 y₀) (f₂' y'))) := by
      unfold P22 U11Q.prob
      rw [← Equiv.sum_comp (Fin.consEquiv Ω₂), Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun y₀ _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun y' _ => ?_
      simp only [Fin.consEquiv_apply, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ]
      have hcons : (fun i : Fin (b + 1) => f₂ i (Fin.cons y₀ y' i)) =
          Fin.cons (f₂ 0 y₀) (f₂' y') := by
        funext i; refine Fin.cases ?_ ?_ i <;> simp [f₂']
      rw [hcons]
      dsimp only [W₂']
      ring
    have hstep1 : |P11 - P21| ≤ δ 0 := by
      rw [hP11_eq, hP21_a, ← Finset.sum_sub_distrib]
      calc |∑ x' : ∀ i : Fin b, Ω₁ i.succ,
              (W₁' x' * U11Q.prob (w₁ 0) (fun x₀ => A (Fin.cons (f₁ 0 x₀) (f₁' x'))) -
                W₁' x' * U11Q.prob (w₂ 0) (fun y₀ => A (Fin.cons (f₂ 0 y₀) (f₁' x'))))|
          ≤ ∑ x' : ∀ i : Fin b, Ω₁ i.succ,
              |W₁' x' * (U11Q.prob (w₁ 0) (fun x₀ => A (Fin.cons (f₁ 0 x₀) (f₁' x'))) -
                U11Q.prob (w₂ 0) (fun y₀ => A (Fin.cons (f₂ 0 y₀) (f₁' x'))))| := by
            simpa only [mul_sub] using Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ x' : ∀ i : Fin b, Ω₁ i.succ, W₁' x' * δ 0 := by
            refine Finset.sum_le_sum fun x' _ => ?_
            rw [abs_mul, abs_of_nonneg (hW₁'_nn x')]
            exact mul_le_mul_of_nonneg_left
              (hδ 0 (fun u => A (Fin.cons u (f₁' x')))) (hW₁'_nn x')
        _ = δ 0 := by rw [← Finset.sum_mul, hW₁'_sum, one_mul]
    have hstep2 : |P21 - P22| ≤ ∑ i : Fin b, δ i.succ := by
      rw [hP21_b, hP22_eq, ← Finset.sum_sub_distrib]
      calc |∑ y₀ : Ω₂ 0,
              (w₂ 0 y₀ * U11Q.prob W₁' (fun x' => A (Fin.cons (f₂ 0 y₀) (f₁' x'))) -
                w₂ 0 y₀ * U11Q.prob W₂' (fun y' => A (Fin.cons (f₂ 0 y₀) (f₂' y'))))|
          ≤ ∑ y₀ : Ω₂ 0,
              |w₂ 0 y₀ * (U11Q.prob W₁' (fun x' => A (Fin.cons (f₂ 0 y₀) (f₁' x'))) -
                U11Q.prob W₂' (fun y' => A (Fin.cons (f₂ 0 y₀) (f₂' y'))))| := by
            simpa only [mul_sub] using Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ y₀ : Ω₂ 0, w₂ 0 y₀ * ∑ i : Fin b, δ i.succ := by
            refine Finset.sum_le_sum fun y₀ _ => ?_
            rw [abs_mul, abs_of_nonneg (hw₂_nn 0 y₀)]
            exact mul_le_mul_of_nonneg_left
              (prob_pi_sub_le_sum (fun i => w₁ i.succ) (fun i => w₂ i.succ)
                (fun i => hw₁_nn i.succ) (fun i => hw₁_sum i.succ)
                (fun i => hw₂_nn i.succ) (fun i => hw₂_sum i.succ)
                (fun i => f₁ i.succ) (fun i => f₂ i.succ)
                (fun i => δ i.succ) (fun i => hδ i.succ)
                (fun z => A (Fin.cons (f₂ 0 y₀) z)))
              (hw₂_nn 0 y₀)
        _ = ∑ i : Fin b, δ i.succ := by rw [← Finset.sum_mul, hw₂_sum 0, one_mul]
    have htri : |P11 - P22| ≤ |P11 - P21| + |P21 - P22| := by
      have heq : P11 - P22 = (P11 - P21) + (P21 - P22) := by ring
      rw [heq]
      exact abs_add_le _ _
    rw [Fin.sum_univ_succ]
    linarith

/-- Specialization of `prob_pi_sub_le_sum` to `b` identically distributed copies. -/
theorem prob_pi_const_sub_le {α Ω₁ Ω₂ : Type*} {b : ℕ} [Fintype Ω₁] [Fintype Ω₂]
    (w₁ : Ω₁ → ℝ) (w₂ : Ω₂ → ℝ)
    (hw₁_nn : ∀ x, 0 ≤ w₁ x) (hw₁_sum : ∑ x, w₁ x = 1)
    (hw₂_nn : ∀ y, 0 ≤ w₂ y) (hw₂_sum : ∑ y, w₂ y = 1)
    (f₁ : Ω₁ → α) (f₂ : Ω₂ → α) {δ : ℝ}
    (hδ : ∀ E : α → Prop,
      |U11Q.prob w₁ (fun x => E (f₁ x)) - U11Q.prob w₂ (fun y => E (f₂ y))| ≤ δ)
    (A : (Fin b → α) → Prop) :
    |U11Q.prob (prodWeight b w₁) (fun x => A (fun i => f₁ (x i))) -
      U11Q.prob (prodWeight b w₂) (fun y => A (fun i => f₂ (y i)))| ≤ (b : ℝ) * δ := by
  have h := prob_pi_sub_le_sum (Ω₁ := fun _ : Fin b => Ω₁) (Ω₂ := fun _ : Fin b => Ω₂)
    (fun _ => w₁) (fun _ => w₂) (fun _ => hw₁_nn) (fun _ => hw₁_sum)
    (fun _ => hw₂_nn) (fun _ => hw₂_sum) (fun _ => f₁) (fun _ => f₂)
    (fun _ => δ) (fun _ => hδ) A
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h
  exact h

/-! ## Product-space marginal lemmas -/

lemma sum_smul_prod_fst {α β E : Type*} [Fintype α] [Fintype β]
    [AddCommGroup E] [Module ℝ E]
    (wA : α → ℝ) (wB : β → ℝ) (hwB : ∑ b, wB b = 1) (f : α → E) :
    ∑ z : α × β, (wA z.1 * wB z.2) • f z.1 = ∑ a : α, wA a • f a := by
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun a _ => ?_
  have h : ∑ b : β, (wA a * wB b) • f a = (∑ b : β, wA a * wB b) • f a :=
    (Finset.sum_smul ..).symm
  rw [h, ← Finset.mul_sum, hwB, mul_one]

lemma sum_smul_prod_snd {α β E : Type*} [Fintype α] [Fintype β]
    [AddCommGroup E] [Module ℝ E]
    (wA : α → ℝ) (wB : β → ℝ) (hwA : ∑ a, wA a = 1) (g : β → E) :
    ∑ z : α × β, (wA z.1 * wB z.2) • g z.2 = ∑ b : β, wB b • g b := by
  rw [Fintype.sum_prod_type, Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => ?_
  have h : ∑ a : α, (wA a * wB b) • g b = (∑ a : α, wA a * wB b) • g b :=
    (Finset.sum_smul ..).symm
  rw [h, ← Finset.sum_mul, hwA, one_mul]

lemma sum_mul_prod_fst {α β : Type*} [Fintype α] [Fintype β]
    (wA : α → ℝ) (wB : β → ℝ) (hwB : ∑ b, wB b = 1) (f : α → ℝ) :
    ∑ z : α × β, (wA z.1 * wB z.2) * f z.1 = ∑ a : α, wA a * f a := by
  simpa [smul_eq_mul] using sum_smul_prod_fst wA wB hwB f

lemma sum_mul_prod_snd {α β : Type*} [Fintype α] [Fintype β]
    (wA : α → ℝ) (wB : β → ℝ) (hwA : ∑ a, wA a = 1) (g : β → ℝ) :
    ∑ z : α × β, (wA z.1 * wB z.2) * g z.2 = ∑ b : β, wB b * g b := by
  simpa [smul_eq_mul] using sum_smul_prod_snd wA wB hwA g

lemma finLaw_prod_fst {α β γ : Type*} [Fintype α] [Fintype β] [MeasurableSpace γ]
    {wA : α → ℝ} {wB : β → ℝ}
    (hwA : ∀ a, 0 ≤ wA a) (hwB : ∀ b, 0 ≤ wB b) (hwB1 : ∑ b, wB b = 1) (f : α → γ) :
    U11N3.finLaw (fun z : α × β => wA z.1 * wB z.2) (fun z => f z.1) = U11N3.finLaw wA f := by
  ext A hA
  have hw : ∀ z : α × β, 0 ≤ wA z.1 * wB z.2 := fun z => mul_nonneg (hwA z.1) (hwB z.2)
  rw [U11N3.finLaw_apply hw (fun z => f z.1) hA, U11N3.finLaw_apply hwA f hA]
  congr 1
  exact sum_mul_prod_fst wA wB hwB1 (fun a => U11Q.ind (f a ∈ A))

lemma finLaw_prod_snd {α β γ : Type*} [Fintype α] [Fintype β] [MeasurableSpace γ]
    {wA : α → ℝ} {wB : β → ℝ}
    (hwA : ∀ a, 0 ≤ wA a) (hwB : ∀ b, 0 ≤ wB b) (hwA1 : ∑ a, wA a = 1) (g : β → γ) :
    U11N3.finLaw (fun z : α × β => wA z.1 * wB z.2) (fun z => g z.2) = U11N3.finLaw wB g := by
  ext A hA
  have hw : ∀ z : α × β, 0 ≤ wA z.1 * wB z.2 := fun z => mul_nonneg (hwA z.1) (hwB z.2)
  rw [U11N3.finLaw_apply hw (fun z => g z.2) hA, U11N3.finLaw_apply hwB g hA]
  congr 1
  exact sum_mul_prod_snd wA wB hwA1 (fun b => U11Q.ind (g b ∈ A))

end U11N23

end
