import Mathlib

/-!
# Finite probability bookkeeping

Probabilities on finite spaces given by nonnegative weights, the union bound, and the product
space of `N` repetitions drawn from a kernel `kap a`, with the two product facts used for the
testing argument: the marginal of one repetition and the probability that no repetition lies in a
given event.
-/

noncomputable section
open Finset

namespace U11Q

open Classical in
/-- Indicator of a proposition as a real number. -/
def ind (P : Prop) : ℝ := if P then 1 else 0

lemma ind_nonneg (P : Prop) : 0 ≤ ind P := by unfold ind; split_ifs <;> norm_num
lemma ind_le_one (P : Prop) : ind P ≤ 1 := by unfold ind; split_ifs <;> norm_num

lemma ind_mono {P Q : Prop} (h : P → Q) : ind P ≤ ind Q := by
  unfold ind; by_cases h1 : P
  · simp [h1, h h1]
  · simp [h1]; split_ifs <;> norm_num

lemma ind_and (P Q : Prop) : ind (P ∧ Q) = ind P * ind Q := by
  unfold ind; split_ifs <;> simp_all

lemma ind_not (P : Prop) : ind (¬ P) = 1 - ind P := by
  unfold ind; split_ifs <;> simp_all

lemma ind_forall {ι : Type*} [Fintype ι] (P : ι → Prop) : ind (∀ k, P k) = ∏ k, ind (P k) := by
  unfold ind
  by_cases h : ∀ k, P k
  · simp [h]
  · obtain ⟨k, hk⟩ := not_forall.1 h
    rw [if_neg h]
    symm
    exact Finset.prod_eq_zero (Finset.mem_univ k) (by simp [hk])

lemma ind_exists_le {ι : Type*} (s : Finset ι) (P : ι → Prop) :
    ind (∃ i ∈ s, P i) ≤ ∑ i ∈ s, ind (P i) := by
  classical
  by_cases h : ∃ i ∈ s, P i
  · obtain ⟨i, hi, hP⟩ := h
    have h1 : ind (∃ i ∈ s, P i) ≤ 1 := ind_le_one _
    have h2 : 1 ≤ ∑ i ∈ s, ind (P i) := by
      calc (1 : ℝ) = ind (P i) := by simp [ind, hP]
        _ ≤ ∑ i ∈ s, ind (P i) :=
          Finset.single_le_sum (f := fun i => ind (P i)) (fun j _ => ind_nonneg _) hi
    linarith
  · have : ind (∃ i ∈ s, P i) = 0 := by simp [ind, h]
    rw [this]; exact Finset.sum_nonneg (fun _ _ => ind_nonneg _)

/-- Probability of an event for the weights `w` on a finite space. -/
def prob {Ω : Type*} [Fintype Ω] (w : Ω → ℝ) (A : Ω → Prop) : ℝ := ∑ ω, w ω * ind (A ω)

section
variable {Ω : Type*} [Fintype Ω] {w : Ω → ℝ}

lemma prob_nonneg (hw : ∀ ω, 0 ≤ w ω) (A : Ω → Prop) : 0 ≤ prob w A :=
  Finset.sum_nonneg (fun ω _ => mul_nonneg (hw ω) (ind_nonneg _))

lemma prob_mono (hw : ∀ ω, 0 ≤ w ω) {A B : Ω → Prop} (h : ∀ ω, A ω → B ω) :
    prob w A ≤ prob w B :=
  Finset.sum_le_sum (fun ω _ => mul_le_mul_of_nonneg_left (ind_mono (h ω)) (hw ω))

lemma prob_le_one (hw : ∀ ω, 0 ≤ w ω) (h1 : ∑ ω, w ω = 1) (A : Ω → Prop) : prob w A ≤ 1 := by
  calc prob w A ≤ ∑ ω, w ω := Finset.sum_le_sum (fun ω _ => by
        have := ind_le_one (A ω); have := hw ω; nlinarith)
    _ = 1 := h1

/-- Union bound. -/
lemma prob_exists_le (hw : ∀ ω, 0 ≤ w ω) {ι : Type*} (s : Finset ι) (A : ι → Ω → Prop) :
    prob w (fun ω => ∃ i ∈ s, A i ω) ≤ ∑ i ∈ s, prob w (A i) := by
  unfold prob
  rw [Finset.sum_comm]
  exact Finset.sum_le_sum (fun ω _ => by
    rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (ind_exists_le s (fun i => A i ω)) (hw ω))

lemma prob_or_le (hw : ∀ ω, 0 ≤ w ω) (A B : Ω → Prop) :
    prob w (fun ω => A ω ∨ B ω) ≤ prob w A + prob w B := by
  unfold prob
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum (fun ω _ => ?_)
  have : ind (A ω ∨ B ω) ≤ ind (A ω) + ind (B ω) := by
    by_cases ha : A ω
    · have := ind_le_one (A ω); have := ind_nonneg (B ω); have := ind_le_one (A ω ∨ B ω)
      have h1 : ind (A ω) = 1 := by simp [ind, ha]
      linarith
    · by_cases hb : B ω
      · have h1 : ind (B ω) = 1 := by simp [ind, hb]
        have := ind_le_one (A ω ∨ B ω); have := ind_nonneg (A ω); linarith
      · have : ind (A ω ∨ B ω) = 0 := by simp [ind, ha, hb]
        have := ind_nonneg (A ω); have := ind_nonneg (B ω); linarith
  nlinarith [hw ω]

end

/-! ### Product of repetitions -/

section Prod
variable {W Z : Type} [Fintype W] [Fintype Z]

/-- Weight of `(a, zs)`: `a` has weight `μ a`, and given `a` the `N` repetitions are independent
with law `kap a`. -/
def pw (N : ℕ) (μ : W → ℝ) (kap : W → Z → ℝ) (x : W × (Fin N → Z)) : ℝ :=
  μ x.1 * ∏ k, kap x.1 (x.2 k)

lemma sum_pi_prod (N : ℕ) (f : Fin N → Z → ℝ) :
    ∑ zs : Fin N → Z, ∏ k, f k (zs k) = ∏ k, ∑ z, f k z := by
  have := Finset.prod_univ_sum (fun _ : Fin N => (Finset.univ : Finset Z)) f
  rw [Fintype.piFinset_univ] at this
  exact this.symm

lemma pw_nonneg (N : ℕ) {μ : W → ℝ} {kap : W → Z → ℝ} (hμ : ∀ a, 0 ≤ μ a)
    (hk : ∀ a z, 0 ≤ kap a z) (x : W × (Fin N → Z)) : 0 ≤ pw N μ kap x :=
  mul_nonneg (hμ _) (Finset.prod_nonneg (fun _ _ => hk _ _))

lemma pw_sum (N : ℕ) {μ : W → ℝ} {kap : W → Z → ℝ} (hμ1 : ∑ a, μ a = 1)
    (hk1 : ∀ a, ∑ z, kap a z = 1) : ∑ x, pw N μ kap x = 1 := by
  unfold pw
  rw [Fintype.sum_prod_type]
  have : ∀ a, ∑ zs : Fin N → Z, μ (a, zs).1 * ∏ k, kap (a, zs).1 (zs k) = μ a := by
    intro a
    simp only
    rw [← Finset.mul_sum, sum_pi_prod N (fun _ z => kap a z)]
    simp [hk1 a]
  simp [this, hμ1]

/-- Marginal of one repetition. -/
lemma pw_marginal (N : ℕ) (μ : W → ℝ) (kap : W → Z → ℝ) (hk1 : ∀ a, ∑ z, kap a z = 1)
    (k0 : Fin N) (Q : W → Z → Prop) :
    prob (pw N μ kap) (fun x => Q x.1 (x.2 k0)) = prob (fun x : W × Z => μ x.1 * kap x.1 x.2)
      (fun x => Q x.1 x.2) := by
  unfold prob pw
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl (fun a _ => ?_)
  have h : ∀ zs : Fin N → Z, (μ a * ∏ k, kap a (zs k)) * ind (Q a (zs k0))
      = μ a * ∏ k, (kap a (zs k) * (if k = k0 then ind (Q a (zs k)) else 1)) := by
    intro zs
    have e1 := Finset.prod_mul_distrib (s := (Finset.univ : Finset (Fin N)))
      (f := fun k => kap a (zs k)) (g := fun k => if k = k0 then ind (Q a (zs k)) else 1)
    have : ∏ k, (if k = k0 then ind (Q a (zs k)) else 1) = ind (Q a (zs k0)) := by
      rw [Finset.prod_eq_single k0]
      · simp
      · intro b _ hb; simp [hb]
      · simp
    rw [e1, this]; ring
  have h' : ∑ zs : Fin N → Z, (μ a * ∏ k, kap a (zs k)) * ind (Q a (zs k0))
      = ∑ zs : Fin N → Z, μ a * ∏ k, (kap a (zs k) * (if k = k0 then ind (Q a (zs k)) else 1)) :=
    Finset.sum_congr rfl (fun zs _ => h zs)
  show ∑ zs : Fin N → Z, (μ a * ∏ k, kap a (zs k)) * ind (Q a (zs k0)) = _
  rw [h', ← Finset.mul_sum,
    sum_pi_prod N (fun k z => kap a z * (if k = k0 then ind (Q a z) else 1))]
  have : ∏ k : Fin N, ∑ z, kap a z * (if k = k0 then ind (Q a z) else 1)
      = ∑ z, kap a z * ind (Q a z) := by
    rw [Finset.prod_eq_single k0]
    · simp
    · intro b _ hb; simp [hb, hk1 a]
    · simp
  rw [this, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun z _ => ?_)
  ring

/-- Probability that no repetition lies in the event `R a`. -/
lemma pw_none (N : ℕ) (μ : W → ℝ) (kap : W → Z → ℝ) (hk1 : ∀ a, ∑ z, kap a z = 1)
    (R : W → Z → Prop) (G : W → Prop) :
    prob (pw N μ kap) (fun x => G x.1 ∧ ∀ k, ¬ R x.1 (x.2 k)) =
      ∑ a, μ a * ind (G a) * (1 - ∑ z, kap a z * ind (R a z)) ^ N := by
  unfold prob pw
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl (fun a _ => ?_)
  have h : ∀ zs : Fin N → Z, (μ a * ∏ k, kap a (zs k)) * ind (G a ∧ ∀ k, ¬ R a (zs k))
      = μ a * ind (G a) * ∏ k, (kap a (zs k) * ind (¬ R a (zs k))) := by
    intro zs
    have e1 := Finset.prod_mul_distrib (s := (Finset.univ : Finset (Fin N)))
      (f := fun k => kap a (zs k)) (g := fun k => ind (¬ R a (zs k)))
    rw [ind_and, ind_forall, e1]; ring
  have h' : ∑ zs : Fin N → Z, (μ a * ∏ k, kap a (zs k)) * ind (G a ∧ ∀ k, ¬ R a (zs k))
      = ∑ zs : Fin N → Z, μ a * ind (G a) * ∏ k, (kap a (zs k) * ind (¬ R a (zs k))) :=
    Finset.sum_congr rfl (fun zs _ => h zs)
  show ∑ zs : Fin N → Z, (μ a * ∏ k, kap a (zs k)) * ind (G a ∧ ∀ k, ¬ R a (zs k)) = _
  rw [h', ← Finset.mul_sum, sum_pi_prod N (fun _ z => kap a z * ind (¬ R a z))]
  have : ∑ z, kap a z * ind (¬ R a z) = 1 - ∑ z, kap a z * ind (R a z) := by
    simp_rw [ind_not, mul_sub, mul_one, Finset.sum_sub_distrib, hk1 a]
  rw [this]; simp

end Prod

end U11Q
