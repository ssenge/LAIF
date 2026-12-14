import OffSelfPred.Flow

/-!
# The occupancy-flow lemma on finite observation, latent and action sets

Observations `X`, latent states `S` and actions `A` are finite. The true system has an initial law `ρ₀` and
transitions `P h x a` on observations; the observation policy is `π h x a`. Its occupancy `occ h x a` is the law of
`(x_h, a_h)`. The decoder `φ : X → S` maps it to the latent occupancy `lat φ (occ h)`, the law of `(φ x_h, a_h)`.
A latent model has an initial law `m₀`, transitions `M h s a` and mean rewards `r̂ h s a ∈ [0, 1]`; the Markov
latent policy `π̄` is the conditional law of `a_h` given `φ x_h` (hypothesis `hq`, satisfiable by `pibar_spec`),
and `mocc h s a` is its occupancy in the model.

* `gap_zero`: the initial occupancy gap equals the total variation between `m₀` and the decoded initial law.
* `gap_succ`: `δ_{h+1} ≤ δ_h + e_h` with `e_h = E_{occ h} TV(M h (φ x) a, φ♯P h x a)`.
* `value_step`: at each step the expected rewards differ by at most `e^r_h + δ_h`, where
  `e^r_h = E_{occ h} |r h x a - r̂ h (φ x) a|`.
* `occupancy_flow`: the values differ by at most `Σ_{h<H} (e^r_h + δ_h) ≤ H (e_init + Σ_{h<H} (e_h + e^r_h))`.
* `occupancy_flow_tight`: an instance where the bound holds with equality and the gap is positive.
-/

open Finset

namespace OffSelfPred

section TV

variable {ι : Type*} [Fintype ι]

/-- Total variation distance between two vectors: half their `ℓ¹` distance. -/
noncomputable def tv (p q : ι → ℝ) : ℝ := (∑ i, |p i - q i|) / 2

theorem tv_nonneg (p q : ι → ℝ) : 0 ≤ tv p q := by
  unfold tv; have := sum_nonneg fun i (_ : i ∈ univ) => abs_nonneg (p i - q i); positivity

/-- For two vectors of equal mass and `f ∈ [0, 1]`, the means differ by at most the total variation. -/
theorem mean_diff_le_tv (p q f : ι → ℝ) (hpq : ∑ i, p i = ∑ i, q i) (hf0 : ∀ i, 0 ≤ f i)
    (hf1 : ∀ i, f i ≤ 1) : |∑ i, p i * f i - ∑ i, q i * f i| ≤ tv p q := by
  have hz : ∑ i, (p i - q i) * (1 / 2 : ℝ) = 0 := by
    rw [← sum_mul, sum_sub_distrib, hpq, sub_self, zero_mul]
  have h1 : ∑ i, p i * f i - ∑ i, q i * f i = ∑ i, (p i - q i) * (f i - 1 / 2) := by
    rw [← sum_sub_distrib]
    calc ∑ i, (p i * f i - q i * f i)
        = ∑ i, (p i - q i) * (f i - 1 / 2) + ∑ i, (p i - q i) * (1 / 2 : ℝ) := by
          rw [← sum_add_distrib]; exact sum_congr rfl fun i _ => by ring
      _ = _ := by rw [hz, add_zero]
  rw [h1, tv, sum_div]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => ?_)
  rw [abs_mul]
  have : |f i - 1 / 2| ≤ 1 / 2 := abs_le.mpr ⟨by linarith [hf0 i], by linarith [hf1 i]⟩
  calc |p i - q i| * |f i - 1 / 2| ≤ |p i - q i| * (1 / 2) :=
        mul_le_mul_of_nonneg_left this (abs_nonneg _)
    _ = |p i - q i| / 2 := by ring

end TV

variable {X S A : Type*} [Fintype X] [Fintype S] [Fintype A] [DecidableEq S]

/-- Pushforward of a vector on observations along the decoder. -/
def push (φ : X → S) (p : X → ℝ) (s : S) : ℝ := ∑ x ∈ univ.filter (fun x => φ x = s), p x

/-- Latent occupancy: the law of `(φ x, a)`. -/
def lat (φ : X → S) (d : X → A → ℝ) (s : S) (a : A) : ℝ := push φ (fun x => d x a) s

theorem sum_mul_push (φ : X → S) (p : X → ℝ) (f : S → ℝ) :
    ∑ s, f s * push φ p s = ∑ x, f (φ x) * p x := by
  simp only [push, mul_sum]
  rw [← sum_fiberwise univ φ (fun x => f (φ x) * p x)]
  refine sum_congr rfl fun s _ => sum_congr rfl fun x hx => ?_
  rw [(mem_filter.mp hx).2]

/-- Grouping observations by their decoded state. -/
theorem sum_group (φ : X → S) (d : X → A → ℝ) (g : S → A → ℝ) :
    ∑ x, ∑ a, d x a * g (φ x) a = ∑ s, ∑ a, lat φ d s a * g s a := by
  rw [sum_comm]
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun a _ => ?_
  have := sum_mul_push φ (fun x => d x a) (fun s => g s a)
  simp only [lat]
  rw [show ∑ s, push φ (fun x => d x a) s * g s a = ∑ s, g s a * push φ (fun x => d x a) s from
    sum_congr rfl fun s _ => mul_comm _ _, this]
  exact sum_congr rfl fun x _ => mul_comm _ _

theorem sum_lat (φ : X → S) (d : X → A → ℝ) : ∑ s, ∑ a, lat φ d s a = ∑ x, ∑ a, d x a := by
  have := sum_group φ d (fun _ _ => 1)
  simpa using this.symm

/-- Occupancy of the observation policy in the true system. -/
noncomputable def occ (ρ₀ : X → ℝ) (P : ℕ → X → A → X → ℝ) (π : ℕ → X → A → ℝ) : ℕ → X → A → ℝ
  | 0 => fun x a => ρ₀ x * π 0 x a
  | h + 1 => fun x' a' => (∑ x, ∑ a, occ ρ₀ P π h x a * P h x a x') * π (h + 1) x' a'

/-- Occupancy of the latent policy in the latent model. -/
noncomputable def mocc (m₀ : S → ℝ) (M : ℕ → S → A → S → ℝ) (pb : ℕ → S → A → ℝ) : ℕ → S → A → ℝ
  | 0 => fun s a => m₀ s * pb 0 s a
  | h + 1 => fun s' a' => (∑ s, ∑ a, mocc m₀ M pb h s a * M h s a s') * pb (h + 1) s' a'

/-- Occupancy gap: total variation between two laws on `S × A`. -/
noncomputable def gap (q q' : S → A → ℝ) : ℝ := (∑ s, ∑ a, |q s a - q' s a|) / 2

section Laws

variable (ρ₀ : X → ℝ) (P : ℕ → X → A → X → ℝ) (π : ℕ → X → A → ℝ)

theorem occ_nonneg (hρ : ∀ x, 0 ≤ ρ₀ x) (hP : ∀ h x a x', 0 ≤ P h x a x') (hπ : ∀ h x a, 0 ≤ π h x a) :
    ∀ h x a, 0 ≤ occ ρ₀ P π h x a
  | 0, x, a => mul_nonneg (hρ x) (hπ 0 x a)
  | h + 1, x', a' => by
    simp only [occ]
    exact mul_nonneg (sum_nonneg fun x _ => sum_nonneg fun a _ =>
      mul_nonneg (occ_nonneg hρ hP hπ h x a) (hP h x a x')) (hπ _ _ _)

theorem occ_sum (hρ : ∑ x, ρ₀ x = 1) (hP : ∀ h x a, ∑ x', P h x a x' = 1) (hπ : ∀ h x, ∑ a, π h x a = 1) :
    ∀ h, ∑ x, ∑ a, occ ρ₀ P π h x a = 1
  | 0 => by simp only [occ, ← mul_sum, hπ, mul_one]; exact hρ
  | h + 1 => by
    simp only [occ, ← mul_sum, hπ, mul_one]
    calc ∑ x', ∑ x, ∑ a, occ ρ₀ P π h x a * P h x a x' = ∑ x, ∑ a, ∑ x', occ ρ₀ P π h x a * P h x a x' := by
          rw [sum_comm]; exact sum_congr rfl fun x _ => sum_comm
      _ = 1 := by simp only [← mul_sum, hP, mul_one]; exact occ_sum hρ hP hπ h

/-- The decoded law of the next observation. -/
theorem lat_marg_succ (φ : X → S) (hπ : ∀ h x, ∑ a, π h x a = 1) (h : ℕ) (s' : S) :
    ∑ a', lat φ (occ ρ₀ P π (h + 1)) s' a' = ∑ x, ∑ a, occ ρ₀ P π h x a * push φ (P h x a) s' := by
  simp only [lat, push, occ]
  conv_lhs => rw [sum_comm]
  simp only [← mul_sum, hπ, mul_one]
  simp only [mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun x _ => sum_comm

theorem lat_marg_zero (φ : X → S) (hπ : ∀ h x, ∑ a, π h x a = 1) (s : S) :
    ∑ a, lat φ (occ ρ₀ P π 0) s a = push φ ρ₀ s := by
  simp only [lat, push, occ]
  rw [sum_comm]
  simp only [← mul_sum, hπ, mul_one]

end Laws

theorem mocc_sum (m₀ : S → ℝ) (M : ℕ → S → A → S → ℝ) (pb : ℕ → S → A → ℝ) (hm : ∑ s, m₀ s = 1)
    (hM : ∀ h s a, ∑ s', M h s a s' = 1) (hpb : ∀ h s, ∑ a, pb h s a = 1) :
    ∀ h, ∑ s, ∑ a, mocc m₀ M pb h s a = 1
  | 0 => by simp only [mocc, ← mul_sum, hpb, mul_one]; exact hm
  | h + 1 => by
    simp only [mocc, ← mul_sum, hpb, mul_one]
    calc ∑ s', ∑ s, ∑ a, mocc m₀ M pb h s a * M h s a s' = ∑ s, ∑ a, ∑ s', mocc m₀ M pb h s a * M h s a s' := by
          rw [sum_comm]; exact sum_congr rfl fun s _ => sum_comm
      _ = 1 := by simp only [← mul_sum, hM, mul_one]; exact mocc_sum m₀ M pb hm hM hpb h

/-- Mixing two state laws with the same policy keeps their `ℓ¹` distance. -/
theorem sum_abs_mix (m m' : S → ℝ) (pb : S → A → ℝ) (hpb0 : ∀ s a, 0 ≤ pb s a) (hpb1 : ∀ s, ∑ a, pb s a = 1) :
    ∑ s, ∑ a, |m s * pb s a - m' s * pb s a| = ∑ s, |m s - m' s| := by
  refine sum_congr rfl fun s _ => ?_
  have : ∀ a, |m s * pb s a - m' s * pb s a| = |m s - m' s| * pb s a := fun a => by
    rw [← sub_mul, abs_mul, abs_of_nonneg (hpb0 s a)]
  simp only [this, ← mul_sum, hpb1, mul_one]

/-- One step of the flow, for a general occupancy `d`, pushed laws `Pp` and latent occupancy `qh`. -/
theorem step_bound (φ : X → S) (d : X → A → ℝ) (qh : S → A → ℝ) (Pp : X → A → S → ℝ) (M : S → A → S → ℝ)
    (hd : ∀ x a, 0 ≤ d x a) (hM0 : ∀ s a s', 0 ≤ M s a s') (hM1 : ∀ s a, ∑ s', M s a s' = 1) :
    (∑ s', |∑ x, ∑ a, d x a * Pp x a s' - ∑ s, ∑ a, qh s a * M s a s'|) / 2 ≤
      gap (lat φ d) qh + ∑ x, ∑ a, d x a * tv (M (φ x) a) (Pp x a) := by
  have hdec : ∀ s', ∑ x, ∑ a, d x a * Pp x a s' - ∑ s, ∑ a, qh s a * M s a s' =
      ∑ x, ∑ a, d x a * (Pp x a s' - M (φ x) a s') + ∑ s, ∑ a, (lat φ d s a - qh s a) * M s a s' := by
    intro s'
    have hg := sum_group φ d (fun s a => M s a s')
    simp only [mul_sub, sub_mul, sum_sub_distrib]
    rw [hg]; ring
  have e1 : ∑ s', ∑ x, ∑ a, d x a * |Pp x a s' - M (φ x) a s'| =
      ∑ x, ∑ a, d x a * ∑ s', |M (φ x) a s' - Pp x a s'| := by
    rw [sum_comm]; refine sum_congr rfl fun x _ => ?_
    rw [sum_comm]; refine sum_congr rfl fun a _ => ?_
    rw [mul_sum]; exact sum_congr rfl fun s' _ => by rw [abs_sub_comm]
  have e2 : ∑ s', ∑ s, ∑ a, |lat φ d s a - qh s a| * M s a s' = ∑ s, ∑ a, |lat φ d s a - qh s a| := by
    rw [sum_comm]; refine sum_congr rfl fun s _ => ?_
    rw [sum_comm]; refine sum_congr rfl fun a _ => ?_
    rw [← mul_sum, hM1, mul_one]
  have hle : ∑ s', |∑ x, ∑ a, d x a * Pp x a s' - ∑ s, ∑ a, qh s a * M s a s'| ≤
      ∑ s', ∑ x, ∑ a, d x a * |Pp x a s' - M (φ x) a s'| +
        ∑ s', ∑ s, ∑ a, |lat φ d s a - qh s a| * M s a s' := by
    rw [← sum_add_distrib]
    refine sum_le_sum fun s' _ => ?_
    rw [hdec s']
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun x _ =>
        (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun a _ => ?_))
      rw [abs_mul, abs_of_nonneg (hd x a)]
    · refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun s _ =>
        (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun a _ => ?_))
      rw [abs_mul, abs_of_nonneg (hM0 s a s')]
  rw [e1, e2] at hle
  have hr : gap (lat φ d) qh + ∑ x, ∑ a, d x a * tv (M (φ x) a) (Pp x a) =
      (∑ s, ∑ a, |lat φ d s a - qh s a| + ∑ x, ∑ a, d x a * ∑ s', |M (φ x) a s' - Pp x a s'|) / 2 := by
    simp only [gap, tv, mul_div_assoc', ← sum_div]
    ring
  rw [hr]
  linarith

section Flow

variable (φ : X → S) (ρ₀ : X → ℝ) (P : ℕ → X → A → X → ℝ) (π : ℕ → X → A → ℝ)
  (m₀ : S → ℝ) (M : ℕ → S → A → S → ℝ) (pb : ℕ → S → A → ℝ)

/-- The per-step model error along the observation policy. -/
noncomputable def stepErr (h : ℕ) : ℝ :=
  ∑ x, ∑ a, occ ρ₀ P π h x a * tv (M h (φ x) a) (push φ (P h x a))

theorem gap_zero (hπ1 : ∀ h x, ∑ a, π h x a = 1) (hpb0 : ∀ h s a, 0 ≤ pb h s a)
    (hpb1 : ∀ h s, ∑ a, pb h s a = 1)
    (hq : ∀ h s a, lat φ (occ ρ₀ P π h) s a = (∑ a', lat φ (occ ρ₀ P π h) s a') * pb h s a) :
    gap (lat φ (occ ρ₀ P π 0)) (mocc m₀ M pb 0) = tv m₀ (push φ ρ₀) := by
  unfold gap tv
  have : ∀ s a, lat φ (occ ρ₀ P π 0) s a = push φ ρ₀ s * pb 0 s a := fun s a => by
    rw [hq 0 s a, lat_marg_zero ρ₀ P π φ hπ1 s]
  simp only [this, mocc]
  rw [sum_abs_mix _ _ _ (hpb0 0) (hpb1 0)]
  congr 1
  exact sum_congr rfl fun s _ => abs_sub_comm _ _

theorem gap_succ (hρ0 : ∀ x, 0 ≤ ρ₀ x) (hP0 : ∀ h x a x', 0 ≤ P h x a x') (hπ0 : ∀ h x a, 0 ≤ π h x a)
    (hπ1 : ∀ h x, ∑ a, π h x a = 1) (hM0 : ∀ h s a s', 0 ≤ M h s a s') (hM1 : ∀ h s a, ∑ s', M h s a s' = 1)
    (hpb0 : ∀ h s a, 0 ≤ pb h s a) (hpb1 : ∀ h s, ∑ a, pb h s a = 1)
    (hq : ∀ h s a, lat φ (occ ρ₀ P π h) s a = (∑ a', lat φ (occ ρ₀ P π h) s a') * pb h s a) (h : ℕ) :
    gap (lat φ (occ ρ₀ P π (h + 1))) (mocc m₀ M pb (h + 1)) ≤
      gap (lat φ (occ ρ₀ P π h)) (mocc m₀ M pb h) + stepErr φ ρ₀ P π M h := by
  have hl : ∀ s a, lat φ (occ ρ₀ P π (h + 1)) s a =
      (∑ x, ∑ a, occ ρ₀ P π h x a * push φ (P h x a) s) * pb (h + 1) s a := fun s a => by
    rw [hq (h + 1) s a, lat_marg_succ ρ₀ P π φ hπ1 h s]
  have hgap : gap (lat φ (occ ρ₀ P π (h + 1))) (mocc m₀ M pb (h + 1)) =
      (∑ s', |∑ x, ∑ a, occ ρ₀ P π h x a * push φ (P h x a) s' -
        ∑ s, ∑ a, mocc m₀ M pb h s a * M h s a s'|) / 2 := by
    unfold gap
    simp only [hl]
    simp only [mocc]
    rw [sum_abs_mix _ _ _ (hpb0 (h + 1)) (hpb1 (h + 1))]
  rw [hgap]
  exact step_bound φ (occ ρ₀ P π h) (mocc m₀ M pb h) (fun x a => push φ (P h x a)) (M h)
    (occ_nonneg ρ₀ P π hρ0 hP0 hπ0 h) (hM0 h) (hM1 h)

/-- At each step the expected rewards differ by at most the reward error plus the occupancy gap. -/
theorem value_step (r : ℕ → X → A → ℝ) (rh : ℕ → S → A → ℝ) (hρ0 : ∀ x, 0 ≤ ρ₀ x) (hρ1 : ∑ x, ρ₀ x = 1)
    (hP0 : ∀ h x a x', 0 ≤ P h x a x') (hP1 : ∀ h x a, ∑ x', P h x a x' = 1) (hπ0 : ∀ h x a, 0 ≤ π h x a)
    (hπ1 : ∀ h x, ∑ a, π h x a = 1) (hm1 : ∑ s, m₀ s = 1) (hM1 : ∀ h s a, ∑ s', M h s a s' = 1)
    (hpb1 : ∀ h s, ∑ a, pb h s a = 1) (hr0 : ∀ h s a, 0 ≤ rh h s a) (hr1 : ∀ h s a, rh h s a ≤ 1) (h : ℕ) :
    |∑ x, ∑ a, occ ρ₀ P π h x a * r h x a - ∑ s, ∑ a, mocc m₀ M pb h s a * rh h s a| ≤
      ∑ x, ∑ a, occ ρ₀ P π h x a * |r h x a - rh h (φ x) a| +
        gap (lat φ (occ ρ₀ P π h)) (mocc m₀ M pb h) := by
  have hg := sum_group φ (occ ρ₀ P π h) (rh h)
  have hsplit : ∑ x, ∑ a, occ ρ₀ P π h x a * r h x a - ∑ s, ∑ a, mocc m₀ M pb h s a * rh h s a =
      ∑ x, ∑ a, occ ρ₀ P π h x a * (r h x a - rh h (φ x) a) +
        (∑ s, ∑ a, lat φ (occ ρ₀ P π h) s a * rh h s a - ∑ s, ∑ a, mocc m₀ M pb h s a * rh h s a) := by
    simp only [mul_sub, sum_sub_distrib]; rw [hg]; ring
  rw [hsplit]
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun x _ =>
      (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun a _ => ?_))
    rw [abs_mul, abs_of_nonneg (occ_nonneg ρ₀ P π hρ0 hP0 hπ0 h x a)]
  · have hmass : ∑ p : S × A, lat φ (occ ρ₀ P π h) p.1 p.2 = ∑ p : S × A, mocc m₀ M pb h p.1 p.2 := by
      rw [Fintype.sum_prod_type', Fintype.sum_prod_type', sum_lat, occ_sum ρ₀ P π hρ1 hP1 hπ1 h,
        mocc_sum m₀ M pb hm1 hM1 hpb1 h]
    have := mean_diff_le_tv (fun p : S × A => lat φ (occ ρ₀ P π h) p.1 p.2)
      (fun p : S × A => mocc m₀ M pb h p.1 p.2) (fun p => rh h p.1 p.2) hmass (fun p => hr0 h p.1 p.2)
      (fun p => hr1 h p.1 p.2)
    have c1 := Fintype.sum_prod_type' (f := fun s a => lat φ (occ ρ₀ P π h) s a * rh h s a)
    have c2 := Fintype.sum_prod_type' (f := fun s a => mocc m₀ M pb h s a * rh h s a)
    have c3 := Fintype.sum_prod_type' (f := fun s a => |lat φ (occ ρ₀ P π h) s a - mocc m₀ M pb h s a|)
    rw [tv, c1, c2, c3] at this
    exact this

/-- **Occupancy-flow lemma.** The value of the observation policy in the true system and the value of the Markov
latent policy in the latent model differ by at most `Σ_{h<H} (e^r_h + δ_h)`, which is at most
`H (e_init + Σ_{h<H} (e_h + e^r_h))`. -/
theorem occupancy_flow (r : ℕ → X → A → ℝ) (rh : ℕ → S → A → ℝ) (H : ℕ) (hρ0 : ∀ x, 0 ≤ ρ₀ x)
    (hρ1 : ∑ x, ρ₀ x = 1) (hP0 : ∀ h x a x', 0 ≤ P h x a x') (hP1 : ∀ h x a, ∑ x', P h x a x' = 1)
    (hπ0 : ∀ h x a, 0 ≤ π h x a) (hπ1 : ∀ h x, ∑ a, π h x a = 1) (hm1 : ∑ s, m₀ s = 1)
    (hM0 : ∀ h s a s', 0 ≤ M h s a s') (hM1 : ∀ h s a, ∑ s', M h s a s' = 1) (hpb0 : ∀ h s a, 0 ≤ pb h s a)
    (hpb1 : ∀ h s, ∑ a, pb h s a = 1) (hr0 : ∀ h s a, 0 ≤ rh h s a) (hr1 : ∀ h s a, rh h s a ≤ 1)
    (hq : ∀ h s a, lat φ (occ ρ₀ P π h) s a = (∑ a', lat φ (occ ρ₀ P π h) s a') * pb h s a) :
    let er := fun h => ∑ x, ∑ a, occ ρ₀ P π h x a * |r h x a - rh h (φ x) a|
    let δ := fun h => gap (lat φ (occ ρ₀ P π h)) (mocc m₀ M pb h)
    |∑ h ∈ range H, ∑ x, ∑ a, occ ρ₀ P π h x a * r h x a -
        ∑ h ∈ range H, ∑ s, ∑ a, mocc m₀ M pb h s a * rh h s a| ≤ ∑ h ∈ range H, (er h + δ h) ∧
      ∑ h ∈ range H, (er h + δ h) ≤
        H * (tv m₀ (push φ ρ₀) + ∑ h ∈ range H, (stepErr φ ρ₀ P π M h + er h)) := by
  intro er δ
  have hocc := occ_nonneg ρ₀ P π hρ0 hP0 hπ0
  have her : ∀ h, 0 ≤ er h := fun h =>
    sum_nonneg fun x _ => sum_nonneg fun a _ => mul_nonneg (hocc h x a) (abs_nonneg _)
  have hes : ∀ h, 0 ≤ stepErr φ ρ₀ P π M h := fun h =>
    sum_nonneg fun x _ => sum_nonneg fun a _ => mul_nonneg (hocc h x a) (tv_nonneg _ _)
  constructor
  · rw [← sum_sub_distrib]
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun h _ => ?_)
    exact value_step φ ρ₀ P π m₀ M pb r rh hρ0 hρ1 hP0 hP1 hπ0 hπ1 hm1 hM1 hpb1 hr0 hr1 h
  · have h0 : δ 0 ≤ tv m₀ (push φ ρ₀) :=
      (gap_zero φ ρ₀ P π m₀ M pb hπ1 hpb0 hpb1 hq).le
    have hs : ∀ h, δ (h + 1) ≤ δ h + (stepErr φ ρ₀ P π M h + er h) := fun h => by
      have := gap_succ φ ρ₀ P π m₀ M pb hρ0 hP0 hπ0 hπ1 hM0 hM1 hpb0 hpb1 hq h
      linarith [her h]
    have hft := flow_total (fun h => stepErr φ ρ₀ P π M h + er h) δ (tv m₀ (push φ ρ₀)) H
      (fun h => add_nonneg (hes h) (her h)) h0 hs
    refine le_trans (sum_le_sum fun h _ => ?_) hft
    linarith [hes h]

end Flow

omit [Fintype S] [DecidableEq S] in
/-- The Markov latent policy `π̄(a | s) = q(s, a)/q(s)` (uniform where `q(s) = 0`) satisfies the hypothesis `hq`
of the lemma and is a probability vector. -/
theorem pibar_spec [Nonempty A] (q : S → A → ℝ) (hq0 : ∀ s a, 0 ≤ q s a) :
    let pb := fun s a => if ∑ a', q s a' = 0 then 1 / (Fintype.card A : ℝ) else q s a / ∑ a', q s a'
    (∀ s a, q s a = (∑ a', q s a') * pb s a) ∧ (∀ s a, 0 ≤ pb s a) ∧ ∀ s, ∑ a, pb s a = 1 := by
  intro pb
  have hc : (0 : ℝ) < Fintype.card A := by exact_mod_cast Fintype.card_pos
  refine ⟨fun s a => ?_, fun s a => ?_, fun s => ?_⟩
  · by_cases h : ∑ a', q s a' = 0
    · have : q s a = 0 := (sum_eq_zero_iff_of_nonneg fun a _ => hq0 s a).mp h a (mem_univ a)
      simp [h, this]
    · simp only [pb, h, ite_false]; field_simp
  · by_cases h : ∑ a', q s a' = 0
    · simp only [pb, h, ite_true]; positivity
    · simp only [pb, h, ite_false]
      exact div_nonneg (hq0 s a) (sum_nonneg fun a _ => hq0 s a)
  · by_cases h : ∑ a', q s a' = 0
    · simp only [pb, h, ite_true, sum_const, card_univ, nsmul_eq_mul]; field_simp
    · simp only [pb, h, ite_false, ← sum_div]; field_simp

/-- Non-vacuity: with one observation, state and action, true reward `1` and model reward `0` over one step, the
value gap is `1` and equals the bound `H (e_init + Σ (e_h + e^r_h)) = 1`. -/
theorem occupancy_flow_tight :
    let one3 : ℕ → Unit → Unit → Unit → ℝ := fun _ _ _ _ => 1
    let one2 : ℕ → Unit → Unit → ℝ := fun _ _ _ => 1
    |∑ h ∈ range 1, ∑ x, ∑ a, occ (fun _ : Unit => (1 : ℝ)) one3 one2 h x a * 1 -
        ∑ h ∈ range 1, ∑ s, ∑ a, mocc (fun _ : Unit => (1 : ℝ)) one3 one2 h s a * 0| = 1 ∧
      (1 : ℝ) * (tv (fun _ : Unit => (1 : ℝ)) (push id fun _ : Unit => 1) +
        ∑ h ∈ range 1, (stepErr id (fun _ : Unit => (1 : ℝ)) one3 one2 one3 h +
          ∑ x, ∑ a, occ (fun _ : Unit => (1 : ℝ)) one3 one2 h x a * |1 - 0|)) = 1 := by
  intro one3 one2
  simp [occ, stepErr, tv, push, one3, one2]

end OffSelfPred
