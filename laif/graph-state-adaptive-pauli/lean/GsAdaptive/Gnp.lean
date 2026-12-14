import Mathlib

/-!
# Independent Bernoulli configurations

Configurations are maps `G : E → Bool` on a finite set `E`, with weight
`wt p G = ∏ e, (if G e then p else 1 - p)` (independent Bernoulli(`p`) coordinates).

* `sum_wt`: the weights sum to one.
* `wt_determined`: if every configuration in `S` is determined on a set `I` by its values off
  `I`, then `S` has weight at most `(1 - p) ^ #I`, for `0 ≤ p ≤ 1/2`.
* `wt_determined_content`: the bound is attained by a single coordinate.
-/

namespace GsAdaptive

open Finset

variable {E : Type*} [Fintype E] [DecidableEq E]

/-- Weight of a configuration under independent Bernoulli(`p`) coordinates. -/
noncomputable def wt (p : ℝ) (G : E → Bool) : ℝ := ∏ e, if G e then p else 1 - p

theorem wt_nonneg {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (G : E → Bool) : 0 ≤ wt p G :=
  prod_nonneg fun e _ => by split_ifs <;> linarith

theorem sum_prod_bool (r : E → Bool → ℝ) :
    ∑ G : E → Bool, ∏ e, r e (G e) = ∏ e, (r e true + r e false) := by
  rw [← Fintype.prod_sum]
  refine prod_congr rfl fun e _ => ?_
  rw [Fintype.sum_bool]

theorem sum_wt (p : ℝ) : ∑ G : E → Bool, wt p G = 1 := by
  unfold wt
  rw [sum_prod_bool (fun _ b => if b then p else 1 - p)]
  simp

theorem wt_determined {p : ℝ} (hp0 : 0 ≤ p) (hp : p ≤ 1 / 2) (I : Finset E)
    (Φ : (E → Bool) → E → Bool) (hΦ : ∀ G G', (∀ e ∉ I, G e = G' e) → Φ G = Φ G')
    (S : Finset (E → Bool)) (hS : ∀ G ∈ S, ∀ e ∈ I, G e = Φ G e) :
    ∑ G ∈ S, wt p G ≤ (1 - p) ^ I.card := by
  -- weight off `I`, with the coordinates in `I` forced to `false`
  let r : E → Bool → ℝ := fun e b =>
    if e ∈ I then (if b then 0 else 1) else (if b then p else 1 - p)
  let wO : (E → Bool) → ℝ := fun H => ∏ e, r e (H e)
  let π : (E → Bool) → E → Bool := fun G e => if e ∈ I then false else G e
  have hr0 : ∀ e b, 0 ≤ r e b := fun e b => by
    simp only [r]; split_ifs <;> linarith
  have hsplit : ∀ G, wt p G ≤ (1 - p) ^ I.card * wO (π G) := fun G => by
    have h1 : wt p G = (∏ e ∈ I, if G e then p else 1 - p) *
        ∏ e ∈ Iᶜ, if G e then p else 1 - p := by
      unfold wt; rw [← prod_mul_prod_compl I]
    have h2 : wO (π G) = ∏ e ∈ Iᶜ, if G e then p else 1 - p := by
      simp only [wO, r, π]; rw [← prod_mul_prod_compl I]
      have hI : ∏ e ∈ I, r e (π G e) = 1 := prod_eq_one fun e he => by simp [r, π, he]
      simp only [r, π] at hI; rw [hI, one_mul]
      refine prod_congr rfl fun e he => ?_
      have : e ∉ I := by simpa using he
      simp [this]
    have h3 : (∏ e ∈ I, if G e then p else 1 - p) ≤ (1 - p) ^ I.card := by
      rw [← prod_const]
      exact prod_le_prod₀ (fun e _ => by split_ifs <;> linarith) (fun e _ => by split_ifs <;> linarith)
    have h4 : 0 ≤ ∏ e ∈ Iᶜ, if G e then p else 1 - p :=
      prod_nonneg fun e _ => by split_ifs <;> linarith
    rw [h1, h2]; exact mul_le_mul_of_nonneg_right h3 h4
  have hinj : Set.InjOn π S := fun G hG G' hG' h => by
    have hoff : ∀ e ∉ I, G e = G' e := fun e he => by
      have := congrFun h e; simpa [π, he] using this
    funext e
    by_cases he : e ∈ I
    · rw [hS G hG e he, hS G' hG' e he, hΦ G G' hoff]
    · exact hoff e he
  have hsumO : ∑ H : E → Bool, wO H = 1 := by
    simp only [wO]; rw [sum_prod_bool r]
    refine prod_eq_one fun e _ => ?_
    by_cases he : e ∈ I <;> simp [r, he]
  calc ∑ G ∈ S, wt p G ≤ ∑ G ∈ S, (1 - p) ^ I.card * wO (π G) := sum_le_sum fun G _ => hsplit G
    _ = (1 - p) ^ I.card * ∑ H ∈ S.image π, wO H := by
        rw [← mul_sum, sum_image hinj]
    _ ≤ (1 - p) ^ I.card * ∑ H : E → Bool, wO H := by
        apply mul_le_mul_of_nonneg_left _ (pow_nonneg (by linarith) _)
        exact sum_le_univ_sum_of_nonneg fun H => prod_nonneg fun e _ => hr0 e (H e)
    _ = (1 - p) ^ I.card := by rw [hsumO, mul_one]

/-- Content: on one coordinate, the set `{G | G e = false}` has weight exactly `1 - p`. -/
theorem wt_determined_content (p : ℝ) :
    ∑ G ∈ (univ.filter fun G : Unit → Bool => G () = false), wt p G = 1 - p := by
  have : (univ.filter fun G : Unit → Bool => G () = false) = {fun _ => false} := by
    ext G; simp only [mem_filter, mem_univ, true_and, mem_singleton]
    constructor
    · intro h; funext u; cases u; exact h
    · rintro rfl; rfl
  rw [this, sum_singleton]; simp [wt]

end GsAdaptive
