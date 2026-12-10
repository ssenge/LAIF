import BestArmOne.Trig
import BestArmOne.Scalar

/-!
# Steps of the r-round lower bound

A transcript of an r-round algorithm has probability equal to the product of the outcome
probabilities of its rounds. Along a transcript, `c j` is the number of queries to a fixed arm in
rounds `1, …, j`. The light events `c j ≤ K j` split the output probability into a part of bounded
degree, parts that depend only on earlier rounds, and the event that the first round is heavy.
-/

namespace BestArmOne

open Finset

/-- The probability of a transcript, a product of round probabilities of degrees `d j`, has degree
at most the sum of the `d j`. -/
theorem prod_mem (L : List ((ℝ → ℂ) × ℕ)) (hL : ∀ x ∈ L, x.1 ∈ TP x.2) :
    (L.map Prod.fst).prod ∈ TP (L.map Prod.snd).sum := by
  induction L with
  | nil =>
    have : (1 : ℝ → ℂ) = fun _ => (1 : ℂ) := rfl
    simpa [this] using const_mem (1 : ℂ) 0
  | cons x L ih =>
    simp only [List.map_cons, List.prod_cons, List.sum_cons]
    exact TP_mul (hL x (by simp)) (ih fun y hy => hL y (by simp [hy]))

/-- Summing the probabilities of the transcripts with at most `K` queries to the arm, each of
degree at most `2 c τ`, gives degree at most `2K`. -/
theorem sum_light_mem {τ : Type*} (T : Finset τ) (P : τ → ℝ → ℂ) (c : τ → ℕ) (K : ℕ)
    (hP : ∀ t ∈ T, P t ∈ TP (2 * c t)) :
    (∑ t ∈ T.filter (fun t => c t ≤ K), P t) ∈ TP (2 * K) := by
  refine Submodule.sum_mem _ fun t ht => ?_
  rw [mem_filter] at ht
  exact TP_mono (by omega) (hP t ht.1)

/-- The splitting along one transcript. If the cumulative numbers of queries `c 1 ≤ … ≤ c r` and
the first round is light (`c 1 ≤ K 1`), then either the transcript is light at the end, or there
is a first round `j ≥ 2` at which it becomes heavy. -/
theorem light_or_first_heavy (r : ℕ) (hr1 : 1 ≤ r) (c K : ℕ → ℕ) (h1 : c 1 ≤ K 1) :
    c r ≤ K r ∨ ∃ j, 2 ≤ j ∧ j ≤ r ∧ c (j - 1) ≤ K (j - 1) ∧ K j < c j := by
  by_contra hcon
  push_neg at hcon
  obtain ⟨hr, hj⟩ := hcon
  -- every round j in [1, r] is light, by induction
  have key : ∀ j, 1 ≤ j → j ≤ r → c j ≤ K j := by
    intro j hj1 hjr
    induction j with
    | zero => omega
    | succ k ih =>
      rcases Nat.eq_zero_or_pos k with hk | hk
      · subst hk; simpa using h1
      · have := ih hk (by omega)
        exact hj (k + 1) (by omega) hjr (by simpa using this)
  exact absurd (key r hr1 le_rfl) (not_le.2 hr)

/-- The indicator inequality behind `T(θ*) ≤ S + Σ_j G_j + [first round heavy]`, for every
transcript. -/
theorem indicator_split (r : ℕ) (hr1 : 1 ≤ r) (c K : ℕ → ℕ) (out : Prop) [Decidable out] :
    (if out then (1 : ℝ) else 0) ≤
      (if out ∧ c r ≤ K r then 1 else 0) +
      ∑ j ∈ Icc 2 r, (if c (j - 1) ≤ K (j - 1) ∧ K j < c j then (1 : ℝ) else 0) +
      (if K 1 < c 1 then 1 else 0) := by
  have hnn : ∀ j ∈ Icc 2 r,
      (0 : ℝ) ≤ if c (j - 1) ≤ K (j - 1) ∧ K j < c j then 1 else 0 := by
    intro j _; split_ifs <;> norm_num
  have hsum := Finset.sum_nonneg hnn
  have hlast : (0 : ℝ) ≤ if K 1 < c 1 then 1 else 0 := by split_ifs <;> norm_num
  have hfirst : (0 : ℝ) ≤ if out ∧ c r ≤ K r then 1 else 0 := by split_ifs <;> norm_num
  by_cases ho : out
  · by_cases h1 : K 1 < c 1
    · rw [if_pos ho, if_pos h1]; linarith
    · rcases light_or_first_heavy r hr1 c K (by omega) with hl | ⟨j, hj2, hjr, hjl, hjh⟩
      · rw [if_pos ho, if_pos ⟨ho, hl⟩]; linarith
      · have hj : j ∈ Icc 2 r := mem_Icc.2 ⟨hj2, hjr⟩
        have hone : (1 : ℝ) ≤ ∑ j ∈ Icc 2 r,
            (if c (j - 1) ≤ K (j - 1) ∧ K j < c j then (1 : ℝ) else 0) := by
          calc (1 : ℝ) = if c (j - 1) ≤ K (j - 1) ∧ K j < c j then 1 else 0 := by
                simp [hjl, hjh]
            _ ≤ _ := Finset.single_le_sum hnn hj
        rw [if_pos ho]; linarith
  · rw [if_neg ho]; linarith

/-- Markov's inequality for the number of queries: with weights `w ≥ 0`, the weight of the
transcripts with more than `K > 0` queries is at most the expected number of queries over `K`. -/
theorem markov_heavy {τ : Type*} (T : Finset τ) (w : τ → ℝ) (c : τ → ℕ) (K : ℕ) (hK : 0 < K)
    (hw : ∀ t ∈ T, 0 ≤ w t) :
    ∑ t ∈ T.filter (fun t => K < c t), w t ≤ (∑ t ∈ T, w t * c t) / K := by
  have hKr : (0 : ℝ) < K := by exact_mod_cast hK
  rw [le_div_iff₀ hKr, Finset.sum_mul]
  calc ∑ t ∈ T.filter (fun t => K < c t), w t * K
      ≤ ∑ t ∈ T.filter (fun t => K < c t), w t * c t := by
        refine Finset.sum_le_sum fun t ht => ?_
        rw [mem_filter] at ht
        exact mul_le_mul_of_nonneg_left (by exact_mod_cast ht.2.le) (hw t ht.1)
    _ ≤ ∑ t ∈ T, w t * c t :=
        Finset.sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
          fun t ht _ => mul_nonneg (hw t ht) (Nat.cast_nonneg _)

/-- Lemma 4, scalar part, for the scaled family: from `(M/2) min(M/(2D), h/2) ≤ (2/√3) Δ a`
and `h ≥ Δ > 0`, `M ≤ max(√(4.62 D Δ a), 4.62 a)`. -/
theorem pointwise_bound_scaled {M D Δ h a : ℝ} (hM : 0 ≤ M) (hD : 0 < D) (hΔ : 0 < Δ)
    (hh : Δ ≤ h) (ha : 0 ≤ a) (H : M / 2 * min (M / (2 * D)) (h / 2) ≤ 2 / √3 * Δ * a) :
    M ≤ max (√(4.62 * D * Δ * a)) (4.62 * a) := by
  have hs : (2 : ℝ) / √3 ≤ 1.155 := by
    have h3 : (1.732 : ℝ) ≤ √3 := by
      rw [show (1.732 : ℝ) = √(1.732 ^ 2) by rw [Real.sqrt_sq (by norm_num)]]
      exact Real.sqrt_le_sqrt (by norm_num)
    rw [div_le_iff₀ (by positivity)]; nlinarith
  have H' : M / 2 * min (M / (2 * D)) (h / 2) ≤ 1.155 * Δ * a := by
    calc _ ≤ 2 / √3 * Δ * a := H
      _ ≤ 1.155 * Δ * a := by gcongr
  rcases le_total (M / (2 * D)) (h / 2) with hmin | hmin
  · rw [min_eq_left hmin] at H'
    refine le_max_of_le_left (Real.le_sqrt_of_sq_le ?_)
    have : M / 2 * (M / (2 * D)) = M ^ 2 / (4 * D) := by field_simp; ring
    rw [this, div_le_iff₀ (by positivity)] at H'
    nlinarith
  · rw [min_eq_right hmin] at H'
    refine le_max_of_le_right ?_
    by_contra hcon
    push_neg at hcon
    have h1 : 4.62 * a * Δ ≤ M * h := by
      have := mul_le_mul hcon.le hh hΔ.le hM
      linarith
    nlinarith

/-- Content of `indicator_split`: two rounds, light first round (1 ≤ 3), heavy second round
(5 > 3). The final light term and the first-round term vanish, and the middle sum is 1, so the
middle term is needed. -/
theorem indicator_split_content :
    (if (True : Prop) ∧ (5 : ℕ) ≤ 3 then (1 : ℝ) else 0) = 0 ∧
    (if (3 : ℕ) < 1 then (1 : ℝ) else 0) = 0 ∧
    ∑ j ∈ Icc 2 2, (if (if j - 1 ≤ 1 then 1 else 5) ≤ 3 ∧ 3 < (if j ≤ 1 then 1 else 5)
      then (1 : ℝ) else 0) = 1 := by
  refine ⟨by norm_num, by norm_num, ?_⟩
  simp; decide

end BestArmOne
