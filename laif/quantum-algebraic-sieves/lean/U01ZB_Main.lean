import Mathlib
import QuantumSieveRun
import U01Q3_Main
import U01ZB_Rand
import U01ZB_KPath

/-!
# Randomized run-cost theorems without the cutoff hypothesis

The randomized run-cost statements `search_runs_rand`, `ham_run_cost_rand` and
`kpath_run_cost_rand` are restated with the cutoff hypothesis replaced by the proved
`BBHTRand_proved`, with constant `3`. For the path model of `U01ZB_KPath` the probability
hypothesis is proved as well, so the last statement has no search or probability hypothesis.
-/

namespace U01ZB

open QuantumSieveRun U01Q3 Finset
open scoped Classical

/-- Randomized amplitude amplification over the runs, constant `3`, no search hypothesis. -/
theorem search_runs_rand_proved {Ω W : Type} [Fintype Ω] [Fintype W] {L M d : ℕ}
    {F : Type*} [Field F] [CharP F 2] [Fintype F]
    (R : RunModel Ω W L M d) (P : ℝ) (hP0 : 0 < P)
    (hP1 : P ≤ 1) (hF : 2 * d ≤ Fintype.card F) [Nonempty Ω] :
    ∃ (a : ℕ) (S : RandSearch (Fintype.card (Ω × (Fin M → F))) a),
      (S.cost : ℝ) ≤ 3 / Real.sqrt (P / 2) ∧
      (AdmFrac R P → 1 / 2 ≤ S.accept (markFun (F := F) R)) ∧
      ((∀ w, ¬ R.Sol w) → S.accept (markFun (F := F) R) = 0) :=
  search_runs_rand R 3 (BBHTRand_proved 3 le_rfl) P hP0 hP1 hF

/-- Randomized Hamiltonicity run cost, constant `3`, no search hypothesis. -/
theorem ham_run_cost_rand_proved {F : Type*} [Field F] [CharP F 2] [Fintype F]
    (n : ℕ) [NeZero n] (hn : 6 ≤ n) (he : Even n) (W : ℕ → Type)
    [∀ m, Fintype (W m)] (M d : ℕ → ℕ)
    (R : ∀ m, RunModel (Halves n) (W m) (n / 2 + m) (M m) (d m))
    (hF : ∀ m, 2 * d m ≤ Fintype.card F)
    (hadm : ∀ m, m < n / 2 → (∃ w, (R m).Sol w) →
      ∃ w, (R m).Sol w ∧ ∀ π, (R m).Adm π w ↔ QuantumSieveAll.arcsInside π.1 = m) :
    ∃ m, m < n / 2 ∧
      ∃ (a : ℕ) (S : RandSearch (Fintype.card (Halves n × (Fin (M m) → F))) a),
        (S.cost : ℝ) * 2 ^ (n / 2 + m) ≤
          3 * Real.sqrt 2 * (((n : ℝ) + 1) ^ 3 * (8 / 3 : ℝ) ^ (n / 2)) ∧
        ((∃ w, (R m).Sol w) → 1 / 2 ≤ S.accept (markFun (F := F) (R m))) ∧
        ((∀ w, ¬ (R m).Sol w) → S.accept (markFun (F := F) (R m)) = 0) :=
  ham_run_cost_rand 3 (BBHTRand_proved 3 le_rfl) n hn he W M d R hF hadm

/-- Randomized k-path run cost, constant `3`, no search hypothesis; the probability bound of the
colourings is the remaining hypothesis. -/
theorem kpath_run_cost_rand_proved {F : Type*} [Field F] [CharP F 2] [Fintype F] (t : ℕ)
    (ht : 1 ≤ t) {Ω W : Type} [Fintype Ω] [Fintype W]
    [Nonempty Ω] {M d : ℕ} (R : RunModel Ω W (4 * t) M d)
    (hF : 2 * d ≤ Fintype.card F) (hL7 : KPathLemma7 R t) :
    ∃ (a : ℕ) (S : RandSearch (Fintype.card (Ω × (Fin M → F))) a),
      (S.cost : ℝ) * 2 ^ (4 * t) ≤
        3 * Real.sqrt 3 * (((3 * t : ℝ) + 1) * (8 / 3 : ℝ) ^ (3 * t)) ∧
      ((∃ w, R.Sol w) → 1 / 2 ≤ S.accept (markFun (F := F) R)) ∧
      ((∀ w, ¬ R.Sol w) → S.accept (markFun (F := F) R) = 0) :=
  kpath_run_cost_rand 3 (BBHTRand_proved 3 le_rfl) t ht R hF hL7

/-- **Randomized k-path run cost for the path model, with no search or probability hypothesis.**
For every `t ≥ 1` and every finite field of characteristic two, the randomized search over
(colouring, field values) of the path model has oracle cost `c` with
`c · 2^(4 t) ≤ 3 √3 (3 t + 1) (8/3)^(3 t)`, accepts with probability at least `1/2` since a
solution exists, and the model has solutions only through the admissible colourings. -/
theorem kpath_run_cost_rand_concrete {F : Type*} [Field F] [CharP F 2] [Fintype F] (t : ℕ)
    (ht : 1 ≤ t) :
    ∃ (a : ℕ) (S : RandSearch (Fintype.card ((Fin (6 * t) → Bool) × (Fin 0 → F))) a),
      (S.cost : ℝ) * 2 ^ (4 * t) ≤
        3 * Real.sqrt 3 * (((3 * t : ℝ) + 1) * (8 / 3 : ℝ) ^ (3 * t)) ∧
      1 / 2 ≤ S.accept (markFun (F := F) (kpathRunModel t ht)) := by
  obtain ⟨a, S, hc, hacc, _⟩ := kpath_run_cost_rand_proved (F := F) t ht (kpathRunModel t ht)
    (Nat.zero_le _) (kpath_lemma7_proved t ht)
  exact ⟨a, S, hc, hacc (kpathRunModel_sol t ht)⟩

/-- Non-vacuity of `BBHTRand_proved`: the exact acceptance probability of a single concrete
instance, `N = 4`, one marked element, `j = 1` round, equals `sin (3 π / 6) ^ 2 = 1`. -/
theorem grover_four_one_marked :
    (groverAlg 4 (by norm_num) 1).accept (fun i : Fin 4 => i = 0) = 1 := by
  have hc : (@Finset.filter (Fin 4) (fun i => i = 0) (fun i => Classical.propDecidable _)
      Finset.univ).card = 1 := by
    rw [Finset.card_eq_one]; exact ⟨0, by ext i; simp⟩
  have key := grover_accept (N := 4) (by norm_num) (fun i : Fin 4 => i = 0)
    (by rw [hc]; norm_num) (by rw [hc]; norm_num) 1
  rw [key, hc]
  have h : angle 4 1 = Real.pi / 6 := by
    unfold angle
    have : Real.sqrt (((1 : ℕ) : ℝ) / ((4 : ℕ) : ℝ)) = Real.sin (Real.pi / 6) := by
      rw [Real.sin_pi_div_six]
      rw [show (((1 : ℕ) : ℝ) / ((4 : ℕ) : ℝ)) = (1 / 2) ^ 2 by norm_num]
      exact Real.sqrt_sq (by norm_num)
    rw [this, Real.arcsin_sin] <;> linarith [Real.pi_pos]
  rw [h]
  have : (2 * ((1 : ℕ) : ℝ) + 1) * (Real.pi / 6) = Real.pi / 2 := by push_cast; ring
  rw [this, Real.sin_pi_div_two]
  norm_num

/-- Failing case: the cutoff statement needs a positive constant. -/
theorem not_BBHTRand_nonpos (C : ℝ) (hC : C ≤ 0) : ¬ BBHTRand C :=
  fun h => absurd h.1 (not_lt.mpr hC)

/-- Failing case: without any oracle use (`C = 0`) the search at `N = 7`, `p = 1/7` fails. -/
theorem not_BBHTRandAt_zero_again : ¬ BBHTRandAt 0 7 (1 / 7) := not_BBHTRandAt_zero

end U01ZB
