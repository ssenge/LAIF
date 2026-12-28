import SigregWeight.FiniteLoss
import SigregWeight.Finite4
import SigregWeight.Numbers

/-! # Which term of the bound of Theorem 2 is the smaller one, and further instances -/

open MeasureTheory ProbabilityTheory Finset

namespace SigregWeight

/-- The first term of the bound of Theorem 2 is the smaller one exactly if `V < 2G`. -/
theorem first_lt_second_iff {G V : ℕ} (hG0 : 0 < G) (hV : 2 ≤ V) :
    ((G : ℝ) - 2 + V / G) / (G * (V - 1)) < 1 / ((V : ℝ) - 1) ↔ V < 2 * G := by
  have hg : (0 : ℝ) < G := by exact_mod_cast hG0
  have hv : (2 : ℝ) ≤ V := by exact_mod_cast hV
  have hV1 : (0 : ℝ) < V - 1 := by linarith
  rw [← div_div, div_lt_div_iff_of_pos_right hV1, div_lt_one hg]
  have h1 : (V : ℝ) / G < 2 ↔ (V : ℝ) < 2 * G := div_lt_iff₀ hg
  have h2 : (V : ℝ) < 2 * G ↔ V < 2 * G := by exact_mod_cast Iff.rfl
  rw [← h2, ← h1]
  constructor <;> intro h <;> linarith

theorem coinEnc_inv (G V : ℕ) (σ : Fin 2 ↪ Fin 2) :
    Integrable (fun u : Fin 2 × Fin V → Bool => inv G (views G coinEnc σ u)) (Measure.pi fun _ => coin) :=
  Integrable.of_finite

/-- Theorem 1 for finite data and a finite loss: two scenes, batches of two, `2 + 6` views, one node, `lam = 100`. -/
theorem instance_per_view_finite_data_finite_loss :
    ∃ h' : Bool → Fin 2 → Bool → E 2, Admissible coin h' ∧ Invariant coin 2 8 h' ∧
      loss coin 2 100 (perView (V := 8) (test (M := Fin 2) (sphereLaw 2) (fun _ : Fin 1 => 1) fun _ => 1)) h'
        < loss coin 2 100 (perView (V := 8) (test (M := Fin 2) (sphereLaw 2) (fun _ : Fin 1 => 1) fun _ => 1))
          coinEnc :=
  one_test_per_view_finite_data_finite_loss (by norm_num) le_rfl (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) _ coinEnc_admissible.meas (coinEnc_inv 2 8) (fun _ _ => Integrable.of_finite)
    coinEnc_not_invariant

/-- Theorem 2 for finite data and a finite loss, general condition: `2 + 6` views, `lam = 1/7`. -/
theorem instance_all_views_finite_data_finite_loss :
    ∃ h' : Bool → Fin 2 → Bool → E 2, Admissible coin h' ∧ Invariant coin 2 8 h' ∧
      loss coin 2 (1 / 7) (test (M := Fin 2 × Fin 8) (sphereLaw 2) (fun _ : Fin 1 => 1) fun _ => 1) h'
        < loss coin 2 (1 / 7) (test (M := Fin 2 × Fin 8) (sphereLaw 2) (fun _ : Fin 1 => 1) fun _ => 1) coinEnc :=
  one_test_all_views_finite_data_finite_loss (by norm_num) le_rfl (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) _ (fun _ => zero_le_one) (by norm_num) (cond_half (by norm_num) (by norm_num) (by norm_num [curv]))
    coinEnc_admissible.meas (coinEnc_inv 2 8) coinEnc_not_invariant

/-- Theorem 2 for finite data without local views: two global views, `lam = 1/2`, the largest weight allowed. -/
theorem instance_global_sphere :
    ∃ h' : Bool → Fin 2 → Bool → E 2, Admissible coin h' ∧ Invariant coin 2 2 h' ∧
      loss coin 2 (1 / 2) (test (M := Fin 2 × Fin 2) (sphereLaw 2) (fun _ : Fin 1 => 1) fun _ => 1) h'
        < loss coin 2 (1 / 2) (test (M := Fin 2 × Fin 2) (sphereLaw 2) (fun _ : Fin 1 => 1) fun _ => 1) coinEnc :=
  one_test_all_views_global_sphere (by norm_num) le_rfl le_rfl (by norm_num) _ (fun _ => zero_le_one) (by norm_num)
    (by norm_num [curv]) coinEnc_admissible coinEnc_not_invariant_global

/-- The first numerical case of Theorem 4 at `lam = 0.081`, with a standard normal vector of the plane as nuisance. -/
theorem instance_code_numbers :
    ∃ h : Bool → Fin 29000 → E 2 → E 2, Admissible (stdGaussian (E 2)) h ∧ ¬ Invariant (stdGaussian (E 2)) 2 8 h ∧
      ∀ h' : Bool → Fin 29000 → E 2 → E 2, Admissible (stdGaussian (E 2)) h' →
        Invariant (stdGaussian (E 2)) 2 8 h' →
        loss (stdGaussian (E 2)) 2 0.081 (test (M := Fin 256 × Fin 8) (sphereLaw 2) codeT codeW) h
          < loss (stdGaussian (E 2)) 2 0.081 (test (M := Fin 256 × Fin 8) (sphereLaw 2) codeT codeW) h' :=
  code_numbers (by norm_num) ⟨id, measurable_id, Measure.map_id⟩ (Or.inl ⟨rfl, rfl, le_rfl⟩)

end SigregWeight
