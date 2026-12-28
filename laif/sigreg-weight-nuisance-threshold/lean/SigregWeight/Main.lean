import SigregWeight.Finite
import SigregWeight.Sphere
import SigregWeight.Atomless

/-! # Theorem 2 for uniform directions on the unit sphere, and a concrete instance -/

open MeasureTheory ProbabilityTheory Finset

namespace SigregWeight

section

variable {𝓤 : Type*} [MeasurableSpace 𝓤] {G V N n d : ℕ} {ν : Measure 𝓤} [IsProbabilityMeasure ν]
  {h : Bool → Fin n → 𝓤 → E d}

/-- **Theorem 2, finite data**, directions uniform on the unit sphere, general condition. -/
theorem one_test_all_views_sphere {ι : Type*} [Fintype ι] (hN0 : 0 < N) (hN : N ≤ n) (hG0 : 0 < G) (hG : G ≤ V)
    (hV : 2 ≤ V) (hd : 0 < d) (t : ι → ℝ) {w : ι → ℝ} (hw : ∀ j, 0 ≤ w j) {lam : ℝ} (hlam : 0 ≤ lam)
    (hcond : lam * curv t w ≤ min (((G : ℝ) - 2 + V / G) / (G * (V - 1))) (1 / ((V : ℝ) - 1)))
    (hm : Admissible ν h) (hni : ¬ Invariant ν G V h) :
    ∃ h' : Bool → Fin n → 𝓤 → E d, Admissible ν h' ∧ Invariant ν G V h' ∧
      loss ν G lam (test (M := Fin N × Fin V) (sphereLaw d) t w) h'
        < loss ν G lam (test (M := Fin N × Fin V) (sphereLaw d) t w) h :=
  one_test_all_views hN0 hN hG0 hG hV hd (sphereLaw_isDirectionLaw hd) t hw hlam hcond hm hni

/-- **Theorem 2, finite data**, directions uniform on the unit sphere, at most half of the views global. -/
theorem one_test_all_views_half_sphere {ι : Type*} [Fintype ι] (hN0 : 0 < N) (hN : N ≤ n) (hG0 : 0 < G)
    (hG : 2 * G ≤ V) (hd : 0 < d) (t : ι → ℝ) {w : ι → ℝ} (hw : ∀ j, 0 ≤ w j) {lam : ℝ} (hlam : 0 ≤ lam)
    (hcond : lam * curv t w ≤ 1 / ((V : ℝ) - 1)) (hm : Admissible ν h) (hni : ¬ Invariant ν G V h) :
    ∃ h' : Bool → Fin n → 𝓤 → E d, Admissible ν h' ∧ Invariant ν G V h' ∧
      loss ν G lam (test (M := Fin N × Fin V) (sphereLaw d) t w) h'
        < loss ν G lam (test (M := Fin N × Fin V) (sphereLaw d) t w) h :=
  one_test_all_views_half hN0 hN hG0 hG hd (sphereLaw_isDirectionLaw hd) t hw hlam hcond hm hni

/-- **Theorem 2, finite data**, directions uniform on the unit sphere, only global views. -/
theorem one_test_all_views_global_sphere {ι : Type*} [Fintype ι] (hN0 : 0 < N) (hN : N ≤ n) (hV : 2 ≤ V)
    (hd : 0 < d) (t : ι → ℝ) {w : ι → ℝ} (hw : ∀ j, 0 ≤ w j) {lam : ℝ} (hlam : 0 ≤ lam)
    (hcond : lam * curv t w ≤ 1 / (V : ℝ)) (hm : Admissible ν h) (hni : ¬ Invariant ν V V h) :
    ∃ h' : Bool → Fin n → 𝓤 → E d, Admissible ν h' ∧ Invariant ν V V h' ∧
      loss ν V lam (test (M := Fin N × Fin V) (sphereLaw d) t w) h'
        < loss ν V lam (test (M := Fin N × Fin V) (sphereLaw d) t w) h :=
  one_test_all_views_global hN0 hN hV hd (sphereLaw_isDirectionLaw hd) t hw hlam hcond hm hni

end

/-! ## A concrete instance: a fair coin as nuisance, which the encoder writes into the first coordinate -/

/-- The law of a fair coin. -/
noncomputable def coin : Measure Bool := uniformOn Set.univ

instance : IsProbabilityMeasure coin := by unfold coin; infer_instance

/-- The encoder that keeps the coin. -/
noncomputable def coinEnc : Bool → Fin 2 → Bool → E 2 :=
  fun _ _ u => if u then EuclideanSpace.single 0 1 else 0

theorem coinEnc_admissible : Admissible coin coinEnc :=
  ⟨fun _ _ => measurable_of_finite _, fun _ _ =>
    MemLp.of_bound (measurable_of_finite _).aestronglyMeasurable 1
      (ae_of_all _ fun u => by cases u <;> simp [coinEnc])⟩

theorem coin_pos (u : Bool) : coin {u} ≠ 0 := by
  rw [coin, uniformOn_univ, Measure.count_singleton]
  simp

theorem coinEnc_not_invariant : ¬ Invariant coin 2 8 coinEnc := by
  intro h
  have h1 := h 0
  rw [ae_iff_of_countable] at h1
  have h2 := h1 (fun v => decide (v = 0)) (by
    rw [Measure.pi_singleton]
    exact prod_ne_zero_iff.2 fun v _ => coin_pos _) 0 1
  have h3 : (EuclideanSpace.single 0 1 : E 2) = 0 := by simpa [coinEnc] using h2
  have h4 := congrArg norm h3
  simp at h4

/-- All hypotheses of Theorem 2 hold for `2 + 6` views, two scenes, batches of two, dimension two, one node `t = 1` of
weight `1` and `lam = 1/7`, the largest weight allowed; the encoder that keeps the coin is not optimal. -/
theorem instance_all_views :
    Admissible coin coinEnc ∧ ¬ Invariant coin 2 8 coinEnc ∧
    ∃ h' : Bool → Fin 2 → Bool → E 2, Admissible coin h' ∧ Invariant coin 2 8 h' ∧
      loss coin 2 (1 / 7) (test (M := Fin 2 × Fin 8) (sphereLaw 2) (fun _ : Fin 1 => 1) fun _ => 1) h'
        < loss coin 2 (1 / 7) (test (M := Fin 2 × Fin 8) (sphereLaw 2) (fun _ : Fin 1 => 1) fun _ => 1) coinEnc :=
  ⟨coinEnc_admissible, coinEnc_not_invariant,
    one_test_all_views_half_sphere (by norm_num) le_rfl (by norm_num) (by norm_num) (by norm_num) _
      (fun _ => zero_le_one) (by norm_num) (by norm_num [curv]) coinEnc_admissible coinEnc_not_invariant⟩

/-- The same instance for Theorem 1, with the weight `100`. -/
theorem instance_per_view :
    ∃ h' : Bool → Fin 2 → Bool → E 2, Admissible coin h' ∧ Invariant coin 2 8 h' ∧
      loss coin 2 100 (perView (V := 8) (test (M := Fin 2) (sphereLaw 2) (fun _ : Fin 1 => 1) fun _ => 1)) h'
        < loss coin 2 100 (perView (V := 8) (test (M := Fin 2) (sphereLaw 2) (fun _ : Fin 1 => 1) fun _ => 1))
          coinEnc :=
  have := sphereLaw_prob (d := 2) (by norm_num)
  one_test_per_view_sigreg (by norm_num) le_rfl (by norm_num) (by norm_num) (by norm_num) (by norm_num) _ _ _
    (by norm_num) coinEnc_admissible coinEnc_not_invariant

/-- The encoder that keeps the coin, for scenes in `[0, 1]`. -/
noncomputable def coinEncC : Bool → unitInterval × Bool → E 2 := fun _ p => coinEnc true 0 p.2

theorem coinEncC_admissible : AdmissibleC (volume : Measure unitInterval) coin coinEncC :=
  ⟨fun _ => (coinEnc_admissible.meas true 0).comp measurable_snd,
    fun _ => (coinEnc_admissible.sq true 0).comp_snd _⟩

theorem coinEncC_not_invariant : ¬ InvariantC (volume : Measure unitInterval) coin 2 8 coinEncC := by
  intro h
  obtain ⟨_, hs⟩ := (Measure.ae_ae_of_ae_prod h).exists
  exact coinEnc_not_invariant fun _ => hs

/-- All hypotheses of Theorem 2 for scenes without atoms hold for scenes uniform in `[0, 1]`, `2 + 6` views, batches of
two, dimension two, one node `t = 1` of weight `1` and `lam = 1/7`. -/
theorem instance_all_views_atomless :
    AdmissibleC (volume : Measure unitInterval) coin coinEncC ∧
    ¬ InvariantC (volume : Measure unitInterval) coin 2 8 coinEncC ∧
    ∃ h' : Bool → unitInterval × Bool → E 2, AdmissibleC (volume : Measure unitInterval) coin h' ∧
      InvariantC (volume : Measure unitInterval) coin 2 8 h' ∧
      lossC volume coin 2 (1 / 7) (test (M := Fin 2 × Fin 8) (sphereLaw 2) (fun _ : Fin 1 => 1) fun _ => 1) h'
        < lossC volume coin 2 (1 / 7) (test (M := Fin 2 × Fin 8) (sphereLaw 2) (fun _ : Fin 1 => 1) fun _ => 1)
          coinEncC :=
  ⟨coinEncC_admissible, coinEncC_not_invariant,
    one_test_all_views_half_atomless (by norm_num) (by norm_num) (by norm_num) (by norm_num) _
      (fun _ => zero_le_one) (by norm_num) (by norm_num [curv]) coinEncC_admissible coinEncC_not_invariant⟩

end SigregWeight
