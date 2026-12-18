import Mathlib
import U11M4_Main
/-! Non-vacuity of the pointwise iteration lemma.

With the trivial index type `Unit`, `Good c P i r := 0 < r` and `Red c P F := 0 < F` the hypotheses
of `iterCore_pointwise` hold for all positive constants, and the conclusion is a genuine positivity
statement about the final radius.  With `Good c P i r := 1 ≤ r` the hypotheses other than the step
hold, the step fails, and for small `C1` the conclusion fails for a concrete parameter set. -/
open Real MlweC MlweE MlweH

namespace U11M4

/-- Satisfiable instance: all hypotheses hold and the conclusion holds. -/
theorem nonvac_pointwise {C1 Ce : ℝ} (hC1 : 0 < C1) (hCe : 0 < Ce) :
    IterCore (fun (_ : ℕ) (_ : Par) (F : ℝ) => 0 < F) C1 Ce := by
  refine iterCore_pointwise (ι := fun _ _ => Unit) (Good := fun _ _ _ r => 0 < r) hC1 hCe
    (fun _ _ _ _ _ _ hr hrr h => lt_of_lt_of_le hr hrr) (fun _ _ _ _ => ⟨1, one_pos, one_pos⟩)
    ?_ (fun _ _ F _ h => h ())
  intro c P i r hc hqr _ hr
  have hr0 : 0 < r := hr
  have hq : (0 : ℝ) < P.q := by
    have := (hc.2.2).2.2.2.1; exact_mod_cast (by omega : 0 < P.q)
  exact one_div_pos.2 (U11C4.sw_pos hC1 hCe hc hr0)

/-- Concrete parameters: `c = 3`, `N = 2`, `d = k = m = ℓ = 1`, `q = 2`, `α = 1/2`, `δ = 1`. -/
noncomputable def P0 : Par := { N := 2, d := 1, k := 1, m := 1, q := 2, ℓ := 1, α := 1 / 2, δ := 1 }

lemma cond_P0 : Cond 3 P0 := by
  refine ⟨le_rfl, ?_, ?_⟩
  · have : Nat.totient 3 = 2 := by decide
    simp [P0, this]
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp [P0, Par.n] <;> norm_num

/-- Failing case: with `Good c P i r := 1 ≤ r` (monotone, satisfiable, linked to `Red c P F := 1 ≤ F`)
the step hypothesis cannot hold for every `C1 > 0`; for a small constant `C1` the conclusion
`IterCore` is false at the parameters `P0`. -/
theorem failing_iterCore : ∃ C1 : ℝ, 0 < C1 ∧
    ¬ IterCore (fun (_ : ℕ) (_ : Par) (F : ℝ) => 1 ≤ F) C1 1 := by
  set κ := kappa 1 P0 with hκ
  have hκ0 : 0 ≤ κ := Real.sqrt_nonneg _
  refine ⟨(1 / 2) / (4 * 2 * (κ + 1)), by positivity, ?_⟩
  intro h
  have hc := cond_P0
  have hα : 0 < P0.α := by simp [P0]
  have hq2 : 2 ≤ P0.q := by simp [P0]
  have hq : (0 : ℝ) < P0.q := by simp [P0]
  have hn : (P0.n : ℝ) = 2 := by simp [P0, Par.n]
  set C1 : ℝ := (1 / 2) / (4 * 2 * (κ + 1)) with hC1
  have hC1p : 0 < C1 := by positivity
  have hct : MlweB.contr C1 (P0.n : ℝ) κ P0.α (P0.q : ℝ) = √2 * C1 * √2 * κ / ((1 / 2) * 2) := by
    unfold MlweB.contr; rw [hn]; simp [P0]
  have hs2 : √2 * √2 = 2 := Real.mul_self_sqrt (by norm_num)
  have hctv : MlweB.contr C1 (P0.n : ℝ) κ P0.α (P0.q : ℝ) = 2 * C1 * κ := by
    rw [hct]; field_simp; nlinarith [hs2]
  have hCk : C1 * κ ≤ 1 / 16 := by
    rw [hC1, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    nlinarith
  have hround : RoundOK C1 κ P0 := by
    intro r hr
    rw [MlweG.inv_sw_eq_contr hα hq2, hctv]
    have : 2 * C1 * κ ≤ 1 / √2 := by
      have : (1 : ℝ) / 2 ≤ 1 / √2 := by
        rw [div_le_div_iff₀ (by norm_num) (by positivity)]
        nlinarith [Real.sqrt_nonneg 2, hs2, Real.sqrt_lt_sqrt (by norm_num : (0:ℝ) ≤ 2) (by norm_num : (2:ℝ) < 4), show √4 = 2 by rw [show (4:ℝ) = 2^2 by norm_num]; exact Real.sqrt_sq (by norm_num)]
      linarith
    calc 2 * C1 * κ * r ≤ 1 / √2 * r := by gcongr
      _ = r / √2 := by ring
  have := h 3 P0 hc hround
  have h1 : 1 / sw C1 κ P0 1 = MlweB.contr C1 (P0.n : ℝ) κ P0.α (P0.q : ℝ) * P0.q := by
    have := MlweG.inv_sw_eq_contr (C1 := C1) (κ := κ) hα hq2 (P0.q : ℝ)
    rwa [div_self hq.ne'] at this
  rw [h1, hctv, hn] at this
  have h4 : √(2 * 2) = 2 := by rw [show (2:ℝ) * 2 = 2^2 by norm_num]; exact Real.sqrt_sq (by norm_num)
  simp only [P0] at this
  rw [h4] at this
  norm_num at this
  nlinarith

end U11M4
