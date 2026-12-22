import Mathlib
import U03W2_Main

/-!
# Non-vacuity and failing cases

A one-qubit circuit `ry θ` has good mass `sin θ ^ 2` on flag qubit `0` with an empty result register. The
window statement is instantiated for `N = 16` and `N = 3`, and the lower bound of the window is shown to be
necessary.
-/

namespace U03W2
open Targets U03W1
open scoped Classical

/-- The one-qubit circuit with a single rotation. -/
def rotC (θ : ℝ) : Circ 1 0 0 := [Instr.ry 0 θ]

/-- The empty result register. -/
def noRes : Fin 0 → Fin 1 := fun j => j.elim0

theorem wf_rotC (θ : ℝ) : ∀ i ∈ rotC θ, i.WF := by
  intro i hi; simp [rotC] at hi; subst hi; trivial

theorem sum_bits1 (f : Bits 1 → ℝ) : ∑ b : Bits 1, f b = f (fun _ => false) + f (fun _ => true) := by
  rw [← (Equiv.funUnique (Fin 1) Bool).symm.sum_comp, Fintype.sum_bool, add_comm]
  rfl

theorem psi0_rotC (θ : ℝ) (b : Bits 1) :
    psi0 noOracle (rotC θ) b = if b 0 then (-(Real.sin θ : ℝ) : ℂ) else (Real.cos θ : ℂ) := by
  have h1 : (Function.update b 0 false) = (fun _ => false) := by funext i; fin_cases i; simp
  have h2 : (Function.update b 0 true) = (fun _ => true) := by funext i; fin_cases i; simp
  have h3 : ((fun _ : Fin 1 => true) = fun _ => false) ↔ False := by simp [funext_iff]
  by_cases hb : b 0 = true
  · simp [psi0, rotC, run, Instr.apply, hb, h1, h2, basis, h3]
  · have hb' : b 0 = false := by simpa using hb
    simp [psi0, rotC, run, Instr.apply, hb', h1, h2, basis, h3]

theorem goodMass_rotC (θ : ℝ) (ρ : Bits 0) : goodMass noOracle (rotC θ) 0 noRes ρ = Real.sin θ ^ 2 := by
  have hr : ∀ b : Bits 1, readReg noRes b = ρ := fun b => funext fun j => j.elim0
  unfold goodMass
  rw [sum_bits1]
  have := psi0_rotC θ
  simp only [psi0] at this
  simp [hr, this, ← Complex.ofReal_sin, ← Complex.ofReal_cos]

/-- Angle with `sin θ ^ 2 = a`. -/
noncomputable def angleOf (a : ℝ) : ℝ := Real.arcsin (Real.sqrt a)

theorem sin_sq_angleOf (a : ℝ) (h0 : 0 ≤ a) (h1 : a ≤ 1) : Real.sin (angleOf a) ^ 2 = a := by
  unfold angleOf
  rw [Real.sin_arcsin (by linarith [Real.sqrt_nonneg a]) (by rw [Real.sqrt_le_one]; exact h1)]
  exact Real.sq_sqrt h0

/-- Instance of the window theorem with good mass `a`. -/
theorem instance_window (a : ℝ) (N : ℕ) (hN : 3 ≤ N) (h6 : N ≠ 6) (h7 : N ≠ 7) (h0 : 0 ≤ a) (h1 : a ≤ 1)
    (hlo : 9 / (10 * (N : ℝ)) ≤ a) (hhi : a ≤ 1 / (N : ℝ)) :
    ∃ (B : Circ (1 + 1) 0 0) (fl' : Fin (1 + 1)) (res' : Fin 0 → Fin (1 + 1)),
      (∀ i ∈ B, i.WF) ∧ queries B ≤ (2 * Nat.sqrt N + 1) * queries (rotC (angleOf a)) ∧
      B.length ≤ (Nat.sqrt N + 1) * (14 * (rotC (angleOf a)).length + 4 * 1 + 30) + (rotC (angleOf a)).length ∧
      9 / 10 ≤ goodMass noOracle B fl' res' (fun j => j.elim0) ∧
      ∀ σ, σ ≠ (fun j => j.elim0) → goodMass noOracle B fl' res' σ = 0 := by
  refine amplify_window noOracle (rotC (angleOf a)) (wf_rotC _) 0 noRes (fun j => j.elim0) N hN h6 h7
    (fun σ hσ => absurd (funext fun j => j.elim0) hσ) ?_
  rw [goodMass_rotC, sin_sq_angleOf a h0 h1]
  exact ⟨hlo, hhi⟩

/-- Non-vacuity, `N = 16`, good mass `1/16`. -/
theorem nonvac_16 :
    ∃ (B : Circ (1 + 1) 0 0) (fl' : Fin (1 + 1)) (res' : Fin 0 → Fin (1 + 1)),
      (∀ i ∈ B, i.WF) ∧ queries B ≤ (2 * Nat.sqrt 16 + 1) * queries (rotC (angleOf (1 / 16))) ∧
      B.length ≤ (Nat.sqrt 16 + 1) * (14 * (rotC (angleOf (1 / 16))).length + 4 * 1 + 30) +
        (rotC (angleOf (1 / 16))).length ∧
      9 / 10 ≤ goodMass noOracle B fl' res' (fun j => j.elim0) ∧
      ∀ σ, σ ≠ (fun j => j.elim0) → goodMass noOracle B fl' res' σ = 0 :=
  instance_window (1 / 16) 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)

/-- Non-vacuity, `N = 3`, good mass `1/3`. -/
theorem nonvac_3 :
    ∃ (B : Circ (1 + 1) 0 0) (fl' : Fin (1 + 1)) (res' : Fin 0 → Fin (1 + 1)),
      (∀ i ∈ B, i.WF) ∧ queries B ≤ (2 * Nat.sqrt 3 + 1) * queries (rotC (angleOf (1 / 3))) ∧
      B.length ≤ (Nat.sqrt 3 + 1) * (14 * (rotC (angleOf (1 / 3))).length + 4 * 1 + 30) +
        (rotC (angleOf (1 / 3))).length ∧
      9 / 10 ≤ goodMass noOracle B fl' res' (fun j => j.elim0) ∧
      ∀ σ, σ ≠ (fun j => j.elim0) → goodMass noOracle B fl' res' σ = 0 :=
  instance_window (1 / 3) 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)

/-- Soundness instance: the circuit with good mass `sin 0 ^ 2 = 0` stays at zero. -/
theorem nonvac_sound (N : ℕ) :
    ∀ σ, goodMass noOracle (ampCirc (rotC 0) 0 (mstar N)) (flagB 0) (resB noRes) σ = 0 :=
  amplify_sound noOracle (rotC 0) (wf_rotC 0) 0 noRes N (fun σ => by rw [goodMass_rotC]; simp)

/-! ### Failing case: the lower bound of the window is needed -/

theorem sin_seven (θ : ℝ) : Real.sin (7 * θ) =
    7 * Real.sin θ - 56 * Real.sin θ ^ 3 + 112 * Real.sin θ ^ 5 - 64 * Real.sin θ ^ 7 := by
  have hc : Real.cos θ ^ 2 = 1 - Real.sin θ ^ 2 := Real.cos_sq' θ
  have : 7 * θ = 3 * θ + 4 * θ := by ring
  have h4 : 4 * θ = 2 * (2 * θ) := by ring
  rw [this, Real.sin_add, Real.sin_three_mul, Real.cos_three_mul, h4, Real.sin_two_mul, Real.cos_two_mul,
    Real.sin_two_mul, Real.cos_two_mul]
  have e : (2 * Real.cos θ ^ 2 - 1) = 1 - 2 * Real.sin θ ^ 2 := by rw [hc]; ring
  rw [e]
  have e2 : Real.cos (2 * θ) = 1 - 2 * Real.sin θ ^ 2 := by rw [Real.cos_two_mul, e]
  linear_combination (24 * Real.sin θ ^ 3 - 32 * Real.sin θ ^ 5 + 32 * Real.sin θ ^ 5 - 12 * Real.sin θ + (16 * Real.sin θ - 32 * Real.sin θ ^ 3) * (Real.cos θ ^ 2 + (1 - Real.sin θ ^ 2))) * hc

theorem sin_sq_seven (a : ℝ) (h0 : 0 ≤ a) (h1 : a ≤ 1) :
    Real.sin (7 * Real.arcsin (Real.sqrt a)) ^ 2 = a * (7 - 56 * a + 112 * a ^ 2 - 64 * a ^ 3) ^ 2 := by
  have hs : Real.sin (Real.arcsin (Real.sqrt a)) ^ 2 = a := sin_sq_angleOf a h0 h1
  rw [sin_seven]
  set s := Real.sin (Real.arcsin (Real.sqrt a))
  rw [← hs]; ring

/-- The good mass of `ampCirc` for the one-qubit rotation circuit, with `k'` iterates. -/
theorem goodMass_ampCirc_rotC (a : ℝ) (h0 : 0 ≤ a) (h1 : a ≤ 1) (k' : ℕ) (ρ : Bits 0) :
    goodMass noOracle (ampCirc (rotC (angleOf a)) 0 k') (flagB 0) (resB noRes) ρ =
      Real.sin ((2 * (k' : ℝ) + 1) * Real.arcsin (Real.sqrt a)) ^ 2 := by
  have hsup0 : ∀ b, Pp (0 : Fin 1) (psi0 noOracle (rotC (angleOf a))) b ≠ 0 → ∀ j : Fin 0, b (noRes j) = ρ j :=
    fun _ _ j => j.elim0
  have hamp : amp noOracle (rotC (angleOf a)) 0 = a := by
    have := (goodSum_supported (0 : Fin 1) noRes ρ (psi0 noOracle (rotC (angleOf a))) hsup0).2
    unfold amp; rw [← this, ← goodMass_eq, goodMass_rotC, sin_sq_angleOf a h0 h1]
  have hsupk : ∀ b, Pp (0 : Fin 1) (psiM noOracle (rotC (angleOf a)) 0 k') b ≠ 0 → ∀ j : Fin 0, b (noRes j) = ρ j :=
    fun _ _ j => j.elim0
  rw [goodMass_ampCirc, (goodSum_supported (0 : Fin 1) noRes ρ _ hsupk).2,
    flagMass_psiM noOracle _ 0 (wf_rotC _) k']
  unfold theta; rw [hamp]

/-- Without the lower bound of the window the conclusion fails: for `N = 16` the choice `m = 3` is valid on
the window `[9/160, 1/16]`, and the amplified mass for `a = 1/32` is below `9/10`. -/
theorem lower_bound_needed (ρ : Bits 0) :
    (∀ a : ℝ, 9 / (10 * ((16 : ℕ) : ℝ)) ≤ a → a ≤ 1 / ((16 : ℕ) : ℝ) →
      9 / 10 ≤ Real.sin ((2 * ((3 : ℕ) : ℝ) + 1) * Real.arcsin (Real.sqrt a)) ^ 2) ∧
    ¬ (9 / (10 * ((16 : ℕ) : ℝ)) ≤ (1 / 32 : ℝ)) ∧
    goodMass noOracle (ampCirc (rotC (angleOf (1 / 32))) 0 3) (flagB 0) (resB noRes) ρ < 9 / 10 := by
  refine ⟨small_case 16 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num),
    by norm_num, ?_⟩
  rw [goodMass_ampCirc_rotC (1 / 32) (by norm_num) (by norm_num) 3 ρ]
  have h := sin_sq_seven (1 / 32) (by norm_num) (by norm_num)
  norm_num at h ⊢
  rw [h]; norm_num

end U03W2
