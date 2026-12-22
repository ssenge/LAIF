import Mathlib
import U03V1_Num
import U03W2_Main

/-!
# Amplification on the window, including `N = 6`

For an arbitrary number `m` of iterates, the amplified circuit has mass `sin ((2 m + 1) θ) ^ 2` at `ρ`
and none elsewhere. With `m = 1` and `N = 6` the mass is at least `43/50`.
-/

namespace U03V1
open Targets U03W1 U03W2
open scoped Classical

variable {n m l k : ℕ}

/-- Generic form: any number `j` of iterates, with the mass given by `sin ((2 j + 1) θ) ^ 2`. -/
theorem amplify_iter (O : Bits m → Bits l) (A : Circ n m l) (hA : ∀ i ∈ A, i.WF)
    (fl : Fin n) (res : Fin k → Fin n) (ρ : Bits k) (j : ℕ)
    (hrho : ∀ σ, σ ≠ ρ → goodMass O A fl res σ = 0) :
    (∀ i ∈ ampCirc A fl j, i.WF) ∧
    queries (ampCirc A fl j) = (2 * j + 1) * queries A ∧
    (ampCirc A fl j).length ≤ j * (14 * A.length + 4 * n + 30) + A.length ∧
    goodMass O (ampCirc A fl j) (flagB fl) (resB res) ρ =
      Real.sin ((2 * (j : ℝ) + 1) * Real.arcsin (Real.sqrt (goodMass O A fl res ρ))) ^ 2 ∧
    ∀ σ, σ ≠ ρ → goodMass O (ampCirc A fl j) (flagB fl) (resB res) σ = 0 := by
  have hsup0 := support_of_zero O A fl res ρ hrho
  have hamp : amp O A fl = goodMass O A fl res ρ := by
    rw [goodMass_eq, (goodSum_supported fl res ρ (psi0 O A) hsup0).2]; rfl
  have hsupk := support_good O A fl hA res ρ hsup0 j
  have hgs := goodSum_supported fl res ρ (psiM O A fl j) hsupk
  refine ⟨wf_ampCirc A fl hA _, queries_ampCirc A fl j, length_ampCirc A fl j, ?_, ?_⟩
  · rw [goodMass_ampCirc, hgs.2, flagMass_psiM O A fl hA]
    unfold theta; rw [hamp]
  · intro σ hσ
    rw [goodMass_ampCirc]
    exact hgs.1 σ hσ

/-- Amplification at `N = 6` with one iterate: mass at least `43/50` at `ρ`, none elsewhere. -/
theorem amplify_window_six (O : Bits m → Bits l) (A : Circ n m l) (hA : ∀ i ∈ A, i.WF)
    (fl : Fin n) (res : Fin k → Fin n) (ρ : Bits k)
    (hrho : ∀ σ, σ ≠ ρ → goodMass O A fl res σ = 0)
    (hwin : 9 / (10 * ((6 : ℕ) : ℝ)) ≤ goodMass O A fl res ρ ∧ goodMass O A fl res ρ ≤ 1 / ((6 : ℕ) : ℝ)) :
    ∃ (B : Circ (n + n) m l) (fl' : Fin (n + n)) (res' : Fin k → Fin (n + n)),
      (∀ i ∈ B, i.WF) ∧ queries B ≤ (2 * Nat.sqrt 6 + 1) * queries A ∧
      B.length ≤ (Nat.sqrt 6 + 1) * (14 * A.length + 4 * n + 30) + A.length ∧
      43 / 50 ≤ goodMass O B fl' res' ρ ∧ ∀ σ, σ ≠ ρ → goodMass O B fl' res' σ = 0 := by
  obtain ⟨hw, hq, hl, hg, hz⟩ := amplify_iter O A hA fl res ρ 1 hrho
  have hs : Nat.sqrt 6 = 2 := by
    exact le_antisymm (Nat.le_of_lt_succ (Nat.sqrt_lt'.mpr (by norm_num))) (Nat.le_sqrt.mpr (by norm_num))
  refine ⟨ampCirc A fl 1, flagB fl, resB res, hw, ?_, ?_, ?_, hz⟩
  · rw [hq, hs]; exact Nat.mul_le_mul_right _ (by norm_num)
  · rw [hs]
    have := hl
    nlinarith
  · rw [hg]
    have h6 : (((6 : ℕ) : ℝ)) = 6 := by norm_num
    rw [h6] at hwin
    have := window_six _ hwin.1 hwin.2
    simpa using this

/-- One statement for every `N ≥ 3` with `N ≠ 7`. -/
theorem amplify_window_all (O : Bits m → Bits l) (A : Circ n m l) (hA : ∀ i ∈ A, i.WF)
    (fl : Fin n) (res : Fin k → Fin n) (ρ : Bits k) (N : ℕ) (hN : 3 ≤ N) (h7 : N ≠ 7)
    (hrho : ∀ σ, σ ≠ ρ → goodMass O A fl res σ = 0)
    (hwin : 9 / (10 * (N : ℝ)) ≤ goodMass O A fl res ρ ∧ goodMass O A fl res ρ ≤ 1 / (N : ℝ)) :
    ∃ γ : ℝ, 43 / 50 ≤ γ ∧ (γ = 9 / 10 ∨ N = 6) ∧
    ∃ (B : Circ (n + n) m l) (fl' : Fin (n + n)) (res' : Fin k → Fin (n + n)),
      (∀ i ∈ B, i.WF) ∧ queries B ≤ (2 * Nat.sqrt N + 1) * queries A ∧
      B.length ≤ (Nat.sqrt N + 1) * (14 * A.length + 4 * n + 30) + A.length ∧
      γ ≤ goodMass O B fl' res' ρ ∧ ∀ σ, σ ≠ ρ → goodMass O B fl' res' σ = 0 := by
  by_cases h6 : N = 6
  · subst h6
    obtain ⟨B, fl', res', h⟩ := amplify_window_six O A hA fl res ρ hrho hwin
    exact ⟨43 / 50, le_refl _, Or.inr rfl, B, fl', res', h⟩
  · obtain ⟨B, fl', res', h⟩ := amplify_window O A hA fl res ρ N hN h6 h7 hrho hwin
    exact ⟨9 / 10, by norm_num, Or.inl rfl, B, fl', res', h⟩

end U03V1
