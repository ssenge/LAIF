import Mathlib
import U03W2_Amp

/-!
# Amplification on the window of success masses

If the good mass of `A` is zero for every value of the result register except `ρ`, and the mass at `ρ`
lies in `[9 / (10 N), 1 / N]`, then `A` followed by `m*` iterates has mass at least `9/10` at `ρ` and
still no mass at the other values. If `A` has no good mass at all, the amplified circuit has none either.
-/

namespace U03W2
open Targets U03W1
open scoped Classical

variable {n m l k : ℕ}

/-- The number of iterates chosen by the numerics for `N`. -/
noncomputable def mstar (N : ℕ) : ℕ :=
  if h : 3 ≤ N ∧ N ≠ 6 ∧ N ≠ 7 then Classical.choose (window_numeric N h.1 h.2.1 h.2.2) else 0

theorem mstar_spec (N : ℕ) (h3 : 3 ≤ N) (h6 : N ≠ 6) (h7 : N ≠ 7) :
    mstar N ≤ Nat.sqrt N ∧ ∀ a : ℝ, 9 / (10 * (N : ℝ)) ≤ a → a ≤ 1 / (N : ℝ) →
      9 / 10 ≤ Real.sin ((2 * (mstar N : ℝ) + 1) * Real.arcsin (Real.sqrt a)) ^ 2 := by
  have h : 3 ≤ N ∧ N ≠ 6 ∧ N ≠ 7 := ⟨h3, h6, h7⟩
  unfold mstar
  rw [dif_pos h]
  exact Classical.choose_spec (window_numeric N h.1 h.2.1 h.2.2)

theorem wf_iterPow (A : Circ n m l) (fl : Fin n) (hA : ∀ i ∈ A, i.WF) (k : ℕ) :
    ∀ i ∈ iterPow A fl k, i.WF := by
  intro i hi
  unfold iterPow at hi
  obtain ⟨L, hL, hiL⟩ := List.mem_flatten.mp hi
  have : L = iter A fl := (List.mem_replicate.mp hL).2
  subst this
  exact wf_iter A fl hA i hiL

theorem wf_ampCirc (A : Circ n m l) (fl : Fin n) (hA : ∀ i ∈ A, i.WF) (k : ℕ) :
    ∀ i ∈ ampCirc A fl k, i.WF := by
  intro i hi
  unfold ampCirc at hi
  rcases List.mem_append.mp hi with h | h
  · exact wf_liftC n A hA i h
  · exact wf_iterPow A fl hA k i h

theorem queries_ampCirc (A : Circ n m l) (fl : Fin n) (k : ℕ) :
    queries (ampCirc A fl k) = (2 * k + 1) * queries A := by
  unfold ampCirc
  rw [queries_append, queries_liftC, queries_iterPow]; ring

theorem length_ampCirc (A : Circ n m l) (fl : Fin n) (k : ℕ) :
    (ampCirc A fl k).length ≤ k * (14 * A.length + 4 * n + 30) + A.length := by
  unfold ampCirc
  rw [List.length_append, length_liftC]
  have := length_iterPow A fl k
  omega

/-- The explicit form of the window theorem for the circuit `ampCirc A fl (mstar N)`. -/
theorem amplify_window_explicit (O : Bits m → Bits l) (A : Circ n m l) (hA : ∀ i ∈ A, i.WF)
    (fl : Fin n) (res : Fin k → Fin n) (ρ : Bits k) (N : ℕ) (hN : 3 ≤ N) (h6 : N ≠ 6) (h7 : N ≠ 7)
    (hrho : ∀ σ, σ ≠ ρ → goodMass O A fl res σ = 0)
    (hwin : 9 / (10 * (N : ℝ)) ≤ goodMass O A fl res ρ ∧ goodMass O A fl res ρ ≤ 1 / (N : ℝ)) :
    (∀ i ∈ ampCirc A fl (mstar N), i.WF) ∧
    queries (ampCirc A fl (mstar N)) ≤ (2 * Nat.sqrt N + 1) * queries A ∧
    (ampCirc A fl (mstar N)).length ≤ (Nat.sqrt N + 1) * (14 * A.length + 4 * n + 30) + A.length ∧
    9 / 10 ≤ goodMass O (ampCirc A fl (mstar N)) (flagB fl) (resB res) ρ ∧
    ∀ σ, σ ≠ ρ → goodMass O (ampCirc A fl (mstar N)) (flagB fl) (resB res) σ = 0 := by
  obtain ⟨hms, hnum⟩ := mstar_spec N hN h6 h7
  have hsup0 := support_of_zero O A fl res ρ hrho
  have hamp : amp O A fl = goodMass O A fl res ρ := by
    rw [goodMass_eq, (goodSum_supported fl res ρ (psi0 O A) hsup0).2]; rfl
  have hsupk := support_good O A fl hA res ρ hsup0 (mstar N)
  have hgs := goodSum_supported fl res ρ (psiM O A fl (mstar N)) hsupk
  refine ⟨wf_ampCirc A fl hA _, ?_, ?_, ?_, ?_⟩
  · rw [queries_ampCirc]
    exact Nat.mul_le_mul_right _ (by omega)
  · refine le_trans (length_ampCirc A fl _) ?_
    have : mstar N * (14 * A.length + 4 * n + 30) ≤ (Nat.sqrt N + 1) * (14 * A.length + 4 * n + 30) :=
      Nat.mul_le_mul_right _ (by omega)
    omega
  · rw [goodMass_ampCirc, hgs.2, flagMass_psiM O A fl hA]
    have := hnum (amp O A fl) (by rw [hamp]; exact hwin.1) (by rw [hamp]; exact hwin.2)
    unfold theta
    exact this
  · intro σ hσ
    rw [goodMass_ampCirc]
    exact hgs.1 σ hσ

/-- Amplification on the window: the amplified circuit has mass at least `9/10` at `ρ` and no mass at the
other values, within the stated bounds on queries and length. -/
theorem amplify_window (O : Bits m → Bits l) (A : Circ n m l) (hA : ∀ i ∈ A, i.WF)
    (fl : Fin n) (res : Fin k → Fin n) (ρ : Bits k) (N : ℕ) (hN : 3 ≤ N) (h6 : N ≠ 6) (h7 : N ≠ 7)
    (hrho : ∀ σ, σ ≠ ρ → goodMass O A fl res σ = 0)
    (hwin : 9 / (10 * (N : ℝ)) ≤ goodMass O A fl res ρ ∧ goodMass O A fl res ρ ≤ 1 / (N : ℝ)) :
    ∃ (B : Circ (n + n) m l) (fl' : Fin (n + n)) (res' : Fin k → Fin (n + n)),
      (∀ i ∈ B, i.WF) ∧ queries B ≤ (2 * Nat.sqrt N + 1) * queries A ∧
      B.length ≤ (Nat.sqrt N + 1) * (14 * A.length + 4 * n + 30) + A.length ∧
      9 / 10 ≤ goodMass O B fl' res' ρ ∧ ∀ σ, σ ≠ ρ → goodMass O B fl' res' σ = 0 :=
  ⟨ampCirc A fl (mstar N), flagB fl, resB res,
    amplify_window_explicit O A hA fl res ρ N hN h6 h7 hrho hwin⟩

/-- Soundness: with no good mass in `A`, the amplified circuit has no good mass either. -/
theorem amplify_sound (O : Bits m → Bits l) (A : Circ n m l) (hA : ∀ i ∈ A, i.WF)
    (fl : Fin n) (res : Fin k → Fin n) (N : ℕ)
    (h0 : ∀ σ, goodMass O A fl res σ = 0) :
    ∀ σ, goodMass O (ampCirc A fl (mstar N)) (flagB fl) (resB res) σ = 0 := by
  intro σ
  rw [goodMass_ampCirc]
  have hz : ∀ b : Bits n, b fl = true → psi0 O A b = 0 := fun b hb =>
    amp_zero_of_goodSum fl res (readReg res b) (psi0 O A) (h0 _) b hb rfl
  have hamp : amp O A fl = 0 := by
    unfold amp flagMass
    exact Finset.sum_eq_zero fun b _ => by
      by_cases hb : b fl = true
      · simp [hb, hz b hb]
      · simp [hb]
  have hn : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr (by rintro rfl; exact fl.elim0)
  have hps := psiM_zero O A fl hA hamp (mstar N)
  unfold goodSum
  refine Finset.sum_eq_zero fun b _ => ?_
  split_ifs with hc
  · rw [hps]
    simp [hz b hc.1]
  · rfl

end U03W2
