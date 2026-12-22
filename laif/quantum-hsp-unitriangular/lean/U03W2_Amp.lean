import Mathlib
import U03W1_Main
import U03W2_Num
import Targets.Hyp

/-!
# The amplified circuit and the lifting of the good mass

The circuit `ampCirc A fl k` runs `A` on the first `n` of `n + n` qubits and then `k` iterates. The mass
of the event "flag one and result register equal to `σ`" of this circuit equals the same mass of the state
`psiM` on `n` qubits, which is computed by the closed forms of the iterate.
-/

namespace U03W2
open Targets U03W1
open scoped Classical

variable {n m l k : ℕ}

/-- `A` followed by `k` iterates of the amplification step, on `n + n` qubits. -/
def ampCirc (A : Circ n m l) (fl : Fin n) (k : ℕ) : Circ (n + n) m l := liftC n A ++ iterPow A fl k

/-- The flag qubit of the amplified circuit. -/
def flagB (fl : Fin n) : Fin (n + n) := Fin.castAdd n fl

/-- The result register of the amplified circuit. -/
def resB (res : Fin k → Fin n) : Fin k → Fin (n + n) := fun j => Fin.castAdd n (res j)

/-- Mass of the event flag one and result register `σ` for an amplitude vector. -/
noncomputable def goodSum (fl : Fin n) (res : Fin k → Fin n) (σ : Bits k) (ψ : Bits n → ℂ) : ℝ :=
  ∑ b : Bits n, if b fl = true ∧ readReg res b = σ then ‖ψ b‖ ^ 2 else 0

theorem goodMass_eq (O : Bits m → Bits l) (A : Circ n m l) (fl : Fin n) (res : Fin k → Fin n) (σ : Bits k) :
    goodMass O A fl res σ = goodSum fl res σ (psi0 O A) := rfl

/-- The mass of the amplified circuit equals the mass of the state after `k'` iterates on `n` qubits. -/
theorem goodMass_ampCirc (O : Bits m → Bits l) (A : Circ n m l) (fl : Fin n) (res : Fin k → Fin n)
    (σ : Bits k) (k' : ℕ) :
    goodMass O (ampCirc A fl k') (flagB fl) (resB res) σ = goodSum fl res σ (psiM O A fl k') := by
  unfold goodMass ampCirc
  rw [run_full]
  have h := sum_ext n (psiM O A fl k')
    (fun b => if b (flagB fl) = true ∧ readReg (resB res) b = σ then 1 else 0)
  simp only [mul_ite, mul_one, mul_zero] at h
  rw [h]
  unfold goodSum
  refine Finset.sum_congr rfl fun c _ => ?_
  have e1 : joinZ n c (flagB fl) = c fl := joinZ_cast n c fl
  have e2 : readReg (resB res) (joinZ n c) = readReg res c := by
    funext j; exact joinZ_cast n c (res j)
  rw [e1, e2]

theorem goodSum_nonneg (fl : Fin n) (res : Fin k → Fin n) (σ : Bits k) (ψ : Bits n → ℂ) :
    0 ≤ goodSum fl res σ ψ :=
  Finset.sum_nonneg fun b _ => by split_ifs <;> positivity

/-- A vanishing mass forces the amplitude to vanish on the flagged states with that register value. -/
theorem amp_zero_of_goodSum (fl : Fin n) (res : Fin k → Fin n) (σ : Bits k) (ψ : Bits n → ℂ)
    (h : goodSum fl res σ ψ = 0) (b : Bits n) (hb : b fl = true) (hr : readReg res b = σ) : ψ b = 0 := by
  unfold goodSum at h
  rw [Finset.sum_eq_zero_iff_of_nonneg (fun b _ => by split_ifs <;> positivity)] at h
  have := h b (Finset.mem_univ _)
  rw [if_pos ⟨hb, hr⟩] at this
  have : ‖ψ b‖ ^ 2 = 0 := this
  simpa using this

/-- If all other values of the register carry no mass, the flagged part is supported on `ρ`. -/
theorem support_of_zero (O : Bits m → Bits l) (A : Circ n m l) (fl : Fin n) (res : Fin k → Fin n)
    (ρ : Bits k) (hrho : ∀ σ, σ ≠ ρ → goodMass O A fl res σ = 0) :
    ∀ b, Pp fl (psi0 O A) b ≠ 0 → ∀ j, b (res j) = ρ j := by
  intro b hb j
  by_contra hj
  have hfl : b fl = true := by
    by_contra h; apply hb; simp [Pp, h]
  have hne : readReg res b ≠ ρ := fun h => hj (congrFun h j)
  have := amp_zero_of_goodSum fl res (readReg res b) (psi0 O A) (hrho _ hne) b hfl rfl
  apply hb; simp [Pp, hfl, this]

/-- Mass of a state whose flagged part is supported on `ρ`. -/
theorem goodSum_supported (fl : Fin n) (res : Fin k → Fin n) (ρ : Bits k) (ψ : Bits n → ℂ)
    (hsup : ∀ b, Pp fl ψ b ≠ 0 → ∀ j, b (res j) = ρ j) :
    (∀ σ, σ ≠ ρ → goodSum fl res σ ψ = 0) ∧ goodSum fl res ρ ψ = flagMass fl ψ := by
  constructor
  · intro σ hσ
    unfold goodSum
    refine Finset.sum_eq_zero fun b _ => ?_
    split_ifs with hc
    · obtain ⟨hb, hr⟩ := hc
      have : ψ b = 0 := by
        by_contra h0
        apply hσ
        rw [← hr]
        funext j
        exact hsup b (by simp [Pp, hb, h0]) j
      simp [this]
    · rfl
  · unfold goodSum flagMass
    refine Finset.sum_congr rfl fun b _ => ?_
    by_cases hb : b fl = true
    · by_cases h0 : ψ b = 0
      · simp [h0]
      · have : readReg res b = ρ := by
          funext j; exact hsup b (by simp [Pp, hb, h0]) j
        simp [hb, this]
    · simp [hb]

end U03W2
