import Mathlib
import LegCirc
import LegA
import LegB
import LegG
import LegWhole
import LegModel
import LegOdd

/-!
# Theorem 3 as a circuit (n even): gates on `Fⁿ`, direction register, line transform

State spaces are finite index types `α` with states `α → ℂ` and squared norm `LegCirc.nrm`.
The registers of one run are: the point `x ∈ Fⁿ`, the oracle flag (`Bool`, `true` exactly when `f x = 0`),
then the frequency `k ∈ Fⁿ`, then the pair (line parameter `λ ∈ F`, direction `k₀ ∈ Fⁿ`), then the
outcome `w ∈ F` of the transform of `λ`.

Gates (all explicit linear maps):

* `oracleFlagGateG`  : `|x⟩ ↦ χ(f x)|x⟩|0⟩` if `f x ≠ 0`, `|x⟩ ↦ |x⟩|1⟩` if `f x = 0`;
* `fourierGateN ψ`   : `|x⟩ ↦ q^{-n/2} Σ_k ψ(k·x)|k⟩` on `Fⁿ`;
* `dirGate`          : the coherent map `k ↦ (λ, k₀)`, `k = λ k₀` with `k₀` a direction, `0 ↦ (0, 0)`;
* `LegCirc.fourierGate ψ (-1)` on the register `λ`, kernel `ψ(-λ w)`.

The measurement outcome is `some (k₀, w)` when the oracle flag is `0` and `k₀` is a direction, and `none`
otherwise (flag `1`, or `k = 0`). `circuit_runProb` states that this distribution is `LegModel.runProb`.
-/

open Finset Matrix

noncomputable section

namespace LegCirc3

open LegCirc (nrm isq normSq_isq nrm_unif)

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

/-! ### Gates on `Fⁿ` and their unitarity -/

/-- The uniform state `q^{-n/2} Σ_x |x⟩` on `Fⁿ`. -/
def unifN (F : Type*) [Fintype F] (n : ℕ) : (Fin n → F) → ℂ := fun _ => (isq F) ^ n

theorem nrm_unifN (n : ℕ) : nrm (unifN F n) = 1 := by
  unfold nrm unifN
  simp only [map_pow, normSq_isq, Finset.sum_const, Finset.card_univ, Fintype.card_fun,
    Fintype.card_fin, nsmul_eq_mul]
  have : (0 : ℝ) < Fintype.card F := by exact_mod_cast Fintype.card_pos
  push_cast
  rw [← mul_pow, mul_one_div_cancel this.ne']
  simp

/-- Query and phase gate with flag on an arbitrary index type. -/
def oracleFlagGateG {α : Type*} (χ : MulChar F ℂ) (f : α → F) (v : α → ℂ) : α × Bool → ℂ :=
  fun p => if p.2 then (if f p.1 = 0 then v p.1 else 0) else χ (f p.1) * v p.1

theorem oracleFlagGateG_nrm {α : Type*} [Fintype α] (χ : MulChar F ℂ) (f : α → F) (v : α → ℂ) :
    nrm (oracleFlagGateG χ f v) = nrm v := by
  unfold nrm
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Fintype.sum_bool]
  simp only [oracleFlagGateG, if_true, if_false]
  by_cases hx : f x = 0
  · simp [hx, MulChar.map_zero]
  · simp [hx, Complex.normSq_mul, LegendreRecon.normSq_char χ hx]

/-- The Fourier gate over `Fⁿ` with spectator register `S`: `|x⟩ ↦ q^{-n/2} Σ_k ψ(k·x)|k⟩`. -/
def fourierGateN {n : ℕ} {S : Type*} (ψ : AddChar F ℂ) (v : (Fin n → F) × S → ℂ) :
    (Fin n → F) × S → ℂ :=
  fun p => (isq F) ^ n * ∑ x : Fin n → F, ψ (p.1 ⬝ᵥ x) * v (x, p.2)

/-- Orthogonality of the rows of the Fourier matrix over `Fⁿ`
(coordinatewise from `AddChar.sum_mulShift`). -/
theorem fourier_orthN {n : ℕ} (ψ : AddChar F ℂ) (hψ : ψ.IsPrimitive) (x x' : Fin n → F) :
    ∑ k : Fin n → F, ψ (k ⬝ᵥ x) * (starRingEnd ℂ) (ψ (k ⬝ᵥ x')) =
      if x = x' then (Fintype.card F : ℂ) ^ n else 0 := by
  have e : ∀ k : Fin n → F, ψ (k ⬝ᵥ x) * (starRingEnd ℂ) (ψ (k ⬝ᵥ x')) =
      ψ (∑ i, (x - x') i * k i) := by
    intro k
    rw [← AddChar.map_neg_eq_conj, ← AddChar.map_add_eq_mul]
    congr 1
    simp only [dotProduct, Pi.sub_apply, sub_mul, Finset.sum_sub_distrib]
    simp only [mul_comm, sub_eq_add_neg]
  simp_rw [e]
  rw [LegendreRecon.sum_psi_dot ψ hψ]
  by_cases h : x = x' <;> simp [h, sub_eq_zero]

/-- The Fourier gate over `Fⁿ` is an isometry (Parseval). -/
theorem fourierGateN_nrm {n : ℕ} {S : Type*} [Fintype S] (ψ : AddChar F ℂ) (hψ : ψ.IsPrimitive)
    (v : (Fin n → F) × S → ℂ) : nrm (fourierGateN ψ v) = nrm v := by
  unfold nrm
  rw [Fintype.sum_prod_type_right, Fintype.sum_prod_type_right]
  refine Finset.sum_congr rfl fun s _ => ?_
  have h := LegB.parseval ψ hψ (n := n) (fun x => v (x, s))
  unfold fourierGateN
  simp only [Complex.normSq_mul, map_pow, normSq_isq]
  simp_rw [mul_comm (ψ _)]
  rw [← Finset.mul_sum, h]
  have : (0 : ℝ) < Fintype.card F := by exact_mod_cast Fintype.card_pos
  rw [← mul_assoc, ← mul_pow, one_div_mul_cancel this.ne']
  simp

/-! ### The direction gate -/

/-- The coherent map `k ↦ (λ, k₀)` with `k = λ k₀`, `k₀` a direction, `λ ≠ 0`; the vector `0` goes to
`(0, 0)`; all other pairs get amplitude zero. -/
def dirGate {n : ℕ} (v : (Fin n → F) × Bool → ℂ) : F × ((Fin n → F) × Bool) → ℂ :=
  fun p => if LegModel.IsDir p.2.1 ∧ p.1 ≠ 0 then v (p.1 • p.2.1, p.2.2)
    else if p.2.1 = 0 ∧ p.1 = 0 then v (0, p.2.2) else 0

theorem dirGate_nrm {n : ℕ} (v : (Fin n → F) × Bool → ℂ) : nrm (dirGate v) = nrm v := by
  unfold nrm
  rw [Fintype.sum_prod_type_right (fun p : (Fin n → F) × Bool => Complex.normSq (v p))]
  have hL : ∑ p : F × ((Fin n → F) × Bool), Complex.normSq (dirGate v p) =
      ∑ b : Bool, ∑ k0 : Fin n → F, ∑ l : F, Complex.normSq (dirGate v (l, (k0, b))) := by
    simp only [Fintype.sum_prod_type]
    rw [Finset.sum_comm]
    rw [Finset.sum_congr rfl (fun k0 _ => Finset.sum_comm)]
    rw [Finset.sum_comm]
  rw [hL]
  refine Finset.sum_congr rfl fun b _ => ?_
  have hrow : ∀ k0 : Fin n → F, ∑ l : F, Complex.normSq (dirGate v (l, (k0, b))) =
      (if LegModel.IsDir k0 then ∑ l ∈ univ.erase (0 : F), Complex.normSq (v (l • k0, b)) else 0) +
      (if k0 = 0 then Complex.normSq (v (0, b)) else 0) := by
    intro k0
    by_cases hd : LegModel.IsDir k0
    · have hk0 : k0 ≠ 0 := hd.ne_zero
      have e1 : ∀ l ∈ univ.erase (0:F), Complex.normSq (dirGate v (l,(k0,b))) =
          Complex.normSq (v (l • k0, b)) := by
        intro l hl
        have : l ≠ 0 := Finset.ne_of_mem_erase hl
        simp [dirGate, hd, this]
      have e0 : Complex.normSq (dirGate v (0,(k0,b))) = 0 := by simp [dirGate, hd, hk0]
      rw [← Finset.sum_erase_add _ _ (mem_univ (0:F)), e0, add_zero, if_pos hd, if_neg hk0, add_zero]
      exact Finset.sum_congr rfl e1
    · by_cases h0 : k0 = 0
      · subst h0
        simp only [dirGate, hd, false_and, if_false, true_and, if_true, zero_add]
        rw [Finset.sum_eq_single (0 : F)]
        · simp
        · intro l _ hl; simp [hl]
        · simp
      · simp [dirGate, hd, h0]
  simp_rw [hrow]
  rw [Finset.sum_add_distrib, ← Finset.sum_filter, ← Finset.sum_filter]
  have e1 : (univ.filter fun k0 : Fin n → F => LegModel.IsDir k0) = LegModel.dirs n F := rfl
  rw [e1, LegModel.sum_dirs (n := n) (F := F) (fun k => Complex.normSq (v (k, b)))]
  have h0 : (univ.filter fun a : Fin n → F => a = 0) = {0} := by ext; simp
  rw [h0, Finset.sum_singleton, ← Finset.sum_erase_add _ _ (mem_univ (0 : Fin n → F))]


/-! ### The circuit of Section 3 (steps 1 to 4), n variables -/

section Circuit

variable (χ : MulChar F ℂ) (ψ : AddChar F ℂ) {n : ℕ} (A : Matrix (Fin n) (Fin n) F) (s : Fin n → F) (D : F)

/-- Step 1: uniform state, query, sign and flag. -/
def state1 : (Fin n → F) × Bool → ℂ := oracleFlagGateG χ (LegB.fval A s D) (unifN F n)

/-- Step 2: Fourier transform over `Fⁿ` (the register `k`). -/
def state2 : (Fin n → F) × Bool → ℂ := fourierGateN ψ (state1 χ A s D)

/-- Step 3: the coherent map `k ↦ (λ, k₀)`. -/
def state3 : F × ((Fin n → F) × Bool) → ℂ := dirGate (state2 χ ψ A s D)

/-- Step 4: Fourier transform over `F` of the register `λ`, kernel `ψ(-λ w)`. -/
def state4 : F × ((Fin n → F) × Bool) → ℂ := LegCirc.fourierGate ψ (-1) (state3 χ ψ A s D)

/-- The classical outcome of a basis state `(w, (k₀, flag))`: the sample `(k₀, w)` when the oracle flag is
`0` and `k₀` is a direction, and `none` otherwise (zero value of `f`, or `k = 0`). -/
def outcome : F × ((Fin n → F) × Bool) → Option ((Fin n → F) × F) :=
  fun z => if LegModel.IsDir z.2.1 ∧ z.2.2 = false then some (z.2.1, z.1) else none

/-- The measurement distribution of a state: the probability of an outcome is the total squared
amplitude of the basis states with this outcome. -/
def measDist (v : F × ((Fin n → F) × Bool) → ℂ) (o : Option ((Fin n → F) × F)) : ℝ :=
  ∑ z ∈ univ.filter (fun z => outcome (n := n) z = o), Complex.normSq (v z)

/-- Every gate is norm preserving, so the final state has norm one. -/
theorem state4_nrm (hψ : ψ.IsPrimitive) : nrm (state4 χ ψ A s D) = 1 := by
  unfold state4 state3 state2 state1
  rw [LegCirc.fourierGate_nrm ψ hψ (-1) (neg_ne_zero.mpr one_ne_zero), dirGate_nrm,
    fourierGateN_nrm ψ hψ, oracleFlagGateG_nrm, nrm_unifN]

theorem measDist_sum (hψ : ψ.IsPrimitive) : ∑ o, measDist (n := n) (state4 χ ψ A s D) o = 1 := by
  unfold measDist
  rw [Finset.sum_fiberwise univ (outcome (n := n) (F := F)) (fun z => Complex.normSq (state4 χ ψ A s D z))]
  exact state4_nrm χ ψ A s D hψ

end Circuit


/-! ### The amplitudes of the circuit and the exact Fourier formula -/

section Amp

/-- The constant `κ = q^{n+1} / (G^{n+2} χ(D det A))` of the exact Fourier formula `(★)`:
`F(k) = κ · R(k) ψ(-k·s)`. -/
def kap (χ : MulChar F ℂ) (ψ : AddChar F ℂ) {n : ℕ} (A : Matrix (Fin n) (Fin n) F) (D : F) : ℂ :=
  (Fintype.card F : ℂ) ^ (n + 1) / (gaussSum χ ψ ^ (n + 2) * χ (D * A.det))

variable (χ : MulChar F ℂ) (hχ : χ ≠ 1) (hq : χ.IsQuadratic) (ψ : AddChar F ℂ) (hψ : ψ.IsPrimitive)
  (h2 : (2 : F) ≠ 0) {n : ℕ} (hn : Even n) (A : Matrix (Fin n) (Fin n) F) (hA : A.IsSymm)
  (hdet : IsUnit A.det) {D : F} (hD : D ≠ 0) (s : Fin n → F)

include hχ hψ hdet hD in
theorem kap_den_ne : gaussSum χ ψ ^ (n + 2) * χ (D * A.det) ≠ 0 := by
  have hg : gaussSum χ ψ ≠ 0 := by
    intro h
    have := LegendreRecon.normSq_gaussSum χ hχ ψ hψ
    rw [h] at this
    have hc : (0 : ℝ) < Fintype.card F := by exact_mod_cast Fintype.card_pos
    simp at this; linarith
  have hc : χ (D * A.det) ≠ 0 := by
    intro h
    have := LegendreRecon.normSq_char χ (mul_ne_zero hD hdet.ne_zero)
    rw [h] at this; simp at this
  exact mul_ne_zero (pow_ne_zero _ hg) hc

include hχ hq hψ h2 hn hA hdet hD in
/-- **The exact Fourier formula in line form**: `F(λ k₀) = κ · lineCoef(λ)`, with
`lineCoef(λ) = R(λ k₀) ψ(-λ k₀·s)` the coefficient of the line state of `LegB`. -/
theorem fcoef_eq (k : Fin n → F) :
    LegB.Fcoef χ ψ A s D k = kap χ ψ A D * (LegB.Rk ψ A D k * ψ (-(k ⬝ᵥ s))) := by
  have h := LegA.fourier_formula_general χ hχ hq ψ hψ h2 hn A hA hdet hD s k
  have hden := kap_den_ne χ hχ ψ hψ A hdet hD
  unfold kap
  rw [div_mul_eq_mul_div, eq_div_iff hden]
  unfold LegB.Rk LegB.Qstar LegB.Fcoef LegB.fval
  linear_combination (-1 : ℂ) * h

include hχ hψ hdet hD in
theorem normSq_kap : Complex.normSq (kap χ ψ A D) = (Fintype.card F : ℝ) ^ n := by
  unfold kap
  have hc : (0 : ℝ) < Fintype.card F := by exact_mod_cast Fintype.card_pos
  rw [map_div₀, map_pow, Complex.normSq_natCast, map_mul, map_pow,
    LegendreRecon.normSq_gaussSum χ hχ ψ hψ, LegendreRecon.normSq_char χ (mul_ne_zero hD hdet.ne_zero)]
  field_simp
  ring

/-- Amplitude after the Fourier transform over `Fⁿ`: `q^{-n} F(k)`. -/
theorem state2_apply (k : Fin n → F) :
    state2 χ ψ A s D (k, false) = (isq F) ^ n * (isq F) ^ n * LegB.Fcoef χ ψ A s D k := by
  unfold state2 fourierGateN state1 oracleFlagGateG unifN LegB.Fcoef
  simp only [Bool.false_eq_true, ite_false, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  ring

/-- The line state: for a direction `k₀` and `λ ≠ 0` the amplitude of `(λ, k₀, 0)` after the direction gate. -/
theorem state3_apply {k0 : Fin n → F} (hd : LegModel.IsDir k0) {l : F} (hl : l ≠ 0) :
    state3 χ ψ A s D (l, (k0, false)) = state2 χ ψ A s D (l • k0, false) := by
  simp [state3, dirGate, hd, hl]

theorem state3_zero {k0 : Fin n → F} (hd : LegModel.IsDir k0) :
    state3 χ ψ A s D (0, (k0, false)) = 0 := by
  simp [state3, dirGate, hd, hd.ne_zero]

include hχ hq hψ h2 hn hA hdet hD in
/-- **The line state and its second transform.** For a direction `k₀`, the amplitude of the outcome
`(w, k₀, flag 0)` is `q^{-(2n+1)/2}`-normalised `κ` times the transform `lineFT` of `LegB`. -/
theorem state4_apply {k0 : Fin n → F} (hd : LegModel.IsDir k0) (w : F) :
    state4 χ ψ A s D (w, (k0, false)) =
      (isq F) ^ (2 * n + 1) * kap χ ψ A D * LegB.lineFT ψ (LegB.lineCoef ψ A D s k0) w := by
  unfold state4 LegCirc.fourierGate
  simp only
  rw [← Finset.sum_erase_add _ _ (mem_univ (0 : F)), state3_zero χ ψ A s hd, mul_zero, add_zero]
  unfold LegB.lineFT
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun l hl => ?_
  have hl0 : l ≠ 0 := Finset.ne_of_mem_erase hl
  rw [state3_apply χ ψ A s hd hl0, state2_apply χ ψ A s _, fcoef_eq χ hχ hq ψ hψ h2 hn A hA hdet hD s]
  unfold LegB.lineCoef
  have e : ψ (-1 * w * l) = ψ (-(l * w)) := by congr 1; ring
  rw [e, show 2 * n + 1 = n + n + 1 by ring, pow_succ, pow_add]
  ring


include hχ hq hψ h2 hn hA hdet hD in
/-- **The probability of the outcome `(k₀, w)` of the circuit is the model probability `someProb`.** -/
theorem state4_normSq {k0 : Fin n → F} (hd : LegModel.IsDir k0) (w : F) :
    Complex.normSq (state4 χ ψ A s D (w, (k0, false))) = LegModel.someProb ψ A s D (k0, w) := by
  have hc : (0 : ℝ) < Fintype.card F := by exact_mod_cast Fintype.card_pos
  rw [state4_apply χ hχ hq ψ hψ h2 hn A hA hdet hD s hd w]
  simp only [Complex.normSq_mul, map_pow, normSq_isq, normSq_kap χ hχ ψ hψ A hdet hD]
  unfold LegModel.someProb
  rw [if_pos hd]
  have hN := LegB.normN_eq_nzCount χ hχ hq ψ hψ h2 hn A hA hdet hD s
  have hNpos : (0 : ℝ) < LegB.nzCount A s D := by rw [← hN]; exact LegB.normN_pos ψ A
  have hln := LegModel.lineNorm_eq ψ A s D k0
  unfold LegB.lineProb
  by_cases hdm : LegModel.dirMass ψ A D k0 = 0
  · have h0 : LegB.lineNorm (LegB.lineCoef ψ A D s k0) = 0 := by rw [hln, hdm, mul_zero]
    have hc0 : ∀ l ∈ univ.erase (0 : F), LegB.lineCoef ψ A D s k0 l = 0 := by
      intro l hl
      have := (Finset.sum_eq_zero_iff_of_nonneg (fun l _ => Complex.normSq_nonneg _)).mp h0 l hl
      exact Complex.normSq_eq_zero.mp this
    have : LegB.lineFT ψ (LegB.lineCoef ψ A D s k0) w = 0 := by
      unfold LegB.lineFT
      exact Finset.sum_eq_zero fun l hl => by rw [hc0 l hl, zero_mul]
    rw [this, hdm]; simp
  · rw [hln, hN]
    field_simp
    ring_nf
    have hq0 := hc.ne'
    have e : (Fintype.card F : ℝ) * (Fintype.card F : ℝ) ^ (n * 2) * (Fintype.card F : ℝ)⁻¹ *
        ((Fintype.card F : ℝ)⁻¹) ^ (n * 2) = 1 := by
      have hm : ∀ m : ℕ, (Fintype.card F : ℝ) ^ m * ((Fintype.card F : ℝ)⁻¹) ^ m = 1 := fun m => by
        rw [← mul_pow, mul_inv_cancel₀ hq0, one_pow]
      calc _ = ((Fintype.card F : ℝ) * (Fintype.card F : ℝ)⁻¹) *
            ((Fintype.card F : ℝ) ^ (n * 2) * ((Fintype.card F : ℝ)⁻¹) ^ (n * 2)) := by ring
        _ = 1 := by rw [hm, mul_inv_cancel₀ hq0, one_mul]
    rw [e, one_mul]

end Amp

section Final

variable (χ : MulChar F ℂ) (hχ : χ ≠ 1) (hq : χ.IsQuadratic) (ψ : AddChar F ℂ) (hψ : ψ.IsPrimitive)
  (h2 : (2 : F) ≠ 0) {n : ℕ} (hn : Even n) (A : Matrix (Fin n) (Fin n) F) (hA : A.IsSymm)
  (hdet : IsUnit A.det) {D : F} (hD : D ≠ 0) (s : Fin n → F)

/-- The fibre of the outcome `some (k₀, w)` is the single basis state `(w, k₀, 0)` when `k₀` is a
direction, and empty otherwise. -/
theorem measDist_some (v : F × ((Fin n → F) × Bool) → ℂ) (p : (Fin n → F) × F) :
    measDist v (some p) = if LegModel.IsDir p.1 then Complex.normSq (v (p.2, (p.1, false))) else 0 := by
  unfold measDist
  have key : ∀ z : F × ((Fin n → F) × Bool), outcome z = some p ↔
      LegModel.IsDir p.1 ∧ z = (p.2, (p.1, false)) := by
    rintro ⟨w, k0, b⟩
    unfold outcome
    by_cases h : LegModel.IsDir k0 ∧ b = false
    · obtain ⟨hk, hb⟩ := h
      subst hb
      rw [if_pos ⟨hk, rfl⟩]
      constructor
      · intro h1
        have := Option.some.inj h1
        simp only [Prod.ext_iff] at this
        obtain ⟨a1, a2⟩ := this
        refine ⟨a1 ▸ hk, ?_⟩
        rw [a1, a2]
      · rintro ⟨_, h2⟩
        simp only [Prod.ext_iff] at h2
        obtain ⟨a1, a2, a3⟩ := h2
        rw [a1, a2]
    · simp only [h, if_false, reduceCtorEq, false_iff]
      rintro ⟨hd, h1⟩
      simp only [Prod.ext_iff] at h1
      exact h ⟨h1.2.1 ▸ hd, h1.2.2⟩
  by_cases hd : LegModel.IsDir p.1
  · rw [if_pos hd]
    have : (univ.filter fun z : F × ((Fin n → F) × Bool) => outcome z = some p) = {(p.2, (p.1, false))} := by
      ext z
      rw [Finset.mem_filter, Finset.mem_singleton, key]
      simp [hd]
    rw [this, Finset.sum_singleton]
  · rw [if_neg hd]
    have : (univ.filter fun z : F × ((Fin n → F) × Bool) => outcome z = some p) = ∅ := by
      ext z
      rw [Finset.mem_filter, key]
      simp [hd]
    rw [this, Finset.sum_empty]

include hχ hq hψ h2 hn hA hdet hD in
theorem measDist_some_eq (p : (Fin n → F) × F) :
    measDist (state4 χ ψ A s D) (some p) = LegModel.someProb ψ A s D p := by
  obtain ⟨k0, w⟩ := p
  rw [measDist_some]
  by_cases hd : LegModel.IsDir k0
  · rw [if_pos hd]
    exact state4_normSq χ hχ hq ψ hψ h2 hn A hA hdet hD s hd w
  · simp [LegModel.someProb, hd]

include hχ hq hψ h2 hn hA hdet hD in
/-- **Main theorem (n even).** The measurement distribution of the circuit of Section 3 (uniform state,
query with flag, Fourier transform over `Fⁿ`, direction gate, Fourier transform over `λ`, measurement
of `(k₀, w)`) is exactly the model distribution `LegModel.runProb` of one run. -/
theorem circuit_runProb (o : Option ((Fin n → F) × F)) :
    measDist (state4 χ ψ A s D) o = LegModel.runProb ψ A s D o := by
  cases o with
  | some p =>
    rw [measDist_some_eq χ hχ hq ψ hψ h2 hn A hA hdet hD s]
    rfl
  | none =>
    have hsum := measDist_sum χ ψ A s D hψ
    rw [Fintype.sum_option] at hsum
    have hs : ∑ p, measDist (state4 χ ψ A s D) (some p) = ∑ p, LegModel.someProb ψ A s D p :=
      Finset.sum_congr rfl fun p _ => measDist_some_eq χ hχ hq ψ hψ h2 hn A hA hdet hD s p
    rw [hs] at hsum
    unfold LegModel.runProb
    linarith

end Final

/-! ### The peak lemma for the circuit's outcome distribution -/

section Peak

variable (χ : MulChar F ℂ) (hχ : χ ≠ 1) (hq : χ.IsQuadratic) (ψ : AddChar F ℂ) (hψ : ψ.IsPrimitive)
  (h2 : (2 : F) ≠ 0) {n : ℕ} (hn : Even n) (A : Matrix (Fin n) (Fin n) F) (hA : A.IsSymm)
  (hdet : IsUnit A.det) {D : F} (hD : D ≠ 0) (s : Fin n → F)

include hχ hq hψ h2 hn hA hdet hD in
/-- **Peak lemma through the circuit.** If the direction `k₀` has `D Q*(k₀) = r²` with `r ≠ 0`, the
circuit outputs `(k₀, r - k₀·s)` with probability `(N/qⁿ) · P(dir k₀) · (q - 2)/(2q)`, and the same for
`(k₀, -r - k₀·s)`; the two outcomes are distinct and both satisfy `(w + k₀·s)² = D Q*(k₀)`. -/
theorem circuit_peak {k0 : Fin n → F} (hd : LegModel.IsDir k0) {r : F} (hr : r ^ 2 = D * LegB.Qstar A k0)
    (hr0 : r ≠ 0) :
    measDist (state4 χ ψ A s D) (some (k0, r - k0 ⬝ᵥ s)) =
      ((LegB.nzCount A s D : ℝ) / (Fintype.card F : ℝ) ^ n) * LegModel.dirMass ψ A D k0 *
        (((Fintype.card F : ℝ) - 2) / (2 * Fintype.card F)) ∧
    measDist (state4 χ ψ A s D) (some (k0, -r - k0 ⬝ᵥ s)) =
      ((LegB.nzCount A s D : ℝ) / (Fintype.card F : ℝ) ^ n) * LegModel.dirMass ψ A D k0 *
        (((Fintype.card F : ℝ) - 2) / (2 * Fintype.card F)) ∧
    (r - k0 ⬝ᵥ s ≠ -r - k0 ⬝ᵥ s) ∧
    ((r - k0 ⬝ᵥ s) + k0 ⬝ᵥ s) ^ 2 = D * LegB.Qstar A k0 ∧
    ((-r - k0 ⬝ᵥ s) + k0 ⬝ᵥ s) ^ 2 = D * LegB.Qstar A k0 := by
  obtain ⟨hne, -, hp1, hp2, -, e1, e2⟩ := LegB.line_two_roots ψ hψ h2 s k0 hr hr0
  refine ⟨?_, ?_, hne, e1, e2⟩
  · rw [measDist_some_eq χ hχ hq ψ hψ h2 hn A hA hdet hD s]
    unfold LegModel.someProb
    rw [if_pos hd, hp1]
  · rw [measDist_some_eq χ hχ hq ψ hψ h2 hn A hA hdet hD s]
    unfold LegModel.someProb
    rw [if_pos hd, hp2]

end Peak

/-! ### Non-vacuity and failure without a hypothesis -/

section Content

open LegB in
/-- **Non-vacuity.** Over `F = ZMod 5` with `n = 2`, `A = 1`, `D = 1`, `s = 0`, all hypotheses of
`circuit_runProb` hold; the circuit is norm preserving, its measurement distribution equals the model
`runProb`, and the isotropic direction `k₀ = (1, 2)` is measured with the outcome `w = 0` with positive
probability. -/
theorem circuit_content :
    have : Fact (Nat.Prime 5) := ⟨by norm_num⟩
    ∃ (χ : MulChar (ZMod 5) ℂ) (ψ : AddChar (ZMod 5) ℂ),
      χ ≠ 1 ∧ χ.IsQuadratic ∧ ψ.IsPrimitive ∧ (2 : ZMod 5) ≠ 0 ∧ Even 2 ∧
      (1 : Matrix (Fin 2) (Fin 2) (ZMod 5)).IsSymm ∧ IsUnit (1 : Matrix (Fin 2) (Fin 2) (ZMod 5)).det ∧
      (1 : ZMod 5) ≠ 0 ∧
      nrm (state4 χ ψ (1 : Matrix (Fin 2) (Fin 2) (ZMod 5)) (0 : Fin 2 → ZMod 5) 1) = 1 ∧
      (∀ o, measDist (state4 χ ψ (1 : Matrix (Fin 2) (Fin 2) (ZMod 5)) (0 : Fin 2 → ZMod 5) 1) o =
        LegModel.runProb ψ (1 : Matrix (Fin 2) (Fin 2) (ZMod 5)) (0 : Fin 2 → ZMod 5) 1 o) ∧
      0 < measDist (state4 χ ψ (1 : Matrix (Fin 2) (Fin 2) (ZMod 5)) (0 : Fin 2 → ZMod 5) 1)
        (some (![1, 2], 0)) := by
  have : Fact (Nat.Prime 5) := ⟨by norm_num⟩
  obtain ⟨χ, ψ, hχ, hq, hψ, h2, hn, hA, hdet, hD⟩ := LegB.content_hypotheses
  refine ⟨χ, ψ, hχ, hq, hψ, h2, hn, hA, hdet, hD, state4_nrm _ _ _ _ _ hψ,
    fun o => circuit_runProb χ hχ hq ψ hψ h2 hn _ hA hdet hD _ o, ?_⟩
  have hd : LegModel.IsDir (![1, 2] : Fin 2 → ZMod 5) := ⟨0, by simp, by simp⟩
  have hiso : Qstar (1 : Matrix (Fin 2) (Fin 2) (ZMod 5)) (![1, 2] : Fin 2 → ZMod 5) = 0 := by
    have h5 : (5 : ZMod 5) = 0 := ZMod.natCast_self 5
    simp only [Qstar, inv_one, Matrix.one_mulVec, dotProduct, Fin.sum_univ_two]
    simp
    linear_combination h5
  rw [measDist_some_eq χ hχ hq ψ hψ h2 hn _ hA hdet hD _]
  unfold LegModel.someProb
  rw [if_pos hd]
  have hN := LegB.normN_eq_nzCount χ hχ hq ψ hψ h2 hn (1 : Matrix (Fin 2) (Fin 2) (ZMod 5)) hA hdet hD
    (0 : Fin 2 → ZMod 5)
  have hnz : (0 : ℝ) < nzCount (1 : Matrix (Fin 2) (Fin 2) (ZMod 5)) (0 : Fin 2 → ZMod 5) 1 := by
    rw [← hN]; exact normN_pos ψ _
  have hdm : 0 < LegModel.dirMass ψ (1 : Matrix (Fin 2) (Fin 2) (ZMod 5)) 1 (![1, 2] : Fin 2 → ZMod 5) := by
    unfold LegModel.dirMass
    refine Finset.sum_pos (fun l _ => ?_) ⟨1, by simp⟩
    rw [probK_isotropic ψ _ _ _ (by rw [Qstar_smul, hiso, mul_zero])]
    exact one_div_pos.mpr (normN_pos ψ _)
  obtain ⟨-, hlp, -⟩ := LegB.line_isotropic ψ hψ h2 (0 : Fin 2 → ZMod 5) _ hiso
  have e : (-((![1, 2] : Fin 2 → ZMod 5) ⬝ᵥ (0 : Fin 2 → ZMod 5))) = 0 := by simp
  rw [e] at hlp
  rw [hlp]
  have h5 : (2 : ℝ) < Fintype.card (ZMod 5) := by rw [ZMod.card]; norm_num
  have : 0 < ((Fintype.card (ZMod 5) : ℝ) - 1) / Fintype.card (ZMod 5) := by
    rw [ZMod.card]; norm_num
  positivity

/-- **Without the primitive character the Fourier gate is not unitary.** For the trivial character
`ψ = 1` the gate sends the uniform state of norm `1` to a state of squared norm `qⁿ`. -/
theorem fourierGateN_fails_without_primitive (n : ℕ) :
    nrm (fourierGateN (n := n) (S := Unit) (1 : AddChar F ℂ) (fun _ => (isq F) ^ n)) =
      (Fintype.card F : ℝ) ^ n := by
  have hc : (0 : ℝ) < Fintype.card F := by exact_mod_cast Fintype.card_pos
  have e : ∀ p : (Fin n → F) × Unit, fourierGateN (n := n) (S := Unit) (1 : AddChar F ℂ)
      (fun _ => (isq F) ^ n) p = 1 := by
    intro p
    unfold fourierGateN
    simp only [AddChar.one_apply, one_mul, Finset.sum_const, Finset.card_univ, Fintype.card_fun,
      Fintype.card_fin, nsmul_eq_mul]
    have hh : (isq F) * (isq F) = ((Fintype.card F : ℂ))⁻¹ := by
      unfold isq
      rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (by positivity)]
      simp
    push_cast
    have e1 : (isq F) ^ n * ((Fintype.card F : ℂ) ^ n * (isq F) ^ n) =
        ((isq F) * (isq F)) ^ n * (Fintype.card F : ℂ) ^ n := by ring
    rw [e1, hh, ← mul_pow, inv_mul_cancel₀ (by exact_mod_cast hc.ne'), one_pow]
  unfold nrm
  simp [e]

end Content

#print axioms state4_nrm
#print axioms state4_apply
#print axioms state4_normSq
#print axioms circuit_runProb
#print axioms circuit_peak
#print axioms dirGate_nrm
#print axioms fourierGateN_nrm
#print axioms oracleFlagGateG_nrm
#print axioms fcoef_eq
#print axioms fourier_orthN
#print axioms circuit_content
#print axioms fourierGateN_fails_without_primitive

end LegCirc3
