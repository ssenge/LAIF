import Mathlib
import U12XT10_Num

/-!
# Theorem 10 (a) over `Z[ζ_c]`: the failure probability and the list

The cited results of [1] enter as hypotheses: the structure bound for the canonical filtration (the probability
that the first minimum of the lattice is small), the one-sided tail bound for sums of bounded independent
variables, the moment condition on the secret and the error, and the decoder of [1]. All steps of the
argument that are specific to the ring `Z[ζ_c]` (choice of the radius, constants, small ratio chain, union
bound) are proved.
-/

namespace U12XT10

open MeasureTheory Real

/-- The weighted scale `λ_q = ω^{d/k} q^{m/k}`. -/
noncomputable def lamq (ω q : ℝ) (d m k : ℕ) : ℝ := ω ^ ((d:ℝ) / k) * q ^ ((m:ℝ) / k)

theorem lamq_pos (ω q : ℝ) (d m k : ℕ) (hω : 0 < ω) (hq : 0 < q) : 0 < lamq ω q d m k := by
  unfold lamq; positivity

/-- `q^{m/k} ≤ λ_q` for `ω ≥ 1`. -/
theorem qpow_le_lamq (ω q : ℝ) (d m k : ℕ) (hω : 1 ≤ ω) (hq : 0 < q) :
    q ^ ((m:ℝ) / k) ≤ lamq ω q d m k := by
  unfold lamq
  have : 1 ≤ ω ^ ((d:ℝ) / k) := Real.one_le_rpow hω (by positivity)
  have h : 0 < q ^ ((m:ℝ) / k) := by positivity
  nlinarith

/-- `q^{1 - d/k} = q^{m/k}` for `k = d + m`. -/
theorem q_one_sub (q : ℝ) (d m k : ℕ) (hk : k = d + m) (hkpos : 0 < k) (hq : 0 < q) :
    q ^ (1 - (d:ℝ) / k) = q ^ ((m:ℝ) / k) := by
  congr 1
  have : (k:ℝ) = d + m := by exact_mod_cast hk
  have hk0 : (k:ℝ) ≠ 0 := by positivity
  field_simp; linarith

/-- Normalized determinant of the lattice `Λ_A^ω` (D1): determinant `ω^{dn} q^{mn} ν^{kn}` gives
`nd = ν λ_q`. -/
theorem nd_Lambda (ω q ν : ℝ) (d m n : ℕ) (hω : 0 < ω) (hq : 0 < q) (hν : 0 < ν) (hn : 0 < n) (hd : 0 < d + m) :
    (ω ^ (d * n) * q ^ (m * n) * ν ^ ((d + m) * n)) ^ (1 / (((d + m) * n : ℕ) : ℝ)) =
      ν * lamq ω q d m (d + m) := by
  have hN : (0:ℝ) < (((d + m) * n : ℕ) : ℝ) := by positivity
  unfold lamq
  have hpos : 0 ≤ ω ^ (d * n) := by positivity
  rw [Real.mul_rpow (by positivity) (by positivity), Real.mul_rpow (by positivity) (by positivity)]
  have e1 : ∀ (x : ℝ) (a : ℕ), 0 < x → (x ^ a) ^ (1 / (((d + m) * n : ℕ) : ℝ)) =
      x ^ ((a : ℝ) / (d + m)  / n) := by
    intro x a hx
    rw [← Real.rpow_natCast, ← Real.rpow_mul hx.le]
    congr 1; push_cast; field_simp
  rw [e1 ω _ hω, e1 q _ hq, e1 ν _ hν]
  have h1 : (((d * n : ℕ) : ℝ) / (d + m) / n) = (d:ℝ) / (d + m : ℕ) := by
    have : (n:ℝ) ≠ 0 := by positivity
    push_cast; field_simp
  have h2 : (((m * n : ℕ) : ℝ) / (d + m) / n) = (m:ℝ) / (d + m : ℕ) := by
    have : (n:ℝ) ≠ 0 := by positivity
    push_cast; field_simp
  have h3 : ((((d + m) * n : ℕ) : ℝ) / (d + m) / n) = 1 := by
    have : (n:ℝ) ≠ 0 := by positivity
    have : (d + m : ℝ) ≠ 0 := by exact_mod_cast hd.ne'
    push_cast; field_simp
  rw [h1, h2, h3, Real.rpow_one]; ring

/-- The union of the three bad events has small probability and, outside it, the list contains the sample. -/
theorem thm10a_core {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    -- parameters
    (n k d m : ℕ) (hk : k = d + m) (hkpos : 0 < k) (hn : 0 < n) (w : ℕ)
    (η γ0 ν τ q ω σe α B0 p0 S ES : ℝ)
    (hη : 0 < η) (hγ : 0 < γ0) (hν : 0 < ν) (hτ : 0 < τ) (hq : 2 ≤ q) (hω : 1 ≤ ω)
    (hσ : 0 < σe) (hB : 0 < B0)
    -- (Small ratio, conductor c), with σ_e = α_e q
    (hσα : σe = α * q)
    (hα : α ≤ ν * q ^ (-(d:ℝ) / k) / ((2:ℝ) ^ η * γ0 * τ * Real.sqrt ((k * n : ℕ) : ℝ)))
    -- random quantities
    (SX nrm ndmin : Ω → ℝ) (inList : Ω → Prop)
    -- the moment bound ES ≤ kn σ_e^2 for the truncated sums
    (hES : ES ≤ ((k * n : ℕ) : ℝ) * σe ^ 2)
    -- Lemma 13 (a) value of S
    (hS : S ≤ 3 * Real.exp (2 * w) * Real.log (2 * q))
    -- cited: structure bound of the canonical filtration for the ring Z[ζ_c]  (I2)
    (hI2 : μ {ω' | ndmin ω' ≤ Real.exp (-η / 5) * (ν * lamq ω q d m k)} ≤
      ENNReal.ofReal ((3 / 2 : ℝ) ^ k * (2 * S + 1) * Real.exp (-η / 5 * n)))
    -- cited: one-sided tail bound for sums of independent bounded variables (C5)
    (hC5 : μ {ω' | η / Real.sqrt 2 * ((k * n : ℕ) : ℝ) * σe ^ 2 ≤ SX ω' - ES} ≤
      ENNReal.ofReal (Real.exp (-(2 * (η / Real.sqrt 2 * ((k * n : ℕ) : ℝ) * σe ^ 2) ^ 2 /
        (((k * n : ℕ) : ℝ) * (B0 ^ 2 * σe ^ 2) ^ 2)))))
    -- cited: some coefficient exceeds B0 σ_e with probability at most p0 (D2)
    (E3 : Set Ω) (hE3 : μ E3 ≤ ENNReal.ofReal p0)
    -- norm comparison outside E3 (Section 1)
    (hnorm : ∀ ω', ω' ∉ E3 → nrm ω' ≤ τ * Real.sqrt (SX ω'))
    -- cited: the decoder (I3)
    (hdec : ∀ ρ : ℝ, ∀ r : ℚ, ρ ^ 2 = r → ∀ ω', γ0 * ρ < ndmin ω' → nrm ω' ≤ ρ → inList ω') :
    ∃ ρ : ℝ, ∃ r : ℚ, ρ ^ 2 = r ∧
      Real.exp (-η / 3) * (ν * lamq ω q d m k) ≤ γ0 * ρ ∧
      γ0 * ρ ≤ Real.exp (-η / 4) * (ν * lamq ω q d m k) ∧
      μ {ω' | ¬ inList ω'} ≤
        ENNReal.ofReal (7 * Real.exp (2 * w) * (3 / 2) ^ k * Real.log (2 * q) * Real.exp (-η / 5 * n))
        + ENNReal.ofReal (Real.exp (-(η ^ 2 * ((k * n : ℕ) : ℝ) / B0 ^ 4))) + ENNReal.ofReal p0 := by
  have hq0 : 0 < q := by linarith
  have hω0 : 0 < ω := by linarith
  have hkn : (0:ℝ) < ((k * n : ℕ) : ℝ) := by positivity
  have hlam := lamq_pos ω q d m k hω0 hq0
  have hV : 0 < ν * lamq ω q d m k := by positivity
  obtain ⟨ρ, r, hr, h1, h2⟩ := exists_rho η γ0 (ν * lamq ω q d m k) hη hγ hV
  refine ⟨ρ, r, hr, h1, h2, ?_⟩
  set E1 : Set Ω := {ω' | ndmin ω' ≤ Real.exp (-η / 5) * (ν * lamq ω q d m k)} with hE1
  set E2 : Set Ω := {ω' | η / Real.sqrt 2 * ((k * n : ℕ) : ℝ) * σe ^ 2 ≤ SX ω' - ES} with hE2
  have hsub : {ω' | ¬ inList ω'} ⊆ E1 ∪ E2 ∪ E3 := by
    intro ω' hω'
    by_contra hnot
    simp only [Set.mem_union, not_or] at hnot
    obtain ⟨⟨h1', h2'⟩, h3'⟩ := hnot
    apply hω'
    refine hdec ρ r hr ω' ?_ ?_
    · -- ndmin > γ0 ρ
      have : Real.exp (-η / 4) * (ν * lamq ω q d m k) < Real.exp (-η / 5) * (ν * lamq ω q d m k) :=
        mul_lt_mul_of_pos_right (Real.exp_lt_exp.2 (by linarith)) hV
      have h1'' : Real.exp (-η / 5) * (ν * lamq ω q d m k) < ndmin ω' := not_le.1 h1'
      linarith
    · -- nrm ≤ ρ
      have hSX : SX ω' < (1 + η / Real.sqrt 2) * ((k * n : ℕ) : ℝ) * σe ^ 2 :=
        step3_sum η _ σe ES (SX ω') hES (not_le.1 h2')
      have hsq : Real.sqrt (SX ω') ≤ Real.sqrt (1 + η / Real.sqrt 2) * Real.sqrt ((k * n : ℕ) : ℝ) * σe := by
        calc Real.sqrt (SX ω') ≤ Real.sqrt ((1 + η / Real.sqrt 2) * ((k * n : ℕ) : ℝ) * σe ^ 2) :=
              Real.sqrt_le_sqrt hSX.le
          _ = _ := by
            rw [Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity), Real.sqrt_sq hσ.le]
      have hN : nrm ω' ≤ τ * Real.sqrt (1 + η / Real.sqrt 2) * Real.sqrt ((k * n : ℕ) : ℝ) * σe := by
        have := mul_le_mul_of_nonneg_left hsq hτ.le
        calc nrm ω' ≤ τ * Real.sqrt (SX ω') := hnorm ω' h3'
          _ ≤ _ := by linarith
      have hsk : 0 < Real.sqrt ((k * n : ℕ) : ℝ) := Real.sqrt_pos.2 hkn
      have hD : 0 < (2:ℝ) ^ η * γ0 * τ * Real.sqrt ((k * n : ℕ) : ℝ) := by positivity
      have hσle : σe ≤ ν * q ^ ((m:ℝ) / k) / ((2:ℝ) ^ η * γ0 * τ * Real.sqrt ((k * n : ℕ) : ℝ)) := by
        rw [hσα]
        have := mul_le_mul_of_nonneg_right hα hq0.le
        refine this.trans (le_of_eq ?_)
        have e : q ^ (-(d:ℝ) / k) * q = q ^ ((m:ℝ) / k) := by
          rw [← q_one_sub q d m k hk hkpos hq0, ← Real.rpow_add_one hq0.ne']
          congr 1; ring
        rw [div_mul_eq_mul_div, mul_assoc, e]
      have hchain := step4_chain η γ0 τ ν (q ^ ((m:ℝ) / k)) (lamq ω q d m k) σe (nrm ω')
        ((k * n : ℕ) : ℝ) hη hγ hτ hν (by positivity) (qpow_le_lamq ω q d m k hω hq0) hkn hN hσle
      have : Real.exp (-η / 3) * ν * lamq ω q d m k / γ0 ≤ ρ := by
        rw [div_le_iff₀ hγ]; nlinarith [h1]
      linarith
  have hmeas : μ {ω' | ¬ inList ω'} ≤ μ E1 + μ E2 + μ E3 :=
    (measure_mono hsub).trans ((measure_union_le _ _).trans (by gcongr; exact measure_union_le _ _))
  have hb1 : μ E1 ≤ ENNReal.ofReal (7 * Real.exp (2 * w) * (3 / 2) ^ k * Real.log (2 * q) * Real.exp (-η / 5 * n)) := by
    refine hI2.trans (ENNReal.ofReal_le_ofReal ?_)
    exact mul_le_mul_of_nonneg_right (step2_const k w q S hq hS) (Real.exp_pos _).le
  have hb2 : μ E2 ≤ ENNReal.ofReal (Real.exp (-(η ^ 2 * ((k * n : ℕ) : ℝ) / B0 ^ 4))) := by
    have := hoeffding_exponent η ((k * n : ℕ) : ℝ) σe B0 hkn hσ hB
    rw [this] at hC5; exact hC5
  calc μ {ω' | ¬ inList ω'} ≤ μ E1 + μ E2 + μ E3 := hmeas
    _ ≤ _ := by gcongr

end U12XT10
