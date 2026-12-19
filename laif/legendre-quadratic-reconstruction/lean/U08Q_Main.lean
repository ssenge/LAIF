import U08Q_Hyp
import LegMain

/-!
# Joint cost and failure theorem for quadric reconstruction

Combines the resource bounds of `U08CM.theorem3` with the failure bounds of
`LegMain.theorem3_even` and `LegMain.theorem3_odd` at the shared sample count
`M = U08CM.samples n δ`, together with non-vacuous instances at `q = 8419`,
the trivial bound at `q = 67`, and the field-order threshold for `n = 3`, `δ = 1 / 2`.
-/

namespace U08Q

noncomputable section

/-! ### Joint cost and failure theorems -/

/-- Theorem 3 (even dimension `n >= 2`), joint cost and failure bound with shared sample
count `M = U08CM.samples n δ`. Combines all resource bounds of `U08CM.theorem3` with the
failure probability bound `δ + 2 M / q` of `LegMain.theorem3_even`. -/
theorem theorem3_joint_even {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (χ : MulChar F ℂ) (hχ : χ ≠ 1) (hq : χ.IsQuadratic)
    (ψ : AddChar F ℂ) (hψ : ψ.IsPrimitive)
    (hodd : Odd (Fintype.card F)) (h2 : (2 : F) ≠ 0) (hq62 : (62 : ℝ) ≤ Fintype.card F)
    {n : ℕ} (hn : Even n) (hn2 : 2 ≤ n)
    (A : Matrix (Fin n) (Fin n) F) (hA : A.IsSymm) (hdet : IsUnit A.det)
    {D : F} (hD : D ≠ 0) (s : Fin n → F)
    (δ : ℝ) (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (w o : ℕ → ℕ) {cA ck : ℕ} (hw : U08CM.FieldCost w cA ck) (ho : U08CM.OracleCost o cA ck)
    (sign : Bool) :
    8 * (LegModel.numUnknowns (U08CM.sectionDim n) : ℝ) +
      16 * Real.log ((U08CM.sections n : ℝ) / δ) ≤ (U08CM.samples n δ : ℝ) ∧
    U08CM.quadricQueries n δ sign ≤ 2 * U08CM.sections n * U08CM.samples n δ + 1 ∧
    (U08CM.quadricQueries n δ sign : ℝ) ≤ 700 * ((n : ℝ) ^ 2 + Real.log (1 / δ)) ∧
    U08CM.quantumSlots n δ ≤ U08CM.quantumPoly n (U08CM.logUnits δ) ∧
    U08CM.classicalSlots F n δ ≤ U08CM.classicalPoly n (U08CM.logUnits δ) ∧
    U08CM.quadricTime F w o n δ sign ≤
      U08CM.timePoly cA ck n (Nat.clog 2 (Fintype.card F)) (U08CM.logUnits δ) ∧
    LegModel.runsExp (LegModel.runProb ψ A s D) (U08CM.samples n δ)
      (fun l => if LegModel.Good A s D χ l then 0 else 1) ≤
      δ + 2 * (U08CM.samples n δ : ℝ) / Fintype.card F := by
  obtain ⟨hM0, hq1, hq2, hQ, hC, hT⟩ :=
    U08CM.theorem3 F w o hw ho hodd n hn2 δ hδ hδ1 sign
  have hM : 8 * ((n + n * (n + 1) / 2 : ℕ) : ℝ) + 16 * Real.log (1 / δ) ≤
      (U08CM.samples n δ : ℝ) := by
    have hd : U08CM.sectionDim n = n := by unfold U08CM.sectionDim; exact ite_eq_left hn
    have hs : U08CM.sections n = 1 := by unfold U08CM.sections; exact ite_eq_left hn
    rw [hd, hs, Nat.cast_one] at hM0
    unfold LegModel.numUnknowns at hM0
    exact hM0
  have hfail := LegMain.theorem3_even χ hχ hq ψ hψ h2 hn hn2 A hA hdet hD s hq62
    δ hδ hδ1 (U08CM.samples n δ) hM
  exact ⟨hM0, hq1, hq2, hQ, hC, hT, hfail⟩

/-- Theorem 3 (odd dimension `n = m + 1`, `m >= 2` even), joint cost and failure bound
with shared sample count `M = U08CM.samples (m + 1) δ`. Combines all resource bounds of
`U08CM.theorem3` with the failure probability bound `δ + 14 M / q` of
`LegMain.theorem3_odd` under `LegOdd.Generic A s D ν β`. -/
theorem theorem3_joint_odd {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (χ : MulChar F ℂ) (hχ : χ ≠ 1) (hq : χ.IsQuadratic)
    (ψ : AddChar F ℂ) (hψ : ψ.IsPrimitive)
    (hodd : Odd (Fintype.card F)) (h2 : (2 : F) ≠ 0) (hq62 : (62 : ℝ) ≤ Fintype.card F)
    {m : ℕ} (hm : Even m) (hm2 : 2 ≤ m)
    (A : Matrix (Fin (m + 1)) (Fin (m + 1)) F) (hA : A.IsSymm) (hdet : IsUnit A.det)
    {D : F} (hD : D ≠ 0) (s : Fin (m + 1) → F)
    (ν : Fin 3 → Fin (m + 1) → F) (β : F) (hg : LegOdd.Generic A s D ν β)
    (δ : ℝ) (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (w o : ℕ → ℕ) {cA ck : ℕ} (hw : U08CM.FieldCost w cA ck) (ho : U08CM.OracleCost o cA ck)
    (sign : Bool) :
    8 * (LegModel.numUnknowns (U08CM.sectionDim (m + 1)) : ℝ) +
      16 * Real.log ((U08CM.sections (m + 1) : ℝ) / δ) ≤ (U08CM.samples (m + 1) δ : ℝ) ∧
    U08CM.quadricQueries (m + 1) δ sign ≤
      2 * U08CM.sections (m + 1) * U08CM.samples (m + 1) δ + 1 ∧
    (U08CM.quadricQueries (m + 1) δ sign : ℝ) ≤
      700 * (((m + 1 : ℕ) : ℝ) ^ 2 + Real.log (1 / δ)) ∧
    U08CM.quantumSlots (m + 1) δ ≤ U08CM.quantumPoly (m + 1) (U08CM.logUnits δ) ∧
    U08CM.classicalSlots F (m + 1) δ ≤ U08CM.classicalPoly (m + 1) (U08CM.logUnits δ) ∧
    U08CM.quadricTime F w o (m + 1) δ sign ≤
      U08CM.timePoly cA ck (m + 1) (Nat.clog 2 (Fintype.card F)) (U08CM.logUnits δ) ∧
    LegOdd.oddFail χ ψ A s D ν β (U08CM.samples (m + 1) δ) ≤
      δ + 14 * (U08CM.samples (m + 1) δ : ℝ) / Fintype.card F := by
  have hn2 : 2 ≤ m + 1 := by omega
  obtain ⟨hM0, hq1, hq2, hQ, hC, hT⟩ :=
    U08CM.theorem3 F w o hw ho hodd (m + 1) hn2 δ hδ hδ1 sign
  have hne : ¬ Even (m + 1) := by
    rw [Nat.even_iff] at hm ⊢
    omega
  have hM : 8 * (LegModel.numUnknowns m : ℝ) + 16 * Real.log (7 / δ) ≤
      (U08CM.samples (m + 1) δ : ℝ) := by
    have hd : U08CM.sectionDim (m + 1) = m := by
      unfold U08CM.sectionDim
      rw [ite_eq_right hne]
      omega
    have hs : U08CM.sections (m + 1) = 7 := by
      unfold U08CM.sections
      rw [ite_eq_right hne]
    rw [hd, hs, Nat.cast_ofNat] at hM0
    exact hM0
  have hfail := LegMain.theorem3_odd χ hχ hq ψ hψ h2 hm hm2 A hA hdet hD s ν β hg hq62
    δ hδ hδ1 (U08CM.samples (m + 1) δ) hM
  exact ⟨hM0, hq1, hq2, hQ, hC, hT, hfail⟩

/-- Explicit failure bound for both parities from `U08CM.sample_bounds`:
`samples n δ <= sampleCap n (logUnits δ) = 16 * (n^2 + logUnits δ + 6)` and `14 * 16 = 224`. -/
theorem joint_failure_explicit (F : Type*) [Fintype F] (n : ℕ) (hn : 2 ≤ n)
    (δ : ℝ) (hδ : 0 < δ) :
    δ + 2 * (U08CM.samples n δ : ℝ) / Fintype.card F ≤
      δ + 224 * ((n : ℝ) ^ 2 + (U08CM.logUnits δ : ℝ) + 6) / Fintype.card F ∧
    δ + 14 * (U08CM.samples n δ : ℝ) / Fintype.card F ≤
      δ + 224 * ((n : ℝ) ^ 2 + (U08CM.logUnits δ : ℝ) + 6) / Fintype.card F ∧
    δ + 2 * (U08CM.sections n : ℝ) * (U08CM.samples n δ : ℝ) / Fintype.card F ≤
      δ + 224 * ((n : ℝ) ^ 2 + (U08CM.logUnits δ : ℝ) + 6) / Fintype.card F := by
  have hcap : U08CM.samples n δ ≤ U08CM.sampleCap n (U08CM.logUnits δ) :=
    (U08CM.sample_bounds n hn δ hδ).2
  have hcapR : (U08CM.samples n δ : ℝ) ≤
      16 * ((n : ℝ) ^ 2 + (U08CM.logUnits δ : ℝ) + 6) := by
    have h : (U08CM.samples n δ : ℝ) ≤ (U08CM.sampleCap n (U08CM.logUnits δ) : ℝ) :=
      Nat.cast_le.mpr hcap
    unfold U08CM.sampleCap at h
    push_cast at h
    exact h
  have hsec : (U08CM.sections n : ℝ) ≤ 7 := by
    have : U08CM.sections n ≤ 7 := by unfold U08CM.sections; split <;> decide
    exact_mod_cast this
  have hM0 : (0 : ℝ) ≤ U08CM.samples n δ := Nat.cast_nonneg _
  have hq0 : (0 : ℝ) ≤ Fintype.card F := Nat.cast_nonneg _
  have h2le14 : 2 * (U08CM.samples n δ : ℝ) ≤ 14 * (U08CM.samples n δ : ℝ) := by linarith
  have h14 : 14 * (U08CM.samples n δ : ℝ) ≤
      224 * ((n : ℝ) ^ 2 + (U08CM.logUnits δ : ℝ) + 6) := by linarith
  have hs14 : 2 * (U08CM.sections n : ℝ) * (U08CM.samples n δ : ℝ) ≤
      14 * (U08CM.samples n δ : ℝ) := by nlinarith
  refine ⟨?_, ?_, ?_⟩
  · exact add_le_add le_rfl (div_le_div_of_nonneg_right (h2le14.trans h14) hq0)
  · exact add_le_add le_rfl (div_le_div_of_nonneg_right h14 hq0)
  · exact add_le_add le_rfl (div_le_div_of_nonneg_right (hs14.trans h14) hq0)

/-- Explicit failure bound `δ + 224 * (n^2 + logUnits δ + 6) / q` for even `n >= 2`. -/
theorem theorem3_joint_even_explicit {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (χ : MulChar F ℂ) (hχ : χ ≠ 1) (hq : χ.IsQuadratic)
    (ψ : AddChar F ℂ) (hψ : ψ.IsPrimitive)
    (hodd : Odd (Fintype.card F)) (h2 : (2 : F) ≠ 0) (hq62 : (62 : ℝ) ≤ Fintype.card F)
    {n : ℕ} (hn : Even n) (hn2 : 2 ≤ n)
    (A : Matrix (Fin n) (Fin n) F) (hA : A.IsSymm) (hdet : IsUnit A.det)
    {D : F} (hD : D ≠ 0) (s : Fin n → F)
    (δ : ℝ) (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (w o : ℕ → ℕ) {cA ck : ℕ} (hw : U08CM.FieldCost w cA ck) (ho : U08CM.OracleCost o cA ck)
    (sign : Bool) :
    LegModel.runsExp (LegModel.runProb ψ A s D) (U08CM.samples n δ)
      (fun l => if LegModel.Good A s D χ l then 0 else 1) ≤
      δ + 224 * ((n : ℝ) ^ 2 + (U08CM.logUnits δ : ℝ) + 6) / Fintype.card F :=
  (theorem3_joint_even χ hχ hq ψ hψ hodd h2 hq62 hn hn2 A hA hdet hD s
    δ hδ hδ1 w o hw ho sign).2.2.2.2.2.2.trans (joint_failure_explicit F n hn2 δ hδ).1

/-- Explicit failure bound `δ + 224 * ((m + 1)^2 + logUnits δ + 6) / q` for odd `n = m + 1`. -/
theorem theorem3_joint_odd_explicit {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (χ : MulChar F ℂ) (hχ : χ ≠ 1) (hq : χ.IsQuadratic)
    (ψ : AddChar F ℂ) (hψ : ψ.IsPrimitive)
    (hodd : Odd (Fintype.card F)) (h2 : (2 : F) ≠ 0) (hq62 : (62 : ℝ) ≤ Fintype.card F)
    {m : ℕ} (hm : Even m) (hm2 : 2 ≤ m)
    (A : Matrix (Fin (m + 1)) (Fin (m + 1)) F) (hA : A.IsSymm) (hdet : IsUnit A.det)
    {D : F} (hD : D ≠ 0) (s : Fin (m + 1) → F)
    (ν : Fin 3 → Fin (m + 1) → F) (β : F) (hg : LegOdd.Generic A s D ν β)
    (δ : ℝ) (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (w o : ℕ → ℕ) {cA ck : ℕ} (hw : U08CM.FieldCost w cA ck) (ho : U08CM.OracleCost o cA ck)
    (sign : Bool) :
    LegOdd.oddFail χ ψ A s D ν β (U08CM.samples (m + 1) δ) ≤
      δ + 224 * (((m + 1 : ℕ) : ℝ) ^ 2 + (U08CM.logUnits δ : ℝ) + 6) / Fintype.card F :=
  (theorem3_joint_odd χ hχ hq ψ hψ hodd h2 hq62 hm hm2 A hA hdet hD s ν β hg
    δ hδ hδ1 w o hw ho sign).2.2.2.2.2.2.trans
      (joint_failure_explicit F (m + 1) (by omega) δ hδ).2.1

/-! ### Exact sample counts at `δ = 1 / 2` and non-vacuity at `q = 8419` -/

/-- `8419` is prime. -/
theorem prime_8419 : Nat.Prime 8419 := by norm_num

/-- `U08CM.logUnits (1 / 2) = 1`. -/
theorem logUnits_half : U08CM.logUnits (1 / 2 : ℝ) = 1 := by
  unfold U08CM.logUnits
  rw [show (1 : ℝ) / (1 / 2) = 2 by norm_num]
  rw [Nat.ceil_eq_iff (by decide : (1 : ℕ) ≠ 0)]
  constructor
  · simpa using Real.log_pos (by norm_num : (1 : ℝ) < 2)
  · have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
    norm_num at h ⊢
    exact h

/-- `U08CM.samples 3 (1 / 2) = 152`. -/
theorem samples_three_half : U08CM.samples 3 (1 / 2 : ℝ) = 152 := by
  have h3 : ¬ Even 3 := by decide
  unfold U08CM.samples U08CM.sectionDim LegModel.numUnknowns
  rw [logUnits_half, ite_eq_right h3, ite_eq_right h3]

/-- `U08CM.samples 2 (1 / 2) = 56`. -/
theorem samples_two_half : U08CM.samples 2 (1 / 2 : ℝ) = 56 := by
  unfold U08CM.samples U08CM.sectionDim LegModel.numUnknowns
  rw [logUnits_half, ite_eq_left even_two, ite_eq_left even_two]

/-- Non-vacuity of `theorem3_joint_odd` and `theorem3_joint_even` over `ZMod 8419` with
`δ = 1 / 2`, `A = 1`, `D = 1`, `s = 0` and unit prices:
for `n = 3` (standard basis normals, `β = 2`), `samples 3 (1 / 2) = 152` and the failure
bound is `1 / 2 + 14 * 152 / 8419 < 0.76 < 1`;
for `n = 2`, `samples 2 (1 / 2) = 56` and the failure bound is
`1 / 2 + 112 / 8419 < 0.52 < 1`. -/
theorem theorem3_joint_content :
    have : Fact (Nat.Prime 8419) := ⟨prime_8419⟩
    ∃ (χ : MulChar (ZMod 8419) ℂ) (ψ : AddChar (ZMod 8419) ℂ),
      χ ≠ 1 ∧ χ.IsQuadratic ∧ ψ.IsPrimitive ∧
      Odd (Fintype.card (ZMod 8419)) ∧ (2 : ZMod 8419) ≠ 0 ∧
      (62 : ℝ) ≤ Fintype.card (ZMod 8419) ∧
      U08CM.FieldCost U08CM.unitPrice 1 0 ∧ U08CM.OracleCost U08CM.unitPrice 1 0 ∧
      U08CM.samples 3 (1 / 2 : ℝ) = 152 ∧
      LegOdd.Generic (1 : Matrix (Fin 3) (Fin 3) (ZMod 8419)) (0 : Fin 3 → ZMod 8419) 1
        (fun i => Pi.single i 1) 2 ∧
      (∀ sign : Bool,
        8 * (LegModel.numUnknowns (U08CM.sectionDim 3) : ℝ) +
          16 * Real.log ((U08CM.sections 3 : ℝ) / (1 / 2 : ℝ)) ≤
            (U08CM.samples 3 (1 / 2 : ℝ) : ℝ) ∧
        U08CM.quadricQueries 3 (1 / 2 : ℝ) sign ≤
          2 * U08CM.sections 3 * U08CM.samples 3 (1 / 2 : ℝ) + 1 ∧
        (U08CM.quadricQueries 3 (1 / 2 : ℝ) sign : ℝ) ≤
          700 * ((3 : ℝ) ^ 2 + Real.log (1 / (1 / 2 : ℝ))) ∧
        U08CM.quantumSlots 3 (1 / 2 : ℝ) ≤ U08CM.quantumPoly 3 (U08CM.logUnits (1 / 2 : ℝ)) ∧
        U08CM.classicalSlots (ZMod 8419) 3 (1 / 2 : ℝ) ≤
          U08CM.classicalPoly 3 (U08CM.logUnits (1 / 2 : ℝ)) ∧
        U08CM.quadricTime (ZMod 8419) U08CM.unitPrice U08CM.unitPrice 3 (1 / 2 : ℝ) sign ≤
          U08CM.timePoly 1 0 3 (Nat.clog 2 (Fintype.card (ZMod 8419)))
            (U08CM.logUnits (1 / 2 : ℝ))) ∧
      LegOdd.oddFail χ ψ (1 : Matrix (Fin 3) (Fin 3) (ZMod 8419)) (0 : Fin 3 → ZMod 8419) 1
        (fun i => Pi.single i 1) 2 (U08CM.samples 3 (1 / 2 : ℝ)) ≤
        1 / 2 + 14 * (152 : ℝ) / 8419 ∧
      (1 / 2 + 14 * (152 : ℝ) / 8419 : ℝ) < 0.76 ∧
      (1 / 2 + 14 * (152 : ℝ) / 8419 : ℝ) < 1 ∧
      U08CM.samples 2 (1 / 2 : ℝ) = 56 ∧
      (∀ sign : Bool,
        8 * (LegModel.numUnknowns (U08CM.sectionDim 2) : ℝ) +
          16 * Real.log ((U08CM.sections 2 : ℝ) / (1 / 2 : ℝ)) ≤
            (U08CM.samples 2 (1 / 2 : ℝ) : ℝ) ∧
        U08CM.quadricQueries 2 (1 / 2 : ℝ) sign ≤
          2 * U08CM.sections 2 * U08CM.samples 2 (1 / 2 : ℝ) + 1 ∧
        (U08CM.quadricQueries 2 (1 / 2 : ℝ) sign : ℝ) ≤
          700 * ((2 : ℝ) ^ 2 + Real.log (1 / (1 / 2 : ℝ))) ∧
        U08CM.quantumSlots 2 (1 / 2 : ℝ) ≤ U08CM.quantumPoly 2 (U08CM.logUnits (1 / 2 : ℝ)) ∧
        U08CM.classicalSlots (ZMod 8419) 2 (1 / 2 : ℝ) ≤
          U08CM.classicalPoly 2 (U08CM.logUnits (1 / 2 : ℝ)) ∧
        U08CM.quadricTime (ZMod 8419) U08CM.unitPrice U08CM.unitPrice 2 (1 / 2 : ℝ) sign ≤
          U08CM.timePoly 1 0 2 (Nat.clog 2 (Fintype.card (ZMod 8419)))
            (U08CM.logUnits (1 / 2 : ℝ))) ∧
      LegModel.runsExp
        (LegModel.runProb ψ (1 : Matrix (Fin 2) (Fin 2) (ZMod 8419))
          (0 : Fin 2 → ZMod 8419) 1)
        (U08CM.samples 2 (1 / 2 : ℝ))
        (fun l => if LegModel.Good (1 : Matrix (Fin 2) (Fin 2) (ZMod 8419))
          (0 : Fin 2 → ZMod 8419) 1 χ l then 0 else 1) ≤
        1 / 2 + 112 / 8419 ∧
      (1 / 2 + 112 / 8419 : ℝ) < 0.52 ∧
      (1 / 2 + 112 / 8419 : ℝ) < 1 := by
  have n2a : (2 : ZMod 8419) ≠ 1 := by decide
  have n2b : (2 : ZMod 8419) ≠ -1 := by decide
  have n3a : (2 + 1 : ZMod 8419) ≠ 1 := by decide
  have n3b : (2 + 1 : ZMod 8419) ≠ -1 := by decide
  have hp : Fact (Nat.Prime 8419) := ⟨prime_8419⟩
  have hring : ringChar (ZMod 8419) ≠ 2 := by rw [ZMod.ringChar_zmod_n]; norm_num
  obtain ⟨hχ, hq, -⟩ := LegendreRecon.gauss_hypotheses hring
  have hψ : (ZMod.stdAddChar (N := 8419) : AddChar (ZMod 8419) ℂ).IsPrimitive :=
    ZMod.isPrimitive_stdAddChar 8419
  have hodd : Odd (Fintype.card (ZMod 8419)) := by rw [ZMod.card]; exact ⟨4209, rfl⟩
  have h2 : (2 : ZMod 8419) ≠ 0 := fun h => by
    have := (ZMod.natCast_eq_zero_iff 2 8419).1 (by exact_mod_cast h); omega
  have hcard : (62 : ℝ) ≤ Fintype.card (ZMod 8419) := by rw [ZMod.card]; norm_num
  have hw : U08CM.FieldCost U08CM.unitPrice 1 0 := by intro L; simp [U08CM.unitPrice]
  have ho : U08CM.OracleCost U08CM.unitPrice 1 0 := by intro L; simp [U08CM.unitPrice]
  have hQ : ∀ i : Fin 3,
      LegE.Qstar (1 : Matrix (Fin 3) (Fin 3) (ZMod 8419)) (Pi.single i 1) ≠ 0 := by
    intro i; fin_cases i <;> simp [LegE.Qstar]
  have hDH : ∀ b : ZMod 8419, b ≠ 1 ∧ b ≠ -1 → ∀ i : Fin 3,
      LegE.DH (1 : Matrix (Fin 3) (Fin 3) (ZMod 8419)) 0 1 (Pi.single i 1) b ≠ 0 := by
    intro b hb i
    have hQ1 : LegE.Qstar (1 : Matrix (Fin 3) (Fin 3) (ZMod 8419)) (Pi.single i 1) = 1 := by
      fin_cases i <;> simp [LegE.Qstar]
    simp only [LegE.DH, hQ1, dotProduct_zero, add_zero, div_one]
    intro h
    have : (b - 1) * (b + 1) = 0 := by linear_combination -h
    rcases mul_eq_zero.1 this with h | h
    · exact hb.1 (sub_eq_zero.1 h)
    · exact hb.2 (eq_neg_of_add_eq_zero_left h)
  have hg : LegOdd.Generic (1 : Matrix (Fin 3) (Fin 3) (ZMod 8419)) (0 : Fin 3 → ZMod 8419) 1
      (fun i => Pi.single i 1) 2 :=
    { ind := by
        have := (Pi.basisFun (ZMod 8419) (Fin 3)).linearIndependent
        convert this using 1
        ext i j; simp [Pi.basisFun_apply]
      Q := hQ
      D00 := hDH 2 ⟨n2a, n2b⟩ 0
      D01 := hDH (2 + 1) ⟨n3a, n3b⟩ 0
      D10 := hDH 2 ⟨n2a, n2b⟩ 1
      D11 := hDH (2 + 1) ⟨n3a, n3b⟩ 1 }
  have h3 := fun sign => theorem3_joint_odd _ hχ hq (ZMod.stdAddChar (N := 8419)) hψ
    hodd h2 hcard even_two le_rfl (1 : Matrix (Fin 3) (Fin 3) (ZMod 8419))
    Matrix.isSymm_one (by simp) one_ne_zero 0 (fun i => Pi.single i 1) 2 hg
    (1 / 2) (by norm_num) (by norm_num) U08CM.unitPrice U08CM.unitPrice hw ho sign
  have h2j := fun sign => theorem3_joint_even _ hχ hq (ZMod.stdAddChar (N := 8419)) hψ
    hodd h2 hcard even_two le_rfl (1 : Matrix (Fin 2) (Fin 2) (ZMod 8419))
    Matrix.isSymm_one (by simp) one_ne_zero 0
    (1 / 2) (by norm_num) (by norm_num) U08CM.unitPrice U08CM.unitPrice hw ho sign
  refine ⟨_, ZMod.stdAddChar (N := 8419), hχ, hq, hψ, hodd, h2, hcard, hw, ho,
    samples_three_half, hg, ?_, ?_, by norm_num, by norm_num,
    samples_two_half, ?_, ?_, by norm_num, by norm_num⟩
  · intro sign
    obtain ⟨hM, hq1, hq2, hQs, hCs, hT, -⟩ := h3 sign
    exact ⟨hM, hq1, hq2.trans_eq (by push_cast; norm_num), hQs, hCs, hT⟩
  · refine (h3 true).2.2.2.2.2.2.trans_eq ?_
    rw [samples_three_half, ZMod.card]
    norm_num
  · intro sign
    obtain ⟨hM, hq1, hq2, hQs, hCs, hT, -⟩ := h2j sign
    exact ⟨hM, hq1, hq2.trans_eq (by push_cast; norm_num), hQs, hCs, hT⟩
  · refine (h2j true).2.2.2.2.2.2.trans_eq ?_
    rw [samples_two_half, ZMod.card]
    norm_num

/-! ### Trivial bound at `q = 67` and field-order threshold for `n = 3`, `δ = 1 / 2` -/

/-- At `q = 67` (`62 <= 67`), `n = 3` and `δ = 1 / 2`, all hypotheses of `theorem3_joint_odd`
hold with `M = U08CM.samples 3 (1 / 2) = 152`, yet the failure bound `1 / 2 + 14 * 152 / 67`
is strictly greater than `1` and gives no nontrivial information. For failure without runs,
see `LegMain.theorem3_even_fails_without_runs`. -/
theorem joint_failure_trivial_67 :
    have : Fact (Nat.Prime 67) := ⟨by norm_num⟩
    ∃ (χ : MulChar (ZMod 67) ℂ) (ψ : AddChar (ZMod 67) ℂ),
      χ ≠ 1 ∧ χ.IsQuadratic ∧ ψ.IsPrimitive ∧
      Odd (Fintype.card (ZMod 67)) ∧ (2 : ZMod 67) ≠ 0 ∧
      (62 : ℝ) ≤ Fintype.card (ZMod 67) ∧
      U08CM.FieldCost U08CM.unitPrice 1 0 ∧ U08CM.OracleCost U08CM.unitPrice 1 0 ∧
      LegOdd.Generic (1 : Matrix (Fin 3) (Fin 3) (ZMod 67)) (0 : Fin 3 → ZMod 67) 1
        (fun i => Pi.single i 1) 2 ∧
      U08CM.samples 3 (1 / 2 : ℝ) = 152 ∧
      LegOdd.oddFail χ ψ (1 : Matrix (Fin 3) (Fin 3) (ZMod 67)) (0 : Fin 3 → ZMod 67) 1
        (fun i => Pi.single i 1) 2 (U08CM.samples 3 (1 / 2 : ℝ)) ≤
        1 / 2 + 14 * (U08CM.samples 3 (1 / 2 : ℝ) : ℝ) / Fintype.card (ZMod 67) ∧
      (1 : ℝ) < 1 / 2 + 14 * (U08CM.samples 3 (1 / 2 : ℝ) : ℝ) / Fintype.card (ZMod 67) ∧
      (1 : ℝ) < 1 / 2 + 14 * (152 : ℝ) / 67 := by
  have n2a : (2 : ZMod 67) ≠ 1 := by decide
  have n2b : (2 : ZMod 67) ≠ -1 := by decide
  have n3a : (2 + 1 : ZMod 67) ≠ 1 := by decide
  have n3b : (2 + 1 : ZMod 67) ≠ -1 := by decide
  have hp : Fact (Nat.Prime 67) := ⟨by norm_num⟩
  have hring : ringChar (ZMod 67) ≠ 2 := by rw [ZMod.ringChar_zmod_n]; norm_num
  obtain ⟨hχ, hq, -⟩ := LegendreRecon.gauss_hypotheses hring
  have hψ : (ZMod.stdAddChar (N := 67) : AddChar (ZMod 67) ℂ).IsPrimitive :=
    ZMod.isPrimitive_stdAddChar 67
  have hodd : Odd (Fintype.card (ZMod 67)) := by rw [ZMod.card]; exact ⟨33, rfl⟩
  have h2 : (2 : ZMod 67) ≠ 0 := fun h => by
    have := (ZMod.natCast_eq_zero_iff 2 67).1 (by exact_mod_cast h); omega
  have hcard : (62 : ℝ) ≤ Fintype.card (ZMod 67) := by rw [ZMod.card]; norm_num
  have hw : U08CM.FieldCost U08CM.unitPrice 1 0 := by intro L; simp [U08CM.unitPrice]
  have ho : U08CM.OracleCost U08CM.unitPrice 1 0 := by intro L; simp [U08CM.unitPrice]
  have hQ : ∀ i : Fin 3,
      LegE.Qstar (1 : Matrix (Fin 3) (Fin 3) (ZMod 67)) (Pi.single i 1) ≠ 0 := by
    intro i; fin_cases i <;> simp [LegE.Qstar]
  have hDH : ∀ b : ZMod 67, b ≠ 1 ∧ b ≠ -1 → ∀ i : Fin 3,
      LegE.DH (1 : Matrix (Fin 3) (Fin 3) (ZMod 67)) 0 1 (Pi.single i 1) b ≠ 0 := by
    intro b hb i
    have hQ1 : LegE.Qstar (1 : Matrix (Fin 3) (Fin 3) (ZMod 67)) (Pi.single i 1) = 1 := by
      fin_cases i <;> simp [LegE.Qstar]
    simp only [LegE.DH, hQ1, dotProduct_zero, add_zero, div_one]
    intro h
    have : (b - 1) * (b + 1) = 0 := by linear_combination -h
    rcases mul_eq_zero.1 this with h | h
    · exact hb.1 (sub_eq_zero.1 h)
    · exact hb.2 (eq_neg_of_add_eq_zero_left h)
  have hg : LegOdd.Generic (1 : Matrix (Fin 3) (Fin 3) (ZMod 67)) (0 : Fin 3 → ZMod 67) 1
      (fun i => Pi.single i 1) 2 :=
    { ind := by
        have := (Pi.basisFun (ZMod 67) (Fin 3)).linearIndependent
        convert this using 1
        ext i j; simp [Pi.basisFun_apply]
      Q := hQ
      D00 := hDH 2 ⟨n2a, n2b⟩ 0
      D01 := hDH (2 + 1) ⟨n3a, n3b⟩ 0
      D10 := hDH 2 ⟨n2a, n2b⟩ 1
      D11 := hDH (2 + 1) ⟨n3a, n3b⟩ 1 }
  have hfail := (theorem3_joint_odd _ hχ hq (ZMod.stdAddChar (N := 67)) hψ
    hodd h2 hcard even_two le_rfl (1 : Matrix (Fin 3) (Fin 3) (ZMod 67))
    Matrix.isSymm_one (by simp) one_ne_zero 0 (fun i => Pi.single i 1) 2 hg
    (1 / 2) (by norm_num) (by norm_num) U08CM.unitPrice U08CM.unitPrice hw ho true).2.2.2.2.2.2
  refine ⟨_, ZMod.stdAddChar (N := 67), hχ, hq, hψ, hodd, h2, hcard, hw, ho, hg,
    samples_three_half, hfail, ?_, by norm_num⟩
  rw [samples_three_half, ZMod.card]
  norm_num

/-- Threshold for a nontrivial failure bound at `n = 3` and `δ = 1 / 2`: for positive real `q`,
`1 / 2 + 14 * samples 3 (1 / 2) / q < 1` if and only if `q > 4256`. The prime `q = 8419`
lies above this threshold. -/
theorem joint_failure_threshold (q : ℝ) (hq : 0 < q) :
    (1 / 2 : ℝ) + 14 * (U08CM.samples 3 (1 / 2 : ℝ) : ℝ) / q < 1 ↔ (4256 : ℝ) < q := by
  rw [samples_three_half, show (14 : ℝ) * ((152 : ℕ) : ℝ) = 2128 by norm_num]
  constructor
  · intro h
    have h1 : (2128 : ℝ) / q < 1 / 2 := by linarith
    rw [div_lt_iff₀ hq] at h1
    linarith
  · intro h
    have h1 : (2128 : ℝ) / q < 1 / 2 := by
      rw [div_lt_iff₀ hq]
      linarith
    linarith

end

end U08Q
