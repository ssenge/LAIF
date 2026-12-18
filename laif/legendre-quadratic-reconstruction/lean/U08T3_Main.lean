import U08T3_Cost
import U08T3_Random

/-!
# Theorem 3 for quadrics over finite fields of odd order

Lean: cost model with named primitive costs.

The primitives are one character oracle call, a one-coordinate Fourier
transform, field arithmetic, a linear solve and a rank or kernel computation.
The shift, the normalized matrix and the character of the constant parameter
determine the quadric up to a nonzero square. The same number of samples
per system occurs in the query, time and failure bounds.
-/

open Matrix LegModel
open U08CM (sections sectionDim samples quadricQueries sample_bounds query_bounds logUnits)
noncomputable section
namespace U08T3

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

/-- Failure of reconstruction from the even circuit, or from the four
initial sections and three sections at the estimated centre. -/
def failure (χ : MulChar F ℂ) (ψ : AddChar F ℂ) {n : ℕ}
    (A : Matrix (Fin n) (Fin n) F) (s : Fin n → F) (D : F) (M : ℕ) : ℝ :=
  match n, A, s with
  | 0, _, _ => 1
  | m + 1, A, s =>
    if Even (m + 1) then
      runsExp (circDist χ ψ A s D) M (fun L => miss (EvenHit χ A s D L))
    else randomFailure χ ψ A s D M

/-- The quadratic character with complex values and a primitive additive character. -/
def reconstructionFailure {n : ℕ} (A : Matrix (Fin n) (Fin n) F) (s : Fin n → F)
    (D : F) (δ : ℝ) : ℝ :=
  failure ((quadraticChar F).ringHomComp (Int.castRingHom ℂ))
    (AddChar.FiniteField.primitiveChar_to_Complex F) A s D (samples n δ)

/-- The even numerator is 2M. The odd numerator is 14M + 17, including
the entire exceptional set of normals and offsets. -/
theorem failure_le (χ : MulChar F ℂ) (ψ : AddChar F ℂ) (hχ : χ ≠ 1)
    (hq : χ.IsQuadratic) (hψ : ψ.IsPrimitive) (h2 : (2 : F) ≠ 0)
    {n : ℕ} (hn : 2 ≤ n) (A : Matrix (Fin n) (Fin n) F) (hA : A.IsSymm)
    (hdet : IsUnit A.det) (s : Fin n → F) (D : F) (hD : D ≠ 0)
    (δ : ℝ) (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    failure χ ψ A s D (samples n δ) ≤ δ + loss n δ / Fintype.card F := by
  have hM := (sample_bounds n hn δ hδ).1
  cases n with
  | zero => omega
  | succ m =>
    by_cases he : Even (m + 1)
    · simp only [failure, loss, if_pos he]
      have hd : sectionDim (m + 1) = m + 1 := by rw [sectionDim, if_pos he]
      have hs : sections (m + 1) = 1 := by rw [sections, if_pos he]
      rw [hd, hs, Nat.cast_one] at hM
      have hb := circuit_batch χ ψ A s D hχ hq hψ h2 he hn hA hdet hD
        δ hδ hδ1 (samples (m + 1) δ) hM
      exact (hb.imp (evenHit_of_good χ A s D hq hdet hD)).bound
    · have hm : Even m := by rw [Nat.even_iff] at he ⊢; omega
      have hm2 : 2 ≤ m := by rw [Nat.even_iff] at hm; omega
      simp only [failure, loss, if_neg he]
      have hd : sectionDim (m + 1) = m := by rw [sectionDim, if_neg he] <;> omega
      have hs : sections (m + 1) = 7 := by rw [sections, if_neg he] <;> decide
      rw [hd, hs, Nat.cast_ofNat] at hM
      exact random_sections χ ψ A s D hχ hq hψ h2 hm hm2 hA hdet hD
        δ hδ hδ1 (samples (m + 1) δ) hM

/-- Theorem 3. For every odd field order and dimension at least two,
the number of queries is at most 700 times n² + log(1/δ). Time is
polynomial in n, the bit length and the logarithmic precision for fixed
prices. Failure of recovery of s, A/D and χ(D) has probability at most
δ + 700 (n² + log(1/δ))/q. -/
theorem theorem3 (c : Prices) (sign : Bool) (hodd : Odd (Fintype.card F))
    {n : ℕ} (hn : 2 ≤ n) (A : Matrix (Fin n) (Fin n) F) (hA : A.IsSymm)
    (hdet : IsUnit A.det) (s : Fin n → F) (D : F) (hD : D ≠ 0)
    (δ : ℝ) (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    (quadricQueries n δ sign : ℝ) ≤ 700 * ((n : ℝ) ^ 2 + Real.log (1 / δ)) ∧
    totalTime F c n δ sign ≤ timeBound c n (Nat.clog 2 (Fintype.card F)) (logUnits δ) ∧
    reconstructionFailure A s D δ ≤ δ + loss n δ / Fintype.card F ∧
    reconstructionFailure A s D δ ≤
      δ + 700 * ((n : ℝ) ^ 2 + Real.log (1 / δ)) / Fintype.card F := by
  have hchar : ringChar F ≠ 2 := by
    intro h
    have := FiniteField.even_card_of_char_two h
    rw [Nat.odd_iff] at hodd
    omega
  obtain ⟨hχ,hq,_⟩ := LegendreRecon.gauss_hypotheses hchar
  have hf : reconstructionFailure A s D δ ≤ δ + loss n δ / Fintype.card F :=
    failure_le _ _ hχ hq (AddChar.FiniteField.primitiveChar_to_Complex_isPrimitive F)
      (Ring.two_ne_zero hchar) hn A hA hdet s D hD δ hδ hδ1
  exact ⟨(query_bounds n hn δ hδ hδ1 sign).2.2, time_le F c n hn δ hδ hδ1 sign,
    hf, hf.trans (add_le_add le_rfl
      (div_le_div_of_nonneg_right (loss_le n hn δ hδ hδ1) (by positivity)))⟩

/-- A symmetric solve cannot return the prescribed pair for an invertible
nonsymmetric matrix with zero shift and unit constant parameter. -/
theorem nonsymmetric_failure (A : Matrix (Fin 2) (Fin 2) F) (ha : ¬ A.IsSymm)
    (hd : IsUnit A.det) (δ : ℝ) : reconstructionFailure A 0 1 δ = 1 := by
  have hno : ∀ L : List (Outcome 2 F), recover L ≠ some (uTrue A 0 1) := by
    intro L h
    have hs : (uTrue A 0 1).2.IsSymm := by
      unfold recover at h
      split at h
      · rename_i hex
        rw [← Option.some.inj h]
        exact hex.choose_spec.1.1
      · contradiction
    have hneg : (-A⁻¹).IsSymm := by
      have hz : Matrix.vecMulVec (0 : Fin 2 → F) (0 : Fin 2 → F) = 0 := by
        ext i j
        simp [Matrix.vecMulVec_apply]
      change (Matrix.vecMulVec (0 : Fin 2 → F) 0 - (1 : F) • A⁻¹).IsSymm at hs
      rwa [hz, one_smul, zero_sub] at hs
    have hi := hneg.neg
    rw [neg_neg] at hi
    have hh := hi.inv
    rw [Matrix.nonsing_inv_nonsing_inv _ hd] at hh
    exact ha hh
  have hx : ∀ (χ : MulChar F ℂ) (L : List (Outcome 2 F)), miss (EvenHit χ A 0 1 L) = 1 := by
    intro χ L
    unfold miss
    apply if_neg
    intro h
    exact hno L h.1.1
  unfold reconstructionFailure
  simp only [failure, if_pos even_two, hx]
  exact runsExp_one (LegCirc3.measDist_sum
    ((quadraticChar F).ringHomComp (Int.castRingHom ℂ)) _ A 0 1
    (AddChar.FiniteField.primitiveChar_to_Complex_isPrimitive F)) _

def unitCosts : Prices := ⟨1, 1, 1, 1, 1, 0⟩

/-- In dimension two over the field of order 8419 the bound is strictly
below one. Replacing the identity by an invertible upper triangular
nonsymmetric matrix violates the same probability bound. -/
theorem theorem3_content :
    have : Fact (Nat.Prime 8419) := ⟨by norm_num⟩
    let A : Matrix (Fin 2) (Fin 2) (ZMod 8419) := 1
    let B : Matrix (Fin 2) (Fin 2) (ZMod 8419) := !![1, 1; 0, 1]
    let δ : ℝ := 1 / 2
    let u : ℝ := 700 * ((2 : ℝ) ^ 2 + Real.log (1 / δ))
    let q := Fintype.card (ZMod 8419)
    Odd q ∧ (2 : ℕ) ≤ 2 ∧ A.IsSymm ∧ IsUnit A.det ∧ (1 : ZMod 8419) ≠ 0 ∧
    0 < δ ∧ δ ≤ 1 ∧ (quadricQueries 2 δ true : ℝ) ≤ u ∧
    totalTime (ZMod 8419) unitCosts 2 δ true ≤ timeBound unitCosts 2 (Nat.clog 2 q) (logUnits δ) ∧
    reconstructionFailure A 0 1 δ ≤ δ + u / q ∧ δ + u / q < 1 ∧
    ¬ B.IsSymm ∧ IsUnit B.det ∧ ¬ reconstructionFailure B 0 1 δ ≤ δ + u / q := by
  have : Fact (Nat.Prime 8419) := ⟨by norm_num⟩
  let A : Matrix (Fin 2) (Fin 2) (ZMod 8419) := 1
  let B : Matrix (Fin 2) (Fin 2) (ZMod 8419) := !![1, 1; 0, 1]
  have ho : Odd (Fintype.card (ZMod 8419)) := by rw [ZMod.card]; exact ⟨4209, rfl⟩
  have hA : A.IsSymm := Matrix.isSymm_one
  have hd : IsUnit A.det := by simp [A]
  have hb : ¬ B.IsSymm := fun h => (zero_ne_one : (0 : ZMod 8419) ≠ 1) (h.apply 0 1)
  have hu : IsUnit B.det := by simp [B, Matrix.det_fin_two_of]
  obtain ⟨hq,ht,_,hf⟩ := theorem3 unitCosts true ho le_rfl A hA hd 0 1 one_ne_zero
    (1 / 2) (by norm_num) (by norm_num)
  have hlt : (1 / 2 : ℝ) + 700 * ((2 : ℝ) ^ 2 + Real.log (1 / (1 / 2))) /
      Fintype.card (ZMod 8419) < 1 := by
    have hl := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 1 / (1 / 2))
    rw [ZMod.card]
    norm_num at hl ⊢
    linarith
  refine ⟨ho, le_rfl, hA, hd, one_ne_zero, by norm_num, by norm_num, ?_, ht, ?_, hlt,
    hb, hu, ?_⟩
  · simpa only [Nat.cast_ofNat] using hq
  · simpa only [Nat.cast_ofNat] using hf
  · exact not_le.mpr (hlt.trans_eq (nonsymmetric_failure B hb hu (1 / 2)).symm)

end U08T3
