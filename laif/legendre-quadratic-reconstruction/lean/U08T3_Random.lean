import U08T3_Recovery

/-!
# Adaptive sections and random normals

The bad event includes every nongeneric draw. For a generic draw the
second phase uses the estimated centre. An incorrect centre is already
a failure, independently of the subsequent measurements.
-/

open Matrix Finset LegModel LegOdd
open scoped Classical
noncomputable section
namespace U08T3

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]
  (χ : MulChar F ℂ) (ψ : AddChar F ℂ) {m : ℕ}
  (A : Matrix (Fin (m + 1)) (Fin (m + 1)) F) (s : Fin (m + 1) → F)
  (D : F) (ν : Fin 3 → Fin (m + 1) → F) (β : F)

/-- Probability of the union of a wrong centre, a wrong normalized
matrix and a wrong character, including failure of output equivalence. -/
def twoPhase (M : ℕ) : ℝ :=
  runsExp (mu1C χ ψ A s D ν β) M fun L =>
    if sEst ν β L = s then
      runsExp (mu2C χ ψ A s D ν (sEst ν β L)) M fun R =>
        miss (Recovered χ A s D (sEst ν β L) (cEst ν R))
    else 1

theorem seven_sections (hχ : χ ≠ 1) (hq : χ.IsQuadratic) (hψ : ψ.IsPrimitive)
    (h2 : (2 : F) ≠ 0) (hm : Even m) (hm2 : 2 ≤ m)
    (hA : A.IsSymm) (hdet : IsUnit A.det) (hD : D ≠ 0) (hg : Generic A s D ν β)
    (δ : ℝ) (hδ : 0 < δ) (hδ1 : δ ≤ 1) (M : ℕ)
    (hM : 8 * (numUnknowns m : ℝ) + 16 * Real.log (7 / δ) ≤ M) :
    twoPhase χ ψ A s D ν β M ≤ δ + 14 * M / Fintype.card F := by
  let e : ℝ := δ / 7 + 2 * M / Fintype.card F
  have he : 0 ≤ e := by unfold e; positivity
  have hb := section_batch χ ψ A s D ν β hχ hq hψ h2 hm hm2 hA hdet hg δ hδ hδ1 M hM
  have hc := centre_batch χ ψ A s D ν β hA hdet hg hb
  have hgmat := matrix_batch χ ψ A s D ν β hA hdet hD hg hb
  have hr := hgmat.imp (R := fun R => Recovered χ A s D s (cEst ν R)) (by
    intro R hR
    rw [hR]
    exact recovered_true χ A s D hq hdet hD)
  unfold twoPhase
  refine le_trans (runsExp_mono hc.nn M
    (g' := fun L => miss (sEst ν β L = s) + (e + e + e)) ?_) ?_
  · intro L _
    by_cases hs : sEst ν β L = s
    · rw [if_pos hs, show miss (sEst ν β L = s) = 0 by simp [miss, hs], zero_add, hs]
      exact hr.bound
    · rw [if_neg hs, miss, if_neg hs]
      exact le_add_of_nonneg_right (by positivity)
  · rw [runsExp_add, runsExp_const hc.total M]
    refine le_trans (add_le_add hc.bound (le_refl (e + e + e))) ?_
    unfold e
    exact le_of_eq (by ring)

abbrev Choices (m : ℕ) (F : Type*) := LegGen.Samp (Fin (m + 1) → F) F

def normals (ω : Choices m F) : Fin 3 → Fin (m + 1) → F :=
  ![ω.1, ω.2.1, ω.2.2.1]

/-- Three independent uniform normals and one independent uniform offset.
The failure event includes dependent normals, isotropic normals and
vanishing constant parameters on the four initial sections. -/
def randomFailure (M : ℕ) : ℝ :=
  (∑ ω : Choices m F, if Generic A s D (normals ω) ω.2.2.2 then
    twoPhase χ ψ A s D (normals ω) ω.2.2.2 M else 1) / Fintype.card (Choices m F)

/-- The three isotropy tests cost at most 6/q, linear dependence at most
3/q and the four constant parameters at most 8/q in probability. -/
theorem random_sections (hχ : χ ≠ 1) (hq : χ.IsQuadratic) (hψ : ψ.IsPrimitive)
    (h2 : (2 : F) ≠ 0) (hm : Even m) (hm2 : 2 ≤ m)
    (hA : A.IsSymm) (hdet : IsUnit A.det) (hD : D ≠ 0)
    (δ : ℝ) (hδ : 0 < δ) (hδ1 : δ ≤ 1) (M : ℕ)
    (hM : 8 * (numUnknowns m : ℝ) + 16 * Real.log (7 / δ) ≤ M) :
    randomFailure χ ψ A s D M ≤ δ + (14 * M + 17) / Fintype.card F := by
  let G : Choices m F → Prop := fun ω => Generic A s D (normals ω) ω.2.2.2
  let fail : Choices m F → ℝ := fun ω => twoPhase χ ψ A s D (normals ω) ω.2.2.2 M
  let e : ℝ := δ + 14 * M / Fintype.card F
  have he : 0 ≤ e := by unfold e; positivity
  have hN : (0 : ℝ) < Fintype.card (Choices m F) := by exact_mod_cast Fintype.card_pos
  have hbad : LegGen.pr (fun ω => ¬ G ω) ≤ 17 / Fintype.card F :=
    LegGen.pr_not_generic h2 hm2 A hA hdet hD s
  have hb : ∀ ω, (if G ω then fail ω else 1) ≤ e + (if ¬ G ω then (1 : ℝ) else 0) := by
    intro ω
    by_cases hg : G ω
    · rw [if_pos hg, if_neg (not_not.mpr hg), add_zero]
      exact seven_sections χ ψ A s D (normals ω) ω.2.2.2 hχ hq hψ h2 hm hm2
        hA hdet hD hg δ hδ hδ1 M hM
    · rw [if_neg hg, if_pos hg]
      exact le_add_of_nonneg_left he
  calc
    randomFailure χ ψ A s D M ≤
        (∑ ω : Choices m F, (e + (if ¬ G ω then (1 : ℝ) else 0))) /
          Fintype.card (Choices m F) := by
      unfold randomFailure
      exact div_le_div_of_nonneg_right (sum_le_sum fun ω _ => hb ω) hN.le
    _ = e + LegGen.pr (fun ω => ¬ G ω) := by
      rw [sum_add_distrib, sum_const, card_univ, nsmul_eq_mul, add_div,
        mul_comm _ e, mul_div_cancel_right₀ _ hN.ne']
      unfold LegGen.pr
      apply congrArg (fun x : ℝ => e + x / Fintype.card (Choices m F))
      refine sum_congr rfl fun ω _ => ?_
      by_cases hg : G ω <;> simp [hg]
    _ ≤ e + 17 / Fintype.card F := add_le_add le_rfl hbad
    _ = _ := by unfold e; ring

end U08T3
