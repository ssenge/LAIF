import Mathlib
import LegMain
import LegCirc4
import U08T3_Even

set_option linter.unusedSectionVars false
set_option linter.style.longLine false

/-!
# Theorem 3 for odd `n`: the two-phase algorithm run on the hyperplane circuits

Every hyperplane run is one run of the even circuit of dimension `m = n - 1` on the restricted quadric,
through the embedding `y ↦ x₀ + P y`. Its outcome distribution is `hpC`, the measurement distribution of the
final register state. It agrees with the model distribution whenever the restricted quadric is nondegenerate
(`Q*(ν) ≠ 0` and `D_H ≠ 0`) and is a probability distribution in all cases. The two-phase failure probability
computed with these circuit distributions satisfies the same bound `δ + 14 M / q`.
-/

open Finset Matrix

noncomputable section

namespace U08T3

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

open LegCirc (nrm)
open LegCirc3 LegModel LegOdd LegCirc4

section Odd

variable (χ : MulChar F ℂ) (ψ : AddChar F ℂ) {m : ℕ} (A : Matrix (Fin (m + 1)) (Fin (m + 1)) F)
  (s : Fin (m + 1) → F) (D : F) (ν : Fin 3 → Fin (m + 1) → F)

/-- Output distribution of one run of the circuit on the hyperplane `ν i · x = b`. -/
def hpC (i : Fin 3) (b : F) : Outcome m F → ℝ :=
  measDist (state4 χ ψ (rA A (ν i)) (rS A s (ν i) b) (rD A s D (ν i) b))

/-- One round of phase 1, run on the circuits. -/
def mu1C (β : F) : O1 m F → ℝ :=
  pairPmf (pairPmf (hpC χ ψ A s D ν 0 β) (hpC χ ψ A s D ν 0 (β + 1)))
    (pairPmf (hpC χ ψ A s D ν 1 β) (hpC χ ψ A s D ν 1 (β + 1)))

/-- One round of phase 2, run on the circuits through the estimated `-s'`. -/
def mu2C (s' : Fin (m + 1) → F) : O2 m F → ℝ :=
  pairPmf (pairPmf (hpC χ ψ A s D ν 0 (-(ν 0 ⬝ᵥ s'))) (hpC χ ψ A s D ν 1 (-(ν 1 ⬝ᵥ s'))))
    (hpC χ ψ A s D ν 2 (-(ν 2 ⬝ᵥ s')))

open scoped Classical in
/-- Failure probability of the odd-`n` algorithm with the hyperplane runs taken from the circuits. -/
def oddFailC (β : F) (M : ℕ) : ℝ :=
  runsExp (mu1C χ ψ A s D ν β) M fun L =>
    runsExp (mu2C χ ψ A s D ν (sEst ν β L)) M fun R =>
      if OutOK χ A s D (sEst ν β L) (cEst ν R) then 0 else 1

theorem hpC_sum (hψ : ψ.IsPrimitive) (i : Fin 3) (b : F) : ∑ o, hpC χ ψ A s D ν i b o = 1 :=
  measDist_sum χ ψ _ _ _ hψ

theorem hpC_nonneg (i : Fin 3) (b : F) (o : Outcome m F) : 0 ≤ hpC χ ψ A s D ν i b o :=
  Finset.sum_nonneg fun _ _ => Complex.normSq_nonneg _

/-- On a nondegenerate hyperplane the circuit distribution is the model distribution. -/
theorem hpC_eq (hχ : χ ≠ 1) (hq : χ.IsQuadratic) (hψ : ψ.IsPrimitive) (h2 : (2 : F) ≠ 0) (hm : Even m)
    (hA : A.IsSymm) (hdet : IsUnit A.det) {i : Fin 3} {b : F} (h0 : ν i ≠ 0)
    (hQ : LegE.Qstar A (ν i) ≠ 0) (hDH : LegE.DH A s D (ν i) b ≠ 0) :
    hpC χ ψ A s D ν i b = hpP ψ A s D ν i b :=
  funext fun o => hyperplane_runProb χ ψ A s D (ν i) b hχ hq hψ h2 hm hA hdet h0 hQ hDH o

/-- **Theorem 3, `n = m + 1` odd, for the circuits.** For generic normals and offset, `q ≥ 62` and
`M ≥ 8 d + 16 ln(7/δ)` rounds per phase, the two-phase algorithm, whose seven hyperplane runs per round are
runs of the even circuit on the restricted quadric, fails with probability at most `δ + 14 M / q`. -/
theorem odd_failure_circuit (hχ : χ ≠ 1) (hq : χ.IsQuadratic) (hψ : ψ.IsPrimitive) (h2 : (2 : F) ≠ 0)
    (hm : Even m) (hm2 : 2 ≤ m) (hA : A.IsSymm) (hdet : IsUnit A.det) {D : F} (hD : D ≠ 0) (β : F)
    (hg : Generic A s D ν β) (hq62 : (62 : ℝ) ≤ Fintype.card F) (δ : ℝ) (hδ : 0 < δ) (hδ1 : δ ≤ 1) (M : ℕ)
    (hM : 8 * (numUnknowns m : ℝ) + 16 * Real.log (7 / δ) ≤ M) :
    oddFailC χ ψ A s D ν β M ≤ δ + 14 * M / Fintype.card F := by
  classical
  set δ' := δ / 7 with hδ'
  have hδ'0 : 0 < δ' := by positivity
  have hM' : 8 * (numUnknowns m : ℝ) + 16 * Real.log (1 / δ') ≤ M := by
    have : 1 / δ' = 7 / δ := by rw [hδ']; field_simp
    rw [this]; exact hM
  set ε := δ' + 2 * M / (Fintype.card F : ℝ) with hε
  have hν : ∀ i, ν i ≠ 0 := fun i => hg.ind.ne_zero i
  have hs1 : ∀ i b, ∑ x, hpC χ ψ A s D ν i b x = 1 := fun i b => hpC_sum χ ψ A s D ν hψ i b
  have hp0 : ∀ i b x, 0 ≤ hpC χ ψ A s D ν i b x := fun i b x => hpC_nonneg χ ψ A s D ν i b x
  have hmu1_nn : ∀ β x, 0 ≤ mu1C χ ψ A s D ν β x := by
    intro β x; unfold mu1C pairPmf
    exact mul_nonneg (mul_nonneg (hp0 _ _ _) (hp0 _ _ _)) (mul_nonneg (hp0 _ _ _) (hp0 _ _ _))
  have hmu2_nn : ∀ s' x, 0 ≤ mu2C χ ψ A s D ν s' x := by
    intro s' x; unfold mu2C pairPmf
    exact mul_nonneg (mul_nonneg (hp0 _ _ _) (hp0 _ _ _)) (hp0 _ _ _)
  have hmu2_sum : ∀ s', ∑ x, mu2C χ ψ A s D ν s' x = 1 := by
    intro s'; unfold mu2C
    rw [pairPmf_sum, pairPmf_sum, hs1, hs1, hs1]; norm_num
  have hmu1_sum : ∀ β, ∑ x, mu1C χ ψ A s D ν β x = 1 := by
    intro β; unfold mu1C
    rw [pairPmf_sum, pairPmf_sum, pairPmf_sum, hs1, hs1, hs1, hs1]; norm_num
  have hb : ∀ i b, LegE.DH A s D (ν i) b ≠ 0 →
      runsExp (hpC χ ψ A s D ν i b) M (nrec A s D ν i b) ≤ ε := by
    intro i b hb
    rw [hpC_eq χ ψ A s D ν hχ hq hψ h2 hm hA hdet (hν i) (hg.Q i) hb]
    exact rec_failure χ ψ A s D ν hχ hq hψ h2 hm hm2 hA hdet hD (hν i) (hg.Q i) hb hq62 δ' hδ'0
      (by linarith) M hM'
  have hthru : ∀ i, LegE.DH A s D (ν i) (-(ν i ⬝ᵥ s)) ≠ 0 := fun i => by
    rw [(LegE.through_neg_s A s (ν i) D).2]; exact hD
  have b1 := hb 0 β hg.D00
  have b2 := hb 0 (β + 1) hg.D01
  have b3 := hb 1 β hg.D10
  have b4 := hb 1 (β + 1) hg.D11
  have c1 := hb 0 _ (hthru 0)
  have c2 := hb 1 _ (hthru 1)
  have c3 := hb 2 _ (hthru 2)
  have hinner : ∀ L : List (O1 m F),
      runsExp (mu2C χ ψ A s D ν (sEst ν β L)) M
          (fun R => if OutOK χ A s D (sEst ν β L) (cEst ν R) then 0 else 1) ≤
        (nrec A s D ν 0 β (L.map (·.1.1)) + nrec A s D ν 0 (β + 1) (L.map (·.1.2)) +
          nrec A s D ν 1 β (L.map (·.2.1)) + nrec A s D ν 1 (β + 1) (L.map (·.2.2))) + 3 * ε := by
    intro L
    set a := nrec A s D ν 0 β (L.map (·.1.1)) + nrec A s D ν 0 (β + 1) (L.map (·.1.2)) +
          nrec A s D ν 1 β (L.map (·.2.1)) + nrec A s D ν 1 (β + 1) (L.map (·.2.2)) with ha
    have a0 : 0 ≤ a := by
      have := nrec_nonneg A s D ν 0 β (L.map (·.1.1)); have := nrec_nonneg A s D ν 0 (β + 1) (L.map (·.1.2))
      have := nrec_nonneg A s D ν 1 β (L.map (·.2.1)); have := nrec_nonneg A s D ν 1 (β + 1) (L.map (·.2.2))
      linarith
    have hε0 : 0 ≤ ε := by
      have := runsExp_mono (hp0 0 β) M (fun l _ => nrec_nonneg A s D ν 0 β l) |>.trans b1
      have e : runsExp (hpC χ ψ A s D ν 0 β) M (fun _ => (0 : ℝ)) = 0 := runsExp_const (hs1 0 β) M 0
      linarith
    refine le_trans (runsExp_mono (hmu2_nn _) M (fun R _ => pointwise χ A s D ν hq hA hdet hD β hg L R)) ?_
    by_cases hs : sEst ν β L = s
    · simp only [hs, if_true]
      rw [runsExp_add, runsExp_const (hmu2_sum _) M, runsExp_add, runsExp_add]
      unfold mu2C
      rw [mm_11 _ _ _ (hs1 _ _) (hs1 _ _) M (nrec A s D ν 0 (-(ν 0 ⬝ᵥ s))),
        mm_12 _ _ _ (hs1 _ _) (hs1 _ _) M (nrec A s D ν 1 (-(ν 1 ⬝ᵥ s))),
        mm_2 _ _ _ (hs1 _ _) (hs1 _ _) M (nrec A s D ν 2 (-(ν 2 ⬝ᵥ s)))]
      linarith
    · simp only [hs, if_false, add_zero]
      rw [runsExp_const (hmu2_sum _) M]
      linarith
  unfold oddFailC
  refine le_trans (runsExp_mono (hmu1_nn _) M (fun L _ => hinner L)) ?_
  rw [runsExp_add, runsExp_const (hmu1_sum _) M, runsExp_add, runsExp_add, runsExp_add]
  unfold mu1C
  have hab : ∑ x, pairPmf (hpC χ ψ A s D ν 0 β) (hpC χ ψ A s D ν 0 (β + 1)) x = 1 := by
    rw [pairPmf_sum, hs1, hs1]; norm_num
  have hcd : ∑ x, pairPmf (hpC χ ψ A s D ν 1 β) (hpC χ ψ A s D ν 1 (β + 1)) x = 1 := by
    rw [pairPmf_sum, hs1, hs1]; norm_num
  rw [mm_11 _ _ _ (hs1 _ _) hcd M (nrec A s D ν 0 β), mm_12 _ _ _ (hs1 _ _) hcd M (nrec A s D ν 0 (β + 1)),
    mm_21 _ _ _ hab (hs1 _ _) M (nrec A s D ν 1 β), mm_22 _ _ _ hab (hs1 _ _) M (nrec A s D ν 1 (β + 1))]
  have e : 7 * ε = δ + 14 * M / Fintype.card F := by rw [hε, hδ']; ring
  linarith

end Odd

end U08T3
