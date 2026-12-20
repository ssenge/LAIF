import Mathlib
import U11N38_Cvx
import U11N23_Batch
import U11G_Main

/-!
# Sampler data for every slot experiment with `σplus = σ0`

For a slot experiment `E` with `N ≥ 2` and step-2 width `σplus` with `hLam E σplus = 0` (that is
`σplus ≤ σ0`), the `U11N23.SlotData` of `E` exists. The step-1 average of `(t², t e^μ J^T Γ)` over
`[0, hh N]` is a finite convex combination of values of the continuous curve (`exists_finite_avg`),
the experiments of the sampler are single points of full acceptance, and the step-2 average vanishes
because the scaling path has length `0`.
-/

noncomputable section

open Finset Classical MeasureTheory Real Set

namespace U11N38

lemma prob_unit_true :
    U11Q.prob (fun _ : Unit => (1 : ℝ)) (fun _ => True) = 1 := by
  unfold U11Q.prob
  simp [U11Q.ind]

lemma fw_unit (x : Unit) :
    U11N3.fiberWeight (fun _ : Unit => (1 : ℝ)) (fun _ => True) x = 1 := by
  unfold U11N3.fiberWeight
  simp [prob_unit_true]

theorem slotData_nonempty {n N : ℕ} (E : U11M6.Exp n N) (hD : U11N11.I_DerivF E)
    (hEGE : U11N11.I_EGE E) (hKG : U11N11.I_KG E) (θ0 σplus ε0 : ℝ) (hN : 2 ≤ N)
    (hσ : U11N18.hLam E σplus = 0) :
    Nonempty (U11N23.SlotData E hD hEGE hKG θ0 σplus ε0) := by
  have hpos : 0 < U11G.hh N := U11N14.hh_pos_of_two_le hN
  let M := U11N11.slotModel_of_experiment E hD hEGE hKG
  let g : ℝ → ℝ × (U11G.ES n N →L[ℝ] U11G.VS n) := fun μ =>
    (M.t μ ^ 2, (M.t μ * Real.exp μ) • (ContinuousLinearMap.adjoint (M.J μ) ∘L M.Γ μ))
  have hgc : ContinuousOn g (Set.Icc 0 (U11G.hh N)) :=
    (M.t_cont.pow 2).prodMk (((M.t_cont).mul Real.continuous_exp.continuousOn).smul M.JG_cont)
  obtain ⟨ι, hι, p, μ, hp0, hp1, hμ, hsum⟩ := exists_finite_avg hpos hgc
  have hI : IntervalIntegrable g MeasureTheory.volume 0 (U11G.hh N) :=
    ContinuousOn.intervalIntegrable_of_Icc hpos.le hgc
  have h1 : (∫ x in (0 : ℝ)..U11G.hh N, g x).1 = ∫ x in (0 : ℝ)..U11G.hh N, (g x).1 := by
    have := (ContinuousLinearMap.fst ℝ ℝ (U11G.ES n N →L[ℝ] U11G.VS n)).intervalIntegral_comp_comm
      hI
    simpa using this.symm
  have h2 : (∫ x in (0 : ℝ)..U11G.hh N, g x).2 = ∫ x in (0 : ℝ)..U11G.hh N, (g x).2 := by
    have := (ContinuousLinearMap.snd ℝ ℝ (U11G.ES n N →L[ℝ] U11G.VS n)).intervalIntegral_comp_comm
      hI
    simpa using this.symm
  have hΘ : ∑ a, p a * M.t (μ a) ^ 2 = M.Θ := by
    have hf := congrArg Prod.fst hsum
    simp only [Prod.fst_sum, Prod.smul_fst, smul_eq_mul] at hf
    rw [h1] at hf
    exact hf
  have hW : ∑ a, p a • ((M.t (μ a) * Real.exp (μ a)) •
      (ContinuousLinearMap.adjoint (E.Jμ (μ a)) ∘L U11M6.gammaOp E (μ a))) = M.W := by
    have hf := congrArg Prod.snd hsum
    simp only [Prod.snd_sum, Prod.smul_snd] at hf
    rw [h2] at hf
    exact hf
  obtain ⟨K0, hK0pos, hK1, hK2⟩ : ∃ K0 : ℝ, 0 < K0 ∧
      (∀ a, U11N23.frobE (U11M6.gammaOp E (μ a)) ^ 2 ≤ K0) ∧
      (∀ b : Bool, U11N23.frobE (U11N18.gammaLam E (U11N4.NearOrthModel.mu (N := N) b) 0) ^ 2
        ≤ K0) := by
    have s1 : 0 ≤ ∑ a, U11N23.frobE (U11M6.gammaOp E (μ a)) ^ 2 :=
      Finset.sum_nonneg fun _ _ => sq_nonneg _
    have s2 : 0 ≤ ∑ b : Bool,
        U11N23.frobE (U11N18.gammaLam E (U11N4.NearOrthModel.mu (N := N) b) 0) ^ 2 :=
      Finset.sum_nonneg fun _ _ => sq_nonneg _
    refine ⟨1 + ∑ a, U11N23.frobE (U11M6.gammaOp E (μ a)) ^ 2 +
      ∑ b : Bool, U11N23.frobE (U11N18.gammaLam E (U11N4.NearOrthModel.mu (N := N) b) 0) ^ 2,
      by linarith, fun a => ?_, fun b => ?_⟩
    · have := Finset.single_le_sum (f := fun a => U11N23.frobE (U11M6.gammaOp E (μ a)) ^ 2)
        (fun a _ => sq_nonneg _) (Finset.mem_univ a)
      linarith
    · have := Finset.single_le_sum
        (f := fun b : Bool =>
          U11N23.frobE (U11N18.gammaLam E (U11N4.NearOrthModel.mu (N := N) b) 0) ^ 2)
        (fun b _ => sq_nonneg _) (Finset.mem_univ b)
      linarith
  exact ⟨U11N23.exactSlotData E hD hEGE hKG θ0 σplus ε0 K0 hK0pos ι p hp0 hp1 μ hμ hΘ hW
    Unit (fun _ _ => 1) (fun _ _ => zero_le_one) (fun _ => by simp)
    (fun _ _ => true) (fun a _ => U11M6.gammaOp E (μ a))
    (fun a => by norm_num [U11Q.prob, U11Q.ind])
    (fun a => by simp [fw_unit])
    (fun a => by simpa [fw_unit] using hK1 a)
    (fun _ => Unit) (fun _ _ => 1) (fun _ _ => zero_le_one) (fun _ => by simp)
    (fun _ _ => 0)
    (fun b => by
      ext i k
      simp [hσ, U11N18.GmOfExp])
    (fun _ => Unit) (fun _ _ _ => 1) (fun _ _ _ => zero_le_one) (fun _ _ => by simp)
    (fun _ _ _ => true)
    (fun b _ _ => U11N18.gammaLam E (U11N4.NearOrthModel.mu (N := N) b) 0)
    (fun b a => by norm_num [U11Q.prob, U11Q.ind])
    (fun b a => by simp [fw_unit])
    (fun b a => by simpa [fw_unit] using hK2 b)⟩

end U11N38

end
