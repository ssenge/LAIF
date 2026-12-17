import Mathlib
import U05C2_Stages

/-!
# Size functions at `t = ⌈n ^ (1/(1+γ))⌉`, clipped below `t0`

The functions `cC`, `NC`, `bC`, `prepC`, `GC` are the number of progressions, the total length product, the
number of bits, the cost of computing the triples and the grid size at `t = tpar γ n`. All are bounded by
`n ^ (b + o(1))` with `b ≤ γ / (1 + γ)` (`SBnd`).
-/

namespace U05C2
open Filter Topology

section
variable {α β : ℝ} {prep : ℕ → ℕ → ℝ} (D : DivisorData α β prep) (γ : ℝ)

noncomputable def cC (n : ℕ) : ℝ := numProgC D (tpar γ n)
noncomputable def NC (n : ℕ) : ℝ := sizeProgC D (tpar γ n)
noncomputable def bC (n : ℕ) : ℝ := bitBC D (tpar γ n)
/-- Clipped size of the sets, as a natural number. -/
noncomputable def NN (n : ℕ) : ℕ := if D.t0 ≤ tpar γ n then sizeProg D (tpar γ n) else 1
/-- Clipped grid size. -/
noncomputable def GC (n : ℕ) : ℕ :=
  if D.t0 ≤ tpar γ n then lenProd (D.S (tpar γ n)) * lenProd (D.T (tpar γ n)) else 1
noncomputable def prepC (n : ℕ) : ℝ := if D.t0 ≤ tpar γ n then prep n (tpar γ n) else 0

theorem NN_cast (n : ℕ) : (NN D γ n : ℝ) = NC D γ n := by
  unfold NN NC sizeProgC; split_ifs <;> simp

theorem sb_c (hγ : 0 ≤ γ) (hα : 0 ≤ α) : SBnd 0 (cC D γ) := by
  have := sbnd_of_tbnd (γ := γ) hγ (le_refl 0) (numProgC_tbnd D hα)
  rw [zero_div] at this
  exact this

theorem sb_N (hγ : 0 ≤ γ) (hβ : 0 ≤ β) (hβγ : β ≤ γ) : SBnd (γ / (1 + γ)) (NC D γ) := by
  have := sbnd_of_tbnd (γ := γ) hγ hβ (sizeProgC_tbnd D hβ)
  refine (SBnd.mono this ?_)
  exact div_le_div_of_nonneg_right hβγ (by linarith)

theorem sb_b (hγ : 0 ≤ γ) (hα : 0 ≤ α) (hαγ : α ≤ γ) : SBnd (γ / (1 + γ)) (bC D γ) := by
  have := sbnd_of_tbnd (γ := γ) hγ hα (bitBC_tbnd D hα)
  refine (SBnd.mono this ?_)
  exact div_le_div_of_nonneg_right hαγ (by linarith)

theorem sb_NN (hγ : 0 ≤ γ) (hβ : 0 ≤ β) (hβγ : β ≤ γ) : SBnd (γ / (1 + γ)) (fun n => (NN D γ n : ℝ)) := by
  simpa [NN_cast] using sb_N D γ hγ hβ hβγ

theorem one_le_NN (hshape : ∀ t, D.t0 ≤ t → ∀ p ∈ D.S t ++ D.T t, 1 ≤ p.2.1 ∧ 1 ≤ p.2.2) (n : ℕ) :
    1 ≤ NN D γ n := by
  unfold NN
  split_ifs with h
  · unfold sizeProg
    have h1 := lenProd_pos (D.S (tpar γ n)) (fun p hp => (D.shape _ h p (List.mem_append_left _ hp)).2)
    omega
  · exact le_refl 1

/-- The cost of computing the triples. -/
theorem sb_prep (hγ : 0 ≤ γ) : SBnd 1 (prepC D γ) := by
  intro η hη
  obtain ⟨K, hK1, hK⟩ := exists_K_rpow D.tend4 hη
  refine ⟨K, by linarith, fun n hn => ?_⟩
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn
  unfold prepC
  split_ifs with h
  · obtain ⟨h0, h1⟩ := D.compute (tpar γ n) n h (tpar_le_n hγ hn)
    refine ⟨h0, h1.trans ?_⟩
    rw [Real.rpow_add hnpos, Real.rpow_one, Real.rpow_add hnpos, Real.rpow_one]
    have := hK n hn
    nlinarith [mul_le_mul_of_nonneg_left this hnpos.le]
  · exact ⟨le_refl 0, by positivity⟩

end
end U05C2
