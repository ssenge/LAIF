import CollList.Lemma4

/-!
# Binomial moments of the intersection of a random subset with a class

For `Cl ⊆ D`, the sum over `r`-subsets `S` of `D` of `C(|S ∩ Cl|, j)` is `C(|Cl|, j) C(|D| - j, r - j)`, and
the average equals `C(|Cl|, j) C(r, j) / C(|D|, j)`.
-/

namespace CollList

open Finset

variable {α : Type*} [DecidableEq α]

theorem sum_choose_inter {D Cl : Finset α} (hCl : Cl ⊆ D) {r j : ℕ} (hj : j ≤ r) :
    ∑ S ∈ D.powersetCard r, (S ∩ Cl).card.choose j = Cl.card.choose j * (D.card - j).choose (r - j) := by
  have h1 : ∀ S ∈ D.powersetCard r, (S ∩ Cl).card.choose j =
      ((Cl.powersetCard j).filter (fun A => A ⊆ S)).card := by
    intro S _
    rw [← Finset.card_powersetCard]
    congr 1
    ext A
    simp only [mem_powersetCard, mem_filter, subset_inter_iff]
    tauto
  rw [Finset.sum_congr rfl h1]
  simp only [Finset.card_filter]
  rw [Finset.sum_comm]
  have h2 : ∀ A ∈ Cl.powersetCard j, ∑ S ∈ D.powersetCard r, (if A ⊆ S then 1 else 0) =
      (D.card - j).choose (r - j) := by
    intro A hA
    rw [mem_powersetCard] at hA
    rw [← Finset.card_filter, card_superset_subsets (hA.1.trans hCl) (by omega), hA.2]
  rw [Finset.sum_congr rfl h2]
  simp [Finset.card_powersetCard]

/-- The identity `C(P, r) C(r, j) = C(P, j) C(P - j, r - j)` in the reals. -/
theorem choose_ratio {P r j : ℕ} (hj : j ≤ r) :
    (P.choose r : ℝ) * r.choose j = P.choose j * (P - j).choose (r - j) := by
  exact_mod_cast Nat.choose_mul hj

end CollList
