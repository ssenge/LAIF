import CollList.ClassProb

/-!
# Negative association of sampling without replacement, and the product bound

`NegAssocSample D r` is the statement that the indicator vector of a uniformly random `r`-subset of `D` is
negatively associated: for monotone functions `g`, `h` of the parts of the subset inside two disjoint sets `A`,
`B`, the average of `g h` is at most the product of the averages. It holds for every `D` and `r` ([5,
Theorem 2.11]: permutation distributions are negatively associated); here it
is a hypothesis. From it we derive the product bound for events `{|S ∩ Cl| ≤ 1}` on disjoint classes.
-/

namespace CollList

open Finset

variable {α β : Type*} [DecidableEq α] [DecidableEq β]

/-- Average of `φ` over the `r`-subsets of `D`. -/
noncomputable def avgSub (D : Finset α) (r : ℕ) (φ : Finset α → ℝ) : ℝ :=
  (∑ S ∈ D.powersetCard r, φ S) / (D.card.choose r : ℝ)

/-- Negative association of the indicator vector of a uniformly random `r`-subset of `D` ([5,
Theorem 2.11], for the permutation distribution of `r` ones and `|D| - r` zeros): for disjoint
`A`, `B` and non-decreasing functions `g`, `h` of the parts of the subset in `A`, in `B`, the covariance is
non-positive. -/
def NegAssocSample (D : Finset α) (r : ℕ) : Prop :=
  ∀ A B : Finset α, Disjoint A B → ∀ g h : Finset α → ℝ,
    (∀ S, g S = g (S ∩ A)) → (∀ S, h S = h (S ∩ B)) →
    (∀ S S', S ⊆ S' → g S ≤ g S') → (∀ S S', S ⊆ S' → h S ≤ h S') →
    avgSub D r (fun S => g S * h S) ≤ avgSub D r g * avgSub D r h

/-- The version for non-increasing functions. -/
theorem NegAssocSample.anti {D : Finset α} {r : ℕ} (hNA : NegAssocSample D r) {A B : Finset α}
    (hAB : Disjoint A B) {g h : Finset α → ℝ} (hg : ∀ S, g S = g (S ∩ A)) (hh : ∀ S, h S = h (S ∩ B))
    (hga : ∀ S S', S ⊆ S' → g S' ≤ g S) (hha : ∀ S S', S ⊆ S' → h S' ≤ h S) :
    avgSub D r (fun S => g S * h S) ≤ avgSub D r g * avgSub D r h := by
  have := hNA A B hAB (fun S => - g S) (fun S => - h S) (fun S => by simp [← hg S]) (fun S => by simp [← hh S])
    (fun S S' hS => by simpa using hga S S' hS) (fun S S' hS => by simpa using hha S S' hS)
  have e1 : avgSub D r (fun S => - g S * - h S) = avgSub D r (fun S => g S * h S) := by
    simp [avgSub]
  have e2 : avgSub D r (fun S => - g S) = - avgSub D r g := by
    simp [avgSub, Finset.sum_neg_distrib, neg_div]
  have e3 : avgSub D r (fun S => - h S) = - avgSub D r h := by
    simp [avgSub, Finset.sum_neg_distrib, neg_div]
  rw [e1, e2, e3] at this
  simpa using this

/-- The class of value `u`. -/
def cls (D : Finset α) (f : α → β) (u : β) : Finset α := D.filter (fun x => f x = u)

/-- Indicator that `S` has at most one element in each class `Cl u`, `u ∈ us`. -/
noncomputable def indLE1 (D : Finset α) (f : α → β) (us : Finset β) (S : Finset α) : ℝ :=
  open Classical in if ∀ u ∈ us, (S ∩ cls D f u).card ≤ 1 then 1 else 0

theorem indLE1_anti (D : Finset α) (f : α → β) (us : Finset β) {S S' : Finset α} (h : S ⊆ S') :
    indLE1 D f us S' ≤ indLE1 D f us S := by
  classical
  unfold indLE1
  by_cases h' : ∀ u ∈ us, (S' ∩ cls D f u).card ≤ 1
  · have : ∀ u ∈ us, (S ∩ cls D f u).card ≤ 1 := fun u hu =>
      (Finset.card_le_card (Finset.inter_subset_inter_right h)).trans (h' u hu)
    rw [if_pos h', if_pos this]
  · rw [if_neg h']
    split_ifs <;> norm_num

theorem indLE1_inter (D : Finset α) (f : α → β) (us : Finset β) (S : Finset α) :
    indLE1 D f us S = indLE1 D f us (S ∩ D.filter (fun x => f x ∈ us)) := by
  classical
  unfold indLE1
  have : ∀ u ∈ us, S ∩ cls D f u = (S ∩ D.filter (fun x => f x ∈ us)) ∩ cls D f u := by
    intro u hu
    ext x
    simp only [cls, mem_inter, mem_filter]
    constructor
    · rintro ⟨hx, hxD, hfx⟩
      exact ⟨⟨hx, hxD, hfx ▸ hu⟩, hxD, hfx⟩
    · rintro ⟨⟨hx, _⟩, hxD, hfx⟩
      exact ⟨hx, hxD, hfx⟩
  simp only [Finset.card_le_one] at *
  congr 1
  apply propext
  constructor
  · intro h u hu; rw [← this u hu]; exact h u hu
  · intro h u hu; rw [this u hu]; exact h u hu


theorem avgSub_nonneg {D : Finset α} {r : ℕ} {φ : Finset α → ℝ} (h : ∀ S, 0 ≤ φ S) : 0 ≤ avgSub D r φ :=
  div_nonneg (Finset.sum_nonneg fun S _ => h S) (Nat.cast_nonneg _)

theorem indLE1_nonneg (D : Finset α) (f : α → β) (us : Finset β) (S : Finset α) : 0 ≤ indLE1 D f us S := by
  unfold indLE1; split_ifs <;> norm_num

theorem indLE1_insert (D : Finset α) (f : α → β) (us : Finset β) (u : β) (S : Finset α) :
    indLE1 D f (insert u us) S = indLE1 D f {u} S * indLE1 D f us S := by
  classical
  unfold indLE1
  have : (∀ v ∈ insert u us, (S ∩ cls D f v).card ≤ 1) ↔
      ((∀ v ∈ ({u} : Finset β), (S ∩ cls D f v).card ≤ 1) ∧ ∀ v ∈ us, (S ∩ cls D f v).card ≤ 1) := by
    simp [Finset.forall_mem_insert]
  by_cases h1 : ∀ v ∈ ({u} : Finset β), (S ∩ cls D f v).card ≤ 1
  · by_cases h2 : ∀ v ∈ us, (S ∩ cls D f v).card ≤ 1
    · rw [if_pos (this.2 ⟨h1, h2⟩), if_pos h1, if_pos h2, mul_one]
    · rw [if_neg (fun h => h2 (this.1 h).2), if_neg h2, mul_zero]
  · rw [if_neg (fun h => h1 (this.1 h).1), if_neg h1, zero_mul]

theorem avgSub_one {D : Finset α} {r : ℕ} (hr : r ≤ D.card) : avgSub D r (fun _ => 1) = 1 := by
  unfold avgSub
  rw [Finset.sum_const, Finset.card_powersetCard, nsmul_eq_mul, mul_one]
  exact div_self (choose_total_pos hr).ne'

/-- The product bound: the probability that every class in `us` has at most one element in the random subset is
at most the product of the single-class probabilities. -/
theorem indLE1_prod {D : Finset α} {r : ℕ} (hr : r ≤ D.card) (hNA : NegAssocSample D r) (f : α → β) :
    ∀ us : Finset β, avgSub D r (indLE1 D f us) ≤ ∏ u ∈ us, avgSub D r (indLE1 D f {u}) := by
  classical
  intro us
  induction us using Finset.induction_on with
  | empty =>
    have : indLE1 D f ∅ = fun _ => 1 := by
      funext S; simp [indLE1]
    rw [this, avgSub_one hr]; simp
  | insert u us hu ih =>
    have hdisj : Disjoint (D.filter (fun x => f x ∈ ({u} : Finset β))) (D.filter (fun x => f x ∈ us)) := by
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      simp only [mem_filter, Finset.mem_singleton] at hx1 hx2
      exact hu (hx1.2 ▸ hx2.2)
    have hNA' := hNA.anti hdisj (g := indLE1 D f {u}) (h := indLE1 D f us)
      (fun S => indLE1_inter D f {u} S) (fun S => indLE1_inter D f us S)
      (fun S S' h => indLE1_anti D f {u} h) (fun S S' h => indLE1_anti D f us h)
    have e : indLE1 D f (insert u us) = fun S => indLE1 D f {u} S * indLE1 D f us S := by
      funext S; exact indLE1_insert D f us u S
    rw [e, Finset.prod_insert hu]
    refine hNA'.trans ?_
    exact mul_le_mul_of_nonneg_left ih (avgSub_nonneg (indLE1_nonneg D f {u}))

end CollList
