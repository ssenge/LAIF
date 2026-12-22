import WeightMatching.Reduction

/-!
# A fixed point of alternating best responses with value `k` against an optimum `k²`

Alternating maximisation of the weight-matching objective `F` fixes the permutation of one hidden layer and
replaces the other one by a maximiser. On the family `gap n k` below, every sequence of such steps that starts at
the identity keeps the value `2 n + k`, for every choice among the maximisers and every order of the layers,
while the optimum is `2 n + k²`. The summand `2 n` comes from the constant outer layers.
-/

open Finset

namespace WeightMatching

/-- One step of alternating maximisation: one of the two permutations is replaced by an exact best response. -/
inductive Step (I : WMInstance) :
    Equiv.Perm (Fin I.n) × Equiv.Perm (Fin I.n) → Equiv.Perm (Fin I.n) × Equiv.Perm (Fin I.n) → Prop
  | first (σ₁ σ₂ ρ : Equiv.Perm (Fin I.n)) (h : ∀ τ, I.F τ σ₂ ≤ I.F ρ σ₂) : Step I (σ₁, σ₂) (ρ, σ₂)
  | second (σ₁ σ₂ ρ : Equiv.Perm (Fin I.n)) (h : ∀ τ, I.F σ₁ τ ≤ I.F σ₁ ρ) : Step I (σ₁, σ₂) (σ₁, ρ)

/-- The objective never decreases along a step. -/
theorem Step.mono {I : WMInstance} {s t : Equiv.Perm (Fin I.n) × Equiv.Perm (Fin I.n)} (h : Step I s t) :
    I.F s.1 s.2 ≤ I.F t.1 t.2 := by
  cases h with
  | first σ₁ σ₂ ρ h => exact h σ₁
  | second σ₁ σ₂ ρ h => exact h σ₂

/-- Best responses exist for both layers, so the scheme can always continue. -/
theorem exists_step (I : WMInstance) (σ₁ σ₂ : Equiv.Perm (Fin I.n)) :
    (∃ ρ, Step I (σ₁, σ₂) (ρ, σ₂)) ∧ ∃ ρ, Step I (σ₁, σ₂) (σ₁, ρ) := by
  obtain ⟨ρ, hρ⟩ := Finite.exists_max (fun τ => I.F τ σ₂)
  obtain ⟨κ, hκ⟩ := Finite.exists_max (fun τ => I.F σ₁ τ)
  exact ⟨⟨ρ, Step.first σ₁ σ₂ ρ hρ⟩, ⟨κ, Step.second σ₁ σ₂ κ hκ⟩⟩

/-- A perfect matching on the first `k` rows and columns and a complete `k × k` block on the next `k`. -/
def gapA (n k : ℕ) : Fin n → Fin n → ℕ := fun a b =>
  if (a.val < k ∧ a.val = b.val) ∨ (k ≤ a.val ∧ a.val < 2 * k ∧ k ≤ b.val ∧ b.val < 2 * k) then 1 else 0

theorem gapA_le (n k : ℕ) (a b : Fin n) : gapA n k a b ≤ 1 := by
  unfold gapA; split_ifs <;> simp

theorem gapA_symm (n k : ℕ) (a b : Fin n) : gapA n k a b = gapA n k b a := by
  unfold gapA
  exact if_congr (by omega) rfl rfl

/-- The biclique instance whose reduced weight-matching instance has the bad fixed point. -/
def gap (n k : ℕ) : BBCInstance := ⟨n, gapA n k, gapA_le n k, k⟩

theorem gapA_rowSum (n k : ℕ) (a : Fin n) :
    (∑ b : Fin n, if b.val < k then gapA n k a b else 0) = if a.val < k then 1 else 0 := by
  by_cases ha : a.val < k
  · have h : ∀ b : Fin n, (if b.val < k then gapA n k a b else 0) = if b = a then 1 else 0 := by
      intro b
      by_cases h1 : b = a
      · subst h1
        rw [if_pos ha, if_pos rfl]
        exact if_pos (Or.inl ⟨ha, rfl⟩)
      · have h2 : b.val ≠ a.val := fun h => h1 (Fin.ext h)
        rw [if_neg h1]
        by_cases hb : b.val < k
        · rw [if_pos hb]; exact if_neg (by omega)
        · exact if_neg hb
    rw [if_pos ha, Finset.sum_congr rfl (fun b _ => h b)]
    simp
  · rw [if_neg ha]
    refine Finset.sum_eq_zero fun b _ => ?_
    by_cases hb : b.val < k
    · rw [if_pos hb]; exact if_neg (by omega)
    · exact if_neg hb

/-- The permutation maps the first `k` indices onto themselves. -/
def Keeps {n : ℕ} (k : ℕ) (τ : Equiv.Perm (Fin n)) : Prop := ∀ j : Fin n, (τ j).val < k ↔ j.val < k

theorem overlap_of_keeps {n k : ℕ} (σ τ : Equiv.Perm (Fin n)) (hτ : Keeps k τ) :
    overlap k (gapA n k) σ τ = ∑ i : Fin n, if i.val < k ∧ (σ i).val < k then 1 else 0 := by
  rw [overlap_eq]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases hi : i.val < k
  · have h : ∀ j : Fin n, (if i.val < k ∧ j.val < k then gapA n k (σ i) (τ j) else 0) =
        (fun b : Fin n => if b.val < k then gapA n k (σ i) b else 0) (τ j) := by
      intro j
      exact if_congr ⟨fun h => (hτ j).2 h.2, fun h => ⟨hi, (hτ j).1 h⟩⟩ rfl rfl
    rw [Finset.sum_congr rfl (fun j _ => h j),
      Equiv.sum_comp τ (fun b : Fin n => if b.val < k then gapA n k (σ i) b else 0), gapA_rowSum]
    exact if_congr ⟨fun h => ⟨hi, h⟩, fun h => h.2⟩ rfl rfl
  · rw [if_neg (fun h => hi h.1)]
    exact Finset.sum_eq_zero fun j _ => if_neg (fun h => hi h.1)

theorem overlap_gap_symm {n k : ℕ} (σ τ : Equiv.Perm (Fin n)) :
    overlap k (gapA n k) σ τ = overlap k (gapA n k) τ σ := by
  rw [overlap_eq, overlap_eq, Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [gapA_symm]
  exact if_congr and_comm rfl rfl

theorem overlap_eq_card {n k : ℕ} (σ τ : Equiv.Perm (Fin n)) (hτ : Keeps k τ) :
    overlap k (gapA n k) σ τ = (univ.filter fun i : Fin n => i.val < k ∧ (σ i).val < k).card := by
  rw [overlap_of_keeps σ τ hτ, Finset.card_filter]

theorem overlap_keeps_keeps {n k : ℕ} (hk : k ≤ n) (σ τ : Equiv.Perm (Fin n)) (hσ : Keeps k σ) (hτ : Keeps k τ) :
    overlap k (gapA n k) σ τ = k := by
  rw [overlap_eq_card σ τ hτ]
  have h : (univ.filter fun i : Fin n => i.val < k ∧ (σ i).val < k) = univ.filter fun i : Fin n => i.val < k := by
    ext i
    simp only [mem_filter, mem_univ, true_and]
    exact ⟨fun h => h.1, fun h => ⟨h, (hσ i).2 h⟩⟩
  rw [h, card_lt n k hk]

/-- If the overlap with a permutation that keeps the first `k` indices is at least `k`, then the other permutation
keeps them too. -/
theorem keeps_of_overlap {n k : ℕ} (hk : k ≤ n) (σ τ : Equiv.Perm (Fin n)) (hτ : Keeps k τ)
    (h : k ≤ overlap k (gapA n k) σ τ) : Keeps k σ := by
  rw [overlap_eq_card σ τ hτ] at h
  have hsub : (univ.filter fun i : Fin n => i.val < k ∧ (σ i).val < k) ⊆ univ.filter fun i : Fin n => i.val < k := by
    intro i hi
    simp only [mem_filter, mem_univ, true_and] at hi ⊢
    exact hi.1
  have heq := Finset.eq_of_subset_of_card_le hsub (by rw [card_lt n k hk]; exact h)
  have hfwd : ∀ i : Fin n, i.val < k → (σ i).val < k := by
    intro i hi
    have hm : i ∈ univ.filter fun i : Fin n => i.val < k := by simp [hi]
    rw [← heq] at hm
    simp only [mem_filter, mem_univ, true_and] at hm
    exact hm.2
  have himg : (univ.filter fun i : Fin n => i.val < k).image σ = univ.filter fun i : Fin n => i.val < k := by
    refine Finset.eq_of_subset_of_card_le ?_ ?_
    · intro b hb
      simp only [mem_image, mem_filter, mem_univ, true_and] at hb ⊢
      obtain ⟨i, hi, rfl⟩ := hb
      exact hfwd i hi
    · rw [Finset.card_image_of_injective _ σ.injective]
  intro j
  refine ⟨fun hj => ?_, hfwd j⟩
  have hm : σ j ∈ univ.filter fun i : Fin n => i.val < k := by simp [hj]
  rw [← himg] at hm
  simp only [mem_image, mem_filter, mem_univ, true_and] at hm
  obtain ⟨i, hi, hij⟩ := hm
  rwa [← σ.injective hij]

theorem gap_F (n k : ℕ) (σ₁ σ₂ : Equiv.Perm (Fin n)) :
    (toWM (gap n k)).F σ₁ σ₂ = n + overlap k (gapA n k) σ₂ σ₁ + n := toWM_F (gap n k) σ₁ σ₂

theorem keeps_one (n k : ℕ) : Keeps k (1 : Equiv.Perm (Fin n)) := fun _ => Iff.rfl

/-- A property preserved by both kinds of best response is preserved by every step. -/
theorem step_inv {I : WMInstance} (P : Equiv.Perm (Fin I.n) × Equiv.Perm (Fin I.n) → Prop)
    (h1 : ∀ σ₁ σ₂ ρ, (∀ τ, I.F τ σ₂ ≤ I.F ρ σ₂) → P (σ₁, σ₂) → P (ρ, σ₂))
    (h2 : ∀ σ₁ σ₂ ρ, (∀ τ, I.F σ₁ τ ≤ I.F σ₁ ρ) → P (σ₁, σ₂) → P (σ₁, ρ))
    {s t : Equiv.Perm (Fin I.n) × Equiv.Perm (Fin I.n)} (hs : P s) (h : Step I s t) : P t := by
  cases h with
  | first σ₁ σ₂ ρ h => exact h1 σ₁ σ₂ ρ h hs
  | second σ₁ σ₂ ρ h => exact h2 σ₁ σ₂ ρ h hs

theorem best_first_keeps {n k : ℕ} (hk : k ≤ n) (σ₂ ρ : Equiv.Perm (Fin n)) (hs : Keeps k σ₂)
    (h : (toWM (gap n k)).F (1 : Equiv.Perm (Fin n)) σ₂ ≤ (toWM (gap n k)).F ρ σ₂) : Keeps k ρ := by
  have e1 := gap_F n k 1 σ₂
  have e2 := gap_F n k ρ σ₂
  have e3 := overlap_keeps_keeps hk σ₂ 1 hs (keeps_one n k)
  have e4 := overlap_gap_symm (k := k) σ₂ ρ
  exact keeps_of_overlap hk ρ σ₂ hs (by omega)

theorem best_second_keeps {n k : ℕ} (hk : k ≤ n) (σ₁ ρ : Equiv.Perm (Fin n)) (hs : Keeps k σ₁)
    (h : (toWM (gap n k)).F σ₁ (1 : Equiv.Perm (Fin n)) ≤ (toWM (gap n k)).F σ₁ ρ) : Keeps k ρ := by
  have e1 := gap_F n k σ₁ 1
  have e2 := gap_F n k σ₁ ρ
  have e3 := overlap_keeps_keeps hk 1 σ₁ (keeps_one n k) hs
  exact keeps_of_overlap hk ρ σ₁ hs (by omega)

theorem step_keeps {n k : ℕ} (hk : k ≤ n) {s t : Equiv.Perm (Fin n) × Equiv.Perm (Fin n)}
    (hs : Keeps k s.1 ∧ Keeps k s.2) (h : Step (toWM (gap n k)) s t) : Keeps k t.1 ∧ Keeps k t.2 :=
  step_inv (I := toWM (gap n k)) (fun s => Keeps (n := n) k s.1 ∧ Keeps (n := n) k s.2)
    (fun _ σ₂ ρ h hs => ⟨best_first_keeps hk σ₂ ρ hs.2 (h (1 : Equiv.Perm (Fin n))), hs.2⟩)
    (fun σ₁ _ ρ h hs => ⟨hs.1, best_second_keeps hk σ₁ ρ hs.1 (h (1 : Equiv.Perm (Fin n)))⟩) hs h

/-- A property that every step preserves holds in every reachable state. -/
theorem reach_inv {I : WMInstance} (P : Equiv.Perm (Fin I.n) × Equiv.Perm (Fin I.n) → Prop)
    {s₀ s : Equiv.Perm (Fin I.n) × Equiv.Perm (Fin I.n)} (h0 : P s₀) (hstep : ∀ s t, P s → Step I s t → P t)
    (h : Relation.ReflTransGen (Step I) s₀ s) : P s := by
  induction h with
  | refl => exact h0
  | tail _ hst ih => exact hstep _ _ ih hst

/-- **Alternating best responses stay at `k`.** Every state reached from the identity by exact best responses, in any
order of the layers and with any choice among the maximisers, has value `2 n + k`. -/
theorem alternating_value {n k : ℕ} (hk : k ≤ n) (s : Equiv.Perm (Fin n) × Equiv.Perm (Fin n))
    (h : Relation.ReflTransGen (Step (toWM (gap n k))) ((1 : Equiv.Perm (Fin n)), (1 : Equiv.Perm (Fin n))) s) :
    (toWM (gap n k)).F s.1 s.2 = 2 * n + k := by
  have hs : Keeps k s.1 ∧ Keeps k s.2 :=
    reach_inv (I := toWM (gap n k)) (fun s => Keeps (n := n) k s.1 ∧ Keeps (n := n) k s.2)
      ⟨keeps_one n k, keeps_one n k⟩ (fun _ _ hs hst => step_keeps hk hs hst) h
  have e := gap_F n k s.1 s.2
  have e' := overlap_keeps_keeps hk s.2 s.1 hs.2 hs.1
  omega

/-- **The optimum is `k²`.** For `2 k ≤ n` the maximum of the objective on the same instance is `2 n + k²`. -/
theorem gap_optimum {n k : ℕ} (hk : 2 * k ≤ n) :
    (∃ σ₁ σ₂ : Equiv.Perm (Fin n), (toWM (gap n k)).F σ₁ σ₂ = 2 * n + k * k) ∧
      ∀ σ₁ σ₂ : Equiv.Perm (Fin n), (toWM (gap n k)).F σ₁ σ₂ ≤ 2 * n + k * k := by
  have hkn : k ≤ n := by omega
  constructor
  · let f : Fin k → Fin n := fun i => ⟨k + i.val, by omega⟩
    have hf : Function.Injective f := by
      intro i j hij
      have h : k + i.val = k + j.val := congrArg Fin.val hij
      exact Fin.ext (by omega)
    have hc : (univ.image f).card = k := by
      rw [Finset.card_image_of_injective _ hf, Finset.card_univ, Fintype.card_fin]
    obtain ⟨σ, τ, h⟩ := (exists_overlap_iff_biclique hkn (gapA n k) (gapA_le n k)).2
      ⟨univ.image f, univ.image f, hc, hc, by
        intro a ha b hb
        simp only [mem_image, mem_univ, true_and] at ha hb
        obtain ⟨i, rfl⟩ := ha
        obtain ⟨j, rfl⟩ := hb
        have hi := i.isLt
        have hj := j.isLt
        exact if_pos (Or.inr ⟨Nat.le_add_right k i.val, (by omega : k + i.val < 2 * k), Nat.le_add_right k j.val,
          (by omega : k + j.val < 2 * k)⟩)⟩
    refine ⟨τ, σ, ?_⟩
    have e := gap_F n k τ σ
    omega
  · intro σ₁ σ₂
    have e := gap_F n k σ₁ σ₂
    have h := overlap_le hkn (gapA n k) (gapA_le n k) σ₂ σ₁
    omega

/-- Content: for `k ≥ 2` the value of the scheme is strictly below the optimum, by `k² - k`. -/
theorem gap_strict {k : ℕ} (hk : 2 ≤ k) (n : ℕ) : 2 * n + k < 2 * n + k * k := by nlinarith

/-- Content: on the smallest instance `n = 4`, `k = 2` a state with a larger value than the fixed point exists, so
the statement about reachable states does not hold for all states. -/
example : ∃ σ₁ σ₂ : Equiv.Perm (Fin 4), (toWM (gap 4 2)).F σ₁ σ₂ ≠ 2 * 4 + 2 := by
  obtain ⟨⟨σ₁, σ₂, h⟩, -⟩ := gap_optimum (n := 4) (k := 2) (by norm_num)
  exact ⟨σ₁, σ₂, by omega⟩

end WeightMatching
