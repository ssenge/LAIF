import CollList.NegAssoc

/-!
# Negative association for uniform subset sampling

Proves `CollList.NegAssocSample D r` for every finite set `D` and every cardinality `r`.
The proof combines:
1. Monotonicity of uniform `k`-subset averages `avgSub D k g` in `k` for non-decreasing `g`.
2. Partition decomposition of `D.powersetCard r` along `D = (D ∩ A) ∪ (D \ A)`.
3. A weighted sum inequality for a non-decreasing and a non-increasing function on a linearly
   ordered index set.
-/

namespace U02NV

open Finset CollList

section MonotoneAvg

/-- For a non-decreasing function `g` on subsets and `k + 1 ≤ D.card`, the average of `g` over
`k`-subsets of `D` is at most its average over `(k + 1)`-subsets of `D`. -/
theorem avgSub_mono_succ {α : Type*} [DecidableEq α] (D : Finset α)
    {g : Finset α → ℝ} (hg : ∀ S S', S ⊆ S' → g S ≤ g S')
    {k : ℕ} (hk : k + 1 ≤ D.card) :
    avgSub D k g ≤ avgSub D (k + 1) g := by
  have h1 : ((D.card - k : ℕ) : ℝ) * ∑ S ∈ D.powersetCard k, g S =
      ∑ S ∈ D.powersetCard k, ∑ _x ∈ D \ S, g S := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun S hS => ?_
    have hSD : S ⊆ D := (Finset.mem_powersetCard.1 hS).1
    have hSc : S.card = k := (Finset.mem_powersetCard.1 hS).2
    rw [Finset.sum_const, Finset.card_sdiff_of_subset hSD, hSc, nsmul_eq_mul]
  have h2 : ∑ S ∈ D.powersetCard k, ∑ _x ∈ D \ S, g S ≤
      ∑ S ∈ D.powersetCard k, ∑ x ∈ D \ S, g (insert x S) :=
    Finset.sum_le_sum fun S _ => Finset.sum_le_sum fun x _ =>
      hg S (insert x S) (Finset.subset_insert x S)
  have h3 : ∑ S ∈ D.powersetCard k, ∑ x ∈ D \ S, g (insert x S) =
      ∑ T ∈ D.powersetCard (k + 1), ∑ _x ∈ T, g T := by
    rw [Finset.sum_sigma', Finset.sum_sigma']
    refine Finset.sum_bij'
      (fun p _ => ⟨insert p.2 p.1, p.2⟩)
      (fun q _ => ⟨q.1.erase q.2, q.2⟩)
      ?_ ?_ ?_ ?_ ?_
    · intro p hp
      rw [Finset.mem_sigma, Finset.mem_powersetCard, Finset.mem_sdiff] at hp
      rcases hp with ⟨⟨hSD, hSc⟩, hxD, hnx⟩
      rw [Finset.mem_sigma, Finset.mem_powersetCard]
      refine ⟨⟨Finset.insert_subset_iff.2 ⟨hxD, hSD⟩, ?_⟩, Finset.mem_insert_self p.2 p.1⟩
      rw [Finset.card_insert_of_notMem hnx, hSc]
    · intro q hq
      rw [Finset.mem_sigma, Finset.mem_powersetCard] at hq
      rcases hq with ⟨⟨hTD, hTc⟩, hxq⟩
      rw [Finset.mem_sigma, Finset.mem_powersetCard, Finset.mem_sdiff]
      refine ⟨⟨(Finset.erase_subset q.2 q.1).trans hTD, ?_⟩, hTD hxq, Finset.notMem_erase q.2 q.1⟩
      rw [Finset.card_erase_of_mem hxq, hTc]
      omega
    · intro p hp
      rw [Finset.mem_sigma, Finset.mem_sdiff] at hp
      rcases p with ⟨S, x⟩
      dsimp only at hp ⊢
      rw [Finset.erase_insert hp.2.2]
    · intro q hq
      rw [Finset.mem_sigma] at hq
      rcases q with ⟨T, x⟩
      dsimp only at hq ⊢
      rw [Finset.insert_erase hq.2]
    · intro _ _
      rfl
  have h4 : ∑ T ∈ D.powersetCard (k + 1), ∑ _x ∈ T, g T =
      ((k + 1 : ℕ) : ℝ) * ∑ T ∈ D.powersetCard (k + 1), g T := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun T hT => ?_
    have hTc : T.card = k + 1 := (Finset.mem_powersetCard.1 hT).2
    rw [Finset.sum_const, hTc, nsmul_eq_mul]
  have hle : ((D.card - k : ℕ) : ℝ) * ∑ S ∈ D.powersetCard k, g S ≤
      ((k + 1 : ℕ) : ℝ) * ∑ T ∈ D.powersetCard (k + 1), g T := by
    linarith
  have hc0 : (0 : ℝ) < (D.card.choose k : ℝ) := by
    exact_mod_cast Nat.choose_pos (by omega : k ≤ D.card)
  have hc1 : (0 : ℝ) < (D.card.choose (k + 1) : ℝ) := by
    exact_mod_cast Nat.choose_pos hk
  have hk1_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
  have hch : (D.card.choose (k + 1) : ℝ) * ((k + 1 : ℕ) : ℝ) =
      (D.card.choose k : ℝ) * ((D.card - k : ℕ) : ℝ) := by
    exact_mod_cast Nat.choose_succ_right_eq D.card k
  unfold avgSub
  rw [div_le_div_iff₀ hc0 hc1]
  refine le_of_mul_le_mul_right ?_ hk1_pos
  calc (∑ S ∈ D.powersetCard k, g S) * (D.card.choose (k + 1) : ℝ) * ((k + 1 : ℕ) : ℝ)
      = (∑ S ∈ D.powersetCard k, g S) *
          ((D.card.choose (k + 1) : ℝ) * ((k + 1 : ℕ) : ℝ)) := by ring
    _ = (∑ S ∈ D.powersetCard k, g S) *
          ((D.card.choose k : ℝ) * ((D.card - k : ℕ) : ℝ)) := by rw [hch]
    _ = (D.card.choose k : ℝ) *
          (((D.card - k : ℕ) : ℝ) * ∑ S ∈ D.powersetCard k, g S) := by ring
    _ ≤ (D.card.choose k : ℝ) *
          (((k + 1 : ℕ) : ℝ) * ∑ T ∈ D.powersetCard (k + 1), g T) :=
        mul_le_mul_of_nonneg_left hle hc0.le
    _ = (∑ T ∈ D.powersetCard (k + 1), g T) * (D.card.choose k : ℝ) * ((k + 1 : ℕ) : ℝ) := by
        ring

/-- Monotonicity of `avgSub D k g` in the subset size `k` over `0 ≤ k₁ ≤ k₂ ≤ D.card`. -/
theorem avgSub_mono_card {α : Type*} [DecidableEq α] (D : Finset α)
    {g : Finset α → ℝ} (hg : ∀ S S', S ⊆ S' → g S ≤ g S')
    {k₁ k₂ : ℕ} (hk12 : k₁ ≤ k₂) (hk2 : k₂ ≤ D.card) :
    avgSub D k₁ g ≤ avgSub D k₂ g := by
  induction k₂ with
  | zero =>
    have : k₁ = 0 := by omega
    subst this
    exact le_rfl
  | succ k ih =>
    rcases Nat.eq_or_lt_of_le hk12 with rfl | hlt
    · exact le_rfl
    · exact (ih (by omega) (by omega)).trans (avgSub_mono_succ D hg hk2)

end MonotoneAvg

section PartitionAndSum

/-- Decomposition of a sum over `D.powersetCard r` along a disjoint partition `D = D₁ ∪ D₂`. -/
theorem sum_powersetCard_partition {α : Type*} [DecidableEq α]
    {D D₁ D₂ : Finset α} (hdisj : Disjoint D₁ D₂) (hunion : D₁ ∪ D₂ = D) (r : ℕ)
    (φ : Finset α → Finset α → ℝ) :
    ∑ S ∈ D.powersetCard r, φ (S ∩ D₁) (S ∩ D₂) =
      ∑ k ∈ Finset.range (r + 1),
        ∑ S₁ ∈ D₁.powersetCard k, ∑ S₂ ∈ D₂.powersetCard (r - k), φ S₁ S₂ := by
  have hinter₁ : ∀ {S₁ S₂ : Finset α}, S₁ ⊆ D₁ → S₂ ⊆ D₂ → (S₁ ∪ S₂) ∩ D₁ = S₁ := by
    intro S₁ S₂ h1 h2
    ext x
    simp only [Finset.mem_inter, Finset.mem_union]
    constructor
    · rintro ⟨hx1 | hx2, hxD1⟩
      · exact hx1
      · exact absurd (h2 hx2) (Finset.disjoint_left.1 hdisj hxD1)
    · intro hx1
      exact ⟨Or.inl hx1, h1 hx1⟩
  have hinter₂ : ∀ {S₁ S₂ : Finset α}, S₁ ⊆ D₁ → S₂ ⊆ D₂ → (S₁ ∪ S₂) ∩ D₂ = S₂ := by
    intro S₁ S₂ h1 h2
    ext x
    simp only [Finset.mem_inter, Finset.mem_union]
    constructor
    · rintro ⟨hx1 | hx2, hxD2⟩
      · exact absurd (h1 hx1) (Finset.disjoint_right.1 hdisj hxD2)
      · exact hx2
    · intro hx2
      exact ⟨Or.inr hx2, h2 hx2⟩
  symm
  rw [Finset.sum_sigma', Finset.sum_sigma']
  refine Finset.sum_bij'
    (fun q _ => q.1.2 ∪ q.2)
    (fun S _ => ⟨⟨(S ∩ D₁).card, S ∩ D₁⟩, S ∩ D₂⟩)
    ?_ ?_ ?_ ?_ ?_
  · intro q hq
    rw [Finset.mem_sigma, Finset.mem_sigma, Finset.mem_range,
      Finset.mem_powersetCard, Finset.mem_powersetCard] at hq
    rcases hq with ⟨⟨hkr, h1, h1c⟩, h2, h2c⟩
    rw [Finset.mem_powersetCard]
    refine ⟨hunion ▸ Finset.union_subset_union h1 h2, ?_⟩
    rw [Finset.card_union_of_disjoint (hdisj.mono h1 h2), h1c, h2c]
    omega
  · intro S hS
    rw [Finset.mem_powersetCard] at hS
    rcases hS with ⟨hSD, hSc⟩
    have hU : (S ∩ D₁) ∪ (S ∩ D₂) = S := by
      rw [← Finset.inter_union_distrib_left, hunion, Finset.inter_eq_left.2 hSD]
    have hD12 : Disjoint (S ∩ D₁) (S ∩ D₂) :=
      hdisj.mono Finset.inter_subset_right Finset.inter_subset_right
    have hsum : (S ∩ D₁).card + (S ∩ D₂).card = r := by
      rw [← Finset.card_union_of_disjoint hD12, hU, hSc]
    rw [Finset.mem_sigma, Finset.mem_sigma, Finset.mem_range,
      Finset.mem_powersetCard, Finset.mem_powersetCard]
    dsimp only
    refine ⟨⟨by omega, Finset.inter_subset_right, rfl⟩, Finset.inter_subset_right, by omega⟩
  · intro q hq
    rw [Finset.mem_sigma, Finset.mem_sigma, Finset.mem_range,
      Finset.mem_powersetCard, Finset.mem_powersetCard] at hq
    rcases q with ⟨⟨k, S₁⟩, S₂⟩
    dsimp only at hq ⊢
    rcases hq with ⟨⟨_, h1, h1c⟩, h2, _⟩
    simp only [hinter₁ h1 h2, hinter₂ h1 h2, h1c]
  · intro S hS
    rw [Finset.mem_powersetCard] at hS
    dsimp only
    rw [← Finset.inter_union_distrib_left, hunion, Finset.inter_eq_left.2 hS.1]
  · intro q hq
    rw [Finset.mem_sigma, Finset.mem_sigma, Finset.mem_powersetCard, Finset.mem_powersetCard] at hq
    rcases hq with ⟨⟨_, h1, _⟩, h2, _⟩
    rw [hinter₁ h1 h2, hinter₂ h1 h2]

/-- Weighted covariance inequality for a non-decreasing function `G` and a non-increasing function
`F` on a linearly ordered finite index set `I` with nonnegative weights `w`. -/
theorem weighted_anti_sum {ι : Type*} [LinearOrder ι] (I : Finset ι)
    (w G F : ι → ℝ) (hw : ∀ i ∈ I, 0 ≤ w i)
    (hG : ∀ i ∈ I, ∀ j ∈ I, i ≤ j → G i ≤ G j)
    (hF : ∀ i ∈ I, ∀ j ∈ I, i ≤ j → F j ≤ F i) :
    (∑ i ∈ I, w i) * (∑ i ∈ I, w i * (G i * F i)) ≤
      (∑ i ∈ I, w i * G i) * (∑ i ∈ I, w i * F i) := by
  have hnonneg : 0 ≤ ∑ i ∈ I, ∑ j ∈ I, w i * w j * (G i - G j) * (F j - F i) := by
    refine Finset.sum_nonneg fun i hi => Finset.sum_nonneg fun j hj => ?_
    have hw' : 0 ≤ w i * w j := mul_nonneg (hw i hi) (hw j hj)
    have hprod : 0 ≤ (G i - G j) * (F j - F i) := by
      rcases le_total i j with hij | hji
      · exact mul_nonneg_of_nonpos_of_nonpos
          (sub_nonpos.2 (hG i hi j hj hij)) (sub_nonpos.2 (hF i hi j hj hij))
      · exact mul_nonneg
          (sub_nonneg.2 (hG j hj i hi hji)) (sub_nonneg.2 (hF j hj i hi hji))
    rw [mul_assoc]
    exact mul_nonneg hw' hprod
  have hexpand : ∑ i ∈ I, ∑ j ∈ I, w i * w j * (G i - G j) * (F j - F i) =
      2 * ((∑ i ∈ I, w i * G i) * (∑ i ∈ I, w i * F i) -
        (∑ i ∈ I, w i) * (∑ i ∈ I, w i * (G i * F i))) := by
    have hterm : ∀ i j, w i * w j * (G i - G j) * (F j - F i) =
        (w i * G i) * (w j * F j) - (w i * (G i * F i)) * w j -
          w i * (w j * (G j * F j)) + (w i * F i) * (w j * G j) := fun i j => by ring
    simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      ← Finset.mul_sum, ← Finset.sum_mul]
    ring
  linarith

private theorem sum_powersetCard_eq_choose_mul_avgSub {α : Type*} [DecidableEq α]
    (E : Finset α) (m : ℕ) (φ : Finset α → ℝ) :
    ∑ S ∈ E.powersetCard m, φ S = (E.card.choose m : ℝ) * avgSub E m φ := by
  by_cases hm : m ≤ E.card
  · unfold avgSub
    have hc : (E.card.choose m : ℝ) ≠ 0 := by exact_mod_cast (Nat.choose_pos hm).ne'
    exact (mul_div_cancel₀ _ hc).symm
  · have hlt : E.card < m := by omega
    rw [Finset.powersetCard_eq_empty.2 hlt, Nat.choose_eq_zero_of_lt hlt]
    simp

/-- Negative association for uniform `r`-subsets holds unconditionally for every finite set `D`
and every `r : ℕ`. -/
theorem negAssocSample_all {α : Type*} [DecidableEq α] (D : Finset α) (r : ℕ) :
    NegAssocSample D r := by
  intro A B hAB g h hg hh hg_mono hh_mono
  by_cases hr : r ≤ D.card
  · set D₁ : Finset α := D ∩ A
    set D₂ : Finset α := D \ A
    have hdisj : Disjoint D₁ D₂ := by
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      exact (Finset.mem_sdiff.1 hx2).2 (Finset.mem_inter.1 hx1).2
    have hunion : D₁ ∪ D₂ = D := by
      ext x
      simp only [D₁, D₂, Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]
      tauto
    have hgD : ∀ S ∈ D.powersetCard r, g S = g (S ∩ D₁) := by
      intro S hS
      have hSD : S ⊆ D := (Finset.mem_powersetCard.1 hS).1
      rw [hg S]
      congr 1
      ext x
      simp only [D₁, Finset.mem_inter]
      exact ⟨fun ⟨hxS, hxA⟩ => ⟨hxS, hSD hxS, hxA⟩, fun ⟨hxS, _, hxA⟩ => ⟨hxS, hxA⟩⟩
    have hhD : ∀ S ∈ D.powersetCard r, h S = h (S ∩ D₂) := by
      intro S hS
      have hSD : S ⊆ D := (Finset.mem_powersetCard.1 hS).1
      rw [hh S, hh (S ∩ D₂)]
      congr 1
      ext x
      simp only [D₂, Finset.mem_inter, Finset.mem_sdiff]
      constructor
      · rintro ⟨hxS, hxB⟩
        exact ⟨⟨hxS, hSD hxS, Finset.disjoint_right.1 hAB hxB⟩, hxB⟩
      · rintro ⟨⟨hxS, _, _⟩, hxB⟩
        exact ⟨hxS, hxB⟩
    set w : ℕ → ℝ := fun k => (D₁.card.choose k : ℝ) * (D₂.card.choose (r - k) : ℝ)
    set G : ℕ → ℝ := fun k => avgSub D₁ k g
    set F : ℕ → ℝ := fun k => avgSub D₂ (r - k) h
    set I : Finset ℕ := (Finset.range (r + 1)).filter (fun k => k ≤ D₁.card ∧ r - k ≤ D₂.card)
    have hrestrict : ∀ ψ : ℕ → ℝ,
        ∑ k ∈ Finset.range (r + 1), w k * ψ k = ∑ k ∈ I, w k * ψ k := by
      intro ψ
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun k _ => ?_
      split_ifs with hk
      · rfl
      · have hw0 : w k = 0 := by
          dsimp only [w]
          by_cases h1 : k ≤ D₁.card
          · have h2 : D₂.card < r - k := by omega
            rw [Nat.choose_eq_zero_of_lt h2]
            simp
          · have h1' : D₁.card < k := by omega
            rw [Nat.choose_eq_zero_of_lt h1']
            simp
        simp [hw0]
    have hsum_w : ∑ k ∈ I, w k = (D.card.choose r : ℝ) := by
      have h1 := sum_powersetCard_partition hdisj hunion r (fun _ _ => (1 : ℝ))
      have hL : ∑ _S ∈ D.powersetCard r, (1 : ℝ) = (D.card.choose r : ℝ) := by
        rw [Finset.sum_const, Finset.card_powersetCard, nsmul_eq_mul, mul_one]
      have hR : ∑ k ∈ Finset.range (r + 1),
            ∑ _S₁ ∈ D₁.powersetCard k, ∑ _S₂ ∈ D₂.powersetCard (r - k), (1 : ℝ) =
          ∑ k ∈ Finset.range (r + 1), w k * 1 := by
        refine Finset.sum_congr rfl fun k _ => ?_
        simp only [Finset.sum_const, Finset.card_powersetCard, nsmul_eq_mul, mul_one, w]
      rw [hL, hR, hrestrict (fun _ => 1)] at h1
      simpa using h1.symm
    have hsum_gh : ∑ k ∈ I, w k * (G k * F k) = ∑ S ∈ D.powersetCard r, g S * h S := by
      have h0 : ∑ S ∈ D.powersetCard r, g S * h S =
          ∑ S ∈ D.powersetCard r, g (S ∩ D₁) * h (S ∩ D₂) :=
        Finset.sum_congr rfl fun S hS => by rw [hgD S hS, hhD S hS]
      rw [h0, sum_powersetCard_partition hdisj hunion r (fun S₁ S₂ => g S₁ * h S₂)]
      rw [← hrestrict (fun k => G k * F k)]
      refine Finset.sum_congr rfl fun k _ => ?_
      have hfac : ∑ S₁ ∈ D₁.powersetCard k, ∑ S₂ ∈ D₂.powersetCard (r - k), g S₁ * h S₂ =
          (∑ S₁ ∈ D₁.powersetCard k, g S₁) * (∑ S₂ ∈ D₂.powersetCard (r - k), h S₂) := by
        simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
      rw [hfac, sum_powersetCard_eq_choose_mul_avgSub, sum_powersetCard_eq_choose_mul_avgSub]
      dsimp only [w, G, F]
      ring
    have hsum_g : ∑ k ∈ I, w k * G k = ∑ S ∈ D.powersetCard r, g S := by
      have h0 : ∑ S ∈ D.powersetCard r, g S = ∑ S ∈ D.powersetCard r, g (S ∩ D₁) :=
        Finset.sum_congr rfl fun S hS => hgD S hS
      rw [h0, sum_powersetCard_partition hdisj hunion r (fun S₁ _ => g S₁)]
      rw [← hrestrict G]
      refine Finset.sum_congr rfl fun k _ => ?_
      have hfac : ∑ S₁ ∈ D₁.powersetCard k, ∑ _S₂ ∈ D₂.powersetCard (r - k), g S₁ =
          (∑ S₁ ∈ D₁.powersetCard k, g S₁) * (D₂.card.choose (r - k) : ℝ) := by
        simp only [Finset.sum_const, Finset.card_powersetCard, nsmul_eq_mul]
        rw [← Finset.mul_sum, mul_comm]
      rw [hfac, sum_powersetCard_eq_choose_mul_avgSub]
      dsimp only [w, G]
      ring
    have hsum_h : ∑ k ∈ I, w k * F k = ∑ S ∈ D.powersetCard r, h S := by
      have h0 : ∑ S ∈ D.powersetCard r, h S = ∑ S ∈ D.powersetCard r, h (S ∩ D₂) :=
        Finset.sum_congr rfl fun S hS => hhD S hS
      rw [h0, sum_powersetCard_partition hdisj hunion r (fun _ S₂ => h S₂)]
      rw [← hrestrict F]
      refine Finset.sum_congr rfl fun k _ => ?_
      have hfac : ∑ _S₁ ∈ D₁.powersetCard k, ∑ S₂ ∈ D₂.powersetCard (r - k), h S₂ =
          (D₁.card.choose k : ℝ) * (∑ S₂ ∈ D₂.powersetCard (r - k), h S₂) := by
        simp only [Finset.sum_const, Finset.card_powersetCard, nsmul_eq_mul]
      rw [hfac, sum_powersetCard_eq_choose_mul_avgSub]
      dsimp only [w, F]
      ring
    have hcov := weighted_anti_sum I w G F
      (fun k _ => mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
      (fun i hi j hj hij => avgSub_mono_card D₁ hg_mono hij (Finset.mem_filter.1 hj).2.1)
      (fun i hi j hj hij => avgSub_mono_card D₂ hh_mono (Nat.sub_le_sub_left hij r)
        (Finset.mem_filter.1 hi).2.2)
    rw [hsum_w, hsum_gh, hsum_g, hsum_h] at hcov
    have hc : (0 : ℝ) < (D.card.choose r : ℝ) := by exact_mod_cast Nat.choose_pos hr
    unfold avgSub
    rw [div_mul_div_comm, div_le_div_iff₀ hc (mul_pos hc hc)]
    have hL : (∑ S ∈ D.powersetCard r, g S * h S) *
          ((D.card.choose r : ℝ) * (D.card.choose r : ℝ)) =
        (D.card.choose r : ℝ) *
          ((D.card.choose r : ℝ) * (∑ S ∈ D.powersetCard r, g S * h S)) := by ring
    have hR : ((∑ S ∈ D.powersetCard r, g S) * (∑ S ∈ D.powersetCard r, h S)) *
          (D.card.choose r : ℝ) =
        (D.card.choose r : ℝ) *
          ((∑ S ∈ D.powersetCard r, g S) * (∑ S ∈ D.powersetCard r, h S)) := by ring
    rw [hL, hR]
    exact mul_le_mul_of_nonneg_left hcov hc.le
  · have hlt : D.card < r := by omega
    have hch0 : (D.card.choose r : ℝ) = 0 := by
      rw [Nat.choose_eq_zero_of_lt hlt, Nat.cast_zero]
    simp [avgSub, hch0]

/-- Specialization of `negAssocSample_all` to all subsets of `Finset.univ : Finset (Fin N)`. -/
theorem negAssocSample_univ (N : ℕ) :
    ∀ D ⊆ (Finset.univ : Finset (Fin N)), ∀ r, NegAssocSample D r :=
  fun D _ r => negAssocSample_all D r

end PartitionAndSum

end U02NV
