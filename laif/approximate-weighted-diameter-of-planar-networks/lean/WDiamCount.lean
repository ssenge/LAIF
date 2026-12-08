import Mathlib

/-!
# Counting single-crossing patterns

The count behind the nets of the approximate eccentricities of weighted planar networks
(Lemma 3 of the README). A pattern is a real function on the positions `Fin m`. Two patterns
cross at most once if the signs of their difference, with zeros removed, never read `+ - +`
or `- + -`. The level set of a pattern at scale `ρ` is the set of grid points `(i, y)` with
`y * ρ ≤ f i`, for `y` among `Y` levels.

* `not_shatters_of_card`: no three grid points are shattered by the level sets of a family
  of patterns that pairwise cross at most once.
* `vcDim_levelSets_le`: so the family of level sets has VC dimension at most 2.
* `card_levelSets_le`: and by the Sauer-Shelah lemma it has at most `1 + N + N(N-1)/2`
  members, with `N = m * Y`.
-/

namespace WDiamCount

open Finset

/-- The signs of `f - g`, with zeros removed, change at most once. -/
def SingleCrossing {m : ℕ} (f g : Fin m → ℝ) : Prop :=
  ¬ ∃ i j k : Fin m, i < j ∧ j < k ∧
    ((g i < f i ∧ f j < g j ∧ g k < f k) ∨ (f i < g i ∧ g j < f j ∧ f k < g k))

/-- The grid points `(i, y)` with `y * ρ ≤ f i`. -/
noncomputable def levelSet {m Y : ℕ} (ρ : ℝ) (f : Fin m → ℝ) : Finset (Fin m × Fin Y) := by
  classical exact univ.filter fun p => ((p.2 : ℕ) : ℝ) * ρ ≤ f p.1

theorem mem_levelSet {m Y : ℕ} (ρ : ℝ) (f : Fin m → ℝ) (p : Fin m × Fin Y) :
    p ∈ levelSet ρ f ↔ ((p.2 : ℕ) : ℝ) * ρ ≤ f p.1 := by
  classical
  unfold levelSet
  simp

variable {V : Type*} {m Y : ℕ}

private theorem mem_iff_of_inter {α : Type*} [DecidableEq α] {s u t : Finset α} {x : α}
    (h : s ∩ u = t) (hx : x ∈ s) : x ∈ u ↔ x ∈ t := by
  rw [← h]; simp [hx]

/-- A shattered set has no two points at the same position. -/
theorem fst_injOn_of_shatters (ρ : ℝ) (hρ : 0 ≤ ρ) (g : V → Fin m → ℝ) (S : Finset V)
    (s : Finset (Fin m × Fin Y))
    (hs : (S.image fun v => levelSet (Y := Y) ρ (g v)).Shatters s) :
    Set.InjOn Prod.fst (s : Set (Fin m × Fin Y)) := by
  intro p hp q hq hpq
  by_contra hne
  rcases lt_or_gt_of_ne (show p.2 ≠ q.2 from fun h => hne (Prod.ext hpq h)) with hlt | hlt
  · -- a member with `q` but not `p`
    obtain ⟨u, hu, hsu⟩ := hs (show ({q} : Finset _) ⊆ s by simpa using hq)
    obtain ⟨v, -, rfl⟩ := mem_image.1 hu
    have hqv := (mem_iff_of_inter hsu hq).2 (mem_singleton_self q)
    have hpv : p ∉ levelSet ρ (g v) := fun h =>
      hne ((mem_singleton.1 ((mem_iff_of_inter hsu hp).1 h)))
    rw [mem_levelSet] at hqv hpv
    rw [← hpq] at hqv
    have : ((p.2 : ℕ) : ℝ) ≤ ((q.2 : ℕ) : ℝ) := by exact_mod_cast hlt.le
    exact hpv (le_trans (mul_le_mul_of_nonneg_right this hρ) hqv)
  · obtain ⟨u, hu, hsu⟩ := hs (show ({p} : Finset _) ⊆ s by simpa using hp)
    obtain ⟨v, -, rfl⟩ := mem_image.1 hu
    have hpv := (mem_iff_of_inter hsu hp).2 (mem_singleton_self p)
    have hqv : q ∉ levelSet ρ (g v) := fun h =>
      hne ((mem_singleton.1 ((mem_iff_of_inter hsu hq).1 h)).symm)
    rw [mem_levelSet] at hqv hpv
    rw [hpq] at hpv
    have : ((q.2 : ℕ) : ℝ) ≤ ((p.2 : ℕ) : ℝ) := by exact_mod_cast hlt.le
    exact hqv (le_trans (mul_le_mul_of_nonneg_right this hρ) hpv)

/-- Three points at increasing positions are never shattered. -/
theorem not_shatters_increasing (ρ : ℝ) (g : V → Fin m → ℝ) (S : Finset V)
    (hsc : ∀ u ∈ S, ∀ v ∈ S, SingleCrossing (g u) (g v))
    (s : Finset (Fin m × Fin Y))
    (hs : (S.image fun v => levelSet (Y := Y) ρ (g v)).Shatters s)
    (p q r : Fin m × Fin Y) (hp : p ∈ s) (hq : q ∈ s) (hr : r ∈ s)
    (h1 : p.1 < q.1) (h2 : q.1 < r.1) : False := by
  have hpq : p ≠ q := fun h => h1.ne (congrArg Prod.fst h)
  have hqr : q ≠ r := fun h => h2.ne (congrArg Prod.fst h)
  have hpr : p ≠ r := fun h => (h1.trans h2).ne (congrArg Prod.fst h)
  obtain ⟨u, hu, hsu⟩ := hs (show ({p, r} : Finset _) ⊆ s by
    intro x hx; simp only [mem_insert, mem_singleton] at hx; rcases hx with rfl | rfl <;> assumption)
  obtain ⟨a, ha, rfl⟩ := mem_image.1 hu
  obtain ⟨w, hw, hsw⟩ := hs (show ({q} : Finset _) ⊆ s by simpa using hq)
  obtain ⟨b, hb, rfl⟩ := mem_image.1 hw
  have ap := (mem_iff_of_inter hsu hp).2 (by simp)
  have ar := (mem_iff_of_inter hsu hr).2 (by simp)
  have aq : q ∉ levelSet ρ (g a) := fun h => by
    have := (mem_iff_of_inter hsu hq).1 h
    simp only [mem_insert, mem_singleton] at this
    rcases this with h' | h'
    · exact hpq h'.symm
    · exact hqr h'
  have bq := (mem_iff_of_inter hsw hq).2 (mem_singleton_self q)
  have bp : p ∉ levelSet ρ (g b) := fun h => hpq (mem_singleton.1 ((mem_iff_of_inter hsw hp).1 h))
  have br : r ∉ levelSet ρ (g b) := fun h => hqr (mem_singleton.1 ((mem_iff_of_inter hsw hr).1 h)).symm
  rw [mem_levelSet] at ap ar aq bq bp br
  push Not at aq bp br
  exact hsc a ha b hb ⟨p.1, q.1, r.1, h1, h2,
    Or.inl ⟨bp.trans_le ap, aq.trans_le bq, br.trans_le ar⟩⟩

/-- No three grid points are shattered by the level sets of a single-crossing family. -/
theorem not_shatters_of_card (ρ : ℝ) (hρ : 0 ≤ ρ) (g : V → Fin m → ℝ) (S : Finset V)
    (hsc : ∀ u ∈ S, ∀ v ∈ S, SingleCrossing (g u) (g v))
    (s : Finset (Fin m × Fin Y))
    (hs : (S.image fun v => levelSet (Y := Y) ρ (g v)).Shatters s) : s.card ≤ 2 := by
  classical
  by_contra hcard
  push Not at hcard
  obtain ⟨t, hts, htc⟩ := exists_subset_card_eq (show 3 ≤ s.card by omega)
  have ht := hs.mono_right hts
  have hinj := fst_injOn_of_shatters ρ hρ g S t ht
  obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := card_eq_three.1 htc
  have ha : a ∈ ({a, b, c} : Finset _) := by simp
  have hb : b ∈ ({a, b, c} : Finset _) := by simp
  have hc : c ∈ ({a, b, c} : Finset _) := by simp
  have nab : a.1 ≠ b.1 := fun h => hab (hinj (by simp) (by simp) h)
  have nac : a.1 ≠ c.1 := fun h => hac (hinj (by simp) (by simp) h)
  have nbc : b.1 ≠ c.1 := fun h => hbc (hinj (by simp) (by simp) h)
  have key := not_shatters_increasing ρ g S hsc _ ht
  rcases lt_or_gt_of_ne nab with h1 | h1 <;> rcases lt_or_gt_of_ne nac with h2 | h2 <;>
    rcases lt_or_gt_of_ne nbc with h3 | h3
  · exact key a b c ha hb hc h1 h3
  · exact key a c b ha hc hb h2 h3
  · exact absurd (h1.trans h3) (not_lt.2 h2.le)
  · exact key c a b hc ha hb h2 h1
  · exact key b a c hb ha hc h1 h2
  · exact absurd (h3.trans h1) (not_lt.2 h2.le)
  · exact key b c a hb hc ha h3 h2
  · exact key c b a hc hb ha h3 h1

/-- The level sets of a single-crossing family have VC dimension at most 2. -/
theorem vcDim_levelSets_le (ρ : ℝ) (hρ : 0 ≤ ρ) (g : V → Fin m → ℝ) (S : Finset V)
    (hsc : ∀ u ∈ S, ∀ v ∈ S, SingleCrossing (g u) (g v)) :
    (S.image fun v => levelSet (Y := Y) ρ (g v)).vcDim ≤ 2 := by
  unfold vcDim
  exact Finset.sup_le fun s hs => not_shatters_of_card ρ hρ g S hsc s (mem_shatterer.1 hs)

/-- **Lemma 3 (count).** A single-crossing family has at most `1 + N + N(N-1)/2` distinct
level sets on the grid of `m` positions and `Y` levels, `N = m * Y`. -/
theorem card_levelSets_le (ρ : ℝ) (hρ : 0 ≤ ρ) (g : V → Fin m → ℝ) (S : Finset V)
    (hsc : ∀ u ∈ S, ∀ v ∈ S, SingleCrossing (g u) (g v)) :
    (S.image fun v => levelSet (Y := Y) ρ (g v)).card ≤ 1 + m * Y + (m * Y).choose 2 := by
  classical
  set 𝒜 := S.image fun v => levelSet (Y := Y) ρ (g v)
  have h1 := card_le_card_shatterer 𝒜
  have h2 := card_shatterer_le_sum_vcDim (𝒜 := 𝒜)
  have h3 : ∑ k ∈ Iic 𝒜.vcDim, (Fintype.card (Fin m × Fin Y)).choose k ≤
      ∑ k ∈ Iic 2, (Fintype.card (Fin m × Fin Y)).choose k :=
    sum_le_sum_of_subset (Iic_subset_Iic.2 (vcDim_levelSets_le ρ hρ g S hsc))
  have h4 : ∑ k ∈ Iic 2, (m * Y).choose k = 1 + m * Y + (m * Y).choose 2 := by
    rw [show (Iic 2 : Finset ℕ) = {0, 1, 2} by decide]
    simp [Nat.choose_one_right]
    omega
  simp only [Fintype.card_prod, Fintype.card_fin] at h2 h3
  omega

/-- The hypotheses can hold with two distinct level sets: the conclusion is about a real
family. -/
theorem card_levelSets_le_nonvacuous :
    ∃ (S : Finset (Fin 2)) (g : Fin 2 → Fin 1 → ℝ),
      (∀ u ∈ S, ∀ v ∈ S, SingleCrossing (g u) (g v)) ∧
      2 ≤ (S.image fun v => levelSet (m := 1) (Y := 2) 1 (g v)).card := by
  refine ⟨univ, fun v _ => (v : ℝ), ?_, ?_⟩
  · intro u _ v _ ⟨i, j, k, hij, hjk, _⟩
    have := i.isLt; have := j.isLt; have := k.isLt
    have : i.val < j.val := hij; have : j.val < k.val := hjk
    omega
  · have hne : levelSet (m := 1) (Y := 2) (1 : ℝ) (fun _ => ((0 : Fin 2) : ℝ)) ≠
        levelSet (m := 1) (Y := 2) 1 (fun _ => ((1 : Fin 2) : ℝ)) := by
      intro h
      have hm : ((0 : Fin 1), (1 : Fin 2)) ∈ levelSet (m := 1) (Y := 2) (1 : ℝ)
          (fun _ => ((1 : Fin 2) : ℝ)) := by
        rw [mem_levelSet]; norm_num
      rw [← h, mem_levelSet] at hm
      norm_num at hm
    have hsub : ({levelSet (m := 1) (Y := 2) (1 : ℝ) (fun _ => ((0 : Fin 2) : ℝ)),
        levelSet (m := 1) (Y := 2) 1 (fun _ => ((1 : Fin 2) : ℝ))} : Finset _) ⊆
        (univ.image fun v : Fin 2 => levelSet (m := 1) (Y := 2) (1 : ℝ) (fun _ => (v : ℝ))) := by
      intro x hx
      simp only [mem_insert, mem_singleton] at hx
      rcases hx with rfl | rfl
      · exact mem_image.2 ⟨0, mem_univ _, rfl⟩
      · exact mem_image.2 ⟨1, mem_univ _, rfl⟩
    calc 2 = ({levelSet (m := 1) (Y := 2) (1 : ℝ) (fun _ => ((0 : Fin 2) : ℝ)),
          levelSet (m := 1) (Y := 2) 1 (fun _ => ((1 : Fin 2) : ℝ))} : Finset _).card := by
          rw [card_pair hne]
      _ ≤ _ := card_le_card hsub

/-- Without the single-crossing hypothesis the bound fails: on a grid with `N = 3` points
(three positions, one level) the patterns with values `0` and `-1` have all `8` subsets as
level sets, more than `1 + 3 + 3`. -/
theorem card_bound_needs_crossing :
    ∃ (S : Finset (Finset (Fin 3 × Fin 1))) (g : Finset (Fin 3 × Fin 1) → Fin 3 → ℝ),
      1 + 3 * 1 + (3 * 1).choose 2 < (S.image fun v => levelSet (Y := 1) 1 (g v)).card := by
  classical
  refine ⟨univ, fun A i => if (i, (0 : Fin 1)) ∈ A then 0 else -1, ?_⟩
  have h : (univ.image fun A : Finset (Fin 3 × Fin 1) => levelSet (Y := 1) (1 : ℝ)
      (fun i => if (i, (0 : Fin 1)) ∈ A then (0 : ℝ) else -1)) = univ := by
    ext B
    simp only [mem_image, mem_univ, true_and, iff_true]
    refine ⟨B, ?_⟩
    ext p
    rw [mem_levelSet]
    obtain ⟨i, y⟩ := p
    have hy : y = 0 := Subsingleton.elim _ _
    subst hy
    by_cases hB : (i, (0 : Fin 1)) ∈ B <;> norm_num [hB]
  rw [h]
  simp [Finset.card_univ, Fintype.card_finset]

/-- A common shift keeps the single crossing. -/
theorem singleCrossing_shift {f g : Fin m → ℝ} (c : ℝ) (h : SingleCrossing f g) :
    SingleCrossing (fun i => f i - c) (fun i => g i - c) := by
  intro ⟨i, j, k, hij, hjk, hh⟩
  apply h
  refine ⟨i, j, k, hij, hjk, ?_⟩
  simp only [sub_lt_sub_iff_right] at hh
  exact hh

/-- For values in `[0, Yρ)`, equal level sets give equal floors. -/
theorem floor_eq_of_levelSet_eq {ρ : ℝ} (hρ : 0 < ρ) {f g : Fin m → ℝ}
    (hf : ∀ i, 0 ≤ f i ∧ f i < Y * ρ) (hg : ∀ i, 0 ≤ g i ∧ g i < Y * ρ)
    (h : levelSet (Y := Y) ρ f = levelSet (Y := Y) ρ g) (i : Fin m) :
    ⌊f i / ρ⌋ = ⌊g i / ρ⌋ := by
  have key : ∀ f g : Fin m → ℝ, (∀ i, 0 ≤ f i ∧ f i < Y * ρ) →
      levelSet (Y := Y) ρ f = levelSet (Y := Y) ρ g → ⌊f i / ρ⌋ ≤ ⌊g i / ρ⌋ := by
    intro f g hf h
    set k := ⌊f i / ρ⌋ with hk
    have h0 : 0 ≤ k := Int.floor_nonneg.2 (div_nonneg (hf i).1 hρ.le)
    have hlt : k < Y := by
      rw [hk, Int.floor_lt]; push_cast
      rw [div_lt_iff₀ hρ]; exact (hf i).2
    have hkf : (k : ℝ) * ρ ≤ f i := by
      have := Int.floor_le (f i / ρ); rw [← hk] at this
      rwa [le_div_iff₀ hρ] at this
    have hy : k.toNat < Y := by omega
    have hmem : (i, (⟨k.toNat, hy⟩ : Fin Y)) ∈ levelSet (Y := Y) ρ f := by
      rw [mem_levelSet]
      have : ((k.toNat : ℕ) : ℝ) = (k : ℝ) := by exact_mod_cast Int.toNat_of_nonneg h0
      simpa [this] using hkf
    rw [h, mem_levelSet] at hmem
    have : ((k.toNat : ℕ) : ℝ) = (k : ℝ) := by exact_mod_cast Int.toNat_of_nonneg h0
    simp only [this] at hmem
    exact Int.le_floor.2 (by rw [le_div_iff₀ hρ]; exact hmem)
  exact le_antisymm (key f g hf h) (key g f hg h.symm)

/-- **Lemma 3.** Patterns `g v` that pairwise cross at most once and whose rounded values
`⌊g v i / ρ⌋` lie in `[a, a + Y)` give at most `1 + N + N(N-1)/2` distinct rounded vectors,
`N = mY`. -/
theorem card_rounded_le [DecidableEq V] {ρ : ℝ} (hρ : 0 < ρ) (a : ℤ) (g : V → Fin m → ℝ)
    (S : Finset V) (hsc : ∀ u ∈ S, ∀ v ∈ S, SingleCrossing (g u) (g v))
    (hrange : ∀ v ∈ S, ∀ i, a ≤ ⌊g v i / ρ⌋ ∧ ⌊g v i / ρ⌋ < a + Y) :
    (S.image fun v => fun i => ⌊g v i / ρ⌋).card ≤ 1 + m * Y + (m * Y).choose 2 := by
  classical
  set f : V → Fin m → ℝ := fun v i => g v i - a * ρ with hfdef
  have hfl : ∀ v i, ⌊g v i / ρ⌋ = ⌊f v i / ρ⌋ + a := by
    intro v i
    have : g v i / ρ = f v i / ρ + a := by
      simp only [hfdef]; field_simp; ring
    rw [this, Int.floor_add_intCast]
  have hfr : ∀ v ∈ S, ∀ i, 0 ≤ f v i ∧ f v i < Y * ρ := by
    intro v hv i
    obtain ⟨h1, h2⟩ := hrange v hv i
    rw [hfl] at h1 h2
    have h1' : 0 ≤ ⌊f v i / ρ⌋ := by omega
    have h2' : ⌊f v i / ρ⌋ < Y := by omega
    constructor
    · have := Int.floor_nonneg.1 h1'
      exact (div_nonneg_iff.1 this).elim (fun h => h.1) (fun h => absurd h.2 (not_le.2 hρ))
    · have := Int.floor_lt.1 h2'
      push_cast at this
      rwa [div_lt_iff₀ hρ] at this
  set A := fun v => levelSet (Y := Y) ρ (f v)
  set r := fun v => fun i => ⌊g v i / ρ⌋
  have hdet : ∀ u ∈ S, ∀ v ∈ S, A u = A v → r u = r v := by
    intro u hu v hv h
    funext i
    simp only [r, hfl, floor_eq_of_levelSet_eq hρ (hfr u hu) (hfr v hv) h i]
  have hpair : ((S.image fun v => (A v, r v)).image Prod.fst) = S.image A := by
    rw [image_image]; rfl
  have hinj : Set.InjOn Prod.fst ((S.image fun v => (A v, r v) : Finset _) : Set (Finset (Fin m × Fin Y) × (Fin m → ℤ))) := by
    intro x hx y hy hxy
    simp only [coe_image, Set.mem_image, mem_coe] at hx hy
    obtain ⟨u, hu, rfl⟩ := hx
    obtain ⟨v, hv, rfl⟩ := hy
    simp only at hxy
    simp [hxy, hdet u hu v hv hxy]
  calc (S.image r).card = ((S.image fun v => (A v, r v)).image Prod.snd).card := by
        rw [image_image]; rfl
    _ ≤ (S.image fun v => (A v, r v)).card := card_image_le
    _ = (S.image A).card := by rw [← hpair, card_image_of_injOn hinj]
    _ ≤ 1 + m * Y + (m * Y).choose 2 :=
        card_levelSets_le ρ hρ.le f S (fun u hu v hv => singleCrossing_shift _ (hsc u hu v hv))

/-- The hypotheses of `card_rounded_le` hold for two patterns on three positions, where the
crossing condition is not automatic, with different rounded vectors in `[0, 2)`. -/
theorem card_rounded_le_nonvacuous :
    ∃ (S : Finset (Fin 2)) (g : Fin 2 → Fin 3 → ℝ),
      (∀ u ∈ S, ∀ v ∈ S, SingleCrossing (g u) (g v)) ∧
      (∀ v ∈ S, ∀ i, (0 : ℤ) ≤ ⌊g v i / 1⌋ ∧ ⌊g v i / 1⌋ < 0 + (2 : ℕ)) ∧
      2 ≤ (S.image fun v => fun i => ⌊g v i / 1⌋).card := by
  refine ⟨univ, fun v i => ((v.val * min i.val 1 : ℕ) : ℝ), ?_, ?_, ?_⟩
  · intro u _ v _ ⟨i, j, k, hij, hjk, h⟩
    have hij' : i.val < j.val := hij
    have hjk' : j.val < k.val := hjk
    have hk3 : k.val < 3 := k.isLt
    have hi : i = 0 := Fin.ext (by simp; omega)
    have hj : j = 1 := Fin.ext (by simp; omega)
    have hk : k = 2 := Fin.ext (by simp; omega)
    subst hi hj hk
    fin_cases u <;> fin_cases v <;> norm_num at h
  · intro v _ i
    fin_cases v <;> fin_cases i <;> norm_num
  · have h0 : (fun i : Fin 3 => ⌊((((0 : Fin 2).val * min i.val 1 : ℕ) : ℝ)) / 1⌋) ∈
        (univ.image fun v : Fin 2 => fun i : Fin 3 => ⌊(((v.val * min i.val 1 : ℕ) : ℝ)) / 1⌋) :=
      mem_image_of_mem _ (mem_univ 0)
    have h1 : (fun i : Fin 3 => ⌊((((1 : Fin 2).val * min i.val 1 : ℕ) : ℝ)) / 1⌋) ∈
        (univ.image fun v : Fin 2 => fun i : Fin 3 => ⌊(((v.val * min i.val 1 : ℕ) : ℝ)) / 1⌋) :=
      mem_image_of_mem _ (mem_univ 1)
    have hne : (fun i : Fin 3 => ⌊((((0 : Fin 2).val * min i.val 1 : ℕ) : ℝ)) / 1⌋) ≠
        (fun i : Fin 3 => ⌊((((1 : Fin 2).val * min i.val 1 : ℕ) : ℝ)) / 1⌋) := by
      intro h; have := congrFun h 1; norm_num at this
    calc 2 = ({_, _} : Finset (Fin 3 → ℤ)).card := (card_pair hne).symm
      _ ≤ _ := card_le_card (by
          intro x hx; simp only [mem_insert, mem_singleton] at hx
          rcases hx with rfl | rfl <;> assumption)

/-- **Range.** Values in `[-L/2, L/2]` with `L ≥ 0` round into `Y` consecutive integers,
`Y ≤ L/ρ + 2`. -/
theorem floor_range (ρ L : ℝ) (hρ : 0 < ρ) (hL : 0 ≤ L) :
    ∃ (a : ℤ) (Y : ℕ), (Y : ℝ) ≤ L / ρ + 2 ∧
      ∀ x : ℝ, |x| ≤ L / 2 → a ≤ ⌊x / ρ⌋ ∧ ⌊x / ρ⌋ < a + Y := by
  set a := ⌊-L / (2 * ρ)⌋
  set b := ⌊L / (2 * ρ)⌋
  have hab : a ≤ b := Int.floor_le_floor (by
    apply div_le_div_of_nonneg_right _ (by positivity); linarith)
  refine ⟨a, (b - a + 1).toNat, ?_, ?_⟩
  · have h1 : ((b - a + 1).toNat : ℝ) = ((b - a + 1 : ℤ) : ℝ) := by
      exact_mod_cast Int.toNat_of_nonneg (by omega)
    rw [h1]; push_cast
    have hb : (b : ℝ) ≤ L / (2 * ρ) := Int.floor_le _
    have ha : -L / (2 * ρ) - 1 < (a : ℝ) := Int.sub_one_lt_floor _
    have : L / (2 * ρ) - (-L / (2 * ρ)) = L / ρ := by field_simp; ring
    linarith
  · intro x hx
    obtain ⟨hx1, hx2⟩ := abs_le.1 hx
    have hlo : -L / (2 * ρ) ≤ x / ρ := by
      rw [div_le_div_iff₀ (by positivity) hρ]; nlinarith
    have hhi : x / ρ ≤ L / (2 * ρ) := by
      rw [div_le_div_iff₀ hρ (by positivity)]; nlinarith
    have h1 := Int.floor_le_floor hlo
    have h2 := Int.floor_le_floor hhi
    have h3 : ((b - a + 1).toNat : ℤ) = b - a + 1 := Int.toNat_of_nonneg (by omega)
    constructor
    · exact h1
    · rw [h3]; omega

/-- **Lemma 3 from (F2).** If the patterns pairwise cross at most once and all values lie in
`[-L/2, L/2]`, the rounded vectors take at most `1 + N + N(N-1)/2` values with `N = mY`
for some `Y ≤ L/ρ + 2`. -/
theorem card_rounded_le_of_abs [DecidableEq V] {ρ L : ℝ} (hρ : 0 < ρ) (hL : 0 ≤ L)
    (g : V → Fin m → ℝ) (S : Finset V) (hsc : ∀ u ∈ S, ∀ v ∈ S, SingleCrossing (g u) (g v))
    (habs : ∀ v ∈ S, ∀ i, |g v i| ≤ L / 2) :
    ∃ Y : ℕ, (Y : ℝ) ≤ L / ρ + 2 ∧
      (S.image fun v => fun i => ⌊g v i / ρ⌋).card ≤ 1 + m * Y + (m * Y).choose 2 := by
  obtain ⟨a, Y, hY, hr⟩ := floor_range ρ L hρ hL
  exact ⟨Y, hY, card_rounded_le (Y := Y) hρ a g S hsc fun v hv i => hr _ (habs v hv i)⟩

end WDiamCount
