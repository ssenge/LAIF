import CollListG.Good

/-!
# Invariants of the run

The remaining domain `D` is a union of classes of the initial domain `D₀` (a saturated subset); the list `out` holds
classes of `D₀` with all their preimages; every class of `D₀` is in `out` or still has at least two elements in `D`;
no value in `out` occurs in `D`; and a finished run has no class left.
-/

namespace CollListG

open QueryModel QueryModel.Prog CollList CollListMain
open scoped ENNReal

variable {α β : Type} [DecidableEq α] [DecidableEq β]

/-- The invariant of a state, for the initial domain `D₀`. -/
structure SatInv (f : α → β) (D₀ : Finset α) (y : St α β) : Prop where
  sub : y.D ⊆ D₀
  sat : ∀ x ∈ y.D, ∀ x' ∈ D₀, f x' = f x → x' ∈ y.D
  outT : ∀ p ∈ y.out, p ∈ table D₀ f
  comp : ∀ u ∈ classes D₀ f, (∃ p ∈ y.out, p.1 = u) ∨ u ∈ classes y.D f
  disj : ∀ p ∈ y.out, ∀ x ∈ y.D, f x ≠ p.1
  fin : y.fin = true → classes y.D f = ∅

theorem mem_classes_iff {D : Finset α} {f : α → β} {u : β} :
    u ∈ classes D f ↔ (∃ x ∈ D, f x = u) ∧ 2 ≤ (cls D f u).card := by
  simp only [classes, Finset.mem_filter, Finset.mem_image, cls]

theorem mem_cls {D : Finset α} {f : α → β} {u : β} {x : α} : x ∈ cls D f u ↔ x ∈ D ∧ f x = u := by
  simp [cls]

theorem cls_eq_of_sat {f : α → β} {D₀ : Finset α} {y : St α β} (h : SatInv f D₀ y) {x : α} (hx : x ∈ y.D) :
    cls y.D f (f x) = cls D₀ f (f x) := by
  ext z
  rw [mem_cls, mem_cls]
  constructor
  · rintro ⟨hz, hf⟩; exact ⟨h.sub hz, hf⟩
  · rintro ⟨hz, hf⟩; exact ⟨h.sat x hx z hz hf, hf⟩

theorem classes_sub {f : α → β} {D₀ : Finset α} {y : St α β} (h : SatInv f D₀ y) {u : β}
    (hu : u ∈ classes y.D f) : u ∈ classes D₀ f ∧ cls y.D f u = cls D₀ f u := by
  obtain ⟨⟨x, hx, rfl⟩, h2⟩ := mem_classes_iff.1 hu
  have he := cls_eq_of_sat h hx
  refine ⟨mem_classes_iff.2 ⟨⟨x, h.sub hx, rfl⟩, ?_⟩, he⟩
  rw [← he]; exact h2

theorem table_sub {f : α → β} {D₀ : Finset α} {y : St α β} (h : SatInv f D₀ y) :
    table y.D f ⊆ table D₀ f := by
  intro p hp
  simp only [table, Finset.mem_image] at hp ⊢
  obtain ⟨u, hu, rfl⟩ := hp
  obtain ⟨hu0, he⟩ := classes_sub h hu
  exact ⟨u, hu0, by rw [he]⟩

/-- A finished state of the invariant has listed exactly the classes of `D₀`. -/
theorem out_eq_of_fin {f : α → β} {D₀ : Finset α} {y : St α β} (h : SatInv f D₀ y) (hf : y.fin = true) :
    y.out = table D₀ f := by
  have hc := h.fin hf
  ext p
  constructor
  · exact h.outT p
  · intro hp
    simp only [table, Finset.mem_image] at hp
    obtain ⟨u, hu, rfl⟩ := hp
    rcases h.comp u hu with ⟨q, hq, hq1⟩ | hu'
    · have := h.outT q hq
      simp only [table, Finset.mem_image] at this
      obtain ⟨v, hv, rfl⟩ := this
      simp only at hq1
      subst hq1
      exact hq
    · rw [hc] at hu'; simp at hu'

theorem satInv_init (f : α → β) (D₀ : Finset α) : SatInv f D₀ (St.init D₀ : St α β) :=
  { sub := fun _ h => h
    sat := fun x _ x' hx' _ => hx'
    outT := fun p hp => by simp [St.init] at hp
    comp := fun u hu => Or.inr hu
    disj := fun p hp => by simp [St.init] at hp
    fin := fun h => by simp [St.init] at h }

/-- A scan of the remaining domain preserves the invariant. -/
theorem satInv_scan {f : α → β} {D₀ : Finset α} {y : St α β} (h : SatInv f D₀ y) :
    SatInv f D₀ (⟨∅, y.out ∪ table y.D f, true⟩ : St α β) := by
  refine ⟨Finset.empty_subset _, fun x hx => by simp at hx, ?_, ?_, fun p _ x hx => by simp at hx, ?_⟩
  · intro p hp
    rcases Finset.mem_union.1 hp with hp | hp
    · exact h.outT p hp
    · exact table_sub h hp
  · intro u hu
    rcases h.comp u hu with ⟨q, hq, hq1⟩ | hu'
    · exact Or.inl ⟨q, Finset.mem_union_left _ hq, hq1⟩
    · refine Or.inl ⟨(u, cls y.D f u), Finset.mem_union_right _ ?_, rfl⟩
      simp only [table, Finset.mem_image]
      exact ⟨u, hu', rfl⟩
  · intro _; simp [classes]

section Update

variable {f : α → β} {D₀ : Finset α} {y : St α β}

/-- The state after a find: the classes of the extracted values are listed and removed. -/
noncomputable def stepState (f : α → β) (y : St α β) (X : Finset α) : St α β :=
  ⟨y.D \ (groverAns y.D f (X.image f)).biUnion Prod.snd, y.out ∪ groverAns y.D f (X.image f), false⟩

theorem mem_removed {X : Finset α} {x : α} :
    x ∈ (groverAns y.D f (X.image f)).biUnion Prod.snd ↔ x ∈ y.D ∧ f x ∈ X.image f := by
  simp only [groverAns, Finset.mem_biUnion, Finset.mem_image]
  constructor
  · rintro ⟨p, ⟨u, hu, rfl⟩, hx⟩
    rw [mem_cls] at hx
    exact ⟨hx.1, by rw [hx.2]; exact hu⟩
  · rintro ⟨hx, hfx⟩
    exact ⟨_, ⟨f x, hfx, rfl⟩, mem_cls.2 ⟨hx, rfl⟩⟩

theorem mem_stepD {X : Finset α} {x : α} : x ∈ (stepState f y X).D ↔ x ∈ y.D ∧ f x ∉ X.image f := by
  simp only [stepState, Finset.mem_sdiff, mem_removed]
  tauto

theorem X_classes {s : ℕ} {X : Finset α} (hX : Sound f y.D s X) : X.image f ⊆ classes y.D f := by
  intro u hu
  obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hu
  obtain ⟨y', hy', hne, hf⟩ := hX.2.1.2 x hx
  rw [mem_classes_iff]
  refine ⟨⟨x, hX.1 hx, rfl⟩, ?_⟩
  have h2 : ({x, y'} : Finset α) ⊆ cls y.D f (f x) := by
    intro z hz
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl
    · exact mem_cls.2 ⟨hX.1 hx, rfl⟩
    · exact mem_cls.2 ⟨hX.1 hy', hf⟩
  have := Finset.card_le_card h2
  rw [Finset.card_pair hne.symm] at this
  exact this

theorem stepState_inv {s : ℕ} {X : Finset α} (h : SatInv f D₀ y) (hX : Sound f y.D s X) :
    SatInv f D₀ (stepState f y X) := by
  have hU := X_classes hX
  refine ⟨?_, ?_, ?_, ?_, ?_, fun h => by simp [stepState] at h⟩
  · intro x hx; exact h.sub (mem_stepD.1 hx).1
  · intro x hx x' hx' hf
    obtain ⟨hx1, hx2⟩ := mem_stepD.1 hx
    exact mem_stepD.2 ⟨h.sat x hx1 x' hx' hf, by rw [hf]; exact hx2⟩
  · intro p hp
    rcases Finset.mem_union.1 hp with hp | hp
    · exact h.outT p hp
    · unfold groverAns at hp
      obtain ⟨u, hu, rfl⟩ := Finset.mem_image.1 hp
      obtain ⟨hu0, he⟩ := classes_sub h (hU hu)
      simp only [table, Finset.mem_image]
      exact ⟨u, hu0, by rw [he]⟩
  · intro u hu
    rcases h.comp u hu with ⟨q, hq, hq1⟩ | hu'
    · exact Or.inl ⟨q, Finset.mem_union_left _ hq, hq1⟩
    · by_cases huU : u ∈ X.image f
      · exact Or.inl ⟨(u, cls y.D f u), Finset.mem_union_right _
          (by unfold groverAns; exact Finset.mem_image.2 ⟨u, huU, rfl⟩), rfl⟩
      · right
        obtain ⟨⟨x, hx, rfl⟩, h2⟩ := mem_classes_iff.1 hu'
        refine mem_classes_iff.2 ⟨⟨x, mem_stepD.2 ⟨hx, huU⟩, rfl⟩, ?_⟩
        refine le_trans h2 (Finset.card_le_card fun z hz => ?_)
        rw [mem_cls] at hz ⊢
        exact ⟨mem_stepD.2 ⟨hz.1, by rw [hz.2]; exact huU⟩, hz.2⟩
  · intro p hp x hx
    obtain ⟨hx1, hx2⟩ := mem_stepD.1 hx
    rcases Finset.mem_union.1 hp with hp | hp
    · exact h.disj p hp x hx1
    · unfold groverAns at hp
      obtain ⟨u, hu, rfl⟩ := Finset.mem_image.1 hp
      intro hxu
      exact hx2 (by simpa [hxu] using hu)

theorem stepState_out_card {s : ℕ} {X : Finset α} (h : SatInv f D₀ y) (hX : Sound f y.D s X) :
    y.out.card + 1 ≤ (stepState f y X).out.card := by
  have hU := X_classes hX
  have hne : (X.image f).Nonempty := (hX.2.1.1).image f
  have hdisj : Disjoint y.out (groverAns y.D f (X.image f)) := by
    rw [Finset.disjoint_left]
    intro p hp hp'
    unfold groverAns at hp'
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.1 hp'
    obtain ⟨⟨x, hx, hxu⟩, _⟩ := mem_classes_iff.1 (hU hu)
    exact h.disj _ hp x hx hxu
  have hc : (groverAns y.D f (X.image f)).card = (X.image f).card := by
    unfold groverAns
    exact Finset.card_image_of_injective _ (fun a b hab => by simpa using congrArg Prod.fst hab)
  simp only [stepState]
  rw [Finset.card_union_of_disjoint hdisj, hc]
  have := hne.card_pos
  omega

end Update

end CollListG
