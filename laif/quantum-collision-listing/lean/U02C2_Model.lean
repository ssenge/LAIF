import U02C2_Good

/-!
# Listing algorithms over a query model

A query model is given by the relation `Adm N M T law`: the output law `law` (a probability law on sets of
classes, as a function of the hidden function `f : [N] → [M]`) is that of an algorithm making at most `T`
queries. The classes of `f` are the preimage sets with at least two elements. A function is `K`-promised if all
its classes have two elements and it has at most `K` colliding pairs.
-/

namespace U02C2

open Finset CollListMain

/-- Output type of a listing algorithm: a set of classes, each class a set of positions. -/
abbrev Out (N : ℕ) := Finset (Finset (Fin N))

/-- A query model: `Adm N M T law` says that `law` is the output law of an algorithm making at most `T`
queries to a function `[N] → [M]`. -/
abbrev AlgModel := ∀ (N M : ℕ), ℕ → ((Fin N → Fin M) → PMF (Out N)) → Prop

/-- Zero queries cannot depend on the input. -/
def ZeroQuery (Adm : AlgModel) : Prop :=
  ∀ N M (law : (Fin N → Fin M) → PMF (Out N)), Adm N M 0 law → ∀ f g, law f = law g

/-- Probability that the output satisfies `A`. -/
noncomputable def prob {α : Type*} [Fintype α] (p : PMF α) (A : α → Prop) : ℝ :=
  open Classical in ∑ a, if A a then (p a).toReal else 0

theorem prob_ge {α : Type*} [Fintype α] (p : PMF α) (A : α → Prop) {a : α} (ha : A a) :
    (p a).toReal ≤ prob p A := by
  classical
  unfold prob
  have := Finset.single_le_sum (f := fun a => if A a then (p a).toReal else 0)
    (fun x _ => by split_ifs <;> simp) (Finset.mem_univ a)
  simpa [ha] using this

theorem prob_nonneg {α : Type*} [Fintype α] (p : PMF α) (A : α → Prop) : 0 ≤ prob p A := by
  classical
  unfold prob
  exact Finset.sum_nonneg fun x _ => by split_ifs <;> simp

section
open Classical
variable {N M K : ℕ} [NeZero M]

/-- The classes of `f`: preimage sets with at least two elements. -/
noncomputable def classes (f : Fin N → Fin M) : Out N :=
  (((univ : Finset (Fin N)).image f).image (fun v => univ.filter (fun x => f x = v))).filter
    (fun c => 2 ≤ c.card)

/-- `K`-promised: all classes have two elements and there are at most `K` colliding pairs. -/
def Promised (K : ℕ) (f : Fin N → Fin M) : Prop :=
  (∀ c ∈ classes f, c.card = 2) ∧ Z f ≤ K

/-- The output is a set of at least `j` pairwise disjoint colliding pairs of `g`. -/
def Succ (j : ℕ) (g : Fin N → Fin M) (S : Out N) : Prop :=
  j ≤ S.card ∧ (∀ e ∈ S, e.card = 2 ∧ coll g e) ∧ ∀ e ∈ S, ∀ e' ∈ S, e ≠ e' → Disjoint e e'

/-- Success probability of an output law against a uniform function. -/
noncomputable def succProb (j : ℕ) (law : (Fin N → Fin M) → PMF (Out N)) : ℝ :=
  E (fun g : Fin N → Fin M => prob (law g) (Succ j g))

theorem card_le_two_of_T3 {f : Fin N → Fin M} (hT : T3 f = 0) {c : Finset (Fin N)}
    (hc : coll f c) : c.card ≤ 2 := by
  classical
  by_contra h
  push_neg at h
  obtain ⟨t, hts, htc⟩ := Finset.exists_subset_card_eq (show 3 ≤ c.card by omega)
  have hmem : t ∈ ((univ : Finset (Fin N)).powersetCard 3).filter (coll f) := by
    rw [Finset.mem_filter, Finset.mem_powersetCard]
    exact ⟨⟨Finset.subset_univ _, htc⟩, coll_mono hts hc⟩
  have : 0 < T3 f := Finset.card_pos.2 ⟨t, hmem⟩
  omega

theorem classes_eq {f : Fin N → Fin M} (hT : T3 f = 0) :
    classes f = ((univ : Finset (Fin N)).powersetCard 2).filter (coll f) := by
  classical
  ext c
  unfold classes
  simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_powersetCard, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨⟨v, ⟨x, rfl⟩, rfl⟩, h2⟩
    have hcoll : coll f (univ.filter fun y => f y = f x) := by
      intro a ha b hb
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
      rw [ha, hb]
    have := card_le_two_of_T3 hT hcoll
    exact ⟨⟨Finset.subset_univ _, by omega⟩, hcoll⟩
  · rintro ⟨⟨-, hc2⟩, hcoll⟩
    obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.1 hc2
    have hfab : f a = f b := (coll_pair a b f).1 hcoll
    have hcl : coll f (univ.filter fun y => f y = f a) := by
      intro x hx y hy
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx hy
      rw [hx, hy]
    have hsub : ({a, b} : Finset (Fin N)) ⊆ univ.filter fun y => f y = f a := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rcases hx with rfl | rfl
      · rfl
      · exact hfab.symm
    have hle := card_le_two_of_T3 hT hcl
    have heq : ({a, b} : Finset (Fin N)) = univ.filter fun y => f y = f a :=
      Finset.eq_of_subset_of_card_le hsub (by rw [hc2]; exact hle)
    refine ⟨⟨f a, ⟨a, rfl⟩, heq.symm⟩, by rw [hc2]⟩

theorem Z_eq_card_classes {f : Fin N → Fin M} (hT : T3 f = 0) : (classes f).card = Z f := by
  rw [classes_eq hT]; rfl

theorem good_promised {K : ℕ} {f : Fin N → Fin M} (h : Good K f) : Promised K f := by
  obtain ⟨-, hK, hT⟩ := h
  refine ⟨fun c hc => ?_, hK⟩
  rw [classes_eq hT] at hc
  exact (Finset.mem_powersetCard.1 (Finset.mem_filter.1 hc).1).2

theorem good_succ {K : ℕ} {f : Fin N → Fin M} (h : Good K f) : Succ (demand K) f (classes f) := by
  obtain ⟨hd, hK, hT⟩ := h
  rw [classes_eq hT]
  refine ⟨by rw [← classes_eq hT, Z_eq_card_classes hT] at *; exact hd, fun e he => ?_, ?_⟩
  · have := Finset.mem_filter.1 he
    exact ⟨(Finset.mem_powersetCard.1 this.1).2, this.2⟩
  · intro e he e' he' hne
    have h1 := Finset.mem_filter.1 he
    have h2 := Finset.mem_filter.1 he'
    exact disjoint_of_T3 hT h1.2 h2.2 (Finset.mem_powersetCard.1 h1.1).2
      (Finset.mem_powersetCard.1 h2.1).2 hne

/-- If an output law lists all classes of every `K`-promised function with probability at least `2/3`, it finds
`demand K` disjoint colliding pairs of a uniform function with probability at least `1/42`. -/
theorem succProb_ge (hreg : Reg N M K) (law : (Fin N → Fin M) → PMF (Out N))
    (hcorr : ∀ f, Promised K f → (2:ℝ)/3 ≤ (law f (classes f)).toReal) :
    1 / 42 ≤ succProb (demand K) law := by
  have hG := Pr_good hreg
  have h1 : ∀ g : Fin N → Fin M, (2:ℝ)/3 * (if Good K g then (1:ℝ) else 0) ≤
      prob (law g) (Succ (demand K) g) := by
    intro g
    by_cases hg : Good K g
    · simp only [hg, if_true, mul_one]
      exact (hcorr g (good_promised hg)).trans (prob_ge _ _ (good_succ hg))
    · simp only [hg, if_false, mul_zero]; exact prob_nonneg _ _
  have h2 := E_mono h1
  rw [E_mul_left] at h2
  have h3 : E (fun g : Fin N → Fin M => if Good K g then (1:ℝ) else 0) =
      Pr (fun g : Fin N → Fin M => Good K g) := by
    classical
    exact E_ite _
  rw [h3] at h2
  unfold succProb
  linarith

end

end U02C2
