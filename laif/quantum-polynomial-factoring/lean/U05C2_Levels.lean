import Mathlib
import PolyFactorFix
import U05C2_Algebra

/-!
# Levels of a recursive splitting

A recursion that splits a polynomial into factors, level by level, is recorded by the lists of polynomials
present at each depth. A level is obtained from the previous one by replacing each polynomial by a list of
polynomials whose product divides it (a leaf is replaced by the empty list).

* `NextLevel`, `ChainFrom`: the relation between consecutive levels.
* `chain_prod_dvd`: the product of every level divides the product of the first.
* `valid_level_of_chain`: if the first level divides a monic `F` whose irreducible factors all have degree
  greater than `t` and `deg F ≤ n`, then every level has total degree at most `n`, and each nonconstant
  polynomial in it has degree greater than `t`.
-/

namespace U05C2
open Polynomial

variable {K : Type*} [Field K]

/-- `lv'` arises from `lv` by replacing each polynomial `a` by a list whose product divides `a`. -/
def NextLevel (lv lv' : List K[X]) : Prop :=
  ∃ groups : List (List K[X]), List.Forall₂ (fun a g => g.prod ∣ a) lv groups ∧ lv' = groups.flatten

/-- A chain of levels starting after `lv`. -/
def ChainFrom : List K[X] → List (List K[X]) → Prop
  | _, [] => True
  | lv, l :: ls => NextLevel lv l ∧ ChainFrom l ls

theorem NextLevel.prod_dvd {lv lv' : List K[X]} (h : NextLevel lv lv') : lv'.prod ∣ lv.prod := by
  obtain ⟨groups, hf, rfl⟩ := h
  rw [List.prod_flatten]
  induction hf with
  | nil => simp
  | cons h _ ih =>
    simp only [List.map_cons, List.prod_cons]
    exact mul_dvd_mul h ih

/-- The product of every level divides the product of the first level. -/
theorem chain_prod_dvd {lv0 : List K[X]} {lvs : List (List K[X])} (h : ChainFrom lv0 lvs) :
    ∀ lv ∈ lvs, lv.prod ∣ lv0.prod := by
  induction lvs generalizing lv0 with
  | nil => simp
  | cons l ls ih =>
    obtain ⟨h1, h2⟩ := h
    intro lv hlv
    rcases List.mem_cons.1 hlv with rfl | hmem
    · exact h1.prod_dvd
    · exact (ih h2 lv hmem).trans h1.prod_dvd

theorem monic_list_prod' : ∀ {l : List K[X]}, (∀ a ∈ l, a.Monic) → l.prod.Monic
  | [], _ => by simp
  | a :: l, h => by
    rw [List.prod_cons]
    exact (h a (by simp)).mul (monic_list_prod' fun x hx => h x (List.mem_cons_of_mem _ hx))

theorem natDegree_sum_eq {lv : List K[X]} (hm : ∀ a ∈ lv, a.Monic) :
    (lv.map natDegree).sum = lv.prod.natDegree := by
  induction lv with
  | nil => simp
  | cons a l ih =>
    have ha := hm a (by simp)
    have hl : (l.prod).Monic := monic_list_prod' (fun x hx => hm x (by simp [hx]))
    simp only [List.map_cons, List.sum_cons, List.prod_cons]
    rw [ih (fun x hx => hm x (List.mem_cons_of_mem _ hx)), ha.natDegree_mul hl]

/-- Every level of a chain below a monic `F` whose irreducible factors have degree greater than `t` and which has
degree at most `n` has total degree at most `n`, and each of its (monic, nonconstant) polynomials has degree
greater than `t`. -/
theorem valid_level_of_chain {F : K[X]} (hF : F.Monic) {t n : ℕ}
    (hbig : ∀ π : K[X], Irreducible π → π ∣ F → t < π.natDegree) (hdeg : F.natDegree ≤ n)
    {lv0 : List K[X]} {lvs : List (List K[X])} (hroot : lv0.prod ∣ F) (hch : ChainFrom lv0 lvs)
    (hmon : ∀ lv ∈ lvs, ∀ a ∈ lv, a.Monic ∧ a ≠ 1) :
    ∀ lv ∈ lvs, (∀ a ∈ lv, t < a.natDegree) ∧ (lv.map natDegree).sum ≤ n := by
  intro lv hlv
  have hdvd : lv.prod ∣ F := (chain_prod_dvd hch lv hlv).trans hroot
  refine ⟨fun a ha => ?_, ?_⟩
  · obtain ⟨hma, ha1⟩ := hmon lv hlv a ha
    have hadvd : a ∣ F := (List.dvd_prod ha).trans hdvd
    have hnu : ¬ IsUnit a := fun hu => ha1 (hma.eq_one_of_isUnit hu)
    obtain ⟨π, hπ, hπa⟩ := WfDvdMonoid.exists_irreducible_factor hnu hma.ne_zero
    exact (hbig π hπ (hπa.trans hadvd)).trans_le (natDegree_le_of_dvd hπa hma.ne_zero)
  · rw [natDegree_sum_eq (fun a ha => (hmon lv hlv a ha).1)]
    exact (natDegree_le_of_dvd hdvd hF.ne_zero).trans hdeg

/-- The same as `PolyFactor.ValidLevel`, with each node recorded by its degree. -/
theorem validLevel_of_chain {F : K[X]} (hF : F.Monic) {t n : ℕ}
    (hbig : ∀ π : K[X], Irreducible π → π ∣ F → t < π.natDegree) (hdeg : F.natDegree ≤ n)
    {lv0 : List K[X]} {lvs : List (List K[X])} (hroot : lv0.prod ∣ F) (hch : ChainFrom lv0 lvs)
    (hmon : ∀ lv ∈ lvs, ∀ a ∈ lv, a.Monic ∧ a ≠ 1) :
    ∀ lv ∈ lvs, PolyFactor.ValidLevel n t (lv.map fun a => [a.natDegree]) := by
  intro lv hlv
  obtain ⟨h1, h2⟩ := valid_level_of_chain hF hbig hdeg hroot hch hmon lv hlv
  refine ⟨fun node hnode => ?_, ?_⟩
  · obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hnode
    exact ⟨by simp, fun d hd => by simp at hd; subst hd; exact h1 a ha⟩
  · have : ∀ l : List K[X], (l.map fun a => [a.natDegree]).flatten = l.map natDegree := by
      intro l; induction l with
      | nil => simp
      | cons a l ih => simp [ih]
    rw [this]; exact h2

end U05C2
