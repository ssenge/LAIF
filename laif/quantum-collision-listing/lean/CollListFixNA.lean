import CollList.Content

/-!
# An instance of `NegAssocSample` with `|D| = 4`, `r = 2`

The hypothesis `NegAssocSample D r` of Lemma 3 is not empty beyond `r = 0`: it holds for the six 2-subsets of a
four-element set. The proof reduces the monotone functions to their values on the six subsets, which obey the
order relations induced by `A` and `B`, and checks the bilinear inequality in each of the 81 cases for the
disjoint pairs of traces `(A ∩ D, B ∩ D)`.
-/

namespace CollList
open Finset

theorem pc42 : (Finset.range 4).powersetCard 2 =
    {{0,1},{0,2},{0,3},{1,2},{1,3},{2,3}} := by decide +kernel

theorem sum6 (φ : Finset ℕ → ℝ) : ∑ S ∈ (Finset.range 4).powersetCard 2, φ S =
    φ {0,1} + φ {0,2} + φ {0,3} + φ {1,2} + φ {1,3} + φ {2,3} := by
  rw [pc42, Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
  ring

theorem pow4 : (Finset.range 4).powerset = {∅,{0},{1},{2},{3},{0,1},{0,2},{0,3},{1,2},{1,3},{2,3},
    {0,1,2},{0,1,3},{0,2,3},{1,2,3},{0,1,2,3}} := by decide +kernel

theorem na_c0_0 (g h : Finset ℕ → ℝ)
    (ga : ∀ S ∈ (Finset.range 4).powersetCard 2, ∀ S' ∈ (Finset.range 4).powersetCard 2,
      S ∩ (∅ : Finset ℕ) ⊆ S' ∩ (∅ : Finset ℕ) → g S ≤ g S')
    (hb : ∀ S ∈ (Finset.range 4).powersetCard 2, ∀ S' ∈ (Finset.range 4).powersetCard 2,
      S ∩ (∅ : Finset ℕ) ⊆ S' ∩ (∅ : Finset ℕ) → h S ≤ h S') :
    6 * (g {0,1} * h {0,1} + g {0,2} * h {0,2} + g {0,3} * h {0,3} + g {1,2} * h {1,2} +
      g {1,3} * h {1,3} + g {2,3} * h {2,3}) ≤
      (g {0,1} + g {0,2} + g {0,3} + g {1,2} + g {1,3} + g {2,3}) *
      (h {0,1} + h {0,2} + h {0,3} + h {1,2} + h {1,3} + h {2,3}) := by
  have e02 : g {0,2} = g {0,1} := le_antisymm (ga _ (by decide) _ (by decide) (by decide)) (ga _ (by decide) _ (by decide) (by decide))
  have e03 : g {0,3} = g {0,1} := le_antisymm (ga _ (by decide) _ (by decide) (by decide)) (ga _ (by decide) _ (by decide) (by decide))
  have e12 : g {1,2} = g {0,1} := le_antisymm (ga _ (by decide) _ (by decide) (by decide)) (ga _ (by decide) _ (by decide) (by decide))
  have e13 : g {1,3} = g {0,1} := le_antisymm (ga _ (by decide) _ (by decide) (by decide)) (ga _ (by decide) _ (by decide) (by decide))
  have e23 : g {2,3} = g {0,1} := le_antisymm (ga _ (by decide) _ (by decide) (by decide)) (ga _ (by decide) _ (by decide) (by decide))
  have f02 : h {0,2} = h {0,1} := le_antisymm (hb _ (by decide) _ (by decide) (by decide)) (hb _ (by decide) _ (by decide) (by decide))
  have f03 : h {0,3} = h {0,1} := le_antisymm (hb _ (by decide) _ (by decide) (by decide)) (hb _ (by decide) _ (by decide) (by decide))
  have f12 : h {1,2} = h {0,1} := le_antisymm (hb _ (by decide) _ (by decide) (by decide)) (hb _ (by decide) _ (by decide) (by decide))
  have f13 : h {1,3} = h {0,1} := le_antisymm (hb _ (by decide) _ (by decide) (by decide)) (hb _ (by decide) _ (by decide) (by decide))
  have f23 : h {2,3} = h {0,1} := le_antisymm (hb _ (by decide) _ (by decide) (by decide)) (hb _ (by decide) _ (by decide) (by decide))
  rw [e02, e03, e12, e13, e23, f02, f03, f12, f13, f23]
  nlinarith

theorem na_c0_1 (g h : Finset ℕ → ℝ)
    (ga : ∀ S ∈ (Finset.range 4).powersetCard 2, ∀ S' ∈ (Finset.range 4).powersetCard 2,
      S ∩ (∅ : Finset ℕ) ⊆ S' ∩ (∅ : Finset ℕ) → g S ≤ g S')
    (hb : ∀ S ∈ (Finset.range 4).powersetCard 2, ∀ S' ∈ (Finset.range 4).powersetCard 2,
      S ∩ ({0} : Finset ℕ) ⊆ S' ∩ ({0} : Finset ℕ) → h S ≤ h S') :
    6 * (g {0,1} * h {0,1} + g {0,2} * h {0,2} + g {0,3} * h {0,3} + g {1,2} * h {1,2} +
      g {1,3} * h {1,3} + g {2,3} * h {2,3}) ≤
      (g {0,1} + g {0,2} + g {0,3} + g {1,2} + g {1,3} + g {2,3}) *
      (h {0,1} + h {0,2} + h {0,3} + h {1,2} + h {1,3} + h {2,3}) := by
  have e02 : g {0,2} = g {0,1} := le_antisymm (ga _ (by decide) _ (by decide) (by decide)) (ga _ (by decide) _ (by decide) (by decide))
  have e03 : g {0,3} = g {0,1} := le_antisymm (ga _ (by decide) _ (by decide) (by decide)) (ga _ (by decide) _ (by decide) (by decide))
  have e12 : g {1,2} = g {0,1} := le_antisymm (ga _ (by decide) _ (by decide) (by decide)) (ga _ (by decide) _ (by decide) (by decide))
  have e13 : g {1,3} = g {0,1} := le_antisymm (ga _ (by decide) _ (by decide) (by decide)) (ga _ (by decide) _ (by decide) (by decide))
  have e23 : g {2,3} = g {0,1} := le_antisymm (ga _ (by decide) _ (by decide) (by decide)) (ga _ (by decide) _ (by decide) (by decide))
  have f02 : h {0,2} = h {0,1} := le_antisymm (hb _ (by decide) _ (by decide) (by decide)) (hb _ (by decide) _ (by decide) (by decide))
  have f03 : h {0,3} = h {0,1} := le_antisymm (hb _ (by decide) _ (by decide) (by decide)) (hb _ (by decide) _ (by decide) (by decide))
  have f13 : h {1,3} = h {1,2} := le_antisymm (hb _ (by decide) _ (by decide) (by decide)) (hb _ (by decide) _ (by decide) (by decide))
  have f23 : h {2,3} = h {1,2} := le_antisymm (hb _ (by decide) _ (by decide) (by decide)) (hb _ (by decide) _ (by decide) (by decide))
  rw [e02, e03, e12, e13, e23, f02, f03, f13, f23]
  have d0 := hb {1,2} (by decide) {0,1} (by decide) (by decide)
  nlinarith

theorem na_c0_2 (g h : Finset ℕ → ℝ)
    (ga : ∀ S ∈ (Finset.range 4).powersetCard 2, ∀ S' ∈ (Finset.range 4).powersetCard 2,
      S ∩ (∅ : Finset ℕ) ⊆ S' ∩ (∅ : Finset ℕ) → g S ≤ g S')
    (hb : ∀ S ∈ (Finset.range 4).powersetCard 2, ∀ S' ∈ (Finset.range 4).powersetCard 2,
      S ∩ ({1} : Finset ℕ) ⊆ S' ∩ ({1} : Finset ℕ) → h S ≤ h S') :
    6 * (g {0,1} * h {0,1} + g {0,2} * h {0,2} + g {0,3} * h {0,3} + g {1,2} * h {1,2} +
      g {1,3} * h {1,3} + g {2,3} * h {2,3}) ≤
      (g {0,1} + g {0,2} + g {0,3} + g {1,2} + g {1,3} + g {2,3}) *
      (h {0,1} + h {0,2} + h {0,3} + h {1,2} + h {1,3} + h {2,3}) := by
  have e02 : g {0,2} = g {0,1} := le_antisymm (ga _ (by decide) _ (by decide) (by decide)) (ga _ (by decide) _ (by decide) (by decide))
  have e03 : g {0,3} = g {0,1} := le_antisymm (ga _ (by decide) _ (by decide) (by decide)) (ga _ (by decide) _ (by decide) (by decide))
  have e12 : g {1,2} = g {0,1} := le_antisymm (ga _ (by decide) _ (by decide) (by decide)) (ga _ (by decide) _ (by decide) (by decide))
  have e13 : g {1,3} = g {0,1} := le_antisymm (ga _ (by decide) _ (by decide) (by decide)) (ga _ (by decide) _ (by decide) (by decide))
  have e23 : g {2,3} = g {0,1} := le_antisymm (ga _ (by decide) _ (by decide) (by decide)) (ga _ (by decide) _ (by decide) (by decide))
  have f03 : h {0,3} = h {0,2} := le_antisymm (hb _ (by decide) _ (by decide) (by decide)) (hb _ (by decide) _ (by decide) (by decide))
  have f12 : h {1,2} = h {0,1} := le_antisymm (hb _ (by decide) _ (by decide) (by decide)) (hb _ (by decide) _ (by decide) (by decide))
  have f13 : h {1,3} = h {0,1} := le_antisymm (hb _ (by decide) _ (by decide) (by decide)) (hb _ (by decide) _ (by decide) (by decide))
  have f23 : h {2,3} = h {0,2} := le_antisymm (hb _ (by decide) _ (by decide) (by decide)) (hb _ (by decide) _ (by decide) (by decide))
  rw [e02, e03, e12, e13, e23, f03, f12, f13, f23]
  have d0 := hb {0,2} (by decide) {0,1} (by decide) (by decide)
  nlinarith

theorem na_c0_3 (g h : Finset ℕ → ℝ)
    (ga : ∀ S ∈ (Finset.range 4).powersetCard 2, ∀ S' ∈ (Finset.range 4).powersetCard 2,
      S ∩ (∅ : Finset ℕ) ⊆ S' ∩ (∅ : Finset ℕ) → g S ≤ g S')
    (hb : ∀ S ∈ (Finset.range 4).powersetCard 2, ∀ S' ∈ (Finset.range 4).powersetCard 2,
      S ∩ ({2} : Finset ℕ) ⊆ S' ∩ ({2} : Finset ℕ) → h S ≤ h S') :
    6 * (g {0,1} * h {0,1} + g {0,2} * h {0,2} + g {0,3} * h {0,3} + g {1,2} * h {1,2} +
      g {1,3} * h {1,3} + g {2,3} * h {2,3}) ≤
      (g {0,1} + g {0,2} + g {0,3} + g {1,2} + g {1,3} + g {2,3}) *
      (h {0,1} + h {0,2} + h {0,3} + h {1,2} + h {1,3} + h {2,3}) := by
  have e02 : g {0,2} = g {0,1} := le_antisymm (ga _ (by decide) _ (by decide) (by decide)) (ga _ (by decide) _ (by decide) (by decide))
  have e03 : g {0,3} = g {0,1} := le_antisymm (ga _ (by decide) _ (by decide) (by decide)) (ga _ (by decide) _ (by decide) (by decide))
  have e12 : g {1,2} = g {0,1} := le_antisymm (ga _ (by decide) _ (by decide) (by decide)) (ga _ (by decide) _ (by decide) (by decide))
  have e13 : g {1,3} = g {0,1} := le_antisymm (ga _ (by decide) _ (by decide) (by decide)) (ga _ (by decide) _ (by decide) (by decide))
  have e23 : g {2,3} = g {0,1} := le_antisymm (ga _ (by decide) _ (by decide) (by decide)) (ga _ (by decide) _ (by decide) (by decide))
  have f03 : h {0,3} = h {0,1} := le_antisymm (hb _ (by decide) _ (by decide) (by decide)) (hb _ (by decide) _ (by decide) (by decide))
  have f12 : h {1,2} = h {0,2} := le_antisymm (hb _ (by decide) _ (by decide) (by decide)) (hb _ (by decide) _ (by decide) (by decide))
  have f13 : h {1,3} = h {0,1} := le_antisymm (hb _ (by decide) _ (by decide) (by decide)) (hb _ (by decide) _ (by decide) (by decide))
  have f23 : h {2,3} = h {0,2} := le_antisymm (hb _ (by decide) _ (by decide) (by decide)) (hb _ (by decide) _ (by decide) (by decide))
  rw [e02, e03, e12, e13, e23, f03, f12, f13, f23]
  have d0 := hb {0,1} (by decide) {0,2} (by decide) (by decide)
  nlinarith

theorem na_c0_4 (g h : Finset ℕ → ℝ)
    (ga : ∀ S ∈ (Finset.range 4).powersetCard 2, ∀ S' ∈ (Finset.range 4).powersetCard 2,
      S ∩ (∅ : Finset ℕ) ⊆ S' ∩ (∅ : Finset ℕ) → g S ≤ g S')
    (hb : ∀ S ∈ (Finset.range 4).powersetCard 2, ∀ S' ∈ (Finset.range 4).powersetCard 2,
      S ∩ ({3} : Finset ℕ) ⊆ S' ∩ ({3} : Finset ℕ) → h S ≤ h S') :
    6 * (g {0,1} * h {0,1} + g {0,2} * h {0,2} + g {0,3} * h {0,3} + g {1,2} * h {1,2} +
      g {1,3} * h {1,3} + g {2,3} * h {2,3}) ≤
      (g {0,1} + g {0,2} + g {0,3} + g {1,2} + g {1,3} + g {2,3}) *
      (h {0,1} + h {0,2} + h {0,3} + h {1,2} + h {1,3} + h {2,3}) := by
  have e02 : g {0,2} = g {0,1} := le_antisymm (ga _ (by decide) _ (by decide) (by decide)) (ga _ (by decide) _ (by decide) (by decide))
  have e03 : g {0,3} = g {0,1} := le_antisymm (ga _ (by decide) _ (by decide) (by decide)) (ga _ (by decide) _ (by decide) (by decide))
  have e12 : g {1,2} = g {0,1} := le_antisymm (ga _ (by decide) _ (by decide) (by decide)) (ga _ (by decide) _ (by decide) (by decide))
  have e13 : g {1,3} = g {0,1} := le_antisymm (ga _ (by decide) _ (by decide) (by decide)) (ga _ (by decide) _ (by decide) (by decide))
  have e23 : g {2,3} = g {0,1} := le_antisymm (ga _ (by decide) _ (by decide) (by decide)) (ga _ (by decide) _ (by decide) (by decide))
  have f02 : h {0,2} = h {0,1} := le_antisymm (hb _ (by decide) _ (by decide) (by decide)) (hb _ (by decide) _ (by decide) (by decide))
  have f12 : h {1,2} = h {0,1} := le_antisymm (hb _ (by decide) _ (by decide) (by decide)) (hb _ (by decide) _ (by decide) (by decide))
  have f13 : h {1,3} = h {0,3} := le_antisymm (hb _ (by decide) _ (by decide) (by decide)) (hb _ (by decide) _ (by decide) (by decide))
  have f23 : h {2,3} = h {0,3} := le_antisymm (hb _ (by decide) _ (by decide) (by decide)) (hb _ (by decide) _ (by decide) (by decide))
  rw [e02, e03, e12, e13, e23, f02, f12, f13, f23]
  have d0 := hb {0,1} (by decide) {0,3} (by decide) (by decide)
  nlinarith

theorem na_c0_5 (g h : Finset ℕ → ℝ)
    (ga : ∀ S ∈ (Finset.range 4).powersetCard 2, ∀ S' ∈ (Finset.range 4).powersetCard 2,
      S ∩ (∅ : Finset ℕ) ⊆ S' ∩ (∅ : Finset ℕ) → g S ≤ g S')
    (hb : ∀ S ∈ (Finset.range 4).powersetCard 2, ∀ S' ∈ (Finset.range 4).powersetCard 2,
      S ∩ ({0,1} : Finset ℕ) ⊆ S' ∩ ({0,1} : Finset ℕ) → h S ≤ h S') :
    6 * (g {0,1} * h {0,1} + g {0,2} * h {0,2} + g {0,3} * h {0,3} + g {1,2} * h {1,2} +
      g {1,3} * h {1,3} + g {2,3} * h {2,3}) ≤
      (g {0,1} + g {0,2} + g {0,3} + g {1,2} + g {1,3} + g {2,3}) *
      (h {0,1} + h {0,2} + h {0,3} + h {1,2} + h {1,3} + h {2,3}) := by
  have e02 : g {0,2} = g {0,1} := le_antisymm (ga _ (by decide) _ (by decide) (by decide)) (ga _ (by decide) _ (by decide) (by decide))
  have e03 : g {0,3} = g {0,1} := le_antisymm (ga _ (by decide) _ (by decide) (by decide)) (ga _ (by decide) _ (by decide) (by decide))
  have e12 : g {1,2} = g {0,1} := le_antisymm (ga _ (by decide) _ (by decide) (by decide)) (ga _ (by decide) _ (by decide) (by decide))
  have e13 : g {1,3} = g {0,1} := le_antisymm (ga _ (by decide) _ (by decide) (by decide)) (ga _ (by decide) _ (by decide) (by decide))
  have e23 : g {2,3} = g {0,1} := le_antisymm (ga _ (by decide) _ (by decide) (by decide)) (ga _ (by decide) _ (by decide) (by decide))
  have f03 : h {0,3} = h {0,2} := le_antisymm (hb _ (by decide) _ (by decide) (by decide)) (hb _ (by decide) _ (by decide) (by decide))
  have f13 : h {1,3} = h {1,2} := le_antisymm (hb _ (by decide) _ (by decide) (by decide)) (hb _ (by decide) _ (by decide) (by decide))
  rw [e02, e03, e12, e13, e23, f03, f13]
  have d0 := hb {0,2} (by decide) {0,1} (by decide) (by decide)
  have d1 := hb {1,2} (by decide) {0,1} (by decide) (by decide)
  have d2 := hb {2,3} (by decide) {0,2} (by decide) (by decide)
  have d3 := hb {2,3} (by decide) {1,2} (by decide) (by decide)
  nlinarith

theorem na_c0_6 (g h : Finset ℕ → ℝ)
    (ga : ∀ S ∈ (Finset.range 4).powersetCard 2, ∀ S' ∈ (Finset.range 4).powersetCard 2,
      S ∩ (∅ : Finset ℕ) ⊆ S' ∩ (∅ : Finset ℕ) → g S ≤ g S')
    (hb : ∀ S ∈ (Finset.range 4).powersetCard 2, ∀ S' ∈ (Finset.range 4).powersetCard 2,
      S ∩ ({0,2} : Finset ℕ) ⊆ S' ∩ ({0,2} : Finset ℕ) → h S ≤ h S') :
    6 * (g {0,1} * h {0,1} + g {0,2} * h {0,2} + g {0,3} * h {0,3} + g {1,2} * h {1,2} +
      g {1,3} * h {1,3} + g {2,3} * h {2,3}) ≤
      (g {0,1} + g {0,2} + g {0,3} + g {1,2} + g {1,3} + g {2,3}) *
      (h {0,1} + h {0,2} + h {0,3} + h {1,2} + h {1,3} + h {2,3}) := by
  have e02 : g {0,2} = g {0,1} := le_antisymm (ga _ (by decide) _ (by decide) (by decide)) (ga _ (by decide) _ (by decide) (by decide))
  have e03 : g {0,3} = g {0,1} := le_antisymm (ga _ (by decide) _ (by decide) (by decide)) (ga _ (by decide) _ (by decide) (by decide))
  have e12 : g {1,2} = g {0,1} := le_antisymm (ga _ (by decide) _ (by decide) (by decide)) (ga _ (by decide) _ (by decide) (by decide))
  have e13 : g {1,3} = g {0,1} := le_antisymm (ga _ (by decide) _ (by decide) (by decide)) (ga _ (by decide) _ (by decide) (by decide))
  have e23 : g {2,3} = g {0,1} := le_antisymm (ga _ (by decide) _ (by decide) (by decide)) (ga _ (by decide) _ (by decide) (by decide))
  have f03 : h {0,3} = h {0,1} := le_antisymm (hb _ (by decide) _ (by decide) (by decide)) (hb _ (by decide) _ (by decide) (by decide))
  have f23 : h {2,3} = h {1,2} := le_antisymm (hb _ (by decide) _ (by decide) (by decide)) (hb _ (by decide) _ (by decide) (by decide))
  rw [e02, e03, e12, e13, e23, f03, f23]
  have d0 := hb {0,1} (by decide) {0,2} (by decide) (by decide)
  have d1 := hb {1,2} (by decide) {0,2} (by decide) (by decide)
  have d2 := hb {1,3} (by decide) {0,1} (by decide) (by decide)
  have d3 := hb {1,3} (by decide) {1,2} (by decide) (by decide)
  nlinarith

theorem na_c0_7 (g h : Finset ℕ → ℝ)
    (ga : ∀ S ∈ (Finset.range 4).powersetCard 2, ∀ S' ∈ (Finset.range 4).powersetCard 2,
      S ∩ (∅ : Finset ℕ) ⊆ S' ∩ (∅ : Finset ℕ) → g S ≤ g S')
    (hb : ∀ S ∈ (Finset.range 4).powersetCard 2, ∀ S' ∈ (Finset.range 4).powersetCard 2,
      S ∩ ({0,3} : Finset ℕ) ⊆ S' ∩ ({0,3} : Finset ℕ) → h S ≤ h S') :
    6 * (g {0,1} * h {0,1} + g {0,2} * h {0,2} + g {0,3} * h {0,3} + g {1,2} * h {1,2} +
      g {1,3} * h {1,3} + g {2,3} * h {2,3}) ≤
      (g {0,1} + g {0,2} + g {0,3} + g {1,2} + g {1,3} + g {2,3}) *
      (h {0,1} + h {0,2} + h {0,3} + h {1,2} + h {1,3} + h {2,3}) := by
  have e02 : g {0,2} = g {0,1} := le_antisymm (ga _ (by decide) _ (by decide) (by decide)) (ga _ (by decide) _ (by decide) (by decide))
  have e03 : g {0,3} = g {0,1} := le_antisymm (ga _ (by decide) _ (by decide) (by decide)) (ga _ (by decide) _ (by decide) (by decide))
  have e12 : g {1,2} = g {0,1} := le_antisymm (ga _ (by decide) _ (by decide) (by decide)) (ga _ (by decide) _ (by decide) (by decide))
  have e13 : g {1,3} = g {0,1} := le_antisymm (ga _ (by decide) _ (by decide) (by decide)) (ga _ (by decide) _ (by decide) (by decide))
  have e23 : g {2,3} = g {0,1} := le_antisymm (ga _ (by decide) _ (by decide) (by decide)) (ga _ (by decide) _ (by decide) (by decide))
  have f02 : h {0,2} = h {0,1} := le_antisymm (hb _ (by decide) _ (by decide) (by decide)) (hb _ (by decide) _ (by decide) (by decide))
  have f23 : h {2,3} = h {1,3} := le_antisymm (hb _ (by decide) _ (by decide) (by decide)) (hb _ (by decide) _ (by decide) (by decide))
  rw [e02, e03, e12, e13, e23, f02, f23]
  have d0 := hb {0,1} (by decide) {0,3} (by decide) (by decide)
  have d1 := hb {1,2} (by decide) {0,1} (by decide) (by decide)
  have d2 := hb {1,2} (by decide) {1,3} (by decide) (by decide)
  have d3 := hb {1,3} (by decide) {0,3} (by decide) (by decide)
  nlinarith

theorem na_c0_8 (g h : Finset ℕ → ℝ)
    (ga : ∀ S ∈ (Finset.range 4).powersetCard 2, ∀ S' ∈ (Finset.range 4).powersetCard 2,
      S ∩ (∅ : Finset ℕ) ⊆ S' ∩ (∅ : Finset ℕ) → g S ≤ g S')
    (hb : ∀ S ∈ (Finset.range 4).powersetCard 2, ∀ S' ∈ (Finset.range 4).powersetCard 2,
      S ∩ ({1,2} : Finset ℕ) ⊆ S' ∩ ({1,2} : Finset ℕ) → h S ≤ h S') :
    6 * (g {0,1} * h {0,1} + g {0,2} * h {0,2} + g {0,3} * h {0,3} + g {1,2} * h {1,2} +
      g {1,3} * h {1,3} + g {2,3} * h {2,3}) ≤
      (g {0,1} + g {0,2} + g {0,3} + g {1,2} + g {1,3} + g {2,3}) *
      (h {0,1} + h {0,2} + h {0,3} + h {1,2} + h {1,3} + h {2,3}) := by
  have e02 : g {0,2} = g {0,1} := le_antisymm (ga _ (by decide) _ (by decide) (by decide)) (ga _ (by decide) _ (by decide) (by decide))
  have e03 : g {0,3} = g {0,1} := le_antisymm (ga _ (by decide) _ (by decide) (by decide)) (ga _ (by decide) _ (by decide) (by decide))
  have e12 : g {1,2} = g {0,1} := le_antisymm (ga _ (by decide) _ (by decide) (by decide)) (ga _ (by decide) _ (by decide) (by decide))
  have e13 : g {1,3} = g {0,1} := le_antisymm (ga _ (by decide) _ (by decide) (by decide)) (ga _ (by decide) _ (by decide) (by decide))
  have e23 : g {2,3} = g {0,1} := le_antisymm (ga _ (by decide) _ (by decide) (by decide)) (ga _ (by decide) _ (by decide) (by decide))
  have f13 : h {1,3} = h {0,1} := le_antisymm (hb _ (by decide) _ (by decide) (by decide)) (hb _ (by decide) _ (by decide) (by decide))
  have f23 : h {2,3} = h {0,2} := le_antisymm (hb _ (by decide) _ (by decide) (by decide)) (hb _ (by decide) _ (by decide) (by decide))
  rw [e02, e03, e12, e13, e23, f13, f23]
  have d0 := hb {0,1} (by decide) {1,2} (by decide) (by decide)
  have d1 := hb {0,2} (by decide) {1,2} (by decide) (by decide)
  have d2 := hb {0,3} (by decide) {0,1} (by decide) (by decide)
  have d3 := hb {0,3} (by decide) {0,2} (by decide) (by decide)
  nlinarith

theorem na_c0_9 (g h : Finset ℕ → ℝ)
    (ga : ∀ S ∈ (Finset.range 4).powersetCard 2, ∀ S' ∈ (Finset.range 4).powersetCard 2,
      S ∩ (∅ : Finset ℕ) ⊆ S' ∩ (∅ : Finset ℕ) → g S ≤ g S')
    (hb : ∀ S ∈ (Finset.range 4).powersetCard 2, ∀ S' ∈ (Finset.range 4).powersetCard 2,
      S ∩ ({1,3} : Finset ℕ) ⊆ S' ∩ ({1,3} : Finset ℕ) → h S ≤ h S') :
    6 * (g {0,1} * h {0,1} + g {0,2} * h {0,2} + g {0,3} * h {0,3} + g {1,2} * h {1,2} +
      g {1,3} * h {1,3} + g {2,3} * h {2,3}) ≤
      (g {0,1} + g {0,2} + g {0,3} + g {1,2} + g {1,3} + g {2,3}) *
      (h {0,1} + h {0,2} + h {0,3} + h {1,2} + h {1,3} + h {2,3}) := by
  have e02 : g {0,2} = g {0,1} := le_antisymm (ga _ (by decide) _ (by decide) (by decide)) (ga _ (by decide) _ (by decide) (by decide))
  have e03 : g {0,3} = g {0,1} := le_antisymm (ga _ (by decide) _ (by decide) (by decide)) (ga _ (by decide) _ (by decide) (by decide))
  have e12 : g {1,2} = g {0,1} := le_antisymm (ga _ (by decide) _ (by decide) (by decide)) (ga _ (by decide) _ (by decide) (by decide))
  have e13 : g {1,3} = g {0,1} := le_antisymm (ga _ (by decide) _ (by decide) (by decide)) (ga _ (by decide) _ (by decide) (by decide))
  have e23 : g {2,3} = g {0,1} := le_antisymm (ga _ (by decide) _ (by decide) (by decide)) (ga _ (by decide) _ (by decide) (by decide))
  have f12 : h {1,2} = h {0,1} := le_antisymm (hb _ (by decide) _ (by decide) (by decide)) (hb _ (by decide) _ (by decide) (by decide))
  have f23 : h {2,3} = h {0,3} := le_antisymm (hb _ (by decide) _ (by decide) (by decide)) (hb _ (by decide) _ (by decide) (by decide))
  rw [e02, e03, e12, e13, e23, f12, f23]
  have d0 := hb {0,1} (by decide) {1,3} (by decide) (by decide)
  have d1 := hb {0,2} (by decide) {0,1} (by decide) (by decide)
  have d2 := hb {0,2} (by decide) {0,3} (by decide) (by decide)
  have d3 := hb {0,3} (by decide) {1,3} (by decide) (by decide)
  nlinarith

theorem na_c0_10 (g h : Finset ℕ → ℝ)
    (ga : ∀ S ∈ (Finset.range 4).powersetCard 2, ∀ S' ∈ (Finset.range 4).powersetCard 2,
      S ∩ (∅ : Finset ℕ) ⊆ S' ∩ (∅ : Finset ℕ) → g S ≤ g S')
    (hb : ∀ S ∈ (Finset.range 4).powersetCard 2, ∀ S' ∈ (Finset.range 4).powersetCard 2,
      S ∩ ({2,3} : Finset ℕ) ⊆ S' ∩ ({2,3} : Finset ℕ) → h S ≤ h S') :
    6 * (g {0,1} * h {0,1} + g {0,2} * h {0,2} + g {0,3} * h {0,3} + g {1,2} * h {1,2} +
      g {1,3} * h {1,3} + g {2,3} * h {2,3}) ≤
      (g {0,1} + g {0,2} + g {0,3} + g {1,2} + g {1,3} + g {2,3}) *
      (h {0,1} + h {0,2} + h {0,3} + h {1,2} + h {1,3} + h {2,3}) := by
  have e02 : g {0,2} = g {0,1} := le_antisymm (ga _ (by decide) _ (by decide) (by decide)) (ga _ (by decide) _ (by decide) (by decide))
  have e03 : g {0,3} = g {0,1} := le_antisymm (ga _ (by decide) _ (by decide) (by decide)) (ga _ (by decide) _ (by decide) (by decide))
  have e12 : g {1,2} = g {0,1} := le_antisymm (ga _ (by decide) _ (by decide) (by decide)) (ga _ (by decide) _ (by decide) (by decide))
  have e13 : g {1,3} = g {0,1} := le_antisymm (ga _ (by decide) _ (by decide) (by decide)) (ga _ (by decide) _ (by decide) (by decide))
  have e23 : g {2,3} = g {0,1} := le_antisymm (ga _ (by decide) _ (by decide) (by decide)) (ga _ (by decide) _ (by decide) (by decide))
  have f12 : h {1,2} = h {0,2} := le_antisymm (hb _ (by decide) _ (by decide) (by decide)) (hb _ (by decide) _ (by decide) (by decide))
  have f13 : h {1,3} = h {0,3} := le_antisymm (hb _ (by decide) _ (by decide) (by decide)) (hb _ (by decide) _ (by decide) (by decide))
  rw [e02, e03, e12, e13, e23, f12, f13]
  have d0 := hb {0,1} (by decide) {0,2} (by decide) (by decide)
  have d1 := hb {0,1} (by decide) {0,3} (by decide) (by decide)
  have d2 := hb {0,2} (by decide) {2,3} (by decide) (by decide)
  have d3 := hb {0,3} (by decide) {2,3} (by decide) (by decide)
  nlinarith

theorem na_c0_11 (g h : Finset ℕ → ℝ)
    (ga : ∀ S ∈ (Finset.range 4).powersetCard 2, ∀ S' ∈ (Finset.range 4).powersetCard 2,
      S ∩ (∅ : Finset ℕ) ⊆ S' ∩ (∅ : Finset ℕ) → g S ≤ g S')
    (hb : ∀ S ∈ (Finset.range 4).powersetCard 2, ∀ S' ∈ (Finset.range 4).powersetCard 2,
      S ∩ ({0,1,2} : Finset ℕ) ⊆ S' ∩ ({0,1,2} : Finset ℕ) → h S ≤ h S') :
    6 * (g {0,1} * h {0,1} + g {0,2} * h {0,2} + g {0,3} * h {0,3} + g {1,2} * h {1,2} +
      g {1,3} * h {1,3} + g {2,3} * h {2,3}) ≤
      (g {0,1} + g {0,2} + g {0,3} + g {1,2} + g {1,3} + g {2,3}) *
      (h {0,1} + h {0,2} + h {0,3} + h {1,2} + h {1,3} + h {2,3}) := by
  have e02 : g {0,2} = g {0,1} := le_antisymm (ga _ (by decide) _ (by decide) (by decide)) (ga _ (by decide) _ (by decide) (by decide))
  have e03 : g {0,3} = g {0,1} := le_antisymm (ga _ (by decide) _ (by decide) (by decide)) (ga _ (by decide) _ (by decide) (by decide))
  have e12 : g {1,2} = g {0,1} := le_antisymm (ga _ (by decide) _ (by decide) (by decide)) (ga _ (by decide) _ (by decide) (by decide))
  have e13 : g {1,3} = g {0,1} := le_antisymm (ga _ (by decide) _ (by decide) (by decide)) (ga _ (by decide) _ (by decide) (by decide))
  have e23 : g {2,3} = g {0,1} := le_antisymm (ga _ (by decide) _ (by decide) (by decide)) (ga _ (by decide) _ (by decide) (by decide))
  rw [e02, e03, e12, e13, e23]
  have d0 := hb {0,3} (by decide) {0,1} (by decide) (by decide)
  have d1 := hb {0,3} (by decide) {0,2} (by decide) (by decide)
  have d2 := hb {1,3} (by decide) {0,1} (by decide) (by decide)
  have d3 := hb {1,3} (by decide) {1,2} (by decide) (by decide)
  have d4 := hb {2,3} (by decide) {0,2} (by decide) (by decide)
  have d5 := hb {2,3} (by decide) {1,2} (by decide) (by decide)
  nlinarith

theorem na_c0_12 (g h : Finset ℕ → ℝ)
    (ga : ∀ S ∈ (Finset.range 4).powersetCard 2, ∀ S' ∈ (Finset.range 4).powersetCard 2,
      S ∩ (∅ : Finset ℕ) ⊆ S' ∩ (∅ : Finset ℕ) → g S ≤ g S')
    (hb : ∀ S ∈ (Finset.range 4).powersetCard 2, ∀ S' ∈ (Finset.range 4).powersetCard 2,
      S ∩ ({0,1,3} : Finset ℕ) ⊆ S' ∩ ({0,1,3} : Finset ℕ) → h S ≤ h S') :
    6 * (g {0,1} * h {0,1} + g {0,2} * h {0,2} + g {0,3} * h {0,3} + g {1,2} * h {1,2} +
      g {1,3} * h {1,3} + g {2,3} * h {2,3}) ≤
      (g {0,1} + g {0,2} + g {0,3} + g {1,2} + g {1,3} + g {2,3}) *
      (h {0,1} + h {0,2} + h {0,3} + h {1,2} + h {1,3} + h {2,3}) := by
  have e02 : g {0,2} = g {0,1} := le_antisymm (ga _ (by decide) _ (by decide) (by decide)) (ga _ (by decide) _ (by decide) (by decide))
  have e03 : g {0,3} = g {0,1} := le_antisymm (ga _ (by decide) _ (by decide) (by decide)) (ga _ (by decide) _ (by decide) (by decide))
  have e12 : g {1,2} = g {0,1} := le_antisymm (ga _ (by decide) _ (by decide) (by decide)) (ga _ (by decide) _ (by decide) (by decide))
  have e13 : g {1,3} = g {0,1} := le_antisymm (ga _ (by decide) _ (by decide) (by decide)) (ga _ (by decide) _ (by decide) (by decide))
  have e23 : g {2,3} = g {0,1} := le_antisymm (ga _ (by decide) _ (by decide) (by decide)) (ga _ (by decide) _ (by decide) (by decide))
  rw [e02, e03, e12, e13, e23]
  have d0 := hb {0,2} (by decide) {0,1} (by decide) (by decide)
  have d1 := hb {0,2} (by decide) {0,3} (by decide) (by decide)
  have d2 := hb {1,2} (by decide) {0,1} (by decide) (by decide)
  have d3 := hb {1,2} (by decide) {1,3} (by decide) (by decide)
  have d4 := hb {2,3} (by decide) {0,3} (by decide) (by decide)
  have d5 := hb {2,3} (by decide) {1,3} (by decide) (by decide)
  nlinarith

theorem na_c0_13 (g h : Finset ℕ → ℝ)
    (ga : ∀ S ∈ (Finset.range 4).powersetCard 2, ∀ S' ∈ (Finset.range 4).powersetCard 2,
      S ∩ (∅ : Finset ℕ) ⊆ S' ∩ (∅ : Finset ℕ) → g S ≤ g S')
    (hb : ∀ S ∈ (Finset.range 4).powersetCard 2, ∀ S' ∈ (Finset.range 4).powersetCard 2,
      S ∩ ({0,2,3} : Finset ℕ) ⊆ S' ∩ ({0,2,3} : Finset ℕ) → h S ≤ h S') :
    6 * (g {0,1} * h {0,1} + g {0,2} * h {0,2} + g {0,3} * h {0,3} + g {1,2} * h {1,2} +
      g {1,3} * h {1,3} + g {2,3} * h {2,3}) ≤
      (g {0,1} + g {0,2} + g {0,3} + g {1,2} + g {1,3} + g {2,3}) *
      (h {0,1} + h {0,2} + h {0,3} + h {1,2} + h {1,3} + h {2,3}) := by
  have e02 : g {0,2} = g {0,1} := le_antisymm (ga _ (by decide) _ (by decide) (by decide)) (ga _ (by decide) _ (by decide) (by decide))
  have e03 : g {0,3} = g {0,1} := le_antisymm (ga _ (by decide) _ (by decide) (by decide)) (ga _ (by decide) _ (by decide) (by decide))
  have e12 : g {1,2} = g {0,1} := le_antisymm (ga _ (by decide) _ (by decide) (by decide)) (ga _ (by decide) _ (by decide) (by decide))
  have e13 : g {1,3} = g {0,1} := le_antisymm (ga _ (by decide) _ (by decide) (by decide)) (ga _ (by decide) _ (by decide) (by decide))
  have e23 : g {2,3} = g {0,1} := le_antisymm (ga _ (by decide) _ (by decide) (by decide)) (ga _ (by decide) _ (by decide) (by decide))
  rw [e02, e03, e12, e13, e23]
  have d0 := hb {0,1} (by decide) {0,2} (by decide) (by decide)
  have d1 := hb {0,1} (by decide) {0,3} (by decide) (by decide)
  have d2 := hb {1,2} (by decide) {0,2} (by decide) (by decide)
  have d3 := hb {1,2} (by decide) {2,3} (by decide) (by decide)
  have d4 := hb {1,3} (by decide) {0,3} (by decide) (by decide)
  have d5 := hb {1,3} (by decide) {2,3} (by decide) (by decide)
  nlinarith

theorem na_c0_14 (g h : Finset ℕ → ℝ)
    (ga : ∀ S ∈ (Finset.range 4).powersetCard 2, ∀ S' ∈ (Finset.range 4).powersetCard 2,
      S ∩ (∅ : Finset ℕ) ⊆ S' ∩ (∅ : Finset ℕ) → g S ≤ g S')
    (hb : ∀ S ∈ (Finset.range 4).powersetCard 2, ∀ S' ∈ (Finset.range 4).powersetCard 2,
      S ∩ ({1,2,3} : Finset ℕ) ⊆ S' ∩ ({1,2,3} : Finset ℕ) → h S ≤ h S') :
    6 * (g {0,1} * h {0,1} + g {0,2} * h {0,2} + g {0,3} * h {0,3} + g {1,2} * h {1,2} +
      g {1,3} * h {1,3} + g {2,3} * h {2,3}) ≤
      (g {0,1} + g {0,2} + g {0,3} + g {1,2} + g {1,3} + g {2,3}) *
      (h {0,1} + h {0,2} + h {0,3} + h {1,2} + h {1,3} + h {2,3}) := by
  have e02 : g {0,2} = g {0,1} := le_antisymm (ga _ (by decide) _ (by decide) (by decide)) (ga _ (by decide) _ (by decide) (by decide))
  have e03 : g {0,3} = g {0,1} := le_antisymm (ga _ (by decide) _ (by decide) (by decide)) (ga _ (by decide) _ (by decide) (by decide))
  have e12 : g {1,2} = g {0,1} := le_antisymm (ga _ (by decide) _ (by decide) (by decide)) (ga _ (by decide) _ (by decide) (by decide))
  have e13 : g {1,3} = g {0,1} := le_antisymm (ga _ (by decide) _ (by decide) (by decide)) (ga _ (by decide) _ (by decide) (by decide))
  have e23 : g {2,3} = g {0,1} := le_antisymm (ga _ (by decide) _ (by decide) (by decide)) (ga _ (by decide) _ (by decide) (by decide))
  rw [e02, e03, e12, e13, e23]
  have d0 := hb {0,1} (by decide) {1,2} (by decide) (by decide)
  have d1 := hb {0,1} (by decide) {1,3} (by decide) (by decide)
  have d2 := hb {0,2} (by decide) {1,2} (by decide) (by decide)
  have d3 := hb {0,2} (by decide) {2,3} (by decide) (by decide)
  have d4 := hb {0,3} (by decide) {1,3} (by decide) (by decide)
  have d5 := hb {0,3} (by decide) {2,3} (by decide) (by decide)
  nlinarith

theorem na_c0_15 (g h : Finset ℕ → ℝ)
    (ga : ∀ S ∈ (Finset.range 4).powersetCard 2, ∀ S' ∈ (Finset.range 4).powersetCard 2,
      S ∩ (∅ : Finset ℕ) ⊆ S' ∩ (∅ : Finset ℕ) → g S ≤ g S')
    (hb : ∀ S ∈ (Finset.range 4).powersetCard 2, ∀ S' ∈ (Finset.range 4).powersetCard 2,
      S ∩ ({0,1,2,3} : Finset ℕ) ⊆ S' ∩ ({0,1,2,3} : Finset ℕ) → h S ≤ h S') :
    6 * (g {0,1} * h {0,1} + g {0,2} * h {0,2} + g {0,3} * h {0,3} + g {1,2} * h {1,2} +
      g {1,3} * h {1,3} + g {2,3} * h {2,3}) ≤
      (g {0,1} + g {0,2} + g {0,3} + g {1,2} + g {1,3} + g {2,3}) *
      (h {0,1} + h {0,2} + h {0,3} + h {1,2} + h {1,3} + h {2,3}) := by
  have e02 : g {0,2} = g {0,1} := le_antisymm (ga _ (by decide) _ (by decide) (by decide)) (ga _ (by decide) _ (by decide) (by decide))
  have e03 : g {0,3} = g {0,1} := le_antisymm (ga _ (by decide) _ (by decide) (by decide)) (ga _ (by decide) _ (by decide) (by decide))
  have e12 : g {1,2} = g {0,1} := le_antisymm (ga _ (by decide) _ (by decide) (by decide)) (ga _ (by decide) _ (by decide) (by decide))
  have e13 : g {1,3} = g {0,1} := le_antisymm (ga _ (by decide) _ (by decide) (by decide)) (ga _ (by decide) _ (by decide) (by decide))
  have e23 : g {2,3} = g {0,1} := le_antisymm (ga _ (by decide) _ (by decide) (by decide)) (ga _ (by decide) _ (by decide) (by decide))
  rw [e02, e03, e12, e13, e23]
  nlinarith

theorem na_c1_0 (g h : Finset ℕ → ℝ)
    (ga : ∀ S ∈ (Finset.range 4).powersetCard 2, ∀ S' ∈ (Finset.range 4).powersetCard 2,
      S ∩ ({0} : Finset ℕ) ⊆ S' ∩ ({0} : Finset ℕ) → g S ≤ g S')
    (hb : ∀ S ∈ (Finset.range 4).powersetCard 2, ∀ S' ∈ (Finset.range 4).powersetCard 2,
      S ∩ (∅ : Finset ℕ) ⊆ S' ∩ (∅ : Finset ℕ) → h S ≤ h S') :
    6 * (g {0,1} * h {0,1} + g {0,2} * h {0,2} + g {0,3} * h {0,3} + g {1,2} * h {1,2} +
      g {1,3} * h {1,3} + g {2,3} * h {2,3}) ≤
      (g {0,1} + g {0,2} + g {0,3} + g {1,2} + g {1,3} + g {2,3}) *
      (h {0,1} + h {0,2} + h {0,3} + h {1,2} + h {1,3} + h {2,3}) := by
  have e02 : g {0,2} = g {0,1} := le_antisymm (ga _ (by decide) _ (by decide) (by decide)) (ga _ (by decide) _ (by decide) (by decide))
  have e03 : g {0,3} = g {0,1} := le_antisymm (ga _ (by decide) _ (by decide) (by decide)) (ga _ (by decide) _ (by decide) (by decide))
  have e13 : g {1,3} = g {1,2} := le_antisymm (ga _ (by decide) _ (by decide) (by decide)) (ga _ (by decide) _ (by decide) (by decide))
  have e23 : g {2,3} = g {1,2} := le_antisymm (ga _ (by decide) _ (by decide) (by decide)) (ga _ (by decide) _ (by decide) (by decide))
  have f02 : h {0,2} = h {0,1} := le_antisymm (hb _ (by decide) _ (by decide) (by decide)) (hb _ (by decide) _ (by decide) (by decide))
  have f03 : h {0,3} = h {0,1} := le_antisymm (hb _ (by decide) _ (by decide) (by decide)) (hb _ (by decide) _ (by decide) (by decide))
  have f12 : h {1,2} = h {0,1} := le_antisymm (hb _ (by decide) _ (by decide) (by decide)) (hb _ (by decide) _ (by decide) (by decide))
  have f13 : h {1,3} = h {0,1} := le_antisymm (hb _ (by decide) _ (by decide) (by decide)) (hb _ (by decide) _ (by decide) (by decide))
  have f23 : h {2,3} = h {0,1} := le_antisymm (hb _ (by decide) _ (by decide) (by decide)) (hb _ (by decide) _ (by decide) (by decide))
  rw [e02, e03, e13, e23, f02, f03, f12, f13, f23]
  have c0 := ga {1,2} (by decide) {0,1} (by decide) (by decide)
  nlinarith

theorem na_c1_2 (g h : Finset ℕ → ℝ)
    (ga : ∀ S ∈ (Finset.range 4).powersetCard 2, ∀ S' ∈ (Finset.range 4).powersetCard 2,
      S ∩ ({0} : Finset ℕ) ⊆ S' ∩ ({0} : Finset ℕ) → g S ≤ g S')
    (hb : ∀ S ∈ (Finset.range 4).powersetCard 2, ∀ S' ∈ (Finset.range 4).powersetCard 2,
      S ∩ ({1} : Finset ℕ) ⊆ S' ∩ ({1} : Finset ℕ) → h S ≤ h S') :
    6 * (g {0,1} * h {0,1} + g {0,2} * h {0,2} + g {0,3} * h {0,3} + g {1,2} * h {1,2} +
      g {1,3} * h {1,3} + g {2,3} * h {2,3}) ≤
      (g {0,1} + g {0,2} + g {0,3} + g {1,2} + g {1,3} + g {2,3}) *
      (h {0,1} + h {0,2} + h {0,3} + h {1,2} + h {1,3} + h {2,3}) := by
  have e02 : g {0,2} = g {0,1} := le_antisymm (ga _ (by decide) _ (by decide) (by decide)) (ga _ (by decide) _ (by decide) (by decide))
  have e03 : g {0,3} = g {0,1} := le_antisymm (ga _ (by decide) _ (by decide) (by decide)) (ga _ (by decide) _ (by decide) (by decide))
  have e13 : g {1,3} = g {1,2} := le_antisymm (ga _ (by decide) _ (by decide) (by decide)) (ga _ (by decide) _ (by decide) (by decide))
  have e23 : g {2,3} = g {1,2} := le_antisymm (ga _ (by decide) _ (by decide) (by decide)) (ga _ (by decide) _ (by decide) (by decide))
  have f03 : h {0,3} = h {0,2} := le_antisymm (hb _ (by decide) _ (by decide) (by decide)) (hb _ (by decide) _ (by decide) (by decide))
  have f12 : h {1,2} = h {0,1} := le_antisymm (hb _ (by decide) _ (by decide) (by decide)) (hb _ (by decide) _ (by decide) (by decide))
  have f13 : h {1,3} = h {0,1} := le_antisymm (hb _ (by decide) _ (by decide) (by decide)) (hb _ (by decide) _ (by decide) (by decide))
  have f23 : h {2,3} = h {0,2} := le_antisymm (hb _ (by decide) _ (by decide) (by decide)) (hb _ (by decide) _ (by decide) (by decide))
  rw [e02, e03, e13, e23, f03, f12, f13, f23]
  have c0 := ga {1,2} (by decide) {0,1} (by decide) (by decide)
  have d0 := hb {0,2} (by decide) {0,1} (by decide) (by decide)
  nlinarith [mul_nonneg (sub_nonneg.2 c0) (sub_nonneg.2 d0)]

theorem na_c1_3 (g h : Finset ℕ → ℝ)
    (ga : ∀ S ∈ (Finset.range 4).powersetCard 2, ∀ S' ∈ (Finset.range 4).powersetCard 2,
      S ∩ ({0} : Finset ℕ) ⊆ S' ∩ ({0} : Finset ℕ) → g S ≤ g S')
    (hb : ∀ S ∈ (Finset.range 4).powersetCard 2, ∀ S' ∈ (Finset.range 4).powersetCard 2,
      S ∩ ({2} : Finset ℕ) ⊆ S' ∩ ({2} : Finset ℕ) → h S ≤ h S') :
    6 * (g {0,1} * h {0,1} + g {0,2} * h {0,2} + g {0,3} * h {0,3} + g {1,2} * h {1,2} +
      g {1,3} * h {1,3} + g {2,3} * h {2,3}) ≤
      (g {0,1} + g {0,2} + g {0,3} + g {1,2} + g {1,3} + g {2,3}) *
      (h {0,1} + h {0,2} + h {0,3} + h {1,2} + h {1,3} + h {2,3}) := by
  have e02 : g {0,2} = g {0,1} := le_antisymm (ga _ (by decide) _ (by decide) (by decide)) (ga _ (by decide) _ (by decide) (by decide))
  have e03 : g {0,3} = g {0,1} := le_antisymm (ga _ (by decide) _ (by decide) (by decide)) (ga _ (by decide) _ (by decide) (by decide))
  have e13 : g {1,3} = g {1,2} := le_antisymm (ga _ (by decide) _ (by decide) (by decide)) (ga _ (by decide) _ (by decide) (by decide))
  have e23 : g {2,3} = g {1,2} := le_antisymm (ga _ (by decide) _ (by decide) (by decide)) (ga _ (by decide) _ (by decide) (by decide))
  have f03 : h {0,3} = h {0,1} := le_antisymm (hb _ (by decide) _ (by decide) (by decide)) (hb _ (by decide) _ (by decide) (by decide))
  have f12 : h {1,2} = h {0,2} := le_antisymm (hb _ (by decide) _ (by decide) (by decide)) (hb _ (by decide) _ (by decide) (by decide))
  have f13 : h {1,3} = h {0,1} := le_antisymm (hb _ (by decide) _ (by decide) (by decide)) (hb _ (by decide) _ (by decide) (by decide))
  have f23 : h {2,3} = h {0,2} := le_antisymm (hb _ (by decide) _ (by decide) (by decide)) (hb _ (by decide) _ (by decide) (by decide))
  rw [e02, e03, e13, e23, f03, f12, f13, f23]
  have c0 := ga {1,2} (by decide) {0,1} (by decide) (by decide)
  have d0 := hb {0,1} (by decide) {0,2} (by decide) (by decide)
  nlinarith [mul_nonneg (sub_nonneg.2 c0) (sub_nonneg.2 d0)]

theorem na_c1_4 (g h : Finset ℕ → ℝ)
    (ga : ∀ S ∈ (Finset.range 4).powersetCard 2, ∀ S' ∈ (Finset.range 4).powersetCard 2,
      S ∩ ({0} : Finset ℕ) ⊆ S' ∩ ({0} : Finset ℕ) → g S ≤ g S')
    (hb : ∀ S ∈ (Finset.range 4).powersetCard 2, ∀ S' ∈ (Finset.range 4).powersetCard 2,
      S ∩ ({3} : Finset ℕ) ⊆ S' ∩ ({3} : Finset ℕ) → h S ≤ h S') :
    6 * (g {0,1} * h {0,1} + g {0,2} * h {0,2} + g {0,3} * h {0,3} + g {1,2} * h {1,2} +
      g {1,3} * h {1,3} + g {2,3} * h {2,3}) ≤
      (g {0,1} + g {0,2} + g {0,3} + g {1,2} + g {1,3} + g {2,3}) *
      (h {0,1} + h {0,2} + h {0,3} + h {1,2} + h {1,3} + h {2,3}) := by
  have e02 : g {0,2} = g {0,1} := le_antisymm (ga _ (by decide) _ (by decide) (by decide)) (ga _ (by decide) _ (by decide) (by decide))
  have e03 : g {0,3} = g {0,1} := le_antisymm (ga _ (by decide) _ (by decide) (by decide)) (ga _ (by decide) _ (by decide) (by decide))
  have e13 : g {1,3} = g {1,2} := le_antisymm (ga _ (by decide) _ (by decide) (by decide)) (ga _ (by decide) _ (by decide) (by decide))
  have e23 : g {2,3} = g {1,2} := le_antisymm (ga _ (by decide) _ (by decide) (by decide)) (ga _ (by decide) _ (by decide) (by decide))
  have f02 : h {0,2} = h {0,1} := le_antisymm (hb _ (by decide) _ (by decide) (by decide)) (hb _ (by decide) _ (by decide) (by decide))
  have f12 : h {1,2} = h {0,1} := le_antisymm (hb _ (by decide) _ (by decide) (by decide)) (hb _ (by decide) _ (by decide) (by decide))
  have f13 : h {1,3} = h {0,3} := le_antisymm (hb _ (by decide) _ (by decide) (by decide)) (hb _ (by decide) _ (by decide) (by decide))
  have f23 : h {2,3} = h {0,3} := le_antisymm (hb _ (by decide) _ (by decide) (by decide)) (hb _ (by decide) _ (by decide) (by decide))
  rw [e02, e03, e13, e23, f02, f12, f13, f23]
  have c0 := ga {1,2} (by decide) {0,1} (by decide) (by decide)
  have d0 := hb {0,1} (by decide) {0,3} (by decide) (by decide)
  nlinarith [mul_nonneg (sub_nonneg.2 c0) (sub_nonneg.2 d0)]

theorem na_c1_8 (g h : Finset ℕ → ℝ)
    (ga : ∀ S ∈ (Finset.range 4).powersetCard 2, ∀ S' ∈ (Finset.range 4).powersetCard 2,
      S ∩ ({0} : Finset ℕ) ⊆ S' ∩ ({0} : Finset ℕ) → g S ≤ g S')
    (hb : ∀ S ∈ (Finset.range 4).powersetCard 2, ∀ S' ∈ (Finset.range 4).powersetCard 2,
      S ∩ ({1,2} : Finset ℕ) ⊆ S' ∩ ({1,2} : Finset ℕ) → h S ≤ h S') :
    6 * (g {0,1} * h {0,1} + g {0,2} * h {0,2} + g {0,3} * h {0,3} + g {1,2} * h {1,2} +
      g {1,3} * h {1,3} + g {2,3} * h {2,3}) ≤
      (g {0,1} + g {0,2} + g {0,3} + g {1,2} + g {1,3} + g {2,3}) *
      (h {0,1} + h {0,2} + h {0,3} + h {1,2} + h {1,3} + h {2,3}) := by
  have e02 : g {0,2} = g {0,1} := le_antisymm (ga _ (by decide) _ (by decide) (by decide)) (ga _ (by decide) _ (by decide) (by decide))
  have e03 : g {0,3} = g {0,1} := le_antisymm (ga _ (by decide) _ (by decide) (by decide)) (ga _ (by decide) _ (by decide) (by decide))
  have e13 : g {1,3} = g {1,2} := le_antisymm (ga _ (by decide) _ (by decide) (by decide)) (ga _ (by decide) _ (by decide) (by decide))
  have e23 : g {2,3} = g {1,2} := le_antisymm (ga _ (by decide) _ (by decide) (by decide)) (ga _ (by decide) _ (by decide) (by decide))
  have f13 : h {1,3} = h {0,1} := le_antisymm (hb _ (by decide) _ (by decide) (by decide)) (hb _ (by decide) _ (by decide) (by decide))
  have f23 : h {2,3} = h {0,2} := le_antisymm (hb _ (by decide) _ (by decide) (by decide)) (hb _ (by decide) _ (by decide) (by decide))
  rw [e02, e03, e13, e23, f13, f23]
  have c0 := ga {1,2} (by decide) {0,1} (by decide) (by decide)
  have d0 := hb {0,1} (by decide) {1,2} (by decide) (by decide)
  have d1 := hb {0,2} (by decide) {1,2} (by decide) (by decide)
  have d2 := hb {0,3} (by decide) {0,1} (by decide) (by decide)
  have d3 := hb {0,3} (by decide) {0,2} (by decide) (by decide)
  nlinarith [mul_nonneg (sub_nonneg.2 c0) (sub_nonneg.2 d0), mul_nonneg (sub_nonneg.2 c0) (sub_nonneg.2 d1), mul_nonneg (sub_nonneg.2 c0) (sub_nonneg.2 d2), mul_nonneg (sub_nonneg.2 c0) (sub_nonneg.2 d3)]

theorem na_c1_9 (g h : Finset ℕ → ℝ)
    (ga : ∀ S ∈ (Finset.range 4).powersetCard 2, ∀ S' ∈ (Finset.range 4).powersetCard 2,
      S ∩ ({0} : Finset ℕ) ⊆ S' ∩ ({0} : Finset ℕ) → g S ≤ g S')
    (hb : ∀ S ∈ (Finset.range 4).powersetCard 2, ∀ S' ∈ (Finset.range 4).powersetCard 2,
      S ∩ ({1,3} : Finset ℕ) ⊆ S' ∩ ({1,3} : Finset ℕ) → h S ≤ h S') :
    6 * (g {0,1} * h {0,1} + g {0,2} * h {0,2} + g {0,3} * h {0,3} + g {1,2} * h {1,2} +
      g {1,3} * h {1,3} + g {2,3} * h {2,3}) ≤
      (g {0,1} + g {0,2} + g {0,3} + g {1,2} + g {1,3} + g {2,3}) *
      (h {0,1} + h {0,2} + h {0,3} + h {1,2} + h {1,3} + h {2,3}) := by
  have e02 : g {0,2} = g {0,1} := le_antisymm (ga _ (by decide) _ (by decide) (by decide)) (ga _ (by decide) _ (by decide) (by decide))
  have e03 : g {0,3} = g {0,1} := le_antisymm (ga _ (by decide) _ (by decide) (by decide)) (ga _ (by decide) _ (by decide) (by decide))
  have e13 : g {1,3} = g {1,2} := le_antisymm (ga _ (by decide) _ (by decide) (by decide)) (ga _ (by decide) _ (by decide) (by decide))
  have e23 : g {2,3} = g {1,2} := le_antisymm (ga _ (by decide) _ (by decide) (by decide)) (ga _ (by decide) _ (by decide) (by decide))
  have f12 : h {1,2} = h {0,1} := le_antisymm (hb _ (by decide) _ (by decide) (by decide)) (hb _ (by decide) _ (by decide) (by decide))
  have f23 : h {2,3} = h {0,3} := le_antisymm (hb _ (by decide) _ (by decide) (by decide)) (hb _ (by decide) _ (by decide) (by decide))
  rw [e02, e03, e13, e23, f12, f23]
  have c0 := ga {1,2} (by decide) {0,1} (by decide) (by decide)
  have d0 := hb {0,1} (by decide) {1,3} (by decide) (by decide)
  have d1 := hb {0,2} (by decide) {0,1} (by decide) (by decide)
  have d2 := hb {0,2} (by decide) {0,3} (by decide) (by decide)
  have d3 := hb {0,3} (by decide) {1,3} (by decide) (by decide)
  nlinarith [mul_nonneg (sub_nonneg.2 c0) (sub_nonneg.2 d0), mul_nonneg (sub_nonneg.2 c0) (sub_nonneg.2 d1), mul_nonneg (sub_nonneg.2 c0) (sub_nonneg.2 d2), mul_nonneg (sub_nonneg.2 c0) (sub_nonneg.2 d3)]

theorem na_c1_10 (g h : Finset ℕ → ℝ)
    (ga : ∀ S ∈ (Finset.range 4).powersetCard 2, ∀ S' ∈ (Finset.range 4).powersetCard 2,
      S ∩ ({0} : Finset ℕ) ⊆ S' ∩ ({0} : Finset ℕ) → g S ≤ g S')
    (hb : ∀ S ∈ (Finset.range 4).powersetCard 2, ∀ S' ∈ (Finset.range 4).powersetCard 2,
      S ∩ ({2,3} : Finset ℕ) ⊆ S' ∩ ({2,3} : Finset ℕ) → h S ≤ h S') :
    6 * (g {0,1} * h {0,1} + g {0,2} * h {0,2} + g {0,3} * h {0,3} + g {1,2} * h {1,2} +
      g {1,3} * h {1,3} + g {2,3} * h {2,3}) ≤
      (g {0,1} + g {0,2} + g {0,3} + g {1,2} + g {1,3} + g {2,3}) *
      (h {0,1} + h {0,2} + h {0,3} + h {1,2} + h {1,3} + h {2,3}) := by
  have e02 : g {0,2} = g {0,1} := le_antisymm (ga _ (by decide) _ (by decide) (by decide)) (ga _ (by decide) _ (by decide) (by decide))
  have e03 : g {0,3} = g {0,1} := le_antisymm (ga _ (by decide) _ (by decide) (by decide)) (ga _ (by decide) _ (by decide) (by decide))
  have e13 : g {1,3} = g {1,2} := le_antisymm (ga _ (by decide) _ (by decide) (by decide)) (ga _ (by decide) _ (by decide) (by decide))
  have e23 : g {2,3} = g {1,2} := le_antisymm (ga _ (by decide) _ (by decide) (by decide)) (ga _ (by decide) _ (by decide) (by decide))
  have f12 : h {1,2} = h {0,2} := le_antisymm (hb _ (by decide) _ (by decide) (by decide)) (hb _ (by decide) _ (by decide) (by decide))
  have f13 : h {1,3} = h {0,3} := le_antisymm (hb _ (by decide) _ (by decide) (by decide)) (hb _ (by decide) _ (by decide) (by decide))
  rw [e02, e03, e13, e23, f12, f13]
  have c0 := ga {1,2} (by decide) {0,1} (by decide) (by decide)
  have d0 := hb {0,1} (by decide) {0,2} (by decide) (by decide)
  have d1 := hb {0,1} (by decide) {0,3} (by decide) (by decide)
  have d2 := hb {0,2} (by decide) {2,3} (by decide) (by decide)
  have d3 := hb {0,3} (by decide) {2,3} (by decide) (by decide)
  nlinarith [mul_nonneg (sub_nonneg.2 c0) (sub_nonneg.2 d0), mul_nonneg (sub_nonneg.2 c0) (sub_nonneg.2 d1), mul_nonneg (sub_nonneg.2 c0) (sub_nonneg.2 d2), mul_nonneg (sub_nonneg.2 c0) (sub_nonneg.2 d3)]

theorem na_c1_14 (g h : Finset ℕ → ℝ)
    (ga : ∀ S ∈ (Finset.range 4).powersetCard 2, ∀ S' ∈ (Finset.range 4).powersetCard 2,
      S ∩ ({0} : Finset ℕ) ⊆ S' ∩ ({0} : Finset ℕ) → g S ≤ g S')
    (hb : ∀ S ∈ (Finset.range 4).powersetCard 2, ∀ S' ∈ (Finset.range 4).powersetCard 2,
      S ∩ ({1,2,3} : Finset ℕ) ⊆ S' ∩ ({1,2,3} : Finset ℕ) → h S ≤ h S') :
    6 * (g {0,1} * h {0,1} + g {0,2} * h {0,2} + g {0,3} * h {0,3} + g {1,2} * h {1,2} +
      g {1,3} * h {1,3} + g {2,3} * h {2,3}) ≤
      (g {0,1} + g {0,2} + g {0,3} + g {1,2} + g {1,3} + g {2,3}) *
      (h {0,1} + h {0,2} + h {0,3} + h {1,2} + h {1,3} + h {2,3}) := by
  have e02 : g {0,2} = g {0,1} := le_antisymm (ga _ (by decide) _ (by decide) (by decide)) (ga _ (by decide) _ (by decide) (by decide))
  have e03 : g {0,3} = g {0,1} := le_antisymm (ga _ (by decide) _ (by decide) (by decide)) (ga _ (by decide) _ (by decide) (by decide))
  have e13 : g {1,3} = g {1,2} := le_antisymm (ga _ (by decide) _ (by decide) (by decide)) (ga _ (by decide) _ (by decide) (by decide))
  have e23 : g {2,3} = g {1,2} := le_antisymm (ga _ (by decide) _ (by decide) (by decide)) (ga _ (by decide) _ (by decide) (by decide))
  rw [e02, e03, e13, e23]
  have c0 := ga {1,2} (by decide) {0,1} (by decide) (by decide)
  have d0 := hb {0,1} (by decide) {1,2} (by decide) (by decide)
  have d1 := hb {0,1} (by decide) {1,3} (by decide) (by decide)
  have d2 := hb {0,2} (by decide) {1,2} (by decide) (by decide)
  have d3 := hb {0,2} (by decide) {2,3} (by decide) (by decide)
  have d4 := hb {0,3} (by decide) {1,3} (by decide) (by decide)
  have d5 := hb {0,3} (by decide) {2,3} (by decide) (by decide)
  nlinarith [mul_nonneg (sub_nonneg.2 c0) (sub_nonneg.2 d0), mul_nonneg (sub_nonneg.2 c0) (sub_nonneg.2 d1), mul_nonneg (sub_nonneg.2 c0) (sub_nonneg.2 d2), mul_nonneg (sub_nonneg.2 c0) (sub_nonneg.2 d3), mul_nonneg (sub_nonneg.2 c0) (sub_nonneg.2 d4), mul_nonneg (sub_nonneg.2 c0) (sub_nonneg.2 d5)]

theorem na_c2_0 (g h : Finset ℕ → ℝ)
    (ga : ∀ S ∈ (Finset.range 4).powersetCard 2, ∀ S' ∈ (Finset.range 4).powersetCard 2,
      S ∩ ({1} : Finset ℕ) ⊆ S' ∩ ({1} : Finset ℕ) → g S ≤ g S')
    (hb : ∀ S ∈ (Finset.range 4).powersetCard 2, ∀ S' ∈ (Finset.range 4).powersetCard 2,
      S ∩ (∅ : Finset ℕ) ⊆ S' ∩ (∅ : Finset ℕ) → h S ≤ h S') :
    6 * (g {0,1} * h {0,1} + g {0,2} * h {0,2} + g {0,3} * h {0,3} + g {1,2} * h {1,2} +
      g {1,3} * h {1,3} + g {2,3} * h {2,3}) ≤
      (g {0,1} + g {0,2} + g {0,3} + g {1,2} + g {1,3} + g {2,3}) *
      (h {0,1} + h {0,2} + h {0,3} + h {1,2} + h {1,3} + h {2,3}) := by
  have e03 : g {0,3} = g {0,2} := le_antisymm (ga _ (by decide) _ (by decide) (by decide)) (ga _ (by decide) _ (by decide) (by decide))
  have e12 : g {1,2} = g {0,1} := le_antisymm (ga _ (by decide) _ (by decide) (by decide)) (ga _ (by decide) _ (by decide) (by decide))
  have e13 : g {1,3} = g {0,1} := le_antisymm (ga _ (by decide) _ (by decide) (by decide)) (ga _ (by decide) _ (by decide) (by decide))
  have e23 : g {2,3} = g {0,2} := le_antisymm (ga _ (by decide) _ (by decide) (by decide)) (ga _ (by decide) _ (by decide) (by decide))
  have f02 : h {0,2} = h {0,1} := le_antisymm (hb _ (by decide) _ (by decide) (by decide)) (hb _ (by decide) _ (by decide) (by decide))
  have f03 : h {0,3} = h {0,1} := le_antisymm (hb _ (by decide) _ (by decide) (by decide)) (hb _ (by decide) _ (by decide) (by decide))
  have f12 : h {1,2} = h {0,1} := le_antisymm (hb _ (by decide) _ (by decide) (by decide)) (hb _ (by decide) _ (by decide) (by decide))
  have f13 : h {1,3} = h {0,1} := le_antisymm (hb _ (by decide) _ (by decide) (by decide)) (hb _ (by decide) _ (by decide) (by decide))
  have f23 : h {2,3} = h {0,1} := le_antisymm (hb _ (by decide) _ (by decide) (by decide)) (hb _ (by decide) _ (by decide) (by decide))
  rw [e03, e12, e13, e23, f02, f03, f12, f13, f23]
  have c0 := ga {0,2} (by decide) {0,1} (by decide) (by decide)
  nlinarith

theorem na_c2_1 (g h : Finset ℕ → ℝ)
    (ga : ∀ S ∈ (Finset.range 4).powersetCard 2, ∀ S' ∈ (Finset.range 4).powersetCard 2,
      S ∩ ({1} : Finset ℕ) ⊆ S' ∩ ({1} : Finset ℕ) → g S ≤ g S')
    (hb : ∀ S ∈ (Finset.range 4).powersetCard 2, ∀ S' ∈ (Finset.range 4).powersetCard 2,
      S ∩ ({0} : Finset ℕ) ⊆ S' ∩ ({0} : Finset ℕ) → h S ≤ h S') :
    6 * (g {0,1} * h {0,1} + g {0,2} * h {0,2} + g {0,3} * h {0,3} + g {1,2} * h {1,2} +
      g {1,3} * h {1,3} + g {2,3} * h {2,3}) ≤
      (g {0,1} + g {0,2} + g {0,3} + g {1,2} + g {1,3} + g {2,3}) *
      (h {0,1} + h {0,2} + h {0,3} + h {1,2} + h {1,3} + h {2,3}) := by
  have e03 : g {0,3} = g {0,2} := le_antisymm (ga _ (by decide) _ (by decide) (by decide)) (ga _ (by decide) _ (by decide) (by decide))
  have e12 : g {1,2} = g {0,1} := le_antisymm (ga _ (by decide) _ (by decide) (by decide)) (ga _ (by decide) _ (by decide) (by decide))
  have e13 : g {1,3} = g {0,1} := le_antisymm (ga _ (by decide) _ (by decide) (by decide)) (ga _ (by decide) _ (by decide) (by decide))
  have e23 : g {2,3} = g {0,2} := le_antisymm (ga _ (by decide) _ (by decide) (by decide)) (ga _ (by decide) _ (by decide) (by decide))
  have f02 : h {0,2} = h {0,1} := le_antisymm (hb _ (by decide) _ (by decide) (by decide)) (hb _ (by decide) _ (by decide) (by decide))
  have f03 : h {0,3} = h {0,1} := le_antisymm (hb _ (by decide) _ (by decide) (by decide)) (hb _ (by decide) _ (by decide) (by decide))
  have f13 : h {1,3} = h {1,2} := le_antisymm (hb _ (by decide) _ (by decide) (by decide)) (hb _ (by decide) _ (by decide) (by decide))
  have f23 : h {2,3} = h {1,2} := le_antisymm (hb _ (by decide) _ (by decide) (by decide)) (hb _ (by decide) _ (by decide) (by decide))
  rw [e03, e12, e13, e23, f02, f03, f13, f23]
  have c0 := ga {0,2} (by decide) {0,1} (by decide) (by decide)
  have d0 := hb {1,2} (by decide) {0,1} (by decide) (by decide)
  nlinarith [mul_nonneg (sub_nonneg.2 c0) (sub_nonneg.2 d0)]

theorem na_c2_3 (g h : Finset ℕ → ℝ)
    (ga : ∀ S ∈ (Finset.range 4).powersetCard 2, ∀ S' ∈ (Finset.range 4).powersetCard 2,
      S ∩ ({1} : Finset ℕ) ⊆ S' ∩ ({1} : Finset ℕ) → g S ≤ g S')
    (hb : ∀ S ∈ (Finset.range 4).powersetCard 2, ∀ S' ∈ (Finset.range 4).powersetCard 2,
      S ∩ ({2} : Finset ℕ) ⊆ S' ∩ ({2} : Finset ℕ) → h S ≤ h S') :
    6 * (g {0,1} * h {0,1} + g {0,2} * h {0,2} + g {0,3} * h {0,3} + g {1,2} * h {1,2} +
      g {1,3} * h {1,3} + g {2,3} * h {2,3}) ≤
      (g {0,1} + g {0,2} + g {0,3} + g {1,2} + g {1,3} + g {2,3}) *
      (h {0,1} + h {0,2} + h {0,3} + h {1,2} + h {1,3} + h {2,3}) := by
  have e03 : g {0,3} = g {0,2} := le_antisymm (ga _ (by decide) _ (by decide) (by decide)) (ga _ (by decide) _ (by decide) (by decide))
  have e12 : g {1,2} = g {0,1} := le_antisymm (ga _ (by decide) _ (by decide) (by decide)) (ga _ (by decide) _ (by decide) (by decide))
  have e13 : g {1,3} = g {0,1} := le_antisymm (ga _ (by decide) _ (by decide) (by decide)) (ga _ (by decide) _ (by decide) (by decide))
  have e23 : g {2,3} = g {0,2} := le_antisymm (ga _ (by decide) _ (by decide) (by decide)) (ga _ (by decide) _ (by decide) (by decide))
  have f03 : h {0,3} = h {0,1} := le_antisymm (hb _ (by decide) _ (by decide) (by decide)) (hb _ (by decide) _ (by decide) (by decide))
  have f12 : h {1,2} = h {0,2} := le_antisymm (hb _ (by decide) _ (by decide) (by decide)) (hb _ (by decide) _ (by decide) (by decide))
  have f13 : h {1,3} = h {0,1} := le_antisymm (hb _ (by decide) _ (by decide) (by decide)) (hb _ (by decide) _ (by decide) (by decide))
  have f23 : h {2,3} = h {0,2} := le_antisymm (hb _ (by decide) _ (by decide) (by decide)) (hb _ (by decide) _ (by decide) (by decide))
  rw [e03, e12, e13, e23, f03, f12, f13, f23]
  have c0 := ga {0,2} (by decide) {0,1} (by decide) (by decide)
  have d0 := hb {0,1} (by decide) {0,2} (by decide) (by decide)
  nlinarith [mul_nonneg (sub_nonneg.2 c0) (sub_nonneg.2 d0)]

theorem na_c2_4 (g h : Finset ℕ → ℝ)
    (ga : ∀ S ∈ (Finset.range 4).powersetCard 2, ∀ S' ∈ (Finset.range 4).powersetCard 2,
      S ∩ ({1} : Finset ℕ) ⊆ S' ∩ ({1} : Finset ℕ) → g S ≤ g S')
    (hb : ∀ S ∈ (Finset.range 4).powersetCard 2, ∀ S' ∈ (Finset.range 4).powersetCard 2,
      S ∩ ({3} : Finset ℕ) ⊆ S' ∩ ({3} : Finset ℕ) → h S ≤ h S') :
    6 * (g {0,1} * h {0,1} + g {0,2} * h {0,2} + g {0,3} * h {0,3} + g {1,2} * h {1,2} +
      g {1,3} * h {1,3} + g {2,3} * h {2,3}) ≤
      (g {0,1} + g {0,2} + g {0,3} + g {1,2} + g {1,3} + g {2,3}) *
      (h {0,1} + h {0,2} + h {0,3} + h {1,2} + h {1,3} + h {2,3}) := by
  have e03 : g {0,3} = g {0,2} := le_antisymm (ga _ (by decide) _ (by decide) (by decide)) (ga _ (by decide) _ (by decide) (by decide))
  have e12 : g {1,2} = g {0,1} := le_antisymm (ga _ (by decide) _ (by decide) (by decide)) (ga _ (by decide) _ (by decide) (by decide))
  have e13 : g {1,3} = g {0,1} := le_antisymm (ga _ (by decide) _ (by decide) (by decide)) (ga _ (by decide) _ (by decide) (by decide))
  have e23 : g {2,3} = g {0,2} := le_antisymm (ga _ (by decide) _ (by decide) (by decide)) (ga _ (by decide) _ (by decide) (by decide))
  have f02 : h {0,2} = h {0,1} := le_antisymm (hb _ (by decide) _ (by decide) (by decide)) (hb _ (by decide) _ (by decide) (by decide))
  have f12 : h {1,2} = h {0,1} := le_antisymm (hb _ (by decide) _ (by decide) (by decide)) (hb _ (by decide) _ (by decide) (by decide))
  have f13 : h {1,3} = h {0,3} := le_antisymm (hb _ (by decide) _ (by decide) (by decide)) (hb _ (by decide) _ (by decide) (by decide))
  have f23 : h {2,3} = h {0,3} := le_antisymm (hb _ (by decide) _ (by decide) (by decide)) (hb _ (by decide) _ (by decide) (by decide))
  rw [e03, e12, e13, e23, f02, f12, f13, f23]
  have c0 := ga {0,2} (by decide) {0,1} (by decide) (by decide)
  have d0 := hb {0,1} (by decide) {0,3} (by decide) (by decide)
  nlinarith [mul_nonneg (sub_nonneg.2 c0) (sub_nonneg.2 d0)]

theorem na_c2_6 (g h : Finset ℕ → ℝ)
    (ga : ∀ S ∈ (Finset.range 4).powersetCard 2, ∀ S' ∈ (Finset.range 4).powersetCard 2,
      S ∩ ({1} : Finset ℕ) ⊆ S' ∩ ({1} : Finset ℕ) → g S ≤ g S')
    (hb : ∀ S ∈ (Finset.range 4).powersetCard 2, ∀ S' ∈ (Finset.range 4).powersetCard 2,
      S ∩ ({0,2} : Finset ℕ) ⊆ S' ∩ ({0,2} : Finset ℕ) → h S ≤ h S') :
    6 * (g {0,1} * h {0,1} + g {0,2} * h {0,2} + g {0,3} * h {0,3} + g {1,2} * h {1,2} +
      g {1,3} * h {1,3} + g {2,3} * h {2,3}) ≤
      (g {0,1} + g {0,2} + g {0,3} + g {1,2} + g {1,3} + g {2,3}) *
      (h {0,1} + h {0,2} + h {0,3} + h {1,2} + h {1,3} + h {2,3}) := by
  have e03 : g {0,3} = g {0,2} := le_antisymm (ga _ (by decide) _ (by decide) (by decide)) (ga _ (by decide) _ (by decide) (by decide))
  have e12 : g {1,2} = g {0,1} := le_antisymm (ga _ (by decide) _ (by decide) (by decide)) (ga _ (by decide) _ (by decide) (by decide))
  have e13 : g {1,3} = g {0,1} := le_antisymm (ga _ (by decide) _ (by decide) (by decide)) (ga _ (by decide) _ (by decide) (by decide))
  have e23 : g {2,3} = g {0,2} := le_antisymm (ga _ (by decide) _ (by decide) (by decide)) (ga _ (by decide) _ (by decide) (by decide))
  have f03 : h {0,3} = h {0,1} := le_antisymm (hb _ (by decide) _ (by decide) (by decide)) (hb _ (by decide) _ (by decide) (by decide))
  have f23 : h {2,3} = h {1,2} := le_antisymm (hb _ (by decide) _ (by decide) (by decide)) (hb _ (by decide) _ (by decide) (by decide))
  rw [e03, e12, e13, e23, f03, f23]
  have c0 := ga {0,2} (by decide) {0,1} (by decide) (by decide)
  have d0 := hb {0,1} (by decide) {0,2} (by decide) (by decide)
  have d1 := hb {1,2} (by decide) {0,2} (by decide) (by decide)
  have d2 := hb {1,3} (by decide) {0,1} (by decide) (by decide)
  have d3 := hb {1,3} (by decide) {1,2} (by decide) (by decide)
  nlinarith [mul_nonneg (sub_nonneg.2 c0) (sub_nonneg.2 d0), mul_nonneg (sub_nonneg.2 c0) (sub_nonneg.2 d1), mul_nonneg (sub_nonneg.2 c0) (sub_nonneg.2 d2), mul_nonneg (sub_nonneg.2 c0) (sub_nonneg.2 d3)]

theorem na_c2_7 (g h : Finset ℕ → ℝ)
    (ga : ∀ S ∈ (Finset.range 4).powersetCard 2, ∀ S' ∈ (Finset.range 4).powersetCard 2,
      S ∩ ({1} : Finset ℕ) ⊆ S' ∩ ({1} : Finset ℕ) → g S ≤ g S')
    (hb : ∀ S ∈ (Finset.range 4).powersetCard 2, ∀ S' ∈ (Finset.range 4).powersetCard 2,
      S ∩ ({0,3} : Finset ℕ) ⊆ S' ∩ ({0,3} : Finset ℕ) → h S ≤ h S') :
    6 * (g {0,1} * h {0,1} + g {0,2} * h {0,2} + g {0,3} * h {0,3} + g {1,2} * h {1,2} +
      g {1,3} * h {1,3} + g {2,3} * h {2,3}) ≤
      (g {0,1} + g {0,2} + g {0,3} + g {1,2} + g {1,3} + g {2,3}) *
      (h {0,1} + h {0,2} + h {0,3} + h {1,2} + h {1,3} + h {2,3}) := by
  have e03 : g {0,3} = g {0,2} := le_antisymm (ga _ (by decide) _ (by decide) (by decide)) (ga _ (by decide) _ (by decide) (by decide))
  have e12 : g {1,2} = g {0,1} := le_antisymm (ga _ (by decide) _ (by decide) (by decide)) (ga _ (by decide) _ (by decide) (by decide))
  have e13 : g {1,3} = g {0,1} := le_antisymm (ga _ (by decide) _ (by decide) (by decide)) (ga _ (by decide) _ (by decide) (by decide))
  have e23 : g {2,3} = g {0,2} := le_antisymm (ga _ (by decide) _ (by decide) (by decide)) (ga _ (by decide) _ (by decide) (by decide))
  have f02 : h {0,2} = h {0,1} := le_antisymm (hb _ (by decide) _ (by decide) (by decide)) (hb _ (by decide) _ (by decide) (by decide))
  have f23 : h {2,3} = h {1,3} := le_antisymm (hb _ (by decide) _ (by decide) (by decide)) (hb _ (by decide) _ (by decide) (by decide))
  rw [e03, e12, e13, e23, f02, f23]
  have c0 := ga {0,2} (by decide) {0,1} (by decide) (by decide)
  have d0 := hb {0,1} (by decide) {0,3} (by decide) (by decide)
  have d1 := hb {1,2} (by decide) {0,1} (by decide) (by decide)
  have d2 := hb {1,2} (by decide) {1,3} (by decide) (by decide)
  have d3 := hb {1,3} (by decide) {0,3} (by decide) (by decide)
  nlinarith [mul_nonneg (sub_nonneg.2 c0) (sub_nonneg.2 d0), mul_nonneg (sub_nonneg.2 c0) (sub_nonneg.2 d1), mul_nonneg (sub_nonneg.2 c0) (sub_nonneg.2 d2), mul_nonneg (sub_nonneg.2 c0) (sub_nonneg.2 d3)]

theorem na_c2_10 (g h : Finset ℕ → ℝ)
    (ga : ∀ S ∈ (Finset.range 4).powersetCard 2, ∀ S' ∈ (Finset.range 4).powersetCard 2,
      S ∩ ({1} : Finset ℕ) ⊆ S' ∩ ({1} : Finset ℕ) → g S ≤ g S')
    (hb : ∀ S ∈ (Finset.range 4).powersetCard 2, ∀ S' ∈ (Finset.range 4).powersetCard 2,
      S ∩ ({2,3} : Finset ℕ) ⊆ S' ∩ ({2,3} : Finset ℕ) → h S ≤ h S') :
    6 * (g {0,1} * h {0,1} + g {0,2} * h {0,2} + g {0,3} * h {0,3} + g {1,2} * h {1,2} +
      g {1,3} * h {1,3} + g {2,3} * h {2,3}) ≤
      (g {0,1} + g {0,2} + g {0,3} + g {1,2} + g {1,3} + g {2,3}) *
      (h {0,1} + h {0,2} + h {0,3} + h {1,2} + h {1,3} + h {2,3}) := by
  have e03 : g {0,3} = g {0,2} := le_antisymm (ga _ (by decide) _ (by decide) (by decide)) (ga _ (by decide) _ (by decide) (by decide))
  have e12 : g {1,2} = g {0,1} := le_antisymm (ga _ (by decide) _ (by decide) (by decide)) (ga _ (by decide) _ (by decide) (by decide))
  have e13 : g {1,3} = g {0,1} := le_antisymm (ga _ (by decide) _ (by decide) (by decide)) (ga _ (by decide) _ (by decide) (by decide))
  have e23 : g {2,3} = g {0,2} := le_antisymm (ga _ (by decide) _ (by decide) (by decide)) (ga _ (by decide) _ (by decide) (by decide))
  have f12 : h {1,2} = h {0,2} := le_antisymm (hb _ (by decide) _ (by decide) (by decide)) (hb _ (by decide) _ (by decide) (by decide))
  have f13 : h {1,3} = h {0,3} := le_antisymm (hb _ (by decide) _ (by decide) (by decide)) (hb _ (by decide) _ (by decide) (by decide))
  rw [e03, e12, e13, e23, f12, f13]
  have c0 := ga {0,2} (by decide) {0,1} (by decide) (by decide)
  have d0 := hb {0,1} (by decide) {0,2} (by decide) (by decide)
  have d1 := hb {0,1} (by decide) {0,3} (by decide) (by decide)
  have d2 := hb {0,2} (by decide) {2,3} (by decide) (by decide)
  have d3 := hb {0,3} (by decide) {2,3} (by decide) (by decide)
  nlinarith [mul_nonneg (sub_nonneg.2 c0) (sub_nonneg.2 d0), mul_nonneg (sub_nonneg.2 c0) (sub_nonneg.2 d1), mul_nonneg (sub_nonneg.2 c0) (sub_nonneg.2 d2), mul_nonneg (sub_nonneg.2 c0) (sub_nonneg.2 d3)]

theorem na_c2_13 (g h : Finset ℕ → ℝ)
    (ga : ∀ S ∈ (Finset.range 4).powersetCard 2, ∀ S' ∈ (Finset.range 4).powersetCard 2,
      S ∩ ({1} : Finset ℕ) ⊆ S' ∩ ({1} : Finset ℕ) → g S ≤ g S')
    (hb : ∀ S ∈ (Finset.range 4).powersetCard 2, ∀ S' ∈ (Finset.range 4).powersetCard 2,
      S ∩ ({0,2,3} : Finset ℕ) ⊆ S' ∩ ({0,2,3} : Finset ℕ) → h S ≤ h S') :
    6 * (g {0,1} * h {0,1} + g {0,2} * h {0,2} + g {0,3} * h {0,3} + g {1,2} * h {1,2} +
      g {1,3} * h {1,3} + g {2,3} * h {2,3}) ≤
      (g {0,1} + g {0,2} + g {0,3} + g {1,2} + g {1,3} + g {2,3}) *
      (h {0,1} + h {0,2} + h {0,3} + h {1,2} + h {1,3} + h {2,3}) := by
  have e03 : g {0,3} = g {0,2} := le_antisymm (ga _ (by decide) _ (by decide) (by decide)) (ga _ (by decide) _ (by decide) (by decide))
  have e12 : g {1,2} = g {0,1} := le_antisymm (ga _ (by decide) _ (by decide) (by decide)) (ga _ (by decide) _ (by decide) (by decide))
  have e13 : g {1,3} = g {0,1} := le_antisymm (ga _ (by decide) _ (by decide) (by decide)) (ga _ (by decide) _ (by decide) (by decide))
  have e23 : g {2,3} = g {0,2} := le_antisymm (ga _ (by decide) _ (by decide) (by decide)) (ga _ (by decide) _ (by decide) (by decide))
  rw [e03, e12, e13, e23]
  have c0 := ga {0,2} (by decide) {0,1} (by decide) (by decide)
  have d0 := hb {0,1} (by decide) {0,2} (by decide) (by decide)
  have d1 := hb {0,1} (by decide) {0,3} (by decide) (by decide)
  have d2 := hb {1,2} (by decide) {0,2} (by decide) (by decide)
  have d3 := hb {1,2} (by decide) {2,3} (by decide) (by decide)
  have d4 := hb {1,3} (by decide) {0,3} (by decide) (by decide)
  have d5 := hb {1,3} (by decide) {2,3} (by decide) (by decide)
  nlinarith [mul_nonneg (sub_nonneg.2 c0) (sub_nonneg.2 d0), mul_nonneg (sub_nonneg.2 c0) (sub_nonneg.2 d1), mul_nonneg (sub_nonneg.2 c0) (sub_nonneg.2 d2), mul_nonneg (sub_nonneg.2 c0) (sub_nonneg.2 d3), mul_nonneg (sub_nonneg.2 c0) (sub_nonneg.2 d4), mul_nonneg (sub_nonneg.2 c0) (sub_nonneg.2 d5)]

theorem na_c3_0 (g h : Finset ℕ → ℝ)
    (ga : ∀ S ∈ (Finset.range 4).powersetCard 2, ∀ S' ∈ (Finset.range 4).powersetCard 2,
      S ∩ ({2} : Finset ℕ) ⊆ S' ∩ ({2} : Finset ℕ) → g S ≤ g S')
    (hb : ∀ S ∈ (Finset.range 4).powersetCard 2, ∀ S' ∈ (Finset.range 4).powersetCard 2,
      S ∩ (∅ : Finset ℕ) ⊆ S' ∩ (∅ : Finset ℕ) → h S ≤ h S') :
    6 * (g {0,1} * h {0,1} + g {0,2} * h {0,2} + g {0,3} * h {0,3} + g {1,2} * h {1,2} +
      g {1,3} * h {1,3} + g {2,3} * h {2,3}) ≤
      (g {0,1} + g {0,2} + g {0,3} + g {1,2} + g {1,3} + g {2,3}) *
      (h {0,1} + h {0,2} + h {0,3} + h {1,2} + h {1,3} + h {2,3}) := by
  have e03 : g {0,3} = g {0,1} := le_antisymm (ga _ (by decide) _ (by decide) (by decide)) (ga _ (by decide) _ (by decide) (by decide))
  have e12 : g {1,2} = g {0,2} := le_antisymm (ga _ (by decide) _ (by decide) (by decide)) (ga _ (by decide) _ (by decide) (by decide))
  have e13 : g {1,3} = g {0,1} := le_antisymm (ga _ (by decide) _ (by decide) (by decide)) (ga _ (by decide) _ (by decide) (by decide))
  have e23 : g {2,3} = g {0,2} := le_antisymm (ga _ (by decide) _ (by decide) (by decide)) (ga _ (by decide) _ (by decide) (by decide))
  have f02 : h {0,2} = h {0,1} := le_antisymm (hb _ (by decide) _ (by decide) (by decide)) (hb _ (by decide) _ (by decide) (by decide))
  have f03 : h {0,3} = h {0,1} := le_antisymm (hb _ (by decide) _ (by decide) (by decide)) (hb _ (by decide) _ (by decide) (by decide))
  have f12 : h {1,2} = h {0,1} := le_antisymm (hb _ (by decide) _ (by decide) (by decide)) (hb _ (by decide) _ (by decide) (by decide))
  have f13 : h {1,3} = h {0,1} := le_antisymm (hb _ (by decide) _ (by decide) (by decide)) (hb _ (by decide) _ (by decide) (by decide))
  have f23 : h {2,3} = h {0,1} := le_antisymm (hb _ (by decide) _ (by decide) (by decide)) (hb _ (by decide) _ (by decide) (by decide))
  rw [e03, e12, e13, e23, f02, f03, f12, f13, f23]
  have c0 := ga {0,1} (by decide) {0,2} (by decide) (by decide)
  nlinarith

theorem na_c3_1 (g h : Finset ℕ → ℝ)
    (ga : ∀ S ∈ (Finset.range 4).powersetCard 2, ∀ S' ∈ (Finset.range 4).powersetCard 2,
      S ∩ ({2} : Finset ℕ) ⊆ S' ∩ ({2} : Finset ℕ) → g S ≤ g S')
    (hb : ∀ S ∈ (Finset.range 4).powersetCard 2, ∀ S' ∈ (Finset.range 4).powersetCard 2,
      S ∩ ({0} : Finset ℕ) ⊆ S' ∩ ({0} : Finset ℕ) → h S ≤ h S') :
    6 * (g {0,1} * h {0,1} + g {0,2} * h {0,2} + g {0,3} * h {0,3} + g {1,2} * h {1,2} +
      g {1,3} * h {1,3} + g {2,3} * h {2,3}) ≤
      (g {0,1} + g {0,2} + g {0,3} + g {1,2} + g {1,3} + g {2,3}) *
      (h {0,1} + h {0,2} + h {0,3} + h {1,2} + h {1,3} + h {2,3}) := by
  have e03 : g {0,3} = g {0,1} := le_antisymm (ga _ (by decide) _ (by decide) (by decide)) (ga _ (by decide) _ (by decide) (by decide))
  have e12 : g {1,2} = g {0,2} := le_antisymm (ga _ (by decide) _ (by decide) (by decide)) (ga _ (by decide) _ (by decide) (by decide))
  have e13 : g {1,3} = g {0,1} := le_antisymm (ga _ (by decide) _ (by decide) (by decide)) (ga _ (by decide) _ (by decide) (by decide))
  have e23 : g {2,3} = g {0,2} := le_antisymm (ga _ (by decide) _ (by decide) (by decide)) (ga _ (by decide) _ (by decide) (by decide))
  have f02 : h {0,2} = h {0,1} := le_antisymm (hb _ (by decide) _ (by decide) (by decide)) (hb _ (by decide) _ (by decide) (by decide))
  have f03 : h {0,3} = h {0,1} := le_antisymm (hb _ (by decide) _ (by decide) (by decide)) (hb _ (by decide) _ (by decide) (by decide))
  have f13 : h {1,3} = h {1,2} := le_antisymm (hb _ (by decide) _ (by decide) (by decide)) (hb _ (by decide) _ (by decide) (by decide))
  have f23 : h {2,3} = h {1,2} := le_antisymm (hb _ (by decide) _ (by decide) (by decide)) (hb _ (by decide) _ (by decide) (by decide))
  rw [e03, e12, e13, e23, f02, f03, f13, f23]
  have c0 := ga {0,1} (by decide) {0,2} (by decide) (by decide)
  have d0 := hb {1,2} (by decide) {0,1} (by decide) (by decide)
  nlinarith [mul_nonneg (sub_nonneg.2 c0) (sub_nonneg.2 d0)]

theorem na_c3_2 (g h : Finset ℕ → ℝ)
    (ga : ∀ S ∈ (Finset.range 4).powersetCard 2, ∀ S' ∈ (Finset.range 4).powersetCard 2,
      S ∩ ({2} : Finset ℕ) ⊆ S' ∩ ({2} : Finset ℕ) → g S ≤ g S')
    (hb : ∀ S ∈ (Finset.range 4).powersetCard 2, ∀ S' ∈ (Finset.range 4).powersetCard 2,
      S ∩ ({1} : Finset ℕ) ⊆ S' ∩ ({1} : Finset ℕ) → h S ≤ h S') :
    6 * (g {0,1} * h {0,1} + g {0,2} * h {0,2} + g {0,3} * h {0,3} + g {1,2} * h {1,2} +
      g {1,3} * h {1,3} + g {2,3} * h {2,3}) ≤
      (g {0,1} + g {0,2} + g {0,3} + g {1,2} + g {1,3} + g {2,3}) *
      (h {0,1} + h {0,2} + h {0,3} + h {1,2} + h {1,3} + h {2,3}) := by
  have e03 : g {0,3} = g {0,1} := le_antisymm (ga _ (by decide) _ (by decide) (by decide)) (ga _ (by decide) _ (by decide) (by decide))
  have e12 : g {1,2} = g {0,2} := le_antisymm (ga _ (by decide) _ (by decide) (by decide)) (ga _ (by decide) _ (by decide) (by decide))
  have e13 : g {1,3} = g {0,1} := le_antisymm (ga _ (by decide) _ (by decide) (by decide)) (ga _ (by decide) _ (by decide) (by decide))
  have e23 : g {2,3} = g {0,2} := le_antisymm (ga _ (by decide) _ (by decide) (by decide)) (ga _ (by decide) _ (by decide) (by decide))
  have f03 : h {0,3} = h {0,2} := le_antisymm (hb _ (by decide) _ (by decide) (by decide)) (hb _ (by decide) _ (by decide) (by decide))
  have f12 : h {1,2} = h {0,1} := le_antisymm (hb _ (by decide) _ (by decide) (by decide)) (hb _ (by decide) _ (by decide) (by decide))
  have f13 : h {1,3} = h {0,1} := le_antisymm (hb _ (by decide) _ (by decide) (by decide)) (hb _ (by decide) _ (by decide) (by decide))
  have f23 : h {2,3} = h {0,2} := le_antisymm (hb _ (by decide) _ (by decide) (by decide)) (hb _ (by decide) _ (by decide) (by decide))
  rw [e03, e12, e13, e23, f03, f12, f13, f23]
  have c0 := ga {0,1} (by decide) {0,2} (by decide) (by decide)
  have d0 := hb {0,2} (by decide) {0,1} (by decide) (by decide)
  nlinarith [mul_nonneg (sub_nonneg.2 c0) (sub_nonneg.2 d0)]

theorem na_c3_4 (g h : Finset ℕ → ℝ)
    (ga : ∀ S ∈ (Finset.range 4).powersetCard 2, ∀ S' ∈ (Finset.range 4).powersetCard 2,
      S ∩ ({2} : Finset ℕ) ⊆ S' ∩ ({2} : Finset ℕ) → g S ≤ g S')
    (hb : ∀ S ∈ (Finset.range 4).powersetCard 2, ∀ S' ∈ (Finset.range 4).powersetCard 2,
      S ∩ ({3} : Finset ℕ) ⊆ S' ∩ ({3} : Finset ℕ) → h S ≤ h S') :
    6 * (g {0,1} * h {0,1} + g {0,2} * h {0,2} + g {0,3} * h {0,3} + g {1,2} * h {1,2} +
      g {1,3} * h {1,3} + g {2,3} * h {2,3}) ≤
      (g {0,1} + g {0,2} + g {0,3} + g {1,2} + g {1,3} + g {2,3}) *
      (h {0,1} + h {0,2} + h {0,3} + h {1,2} + h {1,3} + h {2,3}) := by
  have e03 : g {0,3} = g {0,1} := le_antisymm (ga _ (by decide) _ (by decide) (by decide)) (ga _ (by decide) _ (by decide) (by decide))
  have e12 : g {1,2} = g {0,2} := le_antisymm (ga _ (by decide) _ (by decide) (by decide)) (ga _ (by decide) _ (by decide) (by decide))
  have e13 : g {1,3} = g {0,1} := le_antisymm (ga _ (by decide) _ (by decide) (by decide)) (ga _ (by decide) _ (by decide) (by decide))
  have e23 : g {2,3} = g {0,2} := le_antisymm (ga _ (by decide) _ (by decide) (by decide)) (ga _ (by decide) _ (by decide) (by decide))
  have f02 : h {0,2} = h {0,1} := le_antisymm (hb _ (by decide) _ (by decide) (by decide)) (hb _ (by decide) _ (by decide) (by decide))
  have f12 : h {1,2} = h {0,1} := le_antisymm (hb _ (by decide) _ (by decide) (by decide)) (hb _ (by decide) _ (by decide) (by decide))
  have f13 : h {1,3} = h {0,3} := le_antisymm (hb _ (by decide) _ (by decide) (by decide)) (hb _ (by decide) _ (by decide) (by decide))
  have f23 : h {2,3} = h {0,3} := le_antisymm (hb _ (by decide) _ (by decide) (by decide)) (hb _ (by decide) _ (by decide) (by decide))
  rw [e03, e12, e13, e23, f02, f12, f13, f23]
  have c0 := ga {0,1} (by decide) {0,2} (by decide) (by decide)
  have d0 := hb {0,1} (by decide) {0,3} (by decide) (by decide)
  nlinarith [mul_nonneg (sub_nonneg.2 c0) (sub_nonneg.2 d0)]

theorem na_c3_5 (g h : Finset ℕ → ℝ)
    (ga : ∀ S ∈ (Finset.range 4).powersetCard 2, ∀ S' ∈ (Finset.range 4).powersetCard 2,
      S ∩ ({2} : Finset ℕ) ⊆ S' ∩ ({2} : Finset ℕ) → g S ≤ g S')
    (hb : ∀ S ∈ (Finset.range 4).powersetCard 2, ∀ S' ∈ (Finset.range 4).powersetCard 2,
      S ∩ ({0,1} : Finset ℕ) ⊆ S' ∩ ({0,1} : Finset ℕ) → h S ≤ h S') :
    6 * (g {0,1} * h {0,1} + g {0,2} * h {0,2} + g {0,3} * h {0,3} + g {1,2} * h {1,2} +
      g {1,3} * h {1,3} + g {2,3} * h {2,3}) ≤
      (g {0,1} + g {0,2} + g {0,3} + g {1,2} + g {1,3} + g {2,3}) *
      (h {0,1} + h {0,2} + h {0,3} + h {1,2} + h {1,3} + h {2,3}) := by
  have e03 : g {0,3} = g {0,1} := le_antisymm (ga _ (by decide) _ (by decide) (by decide)) (ga _ (by decide) _ (by decide) (by decide))
  have e12 : g {1,2} = g {0,2} := le_antisymm (ga _ (by decide) _ (by decide) (by decide)) (ga _ (by decide) _ (by decide) (by decide))
  have e13 : g {1,3} = g {0,1} := le_antisymm (ga _ (by decide) _ (by decide) (by decide)) (ga _ (by decide) _ (by decide) (by decide))
  have e23 : g {2,3} = g {0,2} := le_antisymm (ga _ (by decide) _ (by decide) (by decide)) (ga _ (by decide) _ (by decide) (by decide))
  have f03 : h {0,3} = h {0,2} := le_antisymm (hb _ (by decide) _ (by decide) (by decide)) (hb _ (by decide) _ (by decide) (by decide))
  have f13 : h {1,3} = h {1,2} := le_antisymm (hb _ (by decide) _ (by decide) (by decide)) (hb _ (by decide) _ (by decide) (by decide))
  rw [e03, e12, e13, e23, f03, f13]
  have c0 := ga {0,1} (by decide) {0,2} (by decide) (by decide)
  have d0 := hb {0,2} (by decide) {0,1} (by decide) (by decide)
  have d1 := hb {1,2} (by decide) {0,1} (by decide) (by decide)
  have d2 := hb {2,3} (by decide) {0,2} (by decide) (by decide)
  have d3 := hb {2,3} (by decide) {1,2} (by decide) (by decide)
  nlinarith [mul_nonneg (sub_nonneg.2 c0) (sub_nonneg.2 d0), mul_nonneg (sub_nonneg.2 c0) (sub_nonneg.2 d1), mul_nonneg (sub_nonneg.2 c0) (sub_nonneg.2 d2), mul_nonneg (sub_nonneg.2 c0) (sub_nonneg.2 d3)]

theorem na_c3_7 (g h : Finset ℕ → ℝ)
    (ga : ∀ S ∈ (Finset.range 4).powersetCard 2, ∀ S' ∈ (Finset.range 4).powersetCard 2,
      S ∩ ({2} : Finset ℕ) ⊆ S' ∩ ({2} : Finset ℕ) → g S ≤ g S')
    (hb : ∀ S ∈ (Finset.range 4).powersetCard 2, ∀ S' ∈ (Finset.range 4).powersetCard 2,
      S ∩ ({0,3} : Finset ℕ) ⊆ S' ∩ ({0,3} : Finset ℕ) → h S ≤ h S') :
    6 * (g {0,1} * h {0,1} + g {0,2} * h {0,2} + g {0,3} * h {0,3} + g {1,2} * h {1,2} +
      g {1,3} * h {1,3} + g {2,3} * h {2,3}) ≤
      (g {0,1} + g {0,2} + g {0,3} + g {1,2} + g {1,3} + g {2,3}) *
      (h {0,1} + h {0,2} + h {0,3} + h {1,2} + h {1,3} + h {2,3}) := by
  have e03 : g {0,3} = g {0,1} := le_antisymm (ga _ (by decide) _ (by decide) (by decide)) (ga _ (by decide) _ (by decide) (by decide))
  have e12 : g {1,2} = g {0,2} := le_antisymm (ga _ (by decide) _ (by decide) (by decide)) (ga _ (by decide) _ (by decide) (by decide))
  have e13 : g {1,3} = g {0,1} := le_antisymm (ga _ (by decide) _ (by decide) (by decide)) (ga _ (by decide) _ (by decide) (by decide))
  have e23 : g {2,3} = g {0,2} := le_antisymm (ga _ (by decide) _ (by decide) (by decide)) (ga _ (by decide) _ (by decide) (by decide))
  have f02 : h {0,2} = h {0,1} := le_antisymm (hb _ (by decide) _ (by decide) (by decide)) (hb _ (by decide) _ (by decide) (by decide))
  have f23 : h {2,3} = h {1,3} := le_antisymm (hb _ (by decide) _ (by decide) (by decide)) (hb _ (by decide) _ (by decide) (by decide))
  rw [e03, e12, e13, e23, f02, f23]
  have c0 := ga {0,1} (by decide) {0,2} (by decide) (by decide)
  have d0 := hb {0,1} (by decide) {0,3} (by decide) (by decide)
  have d1 := hb {1,2} (by decide) {0,1} (by decide) (by decide)
  have d2 := hb {1,2} (by decide) {1,3} (by decide) (by decide)
  have d3 := hb {1,3} (by decide) {0,3} (by decide) (by decide)
  nlinarith [mul_nonneg (sub_nonneg.2 c0) (sub_nonneg.2 d0), mul_nonneg (sub_nonneg.2 c0) (sub_nonneg.2 d1), mul_nonneg (sub_nonneg.2 c0) (sub_nonneg.2 d2), mul_nonneg (sub_nonneg.2 c0) (sub_nonneg.2 d3)]

theorem na_c3_9 (g h : Finset ℕ → ℝ)
    (ga : ∀ S ∈ (Finset.range 4).powersetCard 2, ∀ S' ∈ (Finset.range 4).powersetCard 2,
      S ∩ ({2} : Finset ℕ) ⊆ S' ∩ ({2} : Finset ℕ) → g S ≤ g S')
    (hb : ∀ S ∈ (Finset.range 4).powersetCard 2, ∀ S' ∈ (Finset.range 4).powersetCard 2,
      S ∩ ({1,3} : Finset ℕ) ⊆ S' ∩ ({1,3} : Finset ℕ) → h S ≤ h S') :
    6 * (g {0,1} * h {0,1} + g {0,2} * h {0,2} + g {0,3} * h {0,3} + g {1,2} * h {1,2} +
      g {1,3} * h {1,3} + g {2,3} * h {2,3}) ≤
      (g {0,1} + g {0,2} + g {0,3} + g {1,2} + g {1,3} + g {2,3}) *
      (h {0,1} + h {0,2} + h {0,3} + h {1,2} + h {1,3} + h {2,3}) := by
  have e03 : g {0,3} = g {0,1} := le_antisymm (ga _ (by decide) _ (by decide) (by decide)) (ga _ (by decide) _ (by decide) (by decide))
  have e12 : g {1,2} = g {0,2} := le_antisymm (ga _ (by decide) _ (by decide) (by decide)) (ga _ (by decide) _ (by decide) (by decide))
  have e13 : g {1,3} = g {0,1} := le_antisymm (ga _ (by decide) _ (by decide) (by decide)) (ga _ (by decide) _ (by decide) (by decide))
  have e23 : g {2,3} = g {0,2} := le_antisymm (ga _ (by decide) _ (by decide) (by decide)) (ga _ (by decide) _ (by decide) (by decide))
  have f12 : h {1,2} = h {0,1} := le_antisymm (hb _ (by decide) _ (by decide) (by decide)) (hb _ (by decide) _ (by decide) (by decide))
  have f23 : h {2,3} = h {0,3} := le_antisymm (hb _ (by decide) _ (by decide) (by decide)) (hb _ (by decide) _ (by decide) (by decide))
  rw [e03, e12, e13, e23, f12, f23]
  have c0 := ga {0,1} (by decide) {0,2} (by decide) (by decide)
  have d0 := hb {0,1} (by decide) {1,3} (by decide) (by decide)
  have d1 := hb {0,2} (by decide) {0,1} (by decide) (by decide)
  have d2 := hb {0,2} (by decide) {0,3} (by decide) (by decide)
  have d3 := hb {0,3} (by decide) {1,3} (by decide) (by decide)
  nlinarith [mul_nonneg (sub_nonneg.2 c0) (sub_nonneg.2 d0), mul_nonneg (sub_nonneg.2 c0) (sub_nonneg.2 d1), mul_nonneg (sub_nonneg.2 c0) (sub_nonneg.2 d2), mul_nonneg (sub_nonneg.2 c0) (sub_nonneg.2 d3)]

theorem na_c3_12 (g h : Finset ℕ → ℝ)
    (ga : ∀ S ∈ (Finset.range 4).powersetCard 2, ∀ S' ∈ (Finset.range 4).powersetCard 2,
      S ∩ ({2} : Finset ℕ) ⊆ S' ∩ ({2} : Finset ℕ) → g S ≤ g S')
    (hb : ∀ S ∈ (Finset.range 4).powersetCard 2, ∀ S' ∈ (Finset.range 4).powersetCard 2,
      S ∩ ({0,1,3} : Finset ℕ) ⊆ S' ∩ ({0,1,3} : Finset ℕ) → h S ≤ h S') :
    6 * (g {0,1} * h {0,1} + g {0,2} * h {0,2} + g {0,3} * h {0,3} + g {1,2} * h {1,2} +
      g {1,3} * h {1,3} + g {2,3} * h {2,3}) ≤
      (g {0,1} + g {0,2} + g {0,3} + g {1,2} + g {1,3} + g {2,3}) *
      (h {0,1} + h {0,2} + h {0,3} + h {1,2} + h {1,3} + h {2,3}) := by
  have e03 : g {0,3} = g {0,1} := le_antisymm (ga _ (by decide) _ (by decide) (by decide)) (ga _ (by decide) _ (by decide) (by decide))
  have e12 : g {1,2} = g {0,2} := le_antisymm (ga _ (by decide) _ (by decide) (by decide)) (ga _ (by decide) _ (by decide) (by decide))
  have e13 : g {1,3} = g {0,1} := le_antisymm (ga _ (by decide) _ (by decide) (by decide)) (ga _ (by decide) _ (by decide) (by decide))
  have e23 : g {2,3} = g {0,2} := le_antisymm (ga _ (by decide) _ (by decide) (by decide)) (ga _ (by decide) _ (by decide) (by decide))
  rw [e03, e12, e13, e23]
  have c0 := ga {0,1} (by decide) {0,2} (by decide) (by decide)
  have d0 := hb {0,2} (by decide) {0,1} (by decide) (by decide)
  have d1 := hb {0,2} (by decide) {0,3} (by decide) (by decide)
  have d2 := hb {1,2} (by decide) {0,1} (by decide) (by decide)
  have d3 := hb {1,2} (by decide) {1,3} (by decide) (by decide)
  have d4 := hb {2,3} (by decide) {0,3} (by decide) (by decide)
  have d5 := hb {2,3} (by decide) {1,3} (by decide) (by decide)
  nlinarith [mul_nonneg (sub_nonneg.2 c0) (sub_nonneg.2 d0), mul_nonneg (sub_nonneg.2 c0) (sub_nonneg.2 d1), mul_nonneg (sub_nonneg.2 c0) (sub_nonneg.2 d2), mul_nonneg (sub_nonneg.2 c0) (sub_nonneg.2 d3), mul_nonneg (sub_nonneg.2 c0) (sub_nonneg.2 d4), mul_nonneg (sub_nonneg.2 c0) (sub_nonneg.2 d5)]

theorem na_c4_0 (g h : Finset ℕ → ℝ)
    (ga : ∀ S ∈ (Finset.range 4).powersetCard 2, ∀ S' ∈ (Finset.range 4).powersetCard 2,
      S ∩ ({3} : Finset ℕ) ⊆ S' ∩ ({3} : Finset ℕ) → g S ≤ g S')
    (hb : ∀ S ∈ (Finset.range 4).powersetCard 2, ∀ S' ∈ (Finset.range 4).powersetCard 2,
      S ∩ (∅ : Finset ℕ) ⊆ S' ∩ (∅ : Finset ℕ) → h S ≤ h S') :
    6 * (g {0,1} * h {0,1} + g {0,2} * h {0,2} + g {0,3} * h {0,3} + g {1,2} * h {1,2} +
      g {1,3} * h {1,3} + g {2,3} * h {2,3}) ≤
      (g {0,1} + g {0,2} + g {0,3} + g {1,2} + g {1,3} + g {2,3}) *
      (h {0,1} + h {0,2} + h {0,3} + h {1,2} + h {1,3} + h {2,3}) := by
  have e02 : g {0,2} = g {0,1} := le_antisymm (ga _ (by decide) _ (by decide) (by decide)) (ga _ (by decide) _ (by decide) (by decide))
  have e12 : g {1,2} = g {0,1} := le_antisymm (ga _ (by decide) _ (by decide) (by decide)) (ga _ (by decide) _ (by decide) (by decide))
  have e13 : g {1,3} = g {0,3} := le_antisymm (ga _ (by decide) _ (by decide) (by decide)) (ga _ (by decide) _ (by decide) (by decide))
  have e23 : g {2,3} = g {0,3} := le_antisymm (ga _ (by decide) _ (by decide) (by decide)) (ga _ (by decide) _ (by decide) (by decide))
  have f02 : h {0,2} = h {0,1} := le_antisymm (hb _ (by decide) _ (by decide) (by decide)) (hb _ (by decide) _ (by decide) (by decide))
  have f03 : h {0,3} = h {0,1} := le_antisymm (hb _ (by decide) _ (by decide) (by decide)) (hb _ (by decide) _ (by decide) (by decide))
  have f12 : h {1,2} = h {0,1} := le_antisymm (hb _ (by decide) _ (by decide) (by decide)) (hb _ (by decide) _ (by decide) (by decide))
  have f13 : h {1,3} = h {0,1} := le_antisymm (hb _ (by decide) _ (by decide) (by decide)) (hb _ (by decide) _ (by decide) (by decide))
  have f23 : h {2,3} = h {0,1} := le_antisymm (hb _ (by decide) _ (by decide) (by decide)) (hb _ (by decide) _ (by decide) (by decide))
  rw [e02, e12, e13, e23, f02, f03, f12, f13, f23]
  have c0 := ga {0,1} (by decide) {0,3} (by decide) (by decide)
  nlinarith

theorem na_c4_1 (g h : Finset ℕ → ℝ)
    (ga : ∀ S ∈ (Finset.range 4).powersetCard 2, ∀ S' ∈ (Finset.range 4).powersetCard 2,
      S ∩ ({3} : Finset ℕ) ⊆ S' ∩ ({3} : Finset ℕ) → g S ≤ g S')
    (hb : ∀ S ∈ (Finset.range 4).powersetCard 2, ∀ S' ∈ (Finset.range 4).powersetCard 2,
      S ∩ ({0} : Finset ℕ) ⊆ S' ∩ ({0} : Finset ℕ) → h S ≤ h S') :
    6 * (g {0,1} * h {0,1} + g {0,2} * h {0,2} + g {0,3} * h {0,3} + g {1,2} * h {1,2} +
      g {1,3} * h {1,3} + g {2,3} * h {2,3}) ≤
      (g {0,1} + g {0,2} + g {0,3} + g {1,2} + g {1,3} + g {2,3}) *
      (h {0,1} + h {0,2} + h {0,3} + h {1,2} + h {1,3} + h {2,3}) := by
  have e02 : g {0,2} = g {0,1} := le_antisymm (ga _ (by decide) _ (by decide) (by decide)) (ga _ (by decide) _ (by decide) (by decide))
  have e12 : g {1,2} = g {0,1} := le_antisymm (ga _ (by decide) _ (by decide) (by decide)) (ga _ (by decide) _ (by decide) (by decide))
  have e13 : g {1,3} = g {0,3} := le_antisymm (ga _ (by decide) _ (by decide) (by decide)) (ga _ (by decide) _ (by decide) (by decide))
  have e23 : g {2,3} = g {0,3} := le_antisymm (ga _ (by decide) _ (by decide) (by decide)) (ga _ (by decide) _ (by decide) (by decide))
  have f02 : h {0,2} = h {0,1} := le_antisymm (hb _ (by decide) _ (by decide) (by decide)) (hb _ (by decide) _ (by decide) (by decide))
  have f03 : h {0,3} = h {0,1} := le_antisymm (hb _ (by decide) _ (by decide) (by decide)) (hb _ (by decide) _ (by decide) (by decide))
  have f13 : h {1,3} = h {1,2} := le_antisymm (hb _ (by decide) _ (by decide) (by decide)) (hb _ (by decide) _ (by decide) (by decide))
  have f23 : h {2,3} = h {1,2} := le_antisymm (hb _ (by decide) _ (by decide) (by decide)) (hb _ (by decide) _ (by decide) (by decide))
  rw [e02, e12, e13, e23, f02, f03, f13, f23]
  have c0 := ga {0,1} (by decide) {0,3} (by decide) (by decide)
  have d0 := hb {1,2} (by decide) {0,1} (by decide) (by decide)
  nlinarith [mul_nonneg (sub_nonneg.2 c0) (sub_nonneg.2 d0)]

theorem na_c4_2 (g h : Finset ℕ → ℝ)
    (ga : ∀ S ∈ (Finset.range 4).powersetCard 2, ∀ S' ∈ (Finset.range 4).powersetCard 2,
      S ∩ ({3} : Finset ℕ) ⊆ S' ∩ ({3} : Finset ℕ) → g S ≤ g S')
    (hb : ∀ S ∈ (Finset.range 4).powersetCard 2, ∀ S' ∈ (Finset.range 4).powersetCard 2,
      S ∩ ({1} : Finset ℕ) ⊆ S' ∩ ({1} : Finset ℕ) → h S ≤ h S') :
    6 * (g {0,1} * h {0,1} + g {0,2} * h {0,2} + g {0,3} * h {0,3} + g {1,2} * h {1,2} +
      g {1,3} * h {1,3} + g {2,3} * h {2,3}) ≤
      (g {0,1} + g {0,2} + g {0,3} + g {1,2} + g {1,3} + g {2,3}) *
      (h {0,1} + h {0,2} + h {0,3} + h {1,2} + h {1,3} + h {2,3}) := by
  have e02 : g {0,2} = g {0,1} := le_antisymm (ga _ (by decide) _ (by decide) (by decide)) (ga _ (by decide) _ (by decide) (by decide))
  have e12 : g {1,2} = g {0,1} := le_antisymm (ga _ (by decide) _ (by decide) (by decide)) (ga _ (by decide) _ (by decide) (by decide))
  have e13 : g {1,3} = g {0,3} := le_antisymm (ga _ (by decide) _ (by decide) (by decide)) (ga _ (by decide) _ (by decide) (by decide))
  have e23 : g {2,3} = g {0,3} := le_antisymm (ga _ (by decide) _ (by decide) (by decide)) (ga _ (by decide) _ (by decide) (by decide))
  have f03 : h {0,3} = h {0,2} := le_antisymm (hb _ (by decide) _ (by decide) (by decide)) (hb _ (by decide) _ (by decide) (by decide))
  have f12 : h {1,2} = h {0,1} := le_antisymm (hb _ (by decide) _ (by decide) (by decide)) (hb _ (by decide) _ (by decide) (by decide))
  have f13 : h {1,3} = h {0,1} := le_antisymm (hb _ (by decide) _ (by decide) (by decide)) (hb _ (by decide) _ (by decide) (by decide))
  have f23 : h {2,3} = h {0,2} := le_antisymm (hb _ (by decide) _ (by decide) (by decide)) (hb _ (by decide) _ (by decide) (by decide))
  rw [e02, e12, e13, e23, f03, f12, f13, f23]
  have c0 := ga {0,1} (by decide) {0,3} (by decide) (by decide)
  have d0 := hb {0,2} (by decide) {0,1} (by decide) (by decide)
  nlinarith [mul_nonneg (sub_nonneg.2 c0) (sub_nonneg.2 d0)]

theorem na_c4_3 (g h : Finset ℕ → ℝ)
    (ga : ∀ S ∈ (Finset.range 4).powersetCard 2, ∀ S' ∈ (Finset.range 4).powersetCard 2,
      S ∩ ({3} : Finset ℕ) ⊆ S' ∩ ({3} : Finset ℕ) → g S ≤ g S')
    (hb : ∀ S ∈ (Finset.range 4).powersetCard 2, ∀ S' ∈ (Finset.range 4).powersetCard 2,
      S ∩ ({2} : Finset ℕ) ⊆ S' ∩ ({2} : Finset ℕ) → h S ≤ h S') :
    6 * (g {0,1} * h {0,1} + g {0,2} * h {0,2} + g {0,3} * h {0,3} + g {1,2} * h {1,2} +
      g {1,3} * h {1,3} + g {2,3} * h {2,3}) ≤
      (g {0,1} + g {0,2} + g {0,3} + g {1,2} + g {1,3} + g {2,3}) *
      (h {0,1} + h {0,2} + h {0,3} + h {1,2} + h {1,3} + h {2,3}) := by
  have e02 : g {0,2} = g {0,1} := le_antisymm (ga _ (by decide) _ (by decide) (by decide)) (ga _ (by decide) _ (by decide) (by decide))
  have e12 : g {1,2} = g {0,1} := le_antisymm (ga _ (by decide) _ (by decide) (by decide)) (ga _ (by decide) _ (by decide) (by decide))
  have e13 : g {1,3} = g {0,3} := le_antisymm (ga _ (by decide) _ (by decide) (by decide)) (ga _ (by decide) _ (by decide) (by decide))
  have e23 : g {2,3} = g {0,3} := le_antisymm (ga _ (by decide) _ (by decide) (by decide)) (ga _ (by decide) _ (by decide) (by decide))
  have f03 : h {0,3} = h {0,1} := le_antisymm (hb _ (by decide) _ (by decide) (by decide)) (hb _ (by decide) _ (by decide) (by decide))
  have f12 : h {1,2} = h {0,2} := le_antisymm (hb _ (by decide) _ (by decide) (by decide)) (hb _ (by decide) _ (by decide) (by decide))
  have f13 : h {1,3} = h {0,1} := le_antisymm (hb _ (by decide) _ (by decide) (by decide)) (hb _ (by decide) _ (by decide) (by decide))
  have f23 : h {2,3} = h {0,2} := le_antisymm (hb _ (by decide) _ (by decide) (by decide)) (hb _ (by decide) _ (by decide) (by decide))
  rw [e02, e12, e13, e23, f03, f12, f13, f23]
  have c0 := ga {0,1} (by decide) {0,3} (by decide) (by decide)
  have d0 := hb {0,1} (by decide) {0,2} (by decide) (by decide)
  nlinarith [mul_nonneg (sub_nonneg.2 c0) (sub_nonneg.2 d0)]

theorem na_c4_5 (g h : Finset ℕ → ℝ)
    (ga : ∀ S ∈ (Finset.range 4).powersetCard 2, ∀ S' ∈ (Finset.range 4).powersetCard 2,
      S ∩ ({3} : Finset ℕ) ⊆ S' ∩ ({3} : Finset ℕ) → g S ≤ g S')
    (hb : ∀ S ∈ (Finset.range 4).powersetCard 2, ∀ S' ∈ (Finset.range 4).powersetCard 2,
      S ∩ ({0,1} : Finset ℕ) ⊆ S' ∩ ({0,1} : Finset ℕ) → h S ≤ h S') :
    6 * (g {0,1} * h {0,1} + g {0,2} * h {0,2} + g {0,3} * h {0,3} + g {1,2} * h {1,2} +
      g {1,3} * h {1,3} + g {2,3} * h {2,3}) ≤
      (g {0,1} + g {0,2} + g {0,3} + g {1,2} + g {1,3} + g {2,3}) *
      (h {0,1} + h {0,2} + h {0,3} + h {1,2} + h {1,3} + h {2,3}) := by
  have e02 : g {0,2} = g {0,1} := le_antisymm (ga _ (by decide) _ (by decide) (by decide)) (ga _ (by decide) _ (by decide) (by decide))
  have e12 : g {1,2} = g {0,1} := le_antisymm (ga _ (by decide) _ (by decide) (by decide)) (ga _ (by decide) _ (by decide) (by decide))
  have e13 : g {1,3} = g {0,3} := le_antisymm (ga _ (by decide) _ (by decide) (by decide)) (ga _ (by decide) _ (by decide) (by decide))
  have e23 : g {2,3} = g {0,3} := le_antisymm (ga _ (by decide) _ (by decide) (by decide)) (ga _ (by decide) _ (by decide) (by decide))
  have f03 : h {0,3} = h {0,2} := le_antisymm (hb _ (by decide) _ (by decide) (by decide)) (hb _ (by decide) _ (by decide) (by decide))
  have f13 : h {1,3} = h {1,2} := le_antisymm (hb _ (by decide) _ (by decide) (by decide)) (hb _ (by decide) _ (by decide) (by decide))
  rw [e02, e12, e13, e23, f03, f13]
  have c0 := ga {0,1} (by decide) {0,3} (by decide) (by decide)
  have d0 := hb {0,2} (by decide) {0,1} (by decide) (by decide)
  have d1 := hb {1,2} (by decide) {0,1} (by decide) (by decide)
  have d2 := hb {2,3} (by decide) {0,2} (by decide) (by decide)
  have d3 := hb {2,3} (by decide) {1,2} (by decide) (by decide)
  nlinarith [mul_nonneg (sub_nonneg.2 c0) (sub_nonneg.2 d0), mul_nonneg (sub_nonneg.2 c0) (sub_nonneg.2 d1), mul_nonneg (sub_nonneg.2 c0) (sub_nonneg.2 d2), mul_nonneg (sub_nonneg.2 c0) (sub_nonneg.2 d3)]

theorem na_c4_6 (g h : Finset ℕ → ℝ)
    (ga : ∀ S ∈ (Finset.range 4).powersetCard 2, ∀ S' ∈ (Finset.range 4).powersetCard 2,
      S ∩ ({3} : Finset ℕ) ⊆ S' ∩ ({3} : Finset ℕ) → g S ≤ g S')
    (hb : ∀ S ∈ (Finset.range 4).powersetCard 2, ∀ S' ∈ (Finset.range 4).powersetCard 2,
      S ∩ ({0,2} : Finset ℕ) ⊆ S' ∩ ({0,2} : Finset ℕ) → h S ≤ h S') :
    6 * (g {0,1} * h {0,1} + g {0,2} * h {0,2} + g {0,3} * h {0,3} + g {1,2} * h {1,2} +
      g {1,3} * h {1,3} + g {2,3} * h {2,3}) ≤
      (g {0,1} + g {0,2} + g {0,3} + g {1,2} + g {1,3} + g {2,3}) *
      (h {0,1} + h {0,2} + h {0,3} + h {1,2} + h {1,3} + h {2,3}) := by
  have e02 : g {0,2} = g {0,1} := le_antisymm (ga _ (by decide) _ (by decide) (by decide)) (ga _ (by decide) _ (by decide) (by decide))
  have e12 : g {1,2} = g {0,1} := le_antisymm (ga _ (by decide) _ (by decide) (by decide)) (ga _ (by decide) _ (by decide) (by decide))
  have e13 : g {1,3} = g {0,3} := le_antisymm (ga _ (by decide) _ (by decide) (by decide)) (ga _ (by decide) _ (by decide) (by decide))
  have e23 : g {2,3} = g {0,3} := le_antisymm (ga _ (by decide) _ (by decide) (by decide)) (ga _ (by decide) _ (by decide) (by decide))
  have f03 : h {0,3} = h {0,1} := le_antisymm (hb _ (by decide) _ (by decide) (by decide)) (hb _ (by decide) _ (by decide) (by decide))
  have f23 : h {2,3} = h {1,2} := le_antisymm (hb _ (by decide) _ (by decide) (by decide)) (hb _ (by decide) _ (by decide) (by decide))
  rw [e02, e12, e13, e23, f03, f23]
  have c0 := ga {0,1} (by decide) {0,3} (by decide) (by decide)
  have d0 := hb {0,1} (by decide) {0,2} (by decide) (by decide)
  have d1 := hb {1,2} (by decide) {0,2} (by decide) (by decide)
  have d2 := hb {1,3} (by decide) {0,1} (by decide) (by decide)
  have d3 := hb {1,3} (by decide) {1,2} (by decide) (by decide)
  nlinarith [mul_nonneg (sub_nonneg.2 c0) (sub_nonneg.2 d0), mul_nonneg (sub_nonneg.2 c0) (sub_nonneg.2 d1), mul_nonneg (sub_nonneg.2 c0) (sub_nonneg.2 d2), mul_nonneg (sub_nonneg.2 c0) (sub_nonneg.2 d3)]

theorem na_c4_8 (g h : Finset ℕ → ℝ)
    (ga : ∀ S ∈ (Finset.range 4).powersetCard 2, ∀ S' ∈ (Finset.range 4).powersetCard 2,
      S ∩ ({3} : Finset ℕ) ⊆ S' ∩ ({3} : Finset ℕ) → g S ≤ g S')
    (hb : ∀ S ∈ (Finset.range 4).powersetCard 2, ∀ S' ∈ (Finset.range 4).powersetCard 2,
      S ∩ ({1,2} : Finset ℕ) ⊆ S' ∩ ({1,2} : Finset ℕ) → h S ≤ h S') :
    6 * (g {0,1} * h {0,1} + g {0,2} * h {0,2} + g {0,3} * h {0,3} + g {1,2} * h {1,2} +
      g {1,3} * h {1,3} + g {2,3} * h {2,3}) ≤
      (g {0,1} + g {0,2} + g {0,3} + g {1,2} + g {1,3} + g {2,3}) *
      (h {0,1} + h {0,2} + h {0,3} + h {1,2} + h {1,3} + h {2,3}) := by
  have e02 : g {0,2} = g {0,1} := le_antisymm (ga _ (by decide) _ (by decide) (by decide)) (ga _ (by decide) _ (by decide) (by decide))
  have e12 : g {1,2} = g {0,1} := le_antisymm (ga _ (by decide) _ (by decide) (by decide)) (ga _ (by decide) _ (by decide) (by decide))
  have e13 : g {1,3} = g {0,3} := le_antisymm (ga _ (by decide) _ (by decide) (by decide)) (ga _ (by decide) _ (by decide) (by decide))
  have e23 : g {2,3} = g {0,3} := le_antisymm (ga _ (by decide) _ (by decide) (by decide)) (ga _ (by decide) _ (by decide) (by decide))
  have f13 : h {1,3} = h {0,1} := le_antisymm (hb _ (by decide) _ (by decide) (by decide)) (hb _ (by decide) _ (by decide) (by decide))
  have f23 : h {2,3} = h {0,2} := le_antisymm (hb _ (by decide) _ (by decide) (by decide)) (hb _ (by decide) _ (by decide) (by decide))
  rw [e02, e12, e13, e23, f13, f23]
  have c0 := ga {0,1} (by decide) {0,3} (by decide) (by decide)
  have d0 := hb {0,1} (by decide) {1,2} (by decide) (by decide)
  have d1 := hb {0,2} (by decide) {1,2} (by decide) (by decide)
  have d2 := hb {0,3} (by decide) {0,1} (by decide) (by decide)
  have d3 := hb {0,3} (by decide) {0,2} (by decide) (by decide)
  nlinarith [mul_nonneg (sub_nonneg.2 c0) (sub_nonneg.2 d0), mul_nonneg (sub_nonneg.2 c0) (sub_nonneg.2 d1), mul_nonneg (sub_nonneg.2 c0) (sub_nonneg.2 d2), mul_nonneg (sub_nonneg.2 c0) (sub_nonneg.2 d3)]

theorem na_c4_11 (g h : Finset ℕ → ℝ)
    (ga : ∀ S ∈ (Finset.range 4).powersetCard 2, ∀ S' ∈ (Finset.range 4).powersetCard 2,
      S ∩ ({3} : Finset ℕ) ⊆ S' ∩ ({3} : Finset ℕ) → g S ≤ g S')
    (hb : ∀ S ∈ (Finset.range 4).powersetCard 2, ∀ S' ∈ (Finset.range 4).powersetCard 2,
      S ∩ ({0,1,2} : Finset ℕ) ⊆ S' ∩ ({0,1,2} : Finset ℕ) → h S ≤ h S') :
    6 * (g {0,1} * h {0,1} + g {0,2} * h {0,2} + g {0,3} * h {0,3} + g {1,2} * h {1,2} +
      g {1,3} * h {1,3} + g {2,3} * h {2,3}) ≤
      (g {0,1} + g {0,2} + g {0,3} + g {1,2} + g {1,3} + g {2,3}) *
      (h {0,1} + h {0,2} + h {0,3} + h {1,2} + h {1,3} + h {2,3}) := by
  have e02 : g {0,2} = g {0,1} := le_antisymm (ga _ (by decide) _ (by decide) (by decide)) (ga _ (by decide) _ (by decide) (by decide))
  have e12 : g {1,2} = g {0,1} := le_antisymm (ga _ (by decide) _ (by decide) (by decide)) (ga _ (by decide) _ (by decide) (by decide))
  have e13 : g {1,3} = g {0,3} := le_antisymm (ga _ (by decide) _ (by decide) (by decide)) (ga _ (by decide) _ (by decide) (by decide))
  have e23 : g {2,3} = g {0,3} := le_antisymm (ga _ (by decide) _ (by decide) (by decide)) (ga _ (by decide) _ (by decide) (by decide))
  rw [e02, e12, e13, e23]
  have c0 := ga {0,1} (by decide) {0,3} (by decide) (by decide)
  have d0 := hb {0,3} (by decide) {0,1} (by decide) (by decide)
  have d1 := hb {0,3} (by decide) {0,2} (by decide) (by decide)
  have d2 := hb {1,3} (by decide) {0,1} (by decide) (by decide)
  have d3 := hb {1,3} (by decide) {1,2} (by decide) (by decide)
  have d4 := hb {2,3} (by decide) {0,2} (by decide) (by decide)
  have d5 := hb {2,3} (by decide) {1,2} (by decide) (by decide)
  nlinarith [mul_nonneg (sub_nonneg.2 c0) (sub_nonneg.2 d0), mul_nonneg (sub_nonneg.2 c0) (sub_nonneg.2 d1), mul_nonneg (sub_nonneg.2 c0) (sub_nonneg.2 d2), mul_nonneg (sub_nonneg.2 c0) (sub_nonneg.2 d3), mul_nonneg (sub_nonneg.2 c0) (sub_nonneg.2 d4), mul_nonneg (sub_nonneg.2 c0) (sub_nonneg.2 d5)]

theorem na_c5_0 (g h : Finset ℕ → ℝ)
    (ga : ∀ S ∈ (Finset.range 4).powersetCard 2, ∀ S' ∈ (Finset.range 4).powersetCard 2,
      S ∩ ({0,1} : Finset ℕ) ⊆ S' ∩ ({0,1} : Finset ℕ) → g S ≤ g S')
    (hb : ∀ S ∈ (Finset.range 4).powersetCard 2, ∀ S' ∈ (Finset.range 4).powersetCard 2,
      S ∩ (∅ : Finset ℕ) ⊆ S' ∩ (∅ : Finset ℕ) → h S ≤ h S') :
    6 * (g {0,1} * h {0,1} + g {0,2} * h {0,2} + g {0,3} * h {0,3} + g {1,2} * h {1,2} +
      g {1,3} * h {1,3} + g {2,3} * h {2,3}) ≤
      (g {0,1} + g {0,2} + g {0,3} + g {1,2} + g {1,3} + g {2,3}) *
      (h {0,1} + h {0,2} + h {0,3} + h {1,2} + h {1,3} + h {2,3}) := by
  have e03 : g {0,3} = g {0,2} := le_antisymm (ga _ (by decide) _ (by decide) (by decide)) (ga _ (by decide) _ (by decide) (by decide))
  have e13 : g {1,3} = g {1,2} := le_antisymm (ga _ (by decide) _ (by decide) (by decide)) (ga _ (by decide) _ (by decide) (by decide))
  have f02 : h {0,2} = h {0,1} := le_antisymm (hb _ (by decide) _ (by decide) (by decide)) (hb _ (by decide) _ (by decide) (by decide))
  have f03 : h {0,3} = h {0,1} := le_antisymm (hb _ (by decide) _ (by decide) (by decide)) (hb _ (by decide) _ (by decide) (by decide))
  have f12 : h {1,2} = h {0,1} := le_antisymm (hb _ (by decide) _ (by decide) (by decide)) (hb _ (by decide) _ (by decide) (by decide))
  have f13 : h {1,3} = h {0,1} := le_antisymm (hb _ (by decide) _ (by decide) (by decide)) (hb _ (by decide) _ (by decide) (by decide))
  have f23 : h {2,3} = h {0,1} := le_antisymm (hb _ (by decide) _ (by decide) (by decide)) (hb _ (by decide) _ (by decide) (by decide))
  rw [e03, e13, f02, f03, f12, f13, f23]
  have c0 := ga {0,2} (by decide) {0,1} (by decide) (by decide)
  have c1 := ga {1,2} (by decide) {0,1} (by decide) (by decide)
  have c2 := ga {2,3} (by decide) {0,2} (by decide) (by decide)
  have c3 := ga {2,3} (by decide) {1,2} (by decide) (by decide)
  nlinarith

theorem na_c5_3 (g h : Finset ℕ → ℝ)
    (ga : ∀ S ∈ (Finset.range 4).powersetCard 2, ∀ S' ∈ (Finset.range 4).powersetCard 2,
      S ∩ ({0,1} : Finset ℕ) ⊆ S' ∩ ({0,1} : Finset ℕ) → g S ≤ g S')
    (hb : ∀ S ∈ (Finset.range 4).powersetCard 2, ∀ S' ∈ (Finset.range 4).powersetCard 2,
      S ∩ ({2} : Finset ℕ) ⊆ S' ∩ ({2} : Finset ℕ) → h S ≤ h S') :
    6 * (g {0,1} * h {0,1} + g {0,2} * h {0,2} + g {0,3} * h {0,3} + g {1,2} * h {1,2} +
      g {1,3} * h {1,3} + g {2,3} * h {2,3}) ≤
      (g {0,1} + g {0,2} + g {0,3} + g {1,2} + g {1,3} + g {2,3}) *
      (h {0,1} + h {0,2} + h {0,3} + h {1,2} + h {1,3} + h {2,3}) := by
  have e03 : g {0,3} = g {0,2} := le_antisymm (ga _ (by decide) _ (by decide) (by decide)) (ga _ (by decide) _ (by decide) (by decide))
  have e13 : g {1,3} = g {1,2} := le_antisymm (ga _ (by decide) _ (by decide) (by decide)) (ga _ (by decide) _ (by decide) (by decide))
  have f03 : h {0,3} = h {0,1} := le_antisymm (hb _ (by decide) _ (by decide) (by decide)) (hb _ (by decide) _ (by decide) (by decide))
  have f12 : h {1,2} = h {0,2} := le_antisymm (hb _ (by decide) _ (by decide) (by decide)) (hb _ (by decide) _ (by decide) (by decide))
  have f13 : h {1,3} = h {0,1} := le_antisymm (hb _ (by decide) _ (by decide) (by decide)) (hb _ (by decide) _ (by decide) (by decide))
  have f23 : h {2,3} = h {0,2} := le_antisymm (hb _ (by decide) _ (by decide) (by decide)) (hb _ (by decide) _ (by decide) (by decide))
  rw [e03, e13, f03, f12, f13, f23]
  have c0 := ga {0,2} (by decide) {0,1} (by decide) (by decide)
  have c1 := ga {1,2} (by decide) {0,1} (by decide) (by decide)
  have c2 := ga {2,3} (by decide) {0,2} (by decide) (by decide)
  have c3 := ga {2,3} (by decide) {1,2} (by decide) (by decide)
  have d0 := hb {0,1} (by decide) {0,2} (by decide) (by decide)
  nlinarith [mul_nonneg (sub_nonneg.2 c0) (sub_nonneg.2 d0), mul_nonneg (sub_nonneg.2 c1) (sub_nonneg.2 d0), mul_nonneg (sub_nonneg.2 c2) (sub_nonneg.2 d0), mul_nonneg (sub_nonneg.2 c3) (sub_nonneg.2 d0)]

theorem na_c5_4 (g h : Finset ℕ → ℝ)
    (ga : ∀ S ∈ (Finset.range 4).powersetCard 2, ∀ S' ∈ (Finset.range 4).powersetCard 2,
      S ∩ ({0,1} : Finset ℕ) ⊆ S' ∩ ({0,1} : Finset ℕ) → g S ≤ g S')
    (hb : ∀ S ∈ (Finset.range 4).powersetCard 2, ∀ S' ∈ (Finset.range 4).powersetCard 2,
      S ∩ ({3} : Finset ℕ) ⊆ S' ∩ ({3} : Finset ℕ) → h S ≤ h S') :
    6 * (g {0,1} * h {0,1} + g {0,2} * h {0,2} + g {0,3} * h {0,3} + g {1,2} * h {1,2} +
      g {1,3} * h {1,3} + g {2,3} * h {2,3}) ≤
      (g {0,1} + g {0,2} + g {0,3} + g {1,2} + g {1,3} + g {2,3}) *
      (h {0,1} + h {0,2} + h {0,3} + h {1,2} + h {1,3} + h {2,3}) := by
  have e03 : g {0,3} = g {0,2} := le_antisymm (ga _ (by decide) _ (by decide) (by decide)) (ga _ (by decide) _ (by decide) (by decide))
  have e13 : g {1,3} = g {1,2} := le_antisymm (ga _ (by decide) _ (by decide) (by decide)) (ga _ (by decide) _ (by decide) (by decide))
  have f02 : h {0,2} = h {0,1} := le_antisymm (hb _ (by decide) _ (by decide) (by decide)) (hb _ (by decide) _ (by decide) (by decide))
  have f12 : h {1,2} = h {0,1} := le_antisymm (hb _ (by decide) _ (by decide) (by decide)) (hb _ (by decide) _ (by decide) (by decide))
  have f13 : h {1,3} = h {0,3} := le_antisymm (hb _ (by decide) _ (by decide) (by decide)) (hb _ (by decide) _ (by decide) (by decide))
  have f23 : h {2,3} = h {0,3} := le_antisymm (hb _ (by decide) _ (by decide) (by decide)) (hb _ (by decide) _ (by decide) (by decide))
  rw [e03, e13, f02, f12, f13, f23]
  have c0 := ga {0,2} (by decide) {0,1} (by decide) (by decide)
  have c1 := ga {1,2} (by decide) {0,1} (by decide) (by decide)
  have c2 := ga {2,3} (by decide) {0,2} (by decide) (by decide)
  have c3 := ga {2,3} (by decide) {1,2} (by decide) (by decide)
  have d0 := hb {0,1} (by decide) {0,3} (by decide) (by decide)
  nlinarith [mul_nonneg (sub_nonneg.2 c0) (sub_nonneg.2 d0), mul_nonneg (sub_nonneg.2 c1) (sub_nonneg.2 d0), mul_nonneg (sub_nonneg.2 c2) (sub_nonneg.2 d0), mul_nonneg (sub_nonneg.2 c3) (sub_nonneg.2 d0)]

theorem na_c5_10 (g h : Finset ℕ → ℝ)
    (ga : ∀ S ∈ (Finset.range 4).powersetCard 2, ∀ S' ∈ (Finset.range 4).powersetCard 2,
      S ∩ ({0,1} : Finset ℕ) ⊆ S' ∩ ({0,1} : Finset ℕ) → g S ≤ g S')
    (hb : ∀ S ∈ (Finset.range 4).powersetCard 2, ∀ S' ∈ (Finset.range 4).powersetCard 2,
      S ∩ ({2,3} : Finset ℕ) ⊆ S' ∩ ({2,3} : Finset ℕ) → h S ≤ h S') :
    6 * (g {0,1} * h {0,1} + g {0,2} * h {0,2} + g {0,3} * h {0,3} + g {1,2} * h {1,2} +
      g {1,3} * h {1,3} + g {2,3} * h {2,3}) ≤
      (g {0,1} + g {0,2} + g {0,3} + g {1,2} + g {1,3} + g {2,3}) *
      (h {0,1} + h {0,2} + h {0,3} + h {1,2} + h {1,3} + h {2,3}) := by
  have e03 : g {0,3} = g {0,2} := le_antisymm (ga _ (by decide) _ (by decide) (by decide)) (ga _ (by decide) _ (by decide) (by decide))
  have e13 : g {1,3} = g {1,2} := le_antisymm (ga _ (by decide) _ (by decide) (by decide)) (ga _ (by decide) _ (by decide) (by decide))
  have f12 : h {1,2} = h {0,2} := le_antisymm (hb _ (by decide) _ (by decide) (by decide)) (hb _ (by decide) _ (by decide) (by decide))
  have f13 : h {1,3} = h {0,3} := le_antisymm (hb _ (by decide) _ (by decide) (by decide)) (hb _ (by decide) _ (by decide) (by decide))
  rw [e03, e13, f12, f13]
  have c0 := ga {0,2} (by decide) {0,1} (by decide) (by decide)
  have c1 := ga {1,2} (by decide) {0,1} (by decide) (by decide)
  have c2 := ga {2,3} (by decide) {0,2} (by decide) (by decide)
  have c3 := ga {2,3} (by decide) {1,2} (by decide) (by decide)
  have d0 := hb {0,1} (by decide) {0,2} (by decide) (by decide)
  have d1 := hb {0,1} (by decide) {0,3} (by decide) (by decide)
  have d2 := hb {0,2} (by decide) {2,3} (by decide) (by decide)
  have d3 := hb {0,3} (by decide) {2,3} (by decide) (by decide)
  nlinarith [mul_nonneg (sub_nonneg.2 c0) (sub_nonneg.2 d0), mul_nonneg (sub_nonneg.2 c0) (sub_nonneg.2 d1), mul_nonneg (sub_nonneg.2 c0) (sub_nonneg.2 d2), mul_nonneg (sub_nonneg.2 c0) (sub_nonneg.2 d3), mul_nonneg (sub_nonneg.2 c1) (sub_nonneg.2 d0), mul_nonneg (sub_nonneg.2 c1) (sub_nonneg.2 d1), mul_nonneg (sub_nonneg.2 c1) (sub_nonneg.2 d2), mul_nonneg (sub_nonneg.2 c1) (sub_nonneg.2 d3), mul_nonneg (sub_nonneg.2 c2) (sub_nonneg.2 d0), mul_nonneg (sub_nonneg.2 c2) (sub_nonneg.2 d1), mul_nonneg (sub_nonneg.2 c2) (sub_nonneg.2 d2), mul_nonneg (sub_nonneg.2 c2) (sub_nonneg.2 d3), mul_nonneg (sub_nonneg.2 c3) (sub_nonneg.2 d0), mul_nonneg (sub_nonneg.2 c3) (sub_nonneg.2 d1), mul_nonneg (sub_nonneg.2 c3) (sub_nonneg.2 d2), mul_nonneg (sub_nonneg.2 c3) (sub_nonneg.2 d3)]

theorem na_c6_0 (g h : Finset ℕ → ℝ)
    (ga : ∀ S ∈ (Finset.range 4).powersetCard 2, ∀ S' ∈ (Finset.range 4).powersetCard 2,
      S ∩ ({0,2} : Finset ℕ) ⊆ S' ∩ ({0,2} : Finset ℕ) → g S ≤ g S')
    (hb : ∀ S ∈ (Finset.range 4).powersetCard 2, ∀ S' ∈ (Finset.range 4).powersetCard 2,
      S ∩ (∅ : Finset ℕ) ⊆ S' ∩ (∅ : Finset ℕ) → h S ≤ h S') :
    6 * (g {0,1} * h {0,1} + g {0,2} * h {0,2} + g {0,3} * h {0,3} + g {1,2} * h {1,2} +
      g {1,3} * h {1,3} + g {2,3} * h {2,3}) ≤
      (g {0,1} + g {0,2} + g {0,3} + g {1,2} + g {1,3} + g {2,3}) *
      (h {0,1} + h {0,2} + h {0,3} + h {1,2} + h {1,3} + h {2,3}) := by
  have e03 : g {0,3} = g {0,1} := le_antisymm (ga _ (by decide) _ (by decide) (by decide)) (ga _ (by decide) _ (by decide) (by decide))
  have e23 : g {2,3} = g {1,2} := le_antisymm (ga _ (by decide) _ (by decide) (by decide)) (ga _ (by decide) _ (by decide) (by decide))
  have f02 : h {0,2} = h {0,1} := le_antisymm (hb _ (by decide) _ (by decide) (by decide)) (hb _ (by decide) _ (by decide) (by decide))
  have f03 : h {0,3} = h {0,1} := le_antisymm (hb _ (by decide) _ (by decide) (by decide)) (hb _ (by decide) _ (by decide) (by decide))
  have f12 : h {1,2} = h {0,1} := le_antisymm (hb _ (by decide) _ (by decide) (by decide)) (hb _ (by decide) _ (by decide) (by decide))
  have f13 : h {1,3} = h {0,1} := le_antisymm (hb _ (by decide) _ (by decide) (by decide)) (hb _ (by decide) _ (by decide) (by decide))
  have f23 : h {2,3} = h {0,1} := le_antisymm (hb _ (by decide) _ (by decide) (by decide)) (hb _ (by decide) _ (by decide) (by decide))
  rw [e03, e23, f02, f03, f12, f13, f23]
  have c0 := ga {0,1} (by decide) {0,2} (by decide) (by decide)
  have c1 := ga {1,2} (by decide) {0,2} (by decide) (by decide)
  have c2 := ga {1,3} (by decide) {0,1} (by decide) (by decide)
  have c3 := ga {1,3} (by decide) {1,2} (by decide) (by decide)
  nlinarith

theorem na_c6_2 (g h : Finset ℕ → ℝ)
    (ga : ∀ S ∈ (Finset.range 4).powersetCard 2, ∀ S' ∈ (Finset.range 4).powersetCard 2,
      S ∩ ({0,2} : Finset ℕ) ⊆ S' ∩ ({0,2} : Finset ℕ) → g S ≤ g S')
    (hb : ∀ S ∈ (Finset.range 4).powersetCard 2, ∀ S' ∈ (Finset.range 4).powersetCard 2,
      S ∩ ({1} : Finset ℕ) ⊆ S' ∩ ({1} : Finset ℕ) → h S ≤ h S') :
    6 * (g {0,1} * h {0,1} + g {0,2} * h {0,2} + g {0,3} * h {0,3} + g {1,2} * h {1,2} +
      g {1,3} * h {1,3} + g {2,3} * h {2,3}) ≤
      (g {0,1} + g {0,2} + g {0,3} + g {1,2} + g {1,3} + g {2,3}) *
      (h {0,1} + h {0,2} + h {0,3} + h {1,2} + h {1,3} + h {2,3}) := by
  have e03 : g {0,3} = g {0,1} := le_antisymm (ga _ (by decide) _ (by decide) (by decide)) (ga _ (by decide) _ (by decide) (by decide))
  have e23 : g {2,3} = g {1,2} := le_antisymm (ga _ (by decide) _ (by decide) (by decide)) (ga _ (by decide) _ (by decide) (by decide))
  have f03 : h {0,3} = h {0,2} := le_antisymm (hb _ (by decide) _ (by decide) (by decide)) (hb _ (by decide) _ (by decide) (by decide))
  have f12 : h {1,2} = h {0,1} := le_antisymm (hb _ (by decide) _ (by decide) (by decide)) (hb _ (by decide) _ (by decide) (by decide))
  have f13 : h {1,3} = h {0,1} := le_antisymm (hb _ (by decide) _ (by decide) (by decide)) (hb _ (by decide) _ (by decide) (by decide))
  have f23 : h {2,3} = h {0,2} := le_antisymm (hb _ (by decide) _ (by decide) (by decide)) (hb _ (by decide) _ (by decide) (by decide))
  rw [e03, e23, f03, f12, f13, f23]
  have c0 := ga {0,1} (by decide) {0,2} (by decide) (by decide)
  have c1 := ga {1,2} (by decide) {0,2} (by decide) (by decide)
  have c2 := ga {1,3} (by decide) {0,1} (by decide) (by decide)
  have c3 := ga {1,3} (by decide) {1,2} (by decide) (by decide)
  have d0 := hb {0,2} (by decide) {0,1} (by decide) (by decide)
  nlinarith [mul_nonneg (sub_nonneg.2 c0) (sub_nonneg.2 d0), mul_nonneg (sub_nonneg.2 c1) (sub_nonneg.2 d0), mul_nonneg (sub_nonneg.2 c2) (sub_nonneg.2 d0), mul_nonneg (sub_nonneg.2 c3) (sub_nonneg.2 d0)]

theorem na_c6_4 (g h : Finset ℕ → ℝ)
    (ga : ∀ S ∈ (Finset.range 4).powersetCard 2, ∀ S' ∈ (Finset.range 4).powersetCard 2,
      S ∩ ({0,2} : Finset ℕ) ⊆ S' ∩ ({0,2} : Finset ℕ) → g S ≤ g S')
    (hb : ∀ S ∈ (Finset.range 4).powersetCard 2, ∀ S' ∈ (Finset.range 4).powersetCard 2,
      S ∩ ({3} : Finset ℕ) ⊆ S' ∩ ({3} : Finset ℕ) → h S ≤ h S') :
    6 * (g {0,1} * h {0,1} + g {0,2} * h {0,2} + g {0,3} * h {0,3} + g {1,2} * h {1,2} +
      g {1,3} * h {1,3} + g {2,3} * h {2,3}) ≤
      (g {0,1} + g {0,2} + g {0,3} + g {1,2} + g {1,3} + g {2,3}) *
      (h {0,1} + h {0,2} + h {0,3} + h {1,2} + h {1,3} + h {2,3}) := by
  have e03 : g {0,3} = g {0,1} := le_antisymm (ga _ (by decide) _ (by decide) (by decide)) (ga _ (by decide) _ (by decide) (by decide))
  have e23 : g {2,3} = g {1,2} := le_antisymm (ga _ (by decide) _ (by decide) (by decide)) (ga _ (by decide) _ (by decide) (by decide))
  have f02 : h {0,2} = h {0,1} := le_antisymm (hb _ (by decide) _ (by decide) (by decide)) (hb _ (by decide) _ (by decide) (by decide))
  have f12 : h {1,2} = h {0,1} := le_antisymm (hb _ (by decide) _ (by decide) (by decide)) (hb _ (by decide) _ (by decide) (by decide))
  have f13 : h {1,3} = h {0,3} := le_antisymm (hb _ (by decide) _ (by decide) (by decide)) (hb _ (by decide) _ (by decide) (by decide))
  have f23 : h {2,3} = h {0,3} := le_antisymm (hb _ (by decide) _ (by decide) (by decide)) (hb _ (by decide) _ (by decide) (by decide))
  rw [e03, e23, f02, f12, f13, f23]
  have c0 := ga {0,1} (by decide) {0,2} (by decide) (by decide)
  have c1 := ga {1,2} (by decide) {0,2} (by decide) (by decide)
  have c2 := ga {1,3} (by decide) {0,1} (by decide) (by decide)
  have c3 := ga {1,3} (by decide) {1,2} (by decide) (by decide)
  have d0 := hb {0,1} (by decide) {0,3} (by decide) (by decide)
  nlinarith [mul_nonneg (sub_nonneg.2 c0) (sub_nonneg.2 d0), mul_nonneg (sub_nonneg.2 c1) (sub_nonneg.2 d0), mul_nonneg (sub_nonneg.2 c2) (sub_nonneg.2 d0), mul_nonneg (sub_nonneg.2 c3) (sub_nonneg.2 d0)]

theorem na_c6_9 (g h : Finset ℕ → ℝ)
    (ga : ∀ S ∈ (Finset.range 4).powersetCard 2, ∀ S' ∈ (Finset.range 4).powersetCard 2,
      S ∩ ({0,2} : Finset ℕ) ⊆ S' ∩ ({0,2} : Finset ℕ) → g S ≤ g S')
    (hb : ∀ S ∈ (Finset.range 4).powersetCard 2, ∀ S' ∈ (Finset.range 4).powersetCard 2,
      S ∩ ({1,3} : Finset ℕ) ⊆ S' ∩ ({1,3} : Finset ℕ) → h S ≤ h S') :
    6 * (g {0,1} * h {0,1} + g {0,2} * h {0,2} + g {0,3} * h {0,3} + g {1,2} * h {1,2} +
      g {1,3} * h {1,3} + g {2,3} * h {2,3}) ≤
      (g {0,1} + g {0,2} + g {0,3} + g {1,2} + g {1,3} + g {2,3}) *
      (h {0,1} + h {0,2} + h {0,3} + h {1,2} + h {1,3} + h {2,3}) := by
  have e03 : g {0,3} = g {0,1} := le_antisymm (ga _ (by decide) _ (by decide) (by decide)) (ga _ (by decide) _ (by decide) (by decide))
  have e23 : g {2,3} = g {1,2} := le_antisymm (ga _ (by decide) _ (by decide) (by decide)) (ga _ (by decide) _ (by decide) (by decide))
  have f12 : h {1,2} = h {0,1} := le_antisymm (hb _ (by decide) _ (by decide) (by decide)) (hb _ (by decide) _ (by decide) (by decide))
  have f23 : h {2,3} = h {0,3} := le_antisymm (hb _ (by decide) _ (by decide) (by decide)) (hb _ (by decide) _ (by decide) (by decide))
  rw [e03, e23, f12, f23]
  have c0 := ga {0,1} (by decide) {0,2} (by decide) (by decide)
  have c1 := ga {1,2} (by decide) {0,2} (by decide) (by decide)
  have c2 := ga {1,3} (by decide) {0,1} (by decide) (by decide)
  have c3 := ga {1,3} (by decide) {1,2} (by decide) (by decide)
  have d0 := hb {0,1} (by decide) {1,3} (by decide) (by decide)
  have d1 := hb {0,2} (by decide) {0,1} (by decide) (by decide)
  have d2 := hb {0,2} (by decide) {0,3} (by decide) (by decide)
  have d3 := hb {0,3} (by decide) {1,3} (by decide) (by decide)
  nlinarith [mul_nonneg (sub_nonneg.2 c0) (sub_nonneg.2 d0), mul_nonneg (sub_nonneg.2 c0) (sub_nonneg.2 d1), mul_nonneg (sub_nonneg.2 c0) (sub_nonneg.2 d2), mul_nonneg (sub_nonneg.2 c0) (sub_nonneg.2 d3), mul_nonneg (sub_nonneg.2 c1) (sub_nonneg.2 d0), mul_nonneg (sub_nonneg.2 c1) (sub_nonneg.2 d1), mul_nonneg (sub_nonneg.2 c1) (sub_nonneg.2 d2), mul_nonneg (sub_nonneg.2 c1) (sub_nonneg.2 d3), mul_nonneg (sub_nonneg.2 c2) (sub_nonneg.2 d0), mul_nonneg (sub_nonneg.2 c2) (sub_nonneg.2 d1), mul_nonneg (sub_nonneg.2 c2) (sub_nonneg.2 d2), mul_nonneg (sub_nonneg.2 c2) (sub_nonneg.2 d3), mul_nonneg (sub_nonneg.2 c3) (sub_nonneg.2 d0), mul_nonneg (sub_nonneg.2 c3) (sub_nonneg.2 d1), mul_nonneg (sub_nonneg.2 c3) (sub_nonneg.2 d2), mul_nonneg (sub_nonneg.2 c3) (sub_nonneg.2 d3)]

theorem na_c7_0 (g h : Finset ℕ → ℝ)
    (ga : ∀ S ∈ (Finset.range 4).powersetCard 2, ∀ S' ∈ (Finset.range 4).powersetCard 2,
      S ∩ ({0,3} : Finset ℕ) ⊆ S' ∩ ({0,3} : Finset ℕ) → g S ≤ g S')
    (hb : ∀ S ∈ (Finset.range 4).powersetCard 2, ∀ S' ∈ (Finset.range 4).powersetCard 2,
      S ∩ (∅ : Finset ℕ) ⊆ S' ∩ (∅ : Finset ℕ) → h S ≤ h S') :
    6 * (g {0,1} * h {0,1} + g {0,2} * h {0,2} + g {0,3} * h {0,3} + g {1,2} * h {1,2} +
      g {1,3} * h {1,3} + g {2,3} * h {2,3}) ≤
      (g {0,1} + g {0,2} + g {0,3} + g {1,2} + g {1,3} + g {2,3}) *
      (h {0,1} + h {0,2} + h {0,3} + h {1,2} + h {1,3} + h {2,3}) := by
  have e02 : g {0,2} = g {0,1} := le_antisymm (ga _ (by decide) _ (by decide) (by decide)) (ga _ (by decide) _ (by decide) (by decide))
  have e23 : g {2,3} = g {1,3} := le_antisymm (ga _ (by decide) _ (by decide) (by decide)) (ga _ (by decide) _ (by decide) (by decide))
  have f02 : h {0,2} = h {0,1} := le_antisymm (hb _ (by decide) _ (by decide) (by decide)) (hb _ (by decide) _ (by decide) (by decide))
  have f03 : h {0,3} = h {0,1} := le_antisymm (hb _ (by decide) _ (by decide) (by decide)) (hb _ (by decide) _ (by decide) (by decide))
  have f12 : h {1,2} = h {0,1} := le_antisymm (hb _ (by decide) _ (by decide) (by decide)) (hb _ (by decide) _ (by decide) (by decide))
  have f13 : h {1,3} = h {0,1} := le_antisymm (hb _ (by decide) _ (by decide) (by decide)) (hb _ (by decide) _ (by decide) (by decide))
  have f23 : h {2,3} = h {0,1} := le_antisymm (hb _ (by decide) _ (by decide) (by decide)) (hb _ (by decide) _ (by decide) (by decide))
  rw [e02, e23, f02, f03, f12, f13, f23]
  have c0 := ga {0,1} (by decide) {0,3} (by decide) (by decide)
  have c1 := ga {1,2} (by decide) {0,1} (by decide) (by decide)
  have c2 := ga {1,2} (by decide) {1,3} (by decide) (by decide)
  have c3 := ga {1,3} (by decide) {0,3} (by decide) (by decide)
  nlinarith

theorem na_c7_2 (g h : Finset ℕ → ℝ)
    (ga : ∀ S ∈ (Finset.range 4).powersetCard 2, ∀ S' ∈ (Finset.range 4).powersetCard 2,
      S ∩ ({0,3} : Finset ℕ) ⊆ S' ∩ ({0,3} : Finset ℕ) → g S ≤ g S')
    (hb : ∀ S ∈ (Finset.range 4).powersetCard 2, ∀ S' ∈ (Finset.range 4).powersetCard 2,
      S ∩ ({1} : Finset ℕ) ⊆ S' ∩ ({1} : Finset ℕ) → h S ≤ h S') :
    6 * (g {0,1} * h {0,1} + g {0,2} * h {0,2} + g {0,3} * h {0,3} + g {1,2} * h {1,2} +
      g {1,3} * h {1,3} + g {2,3} * h {2,3}) ≤
      (g {0,1} + g {0,2} + g {0,3} + g {1,2} + g {1,3} + g {2,3}) *
      (h {0,1} + h {0,2} + h {0,3} + h {1,2} + h {1,3} + h {2,3}) := by
  have e02 : g {0,2} = g {0,1} := le_antisymm (ga _ (by decide) _ (by decide) (by decide)) (ga _ (by decide) _ (by decide) (by decide))
  have e23 : g {2,3} = g {1,3} := le_antisymm (ga _ (by decide) _ (by decide) (by decide)) (ga _ (by decide) _ (by decide) (by decide))
  have f03 : h {0,3} = h {0,2} := le_antisymm (hb _ (by decide) _ (by decide) (by decide)) (hb _ (by decide) _ (by decide) (by decide))
  have f12 : h {1,2} = h {0,1} := le_antisymm (hb _ (by decide) _ (by decide) (by decide)) (hb _ (by decide) _ (by decide) (by decide))
  have f13 : h {1,3} = h {0,1} := le_antisymm (hb _ (by decide) _ (by decide) (by decide)) (hb _ (by decide) _ (by decide) (by decide))
  have f23 : h {2,3} = h {0,2} := le_antisymm (hb _ (by decide) _ (by decide) (by decide)) (hb _ (by decide) _ (by decide) (by decide))
  rw [e02, e23, f03, f12, f13, f23]
  have c0 := ga {0,1} (by decide) {0,3} (by decide) (by decide)
  have c1 := ga {1,2} (by decide) {0,1} (by decide) (by decide)
  have c2 := ga {1,2} (by decide) {1,3} (by decide) (by decide)
  have c3 := ga {1,3} (by decide) {0,3} (by decide) (by decide)
  have d0 := hb {0,2} (by decide) {0,1} (by decide) (by decide)
  nlinarith [mul_nonneg (sub_nonneg.2 c0) (sub_nonneg.2 d0), mul_nonneg (sub_nonneg.2 c1) (sub_nonneg.2 d0), mul_nonneg (sub_nonneg.2 c2) (sub_nonneg.2 d0), mul_nonneg (sub_nonneg.2 c3) (sub_nonneg.2 d0)]

theorem na_c7_3 (g h : Finset ℕ → ℝ)
    (ga : ∀ S ∈ (Finset.range 4).powersetCard 2, ∀ S' ∈ (Finset.range 4).powersetCard 2,
      S ∩ ({0,3} : Finset ℕ) ⊆ S' ∩ ({0,3} : Finset ℕ) → g S ≤ g S')
    (hb : ∀ S ∈ (Finset.range 4).powersetCard 2, ∀ S' ∈ (Finset.range 4).powersetCard 2,
      S ∩ ({2} : Finset ℕ) ⊆ S' ∩ ({2} : Finset ℕ) → h S ≤ h S') :
    6 * (g {0,1} * h {0,1} + g {0,2} * h {0,2} + g {0,3} * h {0,3} + g {1,2} * h {1,2} +
      g {1,3} * h {1,3} + g {2,3} * h {2,3}) ≤
      (g {0,1} + g {0,2} + g {0,3} + g {1,2} + g {1,3} + g {2,3}) *
      (h {0,1} + h {0,2} + h {0,3} + h {1,2} + h {1,3} + h {2,3}) := by
  have e02 : g {0,2} = g {0,1} := le_antisymm (ga _ (by decide) _ (by decide) (by decide)) (ga _ (by decide) _ (by decide) (by decide))
  have e23 : g {2,3} = g {1,3} := le_antisymm (ga _ (by decide) _ (by decide) (by decide)) (ga _ (by decide) _ (by decide) (by decide))
  have f03 : h {0,3} = h {0,1} := le_antisymm (hb _ (by decide) _ (by decide) (by decide)) (hb _ (by decide) _ (by decide) (by decide))
  have f12 : h {1,2} = h {0,2} := le_antisymm (hb _ (by decide) _ (by decide) (by decide)) (hb _ (by decide) _ (by decide) (by decide))
  have f13 : h {1,3} = h {0,1} := le_antisymm (hb _ (by decide) _ (by decide) (by decide)) (hb _ (by decide) _ (by decide) (by decide))
  have f23 : h {2,3} = h {0,2} := le_antisymm (hb _ (by decide) _ (by decide) (by decide)) (hb _ (by decide) _ (by decide) (by decide))
  rw [e02, e23, f03, f12, f13, f23]
  have c0 := ga {0,1} (by decide) {0,3} (by decide) (by decide)
  have c1 := ga {1,2} (by decide) {0,1} (by decide) (by decide)
  have c2 := ga {1,2} (by decide) {1,3} (by decide) (by decide)
  have c3 := ga {1,3} (by decide) {0,3} (by decide) (by decide)
  have d0 := hb {0,1} (by decide) {0,2} (by decide) (by decide)
  nlinarith [mul_nonneg (sub_nonneg.2 c0) (sub_nonneg.2 d0), mul_nonneg (sub_nonneg.2 c1) (sub_nonneg.2 d0), mul_nonneg (sub_nonneg.2 c2) (sub_nonneg.2 d0), mul_nonneg (sub_nonneg.2 c3) (sub_nonneg.2 d0)]

theorem na_c7_8 (g h : Finset ℕ → ℝ)
    (ga : ∀ S ∈ (Finset.range 4).powersetCard 2, ∀ S' ∈ (Finset.range 4).powersetCard 2,
      S ∩ ({0,3} : Finset ℕ) ⊆ S' ∩ ({0,3} : Finset ℕ) → g S ≤ g S')
    (hb : ∀ S ∈ (Finset.range 4).powersetCard 2, ∀ S' ∈ (Finset.range 4).powersetCard 2,
      S ∩ ({1,2} : Finset ℕ) ⊆ S' ∩ ({1,2} : Finset ℕ) → h S ≤ h S') :
    6 * (g {0,1} * h {0,1} + g {0,2} * h {0,2} + g {0,3} * h {0,3} + g {1,2} * h {1,2} +
      g {1,3} * h {1,3} + g {2,3} * h {2,3}) ≤
      (g {0,1} + g {0,2} + g {0,3} + g {1,2} + g {1,3} + g {2,3}) *
      (h {0,1} + h {0,2} + h {0,3} + h {1,2} + h {1,3} + h {2,3}) := by
  have e02 : g {0,2} = g {0,1} := le_antisymm (ga _ (by decide) _ (by decide) (by decide)) (ga _ (by decide) _ (by decide) (by decide))
  have e23 : g {2,3} = g {1,3} := le_antisymm (ga _ (by decide) _ (by decide) (by decide)) (ga _ (by decide) _ (by decide) (by decide))
  have f13 : h {1,3} = h {0,1} := le_antisymm (hb _ (by decide) _ (by decide) (by decide)) (hb _ (by decide) _ (by decide) (by decide))
  have f23 : h {2,3} = h {0,2} := le_antisymm (hb _ (by decide) _ (by decide) (by decide)) (hb _ (by decide) _ (by decide) (by decide))
  rw [e02, e23, f13, f23]
  have c0 := ga {0,1} (by decide) {0,3} (by decide) (by decide)
  have c1 := ga {1,2} (by decide) {0,1} (by decide) (by decide)
  have c2 := ga {1,2} (by decide) {1,3} (by decide) (by decide)
  have c3 := ga {1,3} (by decide) {0,3} (by decide) (by decide)
  have d0 := hb {0,1} (by decide) {1,2} (by decide) (by decide)
  have d1 := hb {0,2} (by decide) {1,2} (by decide) (by decide)
  have d2 := hb {0,3} (by decide) {0,1} (by decide) (by decide)
  have d3 := hb {0,3} (by decide) {0,2} (by decide) (by decide)
  nlinarith [mul_nonneg (sub_nonneg.2 c0) (sub_nonneg.2 d0), mul_nonneg (sub_nonneg.2 c0) (sub_nonneg.2 d1), mul_nonneg (sub_nonneg.2 c0) (sub_nonneg.2 d2), mul_nonneg (sub_nonneg.2 c0) (sub_nonneg.2 d3), mul_nonneg (sub_nonneg.2 c1) (sub_nonneg.2 d0), mul_nonneg (sub_nonneg.2 c1) (sub_nonneg.2 d1), mul_nonneg (sub_nonneg.2 c1) (sub_nonneg.2 d2), mul_nonneg (sub_nonneg.2 c1) (sub_nonneg.2 d3), mul_nonneg (sub_nonneg.2 c2) (sub_nonneg.2 d0), mul_nonneg (sub_nonneg.2 c2) (sub_nonneg.2 d1), mul_nonneg (sub_nonneg.2 c2) (sub_nonneg.2 d2), mul_nonneg (sub_nonneg.2 c2) (sub_nonneg.2 d3), mul_nonneg (sub_nonneg.2 c3) (sub_nonneg.2 d0), mul_nonneg (sub_nonneg.2 c3) (sub_nonneg.2 d1), mul_nonneg (sub_nonneg.2 c3) (sub_nonneg.2 d2), mul_nonneg (sub_nonneg.2 c3) (sub_nonneg.2 d3)]

theorem na_c8_0 (g h : Finset ℕ → ℝ)
    (ga : ∀ S ∈ (Finset.range 4).powersetCard 2, ∀ S' ∈ (Finset.range 4).powersetCard 2,
      S ∩ ({1,2} : Finset ℕ) ⊆ S' ∩ ({1,2} : Finset ℕ) → g S ≤ g S')
    (hb : ∀ S ∈ (Finset.range 4).powersetCard 2, ∀ S' ∈ (Finset.range 4).powersetCard 2,
      S ∩ (∅ : Finset ℕ) ⊆ S' ∩ (∅ : Finset ℕ) → h S ≤ h S') :
    6 * (g {0,1} * h {0,1} + g {0,2} * h {0,2} + g {0,3} * h {0,3} + g {1,2} * h {1,2} +
      g {1,3} * h {1,3} + g {2,3} * h {2,3}) ≤
      (g {0,1} + g {0,2} + g {0,3} + g {1,2} + g {1,3} + g {2,3}) *
      (h {0,1} + h {0,2} + h {0,3} + h {1,2} + h {1,3} + h {2,3}) := by
  have e13 : g {1,3} = g {0,1} := le_antisymm (ga _ (by decide) _ (by decide) (by decide)) (ga _ (by decide) _ (by decide) (by decide))
  have e23 : g {2,3} = g {0,2} := le_antisymm (ga _ (by decide) _ (by decide) (by decide)) (ga _ (by decide) _ (by decide) (by decide))
  have f02 : h {0,2} = h {0,1} := le_antisymm (hb _ (by decide) _ (by decide) (by decide)) (hb _ (by decide) _ (by decide) (by decide))
  have f03 : h {0,3} = h {0,1} := le_antisymm (hb _ (by decide) _ (by decide) (by decide)) (hb _ (by decide) _ (by decide) (by decide))
  have f12 : h {1,2} = h {0,1} := le_antisymm (hb _ (by decide) _ (by decide) (by decide)) (hb _ (by decide) _ (by decide) (by decide))
  have f13 : h {1,3} = h {0,1} := le_antisymm (hb _ (by decide) _ (by decide) (by decide)) (hb _ (by decide) _ (by decide) (by decide))
  have f23 : h {2,3} = h {0,1} := le_antisymm (hb _ (by decide) _ (by decide) (by decide)) (hb _ (by decide) _ (by decide) (by decide))
  rw [e13, e23, f02, f03, f12, f13, f23]
  have c0 := ga {0,1} (by decide) {1,2} (by decide) (by decide)
  have c1 := ga {0,2} (by decide) {1,2} (by decide) (by decide)
  have c2 := ga {0,3} (by decide) {0,1} (by decide) (by decide)
  have c3 := ga {0,3} (by decide) {0,2} (by decide) (by decide)
  nlinarith

theorem na_c8_1 (g h : Finset ℕ → ℝ)
    (ga : ∀ S ∈ (Finset.range 4).powersetCard 2, ∀ S' ∈ (Finset.range 4).powersetCard 2,
      S ∩ ({1,2} : Finset ℕ) ⊆ S' ∩ ({1,2} : Finset ℕ) → g S ≤ g S')
    (hb : ∀ S ∈ (Finset.range 4).powersetCard 2, ∀ S' ∈ (Finset.range 4).powersetCard 2,
      S ∩ ({0} : Finset ℕ) ⊆ S' ∩ ({0} : Finset ℕ) → h S ≤ h S') :
    6 * (g {0,1} * h {0,1} + g {0,2} * h {0,2} + g {0,3} * h {0,3} + g {1,2} * h {1,2} +
      g {1,3} * h {1,3} + g {2,3} * h {2,3}) ≤
      (g {0,1} + g {0,2} + g {0,3} + g {1,2} + g {1,3} + g {2,3}) *
      (h {0,1} + h {0,2} + h {0,3} + h {1,2} + h {1,3} + h {2,3}) := by
  have e13 : g {1,3} = g {0,1} := le_antisymm (ga _ (by decide) _ (by decide) (by decide)) (ga _ (by decide) _ (by decide) (by decide))
  have e23 : g {2,3} = g {0,2} := le_antisymm (ga _ (by decide) _ (by decide) (by decide)) (ga _ (by decide) _ (by decide) (by decide))
  have f02 : h {0,2} = h {0,1} := le_antisymm (hb _ (by decide) _ (by decide) (by decide)) (hb _ (by decide) _ (by decide) (by decide))
  have f03 : h {0,3} = h {0,1} := le_antisymm (hb _ (by decide) _ (by decide) (by decide)) (hb _ (by decide) _ (by decide) (by decide))
  have f13 : h {1,3} = h {1,2} := le_antisymm (hb _ (by decide) _ (by decide) (by decide)) (hb _ (by decide) _ (by decide) (by decide))
  have f23 : h {2,3} = h {1,2} := le_antisymm (hb _ (by decide) _ (by decide) (by decide)) (hb _ (by decide) _ (by decide) (by decide))
  rw [e13, e23, f02, f03, f13, f23]
  have c0 := ga {0,1} (by decide) {1,2} (by decide) (by decide)
  have c1 := ga {0,2} (by decide) {1,2} (by decide) (by decide)
  have c2 := ga {0,3} (by decide) {0,1} (by decide) (by decide)
  have c3 := ga {0,3} (by decide) {0,2} (by decide) (by decide)
  have d0 := hb {1,2} (by decide) {0,1} (by decide) (by decide)
  nlinarith [mul_nonneg (sub_nonneg.2 c0) (sub_nonneg.2 d0), mul_nonneg (sub_nonneg.2 c1) (sub_nonneg.2 d0), mul_nonneg (sub_nonneg.2 c2) (sub_nonneg.2 d0), mul_nonneg (sub_nonneg.2 c3) (sub_nonneg.2 d0)]

theorem na_c8_4 (g h : Finset ℕ → ℝ)
    (ga : ∀ S ∈ (Finset.range 4).powersetCard 2, ∀ S' ∈ (Finset.range 4).powersetCard 2,
      S ∩ ({1,2} : Finset ℕ) ⊆ S' ∩ ({1,2} : Finset ℕ) → g S ≤ g S')
    (hb : ∀ S ∈ (Finset.range 4).powersetCard 2, ∀ S' ∈ (Finset.range 4).powersetCard 2,
      S ∩ ({3} : Finset ℕ) ⊆ S' ∩ ({3} : Finset ℕ) → h S ≤ h S') :
    6 * (g {0,1} * h {0,1} + g {0,2} * h {0,2} + g {0,3} * h {0,3} + g {1,2} * h {1,2} +
      g {1,3} * h {1,3} + g {2,3} * h {2,3}) ≤
      (g {0,1} + g {0,2} + g {0,3} + g {1,2} + g {1,3} + g {2,3}) *
      (h {0,1} + h {0,2} + h {0,3} + h {1,2} + h {1,3} + h {2,3}) := by
  have e13 : g {1,3} = g {0,1} := le_antisymm (ga _ (by decide) _ (by decide) (by decide)) (ga _ (by decide) _ (by decide) (by decide))
  have e23 : g {2,3} = g {0,2} := le_antisymm (ga _ (by decide) _ (by decide) (by decide)) (ga _ (by decide) _ (by decide) (by decide))
  have f02 : h {0,2} = h {0,1} := le_antisymm (hb _ (by decide) _ (by decide) (by decide)) (hb _ (by decide) _ (by decide) (by decide))
  have f12 : h {1,2} = h {0,1} := le_antisymm (hb _ (by decide) _ (by decide) (by decide)) (hb _ (by decide) _ (by decide) (by decide))
  have f13 : h {1,3} = h {0,3} := le_antisymm (hb _ (by decide) _ (by decide) (by decide)) (hb _ (by decide) _ (by decide) (by decide))
  have f23 : h {2,3} = h {0,3} := le_antisymm (hb _ (by decide) _ (by decide) (by decide)) (hb _ (by decide) _ (by decide) (by decide))
  rw [e13, e23, f02, f12, f13, f23]
  have c0 := ga {0,1} (by decide) {1,2} (by decide) (by decide)
  have c1 := ga {0,2} (by decide) {1,2} (by decide) (by decide)
  have c2 := ga {0,3} (by decide) {0,1} (by decide) (by decide)
  have c3 := ga {0,3} (by decide) {0,2} (by decide) (by decide)
  have d0 := hb {0,1} (by decide) {0,3} (by decide) (by decide)
  nlinarith [mul_nonneg (sub_nonneg.2 c0) (sub_nonneg.2 d0), mul_nonneg (sub_nonneg.2 c1) (sub_nonneg.2 d0), mul_nonneg (sub_nonneg.2 c2) (sub_nonneg.2 d0), mul_nonneg (sub_nonneg.2 c3) (sub_nonneg.2 d0)]

theorem na_c8_7 (g h : Finset ℕ → ℝ)
    (ga : ∀ S ∈ (Finset.range 4).powersetCard 2, ∀ S' ∈ (Finset.range 4).powersetCard 2,
      S ∩ ({1,2} : Finset ℕ) ⊆ S' ∩ ({1,2} : Finset ℕ) → g S ≤ g S')
    (hb : ∀ S ∈ (Finset.range 4).powersetCard 2, ∀ S' ∈ (Finset.range 4).powersetCard 2,
      S ∩ ({0,3} : Finset ℕ) ⊆ S' ∩ ({0,3} : Finset ℕ) → h S ≤ h S') :
    6 * (g {0,1} * h {0,1} + g {0,2} * h {0,2} + g {0,3} * h {0,3} + g {1,2} * h {1,2} +
      g {1,3} * h {1,3} + g {2,3} * h {2,3}) ≤
      (g {0,1} + g {0,2} + g {0,3} + g {1,2} + g {1,3} + g {2,3}) *
      (h {0,1} + h {0,2} + h {0,3} + h {1,2} + h {1,3} + h {2,3}) := by
  have e13 : g {1,3} = g {0,1} := le_antisymm (ga _ (by decide) _ (by decide) (by decide)) (ga _ (by decide) _ (by decide) (by decide))
  have e23 : g {2,3} = g {0,2} := le_antisymm (ga _ (by decide) _ (by decide) (by decide)) (ga _ (by decide) _ (by decide) (by decide))
  have f02 : h {0,2} = h {0,1} := le_antisymm (hb _ (by decide) _ (by decide) (by decide)) (hb _ (by decide) _ (by decide) (by decide))
  have f23 : h {2,3} = h {1,3} := le_antisymm (hb _ (by decide) _ (by decide) (by decide)) (hb _ (by decide) _ (by decide) (by decide))
  rw [e13, e23, f02, f23]
  have c0 := ga {0,1} (by decide) {1,2} (by decide) (by decide)
  have c1 := ga {0,2} (by decide) {1,2} (by decide) (by decide)
  have c2 := ga {0,3} (by decide) {0,1} (by decide) (by decide)
  have c3 := ga {0,3} (by decide) {0,2} (by decide) (by decide)
  have d0 := hb {0,1} (by decide) {0,3} (by decide) (by decide)
  have d1 := hb {1,2} (by decide) {0,1} (by decide) (by decide)
  have d2 := hb {1,2} (by decide) {1,3} (by decide) (by decide)
  have d3 := hb {1,3} (by decide) {0,3} (by decide) (by decide)
  nlinarith [mul_nonneg (sub_nonneg.2 c0) (sub_nonneg.2 d0), mul_nonneg (sub_nonneg.2 c0) (sub_nonneg.2 d1), mul_nonneg (sub_nonneg.2 c0) (sub_nonneg.2 d2), mul_nonneg (sub_nonneg.2 c0) (sub_nonneg.2 d3), mul_nonneg (sub_nonneg.2 c1) (sub_nonneg.2 d0), mul_nonneg (sub_nonneg.2 c1) (sub_nonneg.2 d1), mul_nonneg (sub_nonneg.2 c1) (sub_nonneg.2 d2), mul_nonneg (sub_nonneg.2 c1) (sub_nonneg.2 d3), mul_nonneg (sub_nonneg.2 c2) (sub_nonneg.2 d0), mul_nonneg (sub_nonneg.2 c2) (sub_nonneg.2 d1), mul_nonneg (sub_nonneg.2 c2) (sub_nonneg.2 d2), mul_nonneg (sub_nonneg.2 c2) (sub_nonneg.2 d3), mul_nonneg (sub_nonneg.2 c3) (sub_nonneg.2 d0), mul_nonneg (sub_nonneg.2 c3) (sub_nonneg.2 d1), mul_nonneg (sub_nonneg.2 c3) (sub_nonneg.2 d2), mul_nonneg (sub_nonneg.2 c3) (sub_nonneg.2 d3)]

theorem na_c9_0 (g h : Finset ℕ → ℝ)
    (ga : ∀ S ∈ (Finset.range 4).powersetCard 2, ∀ S' ∈ (Finset.range 4).powersetCard 2,
      S ∩ ({1,3} : Finset ℕ) ⊆ S' ∩ ({1,3} : Finset ℕ) → g S ≤ g S')
    (hb : ∀ S ∈ (Finset.range 4).powersetCard 2, ∀ S' ∈ (Finset.range 4).powersetCard 2,
      S ∩ (∅ : Finset ℕ) ⊆ S' ∩ (∅ : Finset ℕ) → h S ≤ h S') :
    6 * (g {0,1} * h {0,1} + g {0,2} * h {0,2} + g {0,3} * h {0,3} + g {1,2} * h {1,2} +
      g {1,3} * h {1,3} + g {2,3} * h {2,3}) ≤
      (g {0,1} + g {0,2} + g {0,3} + g {1,2} + g {1,3} + g {2,3}) *
      (h {0,1} + h {0,2} + h {0,3} + h {1,2} + h {1,3} + h {2,3}) := by
  have e12 : g {1,2} = g {0,1} := le_antisymm (ga _ (by decide) _ (by decide) (by decide)) (ga _ (by decide) _ (by decide) (by decide))
  have e23 : g {2,3} = g {0,3} := le_antisymm (ga _ (by decide) _ (by decide) (by decide)) (ga _ (by decide) _ (by decide) (by decide))
  have f02 : h {0,2} = h {0,1} := le_antisymm (hb _ (by decide) _ (by decide) (by decide)) (hb _ (by decide) _ (by decide) (by decide))
  have f03 : h {0,3} = h {0,1} := le_antisymm (hb _ (by decide) _ (by decide) (by decide)) (hb _ (by decide) _ (by decide) (by decide))
  have f12 : h {1,2} = h {0,1} := le_antisymm (hb _ (by decide) _ (by decide) (by decide)) (hb _ (by decide) _ (by decide) (by decide))
  have f13 : h {1,3} = h {0,1} := le_antisymm (hb _ (by decide) _ (by decide) (by decide)) (hb _ (by decide) _ (by decide) (by decide))
  have f23 : h {2,3} = h {0,1} := le_antisymm (hb _ (by decide) _ (by decide) (by decide)) (hb _ (by decide) _ (by decide) (by decide))
  rw [e12, e23, f02, f03, f12, f13, f23]
  have c0 := ga {0,1} (by decide) {1,3} (by decide) (by decide)
  have c1 := ga {0,2} (by decide) {0,1} (by decide) (by decide)
  have c2 := ga {0,2} (by decide) {0,3} (by decide) (by decide)
  have c3 := ga {0,3} (by decide) {1,3} (by decide) (by decide)
  nlinarith

theorem na_c9_1 (g h : Finset ℕ → ℝ)
    (ga : ∀ S ∈ (Finset.range 4).powersetCard 2, ∀ S' ∈ (Finset.range 4).powersetCard 2,
      S ∩ ({1,3} : Finset ℕ) ⊆ S' ∩ ({1,3} : Finset ℕ) → g S ≤ g S')
    (hb : ∀ S ∈ (Finset.range 4).powersetCard 2, ∀ S' ∈ (Finset.range 4).powersetCard 2,
      S ∩ ({0} : Finset ℕ) ⊆ S' ∩ ({0} : Finset ℕ) → h S ≤ h S') :
    6 * (g {0,1} * h {0,1} + g {0,2} * h {0,2} + g {0,3} * h {0,3} + g {1,2} * h {1,2} +
      g {1,3} * h {1,3} + g {2,3} * h {2,3}) ≤
      (g {0,1} + g {0,2} + g {0,3} + g {1,2} + g {1,3} + g {2,3}) *
      (h {0,1} + h {0,2} + h {0,3} + h {1,2} + h {1,3} + h {2,3}) := by
  have e12 : g {1,2} = g {0,1} := le_antisymm (ga _ (by decide) _ (by decide) (by decide)) (ga _ (by decide) _ (by decide) (by decide))
  have e23 : g {2,3} = g {0,3} := le_antisymm (ga _ (by decide) _ (by decide) (by decide)) (ga _ (by decide) _ (by decide) (by decide))
  have f02 : h {0,2} = h {0,1} := le_antisymm (hb _ (by decide) _ (by decide) (by decide)) (hb _ (by decide) _ (by decide) (by decide))
  have f03 : h {0,3} = h {0,1} := le_antisymm (hb _ (by decide) _ (by decide) (by decide)) (hb _ (by decide) _ (by decide) (by decide))
  have f13 : h {1,3} = h {1,2} := le_antisymm (hb _ (by decide) _ (by decide) (by decide)) (hb _ (by decide) _ (by decide) (by decide))
  have f23 : h {2,3} = h {1,2} := le_antisymm (hb _ (by decide) _ (by decide) (by decide)) (hb _ (by decide) _ (by decide) (by decide))
  rw [e12, e23, f02, f03, f13, f23]
  have c0 := ga {0,1} (by decide) {1,3} (by decide) (by decide)
  have c1 := ga {0,2} (by decide) {0,1} (by decide) (by decide)
  have c2 := ga {0,2} (by decide) {0,3} (by decide) (by decide)
  have c3 := ga {0,3} (by decide) {1,3} (by decide) (by decide)
  have d0 := hb {1,2} (by decide) {0,1} (by decide) (by decide)
  nlinarith [mul_nonneg (sub_nonneg.2 c0) (sub_nonneg.2 d0), mul_nonneg (sub_nonneg.2 c1) (sub_nonneg.2 d0), mul_nonneg (sub_nonneg.2 c2) (sub_nonneg.2 d0), mul_nonneg (sub_nonneg.2 c3) (sub_nonneg.2 d0)]

theorem na_c9_3 (g h : Finset ℕ → ℝ)
    (ga : ∀ S ∈ (Finset.range 4).powersetCard 2, ∀ S' ∈ (Finset.range 4).powersetCard 2,
      S ∩ ({1,3} : Finset ℕ) ⊆ S' ∩ ({1,3} : Finset ℕ) → g S ≤ g S')
    (hb : ∀ S ∈ (Finset.range 4).powersetCard 2, ∀ S' ∈ (Finset.range 4).powersetCard 2,
      S ∩ ({2} : Finset ℕ) ⊆ S' ∩ ({2} : Finset ℕ) → h S ≤ h S') :
    6 * (g {0,1} * h {0,1} + g {0,2} * h {0,2} + g {0,3} * h {0,3} + g {1,2} * h {1,2} +
      g {1,3} * h {1,3} + g {2,3} * h {2,3}) ≤
      (g {0,1} + g {0,2} + g {0,3} + g {1,2} + g {1,3} + g {2,3}) *
      (h {0,1} + h {0,2} + h {0,3} + h {1,2} + h {1,3} + h {2,3}) := by
  have e12 : g {1,2} = g {0,1} := le_antisymm (ga _ (by decide) _ (by decide) (by decide)) (ga _ (by decide) _ (by decide) (by decide))
  have e23 : g {2,3} = g {0,3} := le_antisymm (ga _ (by decide) _ (by decide) (by decide)) (ga _ (by decide) _ (by decide) (by decide))
  have f03 : h {0,3} = h {0,1} := le_antisymm (hb _ (by decide) _ (by decide) (by decide)) (hb _ (by decide) _ (by decide) (by decide))
  have f12 : h {1,2} = h {0,2} := le_antisymm (hb _ (by decide) _ (by decide) (by decide)) (hb _ (by decide) _ (by decide) (by decide))
  have f13 : h {1,3} = h {0,1} := le_antisymm (hb _ (by decide) _ (by decide) (by decide)) (hb _ (by decide) _ (by decide) (by decide))
  have f23 : h {2,3} = h {0,2} := le_antisymm (hb _ (by decide) _ (by decide) (by decide)) (hb _ (by decide) _ (by decide) (by decide))
  rw [e12, e23, f03, f12, f13, f23]
  have c0 := ga {0,1} (by decide) {1,3} (by decide) (by decide)
  have c1 := ga {0,2} (by decide) {0,1} (by decide) (by decide)
  have c2 := ga {0,2} (by decide) {0,3} (by decide) (by decide)
  have c3 := ga {0,3} (by decide) {1,3} (by decide) (by decide)
  have d0 := hb {0,1} (by decide) {0,2} (by decide) (by decide)
  nlinarith [mul_nonneg (sub_nonneg.2 c0) (sub_nonneg.2 d0), mul_nonneg (sub_nonneg.2 c1) (sub_nonneg.2 d0), mul_nonneg (sub_nonneg.2 c2) (sub_nonneg.2 d0), mul_nonneg (sub_nonneg.2 c3) (sub_nonneg.2 d0)]

theorem na_c9_6 (g h : Finset ℕ → ℝ)
    (ga : ∀ S ∈ (Finset.range 4).powersetCard 2, ∀ S' ∈ (Finset.range 4).powersetCard 2,
      S ∩ ({1,3} : Finset ℕ) ⊆ S' ∩ ({1,3} : Finset ℕ) → g S ≤ g S')
    (hb : ∀ S ∈ (Finset.range 4).powersetCard 2, ∀ S' ∈ (Finset.range 4).powersetCard 2,
      S ∩ ({0,2} : Finset ℕ) ⊆ S' ∩ ({0,2} : Finset ℕ) → h S ≤ h S') :
    6 * (g {0,1} * h {0,1} + g {0,2} * h {0,2} + g {0,3} * h {0,3} + g {1,2} * h {1,2} +
      g {1,3} * h {1,3} + g {2,3} * h {2,3}) ≤
      (g {0,1} + g {0,2} + g {0,3} + g {1,2} + g {1,3} + g {2,3}) *
      (h {0,1} + h {0,2} + h {0,3} + h {1,2} + h {1,3} + h {2,3}) := by
  have e12 : g {1,2} = g {0,1} := le_antisymm (ga _ (by decide) _ (by decide) (by decide)) (ga _ (by decide) _ (by decide) (by decide))
  have e23 : g {2,3} = g {0,3} := le_antisymm (ga _ (by decide) _ (by decide) (by decide)) (ga _ (by decide) _ (by decide) (by decide))
  have f03 : h {0,3} = h {0,1} := le_antisymm (hb _ (by decide) _ (by decide) (by decide)) (hb _ (by decide) _ (by decide) (by decide))
  have f23 : h {2,3} = h {1,2} := le_antisymm (hb _ (by decide) _ (by decide) (by decide)) (hb _ (by decide) _ (by decide) (by decide))
  rw [e12, e23, f03, f23]
  have c0 := ga {0,1} (by decide) {1,3} (by decide) (by decide)
  have c1 := ga {0,2} (by decide) {0,1} (by decide) (by decide)
  have c2 := ga {0,2} (by decide) {0,3} (by decide) (by decide)
  have c3 := ga {0,3} (by decide) {1,3} (by decide) (by decide)
  have d0 := hb {0,1} (by decide) {0,2} (by decide) (by decide)
  have d1 := hb {1,2} (by decide) {0,2} (by decide) (by decide)
  have d2 := hb {1,3} (by decide) {0,1} (by decide) (by decide)
  have d3 := hb {1,3} (by decide) {1,2} (by decide) (by decide)
  nlinarith [mul_nonneg (sub_nonneg.2 c0) (sub_nonneg.2 d0), mul_nonneg (sub_nonneg.2 c0) (sub_nonneg.2 d1), mul_nonneg (sub_nonneg.2 c0) (sub_nonneg.2 d2), mul_nonneg (sub_nonneg.2 c0) (sub_nonneg.2 d3), mul_nonneg (sub_nonneg.2 c1) (sub_nonneg.2 d0), mul_nonneg (sub_nonneg.2 c1) (sub_nonneg.2 d1), mul_nonneg (sub_nonneg.2 c1) (sub_nonneg.2 d2), mul_nonneg (sub_nonneg.2 c1) (sub_nonneg.2 d3), mul_nonneg (sub_nonneg.2 c2) (sub_nonneg.2 d0), mul_nonneg (sub_nonneg.2 c2) (sub_nonneg.2 d1), mul_nonneg (sub_nonneg.2 c2) (sub_nonneg.2 d2), mul_nonneg (sub_nonneg.2 c2) (sub_nonneg.2 d3), mul_nonneg (sub_nonneg.2 c3) (sub_nonneg.2 d0), mul_nonneg (sub_nonneg.2 c3) (sub_nonneg.2 d1), mul_nonneg (sub_nonneg.2 c3) (sub_nonneg.2 d2), mul_nonneg (sub_nonneg.2 c3) (sub_nonneg.2 d3)]

theorem na_c10_0 (g h : Finset ℕ → ℝ)
    (ga : ∀ S ∈ (Finset.range 4).powersetCard 2, ∀ S' ∈ (Finset.range 4).powersetCard 2,
      S ∩ ({2,3} : Finset ℕ) ⊆ S' ∩ ({2,3} : Finset ℕ) → g S ≤ g S')
    (hb : ∀ S ∈ (Finset.range 4).powersetCard 2, ∀ S' ∈ (Finset.range 4).powersetCard 2,
      S ∩ (∅ : Finset ℕ) ⊆ S' ∩ (∅ : Finset ℕ) → h S ≤ h S') :
    6 * (g {0,1} * h {0,1} + g {0,2} * h {0,2} + g {0,3} * h {0,3} + g {1,2} * h {1,2} +
      g {1,3} * h {1,3} + g {2,3} * h {2,3}) ≤
      (g {0,1} + g {0,2} + g {0,3} + g {1,2} + g {1,3} + g {2,3}) *
      (h {0,1} + h {0,2} + h {0,3} + h {1,2} + h {1,3} + h {2,3}) := by
  have e12 : g {1,2} = g {0,2} := le_antisymm (ga _ (by decide) _ (by decide) (by decide)) (ga _ (by decide) _ (by decide) (by decide))
  have e13 : g {1,3} = g {0,3} := le_antisymm (ga _ (by decide) _ (by decide) (by decide)) (ga _ (by decide) _ (by decide) (by decide))
  have f02 : h {0,2} = h {0,1} := le_antisymm (hb _ (by decide) _ (by decide) (by decide)) (hb _ (by decide) _ (by decide) (by decide))
  have f03 : h {0,3} = h {0,1} := le_antisymm (hb _ (by decide) _ (by decide) (by decide)) (hb _ (by decide) _ (by decide) (by decide))
  have f12 : h {1,2} = h {0,1} := le_antisymm (hb _ (by decide) _ (by decide) (by decide)) (hb _ (by decide) _ (by decide) (by decide))
  have f13 : h {1,3} = h {0,1} := le_antisymm (hb _ (by decide) _ (by decide) (by decide)) (hb _ (by decide) _ (by decide) (by decide))
  have f23 : h {2,3} = h {0,1} := le_antisymm (hb _ (by decide) _ (by decide) (by decide)) (hb _ (by decide) _ (by decide) (by decide))
  rw [e12, e13, f02, f03, f12, f13, f23]
  have c0 := ga {0,1} (by decide) {0,2} (by decide) (by decide)
  have c1 := ga {0,1} (by decide) {0,3} (by decide) (by decide)
  have c2 := ga {0,2} (by decide) {2,3} (by decide) (by decide)
  have c3 := ga {0,3} (by decide) {2,3} (by decide) (by decide)
  nlinarith

theorem na_c10_1 (g h : Finset ℕ → ℝ)
    (ga : ∀ S ∈ (Finset.range 4).powersetCard 2, ∀ S' ∈ (Finset.range 4).powersetCard 2,
      S ∩ ({2,3} : Finset ℕ) ⊆ S' ∩ ({2,3} : Finset ℕ) → g S ≤ g S')
    (hb : ∀ S ∈ (Finset.range 4).powersetCard 2, ∀ S' ∈ (Finset.range 4).powersetCard 2,
      S ∩ ({0} : Finset ℕ) ⊆ S' ∩ ({0} : Finset ℕ) → h S ≤ h S') :
    6 * (g {0,1} * h {0,1} + g {0,2} * h {0,2} + g {0,3} * h {0,3} + g {1,2} * h {1,2} +
      g {1,3} * h {1,3} + g {2,3} * h {2,3}) ≤
      (g {0,1} + g {0,2} + g {0,3} + g {1,2} + g {1,3} + g {2,3}) *
      (h {0,1} + h {0,2} + h {0,3} + h {1,2} + h {1,3} + h {2,3}) := by
  have e12 : g {1,2} = g {0,2} := le_antisymm (ga _ (by decide) _ (by decide) (by decide)) (ga _ (by decide) _ (by decide) (by decide))
  have e13 : g {1,3} = g {0,3} := le_antisymm (ga _ (by decide) _ (by decide) (by decide)) (ga _ (by decide) _ (by decide) (by decide))
  have f02 : h {0,2} = h {0,1} := le_antisymm (hb _ (by decide) _ (by decide) (by decide)) (hb _ (by decide) _ (by decide) (by decide))
  have f03 : h {0,3} = h {0,1} := le_antisymm (hb _ (by decide) _ (by decide) (by decide)) (hb _ (by decide) _ (by decide) (by decide))
  have f13 : h {1,3} = h {1,2} := le_antisymm (hb _ (by decide) _ (by decide) (by decide)) (hb _ (by decide) _ (by decide) (by decide))
  have f23 : h {2,3} = h {1,2} := le_antisymm (hb _ (by decide) _ (by decide) (by decide)) (hb _ (by decide) _ (by decide) (by decide))
  rw [e12, e13, f02, f03, f13, f23]
  have c0 := ga {0,1} (by decide) {0,2} (by decide) (by decide)
  have c1 := ga {0,1} (by decide) {0,3} (by decide) (by decide)
  have c2 := ga {0,2} (by decide) {2,3} (by decide) (by decide)
  have c3 := ga {0,3} (by decide) {2,3} (by decide) (by decide)
  have d0 := hb {1,2} (by decide) {0,1} (by decide) (by decide)
  nlinarith [mul_nonneg (sub_nonneg.2 c0) (sub_nonneg.2 d0), mul_nonneg (sub_nonneg.2 c1) (sub_nonneg.2 d0), mul_nonneg (sub_nonneg.2 c2) (sub_nonneg.2 d0), mul_nonneg (sub_nonneg.2 c3) (sub_nonneg.2 d0)]

theorem na_c10_2 (g h : Finset ℕ → ℝ)
    (ga : ∀ S ∈ (Finset.range 4).powersetCard 2, ∀ S' ∈ (Finset.range 4).powersetCard 2,
      S ∩ ({2,3} : Finset ℕ) ⊆ S' ∩ ({2,3} : Finset ℕ) → g S ≤ g S')
    (hb : ∀ S ∈ (Finset.range 4).powersetCard 2, ∀ S' ∈ (Finset.range 4).powersetCard 2,
      S ∩ ({1} : Finset ℕ) ⊆ S' ∩ ({1} : Finset ℕ) → h S ≤ h S') :
    6 * (g {0,1} * h {0,1} + g {0,2} * h {0,2} + g {0,3} * h {0,3} + g {1,2} * h {1,2} +
      g {1,3} * h {1,3} + g {2,3} * h {2,3}) ≤
      (g {0,1} + g {0,2} + g {0,3} + g {1,2} + g {1,3} + g {2,3}) *
      (h {0,1} + h {0,2} + h {0,3} + h {1,2} + h {1,3} + h {2,3}) := by
  have e12 : g {1,2} = g {0,2} := le_antisymm (ga _ (by decide) _ (by decide) (by decide)) (ga _ (by decide) _ (by decide) (by decide))
  have e13 : g {1,3} = g {0,3} := le_antisymm (ga _ (by decide) _ (by decide) (by decide)) (ga _ (by decide) _ (by decide) (by decide))
  have f03 : h {0,3} = h {0,2} := le_antisymm (hb _ (by decide) _ (by decide) (by decide)) (hb _ (by decide) _ (by decide) (by decide))
  have f12 : h {1,2} = h {0,1} := le_antisymm (hb _ (by decide) _ (by decide) (by decide)) (hb _ (by decide) _ (by decide) (by decide))
  have f13 : h {1,3} = h {0,1} := le_antisymm (hb _ (by decide) _ (by decide) (by decide)) (hb _ (by decide) _ (by decide) (by decide))
  have f23 : h {2,3} = h {0,2} := le_antisymm (hb _ (by decide) _ (by decide) (by decide)) (hb _ (by decide) _ (by decide) (by decide))
  rw [e12, e13, f03, f12, f13, f23]
  have c0 := ga {0,1} (by decide) {0,2} (by decide) (by decide)
  have c1 := ga {0,1} (by decide) {0,3} (by decide) (by decide)
  have c2 := ga {0,2} (by decide) {2,3} (by decide) (by decide)
  have c3 := ga {0,3} (by decide) {2,3} (by decide) (by decide)
  have d0 := hb {0,2} (by decide) {0,1} (by decide) (by decide)
  nlinarith [mul_nonneg (sub_nonneg.2 c0) (sub_nonneg.2 d0), mul_nonneg (sub_nonneg.2 c1) (sub_nonneg.2 d0), mul_nonneg (sub_nonneg.2 c2) (sub_nonneg.2 d0), mul_nonneg (sub_nonneg.2 c3) (sub_nonneg.2 d0)]

theorem na_c10_5 (g h : Finset ℕ → ℝ)
    (ga : ∀ S ∈ (Finset.range 4).powersetCard 2, ∀ S' ∈ (Finset.range 4).powersetCard 2,
      S ∩ ({2,3} : Finset ℕ) ⊆ S' ∩ ({2,3} : Finset ℕ) → g S ≤ g S')
    (hb : ∀ S ∈ (Finset.range 4).powersetCard 2, ∀ S' ∈ (Finset.range 4).powersetCard 2,
      S ∩ ({0,1} : Finset ℕ) ⊆ S' ∩ ({0,1} : Finset ℕ) → h S ≤ h S') :
    6 * (g {0,1} * h {0,1} + g {0,2} * h {0,2} + g {0,3} * h {0,3} + g {1,2} * h {1,2} +
      g {1,3} * h {1,3} + g {2,3} * h {2,3}) ≤
      (g {0,1} + g {0,2} + g {0,3} + g {1,2} + g {1,3} + g {2,3}) *
      (h {0,1} + h {0,2} + h {0,3} + h {1,2} + h {1,3} + h {2,3}) := by
  have e12 : g {1,2} = g {0,2} := le_antisymm (ga _ (by decide) _ (by decide) (by decide)) (ga _ (by decide) _ (by decide) (by decide))
  have e13 : g {1,3} = g {0,3} := le_antisymm (ga _ (by decide) _ (by decide) (by decide)) (ga _ (by decide) _ (by decide) (by decide))
  have f03 : h {0,3} = h {0,2} := le_antisymm (hb _ (by decide) _ (by decide) (by decide)) (hb _ (by decide) _ (by decide) (by decide))
  have f13 : h {1,3} = h {1,2} := le_antisymm (hb _ (by decide) _ (by decide) (by decide)) (hb _ (by decide) _ (by decide) (by decide))
  rw [e12, e13, f03, f13]
  have c0 := ga {0,1} (by decide) {0,2} (by decide) (by decide)
  have c1 := ga {0,1} (by decide) {0,3} (by decide) (by decide)
  have c2 := ga {0,2} (by decide) {2,3} (by decide) (by decide)
  have c3 := ga {0,3} (by decide) {2,3} (by decide) (by decide)
  have d0 := hb {0,2} (by decide) {0,1} (by decide) (by decide)
  have d1 := hb {1,2} (by decide) {0,1} (by decide) (by decide)
  have d2 := hb {2,3} (by decide) {0,2} (by decide) (by decide)
  have d3 := hb {2,3} (by decide) {1,2} (by decide) (by decide)
  nlinarith [mul_nonneg (sub_nonneg.2 c0) (sub_nonneg.2 d0), mul_nonneg (sub_nonneg.2 c0) (sub_nonneg.2 d1), mul_nonneg (sub_nonneg.2 c0) (sub_nonneg.2 d2), mul_nonneg (sub_nonneg.2 c0) (sub_nonneg.2 d3), mul_nonneg (sub_nonneg.2 c1) (sub_nonneg.2 d0), mul_nonneg (sub_nonneg.2 c1) (sub_nonneg.2 d1), mul_nonneg (sub_nonneg.2 c1) (sub_nonneg.2 d2), mul_nonneg (sub_nonneg.2 c1) (sub_nonneg.2 d3), mul_nonneg (sub_nonneg.2 c2) (sub_nonneg.2 d0), mul_nonneg (sub_nonneg.2 c2) (sub_nonneg.2 d1), mul_nonneg (sub_nonneg.2 c2) (sub_nonneg.2 d2), mul_nonneg (sub_nonneg.2 c2) (sub_nonneg.2 d3), mul_nonneg (sub_nonneg.2 c3) (sub_nonneg.2 d0), mul_nonneg (sub_nonneg.2 c3) (sub_nonneg.2 d1), mul_nonneg (sub_nonneg.2 c3) (sub_nonneg.2 d2), mul_nonneg (sub_nonneg.2 c3) (sub_nonneg.2 d3)]

theorem na_c11_0 (g h : Finset ℕ → ℝ)
    (ga : ∀ S ∈ (Finset.range 4).powersetCard 2, ∀ S' ∈ (Finset.range 4).powersetCard 2,
      S ∩ ({0,1,2} : Finset ℕ) ⊆ S' ∩ ({0,1,2} : Finset ℕ) → g S ≤ g S')
    (hb : ∀ S ∈ (Finset.range 4).powersetCard 2, ∀ S' ∈ (Finset.range 4).powersetCard 2,
      S ∩ (∅ : Finset ℕ) ⊆ S' ∩ (∅ : Finset ℕ) → h S ≤ h S') :
    6 * (g {0,1} * h {0,1} + g {0,2} * h {0,2} + g {0,3} * h {0,3} + g {1,2} * h {1,2} +
      g {1,3} * h {1,3} + g {2,3} * h {2,3}) ≤
      (g {0,1} + g {0,2} + g {0,3} + g {1,2} + g {1,3} + g {2,3}) *
      (h {0,1} + h {0,2} + h {0,3} + h {1,2} + h {1,3} + h {2,3}) := by
  have f02 : h {0,2} = h {0,1} := le_antisymm (hb _ (by decide) _ (by decide) (by decide)) (hb _ (by decide) _ (by decide) (by decide))
  have f03 : h {0,3} = h {0,1} := le_antisymm (hb _ (by decide) _ (by decide) (by decide)) (hb _ (by decide) _ (by decide) (by decide))
  have f12 : h {1,2} = h {0,1} := le_antisymm (hb _ (by decide) _ (by decide) (by decide)) (hb _ (by decide) _ (by decide) (by decide))
  have f13 : h {1,3} = h {0,1} := le_antisymm (hb _ (by decide) _ (by decide) (by decide)) (hb _ (by decide) _ (by decide) (by decide))
  have f23 : h {2,3} = h {0,1} := le_antisymm (hb _ (by decide) _ (by decide) (by decide)) (hb _ (by decide) _ (by decide) (by decide))
  rw [f02, f03, f12, f13, f23]
  have c0 := ga {0,3} (by decide) {0,1} (by decide) (by decide)
  have c1 := ga {0,3} (by decide) {0,2} (by decide) (by decide)
  have c2 := ga {1,3} (by decide) {0,1} (by decide) (by decide)
  have c3 := ga {1,3} (by decide) {1,2} (by decide) (by decide)
  have c4 := ga {2,3} (by decide) {0,2} (by decide) (by decide)
  have c5 := ga {2,3} (by decide) {1,2} (by decide) (by decide)
  nlinarith

theorem na_c11_4 (g h : Finset ℕ → ℝ)
    (ga : ∀ S ∈ (Finset.range 4).powersetCard 2, ∀ S' ∈ (Finset.range 4).powersetCard 2,
      S ∩ ({0,1,2} : Finset ℕ) ⊆ S' ∩ ({0,1,2} : Finset ℕ) → g S ≤ g S')
    (hb : ∀ S ∈ (Finset.range 4).powersetCard 2, ∀ S' ∈ (Finset.range 4).powersetCard 2,
      S ∩ ({3} : Finset ℕ) ⊆ S' ∩ ({3} : Finset ℕ) → h S ≤ h S') :
    6 * (g {0,1} * h {0,1} + g {0,2} * h {0,2} + g {0,3} * h {0,3} + g {1,2} * h {1,2} +
      g {1,3} * h {1,3} + g {2,3} * h {2,3}) ≤
      (g {0,1} + g {0,2} + g {0,3} + g {1,2} + g {1,3} + g {2,3}) *
      (h {0,1} + h {0,2} + h {0,3} + h {1,2} + h {1,3} + h {2,3}) := by
  have f02 : h {0,2} = h {0,1} := le_antisymm (hb _ (by decide) _ (by decide) (by decide)) (hb _ (by decide) _ (by decide) (by decide))
  have f12 : h {1,2} = h {0,1} := le_antisymm (hb _ (by decide) _ (by decide) (by decide)) (hb _ (by decide) _ (by decide) (by decide))
  have f13 : h {1,3} = h {0,3} := le_antisymm (hb _ (by decide) _ (by decide) (by decide)) (hb _ (by decide) _ (by decide) (by decide))
  have f23 : h {2,3} = h {0,3} := le_antisymm (hb _ (by decide) _ (by decide) (by decide)) (hb _ (by decide) _ (by decide) (by decide))
  rw [f02, f12, f13, f23]
  have c0 := ga {0,3} (by decide) {0,1} (by decide) (by decide)
  have c1 := ga {0,3} (by decide) {0,2} (by decide) (by decide)
  have c2 := ga {1,3} (by decide) {0,1} (by decide) (by decide)
  have c3 := ga {1,3} (by decide) {1,2} (by decide) (by decide)
  have c4 := ga {2,3} (by decide) {0,2} (by decide) (by decide)
  have c5 := ga {2,3} (by decide) {1,2} (by decide) (by decide)
  have d0 := hb {0,1} (by decide) {0,3} (by decide) (by decide)
  nlinarith [mul_nonneg (sub_nonneg.2 c0) (sub_nonneg.2 d0), mul_nonneg (sub_nonneg.2 c1) (sub_nonneg.2 d0), mul_nonneg (sub_nonneg.2 c2) (sub_nonneg.2 d0), mul_nonneg (sub_nonneg.2 c3) (sub_nonneg.2 d0), mul_nonneg (sub_nonneg.2 c4) (sub_nonneg.2 d0), mul_nonneg (sub_nonneg.2 c5) (sub_nonneg.2 d0)]

theorem na_c12_0 (g h : Finset ℕ → ℝ)
    (ga : ∀ S ∈ (Finset.range 4).powersetCard 2, ∀ S' ∈ (Finset.range 4).powersetCard 2,
      S ∩ ({0,1,3} : Finset ℕ) ⊆ S' ∩ ({0,1,3} : Finset ℕ) → g S ≤ g S')
    (hb : ∀ S ∈ (Finset.range 4).powersetCard 2, ∀ S' ∈ (Finset.range 4).powersetCard 2,
      S ∩ (∅ : Finset ℕ) ⊆ S' ∩ (∅ : Finset ℕ) → h S ≤ h S') :
    6 * (g {0,1} * h {0,1} + g {0,2} * h {0,2} + g {0,3} * h {0,3} + g {1,2} * h {1,2} +
      g {1,3} * h {1,3} + g {2,3} * h {2,3}) ≤
      (g {0,1} + g {0,2} + g {0,3} + g {1,2} + g {1,3} + g {2,3}) *
      (h {0,1} + h {0,2} + h {0,3} + h {1,2} + h {1,3} + h {2,3}) := by
  have f02 : h {0,2} = h {0,1} := le_antisymm (hb _ (by decide) _ (by decide) (by decide)) (hb _ (by decide) _ (by decide) (by decide))
  have f03 : h {0,3} = h {0,1} := le_antisymm (hb _ (by decide) _ (by decide) (by decide)) (hb _ (by decide) _ (by decide) (by decide))
  have f12 : h {1,2} = h {0,1} := le_antisymm (hb _ (by decide) _ (by decide) (by decide)) (hb _ (by decide) _ (by decide) (by decide))
  have f13 : h {1,3} = h {0,1} := le_antisymm (hb _ (by decide) _ (by decide) (by decide)) (hb _ (by decide) _ (by decide) (by decide))
  have f23 : h {2,3} = h {0,1} := le_antisymm (hb _ (by decide) _ (by decide) (by decide)) (hb _ (by decide) _ (by decide) (by decide))
  rw [f02, f03, f12, f13, f23]
  have c0 := ga {0,2} (by decide) {0,1} (by decide) (by decide)
  have c1 := ga {0,2} (by decide) {0,3} (by decide) (by decide)
  have c2 := ga {1,2} (by decide) {0,1} (by decide) (by decide)
  have c3 := ga {1,2} (by decide) {1,3} (by decide) (by decide)
  have c4 := ga {2,3} (by decide) {0,3} (by decide) (by decide)
  have c5 := ga {2,3} (by decide) {1,3} (by decide) (by decide)
  nlinarith

theorem na_c12_3 (g h : Finset ℕ → ℝ)
    (ga : ∀ S ∈ (Finset.range 4).powersetCard 2, ∀ S' ∈ (Finset.range 4).powersetCard 2,
      S ∩ ({0,1,3} : Finset ℕ) ⊆ S' ∩ ({0,1,3} : Finset ℕ) → g S ≤ g S')
    (hb : ∀ S ∈ (Finset.range 4).powersetCard 2, ∀ S' ∈ (Finset.range 4).powersetCard 2,
      S ∩ ({2} : Finset ℕ) ⊆ S' ∩ ({2} : Finset ℕ) → h S ≤ h S') :
    6 * (g {0,1} * h {0,1} + g {0,2} * h {0,2} + g {0,3} * h {0,3} + g {1,2} * h {1,2} +
      g {1,3} * h {1,3} + g {2,3} * h {2,3}) ≤
      (g {0,1} + g {0,2} + g {0,3} + g {1,2} + g {1,3} + g {2,3}) *
      (h {0,1} + h {0,2} + h {0,3} + h {1,2} + h {1,3} + h {2,3}) := by
  have f03 : h {0,3} = h {0,1} := le_antisymm (hb _ (by decide) _ (by decide) (by decide)) (hb _ (by decide) _ (by decide) (by decide))
  have f12 : h {1,2} = h {0,2} := le_antisymm (hb _ (by decide) _ (by decide) (by decide)) (hb _ (by decide) _ (by decide) (by decide))
  have f13 : h {1,3} = h {0,1} := le_antisymm (hb _ (by decide) _ (by decide) (by decide)) (hb _ (by decide) _ (by decide) (by decide))
  have f23 : h {2,3} = h {0,2} := le_antisymm (hb _ (by decide) _ (by decide) (by decide)) (hb _ (by decide) _ (by decide) (by decide))
  rw [f03, f12, f13, f23]
  have c0 := ga {0,2} (by decide) {0,1} (by decide) (by decide)
  have c1 := ga {0,2} (by decide) {0,3} (by decide) (by decide)
  have c2 := ga {1,2} (by decide) {0,1} (by decide) (by decide)
  have c3 := ga {1,2} (by decide) {1,3} (by decide) (by decide)
  have c4 := ga {2,3} (by decide) {0,3} (by decide) (by decide)
  have c5 := ga {2,3} (by decide) {1,3} (by decide) (by decide)
  have d0 := hb {0,1} (by decide) {0,2} (by decide) (by decide)
  nlinarith [mul_nonneg (sub_nonneg.2 c0) (sub_nonneg.2 d0), mul_nonneg (sub_nonneg.2 c1) (sub_nonneg.2 d0), mul_nonneg (sub_nonneg.2 c2) (sub_nonneg.2 d0), mul_nonneg (sub_nonneg.2 c3) (sub_nonneg.2 d0), mul_nonneg (sub_nonneg.2 c4) (sub_nonneg.2 d0), mul_nonneg (sub_nonneg.2 c5) (sub_nonneg.2 d0)]

theorem na_c13_0 (g h : Finset ℕ → ℝ)
    (ga : ∀ S ∈ (Finset.range 4).powersetCard 2, ∀ S' ∈ (Finset.range 4).powersetCard 2,
      S ∩ ({0,2,3} : Finset ℕ) ⊆ S' ∩ ({0,2,3} : Finset ℕ) → g S ≤ g S')
    (hb : ∀ S ∈ (Finset.range 4).powersetCard 2, ∀ S' ∈ (Finset.range 4).powersetCard 2,
      S ∩ (∅ : Finset ℕ) ⊆ S' ∩ (∅ : Finset ℕ) → h S ≤ h S') :
    6 * (g {0,1} * h {0,1} + g {0,2} * h {0,2} + g {0,3} * h {0,3} + g {1,2} * h {1,2} +
      g {1,3} * h {1,3} + g {2,3} * h {2,3}) ≤
      (g {0,1} + g {0,2} + g {0,3} + g {1,2} + g {1,3} + g {2,3}) *
      (h {0,1} + h {0,2} + h {0,3} + h {1,2} + h {1,3} + h {2,3}) := by
  have f02 : h {0,2} = h {0,1} := le_antisymm (hb _ (by decide) _ (by decide) (by decide)) (hb _ (by decide) _ (by decide) (by decide))
  have f03 : h {0,3} = h {0,1} := le_antisymm (hb _ (by decide) _ (by decide) (by decide)) (hb _ (by decide) _ (by decide) (by decide))
  have f12 : h {1,2} = h {0,1} := le_antisymm (hb _ (by decide) _ (by decide) (by decide)) (hb _ (by decide) _ (by decide) (by decide))
  have f13 : h {1,3} = h {0,1} := le_antisymm (hb _ (by decide) _ (by decide) (by decide)) (hb _ (by decide) _ (by decide) (by decide))
  have f23 : h {2,3} = h {0,1} := le_antisymm (hb _ (by decide) _ (by decide) (by decide)) (hb _ (by decide) _ (by decide) (by decide))
  rw [f02, f03, f12, f13, f23]
  have c0 := ga {0,1} (by decide) {0,2} (by decide) (by decide)
  have c1 := ga {0,1} (by decide) {0,3} (by decide) (by decide)
  have c2 := ga {1,2} (by decide) {0,2} (by decide) (by decide)
  have c3 := ga {1,2} (by decide) {2,3} (by decide) (by decide)
  have c4 := ga {1,3} (by decide) {0,3} (by decide) (by decide)
  have c5 := ga {1,3} (by decide) {2,3} (by decide) (by decide)
  nlinarith

theorem na_c13_2 (g h : Finset ℕ → ℝ)
    (ga : ∀ S ∈ (Finset.range 4).powersetCard 2, ∀ S' ∈ (Finset.range 4).powersetCard 2,
      S ∩ ({0,2,3} : Finset ℕ) ⊆ S' ∩ ({0,2,3} : Finset ℕ) → g S ≤ g S')
    (hb : ∀ S ∈ (Finset.range 4).powersetCard 2, ∀ S' ∈ (Finset.range 4).powersetCard 2,
      S ∩ ({1} : Finset ℕ) ⊆ S' ∩ ({1} : Finset ℕ) → h S ≤ h S') :
    6 * (g {0,1} * h {0,1} + g {0,2} * h {0,2} + g {0,3} * h {0,3} + g {1,2} * h {1,2} +
      g {1,3} * h {1,3} + g {2,3} * h {2,3}) ≤
      (g {0,1} + g {0,2} + g {0,3} + g {1,2} + g {1,3} + g {2,3}) *
      (h {0,1} + h {0,2} + h {0,3} + h {1,2} + h {1,3} + h {2,3}) := by
  have f03 : h {0,3} = h {0,2} := le_antisymm (hb _ (by decide) _ (by decide) (by decide)) (hb _ (by decide) _ (by decide) (by decide))
  have f12 : h {1,2} = h {0,1} := le_antisymm (hb _ (by decide) _ (by decide) (by decide)) (hb _ (by decide) _ (by decide) (by decide))
  have f13 : h {1,3} = h {0,1} := le_antisymm (hb _ (by decide) _ (by decide) (by decide)) (hb _ (by decide) _ (by decide) (by decide))
  have f23 : h {2,3} = h {0,2} := le_antisymm (hb _ (by decide) _ (by decide) (by decide)) (hb _ (by decide) _ (by decide) (by decide))
  rw [f03, f12, f13, f23]
  have c0 := ga {0,1} (by decide) {0,2} (by decide) (by decide)
  have c1 := ga {0,1} (by decide) {0,3} (by decide) (by decide)
  have c2 := ga {1,2} (by decide) {0,2} (by decide) (by decide)
  have c3 := ga {1,2} (by decide) {2,3} (by decide) (by decide)
  have c4 := ga {1,3} (by decide) {0,3} (by decide) (by decide)
  have c5 := ga {1,3} (by decide) {2,3} (by decide) (by decide)
  have d0 := hb {0,2} (by decide) {0,1} (by decide) (by decide)
  nlinarith [mul_nonneg (sub_nonneg.2 c0) (sub_nonneg.2 d0), mul_nonneg (sub_nonneg.2 c1) (sub_nonneg.2 d0), mul_nonneg (sub_nonneg.2 c2) (sub_nonneg.2 d0), mul_nonneg (sub_nonneg.2 c3) (sub_nonneg.2 d0), mul_nonneg (sub_nonneg.2 c4) (sub_nonneg.2 d0), mul_nonneg (sub_nonneg.2 c5) (sub_nonneg.2 d0)]

theorem na_c14_0 (g h : Finset ℕ → ℝ)
    (ga : ∀ S ∈ (Finset.range 4).powersetCard 2, ∀ S' ∈ (Finset.range 4).powersetCard 2,
      S ∩ ({1,2,3} : Finset ℕ) ⊆ S' ∩ ({1,2,3} : Finset ℕ) → g S ≤ g S')
    (hb : ∀ S ∈ (Finset.range 4).powersetCard 2, ∀ S' ∈ (Finset.range 4).powersetCard 2,
      S ∩ (∅ : Finset ℕ) ⊆ S' ∩ (∅ : Finset ℕ) → h S ≤ h S') :
    6 * (g {0,1} * h {0,1} + g {0,2} * h {0,2} + g {0,3} * h {0,3} + g {1,2} * h {1,2} +
      g {1,3} * h {1,3} + g {2,3} * h {2,3}) ≤
      (g {0,1} + g {0,2} + g {0,3} + g {1,2} + g {1,3} + g {2,3}) *
      (h {0,1} + h {0,2} + h {0,3} + h {1,2} + h {1,3} + h {2,3}) := by
  have f02 : h {0,2} = h {0,1} := le_antisymm (hb _ (by decide) _ (by decide) (by decide)) (hb _ (by decide) _ (by decide) (by decide))
  have f03 : h {0,3} = h {0,1} := le_antisymm (hb _ (by decide) _ (by decide) (by decide)) (hb _ (by decide) _ (by decide) (by decide))
  have f12 : h {1,2} = h {0,1} := le_antisymm (hb _ (by decide) _ (by decide) (by decide)) (hb _ (by decide) _ (by decide) (by decide))
  have f13 : h {1,3} = h {0,1} := le_antisymm (hb _ (by decide) _ (by decide) (by decide)) (hb _ (by decide) _ (by decide) (by decide))
  have f23 : h {2,3} = h {0,1} := le_antisymm (hb _ (by decide) _ (by decide) (by decide)) (hb _ (by decide) _ (by decide) (by decide))
  rw [f02, f03, f12, f13, f23]
  have c0 := ga {0,1} (by decide) {1,2} (by decide) (by decide)
  have c1 := ga {0,1} (by decide) {1,3} (by decide) (by decide)
  have c2 := ga {0,2} (by decide) {1,2} (by decide) (by decide)
  have c3 := ga {0,2} (by decide) {2,3} (by decide) (by decide)
  have c4 := ga {0,3} (by decide) {1,3} (by decide) (by decide)
  have c5 := ga {0,3} (by decide) {2,3} (by decide) (by decide)
  nlinarith

theorem na_c14_1 (g h : Finset ℕ → ℝ)
    (ga : ∀ S ∈ (Finset.range 4).powersetCard 2, ∀ S' ∈ (Finset.range 4).powersetCard 2,
      S ∩ ({1,2,3} : Finset ℕ) ⊆ S' ∩ ({1,2,3} : Finset ℕ) → g S ≤ g S')
    (hb : ∀ S ∈ (Finset.range 4).powersetCard 2, ∀ S' ∈ (Finset.range 4).powersetCard 2,
      S ∩ ({0} : Finset ℕ) ⊆ S' ∩ ({0} : Finset ℕ) → h S ≤ h S') :
    6 * (g {0,1} * h {0,1} + g {0,2} * h {0,2} + g {0,3} * h {0,3} + g {1,2} * h {1,2} +
      g {1,3} * h {1,3} + g {2,3} * h {2,3}) ≤
      (g {0,1} + g {0,2} + g {0,3} + g {1,2} + g {1,3} + g {2,3}) *
      (h {0,1} + h {0,2} + h {0,3} + h {1,2} + h {1,3} + h {2,3}) := by
  have f02 : h {0,2} = h {0,1} := le_antisymm (hb _ (by decide) _ (by decide) (by decide)) (hb _ (by decide) _ (by decide) (by decide))
  have f03 : h {0,3} = h {0,1} := le_antisymm (hb _ (by decide) _ (by decide) (by decide)) (hb _ (by decide) _ (by decide) (by decide))
  have f13 : h {1,3} = h {1,2} := le_antisymm (hb _ (by decide) _ (by decide) (by decide)) (hb _ (by decide) _ (by decide) (by decide))
  have f23 : h {2,3} = h {1,2} := le_antisymm (hb _ (by decide) _ (by decide) (by decide)) (hb _ (by decide) _ (by decide) (by decide))
  rw [f02, f03, f13, f23]
  have c0 := ga {0,1} (by decide) {1,2} (by decide) (by decide)
  have c1 := ga {0,1} (by decide) {1,3} (by decide) (by decide)
  have c2 := ga {0,2} (by decide) {1,2} (by decide) (by decide)
  have c3 := ga {0,2} (by decide) {2,3} (by decide) (by decide)
  have c4 := ga {0,3} (by decide) {1,3} (by decide) (by decide)
  have c5 := ga {0,3} (by decide) {2,3} (by decide) (by decide)
  have d0 := hb {1,2} (by decide) {0,1} (by decide) (by decide)
  nlinarith [mul_nonneg (sub_nonneg.2 c0) (sub_nonneg.2 d0), mul_nonneg (sub_nonneg.2 c1) (sub_nonneg.2 d0), mul_nonneg (sub_nonneg.2 c2) (sub_nonneg.2 d0), mul_nonneg (sub_nonneg.2 c3) (sub_nonneg.2 d0), mul_nonneg (sub_nonneg.2 c4) (sub_nonneg.2 d0), mul_nonneg (sub_nonneg.2 c5) (sub_nonneg.2 d0)]

theorem na_c15_0 (g h : Finset ℕ → ℝ)
    (ga : ∀ S ∈ (Finset.range 4).powersetCard 2, ∀ S' ∈ (Finset.range 4).powersetCard 2,
      S ∩ ({0,1,2,3} : Finset ℕ) ⊆ S' ∩ ({0,1,2,3} : Finset ℕ) → g S ≤ g S')
    (hb : ∀ S ∈ (Finset.range 4).powersetCard 2, ∀ S' ∈ (Finset.range 4).powersetCard 2,
      S ∩ (∅ : Finset ℕ) ⊆ S' ∩ (∅ : Finset ℕ) → h S ≤ h S') :
    6 * (g {0,1} * h {0,1} + g {0,2} * h {0,2} + g {0,3} * h {0,3} + g {1,2} * h {1,2} +
      g {1,3} * h {1,3} + g {2,3} * h {2,3}) ≤
      (g {0,1} + g {0,2} + g {0,3} + g {1,2} + g {1,3} + g {2,3}) *
      (h {0,1} + h {0,2} + h {0,3} + h {1,2} + h {1,3} + h {2,3}) := by
  have f02 : h {0,2} = h {0,1} := le_antisymm (hb _ (by decide) _ (by decide) (by decide)) (hb _ (by decide) _ (by decide) (by decide))
  have f03 : h {0,3} = h {0,1} := le_antisymm (hb _ (by decide) _ (by decide) (by decide)) (hb _ (by decide) _ (by decide) (by decide))
  have f12 : h {1,2} = h {0,1} := le_antisymm (hb _ (by decide) _ (by decide) (by decide)) (hb _ (by decide) _ (by decide) (by decide))
  have f13 : h {1,3} = h {0,1} := le_antisymm (hb _ (by decide) _ (by decide) (by decide)) (hb _ (by decide) _ (by decide) (by decide))
  have f23 : h {2,3} = h {0,1} := le_antisymm (hb _ (by decide) _ (by decide) (by decide)) (hb _ (by decide) _ (by decide) (by decide))
  rw [f02, f03, f12, f13, f23]
  nlinarith

set_option maxHeartbeats 1000000 in
theorem negAssoc_range4_two : NegAssocSample (Finset.range 4) 2 := by
  intro A B hAB g h hg hh hgm hhm
  have ga : ∀ S ∈ (Finset.range 4).powersetCard 2, ∀ S' ∈ (Finset.range 4).powersetCard 2,
      S ∩ (A ∩ Finset.range 4) ⊆ S' ∩ (A ∩ Finset.range 4) → g S ≤ g S' := fun S hS S' hS' hs => by
    have h1 := (Finset.mem_powersetCard.1 hS).1
    rw [hg S, hg S']
    apply hgm
    intro y hy
    rw [Finset.mem_inter] at hy
    have h3 := hs (Finset.mem_inter.2 ⟨hy.1, Finset.mem_inter.2 ⟨hy.2, h1 hy.1⟩⟩)
    exact Finset.mem_inter.2 ⟨(Finset.mem_inter.1 h3).1, (Finset.mem_inter.1 (Finset.mem_inter.1 h3).2).1⟩
  have hb : ∀ S ∈ (Finset.range 4).powersetCard 2, ∀ S' ∈ (Finset.range 4).powersetCard 2,
      S ∩ (B ∩ Finset.range 4) ⊆ S' ∩ (B ∩ Finset.range 4) → h S ≤ h S' := fun S hS S' hS' hs => by
    have h1 := (Finset.mem_powersetCard.1 hS).1
    rw [hh S, hh S']
    apply hhm
    intro y hy
    rw [Finset.mem_inter] at hy
    have h3 := hs (Finset.mem_inter.2 ⟨hy.1, Finset.mem_inter.2 ⟨hy.2, h1 hy.1⟩⟩)
    exact Finset.mem_inter.2 ⟨(Finset.mem_inter.1 h3).1, (Finset.mem_inter.1 (Finset.mem_inter.1 h3).2).1⟩
  have hd : Disjoint (A ∩ Finset.range 4) (B ∩ Finset.range 4) :=
    Finset.disjoint_of_subset_left Finset.inter_subset_left
      (Finset.disjoint_of_subset_right Finset.inter_subset_left hAB)
  have hA : A ∩ Finset.range 4 ∈ (Finset.range 4).powerset := by
    simp [Finset.mem_powerset]
  have hB : B ∩ Finset.range 4 ∈ (Finset.range 4).powerset := by
    simp [Finset.mem_powerset]
  generalize A ∩ Finset.range 4 = A' at *
  generalize B ∩ Finset.range 4 = B' at *
  have key : 6 * (g {0,1} * h {0,1} + g {0,2} * h {0,2} + g {0,3} * h {0,3} + g {1,2} * h {1,2} +
      g {1,3} * h {1,3} + g {2,3} * h {2,3}) ≤
      (g {0,1} + g {0,2} + g {0,3} + g {1,2} + g {1,3} + g {2,3}) *
      (h {0,1} + h {0,2} + h {0,3} + h {1,2} + h {1,3} + h {2,3}) := by
    clear hg hh hgm hhm hAB
    rw [pow4] at hA hB
    simp only [Finset.mem_insert, Finset.mem_singleton] at hA hB
    rcases hA with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    rcases hB with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact na_c0_0 g h ga hb
    · exact na_c0_1 g h ga hb
    · exact na_c0_2 g h ga hb
    · exact na_c0_3 g h ga hb
    · exact na_c0_4 g h ga hb
    · exact na_c0_5 g h ga hb
    · exact na_c0_6 g h ga hb
    · exact na_c0_7 g h ga hb
    · exact na_c0_8 g h ga hb
    · exact na_c0_9 g h ga hb
    · exact na_c0_10 g h ga hb
    · exact na_c0_11 g h ga hb
    · exact na_c0_12 g h ga hb
    · exact na_c0_13 g h ga hb
    · exact na_c0_14 g h ga hb
    · exact na_c0_15 g h ga hb
    · exact na_c1_0 g h ga hb
    · exfalso; revert hd; decide
    · exact na_c1_2 g h ga hb
    · exact na_c1_3 g h ga hb
    · exact na_c1_4 g h ga hb
    · exfalso; revert hd; decide
    · exfalso; revert hd; decide
    · exfalso; revert hd; decide
    · exact na_c1_8 g h ga hb
    · exact na_c1_9 g h ga hb
    · exact na_c1_10 g h ga hb
    · exfalso; revert hd; decide
    · exfalso; revert hd; decide
    · exfalso; revert hd; decide
    · exact na_c1_14 g h ga hb
    · exfalso; revert hd; decide
    · exact na_c2_0 g h ga hb
    · exact na_c2_1 g h ga hb
    · exfalso; revert hd; decide
    · exact na_c2_3 g h ga hb
    · exact na_c2_4 g h ga hb
    · exfalso; revert hd; decide
    · exact na_c2_6 g h ga hb
    · exact na_c2_7 g h ga hb
    · exfalso; revert hd; decide
    · exfalso; revert hd; decide
    · exact na_c2_10 g h ga hb
    · exfalso; revert hd; decide
    · exfalso; revert hd; decide
    · exact na_c2_13 g h ga hb
    · exfalso; revert hd; decide
    · exfalso; revert hd; decide
    · exact na_c3_0 g h ga hb
    · exact na_c3_1 g h ga hb
    · exact na_c3_2 g h ga hb
    · exfalso; revert hd; decide
    · exact na_c3_4 g h ga hb
    · exact na_c3_5 g h ga hb
    · exfalso; revert hd; decide
    · exact na_c3_7 g h ga hb
    · exfalso; revert hd; decide
    · exact na_c3_9 g h ga hb
    · exfalso; revert hd; decide
    · exfalso; revert hd; decide
    · exact na_c3_12 g h ga hb
    · exfalso; revert hd; decide
    · exfalso; revert hd; decide
    · exfalso; revert hd; decide
    · exact na_c4_0 g h ga hb
    · exact na_c4_1 g h ga hb
    · exact na_c4_2 g h ga hb
    · exact na_c4_3 g h ga hb
    · exfalso; revert hd; decide
    · exact na_c4_5 g h ga hb
    · exact na_c4_6 g h ga hb
    · exfalso; revert hd; decide
    · exact na_c4_8 g h ga hb
    · exfalso; revert hd; decide
    · exfalso; revert hd; decide
    · exact na_c4_11 g h ga hb
    · exfalso; revert hd; decide
    · exfalso; revert hd; decide
    · exfalso; revert hd; decide
    · exfalso; revert hd; decide
    · exact na_c5_0 g h ga hb
    · exfalso; revert hd; decide
    · exfalso; revert hd; decide
    · exact na_c5_3 g h ga hb
    · exact na_c5_4 g h ga hb
    · exfalso; revert hd; decide
    · exfalso; revert hd; decide
    · exfalso; revert hd; decide
    · exfalso; revert hd; decide
    · exfalso; revert hd; decide
    · exact na_c5_10 g h ga hb
    · exfalso; revert hd; decide
    · exfalso; revert hd; decide
    · exfalso; revert hd; decide
    · exfalso; revert hd; decide
    · exfalso; revert hd; decide
    · exact na_c6_0 g h ga hb
    · exfalso; revert hd; decide
    · exact na_c6_2 g h ga hb
    · exfalso; revert hd; decide
    · exact na_c6_4 g h ga hb
    · exfalso; revert hd; decide
    · exfalso; revert hd; decide
    · exfalso; revert hd; decide
    · exfalso; revert hd; decide
    · exact na_c6_9 g h ga hb
    · exfalso; revert hd; decide
    · exfalso; revert hd; decide
    · exfalso; revert hd; decide
    · exfalso; revert hd; decide
    · exfalso; revert hd; decide
    · exfalso; revert hd; decide
    · exact na_c7_0 g h ga hb
    · exfalso; revert hd; decide
    · exact na_c7_2 g h ga hb
    · exact na_c7_3 g h ga hb
    · exfalso; revert hd; decide
    · exfalso; revert hd; decide
    · exfalso; revert hd; decide
    · exfalso; revert hd; decide
    · exact na_c7_8 g h ga hb
    · exfalso; revert hd; decide
    · exfalso; revert hd; decide
    · exfalso; revert hd; decide
    · exfalso; revert hd; decide
    · exfalso; revert hd; decide
    · exfalso; revert hd; decide
    · exfalso; revert hd; decide
    · exact na_c8_0 g h ga hb
    · exact na_c8_1 g h ga hb
    · exfalso; revert hd; decide
    · exfalso; revert hd; decide
    · exact na_c8_4 g h ga hb
    · exfalso; revert hd; decide
    · exfalso; revert hd; decide
    · exact na_c8_7 g h ga hb
    · exfalso; revert hd; decide
    · exfalso; revert hd; decide
    · exfalso; revert hd; decide
    · exfalso; revert hd; decide
    · exfalso; revert hd; decide
    · exfalso; revert hd; decide
    · exfalso; revert hd; decide
    · exfalso; revert hd; decide
    · exact na_c9_0 g h ga hb
    · exact na_c9_1 g h ga hb
    · exfalso; revert hd; decide
    · exact na_c9_3 g h ga hb
    · exfalso; revert hd; decide
    · exfalso; revert hd; decide
    · exact na_c9_6 g h ga hb
    · exfalso; revert hd; decide
    · exfalso; revert hd; decide
    · exfalso; revert hd; decide
    · exfalso; revert hd; decide
    · exfalso; revert hd; decide
    · exfalso; revert hd; decide
    · exfalso; revert hd; decide
    · exfalso; revert hd; decide
    · exfalso; revert hd; decide
    · exact na_c10_0 g h ga hb
    · exact na_c10_1 g h ga hb
    · exact na_c10_2 g h ga hb
    · exfalso; revert hd; decide
    · exfalso; revert hd; decide
    · exact na_c10_5 g h ga hb
    · exfalso; revert hd; decide
    · exfalso; revert hd; decide
    · exfalso; revert hd; decide
    · exfalso; revert hd; decide
    · exfalso; revert hd; decide
    · exfalso; revert hd; decide
    · exfalso; revert hd; decide
    · exfalso; revert hd; decide
    · exfalso; revert hd; decide
    · exfalso; revert hd; decide
    · exact na_c11_0 g h ga hb
    · exfalso; revert hd; decide
    · exfalso; revert hd; decide
    · exfalso; revert hd; decide
    · exact na_c11_4 g h ga hb
    · exfalso; revert hd; decide
    · exfalso; revert hd; decide
    · exfalso; revert hd; decide
    · exfalso; revert hd; decide
    · exfalso; revert hd; decide
    · exfalso; revert hd; decide
    · exfalso; revert hd; decide
    · exfalso; revert hd; decide
    · exfalso; revert hd; decide
    · exfalso; revert hd; decide
    · exfalso; revert hd; decide
    · exact na_c12_0 g h ga hb
    · exfalso; revert hd; decide
    · exfalso; revert hd; decide
    · exact na_c12_3 g h ga hb
    · exfalso; revert hd; decide
    · exfalso; revert hd; decide
    · exfalso; revert hd; decide
    · exfalso; revert hd; decide
    · exfalso; revert hd; decide
    · exfalso; revert hd; decide
    · exfalso; revert hd; decide
    · exfalso; revert hd; decide
    · exfalso; revert hd; decide
    · exfalso; revert hd; decide
    · exfalso; revert hd; decide
    · exfalso; revert hd; decide
    · exact na_c13_0 g h ga hb
    · exfalso; revert hd; decide
    · exact na_c13_2 g h ga hb
    · exfalso; revert hd; decide
    · exfalso; revert hd; decide
    · exfalso; revert hd; decide
    · exfalso; revert hd; decide
    · exfalso; revert hd; decide
    · exfalso; revert hd; decide
    · exfalso; revert hd; decide
    · exfalso; revert hd; decide
    · exfalso; revert hd; decide
    · exfalso; revert hd; decide
    · exfalso; revert hd; decide
    · exfalso; revert hd; decide
    · exfalso; revert hd; decide
    · exact na_c14_0 g h ga hb
    · exact na_c14_1 g h ga hb
    · exfalso; revert hd; decide
    · exfalso; revert hd; decide
    · exfalso; revert hd; decide
    · exfalso; revert hd; decide
    · exfalso; revert hd; decide
    · exfalso; revert hd; decide
    · exfalso; revert hd; decide
    · exfalso; revert hd; decide
    · exfalso; revert hd; decide
    · exfalso; revert hd; decide
    · exfalso; revert hd; decide
    · exfalso; revert hd; decide
    · exfalso; revert hd; decide
    · exfalso; revert hd; decide
    · exact na_c15_0 g h ga hb
    · exfalso; revert hd; decide
    · exfalso; revert hd; decide
    · exfalso; revert hd; decide
    · exfalso; revert hd; decide
    · exfalso; revert hd; decide
    · exfalso; revert hd; decide
    · exfalso; revert hd; decide
    · exfalso; revert hd; decide
    · exfalso; revert hd; decide
    · exfalso; revert hd; decide
    · exfalso; revert hd; decide
    · exfalso; revert hd; decide
    · exfalso; revert hd; decide
    · exfalso; revert hd; decide
    · exfalso; revert hd; decide
  unfold avgSub
  rw [sum6, sum6, sum6]
  simp only [Finset.card_range, show Nat.choose 4 2 = 6 by decide, Nat.cast_ofNat]
  nlinarith [key]

#print axioms negAssoc_range4_two
end CollList
