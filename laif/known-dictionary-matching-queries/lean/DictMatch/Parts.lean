import DictMatch.Block

/-!
# Left and right parts, and the remark on `α*` and `β*`

A left part `p` ends the text at `l` if `p = x[l + 1 - |p|, l + 1)`; a right part `p` starts the text at `ρ` if
`p = x[ρ, ρ + |p|)`. Among the left parts that end the text at `l`, the longest one `α*` has every other one as a
suffix, and a left part ends the text at `l` iff it is a suffix of `α*` (`ends_iff_suffix`). The same holds for the
right parts and a prefix `β*` (`starts_iff_prefix`).
-/

namespace DictMatch

variable {α : Type*}

/-- The list `p` is the stretch of `x` of length `|p|` that ends at position `l`. -/
def EndsAt (x : ℕ → α) (l : ℕ) (p : List α) : Prop :=
  p.length ≤ l + 1 ∧ ∀ k < p.length, p[k]? = some (x (l + 1 - p.length + k))

/-- The list `p` is the stretch of `x` of length `|p|` that starts at position `ρ`, inside a text of length `n`. -/
def StartsAt (x : ℕ → α) (n ρ : ℕ) (p : List α) : Prop :=
  ρ + p.length ≤ n ∧ ∀ k < p.length, p[k]? = some (x (ρ + k))

theorem suffix_iff_getElem {p a : List α} :
    p <:+ a ↔ p.length ≤ a.length ∧ ∀ k < p.length, p[k]? = a[a.length - p.length + k]? := by
  rw [List.suffix_iff_eq_drop]
  constructor
  · intro h
    have hl : p.length ≤ a.length := by
      have := congrArg List.length h
      simp at this; omega
    refine ⟨hl, fun k hk => ?_⟩
    conv_lhs => rw [h]
    rw [List.getElem?_drop]
  · rintro ⟨hl, h⟩
    apply List.ext_getElem?
    intro i
    rw [List.getElem?_drop]
    by_cases hi : i < p.length
    · exact h i hi
    · have h1 : p[i]? = none := List.getElem?_eq_none (by omega)
      have h2 : a[a.length - p.length + i]? = none := List.getElem?_eq_none (by omega)
      rw [h1, h2]

theorem prefix_iff_getElem {p a : List α} :
    p <+: a ↔ p.length ≤ a.length ∧ ∀ k < p.length, p[k]? = a[k]? := by
  rw [List.prefix_iff_eq_take]
  constructor
  · intro h
    have hl : p.length ≤ a.length := by
      have := congrArg List.length h
      simp at this; omega
    refine ⟨hl, fun k hk => ?_⟩
    conv_lhs => rw [h]
    rw [List.getElem?_take_of_lt hk]
  · rintro ⟨hl, h⟩
    apply List.ext_getElem?
    intro i
    by_cases hi : i < p.length
    · rw [h i hi, List.getElem?_take_of_lt hi]
    · have h1 : p[i]? = none := List.getElem?_eq_none (by omega)
      have h2 : (List.take p.length a)[i]? = none := List.getElem?_eq_none (by simp; omega)
      rw [h1, h2]

/-- `αs` is the longest of the left parts of `P` that end the text at `l`, or empty if there is none. -/
def IsLongestEnding (x : ℕ → α) (l : ℕ) (P : Finset (List α)) (αs : List α) : Prop :=
  (αs = [] ∨ (αs ∈ P ∧ EndsAt x l αs)) ∧ ∀ p ∈ P, EndsAt x l p → p.length ≤ αs.length

/-- `βs` is the longest of the right parts of `P` that start the text at `ρ`, or empty if there is none. -/
def IsLongestStarting (x : ℕ → α) (n ρ : ℕ) (P : Finset (List α)) (βs : List α) : Prop :=
  (βs = [] ∨ (βs ∈ P ∧ StartsAt x n ρ βs)) ∧ ∀ p ∈ P, StartsAt x n ρ p → p.length ≤ βs.length

/-- **Remark on `α*`.** A nonempty left part ends the text at `l` iff it is a suffix of the longest one. -/
theorem ends_iff_suffix {x : ℕ → α} {l : ℕ} {P : Finset (List α)} {αs p : List α}
    (hα : IsLongestEnding x l P αs) (hp : p ∈ P) (hne : p ≠ []) : EndsAt x l p ↔ p <:+ αs := by
  obtain ⟨h1, h2⟩ := hα
  constructor
  · intro hend
    have hlen := h2 p hp hend
    have hαne : αs ≠ [] := by
      intro h0; subst h0
      have : p.length = 0 := by simpa using hlen
      exact hne (List.length_eq_zero_iff.1 this)
    have hαend : EndsAt x l αs := by
      rcases h1 with h | h
      · exact absurd h hαne
      · exact h.2
    rw [suffix_iff_getElem]
    refine ⟨hlen, fun k hk => ?_⟩
    rw [hend.2 k hk, hαend.2 (αs.length - p.length + k) (by omega)]
    congr 2
    have := hαend.1
    omega
  · intro hsuf
    rw [suffix_iff_getElem] at hsuf
    have hαne : αs ≠ [] := by
      intro h0; subst h0
      have : p.length = 0 := by simpa using hsuf.1
      exact hne (List.length_eq_zero_iff.1 this)
    have hαend : EndsAt x l αs := by
      rcases h1 with h | h
      · exact absurd h hαne
      · exact h.2
    refine ⟨by have := hαend.1; have := hsuf.1; omega, fun k hk => ?_⟩
    rw [hsuf.2 k hk, hαend.2 (αs.length - p.length + k) (by have := hsuf.1; omega)]
    congr 2
    have := hαend.1
    have := hsuf.1
    omega

/-- **Remark on `β*`.** A right part starts the text at `ρ` iff it is a prefix of the longest one. -/
theorem starts_iff_prefix {x : ℕ → α} {n ρ : ℕ} {P : Finset (List α)} {βs p : List α}
    (hβ : IsLongestStarting x n ρ P βs) (hp : p ∈ P) (hne : p ≠ []) :
    StartsAt x n ρ p ↔ p <+: βs := by
  obtain ⟨h1, h2⟩ := hβ
  constructor
  · intro hst
    have hlen := h2 p hp hst
    have hβne : βs ≠ [] := by
      intro h0; subst h0
      have : p.length = 0 := by simpa using hlen
      exact hne (List.length_eq_zero_iff.1 this)
    have hβst : StartsAt x n ρ βs := by
      rcases h1 with h | h
      · exact absurd h hβne
      · exact h.2
    rw [prefix_iff_getElem]
    refine ⟨hlen, fun k hk => ?_⟩
    rw [hst.2 k hk, hβst.2 k (by omega)]
  · intro hpre
    rw [prefix_iff_getElem] at hpre
    have hβne : βs ≠ [] := by
      intro h0; subst h0
      have : p.length = 0 := by simpa using hpre.1
      exact hne (List.length_eq_zero_iff.1 this)
    have hβst : StartsAt x n ρ βs := by
      rcases h1 with h | h
      · exact absurd h hβne
      · exact h.2
    refine ⟨by have := hβst.1; have := hpre.1; omega, fun k hk => ?_⟩
    rw [hpre.2 k hk, hβst.2 k (by have := hpre.1; omega)]

end DictMatch
