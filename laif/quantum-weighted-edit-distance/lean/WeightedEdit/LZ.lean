import WeightedEdit.Anchors

/-!
# The size of the LZ77 factorization

`LZLike X a b z` says that the fragment `X a, …, X (b - 1)` splits into `z` phrases, each a single character or a
copy of a fragment that starts earlier inside the fragment (copies may overlap themselves). The LZ77 factorization
is a shortest such factorization, so its size is the least such `z`.

* `lzSize`: the size; `lzSize_le_length`.
* `lzGrowth_lzSize`: one more character at either end adds at most one phrase.
* `lzSize_id`, `lzSize_const_le`: distinct letters need one phrase each, a constant string at most two.
-/

namespace WeightedEdit.Exchange

variable {α : Type*}

inductive LZLike (X : ℕ → α) (a : ℕ) : ℕ → ℕ → Prop
  | nil : LZLike X a a 0
  | char {b z : ℕ} : LZLike X a b z → LZLike X a (b + 1) (z + 1)
  | copy {b z : ℕ} (s l : ℕ) : LZLike X a b z → a ≤ s → s < b → 0 < l →
      (∀ t < l, X (s + t) = X (b + t)) → LZLike X a (b + l) (z + 1)

theorem LZLike.le {X : ℕ → α} {a b z : ℕ} (h : LZLike X a b z) : a ≤ b := by
  induction h with
  | nil => exact le_refl _
  | char _ ih => omega
  | copy s l _ _ _ _ _ ih => omega

theorem lzLike_chars (X : ℕ → α) (a l : ℕ) : LZLike X a (a + l) l := by
  induction l with
  | zero => exact LZLike.nil
  | succ l ih => exact LZLike.char ih

/-- One more character on the left costs one more phrase. -/
theorem LZLike.extend_left {X : ℕ → α} {a b z : ℕ} (h : LZLike X (a + 1) b z) :
    LZLike X a b (z + 1) := by
  induction h with
  | nil => exact LZLike.char LZLike.nil
  | char _ ih => exact LZLike.char ih
  | copy s l _ h1 h2 h3 h4 ih => exact LZLike.copy s l ih (by omega) h2 h3 h4

/-- The number of phrases of the LZ77 factorization of `X a, …, X (b - 1)`. -/
noncomputable def lzSize (X : ℕ → α) (a b : ℕ) : ℝ := ((sInf {z | LZLike X a b z} : ℕ) : ℝ)

theorem lzSize_le {X : ℕ → α} {a b z : ℕ} (h : LZLike X a b z) : lzSize X a b ≤ z := by
  unfold lzSize
  exact_mod_cast Nat.sInf_le h

theorem lzSize_nonneg (X : ℕ → α) (a b : ℕ) : 0 ≤ lzSize X a b := Nat.cast_nonneg _

theorem exists_lzLike (X : ℕ → α) {a b : ℕ} (h : a ≤ b) :
    ∃ z : ℕ, LZLike X a b z ∧ lzSize X a b = z := by
  have hne : {z | LZLike X a b z}.Nonempty :=
    ⟨b - a, by have := lzLike_chars X a (b - a); rwa [Nat.add_sub_cancel' h] at this⟩
  exact ⟨_, Nat.sInf_mem hne, rfl⟩

theorem lzSize_le_length (X : ℕ → α) {a b : ℕ} (h : a ≤ b) : lzSize X a b ≤ (b : ℝ) - a := by
  have h1 := lzLike_chars X a (b - a)
  rw [Nat.add_sub_cancel' h] at h1
  have h2 := lzSize_le h1
  rwa [Nat.cast_sub h] at h2

theorem lzSize_of_le (X : ℕ → α) {a b : ℕ} (h : b ≤ a) : lzSize X a b = 0 := by
  rcases Nat.eq_or_lt_of_le h with h | h
  · subst h
    have := lzSize_le (LZLike.nil (X := X) (a := b))
    exact le_antisymm (by simpa using this) (lzSize_nonneg _ _ _)
  · have he : {z | LZLike X a b z} = ∅ := by
      ext z
      simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false]
      intro hz
      have := hz.le
      omega
    simp [lzSize, he]

theorem lzGrowth_lzSize (X : ℕ → α) : LZGrowth (lzSize X) := by
  refine ⟨fun a b => ?_, fun a b => ?_⟩
  · rcases Nat.lt_or_ge a b with h | h
    · obtain ⟨z, hz, e⟩ := exists_lzLike X (show a + 1 ≤ b from h)
      have := lzSize_le hz.extend_left
      rw [e]
      exact_mod_cast this
    · rw [lzSize_of_le X h]
      linarith [lzSize_nonneg X (a + 1) b]
  · rcases Nat.lt_or_ge b a with h | h
    · rw [lzSize_of_le X (show b + 1 ≤ a from h)]
      linarith [lzSize_nonneg X a b]
    · obtain ⟨z, hz, e⟩ := exists_lzLike X h
      have := lzSize_le (LZLike.char hz)
      rw [e]
      exact_mod_cast this

/-! ## Content -/

theorem LZLike.length_le_of_injective {X : ℕ → α} (hX : Function.Injective X) {a b z : ℕ}
    (h : LZLike X a b z) : b ≤ a + z := by
  induction h with
  | nil => exact le_refl _
  | char _ ih => omega
  | copy s l _ _ h2 h3 h4 _ =>
    have := hX (h4 0 h3)
    omega

/-- With pairwise distinct letters every phrase is a single character. -/
theorem lzSize_id {a b : ℕ} (h : a ≤ b) : lzSize (fun t : ℕ => t) a b = (b : ℝ) - a := by
  refine le_antisymm (lzSize_le_length _ h) ?_
  obtain ⟨z, hz, e⟩ := exists_lzLike (fun t : ℕ => t) h
  have h1 : b ≤ a + z := hz.length_le_of_injective (fun _ _ h => h)
  have h2 : (b : ℝ) ≤ a + z := by exact_mod_cast h1
  rw [e]
  linarith

/-- A constant string has at most two phrases. -/
theorem lzSize_const_le (c : α) (b : ℕ) : lzSize (fun _ : ℕ => c) 0 b ≤ 2 := by
  rcases Nat.lt_or_ge b 2 with h | h
  · have h1 := lzSize_le_length (fun _ : ℕ => c) (Nat.zero_le b)
    have h2 : (b : ℝ) < 2 := by exact_mod_cast h
    push_cast at h1
    linarith
  · have h1 : LZLike (fun _ : ℕ => c) 0 (0 + 1 + (b - 1)) (0 + 1 + 1) :=
      LZLike.copy 0 (b - 1) (LZLike.char LZLike.nil) (le_refl _) (by omega) (by omega) (fun _ _ => rfl)
    have e : 0 + 1 + (b - 1) = b := by omega
    rw [e] at h1
    exact_mod_cast lzSize_le h1

end WeightedEdit.Exchange
