import PermBarrier.Defs

/-!
# Students with uniform masses on the fibres of a type assignment
-/

namespace PermBarrier

variable {m M : ℕ}

/-- The number of neurons of a given type. -/
noncomputable def fib (ty : Fin m → Fin M) (j : Fin M) : ℕ := (Finset.univ.filter fun i => ty i = j).card

lemma fib_pos {ty : Fin m → Fin M} (hs : Function.Surjective ty) (j : Fin M) : 0 < fib ty j := by
  obtain ⟨i, hi⟩ := hs j
  exact Finset.card_pos.mpr ⟨i, by simp [hi]⟩

/-- The student whose neurons of one type have equal masses. -/
noncomputable def studentOfTy (ty : Fin m → Fin M) (hs : Function.Surjective ty) : Student m M where
  ty := ty
  r i := 1 / (fib ty (ty i) : ℝ)
  nonneg i := by positivity
  sum_one j := by
    have hp : (0:ℝ) < fib ty j := by exact_mod_cast fib_pos hs j
    have : ∀ i, (if ty i = j then 1 / (fib ty (ty i) : ℝ) else 0) = if ty i = j then 1 / (fib ty j : ℝ) else 0 := by
      intro i; by_cases h : ty i = j
      · simp [h]
      · simp [h]
    simp_rw [this]
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    have : (Finset.univ.filter fun i => ty i = j).card = fib ty j := rfl
    rw [this]
    field_simp

lemma studentOfTy_r_ge {ty : Fin m → Fin M} (hs : Function.Surjective ty) {K : ℕ}
    (hK : ∀ j, fib ty j ≤ K) (i : Fin m) : 1 / (K : ℝ) ≤ (studentOfTy ty hs).r i := by
  show 1 / (K : ℝ) ≤ 1 / (fib ty (ty i) : ℝ)
  have hp : (0:ℝ) < fib ty (ty i) := by exact_mod_cast fib_pos hs _
  exact one_div_le_one_div_of_le hp (by exact_mod_cast hK _)

/-- A type assignment: the first `M` neurons have the types `0, ..., M-1`, the remaining ones cycle through
the types `c, ..., c + h - 1`. -/
def tyg (M m c h : ℕ) (hh : 0 < h) (hc : c + h ≤ M) (i : Fin m) : Fin M :=
  ⟨if i.1 < M then i.1 else c + (i.1 - M) % h, by
    split_ifs with h1
    · exact h1
    · have := Nat.mod_lt (i.1 - M) hh; omega⟩

lemma tyg_of_lt {c h : ℕ} (hh : 0 < h) (hc : c + h ≤ M) {i : Fin m} (hi : i.1 < M) :
    (tyg M m c h hh hc i).1 = i.1 := by simp [tyg, hi]

lemma tyg_of_ge {c h : ℕ} (hh : 0 < h) (hc : c + h ≤ M) {i : Fin m} (hi : ¬ i.1 < M) :
    (tyg M m c h hh hc i).1 = c + (i.1 - M) % h := by simp [tyg, hi]

lemma tyg_surj {c h : ℕ} (hh : 0 < h) (hc : c + h ≤ M) (hmM : M ≤ m) :
    Function.Surjective (tyg M m c h hh hc) := by
  intro j
  refine ⟨⟨j.1, lt_of_lt_of_le j.2 hmM⟩, Fin.ext ?_⟩
  rw [tyg_of_lt hh hc (by exact j.2)]

lemma fib_tyg_le {c h : ℕ} (hh : 0 < h) (hc : c + h ≤ M) (j : Fin M) :
    fib (tyg M m c h hh hc) j ≤ (m - M) / h + 2 := by
  unfold fib
  set S := Finset.univ.filter fun i => tyg M m c h hh hc i = j with hS
  let f : Fin m → ℕ := fun i => if i.1 < M then 0 else (i.1 - M) / h + 1
  have hmaps : ∀ i ∈ S, f i ∈ Finset.range ((m - M) / h + 2) := by
    intro i _
    simp only [f, Finset.mem_range]
    split_ifs with h1
    · exact Nat.lt_of_lt_of_le Nat.zero_lt_two (Nat.le_add_left _ _)
    · have : (i.1 - M) / h ≤ (m - M) / h := Nat.div_le_div_right (by have := i.2; omega)
      exact Nat.lt_succ_of_le (Nat.succ_le_succ this)
  have hinj : Set.InjOn f S := by
    intro i1 h1 i2 h2 heq
    simp only [hS, Finset.coe_filter, Finset.mem_univ, true_and] at h1 h2
    have e1 := congrArg Fin.val h1
    have e2 := congrArg Fin.val h2
    simp only [f] at heq
    by_cases a1 : i1.1 < M <;> by_cases a2 : i2.1 < M
    · rw [tyg_of_lt hh hc a1] at e1; rw [tyg_of_lt hh hc a2] at e2
      exact Fin.ext (by omega)
    · rw [if_pos a1, if_neg a2] at heq; exact absurd heq.symm (Nat.succ_ne_zero _)
    · rw [if_neg a1, if_pos a2] at heq; exact absurd heq (Nat.succ_ne_zero _)
    · rw [tyg_of_ge hh hc a1] at e1; rw [tyg_of_ge hh hc a2] at e2
      rw [if_neg a1, if_neg a2] at heq
      have hd : (i1.1 - M) / h = (i2.1 - M) / h := Nat.add_right_cancel heq
      have hmod : (i1.1 - M) % h = (i2.1 - M) % h := Nat.add_left_cancel (e1.trans e2.symm)
      have h4 : i1.1 - M = i2.1 - M := by
        rw [← Nat.div_add_mod (i1.1 - M) h, ← Nat.div_add_mod (i2.1 - M) h, hd, hmod]
      exact Fin.ext (by omega)
  have := Finset.card_le_card_of_injOn f hmaps hinj
  simpa using this

lemma fib_tyg_le_one_zero {h : ℕ} (hh : 0 < h) (hc : 0 + h ≤ M) (j : Fin M) (hj : h ≤ j.1) :
    fib (tyg M m 0 h hh hc) j ≤ 1 := by
  unfold fib
  apply Finset.card_le_one.mpr
  intro a ha b hb
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
  have ea := congrArg Fin.val ha
  have eb := congrArg Fin.val hb
  have key : ∀ i : Fin m, tyg M m 0 h hh hc i = j → i.1 = j.1 := by
    intro i hi
    have e := congrArg Fin.val hi
    by_cases a : i.1 < M
    · rw [tyg_of_lt hh hc a] at e; exact e
    · rw [tyg_of_ge hh hc a] at e
      have := Nat.mod_lt (i.1 - M) hh
      omega
  exact Fin.ext (by rw [key a ha, key b hb])

lemma fib_tyg_le_one_h {h : ℕ} (hh : 0 < h) (hc : h + h ≤ M) (j : Fin M) (hj : j.1 < h) :
    fib (tyg M m h h hh hc) j ≤ 1 := by
  unfold fib
  apply Finset.card_le_one.mpr
  intro a ha b hb
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
  have key : ∀ i : Fin m, tyg M m h h hh hc i = j → i.1 = j.1 := by
    intro i hi
    have e := congrArg Fin.val hi
    by_cases a : i.1 < M
    · rw [tyg_of_lt hh hc a] at e; exact e
    · rw [tyg_of_ge hh hc a] at e
      omega
  exact Fin.ext (by rw [key a ha, key b hb])

end PermBarrier
