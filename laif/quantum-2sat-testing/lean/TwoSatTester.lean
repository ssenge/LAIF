import Mathlib

/-!
# Classical parts of the quantum 2SAT tester (Theorem 1 and Lemma T′)

* `TwoSatTester.tester_certificate`: if walks in the implication graph from a literal `s` end at
  complementary literals, and walks from its complement do too, the formula is unsatisfiable. This
  is the one-sided error of Theorem 1, for any formula, in particular for the clauses on the paths
  that the tester outputs.
* `TwoSatTester.card_subsets_containing` and `TwoSatTester.marked_fraction`: the `s`-subsets of
  `[M]` that contain two fixed indices are counted by `choose (M - 2) (s - 2)`, and their fraction is
  at least `(s / M)² / 2` (step 2 of Lemma T′).
* `TwoSatTester.capping`: with `L ≥ ln(1600 M) / η` step slots, `2M (1 − η)^L ≤ 1/800`.
* `TwoSatTester.good_constant`, `TwoSatTester.amplification`, `TwoSatTester.exponent`: the
  constant `0.01375`, the success probability `1 − (3/4)⁵ > 2/3` and the exponent
  `n^{ν/4} · n^{1/3 + ν/3} = n^{1/3 + 7ν/12}`.
-/

namespace TwoSatTester

/-- A literal: a variable and its sign. -/
abbrev Lit (n : ℕ) := Fin n × Bool

/-- The complementary literal. -/
def neg {n : ℕ} (l : Lit n) : Lit n := (l.1, !l.2)

@[simp] theorem neg_neg {n : ℕ} (l : Lit n) : neg (neg l) = l := by simp [neg]

/-- The literal `l` is true under `x`. -/
def val {n : ℕ} (x : Fin n → Bool) (l : Lit n) : Prop := x l.1 = l.2

theorem val_neg {n : ℕ} (x : Fin n → Bool) (l : Lit n) : val x (neg l) ↔ ¬ val x l := by
  simp only [val, neg]; cases x l.1 <;> cases l.2 <;> simp

/-- A clause with two literals. -/
abbrev Clause2 (n : ℕ) := Lit n × Lit n

/-- `x` satisfies every clause of `F`. -/
def Sat {n : ℕ} (x : Fin n → Bool) (F : List (Clause2 n)) : Prop :=
  ∀ c ∈ F, val x c.1 ∨ val x c.2

/-- The arcs `ā → b` and `b̄ → a` of the implication graph for every clause `(a ∨ b)`. -/
def Arc {n : ℕ} (F : List (Clause2 n)) (u w : Lit n) : Prop :=
  ∃ c ∈ F, (u = neg c.1 ∧ w = c.2) ∨ (u = neg c.2 ∧ w = c.1)

/-- Paths in the implication graph. -/
def Reach {n : ℕ} (F : List (Clause2 n)) : Lit n → Lit n → Prop := Relation.ReflTransGen (Arc F)

theorem arc_contra {n : ℕ} {F : List (Clause2 n)} {u w : Lit n} (h : Arc F u w) :
    Arc F (neg w) (neg u) := by
  obtain ⟨c, hc, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ := h
  · exact ⟨c, hc, Or.inr ⟨rfl, by simp⟩⟩
  · exact ⟨c, hc, Or.inl ⟨rfl, by simp⟩⟩

/-- Reversing and complementing a path gives a path. -/
theorem reach_contra {n : ℕ} {F : List (Clause2 n)} {u w : Lit n} (h : Reach F u w) :
    Reach F (neg w) (neg u) := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hab ih => exact Relation.ReflTransGen.head (arc_contra hab) ih

theorem reach_val {n : ℕ} {x : Fin n → Bool} {F : List (Clause2 n)} (hx : Sat x F)
    {u w : Lit n} (h : Reach F u w) : val x u → val x w := by
  induction h with
  | refl => exact id
  | tail _ hab ih =>
    intro hu
    have hb := ih hu
    obtain ⟨c, hc, ⟨h1, rfl⟩ | ⟨h1, rfl⟩⟩ := hab
    · rw [h1, val_neg] at hb; exact (hx c hc).resolve_left hb
    · rw [h1, val_neg] at hb; exact (hx c hc).resolve_right hb

/-- Paths `s ⇝ s̄` and `s̄ ⇝ s` make the formula unsatisfiable. -/
theorem unsat_of_paths {n : ℕ} {F : List (Clause2 n)} {s : Lit n} (h1 : Reach F s (neg s))
    (h2 : Reach F (neg s) s) : ¬ ∃ x, Sat x F := by
  rintro ⟨x, hx⟩
  by_cases hs : val x s
  · exact (val_neg x s).mp (reach_val hx h1 hs) hs
  · exact hs (reach_val hx h2 ((val_neg x s).mpr hs))

/-- Two walks from `s` with complementary endpoints give a path `s ⇝ s̄`. -/
theorem path_of_complementary_ends {n : ℕ} {F : List (Clause2 n)} {s z : Lit n}
    (h1 : Reach F s z) (h2 : Reach F s (neg z)) : Reach F s (neg s) := by
  have h := reach_contra h2
  rw [neg_neg] at h
  exact h1.trans h

/-- The rejections of the tester are correct: complementary endpoints among the walks from `s`
and among the walks from `s̄` make the formula unsatisfiable. -/
theorem tester_certificate {n : ℕ} {F : List (Clause2 n)} {s z z' : Lit n}
    (h1 : Reach F s z) (h2 : Reach F s (neg z)) (h3 : Reach F (neg s) z')
    (h4 : Reach F (neg s) (neg z')) : ¬ ∃ x, Sat x F := by
  have h := path_of_complementary_ends h3 h4
  rw [neg_neg] at h
  exact unsat_of_paths (path_of_complementary_ends h1 h2) h

/-- Non-vacuity of `tester_certificate`: for the formula `(x ∨ x) ∧ (x̄ ∨ x̄)` its hypotheses
hold, while the formula `(x ∨ x)` alone is satisfiable. -/
theorem tester_certificate_nonvacuous :
    let p : Lit 1 := (0, true)
    let F : List (Clause2 1) := [(p, p), (neg p, neg p)]
    (Reach F p p ∧ Reach F p (neg p) ∧ Reach F (neg p) p ∧ Reach F (neg p) (neg p)) ∧
    ∃ x, Sat x [(p, p)] := by
  intro p F
  have a1 : Arc F p (neg p) := ⟨(neg p, neg p), by simp [F], Or.inl ⟨by simp, rfl⟩⟩
  have a2 : Arc F (neg p) p := ⟨(p, p), by simp [F], Or.inl ⟨rfl, rfl⟩⟩
  refine ⟨⟨Relation.ReflTransGen.refl, Relation.ReflTransGen.single a1,
    Relation.ReflTransGen.single a2, Relation.ReflTransGen.refl⟩, ⟨fun _ => true, ?_⟩⟩
  intro c hc; simp at hc; subst hc; left; rfl

/-! ### Lemma T′, step 2: the marked subsets -/

theorem choose_two (m t : ℕ) :
    Nat.choose (m + 2) (t + 2) * ((t + 2) * (t + 1)) = (m + 2) * (m + 1) * Nat.choose m t := by
  have h1 : (m + 2) * Nat.choose (m + 1) (t + 1) = Nat.choose (m + 2) (t + 2) * (t + 2) :=
    Nat.add_one_mul_choose_eq (m + 1) (t + 1)
  have h2 : (m + 1) * Nat.choose m t = Nat.choose (m + 1) (t + 1) * (t + 1) :=
    Nat.add_one_mul_choose_eq m t
  calc Nat.choose (m + 2) (t + 2) * ((t + 2) * (t + 1))
      = (Nat.choose (m + 2) (t + 2) * (t + 2)) * (t + 1) := by ring
    _ = (m + 2) * (Nat.choose (m + 1) (t + 1) * (t + 1)) := by rw [← h1]; ring
    _ = (m + 2) * ((m + 1) * Nat.choose m t) := by rw [← h2]
    _ = (m + 2) * (m + 1) * Nat.choose m t := by ring

/-- With `M = m + 2` and `s = t + 2`, the fraction `choose m t / choose M s` of the `s`-subsets that
contain two fixed indices is at least `(s / M)² / 2`. -/
theorem marked_fraction (m t : ℕ) :
    (t + 2) ^ 2 * Nat.choose (m + 2) (t + 2) ≤ 2 * (m + 2) ^ 2 * Nat.choose m t := by
  have h := choose_two m t
  have key : (t + 2) ^ 2 * Nat.choose (m + 2) (t + 2) * (t + 1) ≤
      2 * (m + 2) ^ 2 * Nat.choose m t * (t + 1) := by
    have e : (t + 2) ^ 2 * Nat.choose (m + 2) (t + 2) * (t + 1) =
        (t + 2) * ((m + 2) * (m + 1) * Nat.choose m t) := by rw [← h]; ring
    rw [e]
    nlinarith [Nat.zero_le ((m + 2) * Nat.choose m t * (m * t + 3 * t + 2))]
  exact Nat.le_of_mul_le_mul_right key (by omega)

/-- The `s`-subsets of `Fin M` that contain two fixed distinct indices number
`choose (M - 2) (s - 2)`. -/
theorem card_subsets_containing (M s : ℕ) (j k : Fin M) (hjk : j ≠ k) (hs : 2 ≤ s) :
    ((Finset.univ.powersetCard s).filter fun U : Finset (Fin M) => j ∈ U ∧ k ∈ U).card =
      Nat.choose (M - 2) (s - 2) := by
  have hpair : ({j, k} : Finset (Fin M)).card = 2 := Finset.card_pair hjk
  rw [show Nat.choose (M - 2) (s - 2) =
      ((Finset.univ \ {j, k}).powersetCard (s - 2)).card by
    rw [Finset.card_powersetCard, Finset.card_univ_sdiff, hpair, Fintype.card_fin]]
  refine Finset.card_bij' (fun U _ => U \ {j, k}) (fun V _ => V ∪ {j, k}) ?_ ?_ ?_ ?_
  · intro U hU
    simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ, true_and] at hU
    obtain ⟨hcard, hj, hk⟩ := hU
    have hsub : {j, k} ⊆ U := by
      intro y hy; simp only [Finset.mem_insert, Finset.mem_singleton] at hy
      rcases hy with rfl | rfl <;> assumption
    simp only [Finset.mem_powersetCard]
    refine ⟨Finset.sdiff_subset_sdiff (Finset.subset_univ _) le_rfl, ?_⟩
    have := Finset.card_sdiff_add_card_eq_card hsub
    omega
  · intro V hV
    simp only [Finset.mem_powersetCard] at hV
    obtain ⟨hsub, hcard⟩ := hV
    have hdis : Disjoint V {j, k} := by
      rw [Finset.disjoint_left]; intro y hy hy'
      exact (Finset.mem_sdiff.mp (hsub hy)).2 hy'
    simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ, true_and,
      Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, or_true, and_true]
    rw [Finset.card_union_of_disjoint hdis, hpair]
    exact ⟨by omega, Or.inr (Or.inl trivial)⟩
  · intro U hU
    simp only [Finset.mem_filter, Finset.mem_powersetCard] at hU
    have hsub : {j, k} ⊆ U := by
      intro y hy; simp only [Finset.mem_insert, Finset.mem_singleton] at hy
      rcases hy with rfl | rfl
      · exact hU.2.1
      · exact hU.2.2
    exact Finset.sdiff_union_of_subset hsub
  · intro V hV
    simp only [Finset.mem_powersetCard] at hV
    have hdis : Disjoint V {j, k} := by
      rw [Finset.disjoint_left]; intro y hy hy'
      exact (Finset.mem_sdiff.mp (hV.1 hy)).2 hy'
    exact Finset.union_sdiff_cancel_right hdis

/-! ### Theorem 1: the constants -/

/-- Step 2 of Theorem 1: `L ≥ ln(1600 M) / η` capped step slots fail for one of `2M` walks with
probability at most `2M (1 − η)^L ≤ 1/800`. -/
theorem capping (M : ℕ) (hM : 1 ≤ M) (η : ℝ) (hη0 : 0 < η) (hη1 : η ≤ 1) (L : ℕ)
    (hL : Real.log (1600 * M) / η ≤ L) : 2 * M * (1 - η) ^ L ≤ 1 / 800 := by
  have hMpos : (0 : ℝ) < M := by exact_mod_cast hM
  have h1 : (1 - η) ^ L ≤ Real.exp (-η) ^ L :=
    pow_le_pow_left₀ (by linarith) (by linarith [Real.add_one_le_exp (-η)]) L
  rw [← Real.exp_nat_mul] at h1
  have hlog : Real.log (1600 * M) ≤ L * η := (div_le_iff₀ hη0).mp hL
  have h2 : Real.exp (L * -η) ≤ Real.exp (-Real.log (1600 * M)) :=
    Real.exp_le_exp.mpr (by linarith)
  rw [Real.exp_neg, Real.exp_log (by positivity)] at h2
  calc 2 * (M : ℝ) * (1 - η) ^ L ≤ 2 * (M : ℝ) * (1600 * (M : ℝ))⁻¹ := by gcongr; linarith
    _ = 1 / 800 := by field_simp; ring

/-- Non-vacuity of `capping`: a number of slots `L` with its hypothesis exists for every `M` and
`η`. -/
theorem capping_nonvacuous (M : ℕ) (η : ℝ) : ∃ L : ℕ, Real.log (1600 * M) / η ≤ L :=
  ⟨⌈Real.log (1600 * M) / η⌉₊, Nat.le_ceil _⟩

/-- Step 3 of Theorem 1: `(1/2) · ((2/3)(1/4 − 1/800))² ≥ 0.01375`. -/
theorem good_constant : (0.01375 : ℝ) ≤ (1 / 2) * ((2 / 3) * (1 / 4 - 1 / 800)) ^ 2 := by
  norm_num

/-- Step 4 of Theorem 1: five repetitions that each succeed with probability at least `1/4`. -/
theorem amplification : (2 / 3 : ℝ) < 1 - (3 / 4) ^ 5 := by norm_num

/-- Step 6 of Theorem 1: `n^{ν/4} · n^{1/3 + ν/3} = n^{1/3 + 7ν/12}`. -/
theorem exponent (n : ℝ) (hn : 0 < n) (ν : ℝ) :
    n ^ (ν / 4) * n ^ (1 / 3 + ν / 3) = n ^ (1 / 3 + 7 * ν / 12) := by
  rw [← Real.rpow_add hn]; ring_nf

end TwoSatTester
