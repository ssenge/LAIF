import U02W2_Lower
import U02W2_Pad

/-!
# Corollary 2 lower bound in the standard quantum query model: statements and instances

* `cor2_lower_quantum_form`: the two-sided lower bound of Corollary 2 for every quantum query algorithm.
* Non-vacuity: a zero-query instance, a one-query instance with a non-constant law on `N = M = 2`, and a
  failing case: the law `f ↦ δ_{classes f}` is not a zero-query algorithm.
-/

namespace U02W2

open Finset Matrix U02C2 U02C9Q

/-- Corollary 2, lower bound, unfolded: every quantum query algorithm that lists all classes of every
`K`-promised function with probability at least `2/3` makes at least `c₁ N^(2/3) K^(1/3)` queries. -/
theorem cor2_lower_quantum_form (hQ : H_LZ_Q QuantAdm) :
    ∃ c₁ : ℝ, 0 < c₁ ∧ ∀ (N M K T : ℕ) [NeZero M] (law : (Fin N → Fin M) → PMF (Out N)),
      2 ≤ N → 1 ≤ K → (K : ℝ) ≤ (N : ℝ) ^ ((2 : ℝ) / 5) → M = ⌈(N : ℝ) ^ 2 / K⌉₊ →
      QuantAdm N M T law →
      (∀ f, Promised K f → (2 : ℝ) / 3 ≤ (law f (classes f)).toReal) →
      c₁ * ((N : ℝ) ^ ((2 : ℝ) / 3) * (K : ℝ) ^ ((1 : ℝ) / 3)) ≤ T := by
  obtain ⟨c₁, hc₁, h⟩ := cor2_lower_quantum hQ
  exact ⟨c₁, hc₁, h⟩

/-! ### Non-vacuity -/

/-- A zero-query instance on `N = M = 1`: the constant law `δ_∅`. -/
theorem quantAdm_one_one : QuantAdm 1 1 0 (fun _ => PMF.pure ∅) := by
  refine ⟨1, fun _ => 1, fun _ => 1, fun _ => ∅, fun _ => one_mem _, ?_, ?_⟩
  · simp
  · intro f o
    simp [finalState, run, extU, PMF.pure_apply]
    by_cases h : o = ∅
    · simp [h]
    · simp [h, Ne.symm h]


/-- The registers of the one-query instance: `N = M = 2`, `W = 1`. -/
abbrev B2 := St 2 2 1

/-- Output of the one-query instance: the empty set if the oracle answer is `0`, else the set of one class. -/
def out2 (y : Fin 2) : Out 2 := if y = 0 then ∅ else {{0, 1}}

theorem out2_zero_ne_one : out2 0 ≠ out2 1 := by
  simp [out2]

/-- A one-query algorithm on `N = M = 2`: start in `|1, 0, 0⟩`, query once, output according to the
oracle answer `f 1`. Its law depends on `f`. -/
theorem quantAdm_two_two_one :
    QuantAdm 2 2 1 (fun f => PMF.pure (out2 (f 1))) := by
  classical
  refine ⟨1, fun b => if b = ((1 : Fin 2), (0 : Fin 2), (0 : Fin 1)) then 1 else 0, fun _ => 1,
    fun b => out2 b.2.1, fun _ => one_mem _, ?_, ?_⟩
  · simp [Fintype.sum_prod_type, Fin.sum_univ_two]
  · intro f o
    have hst : ∀ b : B2, ‖finalState (N := 2) (M := 2) (W := 1) (T := 1)
        (fun b => if b = ((1 : Fin 2), (0 : Fin 2), (0 : Fin 1)) then (1 : ℂ) else 0)
        (fun _ => 1) f b‖ ^ 2 = if b = ((1 : Fin 2), f 1, (0 : Fin 1)) then 1 else 0 := by
      intro b
      have h1 : finalState (N := 2) (M := 2) (W := 1) (T := 1)
          (fun b => if b = ((1 : Fin 2), (0 : Fin 2), (0 : Fin 1)) then (1 : ℂ) else 0)
          (fun _ => 1) f b = if tau f b = ((1 : Fin 2), (0 : Fin 2), (0 : Fin 1)) then 1 else 0 := by
        simp [finalState, run, extU, oracleMat_mulVec]
      rw [h1]
      have h2 : tau f b = ((1 : Fin 2), (0 : Fin 2), (0 : Fin 1)) ↔
          b = ((1 : Fin 2), f 1, (0 : Fin 1)) := by
        obtain ⟨x, y, z⟩ := b
        simp only [tau, Prod.mk.injEq]
        constructor
        · rintro ⟨h1, h2, h3⟩
          subst h1
          refine ⟨rfl, ?_, h3⟩
          rw [sub_eq_zero] at h2
          exact h2
        · rintro ⟨h1, h2, h3⟩
          subst h1
          refine ⟨rfl, ?_, h3⟩
          rw [h2]; simp
      by_cases hb : b = ((1 : Fin 2), f 1, (0 : Fin 1))
      · rw [if_pos (h2.2 hb), if_pos hb]; simp
      · rw [if_neg (fun h => hb (h2.1 h)), if_neg hb]; simp
    simp only [hst]
    rw [Finset.sum_eq_single ((1 : Fin 2), f 1, (0 : Fin 1))]
    · by_cases ho : o = out2 (f 1)
      · subst ho; simp [PMF.pure_apply]
      · simp [PMF.pure_apply, ho, Ne.symm ho]
    · intro b _ hb
      simp [hb]
    · simp


/-- The one-query instance has a non-constant law: the constant function `0` and the identity are
separated. -/
theorem quantAdm_two_two_one_nonconst :
    (fun f : Fin 2 → Fin 2 => (PMF.pure (out2 (f 1)) : PMF (Out 2))) (fun _ => 0) ≠
      (fun f : Fin 2 → Fin 2 => (PMF.pure (out2 (f 1)) : PMF (Out 2))) id := by
  intro h
  have := congrArg (fun p : PMF (Out 2) => p (out2 0)) h
  have h0 : out2 (id 1) ≠ out2 0 := fun h' => out2_zero_ne_one h'.symm
  simp only [id] at this h0
  simp [PMF.pure_apply] at this
  exact h0 this.symm

/-- The full set of positions is a class of the constant function, and not of the identity. -/
theorem classes_const_ne_id :
    classes (fun _ : Fin 2 => (0 : Fin 2)) ≠ classes (id : Fin 2 → Fin 2) := by
  intro h
  have h1 : (Finset.univ : Finset (Fin 2)) ∈ classes (fun _ : Fin 2 => (0 : Fin 2)) := by
    unfold classes
    rw [Finset.mem_filter, Finset.mem_image]
    refine ⟨⟨0, Finset.mem_image.2 ⟨0, Finset.mem_univ _, rfl⟩, ?_⟩, ?_⟩
    · simp
    · simp
  rw [h] at h1
  unfold classes at h1
  rw [Finset.mem_filter, Finset.mem_image] at h1
  obtain ⟨⟨v, -, hv⟩, -⟩ := h1
  have h0 : (0 : Fin 2) ∈ (Finset.univ.filter fun x : Fin 2 => id x = v) := by
    rw [hv]; exact Finset.mem_univ _
  have h1' : (1 : Fin 2) ∈ (Finset.univ.filter fun x : Fin 2 => id x = v) := by
    rw [hv]; exact Finset.mem_univ _
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, id] at h0 h1'
  have : (0 : Fin 2) = 1 := h0.trans h1'.symm
  exact absurd this (by decide)

/-- Failing case: the law that lists the classes exactly is not a zero-query algorithm. -/
theorem not_quantAdm_zero_classes :
    ¬ QuantAdm 2 2 0 (fun f => PMF.pure (classes f)) := by
  intro h
  have h1 := quantAdm_zeroQuery 2 2 _ h (fun _ => 0) id
  have h2 := congrArg (fun p : PMF (Out 2) => p (classes (fun _ : Fin 2 => (0 : Fin 2)))) h1
  simp [PMF.pure_apply] at h2
  exact classes_const_ne_id h2

/-- Non-vacuity of the model and of the padding: the zero-query instance, the one-query instance with a
non-constant law, its padding to five queries, and the failing case. -/
theorem quantAdm_nonvac :
    QuantAdm 1 1 0 (fun _ => PMF.pure ∅) ∧
    QuantAdm 2 2 1 (fun f => PMF.pure (out2 (f 1))) ∧
    QuantAdm 2 2 5 (fun f => PMF.pure (out2 (f 1))) ∧
    (fun f : Fin 2 → Fin 2 => (PMF.pure (out2 (f 1)) : PMF (Out 2))) (fun _ => 0) ≠
      (fun f : Fin 2 → Fin 2 => (PMF.pure (out2 (f 1)) : PMF (Out 2))) id ∧
    ¬ QuantAdm 2 2 0 (fun f => PMF.pure (classes f)) :=
  ⟨quantAdm_one_one, quantAdm_two_two_one, quantAdm_mono quantAdm_two_two_one (by norm_num),
    quantAdm_two_two_one_nonconst, not_quantAdm_zero_classes⟩

end U02W2
