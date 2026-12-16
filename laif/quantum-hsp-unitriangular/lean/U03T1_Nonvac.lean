import Mathlib
import U03T1_Main

/-!
# Non-vacuity of the hypotheses and failure without them

For every prime `p`, exhaustive (table) procedures satisfy the specifications of the solvers and of
the reduction, and an exact search satisfies the specification of the amplification. Hence the hypotheses
of the correctness theorem are satisfiable. If the reduction is replaced by a procedure that
always outputs the empty list, the conclusion fails.
-/

namespace UnitriHSP
open U03T1
variable {p : ℕ} [Fact p.Prime] {m : ℕ}

attribute [local instance] Classical.propDecidable

noncomputable instance : Fintype (U4 p) :=
  Fintype.ofEquiv (ZMod p × ZMod p × ZMod p × ZMod p × ZMod p × ZMod p)
    { toFun := fun x => ⟨x.1, x.2.1, x.2.2.1, x.2.2.2.1, x.2.2.2.2.1, x.2.2.2.2.2⟩
      invFun := fun g => (g.b1, g.z, g.c2, g.b2, g.c1, g.a)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

noncomputable instance {u w : ZMod p} : Fintype (Gd p u w) :=
  Fintype.ofEquiv (V p × ZMod p) ⟨fun x => ⟨x.1, x.2⟩, fun g => (g.v, g.k), fun _ => rfl, fun _ => rfl⟩

/-- The table: all elements on which the oracle takes its value at the identity. -/
noncomputable def tableList {G : Type} [Group G] [Fintype G] {S : Type} (g : G → S) : List G :=
  (Finset.univ.filter fun x => g x = g 1).toList

theorem mem_tableList {G : Type} [Group G] [Fintype G] {S : Type} (g : G → S) (x : G) :
    x ∈ tableList g ↔ g x = g 1 := by
  simp [tableList]

theorem table_spec {G : Type} [Group G] [Fintype G] {S : Type} (uu : ℕ) (huu : Fintype.card G ≤ uu) :
    SolverSpec (fun g : G → S => Law.pure (tableList g)) uu := by
  intro g T hg
  have h : (tableList g).length ≤ uu ∧ Subgroup.closure {x | x ∈ tableList g} = T := by
    refine ⟨?_, ?_⟩
    · unfold tableList
      rw [Finset.length_toList]
      exact (Finset.card_filter_le _ _).trans (by simpa using huu)
    · have : {x | x ∈ tableList g} = (T : Set G) := by
        ext x
        rw [Set.mem_setOf_eq, mem_tableList, hg x 1, mul_one, inv_mem_iff]
        rfl
      rw [this, Subgroup.closure_eq]
  show 2 / 3 ≤ (Law.pure (tableList g)).pr (fun L => L.length ≤ uu ∧ Subgroup.closure {x | x ∈ L} = T)
  have h1 := Law.pr_pure_of (x := tableList g)
    (P := fun L : List G => L.length ≤ uu ∧ Subgroup.closure {x | x ∈ L} = T) h
  rw [h1]
  norm_num

/-- Exact search: the index of a maximal flag probability, found with no applications. -/
noncomputable def exactSearch (n : ℕ) (hn : NeZero n) (w : Fin n → ℝ) : Law (ℕ × Fin n) :=
  have : Nonempty (Fin n) := ⟨⟨0, Nat.pos_of_ne_zero hn.out⟩⟩
  Law.pure (0, Classical.choose (Finite.exists_max w))

/-- Exhaustive procedures for every stage. -/
noncomputable def tablePrims (p : ℕ) [Fact p.Prime] (m : ℕ) : Prims p m where
  red f := ⟨Law.pure (RedOut.done (tableList f)), 0, 0⟩
  W10 g := ⟨Law.pure (tableList g), 0, 0⟩
  W01 g := ⟨Law.pure (tableList g), 0, 0⟩
  W11 g := ⟨Law.pure (tableList g), 0, 0⟩
  qs := exactSearch
  uu := Fintype.card (Gd p 1 0) + Fintype.card (Gd p 0 1) + Fintype.card (Gd p 1 1)
  cap := capOf 1 p

theorem tablePrims_spec (hp : 5 ≤ p) : PrimsSpec (tablePrims p m) 1 where
  w10 := table_spec _ (by simp only [tablePrims]; omega)
  w01 := table_spec _ (by simp only [tablePrims]; omega)
  w11 := table_spec _ (by simp only [tablePrims]; omega)
  hC := le_rfl
  qs := by
    intro n hn w hw hpos
    have hex := Classical.choose_spec (Finite.exists_max w)
    refine ⟨?_, ?_⟩
    · show (Law.pure ((0 : ℕ), _) : Law (ℕ × Fin n)).avg (fun z => (z.1 : ℝ)) ≤ _
      simp only [Law.pure, Nat.cast_zero]
      positivity
    · show (Law.pure ((0 : ℕ), _) : Law (ℕ × Fin n)).pr (fun z => w z.2 = 0) = 0
      apply Law.pr_pure_not
      intro h0
      obtain ⟨i, hi⟩ : ∃ i, 0 < w i := by
        by_contra hcon
        push Not at hcon
        have : ∑ i, w i ≤ 0 := Finset.sum_nonpos fun i _ => hcon i
        have hn' : (0 : ℝ) ≤ n := by positivity
        have : (∑ i, w i) / n ≤ 0 := div_nonpos_of_nonpos_of_nonneg this hn'
        linarith
      have := hex i
      simp only at h0
      rw [h0] at this
      linarith [(hw i).1]
  cap := (capOf_bounds 1 le_rfl hp).1

/-- The reduction specification holds for the table. -/
theorem table_red {f : U4 p → (Fin m → Bool)} {H : Subgroup (U4 p)} (hf : Hides f H) :
    9 / 10 ≤ ((tablePrims p m).red f).law.pr (RedCorrect H) := by
  have h : RedCorrect H (RedOut.done (tableList f)) := by
    show Subgroup.closure {x | x ∈ tableList f} = H
    have : {x | x ∈ tableList f} = (H : Set (U4 p)) := by
      ext x
      rw [Set.mem_setOf_eq, mem_tableList, hides_origin hf]
      rfl
    rw [this, Subgroup.closure_eq]
  show 9 / 10 ≤ (Law.pure (RedOut.done (tableList f)) : Law (RedOut p)).pr (RedCorrect H)
  rw [Law.pr_pure_of h]
  norm_num

/-- Concrete instance of the correctness theorem: with the table procedures the algorithm generates `H`
with probability at least `0.76` for every hidden subgroup, for every prime `p ≥ 5`. -/
theorem nonvac_instance (hp : 5 ≤ p) {f : U4 p → (Fin m → Bool)} {H : Subgroup (U4 p)} (hf : Hides f H) :
    76 / 100 ≤ (algLaw (tablePrims p m) f).pr (GoodOut H) :=
  alg_good hp hf (tablePrims_spec hp) (table_red hf)

/-- Without the correctness of the reduction the conclusion fails: a reduction that always reports the empty
list leaves the algorithm with probability `0` of generating `H = U₄` for a constant oracle. -/
theorem fails_without_reduction :
    let P : Prims 5 0 := { tablePrims 5 0 with red := fun _ => ⟨Law.pure (RedOut.done []), 0, 0⟩ }
    let f : U4 5 → (Fin 0 → Bool) := fun _ => fun i => i.elim0
    Hides f ⊤ ∧ (algLaw P f).pr (GoodOut ⊤) = 0 := by
  intro P f
  refine ⟨fun x y => ?_, ?_⟩
  · simp only [Subgroup.mem_top, iff_true]
    funext i; exact i.elim0
  · show (Law.pure [] : Law (List (U4 5))).pr (GoodOut ⊤) = 0
    refine Law.pr_pure_not ?_
    intro h
    have hmem : (⟨1, 0, 0, 0, 0, 0⟩ : U4 5) ∈ Subgroup.closure {x : U4 5 | x ∈ ([] : List (U4 5))} := by
      unfold GoodOut at h
      rw [h]; exact Subgroup.mem_top _
    simp only [List.not_mem_nil, Set.setOf_false, Subgroup.closure_empty, Subgroup.mem_bot] at hmem
    have := congrArg U4.b1 hmem
    exact absurd this (by decide)

end UnitriHSP
