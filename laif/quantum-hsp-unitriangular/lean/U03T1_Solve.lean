import Mathlib
import U03T1_Gd
import U03T1_Model

/-!
# The amplified solver (one-sided check and union of three runs)

Given an injective homomorphism `Ψ : G →* U₄(F_p)` and an oracle `f` hiding `H`, the function
`f ∘ Ψ` hides `Ψ⁻¹(H)`. Three independent runs of a solver for `G`, followed by the test
`f (Ψ y) = f e` on every returned element, return a list of elements of `H ∩ Ψ(G)`
(always) that generates `H ∩ Ψ(G)` with probability at least `26/27`.
-/

namespace UnitriHSP
open U03T1
variable {p : ℕ} [Fact p.Prime] {S : Type}

/-- `g` hides `T` in a group `G`: equal values exactly on left cosets. -/
def HidG {G : Type} [Group G] (g : G → S) (T : Subgroup G) : Prop :=
  ∀ x y, g x = g y ↔ x⁻¹ * y ∈ T

/-- A function hiding `H` composed with a homomorphism hides the preimage. -/
theorem hidG_comap {G : Type} [Group G] {f : U4 p → S} {H : Subgroup (U4 p)} (hf : Hides f H)
    (Ψ : G →* U4 p) : HidG (f ∘ Ψ) (H.comap Ψ) := by
  intro x y
  simp only [Function.comp_apply]
  rw [hf, Subgroup.mem_comap, map_mul, map_inv]

/-- Specification of a solver for the hidden subgroup problem in `G`: with probability at least `2/3`
it outputs at most `uu` elements generating the hidden subgroup. -/
def SolverSpec {G : Type} [Group G] (W : (G → S) → Law (List G)) (uu : ℕ) : Prop :=
  ∀ (g : G → S) (T : Subgroup G), HidG g T →
    2 / 3 ≤ (W g).pr (fun L => L.length ≤ uu ∧ Subgroup.closure {x | x ∈ L} = T)

/-- The elements that pass the one-sided test `f (Ψ y) = f e`. -/
noncomputable def passed {G : Type} (f : U4 p → S) (Ψ : G → U4 p) (uu : ℕ) (L : List G) : List (U4 p) :=
  by classical exact ((L.take uu).map Ψ).filter fun x => decide (f x = f 1)

theorem mem_passed {G : Type} {f : U4 p → S} {Ψ : G → U4 p} {uu : ℕ} {L : List G} {x : U4 p} :
    x ∈ passed f Ψ uu L ↔ (∃ y ∈ L.take uu, Ψ y = x) ∧ f x = f 1 := by
  classical
  unfold passed
  simp only [List.mem_filter, List.mem_map, decide_eq_true_eq]

/-- Soundness (a): every passed element lies in `H ∩ Ψ(G)`. -/
theorem passed_sound {G : Type} [Group G] {f : U4 p → S} {H : Subgroup (U4 p)} (hf : Hides f H)
    (Ψ : G →* U4 p) (uu : ℕ) (L : List G) :
    ∀ x ∈ passed f Ψ uu L, x ∈ H ⊓ Ψ.range := by
  intro x hx
  rw [mem_passed] at hx
  obtain ⟨⟨y, _, rfl⟩, h⟩ := hx
  exact ⟨(hides_origin hf _).mp h, y, rfl⟩

/-- Three independent runs of `W`. -/
noncomputable def run3 {G : Type} (D : Law (List G)) : Law (List G × List G × List G) :=
  (D.bind fun L1 => D.map fun L2 => (L1, L2)).bind fun q => D.map fun L3 => (q.1, q.2, L3)

/-- The solver: three runs of `W` on `f ∘ Ψ`, with the test applied to every returned element. -/
noncomputable def solve {G : Type} [Group G] (W : (G → S) → Law (List G)) (uu : ℕ) (f : U4 p → S)
    (Ψ : G →* U4 p) : Law (List (U4 p)) :=
  (run3 (W (f ∘ Ψ))).map fun t => passed f Ψ uu t.1 ++ passed f Ψ uu t.2.1 ++ passed f Ψ uu t.2.2

theorem pr_run3_none {G : Type} (D : Law (List G)) (P : List G → Prop) :
    (run3 D).pr (fun t => ¬ P t.1 ∧ ¬ P t.2.1 ∧ ¬ P t.2.2) = (D.pr fun L => ¬ P L) ^ 3 := by
  unfold run3
  have h := Law.pr_indep (D.bind fun L1 => D.map fun L2 => (L1, L2)) D
    (fun q => ¬ P q.1 ∧ ¬ P q.2) (fun L => ¬ P L)
  have h2 := Law.pr_indep D D (fun L => ¬ P L) (fun L => ¬ P L)
  rw [show (D.bind fun L1 => D.map fun L2 => (L1, L2)).pr (fun q => ¬ P q.1 ∧ ¬ P q.2) =
    (D.pr fun L => ¬ P L) * (D.pr fun L => ¬ P L) from h2] at h
  rw [pow_succ, pow_two, ← h]
  have e1 : ((D.bind fun L1 => D.map fun L2 => (L1, L2)).bind fun q => D.map fun L3 => (q.1, q.2, L3)).pr
      (fun t => ¬ P t.1 ∧ ¬ P t.2.1 ∧ ¬ P t.2.2) =
      ((D.bind fun L1 => D.map fun L2 => (L1, L2)).bind fun x => D.map fun y => (x, y)).pr
      (fun z => ¬ P z.1.1 ∧ ¬ P z.1.2 ∧ ¬ P z.2) := rfl
  rw [e1]
  exact Law.pr_congr _ fun t => by tauto

/-- A good run: at most `uu` elements generating `T`. -/
def GoodRun {G : Type} [Group G] (uu : ℕ) (T : Subgroup G) (L : List G) : Prop :=
  L.length ≤ uu ∧ Subgroup.closure {x | x ∈ L} = T

/-- Completeness for one good run: all its elements pass and generate `H ∩ Ψ(G)`. -/
theorem passed_good {G : Type} [Group G] {f : U4 p → S} {H : Subgroup (U4 p)} (hf : Hides f H)
    (Ψ : G →* U4 p) (uu : ℕ) {L : List G} (hL : GoodRun uu (H.comap Ψ) L) :
    Subgroup.closure {x | x ∈ passed f Ψ uu L} = H ⊓ Ψ.range := by
  obtain ⟨hlen, hcl⟩ := hL
  have hset : {x | x ∈ passed f Ψ uu L} = Ψ '' {x | x ∈ L} := by
    ext x
    rw [Set.mem_setOf_eq, mem_passed, List.take_of_length_le hlen]
    constructor
    · rintro ⟨⟨y, hy, rfl⟩, _⟩; exact ⟨y, hy, rfl⟩
    · rintro ⟨y, hy, rfl⟩
      refine ⟨⟨y, hy, rfl⟩, ?_⟩
      rw [hides_origin hf]
      have : y ∈ Subgroup.closure {x | x ∈ L} := Subgroup.subset_closure hy
      rw [hcl] at this
      exact this
  rw [hset, ← MonoidHom.map_closure, hcl, Subgroup.map_comap_eq, inf_comm]

/-- Lemma 6: with probability at least `26/27` the passed elements generate `H ∩ Ψ(G)`,
and the passed elements always lie in `H ∩ Ψ(G)`. -/
theorem solve_correct {G : Type} [Group G] {f : U4 p → S} {H : Subgroup (U4 p)} (hf : Hides f H)
    {W : (G → S) → Law (List G)} {uu : ℕ} (hW : SolverSpec W uu) (Ψ : G →* U4 p) :
    26 / 27 ≤ (solve W uu f Ψ).pr (fun P => (∀ x ∈ P, x ∈ H ⊓ Ψ.range) ∧
      Subgroup.closure {x | x ∈ P} = H ⊓ Ψ.range) := by
  set D := W (f ∘ Ψ) with hD
  have hgood : 2 / 3 ≤ D.pr (GoodRun uu (H.comap Ψ)) := hW _ _ (hidG_comap hf Ψ)
  have hnot : (D.pr fun L => ¬ GoodRun uu (H.comap Ψ) L) ≤ 1 / 3 := by
    rw [Law.pr_not]; linarith
  have hnn := Law.pr_nonneg D fun L => ¬ GoodRun uu (H.comap Ψ) L
  have h3 : (run3 D).pr (fun t => ¬ GoodRun uu (H.comap Ψ) t.1 ∧ ¬ GoodRun uu (H.comap Ψ) t.2.1 ∧
      ¬ GoodRun uu (H.comap Ψ) t.2.2) ≤ 1 / 27 := by
    rw [pr_run3_none]
    calc _ ≤ (1 / 3 : ℝ) ^ 3 := pow_le_pow_left₀ hnn hnot 3
      _ = 1 / 27 := by norm_num
  have hor : (run3 D).pr (fun t => GoodRun uu (H.comap Ψ) t.1 ∨ GoodRun uu (H.comap Ψ) t.2.1 ∨
      GoodRun uu (H.comap Ψ) t.2.2) ≥ 26 / 27 := by
    have := Law.pr_not (run3 D) (fun t => GoodRun uu (H.comap Ψ) t.1 ∨ GoodRun uu (H.comap Ψ) t.2.1 ∨
      GoodRun uu (H.comap Ψ) t.2.2)
    have e : (run3 D).pr (fun t => ¬ (GoodRun uu (H.comap Ψ) t.1 ∨ GoodRun uu (H.comap Ψ) t.2.1 ∨
      GoodRun uu (H.comap Ψ) t.2.2)) = (run3 D).pr (fun t => ¬ GoodRun uu (H.comap Ψ) t.1 ∧
        ¬ GoodRun uu (H.comap Ψ) t.2.1 ∧ ¬ GoodRun uu (H.comap Ψ) t.2.2) :=
      Law.pr_congr _ fun t => by tauto
    linarith
  unfold solve
  refine hor.trans ?_
  have hmap : ∀ (E : List (U4 p) → Prop),
      ((run3 D).map fun t => passed f Ψ uu t.1 ++ passed f Ψ uu t.2.1 ++ passed f Ψ uu t.2.2).pr E =
      (run3 D).pr (fun t => E (passed f Ψ uu t.1 ++ passed f Ψ uu t.2.1 ++ passed f Ψ uu t.2.2)) :=
    fun E => rfl
  rw [hmap]
  refine Law.pr_mono _ ?_
  intro t ht
  refine ⟨?_, ?_⟩
  · intro x hx
    simp only [List.mem_append] at hx
    rcases hx with (hx | hx) | hx
    · exact passed_sound hf Ψ uu _ x hx
    · exact passed_sound hf Ψ uu _ x hx
    · exact passed_sound hf Ψ uu _ x hx
  · apply le_antisymm
    · rw [Subgroup.closure_le]
      intro x hx
      simp only [List.mem_append, SetLike.mem_coe, Set.mem_setOf_eq] at hx ⊢
      rcases hx with (hx | hx) | hx
      · exact passed_sound hf Ψ uu _ x hx
      · exact passed_sound hf Ψ uu _ x hx
      · exact passed_sound hf Ψ uu _ x hx
    · rcases ht with ht | ht | ht
      · rw [← passed_good hf Ψ uu ht]
        exact Subgroup.closure_mono fun x hx => by simp only [Set.mem_setOf_eq, List.mem_append] at hx ⊢; tauto
      · rw [← passed_good hf Ψ uu ht]
        exact Subgroup.closure_mono fun x hx => by simp only [Set.mem_setOf_eq, List.mem_append] at hx ⊢; tauto
      · rw [← passed_good hf Ψ uu ht]
        exact Subgroup.closure_mono fun x hx => by simp only [Set.mem_setOf_eq, List.mem_append] at hx ⊢; tauto

end UnitriHSP
