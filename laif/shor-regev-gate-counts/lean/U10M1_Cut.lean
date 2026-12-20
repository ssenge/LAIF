import Mathlib
import U10C4_Code
import U10C4_Flow

/-!
# The cut bound for one-bit network codes

For a graph `G` and pairs `(s j, t j)`, a vertex set `S` separates the pair `j` when exactly one of
`s j`, `t j` lies in `S`.  A one-bit network code needs at least as many edges across `S` as there
are separated pairs.
-/

set_option linter.unusedSectionVars false

namespace U10M1

open Finset

variable {V J : Type} [Fintype V] [DecidableEq V] [Fintype J] [DecidableEq J]

/-- The number of pairs separated by `S`. -/
def sepPairs (G : SimpleGraph V) (s t : J → V) (S : Finset V) : ℕ :=
  (univ.filter fun j => (s j ∈ S ∧ t j ∉ S) ∨ (s j ∉ S ∧ t j ∈ S)).card

/-- The number of edges of `G` with exactly one endpoint in `S`, counted from the side of `S`. -/
def edgeCut (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) : ℕ :=
  (univ.filter fun e : V × V => e.1 ∈ S ∧ e.2 ∉ S ∧ G.Adj e.1 e.2).card

open Classical

/-- Messages on arcs outside `S` are determined by the source bits of the pairs not leaving `S`
and the messages on the arcs from `S` to its complement. -/
lemma msg_eq {G : SimpleGraph V} {s t : J → V} (c : U10C4.BitCode G s t)
    (hs : Function.Injective s) (S : Finset V) (A A' : J → Bool)
    (hA : ∀ j, ¬ (s j ∈ S ∧ t j ∉ S) → A j = A' j)
    (hm : ∀ u v, u ∈ S → v ∉ S → c.arc u v → c.msg A u v = c.msg A' u v) :
    ∀ n u v, c.rank u = n → u ∉ S → c.arc u v → c.msg A u v = c.msg A' u v := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro u v hn hu huv
    rw [c.msg_spec A u v huv, c.msg_spec A' u v huv]
    have hsrc : U10C4.srcBit s A u = U10C4.srcBit s A' u := by
      by_cases h : ∃ j, s j = u
      · obtain ⟨j, rfl⟩ := h
        rw [U10C4.srcBit_eq s hs, U10C4.srcBit_eq s hs]
        exact hA j (fun h' => hu h'.1)
      · unfold U10C4.srcBit
        rw [dif_neg h, dif_neg h]
    rw [hsrc]
    refine congrArg (fun x => c.f u v x _) (funext fun w => ?_)
    by_cases hw : c.arc w u
    · simp only [hw, if_true]
      by_cases hwS : w ∈ S
      · exact hm w u hwS hu hw
      · exact ih (c.rank w) (hn ▸ c.arc_rank w u hw) w u rfl hwS hw
    · simp [hw]

/-- Arcs leaving `S`. -/
noncomputable def outArcs {G : SimpleGraph V} {s t : J → V} (c : U10C4.BitCode G s t) (S : Finset V) :
    Finset (V × V) :=
  univ.filter fun e : V × V => e.1 ∈ S ∧ e.2 ∉ S ∧ c.arc e.1 e.2

/-- The pairs leaving `S` are at most as many as the arcs leaving `S`. -/
lemma pairs_le_arcs {G : SimpleGraph V} {s t : J → V} (c : U10C4.BitCode G s t)
    (hs : Function.Injective s) (S : Finset V) :
    (univ.filter fun j => s j ∈ S ∧ t j ∉ S).card ≤ (outArcs c S).card := by
  set P : Finset J := univ.filter fun j => s j ∈ S ∧ t j ∉ S with hP
  set T := outArcs c S with hT
  let ext : (P → Bool) → J → Bool := fun x j => if h : j ∈ P then x ⟨j, h⟩ else false
  let φ : (P → Bool) → (T → Bool) := fun x e => c.msg (ext x) e.1.1 e.1.2
  have hinj : Function.Injective φ := by
    intro x x' hxx
    have hT' : ∀ u v, u ∈ S → v ∉ S → c.arc u v → c.msg (ext x) u v = c.msg (ext x') u v := by
      intro u v hu hv huv
      exact congrFun hxx ⟨(u, v), by simp [hT, outArcs, hu, hv, huv]⟩
    have hA : ∀ j, ¬ (s j ∈ S ∧ t j ∉ S) → ext x j = ext x' j := by
      intro j hj
      have : j ∉ P := by simpa [hP] using hj
      simp [ext, this]
    have key := msg_eq c hs S (ext x) (ext x') hA hT'
    funext ⟨j, hj⟩
    have hjP := hj
    simp only [hP, mem_filter, mem_univ, true_and] at hjP
    have h1 := c.dec_correct (ext x) j
    have h2 := c.dec_correct (ext x') j
    have : (fun w => if c.arc w (t j) then c.msg (ext x) w (t j) else false) =
        (fun w => if c.arc w (t j) then c.msg (ext x') w (t j) else false) := by
      funext w
      by_cases hw : c.arc w (t j)
      · simp only [hw, if_true]
        by_cases hwS : w ∈ S
        · exact hT' w (t j) hwS hjP.2 hw
        · exact key _ w (t j) rfl hwS hw
      · simp [hw]
    rw [this] at h1
    have e : ext x j = ext x' j := h1.symm.trans h2
    simpa [ext, hj] using e
  have hc := Fintype.card_le_of_injective φ hinj
  simp only [Fintype.card_fun, Fintype.card_bool, Fintype.card_coe] at hc
  exact (Nat.pow_le_pow_iff_right (by norm_num)).1 hc

/-- Used arcs and their reverses are disjoint, so crossing arcs are at most the crossing edges. -/
lemma arcs_le_edgeCut {G : SimpleGraph V} [DecidableRel G.Adj] {s t : J → V}
    (c : U10C4.BitCode G s t) (S : Finset V) :
    (outArcs c S).card + (outArcs c Sᶜ).card ≤ edgeCut G S := by
  have hmap : (outArcs c Sᶜ).card = ((outArcs c Sᶜ).image Prod.swap).card :=
    (Finset.card_image_of_injective _ Prod.swap_injective).symm
  rw [hmap, ← Finset.card_union_of_disjoint]
  · refine Finset.card_le_card fun e he => ?_
    simp only [mem_union, mem_image, outArcs, mem_filter, mem_univ, true_and, mem_compl] at he
    simp only [edgeCut, mem_filter, mem_univ, true_and]
    rcases he with ⟨h1, h2, h3⟩ | ⟨e', ⟨h1, h2, h3⟩, rfl⟩
    · exact ⟨h1, h2, c.arc_adj _ _ h3⟩
    · simp only [Prod.fst_swap, Prod.snd_swap]
      exact ⟨not_not.1 h2, h1, (c.arc_adj _ _ h3).symm⟩
  · rw [Finset.disjoint_left]
    intro e he he'
    simp only [mem_image, outArcs, mem_filter, mem_univ, true_and, mem_compl] at he he'
    obtain ⟨e', ⟨_, _, h3⟩, rfl⟩ := he'
    obtain ⟨_, _, h4⟩ := he
    have := c.arc_rank _ _ h3
    have := c.arc_rank _ _ h4
    simp only [Prod.fst_swap, Prod.snd_swap] at *
    omega

/-- The cut bound: a one-bit network code with distinct sources needs, across every vertex set,
at least as many edges as there are separated pairs. -/
theorem bitCode_cut {G : SimpleGraph V} [DecidableRel G.Adj] {s t : J → V}
    (c : U10C4.BitCode G s t) (hs : Function.Injective s) (S : Finset V) :
    sepPairs G s t S ≤ edgeCut G S := by
  have h1 := pairs_le_arcs c hs S
  have h2 := pairs_le_arcs c hs Sᶜ
  have h3 := arcs_le_edgeCut c S
  have hsplit : sepPairs G s t S =
      (univ.filter fun j => s j ∈ S ∧ t j ∉ S).card +
      (univ.filter fun j => s j ∈ Sᶜ ∧ t j ∉ Sᶜ).card := by
    unfold sepPairs
    rw [← Finset.card_union_of_disjoint]
    · congr 1
      ext j
      simp only [mem_filter, mem_univ, true_and, mem_union, mem_compl, not_not]
    · rw [Finset.disjoint_left]
      intro j hj hj'
      simp only [mem_filter, mem_univ, true_and, mem_compl, not_not] at hj hj'
      tauto
  omega

end U10M1
