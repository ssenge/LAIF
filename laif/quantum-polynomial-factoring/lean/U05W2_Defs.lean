import Mathlib
import U05C2_Main
import U05CM_Content

/-!
# The distinct-degree premise in the range of its source

The cost statement for the distinct-degree factorization is used only for `B` at most a fixed power of `n`.
Here it is restated in that range, and the restriction of the cost function `Cddf` to that range is shown to
satisfy the original premise.
-/

namespace U05C2
open Filter Topology

/-- [2, Theorem 4.8] in the range in which it is stated: for a monic squarefree `w` of degree `d ≤ n` whose
irreducible degrees divide an integer `P < 2 ^ B`, the distinct-degree factorization costs `Õ(d B) poly(log q)`,
where the factor hidden by `Õ` is `n ^ o(1)` for `B ≤ n ^ C`, for each fixed `C`. -/
def DdfBoundPoly (P : Prims) : Prop :=
  (∀ C : ℕ, ∃ U : ℕ → ℝ → ℝ, Bnd 0 U ∧ ∀ n d B : ℕ, ∀ L : ℝ, 1 ≤ d → d ≤ n → 1 ≤ B → B ≤ n ^ C → 2 ≤ L →
      0 ≤ P.Cddf d n B L ∧ P.Cddf d n B L ≤ d * B * U n L) ∧ 0 < P.pc2 ∧ P.pc2 ≤ 1

/-- The cited cost statements, with the distinct-degree premise in the range `B ≤ n ^ C`. -/
structure CitedPoly (P : Prims) : Prop where
  arith : ArithBound P
  frob : FrobPowerBound P
  multi : MultipointBound P
  ddf : DdfBoundPoly P
  order : OrderBound P
  step : StepBound P
  facord : FactorOrderBound P
  sqedf : SqEdfBound P
  fallback : FallbackBound P

theorem ddfBoundPoly_of_ddfBound {P : Prims} (h : DdfBound P) : DdfBoundPoly P := by
  obtain ⟨⟨U, hU, hd⟩, h1, h2⟩ := h
  exact ⟨fun _ => ⟨U, hU, fun n d B L a b c _ e => hd n d B L a b c e⟩, h1, h2⟩

theorem citedPoly_of_cited {P : Prims} (h : Cited P) : CitedPoly P :=
  ⟨h.arith, h.frob, h.multi, ddfBoundPoly_of_ddfBound h.ddf, h.order, h.step, h.facord, h.sqedf, h.fallback⟩

/-- The cost function with the distinct-degree cost set to zero outside `B ≤ n ^ C`. -/
def restrictP (P : Prims) (C : ℕ) : Prims :=
  { P with Cddf := fun d n B L => if B ≤ n ^ C then P.Cddf d n B L else 0 }

theorem cited_restrict {P : Prims} (h : CitedPoly P) (C : ℕ) : Cited (restrictP P C) := by
  obtain ⟨hU, h1, h2⟩ := h.ddf
  obtain ⟨U, hUb, hd⟩ := hU C
  refine ⟨h.arith, h.frob, h.multi, ⟨⟨U, hUb, ?_⟩, h1, h2⟩, h.order, h.step, h.facord, h.sqedf, h.fallback⟩
  intro n d B L hd1 hdn hB hL
  simp only [restrictP]
  split_ifs with hc
  · exact hd n d B L hd1 hdn hB hc hL
  · have : 0 ≤ U n L := hUb.nonneg (by omega) hL
    refine ⟨le_rfl, ?_⟩
    have : (0 : ℝ) ≤ d * B * U n L := by positivity
    simpa using this

/-- Zero costs satisfy the premises in the restricted range. -/
theorem citedPoly_zero : CitedPoly P0 := citedPoly_of_cited cited_zero

/-- A cost with `Cddf d n B L = 2 ^ B` and success probability `1`, all else zero. -/
def Pexp : Prims := { P0 with Cddf := fun _ _ B _ => (2 : ℝ) ^ B }

end U05C2
