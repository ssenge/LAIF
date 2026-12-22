import WMNP.Membership
import WMNP.Hardness

/-!
# Weight matching with two hidden layers and 0/1 weights is NP-complete
-/

namespace WeightMatching

open PEqualNP.Library

/-- Composition of polynomial-time reductions. -/
theorem polyTimeReducible_trans {L₁ L₂ L₃ : Language Bool} (h₁ : PolyTimeReducible L₁ L₂)
    (h₂ : PolyTimeReducible L₂ L₃) : PolyTimeReducible L₁ L₃ := by
  obtain ⟨f, hf, hf'⟩ := h₁
  obtain ⟨g, hg, hg'⟩ := h₂
  exact ⟨fun x => g (f x), pt_comp hf hg, fun x => (hf' x).trans (hg' (f x))⟩

/-- **NP-completeness.** The hypothesis is the classical NP-hardness of the balanced biclique problem (Garey and
Johnson 1979, problem GT24). -/
theorem weightMatching_npComplete (hGT24 : NPHard BicliqueLang) : NPComplete WMLang :=
  ⟨wmLang_mem_NP, fun L hL => polyTimeReducible_trans (hGT24 L hL) biclique_reducible⟩

/-- Content: the language is neither empty nor everything. -/
theorem wmLang_nontrivial : (∃ x, x ∈ WMLang) ∧ ∃ x, x ∉ WMLang := by
  refine ⟨⟨_, ⟨⟨0, 0, 0, 0, fun a => a.elim0, fun a => a.elim0, fun a => a.elim0, fun a => a.elim0,
    fun a => a.elim0, fun a => a.elim0⟩, rfl, ?_⟩⟩, ⟨[], ?_⟩⟩
  · exact ⟨1, 1, Nat.zero_le _⟩
  · rintro ⟨I, hI, -⟩
    have h := congrArg List.length hI
    simp [WM01.enc, unary] at h

/-- Content of the hypothesis: the balanced biclique problem has a yes-instance and a no-instance. -/
theorem biclique_nontrivial : (∃ J : Bip, J.Holds) ∧ ∃ J : Bip, ¬ J.Holds := by
  refine ⟨⟨⟨1, 1, 1, fun _ _ => true⟩, Finset.univ, Finset.univ, rfl, rfl, fun _ _ _ _ => rfl⟩,
    ⟨⟨0, 0, 1, fun a => a.elim0⟩, ?_⟩⟩
  rintro ⟨S, T, hS, -⟩
  have h : S.card ≤ 0 := (Finset.card_le_univ S).trans (Fintype.card_fin 0).le
  have hS' : S.card = 1 := hS
  omega

end WeightMatching
