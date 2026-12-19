import Mathlib
import U11E_Main
import U11Q_Main
import U11AD_Dec
import U11G_Main
import U11N2_Iface

/-!
# Fact 2.3(b) in the slot norm and Lemma 21.3(e) for the decoder test

The error law of a decoder model whose error vectors satisfy the moment bound has tail mass at
most `f₀/10` above `d₀` in the maximum slot norm, and every slot segment that comes from a smooth
slot model is decodable.
-/

noncomputable section

open Real

namespace U11N2

/-- Adapter: if each slot norm of the state `v` is at most the slot norm of `x` in the matching slot
(`S = N/2`), then `tn v ≤ tripleNorm N Sl x`. -/
lemma tn_le_tripleNorm {S N d : ℕ} [NeZero S] {F E : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] (hS : S = N / 2)
    (Sl : Fin (N / 2) → U11E.Slot E d) (v : Fin S → F) (x : E)
    (h : ∀ j : Fin S, ‖v j‖ ≤ √(U11E.slotSq N (Sl (Fin.cast hS j)) x)) :
    U11Q.tn v ≤ U11E.tripleNorm N Sl x := by
  rw [U11Q.tn_le_iff]
  intro j
  refine (h j).trans ?_
  exact le_ciSup (f := fun k : Fin (N / 2) => √(U11E.slotSq N (Sl k) x))
    (Set.finite_range _).bddAbove (Fin.cast hS j)

/-- **Fact 2.3(b) in the slot norm.**  Let `x e` be the error vectors of the model `M` in `E`, with
`tn (M.ev e) ≤ tripleNorm N Sl (x e)` (the slot norms of the model state are bounded by the slot
norms of the error vector), and let the finite law `M.ν` satisfy the moment bound `Fact23c` at
the width `s = d₀/(C₁ n^(1/2) κ)`.  Then the error exceeds `d₀` in the slot norm with probability
at most `f₀/10`. -/
theorem fact23b_of_slot_concentration {S : ℕ} {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NeZero S] (M : U11Q.DecoderModel S F) {E : Type} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (x : M.Err → E)
    (N d : ℕ) (hN : 2 ≤ N) (hd : 1 ≤ d) (C1 κ f0 d0 s : ℝ) (hC1 : 2 ≤ C1) (hκ : 1 ≤ κ)
    (hf0 : 0 < f0) (hf1 : f0 ≤ 1) (hd0 : 0 < d0)
    (hk : Real.log (40 * N / f0) ≤ κ ^ 2) (hs : s = d0 / (C1 * √((N * d : ℕ) : ℝ) * κ))
    (Sl : Fin (N / 2) → U11E.Slot E d)
    (hev : ∀ e, U11Q.tn (M.ev e) ≤ U11E.tripleNorm N Sl (x e))
    (hF : U11E.Fact23c M.ν x s) :
    M.Fact23b d0 (f0 / 10) := by
  have h := U11E.slot_concentration M.ν M.ν_nonneg x N d hN hd C1 κ f0 d0 s hC1 hκ hf0 hf1 hd0 hk
    hs Sl hF
  refine le_trans (le_trans (le_of_eq ?_) (U11E.prob_mono M.ν M.ν_nonneg
    (A := fun e => d0 < U11Q.tn (M.ev e)) (B := fun ω => d0 < U11E.tripleNorm N Sl (x ω))
    (fun e he => lt_of_lt_of_le he (hev e)))) h
  unfold U11E.prob U11Q.ind
  exact Finset.sum_congr rfl fun e _ => by split_ifs <;> simp

/-- The same, in the interface form. -/
theorem I_Fact23b_of_slot_concentration {S : ℕ} {F : Type} [NormedAddCommGroup F]
    [NormedSpace ℝ F] [NeZero S] (M : U11Q.DecoderModel S F) {E : Type} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (x : M.Err → E)
    (N d : ℕ) (hN : 2 ≤ N) (hd : 1 ≤ d) (C1 κ f0 d0 s : ℝ) (hC1 : 2 ≤ C1) (hκ : 1 ≤ κ)
    (hf0 : 0 < f0) (hf1 : f0 ≤ 1) (hd0 : 0 < d0)
    (hk : Real.log (40 * N / f0) ≤ κ ^ 2) (hs : s = d0 / (C1 * √((N * d : ℕ) : ℝ) * κ))
    (Sl : Fin (N / 2) → U11E.Slot E d)
    (hev : ∀ e, U11Q.tn (M.ev e) ≤ U11E.tripleNorm N Sl (x e))
    (hF : U11E.Fact23c M.ν x s) :
    I_Fact23b M d0 (f0 / 10) :=
  fact23b_of_slot_concentration M x N d hN hd C1 κ f0 d0 s hC1 hκ hf0 hf1 hd0 hk hs Sl hev hF

/-! ### Lemma 21.3(e) -/

/-- One segment: the data of a slot model that satisfies the hypotheses of step 5(e) give the
single-slot decodability for the invariants `(M.Θ, (N/2)^{1/2} P A)` and the offset
`(N/2)^{1/2} P P u₀`. -/
theorem dec_of_5e {n N : ℕ} (M : U11G.SlotModel n N) {ϖ C m' ε' : ℝ} (hn : 16 ≤ n)
    (h2N : 2 * N ≤ n) (hN : 2 ≤ N) (hϖ : 0 < ϖ) (hC : 12 ≤ C) (hm' : 0 < m') (hε0 : 0 < ε')
    (hε' : ε' ≤ ϖ / (C * n ^ 3 * m' * U11G.hh N))
    (hb : M.Prop209b m' ε') (hc : M.Prop209c m' ε') (hsm : M.Smooth) (hspan : M.spanX = ⊤)
    (hgap : ϖ ≤ |M.lnF0 (U11G.hh N) - M.lnF0 0|) :
    U11D.Dec (U11G.theta0 N ϖ) M.Θ (U11AD.slotEmb M M.A) (U11AD.slotEmb M (M.Pi M.u0)) :=
  (U11AD.decodable_iff_dec M ϖ).1
    (U11G.SlotModel.lemma5e M hn h2N hN hϖ hC hm' hε0 hε' hb hc hsm hspan hgap)

/-- **Lemma 21.3(e) from step 5(e).**  The segments are indexed by `(i, j, u)`, with offsets `u` in
the state space `Fin S → ℝ^n`.  Suppose the numeric conditions of step 5(e) hold, and that every
segment with `tn u ≤ 1` is the slot segment of a smooth slot model that satisfies the two
propositions of step 5(e) (`hmatch`): its invariants are `Θ = M.Θ` and `A = (N/2)^{1/2} P_i A_i`,
and the `j`-th slot of `u` is the offset `(N/2)^{1/2} P_i P_i ū₀`.  Then every such segment is
decodable at the threshold `θ₀ = (ϖ/(2h))²`. -/
theorem lemma213e_of_5e {n N S : ℕ} [NeZero S] {ϖ C m' ε' : ℝ} (hn : 16 ≤ n) (h2N : 2 * N ≤ n)
    (hN : 2 ≤ N) (hϖ : 0 < ϖ) (hC : 12 ≤ C) (hm' : 0 < m') (hε0 : 0 < ε')
    (hε' : ε' ≤ ϖ / (C * n ^ 3 * m' * U11G.hh N))
    (Θs : ℕ → Fin S → (Fin S → U11G.VS n) → ℝ) (As : ℕ → Fin S → (Fin S → U11G.VS n) → U11G.VS n)
    (hmatch : ∀ (i : ℕ) (j : Fin S) (u : Fin S → U11G.VS n), U11Q.tn u ≤ 1 →
      ∃ M : U11G.SlotModel n N, M.Prop209b m' ε' ∧ M.Prop209c m' ε' ∧ M.Smooth ∧
        M.spanX = ⊤ ∧ ϖ ≤ |M.lnF0 (U11G.hh N) - M.lnF0 0| ∧
        Θs i j u = M.Θ ∧ As i j u = U11AD.slotEmb M M.A ∧
        u j = U11AD.slotEmb M (M.Pi M.u0)) :
    U11Q.Lemma213e (U11G.theta0 N ϖ) Θs As := by
  intro i j u hu
  obtain ⟨M, hb, hc, hsm, hspan, hgap, hΘ, hA, hu0⟩ := hmatch i j u hu
  rw [U11AD.dec_Q_iff_D, hΘ, hA, hu0]
  exact dec_of_5e M hn h2N hN hϖ hC hm' hε0 hε' hb hc hsm hspan hgap

theorem I_Lemma213e_of_5e {n N S : ℕ} [NeZero S] {ϖ C m' ε' : ℝ} (hn : 16 ≤ n)
    (h2N : 2 * N ≤ n) (hN : 2 ≤ N) (hϖ : 0 < ϖ) (hC : 12 ≤ C) (hm' : 0 < m') (hε0 : 0 < ε')
    (hε' : ε' ≤ ϖ / (C * n ^ 3 * m' * U11G.hh N))
    (Θs : ℕ → Fin S → (Fin S → U11G.VS n) → ℝ) (As : ℕ → Fin S → (Fin S → U11G.VS n) → U11G.VS n)
    (hmatch : ∀ (i : ℕ) (j : Fin S) (u : Fin S → U11G.VS n), U11Q.tn u ≤ 1 →
      ∃ M : U11G.SlotModel n N, M.Prop209b m' ε' ∧ M.Prop209c m' ε' ∧ M.Smooth ∧
        M.spanX = ⊤ ∧ ϖ ≤ |M.lnF0 (U11G.hh N) - M.lnF0 0| ∧
        Θs i j u = M.Θ ∧ As i j u = U11AD.slotEmb M M.A ∧
        u j = U11AD.slotEmb M (M.Pi M.u0)) :
    I_Lemma213e (U11G.theta0 N ϖ) Θs As :=
  lemma213e_of_5e hn h2N hN hϖ hC hm' hε0 hε' Θs As hmatch

end U11N2
