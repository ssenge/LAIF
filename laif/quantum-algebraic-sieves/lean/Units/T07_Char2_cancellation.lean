import Targets.Common

/-!
# T07: cancellation in characteristic two

(1) A finite sum whose terms are paired by a fixed-point-free involution that preserves the term
vanishes in a commutative ring in which `2 = 0`.
(2) For `k = m + 2` vertices, a symmetric edge weight `W` and vertex weights `x`, the sum over all
injective maps `f : Fin (m + 2) ↪ V` (paths with `k` vertices, with start vertex included in the
sum) of `∏ x (f i) ∏ W (f i) (f (i+1))` vanishes in characteristic two, since reversal pairs each
path with a different path of the same weight.  This is the statement that the sum over all start
vertices vanishes.  Proof: README, paragraph "k-path" (last
sentence).
-/

namespace Targets

open Finset

theorem char2_involution_sum_zero {α F : Type*} [Fintype α] [CommRing F] (h2 : (2 : F) = 0)
    (σ : α → α) (hσ : ∀ x, σ (σ x) = x) (hne : ∀ x, σ x ≠ x) (w : α → F)
    (hw : ∀ x, w (σ x) = w x) : ∑ x, w x = 0 := by
  classical
  refine Finset.sum_involution (fun x _ => σ x) ?_ ?_ ?_ ?_
  · intro a _
    rw [hw a, ← two_mul, h2, zero_mul]
  · intro a _ _
    exact hne a
  · intro a _
    exact Finset.mem_univ _
  · intro a _
    exact hσ a

theorem kpath_all_starts_vanish {V F : Type*} [Fintype V] [DecidableEq V] [CommRing F]
    (h2 : (2 : F) = 0) (m : ℕ) (W : V → V → F) (hW : ∀ u v, W u v = W v u) (x : V → F) :
    ∑ f : Fin (m + 2) ↪ V,
        ((∏ i : Fin (m + 2), x (f i)) * ∏ i : Fin (m + 1), W (f i.castSucc) (f i.succ)) = 0 := by
  classical
  let rv : (Fin (m + 2) ↪ V) → (Fin (m + 2) ↪ V) := fun f => Fin.revPerm.toEmbedding.trans f
  have hrr : ∀ f, rv (rv f) = f := by
    intro f; ext i; simp [rv]
  have hne : ∀ f, rv f ≠ f := by
    intro f hf
    have := congrArg (fun g : Fin (m + 2) ↪ V => g 0) hf
    have h0 : f (Fin.rev 0) = f 0 := this
    have := f.injective h0
    have h3 := congrArg Fin.val this
    simp [Fin.val_rev] at h3
  refine char2_involution_sum_zero h2 rv hrr hne _ ?_
  intro f
  have e1 : (∏ i : Fin (m + 2), x (rv f i)) = ∏ i : Fin (m + 2), x (f i) := by
    simp only [rv, Function.Embedding.trans_apply, Equiv.coe_toEmbedding, Fin.revPerm_apply]
    exact Equiv.prod_comp Fin.revPerm (fun i => x (f i))
  have e2 : (∏ i : Fin (m + 1), W (rv f i.castSucc) (rv f i.succ)) =
      ∏ i : Fin (m + 1), W (f i.castSucc) (f i.succ) := by
    simp only [rv, Function.Embedding.trans_apply, Equiv.coe_toEmbedding, Fin.revPerm_apply]
    rw [← Equiv.prod_comp Fin.revPerm (fun i : Fin (m + 1) => W (f i.castSucc) (f i.succ))]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [hW]
    simp [Fin.rev_castSucc, Fin.rev_succ]
  rw [e1, e2]

/-- Non-vacuity: `V = Fin 3`, `F = ZMod 2`, all weights `1`, `m = 0`: the six injective maps
`Fin 2 ↪ Fin 3` give `6 = 0`; over `ℚ` the same sum is `6 ≠ 0`, so the characteristic is needed. -/
theorem kpath_all_starts_vanish_content :
    (∑ f : Fin 2 ↪ Fin 3, ((∏ i : Fin 2, (1 : ZMod 2)) * ∏ i : Fin 1, (1 : ZMod 2)) = 0) ∧
      (∑ f : Fin 2 ↪ Fin 3, ((∏ i : Fin 2, (1 : ℚ)) * ∏ i : Fin 1, (1 : ℚ)) = 6) := by
  constructor <;> simp [Finset.sum_const, Fintype.card_embedding_eq] <;> decide

end Targets
