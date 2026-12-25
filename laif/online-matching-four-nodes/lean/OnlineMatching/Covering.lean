import Mathlib

/-!
# The covering lemma (weak duality for adversary trees)

Setting. `E` is a finite set of *tree nodes* (an edge sequence is a node; the algorithm's value `x e ≥ 0` is
the weight it assigns to the newest edge after the prefix `e`). `S` is a finite set of *stopping points* and
`P s e` says that node `e` lies on the path of the stopping point `s`. `K` is a finite family of
*capacity inequalities* and `C k e` says that node `e` occurs in the k-th one, which reads
`∑ e with C k e, x e ≤ 1` (the load of one vertex along one branch).

If every node is covered, i.e. the total weight of the stops below it is at most the total multiplicity of the
capacity inequalities containing it, then `c * ∑ w s * opt s ≤ ∑ μ k`.
-/

namespace OnlineMatching

open Finset
open Classical

variable {S K E : Type*} [Fintype S] [Fintype K] [Fintype E]

/-- Weak duality for a covering design. -/
theorem covering_lemma (x : E → ℝ) (hx : ∀ e, 0 ≤ x e)
    (c : ℝ) (opt w : S → ℝ) (μ : K → ℝ)
    (P : S → E → Prop) (C : K → E → Prop)
    (hw : ∀ s, 0 ≤ w s) (hμ : ∀ k, 0 ≤ μ k)
    (hcomp : ∀ s, c * opt s ≤ ∑ e, if P s e then x e else 0)
    (hcap : ∀ k, ∑ e, (if C k e then x e else 0) ≤ 1)
    (hcover : ∀ e, ∑ s, (if P s e then w s else 0) ≤ ∑ k, (if C k e then μ k else 0)) :
    c * ∑ s, w s * opt s ≤ ∑ k, μ k := by
  have h1 : ∑ s, w s * ∑ e, (if P s e then x e else 0)
      = ∑ e, x e * ∑ s, (if P s e then w s else 0) := by
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun e _ => Finset.sum_congr rfl fun s _ => ?_
    split_ifs <;> simp [mul_comm]
  have h2 : ∑ e, x e * ∑ k, (if C k e then μ k else 0)
      = ∑ k, μ k * ∑ e, (if C k e then x e else 0) := by
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun e _ => ?_
    split_ifs <;> simp [mul_comm]
  calc c * ∑ s, w s * opt s
      = ∑ s, w s * (c * opt s) := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun s _ => by ring
    _ ≤ ∑ s, w s * ∑ e, (if P s e then x e else 0) :=
        Finset.sum_le_sum fun s _ => mul_le_mul_of_nonneg_left (hcomp s) (hw s)
    _ = ∑ e, x e * ∑ s, (if P s e then w s else 0) := h1
    _ ≤ ∑ e, x e * ∑ k, (if C k e then μ k else 0) :=
        Finset.sum_le_sum fun e _ => mul_le_mul_of_nonneg_left (hcover e) (hx e)
    _ = ∑ k, μ k * ∑ e, (if C k e then x e else 0) := h2
    _ ≤ ∑ k, μ k * 1 :=
        Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left (hcap k) (hμ k)
    _ = ∑ k, μ k := by simp

end OnlineMatching
