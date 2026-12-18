import Mathlib
import PolyFactorMain
import U05V_Blocks
import U05V_Special
import U05V_Cost

/-!
# Instances

`S = {0, 1, 2}`, `T = {0, 2, 4}` (`s j = j`, `t l = 2 l`, `a = b = 3`) in the ring `ℤ` with
`r u = u`; the diagonal pairs are `(0, 0)` and `(2, 2)`.
-/

namespace U05V
open Polynomial Finset
open scoped Classical

/-- The enumeration of `S = {0, 1, 2}`. -/
def sEx : ℕ → ℕ := fun j => j
/-- The enumeration of `T = {0, 2, 4}`. -/
def tEx : ℕ → ℕ := fun l => 2 * l
/-- The function `r u = u` in `ℤ`. -/
def rEx : ℕ → ℤ := fun u => (u : ℤ)

theorem tEx_inj : Set.InjOn tEx (Set.Iio 3) := by
  intro x _ y _ h; simp [tEx] at h; omega

/-- Interval `[1, 7]` with `a = 3`: `a0 = 1, a1 = 0, b0 = 1, b1 = 2`. -/
theorem content_D : D rEx sEx tEx 3 1 7 = 48 := by
  have : Icc 1 7 = {1, 2, 3, 4, 5, 6, 7} := by ext x; simp; omega
  unfold D
  rw [this]
  simp [Finset.prod_insert, gElt, rEx, sEx, tEx]

theorem content_left : leftPart rEx sEx tEx 3 1 = 2 := by
  have : Ico (1 % 3) 3 = {1, 2} := by ext x; simp; omega
  unfold leftPart
  rw [show 1 % 3 = 1 from rfl, show 1 / 3 = 0 from rfl] at *
  simp [this, gElt, rEx, sEx, tEx]

theorem content_right : rightPart rEx sEx tEx 3 7 = 12 := by
  unfold rightPart
  simp [Finset.prod_range_succ, gElt, rEx, sEx, tEx]

theorem content_mid : middlePart rEx sEx tEx 3 0 2 = 2 := by
  have h : Ioo 0 2 = {1} := by ext x; simp; omega
  unfold middlePart midEval midPoly
  simp [Finset.prod_range_succ, h, rEx, sEx, tEx]

/-- The three parts multiply to the interval product, numerically. -/
theorem content_blocks :
    D rEx sEx tEx 3 1 7 = leftPart rEx sEx tEx 3 1 * middlePart rEx sEx tEx 3 (1 / 3) (7 / 3) *
      rightPart rEx sEx tEx 3 7 := by
  have h1 : (1 : ℕ) / 3 = 0 := rfl
  have h2 : (7 : ℕ) / 3 = 2 := rfl
  rw [h1, h2, content_D, content_left, content_mid, content_right]
  norm_num

/-- The general theorem applies to this instance. -/
theorem content_interval_blocks :
    D rEx sEx tEx 3 1 7 = leftPart rEx sEx tEx 3 1 * middlePart rEx sEx tEx 3 (1 / 3) (7 / 3) *
      rightPart rEx sEx tEx 3 7 :=
  interval_blocks rEx sEx tEx (by norm_num) tEx_inj (by norm_num) (by norm_num) (by norm_num)

/-- Failing case: using the polynomial itself in place of its derivative at the diagonal point
`s 2 = t 1 = 2` makes the middle product `0`, while the interval product is nonzero. -/
theorem content_fail :
    (∏ j ∈ range 3, eval (rEx (sEx j)) (midPoly rEx tEx 0 2)) = 0 ∧
    D rEx sEx tEx 3 1 7 ≠ 0 ∧
    D rEx sEx tEx 3 1 7 ≠ leftPart rEx sEx tEx 3 1 *
      (∏ j ∈ range 3, eval (rEx (sEx j)) (midPoly rEx tEx 0 2)) * rightPart rEx sEx tEx 3 7 := by
  have h : Ioo 0 2 = {1} := by ext x; simp; omega
  have h0 : (∏ j ∈ range 3, eval (rEx (sEx j)) (midPoly rEx tEx 0 2)) = 0 := by
    unfold midPoly
    simp [Finset.prod_range_succ, h, rEx, sEx, tEx]
  refine ⟨h0, by rw [content_D]; norm_num, ?_⟩
  rw [h0, content_D]; norm_num

/-- Derivative formula, instance: `L = {0, 1, 2}`, `u l = l`, `l0 = 1`; the value is `-1`, while
the polynomial itself vanishes at that point. -/
theorem content_derivative :
    eval ((1 : ℕ) : ℤ) (derivative (∏ l ∈ range 3, (X - C ((l : ℕ) : ℤ)))) = -1 ∧
    eval ((1 : ℕ) : ℤ) (∏ l ∈ range 3, (X - C ((l : ℕ) : ℤ))) = 0 := by
  have h := eval_derivative_prod (range 3) (fun l : ℕ => (l : ℤ)) (l0 := 1) (by simp)
  refine ⟨?_, ?_⟩
  · rw [h]
    rw [Finset.prod_congr (s₂ := ({0, 2} : Finset ℕ)) (by ext x; simp; omega) (fun _ _ => rfl)]
    simp
  · simp [Finset.prod_range_succ]


/-- Instance of `smallPart_via_blocks` over `F₂` with `f = X`, `S = {2}`, `T = {1}`, `a = b = 1`:
the hypotheses hold with the lift `0`, and the small part is the nonunit `X`. -/
theorem content_smallPart :
    ∃ g : (ZMod 2)[X],
      AdjoinRoot.mk (X : (ZMod 2)[X]) g =
        D (frobPow (ZMod 2) (X : (ZMod 2)[X])) (fun _ => 2) (fun _ => 1) 1 0 (1 * 1 - 1) ∧
      PolyFactor.smallPart (X : (ZMod 2)[X]) {2} {1} = gcd (X : (ZMod 2)[X]) g ∧
      ¬ IsUnit (gcd (X : (ZMod 2)[X]) g) := by
  have hS : Set.BijOn (fun _ : ℕ => 2) (Set.Iio 1) (({2} : Finset ℕ) : Set ℕ) := by
    refine ⟨?_, ?_, ?_⟩
    · intro x _; simp
    · intro x hx y hy _; simp at hx hy; omega
    · intro x hx; exact ⟨0, by simp, (Finset.mem_singleton.1 (Finset.mem_coe.1 hx)).symm⟩
  have hT : Set.BijOn (fun _ : ℕ => 1) (Set.Iio 1) (({1} : Finset ℕ) : Set ℕ) := by
    refine ⟨?_, ?_, ?_⟩
    · intro x _; simp
    · intro x hx y hy _; simp at hx hy; omega
    · intro x hx; exact ⟨0, by simp, (Finset.mem_singleton.1 (Finset.mem_coe.1 hx)).symm⟩
  have hg : AdjoinRoot.mk (X : (ZMod 2)[X]) 0 =
      D (frobPow (ZMod 2) (X : (ZMod 2)[X])) (fun _ => 2) (fun _ => 1) 1 0 (1 * 1 - 1) := by
    simp [D, gElt, frobPow, AdjoinRoot.mk_self]
  have hsp := smallPart_via_blocks (X : (ZMod 2)[X]) monic_X {2} {1} (fun _ => 2) (fun _ => 1)
    Nat.one_pos Nat.one_pos hS hT 0 hg
  refine ⟨0, hg, hsp, ?_⟩
  rw [← hsp]
  exact (PolyFactor.smallPart_content).2.2

/-- Instance of the cost model: primitives that meet their bounds with equality, and the bound for
`a = b = 3`, `[lo, hi] = [1, 7]` (with `a + b = 6`). -/
theorem content_cost :
    ProdTreeCost 1 1 (fun m => m * (Nat.log 2 m) ^ 2 + m) ∧
    MultipointCost 1 1 (fun m k => (m + k) * (Nat.log 2 (m + k)) ^ 2 + (m + k)) ∧
    ringOps (fun m => m * (Nat.log 2 m) ^ 2 + m) (fun m k => (m + k) * (Nat.log 2 (m + k)) ^ 2 + (m + k)) 3 1 7
      = 55 ∧
    ringOps (fun m => m * (Nat.log 2 m) ^ 2 + m) (fun m k => (m + k) * (Nat.log 2 (m + k)) ^ 2 + (m + k)) 3 1 7
      ≤ (1 + 2 * 1) * (3 + 3) * (Nat.log 2 (3 + 3)) ^ 2 + (1 + 2 * 1 + 8) * (3 + 3) := by
  have h1 : ProdTreeCost 1 1 (fun m => m * (Nat.log 2 m) ^ 2 + m) := fun m => by
    simp only [one_mul]; exact le_refl _
  have h2 : MultipointCost 1 1 (fun m k => (m + k) * (Nat.log 2 (m + k)) ^ 2 + (m + k)) := fun m k => by
    simp only [one_mul]; exact le_refl _
  exact ⟨h1, h2, by decide, ringOps_le h1 h2 (by norm_num) (by norm_num) (by norm_num)⟩

end U05V
