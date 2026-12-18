import Mathlib

/-!
# Interval products with the diagonal left out

Over a commutative ring `R`, a function `r : ℕ → R` and enumerations `s`, `t` (given on the
ranges `< a` and `< b`), the factor with index `i = j + l * a` is `r (s j) - r (t l)` when
`s j ≠ t l` and `1` otherwise. The product over an interval of indices splits into a left partial
block, a middle part computed from the polynomial `∏ (Z - r (t l))` and its derivative, and a right
partial block.
-/

namespace U05V
open Polynomial Finset
open scoped Classical

variable {R : Type*} [CommRing R]

/-- The factor of index `i = j + l * a`: `r (s j) - r (t l)`, or `1` on the diagonal `s j = t l`. -/
noncomputable def gElt (r : ℕ → R) (s t : ℕ → ℕ) (a i : ℕ) : R :=
  if s (i % a) = t (i / a) then 1 else r (s (i % a)) - r (t (i / a))

/-- The product of the factors with indices in `[lo, hi]`. -/
noncomputable def D (r : ℕ → R) (s t : ℕ → ℕ) (a lo hi : ℕ) : R :=
  ∏ i ∈ Icc lo hi, gElt r s t a i

/-- The monic polynomial `∏_{a1 < l < b1} (Z - r (t l))`. -/
noncomputable def midPoly (r : ℕ → R) (t : ℕ → ℕ) (a1 b1 : ℕ) : R[X] :=
  ∏ l ∈ Ioo a1 b1, (X - C (r (t l)))

/-- The value used for the point `r (s j)`: the derivative of the middle polynomial when
`s j = t l0` for some `l0` in the middle range, and the polynomial itself otherwise. -/
noncomputable def midEval (r : ℕ → R) (s t : ℕ → ℕ) (a1 b1 j : ℕ) : R :=
  if ∃ l ∈ Ioo a1 b1, s j = t l then eval (r (s j)) (derivative (midPoly r t a1 b1))
  else eval (r (s j)) (midPoly r t a1 b1)

/-- The product of the factors of the first partial block `l = a1`, `j = a0, ..., a - 1`,
where `lo = a0 + a1 * a`. -/
noncomputable def leftPart (r : ℕ → R) (s t : ℕ → ℕ) (a lo : ℕ) : R :=
  ∏ j ∈ Ico (lo % a) a, gElt r s t a (j + (lo / a) * a)

/-- The product of the factors of the last partial block `l = b1`, `j = 0, ..., b0`,
where `hi = b0 + b1 * a`. -/
noncomputable def rightPart (r : ℕ → R) (s t : ℕ → ℕ) (a hi : ℕ) : R :=
  ∏ j ∈ range (hi % a + 1), gElt r s t a (j + (hi / a) * a)

/-- The product of the full blocks `a1 < l < b1`, computed point by point. -/
noncomputable def middlePart (r : ℕ → R) (s t : ℕ → ℕ) (a a1 b1 : ℕ) : R :=
  ∏ j ∈ range a, midEval r s t a1 b1 j

/-- The product over the single partial block `j = a0, ..., b0` when `a1 = b1`. -/
noncomputable def singlePart (r : ℕ → R) (s t : ℕ → ℕ) (a lo hi : ℕ) : R :=
  ∏ j ∈ Icc (lo % a) (hi % a), gElt r s t a (j + (lo / a) * a)

/-- Derivative of a product of linear factors at a root: the product of the other differences. -/
theorem eval_derivative_prod {ι : Type*} (L : Finset ι) (u : ι → R) {l0 : ι} (hl0 : l0 ∈ L) :
    eval (u l0) (derivative (∏ l ∈ L, (X - C (u l)))) = ∏ l ∈ L.erase l0, (u l0 - u l) := by
  rw [derivative_prod_finset, eval_finsetSum]
  rw [Finset.sum_eq_single l0]
  · simp [eval_prod]
  · intro b hb hne
    simp only [derivative_sub, derivative_X, derivative_C, sub_zero, mul_one, eval_prod]
    apply Finset.prod_eq_zero (i := l0)
    · simp [hne.symm, hl0]
    · simp
  · intro h; exact absurd hl0 h

theorem gElt_block (r : ℕ → R) (s t : ℕ → ℕ) {a j l : ℕ} (hj : j < a) :
    gElt r s t a (j + l * a) = if s j = t l then 1 else r (s j) - r (t l) := by
  have h1 : (j + l * a) % a = j := by
    rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hj]
  have h2 : (j + l * a) / a = l := by
    have ha : 0 < a := by omega
    rw [Nat.add_mul_div_right _ _ ha, Nat.div_eq_of_lt hj, zero_add]
  simp only [gElt, h1, h2]

theorem prod_blocks (F : ℕ → R) (a : ℕ) {m n : ℕ} (h : m ≤ n) :
    ∏ i ∈ Ico (m * a) (n * a), F i = ∏ l ∈ Ico m n, ∏ j ∈ range a, F (j + l * a) := by
  induction n, h using Nat.le_induction with
  | base => simp
  | succ n hmn ih =>
    rw [Finset.prod_Ico_succ_top hmn, ← ih]
    rw [← Finset.prod_Ico_consecutive F (Nat.mul_le_mul_right a hmn) (Nat.mul_le_mul_right a (Nat.le_succ n))]
    have key : ∏ i ∈ Ico (n * a) ((n + 1) * a), F i = ∏ j ∈ range a, F (j + n * a) := by
      rw [Finset.prod_Ico_eq_prod_range]
      have : (n + 1) * a - n * a = a := by rw [Nat.add_mul]; omega
      rw [this]
      refine Finset.prod_congr rfl fun j _ => ?_
      rw [add_comm]
    exact congrArg _ key

theorem midEval_eq (r : ℕ → R) (s t : ℕ → ℕ) {a1 b1 b : ℕ} (hb : b1 ≤ b)
    (ht : Set.InjOn t (Set.Iio b)) (j : ℕ) :
    midEval r s t a1 b1 j = ∏ l ∈ Ioo a1 b1, (if s j = t l then (1 : R) else r (s j) - r (t l)) := by
  unfold midEval midPoly
  split_ifs with h
  · obtain ⟨l0, hl0, hs⟩ := h
    rw [hs, eval_derivative_prod _ (fun l => r (t l)) hl0]
    conv_rhs => rw [← Finset.mul_prod_erase _ _ hl0]
    rw [if_pos rfl, one_mul]
    refine Finset.prod_congr (by congr; funext x y; exact Subsingleton.elim _ _) fun l hl => ?_
    obtain ⟨hne, hlm⟩ := Finset.mem_erase.1 hl
    have hlb : l < b := by have := (Finset.mem_Ioo.1 hlm).2; omega
    have hl0b : l0 < b := by have := (Finset.mem_Ioo.1 hl0).2; omega
    have : t l0 ≠ t l := fun he => hne (ht hl0b hlb he).symm
    rw [if_neg this]
  · push Not at h
    rw [eval_prod]
    refine Finset.prod_congr rfl fun l hl => ?_
    rw [if_neg (h l hl)]
    simp

/-- Main theorem: for `lo = a0 + a1 * a < hi = b0 + b1 * a` with `a1 < b1`, the interval product is
the product of the left partial block, the middle part (full blocks `a1 < l < b1`, by evaluating the
polynomial `∏ (Z - r (t l))`, or its derivative at a diagonal point, at the points `r (s j)`) and the
right partial block. For `a1 + 1 = b1` the middle part is `1`. -/
theorem interval_blocks (r : ℕ → R) (s t : ℕ → ℕ) {a b lo hi : ℕ} (ha : 0 < a)
    (ht : Set.InjOn t (Set.Iio b)) (hlohi : lo ≤ hi) (hhi : hi < a * b)
    (h1 : lo / a < hi / a) :
    D r s t a lo hi = leftPart r s t a lo * middlePart r s t a (lo / a) (hi / a) * rightPart r s t a hi := by
  have hb1 : hi / a < b := by
    rw [Nat.div_lt_iff_lt_mul ha]; linarith [Nat.mul_comm a b]
  have hlo : lo % a + (lo / a) * a = lo := by exact Nat.mod_add_div' lo a
  have hhi' : hi % a + (hi / a) * a = hi := by exact Nat.mod_add_div' hi a
  set a1 := lo / a with ha1
  set b1 := hi / a with hb1'
  set a0 := lo % a with ha0
  set b0 := hi % a with hb0
  have a0lt : a0 < a := Nat.mod_lt _ ha
  have b0lt : b0 < a := Nat.mod_lt _ ha
  have e1 : Icc lo hi = Ico lo (hi + 1) := by ext; simp <;> omega
  unfold D
  rw [e1]
  have hs1 : lo ≤ (a1 + 1) * a := by rw [Nat.add_mul]; omega
  have hs2 : (a1 + 1) * a ≤ b1 * a := Nat.mul_le_mul_right a h1
  have hs3 : b1 * a ≤ hi + 1 := by omega
  rw [← Finset.prod_Ico_consecutive _ hs1 (hs2.trans hs3),
      ← Finset.prod_Ico_consecutive _ hs2 hs3]
  -- left
  have hL : ∏ i ∈ Ico lo ((a1 + 1) * a), gElt r s t a i = leftPart r s t a lo := by
    unfold leftPart
    rw [Finset.prod_Ico_add' (fun i => gElt r s t a i) a0 a (a1 * a)]
    have : (a1 + 1) * a = a + a1 * a := by rw [Nat.add_mul]; omega
    rw [this, ← hlo]
  have hR : ∏ i ∈ Ico (b1 * a) (hi + 1), gElt r s t a i = rightPart r s t a hi := by
    unfold rightPart
    rw [Finset.prod_Ico_eq_prod_range]
    have : hi + 1 - b1 * a = b0 + 1 := by omega
    rw [this]
    refine Finset.prod_congr rfl fun j _ => ?_
    rw [add_comm]
  have hM : ∏ i ∈ Ico ((a1 + 1) * a) (b1 * a), gElt r s t a i = middlePart r s t a a1 b1 := by
    rw [prod_blocks _ a (by omega : a1 + 1 ≤ b1)]
    unfold middlePart
    rw [Finset.prod_comm]
    refine Finset.prod_congr rfl fun j hj => ?_
    rw [midEval_eq r s t hb1.le ht]
    have : Ioo a1 b1 = Ico (a1 + 1) b1 := by ext; simp <;> omega
    rw [this]
    refine Finset.prod_congr rfl fun l _ => ?_
    exact gElt_block r s t (Finset.mem_range.1 hj)
  rw [hL, hM, hR, mul_assoc]

/-- The case `a1 = b1`: the interval lies in a single block. -/
theorem interval_single (r : ℕ → R) (s t : ℕ → ℕ) {a lo hi : ℕ} (ha : 0 < a)
    (hlohi : lo ≤ hi) (h1 : lo / a = hi / a) :
    D r s t a lo hi = singlePart r s t a lo hi := by
  have hlo : lo % a + (lo / a) * a = lo := by exact Nat.mod_add_div' lo a
  have hhi' : hi % a + (hi / a) * a = hi := by exact Nat.mod_add_div' hi a
  rw [← h1] at hhi'
  unfold D singlePart
  have : Icc lo hi = (Icc (lo % a) (hi % a)).map (addRightEmbedding ((lo / a) * a)) := by
    ext x; simp only [Finset.mem_Icc, Finset.mem_map, addRightEmbedding_apply]
    constructor
    · intro hx
      exact ⟨x - (lo / a) * a, by omega, by omega⟩
    · rintro ⟨y, hy, rfl⟩; omega
  rw [this, Finset.prod_map]
  rfl

end U05V
