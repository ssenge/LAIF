import Mathlib

/-! Real amplitudes for a binary register. -/

namespace U01Y
noncomputable section
open Finset
open scoped Classical

abbrev Bits (b : ℕ) := Fin b → Bool
abbrev Vec (b : ℕ) := Bits b → ℝ
variable {b : ℕ}

def root : ℝ := (Real.sqrt 2)⁻¹

theorem root_sq : root ^ 2 = 1 / 2 := by
  rw [root, inv_pow, Real.sq_sqrt (by norm_num), one_div]

def H (x y : Bool) : ℝ := if x && y then -root else root

theorem H_orth (x y : Bool) :
    ∑ z : Bool, H x z * H z y = if x = y then 1 else 0 := by
  rw [Fintype.sum_bool]
  cases x <;> cases y <;> simp [H] <;> nlinarith [root_sq]

def entry (x y : Bits b) : ℝ := ∏ i, H (x i) (y i)

def layer (v : Vec b) : Vec b := fun x => ∑ y, entry x y * v y

/-- The tensor product acts by the binary character of the intersection. -/
theorem walsh (v : Vec b) (x : Bits b) :
    layer v x = root ^ b * ∑ y : Bits b,
      (-1 : ℝ) ^ (univ.filter (fun i => x i && y i)).card * v y := by
  rw [layer, mul_sum]
  apply sum_congr rfl
  intro y _
  rw [← mul_assoc]
  congr 1
  unfold entry
  calc
    _ = ∏ i, root * (if x i && y i then (-1 : ℝ) else 1) := by
      apply prod_congr rfl
      intro i _
      unfold H
      split <;> ring
    _ = _ := by
      rw [prod_mul_distrib, ← prod_filter]
      simp

theorem entry_symm (x y : Bits b) : entry x y = entry y x := by
  unfold entry
  apply prod_congr rfl
  intro i _
  rw [H, H, Bool.and_comm]

theorem entry_orth (x y : Bits b) :
    ∑ z, entry x z * entry z y = if x = y then 1 else 0 := by
  simp only [entry, ← prod_mul_distrib]
  rw [← Fintype.prod_sum (fun (i : Fin b) (z : Bool) => H (x i) z * H z (y i))]
  simp only [H_orth]
  split
  next h => subst y; simp
  next h =>
    obtain ⟨i, hi⟩ : ∃ i, x i ≠ y i := by
      by_contra! he
      exact h (funext he)
    exact prod_eq_zero (mem_univ i) (if_neg hi)

theorem twice (v : Vec b) : layer (layer v) = v := by
  funext x
  simp only [layer, mul_sum, ← mul_assoc]
  rw [sum_comm]
  simp only [← sum_mul, entry_orth]
  simp

theorem transfer (v w : Vec b) :
    ∑ x, layer v x * w x = ∑ y, v y * layer w y := by
  simp only [layer, sum_mul, mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro y _
  apply sum_congr rfl
  intro x _
  rw [entry_symm x y]
  ring

theorem layer_norm (v : Vec b) : ∑ x, layer v x ^ 2 = ∑ x, v x ^ 2 := by
  simp only [sq, transfer v (layer v), twice]

def zeroWord (b : ℕ) : Bits b := fun _ => false
def ket (x : Bits b) : Vec b := fun y => if y = x then 1 else 0

theorem uniform (x : Bits b) : layer (ket (zeroWord b)) x = root ^ b := by
  rw [layer, sum_eq_single (zeroWord b)]
  · simp [ket, entry, zeroWord, H]
  · intro y _ h; simp [ket, h]
  · simp

def phase (M : Finset (Bits b)) (v : Vec b) : Vec b :=
  fun x => if x ∈ M then -v x else v x

theorem phase_norm (M : Finset (Bits b)) (v : Vec b) :
    ∑ x, phase M v x ^ 2 = ∑ x, v x ^ 2 := by
  apply sum_congr rfl
  intro x _
  unfold phase
  split <;> ring

def reflectZero (v : Vec b) : Vec b := layer (phase {zeroWord b} (layer v))

theorem reflection (v : Vec b) (x : Bits b) :
    reflectZero v x = v x - 2 * (∑ y, v y) / 2 ^ b := by
  have he (y : Bits b) : entry y (zeroWord b) = root ^ b := by
    simp [entry, H, zeroWord]
  have h0 : layer v (zeroWord b) = root ^ b * ∑ y, v y := by
    rw [layer, mul_sum]
    exact sum_congr rfl fun y _ => by rw [entry_symm, he]
  have hp (y : Bits b) : phase {zeroWord b} (layer v) y =
      layer v y - (if y = zeroWord b then 2 * layer v (zeroWord b) else 0) := by
    by_cases h : y = zeroWord b <;> simp [phase, h] <;> ring
  have hh : (root ^ b) ^ 2 = 1 / (2 : ℝ) ^ b := by
    rw [← pow_mul, mul_comm b, pow_mul, root_sq, div_pow, one_pow]
  calc
    _ = layer (layer v) x - entry x (zeroWord b) * (2 * layer v (zeroWord b)) := by
      change (∑ y, entry x y * phase {zeroWord b} (layer v) y) =
        (∑ y, entry x y * layer v y) - entry x (zeroWord b) * (2 * layer v (zeroWord b))
      simp only [hp, mul_sub, sum_sub_distrib]
      simp [mul_ite_zero]
    _ = _ := by
      rw [twice, he, h0]
      linear_combination -2 * (∑ y, v y) * hh

def state (M : Finset (Bits b)) : ℕ → Vec b
  | 0 => layer (ket (zeroWord b))
  | j + 1 => reflectZero (phase M (state M j))

theorem state_norm (M : Finset (Bits b)) (j : ℕ) : ∑ x, state M j x ^ 2 = 1 := by
  induction j with
  | zero => rw [state, layer_norm]; simp [ket, ite_pow]
  | succ j ih =>
    rw [state, reflectZero, layer_norm, phase_norm, layer_norm, phase_norm, ih]

theorem amplitude (M : Finset (Bits b)) (j : ℕ) (x : Bits b) :
    state M (j + 1) x = phase M (state M j) x -
      2 * (∑ y, phase M (state M j) y) / 2 ^ b := by
  rw [state, reflection]

def hit (M : Finset (Bits b)) (j : ℕ) := ∑ x ∈ M, state M j x ^ 2

theorem hit_range (M : Finset (Bits b)) (j : ℕ) : hit M j ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨sum_nonneg fun _ _ => sq_nonneg _,
    (sum_le_sum_of_subset_of_nonneg (subset_univ M) (fun x _ _ => sq_nonneg (state M j x))).trans
      (state_norm M j).le⟩

theorem hit_zero (M : Finset (Bits b)) : hit M 0 = M.card / (2 : ℝ) ^ b := by
  unfold hit
  simp only [state, uniform, sum_const, nsmul_eq_mul]
  rw [← pow_mul, mul_comm b, pow_mul, root_sq, div_pow, one_pow, mul_one_div]

end
end U01Y
