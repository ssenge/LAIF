import U01Y_Generic

/-! Single wire matrices and the two amplitudes of a search state. -/

namespace U01Y
noncomputable section
open Finset
open scoped Classical
variable {b : ℕ}

def wire (i : Fin b) (v : Vec b) : Vec b :=
  fun x => ∑ z : Bool, H (x i) z * v (Function.update x i z)

def factorAt (S : Finset (Fin b)) (x y : Bits b) (i : Fin b) : ℝ :=
  if i ∈ S then H (x i) (y i) else if x i = y i then 1 else 0

def kernel (S : Finset (Fin b)) (x y : Bits b) := ∏ i, factorAt S x y i

theorem kernel_empty (x y : Bits b) : kernel ∅ x y = if x = y then 1 else 0 := by
  by_cases h : x = y
  · subst y; simp [kernel, factorAt]
  obtain ⟨i, hi⟩ : ∃ i, x i ≠ y i := by
    by_contra! h'
    exact h (funext h')
  rw [if_neg h, kernel]
  exact prod_eq_zero (mem_univ i) (by simp [factorAt, hi])

theorem wire_kernel (S : Finset (Fin b)) (i : Fin b) (hi : i ∉ S) (x y : Bits b) :
    (∑ z, H (x i) z * kernel S (Function.update x i z) y) = kernel (insert i S) x y := by
  rw [sum_eq_single (y i)]
  · unfold kernel
    rw [← mul_prod_erase univ (factorAt S (Function.update x i (y i)) y) (mem_univ i),
      ← mul_prod_erase univ (factorAt (insert i S) x y) (mem_univ i)]
    have he : factorAt S (Function.update x i (y i)) y i = 1 := by simp [factorAt, hi]
    have hh : factorAt (insert i S) x y i = H (x i) (y i) := by simp [factorAt]
    rw [he, one_mul, hh]
    apply congrArg (H (x i) (y i) * ·)
    apply prod_congr rfl
    intro j hj
    have hji := (mem_erase.mp hj).1
    simp [factorAt, hji, Function.update_of_ne hji]
  · intro z _ hz
    have he : kernel S (Function.update x i z) y = 0 := by
      unfold kernel
      exact prod_eq_zero (mem_univ i) (by simp [factorAt, hi, hz])
    rw [he, mul_zero]
  · simp

theorem wire_sequence (l : List (Fin b)) (hl : l.Nodup) (v : Vec b) (x : Bits b) :
    l.foldr wire v x = ∑ y, kernel l.toFinset x y * v y := by
  induction l generalizing x with
  | nil => simp [kernel_empty]
  | cons i l ih =>
    obtain ⟨hi, ht⟩ := List.nodup_cons.mp hl
    have hn : i ∉ l.toFinset := by simpa using hi
    have tail (u : Bits b) : l.foldr wire v u = ∑ y, kernel l.toFinset u y * v y := by
      apply ih
      exact ht
    change wire i (l.foldr wire v) x = _
    rw [wire]
    simp only [tail, List.toFinset_cons, mul_sum, ← mul_assoc]
    rw [sum_comm]
    simp only [← sum_mul, wire_kernel l.toFinset i hn]

/-- Every permutation of the wires gives the same character sum. -/
theorem wire_walsh (l : List (Fin b)) (hl : l.Nodup) (hall : l.toFinset = univ)
    (v : Vec b) (x : Bits b) :
    l.foldr wire v x = root ^ b * ∑ y : Bits b,
      (-1 : ℝ) ^ (univ.filter (fun i => x i && y i)).card * v y := by
  rw [wire_sequence l hl, hall, ← walsh]
  simp [kernel, factorAt, layer, entry]

def amplitudes (M : Finset (Bits b)) : ℕ → ℝ × ℝ
  | 0 => (root ^ b, root ^ b)
  | j + 1 =>
    let p := amplitudes M j
    let shift := 2 * (((Mᶜ).card : ℝ) * p.2 - M.card * p.1) / 2 ^ b
    (-p.1 - shift, p.2 - shift)

theorem two_amplitudes (M : Finset (Bits b)) (j : ℕ) (x : Bits b) :
    state M j x = if x ∈ M then (amplitudes M j).1 else (amplitudes M j).2 := by
  induction j generalizing x with
  | zero => simp [state, uniform, amplitudes]
  | succ j ih =>
    have hsum : ∑ y, phase M (state M j) y =
        ((Mᶜ).card : ℝ) * (amplitudes M j).2 - M.card * (amplitudes M j).1 := by
      rw [← sum_add_sum_compl M]
      have h1 : ∑ y ∈ M, phase M (state M j) y = ∑ _y ∈ M, -(amplitudes M j).1 :=
        sum_congr rfl fun y hy => by simp [phase, hy, ih]
      have h2 : ∑ y ∈ Mᶜ, phase M (state M j) y = ∑ _y ∈ Mᶜ, (amplitudes M j).2 :=
        sum_congr rfl fun y hy => by simp [phase, mem_compl.mp hy, ih]
      rw [h1, h2, sum_const, sum_const, nsmul_eq_mul, nsmul_eq_mul]
      ring
    rw [amplitude, hsum]
    by_cases h : x ∈ M <;> simp [amplitudes, phase, h, ih]

theorem hit_amplitude (M : Finset (Bits b)) (j : ℕ) :
    hit M j = (M.card : ℝ) * (amplitudes M j).1 ^ 2 := by
  calc
    _ = ∑ _x ∈ M, (amplitudes M j).1 ^ 2 :=
      sum_congr rfl fun x hx => by rw [two_amplitudes, if_pos hx]
    _ = _ := by simp

end
end U01Y
