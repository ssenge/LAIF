import Mathlib

/-!
# Central term bounds for binomial coefficients

For `u + v = n` the term `C(n, j) u^j v^(n-j)` of the binomial expansion of `(u + v)^n` is largest at
`j = u`.  Hence `C(n, u) u^u v^v ≤ n^n ≤ (n + 1) C(n, u) u^u v^v`.
-/

namespace T18

/-- The `j`-th term of the binomial expansion of `(u + v)^(u+v)`. -/
def term (u v j : ℕ) : ℕ := (u + v).choose j * u ^ j * v ^ (u + v - j)

lemma term_succ (u v j : ℕ) (hj : j < u + v) :
    term u v (j + 1) * ((j + 1) * v) = term u v j * ((u + v - j) * u) := by
  unfold term
  have h1 : (u + v).choose (j + 1) * (j + 1) = (u + v).choose j * (u + v - j) :=
    Nat.choose_succ_right_eq (u + v) j
  have h2 : v ^ (u + v - j) = v ^ (u + v - (j + 1)) * v := by
    rw [← pow_succ]; congr 1; omega
  calc (u + v).choose (j + 1) * u ^ (j + 1) * v ^ (u + v - (j + 1)) * ((j + 1) * v)
      = ((u + v).choose (j + 1) * (j + 1)) * u ^ (j + 1) * (v ^ (u + v - (j + 1)) * v) := by ring
    _ = ((u + v).choose j * (u + v - j)) * u ^ (j + 1) * v ^ (u + v - j) := by rw [h1, ← h2]
    _ = (u + v).choose j * u ^ j * v ^ (u + v - j) * ((u + v - j) * u) := by ring

lemma term_mono_up (u v j : ℕ) (hv : 0 < v) (hj : j < u) : term u v j ≤ term u v (j + 1) := by
  have h := term_succ u v j (by omega)
  have hpos : 0 < (j + 1) * v := Nat.mul_pos (Nat.succ_pos _) hv
  have hle : (j + 1) * v ≤ (u + v - j) * u :=
    calc (j + 1) * v ≤ u * (u + v - j) := Nat.mul_le_mul (by omega) (by omega)
      _ = (u + v - j) * u := mul_comm _ _
  refine Nat.le_of_mul_le_mul_right ?_ hpos
  calc term u v j * ((j + 1) * v) ≤ term u v j * ((u + v - j) * u) := Nat.mul_le_mul_left _ hle
    _ = _ := h.symm

lemma term_mono_down (u v j : ℕ) (hv : 0 < v) (hu : u ≤ j) (hj : j < u + v) :
    term u v (j + 1) ≤ term u v j := by
  have h := term_succ u v j hj
  have hpos : 0 < (j + 1) * v := Nat.mul_pos (Nat.succ_pos _) hv
  have hle : (u + v - j) * u ≤ (j + 1) * v :=
    calc (u + v - j) * u ≤ v * (j + 1) := Nat.mul_le_mul (by omega) (by omega)
      _ = (j + 1) * v := mul_comm _ _
  refine Nat.le_of_mul_le_mul_right ?_ hpos
  calc term u v (j + 1) * ((j + 1) * v) = term u v j * ((u + v - j) * u) := h
    _ ≤ term u v j * ((j + 1) * v) := Nat.mul_le_mul_left _ hle

lemma term_le_center (u v j : ℕ) (hj : j ≤ u + v) : term u v j ≤ term u v u := by
  rcases Nat.eq_zero_or_pos v with rfl | hv
  · by_cases hju : j = u
    · rw [hju]
    · unfold term
      have : 0 < u + 0 - j ∨ u + 0 < j := by omega
      rcases this with h | h
      · have e : u - j ≠ 0 := by omega
        simp [zero_pow e]
      · omega
  rcases le_total j u with h | h
  · have key : ∀ d, d ≤ u → term u v (u - d) ≤ term u v u := by
      intro d
      induction d with
      | zero => intro _; simp
      | succ d ih =>
        intro hd
        have := term_mono_up u v (u - (d + 1)) hv (by omega)
        have e : u - (d + 1) + 1 = u - d := by omega
        rw [e] at this
        exact this.trans (ih (by omega))
    have := key (u - j) (by omega)
    rwa [show u - (u - j) = j by omega] at this
  · have key : ∀ d, u + d ≤ u + v → term u v (u + d) ≤ term u v u := by
      intro d
      induction d with
      | zero => intro _; simp
      | succ d ih =>
        intro hd
        have := term_mono_down u v (u + d) hv (by omega) (by omega)
        rw [show u + (d + 1) = u + d + 1 by omega]
        exact this.trans (ih (by omega))
    have := key (j - u) (by omega)
    rwa [show u + (j - u) = j by omega] at this

lemma term_center_le (u v : ℕ) : term u v u ≤ (u + v) ^ (u + v) := by
  rw [add_pow]
  have : term u v u = u ^ u * v ^ (u + v - u) * ((u + v).choose u) := by unfold term; ring
  rw [this]
  exact Finset.single_le_sum (f := fun m => u ^ m * v ^ (u + v - m) * ((u + v).choose m))
    (fun _ _ => Nat.zero_le _) (Finset.mem_range.2 (by omega))

lemma pow_le_term_center (u v : ℕ) : (u + v) ^ (u + v) ≤ (u + v + 1) * term u v u := by
  rw [add_pow]
  calc ∑ m ∈ Finset.range (u + v + 1), u ^ m * v ^ (u + v - m) * ((u + v).choose m)
      = ∑ m ∈ Finset.range (u + v + 1), term u v m := by
        refine Finset.sum_congr rfl fun m _ => ?_
        unfold term; ring
    _ ≤ ∑ m ∈ Finset.range (u + v + 1), term u v u :=
        Finset.sum_le_sum fun m hm => term_le_center u v m (by
          have := Finset.mem_range.1 hm; omega)
    _ = (u + v + 1) * term u v u := by simp

/-- Upper bound: `C(u+v, u) u^u v^v ≤ (u+v)^(u+v)`. -/
theorem choose_mul_pow_le (u v : ℕ) :
    (u + v).choose u * u ^ u * v ^ v ≤ (u + v) ^ (u + v) := by
  have := term_center_le u v
  unfold term at this
  simpa [Nat.add_sub_cancel_left] using this

/-- Lower bound: `(u+v)^(u+v) ≤ (u+v+1) C(u+v, u) u^u v^v`. -/
theorem le_choose_mul_pow (u v : ℕ) :
    (u + v) ^ (u + v) ≤ (u + v + 1) * ((u + v).choose u * u ^ u * v ^ v) := by
  have := pow_le_term_center u v
  unfold term at this
  simpa [Nat.add_sub_cancel_left] using this

end T18
