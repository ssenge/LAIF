import Mathlib
import U01C7_Binom

/-!
The hypergeometric probability `C(a,s) C(n-a,n1-s) / C(n,n1)` that a uniformly random
`n1`-subset of an `n`-set meets a fixed `a`-set in exactly `s` points, and the fact that its
maximum over `n1` is at least `1/(a+1)`.
-/

namespace U01C7

open Finset

/-- `C(a,s) C(n-a,n1-s) / C(n,n1)` for `s ≤ n1`, and `0` otherwise. -/
noncomputable def hyp (n a s n1 : ℕ) : ℝ :=
  if s ≤ n1 then ((a.choose s : ℝ) * ((n - a).choose (n1 - s) : ℝ)) / (n.choose n1 : ℝ) else 0

lemma hyp_nonneg (n a s n1 : ℕ) : 0 ≤ hyp n a s n1 := by unfold hyp; split_ifs <;> positivity

/-- The binomial probability `C(a,s) δ^s (1-δ)^(a-s)` at `δ = s/a` is at least `1/(a+1)`. -/
lemma bin_ge (a s : ℕ) (ha : 0 < a) (hs : s ≤ a) :
    1 / ((a : ℝ) + 1) ≤ (a.choose s : ℝ) * ((s : ℝ) / a) ^ s * (1 - (s : ℝ) / a) ^ (a - s) := by
  have h := le_choose_mul s (a - s)
  rw [show s + (a - s) = a by omega] at h
  have ha' : (0 : ℝ) < a := by exact_mod_cast ha
  have e1 : 1 - (s : ℝ) / a = ((a - s : ℕ) : ℝ) / a := by
    rw [Nat.cast_sub hs]; field_simp
  rw [e1, div_pow, div_pow]
  have hpa : (0 : ℝ) < (a : ℝ) ^ s * (a : ℝ) ^ (a - s) := by positivity
  have e2 : (a : ℝ) ^ s * (a : ℝ) ^ (a - s) = (a : ℝ) ^ a := by rw [← pow_add]; congr 1; omega
  have : ((a.choose s : ℝ) * ((s : ℝ) ^ s / (a : ℝ) ^ s) * (((a - s : ℕ) : ℝ) ^ (a - s) / (a : ℝ) ^ (a - s)))
      = ((a.choose s : ℝ) * (s : ℝ) ^ s * ((a - s : ℕ) : ℝ) ^ (a - s)) / (a : ℝ) ^ a := by
    rw [← e2]; field_simp
  rw [this, div_le_div_iff₀ (by positivity) (by positivity)]
  push_cast at h
  nlinarith [h]

/-- The maximum of the hypergeometric probabilities over `n1` is at least `1/(a+1)`. -/
theorem exists_hyp_ge (n a s : ℕ) (ha : 0 < a) (hs : s ≤ a) (han : a ≤ n) :
    ∃ n1 ≤ n, 1 / ((a : ℝ) + 1) ≤ hyp n a s n1 := by
  set δ : ℝ := (s : ℝ) / a with hδ
  have ha' : (0 : ℝ) < a := by exact_mod_cast ha
  have hδ0 : 0 ≤ δ := by positivity
  have hδ1 : δ ≤ 1 := by rw [hδ, div_le_one ha']; exact_mod_cast hs
  have h1δ : 0 ≤ 1 - δ := by linarith
  obtain ⟨n1, hn1, hmax⟩ := exists_max_image (range (n + 1)) (hyp n a s)
    ⟨0, by simp⟩
  refine ⟨n1, by simpa [Nat.lt_succ_iff] using hn1, ?_⟩
  -- weights
  set W : ℕ → ℝ := fun k => (n.choose k : ℝ) * δ ^ k * (1 - δ) ^ (n - k) with hW
  have hW0 : ∀ k, 0 ≤ W k := fun k => by simp only [hW]; positivity
  have hWs : ∑ k ∈ range (n + 1), W k = 1 := by
    have : ∑ k ∈ range (n + 1), W k = (δ + (1 - δ)) ^ n := by
      rw [add_pow]; exact sum_congr rfl fun k _ => by simp only [hW]; ring
    simpa using this
  have hle : ∑ k ∈ range (n + 1), W k * hyp n a s k ≤ hyp n a s n1 := by
    calc ∑ k ∈ range (n + 1), W k * hyp n a s k
        ≤ ∑ k ∈ range (n + 1), W k * hyp n a s n1 :=
          sum_le_sum fun k hk => mul_le_mul_of_nonneg_left (hmax k hk) (hW0 k)
      _ = hyp n a s n1 := by rw [← sum_mul, hWs, one_mul]
  -- the binomial probability
  set B : ℝ := (a.choose s : ℝ) * δ ^ s * (1 - δ) ^ (a - s) with hB
  have hBeq : B ≤ ∑ k ∈ range (n + 1), W k * hyp n a s k := by
    have hinj : Set.InjOn (fun j => s + j) (range (n - a + 1) : Set ℕ) := fun x _ y _ h => by
      simpa using h
    have hsub : (range (n - a + 1)).image (fun j => s + j) ⊆ range (n + 1) := by
      intro x hx
      simp only [mem_image, mem_range] at hx ⊢
      obtain ⟨j, hj, rfl⟩ := hx
      omega
    have hterm : ∀ j ∈ range (n - a + 1), B * ((n - a).choose j * δ ^ j * (1 - δ) ^ (n - a - j))
        = W (s + j) * hyp n a s (s + j) := by
      intro j hj
      have hj' : j ≤ n - a := by simpa [Nat.lt_succ_iff] using hj
      have hpos : (0 : ℝ) < (n.choose (s + j) : ℝ) := by
        exact_mod_cast Nat.choose_pos (by omega)
      simp only [hW, hB, hyp, le_add_iff_nonneg_right, zero_le, if_true, Nat.add_sub_cancel_left]
      have e1 : n - (s + j) = (a - s) + (n - a - j) := by omega
      rw [e1, pow_add, pow_add]
      field_simp
    calc B = B * ∑ j ∈ range (n - a + 1), ((n - a).choose j * δ ^ j * (1 - δ) ^ (n - a - j) : ℝ) := by
          have : ∑ j ∈ range (n - a + 1), ((n - a).choose j * δ ^ j * (1 - δ) ^ (n - a - j) : ℝ)
              = (δ + (1 - δ)) ^ (n - a) := by
            rw [add_pow]; exact sum_congr rfl fun k _ => by ring
          simp [this]
      _ = ∑ j ∈ range (n - a + 1), W (s + j) * hyp n a s (s + j) := by
          rw [mul_sum]; exact sum_congr rfl hterm
      _ = ∑ k ∈ (range (n - a + 1)).image (fun j => s + j), W k * hyp n a s k := by
          rw [sum_image hinj]
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg hsub fun k _ _ => mul_nonneg (hW0 k) (hyp_nonneg _ _ _ _)
  have := bin_ge a s ha hs
  rw [← hδ] at this
  linarith

end U01C7
