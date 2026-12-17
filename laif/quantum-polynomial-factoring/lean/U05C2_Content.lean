import Mathlib
import U05C2_Main

/-!
# Non-vacuity

* `cited_zero`: the cited cost statements hold for the zero cost functions.
* `divisorHyp_two_zero`: `D(2, 0)` holds, with `S = {t! + 1}`, `T = {1}`.
* `corollary2_content`: Corollary 2 for these data.
* `corollary2_third`: the case `α = β = 1/3` with exponent `5/4`.
* `not_bnd_cubic`: a cost of order `n ^ 3` is not `n ^ (5/3 + o(1))`, so the cost statements cannot be dropped.
-/

universe u

namespace U05C2
open Filter Topology

/-- Zero cost functions. -/
def P0 : Prims where
  Cmc := fun _ _ => 0
  Cmul := fun _ _ => 0
  Cfrob := fun _ _ _ => 0
  Rops := fun _ => 0
  Cddf := fun _ _ _ _ => 0
  Cord := fun _ _ _ => 0
  Cstep := fun _ _ _ => 0
  Cfac := fun _ _ => 0
  Csq := fun _ _ => 0
  Cfb := fun _ _ => 0
  pc1 := 1
  pc2 := 1

theorem cited_zero : Cited P0 := by
  have z : Bnd 0 (fun (_ : ℕ) (_ : ℝ) => (0 : ℝ)) := bnd_const 0 le_rfl
  refine ⟨⟨fun _ _ => 0, z, ?_⟩, ⟨fun _ _ => 0, z, ?_⟩, ?_, ⟨⟨fun _ _ => 0, z, ?_⟩, ?_⟩,
    ⟨⟨fun _ _ => 0, z, ?_⟩, ?_⟩, ⟨fun _ _ => 0, z, ?_⟩, ⟨fun _ _ => 0, z, ?_⟩, ⟨fun _ _ => 0, z, ?_⟩, ⟨0, 0, ?_⟩⟩
  · intro n d L _ _ _; simp [P0]
  · intro n d B L _ _ _; simp [P0]
  · exact (bnd_const 0 le_rfl).mono_exp (by norm_num) |>.of_le (fun _ _ => le_rfl) (fun n L _ _ => by simp [P0])
  · intro n d B L _ _ _ _; simp [P0]
  · simp [P0]
  · intro n m l L _ _ _ _; simp [P0]
  · simp [P0]
  · intro n m l L _ _ _ _; simp [P0]
  · intro n L _ _; simp [P0]
  · intro n L _ _; simp [P0]
  · intro n L _; simp [P0]

/-- `t! + 1 ≤ exp (t ^ 2)` for `t ≥ 1`. -/
theorem factorial_succ_le_exp (t : ℕ) (ht : 1 ≤ t) :
    ((t.factorial + 1 : ℕ) : ℝ) ≤ Real.exp ((t : ℝ) ^ (2 + 0 : ℝ)) := by
  have ht0 : (0 : ℝ) < t := by exact_mod_cast ht
  have h1 : (t.factorial : ℝ) ≤ (t : ℝ) ^ t := by exact_mod_cast Nat.factorial_le_pow t
  have h2 : (1 : ℝ) ≤ (t : ℝ) ^ t := one_le_pow₀ (by exact_mod_cast ht)
  have h3 : 2 * (t : ℝ) ^ t ≤ ((t : ℝ) + 1) ^ t := by
    have hb := one_add_mul_le_pow (a := 1 / (t : ℝ)) (by
      have : (0 : ℝ) ≤ 1 / t := by positivity
      linarith) t
    have e : ((t : ℝ) + 1) ^ t = (t : ℝ) ^ t * (1 + 1 / (t : ℝ)) ^ t := by
      rw [← mul_pow]; congr 1; field_simp
    rw [e]
    have : (t : ℝ) * (1 / t) = 1 := by field_simp
    nlinarith [pow_pos ht0 t]
  have h4 : ((t : ℝ) + 1) ^ t ≤ Real.exp t ^ t :=
    pow_le_pow_left₀ (by positivity) (by linarith [Real.add_one_le_exp (t : ℝ)]) t
  have h5 : Real.exp t ^ t = Real.exp ((t : ℝ) ^ (2 + 0 : ℝ)) := by
    rw [← Real.exp_nat_mul]; congr 1; simp [sq]
  push_cast
  rw [← h5]
  linarith

theorem divisorHyp_two_zero : DivisorHyp 2 0 (fun _ _ => 0) := by
  refine ⟨{
    η1 := fun _ => 0, η2 := fun _ => 0, η3 := fun _ => 0, η4 := fun _ => 0, t0 := 1,
    S := fun t => [(t.factorial + 1, 1, 1)], T := fun _ => [(1, 1, 1)],
    tend1 := tendsto_const_nhds, tend2 := tendsto_const_nhds, tend3 := tendsto_const_nhds,
    tend4 := tendsto_const_nhds, pos := ?_, cover := ?_, size := ?_, count := ?_, shape := ?_,
    lens := ?_, compute := ?_ }⟩
  · intro t ht
    refine ⟨fun s hs => ?_, fun s hs => ?_⟩ <;> simp [sumsetL, Prog] at hs <;> subst hs <;> simp [Nat.factorial_pos]
  · intro t ht e he1 het
    refine ⟨t.factorial + 1, by simp [sumsetL, Prog], 1, by simp [sumsetL, Prog], ?_, ?_⟩
    · have := Nat.factorial_pos t; omega
    · push_cast; simp only [add_sub_cancel_right]; exact_mod_cast Nat.dvd_factorial he1 het
  · intro t ht
    refine ⟨fun s hs => ?_, fun s hs => ?_⟩
    · simp [sumsetL, Prog] at hs; subst hs; exact factorial_succ_le_exp t ht
    · simp [sumsetL, Prog] at hs; subst hs; simp
  · intro t ht; simp [Real.rpow_zero]
  · intro t ht p hp; simp at hp; rcases hp with rfl | rfl <;> simp
  · intro t ht; simp [sumsetL, Prog, lenProd]
  · intro t n ht htn; simp

/-- The hypotheses of Corollary 2 hold together: zero costs and the divisor data of `D(2, 0)`; the conclusion
is then an instance. -/
theorem corollary2_content (c7 : ℕ) :
    ∃ (D : DivisorData 2 0 (fun _ _ => 0)) (n0 : ℕ) (ε : ℕ → ℝ) (C0 : ℕ),
      (∀ n, 0 ≤ ε n) ∧ Tendsto ε atTop (𝓝 0) ∧
      ∀ (K : Type u) [Field K] [Fintype K] [DecidableEq K] (n : ℕ), 2 ≤ n →
        ∀ run : Run K n (tpar (max (2 : ℝ) 0) n) (GC D (max (2 : ℝ) 0) n) c7,
          algCost P0 D n0 c7 n (Real.logb 2 (Fintype.card K) + 2) run ≤
            (n : ℝ) ^ (1 + max (2 : ℝ) 0 / (1 + max (2 : ℝ) 0) + ε n) * (Real.logb 2 (Fintype.card K) + 2) ^ C0 :=
  corollary2 (by norm_num) le_rfl P0 cited_zero divisorHyp_two_zero c7

/-- **Corollary 2, `α = β = 1/3`**: under `D(1/3, 1/3)` the exponent is `5/4`. -/
theorem corollary2_third (P : Prims) (hC : Cited P) {prep : ℕ → ℕ → ℝ}
    (hD : DivisorHyp (1 / 3) (1 / 3) prep) (c7 : ℕ) :
    ∃ (D : DivisorData (1 / 3) (1 / 3) prep) (n0 : ℕ) (ε : ℕ → ℝ) (C0 : ℕ),
      (∀ n, 0 ≤ ε n) ∧ Tendsto ε atTop (𝓝 0) ∧
      ∀ (K : Type u) [Field K] [Fintype K] [DecidableEq K] (n : ℕ), 2 ≤ n →
        ∀ run : Run K n (tpar (max (1 / 3 : ℝ) (1 / 3)) n) (GC D (max (1 / 3 : ℝ) (1 / 3)) n) c7,
          algCost P D n0 c7 n (Real.logb 2 (Fintype.card K) + 2) run ≤
            (n : ℝ) ^ (5 / 4 + ε n) * (Real.logb 2 (Fintype.card K) + 2) ^ C0 := by
  obtain ⟨D, n0, ε, C0, h0, ht, h⟩ := corollary2 (by norm_num) (by norm_num) P hC hD c7
  refine ⟨D, n0, ε, C0, h0, ht, fun K _ _ _ n hn run => ?_⟩
  have e : (1 : ℝ) + max (1 / 3 : ℝ) (1 / 3) / (1 + max (1 / 3 : ℝ) (1 / 3)) = 5 / 4 := by
    rw [max_self]; norm_num
  have := h K n hn run
  rwa [e] at this

/-- The exponent `5 / 4` is below `4 / 3`. -/
theorem five_quarters_lt_four_thirds : (5 / 4 : ℝ) < 4 / 3 := by norm_num

/-- The exponent `1 + γ/(1+γ)` is below `4/3` exactly when `γ < 1/2` (for `γ ≥ 0`). -/
theorem exponent_below_four_thirds_iff {γ : ℝ} (hγ : 0 ≤ γ) : 1 + γ / (1 + γ) < 4 / 3 ↔ γ < 1 / 2 :=
  PolyFactor.exponent_lt_four_thirds hγ

/-- Without a cost statement the bound fails: a cost of order `n ^ 3` is not `n ^ (5/3 + o(1))`
(here `5/3 = 1 + γ/(1+γ)` for `γ = 2`). -/
theorem not_bnd_cubic : ¬ Bnd (5 / 3) (fun n (_ : ℝ) => (n : ℝ) ^ 3) := by
  rintro ⟨C, hC⟩
  obtain ⟨K, hK, h⟩ := hC (1 / 3) (by norm_num)
  set m := ⌈K * 2 ^ C⌉₊ + 1 with hm
  have hm1 : 1 ≤ m := by omega
  have hmpos : (0 : ℝ) < m := by exact_mod_cast hm1
  have h1 := (h m hm1 2 le_rfl).2
  have e : (m : ℝ) ^ (5 / 3 + 1 / 3 : ℝ) = (m : ℝ) ^ 2 := by
    rw [show (5 / 3 + 1 / 3 : ℝ) = (2 : ℕ) by norm_num, Real.rpow_natCast]
  rw [e] at h1
  have h2 : (m : ℝ) ^ 3 ≤ K * 2 ^ C * (m : ℝ) ^ 2 := by linarith
  have h3 : (m : ℝ) ≤ K * 2 ^ C := by
    have : (m : ℝ) ^ 2 * m ≤ (m : ℝ) ^ 2 * (K * 2 ^ C) := by nlinarith
    exact le_of_mul_le_mul_left this (by positivity)
  have h4 : K * 2 ^ C < m := by
    have h5 := Nat.le_ceil (K * 2 ^ C)
    have h6 : (m : ℝ) = (⌈K * 2 ^ C⌉₊ : ℝ) + 1 := by rw [hm]; push_cast; ring
    linarith
  linarith

end U05C2
