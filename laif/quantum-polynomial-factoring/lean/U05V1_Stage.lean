import U05W1_Main
import U05C2_Content

/-!
# The order-finding primitive as an average-case stage
-/

namespace U05V1
open U05C2 U05CM U05Z U05B U05D U05Q1 U05W1 Filter Topology

/-- The order-finding primitive of [1, Proposition 2, Algorithm 1]: one attempt with success
probability `P.pc1` and cost `P.Cord`, on every input. -/
noncomputable def stageOfPrims (P : Prims) : Stage where
  order := shapeOrders
  params := fun _ _ _ => P
  cost := fun _ _ _ m ℓ L => P.Cord m ℓ L

/-- The same primitive with the precision argument replaced by `max ℓ 1`: an attempt always uses
at least one bit of precision. For `ℓ ≥ 1` the two costs agree. -/
noncomputable def stageOfPrimsFix (P : Prims) : Stage where
  order := shapeOrders
  params := fun _ _ _ => P
  cost := fun _ _ _ m ℓ L => P.Cord m (max ℓ 1) L

/-- (1) Constant success probability of the primitive on every input. -/
theorem constSuccess_of_prims (P : Prims) (ho : OrderBound P) :
    ∃ c0, 0 < c0 ∧ c0 < 1 ∧ ConstSuccess (stageOfPrims P) (goodOfShape shapeOrders) c0 := by
  obtain ⟨-, h0, h1⟩ := ho
  refine ⟨min P.pc1 (1 / 2), lt_min h0 (by norm_num),
    lt_of_le_of_lt (min_le_right _ _) (by norm_num), ?_⟩
  intro n q _ _ x _
  exact ⟨min_le_left _ _, h1⟩

theorem constSuccess_of_prims_fix (P : Prims) (ho : OrderBound P) :
    ∃ c0, 0 < c0 ∧ c0 < 1 ∧ ConstSuccess (stageOfPrimsFix P) (goodOfShape shapeOrders) c0 :=
  constSuccess_of_prims P ho

/-- A real number `precision n` is at most the square of `⌊log₂ n⌋ + 2`. -/
theorem precision_le (n : ℕ) (hn : 1 ≤ n) :
    ((max (precision n) 1 : ℕ) : ℝ) ≤ ((Nat.log 2 n : ℝ) + 2) ^ 2 := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hl : Real.logb 2 n ≤ (Nat.log 2 n : ℝ) + 1 := by
    rw [Real.logb_le_iff_le_rpow (by norm_num) hn0]
    have h := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) n
    have h' : (n : ℝ) ≤ (2 : ℝ) ^ (Nat.log 2 n + 1) := by exact_mod_cast h.le
    rw [show ((Nat.log 2 n : ℝ) + 1) = ((Nat.log 2 n + 1 : ℕ) : ℝ) by push_cast; ring,
      Real.rpow_natCast]
    exact h'
  have hl0 : 0 ≤ Real.logb 2 n := Real.logb_nonneg (by norm_num) (by exact_mod_cast hn)
  have hsq : (Real.logb 2 n) ^ 2 ≤ ((Nat.log 2 n : ℝ) + 2) ^ 2 := by
    apply pow_le_pow_left₀ hl0; linarith
  have hk : (4 : ℝ) ≤ ((Nat.log 2 n : ℝ) + 2) ^ 2 := by
    have : (0 : ℝ) ≤ Nat.log 2 n := Nat.cast_nonneg _
    nlinarith
  have hp : ((precision n : ℕ) : ℝ) ≤ ((Nat.log 2 n : ℝ) + 2) ^ 2 := by
    have : precision n ≤ (Nat.log 2 n + 2) ^ 2 := by
      unfold precision
      apply Nat.ceil_le.mpr
      exact_mod_cast hsq
    exact_mod_cast this
  rcases le_total (precision n) 1 with h | h
  · rw [max_eq_right h]; push_cast; linarith
  · rw [max_eq_left h]; exact hp

theorem bnd_precision : Bnd 0 (fun n _ => ((max (precision n) 1 : ℕ) : ℝ)) :=
  Bnd.of_le (bnd_polylog 2) (fun _ _ => Nat.cast_nonneg _)
    (fun n _ hn _ => precision_le n hn)

theorem bnd_max_zero {U : ℕ → ℝ → ℝ} (hU : Bnd 0 U) : Bnd 0 (fun n L => max (U n L) 0) := by
  refine Bnd.of_le hU (fun _ _ => le_max_right _ _) (fun n L hn hL => ?_)
  obtain ⟨C, hC⟩ := hU
  obtain ⟨K, hK, h⟩ := hC 1 one_pos
  exact max_le le_rfl (h n hn L hL).1

/-- (2) corrected: the primitive with at least one bit of precision has cost
`n * precision n * U n L / pc1` per input, hence the small-order cost bound. The side conditions of
`OrderBound` used are `1 ≤ m`, `m ≤ n` (with `m = n`), `1 ≤ ℓ` (with `ℓ = max (precision n) 1`),
`2 ≤ L`, and `0 < pc1 ≤ 1`. -/
theorem smallOrderCost_of_prims (P : Prims) (ho : OrderBound P) :
    SmallOrderCost (stageOfPrimsFix P) := by
  obtain ⟨⟨U, hU, hb⟩, h0, h1⟩ := ho
  have hU' := bnd_max_zero hU
  have hB : Bnd 1 (fun n L => (1 / P.pc1) *
      (((n : ℝ) ^ (1 : ℝ) * ((max (precision n) 1 : ℕ) : ℝ)) * max (U n L) 0)) := by
    have := Bnd.const_mul (1 / P.pc1) (by positivity)
      (Bnd.mul (Bnd.mul (bnd_rpow 1) bnd_precision) hU')
    simpa using this
  refine ⟨_, hB, ?_⟩
  intro n q hn hq x _
  simp only [stageOfPrimsFix]
  have hL : 2 ≤ fieldLog q := fieldLog_ge (by
    rcases hq.pos with h; exact h)
  have hc := hb n n (max (precision n) 1) (fieldLog q) hn le_rfl (le_max_right _ _) hL
  refine ⟨h0, h1, hc.1, ?_⟩
  rw [repeatCost_eq h0 h1]
  rw [Real.rpow_one]
  have hm : P.Cord n (max (precision n) 1) (fieldLog q) ≤
      (n : ℝ) * ((max (precision n) 1 : ℕ) : ℝ) * max (U n (fieldLog q)) 0 := by
    refine hc.2.trans ?_
    gcongr
    exact le_max_left _ _
  calc P.Cord n (max (precision n) 1) (fieldLog q) / P.pc1
      ≤ ((n : ℝ) * ((max (precision n) 1 : ℕ) : ℝ) * max (U n (fieldLog q)) 0) / P.pc1 :=
        div_le_div_of_nonneg_right hm h0.le
    _ = _ := by ring

/-- (3) Theorem 1, average case: the free stage record is replaced by the order-finding primitive.
The stage is `stageOfPrimsFix P`, which agrees with the literal `stageOfPrims P` on every
precision at least one. -/
theorem theorem1c_log_c0_prims {γ : ℝ} (hγ : 0 ≤ γ) (hh : γ ≤ 1 / 2)
    (P : Prims) (E : ℕ → ℕ → ℝ → ℝ) (c : ℕ) (hx : Extraction γ E)
    (ho : OrderBound P) (hs : StepBound P) (hf : FactorOrderBound P) (hq : SqEdfBound P)
    (h : DixonPanarioThm1) :
    ∃ c0, 0 < c0 ∧ c0 < 1 ∧
      TypicalOnN (goodOfShape shapeOrders) (stageOfPrimsFix P) (retries c0)
        (residualN (stageOfPrimsFix P) (retries c0)) (balanced γ P E c) := by
  obtain ⟨c0, h0, h1, hcs⟩ := constSuccess_of_prims_fix P ho
  exact ⟨c0, h0, h1, theorem1c_log_c0_real hγ hh h0 h1 P E c hx ho hs hf hq
    (stageOfPrimsFix P) rfl h (smallOrderCost_of_prims P ho) hcs⟩

end U05V1
