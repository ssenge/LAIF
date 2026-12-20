import U12LB_Cost

/-!
# Cost predicate: steps proved from the family specification, bit length kept as hypothesis
-/

namespace U12LB
open CycG

/-- BCost for ranks k and k+1 (as used in `CycM.thm3b`) from the family specification and the two bit-length bounds only. -/
theorem bcost_max_of_family (Tw : ℕ → ℕ → Tower) (C C1 : ℕ) (hC : 1 ≤ C) (hC1 : 1 ≤ C1)
    (hF : CycM.FamilyThm3 Tw C C1) (c : ℕ) (hc : 3 ≤ c) (k β : ℕ) (hβ : 1 ≤ β)
    (x1 : (Tw c k).Inst (CycM.levels c + 1)) (x2 : (Tw c (k + 1)).Inst (CycM.levels c + 1))
    (hx1 : (Tw c k).Sz (CycM.levels c + 1) x1 ≤ β) (hx2 : (Tw c (k + 1)).Sz (CycM.levels c + 1) x2 ≤ β)
    {b1 b2 : ℕ} (hb1 : BCostBits (max C (4 * C1)) c.totient k (CycE.bigP c) β b1)
    (hb2 : BCostBits (max C (4 * C1)) c.totient (k + 1) (CycE.bigP c) β b2) :
    CycM.BCost (max C (4 * C1)) c.totient (k + 1) (CycE.bigP c) β
      (max ((Tw c k).solve (CycM.levels c + 1) x1).2 ((Tw c (k + 1)).solve (CycM.levels c + 1) x2).2)
      (max b1 b2) := by
  have hn : 1 ≤ c.totient := Nat.totient_pos.2 (by omega)
  have hC' : 1 ≤ max C (4 * C1) := le_trans hC (le_max_left _ _)
  exact CycM.bcost_max hC' hn hβ
    ((bcost_iff _ _ _ _ _ _ _).2 ⟨bcostSteps_of_family Tw C C1 hC hC1 hF c k hc x1 β hβ hx1, hb1⟩)
    ((bcost_iff _ _ _ _ _ _ _).2 ⟨bcostSteps_of_family Tw C C1 hC hC1 hF c (k + 1) hc x2 β hβ hx2, hb2⟩)

/-- Non-vacuity: for the identity tower family, `c = 3`, `k = 1`, `β = 1`, the hypotheses hold with
bit length `0`, and the conclusion holds. -/
theorem bcost_max_of_family_content :
    BCostBits (max 1 (4 * 1)) (Nat.totient 3) 1 (CycE.bigP 3) 1 0 ∧
    BCostBits (max 1 (4 * 1)) (Nat.totient 3) 2 (CycE.bigP 3) 1 0 ∧
    CycM.BCost (max 1 (4 * 1)) (Nat.totient 3) 2 (CycE.bigP 3) 1
      (max ((idTower).solve (CycM.levels 3 + 1) 0).2 ((idTower).solve (CycM.levels 3 + 1) 0).2) (max 0 0) := by
  have hb : ∀ k, BCostBits (max 1 (4 * 1)) (Nat.totient 3) k (CycE.bigP 3) 1 0 := fun k => by
    unfold BCostBits; simp
  refine ⟨hb 1, hb 2, ?_⟩
  exact bcost_max_of_family (fun _ _ => idTower) 1 1 le_rfl le_rfl (CycM.idTower_family 1 1 le_rfl) 3
    le_rfl 1 1 le_rfl (0 : ℕ) (0 : ℕ) (by simp) (by simp) (hb 1) (hb 2)

/-- The bit-length predicate is a real restriction: `m* = 2^20` for `C = n = k = r = β = 1`. -/
theorem bcostBits_fails_large : ¬ BCostBits 1 1 1 1 1 (10 ^ 9) := by
  intro h
  unfold BCostBits CycB.mStar at h
  norm_num at h

/-- The steps predicate is a real restriction: the bound is `2^800` for `C = n = k = r = β = 1`. -/
theorem bcostSteps_fails_large : ¬ BCostSteps 1 1 1 1 1 (2 ^ 801) := by
  intro h
  unfold BCostSteps at h
  have hm : (CycB.mStar 1 1 1 1 : ℝ) = 2 ^ 20 := by
    unfold CycB.mStar; norm_num
  have hl : Real.logb 2 (CycB.mStar 1 1 1 1) = 20 := by
    rw [hm, Real.logb_pow]; simp [Real.logb_self_eq_one]; 
  rw [hl] at h
  have e : (2 : ℝ) ^ (2 * ((1 : ℕ) : ℝ) * (20 : ℝ) ^ 2) = 2 ^ (800 : ℕ) := by
    rw [← Real.rpow_natCast]; norm_num
  rw [e] at h
  have h1 : (((2 ^ 801 : ℕ)) : ℝ) = 2 ^ (801 : ℕ) := by push_cast; rfl
  rw [h1] at h
  simp only [Nat.cast_one, Real.one_rpow, mul_one] at h
  have : (2 : ℝ) ^ (800 : ℕ) < 2 ^ (801 : ℕ) := pow_lt_pow_right₀ (by norm_num) (by norm_num)
  exact absurd h (not_le.2 this)

end U12LB
