import U02C10_Glue

/-!
# Polynomial growth of the tail coefficients

Elementary polynomial upper bounds for `stepWorst`, `glueWF`, `stageWorst`, `numStages`,
`stageBound` and `badCoeff` (all with `mT = mC = m`), in terms of `(N + 1) * (m + 1)`.
-/

namespace U02M2

open CollListG U02C10

section Atoms

variable (P : Prm) {N m X : ℕ}

private theorem two_pow_clog_le {N : ℕ} (hN : 2 ≤ N) : 2 ^ Nat.clog 2 N ≤ 2 * N := by
  have h1 := Nat.pow_pred_clog_lt_self (b := 2) (by norm_num) (x := N) (by omega)
  rw [Nat.pred_eq_sub_one] at h1
  have hpos : 1 ≤ Nat.clog 2 N := Nat.clog_pos (by norm_num) (by omega)
  have : 2 ^ Nat.clog 2 N = 2 * 2 ^ (Nat.clog 2 N - 1) := by
    rw [← pow_succ']; congr 1; omega
  omega

private theorem clog_le_lin (x : ℕ) : Nat.clog 2 x ≤ x := by
  apply Nat.clog_le_of_le_pow
  exact (Nat.lt_two_pow_self).le

theorem stepWorst_le (hN : N ≤ X) (hm : m ≤ X) (hκ : P.κ ≤ X) (hB : P.B ≤ X) (hC : P.C₁ ≤ X)
    (hX : 1 ≤ X) : stepWorst P N m ≤ 700 * X ^ 4 := by
  unfold stepWorst
  have h2 : X ^ 2 ≤ X ^ 4 := Nat.pow_le_pow_right hX (by norm_num)
  have h3 : X ^ 3 ≤ X ^ 4 := Nat.pow_le_pow_right hX (by norm_num)
  calc (4 + m) * P.κ * (64 * N + 4) * (N + 1) + P.B * (N * N + N + 1) + (P.C₁ + 1) * N
      ≤ (5 * X) * X * (68 * X) * (2 * X) + X * (3 * X * X) + (2 * X) * X := by
        gcongr <;> first | omega | nlinarith
  _ ≤ 700 * X ^ 4 := by nlinarith

theorem glueWF_le (hN : N ≤ X) (hm : m ≤ X) (hκ : P.κ ≤ X) (hB : P.B ≤ X) (hC : P.C₁ ≤ X)
    (hX : 1 ≤ X) : glueWF P m N ≤ 1000000 * X ^ 7 := by
  have hs := stepWorst_le P hN hm hκ hB hC hX
  have hcl : Nat.clog 2 (16 * N + 1) ≤ 16 * N + 1 := clog_le_lin _
  have h2 : X ^ 2 ≤ X ^ 5 := Nat.pow_le_pow_right hX (by norm_num)
  have h3 : X ^ 3 ≤ X ^ 5 := Nat.pow_le_pow_right hX (by norm_num)
  have h1 : X ≤ X ^ 5 := by simpa using Nat.pow_le_pow_right hX (show 1 ≤ 5 by norm_num)
  unfold glueWF
  calc 2 * N * (2 * (Nat.clog 2 (16 * N + 1) + 1) + 2) *
        (2 * N * stepWorst P N m + (3 * P.B * (N * N) + 2 * P.C₁ * N) + 2 * N)
      ≤ (2 * X) * (38 * X) * (2 * X * (700 * X ^ 4) + (3 * X * (X * X) + 2 * X * X) + 2 * X) := by
        gcongr <;> first | omega | nlinarith
  _ ≤ 1000000 * X ^ 7 := by nlinarith

theorem stageWorst_le (hN : N ≤ X) (hm : m ≤ X) (hκ : P.κ ≤ X) (hB : P.B ≤ X) (hC : P.C₁ ≤ X)
    (hT : P.T₁ ≤ X) (hX : 1 ≤ X) : stageWorst P N m m ≤ 3000 * X ^ 5 := by
  have hs := stepWorst_le P hN hm hκ hB hC hX
  have h2 : X ^ 2 ≤ X ^ 5 := Nat.pow_le_pow_right hX (by norm_num)
  have h3 : X ^ 3 ≤ X ^ 5 := Nat.pow_le_pow_right hX (by norm_num)
  have h1 : X ≤ X ^ 5 := by simpa using Nat.pow_le_pow_right hX (show 1 ≤ 5 by norm_num)
  unfold stageWorst
  calc m * P.T₁ * N + P.C₁ * N + 4 * N * stepWorst P N m + N
      ≤ X * X * X + X * X + 4 * X * (700 * X ^ 4) + X := by gcongr
  _ ≤ 3000 * X ^ 5 := by nlinarith

theorem numStages_le (hN1 : 1 ≤ N) (hN : N ≤ X) : numStages N ≤ 2 * X := by
  unfold numStages
  have := clog_le_lin N
  omega

theorem stageBound_le (hN2 : 2 ≤ N) (hN : N ≤ X) : stageBound N ≤ 200 * X ^ 2 := by
  have hp := two_pow_clog_le hN2
  have hcl : Nat.clog 2 (16 * N + 1) ≤ 16 * N + 1 := clog_le_lin _
  have hX : 1 ≤ X := by omega
  have h1 : X ≤ X ^ 2 := by simpa using Nat.pow_le_pow_right hX (show 1 ≤ 2 by norm_num)
  unfold stageBound
  calc 2 + 2 * 2 ^ Nat.clog 2 N * (2 * (Nat.clog 2 (16 * N + 1) + 1) + 4)
      ≤ 2 + (4 * X) * (40 * X) := by
        have e1 : 2 * 2 ^ Nat.clog 2 N ≤ 4 * X := by omega
        have e2 : 2 * (Nat.clog 2 (16 * N + 1) + 1) + 4 ≤ 40 * X := by omega
        have := Nat.mul_le_mul e1 e2
        omega
  _ ≤ 200 * X ^ 2 := by nlinarith

end Atoms

/-- Polynomial bound on the combined tail coefficient. -/
theorem arith_bound (P : Prm) : ∃ C : ℕ, ∀ N m : ℕ, 12 ≤ N →
    N * (numStages N * stageBound N) + badCoeff P N m m (glueWF P m N) ≤
      C * ((N + 1) * (m + 1)) ^ 9 := by
  refine ⟨5000000 * (P.κ + P.B + P.C₁ + P.T₁ + 1) ^ 9, fun N m hN => ?_⟩
  obtain ⟨c, hc⟩ : ∃ c, c = P.κ + P.B + P.C₁ + P.T₁ + 1 := ⟨_, rfl⟩
  obtain ⟨X, hXdef⟩ : ∃ X, X = (N + 1) * (m + 1) * c := ⟨_, rfl⟩
  rw [← hc]
  have hX1 : 1 ≤ X := by
    have : 1 ≤ (N + 1) * (m + 1) := Nat.one_le_iff_ne_zero.2 (by positivity)
    have : 1 ≤ c := by omega
    have := Nat.mul_le_mul ‹1 ≤ (N + 1) * (m + 1)› ‹1 ≤ c›
    rw [hXdef]; simpa using this
  have hNX : N ≤ X := by
    have h1 : N ≤ (N + 1) * (m + 1) := by nlinarith
    have : 1 ≤ c := by omega
    rw [hXdef]; nlinarith
  have hmX : m ≤ X := by
    have h1 : m ≤ (N + 1) * (m + 1) := by nlinarith
    have : 1 ≤ c := by omega
    rw [hXdef]; nlinarith
  have hcX : c ≤ X := by
    have h1 : 1 ≤ (N + 1) * (m + 1) := Nat.one_le_iff_ne_zero.2 (by positivity)
    rw [hXdef]; nlinarith
  have hκ : P.κ ≤ X := by omega
  have hB : P.B ≤ X := by omega
  have hC : P.C₁ ≤ X := by omega
  have hT : P.T₁ ≤ X := by omega
  have hW := glueWF_le P hNX hmX hκ hB hC hX1
  have hS := stageWorst_le P hNX hmX hκ hB hC hT hX1
  have hn := numStages_le (by omega) hNX
  have hsb := stageBound_le (by omega) hNX
  have p : ∀ j, j ≤ 9 → X ^ j ≤ X ^ 9 := fun j hj => Nat.pow_le_pow_right hX1 hj
  have hbad : badCoeff P N m m (glueWF P m N) ≤ 4500000 * X ^ 9 := by
    unfold badCoeff
    calc numStages N * (glueWF P m N + (1 + numStages N * stageBound N) * stageWorst P N m m)
        ≤ (2 * X) * (1000000 * X ^ 7 + (1 + (2 * X) * (200 * X ^ 2)) * (3000 * X ^ 5)) := by
          gcongr
    _ = 2000000 * X ^ 8 + 6000 * X ^ 6 + 2400000 * X ^ 9 := by ring
    _ ≤ 4500000 * X ^ 9 := by
        have a8 : X ^ 8 ≤ X ^ 9 := p 8 (by norm_num)
        have a6 : X ^ 6 ≤ X ^ 9 := p 6 (by norm_num)
        omega
  have hD : N * (numStages N * stageBound N) ≤ 500 * X ^ 9 := by
    calc N * (numStages N * stageBound N) ≤ X * ((2 * X) * (200 * X ^ 2)) := by gcongr
    _ = 400 * X ^ 4 := by ring
    _ ≤ 500 * X ^ 9 := by
        have a4 : X ^ 4 ≤ X ^ 9 := p 4 (by norm_num)
        omega
  have hXe : X ^ 9 = c ^ 9 * ((N + 1) * (m + 1)) ^ 9 := by
    rw [hXdef, mul_pow, mul_comm]
  calc N * (numStages N * stageBound N) + badCoeff P N m m (glueWF P m N)
      ≤ 5000000 * X ^ 9 := by omega
  _ = 5000000 * c ^ 9 * ((N + 1) * (m + 1)) ^ 9 := by rw [hXe]; ring

end U02M2
