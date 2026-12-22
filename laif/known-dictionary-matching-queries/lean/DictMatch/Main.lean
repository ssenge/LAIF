import DictMatch.Upper
import DictMatch.Analysis

/-!
# Theorem 1 with the explicit bound `O(√(n (1 + log d)))`

`theorem1_main` combines `theorem1` with the bound `numBlocks_mul_le` on the number of blocks, the bound
`identBound_le` on the identification, and the bound on the walks of Lemma 2: every run makes at most
`(4 cS + 1) (3 cK κ + 1 + 2 cB + 4 cD + 2 cW (2 κ + 3)) √(n (1 + log₂ d))` queries, where `κ = ⌈log₂ σ⌉` and `cK, cB,
cD, cW, cS` are the constants of the cited subroutines.
-/

namespace DictMatch

open QueryModel QueryModel.Prog Classical Real
open scoped ENNReal

variable {α : Type} [Inhabited α] [Fintype α]

theorem kappa_pos (hσ : 2 ≤ Fintype.card α) : 1 ≤ kappa α := by
  unfold kappa; exact Nat.clog_pos (by norm_num) hσ

theorem logb_card_le (hσ : 2 ≤ Fintype.card α) {m : ℕ} (D : Finset (Fin m → α)) (hD : D.Nonempty) :
    Real.logb 2 (D.card : ℝ) ≤ kappa α * m := by
  have h1 : D.card ≤ 2 ^ (kappa α * m) := by
    calc D.card ≤ Fintype.card (Fin m → α) := Finset.card_le_univ _
      _ = Fintype.card α ^ m := by simp
      _ ≤ (2 ^ kappa α) ^ m := Nat.pow_le_pow_left (by unfold kappa; exact Nat.le_pow_clog (by omega) _) _
      _ = _ := by rw [pow_mul]
  have hpos : (0 : ℝ) < D.card := by exact_mod_cast hD.card_pos
  have := Real.logb_le_logb_of_le (b := 2) (by norm_num) hpos (show (D.card : ℝ) ≤ ((2 ^ (kappa α * m) : ℕ) : ℝ) by
    exact_mod_cast h1)
  rw [Nat.cast_pow, Nat.cast_ofNat, Real.logb_pow] at this
  simpa using this

theorem numBlocks_mul_le {m n : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n) : numBlocks m n * m ≤ 7 * n := by
  unfold numBlocks blockW
  obtain ⟨k, rfl⟩ : ∃ k, n = k + m := ⟨n - m, by omega⟩
  have hk : k + m - m = k := by omega
  rw [hk]
  by_cases h4 : m < 4
  · have : m / 4 = 0 := by omega
    rw [this, max_eq_left (show 0 ≤ 1 by norm_num), Nat.div_one]
    have : (k + 1) * m ≤ (k + 1) * 3 := Nat.mul_le_mul_left _ (by omega)
    omega
  · have hw : 1 ≤ m / 4 := by omega
    rw [max_eq_right hw]
    have h1 := Nat.div_mul_le_self k (m / 4)
    have h2 : m ≤ 7 * (m / 4) := by omega
    have h3 : m / 4 ≤ m := Nat.div_le_self _ _
    generalize k / (m / 4) = q at *
    generalize m / 4 = w at *
    have : (q + 1) * m ≤ (q + 1) * (7 * w) := Nat.mul_le_mul_left _ h2
    calc (q + 1) * m ≤ (q + 1) * (7 * w) := this
      _ = 7 * (q * w + w) := by ring
      _ ≤ 7 * (k + m) := by omega

/-- `ℓ = 1 + log₂ d`. -/
noncomputable def ell (D : Finset (Fin m → α)) : ℝ := 1 + Real.logb 2 (D.card : ℝ)

theorem one_le_ell {m : ℕ} (D : Finset (Fin m → α)) (hD : D.Nonempty) : 1 ≤ ell D := by
  unfold ell
  have : 0 ≤ Real.logb 2 (D.card : ℝ) :=
    Real.logb_nonneg (by norm_num) (by exact_mod_cast hD.card_pos)
  linarith

theorem sqrt_nat_le (k : ℕ) : (Nat.sqrt k : ℝ) ≤ Real.sqrt k := Real.nat_sqrt_le_real_sqrt

theorem walkBudget_le (hσ : 2 ≤ Fintype.card α) {m : ℕ} (hm : 1 ≤ m) (D : Finset (Fin m → α)) (hD : D.Nonempty) :
    (walkBudget D.card m : ℝ) ≤ (2 * kappa α + 3) * Real.sqrt (m * ell D) := by
  have hℓ := one_le_ell D hD
  have hmr : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hκ : (1 : ℝ) ≤ kappa α := by exact_mod_cast kappa_pos hσ
  have hlog : (Nat.log 2 D.card : ℝ) ≤ Real.logb 2 (D.card : ℝ) := by
    have := Real.natLog_le_logb D.card 2
    exact_mod_cast this
  have hcard := logb_card_le hσ D hD
  have hℓm : ell D ≤ (kappa α + 1) * m := by unfold ell; nlinarith
  have hs : 1 ≤ Real.sqrt (m * ell D) := by
    rw [Real.one_le_sqrt]; nlinarith
  have h1 : ell D ≤ (kappa α + 1) * Real.sqrt (m * ell D) := by
    have h2 : ell D ≤ Real.sqrt (ell D * ((kappa α + 1) * m)) := by
      apply Real.le_sqrt_of_sq_le; nlinarith
    have h3 : Real.sqrt (ell D * ((kappa α + 1) * m)) ≤ (kappa α + 1) * Real.sqrt (m * ell D) := by
      have : ell D * ((kappa α + 1) * m) = (kappa α + 1) * (m * ell D) := by ring
      rw [this, Real.sqrt_mul (by positivity)]
      have : Real.sqrt (kappa α + 1) ≤ kappa α + 1 := by
        rw [Real.sqrt_le_left (by positivity)]; nlinarith
      nlinarith [Real.sqrt_nonneg (m * ell D)]
    linarith
  unfold walkBudget
  push_cast
  have h4 : (Nat.sqrt ((Nat.log 2 D.card + 1) * m) : ℝ) ≤ Real.sqrt (m * ell D) := by
    refine (sqrt_nat_le _).trans (Real.sqrt_le_sqrt ?_)
    push_cast
    unfold ell; nlinarith
  have h5 : 2 * ((Nat.log 2 D.card : ℝ) + 1) ≤ 2 * ell D := by unfold ell; linarith
  linarith [h1, h4, h5]

theorem blockBudget_le (hσ : 2 ≤ Fintype.card α) {m : ℕ} (hm : 1 ≤ m) (D : Finset (Fin m → α)) (hD : D.Nonempty)
    (cK cB cD cW : ℕ) :
    (blockBudget cK cB cD cW m D : ℝ) ≤
      (3 * cK * kappa α + 1 + 2 * cB + 4 * cD + 2 * cW * (2 * kappa α + 3)) * Real.sqrt (m * ell D) := by
  obtain ⟨hW1, hLw, hL1, hwL, h3w⟩ := blockW_facts hm
  have hℓ := one_le_ell D hD
  have hmr : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hκ : (1 : ℝ) ≤ kappa α := by exact_mod_cast kappa_pos hσ
  have hκ1 := kappa_pos hσ
  have hs : 1 ≤ Real.sqrt (m * ell D) := by rw [Real.one_le_sqrt]; nlinarith
  set s := Real.sqrt (m * ell D) with hsdef
  have hLm : blockL m ≤ m := by unfold blockL; omega
  have hsqL : (Nat.sqrt (blockL m) : ℝ) ≤ s :=
    (sqrt_nat_le _).trans (Real.sqrt_le_sqrt (by
      have : (blockL m : ℝ) ≤ m := by exact_mod_cast hLm
      nlinarith))
  have hsqm : (Nat.sqrt m : ℝ) ≤ s :=
    (sqrt_nat_le _).trans (Real.sqrt_le_sqrt (by nlinarith))
  -- identification
  have hib : identBound (blockL m * kappa α) (min (D.card * blockW m) (2 ^ (blockL m * kappa α))) ≤ 3 * kappa α * s := by
    have h3 : D.card < blockW m → 3 * blockW m ≤ blockL m * kappa α := by
      intro hlt
      have : 2 ≤ blockW m := by have := hD.card_pos; omega
      unfold blockW at this hlt ⊢
      unfold blockL blockW
      have : 4 * (m / 4) ≤ m := by omega
      have h4 : 3 * max 1 (m / 4) ≤ m + 1 - max 1 (m / 4) := by
        rcases le_total 1 (m / 4) with h | h
        · rw [max_eq_right h]; omega
        · rw [max_eq_left h]; omega
      calc 3 * max 1 (m / 4) ≤ m - max 1 (m / 4) + 1 := by omega
        _ ≤ (m - max 1 (m / 4) + 1) * kappa α := Nat.le_mul_of_pos_right _ (by omega)
    have := identBound_le (blockL m * kappa α) D.card (blockW m) (by
      have := Nat.mul_le_mul hL1 hκ1; simpa using this) hD.card_pos hW1 h3
    refine this.trans ?_
    have h5 : Real.sqrt (((blockL m * kappa α : ℕ) : ℝ) * (1 + Real.logb 2 (D.card : ℝ))) ≤ kappa α * s := by
      have h6 : ((blockL m * kappa α : ℕ) : ℝ) * (1 + Real.logb 2 (D.card : ℝ)) ≤ (kappa α : ℝ) ^ 2 * (m * ell D) := by
        push_cast
        have : (blockL m : ℝ) ≤ m := by exact_mod_cast hLm
        unfold ell
        have h7 : 0 ≤ 1 + Real.logb 2 (D.card : ℝ) := by linarith [hℓ, show ell D = 1 + Real.logb 2 (D.card : ℝ) from rfl]
        have e : (blockL m : ℝ) * kappa α ≤ (kappa α : ℝ) ^ 2 * m := by
          have hk0 : (0 : ℝ) ≤ kappa α := by linarith
          nlinarith [mul_le_mul_of_nonneg_right this hk0, mul_nonneg (mul_nonneg (by linarith : (0:ℝ) ≤ m) hk0)
            (sub_nonneg.2 hκ)]
        nlinarith [mul_le_mul_of_nonneg_right e h7]
      calc _ ≤ Real.sqrt ((kappa α : ℝ) ^ 2 * (m * ell D)) := Real.sqrt_le_sqrt h6
        _ = kappa α * s := by rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]
    nlinarith
  have hceil : ((⌈(cK : ℝ) * identBound (blockL m * kappa α) (min (D.card * blockW m) (2 ^ (blockL m * kappa α)))⌉₊ : ℕ) : ℝ)
      ≤ 3 * cK * kappa α * s + s := by
    have hnn : 0 ≤ (cK : ℝ) * identBound (blockL m * kappa α) (min (D.card * blockW m) (2 ^ (blockL m * kappa α))) := by
      apply mul_nonneg (by positivity)
      unfold identBound; split_ifs <;> exact Real.sqrt_nonneg _
    have := Nat.ceil_lt_add_one hnn
    have hc : (0 : ℝ) ≤ cK := by positivity
    nlinarith [mul_le_mul_of_nonneg_left hib hc]
  have hw := walkBudget_le hσ hm D hD
  unfold blockBudget
  push_cast
  have hcB : (0 : ℝ) ≤ cB := by positivity
  have hcD : (0 : ℝ) ≤ cD := by positivity
  have hcW : (0 : ℝ) ≤ cW := by positivity
  nlinarith [mul_le_mul_of_nonneg_left hsqL hcB, mul_le_mul_of_nonneg_left hsqm hcD,
    mul_le_mul_of_nonneg_left hw hcW, mul_nonneg hcB (sub_nonneg.2 hs), mul_nonneg hcD (sub_nonneg.2 hs)]

/-- The number of queries of every run is at most `(4 cS + 1) A √(n (1 + log₂ d))`, with
`A = 3 cK κ + 1 + 2 cB + 4 cD + 2 cW (2 κ + 3)`. -/
theorem searchBudget_le (hσ : 2 ≤ Fintype.card α) {m n : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n) (D : Finset (Fin m → α))
    (hD : D.Nonempty) (cK cB cD cW cS : ℕ) :
    (searchBudget cK cB cD cW cS m n D : ℝ) ≤
      (4 * cS + 1) * (3 * cK * kappa α + 1 + 2 * cB + 4 * cD + 2 * cW * (2 * kappa α + 3)) *
        Real.sqrt (n * (1 + Real.logb 2 (D.card : ℝ))) := by
  have hℓ := one_le_ell D hD
  have hmr : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hmnr : (m : ℝ) ≤ n := by exact_mod_cast hmn
  have hBb := blockBudget_le hσ hm D hD cK cB cD cW
  set A : ℝ := 3 * cK * kappa α + 1 + 2 * cB + 4 * cD + 2 * cW * (2 * kappa α + 3) with hA
  have hA0 : 0 ≤ A := by positivity
  set s := Real.sqrt (m * ell D) with hs
  set S := Real.sqrt (n * (1 + Real.logb 2 (D.card : ℝ))) with hS
  have hell : ell D = 1 + Real.logb 2 (D.card : ℝ) := rfl
  have hsS : s ≤ S := Real.sqrt_le_sqrt (by rw [hell] at hℓ ⊢; nlinarith)
  have hs1 : 1 ≤ s := by rw [hs, Real.one_le_sqrt]; nlinarith
  have hK : (numBlocks m n : ℝ) * m ≤ 7 * n := by exact_mod_cast numBlocks_mul_le hm hmn
  have hKs : Real.sqrt (numBlocks m n) * s ≤ 3 * S := by
    rw [hs, ← Real.sqrt_mul (by positivity)]
    calc Real.sqrt (numBlocks m n * (m * ell D)) ≤ Real.sqrt (7 * (n * (1 + Real.logb 2 (D.card : ℝ)))) := by
          apply Real.sqrt_le_sqrt
          rw [hell] at hℓ ⊢
          nlinarith
      _ ≤ Real.sqrt (9 * (n * (1 + Real.logb 2 (D.card : ℝ)))) := Real.sqrt_le_sqrt (by
          have : 0 ≤ (n : ℝ) * (1 + Real.logb 2 (D.card : ℝ)) := by rw [hell] at hℓ; positivity
          nlinarith)
      _ = 3 * S := by
          rw [Real.sqrt_mul (by norm_num), hS]
          congr 1
          rw [show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hsq : (Nat.sqrt (numBlocks m n) : ℝ) ≤ Real.sqrt (numBlocks m n) := sqrt_nat_le _
  unfold searchBudget
  push_cast
  set Bb : ℝ := (blockBudget cK cB cD cW m D : ℝ) with hBbdef
  have hBb0 : 0 ≤ Bb := by positivity
  have hcS : (0 : ℝ) ≤ cS := by positivity
  have h1 : ((Nat.sqrt (numBlocks m n) : ℝ) + 1) * Bb ≤ ((Real.sqrt (numBlocks m n)) + 1) * (A * s) :=
    mul_le_mul (by linarith) hBb (by positivity) (by positivity)
  have h2 : (Real.sqrt (numBlocks m n) + 1) * (A * s) ≤ 4 * A * S := by
    have : (Real.sqrt (numBlocks m n) + 1) * (A * s) = A * (Real.sqrt (numBlocks m n) * s + s) := by ring
    rw [this]
    nlinarith
  have h3 : (cS : ℝ) * ((Nat.sqrt (numBlocks m n) : ℝ) + 1) * Bb ≤ cS * (4 * A * S) := by
    calc (cS : ℝ) * ((Nat.sqrt (numBlocks m n) : ℝ) + 1) * Bb
        = cS * (((Nat.sqrt (numBlocks m n) : ℝ) + 1) * Bb) := by ring
      _ ≤ cS * (4 * A * S) := mul_le_mul_of_nonneg_left (h1.trans h2) hcS
  have h4 : Bb ≤ A * S := hBb.trans (mul_le_mul_of_nonneg_left hsS hA0)
  nlinarith

theorem ennreal_numeric : (6 : ℝ≥0∞) * 48⁻¹ + 6⁻¹ ≤ 3⁻¹ := by
  have h : (6 : ℝ≥0∞) * 48⁻¹ + 6⁻¹ = ENNReal.ofReal (7 / 24) := by
    rw [show (7 / 24 : ℝ) = 6 * (1 / 48) + 1 / 6 by norm_num, ENNReal.ofReal_add (by norm_num) (by norm_num),
      ENNReal.ofReal_mul (by norm_num)]
    simp
  rw [h, ← ENNReal.ofReal_ofNat 3, ← ENNReal.ofReal_inv_of_pos (by norm_num)]
  exact ENNReal.ofReal_le_ofReal (by norm_num)

/-- **Theorem 1.** For a known nonempty dictionary `D` of patterns of length `m` over an alphabet of `σ ≥ 2`
letters (`κ = ⌈log₂ σ⌉`) and a text of length `n ≥ m`, there is a program, built from `D` alone, that sees the text
only through the answers of the cited subroutines (oracle identification [2], mismatch search [3], extremal search
[4], first-difference searches composed [2, 9], bounded-error search [5]). For every text and every answer law that
meets the specifications with error `1/48` for the block queries and `1/6` for the search over blocks, every run
makes at most `B ≤ (4 cS + 1)(3 cK κ + 1 + 2 cB + 4 cD + 2 cW (2 κ + 3)) √(n (1 + log₂ d))` queries, and the output
is the start of an occurrence if there is one, and `none` otherwise, with probability at least `2/3`. -/
theorem theorem1_main (hσ : 2 ≤ Fintype.card α) {m n : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n) (D : Finset (Fin m → α))
    (hD : D.Nonempty) (cK cB cD cW cS : ℕ) :
    ∃ (p : Prog (Q1 α) (R1 α) (Option ℕ)) (B : ℕ),
      (B : ℝ) ≤ (4 * cS + 1) * (3 * cK * kappa α + 1 + 2 * cB + 4 * cD + 2 * cW * (2 * kappa α + 3)) *
        Real.sqrt (n * (1 + Real.logb 2 (D.card : ℝ))) ∧
      ∀ (x : ℕ → α) (ans : (q : Q1 α) → PMF (R1 α q)) (cost : Q1 α → ℕ),
        KothariSpec cK 48⁻¹ x (fun q => ans (.base q)) (fun q => cost (.base q)) →
        BBHTSpec cB 48⁻¹ x (fun q => ans (.base q)) (fun q => cost (.base q)) →
        DurrHoyerSpec cD 48⁻¹ x (fun q => ans (.base q)) (fun q => cost (.base q)) →
        ComposeSpec cW 48⁻¹ x (fun q => ans (.base q)) (fun q => cost (.base q)) →
        SearchSpec cS (6 * 48⁻¹) 6⁻¹ x m n D ans cost →
        CostLE cost p B ∧ (Prog.eval ans cost p).toOuterMeasure {r | ¬ Correct x m n D r.1} ≤ 3⁻¹ := by
  obtain ⟨p, hp⟩ := theorem1 hσ hm hmn D cK cB cD cW cS 48⁻¹ 6⁻¹
  refine ⟨p, searchBudget cK cB cD cW cS m n D, searchBudget_le hσ hm hmn D hD cK cB cD cW cS, ?_⟩
  intro x ans cost h1 h2 h3 h4 h5
  obtain ⟨hc, hf⟩ := hp x ans cost h1 h2 h3 h4 h5
  exact ⟨hc, hf.trans ennreal_numeric⟩

end DictMatch
