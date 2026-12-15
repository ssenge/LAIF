import CollList.ExpCost
import CollList.Lemma3

/-!
# The search of Section 2 as a program: expected cost `O(ε^{-1/2} √r)`

The search from the uniform superposition over the unmarked vertices runs phase estimation of the search iterate
at precision `2^{-i}`, `i = 1, 2, …`, each level twice, and measures the check. A level is a query
`⟨D, s, i⟩` (current domain, subset size, level) that returns `none` (nothing found) or `some X`. A level costs
`κ 2^i (⌊√s⌋ + 1)` (`κ` bounds the cost of one step of the walk of size `s`). The specification of the level
(the guarantee of the search iterate of [3, Theorem 1] as used
in the phase estimation search): when `ε ∈ (0, 1/2]` is the marked fraction, `sin² θ = ε` and `2^{-i} < θ/4`, a
level returns `none` with probability at most `2/3`.
-/

namespace CollList

open QueryModel QueryModel.Prog
open scoped ENNReal

variable {α : Type}

/-- Level queries: domain, subset size, level. -/
structure LQ (α : Type) where
  D : Finset α
  s : ℕ
  i : ℕ

/-- A level returns the extraction `X` of a marked subset, or nothing. -/
abbrev LR (α : Type) : LQ α → Type := fun _ => Option (Finset α)

/-- Cost of a level: `κ 2^i (⌊√s⌋ + 1)`. -/
def levelCost (κ : ℕ) : LQ α → ℕ := fun q => κ * 2 ^ q.i * (Nat.sqrt q.s + 1)

/-- The search loop starting at level `i`, with at most `fuel` levels, each level run twice. -/
def searchLoop (D : Finset α) (s : ℕ) : ℕ → ℕ → Prog (LQ α) (LR α) (Option (Finset α))
  | _, 0 => Prog.pure none
  | i, fuel + 1 =>
    Prog.query ⟨D, s, i⟩ fun r1 =>
      match r1 with
      | some X => Prog.pure (some X)
      | none =>
        Prog.query ⟨D, s, i⟩ fun r2 =>
          match r2 with
          | some X => Prog.pure (some X)
          | none => searchLoop D s (i + 1) fuel

section
variable (ans : (q : LQ α) → PMF (Option (Finset α))) (κ : ℕ)

theorem sum_ans_key (q : LQ α) (c E : ℝ≥0∞) (k : Option (Finset α) → ℝ≥0∞)
    (hk : ∀ x, k (some x) = 0) (hn : k none = E) :
    ∑' r, ans q r * (c + k r) = c + ans q none * E := by
  classical
  have h1 : ∀ r, ans q r * (c + k r) = ans q r * c + (if r = none then ans q none * E else 0) := by
    intro r
    rcases r with _ | x
    · simp [hn, mul_add]
    · simp [hk]
  simp_rw [h1]
  rw [ENNReal.tsum_add, ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul, tsum_ite_eq]

/-- Exact recursion of the expected cost of one round (two runs of level `i`). -/
theorem searchLoop_step (D : Finset α) (s i fuel : ℕ) :
    expCost ans (levelCost κ) (searchLoop D s i (fuel + 1)) =
      (levelCost κ ⟨D, s, i⟩ : ℝ≥0∞) + ans ⟨D, s, i⟩ none *
        ((levelCost κ ⟨D, s, i⟩ : ℝ≥0∞) + ans ⟨D, s, i⟩ none *
          expCost ans (levelCost κ) (searchLoop D s (i + 1) fuel)) := by
  classical
  rw [searchLoop, expCost_query]
  refine sum_ans_key ans _ _ _ _ ?_ ?_
  · intro x; simp [expCost_pure]
  · simp only
    rw [expCost_query]
    refine sum_ans_key ans _ _ _ _ ?_ ?_
    · intro x; simp [expCost_pure]
    · rfl


theorem poly_le (p : ℝ≥0∞) (hp : 3 * p ≤ 2) : 1 + p + 30 * (p * p) ≤ 15 := by
  have h1 : 9 * (1 + p + 30 * (p * p)) = 9 + 3 * (3 * p) + 30 * ((3 * p) * (3 * p)) := by ring
  have h2 : 9 + 3 * (3 * p) + 30 * ((3 * p) * (3 * p)) ≤ 9 + 3 * 2 + 30 * (2 * 2) := by gcongr
  have h3 : (9 : ℝ≥0∞) * (1 + p + 30 * (p * p)) ≤ 9 * 15 := by
    rw [h1]; refine h2.trans ?_; norm_num
  exact (ENNReal.mul_le_mul_iff_right (by norm_num : (9 : ℝ≥0∞) ≠ 0) (by norm_num : (9 : ℝ≥0∞) ≠ ⊤)).1 h3

theorem levelCost_eq (D : Finset α) (s i : ℕ) :
    (levelCost κ ⟨D, s, i⟩ : ℝ≥0∞) = ((κ * (Nat.sqrt s + 1) : ℕ) : ℝ≥0∞) * 2 ^ i := by
  unfold levelCost; push_cast; ring

/-- Late levels: from level `i₀` on, the expected cost of the rest of the loop is at most `15 c 2^i`. -/
theorem searchLoop_late (D : Finset α) (s i₀ : ℕ)
    (hspec : ∀ i, i₀ ≤ i → ans ⟨D, s, i⟩ none ≤ 2 / 3) :
    ∀ fuel i, i₀ ≤ i →
      expCost ans (levelCost κ) (searchLoop D s i fuel) ≤ 15 * (((κ * (Nat.sqrt s + 1) : ℕ) : ℝ≥0∞) * 2 ^ i) := by
  intro fuel
  induction fuel with
  | zero => intro i _; simp [searchLoop, expCost_pure]
  | succ fuel ih =>
    intro i hi
    rw [searchLoop_step, levelCost_eq]
    set c : ℝ≥0∞ := ((κ * (Nat.sqrt s + 1) : ℕ) : ℝ≥0∞) with hc
    set p := ans ⟨D, s, i⟩ none with hp
    have hp3 : 3 * p ≤ 2 := by
      have := hspec i hi
      calc 3 * p ≤ 3 * (2 / 3) := by gcongr
        _ = 2 := by
          rw [ENNReal.mul_div_cancel']  <;> norm_num
    have hV := ih (i + 1) (by omega)
    have h1 : p * (c * 2 ^ i + p * expCost ans (levelCost κ) (searchLoop D s (i + 1) fuel)) ≤
        p * (c * 2 ^ i + p * (15 * (c * 2 ^ (i + 1)))) := by gcongr
    calc c * 2 ^ i + p * (c * 2 ^ i + p * expCost ans (levelCost κ) (searchLoop D s (i + 1) fuel))
        ≤ c * 2 ^ i + p * (c * 2 ^ i + p * (15 * (c * 2 ^ (i + 1)))) := by gcongr
      _ = (c * 2 ^ i) * (1 + p + 30 * (p * p)) := by rw [pow_succ]; ring
      _ ≤ (c * 2 ^ i) * 15 := by gcongr; exact poly_le p hp3
      _ = 15 * (c * 2 ^ i) := by ring

/-- Early levels: for `i ≤ i₀` the expected cost of the loop plus `2 c 2^i` is at most `17 c 2^{i₀}`. -/
theorem searchLoop_early (D : Finset α) (s i₀ : ℕ)
    (hspec : ∀ i, i₀ ≤ i → ans ⟨D, s, i⟩ none ≤ 2 / 3) :
    ∀ fuel i, i ≤ i₀ →
      expCost ans (levelCost κ) (searchLoop D s i fuel) + 2 * (((κ * (Nat.sqrt s + 1) : ℕ) : ℝ≥0∞) * 2 ^ i)
        ≤ 17 * (((κ * (Nat.sqrt s + 1) : ℕ) : ℝ≥0∞) * 2 ^ i₀) := by
  intro fuel
  set c : ℝ≥0∞ := ((κ * (Nat.sqrt s + 1) : ℕ) : ℝ≥0∞) with hc
  induction fuel with
  | zero =>
    intro i hi
    simp only [searchLoop, expCost_pure, zero_add]
    have : (2 : ℝ≥0∞) ^ i ≤ 2 ^ i₀ := pow_le_pow_right₀ (by norm_num) hi
    calc 2 * (c * 2 ^ i) ≤ 17 * (c * 2 ^ i₀) := by gcongr <;> norm_num
  | succ fuel ih =>
    intro i hi
    rcases Nat.lt_or_ge i i₀ with hlt | hge
    · rw [searchLoop_step, levelCost_eq]
      set p := ans ⟨D, s, i⟩ none with hp
      have hp1 : p ≤ 1 := PMF.coe_le_one _ _
      have hV := ih (i + 1) (by omega)
      calc c * 2 ^ i + p * (c * 2 ^ i + p * expCost ans (levelCost κ) (searchLoop D s (i + 1) fuel)) + 2 * (c * 2 ^ i)
          ≤ c * 2 ^ i + 1 * (c * 2 ^ i + 1 * expCost ans (levelCost κ) (searchLoop D s (i + 1) fuel)) + 2 * (c * 2 ^ i) := by
            gcongr
        _ = expCost ans (levelCost κ) (searchLoop D s (i + 1) fuel) + 2 * (c * 2 ^ (i + 1)) := by
            rw [pow_succ]; ring
        _ ≤ _ := hV
    · have hieq : i = i₀ := le_antisymm hi hge
      subst hieq
      have := searchLoop_late ans κ D s i hspec (fuel + 1) i le_rfl
      calc _ ≤ 15 * (c * 2 ^ i) + 2 * (c * 2 ^ i) := by gcongr
        _ = 17 * (c * 2 ^ i) := by ring

/-- The whole loop from level `1`: expected cost at most `17 κ (⌊√s⌋ + 1) 2^{i₀}` when levels from `i₀ ≥ 1` on
fail with probability at most `2/3`. -/
theorem searchLoop_expCost (D : Finset α) (s i₀ : ℕ) (hi₀ : 1 ≤ i₀)
    (hspec : ∀ i, i₀ ≤ i → ans ⟨D, s, i⟩ none ≤ 2 / 3) (fuel : ℕ) :
    expCost ans (levelCost κ) (searchLoop D s 1 fuel) ≤
      17 * (((κ * (Nat.sqrt s + 1) : ℕ) : ℝ≥0∞) * 2 ^ i₀) :=
  le_trans le_self_add (searchLoop_early ans κ D s i₀ hspec fuel 1 hi₀)


end

section Spec

variable {β : Type} [DecidableEq α] [DecidableEq β]

/-- The marked fraction of the `s`-subsets of `D`. -/
noncomputable def markedFrac (f : α → β) (D : Finset α) (s : ℕ) : ℝ :=
  (markedCount D f s : ℝ) / (D.card.choose s : ℝ)

/-- Specification of a level of the phase estimation search ([3], as used in the
search of the marked vertices): if `ε` is the marked fraction, `0 < ε ≤ 1/2`, and `2^{-i} < θ/4` with
`sin² θ = ε`, a level returns `none` with probability at most `2/3`. -/
def PhaseSearchSpec (f : α → β) (ans : (q : LQ α) → PMF (Option (Finset α))) : Prop :=
  ∀ (D : Finset α) (s i : ℕ), 0 < markedFrac f D s → markedFrac f D s ≤ 1 / 2 →
    (1 / 2 : ℝ) ^ i < Real.arcsin (Real.sqrt (markedFrac f D s)) / 4 → ans ⟨D, s, i⟩ none ≤ 2 / 3

/-- **Expected cost of one search.** With the level specification, the search loop from level `1` has expected cost at
most `136 κ (⌊√s⌋ + 1) / √ε`, `ε` the marked fraction. -/
theorem search_expCost {f : α → β} {ans : (q : LQ α) → PMF (Option (Finset α))}
    (hspec : PhaseSearchSpec f ans) (κ : ℕ) (D : Finset α) (s : ℕ)
    (hε0 : 0 < markedFrac f D s) (hε1 : markedFrac f D s ≤ 1 / 2) (fuel : ℕ) :
    expCost ans (levelCost κ) (searchLoop D s 1 fuel) ≤
      ENNReal.ofReal (136 * ((κ * (Nat.sqrt s + 1) : ℕ) : ℝ) / Real.sqrt (markedFrac f D s)) := by
  classical
  set ε := markedFrac f D s with hε
  set θ := Real.arcsin (Real.sqrt ε) with hθ
  have hsq0 : 0 < Real.sqrt ε := Real.sqrt_pos.2 hε0
  have hsq1 : Real.sqrt ε ≤ 1 := by
    rw [Real.sqrt_le_one]; linarith
  have hθpos : 0 < θ := Real.arcsin_pos.2 hsq0
  have hθge : Real.sqrt ε ≤ θ := by
    have := Real.sin_le hθpos.le
    rwa [hθ, Real.sin_arcsin (by linarith) hsq1] at this
  have hθle : θ ≤ 4 := (Real.arcsin_le_pi_div_two _).trans (by linarith [Real.pi_le_four])
  have hex : ∃ i : ℕ, (1 / 2 : ℝ) ^ i < θ / 4 :=
    exists_pow_lt_of_lt_one (by linarith) (by norm_num)
  set istar := Nat.find hex with histar
  have hist : (1 / 2 : ℝ) ^ istar < θ / 4 := Nat.find_spec hex
  set i₀ := max 1 istar with hi₀
  have hi₀1 : 1 ≤ i₀ := le_max_left _ _
  have hlate : ∀ i, i₀ ≤ i → ans ⟨D, s, i⟩ none ≤ 2 / 3 := by
    intro i hi
    refine hspec D s i hε0 hε1 ?_
    have : (1 / 2 : ℝ) ^ i ≤ (1 / 2 : ℝ) ^ istar :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) ((le_max_right _ _).trans hi)
    exact this.trans_lt hist
  have h2pow : (2 : ℝ) ^ i₀ ≤ 8 / θ := by
    rcases Nat.eq_zero_or_pos istar with h0 | hpos
    · have : i₀ = 1 := by rw [hi₀, h0]; rfl
      rw [this, le_div_iff₀ hθpos]; linarith
    · have : i₀ = istar := by rw [hi₀]; exact max_eq_right hpos
      rw [this]
      have hmin := Nat.find_min hex (show istar - 1 < istar by omega)
      push_neg at hmin
      have h1 : θ / 4 ≤ (1 / 2 : ℝ) ^ (istar - 1) := hmin
      have h2 : (2 : ℝ) ^ istar = 2 * 2 ^ (istar - 1) := by
        rw [← pow_succ']; congr 1; omega
      have h3 : (1 / 2 : ℝ) ^ (istar - 1) = 1 / 2 ^ (istar - 1) := by rw [one_div_pow]
      rw [h3, le_div_iff₀ (by positivity)] at h1
      rw [h2, le_div_iff₀ hθpos]
      nlinarith [h1]
  have hmain := searchLoop_expCost ans κ D s i₀ hi₀1 hlate fuel
  refine hmain.trans ?_
  have : (17 : ℝ≥0∞) * (((κ * (Nat.sqrt s + 1) : ℕ) : ℝ≥0∞) * 2 ^ i₀) =
      ENNReal.ofReal (17 * ((κ * (Nat.sqrt s + 1) : ℕ) : ℝ) * 2 ^ i₀) := by
    generalize κ * (Nat.sqrt s + 1) = n
    rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow (by norm_num),
      ENNReal.ofReal_natCast]
    simp
    ring
  rw [this]
  refine ENNReal.ofReal_le_ofReal ?_
  have hc0 : (0 : ℝ) ≤ ((κ * (Nat.sqrt s + 1) : ℕ) : ℝ) := Nat.cast_nonneg _
  calc 17 * ((κ * (Nat.sqrt s + 1) : ℕ) : ℝ) * 2 ^ i₀
      ≤ 17 * ((κ * (Nat.sqrt s + 1) : ℕ) : ℝ) * (8 / θ) := by gcongr
    _ ≤ 17 * ((κ * (Nat.sqrt s + 1) : ℕ) : ℝ) * (8 / Real.sqrt ε) := by
        gcongr
    _ = _ := by ring

end Spec

end CollList
