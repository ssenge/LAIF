import Targets.Defs
import CollList.Content

/-!
# T06: the final search that certifies that no class is left

When a class is left in `D`, the marked fraction `ε` of the `r`-subsets satisfies `√ε >= r / (2N)` by Lemma 2,
so every precision `2^(-i) <= r / (8N)` is below `θ/4` with `sin² θ = ε`. From such a level on, each level fails
with probability at most `2/3`, so `n` levels fail with probability at most `(2/3)^(2n)` (each level is run
twice), and `⌈4 ln N⌉` repetitions of the whole search leave error at most `N^(-3)`. A search with `fuel`
levels costs at most `4 κ 2^fuel (⌊√s⌋ + 1)`, which is `O(κ N / √r)` for `2^fuel <= 16 N / r`.
Proof: README, Section 2, last sentence ("when no class is left a precision
r/(8N) certifies this with error N^(-3) after O(log N) repetitions, in Õ(N/√r) time").
-/

namespace Targets
open CollList CollListMain QueryModel QueryModel.Prog
open scoped ENNReal

variable {α β : Type} [DecidableEq α] [DecidableEq β]

/-- The precision `r/(8N)` is below `θ/4` as soon as a class is left. -/
theorem empty_precision {D : Finset α} {f : α → β} {r N : ℕ} {i : ℕ} (h2 : 2 ≤ r) (hrD : r ≤ D.card)
    (hDN : D.card ≤ N) (hL : 1 ≤ (classes D f).card) (hi : (1 / 2 : ℝ) ^ i ≤ (r : ℝ) / (8 * N)) :
    (1 / 2 : ℝ) ^ i < Real.arcsin (Real.sqrt (markedFrac f D r)) / 4 := by
  have hP : 0 < D.card := by omega
  have hN : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hl2 := lemma2 h2 hrD hL
  have hq := pairProb_ge h2 hrD
  have hPR : (0 : ℝ) < D.card := by exact_mod_cast hP
  have hrR : (2 : ℝ) ≤ r := by exact_mod_cast h2
  have hrPR : (r : ℝ) ≤ D.card := by exact_mod_cast hrD
  have hPN : (D.card : ℝ) ≤ N := by exact_mod_cast hDN
  have hq1 : (r : ℝ) ^ 2 / (2 * (D.card : ℝ) ^ 2) ≤ 1 / 2 := by
    rw [div_le_iff₀ (by positivity)]
    nlinarith
  have hε : (r : ℝ) ^ 2 / (4 * (D.card : ℝ) ^ 2) ≤ markedFrac f D r := by
    unfold markedFrac
    refine le_trans ?_ hl2
    have : (r : ℝ) ^ 2 / (2 * (D.card : ℝ) ^ 2) ≤ min 1 (((classes D f).card : ℝ) * pairProb D.card r) := by
      refine le_min (by linarith) ?_
      have h1 : (1 : ℝ) ≤ (classes D f).card := by exact_mod_cast hL
      have hq0 : 0 ≤ pairProb D.card r := le_trans (by positivity) hq
      nlinarith
    have e : (r : ℝ) ^ 2 / (4 * (D.card : ℝ) ^ 2) = ((r : ℝ) ^ 2 / (2 * (D.card : ℝ) ^ 2)) / 2 := by
      rw [div_div]; congr 1; ring
    rw [e]; linarith
  set x : ℝ := (r : ℝ) / (2 * N) with hx
  have hx0 : 0 < x := by positivity
  have hx1 : x ≤ 1 / 2 := by
    rw [hx, div_le_iff₀ (by positivity)]
    have : (r : ℝ) ≤ N := hrPR.trans hPN
    linarith
  have hxs : x ≤ Real.sqrt (markedFrac f D r) := by
    apply Real.le_sqrt_of_sq_le
    refine le_trans ?_ hε
    have h3 : (r : ℝ) ^ 2 / (4 * (D.card : ℝ) ^ 2) = ((r : ℝ) / (2 * D.card)) ^ 2 := by
      field_simp <;> norm_num
    rw [h3, hx]
    apply pow_le_pow_left₀ (by positivity)
    apply div_le_div_of_nonneg_left (by positivity) (by positivity)
    linarith
  have harc : x < Real.arcsin x := by
    have hp : 0 < Real.arcsin x := Real.arcsin_pos.2 hx0
    have := Real.sin_lt hp
    rwa [Real.sin_arcsin (by linarith) (by linarith)] at this
  have hmono : Real.arcsin x ≤ Real.arcsin (Real.sqrt (markedFrac f D r)) := Real.arcsin_le_arcsin hxs
  have hi' : (1 / 2 : ℝ) ^ i ≤ x / 4 := by
    refine hi.trans (le_of_eq ?_)
    rw [hx]; field_simp <;> norm_num
  linarith

/-- From a level with precision below `θ/4` on, `n` levels, each run twice, all fail with probability at most
`(2/3)^(2n)`. -/
theorem search_fail_prob {f : α → β} {ans : (q : LQ α) → PMF (Option (Finset α))}
    (hspec : PhaseSearchSpec f ans) (cost : LQ α → ℕ) (D : Finset α) (s i₀ n : ℕ)
    (h0 : 0 < markedFrac f D s) (h1 : markedFrac f D s ≤ 1 / 2)
    (hi : (1 / 2 : ℝ) ^ i₀ < Real.arcsin (Real.sqrt (markedFrac f D s)) / 4) :
    (eval ans cost (searchLoop D s i₀ n)).toOuterMeasure {z | z.1 = none} ≤ (2 / 3 : ℝ≥0∞) ^ (2 * n) := by
  have hlate : ∀ i, i₀ ≤ i → ans ⟨D, s, i⟩ none ≤ 2 / 3 := by
    intro i hi'
    refine hspec D s i h0 h1 ?_
    have : (1 / 2 : ℝ) ^ i ≤ (1 / 2 : ℝ) ^ i₀ :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) hi'
    exact this.trans_lt hi
  have hmap : ∀ (c : ℕ) (p : Prog (LQ α) (LR α) (Option (Finset α))),
      ((eval ans cost p).map (fun z => (z.1, z.2 + c))).toOuterMeasure {z | z.1 = none} =
        (eval ans cost p).toOuterMeasure {z | z.1 = none} := by
    intro c p
    rw [PMF.toOuterMeasure_map_apply]
    rfl
  have hz : ∀ (c : ℕ) (X : Finset α),
      ((eval ans cost (Prog.pure (some X) : Prog (LQ α) (LR α) (Option (Finset α)))).map
        (fun z => (z.1, z.2 + c))).toOuterMeasure {z | z.1 = none} = 0 := by
    intro c X
    rw [hmap]
    simp [eval, PMF.toOuterMeasure_pure_apply]
  have hsum : ∀ (p : PMF (Option (Finset α))) (k : Option (Finset α) → ℝ≥0∞),
      (∀ x, k (some x) = 0) → ∑' r, p r * k r = p none * k none := by
    intro p k hk
    refine tsum_eq_single none ?_
    rintro (_ | x) hx
    · exact absurd rfl hx
    · simp [hk]
  have key : ∀ n i, i₀ ≤ i →
      (eval ans cost (searchLoop D s i n)).toOuterMeasure {z | z.1 = none} ≤ (2 / 3 : ℝ≥0∞) ^ (2 * n) := by
    intro n
    induction n with
    | zero =>
      intro i _
      simp [searchLoop, eval, PMF.toOuterMeasure_pure_apply]
    | succ n ih =>
      intro i hi'
      have hp := hlate i hi'
      have hrest := ih (i + 1) (by omega)
      rw [searchLoop, eval, PMF.toOuterMeasure_bind_apply]
      rw [hsum _ _ (fun X => hz _ X)]
      simp only [hmap]
      rw [eval, PMF.toOuterMeasure_bind_apply]
      rw [hsum _ _ (fun X => hz _ X)]
      simp only [hmap]
      calc _ ≤ (2 / 3 : ℝ≥0∞) * ((2 / 3 : ℝ≥0∞) * (2 / 3 : ℝ≥0∞) ^ (2 * n)) := by gcongr
        _ = _ := by rw [show 2 * (n + 1) = 2 * n + 1 + 1 by ring, pow_succ, pow_succ]; ring
  exact key n i₀ le_rfl

/-- Every run of a search with `fuel` levels costs at most `4 κ 2^fuel (⌊√s⌋ + 1)`. -/
theorem search_cost_cap (κ : ℕ) (D : Finset α) (s fuel : ℕ) :
    CostLE (levelCost κ) (searchLoop D s 1 fuel) (4 * κ * 2 ^ fuel * (Nat.sqrt s + 1)) := by
  classical
  set c := κ * (Nat.sqrt s + 1) with hc
  have key : ∀ fuel i, CostLE (levelCost κ) (searchLoop D s i fuel) (2 * c * 2 ^ i * (2 ^ fuel - 1)) := by
    intro fuel
    induction fuel with
    | zero => intro i; simp [searchLoop]; exact CostLE.pure _ _
    | succ fuel ih =>
      intro i
      obtain ⟨m, hm⟩ : ∃ m, 2 ^ fuel = m + 1 := ⟨2 ^ fuel - 1, by have := Nat.one_le_two_pow (n := fuel); omega⟩
      have hlc : levelCost κ (⟨D, s, i⟩ : LQ α) = c * 2 ^ i := by
        simp [levelCost, hc]; ring
      have hn : 2 * c * 2 ^ i * (2 ^ (fuel + 1) - 1) = c * 2 ^ i * (4 * m + 2) := by
        rw [pow_succ, hm]
        have : (m + 1) * 2 - 1 = 2 * m + 1 := by omega
        rw [this]; ring
      have hn2 : c * 2 ^ i * (4 * m + 2) - c * 2 ^ i - c * 2 ^ i = 2 * c * 2 ^ (i + 1) * m := by
        rw [pow_succ]
        have : c * 2 ^ i * (4 * m + 2) = c * 2 ^ i * (4 * m) + c * 2 ^ i + c * 2 ^ i := by ring
        rw [this]
        simp only [Nat.add_sub_cancel]
        ring
      rw [searchLoop, hn]
      refine CostLE.query _ _ _ (by rw [hlc]; exact Nat.le_mul_of_pos_right _ (by omega)) ?_
      intro r1
      rcases r1 with _ | X
      · simp only
        refine CostLE.query _ _ _ ?_ ?_
        · rw [hlc]
          have : c * 2 ^ i * (4 * m + 2) = c * 2 ^ i * (4 * m) + c * 2 ^ i + c * 2 ^ i := by ring
          omega
        · intro r2
          rcases r2 with _ | X
          · simp only
            have := ih (i + 1)
            rw [hlc, hn2]
            have h2 : 2 ^ fuel - 1 = m := by omega
            rw [h2] at this
            exact this
          · exact CostLE.pure _ _
      · exact CostLE.pure _ _
  refine CostLE.mono (levelCost κ) (key fuel 1) ?_
  have h1 : 2 ^ fuel - 1 ≤ 2 ^ fuel := Nat.sub_le _ _
  calc 2 * c * 2 ^ 1 * (2 ^ fuel - 1) ≤ 2 * c * 2 ^ 1 * 2 ^ fuel := Nat.mul_le_mul_left _ h1
    _ = 4 * κ * 2 ^ fuel * (Nat.sqrt s + 1) := by rw [hc]; ring

/-- Repetitions: `(4/9)^reps <= N^(-3)` for `reps >= 4 ln N`. -/
theorem search_reps {N reps : ℝ} (hN : 2 ≤ N) (h : 4 * Real.log N ≤ reps) :
    (4 / 9 : ℝ) ^ reps ≤ N ^ (-3 : ℝ) := by
  have hlog : (3 : ℝ) / 4 ≤ Real.log (9 / 4) := by
    rw [Real.le_log_iff_exp_le (by norm_num)]
    have he : Real.exp 1 < 2.7182818286 := Real.exp_one_lt_d9
    have h4 : (Real.exp (3 / 4)) ^ 4 = (Real.exp 1) ^ 3 := by
      rw [← Real.exp_nat_mul, ← Real.exp_nat_mul]; norm_num
    have h5 : (Real.exp 1) ^ 3 < (9 / 4 : ℝ) ^ 4 := by
      have : (Real.exp 1) ^ 3 < (2.7182818286 : ℝ) ^ 3 := by
        gcongr
      refine this.trans ?_; norm_num
    have : Real.exp (3 / 4) < 9 / 4 := by
      refine lt_of_pow_lt_pow_left₀ 4 (by norm_num) ?_
      rw [h4]; exact h5
    exact this.le
  have hN0 : 0 < N := by linarith
  have hlogN : 0 ≤ Real.log N := Real.log_nonneg (by linarith)
  have h49 : Real.log (4 / 9) = - Real.log (9 / 4) := by
    rw [← Real.log_inv]; norm_num
  rw [Real.rpow_def_of_pos (by norm_num), Real.rpow_def_of_pos hN0, Real.exp_le_exp]
  rw [h49]
  have hr0 : 0 ≤ reps := by linarith
  have hL0 : 0 ≤ Real.log (9 / 4) := by linarith
  nlinarith [mul_le_mul_of_nonneg_left h hL0, mul_nonneg hlogN (sub_nonneg.2 hlog)]

/-- Non-vacuity: for `D = {0,1,2,3}`, `f x = x / 2`, `r = 2` the precision `r/(8N)` with `N = 4` and `i = 4`
is below `θ/4`. -/
theorem empty_precision_content :
    (1 / 2 : ℝ) ^ 4 < Real.arcsin (Real.sqrt (markedFrac (fun x : ℕ => x / 2) (Finset.range 4) 2)) / 4 := by
  have hcl : 1 ≤ (classes (Finset.range 4) (fun x : ℕ => x / 2)).card := by decide +kernel
  have := empty_precision (D := Finset.range 4) (f := fun x : ℕ => x / 2) (r := 2) (N := 4) (i := 4)
    (by norm_num) (by simp) (by simp) hcl (by norm_num)
  exact this

/-- Failing case: with no class left the marked fraction is `0` and the conclusion fails. -/
theorem empty_precision_needs_class : ¬ ((1 / 2 : ℝ) ^ 4 <
    Real.arcsin (Real.sqrt (markedFrac (id : ℕ → ℕ) (Finset.range 4) 2)) / 4) := by
  have h0 : markedFrac (id : ℕ → ℕ) (Finset.range 4) 2 = 0 := by
    unfold markedFrac
    have : markedCount (Finset.range 4) (id : ℕ → ℕ) 2 = 0 := by
      rw [markedCount_eq']
      decide +kernel
    rw [this]; simp
  rw [h0]
  simp

end Targets
