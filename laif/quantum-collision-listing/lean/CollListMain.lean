import Mathlib
import CollList
/-! Cost accounting of Theorem 1 and Corollary 2 of quantum-collision-listing: real inequalities over the stage structure.
The per-stage expected cost (from Lemma 2, `search_expCost` and the sum of l^(-1/2)) enters as the hypothesis `hc` of `listing_total_cost`. -/
namespace CollListMain
open Real

/-- r_g of the proof of Theorem 1 -/
noncomputable def rg (N g : ℝ) : ℝ :=
  min (min ((⌈N ^ ((2:ℝ)/3) * g ^ ((1:ℝ)/3)⌉ : ℤ) : ℝ) ((⌈N / sqrt g⌉ : ℤ) : ℝ)) ((⌊N / 4⌋ : ℤ) : ℝ)

/-- the cost expression of one stage with guess g -/
noncomputable def stageExpr (N g : ℝ) : ℝ := rg N g + g * sqrt (rg N g) + N * sqrt (g / rg N g)

/-- The two costs cross precisely at the threshold for the guesses. -/
theorem cost_comparison {N g : ℝ} (hN : 0 < N) (hg : 0 < g) :
    sqrt N * g ^ ((3:ℝ)/4) ≤ N ^ ((2:ℝ)/3) * g ^ ((1:ℝ)/3) ↔
      g ≤ N ^ ((2:ℝ)/5) := by
  have he : N ^ ((2:ℝ)/3) = sqrt N * (N ^ ((2:ℝ)/5)) ^ ((5:ℝ)/12) := by
    rw [sqrt_eq_rpow, ← Real.rpow_mul hN.le, ← Real.rpow_add hN]
    norm_num
  have hf : g ^ ((3:ℝ)/4) = g ^ ((5:ℝ)/12) * g ^ ((1:ℝ)/3) := by
    rw [← Real.rpow_add hg]
    norm_num
  rw [he, hf, ← mul_assoc, mul_le_mul_iff_left₀ (by positivity : 0 < g ^ ((1:ℝ)/3)),
    mul_le_mul_iff_right₀ (by positivity : 0 < sqrt N)]
  exact Real.rpow_le_rpow_iff hg.le (by positivity) (by norm_num)

/-- A stage before the full scan has a subset size between two and one quarter of N.
The ceilings enlarge either unrounded candidate by a factor at most two. -/
theorem rg_bounds {N g : ℝ} (hN : 12 ≤ N) (hg : 1 ≤ g) (hgN : g < N ^ ((2:ℝ)/3)) :
    2 ≤ rg N g ∧ rg N g ≤ N / 4 ∧
    rg N g ≤ 2 * (N ^ ((2:ℝ)/3) * g ^ ((1:ℝ)/3)) ∧ rg N g ≤ 2 * (N / sqrt g) := by
  have hN1 : 1 ≤ N := by linarith
  have hN0 : 0 < N := by linarith
  have hg0 : 0 < g := by linarith
  have hs : 2 ≤ sqrt N := Real.le_sqrt_of_sq_le (by linarith)
  have ha : 2 ≤ N ^ ((2:ℝ)/3) * g ^ ((1:ℝ)/3) := by
    refine le_trans hs (le_trans ?_ (le_mul_of_one_le_right (by positivity)
      (Real.one_le_rpow hg (by norm_num : (0:ℝ) ≤ 1/3))))
    rw [sqrt_eq_rpow]
    exact Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num)
  have hg' : g ≤ N := hgN.le.trans (Real.rpow_le_self_of_one_le hN1 (by norm_num))
  have hb : 2 ≤ N / sqrt g := by
    rw [le_div_iff₀ (by positivity)]
    calc
      _ ≤ sqrt N * sqrt N := mul_le_mul hs (Real.sqrt_le_sqrt hg') (by positivity) (by positivity)
      _ = N := Real.mul_self_sqrt (by linarith)
  unfold rg
  refine ⟨le_min (le_min (ha.trans (Int.le_ceil _)) (hb.trans (Int.le_ceil _)))
    (by linarith [Int.lt_floor_add_one (N / 4)]), (min_le_right _ _).trans (Int.floor_le _),
    (min_le_left _ _).trans ((min_le_left _ _).trans ?_),
    (min_le_left _ _).trans ((min_le_right _ _).trans ?_)⟩
  · linarith [Int.ceil_lt_add_one (N ^ ((2:ℝ)/3) * g ^ ((1:ℝ)/3))]
  · linarith [Int.ceil_lt_add_one (N / sqrt g)]

section Counting

open CollList Finset

variable {α β : Type} [DecidableEq α] [DecidableEq β]

/-- Number of colliding pairs in the remaining domain. -/
noncomputable def pairCount (D : Finset α) (f : α → β) : ℝ :=
  ∑ u ∈ D.image f, ((cls D f u).card.choose 2 : ℝ)

theorem pairCount_nonneg (D : Finset α) (f : α → β) : 0 ≤ pairCount D f :=
  Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _

theorem pairCount_mono {D E : Finset α} (h : D ⊆ E) (f : α → β) :
    pairCount D f ≤ pairCount E f := by
  unfold pairCount
  calc
    _ ≤ ∑ u ∈ D.image f, ((cls E f u).card.choose 2 : ℝ) := by
      refine Finset.sum_le_sum fun u _ => Nat.cast_le.mpr (Nat.choose_le_choose 2 (card_le_card ?_))
      exact filter_subset_filter _ h
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (image_subset_image h) (fun _ _ _ => by positivity)

/-- Each marked subset contains at least one pair, counted in the moment of its class. -/
theorem marked_le_pairs {D : Finset α} (f : α → β) {r : ℕ} (h2 : 2 ≤ r) (hr : r ≤ D.card) :
    markedFrac f D r ≤ pairCount D f * pairProb D.card r := by
  classical
  have ht := choose_total_pos hr
  have hD : 2 ≤ D.card := h2.trans hr
  have hD1 : 0 < (D.card : ℝ) - 1 := by
    have : (2:ℝ) ≤ D.card := by exact_mod_cast hD
    linarith
  have hD0 : (0:ℝ) < D.card := by linarith
  unfold markedFrac pairCount
  rw [div_le_iff₀ ht, Finset.sum_mul, Finset.sum_mul]
  calc
    _ = ∑ S ∈ D.powersetCard r, (if Marked f S then (1:ℝ) else 0) := by
      simp only [Finset.sum_boole, markedCount]
    _ ≤ ∑ S ∈ D.powersetCard r, ∑ u ∈ D.image f, ((S ∩ cls D f u).card.choose 2 : ℝ) := by
      refine Finset.sum_le_sum fun S hS => ?_
      split_ifs with hm
      · have hnot := mt (unmarked_iff (f := f) (mem_powersetCard.mp hS).1).mpr (not_not.mpr hm)
        push_neg at hnot
        obtain ⟨u, hu, hc⟩ := hnot
        have hp : 1 ≤ (S ∩ cls D f u).card.choose 2 := Nat.choose_pos hc
        exact le_trans (by exact_mod_cast hp : (1:ℝ) ≤ (S ∩ cls D f u).card.choose 2)
          (Finset.single_le_sum (f := fun v => ((S ∩ cls D f v).card.choose 2 : ℝ))
            (fun v _ => Nat.cast_nonneg _) hu)
      · exact Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _
    _ = _ := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [sum_moment (Cl := cls D f u) (filter_subset _ _) hD hr]
      simp only [Nat.cast_choose_two, pairProb]
      field_simp <;> ring

/-- While at least half the domain remains, the pair probability is at most 6r²/N². -/
theorem pairProb_upper {P r : ℕ} {N : ℝ} (hN : 12 ≤ N) (hP : N/2 ≤ P) :
    pairProb P r ≤ 6 * (r:ℝ)^2 / N^2 := by
  have hp : 0 < (P:ℝ) := by linarith
  have hp' : 0 < (P:ℝ) - 1 := by linarith
  have hn : 0 < N := by linarith
  have hd : N^2 ≤ 6 * ((P:ℝ) * (P-1)) := by
    nlinarith [pow_le_pow_left₀ (by positivity : 0 ≤ N/2) hP 2,
      mul_nonneg hp.le (by linarith : 0 ≤ (P:ℝ)-3)]
  unfold pairProb
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith only [mul_le_mul_of_nonneg_left hd (sq_nonneg (r:ℝ)),
    mul_nonneg (Nat.cast_nonneg (α := ℝ) r) (sq_nonneg N)]

/-- The factor twelve for the change in pair probability within a stage. -/
theorem pairProb_growth {P P₀ r s : ℕ} {N : ℝ} (hN : 12 ≤ N) (hP : N/2 ≤ P)
    (hP₀ : (P₀:ℝ) ≤ N) (hr : 2 ≤ r) (hrP : r ≤ P₀) (hs : s ≤ r) :
    pairProb P s ≤ 12 * pairProb P₀ r := by
  have hPpos : (0:ℝ) < P₀ := by exact_mod_cast (by omega : 0 < P₀)
  have hn : 0 < N := by linarith
  calc
    _ ≤ 6 * (s:ℝ)^2 / N^2 := pairProb_upper hN hP
    _ ≤ 6 * (r:ℝ)^2 / (P₀:ℝ)^2 := by gcongr
    _ = 12 * ((r:ℝ)^2 / (2 * (P₀:ℝ)^2)) := by field_simp <;> ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (pairProb_ge hr hrP) (by norm_num)

/-- A passed test and negative association at the start suffice for all later searches. -/
theorem search_marked_bound {D D₀ : Finset α} {f : α → β} {N : ℝ} {r s : ℕ}
    (hN : 12 ≤ N) (hD : N/2 ≤ D.card) (hD₀ : (D₀.card:ℝ) ≤ N) (hsub : D ⊆ D₀)
    (hr : 2*r ≤ D₀.card) (hs : 2 ≤ s) (hsr : s ≤ r) (hsD : s ≤ D.card)
    (hna : NegAssocSample D₀ r) (htest : markedFrac f D₀ r ≤ 2 * (1/1500)) :
    markedFrac f D s ≤ 3/8 := by
  have hq := pairProb_growth hN hD hD₀ (hs.trans hsr) (by omega) hsr
  have hq0 : 0 ≤ pairProb D.card s :=
    le_trans (by positivity) (pairProb_ge hs hsD)
  have hμ : pairCount D₀ f * pairProb D₀.card r ≤ 1/32 := by
    rw [pairCount, Finset.sum_mul]
    exact lemma3 hr hna htest
  calc
    _ ≤ _ := marked_le_pairs f hs hsD
    _ ≤ pairCount D₀ f * (12 * pairProb D₀.card r) :=
      mul_le_mul (pairCount_mono hsub f) hq hq0 (pairCount_nonneg _ _)
    _ ≤ _ := by linarith only [hμ]

/-- A failed test forces g ≤ 32K/η. -/
theorem failed_test_bound {D : Finset α} {f : α → β} {N g K η : ℝ} {r : ℕ}
    (hN : 12 ≤ N) (hg : 1 ≤ g) (hgN : g < N ^ ((2:ℝ)/3)) (hD : N/2 ≤ D.card)
    (hr : (r:ℝ) = rg N g) (hK : pairCount D f ≤ K) (hη : 0 < η)
    (hfail : η < markedFrac f D r) : g ≤ 32 * K / η := by
  obtain ⟨h2, hcap, -, hceil⟩ := rg_bounds hN hg hgN
  rw [← hr] at h2 hcap hceil
  have hr2 : 2 ≤ r := by exact_mod_cast h2
  have hrD : r ≤ D.card := by exact_mod_cast (by linarith : (r:ℝ) ≤ D.card)
  have hg0 : 0 < g := by linarith
  have hn : 0 < N := by linarith
  have hk := (pairCount_nonneg D f).trans hK
  have hq : pairProb D.card r ≤ 32/g := by
    calc
      _ ≤ 6 * (r:ℝ)^2 / N^2 := pairProb_upper hN hD
      _ ≤ 8 * (2 * (N / sqrt g))^2 / N^2 := by gcongr <;> norm_num
      _ = 32/g := by rw [mul_pow, div_pow, Real.sq_sqrt hg0.le]; field_simp <;> ring
  have hq0 : 0 ≤ pairProb D.card r := le_trans (by positivity) (pairProb_ge hr2 hrD)
  have he := hfail.le.trans ((marked_le_pairs f hr2 hrD).trans (mul_le_mul hK hq hq0 hk))
  rw [← mul_div_assoc, le_div_iff₀ hg0] at he
  rw [le_div_iff₀ hη]
  linarith only [he]

end Counting

/-- The next guess follows either a failed test or the removal of at least twice the guess. -/
theorem next_guess_bound {K g : ℝ} (hK : 0 ≤ K)
    (h : g ≤ 32 * K / (1/1500) ∨ 2*g ≤ K) : 2*g ≤ 96000 * K := by
  rcases h with h | h <;> linarith

/-- The expected cost scale of a find with at least l classes remaining. -/
noncomputable def findRate (N r l : ℝ) : ℝ := sqrt r + N / sqrt r * (1 / sqrt l)

/-- Lemma 2 in the units of the stage, allowing the subset size to shrink by half. -/
theorem find_rate_bound {N r l ε : ℝ} (hN : 0 < N) (hr : 0 < r) (hl : 0 < l)
    (he : min 1 (l * (r^2 / (8 * N^2))) / 2 ≤ ε) :
    0 < ε ∧ sqrt r / sqrt ε ≤ 4 * findRate N r l := by
  have he0 : 0 < ε := lt_of_lt_of_le (by positivity) he
  refine ⟨he0, ?_⟩
  unfold findRate
  rcases le_total 1 (l * (r^2 / (8 * N^2))) with h | h
  · rw [min_eq_left h] at he
    have hs : 1 / 2 ≤ sqrt ε := Real.le_sqrt_of_sq_le (by linarith)
    rw [div_le_iff₀ (by positivity)]
    calc
      _ ≤ 4 * (sqrt r + N / sqrt r * (1 / sqrt l)) * (1 / 2) := by
        linarith [Real.sqrt_nonneg r, show 0 ≤ N / sqrt r * (1 / sqrt l) by positivity]
      _ ≤ _ := mul_le_mul_of_nonneg_left hs (by positivity)
  · rw [min_eq_right h] at he
    have hs : sqrt l * r / (4 * N) ≤ sqrt ε := by
      apply Real.le_sqrt_of_sq_le
      rw [div_pow, mul_pow, Real.sq_sqrt hl.le]
      refine le_trans (le_of_eq ?_) he
      field_simp <;> ring
    rw [div_le_iff₀ (by positivity)]
    calc
      _ = 4 * (N / sqrt r * (1 / sqrt l)) * (sqrt l * r / (4 * N)) := by
        field_simp <;> nlinarith [Real.sq_sqrt hr.le]
      _ ≤ _ := mul_le_mul (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left
        (Real.sqrt_nonneg r)) (by norm_num)) hs (by positivity) (by positivity)

section Searches

open CollList QueryModel.Prog
open scoped ENNReal

/-- Magniez, Nayak, Roland and Santha [3, Theorem 1], with the walk of [1].
At precision 2^(-i), a level uses at most κ 2^i (⌊√s⌋ + 1) units of time. -/
def MNRSIterateCost {α : Type} (actual : LQ α → ℕ) (κ : ℕ) : Prop :=
  ∀ q, actual q ≤ levelCost κ q

theorem level_cost_bound {α : Type} {actual : LQ α → ℕ} {κ : ℕ}
    (hc : MNRSIterateCost actual κ) (ans : (q : LQ α) → PMF (Option (Finset α)))
    (p : QueryModel.Prog (LQ α) (LR α) (Option (Finset α))) :
    expCost ans actual p ≤ expCost ans (levelCost κ) p := by
  induction p with
  | pure x => simp [expCost_pure]
  | query q cont ih =>
    rw [expCost_query, expCost_query]
    exact ENNReal.tsum_le_tsum fun x =>
      mul_le_mul' le_rfl (add_le_add (Nat.cast_le.mpr (hc q)) (ih x))

theorem MNRSIterateCost_content (κ : ℕ) :
    MNRSIterateCost (α := ℕ) (levelCost κ) κ := fun _ => le_rfl

/-- The expected cost from the MNRS phase search [3, Theorem 1] with two trials at each level. -/
theorem find_expCost {α β : Type} [DecidableEq α] [DecidableEq β] {f : α → β}
    {ans : (q : LQ α) → PMF (Option (Finset α))} (hspec : PhaseSearchSpec f ans)
    (κ : ℕ) {actual : LQ α → ℕ} (hc : MNRSIterateCost actual κ)
    (D : Finset α) (s fuel : ℕ) {N r l : ℝ}
    (hN : (D.card:ℝ) ≤ N) (hs : 2 ≤ s) (hsD : s ≤ D.card)
    (hlo : r/2 ≤ s) (hhi : (s:ℝ) ≤ r)
    (hl : 1 ≤ l) (hlD : l ≤ (classes D f).card) (he : markedFrac f D s ≤ 1/2) :
    expCost ans actual (searchLoop D s 1 fuel) ≤
      ENNReal.ofReal (1088 * (κ:ℝ) * findRate N r l) := by
  have hL : 1 ≤ (classes D f).card := by exact_mod_cast hl.trans hlD
  have hs2 : (2:ℝ) ≤ s := by exact_mod_cast hs
  have hD0 : (0:ℝ) < D.card := by exact_mod_cast (by omega : 0 < D.card)
  have hn := hD0.trans_le hN
  have hr : 0 < r := by linarith
  have hl0 : 0 < l := by linarith
  have hq : r^2 / (8 * N^2) ≤ pairProb D.card s := by
    calc
      _ = (r/2)^2 / (2 * N^2) := by field_simp <;> ring
      _ ≤ (s:ℝ)^2 / (2 * (D.card:ℝ)^2) := by gcongr
      _ ≤ _ := pairProb_ge hs hsD
  have hmark : min 1 (l * (r^2 / (8 * N^2))) / 2 ≤ markedFrac f D s := by
    refine le_trans ?_ (lemma2 (f := f) hs hsD hL)
    exact div_le_div_of_nonneg_right (min_le_min le_rfl
      (mul_le_mul hlD hq (by positivity) (by positivity))) (by norm_num)
  obtain ⟨he0, hrate⟩ := find_rate_bound hn hr hl0 hmark
  have hsqrt : (Nat.sqrt s : ℝ) ≤ sqrt r := by
    apply Real.le_sqrt_of_sq_le
    exact le_trans (by exact_mod_cast Nat.sqrt_le' s : (Nat.sqrt s:ℝ)^2 ≤ s) hhi
  have hround : (Nat.sqrt s:ℝ) + 1 ≤ 2 * sqrt r := by
    linarith [Real.le_sqrt_of_sq_le (by linarith : (1:ℝ)^2 ≤ r)]
  refine (level_cost_bound hc ans _).trans ?_
  refine (search_expCost hspec κ D s he0 he fuel).trans (ENNReal.ofReal_le_ofReal ?_)
  push_cast
  calc
    _ ≤ 136 * ((κ:ℝ) * (2 * sqrt r)) / sqrt (markedFrac f D s) := by gcongr
    _ = (272 * (κ:ℝ)) * (sqrt r / sqrt (markedFrac f D s)) := by ring
    _ ≤ (272 * (κ:ℝ)) * (4 * findRate N r l) := mul_le_mul_of_nonneg_left hrate (by positivity)
    _ = _ := by ring

end Searches

/-- Summing from the last successful search backwards. -/
theorem find_sum {N g r : ℝ} {k : ℕ} (hN : 0 ≤ N) (hg : 1 ≤ g) (hr : 0 < r)
    (hk : (k:ℝ) ≤ 2*g) :
    ∑ i ∈ Finset.range k, findRate N r ((i:ℝ)+1) ≤ 2 * g * sqrt r + 4 * N * sqrt (g/r) := by
  have hg0 : 0 < g := by linarith
  have hsk : sqrt (k:ℝ) ≤ 2 * sqrt g := by
    rw [Real.sqrt_le_iff, mul_pow, Real.sq_sqrt hg0.le]
    exact ⟨by positivity, by linarith⟩
  unfold findRate
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← Finset.mul_sum]
  calc
    _ ≤ 2 * g * sqrt r + N / sqrt r * (2 * (2 * sqrt g)) := by
      exact add_le_add (mul_le_mul_of_nonneg_right hk (by positivity))
        (mul_le_mul_of_nonneg_left ((CollList.reuse_sum k).trans
          (mul_le_mul_of_nonneg_left hsk (by norm_num))) (by positivity))
    _ = _ := by rw [Real.sqrt_div hg0.le]; ring

/-- Each new setup consumes at least half the initial subset. -/
theorem restart_cost {r removed resets : ℝ} (h : resets * (r/2) ≤ removed) :
    resets * r ≤ 2 * removed := by linarith

/-- A setup, a final empty search and at most twice the guess in successful searches. -/
theorem walk_stage_cost {N g : ℝ} {k : ℕ} (hN : 12 ≤ N) (hg : 1 ≤ g)
    (hgN : g < N ^ ((2:ℝ)/3)) (hk : (k:ℝ) ≤ 2*g) :
    rg N g + N / sqrt (rg N g) + (∑ i ∈ Finset.range k, findRate N (rg N g) ((i:ℝ)+1)) ≤
      5 * stageExpr N g := by
  have hn : 0 < N := by linarith
  have hg0 : 0 < g := by linarith
  have hr : 0 < rg N g := by linarith [(rg_bounds hN hg hgN).1]
  have hlast : N / sqrt (rg N g) ≤ N * sqrt (g / rg N g) := by
    rw [Real.sqrt_div hg0.le, ← mul_div_assoc]
    exact div_le_div_of_nonneg_right (le_mul_of_one_le_right hn.le
      (Real.le_sqrt_of_sq_le (by linarith))) (by positivity)
  have hsum := find_sum hn.le hg hr hk
  unfold stageExpr
  linarith only [hsum, hlast, hr, show 0 ≤ g * sqrt (rg N g) by positivity]

/-- The cube of the first candidate and the product of the second candidate
with the square of its cost both equal the numerator of the squared search cost. -/
theorem balance_identities {N g : ℝ} (hN : 0 < N) (hg : 0 < g) :
    (N ^ ((2:ℝ)/3) * g ^ ((1:ℝ)/3)) ^ 3 = N ^ 2 * g ∧
    (sqrt N * g ^ ((3:ℝ)/4)) ^ 2 = g ^ 2 * (N / sqrt g) ∧
    (sqrt N * g ^ ((3:ℝ)/4)) ^ 2 * (N / sqrt g) = N ^ 2 * g := by
  have ht : (sqrt N * g ^ ((3:ℝ)/4)) ^ 2 = N * (g * sqrt g) := by
    rw [mul_pow, Real.sq_sqrt hN.le, ← Real.rpow_mul_natCast hg.le,
      show (3:ℝ)/4 * ↑(2:ℕ) = 1 + 1/2 by norm_num, Real.rpow_add hg, Real.rpow_one,
      ← Real.sqrt_eq_rpow]
  refine ⟨?_, ?_, ?_⟩
  · rw [mul_pow, ← Real.rpow_mul_natCast hN.le, ← Real.rpow_mul_natCast hg.le,
      show (2:ℝ)/3 * ↑(3:ℕ) = 2 by norm_num, show (1:ℝ)/3 * ↑(3:ℕ) = 1 by norm_num,
      Real.rpow_two, Real.rpow_one]
  · rw [ht, ← mul_div_assoc, eq_div_iff (by positivity)]
    linear_combination N * g * Real.sq_sqrt hg.le
  · rw [ht]
    field_simp

/-- Rounding down the cap loses at most a factor eight against the smaller candidate. -/
theorem rg_lower {N g : ℝ} (hN : 12 ≤ N) (hg : 1 ≤ g) :
    min (N ^ ((2:ℝ)/3) * g ^ ((1:ℝ)/3)) (N / sqrt g) ≤ 8 * rg N g := by
  have hN0 : 0 ≤ N := by linarith
  have hg0 : 0 < g := by linarith
  have hb : N / sqrt g ≤ N := div_le_self hN0 (Real.le_sqrt_of_sq_le (by linarith))
  rw [← div_le_iff₀' (by norm_num : (0:ℝ) < 8)]
  unfold rg
  refine le_min (le_min ?_ ?_) ?_
  · refine (div_le_self ?_ (by norm_num : (1:ℝ) ≤ 8)).trans ((min_le_left _ _).trans (Int.le_ceil _))
    positivity
  · refine (div_le_self ?_ (by norm_num : (1:ℝ) ≤ 8)).trans ((min_le_right _ _).trans (Int.le_ceil _))
    positivity
  · refine (div_le_div_of_nonneg_right ((min_le_right _ _).trans hb) (by norm_num : (0:ℝ) ≤ 8)).trans ?_
    linarith [Int.lt_floor_add_one (N / 4)]

/-- Bounding the three terms by two, two and three times a common majorant. -/
theorem stage_majorant {N g w : ℝ} (hN : 12 ≤ N) (hg : 1 ≤ g) (hgN : g < N ^ ((2:ℝ)/3))
    (ha : N ^ ((2:ℝ)/3) * g ^ ((1:ℝ)/3) ≤ w) (ht : sqrt N * g ^ ((3:ℝ)/4) ≤ w) :
    stageExpr N g ≤ 7 * w := by
  have hN0 : 0 < N := by linarith
  have hg0 : 0 < g := by linarith
  obtain ⟨hr, -, hra, hrb⟩ := rg_bounds hN hg hgN
  obtain ⟨ha3, ht2, htb⟩ := balance_identities hN0 hg0
  have hlow := rg_lower hN hg
  set a := N ^ ((2:ℝ)/3) * g ^ ((1:ℝ)/3)
  set b := N / sqrt g
  set t := sqrt N * g ^ ((3:ℝ)/4)
  set r := rg N g
  have hr0 : 0 < r := by linarith
  have ha0 : 0 < a := by unfold a; positivity
  have ht0 : 0 < t := by unfold t; positivity
  have hb0 : 0 < b := by unfold b; positivity
  have hw : 0 < w := ha0.trans_le ha
  have hupdate : g * sqrt r ≤ 2 * w := by
    apply le_of_pow_le_pow_left₀ (by decide : (2:ℕ) ≠ 0) (by positivity)
    rw [mul_pow, Real.sq_sqrt hr0.le]
    calc
      _ ≤ g ^ 2 * (2 * b) := mul_le_mul_of_nonneg_left hrb (sq_nonneg _)
      _ = 2 * t ^ 2 := by rw [ht2]; ring
      _ ≤ 2 * w ^ 2 := by gcongr
      _ ≤ (2 * w) ^ 2 := by nlinarith [sq_nonneg w]
  have hnum : N ^ 2 * g ≤ w ^ 2 * min a b := by
    rcases le_total a b with h | h
    · rw [min_eq_left h, ← ha3, pow_succ]
      gcongr
    · rw [min_eq_right h, ← htb]
      gcongr
  have hsearch : N * sqrt (g / r) ≤ 3 * w := by
    apply le_of_pow_le_pow_left₀ (by decide : (2:ℕ) ≠ 0) (by positivity)
    rw [mul_pow, Real.sq_sqrt (by positivity), ← mul_div_assoc, div_le_iff₀ hr0]
    calc
      _ ≤ w ^ 2 * (8 * r) := hnum.trans (mul_le_mul_of_nonneg_left hlow (sq_nonneg _))
      _ ≤ (3 * w) ^ 2 * r := by nlinarith [mul_nonneg (sq_nonneg w) hr0.le]
  change r + g * sqrt r + N * sqrt (g / r) ≤ 7 * w
  linarith only [hra, ha, hupdate, hsearch]

noncomputable def stageRate (N g : ℝ) : ℝ :=
  if g ≤ N ^ ((2:ℝ)/5) then N ^ ((2:ℝ)/3) * g ^ ((1:ℝ)/3) else sqrt N * g ^ ((3:ℝ)/4)

theorem stage_rate_bound {N g : ℝ} (hN : 12 ≤ N) (hg : 1 ≤ g) (hgN : g < N ^ ((2:ℝ)/3)) :
    stageExpr N g ≤ 7 * stageRate N g := by
  have h := cost_comparison (N := N) (g := g) (by linarith) (by linarith)
  unfold stageRate
  split_ifs with hc
  · exact stage_majorant hN hg hgN le_rfl (h.mpr hc)
  · exact stage_majorant hN hg hgN (le_of_not_ge (mt h.mp hc)) le_rfl

theorem stageRate_nonneg {N g : ℝ} (hN : 0 ≤ N) (hg : 0 ≤ g) : 0 ≤ stageRate N g := by
  unfold stageRate
  split_ifs <;> positivity

/-- (A) one stage: O(N^{2/3} g^{1/3}) for g <= N^{2/5}, O(N^{1/2} g^{3/4}) otherwise (constant 60). -/
theorem stage_cost (N g : ℝ) (hN : 12 ≤ N) (hg : 1 ≤ g) (hgN : g < N ^ ((2:ℝ)/3)) :
    stageExpr N g ≤
      60 * (if g ≤ N ^ ((2:ℝ)/5) then N ^ ((2:ℝ)/3) * g ^ ((1:ℝ)/3) else sqrt N * g ^ ((3:ℝ)/4)) := by
  exact (stage_rate_bound hN hg hgN).trans
    (mul_le_mul_of_nonneg_right (by norm_num : (7:ℝ) ≤ 60)
      (stageRate_nonneg (by linarith) (by linarith)))

/-- Each successive term grows by at least 8/7. -/
theorem geometric_rate (p : ℝ) (hp : 1/3 ≤ p) (G : ℕ) :
    ∑ i ∈ Finset.range (G + 1), ((2:ℝ) ^ i) ^ p ≤ 8 * ((2:ℝ) ^ G) ^ p := by
  have hratio : (8:ℝ)/7 ≤ 2 ^ p := by
    refine le_trans ?_ (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2) hp)
    apply le_of_pow_le_pow_left₀ (by decide : (3:ℕ) ≠ 0) (by positivity)
    rw [← Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 2),
      show (1:ℝ)/3 * ↑(3:ℕ) = 1 by norm_num, Real.rpow_one]
    norm_num
  induction G with
  | zero => norm_num
  | succ G ih =>
    rw [Finset.sum_range_succ, pow_succ (2:ℝ) G, Real.mul_rpow (by positivity) (by norm_num)]
    linarith only [ih, mul_le_mul_of_nonneg_left hratio (by positivity : 0 ≤ ((2:ℝ) ^ G) ^ p)]

/-- (B) the stages g = 1, 2, 4, ..., 2^G add up (geometric sums, constant 8). -/
theorem stages_sum (N : ℝ) (hN : 12 ≤ N) (G : ℕ) :
    ∑ i ∈ Finset.range (G + 1), (if ((2:ℝ) ^ i) ≤ N ^ ((2:ℝ)/5) then N ^ ((2:ℝ)/3) * ((2:ℝ) ^ i) ^ ((1:ℝ)/3)
        else sqrt N * ((2:ℝ) ^ i) ^ ((3:ℝ)/4))
      ≤ 8 * (N ^ ((2:ℝ)/3) * ((2:ℝ) ^ G) ^ ((1:ℝ)/3) + sqrt N * ((2:ℝ) ^ G) ^ ((3:ℝ)/4)) := by
  have hN0 : 0 ≤ N := by linarith
  calc
    _ ≤ ∑ i ∈ Finset.range (G + 1),
        (N ^ ((2:ℝ)/3) * ((2:ℝ) ^ i) ^ ((1:ℝ)/3) + sqrt N * ((2:ℝ) ^ i) ^ ((3:ℝ)/4)) := by
      refine Finset.sum_le_sum fun i _ => ?_
      split_ifs
      · exact le_add_of_nonneg_right (by positivity)
      · exact le_add_of_nonneg_left (by positivity)
    _ ≤ _ := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      linarith only [mul_le_mul_of_nonneg_left (geometric_rate (1/3) le_rfl G)
        (by positivity : 0 ≤ N ^ ((2:ℝ)/3)), mul_le_mul_of_nonneg_left
          (geometric_rate (3/4) (by norm_num) G) (Real.sqrt_nonneg N)]

/-- Scaling the last guess by a factor at least one increases either term
by at most the same factor. -/
theorem guess_scale {x y d p : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hd : 1 ≤ d)
    (h : x ≤ d * y) (hp : 0 ≤ p) (hp' : p ≤ 1) : x ^ p ≤ d * y ^ p := by
  refine (Real.rpow_le_rpow hx h hp).trans ?_
  rw [Real.mul_rpow (by linarith : 0 ≤ d) hy]
  exact mul_le_mul_of_nonneg_right (Real.rpow_le_self_of_one_le hd hp') (by positivity)

/-- Each removed class contributes at least half its size to the pair count. -/
theorem removed_pairs {c : ℕ} (hc : 2 ≤ c) : (c:ℝ) ≤ 2 * (c.choose 2:ℝ) := by
  rw [Nat.cast_choose_two]
  have h : (2:ℝ) ≤ c := by exact_mod_cast hc
  nlinarith

/-- If the remaining domain has dropped below half its initial size,
the scan is covered by the square root term. -/
theorem domain_scan {N K removed : ℝ} (hn : 0 ≤ N) (hd : N/2 < removed)
    (hp : removed ≤ 2*K) : N ≤ 2 * sqrt N * sqrt K := by
  have hk : 0 < K := by linarith
  apply le_of_pow_le_pow_left₀ (by decide : (2:ℕ) ≠ 0) (by positivity)
  rw [mul_pow, mul_pow, Real.sq_sqrt hn, Real.sq_sqrt hk.le]
  nlinarith [mul_le_mul_of_nonneg_left (by linarith : N ≤ 4*K) hn]

/-- At the full scan threshold the large-guess term covers the scan. -/
theorem threshold_scan {N K d : ℝ} (hn : 0 < N) (hk : 0 ≤ K) (hd : 1 ≤ d)
    (h : N ^ ((2:ℝ)/3) ≤ d * K) :
    N ≤ d * (sqrt N * K ^ ((3:ℝ)/4)) := by
  have hs := guess_scale (by positivity) hk hd h (by norm_num : (0:ℝ) ≤ 3/4) (by norm_num)
  calc
    _ = sqrt N * (N ^ ((2:ℝ)/3)) ^ ((3:ℝ)/4) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hn.le, ← Real.rpow_add hn,
        show (1:ℝ)/2 + 2/3 * (3/4) = 1 by norm_num, Real.rpow_one]
    _ ≤ sqrt N * (d * K ^ ((3:ℝ)/4)) := mul_le_mul_of_nonneg_left hs (by positivity)
    _ = _ := by ring

/-- The sum estimate with a variable overshoot factor, including guesses following failed tests. -/
theorem listing_sum_scaled (N K C0 d : ℝ) (hN : 12 ≤ N) (hK : 0 ≤ K) (hC0 : 0 ≤ C0)
    (hd : 1 ≤ d) (I : ℕ) (hI1 : (2:ℝ) ^ I < N ^ ((2:ℝ)/3))
    (hI2 : (2:ℝ) ^ I ≤ d * (K + 1)) (cost : ℕ → ℝ)
    (hc : ∀ i ≤ I, cost i ≤ C0 * stageExpr N ((2:ℝ) ^ i)) :
    ∑ i ∈ Finset.range (I + 1), cost i ≤
      56 * d * C0 * (N ^ ((2:ℝ)/3) * (K + 1) ^ ((1:ℝ)/3) + sqrt N * (K + 1) ^ ((3:ℝ)/4)) := by
  have hN0 : 0 ≤ N := by linarith
  have h1 := guess_scale (by positivity : 0 ≤ (2:ℝ)^I) (by positivity : 0 ≤ K+1)
    hd hI2 (by norm_num : (0:ℝ) ≤ 1/3) (by norm_num)
  have h2 := guess_scale (by positivity : 0 ≤ (2:ℝ)^I) (by positivity : 0 ≤ K+1)
    hd hI2 (by norm_num : (0:ℝ) ≤ 3/4) (by norm_num)
  calc
    _ ≤ ∑ i ∈ Finset.range (I+1), (C0 * 7) * stageRate N ((2:ℝ)^i) := by
      refine Finset.sum_le_sum fun i hi => ?_
      have hi' := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
      have hiN := (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) hi').trans_lt hI1
      rw [mul_assoc]
      exact (hc i hi').trans (mul_le_mul_of_nonneg_left
        (stage_rate_bound hN (one_le_pow₀ (by norm_num)) hiN) hC0)
    _ ≤ (C0 * 7) * (8 * (N ^ ((2:ℝ)/3) * ((2:ℝ)^I) ^ ((1:ℝ)/3) +
        sqrt N * ((2:ℝ)^I) ^ ((3:ℝ)/4))) := by
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left (stages_sum N hN I) (by positivity)
    _ ≤ (C0 * 7) * (8 * (N ^ ((2:ℝ)/3) * (d * (K+1) ^ ((1:ℝ)/3)) +
        sqrt N * (d * (K+1) ^ ((3:ℝ)/4)))) := by
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        (add_le_add (mul_le_mul_of_nonneg_left h1 (by positivity))
          (mul_le_mul_of_nonneg_left h2 (by positivity))) (by norm_num)) (by positivity)
    _ = _ := by ring

/-- (C) total cost of the stages: if stage i (guess 2^i, i <= I, 2^I < N^{2/3} and 2^I <= 4(K+1)) has expected cost at most C0 * stageExpr,
the total is O(N^{2/3} (1+K)^{1/3} + N^{1/2} (1+K)^{3/4}). -/
theorem listing_total_cost (N K C0 : ℝ) (hN : 12 ≤ N) (hK : 0 ≤ K) (hC0 : 0 ≤ C0) (I : ℕ)
    (hI1 : (2:ℝ) ^ I < N ^ ((2:ℝ)/3)) (hI2 : (2:ℝ) ^ I ≤ 4 * (K + 1)) (cost : ℕ → ℝ)
    (hc : ∀ i ≤ I, cost i ≤ C0 * stageExpr N ((2:ℝ) ^ i)) :
    ∑ i ∈ Finset.range (I + 1), cost i ≤
      1000 * C0 * (N ^ ((2:ℝ)/3) * (K + 1) ^ ((1:ℝ)/3) + sqrt N * (K + 1) ^ ((3:ℝ)/4)) := by
  have hN0 : 0 ≤ N := by linarith
  refine (listing_sum_scaled N K C0 4 hN hK hC0 (by norm_num) I hI1 hI2 cost hc).trans ?_
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (by norm_num : (56:ℝ) * 4 ≤ 1000) hC0) (by positivity)

section Programs

open QueryModel QueryModel.Prog
open scoped ENNReal

variable {Q : Type} {R : Q → Type} {σ τ : Type}
variable (ans : (q : Q) → PMF (R q)) (cost : Q → ℕ)

/-- Sequential composition adds a uniform bound for the continuation. -/
theorem bind_expCost_le (p : Prog Q R σ) (k : σ → Prog Q R τ) (b : ℝ≥0∞)
    (hk : ∀ x, expCost ans cost (k x) ≤ b) :
    expCost ans cost (p.bind k) ≤ expCost ans cost p + b := by
  induction p with
  | pure x => simpa [Prog.bind, expCost_pure] using hk x
  | query q cont ih =>
    rw [Prog.bind, expCost_query, expCost_query]
    calc
      _ ≤ ∑' x, ans q x * ((cost q : ℝ≥0∞) + expCost ans cost (cont x) + b) := by
        refine ENNReal.tsum_le_tsum fun x => ?_
        rw [add_assoc]
        exact mul_le_mul' le_rfl (add_le_add le_rfl (ih x))
      _ = _ := by
        have heq : ∀ x, ans q x * ((cost q : ℝ≥0∞) + expCost ans cost (cont x) + b) =
            ans q x * ((cost q : ℝ≥0∞) + expCost ans cost (cont x)) + ans q x * b :=
          fun _ => mul_add _ _ _
        simp_rw [heq]
        rw [ENNReal.tsum_add, ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]

/-- Successive stages carry their updated domain and outputs in the state. -/
def chain (step : ℕ → σ → Prog Q R σ) (x : σ) : ℕ → Prog Q R σ
  | 0 => Prog.pure x
  | n+1 => (chain step x n).bind (step n)

theorem chain_expCost (step : ℕ → σ → Prog Q R σ) (x : σ) (n : ℕ) (b : ℕ → ℝ)
    (hb : ∀ i < n, 0 ≤ b i) (hs : ∀ i < n, ∀ y, expCost ans cost (step i y) ≤ ENNReal.ofReal (b i)) :
    expCost ans cost (chain step x n) ≤ ENNReal.ofReal (∑ i ∈ Finset.range n, b i) := by
  induction n with
  | zero => simp [chain, expCost_pure]
  | succ n ih =>
    have h := ih (fun i hi => hb i (by omega)) (fun i hi => hs i (by omega))
    have hsum : 0 ≤ ∑ i ∈ Finset.range n, b i :=
      Finset.sum_nonneg fun i hi => hb i (by have := Finset.mem_range.mp hi; omega)
    rw [chain, Finset.sum_range_succ, ENNReal.ofReal_add hsum (hb n (by omega))]
    exact (bind_expCost_le ans cost _ _ _ (hs n (by omega))).trans (add_le_add h le_rfl)

/-- Safe paths concatenate, adding their query counts. -/
theorem bind_safe {good : (q : Q) → R q → Prop} {P : σ → Prop} {T : τ → Prop}
    {p : Prog Q R σ} {k : σ → Prog Q R τ} {m n : ℕ} (hp : SafeWithin good P p m)
    (hk : ∀ x, P x → SafeWithin good T (k x) n) :
    SafeWithin good T (p.bind k) (n+m) := by
  induction hp with
  | pure x hx m =>
    have mono : ∀ {q : Prog Q R τ} {a : ℕ}, SafeWithin good T q a → SafeWithin good T q (a+m) := by
      intro q a h
      induction h with
      | pure y hy j => exact SafeWithin.pure y hy _
      | query q cont j _ ih =>
        rw [Nat.add_right_comm j 1 m]
        exact SafeWithin.query q cont _ ih
    simpa only [Prog.bind] using mono (hk x hx)
  | query q cont j _ ih =>
    rw [Prog.bind, ← Nat.add_assoc]
    exact SafeWithin.query q _ _ ih

/-- Union bound for a chain preserving the stage invariants on all good answers. -/
theorem chain_failure {good : (q : Q) → R q → Prop} {δ : ℝ≥0∞}
    (hans : GoodAnswers ans good δ) (step : ℕ → σ → Prog Q R σ)
    (P : ℕ → σ → Prop) (x : σ) (hx : P 0 x) (m n : ℕ)
    (hs : ∀ i < n, ∀ y, P i y → SafeWithin good (P (i+1)) (step i y) m) :
    (eval ans cost (chain step x n)).toOuterMeasure {z | ¬ P n z.1} ≤
      ((n*m : ℕ) : ℝ≥0∞) * δ := by
  apply fail_le ans cost hans
  induction n with
  | zero => rw [chain]; exact SafeWithin.pure x hx _
  | succ n ih =>
    rw [chain, Nat.succ_mul, Nat.add_comm (n*m) m]
    exact bind_safe (ih (fun i hi => hs i (by omega))) (hs n (by omega))

/-- Bonnetain, Chailloux, Schrottenloher and Shen [1, Section 5].
The radix tree operations for sampling and setup have linear cost up to logarithmic factors. -/
def RadixCost (setup : ℕ → σ → Prog Q R σ) (N C : ℝ) (I : ℕ) : Prop :=
  ∀ i ≤ I, ∀ x, expCost ans cost (setup i x) ≤ ENNReal.ofReal (C * rg N (2^i))

/-- Boyer, Brassard, Høyer and Tapp [6].
Finding the preimages of class u, including the final empty search, costs O(√(N cᵤ)). -/
def GroverCost (recover : ℕ → σ → Prog Q R σ) (N C : ℝ) (c : ℕ → ℕ) (L : ℕ) : Prop :=
  ∀ u < L, ∀ x, expCost ans cost (recover u x) ≤ ENNReal.ofReal (C * sqrt (N * c u))

/-- The expected cost allowance after setup for k finds and an empty search. -/
noncomputable def walkBudget (N g : ℝ) (k : ℕ) : ℝ :=
  N / sqrt (rg N g) + ∑ i ∈ Finset.range k, findRate N (rg N g) ((i:ℝ)+1)

/-- The expected cost of an adaptive sequence of stages followed by preimage recovery.
The constants include repetitions, updates and the amortized cost of rebuilding the walk. -/
theorem listing_cost (setup walk recover : ℕ → σ → Prog Q R σ) (x : σ)
    (N K C B : ℝ) (hN : 12 ≤ N) (hK : 0 ≤ K) (hC : 0 ≤ C) (hB : 0 ≤ B)
    (I L : ℕ) (k c : ℕ → ℕ) (hI : (2:ℝ)^I < N ^ ((2:ℝ)/3))
    (hprev : ∀ i < I, (2:ℝ)^i ≤ 32*K/(1/1500) ∨ 2*(2:ℝ)^i ≤ K)
    (hk : ∀ i ≤ I, (k i:ℝ) ≤ 2*(2:ℝ)^i)
    (hsetup : RadixCost ans cost setup N C I)
    (hwalk : ∀ i ≤ I, ∀ y, expCost ans cost (walk i y) ≤
      ENNReal.ofReal (C * walkBudget N (2^i) (k i)))
    (hgrover : GroverCost ans cost recover N B c L) :
    expCost ans cost ((chain (fun i y => (setup i y).bind (walk i)) x (I+1)).bind
      (fun y => chain recover y L)) ≤ ENNReal.ofReal
      (56 * 96000 * (5*C) * (N ^ ((2:ℝ)/3) * (K+1) ^ ((1:ℝ)/3) +
        sqrt N * (K+1) ^ ((3:ℝ)/4)) + B * sqrt N * ∑ u ∈ Finset.range L, sqrt (c u)) := by
  have hn : 0 < N := by linarith
  have hlast : (2:ℝ)^I ≤ 96000 * (K+1) := by
    cases I with
    | zero => rw [pow_zero]; linarith
    | succ i =>
      have h := next_guess_bound hK (hprev i (by omega))
      rw [pow_succ]
      linarith
  have hiN : ∀ i ≤ I, (2:ℝ)^i < N ^ ((2:ℝ)/3) := fun i hi =>
    (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) hi).trans_lt hI
  let b := fun i : ℕ => 5*C * stageExpr N (2^i)
  have hb : ∀ i < I+1, 0 ≤ b i := by
    intro i hi
    have hr := (rg_bounds hN (one_le_pow₀ (by norm_num)) (hiN i (by omega))).1
    have hr0 : 0 < rg N (2^i) := by linarith
    unfold b stageExpr
    positivity
  have hstage : ∀ i < I+1, ∀ y, expCost ans cost ((setup i y).bind (walk i)) ≤
      ENNReal.ofReal (b i) := by
    intro i hi y
    have hi' : i ≤ I := by omega
    have hg : (1:ℝ) ≤ 2^i := one_le_pow₀ (by norm_num)
    have hr := (rg_bounds hN hg (hiN i hi')).1
    have hr0 : 0 < rg N (2^i) := by linarith
    have hw : 0 ≤ walkBudget N (2^i) (k i) := by
      unfold walkBudget findRate
      exact add_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => by positivity)
    refine (bind_expCost_le ans cost _ _ _ (hwalk i hi')).trans ?_
    refine (add_le_add (hsetup i hi' y) le_rfl).trans ?_
    rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    unfold b walkBudget
    linarith only [mul_le_mul_of_nonneg_left (walk_stage_cost hN hg (hiN i hi') (hk i hi')) hC]
  have hsum := listing_sum_scaled N K (5*C) 96000 hN hK (by positivity)
    (by norm_num) I hI hlast b (fun _ _ => le_rfl)
  have hchain := chain_expCost ans cost (fun i y => (setup i y).bind (walk i)) x (I+1) b hb hstage
  have hrec : ∀ y, expCost ans cost (chain recover y L) ≤
      ENNReal.ofReal (B * sqrt N * ∑ u ∈ Finset.range L, sqrt (c u)) := by
    intro y
    rw [Finset.mul_sum]
    refine chain_expCost ans cost recover y L _ (fun _ _ => by positivity) ?_
    intro u hu z
    simpa only [Real.sqrt_mul hn.le, mul_assoc] using hgrover u hu z
  refine (bind_expCost_le ans cost _ _ _ hrec).trans ?_
  rw [ENNReal.ofReal_add (by positivity) (by positivity)]
  exact add_le_add (hchain.trans (ENNReal.ofReal_le_ofReal hsum)) le_rfl

end Programs

/-- (D) Corollary 2, the upper bound arithmetic: for 1 <= K <= N^{2/5}, N^{1/2} K^{3/4} <= N^{2/3} K^{1/3}. -/
theorem cor2_upper (N K : ℝ) (hN : 1 ≤ N) (hK : 1 ≤ K) (hKN : K ≤ N ^ ((2:ℝ)/5)) :
    sqrt N * K ^ ((3:ℝ)/4) ≤ N ^ ((2:ℝ)/3) * K ^ ((1:ℝ)/3) := by
  exact (cost_comparison (by linarith : 0 < N) (by linarith : 0 < K)).mpr hKN

/-- (E) Corollary 2 lower bound, Chebyshev part for K >= 64: 4V/mu^2 + V/(K-mu)^2 <= 20/K for V <= mu, K/4 <= mu <= K/2. -/
theorem cor2_chebyshev {K μ V : ℝ} (hK : 64 ≤ K) (hμ1 : K / 4 ≤ μ) (hμ2 : μ ≤ K / 2) (hV : V ≤ μ) (hV0 : 0 ≤ V) :
    4 * V / μ ^ 2 + V / (K - μ) ^ 2 ≤ 20 / K := by
  have hK0 : 0 < K := by linarith
  have hμ : 0 < μ := by linarith
  have hgap : 0 < K - μ := by linarith
  have hlo : 4 * V / μ ^ 2 ≤ 16 / K := by
    rw [div_le_div_iff₀ (by positivity) hK0]
    nlinarith only [mul_le_mul_of_nonneg_right hV hK0.le,
      mul_le_mul_of_nonneg_right hμ1 hμ.le]
  have hhi : V / (K - μ) ^ 2 ≤ 2 / K := by
    rw [div_le_div_iff₀ (by positivity) hK0]
    nlinarith only [mul_le_mul_of_nonneg_right (hV.trans hμ2) hK0.le,
      pow_le_pow_left₀ (by positivity : 0 ≤ K/2) (by linarith : K/2 ≤ K-μ) 2]
  refine (add_le_add hlo hhi).trans ?_
  rw [← add_div]
  exact div_le_div_of_nonneg_right (by norm_num) hK0.le

/-- (F) Corollary 2, small K, real arithmetic of the three cases. -/
theorem cor2_mid {K : ℝ} (h3 : 3 ≤ K) (h64 : K < 64) : 3 / 56 ≤ K / (K + 4) - K / (2 * K + 2) := by
  have hK : 0 < K := by linarith
  rw [div_sub_div _ _ (by positivity : K + 4 ≠ 0) (by positivity : 2*K + 2 ≠ 0)]
  rw [le_div_iff₀ (by positivity)]
  nlinarith [sq_nonneg (K - 3)]

theorem cor2_K1 : (1 : ℝ) / 5 - 1 / 8 = 3 / 40 := by norm_num

theorem cor2_K2 : (1 : ℝ) / 3 - 1 / 6 = 1 / 6 := by norm_num

/-- With the promise, the two stage terms together cost at most four times the first scale. -/
theorem cor2_stage_sum {N K : ℝ} (hN : 1 ≤ N) (hK : 1 ≤ K) (hKN : K ≤ N ^ ((2:ℝ)/5)) :
    N ^ ((2:ℝ)/3) * (K+1) ^ ((1:ℝ)/3) + sqrt N * (K+1) ^ ((3:ℝ)/4) ≤
      4 * (N ^ ((2:ℝ)/3) * K ^ ((1:ℝ)/3)) := by
  have hn : 0 < N := by linarith
  have hk : 0 < K := by linarith
  have hh : K+1 ≤ 2*K := by linarith
  have h1 := guess_scale (by positivity) hk.le (by norm_num) hh
    (by norm_num : (0:ℝ) ≤ 1/3) (by norm_num)
  have h2 := guess_scale (by positivity) hk.le (by norm_num) hh
    (by norm_num : (0:ℝ) ≤ 3/4) (by norm_num)
  linarith only [mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ N ^ ((2:ℝ)/3)),
    mul_le_mul_of_nonneg_left h2 (Real.sqrt_nonneg N), cor2_upper N K hN hK hKN]

/-- Probability allowance before the loss from triples and overlapping pairs. -/
noncomputable def goodMass (K : ℕ) (μ V : ℝ) : ℝ :=
  if 64 ≤ K then 1 - (4 * V / μ^2 + V / ((K:ℝ) - μ)^2)
  else if K = 1 then 1/5 - 1/8
  else if K = 2 then 1/3 - 1/6
  else (K:ℝ) / ((K:ℝ) + 4) - (K:ℝ) / (2 * (K:ℝ) + 2)

/-- The three probability estimates leave a common positive constant after a loss of at most 1/56. -/
theorem cor2_prob {K : ℕ} {μ V loss : ℝ} (hK : 1 ≤ K) (hμ1 : (K:ℝ)/4 ≤ μ)
    (hμ2 : μ ≤ (K:ℝ)/2) (hV : V ≤ μ) (hV0 : 0 ≤ V) (hloss : loss ≤ 1/56) :
    1/28 ≤ goodMass K μ V - loss := by
  unfold goodMass
  split_ifs with h64 h1 h2
  · have h64' : (64:ℝ) ≤ K := by exact_mod_cast h64
    have hk : (0:ℝ) < K := by linarith
    have h : 20 / (K:ℝ) ≤ 20/64 := by gcongr
    linarith [cor2_chebyshev h64' hμ1 hμ2 hV hV0]
  · linarith [cor2_K1]
  · linarith [cor2_K2]
  · have h3 : (3:ℝ) ≤ K := by exact_mod_cast (by omega : 3 ≤ K)
    have hlt : (K:ℝ) < 64 := by exact_mod_cast (by omega : K < 64)
    linarith [cor2_mid h3 hlt]

/-- Required number of disjoint 2-collisions for the reduction. -/
noncomputable def demand (K : ℕ) : ℕ :=
  if 64 ≤ K then ⌈(K:ℝ)/8⌉₊ else 1

theorem demand_lower (K : ℕ) : (K:ℝ) ≤ 64 * (demand K:ℝ) := by
  unfold demand
  split_ifs with h
  · linarith [Nat.le_ceil ((K:ℝ)/8), Nat.cast_nonneg (α := ℝ) K]
  · have hlt : (K:ℝ) < 64 := by exact_mod_cast (by omega : K < 64)
    rw [Nat.cast_one]
    linarith

/-- Liu and Zhandry [4, Theorem 12], for finding j disjoint 2-collisions
of a random function with range size M and constant success probability. -/
def LiuZhandry (j : ℕ) (M p queries c : ℝ) : Prop :=
  1/42 ≤ p → c * ((j:ℝ) ^ ((2:ℝ)/3) * M ^ ((1:ℝ)/3)) ≤ queries

/-- The factor 16 comes from cubing the comparison and using K ≤ 64j. -/
theorem lower_scale {N M : ℝ} {K : ℕ} (hN : 0 < N) (hM : 0 < M) (hK : 1 ≤ K)
    (hsize : N^2 ≤ M * K) :
    N ^ ((2:ℝ)/3) * (K:ℝ) ^ ((1:ℝ)/3) ≤
      16 * ((demand K:ℝ) ^ ((2:ℝ)/3) * M ^ ((1:ℝ)/3)) := by
  have hk : (0:ℝ) < K := by exact_mod_cast (by omega : 0 < K)
  have hj : (0:ℝ) < demand K := by linarith [demand_lower K]
  apply le_of_pow_le_pow_left₀ (by decide : (3:ℕ) ≠ 0) (by positivity)
  rw [(balance_identities hN hk).1, mul_pow, (balance_identities hj hM).1]
  calc
    _ ≤ M * K * K := mul_le_mul_of_nonneg_right hsize hk.le
    _ = M * (K:ℝ)^2 := by ring
    _ ≤ M * (64 * (demand K:ℝ))^2 := by
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hk.le (demand_lower K) 2) hM.le
    _ = _ := by ring

/-- The reduction multiplies the mass of promised inputs by the conditional success probability. -/
theorem cor2_lower {N M μ V loss p queries c : ℝ} {K : ℕ}
    (hN : 0 < N) (hM : 0 < M) (hK : 1 ≤ K) (hsize : N^2 ≤ M * K)
    (hμ1 : (K:ℝ)/4 ≤ μ) (hμ2 : μ ≤ (K:ℝ)/2) (hV : V ≤ μ) (hV0 : 0 ≤ V)
    (hloss : loss ≤ 1/56) (hsuccess : (2/3) * (goodMass K μ V - loss) ≤ p)
    (hc : 0 < c) (hlower : LiuZhandry (demand K) M p queries c) :
    c/16 * (N ^ ((2:ℝ)/3) * (K:ℝ) ^ ((1:ℝ)/3)) ≤ queries := by
  have hp : 1/42 ≤ p := by linarith [cor2_prob hK hμ1 hμ2 hV hV0 hloss]
  exact le_trans (by
    linarith only [mul_le_mul_of_nonneg_left (lower_scale hN hM hK hsize) hc.le])
    (hlower hp)

/-- Non-vacuity: stage_cost's hypotheses hold for N = 2^20, g = 1, where the expression is positive. -/
theorem stage_cost_content : 0 < stageExpr (2 ^ 20) 1 := by
  have hgN : (1:ℝ) < ((2:ℝ) ^ 20) ^ ((2:ℝ)/3) :=
    Real.one_lt_rpow (by norm_num) (by norm_num)
  have hr := (rg_bounds (by norm_num : (12:ℝ) ≤ 2^20) le_rfl hgN).1
  have hr0 : 0 < rg (2^20) 1 := by linarith
  unfold stageExpr
  positivity

/-- the exponent of the second term can fail the comparison above N^{2/5}: for K = N the bound of Cor 2 is false. -/
theorem cor2_upper_needs_range : ∃ N K : ℝ, 1 ≤ N ∧ 1 ≤ K ∧ N ^ ((2:ℝ)/5) < K ∧ N ^ ((2:ℝ)/3) * K ^ ((1:ℝ)/3) < sqrt N * K ^ ((3:ℝ)/4) := by
  have h : (2:ℝ) ^ ((2:ℝ)/5) < 2 := by
    simpa only [Real.rpow_one] using Real.rpow_lt_rpow_of_exponent_lt
      (by norm_num : (1:ℝ) < 2) (by norm_num : (2:ℝ)/5 < 1)
  exact ⟨2, 2, by norm_num, by norm_num, h, lt_of_not_ge
    (fun hle => (not_le_of_gt h) ((cost_comparison (by norm_num : (0:ℝ) < 2)
      (by norm_num : (0:ℝ) < 2)).mp hle))⟩

/-- The first guess gives a positive stage and meets the stopping inequalities for K = 1. -/
theorem listing_total_cost_content :
    (12:ℝ) ≤ 2^20 ∧ (2:ℝ)^0 < ((2:ℝ)^20) ^ ((2:ℝ)/3) ∧ (2:ℝ)^0 ≤ 4*(1+1) ∧
    (∀ i ≤ (0:ℕ), stageExpr (2^20) (2^i) ≤ 1 * stageExpr (2^20) (2^i)) ∧
    0 < ∑ i ∈ Finset.range (0+1), stageExpr (2^20) (2^i) := by
  refine ⟨by norm_num, ?_, by norm_num, fun i _ => by simp, ?_⟩
  · rw [pow_zero]
    exact Real.one_lt_rpow (by norm_num) (by norm_num)
  · simpa using stage_cost_content

/-- Without the cost hypothesis the total can be positive even for a zero coefficient. -/
theorem listing_total_cost_needs_cost :
    ¬ ((∑ _i ∈ Finset.range 1, (1:ℝ)) ≤
      1000 * 0 * (((2:ℝ)^20) ^ ((2:ℝ)/3) * (1+1) ^ ((1:ℝ)/3) +
        sqrt (2^20) * (1+1) ^ ((3:ℝ)/4))) := by simp

theorem stages_sum_content :
    (12:ℝ) ≤ 2^20 ∧ 0 < ∑ i ∈ Finset.range 1, stageRate (2^20) (2^i) := by
  refine ⟨by norm_num, ?_⟩
  rw [Finset.sum_range_one]
  unfold stageRate
  split_ifs <;> positivity

open CollList in
/-- Two disjoint pairs on six remaining elements give a marked fraction above η
at the first guess for N = 12. A zero pair budget would violate the bound. -/
theorem failed_test_bound_content :
    rg 12 1 = 3 ∧ pairCount (Finset.range 6) f6 = 2 ∧
    1/1500 < markedFrac f6 (Finset.range 6) 3 ∧
    (1:ℝ) ≤ 32 * 2 / (1/1500) ∧ ¬ ((1:ℝ) ≤ 32 * 0 / (1/1500)) := by
  have hg : (1:ℝ) < (12:ℝ) ^ ((2:ℝ)/3) :=
    Real.one_lt_rpow (by norm_num) (by norm_num)
  have hr : rg 12 1 = 3 := by
    apply le_antisymm
    · exact (rg_bounds (by norm_num : (12:ℝ) ≤ 12) le_rfl hg).2.1.trans (by norm_num)
    · have ha : (3:ℝ) ≤ (12:ℝ) ^ ((2:ℝ)/3) := by
        refine le_trans (Real.le_sqrt_of_sq_le (by norm_num : (3:ℝ)^2 ≤ 12)) ?_
        rw [Real.sqrt_eq_rpow]
        exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
      have hf : (3:ℤ) ≤ ⌊(12:ℝ)/4⌋ := Int.le_floor.mpr (by norm_num)
      unfold rg
      refine le_min (le_min (le_trans ?_ (Int.le_ceil _)) (le_trans ?_ (Int.le_ceil _))) ?_
      · simpa only [Real.one_rpow, mul_one] using ha
      · norm_num [Real.sqrt_one]
      · exact_mod_cast hf
  have hk : pairCount (Finset.range 6) f6 = 2 := by
    rw [pairCount, ← Nat.cast_sum]
    have h : (∑ u ∈ (Finset.range 6).image f6, (cls (Finset.range 6) f6 u).card.choose 2) = 2 := by
      decide +kernel
    rw [h] <;> norm_num
  have hm : 1/1500 < markedFrac f6 (Finset.range 6) 3 := by
    refine lt_of_lt_of_le ?_ (lemma2 (D := Finset.range 6) (f := f6) (r := 3)
      (by decide) (by norm_num [Finset.card_range]) (by rw [classes_f6]; decide))
    have hq : (↑(2:ℕ) : ℝ) * pairProb 6 3 ≤ 1 := by norm_num [pairProb]
    rw [classes_f6, Finset.card_range, min_eq_right hq]
    norm_num [pairProb]
  refine ⟨hr, hk, hm, ?_, by norm_num⟩
  exact failed_test_bound (N := 12) (r := 3) (D := Finset.range 6) (f := f6)
    le_rfl le_rfl hg (by norm_num [Finset.card_range])
    (by simpa using hr.symm) hk.le (by norm_num) hm

theorem cor2_upper_content :
    (1:ℝ) ≤ 2^20 ∧ (1:ℝ) ≤ ((2:ℝ)^20) ^ ((2:ℝ)/5) ∧
      sqrt ((2:ℝ)^20) * (1:ℝ) ^ ((3:ℝ)/4) ≤
        ((2:ℝ)^20) ^ ((2:ℝ)/3) * (1:ℝ) ^ ((1:ℝ)/3) := by
  have h : (1:ℝ) ≤ 2^20 := by norm_num
  have hk := Real.one_le_rpow h (by norm_num : (0:ℝ) ≤ 2/5)
  exact ⟨h, hk, cor2_upper _ _ h le_rfl hk⟩

theorem cor2_chebyshev_content :
    (64:ℝ)/4 ≤ 16 ∧ (16:ℝ) ≤ 64/2 ∧
    4 * (16:ℝ) / 16^2 + 16 / (64-16)^2 ≤ 20/64 ∧
    20/64 < 4 * (32:ℝ) / 16^2 + 32 / (64-16)^2 := by norm_num

theorem cor2_mid_content :
    3/56 = (3:ℝ)/(3+4) - 3/(2*3+2) ∧ (2:ℝ)/(2+4) - 2/(2*2+2) < 3/56 := by norm_num

/-- At K = 3 the probability bound is sharp for loss 1/56 and fails for loss 1/28. -/
theorem cor2_prob_content :
    1/28 ≤ goodMass 3 (3/4) (3/4) - 1/56 ∧
    goodMass 3 (3/4) (3/4) - 1/28 < 1/28 := by
  constructor
  · apply cor2_prob <;> norm_num
  · norm_num [goodMass]

theorem cor2_lower_content :
    demand 1 = 1 ∧ 1/28 ≤ goodMass 1 (1/4) 0 - 0 ∧
    LiuZhandry (demand 1) 1 1 1 1 ∧ ¬ LiuZhandry (demand 1) 1 1 0 1 := by
  norm_num [demand, goodMass, LiuZhandry]

section
open QueryModel QueryModel.Prog
open scoped ENNReal

/-- The setup and recovery specifications hold for a query costing one unit. -/
theorem listing_cost_content :
    let ans : (q : Unit) → PMF Unit := fun _ => PMF.pure ()
    let cost : Unit → ℕ := fun _ => 1
    let ask : ℕ → Unit → Prog Unit (fun _ => Unit) Unit :=
      fun _ _ => Prog.query () (fun _ => Prog.pure ())
    RadixCost ans cost ask (2^20) 1 0 ∧ GroverCost ans cost ask (2^20) 1 (fun _ => 2) 1 ∧
      expCost ans cost (ask 0 ()) = 1 := by
  intro ans cost ask
  have h : ∀ i x, expCost ans cost (ask i x) = 1 := by
    intro i x
    simp [ask, expCost_query, expCost_pure, ans, cost, PMF.pure_apply]
  refine ⟨?_, ?_, h 0 ()⟩
  · intro i hi x
    have hi0 : i = 0 := by omega
    rw [h i x, hi0, pow_zero, one_mul]
    have hr := (rg_bounds (by norm_num : (12:ℝ) ≤ 2^20) le_rfl
      (Real.one_lt_rpow (by norm_num) (by norm_num))).1
    simpa using ENNReal.ofReal_le_ofReal (by linarith : 1 ≤ rg (2^20) 1)
  · intro i _ x
    rw [h i x, one_mul]
    simpa using ENNReal.ofReal_le_ofReal
      (Real.le_sqrt_of_sq_le (by norm_num : (1:ℝ)^2 ≤ 2^20 * (↑(2:ℕ):ℝ)))

end

#print axioms chain_failure
#print axioms failed_test_bound
#print axioms search_marked_bound
#print axioms find_expCost
#print axioms walk_stage_cost
#print axioms listing_cost
#print axioms cor2_stage_sum
#print axioms cor2_prob
#print axioms cor2_lower
#print axioms cor2_K1
#print axioms cor2_K2
#print axioms stage_cost
#print axioms stages_sum
#print axioms listing_total_cost
#print axioms cor2_upper
#print axioms cor2_chebyshev
#print axioms cor2_mid
#print axioms stage_cost_content
#print axioms failed_test_bound_content
#print axioms listing_cost_content
#print axioms cor2_prob_content
#print axioms cor2_upper_needs_range
end CollListMain

