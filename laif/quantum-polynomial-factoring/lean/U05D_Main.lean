import U05D_Average

/-!
# The average case of Theorem 1

Lean: cost model with named primitive costs.

The preliminary charge is [1, Algorithm 1] with its factorization stages.
The fallback primitives are extraction with its distinct degree factorization
and optional check, squarefree and equal degree factorization, order finding,
power sequences, splitting and order factorization.

Above 2^ℓ the balanced reduction is charged in full. Below or at the cutoff,
a fallback after r retries has weight (1 - p)^(r+1) for independent trials.
The sufficient rate n^(-1/3) is a separate condition. For fallback only on
large orders the weight on good inputs is zero.
-/

namespace U05D
open U05C2 U05CM U05Z U05B Filter Topology

/-- All expected charges of the balanced reduction with the rounded
cutoff and admissible disjoint levels of Theorem 1(b). -/
def balanced (γ : ℝ) (P : Prims) (E : ℕ → ℕ → ℝ → ℝ) (c : ℕ) : Charges :=
  fun n q w => ∃ ls, Levels c n (tpar γ n) ls ∧
    w = U05B.total P E n (tpar γ n) (fieldLog q) ls

theorem balanced_bound {γ : ℝ} (hγ : 0 ≤ γ) (hh : γ ≤ 1 / 2)
    (P : Prims) (E : ℕ → ℕ → ℝ → ℝ) (c : ℕ) (hx : Extraction γ E)
    (ho : OrderBound P) (hs : StepBound P) (hf : FactorOrderBound P) (hq : SqEdfBound P) :
    WorstBound (balanced γ P E c) := by
  obtain ⟨he, v, K, hv, ht, hb⟩ := theorem1b hγ hh P E c hx ho hs hf hq
  refine ⟨v, K, hv, ht, ?_⟩
  intro n q hn hq' w hw
  obtain ⟨ls, hl, rfl⟩ := hw
  have hL := fieldLog_ge hq'.pos
  have hL0 : 0 ≤ fieldLog q := by linarith
  exact (hb n q _ rfl ls hl).trans (mul_le_mul_of_nonneg_right
    (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn) (add_le_add he le_rfl))
    (pow_nonneg hL0 K))

/-- Theorem 1(c) for 0 ≤ γ ≤ 1/2. For each fixed r the residual
failure probability on the good inputs need only be at most n^(-1/3).
The exponent and the polynomial in log q are uniform over those inputs. -/
theorem theorem1c {γ : ℝ} (hγ : 0 ≤ γ) (hh : γ ≤ 1 / 2)
    (P : Prims) (E : ℕ → ℕ → ℝ → ℝ) (c : ℕ) (hx : Extraction γ E)
    (ho : OrderBound P) (hs : StepBound P) (hf : FactorOrderBound P) (hq : SqEdfBound P)
    (S : Stage) (r : ℕ) {G : GoodSets} (hS : AverageOn S G)
    (hρ : Decay G (residual S r)) :
    TypicalOn G S r (residual S r) (balanced γ P E c) :=
  combine r hS hρ (balanced_bound hγ hh P E c hx ho hs hf hq)

/-- Theorem 1(c) with fallback only for orders strictly above the
cutoff. No bound on a residual probability is needed in this case. -/
theorem theorem1c_cutoff {γ : ℝ} (hγ : 0 ≤ γ) (hh : γ ≤ 1 / 2)
    (P : Prims) (E : ℕ → ℕ → ℝ → ℝ) (c : ℕ) (hx : Extraction γ E)
    (ho : OrderBound P) (hs : StepBound P) (hf : FactorOrderBound P) (hq : SqEdfBound P)
    (S : Stage) (r : ℕ) (hS : AverageGuarantee S) :
    TypicalBound S r (fun _ _ _ => 0) (balanced γ P E c) := by
  obtain ⟨G, hg⟩ := hS
  refine ⟨G, combine r hg ?_ (balanced_bound hγ hh P E c hx ho hs hf hq)⟩
  intro n q _ _ x _
  exact ⟨le_rfl, by positivity⟩

/-- Linear attempts on split inputs with failure probability f(n). -/
noncomputable def splitStage (f : ℕ → ℝ) : Stage where
  order := splitShape
  params := fun n _ _ => { P0 with pc1 := 1 - f n }
  cost := fun _ _ _ m _ _ => m

noncomputable def allInputs : GoodSets := fun _ _ => Finset.univ

theorem split_average {f : ℕ → ℝ} (hf : ∀ n, 1 ≤ n → 0 ≤ f n ∧ f n ≤ 1 / 2) :
    AverageOn (splitStage f) allInputs := by
  refine ⟨fun _ => 0, _, ?_, Bnd.const_mul 2 (by norm_num) Bnd.nat, ?_⟩
  · intro k
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
    have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
    positivity
  intro n q hn _
  refine ⟨by simp [outside, allInputs], ?_⟩
  intro x _
  obtain ⟨h0, h1⟩ := hf n hn
  have hcut : ¬ 2 ^ precision n < 1 :=
    not_lt.mpr (one_le_pow₀ (by norm_num : 1 ≤ (2 : ℕ)))
  have hp : 0 < 1 - f n := by linarith
  have hp1 : 1 - f n ≤ 1 := by linarith
  refine ⟨?_, hp, hp1, (Nat.cast_nonneg n : (0 : ℝ) ≤ n), ?_⟩
  · intro hx
    exact hcut (Finset.mem_filter.mp hx).2
  change repeatCost (1 - f n) n ≤ 2 * (n : ℝ)
  rw [repeatCost_eq hp hp1]
  calc
    _ ≤ (n : ℝ) / (1 / 2) :=
      repeatCost_le (by norm_num) (by linarith) (Nat.cast_nonneg n)
    _ = _ := by ring

/-- A fallback of exact exponent 4/3. -/
def powerCharge : Charges := fun n _ w => w = (n : ℝ) ^ (4 / 3 : ℝ)

theorem power_bound : WorstBound powerCharge := by
  refine ⟨fun _ => 0, 0, fun _ => le_rfl, tendsto_const_nhds, ?_⟩
  intro n q _ _ w hw
  change w = (n : ℝ) ^ (4 / 3 : ℝ) at hw
  simp [hw]

noncomputable def smallFailure (n : ℕ) : ℝ := (n : ℝ) ^ (-(1 / 3 : ℝ)) / 2

/-- At γ = 1/2 one retry suffices for the stated failure law.
Both the balanced charges and the exact power charge retain exponent one. -/
theorem theorem1c_content :
    OrderBound unitCosts ∧ StepBound unitCosts ∧ FactorOrderBound unitCosts ∧
    SqEdfBound unitCosts ∧ Extraction (1 / 2) (checked (trial (1 / 2))) ∧
    AverageOn (splitStage smallFailure) allInputs ∧
    Decay allInputs (residual (splitStage smallFailure) 1) ∧ WorstBound powerCharge ∧
    TypicalOn allInputs (splitStage smallFailure) 1 (residual (splitStage smallFailure) 1)
      powerCharge ∧
    TypicalOn allInputs (splitStage smallFailure) 1 (residual (splitStage smallFailure) 1)
      (balanced (1 / 2) unitCosts (checked (trial (1 / 2))) 1) ∧
    TypicalBound (splitStage smallFailure) 1 (fun _ _ _ => 0)
      (balanced (1 / 2) unitCosts (checked (trial (1 / 2))) 1) := by
  obtain ⟨ho, hs, hf, hq⟩ := unit_bounds
  have hx := checked_extraction (by norm_num : (0 : ℝ) < 1 / 2) (trial_bound (1 / 2))
  have hb (n : ℕ) (hn : 1 ≤ n) : 0 ≤ smallFailure n ∧ smallFailure n ≤ 1 / 2 := by
    unfold smallFailure
    exact ⟨by positivity, div_le_div_of_nonneg_right
      (Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast hn) (by norm_num)) (by norm_num)⟩
  have hg := split_average hb
  have hd : Decay allInputs (residual (splitStage smallFailure) 1) := by
    intro n q hn _ x _
    obtain ⟨h0, h1⟩ := hb n hn
    change 0 ≤ (1 - (1 - smallFailure n)) ^ (1 + 1 : ℕ) ∧
      (1 - (1 - smallFailure n)) ^ (1 + 1 : ℕ) ≤ _
    rw [sub_sub_cancel]
    refine ⟨by positivity, ?_⟩
    change smallFailure n ^ 2 ≤ (n : ℝ) ^ (-(1 / 3 : ℝ))
    have he : (n : ℝ) ^ (-(1 / 3 : ℝ)) = 2 * smallFailure n := by
      unfold smallFailure
      ring
    rw [he]
    nlinarith
  have hγ : (0 : ℝ) ≤ 1 / 2 := by norm_num
  exact ⟨ho, hs, hf, hq, hx, hg, hd, power_bound, combine 1 hg hd power_bound,
    U05D.theorem1c hγ le_rfl unitCosts _ 1 hx ho hs hf hq _ 1 hg hd,
    theorem1c_cutoff hγ le_rfl unitCosts _ 1 hx ho hs hf hq _ 1 ⟨allInputs, hg⟩⟩

/-- At per trial success 1/2 one retry leaves failure probability 1/4. -/
noncomputable def halfStage := splitStage (fun _ => 1 / 2)

theorem constant_cost (n q : ℕ) (x : Fin n → Fin q) :
    combined halfStage 1 (residual halfStage 1) n q x ((n : ℝ) ^ (4 / 3 : ℝ)) =
      3 / 2 * (n : ℝ) + 1 / 4 * (n : ℝ) ^ (4 / 3 : ℝ) := by
  have hcut : ¬ 2 ^ precision n < halfStage.order n q x := by
    change ¬ 2 ^ precision n < (1 : ℕ)
    exact not_lt.mpr (one_le_pow₀ (by norm_num : 1 ≤ (2 : ℕ)))
  simp only [combined, attempts, ite_eq_right hcut, Finset.sum_range_succ _ 1,
    Finset.sum_range_one]
  simp only [residual, halfStage, splitStage]
  ring

/-- Constant failure gives two sided bounds of exponent 4/3 on every
input. No negligible exceptional fraction permits exponent one. -/
theorem theorem1c_needs_decay :
    AverageGuarantee halfStage ∧ WorstBound powerCharge ∧
    (∀ n q : ℕ, 1 ≤ n → ∀ x : Fin n → Fin q,
      let w := (n : ℝ) ^ (4 / 3 : ℝ)
      let a := combined halfStage 1 (residual halfStage 1) n q x w
      1 / 4 * w ≤ a ∧ a ≤ 2 * w) ∧
    ¬ TypicalBound halfStage 1 (residual halfStage 1) powerCharge := by
  have hg : AverageOn halfStage allInputs :=
    split_average (f := fun _ => 1 / 2) (fun _ _ => by norm_num)
  refine ⟨⟨allInputs, hg⟩, power_bound, ?_, ?_⟩
  · intro n q hn x
    dsimp only
    rw [constant_cost]
    have h : (n : ℝ) ^ (1 : ℝ) ≤ (n : ℝ) ^ (4 / 3 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn) (by norm_num)
    rw [Real.rpow_one] at h
    constructor <;> linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
  rintro ⟨G, η, D, ht, hd, hc⟩
  have he : ∀ᶠ n in atTop, η n < 1 / 6 :=
    ht.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 6))
  have hl : ∀ᶠ n : ℕ in atTop, 4 * fieldLog 2 ^ D < (n : ℝ) ^ (1 / 6 : ℝ) :=
    ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 6)).comp
      tendsto_natCast_atTop_atTop).eventually (eventually_gt_atTop _)
  obtain ⟨n, hn, hη, hL, hG⟩ :=
    ((eventually_ge_atTop (1 : ℕ)).and (he.and (hl.and (hd 0)))).exists
  have hne : (G n 2).Nonempty := by
    by_contra h
    have hempty := Finset.not_nonempty_iff_eq_empty.mp h
    have hbad := hG 2 Nat.prime_two.isPrimePow
    have hdiv : (2 : ℝ) ^ n / 2 ^ n = 1 := div_self (by positivity)
    simp only [outside, hempty, Finset.sdiff_empty, Finset.card_univ, Fintype.card_fun,
      Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat, hdiv, pow_zero, div_one] at hbad
    exact lt_irrefl _ hbad
  obtain ⟨x, hx⟩ := hne
  have h := hc n 2 hn Nat.prime_two.isPrimePow x hx ((n : ℝ) ^ (4 / 3 : ℝ)) rfl
  rw [constant_cost] at h
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith
  have hlt : (n : ℝ) ^ (1 + η n) * (4 * fieldLog 2 ^ D) < (n : ℝ) ^ (4 / 3 : ℝ) := by
    refine (mul_lt_mul_of_pos_left hL (by positivity : 0 < (n : ℝ) ^ (1 + η n))).trans_le ?_
    rw [← Real.rpow_add hn0]
    exact Real.rpow_le_rpow_of_exponent_le hn1 (by linarith)
  rw [mul_left_comm] at hlt
  linarith only [h, hlt, hn0]

end U05D
