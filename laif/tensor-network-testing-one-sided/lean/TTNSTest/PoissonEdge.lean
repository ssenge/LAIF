import TTNSTest.Poisson

/-!
# Distinct letters at one edge

Outcomes `y : Y` carry letters `ℓ y : A`, and `a0` is a base letter. Outcome `y` occurs with
rate `ρ y ≥ 0`. For a set `S` of occurring outcomes, `seen S` is the set of letters other than
`a0` that occur, and `Ev r S` says that at least `r` such letters occur. The hypothesis is that
for every set `L` of at most `r - 1` letters the outcomes with a letter outside `L ∪ {a0}` have
total rate at least `θ`.

* `bw ρ X`: the weight of independent coins `X y` with `P(X y = true) = 1 - exp (-ρ y)`;
  `sum_bw`: these weights sum to `1`.
* `bw_add`: the coins with rates `a + b` are the coordinatewise OR of independent coins with rates
  `a` and `b`.
* `rounds`: split the rates into `j` equal rounds; each round adds a letter outside the letters
  seen so far and `a0` with probability at least `1 - exp (-θ)`, so at least `j` letters are seen
  with probability at least `(1 - exp (-θ)) ^ j`.
* `bern_distinct`: `(1 - exp (-θ / r)) ^ r ≤ P(Ev r)` for the coins.
* `poi_to_bern`: for independent Poisson counts `m y` with means `ρ y`, any function of the
  occurrence pattern `y ↦ (0 < m y)` has the same expectation as under the coins.
* `hasSum_poisson_ev`, `summable_poisson_ev`, `poisson_distinct`: the bound for Poisson counts.
* Content: `content_hyp` (the hypothesis holds with `θ = 1` for two letters, unit rates and
  `r = 1`), `content_pos` and `content_bern_pos` (the bound is positive there),
  `bern_zero_rate` and `bound_fails_without_hyp` (with zero rates the probability is `0`, so the
  bound fails without the hypothesis).
-/

namespace TTNSTest

open Finset

section Edge

variable {Y A : Type*} [Fintype Y] [DecidableEq Y] [Fintype A] [DecidableEq A]

/-- Letters other than `a0` among the outcomes in `S`. -/
def seen (ℓ : Y → A) (a0 : A) (S : Finset Y) : Finset A := (S.image ℓ).erase a0

/-- At least `r` letters other than `a0` occur. -/
abbrev Ev (ℓ : Y → A) (a0 : A) (r : ℕ) (S : Finset Y) : Prop := r ≤ (seen ℓ a0 S).card

/-- Weight of a coin with rate `t`: `1 - exp (-t)` for `true`, `exp (-t)` for `false`. -/
noncomputable def wt (t : ℝ) (b : Bool) : ℝ := if b then 1 - Real.exp (-t) else Real.exp (-t)

/-- Weight of independent coins with `P(X y = true) = 1 - exp (-ρ y)`. -/
noncomputable def bw (ρ : Y → ℝ) (X : Y → Bool) : ℝ :=
  ∏ y, if X y then 1 - Real.exp (-ρ y) else Real.exp (-ρ y)

lemma bw_def (ρ : Y → ℝ) (X : Y → Bool) : bw ρ X = ∏ y, wt (ρ y) (X y) := rfl

lemma wt_nonneg {t : ℝ} (ht : 0 ≤ t) (b : Bool) : 0 ≤ wt t b := by
  have h1 : Real.exp (-t) ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr ht)
  cases b <;> simp [wt, h1, (Real.exp_pos _).le]

lemma bw_nonneg {ρ : Y → ℝ} (hρ : ∀ y, 0 ≤ ρ y) (X : Y → Bool) : 0 ≤ bw ρ X := by
  rw [bw_def]; exact prod_nonneg fun y _ => wt_nonneg (hρ y) _

lemma sum_bw (ρ : Y → ℝ) : ∑ X, bw ρ X = 1 := by
  simp only [bw_def]
  rw [← Fintype.prod_sum (fun y (b : Bool) => wt (ρ y) b)]
  simp [wt, Fintype.sum_bool]

/-- Probability that no coin in `T` shows `true`. -/
lemma sum_bw_avoid (ρ : Y → ℝ) (T : Finset Y) :
    ∑ X, bw ρ X * ∏ y, (if y ∈ T ∧ X y = true then (0 : ℝ) else 1) =
      Real.exp (-∑ y ∈ T, ρ y) := by
  have h1 : ∀ X : Y → Bool, bw ρ X * ∏ y, (if y ∈ T ∧ X y = true then (0 : ℝ) else 1) =
      ∏ y, (fun y (b : Bool) => wt (ρ y) b * if y ∈ T ∧ b = true then (0 : ℝ) else 1) y (X y) := by
    intro X; simp only [bw_def, ← prod_mul_distrib]
  simp only [h1]
  rw [← Fintype.prod_sum (fun y (b : Bool) => wt (ρ y) b * if y ∈ T ∧ b = true then (0 : ℝ) else 1)]
  have hc : ∀ y, ∑ b : Bool, wt (ρ y) b * (if y ∈ T ∧ b = true then (0 : ℝ) else 1) =
      if y ∈ T then Real.exp (-ρ y) else 1 := by
    intro y; by_cases hy : y ∈ T <;> simp [wt, hy, Fintype.sum_bool]
  simp only [hc]
  rw [prod_ite_mem, univ_inter, ← Real.exp_sum, sum_neg_distrib]

/-- Pushforward of a product weight under a coordinatewise map. -/
lemma sum_prod_comp {P Q : Type*} [Fintype P] [Fintype Q] [DecidableEq Q]
    (g : P → Q) (u : Y → P → ℝ) (F : (Y → Q) → ℝ) :
    ∑ Z : Y → P, (∏ y, u y (Z y)) * F (fun y => g (Z y)) =
      ∑ X : Y → Q, (∏ y, ∑ p ∈ univ.filter (fun p => g p = X y), u y p) * F X := by
  rw [← Finset.sum_fiberwise univ (fun Z : Y → P => fun y => g (Z y))]
  refine sum_congr rfl fun X _ => ?_
  rw [prod_univ_sum, sum_mul]
  refine sum_congr ?_ ?_
  · ext Z; simp [Fintype.mem_piFinset, funext_iff]
  · intro Z hZ
    rw [Fintype.mem_piFinset] at hZ
    have hgX : (fun y => g (Z y)) = X := funext fun y => (mem_filter.mp (hZ y)).2
    rw [hgX]

lemma wt_or (s t : ℝ) (c : Bool) :
    ∑ p ∈ univ.filter (fun p : Bool × Bool => (p.1 || p.2) = c), wt s p.1 * wt t p.2 =
      wt (s + t) c := by
  have he : Real.exp (-t + -s) = Real.exp (-s) * Real.exp (-t) := by
    rw [Real.exp_add, mul_comm]
  cases c <;> simp [sum_filter, Fintype.sum_prod_type, wt] <;> rw [he] <;> ring

/-- Coins with rates `a + b` are the coordinatewise OR of independent coins with rates `a`
and `b`. -/
lemma bw_add (a b : Y → ℝ) (F : (Y → Bool) → ℝ) :
    ∑ X, bw (fun y => a y + b y) X * F X =
      ∑ X1, ∑ X2, bw a X1 * bw b X2 * F (fun y => X1 y || X2 y) := by
  let e : (Y → Bool × Bool) ≃ (Y → Bool) × (Y → Bool) :=
    { toFun := fun Z => (fun y => (Z y).1, fun y => (Z y).2)
      invFun := fun p y => (p.1 y, p.2 y)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  calc ∑ X, bw (fun y => a y + b y) X * F X
      = ∑ X : Y → Bool, (∏ y, ∑ p ∈ univ.filter (fun p : Bool × Bool => (p.1 || p.2) = X y),
          wt (a y) p.1 * wt (b y) p.2) * F X := by
        refine sum_congr rfl fun X _ => ?_
        simp only [wt_or, bw_def]
    _ = ∑ Z : Y → Bool × Bool, (∏ y, wt (a y) (Z y).1 * wt (b y) (Z y).2) *
          F (fun y => (Z y).1 || (Z y).2) :=
        (sum_prod_comp (fun p : Bool × Bool => p.1 || p.2)
          (fun y p => wt (a y) p.1 * wt (b y) p.2) F).symm
    _ = ∑ p : (Y → Bool) × (Y → Bool), bw a p.1 * bw b p.2 * F (fun y => p.1 y || p.2 y) := by
        refine Fintype.sum_equiv e _ _ fun Z => ?_
        simp only [bw_def, prod_mul_distrib, e, Equiv.coe_fn_mk]
    _ = _ := Fintype.sum_prod_type' (fun X1 X2 => bw a X1 * bw b X2 * F (fun y => X1 y || X2 y))

lemma seen_mono (ℓ : Y → A) (a0 : A) {S S' : Finset Y} (h : S ⊆ S') :
    seen ℓ a0 S ⊆ seen ℓ a0 S' :=
  erase_subset_erase _ (image_subset_image h)

lemma card_seen_or (ℓ : Y → A) (a0 : A) (X1 X2 : Y → Bool) (D : Finset A)
    (hD : D ⊆ seen ℓ a0 (univ.filter fun y => X1 y)) (y : Y) (hyD : ℓ y ∉ D)
    (hya : ℓ y ≠ a0) (hy : X2 y = true) :
    D.card + 1 ≤ (seen ℓ a0 (univ.filter fun y => (X1 y || X2 y) = true)).card := by
  rw [← card_insert_of_notMem hyD]
  refine card_le_card (insert_subset ?_ ?_)
  · exact mem_erase.mpr ⟨hya, mem_image_of_mem ℓ (by simp [hy])⟩
  · refine hD.trans (seen_mono ℓ a0 fun z hz => ?_)
    simp only [mem_filter, mem_univ, true_and] at hz ⊢
    simp [hz]

/-- One round: if `D` is a set of letters already seen and the outcomes with a letter outside
`D ∪ {a0}` have total rate at least `θ`, then a fresh round of coins adds a new letter with
probability at least `1 - exp (-θ)`. -/
lemma inner_bound (ℓ : Y → A) (a0 : A) (ρ : Y → ℝ) (hρ : ∀ y, 0 ≤ ρ y) (θ : ℝ)
    (X1 : Y → Bool) (D : Finset A) (hD : D ⊆ seen ℓ a0 (univ.filter fun y => X1 y))
    (hθ : θ ≤ ∑ y with ℓ y ∉ D ∧ ℓ y ≠ a0, ρ y) :
    1 - Real.exp (-θ) ≤ ∑ X2, bw ρ X2 *
      (if D.card + 1 ≤ (seen ℓ a0 (univ.filter fun y => (X1 y || X2 y) = true)).card
        then 1 else 0) := by
  set T := univ.filter fun y => ℓ y ∉ D ∧ ℓ y ≠ a0 with hT
  have hpt : ∀ X2 : Y → Bool, 1 - ∏ y, (if y ∈ T ∧ X2 y = true then (0 : ℝ) else 1) ≤
      (if D.card + 1 ≤ (seen ℓ a0 (univ.filter fun y => (X1 y || X2 y) = true)).card
        then 1 else 0) := by
    intro X2
    by_cases h : ∃ y ∈ T, X2 y = true
    · obtain ⟨y, hyT, hy⟩ := h
      have hyT' := hyT
      simp only [hT, mem_filter, mem_univ, true_and] at hyT'
      have h0 : ∏ y, (if y ∈ T ∧ X2 y = true then (0 : ℝ) else 1) = 0 :=
        prod_eq_zero (mem_univ y) (if_pos ⟨hyT, hy⟩)
      rw [h0, if_pos (card_seen_or ℓ a0 X1 X2 D hD y hyT'.1 hyT'.2 hy)]
      norm_num
    · rw [prod_eq_one fun y _ => if_neg fun hy => h ⟨y, hy.1, hy.2⟩]
      split_ifs <;> norm_num
  calc 1 - Real.exp (-θ) ≤ 1 - Real.exp (-∑ y ∈ T, ρ y) := by
        have := Real.exp_le_exp.mpr (neg_le_neg hθ); linarith
    _ = ∑ X2, bw ρ X2 * (1 - ∏ y, (if y ∈ T ∧ X2 y = true then (0 : ℝ) else 1)) := by
        simp only [mul_sub, mul_one, sum_sub_distrib, sum_bw, sum_bw_avoid]
    _ ≤ _ := sum_le_sum fun X2 _ => mul_le_mul_of_nonneg_left (hpt X2) (bw_nonneg hρ X2)

/-- Rounds: with per round rates `ρ` and per round threshold `θ`, after `j` rounds (total rates
`j ρ`) at least `j` letters other than `a0` are seen with probability at least
`(1 - exp (-θ)) ^ j`. -/
lemma rounds (ℓ : Y → A) (a0 : A) (ρ : Y → ℝ) (hρ : ∀ y, 0 ≤ ρ y) (θ : ℝ) (hθ0 : 0 ≤ θ) :
    ∀ j : ℕ, (∀ L : Finset A, L.card < j → θ ≤ ∑ y with ℓ y ∉ L ∧ ℓ y ≠ a0, ρ y) →
      (1 - Real.exp (-θ)) ^ j ≤ ∑ X, bw (fun y => (j : ℝ) * ρ y) X *
        (if j ≤ (seen ℓ a0 (univ.filter fun y => X y)).card then 1 else 0)
  | 0, _ => by simp [sum_bw]
  | j + 1, hθ => by
    have ih := rounds ℓ a0 ρ hρ θ hθ0 j (fun L hL => hθ L (by omega))
    have hq : 0 ≤ 1 - Real.exp (-θ) := by
      have := Real.exp_le_one_iff.mpr (neg_nonpos.mpr hθ0); linarith
    have ha : ∀ y, 0 ≤ (j : ℝ) * ρ y := fun y => mul_nonneg (Nat.cast_nonneg j) (hρ y)
    have hfun : (fun y => ((j + 1 : ℕ) : ℝ) * ρ y) = fun y => (j : ℝ) * ρ y + ρ y := by
      funext y; push_cast; ring
    have key : ∀ X1 : Y → Bool,
        (if j ≤ (seen ℓ a0 (univ.filter fun y => X1 y)).card then (1 : ℝ) else 0) *
          (1 - Real.exp (-θ)) ≤ ∑ X2, bw ρ X2 *
          (if j + 1 ≤ (seen ℓ a0 (univ.filter fun y => (X1 y || X2 y) = true)).card
            then 1 else 0) := by
      intro X1
      split_ifs with h
      · obtain ⟨D, hDs, hDc⟩ := exists_subset_card_eq h
        have := inner_bound ℓ a0 ρ hρ θ X1 D hDs (hθ D (by omega))
        rw [hDc] at this
        rw [one_mul]; exact this
      · rw [zero_mul]
        exact sum_nonneg fun X2 _ => mul_nonneg (bw_nonneg hρ X2) (by split_ifs <;> norm_num)
    rw [hfun, bw_add (fun y => (j : ℝ) * ρ y) ρ
      (fun X => if j + 1 ≤ (seen ℓ a0 (univ.filter fun y => X y)).card then 1 else 0)]
    calc (1 - Real.exp (-θ)) ^ (j + 1) = (1 - Real.exp (-θ)) ^ j * (1 - Real.exp (-θ)) :=
          pow_succ _ _
      _ ≤ (∑ X, bw (fun y => (j : ℝ) * ρ y) X *
            (if j ≤ (seen ℓ a0 (univ.filter fun y => X y)).card then 1 else 0)) *
            (1 - Real.exp (-θ)) := mul_le_mul_of_nonneg_right ih hq
      _ = ∑ X1, bw (fun y => (j : ℝ) * ρ y) X1 *
            ((if j ≤ (seen ℓ a0 (univ.filter fun y => X1 y)).card then 1 else 0) *
            (1 - Real.exp (-θ))) := by rw [sum_mul]; simp only [mul_assoc]
      _ ≤ ∑ X1, bw (fun y => (j : ℝ) * ρ y) X1 * ∑ X2, bw ρ X2 *
            (if j + 1 ≤ (seen ℓ a0 (univ.filter fun y => (X1 y || X2 y) = true)).card
              then 1 else 0) :=
          sum_le_sum fun X1 _ => mul_le_mul_of_nonneg_left (key X1) (bw_nonneg ha X1)
      _ = _ := by simp only [mul_sum, mul_assoc]

/-- Bernoulli form: with independent coins of rates `ρ`, at least `r` letters other than `a0`
occur with probability at least `(1 - exp (-θ / r)) ^ r`. -/
theorem bern_distinct (ℓ : Y → A) (a0 : A) (ρ : Y → ℝ) (hρ : ∀ y, 0 ≤ ρ y) (r : ℕ)
    (hr : 1 ≤ r) (θ : ℝ) (hθ0 : 0 ≤ θ)
    (hθ : ∀ L : Finset A, L.card ≤ r - 1 → θ ≤ ∑ y with ℓ y ∉ L ∧ ℓ y ≠ a0, ρ y) :
    (1 - Real.exp (-θ / r)) ^ r ≤
      ∑ X : Y → Bool, bw ρ X * (if Ev ℓ a0 r (univ.filter fun y => X y) then 1 else 0) := by
  have hr0 : (r : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have h := rounds ℓ a0 (fun y => ρ y / r) (fun y => div_nonneg (hρ y) (Nat.cast_nonneg r))
    (θ / r) (div_nonneg hθ0 (Nat.cast_nonneg r)) r (fun L hL => by
      rw [← Finset.sum_div]
      gcongr
      exact hθ L (by omega))
  have hfun : (fun y => (r : ℝ) * (ρ y / r)) = ρ := by
    funext y; field_simp
  rw [hfun, ← neg_div] at h
  exact h

/-- Poisson counts to coins: a function of the occurrence pattern of independent Poisson counts
has the same expectation as under independent coins with `P(true) = 1 - exp (-ρ y)`. -/
theorem poi_to_bern (ρ : Y → ℝ) (hρ : ∀ y, 0 ≤ ρ y) (H : (Y → Bool) → ℝ) :
    HasSum (fun m : Y → ℕ => (∏ y, poi (ρ y) (m y)) * H (fun y => decide (0 < m y)))
      (∑ X : Y → Bool, bw ρ X * H X) := by
  have hc : ∀ t : ℝ, 0 ≤ t → ∀ b : Bool,
      HasSum (fun n : ℕ => if decide (0 < n) = b then poi t n else 0) (wt t b) := by
    intro t ht b
    have h0 : poi t 0 = Real.exp (-t) := by simp [poi]
    have hs : HasSum (fun n : ℕ => if n = 0 then poi t 0 else 0) (poi t 0) :=
      hasSum_ite_eq 0 (poi t 0)
    cases b
    · convert hs using 1
      · funext n; by_cases hn : n = 0 <;> simp [hn, Nat.pos_iff_ne_zero]
      · simp [wt, h0]
    · convert (hasSum_poi ht).sub hs using 1
      · funext n; by_cases hn : n = 0 <;> simp [hn, Nat.pos_iff_ne_zero]
      · simp [wt, h0]
  have hX : ∀ X : Y → Bool, HasSum (fun m : Y → ℕ => H X *
      ∏ y, (if decide (0 < m y) = X y then poi (ρ y) (m y) else 0)) (H X * bw ρ X) := by
    intro X
    rw [bw_def]
    exact (hasSum_pi_prod (fun y n => if decide (0 < n) = X y then poi (ρ y) n else 0)
      (fun y => wt (ρ y) (X y))
      (fun y n => by split_ifs <;> first | exact poi_nonneg (hρ y) n | exact le_rfl)
      (fun y => hc _ (hρ y) _)).mul_left (H X)
  convert hasSum_sum (fun X (_ : X ∈ (univ : Finset (Y → Bool))) => hX X) using 1
  · funext m
    rw [sum_eq_single (fun y => decide (0 < m y))]
    · rw [mul_comm]
      congr 1
      exact prod_congr rfl fun y _ => (if_pos rfl).symm
    · intro X _ hXm
      obtain ⟨y, hy⟩ : ∃ y, decide (0 < m y) ≠ X y := by
        by_contra h
        push_neg at h
        exact hXm (funext fun y => (h y).symm)
      rw [prod_eq_zero (mem_univ y) (if_neg hy), mul_zero]
    · simp
  · exact sum_congr rfl fun X _ => mul_comm _ _

/-- Poisson form of the edge event, as a convergent series. -/
theorem hasSum_poisson_ev (ℓ : Y → A) (a0 : A) (ρ : Y → ℝ) (hρ : ∀ y, 0 ≤ ρ y) (r : ℕ) :
    HasSum (fun m : Y → ℕ => (∏ y, poi (ρ y) (m y)) *
        (if Ev ℓ a0 r (univ.filter fun y => 0 < m y) then 1 else 0))
      (∑ X : Y → Bool, bw ρ X * (if Ev ℓ a0 r (univ.filter fun y => X y) then 1 else 0)) := by
  have h := poi_to_bern ρ hρ (fun X => if Ev ℓ a0 r (univ.filter fun y => X y) then 1 else 0)
  simpa only [decide_eq_true_eq] using h

theorem summable_poisson_ev (ℓ : Y → A) (a0 : A) (ρ : Y → ℝ) (hρ : ∀ y, 0 ≤ ρ y) (r : ℕ) :
    Summable (fun m : Y → ℕ => (∏ y, poi (ρ y) (m y)) *
        (if Ev ℓ a0 r (univ.filter fun y => 0 < m y) then 1 else 0)) :=
  (hasSum_poisson_ev ℓ a0 ρ hρ r).summable

/-- Poisson form: with independent Poisson counts of means `ρ`, at least `r` letters other than
`a0` occur with probability at least `(1 - exp (-θ / r)) ^ r`. -/
theorem poisson_distinct (ℓ : Y → A) (a0 : A) (ρ : Y → ℝ) (hρ : ∀ y, 0 ≤ ρ y) (r : ℕ)
    (hr : 1 ≤ r) (θ : ℝ) (hθ0 : 0 ≤ θ)
    (hθ : ∀ L : Finset A, L.card ≤ r - 1 → θ ≤ ∑ y with ℓ y ∉ L ∧ ℓ y ≠ a0, ρ y) :
    (1 - Real.exp (-θ / r)) ^ r ≤ ∑' m : Y → ℕ, (∏ y, poi (ρ y) (m y)) *
      (if Ev ℓ a0 r (univ.filter fun y => 0 < m y) then 1 else 0) := by
  rw [(hasSum_poisson_ev ℓ a0 ρ hρ r).tsum_eq]
  exact bern_distinct ℓ a0 ρ hρ r hr θ hθ0 hθ

/-- With all rates zero the event has probability `0`. -/
theorem bern_zero_rate (ℓ : Y → A) (a0 : A) (r : ℕ) (hr : 1 ≤ r) :
    ∑ X : Y → Bool, bw (fun _ => 0) X *
      (if Ev ℓ a0 r (univ.filter fun y => X y) then 1 else 0) = 0 := by
  refine sum_eq_zero fun X _ => ?_
  split_ifs with h
  · obtain ⟨a, ha⟩ := card_pos.mp (lt_of_lt_of_le (by omega : 0 < r) h)
    simp only [seen, mem_erase, mem_image, mem_filter, mem_univ, true_and] at ha
    obtain ⟨-, y, hy, -⟩ := ha
    rw [bw_def, prod_eq_zero (mem_univ y) (by simp [wt, hy]), zero_mul]
  · rw [mul_zero]

end Edge

/-- Content: two letters, one outcome each, base letter `0`, `r = 1` and unit rates satisfy the
hypothesis with `θ = 1`. -/
theorem content_hyp : ∀ L : Finset (Fin 2), L.card ≤ 1 - 1 →
    (1 : ℝ) ≤ ∑ y with (fun y : Fin 2 => y) y ∉ L ∧ (fun y : Fin 2 => y) y ≠ 0,
      (fun _ : Fin 2 => (1 : ℝ)) y := by
  intro L hL
  have : L = ∅ := card_eq_zero.mp (by omega)
  subst this
  simp
  exact ⟨1, by simp⟩

/-- Content: the lower bound is positive for `θ = 1`, `r = 1`. -/
theorem content_pos : 0 < (1 - Real.exp (-(1 : ℝ) / ((1 : ℕ) : ℝ))) ^ 1 := by
  have := Real.exp_lt_one_iff.mpr (show (-1 : ℝ) < 0 by norm_num)
  norm_num

/-- Content: in this instance the event has positive probability by `bern_distinct`. -/
theorem content_bern_pos : 0 < ∑ X : Fin 2 → Bool, bw (fun _ => (1 : ℝ)) X *
    (if Ev (fun y : Fin 2 => y) 0 1 (univ.filter fun y => X y) then 1 else 0) :=
  lt_of_lt_of_le content_pos
    (bern_distinct (fun y : Fin 2 => y) 0 (fun _ => 1) (fun _ => zero_le_one) 1 le_rfl 1
      zero_le_one content_hyp)

/-- Without the hypothesis the bound fails: zero rates give probability `0`. -/
theorem bound_fails_without_hyp : ¬ ((1 - Real.exp (-(1 : ℝ) / ((1 : ℕ) : ℝ))) ^ 1 ≤
    ∑ X : Fin 2 → Bool, bw (fun _ => (0 : ℝ)) X *
      (if Ev (fun y : Fin 2 => y) 0 1 (univ.filter fun y => X y) then 1 else 0)) := by
  rw [bern_zero_rate _ _ 1 le_rfl]
  exact not_le.mpr content_pos

#print axioms bern_distinct
#print axioms poi_to_bern
#print axioms poisson_distinct
#print axioms content_bern_pos
#print axioms bound_fails_without_hyp

end TTNSTest
