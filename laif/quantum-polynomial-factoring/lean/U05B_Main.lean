import U05B_Levels

/-!
# Theorem 1(b). Cost of the balanced reduction

Lean: cost model with named primitive costs.

The primitives are small degree extraction with its distinct degree
factorization and optional check [3], [2, Theorem 4.8], squarefree and
equal degree factorization [1, Theorem 1], order finding [1, Algorithm 1,
Proposition 2], power sequences and splitting [1, Algorithm 3, Proposition 8,
Theorem 10], and order factorization [1, Proposition 9].

The factor count, lcm bound and node count are given by
`PolyFactor.length_le_div`, `PolyFactor.lcmList_le_pow` and
`PolyFactor.level_length_le`. The two real powers agree by
`PolyFactor.balance_left` and `PolyFactor.balance_right`.
The cutoff is rounded upwards. The bit bound uses real division.
The expected charges of independent trials include unsuccessful trials.
The estimate is uniform over the level lists of [1, Lemma 7].
-/

namespace U05B
open PolyFactor U05C2 U05CM U05Z Filter Topology

/-- The small degree hypothesis of Theorem 1, with [3] at γ = 1/2.
For divisor sets the extraction uses [2, Lemma 4.2, Lemma 4.3,
Theorem 2.1, Theorem 4.8]. E includes the DDF of the extracted part.
The function U includes the constant in the extraction bound. -/
def Extraction (γ : ℝ) (E : ℕ → ℕ → ℝ → ℝ) : Prop :=
  ∃ U, Bnd 0 U ∧ ∀ L : ℝ, 2 ≤ L →
    ExtractionBound γ 1 (fun n => U n L) (fun n t => E n t L)

/-- The expected cost of independent checked attempts obeys the same
extraction hypothesis at every fixed positive success lower bound. -/
theorem checked_extraction {γ s : ℝ} {A : Small} (hs : 0 < s) (ha : CheckedTrials γ s A) :
    Extraction γ (checked A) := by
  obtain ⟨_, _, U, hU, h⟩ := paid_bound hs ha
  refine ⟨U, hU, ?_⟩
  intro L hL n t ht htn
  have he := (h n n t L ht htn le_rfl hL).1.2
  change checked A n t L ≤ n * (t : ℝ) ^ γ * U n L at he
  exact he.trans_eq (by ring)

/-- The constant monic polynomial needs no calls. At positive degree
the total is the two outer stages, one extraction, and the sum of the levels. -/
noncomputable def total (P : Prims) (E : ℕ → ℕ → ℝ → ℝ)
    (n t : ℕ) (L : ℝ) (ls : List (List (List ℕ))) : ℝ :=
  if n = 0 then 0 else
    P.Csq n L + E n t L + (ls.map (levelCost P n t L)).sum

/-- A single nonnegative error ε(n) tending to zero and a single
degree K for the polynomial in log₂ q + 2, independent of the input.
The cutoff is t = ⌈n^(1/(1+γ))⌉. -/
def CostBound (γ e : ℝ) (P : Prims) (E : ℕ → ℕ → ℝ → ℝ) (c : ℕ) : Prop :=
  ∃ (ε : ℕ → ℝ) (K : ℕ), (∀ n, 0 ≤ ε n) ∧ Tendsto ε atTop (𝓝 0) ∧
    ∀ n q t : ℕ, t = tpar γ n → ∀ ls, Levels c n t ls →
      total P E n t (fieldLog q) ls ≤ (n : ℝ) ^ (e + ε n) * fieldLog q ^ K

/-- Both terms at the real optimum, and the loss from the integer cutoff. -/
theorem balance {γ : ℝ} (hγ : 0 ≤ γ) {n : ℕ} (hn : 1 ≤ n) :
    let x := (n : ℝ) ^ (1 / (1 + γ))
    let y := (n : ℝ) ^ (1 + γ / (1 + γ))
    (n : ℝ) * x ^ γ = y ∧ (n : ℝ) ^ (2 : ℝ) / x = y ∧
      (n : ℝ) * (tpar γ n : ℝ) ^ γ ≤ 2 ^ γ * y ∧
      (n : ℝ) ^ (2 : ℝ) / tpar γ n ≤ y := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  dsimp only
  refine ⟨balance_left hn0 hγ, balance_right hn0 hγ, ?_, ?_⟩
  · calc
      _ ≤ (n : ℝ) * (2 ^ γ * (n : ℝ) ^ (γ / (1 + γ))) :=
        mul_le_mul_of_nonneg_left (tpar_rpow_le hγ hn hγ) hn0.le
      _ = 2 ^ γ * (n : ℝ) ^ (1 + γ / (1 + γ)) := by
        rw [Real.rpow_add hn0, Real.rpow_one]
        ring
  · rw [← balance_right hn0 hγ]
    exact div_le_div_of_nonneg_left (by positivity) (by positivity) (tpar_ge hγ hn)

/-- One envelope for the extraction charge at the rounded cutoff. -/
theorem extraction_bound {γ : ℝ} (hγ : 0 ≤ γ) {E : ℕ → ℕ → ℝ → ℝ}
    (hx : Extraction γ E) :
    ∃ V, Bnd (1 + γ / (1 + γ)) V ∧
      ∀ n : ℕ, ∀ L : ℝ, 1 ≤ n → 2 ≤ L → E n (tpar γ n) L ≤ V n L := by
  obtain ⟨U, hu, h⟩ := hx
  have hb := Bnd.const_mul ((2 : ℝ) ^ γ) (by positivity) (bnd_rpow (1 + γ / (1 + γ)))
  refine ⟨_, Bnd.mulE hu hb (by simp), ?_⟩
  intro n L hn hL
  have he := h L hL n _ (one_le_tpar hγ hn) (tpar_le_n hγ hn)
  simp only [one_mul, mul_assoc] at he
  exact he.trans (mul_le_mul_of_nonneg_left (balance hγ hn).2.2.1 (hu.nonneg hn hL))

/-- The degree one constant can be absorbed in a power of L since L ≥ 2. -/
theorem uniform_bound {e : ℝ} {V : ℕ → ℝ → ℝ} (hv : Bnd e V) :
    ∃ (ε : ℕ → ℝ) (K : ℕ), (∀ n, 0 ≤ ε n) ∧ Tendsto ε atTop (𝓝 0) ∧
      ∀ n : ℕ, ∀ L : ℝ, 1 ≤ n → 2 ≤ L → V n L ≤ (n : ℝ) ^ (e + ε n) * L ^ K := by
  obtain ⟨C, ε, hε, ht, h⟩ := exists_eps_of_bnd hv
  obtain ⟨D, hd⟩ := hv
  obtain ⟨A, _, ha⟩ := hd 1 zero_lt_one
  obtain ⟨j, hj⟩ := pow_unbounded_of_one_lt A (by norm_num : (1 : ℝ) < 2)
  refine ⟨ε, C + (j + D), hε, ht, ?_⟩
  intro n L hn hL
  have hl : 1 ≤ L := by linarith
  by_cases hn2 : 2 ≤ n
  · exact (h n hn2 L hL).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hl (by omega)) (by positivity))
  · have hn1 : n = 1 := by omega
    subst n
    have h1 := (ha 1 le_rfl L hL).2
    rw [Nat.cast_one, Real.one_rpow, mul_one] at h1
    rw [Nat.cast_one, Real.one_rpow, one_mul]
    calc
      _ ≤ A * L ^ D := h1
      _ ≤ L ^ j * L ^ D := mul_le_mul_of_nonneg_right
        (hj.le.trans (pow_le_pow_left₀ (by norm_num) hL j)) (by positivity)
      _ = L ^ (j + D) := (pow_add _ _ _).symm
      _ ≤ _ := pow_le_pow_right₀ hl (by omega)

/-- Theorem 1(b). For 0 ≤ γ ≤ 1/2 the expected bit cost of the reduction
has exponent at most 1 + γ/(1+γ) ≤ 4/3. The bound applies to each input
with the disjoint levels and logarithmic depth of [1, Algorithm 3, Lemma 7].
Order trials are independent at sufficient precision. Deterministic
extraction and checked extraction both enter through their total charge. -/
theorem theorem1b {γ : ℝ} (hγ : 0 ≤ γ) (hhalf : γ ≤ 1 / 2)
    (P : Prims) (E : ℕ → ℕ → ℝ → ℝ) (c : ℕ) (hx : Extraction γ E)
    (ho : OrderBound P) (hs : StepBound P) (hf : FactorOrderBound P) (hq : SqEdfBound P) :
    1 + γ / (1 + γ) ≤ 4 / 3 ∧ CostBound γ (1 + γ / (1 + γ)) P E c := by
  constructor
  · rcases eq_or_lt_of_le hhalf with he | hlt
    · subst γ
      exact exponent_half.le
    · exact ((exponent_lt_four_thirds hγ).2 hlt).le
  obtain ⟨Q, hQ, hq'⟩ := outer_bound hq
  obtain ⟨X, hX, hx'⟩ := extraction_bound hγ hx
  obtain ⟨V, hV, hv⟩ := levels_bound ho hs hf hγ c
  have hg : 0 ≤ γ / (1 + γ) := by positivity
  have hall := Bnd.add (Bnd.add (hQ.mono_exp (show 1 ≤ 1 + γ / (1 + γ) by linarith)) hX) hV
  obtain ⟨ε, K, hε, ht, hb⟩ := uniform_bound hall
  refine ⟨ε, K, hε, ht, ?_⟩
  intro n q t hcut ls hl
  subst t
  have hL : 2 ≤ fieldLog q := by
    rcases Nat.eq_zero_or_pos q with rfl | hpos
    · simp [fieldLog, Real.logb_zero]
    · exact fieldLog_ge hpos
  have hL0 : 0 ≤ fieldLog q := by linarith
  unfold total
  split_ifs with hn
  · positivity
  have hn1 : 1 ≤ n := by omega
  exact (add_le_add (add_le_add (hq' n _ hn1 hL) (hx' n _ hn1 hL))
    (hv n _ hn1 hL ls hl)).trans (hb n _ hn1 hL)

/-- Unit cost per degree and bit for both node operations, and unit
cost per degree for the outer stages and the smooth integer bound. -/
noncomputable def unitCosts : Prims :=
  { P0 with
    Cord := fun m b _ => (m : ℝ) * b
    Cstep := fun m b _ => (m : ℝ) * b
    Cfac := fun n _ => n
    Csq := fun n _ => n
    pc1 := 1 / 2 }

/-- A checked attempt and its verification each cost m t^γ. -/
noncomputable def trial (γ : ℝ) : Small where
  p := 1 / 2
  attempt := fun m t _ => (m : ℝ) * (t : ℝ) ^ γ
  check := fun m t _ => (m : ℝ) * (t : ℝ) ^ γ

theorem unit_bounds :
    OrderBound unitCosts ∧ StepBound unitCosts ∧ FactorOrderBound unitCosts ∧
      SqEdfBound unitCosts := by
  have h := bnd_const 1 zero_le_one
  refine ⟨⟨⟨_, h, ?_⟩, by norm_num [unitCosts], by norm_num [unitCosts]⟩,
    ⟨_, h, ?_⟩, ⟨_, h, ?_⟩, ⟨_, h, ?_⟩⟩
  · intro n m b L _ _ _ _
    exact ⟨mul_nonneg (Nat.cast_nonneg m) (Nat.cast_nonneg b), (mul_one _).symm.le⟩
  · intro n m b L _ _ _ _
    exact ⟨mul_nonneg (Nat.cast_nonneg m) (Nat.cast_nonneg b), (mul_one _).symm.le⟩
  · intro n L _ _
    simp [unitCosts]
  · intro n L _ _
    simp [unitCosts]

theorem trial_bound (γ : ℝ) : CheckedTrials γ (1 / 2) (trial γ) := by
  refine ⟨le_rfl, by norm_num [trial], by norm_num, le_rfl,
    _, bnd_const 1 zero_le_one, ?_⟩
  intro n m t L _ _ _ _
  have h : 0 ≤ (m : ℝ) * (t : ℝ) ^ γ := by positivity
  simp [trial, h]

/-- At degree eight the upper endpoint has cutoff four with
a nonempty level. At the lower endpoint the cutoff is the full degree.
All primitive charges are positive on positive sizes. -/
theorem theorem1b_content :
    OrderBound unitCosts ∧ StepBound unitCosts ∧ FactorOrderBound unitCosts ∧
    SqEdfBound unitCosts ∧
    Extraction (1 / 2) (checked (trial (1 / 2))) ∧ Extraction 0 (checked (trial 0)) ∧
    tpar (1 / 2) 8 = 4 ∧ Levels 1 8 4 [[[8]]] ∧
    tpar 0 8 = 8 ∧ Levels 1 8 8 [] ∧
    (1 : ℝ) + (1 / 2) / (1 + 1 / 2) = 4 / 3 ∧ (1 : ℝ) + 0 / (1 + 0) = 1 ∧
    CostBound (1 / 2) (4 / 3) unitCosts (checked (trial (1 / 2))) 1 ∧
    CostBound 0 1 unitCosts (checked (trial 0)) 1 := by
  obtain ⟨ho, hs, hf, hq⟩ := unit_bounds
  have hx := checked_extraction (by norm_num : (0 : ℝ) < 1 / 2) (trial_bound (1 / 2))
  have hz := checked_extraction (by norm_num : (0 : ℝ) < 1 / 2) (trial_bound 0)
  have hh := (theorem1b (by norm_num : (0 : ℝ) ≤ 1 / 2) le_rfl unitCosts _ 1 hx ho hs hf hq).2
  have h0 := (theorem1b (le_refl (0 : ℝ)) (by norm_num) unitCosts _ 1 hz ho hs hf hq).2
  rw [exponent_half] at hh
  refine ⟨ho, hs, hf, hq, hx, hz, ?_, ?_, ?_, by simp [Levels], exponent_half,
    by norm_num, hh, by simpa using h0⟩
  · have he : (8 : ℝ) ^ (1 / (1 + 1 / 2 : ℝ)) = 4 := by
      rw [show (8 : ℝ) = 2 ^ (3 : ℕ) by norm_num,
        ← Real.rpow_natCast_mul (by norm_num : (0 : ℝ) ≤ 2)]
      norm_num [Real.rpow_two]
    unfold tpar
    rw [show ((8 : ℕ) : ℝ) = 8 by norm_num, he]
    norm_num
  · constructor
    · simp
    · norm_num [ValidLevel]
  · norm_num [tpar]

/-- A cubic extraction violates the uniform bound already on empty
level lists over the binary field, with all other charges unchanged. -/
theorem theorem1b_needs_extraction :
    OrderBound unitCosts ∧ StepBound unitCosts ∧ FactorOrderBound unitCosts ∧
    SqEdfBound unitCosts ∧
    ¬ CostBound 0 1 unitCosts (fun n _ _ => (n : ℝ) ^ 3) 1 := by
  obtain ⟨ho, hs, hf, hq⟩ := unit_bounds
  refine ⟨ho, hs, hf, hq, ?_⟩
  rintro ⟨ε, K, _, ht, hb⟩
  obtain ⟨n, hn, hbad⟩ := cubic_exceeds (L := fieldLog 2)
    (by norm_num : (1 : ℝ) ≤ 5 / 3) ht K
  have h := hb n 2 _ rfl [] (by simp [Levels])
  have hn0 : n ≠ 0 := by omega
  simp only [total, if_neg hn0, List.map_nil, List.sum_nil, add_zero, unitCosts] at h
  exact hbad.not_ge ((le_add_of_nonneg_left (Nat.cast_nonneg n : (0 : ℝ) ≤ n)).trans h)

/-- Above the upper endpoint the balanced exponent exceeds 4/3. -/
theorem exponent_above_half {γ : ℝ} (h : 1 / 2 < γ) :
    4 / 3 < 1 + γ / (1 + γ) := by
  have hd : 0 < 1 + γ := by linarith
  have hr : 1 / 3 < γ / (1 + γ) := (lt_div_iff₀ hd).2 (by linarith)
  linarith

end U05B
