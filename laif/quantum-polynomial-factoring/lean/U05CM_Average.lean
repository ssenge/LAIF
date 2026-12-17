import U05CM_Cost

namespace U05CM
open Filter Topology U05C2

/-- A monic polynomial is indexed by its n free coefficients. The statistic
at each coefficient vector is the lcm of the parts of its factorization shape. -/
abbrev ShapeOrders := ∀ n q : ℕ, (Fin n → Fin q) → ℕ

noncomputable def cutoff (n : ℕ) (τ : ℝ) :=
  Real.log n ^ 2 / 2 + (τ / Real.sqrt 3) * Real.log n * Real.sqrt (Real.log n)

/-- [1, Theorem 4]. Upper tail of the logarithm of the shape lcm, uniformly
over prime powers q for each fixed τ. -/
def ShapeTail (s : ShapeOrders) : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ τ : ℝ, 1 ≤ τ → ∀ᶠ n in atTop, ∀ q : ℕ, IsPrimePow q →
    (((Finset.univ.filter fun x => cutoff n τ < Real.log (s n q x)).card : ℕ) : ℝ) ≤
      c * Real.exp (-(τ / 4)) * (q : ℝ) ^ n

noncomputable def exceptional (s : ShapeOrders) (n q : ℕ) : Finset (Fin n → Fin q) :=
  Finset.univ.filter fun x => 2 ^ bits n ≤ s n q x

/-- The exceptional fraction tends to zero uniformly in q. -/
def Sparse (s : ShapeOrders) : Prop :=
  ∀ δ : ℝ, 0 < δ → ∀ᶠ n in atTop, ∀ q : ℕ, IsPrimePow q →
    ((exceptional s n q).card : ℝ) ≤ δ * (q : ℝ) ^ n

theorem cutoff_eventually (τ : ℝ) : ∀ᶠ n : ℕ in atTop, cutoff n τ ≤ Real.log n ^ 2 := by
  let a := τ / Real.sqrt 3
  have h : ∀ᶠ n : ℕ in atTop, Real.exp ((2 * a) ^ 2) ≤ (n : ℝ) :=
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop _)
  filter_upwards [h] with n hn
  have hn' := (Real.exp_pos _).trans_le hn
  have hx := (Real.le_log_iff_exp_le hn').mpr hn
  have hy : 2 * a ≤ Real.sqrt (Real.log n) := Real.le_sqrt_of_sq_le hx
  have hz := Real.log_natCast_nonneg n
  have hm := mul_le_mul_of_nonneg_right hy (mul_nonneg hz (Real.sqrt_nonneg (Real.log n)))
  change Real.log n ^ 2 / 2 + a * Real.log n * Real.sqrt (Real.log n) ≤ _
  have he : a * Real.log n * Real.sqrt (Real.log n) ≤ Real.log n ^ 2 / 2 := by
    rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 2)]
    calc
      _ = 2 * a * (Real.log n * Real.sqrt (Real.log n)) := by ring
      _ ≤ _ := hm
      _ = Real.log n * Real.sqrt (Real.log n) ^ 2 := by ring
      _ = _ := by rw [Real.sq_sqrt hz, sq]
  linarith

theorem exceptional_sparse {s : ShapeOrders} (hs : ShapeTail s) : Sparse s := by
  obtain ⟨c, hc, h⟩ := hs
  intro δ hδ
  let τ := 4 * (c / δ + 1)
  have ht : 1 ≤ τ := by
    have : 0 ≤ c / δ := by positivity
    unfold τ
    linarith
  have he : c * Real.exp (-(τ / 4)) ≤ δ := by
    rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _), mul_comm δ]
    apply (div_le_iff₀ hδ).mp
    have := Real.add_one_le_exp (τ / 4)
    unfold τ at this ⊢
    linarith
  filter_upwards [h τ ht, cutoff_eventually τ, eventually_ge_atTop (1 : ℕ)] with n hn ht' hn1
  intro q hq
  have hsub : exceptional s n q ⊆
      (Finset.univ.filter fun x => cutoff n τ < Real.log (s n q x)) := by
    intro x hx
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ht'.trans_lt ?_⟩
    exact log_square_threshold hn1 (Finset.mem_filter.mp hx).2
  exact (Nat.cast_le.mpr (Finset.card_le_card hsub)).trans
    ((hn q hq).trans (mul_le_mul_of_nonneg_right he (by positivity)))

noncomputable def fieldLog (q : ℕ) := Real.logb 2 q + 2

theorem fieldLog_ge {q : ℕ} (hq : 1 ≤ q) : 2 ≤ fieldLog q := by
  have h : 0 ≤ Real.logb 2 q := Real.logb_nonneg (by norm_num) (by exact_mod_cast hq)
  unfold fieldLog
  linarith

theorem weight_bounds {P : Prims} (hc : ReductionCosts P) {n t M : ℕ}
    (R : Trace n t M) (hn : 1 ≤ n) :
    0 ≤ weight P R ∧ weight P R ≤ 1 ∧
    (M < 2 ^ bits n → weight P R ≤ (depth n : ℝ) / n) := by
  have h := miss_bounds hc.2.1 hc.1.2.2 (trials n) (nodes R.fast)
  unfold weight
  split_ifs with hM
  · exact ⟨h.1, h.2.1, fun _ => miss_log_trials hc.2.1 hc.1.2.2 hn (nodes_le R.fast)⟩
  · exact ⟨zero_le_one, le_rfl, fun h' => (hM h').elim⟩

theorem fallback_bnd : Bnd (-1) (fun n _ => (depth n : ℝ) / n) := by
  have h : Bnd (-1) (fun n _ => (depth n : ℝ) * (n : ℝ) ^ (-1 : ℝ)) :=
    Bnd.mulE depth_bnd (bnd_rpow (-1)) (by norm_num)
  simpa only [Real.rpow_neg_one, div_eq_mul_inv] using h

/-- Uniform exponents for the recursion with and without the preliminary
capped calls. The small-order bound also holds pointwise on every such input. -/
def TimeBounds (γ : ℝ) (P : Prims) (A : Small) : Prop :=
  ∃ (ε η : ℕ → ℝ) (C D : ℕ), Tendsto ε atTop (𝓝 0) ∧ Tendsto η atTop (𝓝 0) ∧
    ∀ n q : ℕ, 2 ≤ n → IsPrimePow q → ∀ M (R : Trace n (tpar γ n) M),
      slowCost P A R (fieldLog q) ≤ (n : ℝ) ^ (1 + γ / (1 + γ) + ε n) * fieldLog q ^ C ∧
      expected P A R (fieldLog q) ≤ (n : ℝ) ^ (1 + γ / (1 + γ) + ε n) * fieldLog q ^ C ∧
      (M < 2 ^ bits n → expected P A R (fieldLog q) ≤ (n : ℝ) ^ (1 + η n) * fieldLog q ^ D)

theorem time_bounds {P : Prims} (hc : ReductionCosts P) {γ : ℝ} (hγ : 0 ≤ γ)
    {A : Small} (ha : SmallDegreeBound γ A) : TimeBounds γ P A := by
  obtain ⟨S, hs, hS⟩ := slow_bound hc hγ ha
  obtain ⟨F, hf, hF⟩ := fast_bound hc
  have hg : 0 ≤ γ / (1 + γ) := by positivity
  have hg' : γ / (1 + γ) ≤ 1 := by rw [div_le_one (by linarith)]; linarith
  have hall := Bnd.add (hf.mono_exp (show 1 ≤ 1 + γ / (1 + γ) by linarith)) hs
  have hgood := Bnd.add hf (Bnd.mulE fallback_bnd hs (by linarith : -1 + (1 + γ / (1 + γ)) ≤ 1))
  obtain ⟨C, ε, _, hε, h1⟩ := exists_eps_of_bnd hall
  obtain ⟨D, η, _, hη, h2⟩ := exists_eps_of_bnd hgood
  refine ⟨ε, η, C, D, hε, hη, ?_⟩
  intro n q hn hq M R
  have hn1 : 1 ≤ n := by omega
  have hl := fieldLog_ge hq.pos
  have hs' := hS n _ hn1 hl M R
  have hf' := hF n _ hn1 hl _ M R
  obtain ⟨hw, hw1, hw2⟩ := weight_bounds hc R hn1
  have hm := mul_le_mul_of_nonneg_left hs' hw
  have h0 := hs.nonneg hn1 hl
  have hmain := h1 n hn _ hl
  refine ⟨hs'.trans ((le_add_of_nonneg_left (hf.nonneg hn1 hl)).trans hmain), ?_, ?_⟩
  · have hle := hm.trans (mul_le_mul_of_nonneg_right hw1 h0)
    rw [one_mul] at hle
    exact (add_le_add hf' hle).trans hmain
  · intro hM
    have hle := hm.trans (mul_le_mul_of_nonneg_right (hw2 hM) h0)
    exact (add_le_add hf' hle).trans (h2 n hn _ hl)

end U05CM
