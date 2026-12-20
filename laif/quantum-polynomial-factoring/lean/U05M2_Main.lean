import U05M2_Cost
import U05CM_Main

/-!
# Theorem 1 with free success probabilities

The order-finding success probability is at least `c0 ∈ (0, 1)` and the small-degree
extraction succeeds with probability at least `p0 ∈ (0, 1]`. The retry count
`trialsC c0 n` is `O(log n)` with constant depending on `c0`, and the time bounds
of the recursion hold for every such pair of constants.
-/

namespace U05CM
open Filter Topology U05C2

theorem weight_boundsC {c0 : ℝ} (h0 : 0 < c0) (h1 : c0 < 1) {P : Prims}
    (hc : ReductionCostsC c0 P) {n t M : ℕ} (R : Trace n t M) (hn : 1 ≤ n) :
    0 ≤ weightC c0 P R ∧ weightC c0 P R ≤ 1 ∧
    (M < 2 ^ bits n → weightC c0 P R ≤ (depth n : ℝ) / n) := by
  have h := miss_bounds_c0 h0 h1 hc.2.1 hc.1.2.2 (trialsC c0 n) (nodes R.fast)
  unfold weightC
  split_ifs with hM
  · exact ⟨h.1, h.2.1, fun _ => miss_log_trialsC h0 h1 hc.2.1 hc.1.2.2 hn (nodes_le R.fast)⟩
  · exact ⟨zero_le_one, le_rfl, fun h' => (hM h').elim⟩

/-- Uniform exponents for the recursion with and without the preliminary
capped calls, with the retry count `trialsC c0`. -/
def TimeBoundsC (c0 γ : ℝ) (P : Prims) (A : Small) : Prop :=
  ∃ (ε η : ℕ → ℝ) (C D : ℕ), Tendsto ε atTop (𝓝 0) ∧ Tendsto η atTop (𝓝 0) ∧
    ∀ n q : ℕ, 2 ≤ n → IsPrimePow q → ∀ M (R : Trace n (tpar γ n) M),
      slowCost P A R (fieldLog q) ≤ (n : ℝ) ^ (1 + γ / (1 + γ) + ε n) * fieldLog q ^ C ∧
      expectedC c0 P A R (fieldLog q) ≤ (n : ℝ) ^ (1 + γ / (1 + γ) + ε n) * fieldLog q ^ C ∧
      (M < 2 ^ bits n → expectedC c0 P A R (fieldLog q) ≤ (n : ℝ) ^ (1 + η n) * fieldLog q ^ D)

/-- The expected cost on each coefficient vector outside the exceptional set. -/
def TypicalC (c0 γ : ℝ) (P : Prims) (A : Small) (s : ShapeOrders) : Prop :=
  Sparse s ∧ ∃ (η : ℕ → ℝ) (D : ℕ), Tendsto η atTop (𝓝 0) ∧
    ∀ n q : ℕ, 2 ≤ n → IsPrimePow q → ∀ x : Fin n → Fin q, x ∉ exceptional s n q →
      ∀ R : Trace n (tpar γ n) (s n q x),
        expectedC c0 P A R (fieldLog q) ≤ (n : ℝ) ^ (1 + η n) * fieldLog q ^ D

theorem time_boundsC {c0 p0 : ℝ} (h0 : 0 < c0) (h1 : c0 < 1) (hp0 : 0 < p0)
    {P : Prims} (hc : ReductionCostsC c0 P) {γ : ℝ} (hγ : 0 ≤ γ)
    {A : Small} (ha : SmallDegreeBoundC p0 γ A) : TimeBoundsC c0 γ P A := by
  obtain ⟨S, hs, hS⟩ := slow_boundC hp0 hc hγ ha
  obtain ⟨F, hf, hF⟩ := fast_boundC h0 h1 hc
  have hg : 0 ≤ γ / (1 + γ) := by positivity
  have hg' : γ / (1 + γ) ≤ 1 := by rw [div_le_one (by linarith)]; linarith
  have hall := Bnd.add (hf.mono_exp (show 1 ≤ 1 + γ / (1 + γ) by linarith)) hs
  have hgood := Bnd.add hf (Bnd.mulE fallback_bnd hs (by linarith : -1 + (1 + γ / (1 + γ)) ≤ 1))
  obtain ⟨C, ε, _, hε, h1'⟩ := exists_eps_of_bnd hall
  obtain ⟨D, η, _, hη, h2⟩ := exists_eps_of_bnd hgood
  refine ⟨ε, η, C, D, hε, hη, ?_⟩
  intro n q hn hq M R
  have hn1 : 1 ≤ n := by omega
  have hl := fieldLog_ge hq.pos
  have hs' := hS n _ hn1 hl M R
  have hf' := hF n _ hn1 hl _ M R
  obtain ⟨hw, hw1, hw2⟩ := weight_boundsC h0 h1 hc R hn1
  have hm := mul_le_mul_of_nonneg_left hs' hw
  have h0' := hs.nonneg hn1 hl
  have hmain := h1' n hn _ hl
  refine ⟨hs'.trans ((le_add_of_nonneg_left (hf.nonneg hn1 hl)).trans hmain), ?_, ?_⟩
  · have hle := hm.trans (mul_le_mul_of_nonneg_right hw1 h0')
    rw [one_mul] at hle
    exact (add_le_add hf' hle).trans hmain
  · intro hM
    have hle := hm.trans (mul_le_mul_of_nonneg_right (hw2 hM) h0')
    exact (add_le_add hf' hle).trans (h2 n hn _ hl)

/-- Theorem 1 for every order-finding success probability `c0 ∈ (0, 1)` and every
small-degree success probability `p0 ∈ (0, 1]`. -/
theorem theorem1_c0 {γ c0 p0 : ℝ} (hγ : 0 ≤ γ) (_hhalf : γ ≤ 1 / 2)
    (h0 : 0 < c0) (h1 : c0 < 1) (hp0 : 0 < p0)
    (P : Prims) (hc : ReductionCostsC c0 P) (A : Small) (ha : SmallDegreeBoundC p0 γ A)
    (s : ShapeOrders) (hs : ShapeTail s) :
    TimeBoundsC c0 γ P A ∧ TypicalC c0 γ P A s ∧
    (∀ n M (R : Trace n (tpar γ n) M), 2 ≤ n →
      ∀ k (a : U05T1.RT), a ∈ U05T1.levelAt k R.slow.roots → a.d < 2 ^ PolyFactor.ell n (tpar γ n)) ∧
    (∀ m t L, checked A m t L = (A.attempt m t L + A.check m t L) / A.p) := by
  have ht := time_boundsC h0 h1 hp0 hc hγ ha
  refine ⟨ht, ⟨exceptional_sparse hs, ?_⟩, ?_, ?_⟩
  · obtain ⟨_, η, _, D, _, hη, hb⟩ := ht
    refine ⟨η, D, hη, ?_⟩
    intro n q hn hq x hx R
    apply (hb n q hn hq _ R).2.2
    exact lt_of_not_ge (fun h => hx (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩))
  · intro n M R hn k a h
    exact slow_precision R.slow (one_le_tpar hγ (by omega)) k a h
  · intro m t L
    exact repeatCost_eq (by linarith [ha.1] : 0 < A.p) ha.2.1 _

/-- At `c0 = p0 = 1/2` the free-constant interfaces, retry count and expected cost
agree with the fixed-constant ones. -/
theorem theorem1_c0_half :
    (∀ n, trialsC (1 / 2) n = trials n) ∧
    (∀ P, ReductionCostsC (1 / 2) P ↔ ReductionCosts P) ∧
    (∀ γ A, SmallDegreeBoundC (1 / 2) γ A ↔ SmallDegreeBound γ A) ∧
    (∀ (P : Prims) (A : Small) {n t M : ℕ} (R : Trace n t M) (L : ℝ),
      expectedC (1 / 2) P A R L = expected P A R L) := by
  refine ⟨trialsC_half, fun _ => Iff.rfl, fun _ _ => Iff.rfl, ?_⟩
  intro P A n t M R L
  simp only [expectedC, fastCostC, weightC, expected, fastCost, weight, trialsC_half]

end U05CM
