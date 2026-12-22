import ClusterRec.Algorithm
import ClusterRec.LowerBound

/-!
# The upper bound

`base_success` and `base_cost` analyse the base procedure, `cluster_upper_bound` the amplified algorithm, and
`cluster_theta` combines it with the lower bound.
-/

open Finset QueryModel
open scoped ENNReal

namespace ClusterRec

/-- With at least one marked item among at most `n`, a search with iteration bound `⌈√n⌉` succeeds with probability at
least `1/4`. -/
theorem search_quarter {n : ℕ} {G : SimpleGraph (Fin n)} {σ : SearchLaw n} (hσ : SearchSpec G σ)
    (s : Finset (Fin n)) (κ : Mark n) (hne : (marked G s κ).Nonempty) :
    1 / 4 ≤ (σ s κ (iter n)).toOuterMeasure (marked G s κ) := by
  obtain ⟨h1, h2, -⟩ := hσ s κ (iter n) hne
  have hsub : marked G s κ ⊆ s := fun w hw => (mem_marked.1 hw).1
  rcases (card_le_card hsub).lt_or_eq with hlt | heq
  swap
  · rw [h2 (eq_of_subset_of_card_le hsub heq.ge), one_div]
    exact ENNReal.inv_le_one.2 (by norm_num)
  rw [h1 hlt]
  have h14 : (1 / 4 : ℝ≥0∞) = ENNReal.ofReal (1 / 4) := by
    rw [ENNReal.ofReal_div_of_pos (by norm_num)]; norm_num
  rw [h14]
  apply ENNReal.ofReal_le_ofReal
  have ht1 : 1 ≤ (marked G s κ).card := hne.card_pos
  have hNn : s.card ≤ n := (card_le_univ s).trans_eq (Fintype.card_fin n)
  generalize (marked G s κ).card = t at ht1 hlt ⊢
  generalize hN : s.card = N at hlt hNn ⊢
  unfold searchProb
  set M : ℕ := iter n + 1 with hM
  set θ := Real.arcsin (Real.sqrt (t / N)) with hθ
  have htr : (1 : ℝ) ≤ t := by exact_mod_cast ht1
  have htN : (t : ℝ) + 1 ≤ N := by exact_mod_cast hlt
  have hN0 : (0 : ℝ) < N := by linarith
  have hr0 : (0 : ℝ) ≤ t / N := by positivity
  have hr1 : (t : ℝ) / N ≤ 1 := by rw [div_le_one hN0]; linarith
  have hsin : Real.sin θ = Real.sqrt (t / N) := by
    refine Real.sin_arcsin (le_trans (by norm_num) (Real.sqrt_nonneg _)) ?_
    exact Real.sqrt_le_one.2 hr1
  have hcos : Real.cos θ = Real.sqrt (1 - t / N) := by
    rw [hθ, Real.cos_arcsin, Real.sq_sqrt hr0]
  have h2θ : Real.sin (2 * θ) = 2 * Real.sqrt (t / N * (1 - t / N)) := by
    rw [Real.sin_two_mul, hsin, hcos, Real.sqrt_mul hr0, mul_assoc]
  have hMr : Real.sqrt N ≤ M := by
    have h3 : Real.sqrt N ≤ Real.sqrt n := Real.sqrt_le_sqrt (by exact_mod_cast hNn)
    have h4 : Real.sqrt n ≤ iter n := Nat.le_ceil _
    have h5 : (M : ℝ) = iter n + 1 := by rw [hM]; push_cast; ring
    linarith
  have hprod : 1 / (4 * (N : ℝ)) * 2 ≤ t / N * (1 - t / N) / 1 := by
    have e : t / (N : ℝ) * (1 - t / N) = t * (N - t) / N ^ 2 := by field_simp
    have hk : (N : ℝ) - 1 ≤ t * (N - t) := by
      nlinarith [mul_nonneg (sub_nonneg.2 htr) (sub_nonneg.2 htN)]
    rw [e, div_one, le_div_iff₀ (by positivity)]
    have : 1 / (4 * (N : ℝ)) * 2 * N ^ 2 = N / 2 := by field_simp; ring
    rw [this]
    linarith
  have hkey : 1 ≤ (M : ℝ) * Real.sin (2 * θ) := by
    have h6 : 1 / (2 * Real.sqrt N) ≤ Real.sqrt (t / N * (1 - t / N)) := by
      apply Real.le_sqrt_of_sq_le
      rw [div_pow, mul_pow, Real.sq_sqrt hN0.le]
      rw [div_one] at hprod
      refine le_trans ?_ hprod
      have : 1 / (4 * (N : ℝ)) * 2 = 2 * (1 ^ 2 / (2 ^ 2 * N)) := by ring
      rw [this]
      have : (0 : ℝ) ≤ 1 ^ 2 / (2 ^ 2 * N) := by positivity
      linarith
    have hs : 0 < Real.sqrt N := Real.sqrt_pos.2 hN0
    calc (1 : ℝ) = Real.sqrt N * (2 * (1 / (2 * Real.sqrt N))) := by field_simp
      _ ≤ M * Real.sin (2 * θ) := by
        rw [h2θ]
        exact mul_le_mul hMr (by linarith) (by positivity) (Nat.cast_nonneg _)
  have h7 : Real.sin (4 * M * θ) / (4 * M * Real.sin (2 * θ)) ≤ 1 / 4 := by
    rw [mul_assoc (4 : ℝ) (M : ℝ) (Real.sin _), div_le_iff₀ (by linarith)]
    have := Real.sin_le_one (4 * M * θ)
    linarith
  linarith

/-- The mass of a set of marked items: each has the same probability. -/
theorem uniform_part {α : Type} [DecidableEq α] (p : PMF α) (T D : Finset α) (hDT : D ⊆ T)
    (hu : ∀ i ∈ T, ∀ j ∈ T, p i = p j) (hT : T.card ≤ 2 * D.card) (h : 1 / 4 ≤ p.toOuterMeasure T) :
    1 / 8 ≤ p.toOuterMeasure D := by
  rcases T.eq_empty_or_nonempty with rfl | ⟨i, hi⟩
  · simp at h
  have hsum : ∀ E : Finset α, E ⊆ T → p.toOuterMeasure E = E.card * p i := by
    intro E hE
    rw [PMF.toOuterMeasure_apply_finset, sum_congr rfl fun j hj => hu j (hE hj) i hi, sum_const, nsmul_eq_mul]
  rw [hsum T Subset.rfl] at h
  rw [hsum D hDT]
  have h2 : (T.card : ℝ≥0∞) * p i ≤ 2 * (D.card * p i) := by
    rw [← mul_assoc]
    exact mul_le_mul' (by exact_mod_cast hT) le_rfl
  have h3 : (1 / 8 : ℝ≥0∞) = 2⁻¹ * (1 / 4) := by
    rw [one_div, one_div, ← ENNReal.mul_inv (by simp) (by simp)]; norm_num
  rw [h3]
  calc (2⁻¹ : ℝ≥0∞) * (1 / 4) ≤ 2⁻¹ * (2 * (D.card * p i)) := mul_le_mul' le_rfl (h.trans h2)
    _ = D.card * p i := by rw [← mul_assoc, ENNReal.inv_mul_cancel (by norm_num) (by norm_num), one_mul]

/-- A lower bound on the mass of a composition from a set of good intermediate values. -/
theorem le_bind_of_set {α β : Type} (p : PMF α) (f : α → PMF β) (D : Set α) (S : Set β) (b : ℝ≥0∞)
    (h : ∀ a ∈ D, b ≤ (f a).toOuterMeasure S) : p.toOuterMeasure D * b ≤ (p.bind f).toOuterMeasure S := by
  rw [PMF.toOuterMeasure_bind_apply, PMF.toOuterMeasure_apply, ← ENNReal.tsum_mul_right]
  refine ENNReal.tsum_le_tsum fun a => ?_
  by_cases ha : a ∈ D
  · rw [Set.indicator_of_mem ha]
    exact mul_le_mul' le_rfl (h a ha)
  · simp [Set.indicator_of_notMem ha]

/-- The law of the output of the base procedure. -/
theorem base_law {n : ℕ} [NeZero n] (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (σ : SearchLaw n) :
    ((base n).eval (innerLaw G σ) innerCost).map Prod.fst =
      (uniformVertex n).bind fun x =>
        (σ (univ.erase x) (.nbr x) (iter n)).bind fun z =>
          (σ ((univ.erase x).erase z) (.witness x z) (iter n)).map fun w => (x, z, w) := by
  simp only [base, Prog.eval, innerLaw, PMF.map_bind, PMF.map_comp, PMF.pure_bind, PMF.pure_map]
  rfl

/-- **The success probability of the base procedure.** -/
theorem base_success {n : ℕ} [NeZero n] (hn : 3 ≤ n) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (σ : SearchLaw n)
    (hσ : SearchSpec G σ) (hG : ¬ IsCluster G) :
    ENNReal.ofReal (1 / (32 * n)) ≤ successProb G σ (base n) := by
  classical
  obtain ⟨x, hne, hdeg⟩ := exists_good_vertex (G := G) hG
  have hmap : successProb G σ (base n) =
      (((base n).eval (innerLaw G σ) innerCost).map Prod.fst).toOuterMeasure {o | Success G o} := by
    rw [PMF.toOuterMeasure_map_apply]; rfl
  rw [hmap, base_law]
  have hval : ENNReal.ofReal (1 / (32 * n)) =
      (uniformVertex n).toOuterMeasure {x} * (1 / 8 * (1 / 4)) := by
    rw [PMF.toOuterMeasure_apply_singleton, uniformVertex, PMF.ofFintype_apply]
    have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
    rw [one_div, mul_inv, ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_inv_of_pos (by norm_num),
      ENNReal.ofReal_inv_of_pos hn0, ENNReal.ofReal_natCast, mul_comm]
    congr 1
    rw [one_div, one_div, ← ENNReal.mul_inv (by simp) (by simp)]
    norm_num
  rw [hval]
  refine le_bind_of_set _ _ _ _ _ fun y hy => ?_
  rw [Set.mem_singleton_iff] at hy
  subst y
  have hT : marked G (univ.erase x) (.nbr x) = G.neighborFinset x := by
    ext w
    simp only [mem_marked, mem_erase, mem_univ, and_true, Mark.Holds, SimpleGraph.mem_neighborFinset]
    exact ⟨fun h => h.2, fun h => ⟨h.ne', h⟩⟩
  have hDT : diff (G := G) x ⊆ marked G (univ.erase x) (.nbr x) := by
    rw [hT]; exact filter_subset _ _
  have hTne : (marked G (univ.erase x) (.nbr x)).Nonempty := hne.mono hDT
  have hz : 1 / 8 ≤ (σ (univ.erase x) (.nbr x) (iter n)).toOuterMeasure (diff (G := G) x) := by
    refine uniform_part _ _ _ hDT (hσ _ _ _ hTne).2.2 ?_ (search_quarter hσ _ _ hTne)
    rw [hT, SimpleGraph.card_neighborFinset_eq_degree]
    exact hdeg
  refine le_trans (mul_le_mul' hz le_rfl) (le_bind_of_set _ _ _ _ _ fun z hz => ?_)
  rw [mem_coe] at hz
  simp only [diff, mem_filter, SimpleGraph.mem_neighborFinset] at hz
  obtain ⟨hxz, hcnb⟩ := hz
  obtain ⟨w, hwx, hwz, hw⟩ := witness_of_cnb_ne hxz (Ne.symm hcnb)
  have hWne : (marked G ((univ.erase x).erase z) (.witness x z)).Nonempty :=
    ⟨w, mem_marked.2 ⟨by simp [hwx, hwz], hw⟩⟩
  refine le_trans (search_quarter hσ _ _ hWne) ?_
  rw [PMF.toOuterMeasure_map_apply]
  refine PMF.toOuterMeasure_mono _ fun v hv => ?_
  have hv' := mem_marked.1 (mem_coe.1 hv.1)
  simp only [mem_erase, mem_univ, and_true] at hv'
  exact ⟨hxz, hv'.1.2, hv'.1.1, hv'.2⟩

/-- **The cost of the base procedure.** -/
theorem base_cost (n : ℕ) : Prog.CostLE innerCost (base n) (3 * ⌈Real.sqrt n⌉₊ + 1) := by
  change Prog.CostLE innerCost (base n) (3 * iter n + 1)
  refine .query _ _ _ (by simp [innerCost]) fun x => ?_
  refine .query _ _ _ (by simp only [innerCost, Mark.cost]; omega) fun z => ?_
  refine .query _ _ _ (by simp only [innerCost, Mark.cost]; omega) fun b => ?_
  refine .query _ _ _ (by simp only [innerCost, Mark.cost]; omega) fun w => ?_
  exact .pure _ _

/-- The largest cost of a run is below every cost bound. -/
theorem worst_le {n : ℕ} {α : Type} {p : Prog (IQ n) (IR n) α} {m : ℕ} (h : Prog.CostLE innerCost p m) :
    worst p ≤ m := by
  induction h with
  | pure a m => simp [worst]
  | query q k m hq hk ih =>
    have : (univ.sup fun r => worst (k r)) ≤ m - innerCost q := Finset.sup_le fun r _ => ih r
    simp only [worst]
    omega

/-- **The cost of the algorithm.** -/
theorem algorithm_cost {n : ℕ} (hn : 3 ≤ n) {c : ℝ} (hc : 1 ≤ c) :
    Prog.CostLE (outerCost c) (algorithm n) ⌊79 * c * n⌋₊ := by
  have hn3 : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have hs0 : 0 ≤ Real.sqrt n := Real.sqrt_nonneg _
  have hs2 : Real.sqrt n * Real.sqrt n = n := Real.mul_self_sqrt (by positivity)
  have hs1 : 1 ≤ Real.sqrt n := by rw [Real.one_le_sqrt]; linarith
  set K := ⌊c / Real.sqrt (1 / (32 * (n : ℝ)))⌋₊ with hK
  set W := worst (base n) with hW
  have hKr : (K : ℝ) ≤ 6 * c * Real.sqrt n := by
    have h1 : c / Real.sqrt (1 / (32 * (n : ℝ))) = c * (Real.sqrt 32 * Real.sqrt n) := by
      rw [one_div, Real.sqrt_inv, div_inv_eq_mul, Real.sqrt_mul (by norm_num)]
    have h2 : Real.sqrt 32 ≤ 6 := by
      rw [Real.sqrt_le_left (by norm_num)]; norm_num
    refine le_trans (Nat.floor_le (by positivity)) ?_
    rw [h1]
    have := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h2 hs0) (by linarith : (0 : ℝ) ≤ c)
    linarith
  have hWr : (W : ℝ) + 6 ≤ 13 * Real.sqrt n := by
    have h1 : W ≤ 3 * iter n + 1 := worst_le (base_cost n)
    have h2 : (iter n : ℝ) < Real.sqrt n + 1 := Nat.ceil_lt_add_one hs0
    have h3 : (W : ℝ) ≤ 3 * iter n + 1 := by exact_mod_cast h1
    linarith
  have htot : K * (W + 6) + 3 ≤ ⌊79 * c * n⌋₊ := by
    apply Nat.le_floor
    push_cast
    have h1 : (K : ℝ) * (W + 6) ≤ (6 * c * Real.sqrt n) * (13 * Real.sqrt n) :=
      mul_le_mul hKr hWr (by positivity) (by positivity)
    have h2 : (6 * c * Real.sqrt n) * (13 * Real.sqrt n) = 78 * c * n := by
      linear_combination (78 * c) * hs2
    have h3 : (3 : ℝ) ≤ c * n := le_trans hn3 (le_mul_of_one_le_left (by positivity) hc)
    linarith
  have hcost : outerCost c (OQ.amplify (base n) (1 / (32 * n))) = K * (W + 6) := rfl
  refine .query _ _ _ (by rw [hcost]; omega) fun r => ?_
  rcases (r : Option (Triple n)) with _ | o
  · exact .pure _ _
  refine .query _ _ _ (by rw [hcost]; simp only [outerCost] at *; omega) fun e1 => ?_
  refine .query _ _ _ (by rw [hcost]; simp only [outerCost] at *; omega) fun e2 => ?_
  refine .query _ _ _ (by rw [hcost]; simp only [outerCost] at *; omega) fun e3 => ?_
  exact .pure _ _

/-- The output of the checks in the graph `G`. -/
def verdict {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] : Option (Triple n) → Option (Triple n)
  | none => none
  | some o => report o (decide (G.Adj o.1 o.2.1)) (decide (G.Adj o.1 o.2.2)) (decide (G.Adj o.2.1 o.2.2))

/-- The law of the output of the algorithm. -/
theorem algorithm_law {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (α : AmpLaw n) (c : ℝ) :
    ((algorithm n).eval (outerLaw G α) (outerCost c)).map Prod.fst =
      (α (base n) (1 / (32 * n))).map (verdict G) := by
  rw [algorithm, Prog.eval, PMF.map_bind, ← PMF.bind_pure_comp]
  refine congrArg (PMF.bind _) (funext fun r => ?_)
  rcases (r : Option (Triple n)) with _ | o
  · simp only [Prog.eval, PMF.pure_map]; rfl
  · simp only [check, Prog.eval, outerLaw, PMF.pure_bind, PMF.pure_map]; rfl

/-- A reported triple is an induced path. -/
theorem verdict_p3 {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (r : Option (Triple n)) (a b d : Fin n)
    (h : verdict G r = some (a, b, d)) : IsP3 G a b d := by
  rcases r with _ | ⟨x, z, w⟩
  · simp [verdict] at h
  simp only [verdict, report] at h
  split_ifs at h with hc he
  · obtain ⟨hxz, hwx, hwz, hne⟩ := hc
    simp only [decide_eq_true_eq] at hxz he
    have hzw : ¬ G.Adj z w := fun hzw => hne (by simp [he, hzw])
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl⟩ := h
    exact ⟨hxz.symm, he, hwz.symm, hzw⟩
  · obtain ⟨hxz, hwx, hwz, hne⟩ := hc
    simp only [decide_eq_true_eq] at hxz he
    have hzw : G.Adj z w := by
      by_contra hzw
      exact hne (by simp [he, hzw])
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl⟩ := h
    exact ⟨hxz, hzw, hwx.symm, he⟩

/-- A successful candidate passes the checks. -/
theorem verdict_isSome {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (o : Triple n) (h : Success G o) :
    (verdict G (some o)).isSome := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  have : decide (G.Adj o.1 o.2.2) ≠ decide (G.Adj o.2.1 o.2.2) := by
    intro e
    rw [decide_eq_decide] at e
    by_cases hz : G.Adj o.2.1 o.2.2
    · exact h4.1 (e.2 hz) hz
    · exact hz (e.1 (h4.2 hz))
  simp [verdict, report, h1, h2, h3, this]

/-- A law that returns `none` with probability at most `1/3` returns something with probability at least `2/3`. -/
theorem two_thirds {β : Type} (q : PMF (Option β)) (h : q none ≤ 1 / 3) :
    2 / 3 ≤ q.toOuterMeasure {r | r ≠ none} := by
  classical
  have hsum : q none + q.toOuterMeasure {r | r ≠ none} = 1 := by
    refine Eq.trans ?_ (PMF.tsum_coe q)
    rw [ENNReal.tsum_eq_add_tsum_ite (f := fun r => q r) none, PMF.toOuterMeasure_apply]
    congr 1
    refine tsum_congr fun r => ?_
    by_cases hr : r = none <;> simp [hr, Set.indicator]
  have h1 : (1 / 3 : ℝ≥0∞) + 2 / 3 = 1 := by
    rw [ENNReal.div_add_div_same, show (1 : ℝ≥0∞) + 2 = 3 by norm_num]
    exact ENNReal.div_self (by norm_num) (by norm_num)
  have h2 : 1 / 3 + 2 / 3 ≤ 1 / 3 + q.toOuterMeasure {r | r ≠ none} := by
    exact (h1.trans hsum.symm).le.trans (add_le_add h le_rfl)
  exact (ENNReal.add_le_add_iff_left (ENNReal.div_ne_top (by norm_num) (by norm_num))).1 h2

/-- **The upper bound.** For `n ≥ 3` and every graph on `n` vertices, under the search lemma [3, Lemma 2] and amplitude
amplification [4, Theorem 3] with constant `c`, the algorithm accepts a cluster graph with probability `1`, rejects every
other graph with probability at least `2/3`, rejects only with an induced path on three vertices, and every run makes at
most `79 c n` queries. -/
theorem cluster_upper_bound (n : ℕ) [NeZero n] (hn : 3 ≤ n) (c : ℝ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (σ : SearchLaw n) (α : AmpLaw n) (hσ : SearchSpec G σ) (hα : AmpSpec c G σ α) :
    (IsCluster G →
      ((algorithm n).eval (outerLaw G α) (outerCost c)).toOuterMeasure {p | p.1 = none} = 1) ∧
    (¬ IsCluster G →
      2 / 3 ≤ ((algorithm n).eval (outerLaw G α) (outerCost c)).toOuterMeasure {p | p.1.isSome}) ∧
    (∀ p ∈ ((algorithm n).eval (outerLaw G α) (outerCost c)).support,
      ∀ a b d, p.1 = some (a, b, d) → IsP3 G a b d) ∧
    Prog.CostLE (outerCost c) (algorithm n) ⌊79 * c * n⌋₊ := by
  have hlaw := algorithm_law G α c
  have hsound : ∀ p ∈ ((algorithm n).eval (outerLaw G α) (outerCost c)).support,
      ∀ a b d, p.1 = some (a, b, d) → IsP3 G a b d := by
    intro p hp a b d hpd
    have : p.1 ∈ (((algorithm n).eval (outerLaw G α) (outerCost c)).map Prod.fst).support :=
      (PMF.mem_support_map_iff _ _ _).2 ⟨p, hp, rfl⟩
    rw [hlaw, PMF.mem_support_map_iff] at this
    obtain ⟨r, -, hr⟩ := this
    exact verdict_p3 G r a b d (hr.trans hpd)
  refine ⟨fun hG => ?_, fun hG => ?_, hsound, algorithm_cost hn hα.1⟩
  · refine (PMF.toOuterMeasure_apply_eq_one_iff _ _).2 fun p hp => ?_
    rcases h : p.1 with _ | ⟨a, b, d⟩
    · exact h
    · exact absurd hG (not_cluster_of_p3 (hsound p hp a b d h))
  · obtain ⟨q, hq⟩ : ∃ q, α (base n) (1 / (32 * n)) = q := ⟨_, rfl⟩
    rw [hq] at hlaw
    have hpos : (0 : ℝ) < 1 / (32 * n) := by
      have : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
      positivity
    have hfail : q none ≤ 1 / 3 := hq ▸ (hα.2 (base n) (1 / (32 * n))).2 hpos (base_success hn G σ hσ hG)
    have h23 := two_thirds q hfail
    refine h23.trans ?_
    have hout : ((algorithm n).eval (outerLaw G α) (outerCost c)).toOuterMeasure {p | p.1.isSome} =
        q.toOuterMeasure (verdict G ⁻¹' {o | o.isSome}) := by
      rw [← PMF.toOuterMeasure_map_apply, ← hlaw, PMF.toOuterMeasure_map_apply]; rfl
    rw [hout]
    refine PMF.toOuterMeasure_mono _ fun r hr => ?_
    rcases r with _ | o
    · exact absurd rfl hr.1
    · exact verdict_isSome G o ((hα.2 (base n) (1 / (32 * n))).1 o (hq.symm ▸ hr.2))

/-- **Theorem 1.** Recognizing cluster graphs takes `Θ(n)` quantum queries: the upper bound under [3, Lemma 2] and
[4, Theorem 3], and the lower bound under the lower bound for OR. -/
theorem cluster_theta (hOR : ORLowerBound) :
    (∀ (n : ℕ) [NeZero n], 3 ≤ n → ∀ (c : ℝ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
      (σ : SearchLaw n) (α : AmpLaw n), SearchSpec G σ → AmpSpec c G σ α →
        (IsCluster G →
          ((algorithm n).eval (outerLaw G α) (outerCost c)).toOuterMeasure {p | p.1 = none} = 1) ∧
        (¬ IsCluster G →
          2 / 3 ≤ ((algorithm n).eval (outerLaw G α) (outerCost c)).toOuterMeasure {p | p.1.isSome}) ∧
        (∀ p ∈ ((algorithm n).eval (outerLaw G α) (outerCost c)).support,
          ∀ a b d, p.1 = some (a, b, d) → IsP3 G a b d) ∧
        Prog.CostLE (outerCost c) (algorithm n) ⌊79 * c * n⌋₊) ∧
    (∃ c : ℝ, 0 < c ∧ ∀ (n T : ℕ) (S : Type) [Fintype S] [DecidableEq S] (A : QAlg (Fin n × Fin n) T S Bool),
      4 ≤ n → DecidesGraphs A IsCluster → c * n ≤ T) :=
  ⟨fun n _ hn c G _ σ α hσ hα => cluster_upper_bound n hn c G σ α hσ hα, cluster_lower_bound hOR⟩

end ClusterRec
