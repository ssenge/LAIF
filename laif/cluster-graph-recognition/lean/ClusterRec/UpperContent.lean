import ClusterRec.Upper

/-!
# The hypotheses of the upper bound have content

Exact answer laws meet `SearchSpec` and `AmpSpec` for every graph, laws that never find anything do not, and the
conclusion fails for the program that always accepts.
-/

open Finset QueryModel
open scoped ENNReal

namespace ClusterRec

theorem abs_sin_nat_mul_le (k : ℕ) (x : ℝ) : |Real.sin (k * x)| ≤ k * |Real.sin x| := by
  induction k with
  | zero => simp
  | succ k ih =>
    have e : ((k + 1 : ℕ) : ℝ) * x = k * x + x := by push_cast; ring
    rw [e, Real.sin_add]
    have h1 : |Real.sin (k * x) * Real.cos x| ≤ k * |Real.sin x| := by
      rw [abs_mul]
      exact (mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _)).trans ih
    have h2 : |Real.cos (k * x) * Real.sin x| ≤ |Real.sin x| := by
      rw [abs_mul]
      exact mul_le_of_le_one_left (abs_nonneg _) (Real.abs_cos_le_one _)
    refine (abs_add_le _ _).trans ((add_le_add h1 h2).trans_eq ?_)
    push_cast; ring

/-- The probability of [3, Lemma 2] lies in `[0, 1]`. -/
theorem searchProb_mem (M t N : ℕ) : 0 ≤ searchProb M t N ∧ searchProb M t N ≤ 1 := by
  unfold searchProb
  set x := 2 * Real.arcsin (Real.sqrt (t / N)) with hx
  have e : 4 * (M : ℝ) * Real.arcsin (Real.sqrt (t / N)) = ((2 * M : ℕ) : ℝ) * x := by
    rw [hx]; push_cast; ring
  rw [e]
  have h : |Real.sin (((2 * M : ℕ) : ℝ) * x) / (4 * M * Real.sin x)| ≤ 1 / 2 := by
    rw [abs_div]
    refine div_le_of_le_mul₀ (abs_nonneg _) (by norm_num) ((abs_sin_nat_mul_le _ _).trans_eq ?_)
    rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 4 * M)]
    push_cast; ring
  obtain ⟨h1, h2⟩ := abs_le.1 h
  constructor <;> linarith

/-- The uniform law on a nonempty set. -/
noncomputable def uniformOn {α : Type} (T : Finset α) (h : T.Nonempty) : PMF α := by
  classical
  refine PMF.ofFinset (fun i => if i ∈ T then (T.card : ℝ≥0∞)⁻¹ else 0) T ?_ fun a ha => if_neg ha
  rw [sum_congr rfl fun i hi => if_pos hi, sum_const, nsmul_eq_mul]
  exact ENNReal.mul_inv_cancel (by exact_mod_cast h.card_pos.ne') (ENNReal.natCast_ne_top _)

theorem uniformOn_apply {α : Type} [DecidableEq α] (T : Finset α) (h : T.Nonempty) (i : α) :
    uniformOn T h i = if i ∈ T then (T.card : ℝ≥0∞)⁻¹ else 0 := by
  unfold uniformOn
  rw [PMF.ofFinset_apply]
  congr

theorem uniformOn_mass {α : Type} [DecidableEq α] (T U : Finset α) (h : T.Nonempty) :
    (uniformOn T h).toOuterMeasure U = ((U ∩ T).card : ℝ≥0∞) * (T.card : ℝ≥0∞)⁻¹ := by
  rw [PMF.toOuterMeasure_apply_finset, sum_congr rfl fun i _ => uniformOn_apply T h i, sum_ite_mem, sum_const,
    nsmul_eq_mul]

/-- A search law with exactly the probabilities of [3, Lemma 2]. -/
theorem exists_searchSpec {n : ℕ} [NeZero n] (G : SimpleGraph (Fin n)) : ∃ σ : SearchLaw n, SearchSpec G σ := by
  classical
  have key : ∀ (s : Finset (Fin n)) (mk : Mark n) (m : ℕ), ∃ p : PMF (Fin n), (marked G s mk).Nonempty →
      ((marked G s mk).card < s.card →
        p.toOuterMeasure (marked G s mk) = ENNReal.ofReal (searchProb (m + 1) (marked G s mk).card s.card)) ∧
      (marked G s mk = s → p.toOuterMeasure (marked G s mk) = 1) ∧
      (∀ i ∈ marked G s mk, ∀ j ∈ marked G s mk, p i = p j) := by
    intro s mk m
    have hsub : marked G s mk ⊆ s := fun w hw => (mem_marked.1 hw).1
    generalize marked G s mk = T at hsub ⊢
    by_cases hT : T.Nonempty
    swap
    · exact ⟨uniformVertex n, fun h => absurd h hT⟩
    have hTmass : (uniformOn T hT).toOuterMeasure T = 1 := by
      rw [uniformOn_mass, inter_self]
      exact ENNReal.mul_inv_cancel (by exact_mod_cast hT.card_pos.ne') (ENNReal.natCast_ne_top _)
    by_cases hTs : T = s
    · refine ⟨uniformOn T hT, fun _ => ⟨fun h => absurd h (by rw [hTs]; exact lt_irrefl _), fun _ => hTmass,
        fun i hi j hj => ?_⟩⟩
      rw [uniformOn_apply, uniformOn_apply, if_pos hi, if_pos hj]
    have hR : (s \ T).Nonempty := by
      rw [sdiff_nonempty]
      exact fun h => hTs (Subset.antisymm hsub h)
    obtain ⟨h0, h1⟩ := searchProb_mem (m + 1) T.card s.card
    set P := searchProb (m + 1) T.card s.card with hP
    have hp : P.toNNReal ≤ 1 := Real.toNNReal_le_one.2 h1
    set p := (PMF.bernoulli P.toNNReal hp).bind fun b => cond b (uniformOn T hT) (uniformOn (s \ T) hR) with hpdef
    have happ : ∀ i ∈ T, p i = (P.toNNReal : ℝ≥0∞) * (T.card : ℝ≥0∞)⁻¹ := by
      intro i hi
      have hi' : i ∉ s \ T := fun h => (mem_sdiff.1 h).2 hi
      rw [hpdef, PMF.bind_apply, tsum_bool]
      simp [PMF.bernoulli, uniformOn_apply, hi, hi']
    have hmass : p.toOuterMeasure T = ENNReal.ofReal P := by
      rw [PMF.toOuterMeasure_apply_finset, sum_congr rfl happ, sum_const, nsmul_eq_mul, mul_left_comm,
        ENNReal.mul_inv_cancel (by exact_mod_cast hT.card_pos.ne') (ENNReal.natCast_ne_top _), mul_one]
      rfl
    refine ⟨p, fun _ => ⟨fun _ => hmass, fun h => absurd h hTs, fun i hi j hj => ?_⟩⟩
    rw [happ i hi, happ j hj]
  choose σ hσ using key
  exact ⟨σ, hσ⟩

/-- An amplification law that returns a successful triple whenever there is one. -/
theorem exists_ampSpec {n : ℕ} [NeZero n] (c : ℝ) (hc : 1 ≤ c) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (σ : SearchLaw n) : ∃ α : AmpLaw n, AmpSpec c G σ α := by
  classical
  by_cases h : ∃ o : Triple n, Success G o
  · obtain ⟨o, ho⟩ := h
    refine ⟨fun _ _ => PMF.pure (some o), hc, fun A a0 => ⟨fun o' ho' => ?_, fun _ _ => ?_⟩⟩
    · rw [PMF.mem_support_pure_iff, Option.some.injEq] at ho'
      exact ho' ▸ ho
    · simp [PMF.pure_apply]
  · refine ⟨fun _ _ => PMF.pure none, hc, fun A a0 => ⟨fun o' ho' => by simp at ho', fun ha0 ha => ?_⟩⟩
    have h0 : successProb G σ A = 0 := by
      rw [successProb, PMF.toOuterMeasure_apply_eq_zero_iff, Set.disjoint_left]
      exact fun p _ hp => h ⟨p.1, hp⟩
    rw [h0, nonpos_iff_eq_zero, ENNReal.ofReal_eq_zero] at ha
    exact absurd ha (not_le.2 ha0)

/-- The two hypotheses can be met together for every graph. -/
theorem upper_hypotheses_satisfiable {n : ℕ} [NeZero n] (c : ℝ) (hc : 1 ≤ c) (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] : ∃ (σ : SearchLaw n) (α : AmpLaw n), SearchSpec G σ ∧ AmpSpec c G σ α := by
  obtain ⟨σ, hσ⟩ := exists_searchSpec G
  obtain ⟨α, hα⟩ := exists_ampSpec c hc G σ
  exact ⟨σ, α, hσ, hα⟩

/-- A search law that never finds a marked item does not meet `SearchSpec`. -/
theorem not_searchSpec_of_never {n : ℕ} (G : SimpleGraph (Fin n)) {x z : Fin n} (hxz : G.Adj x z) :
    ¬ SearchSpec G (fun _ _ _ => PMF.pure x) := by
  intro h
  have hm : marked G {z} (.nbr x) = {z} := by
    ext w
    rw [mem_marked, mem_singleton]
    exact ⟨fun hw => hw.1, fun hw => ⟨hw, hw ▸ hxz⟩⟩
  have h1 := (h {z} (.nbr x) 0 (by rw [hm]; exact singleton_nonempty z)).2.1 hm
  rw [hm, PMF.toOuterMeasure_pure_apply, if_neg (by simpa using hxz.ne)] at h1
  exact zero_ne_one h1

/-- An amplification law that never finds anything does not meet `AmpSpec` on a graph that is not a cluster graph. -/
theorem not_ampSpec_of_never {n : ℕ} [NeZero n] (hn : 3 ≤ n) (c : ℝ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (σ : SearchLaw n) (hσ : SearchSpec G σ) (hG : ¬ IsCluster G) : ¬ AmpSpec c G σ (fun _ _ => PMF.pure none) := by
  intro h
  have hpos : (0 : ℝ) < 1 / (32 * n) := by
    have : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
    positivity
  have h1 := (h.2 (base n) (1 / (32 * n))).2 hpos (base_success hn G σ hσ hG)
  rw [PMF.pure_apply, if_pos rfl, one_div] at h1
  exact absurd (ENNReal.one_le_inv.1 h1) (by norm_num)

/-- For every `n ≥ 3` there is a graph that is not a cluster graph. -/
theorem exists_not_cluster {n : ℕ} (hn : 3 ≤ n) : ∃ G : SimpleGraph (Fin n), ¬ IsCluster G := by
  let v0 : Fin n := ⟨0, by omega⟩
  let v1 : Fin n := ⟨1, by omega⟩
  let v2 : Fin n := ⟨2, by omega⟩
  refine ⟨SimpleGraph.fromRel fun a _ => a = v1, not_cluster_of_p3 (a := v0) (b := v1) (c := v2) ?_⟩
  simp [IsP3, v0, v1, v2, Fin.ext_iff]

/-- The program that always accepts does not reject with probability `2/3`. -/
theorem accept_fails {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (α : AmpLaw n) (c : ℝ) :
    ¬ 2 / 3 ≤ ((Prog.pure none : Prog (OQ n) (OR' n) (Option (Triple n))).eval (outerLaw G α)
      (outerCost c)).toOuterMeasure {p | p.1.isSome} := by
  rw [Prog.eval, PMF.toOuterMeasure_pure_apply, if_neg (by simp), nonpos_iff_eq_zero, ENNReal.div_eq_zero_iff]
  norm_num

end ClusterRec
