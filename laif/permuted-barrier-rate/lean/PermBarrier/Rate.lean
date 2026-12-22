import PermBarrier.Main
import PermBarrier.Meas
import PermBarrier.Assign
import PermBarrier.ExpLemmas
import PermBarrier.Counts

/-!
# The expected barrier after the best permutation is of order `(M / m)²`

The random student has `m = M + N` neurons. The first `M` have the types `1, …, M`, the types of the other `N` are independent
and uniform, so the counts are one plus a multinomial vector. The masses of each type are independent standard exponential
variables divided by their sum, which is the uniform distribution on the simplex.
-/

open MeasureTheory

namespace PermBarrier

/-- The types: the first `M` neurons cover all types, the others are given by `T`. -/
def types {M N : ℕ} (T : Fin N → Fin M) : Fin (M + N) → Fin M := Fin.append id T

/-- The sum of the numbers `e i` over the neurons of type `j`. -/
noncomputable def typeSum {M N : ℕ} (T : Fin N → Fin M) (e : Fin (M + N) → ℝ) (j : Fin M) : ℝ :=
  ∑ i, if types T i = j then e i else 0

/-- The masses: `e i` divided by the sum over its type if all `e i` are positive; otherwise, an event of probability zero, the
first `M` neurons have mass one. -/
noncomputable def masses {M N : ℕ} (T : Fin N → Fin M) (e : Fin (M + N) → ℝ) : Fin (M + N) → ℝ :=
  open Classical in
  if ∀ i, 0 < e i then fun i => e i / typeSum T e (types T i) else Fin.append (fun _ => 1) (fun _ => 0)

theorem types_castAdd {M N : ℕ} (T : Fin N → Fin M) (j : Fin M) : types T (Fin.castAdd N j) = j := by
  simp [types]

theorem typeSum_pos {M N : ℕ} (T : Fin N → Fin M) (e : Fin (M + N) → ℝ) (he : ∀ i, 0 < e i) (j : Fin M) :
    0 < typeSum T e j := by
  unfold typeSum
  have h1 : (if types T (Fin.castAdd N j) = j then e (Fin.castAdd N j) else 0) ≤
      ∑ i, if types T i = j then e i else 0 :=
    Finset.single_le_sum (f := fun i => if types T i = j then e i else 0)
      (fun i _ => by split_ifs; exact (he i).le; exact le_rfl) (Finset.mem_univ _)
  rw [types_castAdd] at h1
  simp only [ite_true] at h1
  exact lt_of_lt_of_le (he _) h1

theorem masses_nonneg {M N : ℕ} (T : Fin N → Fin M) (e : Fin (M + N) → ℝ) (i : Fin (M + N)) : 0 ≤ masses T e i := by
  unfold masses
  split_ifs with h
  · exact div_nonneg (h i).le (typeSum_pos T e h _).le
  · refine Fin.addCases (fun a => ?_) (fun b => ?_) i <;> simp
theorem masses_sum {M N : ℕ} (T : Fin N → Fin M) (e : Fin (M + N) → ℝ) (j : Fin M) :
    ∑ i, (if types T i = j then masses T e i else 0) = 1 := by
  unfold masses
  split_ifs with h
  · have hp := (typeSum_pos T e h j).ne'
    have : ∀ i, (if types T i = j then e i / typeSum T e (types T i) else 0) =
        (if types T i = j then e i else 0) / typeSum T e j := by
      intro i; split_ifs with hi
      · rw [hi]
      · simp
    simp_rw [this]
    rw [← Finset.sum_div]
    exact div_self hp
  · rw [Fin.sum_univ_add]
    simp [types, Fin.append_left, Fin.append_right]

/-- The student with the given types and masses. -/
noncomputable def student {M N : ℕ} (p : (Fin N → Fin M) × (Fin (M + N) → ℝ)) : Student (M + N) M where
  ty := types p.1
  r := masses p.1 p.2
  nonneg := masses_nonneg p.1 p.2
  sum_one := masses_sum p.1 p.2

/-- Independent uniform types and independent standard exponential variables. -/
noncomputable def law (M N : ℕ) : Measure ((Fin N → Fin M) × (Fin (M + N) → ℝ)) :=
  (Measure.pi fun _ : Fin N => ProbabilityTheory.uniformOn (Set.univ : Set (Fin M))).prod
    (Measure.pi fun _ : Fin (M + N) => ProbabilityTheory.expMeasure 1)

theorem law_isProbability {M N : ℕ} (hM : 1 ≤ M) : IsProbabilityMeasure (law M N) := by
  have : NeZero M := ⟨by omega⟩
  have : IsProbabilityMeasure (ProbabilityTheory.uniformOn (Set.univ : Set (Fin M))) :=
    ProbabilityTheory.isProbabilityMeasure_uniformOn Set.finite_univ Set.univ_nonempty
  have : IsProbabilityMeasure (ProbabilityTheory.expMeasure 1) :=
    ProbabilityTheory.isProbabilityMeasure_expMeasure one_pos
  unfold law
  infer_instance

/-- The barrier after the best permutation. -/
noncomputable def minBarrier {d m M : ℕ} (h : M ≤ d) (A B : Student m M) : ℝ :=
  ⨅ σ : Equiv.Perm (Fin m), barrier h A B σ

/-- The expected barrier after the best permutation of two independent random students. -/
noncomputable def expBarrier {d M : ℕ} (h : M ≤ d) (N : ℕ) : ℝ :=
  ∫ p, minBarrier h (student p.1) (student p.2) ∂((law M N).prod (law M N))

theorem measurable_masses {M N : ℕ} (T : Fin N → Fin M) : Measurable (masses T) := by
  unfold masses
  refine Measurable.ite ?_ ?_ measurable_const
  · have : MeasurableSet {e : Fin (M + N) → ℝ | ∀ i, 0 < e i} := by
      simp only [Set.setOf_forall]
      exact MeasurableSet.iInter fun i => measurableSet_lt measurable_const (measurable_pi_apply i)
    exact this
  · refine measurable_pi_iff.2 fun i => ?_
    refine (measurable_pi_apply i).div ?_
    unfold typeSum
    exact Finset.measurable_sum _ fun k _ => Measurable.ite (MeasurableSet.const _) (measurable_pi_apply k) measurable_const

theorem measurable_weights {d M N : ℕ} (h : M ≤ d) :
    Measurable (fun p : (Fin N → Fin M) × (Fin (M + N) → ℝ) => (student p).weights h) := by
  refine measurable_from_prod_countable_right (fun T => ?_)
  refine measurable_pi_iff.2 fun i => ?_
  show Measurable fun e => masses T e i • teacher h (types T i)
  exact ((measurable_pi_apply i).comp (measurable_masses T)).smul_const _

theorem sum_r {m M : ℕ} (A : Student m M) : ∑ i, A.r i = M := by
  have h1 : ∑ j, ∑ i, (if A.ty i = j then A.r i else 0) = M := by
    simp [A.sum_one]
  rw [Finset.sum_comm] at h1
  simpa using h1

theorem cost_le {m M : ℕ} (A B : Student m M) (σ : Equiv.Perm (Fin m)) : cost A B σ ≤ M := by
  rw [← sum_r A]
  refine Finset.sum_le_sum fun i _ => ?_
  split_ifs
  · exact A.nonneg i
  · exact min_le_left _ _

theorem minBarrier_bounds {d M : ℕ} (hM : 2 ≤ M) (h : M ≤ d) {m : ℕ} (A B : Student m M) [Nonempty (Equiv.Perm (Fin m))] :
    0 ≤ minBarrier h A B ∧ minBarrier h A B ≤ (M : ℝ) ^ 2 / d := by
  have hd : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  constructor
  · refine le_ciInf fun σ => ?_
    exact le_trans (by positivity) (barrier_bounds hM h A B σ).1
  · refine (ciInf_le ?_ 1).trans ?_
    · exact ⟨0, by rintro _ ⟨σ, rfl⟩; exact le_trans (by positivity) (barrier_bounds hM h A B σ).1⟩
    · refine (barrier_bounds hM h A B 1).2.trans ?_
      have := cost_le A B 1
      have h0 : 0 ≤ cost A B 1 := Finset.sum_nonneg fun i _ => by
        split_ifs
        · exact le_rfl
        · exact le_min (A.nonneg i) (B.nonneg _)
      gcongr

theorem measurable_minBarrier {d M N : ℕ} (hM : 2 ≤ M) (h : M ≤ d) :
    Measurable (fun p : ((Fin N → Fin M) × (Fin (M + N) → ℝ)) × ((Fin N → Fin M) × (Fin (M + N) → ℝ)) =>
      minBarrier h (student p.1) (student p.2)) := by
  unfold minBarrier
  refine Measurable.iInf fun σ => ?_
  have := (measurable_barrier_fun h (by omega : 1 ≤ d) σ).comp
    (((measurable_weights (N := N) h).comp measurable_fst).prodMk ((measurable_weights (N := N) h).comp measurable_snd))
  exact this

theorem integrable_minBarrier {d M : ℕ} (hM : 2 ≤ M) (h : M ≤ d) (N : ℕ) :
    Integrable (fun p => minBarrier h (student (N := N) p.1) (student p.2)) ((law M N).prod (law M N)) := by
  have := law_isProbability (M := M) (N := N) (by omega)
  refine Integrable.of_bound (measurable_minBarrier hM h).aestronglyMeasurable ((M : ℝ) ^ 2 / d) ?_
  refine Filter.Eventually.of_forall fun p => ?_
  have := minBarrier_bounds hM h (student p.1) (student p.2)
  rw [Real.norm_eq_abs, abs_of_nonneg this.1]
  exact this.2


theorem cost_nonneg {m M : ℕ} (A B : Student m M) (σ : Equiv.Perm (Fin m)) : 0 ≤ cost A B σ :=
  Finset.sum_nonneg fun i _ => by
    split_ifs
    · exact le_rfl
    · exact le_min (A.nonneg i) (B.nonneg _)

theorem loss_zero_indep {d M m m' : ℕ} (h : M ≤ d) :
    loss h (fun _ : Fin m => (0 : EuclideanSpace ℝ (Fin d))) = loss h (fun _ : Fin m' => (0 : EuclideanSpace ℝ (Fin d))) := by
  unfold loss; simp only [net_zero_weights]

theorem relu_smul {r y : ℝ} (hr : 0 ≤ r) : relu (r * y) = r * relu y := by
  unfold relu
  rcases le_total y 0 with hy | hy
  · rw [max_eq_right hy, max_eq_right (by nlinarith)]; ring
  · rw [max_eq_left hy, max_eq_left (by nlinarith)]

theorem relu_convex {t a b : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) : relu (t * a + (1 - t) * b) ≤ t * relu a + (1 - t) * relu b := by
  unfold relu
  refine max_le ?_ ?_
  · have := le_max_left a 0; have := le_max_left b 0
    nlinarith
  · have := le_max_right a 0; have := le_max_right b 0
    have := le_max_left a 0; have := le_max_left b 0
    nlinarith

theorem relu_nonneg (y : ℝ) : 0 ≤ relu y := le_max_right _ _

theorem net_nonneg {d m : ℕ} (W : Fin m → EuclideanSpace ℝ (Fin d)) (x : EuclideanSpace ℝ (Fin d)) : 0 ≤ net W x :=
  Finset.sum_nonneg fun i _ => relu_nonneg _

theorem net_weights {d m M : ℕ} (h : M ≤ d) (A : Student m M) (x : EuclideanSpace ℝ (Fin d)) :
    net (A.weights h) x = net (teacher h) x := by
  unfold net Student.weights
  simp only [inner_smul_left, conj_trivial]
  have h1 : ∀ i, relu (A.r i * inner ℝ (teacher h (A.ty i)) x) = A.r i * relu (inner ℝ (teacher h (A.ty i)) x) :=
    fun i => relu_smul (A.nonneg i)
  simp_rw [h1]
  calc ∑ i, A.r i * relu (inner ℝ (teacher h (A.ty i)) x)
      = ∑ i, ∑ j, (if A.ty i = j then A.r i else 0) * relu (inner ℝ (teacher h j) x) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        simp [ite_mul, Finset.sum_ite_eq]
    _ = ∑ j, (∑ i, (if A.ty i = j then A.r i else 0)) * relu (inner ℝ (teacher h j) x) := by
        rw [Finset.sum_comm]; simp_rw [Finset.sum_mul]
    _ = _ := by simp [A.sum_one]

theorem inner_comb {d : ℕ} (t : ℝ) (a b x : EuclideanSpace ℝ (Fin d)) :
    inner ℝ (t • a + (1 - t) • b) x = t * inner ℝ a x + (1 - t) * inner ℝ b x := by
  simp [inner_add_left, inner_smul_left]

theorem loss_zero_integrable {d M m : ℕ} (hM : 2 ≤ M) (h : M ≤ d) :
    Integrable (fun x : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 =>
      (net (fun _ : Fin m => (0 : EuclideanSpace ℝ (Fin d))) x - net (teacher h) x) ^ 2) (sphereLaw d) := by
  by_contra hn
  have := loss_zero_pos (m := m) hM h
  unfold loss at this
  rw [integral_undef hn] at this
  simp at this

theorem loss_seg_le {d m M : ℕ} (hM : 2 ≤ M) (h : M ≤ d) (A B : Student m M) (σ : Equiv.Perm (Fin m))
    {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    loss h (fun i => t • A.weights h i + (1 - t) • B.weights h (σ i)) ≤ loss h (fun _ : Fin m => (0 : EuclideanSpace ℝ (Fin d))) := by
  unfold loss
  refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
  refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun x => sq_nonneg _)
    (loss_zero_integrable hM h) (Filter.Eventually.of_forall fun x => ?_)
  have hA := net_weights h A x.1
  have hB := net_weights h B x.1
  have hle : net (fun i => t • A.weights h i + (1 - t) • B.weights h (σ i)) x.1 ≤ net (teacher h) x.1 := by
    calc net (fun i => t • A.weights h i + (1 - t) • B.weights h (σ i)) x.1
        ≤ ∑ i, (t * relu (inner ℝ (A.weights h i) x.1) + (1 - t) * relu (inner ℝ (B.weights h (σ i)) x.1)) := by
          unfold net
          refine Finset.sum_le_sum fun i _ => ?_
          rw [inner_comb]
          exact relu_convex ht0 ht1
      _ = t * net (A.weights h) x.1 + (1 - t) * net (B.weights h) x.1 := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
          unfold net
          rw [Equiv.sum_comp σ (fun i => relu (inner ℝ (B.weights h i) x.1))]
      _ = net (teacher h) x.1 := by rw [hA, hB]; ring
  have h0 := net_nonneg (fun i => t • A.weights h i + (1 - t) • B.weights h (σ i)) x.1
  show _ ≤ (net (fun _ : Fin m => (0 : EuclideanSpace ℝ (Fin d))) x.1 - net (teacher h) x.1) ^ 2
  rw [net_zero_weights]
  nlinarith

theorem barrier_le_zero {d m M : ℕ} (hM : 2 ≤ M) (h : M ≤ d) (A B : Student m M) (σ : Equiv.Perm (Fin m)) :
    barrier h A B σ ≤ loss h (fun _ : Fin m => (0 : EuclideanSpace ℝ (Fin d))) := by
  unfold barrier
  exact ciSup_le fun t => loss_seg_le hM h A B σ t.2.1 t.2.2

/-- The student with `M` neurons of types `1, …, M` and mass one. -/
def idStudent (M : ℕ) : Student M M where
  ty := id
  r := fun _ => 1
  nonneg := fun _ => zero_le_one
  sum_one := fun j => by simp

theorem finRotate_ne {M : ℕ} (hM : 2 ≤ M) (i : Fin M) : finRotate M i ≠ i := by
  obtain ⟨n, rfl⟩ : ∃ n, M = n + 2 := ⟨M - 2, by omega⟩
  intro h
  have := congrArg Fin.val h
  rw [coe_finRotate] at this
  by_cases hi : i = Fin.last _
  · simp [hi] at this
  · rw [ite_cond_eq_false _ _ (eq_false hi)] at this; simp at this

theorem zero_loss_lower {d M : ℕ} (hM : 2 ≤ M) (h : M ≤ d) :
    (M : ℝ) ^ 2 / (1000 * d) ≤ loss h (fun _ : Fin M => (0 : EuclideanSpace ℝ (Fin d))) := by
  have hc : cost (idStudent M) (idStudent M) (finRotate M) = M := by
    unfold cost
    rw [Finset.sum_congr rfl (g := fun _ => (1 : ℝ)) (fun i _ => by
      have hne : ¬ (i = finRotate M i) := (finRotate_ne hM i).symm
      show (if i = finRotate M i then (0 : ℝ) else min 1 1) = 1
      rw [ite_cond_eq_false _ _ (eq_false hne)]; simp)]
    simp
  have h1 := (barrier_bounds hM h (idStudent M) (idStudent M) (finRotate M)).1
  rw [hc] at h1
  exact h1.trans (barrier_le_zero hM h _ _ _)

theorem zero_loss_upper {d M : ℕ} (hM : 2 ≤ M) (h : M ≤ d) :
    loss h (fun _ : Fin (2 * M) => (0 : EuclideanSpace ℝ (Fin d))) ≤ 100000 * ((M : ℝ) ^ 2 / d) := by
  obtain ⟨A, B, hAB⟩ := exists_large_barrier hM h (le_refl (2 * M))
  have hd : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  have h1 := hAB 1
  have h2 := (barrier_bounds hM h A B 1).2
  have h3 := cost_le A B 1
  have h4 := cost_nonneg A B 1
  have h5 : cost A B 1 ^ 2 / d ≤ (M : ℝ) ^ 2 / d := by gcongr
  linarith

theorem zero_loss_bounds {d M N : ℕ} (hM : 2 ≤ M) (h : M ≤ d) :
    (M : ℝ) ^ 2 / (1000 * d) ≤ loss h (fun _ : Fin (M + N) => (0 : EuclideanSpace ℝ (Fin d))) ∧
    loss h (fun _ : Fin (M + N) => (0 : EuclideanSpace ℝ (Fin d))) ≤ 100000 * ((M : ℝ) ^ 2 / d) := by
  have e1 := loss_zero_indep (d := d) (m := M + N) (m' := M) h
  have e2 := loss_zero_indep (d := d) (m := M + N) (m' := 2 * M) h
  exact ⟨le_of_le_of_eq (zero_loss_lower hM h) e1.symm, le_of_eq_of_le e2 (zero_loss_upper hM h)⟩

theorem expMeasure_nonpos_null : ProbabilityTheory.expMeasure 1 (Set.Iic 0) = 0 := by
  have h1 : ProbabilityTheory.expMeasure 1 (Set.Iio 0) = 0 := by
    unfold ProbabilityTheory.expMeasure ProbabilityTheory.gammaMeasure
    rw [withDensity_apply _ measurableSet_Iio]
    exact ProbabilityTheory.lintegral_gammaPDF_of_nonpos (le_refl 0)
  have h2 : ProbabilityTheory.expMeasure 1 {0} = 0 := by
    unfold ProbabilityTheory.expMeasure ProbabilityTheory.gammaMeasure
    exact withDensity_absolutelyContinuous _ _ (by simp)
  rw [← Set.Iio_union_right]
  exact measure_union_null h1 h2

instance isProb_typeLaw {N M : ℕ} [NeZero M] : IsProbabilityMeasure (typeLaw N M) := by
  have : IsProbabilityMeasure (ProbabilityTheory.uniformOn (Set.univ : Set (Fin M))) :=
    ProbabilityTheory.isProbabilityMeasure_uniformOn Set.finite_univ Set.univ_nonempty
  unfold typeLaw; infer_instance

instance isProb_exp1 : IsProbabilityMeasure (ProbabilityTheory.expMeasure 1) :=
  ProbabilityTheory.isProbabilityMeasure_expMeasure one_pos

instance isProb_expLaw {n : ℕ} : IsProbabilityMeasure (expLaw n) := by
  unfold expLaw; infer_instance

theorem law_eq (M N : ℕ) : law M N = (typeLaw N M).prod (expLaw (M + N)) := rfl

theorem ae_pos {n : ℕ} : ∀ᵐ e ∂(expLaw n), ∀ i, 0 < e i := by
  rw [ae_all_iff]
  intro i
  have : expLaw n {e | ¬ 0 < e i} = 0 := by
    have : {e : Fin n → ℝ | ¬ 0 < e i} = Function.eval i ⁻¹' (Set.Iic 0) := by
      ext e; simp
    rw [this]
    exact Measure.pi_eval_preimage_null _ expMeasure_nonpos_null
  exact measure_eq_zero_iff_ae_notMem.1 this |>.mono fun e he => by simpa using he

theorem card_types {M N : ℕ} (T : Fin N → Fin M) (j : Fin M) :
    (Finset.univ.filter fun i => types T i = j).card = cnt T j := by
  rw [Finset.card_filter, Fin.sum_univ_add]
  have h1 : ∑ a : Fin M, (if types T (Fin.castAdd N a) = j then 1 else 0 : ℕ) = 1 := by
    simp [types_castAdd]
  have h2 : ∑ b : Fin N, (if types T (Fin.natAdd M b) = j then 1 else 0 : ℕ) =
      (Finset.univ.filter fun b => T b = j).card := by
    rw [Finset.card_filter]
    simp [types, Fin.append_right]
  rw [h1, h2]
  unfold cnt
  omega

theorem typeSum_eq {M N : ℕ} (T : Fin N → Fin M) (e : Fin (M + N) → ℝ) (j : Fin M) :
    typeSum T e j = ∑ i ∈ Finset.univ.filter (fun i => types T i = j), e i := by
  unfold typeSum; rw [Finset.sum_filter]

theorem sum_cnt {M N : ℕ} (T : Fin N → Fin M) : ∑ j, cnt T j = M + N := by
  unfold cnt
  rw [Finset.sum_add_distrib]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one]
  rw [← Finset.card_eq_sum_card_fiberwise (f := T) (fun _ _ => Finset.mem_univ _)]
  simp

/-- The neurons of type `j`. -/
def tset {M N : ℕ} (T : Fin N → Fin M) (j : Fin M) : Finset (Fin (M + N)) := Finset.univ.filter fun i => types T i = j

theorem card_tset {M N : ℕ} (T : Fin N → Fin M) (j : Fin M) : (tset T j).card = cnt T j := card_types T j

/-- The sum over the types of the smallest share of the surplus neurons. -/
noncomputable def Rsum {M N : ℕ} (T T' : Fin N → Fin M) (e : Fin (M + N) → ℝ) : ℝ :=
  ∑ j, ratioMin (tset T j) (cnt T j - cnt T' j) e

theorem upper_pt {d M N : ℕ} (hM : 2 ≤ M) (h : M ≤ d) (T T' : Fin N → Fin M) (e e' : Fin (M + N) → ℝ)
    (he : ∀ i, 0 < e i) :
    minBarrier h (student (T, e)) (student (T', e')) ≤ Rsum T T' e ^ 2 / d := by
  classical
  have hd : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  have hex : ∀ j, ∃ a : {a : Finset (Fin (M + N)) // a ⊆ tset T j ∧ a.card = cnt T j - cnt T' j},
      (∑ i ∈ a.1, e i) / ∑ i ∈ tset T j, e i = ratioMin (tset T j) (cnt T j - cnt T' j) e := by
    intro j
    have : Nonempty {a : Finset (Fin (M + N)) // a ⊆ tset T j ∧ a.card = cnt T j - cnt T' j} := by
      obtain ⟨a, ha, hc⟩ := Finset.exists_subset_card_eq (s := tset T j) (n := cnt T j - cnt T' j)
        (by rw [card_tset]; omega)
      exact ⟨⟨a, ha, hc⟩⟩
    exact exists_eq_ciInf_of_finite (f := fun a : {a : Finset (Fin (M + N)) // a ⊆ tset T j ∧ a.card = cnt T j - cnt T' j} =>
      (∑ i ∈ a.1, e i) / ∑ i ∈ tset T j, e i)
  choose a ha using hex
  let D : Finset (Fin (M + N)) := Finset.univ.biUnion fun j => (a j).1
  have hmem : ∀ j i, i ∈ (a j).1 → types T i = j := fun j i hi => by
    have := (a j).2.1 hi
    simpa [tset] using this
  have hDj : ∀ j, (Finset.univ.filter fun i => i ∉ D ∧ (student (T, e)).ty i = j) = tset T j \ (a j).1 := by
    intro j
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sdiff, tset, student, D,
      Finset.mem_biUnion, not_exists]
    constructor
    · rintro ⟨h1, h2⟩; exact ⟨h2, h1 j⟩
    · rintro ⟨h2, h1⟩
      refine ⟨fun j' hj' => ?_, h2⟩
      have := hmem j' i hj'
      rw [h2] at this
      subst this; exact h1 hj'
  have hD : ∀ j, (Finset.univ.filter fun i => i ∉ D ∧ (student (T, e)).ty i = j).card ≤
      (Finset.univ.filter fun l => (student (T', e')).ty l = j).card := by
    intro j
    rw [hDj, Finset.card_sdiff_of_subset (a j).2.1, card_tset]
    have h2 : (Finset.univ.filter fun l => (student (T', e')).ty l = j).card = cnt T' j := card_types T' j
    rw [h2, (a j).2.2]
    omega
  obtain ⟨σ, hσ⟩ := exists_perm_cost_le (student (T, e)) (student (T', e')) D hD
  have hsum : ∑ i ∈ D, (student (T, e)).r i = Rsum T T' e := by
    unfold Rsum
    rw [Finset.sum_biUnion]
    · refine Finset.sum_congr rfl fun j _ => ?_
      rw [← ha j, Finset.sum_div]
      refine Finset.sum_congr rfl fun i hi => ?_
      have hT := hmem j i hi
      simp only [student, masses, he, implies_true, ↓reduceIte]
      rw [hT, typeSum_eq]; rfl
    · intro j _ j' _ hjj'
      refine Finset.disjoint_left.2 fun i hi hi' => hjj' ?_
      rw [← hmem j i hi, ← hmem j' i hi']
  have hc0 := cost_nonneg (student (T, e)) (student (T', e')) σ
  have hb := (barrier_bounds hM h (student (T, e)) (student (T', e')) σ).2
  have hbdd : BddBelow (Set.range fun σ => barrier h (student (T, e)) (student (T', e')) σ) :=
    ⟨0, by rintro _ ⟨τ, rfl⟩; exact le_trans (by positivity) (barrier_bounds hM h _ _ τ).1⟩
  refine (ciInf_le hbdd σ).trans (hb.trans ?_)
  rw [hsum] at hσ
  gcongr

instance isProb_law {M N : ℕ} [NeZero M] : IsProbabilityMeasure (law M N) := by
  rw [law_eq]; infer_instance

theorem mp_psi {M N : ℕ} [NeZero M] :
    MeasurePreserving (fun z : ((Fin N → Fin M) × (Fin (M + N) → ℝ)) × ((Fin N → Fin M) × (Fin (M + N) → ℝ)) =>
        ((z.1.1, z.2.1), z.1.2))
      ((law M N).prod (law M N)) (((typeLaw N M).prod (typeLaw N M)).prod (expLaw (M + N))) := by
  have h1 : MeasurePreserving (Prod.map id Prod.fst : ((Fin N → Fin M) × (Fin (M + N) → ℝ)) × ((Fin N → Fin M) × (Fin (M + N) → ℝ)) →
      ((Fin N → Fin M) × (Fin (M + N) → ℝ)) × (Fin N → Fin M)) ((law M N).prod (law M N)) ((law M N).prod (typeLaw N M)) :=
    (MeasurePreserving.id _).prod measurePreserving_fst
  have h2 := measurePreserving_prodAssoc (typeLaw N M) (expLaw (M + N)) (typeLaw N M)
  have h3 : MeasurePreserving (Prod.map id Prod.swap : (Fin N → Fin M) × ((Fin (M + N) → ℝ) × (Fin N → Fin M)) →
      (Fin N → Fin M) × ((Fin N → Fin M) × (Fin (M + N) → ℝ)))
      ((typeLaw N M).prod ((expLaw (M + N)).prod (typeLaw N M))) ((typeLaw N M).prod ((typeLaw N M).prod (expLaw (M + N)))) :=
    (MeasurePreserving.id _).prod Measure.measurePreserving_swap
  have h4 := (measurePreserving_prodAssoc (typeLaw N M) (typeLaw N M) (expLaw (M + N))).symm MeasurableEquiv.prodAssoc
  exact h4.comp (h3.comp (h2.comp h1))

theorem measurable_ratioMin {n : ℕ} (s : Finset (Fin n)) (u : ℕ) : Measurable (ratioMin s u) := by
  unfold ratioMin
  refine Measurable.iInf fun a => ?_
  refine Measurable.div (Finset.measurable_sum _ fun i _ => measurable_pi_apply i)
    (Finset.measurable_sum _ fun i _ => measurable_pi_apply i)

theorem ratioMin_nonneg_rate {n : ℕ} (s : Finset (Fin n)) (u : ℕ) (e : Fin n → ℝ) (he : ∀ i, 0 < e i) :
    0 ≤ ratioMin s u e := by
  unfold ratioMin
  exact Real.iInf_nonneg fun a => div_nonneg (Finset.sum_nonneg fun i _ => (he i).le)
    (Finset.sum_nonneg fun i _ => (he i).le)

theorem ratioMin_le_one {n : ℕ} (s : Finset (Fin n)) (u : ℕ) (e : Fin n → ℝ) (he : ∀ i, 0 < e i) :
    ratioMin s u e ≤ 1 := by
  unfold ratioMin
  by_cases hne : Nonempty {a : Finset (Fin n) // a ⊆ s ∧ a.card = u}
  · obtain ⟨a⟩ := hne
    refine (ciInf_le ⟨0, ?_⟩ a).trans ?_
    · rintro _ ⟨b, rfl⟩
      exact div_nonneg (Finset.sum_nonneg fun i _ => (he i).le) (Finset.sum_nonneg fun i _ => (he i).le)
    · exact div_le_one_of_le₀ (Finset.sum_le_sum_of_subset_of_nonneg a.2.1 fun i _ _ => (he i).le)
        (Finset.sum_nonneg fun i _ => (he i).le)
  · rw [not_nonempty_iff] at hne
    rw [Real.iInf_of_isEmpty]; exact zero_le_one

theorem measurable_Rsum_sq {M N : ℕ} :
    Measurable (fun z : ((Fin N → Fin M) × (Fin N → Fin M)) × (Fin (M + N) → ℝ) => Rsum z.1.1 z.1.2 z.2 ^ 2) := by
  refine measurable_from_prod_countable_right (α := (Fin N → Fin M) × (Fin N → Fin M)) (fun TT => ?_)
  show Measurable fun e => Rsum TT.1 TT.2 e ^ 2
  unfold Rsum
  exact (Finset.measurable_sum _ fun j _ => measurable_ratioMin _ _).pow_const 2

theorem Rsum_bounds {M N : ℕ} (T T' : Fin N → Fin M) (e : Fin (M + N) → ℝ) (he : ∀ i, 0 < e i) :
    0 ≤ Rsum T T' e ∧ Rsum T T' e ≤ M := by
  unfold Rsum
  refine ⟨Finset.sum_nonneg fun j _ => ratioMin_nonneg_rate _ _ _ he, ?_⟩
  calc ∑ j, ratioMin (tset T j) (cnt T j - cnt T' j) e ≤ ∑ _j : Fin M, (1 : ℝ) :=
        Finset.sum_le_sum fun j _ => ratioMin_le_one _ _ _ he
    _ = M := by simp

theorem integrable_ratioMin_sq {n : ℕ} (s : Finset (Fin n)) (u : ℕ) :
    Integrable (fun e => ratioMin s u e ^ 2) (expLaw n) := by
  refine Integrable.of_bound ((measurable_ratioMin s u).pow_const 2).aestronglyMeasurable 1 ?_
  refine ae_pos.mono fun e he => ?_
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  exact pow_le_one₀ (ratioMin_nonneg_rate _ _ _ he) (ratioMin_le_one _ _ _ he)

theorem inner_upper {M N : ℕ} (C1 : ℝ)
    (h1 : ∀ (s : Finset (Fin (M + N))) (u : ℕ), 1 ≤ s.card → u ≤ s.card →
      ∫ e, ratioMin s u e ^ 2 ∂(expLaw (M + N)) ≤ C1 * ((u : ℝ) ^ 4 / (s.card : ℝ) ^ 4 + 1 / (s.card : ℝ) ^ 2))
    (T T' : Fin N → Fin M) :
    ∫ e, Rsum T T' e ^ 2 ∂(expLaw (M + N)) ≤
      M * C1 * ∑ j : Fin M, ((((cnt T j - cnt T' j : ℕ) : ℝ) ^ 4 / (cnt T j : ℝ) ^ 4 + 1 / (cnt T j : ℝ) ^ 2)) := by
  have hint : Integrable (fun e => (M : ℝ) * ∑ j, ratioMin (tset T j) (cnt T j - cnt T' j) e ^ 2) (expLaw (M + N)) :=
    (integrable_finsetSum _ fun j _ => integrable_ratioMin_sq _ _).const_mul _
  calc ∫ e, Rsum T T' e ^ 2 ∂(expLaw (M + N))
      ≤ ∫ e, (M : ℝ) * ∑ j, ratioMin (tset T j) (cnt T j - cnt T' j) e ^ 2 ∂(expLaw (M + N)) := by
        refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun e => sq_nonneg _) hint
          (Filter.Eventually.of_forall fun e => ?_)
        have := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (Fin M)))
          (f := fun j => ratioMin (tset T j) (cnt T j - cnt T' j) e)
        simpa [Rsum] using this
    _ = M * ∑ j, ∫ e, ratioMin (tset T j) (cnt T j - cnt T' j) e ^ 2 ∂(expLaw (M + N)) := by
        rw [integral_const_mul, integral_finsetSum _ fun j _ => integrable_ratioMin_sq _ _]
    _ ≤ M * ∑ j : Fin M, C1 * ((((cnt T j - cnt T' j : ℕ) : ℝ) ^ 4 / (cnt T j : ℝ) ^ 4 + 1 / (cnt T j : ℝ) ^ 2)) := by
        gcongr with j
        have hc : 1 ≤ (tset T j).card := by rw [card_tset]; unfold cnt; omega
        have hu : cnt T j - cnt T' j ≤ (tset T j).card := by rw [card_tset]; omega
        have := h1 (tset T j) (cnt T j - cnt T' j) hc hu
        rwa [card_tset] at this
    _ = _ := by rw [← Finset.mul_sum]; ring

theorem upper_exp {d M N : ℕ} (hM : 2 ≤ M) (h : M ≤ d) (C1 C2 : ℝ)
    (h1 : ∀ (s : Finset (Fin (M + N))) (u : ℕ), 1 ≤ s.card → u ≤ s.card →
      ∫ e, ratioMin s u e ^ 2 ∂(expLaw (M + N)) ≤ C1 * ((u : ℝ) ^ 4 / (s.card : ℝ) ^ 4 + 1 / (s.card : ℝ) ^ 2))
    (h2 : ∀ j : Fin M,
      ∫ p, ((((cnt p.1 j - cnt p.2 j : ℕ) : ℝ) ^ 4 / (cnt p.1 j : ℝ) ^ 4 + 1 / (cnt p.1 j : ℝ) ^ 2))
        ∂((typeLaw N M).prod (typeLaw N M)) ≤ C2 * ((M : ℝ) / (M + N)) ^ 2) (hC1 : 0 ≤ C1) :
    expBarrier h N ≤ (M : ℝ) ^ 2 * C1 * C2 * ((M : ℝ) / (M + N)) ^ 2 / d := by
  haveI : NeZero M := ⟨by omega⟩
  have hd : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  set ν := ((typeLaw N M).prod (typeLaw N M)).prod (expLaw (M + N)) with hν
  set G : ((Fin N → Fin M) × (Fin N → Fin M)) × (Fin (M + N) → ℝ) → ℝ :=
    fun z => Rsum z.1.1 z.1.2 z.2 ^ 2 with hG
  have hGm : Measurable G := measurable_Rsum_sq
  have hae : ∀ᵐ z ∂ν, ∀ i, 0 < z.2 i :=
    (measurePreserving_snd (μ := (typeLaw N M).prod (typeLaw N M)) (ν := expLaw (M + N))).quasiMeasurePreserving.ae ae_pos
  have hGi : Integrable G ν := by
    refine Integrable.of_bound hGm.aestronglyMeasurable ((M : ℝ) ^ 2) (hae.mono fun z hz => ?_)
    have hb := Rsum_bounds z.1.1 z.1.2 z.2 hz
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ hb.1 hb.2 2
  have hΨ := mp_psi (M := M) (N := N)
  have hcomp : Integrable (G ∘ fun z : (((Fin N → Fin M) × (Fin (M + N) → ℝ)) × ((Fin N → Fin M) × (Fin (M + N) → ℝ))) =>
        ((z.1.1, z.2.1), z.1.2)) ((law M N).prod (law M N)) := hΨ.integrable_comp_of_integrable hGi
  have hae2 : ∀ᵐ z ∂((law M N).prod (law M N)), ∀ i, 0 < z.1.2 i := by
    have h1' : ∀ᵐ p ∂(law M N), ∀ i, 0 < p.2 i :=
      (measurePreserving_snd (μ := typeLaw N M) (ν := expLaw (M + N))).quasiMeasurePreserving.ae ae_pos
    exact (measurePreserving_fst (μ := law M N) (ν := law M N)).quasiMeasurePreserving.ae h1'
  have step1 : expBarrier h N ≤ ∫ z, G ((z.1.1, z.2.1), z.1.2) / d ∂((law M N).prod (law M N)) := by
    unfold expBarrier
    refine integral_mono_of_nonneg ?_ (hcomp.div_const (d : ℝ)) ?_
    · exact Filter.Eventually.of_forall fun z => (minBarrier_bounds hM h _ _).1
    · refine hae2.mono fun z hz => ?_
      exact upper_pt hM h z.1.1 z.2.1 z.1.2 z.2.2 hz
  have step2 : ∫ z, G ((z.1.1, z.2.1), z.1.2) ∂((law M N).prod (law M N)) = ∫ z, G z ∂ν := by
    rw [hν, ← hΨ.map_eq, integral_map hΨ.measurable.aemeasurable hGm.aestronglyMeasurable]
  have step3 : ∫ z, G z ∂ν ≤ (M : ℝ) ^ 2 * C1 * C2 * ((M : ℝ) / (M + N)) ^ 2 := by
    rw [hν, integral_prod _ (hν ▸ hGi)]
    have hfin : ∀ j : Fin M, Integrable (fun x : (Fin N → Fin M) × (Fin N → Fin M) =>
        ((((cnt x.1 j - cnt x.2 j : ℕ) : ℝ) ^ 4 / (cnt x.1 j : ℝ) ^ 4 + 1 / (cnt x.1 j : ℝ) ^ 2)))
        ((typeLaw N M).prod (typeLaw N M)) := fun j => Integrable.of_finite
    calc ∫ x, ∫ e, G (x, e) ∂(expLaw (M + N)) ∂((typeLaw N M).prod (typeLaw N M))
        ≤ ∫ x : (Fin N → Fin M) × (Fin N → Fin M), (M : ℝ) * C1 * ∑ j : Fin M,
            ((((cnt x.1 j - cnt x.2 j : ℕ) : ℝ) ^ 4 / (cnt x.1 j : ℝ) ^ 4 + 1 / (cnt x.1 j : ℝ) ^ 2))
            ∂((typeLaw N M).prod (typeLaw N M)) :=
          integral_mono Integrable.of_finite Integrable.of_finite fun x => inner_upper C1 h1 x.1 x.2
      _ = (M : ℝ) * C1 * ∑ j : Fin M, ∫ x, ((((cnt x.1 j - cnt x.2 j : ℕ) : ℝ) ^ 4 / (cnt x.1 j : ℝ) ^ 4 +
            1 / (cnt x.1 j : ℝ) ^ 2)) ∂((typeLaw N M).prod (typeLaw N M)) := by
          rw [integral_const_mul, integral_finsetSum _ fun j _ => hfin j]
      _ ≤ (M : ℝ) * C1 * ∑ j : Fin M, C2 * ((M : ℝ) / (M + N)) ^ 2 := by
          gcongr with j
          exact h2 j
      _ = _ := by simp; ring
  have hfinal : expBarrier h N ≤ (∫ z, G z ∂ν) / d := by
    refine step1.trans (le_of_eq ?_)
    rw [integral_div, step2]
  calc expBarrier h N ≤ (∫ z, G z ∂ν) / d := hfinal
    _ ≤ _ := by gcongr

theorem mismatch_ge {m M : ℕ} (tA tB : Fin m → Fin M) (σ : Equiv.Perm (Fin m)) :
    ∑ j : Fin M, max (((Finset.univ.filter fun i => tA i = j).card : ℝ) - (Finset.univ.filter fun l => tB l = j).card) 0 ≤
      ((Finset.univ.filter fun i => tA i ≠ tB (σ i)).card : ℝ) := by
  classical
  have h1 : ((Finset.univ.filter fun i => tA i ≠ tB (σ i)).card : ℝ) =
      ∑ j : Fin M, ((Finset.univ.filter fun i => tA i = j ∧ tB (σ i) ≠ j).card : ℝ) := by
    rw [Finset.card_eq_sum_card_fiberwise (f := tA) (t := Finset.univ) (fun _ _ => Finset.mem_univ _)]
    push_cast
    refine Finset.sum_congr rfl fun j _ => ?_
    congr 2
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨h1, h2⟩; exact ⟨h2, fun h => h1 (h2.trans h.symm)⟩
    · rintro ⟨h1, h2⟩; exact ⟨fun h => h2 (h.symm.trans h1), h1⟩
  rw [h1]
  refine Finset.sum_le_sum fun j _ => max_le ?_ (Nat.cast_nonneg _)
  have h2 : (Finset.univ.filter fun i => tA i = j).card =
      (Finset.univ.filter fun i => tA i = j ∧ tB (σ i) = j).card +
      (Finset.univ.filter fun i => tA i = j ∧ tB (σ i) ≠ j).card := by
    rw [← Finset.card_union_of_disjoint]
    · congr 1; ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]; tauto
    · refine Finset.disjoint_left.2 fun i hi hi' => ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi hi'
      exact hi'.2 hi.2
  have h3 : (Finset.univ.filter fun i => tA i = j ∧ tB (σ i) = j).card ≤ (Finset.univ.filter fun l => tB l = j).card := by
    rw [← Finset.card_image_of_injective _ σ.injective]
    refine Finset.card_le_card fun l hl => ?_
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and] at hl ⊢
    obtain ⟨i, hi, rfl⟩ := hl
    exact hi.2
  have : ((Finset.univ.filter fun i => tA i = j).card : ℝ) ≤
      (Finset.univ.filter fun l => tB l = j).card + (Finset.univ.filter fun i => tA i = j ∧ tB (σ i) ≠ j).card := by
    exact_mod_cast (by omega : (Finset.univ.filter fun i => tA i = j).card ≤
      (Finset.univ.filter fun l => tB l = j).card + (Finset.univ.filter fun i => tA i = j ∧ tB (σ i) ≠ j).card)
  linarith

/-- Half the total variation distance of the two count vectors. -/
noncomputable def nn {M N : ℕ} (T T' : Fin N → Fin M) : ℝ := (1 / 2) * ∑ j, |(cnt T j : ℝ) - cnt T' j|

theorem nn_eq {M N : ℕ} (T T' : Fin N → Fin M) :
    nn T T' = ∑ j, max ((cnt T j : ℝ) - cnt T' j) 0 := by
  have hs : ∑ j, ((cnt T j : ℝ) - cnt T' j) = 0 := by
    rw [Finset.sum_sub_distrib]
    have h1 := sum_cnt T; have h2 := sum_cnt T'
    have h1' : ∑ j, (cnt T j : ℝ) = M + N := by exact_mod_cast h1
    have h2' : ∑ j, (cnt T' j : ℝ) = M + N := by exact_mod_cast h2
    rw [h1', h2']; ring
  unfold nn
  have : ∀ x : ℝ, max x 0 = (|x| + x) / 2 := fun x => by
    rcases le_total 0 x with hx | hx
    · rw [max_eq_left hx, abs_of_nonneg hx]; ring
    · rw [max_eq_right hx, abs_of_nonpos hx]; ring
  simp_rw [this]
  rw [← Finset.sum_div, Finset.sum_add_distrib, hs]
  ring

theorem nn_le_mismatch {M N : ℕ} (T T' : Fin N → Fin M) (σ : Equiv.Perm (Fin (M + N))) :
    nn T T' ≤ ((Finset.univ.filter fun i => types T i ≠ types T' (σ i)).card : ℝ) := by
  rw [nn_eq]
  have := mismatch_ge (types T) (types T') σ
  have e1 : ∀ j, ((Finset.univ.filter fun i => types T i = j).card : ℝ) = cnt T j := fun j => by
    exact_mod_cast card_types T j
  have e2 : ∀ j, ((Finset.univ.filter fun i => types T' i = j).card : ℝ) = cnt T' j := fun j => by
    exact_mod_cast card_types T' j
  simpa [e1, e2] using this

/-- The number of neurons of mass below `t`. -/
noncomputable def Nc {M N : ℕ} (t : ℝ) (p : (Fin N → Fin M) × (Fin (M + N) → ℝ)) : ℝ :=
  ((Finset.univ.filter fun i => (student p).r i < t).card : ℝ)

/-- The lower bound for the cost. -/
noncomputable def Yf {M N : ℕ} (t : ℝ) (z : ((Fin N → Fin M) × (Fin (M + N) → ℝ)) × ((Fin N → Fin M) × (Fin (M + N) → ℝ))) : ℝ :=
  t * (nn z.1.1 z.2.1 - Nc t z.1 - Nc t z.2)

theorem Yf_le_cost {M N : ℕ} {t : ℝ} (ht : 0 ≤ t) (p q : (Fin N → Fin M) × (Fin (M + N) → ℝ))
    (σ : Equiv.Perm (Fin (M + N))) : Yf t (p, q) ≤ cost (student p) (student q) σ := by
  refine le_trans ?_ (cost_lower (student p) (student q) σ ht)
  unfold Yf
  refine mul_le_mul_of_nonneg_left ?_ ht
  have hm : nn p.1 q.1 ≤ ((Finset.univ.filter fun i => (student p).ty i ≠ (student q).ty (σ i)).card : ℝ) :=
    nn_le_mismatch p.1 q.1 σ
  unfold Nc
  linarith

theorem minBarrier_ge_Yf {d M N : ℕ} (hM : 2 ≤ M) (h : M ≤ d) {t : ℝ} (ht : 0 ≤ t)
    (p q : (Fin N → Fin M) × (Fin (M + N) → ℝ)) :
    (max (Yf t (p, q)) 0) ^ 2 / (1000 * d) ≤ minBarrier h (student p) (student q) := by
  unfold minBarrier
  refine le_ciInf fun σ => ?_
  refine le_trans ?_ (barrier_bounds hM h _ _ σ).1
  have h0 := cost_nonneg (student p) (student q) σ
  have h1 : max (Yf t (p, q)) 0 ≤ cost (student p) (student q) σ := max_le (Yf_le_cost ht p q σ) h0
  have hd : (0 : ℝ) < 1000 * d := by
    have : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
    positivity
  gcongr

theorem nn_bounds {M N : ℕ} (T T' : Fin N → Fin M) : 0 ≤ nn T T' ∧ nn T T' ≤ M + N := by
  rw [nn_eq]
  refine ⟨Finset.sum_nonneg fun j _ => le_max_right _ _, ?_⟩
  calc ∑ j, max ((cnt T j : ℝ) - cnt T' j) 0 ≤ ∑ j, (cnt T j : ℝ) :=
        Finset.sum_le_sum fun j _ => max_le (by have : (0 : ℝ) ≤ cnt T' j := Nat.cast_nonneg _; linarith) (Nat.cast_nonneg _)
    _ = M + N := by exact_mod_cast sum_cnt T

theorem Nc_bounds {M N : ℕ} (t : ℝ) (p : (Fin N → Fin M) × (Fin (M + N) → ℝ)) : 0 ≤ Nc t p ∧ Nc t p ≤ M + N := by
  unfold Nc
  refine ⟨Nat.cast_nonneg _, ?_⟩
  have := Finset.card_filter_le (Finset.univ : Finset (Fin (M + N))) (fun i => (student p).r i < t)
  simp only [Finset.card_univ, Fintype.card_fin] at this
  exact_mod_cast this

theorem measurable_masses_pair {M N : ℕ} (i : Fin (M + N)) :
    Measurable (fun p : (Fin N → Fin M) × (Fin (M + N) → ℝ) => masses p.1 p.2 i) := by
  refine measurable_from_prod_countable_right (fun T => ?_)
  exact (measurable_pi_apply i).comp (measurable_masses T)

theorem measurable_Nc {M N : ℕ} (t : ℝ) : Measurable (Nc (M := M) (N := N) t) := by
  unfold Nc
  simp_rw [Finset.card_filter]
  push_cast
  refine Finset.measurable_sum _ fun i _ => ?_
  exact Measurable.ite (measurableSet_lt (measurable_masses_pair i) measurable_const) measurable_const measurable_const

theorem measurable_nn_pair {M N : ℕ} : Measurable (fun z : ((Fin N → Fin M) × (Fin (M + N) → ℝ)) × ((Fin N → Fin M) × (Fin (M + N) → ℝ)) =>
      nn z.1.1 z.2.1) := by
  have hn : Measurable (fun x : (Fin N → Fin M) × (Fin N → Fin M) => nn x.1 x.2) := Measurable.of_discrete
  have hf : Measurable (fun z : ((Fin N → Fin M) × (Fin (M + N) → ℝ)) × ((Fin N → Fin M) × (Fin (M + N) → ℝ)) =>
      (z.1.1, z.2.1)) := (measurable_fst.comp measurable_fst).prodMk (measurable_fst.comp measurable_snd)
  have := hn.comp hf
  exact this

theorem measurable_Nc_fst {M N : ℕ} (t : ℝ) : Measurable (fun z : ((Fin N → Fin M) × (Fin (M + N) → ℝ)) × ((Fin N → Fin M) × (Fin (M + N) → ℝ)) =>
      Nc t z.1) := (measurable_Nc t).comp measurable_fst

theorem measurable_Nc_snd {M N : ℕ} (t : ℝ) : Measurable (fun z : ((Fin N → Fin M) × (Fin (M + N) → ℝ)) × ((Fin N → Fin M) × (Fin (M + N) → ℝ)) =>
      Nc t z.2) := (measurable_Nc t).comp measurable_snd

theorem measurable_Yf {M N : ℕ} (t : ℝ) : Measurable (Yf (M := M) (N := N) t) :=
  (((measurable_nn_pair.sub (measurable_Nc_fst t)).sub (measurable_Nc_snd t)).const_mul t)

theorem Yf_abs_le {M N : ℕ} {t : ℝ} (ht : 0 ≤ t) (z : ((Fin N → Fin M) × (Fin (M + N) → ℝ)) × ((Fin N → Fin M) × (Fin (M + N) → ℝ))) :
    |Yf t z| ≤ t * (3 * (M + N)) := by
  unfold Yf
  have h1 := nn_bounds z.1.1 z.2.1
  have h2 := Nc_bounds t z.1
  have h3 := Nc_bounds t z.2
  rw [abs_mul, abs_of_nonneg ht]
  refine mul_le_mul_of_nonneg_left ?_ ht
  rw [abs_le]; constructor <;> linarith

theorem sq_integral_le_of_prob {α : Type*} [MeasurableSpace α] (μ : Measure α) [IsProbabilityMeasure μ] {f : α → ℝ}
    (hf : Integrable f μ) (hf2 : Integrable (fun x => f x ^ 2) μ) : (∫ x, f x ∂μ) ^ 2 ≤ ∫ x, f x ^ 2 ∂μ := by
  set c := ∫ x, f x ∂μ with hc
  have h0 : 0 ≤ ∫ x, (f x - c) ^ 2 ∂μ := integral_nonneg fun x => sq_nonneg _
  have e : (fun x => (f x - c) ^ 2) = fun x => (f x ^ 2 - (2 * c) * f x) + c ^ 2 := by ext x; ring
  have i1 : Integrable (fun x => 2 * c * f x) μ := hf.const_mul _
  have i2 : Integrable (fun x => f x ^ 2 - (2 * c) * f x) μ := hf2.sub i1
  have i3 : Integrable (fun _ : α => c ^ 2) μ := integrable_const _
  rw [e, integral_add i2 i3, integral_sub hf2 i1, integral_const_mul, integral_const] at h0
  simp only [probReal_univ, one_smul] at h0
  rw [← hc] at h0
  nlinarith

theorem real_le_of_ae {α : Type*} [MeasurableSpace α] (μ : Measure α) [IsFiniteMeasure μ] {s t : Set α}
    (h : ∀ᵐ x ∂μ, x ∈ s → x ∈ t) : μ.real s ≤ μ.real t :=
  ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae h)

theorem Nc_fiber {M N : ℕ} (t : ℝ) (ht : 0 ≤ t) (T : Fin N → Fin M) :
    ∫ e, Nc t (T, e) ∂(expLaw (M + N)) ≤ 2 * t * ∑ j, (cnt T j : ℝ) ^ 2 := by
  have hmeas : ∀ i, MeasurableSet {e : Fin (M + N) → ℝ | masses T e i < t} := fun i =>
    measurableSet_lt ((measurable_pi_apply i).comp (measurable_masses T)) measurable_const
  have hNc : ∀ e, Nc t (T, e) = ∑ i, ({e : Fin (M + N) → ℝ | masses T e i < t}.indicator (1 : (Fin (M + N) → ℝ) → ℝ) e) := by
    intro e
    unfold Nc
    rw [Finset.card_filter]
    push_cast
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases hh : masses T e i < t <;> simp [Set.indicator_apply, student, hh]
  have hint : ∫ e, Nc t (T, e) ∂(expLaw (M + N)) = ∑ i, (expLaw (M + N)).real {e | masses T e i < t} := by
    simp_rw [hNc]
    rw [integral_finsetSum]
    · refine Finset.sum_congr rfl fun i _ => ?_
      exact integral_indicator_one (hmeas i)
    · intro i _
      exact (integrable_const (1 : ℝ)).indicator (hmeas i)
  have hi : ∀ i, (expLaw (M + N)).real {e | masses T e i < t} ≤ 2 * t * (cnt T (types T i) : ℝ) := by
    intro i
    refine le_trans (real_le_of_ae _ (t := {e | e i < t * ∑ l ∈ tset T (types T i), e l}) ?_) ?_
    · refine ae_pos.mono fun e he hmem => ?_
      have hp := typeSum_pos T e he (types T i)
      simp only [Set.mem_setOf_eq] at hmem ⊢
      have : masses T e i = e i / typeSum T e (types T i) := by
        have : (∀ i, 0 < e i) := he
        simp [masses, this]
      rw [this, div_lt_iff₀ hp] at hmem
      rw [typeSum_eq] at hmem
      simpa [tset, mul_comm] using hmem
    · have := exp_small_share (tset T (types T i)) i (by simp [tset]) ht
      rw [card_tset] at this
      exact this
  rw [hint]
  calc ∑ i, (expLaw (M + N)).real {e | masses T e i < t} ≤ ∑ i, 2 * t * (cnt T (types T i) : ℝ) :=
        Finset.sum_le_sum fun i _ => hi i
    _ = 2 * t * ∑ j, (cnt T j : ℝ) ^ 2 := by
        rw [← Finset.mul_sum]
        congr 1
        calc ∑ i, (cnt T (types T i) : ℝ) = ∑ i, ∑ j, if types T i = j then (cnt T j : ℝ) else 0 := by
              refine Finset.sum_congr rfl fun i _ => ?_
              simp
          _ = ∑ j, ∑ i, if types T i = j then (cnt T j : ℝ) else 0 := Finset.sum_comm
          _ = ∑ j, (cnt T j : ℝ) ^ 2 := by
              refine Finset.sum_congr rfl fun j _ => ?_
              rw [← Finset.sum_filter, Finset.sum_const, card_types, nsmul_eq_mul]; ring

theorem integral_comp_fst' {α β : Type*} [MeasurableSpace α] [MeasurableSpace β] (μ : Measure α) (ν : Measure β)
    [SFinite μ] [IsProbabilityMeasure ν] (g : α → ℝ) (hg : Measurable g) :
    ∫ z, g z.1 ∂(μ.prod ν) = ∫ x, g x ∂μ := by
  have := (measurePreserving_fst (μ := μ) (ν := ν))
  have h1 := integral_map (μ := μ.prod ν) (f := g) this.measurable.aemeasurable (by rw [this.map_eq]; exact hg.aestronglyMeasurable)
  rw [this.map_eq] at h1
  exact h1.symm

theorem integral_comp_snd' {α β : Type*} [MeasurableSpace α] [MeasurableSpace β] (μ : Measure α) (ν : Measure β)
    [IsProbabilityMeasure μ] [SFinite ν] (g : β → ℝ) (hg : Measurable g) :
    ∫ z, g z.2 ∂(μ.prod ν) = ∫ x, g x ∂ν := by
  have := (measurePreserving_snd (μ := μ) (ν := ν))
  have h1 := integral_map (μ := μ.prod ν) (f := g) this.measurable.aemeasurable (by rw [this.map_eq]; exact hg.aestronglyMeasurable)
  rw [this.map_eq] at h1
  exact h1.symm

theorem Nc_expect {M N : ℕ} (hM : 1 ≤ M) (t : ℝ) (ht : 0 ≤ t) :
    ∫ p, Nc t p ∂(law M N) ≤ 4 * M * t * (((M : ℝ) + N) / M) ^ 2 := by
  haveI : NeZero M := ⟨by omega⟩
  have hint : Integrable (Nc (M := M) (N := N) t) (law M N) := by
    refine Integrable.of_bound (measurable_Nc t).aestronglyMeasurable ((M : ℝ) + N) (Filter.Eventually.of_forall fun p => ?_)
    have := Nc_bounds t p
    rw [Real.norm_eq_abs, abs_of_nonneg this.1]; exact this.2
  rw [law_eq] at hint ⊢
  rw [integral_prod _ hint]
  calc ∫ T, ∫ e, Nc t (T, e) ∂(expLaw (M + N)) ∂(typeLaw N M)
      ≤ ∫ T : Fin N → Fin M, 2 * t * ∑ j, (cnt T j : ℝ) ^ 2 ∂(typeLaw N M) :=
        integral_mono Integrable.of_finite Integrable.of_finite fun T => Nc_fiber t ht T
    _ = 2 * t * ∑ j : Fin M, ∫ T, (cnt T j : ℝ) ^ 2 ∂(typeLaw N M) := by
        rw [integral_const_mul, integral_finsetSum _ fun j _ => Integrable.of_finite]
    _ ≤ 2 * t * ∑ j : Fin M, 2 * (((M : ℝ) + N) / M) ^ 2 := by
        gcongr with j
        exact cnt_sq hM j
    _ = _ := by simp; ring

theorem nn_expect {M N : ℕ} (hM : 2 ≤ M) (hN : M ≤ N) :
    (M : ℝ) * Real.sqrt (((M : ℝ) + N) / M) / 6 ≤
      ∫ z : ((Fin N → Fin M) × (Fin (M + N) → ℝ)) × ((Fin N → Fin M) × (Fin (M + N) → ℝ)), nn z.1.1 z.2.1
        ∂((law M N).prod (law M N)) := by
  haveI : NeZero M := ⟨by omega⟩
  have hmp : MeasurePreserving (Prod.map Prod.fst Prod.fst : ((Fin N → Fin M) × (Fin (M + N) → ℝ)) × ((Fin N → Fin M) × (Fin (M + N) → ℝ)) →
      (Fin N → Fin M) × (Fin N → Fin M)) ((law M N).prod (law M N)) ((typeLaw N M).prod (typeLaw N M)) :=
    (measurePreserving_fst (μ := typeLaw N M) (ν := expLaw (M + N))).prod
      (measurePreserving_fst (μ := typeLaw N M) (ν := expLaw (M + N)))
  have hg : Measurable (fun x : (Fin N → Fin M) × (Fin N → Fin M) => nn x.1 x.2) := Measurable.of_discrete
  have h1 := integral_map (μ := (law M N).prod (law M N)) (f := fun x : (Fin N → Fin M) × (Fin N → Fin M) => nn x.1 x.2)
    hmp.measurable.aemeasurable (by rw [hmp.map_eq]; exact hg.aestronglyMeasurable)
  rw [hmp.map_eq] at h1
  have h2 : ∫ z : ((Fin N → Fin M) × (Fin (M + N) → ℝ)) × ((Fin N → Fin M) × (Fin (M + N) → ℝ)), nn z.1.1 z.2.1
        ∂((law M N).prod (law M N)) = ∫ x, nn x.1 x.2 ∂((typeLaw N M).prod (typeLaw N M)) := h1.symm
  rw [h2]
  unfold nn
  rw [integral_const_mul, integral_finsetSum _ fun j _ => Integrable.of_finite]
  have : ∀ j : Fin M, Real.sqrt (((M : ℝ) + N) / M) / 3 ≤
      ∫ x : (Fin N → Fin M) × (Fin N → Fin M), |(cnt x.1 j : ℝ) - cnt x.2 j| ∂((typeLaw N M).prod (typeLaw N M)) :=
    fun j => cnt_diff_lower hM hN j
  calc (M : ℝ) * Real.sqrt (((M : ℝ) + N) / M) / 6 = 1 / 2 * ∑ _j : Fin M, Real.sqrt (((M : ℝ) + N) / M) / 3 := by
        simp; ring
    _ ≤ _ := by gcongr with j; exact this j

theorem lower_exp {d M N : ℕ} (hM : 2 ≤ M) (hN : M ≤ N) (h : M ≤ d) :
    (M : ℝ) ^ 2 / d * ((M : ℝ) / (M + N)) ^ 2 / (1152 ^ 2 * 1000) ≤ expBarrier h N := by
  haveI : NeZero M := ⟨by omega⟩
  have hd : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  have hMpos : (0 : ℝ) < M := by exact_mod_cast (by omega : 0 < M)
  set κ : ℝ := ((M : ℝ) + N) / M with hκ
  have hκpos : 0 < κ := by positivity
  set s : ℝ := Real.sqrt κ with hs
  have hspos : 0 < s := Real.sqrt_pos.2 hκpos
  have hss : s ^ 2 = κ := Real.sq_sqrt hκpos.le
  set t : ℝ := 1 / (96 * κ * s) with ht
  have ht0 : 0 ≤ t := by positivity
  have htk : t * κ ^ 2 = s / 96 := by
    rw [ht, ← hss]; field_simp
  have hts : t * s = 1 / (96 * κ) := by
    rw [ht]; field_simp
  set μ2 := (law M N).prod (law M N) with hμ2
  have hYi : Integrable (Yf (M := M) (N := N) t) μ2 :=
    Integrable.of_bound (measurable_Yf t).aestronglyMeasurable (t * (3 * (M + N)))
      (Filter.Eventually.of_forall fun z => by rw [Real.norm_eq_abs]; exact Yf_abs_le ht0 z)
  have hZm : Measurable (fun z => max (Yf (M := M) (N := N) t z) 0) := (measurable_Yf t).max measurable_const
  have hZi : Integrable (fun z => max (Yf (M := M) (N := N) t z) 0) μ2 :=
    Integrable.of_bound hZm.aestronglyMeasurable (t * (3 * (M + N)))
      (Filter.Eventually.of_forall fun z => by
        rw [Real.norm_eq_abs, abs_of_nonneg (le_max_right _ _)]
        exact max_le ((le_abs_self _).trans (Yf_abs_le ht0 z)) (by positivity))
  have hZ2i : Integrable (fun z => max (Yf (M := M) (N := N) t z) 0 ^ 2) μ2 :=
    Integrable.of_bound (hZm.pow_const 2).aestronglyMeasurable ((t * (3 * (M + N))) ^ 2)
      (Filter.Eventually.of_forall fun z => by
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
        exact pow_le_pow_left₀ (le_max_right _ _) (max_le ((le_abs_self _).trans (Yf_abs_le ht0 z)) (by positivity)) 2)
  -- the expectation of Y
  have hnn := nn_expect hM hN
  have hNc := Nc_expect (N := N) (by omega : 1 ≤ M) t ht0
  have hEY : ∫ z, Yf t z ∂μ2 = t * ((∫ z, nn z.1.1 z.2.1 ∂μ2) - (∫ p, Nc t p ∂(law M N)) - ∫ p, Nc t p ∂(law M N)) := by
    have i1 : Integrable (fun z : ((Fin N → Fin M) × (Fin (M + N) → ℝ)) × ((Fin N → Fin M) × (Fin (M + N) → ℝ)) => nn z.1.1 z.2.1) μ2 :=
      Integrable.of_bound measurable_nn_pair.aestronglyMeasurable ((M : ℝ) + N)
        (Filter.Eventually.of_forall fun z => by
          have := nn_bounds z.1.1 z.2.1
          rw [Real.norm_eq_abs, abs_of_nonneg this.1]; exact this.2)
    have i2 : Integrable (fun z : ((Fin N → Fin M) × (Fin (M + N) → ℝ)) × ((Fin N → Fin M) × (Fin (M + N) → ℝ)) => Nc t z.1) μ2 :=
      Integrable.of_bound (measurable_Nc_fst t).aestronglyMeasurable ((M : ℝ) + N)
        (Filter.Eventually.of_forall fun z => by
          have := Nc_bounds t z.1
          rw [Real.norm_eq_abs, abs_of_nonneg this.1]; exact this.2)
    have i3 : Integrable (fun z : ((Fin N → Fin M) × (Fin (M + N) → ℝ)) × ((Fin N → Fin M) × (Fin (M + N) → ℝ)) => Nc t z.2) μ2 :=
      Integrable.of_bound (measurable_Nc_snd t).aestronglyMeasurable ((M : ℝ) + N)
        (Filter.Eventually.of_forall fun z => by
          have := Nc_bounds t z.2
          rw [Real.norm_eq_abs, abs_of_nonneg this.1]; exact this.2)
    have e1 : ∫ z : ((Fin N → Fin M) × (Fin (M + N) → ℝ)) × ((Fin N → Fin M) × (Fin (M + N) → ℝ)), Nc t z.1 ∂μ2 =
        ∫ p, Nc t p ∂(law M N) := integral_comp_fst' _ _ _ (measurable_Nc t)
    have e2 : ∫ z : ((Fin N → Fin M) × (Fin (M + N) → ℝ)) × ((Fin N → Fin M) × (Fin (M + N) → ℝ)), Nc t z.2 ∂μ2 =
        ∫ p, Nc t p ∂(law M N) := integral_comp_snd' _ _ _ (measurable_Nc t)
    have i12 : Integrable (fun z : ((Fin N → Fin M) × (Fin (M + N) → ℝ)) × ((Fin N → Fin M) × (Fin (M + N) → ℝ)) =>
        nn z.1.1 z.2.1 - Nc t z.1) μ2 := i1.sub i2
    unfold Yf
    rw [integral_const_mul, integral_sub i12 i3, integral_sub i1 i2, e1, e2]
  have hEYlow : M / (1152 * κ) ≤ ∫ z, Yf t z ∂μ2 := by
    rw [hEY]
    have h4 : (∫ p, Nc t p ∂(law M N)) ≤ 4 * M * t * κ ^ 2 := hNc
    have h5 : (M : ℝ) * s / 6 ≤ ∫ z, nn z.1.1 z.2.1 ∂μ2 := hnn
    have h6 : t * ((M : ℝ) * s / 6 - 2 * (4 * M * t * κ ^ 2)) ≤
        t * ((∫ z, nn z.1.1 z.2.1 ∂μ2) - (∫ p, Nc t p ∂(law M N)) - ∫ p, Nc t p ∂(law M N)) := by
      exact mul_le_mul_of_nonneg_left (by linarith) ht0
    refine le_trans (le_of_eq ?_) h6
    have : 4 * (M : ℝ) * t * κ ^ 2 = 4 * M * (s / 96) := by rw [mul_assoc (4 * (M : ℝ)) t, htk]
    rw [this]
    have : t * ((M : ℝ) * s / 6 - 2 * (4 * M * (s / 96))) = M * (t * s) / 12 := by ring
    rw [this, hts]; field_simp; ring
  -- Jensen
  have hJ := sq_integral_le_of_prob μ2 hZi hZ2i
  have hEZ : ∫ z, Yf t z ∂μ2 ≤ ∫ z, max (Yf t z) 0 ∂μ2 :=
    integral_mono hYi hZi fun z => le_max_left _ _
  have hpos : 0 ≤ (M : ℝ) / (1152 * κ) := by positivity
  have hmain : ((M : ℝ) / (1152 * κ)) ^ 2 / (1000 * d) ≤ expBarrier h N := by
    have hA : ∫ z, max (Yf t z) 0 ^ 2 / (1000 * d) ∂μ2 ≤ expBarrier h N := by
      unfold expBarrier
      refine integral_mono (hZ2i.div_const _) (integrable_minBarrier hM h N) fun z => ?_
      exact minBarrier_ge_Yf hM h ht0 z.1 z.2
    refine le_trans ?_ hA
    rw [integral_div]
    gcongr
    calc ((M : ℝ) / (1152 * κ)) ^ 2 ≤ (∫ z, max (Yf t z) 0 ∂μ2) ^ 2 := by
          gcongr; exact hEYlow.trans hEZ
      _ ≤ _ := hJ
  refine le_trans (le_of_eq ?_) hmain
  have : (M : ℝ) / (M + N) = 1 / κ := by rw [hκ]; field_simp
  rw [this]
  field_simp

/-- **Theorem 2.** With absolute constants, the expected barrier relative to the loss of the zero network is at most
`C (M / m)²` for every width `m = M + N`, and at least `c (M / m)²` for `m ≥ 2 M`. -/
theorem expected_barrier_rate : ∃ c C : ℝ, 0 < c ∧ ∀ (d M N : ℕ) (_ : 2 ≤ M) (h : M ≤ d),
    expBarrier h N ≤ C * ((M : ℝ) / (M + N)) ^ 2 * loss h (fun _ : Fin (M + N) => 0) ∧
    (M ≤ N → c * ((M : ℝ) / (M + N)) ^ 2 * loss h (fun _ : Fin (M + N) => 0) ≤ expBarrier h N) := by
  obtain ⟨C1, hC1, h1⟩ := exp_ratioMin_sq
  obtain ⟨C2, hC2, h2⟩ := cnt_excess_upper
  refine ⟨1 / (1152 ^ 2 * 1000 * 100000), 1000 * C1 * C2, by positivity, fun d M N hM h => ⟨?_, fun hN => ?_⟩⟩
  · have hd : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
    have hu := upper_exp hM h C1 C2 (fun s u hs hu => h1 (M + N) s u hs hu)
      (fun j => h2 N M (by omega) j) hC1.le
    have hL := (zero_loss_bounds (N := N) hM h).1
    have hq : (0 : ℝ) ≤ C1 * C2 * ((M : ℝ) / (M + N)) ^ 2 := by positivity
    have e1 : (M : ℝ) ^ 2 / d = 1000 * ((M : ℝ) ^ 2 / (1000 * d)) := by field_simp
    calc expBarrier h N ≤ (M : ℝ) ^ 2 * C1 * C2 * ((M : ℝ) / (M + N)) ^ 2 / d := hu
      _ = C1 * C2 * ((M : ℝ) / (M + N)) ^ 2 * ((M : ℝ) ^ 2 / d) := by ring
      _ = 1000 * (C1 * C2 * ((M : ℝ) / (M + N)) ^ 2) * ((M : ℝ) ^ 2 / (1000 * d)) := by rw [e1]; ring
      _ ≤ 1000 * (C1 * C2 * ((M : ℝ) / (M + N)) ^ 2) * loss h (fun _ : Fin (M + N) => 0) := by
          gcongr
      _ = _ := by ring
  · have hd : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
    have hl := lower_exp hM hN h
    have hL := (zero_loss_bounds (N := N) hM h).2
    have hq : (0 : ℝ) ≤ 1 / (1152 ^ 2 * 1000 * 100000) * ((M : ℝ) / (M + N)) ^ 2 := by positivity
    calc 1 / (1152 ^ 2 * 1000 * 100000) * ((M : ℝ) / (M + N)) ^ 2 * loss h (fun _ : Fin (M + N) => 0)
        ≤ 1 / (1152 ^ 2 * 1000 * 100000) * ((M : ℝ) / (M + N)) ^ 2 * (100000 * ((M : ℝ) ^ 2 / d)) := by
          gcongr
      _ = (M : ℝ) ^ 2 / d * ((M : ℝ) / (M + N)) ^ 2 / (1152 ^ 2 * 1000) := by ring
      _ ≤ expBarrier h N := hl

end PermBarrier
