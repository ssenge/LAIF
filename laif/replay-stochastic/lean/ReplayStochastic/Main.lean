import ReplayStochastic.Learner
import ReplayStochastic.Numerics
import Mathlib.Probability.ProductMeasure
import Mathlib.Probability.Independence.InfinitePi

/-!
# Expected number of mistakes of the closure learner in the replay setting

The points are independent with a common law. The labels and the target may depend on the whole
sequence of points in any way, as long as each label is legal.
-/

namespace ReplayStochastic

open MeasureTheory ProbabilityTheory

variable {α : Type*}

/-- Free sequences of length `k` inside a member of `H`, newest point first. -/
def FreeSet (H : Set (Set α)) (k : ℕ) : Set (Fin k → α) :=
  {z | Free H z ∧ ∃ h ∈ H, ∀ j, z j ∈ h}

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  [MeasurableSpace α] {μ : Measure α} {X : ℕ → Ω → α} {H : Set (Set α)} {d : ℕ}

lemma law (hX : ∀ i, Measurable (X i)) (hind : iIndepFun X P) (hid : ∀ i, P.map (X i) = μ)
    {k : ℕ} {i : Fin k → ℕ} (hi : i.Injective) :
    P.map (fun ω j => X (i j) ω) = Measure.pi fun _ => μ := by
  rw [(iIndepFun_iff_map_fun_eq_pi_map fun j => (hX (i j)).aemeasurable).1 (hind.precomp hi)]
  simp only [hid]

/-- The probability that `k` of the points form a free sequence is at most `d ^ k / k!`. -/
lemma prob_free_le (hH : InterClosed H) (hd : VCLe H d) (hmeas : ∀ k, MeasurableSet (FreeSet H k))
    (hX : ∀ i, Measurable (X i)) (hind : iIndepFun X P) (hid : ∀ i, P.map (X i) = μ)
    {k : ℕ} {i : Fin k → ℕ} (hi : i.Injective) :
    P {ω | (fun j => X (i j) ω) ∈ FreeSet H k} ≤ ENNReal.ofReal ((d : ℝ) ^ k / k.factorial) := by
  classical
  let E : Equiv.Perm (Fin k) → Set Ω := fun σ => {ω | (fun j => X (i (σ j)) ω) ∈ FreeSet H k}
  have hm : ∀ σ : Equiv.Perm (Fin k), Measurable fun ω j => X (i (σ j)) ω :=
    fun σ => Measurable.of_eval fun j => hX _
  have hE : ∀ σ, MeasurableSet (E σ) := fun σ => hm σ (hmeas k)
  have hEq : ∀ σ, P (E σ) = P (E 1) := by
    intro σ
    have h1 := law hX hind hid (i := i ∘ σ) (hi.comp σ.injective)
    have h2 := law hX hind hid hi
    have e1 : P (E σ) = P.map (fun ω j => X (i (σ j)) ω) (FreeSet H k) :=
      (Measure.map_apply (hm σ) (hmeas k)).symm
    have e2 : P (E 1) = P.map (fun ω j => X (i j) ω) (FreeSet H k) :=
      (Measure.map_apply (hm 1) (hmeas k)).symm
    rw [e1, e2, h2]
    exact congrArg (fun m : Measure (Fin k → α) => m (FreeSet H k)) h1
  have hcount : ∀ ω, ∑ σ, (E σ).indicator (1 : Ω → ENNReal) ω ≤ (d : ENNReal) ^ k := by
    intro ω
    by_cases hin : ∃ h ∈ H, ∀ j, X (i j) ω ∈ h
    · obtain ⟨h, hh, hz⟩ := hin
      have hc := card_free_orders_le hH hd hh (fun j => X (i j) ω) hz
      calc ∑ σ, (E σ).indicator (1 : Ω → ENNReal) ω
          ≤ ∑ σ : Equiv.Perm (Fin k),
              if Free H ((fun j => X (i j) ω) ∘ σ) then (1 : ENNReal) else 0 := by
            refine Finset.sum_le_sum fun σ _ => ?_
            by_cases hσ : ω ∈ E σ
            · have : Free H ((fun j => X (i j) ω) ∘ σ) := hσ.1
              simp [hσ, this]
            · simp [hσ]
        _ = ((Finset.univ.filter fun σ : Equiv.Perm (Fin k) =>
              Free H ((fun j => X (i j) ω) ∘ σ)).card : ENNReal) := by simp
        _ ≤ (d : ENNReal) ^ k := by exact_mod_cast hc
    · have : ∀ σ, ω ∉ E σ := by
        rintro σ ⟨-, h, hh, hz⟩
        exact hin ⟨h, hh, fun j => by simpa using hz (σ.symm j)⟩
      simp [this]
  have hsum : (k.factorial : ENNReal) * P (E 1) ≤ (d : ENNReal) ^ k := by
    calc (k.factorial : ENNReal) * P (E 1) = ∑ σ, P (E σ) := by
          simp [hEq, Fintype.card_perm]
      _ = ∫⁻ ω, ∑ σ, (E σ).indicator (1 : Ω → ENNReal) ω ∂P := by
          rw [lintegral_finsetSum _ fun σ _ => measurable_one.indicator (hE σ)]
          exact Finset.sum_congr rfl fun σ _ => (lintegral_indicator_one (hE σ)).symm
      _ ≤ ∫⁻ _, (d : ENNReal) ^ k ∂P := lintegral_mono hcount
      _ = (d : ENNReal) ^ k := by simp
  have hk : (0 : ℝ) < k.factorial := by exact_mod_cast k.factorial_pos
  rw [ENNReal.ofReal_div_of_pos hk, ENNReal.ofReal_pow (by positivity), ENNReal.ofReal_natCast,
    ENNReal.ofReal_natCast]
  refine (ENNReal.le_div_iff_mul_le (Or.inl (by positivity)) (Or.inl (by simp))).2 ?_
  rw [mul_comm]
  exact hsum

/-- The event of a free subsequence at the positions `s`. -/
def freeAt (H : Set (Set α)) (X : ℕ → Ω → α) (k : ℕ) (s : Finset ℕ) : Set Ω :=
  {ω | ∃ hs : s.card = k, (fun j : Fin k => X (s.orderEmbOfFin hs j.rev) ω) ∈ FreeSet H k}

omit [MeasurableSpace Ω] [MeasurableSpace α] in
lemma hasFree_eq (T k : ℕ) :
    {ω | HasFree H T k fun t => X t ω} = ⋃ s ∈ (Finset.range T).powersetCard k, freeAt H X k s := by
  ext ω
  simp only [HasFree, freeAt, FreeSet, Set.mem_iUnion, Set.mem_ofPred_eq, exists_prop]

lemma measurableSet_freeAt (hmeas : ∀ k, MeasurableSet (FreeSet H k)) (hX : ∀ i, Measurable (X i))
    (k : ℕ) (s : Finset ℕ) : MeasurableSet (freeAt H X k s) := by
  by_cases hs : s.card = k
  · have : freeAt H X k s =
        (fun ω (j : Fin k) => X (s.orderEmbOfFin hs j.rev) ω) ⁻¹' FreeSet H k := by
      ext ω; exact ⟨fun ⟨_, h⟩ => h, fun h => ⟨hs, h⟩⟩
    rw [this]
    exact (Measurable.of_eval fun j => hX _) (hmeas k)
  · have : freeAt H X k s = ∅ := by ext ω; exact ⟨fun ⟨h, _⟩ => hs h, fun h => h.elim⟩
    rw [this]; exact MeasurableSet.empty

/-- Union bound over the positions. -/
lemma prob_hasFree_le (hH : InterClosed H) (hd : VCLe H d)
    (hmeas : ∀ k, MeasurableSet (FreeSet H k)) (hX : ∀ i, Measurable (X i))
    (hind : iIndepFun X P) (hid : ∀ i, P.map (X i) = μ) (T k : ℕ) :
    P {ω | HasFree H T k fun t => X t ω}
      ≤ ENNReal.ofReal (min 1 ((T.choose k : ℝ) * ((d : ℝ) ^ k / k.factorial))) := by
  rw [ENNReal.ofReal_min, ENNReal.ofReal_one]
  refine le_min prob_le_one ?_
  rw [hasFree_eq, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_natCast]
  refine (measure_biUnion_finset_le _ _).trans ?_
  calc ∑ s ∈ (Finset.range T).powersetCard k, P (freeAt H X k s)
      ≤ ∑ _s ∈ (Finset.range T).powersetCard k, ENNReal.ofReal ((d : ℝ) ^ k / k.factorial) := by
        refine Finset.sum_le_sum fun s hs => ?_
        have hc := (Finset.mem_powersetCard.1 hs).2
        refine (measure_mono ?_).trans (prob_free_le hH hd hmeas hX hind hid
          (i := fun j : Fin k => s.orderEmbOfFin hc j.rev)
          ((s.orderEmbOfFin hc).injective.comp Fin.rev_injective))
        rintro ω ⟨_, h⟩
        exact h
    _ = _ := by simp

/-- **Theorem 1.** For independent points with a common law, an intersection-closed class in which
every shattered finite set has at most `d` points, and any legal labels, the closure learner makes
at most `e² √(dT) + 1` mistakes in expectation. The target `f` and the labels `y` may depend on
the whole sequence of points. -/
theorem expected_mistakes_le (hH : InterClosed H) (hd : VCLe H d)
    (hmeas : ∀ k, MeasurableSet (FreeSet H k)) (hX : ∀ i, Measurable (X i))
    (hind : iIndepFun X P) (hid : ∀ i, P.map (X i) = μ) (T : ℕ)
    (f : Ω → Set α) (hf : ∀ ω, f ω ∈ H) (y : Ω → ℕ → Prop)
    (hl : ∀ ω, Legal H (f ω) (fun t => X t ω) (y ω) T) :
    ∫⁻ ω, (mistakes H (f ω) (fun t => X t ω) (y ω) T : ENNReal) ∂P
      ≤ ENNReal.ofReal (Real.exp 1 ^ 2 * √(d * T) + 1) := by
  classical
  have hms : ∀ k, MeasurableSet {ω | HasFree H T k fun t => X t ω} := fun k => by
    rw [hasFree_eq]
    exact Finset.measurableSet_biUnion _ fun s _ => measurableSet_freeAt hmeas hX k s
  calc ∫⁻ ω, (mistakes H (f ω) (fun t => X t ω) (y ω) T : ENNReal) ∂P
      ≤ ∫⁻ ω, ∑ k ∈ Finset.Icc 1 T,
          {ω | HasFree H T k fun t => X t ω}.indicator (1 : Ω → ENNReal) ω ∂P := by
        refine lintegral_mono fun ω => ?_
        refine (Nat.cast_le.2 (mistakes_le_freeLen hH (hf ω) (hl ω))).trans (le_of_eq ?_)
        simp [freeLen, Set.indicator_apply]
    _ = ∑ k ∈ Finset.Icc 1 T, P {ω | HasFree H T k fun t => X t ω} := by
        rw [lintegral_finsetSum _ fun k _ => measurable_one.indicator (hms k)]
        exact Finset.sum_congr rfl fun k _ => lintegral_indicator_one (hms k)
    _ ≤ ∑ k ∈ Finset.Icc 1 T,
          ENNReal.ofReal (min 1 ((T.choose k : ℝ) * ((d : ℝ) ^ k / k.factorial))) :=
        Finset.sum_le_sum fun k _ => prob_hasFree_le hH hd hmeas hX hind hid T k
    _ = ENNReal.ofReal (∑ k ∈ Finset.Icc 1 T,
          min 1 ((T.choose k : ℝ) * ((d : ℝ) ^ k / k.factorial))) :=
        (ENNReal.ofReal_sum_of_nonneg fun k _ => by positivity).symm
    _ ≤ _ := ENNReal.ofReal_le_ofReal (sum_min_le d T)

/-- On a countable domain the measurability hypothesis always holds. -/
lemma measurableSet_freeSet [Countable α] [MeasurableSingletonClass α] (k : ℕ) :
    MeasurableSet (FreeSet H k) :=
  (Set.to_countable _).measurableSet

/-! ### The hypotheses can hold, and the count can be positive -/

/-- The initial segments of `ℕ`, with `ℕ` itself. -/
def lowerSets : Set (Set ℕ) := {s | IsLowerSet s}

lemma lowerSets_interClosed : InterClosed lowerSets := fun _ hS _ => isLowerSet_sInter hS

lemma lowerSets_vc : VCLe lowerSets 1 := by
  intro E hE
  refine Finset.card_le_one.2 fun a ha b hb => ?_
  by_contra hne
  wlog hab : a < b generalizing a b
  · exact this b hb a ha (Ne.symm hne) (lt_of_le_of_ne (not_lt.1 hab) (Ne.symm hne))
  obtain ⟨h, hh, hx⟩ := hE {b} (by simpa using hb)
  have h1 : b ∈ h := (hx b hb).2 (by simp)
  have h2 := (hx a ha).1 (hh hab.le h1)
  exact hne (by simpa using h2)

/-- A legal game with a mistake: the point `0`, the target `ℕ`, the true label. -/
example : Legal lowerSets Set.univ (fun _ => 0) (fun _ => True) 1 ∧
    mistakes lowerSets Set.univ (fun _ => 0) (fun _ => True) 1 = 1 := by
  classical
  refine ⟨fun t _ => Or.inl (by simp), ?_⟩
  have h0 : (0 : ℕ) ∉ clos lowerSets ∅ :=
    fun h => (h ∅ ⟨isLowerSet_empty, subset_rfl⟩).elim
  simp [mistakes, Mistake, Finset.filter_singleton, hyp, h0]

/-- All hypotheses of the theorem hold together, for every law on `ℕ`. -/
example (μ : Measure ℕ) [IsProbabilityMeasure μ] :
    ∃ (P : Measure (ℕ → ℕ)) (_ : IsProbabilityMeasure P) (X : ℕ → (ℕ → ℕ) → ℕ),
      (∀ i, Measurable (X i)) ∧ iIndepFun X P ∧ (∀ i, P.map (X i) = μ) ∧
      InterClosed lowerSets ∧ VCLe lowerSets 1 ∧ ∀ k, MeasurableSet (FreeSet lowerSets k) :=
  ⟨Measure.infinitePi fun _ => μ, inferInstance, fun i ω => ω i, fun i => measurable_pi_apply i,
    iIndepFun_infinitePi (P := fun _ => μ) (X := fun _ x => x) fun _ => measurable_id,
    fun i => (measurePreserving_eval_infinitePi (fun _ => μ) i).map_eq,
    lowerSets_interClosed, lowerSets_vc, fun k => measurableSet_freeSet k⟩

end ReplayStochastic
