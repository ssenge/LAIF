import Mathlib
import U11M7_Chernoff

/-!
# The keeping procedure for the outputs of QSample

State of the procedure: the number `k` of kept vectors and the vectors themselves.  A new
output is kept when fewer than `i` vectors are kept, its norm is at most `ρ`, and it does not
lie in the real span of the vectors kept before.
-/

open MeasureTheory
open scoped ENNReal RealInnerProductSpace

namespace U11M7

open U11M3

/-- The state of the procedure in dimension `n`: the number of kept vectors and the vectors. -/
abbrev KState (n : ℕ) := Σ k : ℕ, (Fin k → En n)

/-- The empty state. -/
def KState.empty (n : ℕ) : KState n := ⟨0, Fin.elim0⟩

/-- One step of the procedure on a new output `y`: keep `y` if fewer than `i` vectors are
kept, `‖y‖ ≤ ρ` and `y` is not in the real span of the kept vectors. -/
noncomputable def keepStep {n : ℕ} (i : ℕ) (ρ : ℝ) (κ : KState n) (y : En n) : KState n := by
  classical
  exact if κ.1 < i ∧ ‖y‖ ≤ ρ ∧ y ∉ Submodule.span ℝ (Set.range κ.2) then
    ⟨κ.1 + 1, Fin.snoc (α := fun _ => En n) κ.2 y⟩ else κ

/-- The state after the sequence `y` of outputs of the runs. -/
noncomputable def kept {n : ℕ} (i : ℕ) (ρ : ℝ) (T : ℕ) (y : Fin T → En n) : KState n :=
  foldS (KState.empty n) (keepStep i ρ) T y

lemma keepStep_cond {n : ℕ} {i : ℕ} {ρ : ℝ} {κ : KState n} {y : En n}
    (h : κ.1 < i ∧ ‖y‖ ≤ ρ ∧ y ∉ Submodule.span ℝ (Set.range κ.2)) :
    keepStep i ρ κ y = ⟨κ.1 + 1, Fin.snoc (α := fun _ => En n) κ.2 y⟩ := by
  unfold keepStep; simp [h]

lemma keepStep_not {n : ℕ} {i : ℕ} {ρ : ℝ} {κ : KState n} {y : En n}
    (h : ¬ (κ.1 < i ∧ ‖y‖ ≤ ρ ∧ y ∉ Submodule.span ℝ (Set.range κ.2))) :
    keepStep i ρ κ y = κ := by
  unfold keepStep; simp [h]

lemma keepStep_fst_ge {n : ℕ} (i : ℕ) (ρ : ℝ) (κ : KState n) (y : En n) :
    κ.1 ≤ (keepStep i ρ κ y).1 := by
  by_cases h : κ.1 < i ∧ ‖y‖ ≤ ρ ∧ y ∉ Submodule.span ℝ (Set.range κ.2)
  · rw [keepStep_cond h]; exact Nat.le_succ _
  · rw [keepStep_not h]

lemma keepStep_fst_le {n : ℕ} (i : ℕ) (ρ : ℝ) (κ : KState n) (y : En n) :
    (keepStep i ρ κ y).1 ≤ κ.1 + 1 := by
  by_cases h : κ.1 < i ∧ ‖y‖ ≤ ρ ∧ y ∉ Submodule.span ℝ (Set.range κ.2)
  · rw [keepStep_cond h]
  · rw [keepStep_not h]; exact Nat.le_succ _

lemma keepStep_succ_iff {n : ℕ} (i : ℕ) (ρ : ℝ) (κ : KState n) (y : En n) (hk : κ.1 < i) :
    (keepStep i ρ κ y).1 = κ.1 + 1 ↔ (‖y‖ ≤ ρ ∧ y ∉ Submodule.span ℝ (Set.range κ.2)) := by
  by_cases h : κ.1 < i ∧ ‖y‖ ≤ ρ ∧ y ∉ Submodule.span ℝ (Set.range κ.2)
  · rw [keepStep_cond h]; simp [h.2]
  · rw [keepStep_not h]
    simp only [hk, true_and] at h
    simp [h]

variable {P : MlweC.Par} [NeZero P.N]

/-- The invariant of the kept vectors: at most `i` of them, linearly independent, in `X`, of
norm at most `ρ`. -/
def KInv (X : ModLat P) (i : ℕ) (ρ : ℝ) (κ : KState P.n) : Prop :=
  κ.1 ≤ i ∧ LinearIndependent ℝ κ.2 ∧ ∀ j, κ.2 j ∈ X.L ∧ ‖κ.2 j‖ ≤ ρ

lemma KInv_empty (X : ModLat P) (i : ℕ) (ρ : ℝ) : KInv X i ρ (KState.empty P.n) := by
  have h0 : IsEmpty (Fin (KState.empty P.n).1) := (inferInstance : IsEmpty (Fin 0))
  exact ⟨Nat.zero_le _, linearIndependent_empty_type, fun j => (h0.false j).elim⟩

lemma KInv_step (X : ModLat P) (i : ℕ) (ρ : ℝ) (κ : KState P.n) (y : En P.n) (hy : y ∈ X.L)
    (h : KInv X i ρ κ) : KInv X i ρ (keepStep i ρ κ y) := by
  by_cases hc : κ.1 < i ∧ ‖y‖ ≤ ρ ∧ y ∉ Submodule.span ℝ (Set.range κ.2)
  · rw [keepStep_cond hc]
    refine ⟨hc.1, h.2.1.finSnoc hc.2.2, fun j => ?_⟩
    refine Fin.lastCases ?_ (fun j => ?_) j
    · simpa using ⟨hy, hc.2.1⟩
    · simpa using h.2.2 j
  · rw [keepStep_not hc]; exact h

lemma countable_lat (X : ModLat P) : Countable X.L := by
  have hsurj : Function.Surjective (fun c : Fin X.r → ℤ =>
      (⟨∑ j, c j • X.b j, Submodule.sum_mem _ fun j _ =>
        Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)⟩ : X.L)) := by
    intro x
    obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℤ).1 x.2
    exact ⟨c, Subtype.ext hc⟩
  exact hsurj.countable

lemma lat_measurable (X : ModLat P) : MeasurableSet (X.L : Set (En P.n)) := by
  haveI := countable_lat X
  exact (Set.countable_coe_iff.1 (by simpa using this)).measurableSet

lemma finrank_spanX (X : ModLat P) : Module.finrank ℝ (spanX X) = X.r := by
  have h : spanX X = Submodule.span ℝ (Set.range X.b) := by
    unfold spanX ModLat.L MlweJ.lat
    exact Submodule.span_span_of_tower ℤ ℝ _
  rw [h, finrank_span_eq_card X.indep]; simp

/-- The explicit constant of the Chernoff argument. -/
def chernoffC : ℝ := 20

/-- The number of runs `⌈C (i + ln (1/ε))⌉`. -/
noncomputable def numRuns (i : ℕ) (ε : ℝ) : ℕ := ⌈chernoffC * ((i : ℝ) + Real.log (1 / ε))⌉₊

theorem cor197_chernoff_aux (h53 : Lemma53c) (hB : Fact23bTail)
    {X : ModLat P} {R : ℕ} (Q : QInterface X R) (U : Q.UDec) {s : ℝ} (hs : 0 < s) (hR : 0 < R)
    (hn : 16 ≤ P.n) (hf : (Q.law U).f (groupG X R) s ≤ 0.003)
    (hD : Discr X R (√2 / s)) (i : ℕ) (hi : i ≤ X.r) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    ∃ M : Set (Fin (numRuns i ε) → En P.n), MeasurableSet M ∧
      (∀ y ∈ M, ∃ v : Fin i → En P.n, kept i (√(2 * (P.n : ℝ)) / s) (numRuns i ε) y = ⟨i, v⟩ ∧
        LinearIndependent ℝ v ∧ ∀ j, v j ∈ X.L ∧ ‖v j‖ ≤ √(2 * (P.n : ℝ)) / s) ∧
      ENNReal.ofReal (1 - ε) ≤ Q.qs U s (numRuns i ε) (fun _ => √2 / s) M := by
  set r : ℝ := √2 / s with hr_def
  set ρ : ℝ := √(2 * (P.n : ℝ)) / s with hρ
  have hr : 0 < r := by positivity
  have hSv : (Q.law U).S (groupG X R) s = 1 - (Q.law U).f (groupG X R) s := by
    unfold U11M2.Decoder.f; ring
  have hSpos : 0 < (Q.law U).S (groupG X R) s := by linarith
  have h1s : 1 / s ≤ r := by
    rw [hr_def, div_le_div_iff_of_pos_right hs]
    have : (1 : ℝ) ≤ √2 := by rw [Real.one_le_sqrt]; norm_num
    exact this
  set T := numRuns i ε with hT
  haveI : IsProbabilityMeasure (Q.qs U s 1 (fun _ => r)) := Q.qs_prob _ _ _ _
  set μ1 : Measure (En P.n) := (Q.qs U s 1 (fun _ => r)).map (fun y => y 0) with hμ1
  have hev : Measurable (fun y : Fin 1 → En P.n => y 0) := measurable_pi_apply 0
  haveI : IsProbabilityMeasure μ1 := ⟨by rw [hμ1, Measure.map_apply hev MeasurableSet.univ]; simp⟩
  have hLm := lat_measurable X
  have hμ1L : ∀ᵐ x ∂μ1, x ∈ (X.L : Set (En P.n)) := by
    rw [hμ1, ae_map_iff (p := fun x => x ∈ (X.L : Set (En P.n))) hev.aemeasurable hLm]
    filter_upwards [Q.qs_mem U s 1 (fun _ => r)] with z hz using hz 0
  haveI := countable_lat X
  set ν1 : Measure X.L := μ1.comap Subtype.val with hν1
  have hmap : ν1.map Subtype.val = μ1 := by
    have h := map_comap_subtype_coe hLm μ1
    rw [hν1]
    refine h.trans ?_
    exact Measure.restrict_eq_self_of_ae_mem hμ1L
  haveI : IsProbabilityMeasure ν1 := by
    constructor
    have := congrArg (fun m => m Set.univ) hmap
    simp only [Measure.map_apply measurable_subtype_coe MeasurableSet.univ, Set.preimage_univ,
      measure_univ] at this
    exact this
  have hπ : Q.qs U s T (fun _ => r) =
      (Measure.pi fun _ : Fin T => ν1).map (fun w j => (w j).1) := by
    rw [Q.indep U s T (fun _ => r) hs hSpos (fun _ => h1s) (fun _ => hD),
      Measure.pi_map_pi (fun _ => measurable_subtype_coe.aemeasurable)]
    simp only [hmap]
    rfl
  -- success of one run, from the single-run estimate
  have hsucc : ∀ κ : KState P.n, KInv X i ρ κ → κ.1 < i →
      ENNReal.ofReal 0.15 ≤ ν1 {a : X.L | (keepStep i ρ κ a.1).1 = κ.1 + 1} := by
    intro κ hκ hlt
    set V' : Submodule ℝ (En P.n) := Submodule.span ℝ (Set.range κ.2) with hV'def
    have hle : V' ≤ spanX X := by
      refine Submodule.span_le.2 ?_
      rintro _ ⟨j, rfl⟩
      exact Submodule.subset_span (hκ.2.2 j).1
    have hfin : Module.finrank ℝ V' = κ.1 := by
      rw [hV'def, finrank_span_eq_card hκ.2.1]; simp
    have hV' : V' < spanX X := by
      refine lt_of_le_of_ne hle fun h => ?_
      have := congrArg (fun W : Submodule ℝ (En P.n) => Module.finrank ℝ W) h
      rw [hfin, finrank_spanX] at this
      omega
    have hrun := cor197_run_aux h53 hB Q U hs hR hn hf hD V' hV'
    set A1 : Set (En P.n) := {y | y ∉ V' ∧ ‖y‖ ≤ ρ} with hA1
    have hA1m : MeasurableSet A1 := by
      have h1 : MeasurableSet ((V' : Set (En P.n))ᶜ) :=
        (Submodule.closed_of_finiteDimensional V').measurableSet.compl
      have h2 : MeasurableSet {y : En P.n | ‖y‖ ≤ ρ} :=
        measurableSet_le measurable_norm measurable_const
      exact h1.inter h2
    have hset : {a : X.L | (keepStep i ρ κ a.1).1 = κ.1 + 1} = Subtype.val ⁻¹' A1 := by
      ext a
      simp only [Set.mem_setOf_eq, Set.mem_preimage, hA1, SetLike.mem_coe]
      rw [keepStep_succ_iff i ρ κ a.1 hlt]
      exact and_comm
    rw [hset, ← Measure.map_apply measurable_subtype_coe hA1m, hmap, hμ1,
      Measure.map_apply hev hA1m]
    refine ENNReal.ofReal_le_of_le_toReal ?_
    exact hrun
  -- the Chernoff bound over the runs
  have hTle : 20 * ((i : ℝ) + Real.log (1 / ε)) ≤ T := by
    have := Nat.le_ceil (chernoffC * ((i : ℝ) + Real.log (1 / ε)))
    simpa [chernoffC, hT, numRuns] using this
  have hch := chernoff_abs ν1 (KState.empty P.n) (fun κ (a : X.L) => keepStep i ρ κ a.1)
    Sigma.fst (KInv X i ρ) i 0.15 (by norm_num) (by norm_num) (KInv_empty X i ρ)
    (fun κ a h => KInv_step X i ρ κ a.1 a.2 h) rfl
    (fun κ a => keepStep_fst_ge i ρ κ a.1) (fun κ a => keepStep_fst_le i ρ κ a.1) hsucc T
  have hbad := hch.trans (ENNReal.ofReal_le_ofReal (chern_num i hε0 hε1 T hTle))
  set Bad : Set (Fin T → X.L) :=
    {w | (foldS (KState.empty P.n) (fun κ (a : X.L) => keepStep i ρ κ a.1) T w).1 < i} with hBad
  have hBadm : MeasurableSet Bad := MeasurableSet.of_discrete
  have hG : ENNReal.ofReal (1 - ε) ≤ (Measure.pi fun _ : Fin T => ν1) Badᶜ := by
    rw [prob_compl_eq_one_sub hBadm, ENNReal.ofReal_sub _ hε0.le, ENNReal.ofReal_one]
    exact tsub_le_tsub_left hbad 1
  set lift : (Fin T → X.L) → (Fin T → En P.n) := fun w j => (w j).1 with hlift
  have hliftm : Measurable lift :=
    measurable_pi_iff.2 (fun j => measurable_subtype_coe.comp (measurable_pi_apply j))
  refine ⟨lift '' Badᶜ, ((Set.to_countable Badᶜ).image lift).measurableSet, ?_, ?_⟩
  · rintro _ ⟨w, hw, rfl⟩
    have hk := foldS_inv (KState.empty P.n) (fun κ (a : X.L) => keepStep i ρ κ a.1) (KInv X i ρ)
      (KInv_empty X i ρ) (fun κ a h => KInv_step X i ρ κ a.1 a.2 h) T w
    have hcomp := foldS_comp (KState.empty P.n) (keepStep i ρ) (fun a : X.L => a.1) T w
    have hkept : kept i ρ T (lift w) =
        foldS (KState.empty P.n) (fun κ (a : X.L) => keepStep i ρ κ a.1) T w := by
      unfold kept; rw [hlift]; exact hcomp.symm
    rw [hkept]
    have hge : i ≤ (foldS (KState.empty P.n) (fun κ (a : X.L) => keepStep i ρ κ a.1) T w).1 := by
      simpa [hBad] using hw
    generalize foldS (KState.empty P.n) (fun κ (a : X.L) => keepStep i ρ κ a.1) T w = κ at hk hge
    obtain ⟨k, v⟩ := κ
    have hki : k = i := le_antisymm hk.1 hge
    subst hki
    exact ⟨v, rfl, hk.2.1, hk.2.2⟩
  · rw [hπ]
    exact hG.trans ((measure_mono (Set.subset_preimage_image lift Badᶜ)).trans
      (Measure.le_map_apply hliftm.aemeasurable _))

end U11M7
