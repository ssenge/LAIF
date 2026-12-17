import U12X_Slopes
import CycC

/-!
# Minimal slopes of restricted lines

The logarithmic covolume of a saturated sublattice is measured over ℤ
with the normalized trace metric. Its quotient dual is the annihilator
of the rational subspace. The different contributes the discriminant
to the ideal norm of the dual line.
-/

open Module NumberField U12L4
open scoped TensorProduct

namespace U12X
noncomputable section

variable {K E V : Type*} [Field K] [NumberField K] [Field E] [NumberField E]
  [AddCommGroup V] [Module ℚ V] [Module K V] [IsScalarTower ℚ K V]

/-- [5, Propositions 2.7 and 2.16], the cyclotomic discriminant formula.
The ambient field has degree at most twice that of its real subfield. -/
def CyclotomicBound (E : Type*) [Field E] [NumberField E] : Prop :=
  ∃ (d : ℕ) (hd : NeZero d), Nonempty (Algebra E (CyclotomicField d ℚ)) ∧
    d.totient ≤ 2 * finrank ℚ E ∧ CycC.DiscrFormula d

theorem cyclotomic_upper (h : CyclotomicBound E) : cF E ^ 2 ≤ 2 := by
  obtain ⟨d, hd, ⟨ha⟩, hn, hdisc⟩ := h
  letI : NeZero d := hd
  letI : Algebra E (CyclotomicField d ℚ) := ha
  haveI : NeZero (d : ℚ) := ⟨by exact_mod_cast NeZero.ne d⟩
  haveI : IsCyclotomicExtension {d} ℚ (CyclotomicField d ℚ) :=
    CyclotomicField.isCyclotomicExtension d ℚ
  have he : rd (CyclotomicField d ℚ) = CycC.rd d := by
    unfold rd CycC.rd
    rw [IsCyclotomicExtension.Rat.finrank d (CyclotomicField d ℚ)]
  have hr := U12L4.rd_mono (CyclotomicField d ℚ) E
  rw [he] at hr
  have ht : (0 : ℝ) < d.totient := by
    exact_mod_cast Nat.totient_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne d))
  have hnu := CycC.nu_le_one d hdisc
  unfold CycC.nu at hnu
  have hb := (Real.sqrt_le_iff.mp hnu).2
  rw [one_pow, div_le_iff₀ ht, one_mul] at hb
  have hp : (0 : ℝ) < finrank ℚ E := by exact_mod_cast (finrank_pos : 0 < finrank ℚ E)
  rw [cF, Real.sq_sqrt (cF2_pos E).le, cF2, div_le_iff₀ hp]
  exact (hr.trans hb).trans (by exact_mod_cast hn)

/-- Degree in terms of the logarithmic covolume of the underlying ℤ-lattice. -/
def resDegree (vol : Submodule ℚ V → ℝ) (T : Submodule K V) : ℝ :=
  -vol (T.restrictScalars ℚ) / (finrank ℚ K : ℝ) + (finrank K T : ℝ) * Real.log (cF K)

def quotientSlope (vol : Submodule ℚ V → ℝ) (T : Submodule K V) : ℝ :=
  (resDegree vol (⊤ : Submodule K V) - resDegree vol T) /
    ((finrank K V : ℝ) - finrank K T)

def minRes (K : Type*) [Field K] [NumberField K] [Module K V] [IsScalarTower ℚ K V]
    (vol : Submodule ℚ V → ℝ) : ℝ :=
  sInf {s | ∃ T : Submodule K V, T ≠ ⊤ ∧ s = quotientSlope vol T}

/-- The dual of the rational quotient in coordinates of the trace pairing. -/
def annihilator (e : Dual ℚ V ≃ₗ[ℚ] V) (T : Submodule ℚ V) : Submodule ℚ V :=
  T.dualAnnihilator.map e.toLinearMap

/-- [1, Lemma 10.5], covolumes in an exact sequence with quotient metric
and the reciprocal covolume of the dual lattice. -/
def DualVolumes (Z : Determinants ℚ V) (vol : Submodule ℚ V → ℝ)
    (e : Dual ℚ V ≃ₗ[ℚ] V) : Prop :=
  ∀ T : Submodule ℚ V, Z.degree (annihilator e T) = vol ⊤ - vol T

variable [FiniteDimensional ℚ V] [FiniteDimensional K V]

theorem annihilator_rank (e : Dual ℚ V ≃ₗ[ℚ] V) (T : Submodule K V) :
    (finrank ℚ (annihilator e (T.restrictScalars ℚ)) : ℝ) =
    (finrank ℚ K : ℝ) * ((finrank K V : ℝ) - finrank K T) := by
  have h := Subspace.finrank_add_finrank_dualAnnihilator_eq (T.restrictScalars ℚ)
  have ht : finrank ℚ (T.restrictScalars ℚ) = finrank ℚ K * finrank K T :=
    (rank_restrict (K := ℚ) T).symm
  rw [ht, ← Module.finrank_mul_finrank ℚ K V] at h
  rw [annihilator, LinearEquiv.finrank_map_eq, mul_sub, eq_sub_iff_add_eq, add_comm]
  exact_mod_cast h

theorem quotient_dual {Z : Determinants ℚ V} {vol : Submodule ℚ V → ℝ}
    {e : Dual ℚ V ≃ₗ[ℚ] V} (hd : DualVolumes Z vol e) (hf : Z.HasFirst)
    {T : Submodule K V} (ht : T ≠ ⊤) :
    -Z.maxSlope + Real.log (cF K) ≤ quotientSlope vol T := by
  have hp : (0 : ℝ) < finrank ℚ K := by exact_mod_cast (finrank_pos : 0 < finrank ℚ K)
  have hq : (0 : ℝ) < (finrank K V : ℝ) - finrank K T :=
    sub_pos.mpr (by exact_mod_cast Submodule.finrank_lt ht)
  have hr := annihilator_rank e T
  have hne : annihilator e (T.restrictScalars ℚ) ≠ ⊥ := by
    intro he
    rw [he, finrank_bot, Nat.cast_zero] at hr
    exact (mul_pos hp hq).ne hr
  haveI : Nontrivial V := Module.nontrivial_of_finrank_pos
    (lt_of_le_of_lt (Nat.zero_le _) (Submodule.finrank_lt ht))
  obtain ⟨W, hw⟩ := hf ⊤ top_ne_bot
  have h := hw.2.2.1 _ le_top hne
  rw [← hw.maximum, Determinants.slope, hd _, hr] at h
  have heq : quotientSlope vol T =
      -((vol ⊤ - vol (T.restrictScalars ℚ)) /
        ((finrank ℚ K : ℝ) * ((finrank K V : ℝ) - finrank K T))) + Real.log (cF K) := by
    unfold quotientSlope resDegree
    rw [finrank_top, Submodule.restrictScalars_top]
    field_simp
    <;> ring
  rw [heq]
  linarith

/-- [1, Lemma 10.5], dual ideal and metric of a line under the normalized
trace pairing. The different has absolute norm |Δ|. -/
def DualLine [Module E V] (L D : Determinants E V) : Prop :=
  D.ideal ⊤ = -L.ideal ⊤ - Real.log |(discr E : ℝ)| ∧
  D.weight ⊤ = 2 * Real.log (finrank ℚ E) - L.weight ⊤

theorem dual_degree [Module E V] {L D : Determinants E V} (h : DualLine L D) :
    D.degree ⊤ = -L.degree ⊤ + 2 * Real.log (cF E) := by
  have hp : (0 : ℝ) < finrank ℚ E := by exact_mod_cast (finrank_pos : 0 < finrank ℚ E)
  have ha := (one_pos : (0 : ℝ) < 1).trans_le (U12L4.one_le_abs_discr E)
  have hr := (one_pos : (0 : ℝ) < 1).trans_le (U12L4.one_le_rd E)
  unfold Determinants.degree
  rw [h.1, h.2, U12L4.log_cF_eq, cF2, Real.log_div hr.ne' hp.ne', rd, Real.log_rpow ha]
  ring

/-- The discriminant and degree terms together cost at most log n. -/
theorem loss_bound (hc : CyclotomicBound E) {n : ℕ}
    (hn : 2 * finrank ℚ E ≤ n) (hk : 2 * finrank ℚ K ≤ n) :
    -Real.log n ≤ -2 * Real.log (cF E) + Real.log (cF K) - Real.log (finrank ℚ E) / 2 := by
  have hp : 1 ≤ (finrank ℚ E : ℝ) := by exact_mod_cast (finrank_pos : 1 ≤ finrank ℚ E)
  have hq : 1 ≤ (finrank ℚ K : ℝ) := by exact_mod_cast (finrank_pos : 1 ≤ finrank ℚ K)
  have hvE : (finrank ℚ E : ℝ) ≤ (n : ℝ) / 2 := by
    rw [le_div_iff₀ (by norm_num), mul_comm]
    exact_mod_cast hn
  have hvK : (finrank ℚ K : ℝ) ≤ (n : ℝ) / 2 := by
    rw [le_div_iff₀ (by norm_num), mul_comm]
    exact_mod_cast hk
  exact CycB.lemma4d_arith (cF E) (cF K) _ _ _ hp hq hvE hvK
    (Real.sqrt_pos.mpr (cF2_pos E)) (Real.sqrt_pos.mpr (cF2_pos K))
    (cyclotomic_upper hc) (by rw [cF, Real.sq_sqrt (cF2_pos K).le]; exact one_le_cF2_mul K)

/-- Lemma 4(d). Every positive rank quotient satisfies the discriminant lower
bound, and the loss is at most log n. -/
theorem lemma4d [Module E V] [IsScalarTower ℚ E V] [IsGalois ℚ E]
    {L D : Determinants E V} {Z : Determinants ℚ V}
    {B : Determinants E (E ⊗[ℚ] V)} {H : TraceMetric ℚ E V}
    {vol : Submodule ℚ V → ℝ} {e : Dual ℚ V ≃ₗ[ℚ] V}
    (hr : finrank E V = 1) (hl : DualLine L D) (hv : DualVolumes Z vol e)
    (he : Extended Z B) (hf : Z.HasFirst) (hb : B.HasFirst)
    (hm : MultiplicationSlope B D H) (hc : CyclotomicBound E)
    {n : ℕ} (hn : 2 * finrank ℚ E ≤ n) (hk : 2 * finrank ℚ K ≤ n) :
    L.degree ⊤ - 2 * Real.log (cF E) + Real.log (cF K) - Real.log (finrank ℚ E) / 2 ≤
      minRes K vol ∧ L.degree ⊤ - Real.log n ≤ minRes K vol := by
  haveI : Nontrivial V := Module.nontrivial_of_finrank_eq_succ hr
  have hmax := lemma4c he hf hb hm
  rw [Determinants.line_max hr, dual_degree hl] at hmax
  have hmin : -Z.maxSlope + Real.log (cF K) ≤ minRes K vol := by
    apply le_csInf
    · exact ⟨_, ⊥, bot_ne_top, rfl⟩
    · rintro _ ⟨T, ht, rfl⟩
      exact quotient_dual hv hf ht
  have ha := loss_bound hc hn hk
  exact CycB.lemma4d _ _ _ _ _ (-Z.maxSlope) Z.maxSlope _ rfl hmax hmin ha

end
end U12X

namespace U12X.Example
noncomputable section

open Determinants

/-- The determinant data of a rational line of squared length exp(w). -/
def line (V : Type*) [AddCommGroup V] [Module ℚ V] (w : ℝ) : Determinants ℚ V :=
  ⟨fun _ => 0, fun X => (finrank ℚ X : ℝ) * w⟩

abbrev unitLine := line ℚ 0
abbrev unitTensor := line (ℚ ⊗[ℚ] ℚ) 0

theorem first_line {V : Type*} [AddCommGroup V] [Module ℚ V]
    (h : finrank ℚ V = 1) (D : Determinants ℚ V) : D.HasFirst := by
  haveI : IsSimpleOrder (Submodule ℚ V) := is_simple_module_of_finrank_eq_one h
  intro X hx
  refine ⟨X, le_rfl, hx, ?_, fun _ hu _ _ => hu⟩
  intro Y _ hy
  exact le_of_eq (congrArg D.slope (((IsSimpleOrder.eq_bot_or_eq_top Y).resolve_left hy).trans
    ((IsSimpleOrder.eq_bot_or_eq_top X).resolve_left hx).symm))

theorem tensor_rank : finrank ℚ (ℚ ⊗[ℚ] ℚ) = 1 := by
  rw [Module.finrank_baseChange, CommSemiring.finrank_self]

theorem unit_extension : Extended unitLine unitTensor := by
  simp [Extended, unitTensor, unitLine, line]

theorem unit_semistable : unitLine.Semistable ⊤ := by
  intro Y _ _
  simp [Determinants.slope, Determinants.degree, unitLine, line]

/-- Over ℚ a change of metric alone can change the slope. -/
theorem lemma4b_nonvacuous :
    Extended unitLine unitTensor ∧ unitTensor.HasFirst ∧ unitLine.Semistable ⊤ ∧
    unitTensor.Semistable ((⊤ : Submodule ℚ ℚ).baseChange ℚ) ∧
    unitTensor.slope ((⊤ : Submodule ℚ ℚ).baseChange ℚ) = unitLine.slope ⊤ ∧
    (line (ℚ ⊗[ℚ] ℚ) 2).HasFirst ∧
    (line (ℚ ⊗[ℚ] ℚ) 2).slope ((⊤ : Submodule ℚ ℚ).baseChange ℚ) ≠ unitLine.slope ⊤ := by
  have hf := first_line tensor_rank unitTensor
  obtain ⟨hs, he⟩ := lemma4b unit_extension hf ⊤ unit_semistable
  refine ⟨unit_extension, hf, unit_semistable, hs, he, first_line tensor_rank _, ?_⟩
  norm_num [Determinants.slope, Determinants.degree, line, unitLine, tensor_rank]

def metric : TraceMetric ℚ ℚ ℚ where
  sq _ x := (x : ℝ) ^ 2
  summand _ x _ := (evaluate ℚ ℚ ℚ x : ℝ) ^ 2
  nonneg _ _ _ := sq_nonneg _
  component _ _ := ⟨⟨0, finrank_pos⟩, rfl⟩

theorem unit_map : MultiplicationSlope unitTensor unitLine metric := by
  rintro W _ ⟨x, hx, hx0⟩ t _ ht
  have h := ht ⟨0, finrank_pos⟩ x hx
  have hx' : (evaluate ℚ ℚ ℚ x : ℝ) ≠ 0 := by exact_mod_cast hx0
  have hp := sq_pos_of_ne_zero hx'
  have he : (evaluate ℚ ℚ ℚ x : ℝ) ^ 2 ≤ t * (evaluate ℚ ℚ ℚ x : ℝ) ^ 2 := by
    simpa [TraceMetric.average, metric, Finset.sum_const] using h
  have h1 : 1 ≤ t := (mul_le_mul_iff_left₀ hp).mp (by rwa [one_mul])
  rw [line_max (CommSemiring.finrank_self ℚ)]
  simp only [Determinants.slope, Determinants.degree, unitTensor, unitLine, line,
    mul_zero, zero_div, sub_zero]
  linarith [Real.log_nonneg h1]

/-- The uniform norm bound is necessary when the target metric varies. -/
theorem lemma4c_nonvacuous :
    Extended unitLine unitTensor ∧ unitLine.HasFirst ∧ unitTensor.HasFirst ∧
    MultiplicationSlope unitTensor unitLine metric ∧
    unitLine.maxSlope ≤ unitLine.maxSlope + Real.log (finrank ℚ ℚ) / 2 ∧
    ¬ unitLine.maxSlope ≤ (line ℚ 2).maxSlope + Real.log (finrank ℚ ℚ) / 2 := by
  have hf := first_line (CommSemiring.finrank_self ℚ) unitLine
  have hb := first_line tensor_rank unitTensor
  refine ⟨unit_extension, hf, hb, unit_map, lemma4c unit_extension hf hb unit_map, ?_⟩
  rw [line_max (CommSemiring.finrank_self ℚ), line_max (CommSemiring.finrank_self ℚ)]
  norm_num [Determinants.degree, unitLine, line]

def pairing : Dual ℚ ℚ ≃ₗ[ℚ] ℚ := (Module.finBasis ℚ ℚ).toDualEquiv.symm

def vol : Submodule ℚ ℚ → ℝ := fun _ => 0

theorem rational_bound : CyclotomicBound ℚ := by
  refine ⟨3, inferInstance, ⟨inferInstance⟩, ?_, CycC.discrFormula_three⟩
  rw [CommSemiring.finrank_self]
  decide

theorem unit_min : minRes ℚ vol = 0 := by
  have h (T : Submodule ℚ ℚ) : quotientSlope vol T = 0 := by
    simp [quotientSlope, resDegree, vol, cF, cF2, rd, NumberField.discr_rat]
  unfold minRes
  apply le_antisymm
  · apply csInf_le
    · refine ⟨0, ?_⟩
      rintro _ ⟨T, _, rfl⟩
      exact (h T).ge
    · exact ⟨⊥, bot_ne_top, (h ⊥).symm⟩
  · refine le_csInf ⟨_, ⊥, bot_ne_top, rfl⟩ ?_
    rintro _ ⟨T, _, rfl⟩
    exact (h T).ge

/-- The unit line with n = 2 realizes the two bounds.
Changing only the original weight violates the first one. -/
theorem lemma4d_nonvacuous :
    DualLine unitLine unitLine ∧ DualVolumes unitLine vol pairing ∧
    Extended unitLine unitTensor ∧ unitLine.HasFirst ∧ unitTensor.HasFirst ∧
    MultiplicationSlope unitTensor unitLine metric ∧ CyclotomicBound ℚ ∧
    unitLine.degree ⊤ - 2 * Real.log (cF ℚ) + Real.log (cF ℚ) - Real.log (finrank ℚ ℚ) / 2 ≤
      minRes ℚ vol ∧ unitLine.degree ⊤ - Real.log 2 ≤ minRes ℚ vol ∧
    ¬ (line ℚ (-2)).degree ⊤ - 2 * Real.log (cF ℚ) + Real.log (cF ℚ) -
      Real.log (finrank ℚ ℚ) / 2 ≤ minRes ℚ vol := by
  have hl : DualLine unitLine unitLine := by
    simp [DualLine, unitLine, line, NumberField.discr_rat]
  have hv : DualVolumes unitLine vol pairing := by
    intro T
    simp [Determinants.degree, unitLine, line, vol]
  have hf := first_line (CommSemiring.finrank_self ℚ) unitLine
  have hb := first_line tensor_rank unitTensor
  have hn : 2 * finrank ℚ ℚ ≤ 2 := by simp
  obtain ⟨h1, h2⟩ := lemma4d (K := ℚ) (CommSemiring.finrank_self ℚ) hl hv
    unit_extension hf hb unit_map rational_bound hn hn
  refine ⟨hl, hv, unit_extension, hf, hb, unit_map, rational_bound, h1, ?_, ?_⟩
  · simpa using h2
  · norm_num [Determinants.degree, line, unit_min, cF, cF2, rd, NumberField.discr_rat]

end
end U12X.Example
