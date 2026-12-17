import U12X_Generic
import U12L4_Const
import U12L5_Lemma5
import CycB

/-!
# Slopes of saturated sublattices

A subspace X of the generic fiber represents its intersection with the
integral lattice. The determinant line of this intersection has fractional
ideal a and squared metric weights w. Its degree is
−log Nm(a) / [K : ℚ] − mean(log w) / 2.
-/

open Module
open scoped TensorProduct

namespace U12X
noncomputable section

/-- Logarithmic data of the metrized determinant lines of the saturated sublattices. -/
structure Determinants (K V : Type*) [Field K] [AddCommGroup V] [Module K V] where
  ideal : Submodule K V → ℝ
  weight : Submodule K V → ℝ

variable {K E V : Type*} [Field K] [NumberField K] [Field E] [NumberField E]
  [AddCommGroup V] [Module K V]

namespace Determinants

def degree (D : Determinants K V) (X : Submodule K V) : ℝ :=
  -(1 / (finrank ℚ K : ℝ)) * D.ideal X - D.weight X / 2

def slope (D : Determinants K V) (X : Submodule K V) : ℝ :=
  D.degree X / (finrank K X : ℝ)

def maxSlope (D : Determinants K V) : ℝ :=
  sSup {s | ∃ X : Submodule K V, X ≠ ⊥ ∧ s = D.slope X}

def Semistable (D : Determinants K V) (X : Submodule K V) : Prop :=
  ∀ Y : Submodule K V, Y ≤ X → Y ≠ ⊥ → D.slope Y ≤ D.slope X

/-- The greatest subspace attaining the maximum slope inside X. -/
def First (D : Determinants K V) (X W : Submodule K V) : Prop :=
  W ≤ X ∧ W ≠ ⊥ ∧
  (∀ U, U ≤ X → U ≠ ⊥ → D.slope U ≤ D.slope W) ∧
  (∀ U, U ≤ X → U ≠ ⊥ → D.slope U = D.slope W → U ≤ W)

/-- [1, Theorem 10.1], existence of the first term of the canonical filtration. -/
def HasFirst (D : Determinants K V) : Prop :=
  ∀ X : Submodule K V, X ≠ ⊥ → ∃ W, D.First X W

theorem First.semistable {D : Determinants K V} {X W : Submodule K V}
    (h : D.First X W) : D.Semistable W :=
  fun U hu => h.2.2.1 U (hu.trans h.1)

theorem First.maximum {D : Determinants K V} {W : Submodule K V}
    (h : D.First ⊤ W) : D.maxSlope = D.slope W := by
  have hm : D.slope W ∈ {s | ∃ X : Submodule K V, X ≠ ⊥ ∧ s = D.slope X} :=
    ⟨W, h.2.1, rfl⟩
  have hb : ∀ s ∈ {s | ∃ X : Submodule K V, X ≠ ⊥ ∧ s = D.slope X}, s ≤ D.slope W := by
    rintro _ ⟨X, hx, rfl⟩
    exact h.2.2.1 X le_top hx
  exact le_antisymm (csSup_le ⟨_, hm⟩ hb) (le_csSup ⟨_, hb⟩ hm)

theorem line_max {D : Determinants K V} (hr : finrank K V = 1) :
    D.maxSlope = D.degree ⊤ := by
  haveI : IsSimpleOrder (Submodule K V) := is_simple_module_of_finrank_eq_one hr
  have h : D.First ⊤ ⊤ := by
    refine ⟨le_rfl, top_ne_bot, ?_, fun _ _ _ _ => le_top⟩
    intro U _ hu
    exact le_of_eq (congrArg D.slope ((IsSimpleOrder.eq_bot_or_eq_top U).resolve_left hu))
  rw [h.maximum, slope, finrank_top, hr, Nat.cast_one, div_one]

end Determinants

open Determinants

variable [Algebra K E]

/-- [1, Lemma 10.5], determinant lines under scalar extension.
The ideal norm is raised to the relative degree and the weights are repeated.
Conjugation permutes the factors of the norm and the places. -/
def Extended (D : Determinants K V) (B : Determinants E (E ⊗[K] V)) : Prop :=
  (∀ X : Submodule K V, B.ideal (X.baseChange E) = (finrank K E : ℝ) * D.ideal X ∧
    B.weight (X.baseChange E) = D.weight X) ∧
  (∀ (g : E ≃ₐ[K] E) (W : Submodule E (E ⊗[K] V)),
    B.ideal (conjugateSpace g W) = B.ideal W ∧
    B.weight (conjugateSpace g W) = B.weight W)

variable {D : Determinants K V} {B : Determinants E (E ⊗[K] V)}

theorem Extended.slope_eq (h : Extended D B) (X : Submodule K V) :
    B.slope (X.baseChange E) = D.slope X := by
  obtain ⟨hi, hw⟩ := h.1 X
  have hn : finrank ℚ E = finrank K E * finrank ℚ K :=
    (U12L4.finrank_mul E K).trans (Nat.mul_comm _ _)
  unfold Determinants.slope Determinants.degree
  rw [rank_change, hi, hw, hn,
    CycB.slope_tensor (finrank K E) (finrank ℚ K) finrank_pos finrank_pos]

variable [FiniteDimensional K V] [IsGalois K E]

/-- Lemma 4(b). Scalar extension preserves the slope and semistability. -/
theorem lemma4b (h : Extended D B) (hf : B.HasFirst)
    (X : Submodule K V) (hs : D.Semistable X) :
    B.Semistable (X.baseChange E) ∧ B.slope (X.baseChange E) = D.slope X := by
  refine ⟨?_, h.slope_eq X⟩
  intro Y hy hy0
  have hx : X.baseChange E ≠ ⊥ := fun he => hy0 (le_antisymm (hy.trans he.le) bot_le)
  obtain ⟨W, hw⟩ := hf _ hx
  have stable : ∀ g : E ≃ₐ[K] E, conjugateSpace g W ≤ W := by
    intro g
    obtain ⟨hi, ht⟩ := h.2 g W
    have hr := conjugate_rank g W
    apply hw.2.2.2 _ (conjugate_le g hw.1)
    · obtain ⟨x, hxW, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hw.2.1
      let f := TensorProduct.congr g.toLinearEquiv (LinearEquiv.refl K V)
      have hfx : f x ∈ conjugateSpace g W := ⟨x, hxW, rfl⟩
      intro he
      rw [he, Submodule.mem_bot] at hfx
      exact hx0 (f.injective (hfx.trans (map_zero f).symm))
    · unfold Determinants.slope Determinants.degree
      rw [hr, hi, ht]
  obtain ⟨U, hu⟩ := descend W stable
  have huX : U ≤ X := by
    apply (Submodule.baseChange_le_iff (A := E)).mp
    rw [hu]
    exact hw.1
  have hu0 : U ≠ ⊥ := by
    intro he
    apply hw.2.1
    rw [← hu, he, Submodule.baseChange_bot]
  have he : D.slope U = B.slope W := by rw [← hu, h.slope_eq]
  exact (hw.2.2.1 Y hy hy0).trans
    (CycB.lemma4b _ _ _ _ he (h.slope_eq X) (hs U huX hu0))

end
end U12X

namespace U12X
noncomputable section

open Determinants

variable {K E V : Type*} [Field K] [NumberField K] [Field E] [NumberField E]
  [Algebra K E] [AddCommGroup V] [Module K V] [Module E V] [IsScalarTower K E V]

/-- Multiplication E ⊗ V → V on the generic fiber. -/
def evaluate (K E V : Type*) [Field K] [Field E] [Algebra K E]
    [AddCommGroup V] [Module K V] [Module E V] [IsScalarTower K E V] :
    E ⊗[K] V →ₗ[E] V :=
  (LinearMap.id : V →ₗ[K] V).liftBaseChange E

theorem evaluate_nonzero {X : Submodule K V} (hx : X ≠ ⊥) (E : Type*)
    [Field E] [Algebra K E] [Module E V] [IsScalarTower K E V] :
    ∃ x ∈ X.baseChange E, evaluate K E V x ≠ 0 := by
  have hcomp : (evaluate K E V).comp (X.subtype.baseChange E) =
      U12L5.baseChange (O := E) X := by
    unfold evaluate U12L5.baseChange
    rw [← LinearMap.liftBaseChange_comp, LinearMap.id_comp]
  by_contra! h
  apply U12L5.baseChange_ne_zero (O := E) X hx
  rw [← hcomp]
  exact LinearMap.ext fun x => h _ ⟨x, rfl⟩

/-- At each upper place, the restricted form is the average over the places
above the corresponding lower place. The selected summand is the squared
norm of the image under multiplication. -/
structure TraceMetric (K E V : Type*) [Field K] [NumberField K] [Field E] [NumberField E]
    [Algebra K E] [AddCommGroup V] [Module K V] [Module E V] [IsScalarTower K E V] where
  sq : Fin (finrank ℚ E) → V → ℝ
  summand : Fin (finrank ℚ E) → E ⊗[K] V → Fin (finrank K E) → ℝ
  nonneg : ∀ i x j, 0 ≤ summand i x j
  component : ∀ i x, ∃ j, sq i (evaluate K E V x) = summand i x j

def TraceMetric.average (H : TraceMetric K E V) (i : Fin (finrank ℚ E))
    (x : E ⊗[K] V) : ℝ :=
  (1 / (finrank K E : ℝ)) * ∑ j, H.summand i x j

theorem TraceMetric.bound (H : TraceMetric K E V) (i : Fin (finrank ℚ E))
    (x : E ⊗[K] V) :
    H.sq i (evaluate K E V x) ≤ (finrank K E : ℝ) * H.average i x := by
  obtain ⟨j, hj⟩ := H.component i x
  rw [hj]
  exact CycB.lemma4c_norm_bound (r := finrank K E) finrank_pos (H.summand i x)
    (H.nonneg i x) j

/-- [1, Lemma 10.6] for multiplication, with a uniform upper bound t on
the squares of the local operator norms. -/
def MultiplicationSlope (B : Determinants E (E ⊗[K] V)) (M : Determinants E V)
    (H : TraceMetric K E V) : Prop :=
  ∀ W : Submodule E (E ⊗[K] V), B.Semistable W →
    (∃ x ∈ W, evaluate K E V x ≠ 0) →
    ∀ t : ℝ, 0 < t →
    (∀ i, ∀ x ∈ W, H.sq i (evaluate K E V x) ≤ t * H.average i x) →
    B.slope W - Real.log t / 2 ≤ M.maxSlope

/-- Lemma 4(c). The maximal slope increases by at most half the
logarithm of the relative degree. -/
theorem lemma4c [FiniteDimensional K V] [Nontrivial V] [IsGalois K E]
    {R : Determinants K V} {B : Determinants E (E ⊗[K] V)} {M : Determinants E V}
    {H : TraceMetric K E V} (he : Extended R B) (hf : R.HasFirst) (hb : B.HasFirst)
    (hm : MultiplicationSlope B M H) :
    R.maxSlope ≤ M.maxSlope + Real.log (finrank K E) / 2 := by
  obtain ⟨X, hx⟩ := hf ⊤ top_ne_bot
  obtain ⟨hs, heq⟩ := lemma4b he hb X hx.semistable
  have hp : (0 : ℝ) < finrank K E := by exact_mod_cast (finrank_pos : 0 < finrank K E)
  have h := hm _ hs (evaluate_nonzero hx.2.1 E) _ hp (fun i x _ => H.bound i x)
  rw [heq, ← hx.maximum] at h
  exact sub_le_iff_le_add.mp h

end
end U12X
