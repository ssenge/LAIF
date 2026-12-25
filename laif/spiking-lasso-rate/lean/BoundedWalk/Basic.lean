import Mathlib

/-!
# Bounded walks with finitely many steps

Let `V` be a finite set of vectors and `K ≥ 0`. A walk that adds a vector `v ∈ V` to the current
point `w` only if `⟪v, w⟫ ≤ K` stays within a distance of the origin that depends only on its
start, `V` and `K`. For `K = 0` this is the perceptron cycling theorem.
-/

namespace BoundedWalk

open Submodule

set_option linter.unusedSectionVars false

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- The first `N` steps of `w` add vectors of `V` whose inner product with the current point is
at most `K`. -/
def Walk (V : Finset E) (K : ℝ) (w : ℕ → E) (N : ℕ) : Prop :=
  ∀ t < N, ∃ v ∈ V, w (t + 1) = w t + v ∧ inner ℝ v (w t) ≤ K

/-- `M` bounds the growth of the norm for all walks inside the span of `V`. -/
def Bound (V : Finset E) (K M : ℝ) : Prop :=
  ∀ (w : ℕ → E) (N : ℕ), Walk V K w N → w 0 ∈ span ℝ (V : Set E) → ‖w N‖ ≤ ‖w 0‖ + M

lemma inner_proj {U : Finset E} {v : E} (hv : v ∈ U) (x : E) :
    inner ℝ v ((span ℝ (U : Set E)).starProjection x) = inner ℝ v x := by
  have h := (span ℝ (U : Set E)).sub_starProjection_mem_orthogonal x
  have h2 := (Submodule.mem_orthogonal _ _).1 h v (subset_span (by exact_mod_cast hv))
  rw [inner_sub_right] at h2
  linarith

/-- The projection of a walk with steps in `U` is a walk with steps in `U`. -/
lemma Walk.proj {U : Finset E} {K : ℝ} {w : ℕ → E} {N : ℕ} (h : Walk U K w N) :
    Walk U K (fun t => (span ℝ (U : Set E)).starProjection (w t)) N := by
  intro t ht
  obtain ⟨v, hv, h1, h2⟩ := h t ht
  refine ⟨v, hv, ?_, by rw [inner_proj hv]; exact h2⟩
  have hv' : (span ℝ (U : Set E)).starProjection v = v :=
    Submodule.starProjection_eq_self_iff.2 (subset_span (by exact_mod_cast hv))
  simp only [h1, map_add, hv']

/-- The part orthogonal to the steps does not change. -/
lemma Walk.sub_proj {U : Finset E} {K : ℝ} {w : ℕ → E} {N : ℕ} (h : Walk U K w N) :
    ∀ t ≤ N, w t - (span ℝ (U : Set E)).starProjection (w t)
      = w 0 - (span ℝ (U : Set E)).starProjection (w 0) := by
  intro t
  induction t with
  | zero => intro _; rfl
  | succ t ih =>
    intro ht
    obtain ⟨v, hv, h1, -⟩ := h t (by omega)
    have hv' : (span ℝ (U : Set E)).starProjection v = v :=
      Submodule.starProjection_eq_self_iff.2 (subset_span (by exact_mod_cast hv))
    rw [← ih (by omega), h1, map_add, hv']
    abel

/-- Vectors in the span of a finite set are controlled by their inner products with the set. -/
lemma exists_gamma (U : Finset E) : ∃ γ : ℝ, 1 ≤ γ ∧ ∀ (x : E) (c : ℝ), 0 ≤ c →
    (∀ u ∈ U, |inner ℝ u x| ≤ c) → ‖(span ℝ (U : Set E)).starProjection x‖ ≤ γ * c := by
  classical
  let S := span ℝ (U : Set E)
  let T : S →ₗ[ℝ] (U → ℝ) :=
    LinearMap.pi fun u => ((innerSL ℝ (u : E)).toLinearMap).comp S.subtype
  have hT : LinearMap.ker T = ⊥ := by
    rw [LinearMap.ker_eq_bot']
    intro m hm
    have h0 : ∀ u ∈ U, inner ℝ u (m : E) = 0 := fun u hu => by
      simpa [T] using congrFun hm ⟨u, hu⟩
    have h1 : (m : E) ∈ Sᗮ := by
      rw [Submodule.mem_orthogonal]
      intro y hy
      induction hy using Submodule.span_induction with
      | mem y hy => exact h0 y (by exact_mod_cast hy)
      | zero => simp
      | add y z _ _ hy hz => rw [inner_add_left, hy, hz, add_zero]
      | smul a y _ hy => rw [inner_smul_left, hy, mul_zero]
    have h2 : inner ℝ (m : E) (m : E) = 0 := (Submodule.mem_orthogonal _ _).1 h1 _ m.2
    exact Subtype.ext (inner_self_eq_zero.1 h2)
  obtain ⟨κ, -, hκ⟩ := T.exists_antilipschitzWith hT
  refine ⟨max 1 κ, le_max_left _ _, fun x c hc h => ?_⟩
  let p : S := ⟨S.starProjection x, S.starProjection_apply_mem x⟩
  have h1 : ‖p‖ ≤ κ * ‖T p‖ := by
    have := hκ.le_mul_dist p 0
    simpa [dist_zero_right] using this
  have h2 : ‖T p‖ ≤ c := by
    refine (pi_norm_le_iff_of_nonneg hc).2 fun u => ?_
    have : T p u = inner ℝ (u : E) x := by
      change inner ℝ (u : E) (S.starProjection x) = _
      exact inner_proj u.2 x
    rw [this, Real.norm_eq_abs]
    exact h u u.2
  calc ‖S.starProjection x‖ = ‖p‖ := rfl
    _ ≤ κ * ‖T p‖ := h1
    _ ≤ max 1 κ * c := mul_le_mul (le_max_right _ _) h2 (norm_nonneg _) (by positivity)

/-- Among `card V + 1` disjoint scales one contains no number `f v`. -/
lemma exists_gap (V : Finset E) (f : E → ℝ) {δ : ℝ} (h0 : 0 < δ) (h1 : δ < 1) :
    ∃ j ≤ V.card, ∀ v ∈ V, f v ≤ δ ^ (j + 2) ∨ δ ^ (j + 1) < f v := by
  by_contra hcon
  push Not at hcon
  have hc : ∀ j : Fin (V.card + 1), ∃ v ∈ V, δ ^ (j.1 + 2) < f v ∧ f v ≤ δ ^ (j.1 + 1) :=
    fun j => hcon j.1 (by omega)
  choose g hg h2 h3 using hc
  have key : ∀ i j : Fin (V.card + 1), i.1 < j.1 → g i ≠ g j := by
    intro i j hij he
    have h4 : δ ^ (j.1 + 1) ≤ δ ^ (i.1 + 2) := pow_le_pow_of_le_one h0.le h1.le (by omega)
    have h5 := h2 i
    have h6 := h3 j
    rw [he] at h5
    linarith
  have hinj : Function.Injective g := by
    intro i j he
    rcases lt_trichotomy i.1 j.1 with h | h | h
    · exact absurd he (key i j h)
    · exact Fin.ext h
    · exact absurd he.symm (key j i h)
  have := Finset.card_le_card_of_injOn (s := Finset.univ) (t := V) g (fun j _ => hg j)
    hinj.injOn
  simp at this

/-- A walk with steps in `U` that starts at `x`, nearly orthogonal to `U`. -/
lemma near {U : Finset E} {K M γ c : ℝ} (hM : 0 ≤ M) (hB : Bound U K M)
    {w : ℕ → E} {N : ℕ} (h : Walk U K w N)
    (hγ : ‖(span ℝ (U : Set E)).starProjection (w 0)‖ ≤ γ * c) :
    ‖w N‖ ≤ ‖w 0‖ + M ∧ ‖w N‖ ^ 2 ≤ ‖w 0‖ ^ 2 + 2 * (γ * c) * M + M ^ 2 ∧
      ‖w N - w 0‖ ≤ 2 * (γ * c) + M := by
  set S := span ℝ (U : Set E) with hS
  have h1 : ‖S.starProjection (w N)‖ ≤ ‖S.starProjection (w 0)‖ + M :=
    hB _ N h.proj (S.starProjection_apply_mem _)
  have h2 := h.sub_proj N le_rfl
  have e1 := S.norm_sq_eq_add_norm_sq_starProjection (w N)
  have e2 := S.norm_sq_eq_add_norm_sq_starProjection (w 0)
  have o : ∀ x : E, Sᗮ.starProjection x = x - S.starProjection x := fun x => by
    rw [Submodule.starProjection_orthogonal]; simp
  rw [o, h2] at e1
  rw [o] at e2
  have h3 : ‖S.starProjection (w 0)‖ ≤ ‖w 0‖ := S.norm_starProjection_apply_le _
  have p1 := norm_nonneg (S.starProjection (w N))
  have p0 := norm_nonneg (S.starProjection (w 0))
  have h4 : ‖w N‖ ^ 2 ≤ ‖w 0‖ ^ 2 + 2 * ‖S.starProjection (w 0)‖ * M + M ^ 2 := by nlinarith
  refine ⟨?_, by nlinarith, ?_⟩
  · refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
    nlinarith
  · have : w N - w 0 = S.starProjection (w N) - S.starProjection (w 0) := by
      calc w N - w 0 = (w N - S.starProjection (w N)) + S.starProjection (w N) - w 0 := by abel
        _ = (w 0 - S.starProjection (w 0)) + S.starProjection (w N) - w 0 := by rw [h2]
        _ = _ := by abel
    rw [this]
    calc _ ≤ ‖S.starProjection (w N)‖ + ‖S.starProjection (w 0)‖ := norm_sub_le _ _
      _ ≤ _ := by linarith

end BoundedWalk
