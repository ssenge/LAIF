import Mathlib
import U11V2_Main
import U11M10_Slots

/-!
# Orthogonal slot decomposition for a cyclotomic rotation

An orthogonal map `R` annihilated by `Φ_c` splits the space into the pairwise orthogonal slot
components `ker (R² - 2 cos θ_a R + 1)`, `a ∈ S`, and every symmetric map commuting with `R`
preserves them.
-/

open scoped InnerProductSpace
open Polynomial

namespace U11M10

open U11V2

section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- The quadratic `X² - 2 x X + 1`. -/
noncomputable def quad (x : ℝ) : ℝ[X] := X ^ 2 - C (2 * x) * X + 1

lemma aeval_quad (R : E →ₗ[ℝ] E) (x : ℝ) : aeval R (quad x) = slotOp R x := by
  simp [quad, slotOp, sq, Algebra.smul_def]

lemma quad_coprime {x y : ℝ} (h : x ≠ y) : IsCoprime (quad x) (quad y) := by
  have hd : (2 * (y - x) : ℝ) ≠ 0 := by
    have : y - x ≠ 0 := sub_ne_zero.2 (Ne.symm h)
    positivity
  refine ⟨1 - C (2 * (y - x))⁻¹ * (X - C (2 * x)), C (2 * (y - x))⁻¹ * (X - C (2 * x)), ?_⟩
  have h1 : C (2 * (y - x))⁻¹ * C (2 * (y - x)) = (1 : ℝ[X]) := by
    rw [← C_mul, inv_mul_cancel₀ hd, C_1]
  have h2 : quad x - quad y = C (2 * (y - x)) * X := by
    unfold quad
    simp only [C_mul, C_sub]
    ring
  unfold quad at h2 ⊢
  linear_combination (-(C (2 * (y - x))⁻¹ * (X - C (2 * x)))) * h2 + (-(X - C (2 * x)) * X) * h1

lemma slot_orth {R : E →ₗ[ℝ] E} (hR : ∀ a b, ⟪R a, R b⟫_ℝ = ⟪a, b⟫_ℝ) {x y : ℝ} (hxy : x ≠ y)
    {u v : E} (hu : u ∈ slotSpace R x) (hv : v ∈ slotSpace R y) : ⟪u, v⟫_ℝ = 0 := by
  have h1 := inner_R_slot hR hv u
  have h2 := inner_R_slot hR hu v
  rw [inner_sub_right, real_inner_smul_right] at h1 h2
  rw [real_inner_comm u v] at h2
  have h3 := real_inner_comm v (R u)
  have h4 := real_inner_comm u (R v)
  have h5 := real_inner_comm u v
  have : (x - y) * ⟪u, v⟫_ℝ = 0 := by nlinarith
  rcases mul_eq_zero.1 this with h | h
  · exact absurd (sub_eq_zero.1 h) hxy
  · exact h

lemma cos_ne_of_ne {c : ℕ} (hc : 3 ≤ c) {a b : ℕ} (ha : a ∈ S c) (hb : b ∈ S c) (hab : a ≠ b) :
    Real.cos (theta c a) ≠ Real.cos (theta c b) := by
  rw [Ne, cos_theta_eq_iff (by omega)]
  rw [mem_S] at ha hb
  have ha0 : a ≠ 0 := by
    rintro rfl
    have := (Nat.coprime_zero_left c).1 ha.2
    omega
  rintro (h | h)
  · apply hab
    have := Nat.ModEq.eq_of_lt_of_lt h (by omega) (by omega)
    exact this
  · have := (Nat.modEq_zero_iff_dvd.1 h)
    have := Nat.le_of_dvd (by omega) this
    omega

/-- The slot components of an orthogonal map are pairwise orthogonal. -/
theorem slot_orthogonalFamily {c : ℕ} (hc : 3 ≤ c) {R : E →ₗ[ℝ] E}
    (hR : ∀ a b, ⟪R a, R b⟫_ℝ = ⟪a, b⟫_ℝ) :
    OrthogonalFamily ℝ (fun a : S c => slotSpace R (Real.cos (theta c a)))
      fun a => (slotSpace R (Real.cos (theta c a))).subtypeₗᵢ := by
  intro a b hab v w
  have hne : Real.cos (theta c a) ≠ Real.cos (theta c b) :=
    cos_ne_of_ne hc a.2 b.2 (fun h => hab (Subtype.ext h))
  exact slot_orth hR hne v.2 w.2

lemma ker_prod_eq {c : ℕ} (hc : 3 ≤ c) (R : E →ₗ[ℝ] E) (s : Finset ℕ) (hs : s ⊆ S c) :
    LinearMap.ker (aeval R (∏ a ∈ s, quad (Real.cos (theta c a)))) =
      ⨆ a ∈ s, slotSpace R (Real.cos (theta c a)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [Module.End.one_eq_id]
  | insert a s has ih =>
    have hs' : s ⊆ S c := (Finset.subset_insert _ _).trans hs
    have haS : a ∈ S c := hs (Finset.mem_insert_self _ _)
    rw [Finset.prod_insert has, Finset.iSup_insert, ← ih hs']
    have hcop : IsCoprime (quad (Real.cos (theta c a)))
        (∏ b ∈ s, quad (Real.cos (theta c b))) := by
      apply IsCoprime.prod_right
      intro b hb
      exact quad_coprime (cos_ne_of_ne hc haS (hs' hb) (fun h => has (h ▸ hb)))
    rw [← sup_ker_aeval_eq_ker_aeval_mul_of_coprime R hcop, aeval_quad]
    rfl

/-- The slot components of an orthogonal map killed by `Φ_c` form an internal orthogonal direct sum. -/
theorem slot_isInternal {c : ℕ} (hc : 3 ≤ c) {R : E →ₗ[ℝ] E}
    (hR : ∀ a b, ⟪R a, R b⟫_ℝ = ⟪a, b⟫_ℝ) (hΦ : aeval R (Polynomial.cyclotomic c ℝ) = 0) :
    DirectSum.IsInternal (fun a : S c => slotSpace R (Real.cos (theta c a))) := by
  classical
  have hO := slot_orthogonalFamily hc hR
  rw [DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top]
  refine ⟨hO.independent, ?_⟩
  have h := ker_prod_eq hc R (S c) subset_rfl
  have hq : (∏ a ∈ S c, quad (Real.cos (theta c a))) = Polynomial.cyclotomic c ℝ :=
    (cyclotomic_real_factor hc).symm
  rw [hq, hΦ] at h
  simp only [map_zero, LinearMap.ker_zero] at h
  rw [iSup_subtype'] at h
  exact h.symm

/-- On a slot component of real dimension two the compression of a symmetric map commuting with
`R` is a scalar. -/
theorem dim_two_scalar {R Γ Q : E →ₗ[ℝ] E} {c s : ℝ} (hs : s ≠ 0) (hcs : c * c + s * s = 1)
    (hR : ∀ a b, ⟪R a, R b⟫_ℝ = ⟪a, b⟫_ℝ) (hΓ : Γ.IsSymmetric) (hc : Commute Γ R)
    (hdim : Module.finrank ℝ (slotSpace R c) = 2) (hQ : IsOrthProj Q (slotSpace R c)) :
    Q * Γ * Q = ((1 : ℝ) / 2 * LinearMap.trace ℝ E (Q * Γ)) • Q := by
  have hpos : 0 < Module.finrank ℝ (slotSpace R c) := by omega
  obtain ⟨⟨e0, he0⟩, hne⟩ := Module.finrank_pos_iff_exists_ne_zero.1 hpos
  have hne' : e0 ≠ 0 := fun h => hne (Subtype.ext h)
  have hQe : Q e0 = e0 := hQ.2.1 e0 he0
  have hW := W_eq hs hcs hR hQ e0
  rw [hQe] at hW
  have hJ : cplx R c s e0 ∈ slotSpace R c := cplx_mem hs he0
  have hn : ⟪e0, e0⟫_ℝ ≠ 0 := inner_self_ne_zero.2 hne'
  have o1 : ⟪cplx R c s e0, e0⟫_ℝ = 0 := inner_cplx_self hR hs he0
  have o2 : ⟪e0, cplx R c s e0⟫_ℝ = 0 := (real_inner_comm _ _).symm.trans o1
  have o3 : ⟪cplx R c s e0, cplx R c s e0⟫_ℝ = ⟪e0, e0⟫_ℝ := inner_cplx_cplx hR hs hcs he0 he0
  have hli : ∀ α β : ℝ, α • e0 + β • cplx R c s e0 = 0 → α = 0 ∧ β = 0 := by
    intro α β h
    have h1 := congrArg (fun z => ⟪z, e0⟫_ℝ) h
    have h2 := congrArg (fun z => ⟪z, cplx R c s e0⟫_ℝ) h
    simp only [inner_add_left, real_inner_smul_left, o1, o2, o3, inner_zero_left] at h1 h2
    refine ⟨?_, ?_⟩
    · have : α * ⟪e0, e0⟫_ℝ = 0 := by linarith
      exact (mul_eq_zero.1 this).resolve_right hn
    · have : β * ⟪e0, e0⟫_ℝ = 0 := by linarith
      exact (mul_eq_zero.1 this).resolve_right hn
  have hle : Submodule.span ℝ {e0, cplx R c s e0} ≤ slotSpace R c := by
    rw [Submodule.span_le]
    intro z hz
    rcases hz with rfl | hz
    · exact he0
    · rw [Set.mem_singleton_iff.1 hz]; exact hJ
  have heq : Submodule.span ℝ {e0, cplx R c s e0} = slotSpace R c :=
    Submodule.eq_of_le_of_finrank_eq hle (by rw [finrank_pair hli, hdim])
  rw [heq] at hW
  have hQ' : IsOrthProj Q ((coordPart R e0).map Q) := by rw [hW]; exact hQ
  exact compress_scalar hs hcs hR hΓ hc e0 hQ hQ'

end

end U11M10
