import Mathlib
import CycA
import U12A1_Defs
import U12A6_Emb

set_option linter.unusedSimpArgs false
set_option linter.deprecated false

/-!
# The explicit one-query decoder over `ℤ[ζ_c]` for `J = 1`

Implements [1, Construction 11.13] for `J = 1`, `h = 0` (`w = ϱ`, `λ = √2 ϱ`) as an explicit
function `decode1` using the canonical filtration oracle `CF` on `embLat`, together with the
structural properties of its branches (`decode1_list_card_le_one`, `decode1_list_eq_ball_at`,
`decode1_sub_spec`).
-/

open CycA U12A1 NumberField

namespace U12A6

/-- Output of a lattice decoder on `Λ`: either a finite list of lattice points or a sublattice
`D ≤ Λ`. -/
inductive DecOut (Λ : Type*) [AddCommGroup Λ] where
  | list (L : Finset Λ)
  | sub (D : Submodule ℤ Λ)

/-- Weighted Euclidean norm `‖u‖_wt = (∑ i, wt i * form c K (u i) (u i))^(1/2)` on `Fin k → K`. -/
noncomputable def wtNorm (c : ℕ) [NeZero c] (K : Type) [Field K] [NumberField K]
    [IsCyclotomicExtension {c} ℚ K] {k : ℕ} (wt : Fin k → ℚ) (u : Fin k → K) : ℝ :=
  Real.sqrt ((wtNormSq c K wt u : ℚ) : ℝ)

lemma wtNorm_le_iff (c : ℕ) [NeZero c] (K : Type) [Field K] [NumberField K]
    [IsCyclotomicExtension {c} ℚ K] {k : ℕ} (wt : Fin k → ℚ) (_hwt : ∀ i, 0 < wt i)
    (u : Fin k → K) {ϱ : ℝ} (hϱ : 0 ≤ ϱ) :
    wtNorm c K wt u ≤ ϱ ↔ ((wtNormSq c K wt u : ℚ) : ℝ) ≤ ϱ ^ 2 := by
  unfold wtNorm
  exact Real.sqrt_le_iff.trans ⟨fun h => h.2, fun h => ⟨hϱ, h⟩⟩

/-- The explicit one-query decoder of [1, Construction 11.13] for `J = 1`, `h = 0`, over
`R = 𝓞 K`: sets `X = embLat ... (w2 := r)` (with `ϱ^2 = r`), queries `F = X^{≤ √2 ϱ}` via the
oracle `CF`, returns `list ∅` if `1 ∉ zProj(F)`, returns the singleton or empty list when
`D = F ⊓ (M × 0) = ⊥`, and otherwise returns `sub D`. -/
noncomputable def decode1 (CF : FiltOracle)
    (c : ℕ) [NeZero c] (K : Type) [Field K] [NumberField K] [IsCyclotomicExtension {c} ℚ K]
    {k : ℕ} (M : Submodule (𝓞 K) (Fin k → 𝓞 K)) (wt : Fin k → ℚ) (hwt : ∀ i, 0 < wt i)
    (t : Fin k → K) (ϱ : ℝ) (r : ℚ) (hr : 0 < r) : DecOut ↥M := by
  classical
  let X := embLat c K k M wt hwt t r hr
  let F := Xle X (CF X) (Real.sqrt 2 * ϱ)
  let z := zProj c K k M wt hwt t r hr
  let Demb := F ⊓ LinearMap.ker z
  let D := Demb.comap (embIncl c K k M wt hwt t r hr)
  exact
    if h1 : ∃ v ∈ F, z v = 1 then
      if _hD : D = ⊥ then
        let v := h1.choose
        let x := -((embEquiv K k M t).symm v).1
        if ((wtNormSq c K wt v.1.1 : ℚ) : ℝ) ≤ ϱ ^ 2 then
          DecOut.list {x}
        else
          DecOut.list ∅
      else
        DecOut.sub D
    else
      DecOut.list ∅

section Properties

variable (CF : FiltOracle)
variable (c : ℕ) [NeZero c] (K : Type) [Field K] [NumberField K] [IsCyclotomicExtension {c} ℚ K]
variable {k : ℕ} (M : Submodule (𝓞 K) (Fin k → 𝓞 K)) (wt : Fin k → ℚ) (hwt : ∀ i, 0 < wt i)
variable (t : Fin k → K) (ϱ : ℝ) (r : ℚ) (hr : 0 < r)

/-- Whenever `decode1` returns a list `L`, it contains at most one element. -/
theorem decode1_list_card_le_one {L : Finset ↥M}
    (hL : decode1 CF c K M wt hwt t ϱ r hr = DecOut.list L) :
    L.card ≤ 1 := by
  classical
  unfold decode1 at hL
  dsimp only at hL
  split_ifs at hL with h1 hD hnorm
  · injection hL with hEq
    subst hEq
    simp
  · injection hL with hEq
    subst hEq
    simp
  · injection hL with hEq
    subst hEq
    simp

/-- Structural characterization when `decode1` returns `DecOut.sub D`. -/
theorem decode1_sub_spec {D : Submodule ℤ ↥M}
    (hsub : decode1 CF c K M wt hwt t ϱ r hr = DecOut.sub D) :
    D ≠ ⊥ ∧
    (∃ v ∈ Xle (embLat c K k M wt hwt t r hr) (CF (embLat c K k M wt hwt t r hr))
        (Real.sqrt 2 * ϱ),
      zProj c K k M wt hwt t r hr v = 1) ∧
    D = (Xle (embLat c K k M wt hwt t r hr) (CF (embLat c K k M wt hwt t r hr))
          (Real.sqrt 2 * ϱ) ⊓
        LinearMap.ker (zProj c K k M wt hwt t r hr)).comap
      (embIncl c K k M wt hwt t r hr) := by
  classical
  unfold decode1 at hsub
  dsimp only at hsub
  split_ifs at hsub with h1 hD hnorm
  injection hsub with hEq
  subst hEq
  exact ⟨hD, h1, rfl⟩

/-- Pointwise correctness of the list branch (clause (i) of `decode1_correct`): if
`Cor112aAt X (CF X) (√2 ϱ)` holds and `decode1` returns `list L`, then `L` is the exact set of
all `x ∈ M` with `‖t - x‖_wt ≤ ϱ`. -/
theorem decode1_list_eq_ball_at
    (h112a : Cor112aAt (embLat c K k M wt hwt t r hr)
      (CF (embLat c K k M wt hwt t r hr)) (Real.sqrt 2 * ϱ))
    (hϱ : 0 < ϱ) (hϱr : ϱ ^ 2 = (r : ℝ))
    {L : Finset ↥M} (hL : decode1 CF c K M wt hwt t ϱ r hr = DecOut.list L) :
    (L : Set ↥M) = {x : ↥M | wtNorm c K wt (fun i => t i - (x.1 i : K)) ≤ ϱ} := by
  classical
  let X := embLat c K k M wt hwt t r hr
  let F := Xle X (CF X) (Real.sqrt 2 * ϱ)
  let z := zProj c K k M wt hwt t r hr
  have hmem_F : ∀ x : ↥M, wtNorm c K wt (fun i => t i - (x.1 i : K)) ≤ ϱ →
      embVec c K k M wt hwt t r hr x ∈ F := by
    intro x hx
    rw [wtNorm_le_iff c K wt hwt _ hϱ.le] at hx
    apply h112a
    have hB := embVec_B c K k M wt hwt t r hr x
    have hBr : ((X.B (embVec c K k M wt hwt t r hr x) (embVec c K k M wt hwt t r hr x) : ℚ) : ℝ) =
        ((wtNormSq c K wt (fun i => t i - (x.1 i : K)) : ℚ) : ℝ) + (r : ℝ) := by
      rw [hB]; push_cast; rfl
    rw [hBr, mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    linarith
  unfold decode1 at hL
  dsimp only at hL
  split_ifs at hL with h1 hD hnorm
  · injection hL with hEq
    subst hEq
    set v := h1.choose
    have hvF : v ∈ F := h1.choose_spec.1
    have hv1 : z v = 1 := h1.choose_spec.2
    set x₀ := -((embEquiv K k M t).symm v).1
    have hv_eq : v = embVec c K k M wt hwt t r hr x₀ :=
      eq_embVec_of_zProj_eq_one c K k M wt hwt t r hr v hv1
    have hDemb : F ⊓ LinearMap.ker z = ⊥ := by
      rw [eq_bot_iff]
      intro u hu
      have hu_ker : u ∈ LinearMap.ker (zProj c K k M wt hwt t r hr) := hu.2
      rw [← range_embIncl c K k M wt hwt t r hr] at hu_ker
      rcases hu_ker with ⟨m, rfl⟩
      have hmD : m ∈ (Xle (embLat c K k M wt hwt t r hr) (CF (embLat c K k M wt hwt t r hr))
          (Real.sqrt 2 * ϱ) ⊓ LinearMap.ker (zProj c K k M wt hwt t r hr)).comap
          (embIncl c K k M wt hwt t r hr) := hu
      rw [hD] at hmD
      have hm0 : m = 0 := hmD
      rw [hm0, map_zero]
      exact Submodule.zero_mem _
    ext x
    simp only [Finset.coe_singleton, Set.mem_singleton_iff, Set.mem_setOf_eq]
    constructor
    · rintro rfl
      rw [wtNorm_le_iff c K wt hwt _ hϱ.le]
      have hv11 : v.1.1 = fun i => t i - (x₀.1 i : K) :=
        (congrArg (fun u : X.Λ => u.1.1) hv_eq).trans
          (congrArg Prod.fst (embVec_val c K k M wt hwt t r hr x₀))
      rwa [← hv11]
    · intro hx
      have hvxF : embVec c K k M wt hwt t r hr x ∈ F := hmem_F x hx
      have hdiff : embVec c K k M wt hwt t r hr x - v ∈ F ⊓ LinearMap.ker z := by
        refine ⟨F.sub_mem hvxF hvF, ?_⟩
        show z (embVec c K k M wt hwt t r hr x - v) = 0
        rw [map_sub, hv1]
        dsimp only [z]
        rw [embVec_zProj, sub_self]
      rw [hDemb] at hdiff
      have heq_v : embVec c K k M wt hwt t r hr x = v := sub_eq_zero.mp hdiff
      rw [hv_eq] at heq_v
      unfold embVec at heq_v
      have hp := (embEquiv K k M t).injective heq_v
      have hneg : -x = -x₀ := congrArg Prod.fst hp
      exact neg_injective hneg
  · injection hL with hEq
    subst hEq
    set v := h1.choose
    have hvF : v ∈ F := h1.choose_spec.1
    have hv1 : z v = 1 := h1.choose_spec.2
    have hDemb : F ⊓ LinearMap.ker z = ⊥ := by
      rw [eq_bot_iff]
      intro u hu
      have hu_ker : u ∈ LinearMap.ker (zProj c K k M wt hwt t r hr) := hu.2
      rw [← range_embIncl c K k M wt hwt t r hr] at hu_ker
      rcases hu_ker with ⟨m, rfl⟩
      have hmD : m ∈ (Xle (embLat c K k M wt hwt t r hr) (CF (embLat c K k M wt hwt t r hr))
          (Real.sqrt 2 * ϱ) ⊓ LinearMap.ker (zProj c K k M wt hwt t r hr)).comap
          (embIncl c K k M wt hwt t r hr) := hu
      rw [hD] at hmD
      have hm0 : m = 0 := hmD
      rw [hm0, map_zero]
      exact Submodule.zero_mem _
    ext x
    simp only [Finset.coe_empty, Set.mem_empty_iff_false, Set.mem_setOf_eq, false_iff]
    intro hx
    have hvxF : embVec c K k M wt hwt t r hr x ∈ F := hmem_F x hx
    have hdiff : embVec c K k M wt hwt t r hr x - v ∈ F ⊓ LinearMap.ker z := by
      refine ⟨F.sub_mem hvxF hvF, ?_⟩
      show z (embVec c K k M wt hwt t r hr x - v) = 0
      rw [map_sub, hv1]
      dsimp only [z]
      rw [embVec_zProj, sub_self]
    rw [hDemb] at hdiff
    have heq_v : embVec c K k M wt hwt t r hr x = v := sub_eq_zero.mp hdiff
    have hv11 : v.1.1 = fun i => t i - (x.1 i : K) :=
      (congrArg (fun u : X.Λ => u.1.1) heq_v.symm).trans
        (congrArg Prod.fst (embVec_val c K k M wt hwt t r hr x))
    apply hnorm
    rw [hv11]
    exact (wtNorm_le_iff c K wt hwt _ hϱ.le).mp hx
  · injection hL with hEq
    subst hEq
    ext x
    simp only [Finset.coe_empty, Set.mem_empty_iff_false, Set.mem_setOf_eq, false_iff]
    intro hx
    exact h1 ⟨embVec c K k M wt hwt t r hr x, hmem_F x hx, embVec_zProj c K k M wt hwt t r hr x⟩

end Properties

end U12A6
