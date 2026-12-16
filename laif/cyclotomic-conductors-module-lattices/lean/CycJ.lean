import Mathlib
import CycA
import CycB
import CycC
import CycD
import CycE
import CycF
import CycG
import CycH

/-!
# Job 12J: the filtration-by-minima property of Theorem 21(a), and running times / bit lengths

Part A.  The second property of Theorem 21(a) is defined precisely (`ApproxMinima`) and its transfer in part (c)
is proved (`approx_project`, `project_good`, `thm21c_prob_min`) from the cited hypothesis `Thm21aProbMin`
(= `CycH.Thm21aProb` extended by this property).

Part B.  Cost model (the call-counting programs `CycG.Prog`, with a binding operation) and the running-time and
bit-length claims of Theorems 21, 1 and 3 as bounds on the total cost, from the cited costs of the oracles.
-/

open Finset BigOperators Classical

namespace CycJ

open CycF CycH

/-! ## A. The second property of Theorem 21(a) -/

section Minima
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Real span of the vectors of the lattice `L` of norm at most `t`. -/
def lowSpan (L : Submodule ℤ E) (t : ℝ) : Submodule ℝ E :=
  Submodule.span ℝ {x | x ∈ L ∧ ‖x‖ ≤ t}

/-- Real span of those `v i` of norm at most `t`. -/
def vecSpan {N : ℕ} (v : Fin N → E) (t : ℝ) : Submodule ℝ E :=
  Submodule.span ℝ {x | ∃ i, x = v i ∧ ‖v i‖ ≤ t}

/-- **Second property of Theorem 21(a)** ("the vectors approximate the filtration by minima of `L` within `K`").
The filtration by minima of `L` is the family of real spans `lowSpan L t`, `t ≥ 0` (the span of the lattice
vectors of norm at most `t`; its jumps are at the successive minima).  The vectors `v` approximate it within
`K` when, for every `t ≥ 0`, the span of the lattice vectors of norm at most `t` lies in the span of those `v i`
of norm at most `K t`, and the span of those `v i` of norm at most `t` lies in the span of the lattice vectors
of norm at most `t`.  (For linearly independent `v` in `L` the second inclusion is automatic; the first says
that `‖v_i‖ ≤ K λ_i(L)` after ordering by norm, see `approxMinima_card`.) -/
def ApproxMinima (K : ℝ) (L : Submodule ℤ E) {N : ℕ} (v : Fin N → E) : Prop :=
  ∀ t : ℝ, 0 ≤ t → lowSpan L t ≤ vecSpan v (K * t) ∧ vecSpan v t ≤ lowSpan L t

/-- The second inclusion holds whenever the `v i` are lattice vectors. -/
lemma vecSpan_le_lowSpan (L : Submodule ℤ E) {N : ℕ} (v : Fin N → E) (hv : ∀ i, v i ∈ L) (t : ℝ) :
    vecSpan v t ≤ lowSpan L t := by
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨i, rfl, hi⟩
  exact Submodule.subset_span ⟨hv i, hi⟩

/-- Number of vectors: for linearly independent `v`, the dimension of the span of the lattice vectors of norm
at most `t` is at most the number of `v i` of norm at most `K t` (the approximation of the successive minima). -/
theorem approxMinima_card {K : ℝ} {L : Submodule ℤ E} {N : ℕ} {v : Fin N → E}
    (hli : LinearIndependent ℝ v) (h : ApproxMinima K L v) {t : ℝ} (ht : 0 ≤ t) :
    Module.finrank ℝ (lowSpan L t) ≤ (univ.filter fun i : Fin N => ‖v i‖ ≤ K * t).card := by
  set S := univ.filter fun i : Fin N => ‖v i‖ ≤ K * t with hS
  have h1 := (h t ht).1
  have hli' : LinearIndependent ℝ (fun i : (S : Set (Fin N)) => v i) :=
    hli.comp Subtype.val Subtype.val_injective
  have h2 : vecSpan v (K * t) ≤ Submodule.span ℝ (Set.range fun i : (S : Set (Fin N)) => v i) := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨i, rfl, hi⟩
    exact Submodule.subset_span ⟨⟨i, by simpa [hS] using hi⟩, rfl⟩
  haveI : FiniteDimensional ℝ (Submodule.span ℝ (Set.range fun i : (S : Set (Fin N)) => v i)) :=
    FiniteDimensional.span_of_finite ℝ (Set.finite_range _)
  calc Module.finrank ℝ (lowSpan L t) ≤ Module.finrank ℝ (Submodule.span ℝ (Set.range fun i : (S : Set (Fin N)) => v i)) :=
        Submodule.finrank_mono (h1.trans h2)
    _ = S.card := by rw [finrank_span_eq_card hli']; simp


/-! ### Transfer of both properties under the projection to the first copy -/

section Transfer
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Step of the proof of Theorem 21(c), second property: if `v'` approximates the filtration by minima of
`ΛF` within `K`, the selected projections `π (v' (idx j))` approximate that of `Λ` within any `K2 ≥ K`.
Needs: `ι`, `π` do not increase norms, `π ι = id`, they map lattice to lattice, `‖v' i‖` increasing, and the
selection property `hmem` of `CycF.select_proj`. -/
theorem approx_project {M : ℕ} (π : F →ₗ[ℝ] E) (ι : E →ₗ[ℝ] F) (hπι : ∀ x, π (ι x) = x)
    (hπ : ∀ x, ‖π x‖ ≤ ‖x‖) (hι : ∀ x, ‖ι x‖ ≤ ‖x‖)
    (Λ : Submodule ℤ E) (ΛF : Submodule ℤ F) (hιΛ : ∀ x ∈ Λ, ι x ∈ ΛF) (hπΛ : ∀ x ∈ ΛF, π x ∈ Λ)
    {K K2 : ℝ} (hK : K ≤ K2) (v' : Fin M → F) (hv'Λ : ∀ i, v' i ∈ ΛF)
    (hsort : Monotone fun i => ‖v' i‖) (idx : Fin (Module.finrank ℝ E) → Fin M)
    (hmem : ∀ i, π (v' i) ∈ Submodule.span ℝ ((fun j => π (v' (idx j))) '' {j | idx j ≤ i}))
    (hap : ApproxMinima K ΛF v') :
    ApproxMinima K2 Λ (fun j => π (v' (idx j))) := by
  intro t ht
  refine ⟨?_, vecSpan_le_lowSpan Λ _ (fun j => hπΛ _ (hv'Λ _)) t⟩
  refine Submodule.span_le.mpr ?_
  rintro x ⟨hxΛ, hxt⟩
  have h1 : ι x ∈ lowSpan ΛF t := Submodule.subset_span ⟨hιΛ x hxΛ, (hι x).trans hxt⟩
  have h2 := (hap t ht).1 h1
  have h3 : x ∈ Submodule.span ℝ ((fun y => π y) '' {y | ∃ i, y = v' i ∧ ‖v' i‖ ≤ K * t}) := by
    have := Submodule.apply_mem_span_image_of_mem_span π h2
    simpa [hπι] using this
  have key : Submodule.span ℝ ((fun y => π y) '' {y | ∃ i, y = v' i ∧ ‖v' i‖ ≤ K * t}) ≤
      vecSpan (fun j => π (v' (idx j))) (K2 * t) := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨_, ⟨i, rfl, hi⟩, rfl⟩
    refine Submodule.span_le.mpr ?_ (hmem i)
    rintro _ ⟨j, hj, rfl⟩
    refine Submodule.subset_span ⟨j, rfl, ?_⟩
    calc ‖π (v' (idx j))‖ ≤ ‖v' (idx j)‖ := hπ _
      _ ≤ ‖v' i‖ := hsort hj
      _ ≤ K * t := hi
      _ ≤ K2 * t := mul_le_mul_of_nonneg_right hK ht
  exact key h3


/-- Step of the proof of Theorem 21(c), first property, for a given selection `idx` (the proof of
`CycF.cover_project`, with the selection kept explicit so that both properties hold for the same vectors). -/
theorem cover_of_select {M : ℕ} (π : F →ₗ[ℝ] E) (ι : E →ₗ[ℝ] F) (hπι : ∀ x, π (ι x) = x)
    (hπ : ∀ x, ‖π x‖ ≤ ‖x‖)
    (Λ : Submodule ℤ E) (ΛF : Submodule ℤ F) (hιΛ : ∀ x ∈ Λ, ι x ∈ ΛF)
    (ηF : Submodule ℤ F → ℝ) (η1 η2 : Submodule ℤ E → ℝ)
    (hη : ∀ L' ≤ Λ, ηF (L'.map (ι.toAddMonoidHom.toIntLinearMap)) = η1 L')
    (hη12 : ∀ L', η1 L' ≤ η2 L') (hη1 : ∀ L', 0 ≤ η1 L')
    {K K2 : ℝ} (hK0 : 0 ≤ K) (hK : K ≤ K2)
    (v' : Fin M → F) (hsort : Monotone fun i => ‖v' i‖) (idx : Fin (Module.finrank ℝ E) → Fin M)
    (hmem : ∀ i, π (v' i) ∈ Submodule.span ℝ ((fun j => π (v' (idx j))) '' {j | idx j ≤ i}))
    (hcov : CoverProp ηF K ΛF v') :
    CoverProp η2 K2 Λ (fun j => π (v' (idx j))) := by
  intro L' hL'Λ hL'0
  set L'F := L'.map (ι.toAddMonoidHom.toIntLinearMap) with hL'F
  have hle : L'F ≤ ΛF := by
    rintro _ ⟨x, hx, rfl⟩
    exact hιΛ x (hL'Λ hx)
  have hne : L'F ≠ ⊥ := by
    intro h
    apply hL'0
    rw [eq_bot_iff]
    intro x hx
    have : ι x ∈ L'F := ⟨x, hx, rfl⟩
    rw [h] at this
    have h0 : ι x = 0 := by simpa using this
    have := hπι x
    rw [h0, map_zero] at this
    simp [← this]
  intro x hx
  have h1 : ι x ∈ Submodule.span ℝ {y | ∃ i, y = v' i ∧ ‖v' i‖ ≤ K * ηF L'F} :=
    hcov L'F hle hne ⟨x, hx, rfl⟩
  have h2 : x ∈ Submodule.span ℝ ((fun y => π y) '' {y | ∃ i, y = v' i ∧ ‖v' i‖ ≤ K * ηF L'F}) := by
    have := Submodule.apply_mem_span_image_of_mem_span π h1
    simpa [hπι] using this
  have hT : K * ηF L'F ≤ K2 * η2 L' := by
    rw [hη L' hL'Λ]; exact mul_le_mul hK (hη12 L') (hη1 L') (hK0.trans hK)
  have key : Submodule.span ℝ ((fun y => π y) '' {y | ∃ i, y = v' i ∧ ‖v' i‖ ≤ K * ηF L'F}) ≤
      Submodule.span ℝ {x | ∃ j, x = π (v' (idx j)) ∧ ‖π (v' (idx j))‖ ≤ K2 * η2 L'} := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨_, ⟨i, rfl, hi⟩, rfl⟩
    refine Submodule.span_le.mpr ?_ (hmem i)
    rintro _ ⟨j, hj, rfl⟩
    refine Submodule.subset_span ⟨j, rfl, ?_⟩
    calc ‖π (v' (idx j))‖ ≤ ‖v' (idx j)‖ := hπ _
      _ ≤ ‖v' i‖ := hsort hj
      _ ≤ _ := hi.trans hT
  exact key h2


/-- Scale `C β (D log(D m/δ))^{1/2}` of the second property of Theorem 21(a) at rank `D`. -/
noncomputable def minK (C β δ : ℝ) (D m : ℕ) : ℝ :=
  C * β * Real.sqrt ((D : ℝ) * Real.log ((D : ℝ) * m / δ))

/-- The scale at rank `4nd` with constant `C'` is at most the scale at rank `nd` with constant `4C`
(`6 C' ≤ C`, `nd m/δ ≥ 2`): `log(4x) ≤ 3 log x`, `√12 ≤ 4`. -/
lemma minK_mono {C C' β δ : ℝ} {nd m : ℕ} (hC' : 0 < C') (hCC : 6 * C' ≤ C) (hβ : 0 ≤ β)
    (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) (hm : 1 ≤ m) (hnd : 2 ≤ nd) :
    minK C' β δ (4 * nd) m ≤ minK (4 * C) β δ nd m := by
  have hnd' : (2 : ℝ) ≤ nd := by exact_mod_cast hnd
  have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
  set x : ℝ := (nd : ℝ) * m / δ with hx
  have hx2 : 2 ≤ x := by
    rw [hx, le_div_iff₀ hδ0]; nlinarith
  have h4 : ((4 * nd : ℕ) : ℝ) * m / δ = 4 * x := by rw [hx]; push_cast; ring
  have hlog : Real.log (4 * x) ≤ 3 * Real.log x := log_four_mul_le hx2
  have hl0 : 0 ≤ Real.log x := Real.log_nonneg (by linarith)
  unfold minK
  rw [h4]
  have hA : ((4 * nd : ℕ) : ℝ) * Real.log (4 * x) ≤ 16 * ((nd : ℝ) * Real.log x) := by
    push_cast
    nlinarith [mul_le_mul_of_nonneg_left hlog (by linarith : (0:ℝ) ≤ 4 * nd), mul_nonneg (by linarith : (0:ℝ) ≤ nd) hl0]
  have hs : Real.sqrt (((4 * nd : ℕ) : ℝ) * Real.log (4 * x)) ≤ 4 * Real.sqrt ((nd : ℝ) * Real.log x) := by
    calc _ ≤ Real.sqrt (16 * ((nd : ℝ) * Real.log x)) := Real.sqrt_le_sqrt hA
      _ = 4 * Real.sqrt ((nd : ℝ) * Real.log x) := by
        rw [Real.sqrt_mul (by norm_num), show (16:ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hs0 : 0 ≤ Real.sqrt ((nd : ℝ) * Real.log x) := Real.sqrt_nonneg _
  have hC'C : C' ≤ C := by linarith
  calc C' * β * Real.sqrt (((4 * nd : ℕ) : ℝ) * Real.log (4 * x))
      ≤ C' * β * (4 * Real.sqrt ((nd : ℝ) * Real.log x)) := by gcongr
    _ ≤ C * β * (4 * Real.sqrt ((nd : ℝ) * Real.log x)) := by gcongr
    _ = 4 * C * β * Real.sqrt ((nd : ℝ) * Real.log x) := by ring

/-- Output property of Theorem 21(a) with both properties: `GoodOut` (independence, order, covering) and the
approximation of the filtration by minima within `C β (D log(D m/δ))^{1/2}`. -/
def GoodOutMin {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] (ΛF : Submodule ℤ F)
    (ηF : ℝ → Submodule ℤ F → ℝ) (C β δ : ℝ) (D m : ℕ) (v : Fin D → F) : Prop :=
  GoodOut ΛF ηF C β δ D m v ∧ ApproxMinima (minK C β δ D m) ΛF v

/-- **Cited hypothesis** (`CycH.Thm21aProb` extended by the second property): [7, Theorem 10.2] with the
changes 1 to 6 of the proof of Theorem 21(a), at rank `D`: except with probability at most `2^{-D}` the output
has the covering property and approximates the filtration by minima within `C β (D log(D m/δ))^{1/2}`. -/
def Thm21aProbMin {Ω F : Type*} [Fintype Ω] [NormedAddCommGroup F] [NormedSpace ℝ F] (Dm : CycH.Dist Ω)
    (ΛF : Submodule ℤ F) (ηF : ℝ → Submodule ℤ F → ℝ) (C β δ : ℝ) (D m : ℕ) (q : ℝ)
    (out : Ω → Fin D → F) : Prop :=
  C * β * Real.sqrt D * Real.log D ≤ q →
    Dm.pr (fun ω => ¬ GoodOutMin ΛF ηF C β δ D m (out ω)) ≤ (1 / 2 : ℝ) ^ D

/-- Projection step of Theorem 21(c) with both properties: the selected projections to the first copy are
linearly independent vectors of `Λ` with the covering property (constant `4C`) and approximate the filtration
by minima of `Λ` within `4 C β (nd log(nd m/δ))^{1/2}`. -/
theorem project_good {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    (π : F →ₗ[ℝ] E) (ι : E →ₗ[ℝ] F) (hπι : ∀ x, π (ι x) = x) (hπ : ∀ x, ‖π x‖ ≤ ‖x‖)
    (hι : ∀ x, ‖ι x‖ ≤ ‖x‖)
    (Λ : Submodule ℤ E) (ΛF : Submodule ℤ F) (hιΛ : ∀ x ∈ Λ, ι x ∈ ΛF) (hπΛ : ∀ x ∈ ΛF, π x ∈ Λ)
    (ηE : ℝ → Submodule ℤ E → ℝ) (ηF : ℝ → Submodule ℤ F → ℝ)
    (hη : ∀ ε, ∀ L' ≤ Λ, ηF ε (L'.map (ι.toAddMonoidHom.toIntLinearMap)) = ηE ε L')
    (hanti : ∀ ε ε', ε ≤ ε' → ∀ L', ηE ε' L' ≤ ηE ε L') (hnn : ∀ ε L', 0 ≤ ηE ε L')
    {C C' β δ : ℝ} {m : ℕ} (hC' : 0 < C') (hCC : 6 * C' ≤ C) (hβ : 1 ≤ β)
    (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) (hm : 1 ≤ m)
    (hnd : 2 ≤ Module.finrank ℝ E) (hF : Module.finrank ℝ F = 4 * Module.finrank ℝ E)
    (v' : Fin (4 * Module.finrank ℝ E) → F) (hli : LinearIndependent ℝ v')
    (hv'Λ : ∀ i, v' i ∈ ΛF) (hsort : Monotone fun i => ‖v' i‖)
    (hcov : CoverProp (ηF ((δ / (((4 * Module.finrank ℝ E : ℕ) : ℝ) * m)) ^ C'))
      (C' * β * Real.sqrt ((4 * Module.finrank ℝ E : ℕ))) ΛF v')
    (hap : ApproxMinima (minK C' β δ (4 * Module.finrank ℝ E) m) ΛF v') :
    ∃ v : Fin (Module.finrank ℝ E) → E, LinearIndependent ℝ v ∧ (∀ j, v j ∈ Λ) ∧
      CoverProp (ηE ((δ / (Module.finrank ℝ E * m)) ^ C))
        (4 * C * β * Real.sqrt (Module.finrank ℝ E)) Λ v ∧
      ApproxMinima (minK (4 * C) β δ (Module.finrank ℝ E) m) Λ v := by
  have hx : (2:ℝ) ≤ (Module.finrank ℝ E) := by exact_mod_cast hnd
  have hm' : (1:ℝ) ≤ m := by exact_mod_cast hm
  have hε : ((δ / ((Module.finrank ℝ E) * m)) ^ C) ≤ ((δ / ((4 * (Module.finrank ℝ E) : ℕ) * m)) ^ C') := by
    have := eps_mono hC' hCC hδ0 hδ1 (x := ((Module.finrank ℝ E) : ℝ) * m) (by nlinarith)
    simpa [mul_assoc, mul_comm, mul_left_comm] using this
  have hspan : ⊤ ≤ Submodule.span ℝ (Set.range fun i => π (v' i)) := by
    haveI : Nonempty (Fin (4 * (Module.finrank ℝ E))) := ⟨⟨0, by omega⟩⟩
    have h1 : Submodule.span ℝ (Set.range v') = ⊤ :=
      hli.span_eq_top_of_card_eq_finrank (by simp [hF])
    intro y _
    have hy : ι y ∈ Submodule.span ℝ (Set.range v') := by rw [h1]; trivial
    have := Submodule.apply_mem_span_image_of_mem_span π hy
    rw [← Set.range_comp] at this
    simpa [Function.comp_def, hπι] using this
  have hK : C' * β * Real.sqrt ((4 * (Module.finrank ℝ E) : ℕ)) ≤ 4 * C * β * Real.sqrt (Module.finrank ℝ E) := by
    have hs : Real.sqrt ((4 * (Module.finrank ℝ E) : ℕ)) = 2 * Real.sqrt (Module.finrank ℝ E) := by
      push_cast; exact sqrt_four_mul (by linarith)
    rw [hs]
    have : 0 ≤ Real.sqrt (Module.finrank ℝ E) := Real.sqrt_nonneg _
    nlinarith [mul_nonneg (by linarith : (0:ℝ) ≤ β) this]
  obtain ⟨idx, hidx, hli', hmem⟩ := select_proj π v' hspan
  refine ⟨fun j => π (v' (idx j)), hli', fun j => hπΛ _ (hv'Λ _), ?_, ?_⟩
  · exact cover_of_select π ι hπι hπ Λ ΛF hιΛ (ηF ((δ / ((4 * (Module.finrank ℝ E) : ℕ) * m)) ^ C'))
      (ηE ((δ / ((4 * (Module.finrank ℝ E) : ℕ) * m)) ^ C')) (ηE ((δ / ((Module.finrank ℝ E) * m)) ^ C)) (hη _) (hanti _ _ hε)
      (hnn _) (by positivity) hK v' hsort idx hmem hcov
  · exact approx_project π ι hπι hπ hι Λ ΛF hιΛ hπΛ
      (minK_mono hC' hCC (by linarith) hδ0 hδ1 hm hnd) v' hv'Λ hsort idx hmem hap


/-- **Theorem 21(c), probabilistic form with the second property.**  The algorithm for `Λ` runs the sampler of
Lemma 25 (failure probability at most `nd 2^{-(2nd+1)}`, `CycH.sampler_fail`) and the algorithm of (a) for the
rank `4d` lattice `ΛF ≅ Λ^4` (hypothesis `Thm21aProbMin` at `D = 4nd`), and projects the output to the first
copy.  It succeeds with probability at least `1 - 2^{-nd}`, and on success its output consists of linearly
independent vectors of `Λ` with both properties of (a) for the constant `4C`: the covering property and the
approximation of the filtration by minima within `4 C β (nd log(nd m/δ))^{1/2}`. -/
theorem thm21c_prob_min {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    (π : F →ₗ[ℝ] E) (ι : E →ₗ[ℝ] F) (hπι : ∀ x, π (ι x) = x) (hπ : ∀ x, ‖π x‖ ≤ ‖x‖)
    (hι : ∀ x, ‖ι x‖ ≤ ‖x‖)
    (Λ : Submodule ℤ E) (ΛF : Submodule ℤ F) (hιΛ : ∀ x ∈ Λ, ι x ∈ ΛF) (hπΛ : ∀ x ∈ ΛF, π x ∈ Λ)
    (ηE : ℝ → Submodule ℤ E → ℝ) (ηF : ℝ → Submodule ℤ F → ℝ)
    (hη : ∀ ε, ∀ L' ≤ Λ, ηF ε (L'.map (ι.toAddMonoidHom.toIntLinearMap)) = ηE ε L')
    (hanti : ∀ ε ε', ε ≤ ε' → ∀ L', ηE ε' L' ≤ ηE ε L') (hnn : ∀ ε L', 0 ≤ ηE ε L')
    {C C' β δ q : ℝ} {m : ℕ} (hC' : 0 < C') (hCC : 6 * C' ≤ C) (hβ : 1 ≤ β)
    (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) (hm : 1 ≤ m)
    (hnd : 2 ≤ Module.finrank ℝ E) (hF : Module.finrank ℝ F = 4 * Module.finrank ℝ E)
    (hq : C * β * Real.sqrt (Module.finrank ℝ E) * Real.log (Module.finrank ℝ E) ≤ q)
    {Ω : Type*} [Fintype Ω] (Dm : CycH.Dist Ω) (out : Ω → Fin (4 * Module.finrank ℝ E) → F)
    (Sfail : Ω → Prop)
    (hS : Dm.pr Sfail ≤ (Module.finrank ℝ E) * (1 / 2 : ℝ) ^ (2 * Module.finrank ℝ E + 1))
    (hA : Thm21aProbMin Dm ΛF ηF C' β δ (4 * Module.finrank ℝ E) m q out) :
    ∃ vOut : Ω → Fin (Module.finrank ℝ E) → E,
      (∀ ω, ¬ Sfail ω → GoodOutMin ΛF ηF C' β δ (4 * Module.finrank ℝ E) m (out ω) →
        LinearIndependent ℝ (vOut ω) ∧ (∀ j, vOut ω j ∈ Λ) ∧
          CoverProp (ηE ((δ / (Module.finrank ℝ E * m)) ^ C))
            (4 * C * β * Real.sqrt (Module.finrank ℝ E)) Λ (vOut ω) ∧
          ApproxMinima (minK (4 * C) β δ (Module.finrank ℝ E) m) Λ (vOut ω)) ∧
      1 - (1 / 2 : ℝ) ^ Module.finrank ℝ E ≤
        Dm.pr (fun ω => ¬ Sfail ω ∧
          GoodOutMin ΛF ηF C' β δ (4 * Module.finrank ℝ E) m (out ω)) := by
  have hx : (2:ℝ) ≤ Module.finrank ℝ E := by exact_mod_cast hnd
  have hq4 : C' * β * Real.sqrt ((4 * Module.finrank ℝ E : ℕ)) * Real.log ((4 * Module.finrank ℝ E : ℕ)) ≤ q := by
    have := q_bound_four hC'.le hCC (by linarith) hx hq
    simpa using this
  have hA' := hA hq4
  have key : ∀ ω, ¬ Sfail ω ∧ GoodOutMin ΛF ηF C' β δ (4 * Module.finrank ℝ E) m (out ω) →
      ∃ v : Fin (Module.finrank ℝ E) → E, LinearIndependent ℝ v ∧ (∀ j, v j ∈ Λ) ∧
        CoverProp (ηE ((δ / (Module.finrank ℝ E * m)) ^ C))
          (4 * C * β * Real.sqrt (Module.finrank ℝ E)) Λ v ∧
        ApproxMinima (minK (4 * C) β δ (Module.finrank ℝ E) m) Λ v := by
    rintro ω ⟨-, ⟨hli, hv, hsort, hcov⟩, hap⟩
    exact project_good π ι hπι hπ hι Λ ΛF hιΛ hπΛ ηE ηF hη hanti hnn hC' hCC hβ hδ0 hδ1 hm hnd hF
      (out ω) hli hv hsort hcov hap
  refine ⟨fun ω => if h : ¬ Sfail ω ∧ GoodOutMin ΛF ηF C' β δ (4 * Module.finrank ℝ E) m (out ω) then
      Classical.choose (key ω h) else 0, ?_, ?_⟩
  · intro ω hS' hG
    have h : ¬ Sfail ω ∧ GoodOutMin ΛF ηF C' β δ (4 * Module.finrank ℝ E) m (out ω) := ⟨hS', hG⟩
    simp only [h, not_false_eq_true, and_self, dite_true]
    exact Classical.choose_spec (key ω h)
  · have h1 := Dm.pr_or_le Sfail (fun ω => ¬ GoodOutMin ΛF ηF C' β δ (4 * Module.finrank ℝ E) m (out ω))
    have h2 := Dm.pr_add_compl (fun ω => ¬ Sfail ω ∧ GoodOutMin ΛF ηF C' β δ (4 * Module.finrank ℝ E) m (out ω))
    have h3 : Dm.pr (fun ω => ¬ (¬ Sfail ω ∧ GoodOutMin ΛF ηF C' β δ (4 * Module.finrank ℝ E) m (out ω))) ≤
        Dm.pr (fun ω => Sfail ω ∨ ¬ GoodOutMin ΛF ηF C' β δ (4 * Module.finrank ℝ E) m (out ω)) :=
      Dm.pr_mono fun ω h => by tauto
    have h4 := fail_arith (Module.finrank ℝ E) (by omega)
    linarith

end Transfer

end Minima


/-! ### Content lemmas for Part A -/

section Content

/-- The standard lattice `ℤ^n` in `ℝ^n` (sup norm). -/
def intLat (n : ℕ) : Submodule ℤ (Fin n → ℝ) where
  carrier := {x | ∀ i, ∃ z : ℤ, x i = z}
  add_mem' := by
    intro a b ha hb i
    obtain ⟨z, hz⟩ := ha i; obtain ⟨w, hw⟩ := hb i
    exact ⟨z + w, by simp [hz, hw]⟩
  zero_mem' := fun i => ⟨0, by simp⟩
  smul_mem' := by
    intro c x hx i
    obtain ⟨z, hz⟩ := hx i
    exact ⟨c * z, by simp [hz]⟩

lemma intLat_small {n : ℕ} {x : Fin n → ℝ} (hx : x ∈ intLat n) (ht : ‖x‖ < 1) : x = 0 := by
  funext i
  obtain ⟨z, hz⟩ := hx i
  have h1 : |x i| < 1 := by simpa using (norm_le_pi_norm x i).trans_lt ht
  rw [hz] at h1 ⊢
  have : z = 0 := by
    have h2 : |z| < 1 := by exact_mod_cast h1
    have := abs_lt.mp h2
    omega
  simp [this]

lemma single_mem_intLat {n : ℕ} (i : Fin n) : (Pi.single i (1 : ℝ) : Fin n → ℝ) ∈ intLat n := by
  intro j
  by_cases h : j = i
  · subst h; exact ⟨1, by simp⟩
  · exact ⟨0, by simp [Pi.single_apply, h]⟩

/-- The standard basis approximates the filtration by minima of `ℤ^n` within any `K ≥ 1`. -/
theorem approxMinima_std (n : ℕ) {K : ℝ} (hK : 1 ≤ K) :
    ApproxMinima K (intLat n) (fun i : Fin n => (Pi.single i (1 : ℝ) : Fin n → ℝ)) := by
  intro t ht
  refine ⟨?_, vecSpan_le_lowSpan _ _ single_mem_intLat t⟩
  refine Submodule.span_le.mpr ?_
  rintro x ⟨hxΛ, hxt⟩
  by_cases h1 : t < 1
  · have := intLat_small hxΛ (lt_of_le_of_lt hxt h1)
    simp [this]
  · push_neg at h1
    have hall : vecSpan (fun i : Fin n => (Pi.single i (1 : ℝ) : Fin n → ℝ)) (K * t) = ⊤ := by
      rw [eq_top_iff, ← (Pi.basisFun ℝ (Fin n)).span_eq]
      refine Submodule.span_le.mpr ?_
      rintro _ ⟨i, rfl⟩
      refine Submodule.subset_span ⟨i, (Pi.basisFun_apply ℝ (Fin n) i).symm ▸ rfl, ?_⟩
      simp only [Pi.norm_single, norm_one]
      nlinarith
    rw [hall]; trivial

/-- Failing case: the vectors `2 e_i` do not approximate the filtration by minima of `ℤ^n` within `K = 1`
(the lattice vector `e_0` has norm `1` but no `v i` has norm at most `1`). -/
theorem approxMinima_fails :
    ¬ ApproxMinima 1 (intLat 1) (fun i : Fin 1 => (Pi.single i (2 : ℝ) : Fin 1 → ℝ)) := by
  intro h
  have h1 := (h 1 zero_le_one).1
  have hmem : (Pi.single 0 (1 : ℝ) : Fin 1 → ℝ) ∈ lowSpan (intLat 1) 1 :=
    Submodule.subset_span ⟨single_mem_intLat 0, le_of_eq (by rw [Pi.norm_single, norm_one])⟩
  have h2 := h1 hmem
  have hbot : vecSpan (fun i : Fin 1 => (Pi.single i (2 : ℝ) : Fin 1 → ℝ)) (1 * 1) = ⊥ := by
    unfold vecSpan
    have : {x : Fin 1 → ℝ | ∃ i : Fin 1, x = Pi.single i (2 : ℝ) ∧ ‖(Pi.single i (2 : ℝ) : Fin 1 → ℝ)‖ ≤ 1 * 1}
        = ∅ := by
      ext x
      simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false, not_exists, not_and]
      intro i _
      simp only [Pi.norm_single]
      norm_num
    rw [this]; simp
  rw [hbot] at h2
  have := congrFun (Submodule.mem_bot ℝ |>.1 h2) 0
  simp at this


/-- Vectors `e_{σ i}` with `σ` onto and norm bound `t ≥ 1` span everything. -/
lemma vecSpan_std_top {n N : ℕ} (σ : Fin N → Fin n) (hσ : Function.Surjective σ) {t : ℝ} (ht : 1 ≤ t) :
    vecSpan (fun i : Fin N => (Pi.single (σ i) (1 : ℝ) : Fin n → ℝ)) t = ⊤ := by
  rw [eq_top_iff, ← (Pi.basisFun ℝ (Fin n)).span_eq]
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨j, rfl⟩
  obtain ⟨i, rfl⟩ := hσ j
  refine Submodule.subset_span ⟨i, (Pi.basisFun_apply ℝ (Fin n) _).symm ▸ rfl, ?_⟩
  simp only [Pi.norm_single, norm_one]
  exact ht

/-- Reindexed standard basis (each `e_j` occurs): approximates the filtration by minima of `ℤ^n` within `K ≥ 1`. -/
theorem approxMinima_std' {n N : ℕ} (σ : Fin N → Fin n) (hσ : Function.Surjective σ) {K : ℝ} (hK : 1 ≤ K) :
    ApproxMinima K (intLat n) (fun i : Fin N => (Pi.single (σ i) (1 : ℝ) : Fin n → ℝ)) := by
  intro t ht
  refine ⟨?_, vecSpan_le_lowSpan _ _ (fun i => single_mem_intLat (σ i)) t⟩
  refine Submodule.span_le.mpr ?_
  rintro x ⟨hxΛ, hxt⟩
  by_cases h1 : t < 1
  · have := intLat_small hxΛ (lt_of_le_of_lt hxt h1)
    simp [this]
  · have h1' : 1 ≤ t := not_lt.mp h1
    rw [vecSpan_std_top σ hσ (by nlinarith)]; trivial

lemma one_le_minK_content : 1 ≤ minK 1 1 1 8 1 := by
  unfold minK
  have h8 : (2:ℝ) ≤ ((8 : ℕ) : ℝ) * ((1 : ℕ) : ℝ) / 1 := by norm_num
  have h1 := Real.log_le_log (by norm_num) h8
  have h2 := Real.log_two_gt_d9
  rw [one_mul, one_mul, Real.one_le_sqrt]
  push_cast at h1 ⊢
  nlinarith


/-- Non-vacuity of `project_good` (and so of `thm21c_prob_min`): all hypotheses hold for `E = ℝ²`, `F = ℝ⁸`
(sup norms), `Λ = ℤ²`, `ΛF = ℤ⁸`, `η ≡ 1`, `C = 6`, `C' = β = δ = m = 1`, `ι` the inclusion into the first two
coordinates, `π` the restriction, and `v'` the standard basis of `ℝ⁸`; the conclusion is a real statement (the
output is a basis of `ℤ²` approximating its filtration by minima within `√8 log 8`-scale `4·6·√(2 log 2)`). -/
theorem project_good_content :
    ∃ (π : (Fin 8 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ)) (ι : (Fin 2 → ℝ) →ₗ[ℝ] (Fin 8 → ℝ)),
      (∀ x, π (ι x) = x) ∧ (∀ x, ‖π x‖ ≤ ‖x‖) ∧ (∀ x, ‖ι x‖ ≤ ‖x‖) ∧
      ∃ v : Fin (Module.finrank ℝ (Fin 2 → ℝ)) → (Fin 2 → ℝ), LinearIndependent ℝ v ∧
        (∀ j, v j ∈ intLat 2) ∧
        CoverProp (fun _ : Submodule ℤ (Fin 2 → ℝ) => (1 : ℝ))
          (4 * 6 * 1 * Real.sqrt (Module.finrank ℝ (Fin 2 → ℝ))) (intLat 2) v ∧
        ApproxMinima (minK (4 * 6) 1 1 (Module.finrank ℝ (Fin 2 → ℝ)) 1) (intLat 2) v := by
  let π : (Fin 8 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ) :=
    LinearMap.funLeft ℝ ℝ (fun i : Fin 2 => (Fin.castLE (by norm_num) i : Fin 8))
  let ι : (Fin 2 → ℝ) →ₗ[ℝ] (Fin 8 → ℝ) :=
    { toFun := fun x j => if h : (j : ℕ) < 2 then x ⟨j, h⟩ else 0
      map_add' := fun x y => by
        funext j
        by_cases h : (j : ℕ) < 2
        · simp only [Pi.add_apply, dif_pos h]
        · simp only [Pi.add_apply, dif_neg h, add_zero]
      map_smul' := fun a x => by
        funext j
        by_cases h : (j : ℕ) < 2
        · simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, dif_pos h]
        · simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, dif_neg h, mul_zero] }
  have hπι : ∀ x, π (ι x) = x := by
    intro x; funext i
    have hi : ((Fin.castLE (by norm_num : 2 ≤ 8) i : Fin 8) : ℕ) < 2 := by simpa using i.2
    show (if h : ((Fin.castLE (by norm_num : 2 ≤ 8) i : Fin 8) : ℕ) < 2 then
        x ⟨((Fin.castLE (by norm_num : 2 ≤ 8) i : Fin 8) : ℕ), h⟩ else 0) = x i
    rw [dif_pos hi]; rfl
  have hπ : ∀ x, ‖π x‖ ≤ ‖x‖ := by
    intro x
    refine (pi_norm_le_iff_of_nonneg (norm_nonneg x)).mpr fun i => ?_
    exact norm_le_pi_norm x _
  have hι : ∀ x, ‖ι x‖ ≤ ‖x‖ := by
    intro x
    refine (pi_norm_le_iff_of_nonneg (norm_nonneg x)).mpr fun j => ?_
    show ‖(if h : (j : ℕ) < 2 then x ⟨j, h⟩ else 0)‖ ≤ ‖x‖
    by_cases h : (j : ℕ) < 2
    · rw [dif_pos h]; exact norm_le_pi_norm x _
    · rw [dif_neg h]; simp
  refine ⟨π, ι, hπι, hπ, hι, ?_⟩
  have hF : Module.finrank ℝ (Fin 8 → ℝ) = 4 * Module.finrank ℝ (Fin 2 → ℝ) := by simp
  have h8 : 4 * Module.finrank ℝ (Fin 2 → ℝ) = 8 := by simp
  let σ : Fin (4 * Module.finrank ℝ (Fin 2 → ℝ)) → Fin 8 := Fin.cast h8
  have hσ : Function.Surjective σ := fun j => ⟨Fin.cast h8.symm j, by simp [σ]⟩
  let v' : Fin (4 * Module.finrank ℝ (Fin 2 → ℝ)) → (Fin 8 → ℝ) := fun i => Pi.single (σ i) (1 : ℝ)
  have hli : LinearIndependent ℝ v' := by
    have := (Pi.basisFun ℝ (Fin 8)).linearIndependent.comp σ (fun a b h => by simpa [σ] using h)
    convert this using 1
    funext i
    simp [v', Pi.basisFun_apply]
  have hK1 : 1 ≤ minK 1 1 1 (4 * Module.finrank ℝ (Fin 2 → ℝ)) 1 := by
    rw [h8]; exact one_le_minK_content
  refine project_good π ι hπι hπ hι (intLat 2) (intLat 8)
    (fun x hx j => ?_) (fun x hx i => ?_) (fun _ _ => (1 : ℝ)) (fun _ _ => (1 : ℝ))
    (fun _ _ _ => rfl) (fun _ _ _ _ => le_rfl) (fun _ _ => zero_le_one)
    (C := 6) (C' := 1) (β := 1) (δ := 1) (m := 1) one_pos (by norm_num) le_rfl one_pos le_rfl le_rfl
    (by simp) hF v' hli (fun i => single_mem_intLat _) (fun a b _ => by simp [v', Pi.norm_single]) ?_ ?_
  · show ∃ z : ℤ, (if h : (j : ℕ) < 2 then x ⟨j, h⟩ else 0) = z
    by_cases h : (j : ℕ) < 2
    · rw [dif_pos h]; exact hx _
    · exact ⟨0, by rw [dif_neg h]; simp⟩
  · exact hx _
  · intro L' _ _ x hx
    have hall : vecSpan v' (1 * (1 : ℝ) * Real.sqrt ((4 * Module.finrank ℝ (Fin 2 → ℝ) : ℕ)) * 1) = ⊤ := by
      refine vecSpan_std_top σ hσ ?_
      rw [h8]
      have : (1:ℝ) ≤ Real.sqrt ((8 : ℕ) : ℝ) := by
        rw [Real.one_le_sqrt]; norm_num
      linarith
    have : x ∈ vecSpan v' (1 * (1 : ℝ) * Real.sqrt ((4 * Module.finrank ℝ (Fin 2 → ℝ) : ℕ)) * 1) := by
      rw [hall]; trivial
    exact this
  · exact approxMinima_std' σ hσ hK1

end Content


/-! ## B. Cost model: binding of call-counting programs and polynomial bounds -/

section Cost
open CycG

/-- Sequential composition of oracle programs (run `p`, then `f` of its result, with the same oracle). -/
def Prog.bind {I O α β : Type} : Prog I O α → (α → Prog I O β) → Prog I O β
  | .ret a, f => f a
  | .tick k p, f => .tick k (Prog.bind p f)
  | .query i g, f => .query i (fun o => Prog.bind (g o) f)

/-- Cost of running a program against an oracle: own steps plus the steps charged by the oracle answers. -/
def Prog.cost {I O α : Type} (o : I → O × ℕ) (p : Prog I O α) : ℕ := (p.trace o).own + (p.trace o).osteps

theorem Prog.trace_bind {I O α β : Type} (o : I → O × ℕ) (p : Prog I O α) (f : α → Prog I O β) :
    ((Prog.bind p f).trace o).res = ((f (p.trace o).res).trace o).res ∧
    ((Prog.bind p f).trace o).qs = (p.trace o).qs ++ ((f (p.trace o).res).trace o).qs ∧
    ((Prog.bind p f).trace o).own = (p.trace o).own + ((f (p.trace o).res).trace o).own ∧
    ((Prog.bind p f).trace o).osteps = (p.trace o).osteps + ((f (p.trace o).res).trace o).osteps := by
  induction p with
  | ret a => simp [Prog.bind, Prog.trace]
  | tick k p ih =>
    obtain ⟨h1, h2, h3, h4⟩ := ih
    simp only [Prog.bind, Prog.trace, h1, h2, h3, h4]
    exact ⟨trivial, trivial, by ring, trivial⟩
  | query i g ih =>
    obtain ⟨h1, h2, h3, h4⟩ := ih (o i).1
    simp only [Prog.bind, Prog.trace, h1, h2, h3, h4]
    exact ⟨trivial, rfl, trivial, by ring⟩

/-- Costs add under sequential composition. -/
theorem Prog.cost_bind {I O α β : Type} (o : I → O × ℕ) (p : Prog I O α) (f : α → Prog I O β) :
    Prog.cost o (Prog.bind p f) = Prog.cost o p + Prog.cost o (f (p.trace o).res) := by
  obtain ⟨-, -, h3, h4⟩ := Prog.trace_bind o p f
  unfold Prog.cost
  rw [h3, h4]; ring

/-- Number of oracle calls adds up under sequential composition. -/
theorem Prog.qs_bind {I O α β : Type} (o : I → O × ℕ) (p : Prog I O α) (f : α → Prog I O β) :
    ((Prog.bind p f).trace o).qs.length = (p.trace o).qs.length + ((f (p.trace o).res).trace o).qs.length := by
  rw [(Prog.trace_bind o p f).2.1]; simp

/-- A polynomial bound `f s ≤ c (s+1)^e`. -/
def PolyBd (f : ℕ → ℕ) : Prop := ∃ c e : ℕ, ∀ s, f s ≤ c * (s + 1) ^ e

theorem PolyBd.add {f g : ℕ → ℕ} (hf : PolyBd f) (hg : PolyBd g) : PolyBd (fun s => f s + g s) := by
  obtain ⟨c, e, h⟩ := hf; obtain ⟨c', e', h'⟩ := hg
  refine ⟨c + c', max e e', fun s => ?_⟩
  have h1 : (s + 1) ^ e ≤ (s + 1) ^ max e e' := Nat.pow_le_pow_right (by omega) (le_max_left _ _)
  have h2 : (s + 1) ^ e' ≤ (s + 1) ^ max e e' := Nat.pow_le_pow_right (by omega) (le_max_right _ _)
  calc f s + g s ≤ c * (s + 1) ^ e + c' * (s + 1) ^ e' := Nat.add_le_add (h s) (h' s)
    _ ≤ c * (s + 1) ^ max e e' + c' * (s + 1) ^ max e e' :=
        Nat.add_le_add (Nat.mul_le_mul_left _ h1) (Nat.mul_le_mul_left _ h2)
    _ = (c + c') * (s + 1) ^ max e e' := by ring

theorem PolyBd.mul {f g : ℕ → ℕ} (hf : PolyBd f) (hg : PolyBd g) : PolyBd (fun s => f s * g s) := by
  obtain ⟨c, e, h⟩ := hf; obtain ⟨c', e', h'⟩ := hg
  refine ⟨c * c', e + e', fun s => ?_⟩
  calc f s * g s ≤ (c * (s + 1) ^ e) * (c' * (s + 1) ^ e') := Nat.mul_le_mul (h s) (h' s)
    _ = c * c' * (s + 1) ^ (e + e') := by ring

theorem PolyBd.const (a : ℕ) : PolyBd (fun _ => a) := ⟨a, 0, fun s => by simp⟩

theorem PolyBd.id : PolyBd (fun s => s) := ⟨1, 1, fun s => by simp⟩

/-- Composition: a polynomial of a polynomial is a polynomial. -/
theorem PolyBd.comp {f g : ℕ → ℕ} (hf : PolyBd f) (hg : PolyBd g) : PolyBd (fun s => f (g s)) := by
  obtain ⟨c, e, h⟩ := hf; obtain ⟨c', e', h'⟩ := hg
  refine ⟨c * (c' + 1) ^ e, e' * e, fun s => ?_⟩
  have h1 : g s + 1 ≤ (c' + 1) * (s + 1) ^ e' := by
    have := h' s
    have h2 : 1 ≤ (s + 1) ^ e' := Nat.one_le_pow _ _ (by omega)
    nlinarith
  calc f (g s) ≤ c * (g s + 1) ^ e := h _
    _ ≤ c * ((c' + 1) * (s + 1) ^ e') ^ e := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h1 e)
    _ = c * (c' + 1) ^ e * (s + 1) ^ (e' * e) := by rw [mul_pow, ← pow_mul]; ring


/-! ### B1. Step 4 of Theorem 21(a): the number of draws is polynomial -/

/-- `e^{4w} ≤ e^4 c^6` for `w ≤ log₂ c + 1` (`4/ln 2 < 6`). -/
lemma exp_four_w_le {w c : ℝ} (hc : 1 ≤ c) (hw : w ≤ Real.logb 2 c + 1) :
    Real.exp (4 * w) ≤ Real.exp 4 * c ^ 6 := by
  have hc0 : 0 < c := by linarith
  have hlc : 0 ≤ Real.log c := Real.log_nonneg hc
  have hl2 : (2:ℝ) / 3 ≤ Real.log 2 := by have := Real.log_two_gt_d9; linarith
  have hl2p : 0 < Real.log 2 := by linarith
  have h1 : 4 * Real.logb 2 c ≤ 6 * Real.log c := by
    rw [Real.logb, mul_div_assoc', div_le_iff₀ hl2p]
    nlinarith
  calc Real.exp (4 * w) ≤ Real.exp (4 + 6 * Real.log c) := Real.exp_le_exp.mpr (by linarith)
    _ = Real.exp 4 * c ^ 6 := by
      rw [Real.exp_add, ← Real.exp_log hc0, ← Real.exp_nat_mul, Real.exp_log hc0]
      norm_num

/-- The number of draws `T = 2 C e^{4w} ln^{1/2}(2q) (nd + ln(m/δ))` of Step 4 is at most
`2 C e^4 (2n²)^6 (ln(2q) + 1) (nd + ln(m/δ))`, a polynomial in `n`, `nd`, `ln q` and `ln(m/δ)`, when
`w ≤ log₂ c + 1`, `c ≤ 2n²` (so `e^{4w} ≤ e^4 c^6` and `ln^{1/2} x ≤ x + 1`). -/
theorem draws_poly {C q δ w c : ℝ} {n m nd : ℕ} (hC : 0 ≤ C) (hc1 : 1 ≤ c) (hcn : c ≤ 2 * (n : ℝ) ^ 2)
    (hw : w ≤ Real.logb 2 c + 1) (hq : 2 ≤ q) (hm : 1 ≤ m) (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    2 * C * Real.exp (4 * w) * Real.sqrt (Real.log (2 * q)) * (nd + Real.log (m / δ)) ≤
      2 * C * Real.exp 4 * (2 * (n : ℝ) ^ 2) ^ 6 * (Real.log (2 * q) + 1) * (nd + Real.log (m / δ)) := by
  have hlog : 0 ≤ Real.log (m / δ) := by
    apply Real.log_nonneg
    rw [le_div_iff₀ hδ]
    have : (1:ℝ) ≤ m := by exact_mod_cast hm
    linarith
  have hnd : (0:ℝ) ≤ nd + Real.log (m / δ) := by positivity
  have hL : 0 ≤ Real.log (2 * q) := Real.log_nonneg (by linarith)
  have hs : Real.sqrt (Real.log (2 * q)) ≤ Real.log (2 * q) + 1 := by
    have := Real.sq_sqrt hL
    nlinarith [Real.sqrt_nonneg (Real.log (2 * q))]
  have he := exp_four_w_le hc1 hw
  have hc6 : c ^ 6 ≤ (2 * (n : ℝ) ^ 2) ^ 6 := pow_le_pow_left₀ (by linarith) hcn 6
  have he4 : Real.exp (4 * w) ≤ Real.exp 4 * (2 * (n : ℝ) ^ 2) ^ 6 :=
    he.trans (mul_le_mul_of_nonneg_left hc6 (Real.exp_pos 4).le)
  have hsq0 := Real.sqrt_nonneg (Real.log (2 * q))
  calc 2 * C * Real.exp (4 * w) * Real.sqrt (Real.log (2 * q)) * (nd + Real.log (m / δ))
      ≤ 2 * C * (Real.exp 4 * (2 * (n : ℝ) ^ 2) ^ 6) * (Real.log (2 * q) + 1) * (nd + Real.log (m / δ)) := by
        gcongr
    _ = _ := by ring


/-! ### B2. Lemma 25 and Theorem 21(c): bit lengths of the four-copies embedding -/

/-- Hadamard-type bound: an integer `N × N` matrix with entries of absolute value at most `2^b` has
determinant of absolute value at most `2^(N (N + b))`. -/
theorem det_bits {N b : ℕ} (A : Matrix (Fin N) (Fin N) ℤ) (hA : ∀ i j, |A i j| ≤ 2 ^ b) :
    |A.det| ≤ 2 ^ (N * (N + b)) := by
  have h := Matrix.det_le (abv := AbsoluteValue.abs) (A := A) (x := (2 : ℤ) ^ b) hA
  simp only [Fintype.card_fin, nsmul_eq_mul] at h
  have h1 : (N.factorial : ℤ) ≤ 2 ^ (N * N) := by
    have h2 : N.factorial ≤ N ^ N := Nat.factorial_le_pow N
    have h3 : N ≤ 2 ^ N := (Nat.lt_two_pow_self).le
    have h4 : N ^ N ≤ (2 ^ N) ^ N := Nat.pow_le_pow_left h3 N
    have : N.factorial ≤ 2 ^ (N * N) := by rw [pow_mul]; exact h2.trans h4
    exact_mod_cast this
  calc |A.det| = AbsoluteValue.abs A.det := rfl
    _ ≤ (N.factorial : ℤ) * ((2 : ℤ) ^ b) ^ N := h
    _ ≤ 2 ^ (N * N) * ((2 : ℤ) ^ b) ^ N := by gcongr
    _ = 2 ^ (N * (N + b)) := by rw [← pow_mul, ← pow_add]; ring_nf

/-- `q = u / v` with `|u|, |v| ≤ 2^B`: a rational number of bit length at most `B` in numerator and denominator. -/
def QRep (B : ℕ) (q : ℚ) : Prop :=
  ∃ u v : ℤ, v ≠ 0 ∧ |u| ≤ 2 ^ B ∧ |v| ≤ 2 ^ B ∧ q = u / v

theorem QRep.mul {B B' : ℕ} {q r : ℚ} (hq : QRep B q) (hr : QRep B' r) : QRep (B + B') (q * r) := by
  obtain ⟨u, v, hv, hu, hvb, rfl⟩ := hq
  obtain ⟨u', v', hv', hu', hvb', rfl⟩ := hr
  refine ⟨u * u', v * v', mul_ne_zero hv hv', ?_, ?_, ?_⟩
  · rw [abs_mul, pow_add]; exact mul_le_mul hu hu' (abs_nonneg _) (by positivity)
  · rw [abs_mul, pow_add]; exact mul_le_mul hvb hvb' (abs_nonneg _) (by positivity)
  · push_cast; field_simp

theorem QRep.mono {B B' : ℕ} {q : ℚ} (h : QRep B q) (hB : B ≤ B') : QRep B' q := by
  obtain ⟨u, v, hv, hu, hvb, rfl⟩ := h
  have : (2 : ℤ) ^ B ≤ 2 ^ B' := pow_le_pow_right₀ (by norm_num) hB
  exact ⟨u, v, hv, hu.trans this, hvb.trans this, rfl⟩

/-- Cramer/Gram–Schmidt (classical, hypothesis): an entry of `U` and of `D` in `G = Uᵀ D U` is a quotient of
determinants of integer matrices of size at most `N` with entries at most `2^b` in absolute value (`G0 = d G`
has entries at most `2^b`, and `D_ii = det G0_i / (d det G0_{i-1})`).  The size of those determinants is then
bounded by `det_bits` (ours). -/
theorem ldl_entry_bits {N b : ℕ} {i j : ℕ} (hi : i ≤ N) (hj : j ≤ N)
    (A : Matrix (Fin i) (Fin i) ℤ) (A' : Matrix (Fin j) (Fin j) ℤ)
    (hA : ∀ r s, |A r s| ≤ 2 ^ b) (hA' : ∀ r s, |A' r s| ≤ 2 ^ b) (hv : A'.det ≠ 0) :
    QRep (N * (N + b)) ((A.det : ℚ) / (A'.det : ℚ)) := by
  refine ⟨A.det, A'.det, hv, ?_, ?_, rfl⟩
  · refine (det_bits A hA).trans (pow_le_pow_right₀ (by norm_num) ?_)
    exact Nat.mul_le_mul hi (by omega)
  · refine (det_bits A' hA').trans (pow_le_pow_right₀ (by norm_num) ?_)
    exact Nat.mul_le_mul hj (by omega)

/-- Four-squares: if `x₁² + x₂² + x₃² + x₄² = a b` then `|x_k| ≤ a b`. -/
theorem quat_bound {x₁ x₂ x₃ x₄ : ℤ} {P : ℕ} (h : x₁ ^ 2 + x₂ ^ 2 + x₃ ^ 2 + x₄ ^ 2 = P) :
    |x₁| ≤ P ∧ |x₂| ≤ P ∧ |x₃| ≤ P ∧ |x₄| ≤ P := by
  have hP : (0:ℤ) ≤ P := by positivity
  have key : ∀ x : ℤ, x ^ 2 ≤ P → |x| ≤ P := by
    intro x hx
    have hx1 : |x| ≤ x ^ 2 ∨ x = 0 := by
      by_cases h0 : x = 0
      · exact Or.inr h0
      · left
        have : 1 ≤ |x| := Int.one_le_abs h0
        nlinarith [sq_abs x]
    rcases hx1 with h1 | h1
    · exact h1.trans hx
    · simp [h1, hP]
  refine ⟨key _ ?_, key _ ?_, key _ ?_, key _ ?_⟩ <;> nlinarith [sq_nonneg x₁, sq_nonneg x₂, sq_nonneg x₃, sq_nonneg x₄]

/-- The entries of `S` (Lemma 25) are `U_il · (± x_k / b)` with `D_ii = a/b`, `ab = Σ x_k²`, `a, b ≤ 2^{BD}`:
if `U_il` has bit length `BU` and `D_ii` is given by `a, b ≤ 2^{BD}` then every such entry has bit length at
most `BU + 2 BD` (numerator and denominator). -/
theorem lemma25_entry_bits {BU BD : ℕ} {u : ℚ} (hu : QRep BU u) {a b x₁ x₂ x₃ x₄ : ℕ} (hb : 0 < b)
    (ha : a ≤ 2 ^ BD) (hbb : b ≤ 2 ^ BD) (hx : (x₁ : ℤ) ^ 2 + x₂ ^ 2 + x₃ ^ 2 + x₄ ^ 2 = a * b) :
    QRep (BU + 2 * BD) (u * ((x₁ : ℚ) / b)) ∧ QRep (BU + 2 * BD) (u * ((x₂ : ℚ) / b)) ∧
    QRep (BU + 2 * BD) (u * ((x₃ : ℚ) / b)) ∧ QRep (BU + 2 * BD) (u * ((x₄ : ℚ) / b)) := by
  have hab : ((a * b : ℕ) : ℤ) ≤ 2 ^ (2 * BD) := by
    push_cast
    calc (a : ℤ) * b ≤ 2 ^ BD * 2 ^ BD := mul_le_mul (by exact_mod_cast ha) (by exact_mod_cast hbb) (by positivity) (by positivity)
      _ = 2 ^ (2 * BD) := by rw [← pow_add]; ring_nf
  have hx' : (x₁ : ℤ) ^ 2 + x₂ ^ 2 + x₃ ^ 2 + x₄ ^ 2 = ((a * b : ℕ) : ℤ) := by rw [hx]; push_cast; ring
  obtain ⟨h1, h2, h3, h4⟩ := quat_bound hx'
  have hb2 : (b : ℤ) ≤ 2 ^ (2 * BD) := by
    have : (b : ℤ) ≤ 2 ^ BD := by exact_mod_cast hbb
    exact this.trans (pow_le_pow_right₀ (by norm_num) (by omega))
  have mk : ∀ x : ℕ, |(x : ℤ)| ≤ ((a * b : ℕ) : ℤ) → QRep (BU + 2 * BD) (u * ((x : ℚ) / b)) := by
    intro x hxa
    have : QRep (2 * BD) ((x : ℚ) / b) := by
      refine ⟨x, b, by exact_mod_cast hb.ne', hxa.trans hab, by rw [abs_of_nonneg (by positivity)]; exact hb2, by push_cast; rfl⟩
    exact hu.mul this
  have e : ∀ x : ℕ, |(x : ℤ)| = ((x : ℕ) : ℤ) := fun x => abs_of_nonneg (by positivity)
  refine ⟨mk _ ?_, mk _ ?_, mk _ ?_, mk _ ?_⟩
  · simpa using h1
  · simpa using h2
  · simpa using h3
  · simpa using h4


/-- Lemma 25, bit lengths: with `U_il` a quotient of minors (`ldl_entry_bits`, bit length `N(N+b)`) and
`D_ii = a/b'` with `a = det G0_i ≤ 2^{N(N+b)}`, `b' = d det G0_{i-1} ≤ 2^{N(N+b)+b}`, every entry of `S` has
numerator and denominator of at most `3 N (N+b) + 2 b` bits. -/
theorem lemma25_S_bits {N b : ℕ} {u : ℚ} (hu : QRep (N * (N + b)) u) {a b' x₁ x₂ x₃ x₄ : ℕ} (hb : 0 < b')
    (ha : a ≤ 2 ^ (N * (N + b) + b)) (hbb : b' ≤ 2 ^ (N * (N + b) + b))
    (hx : (x₁ : ℤ) ^ 2 + x₂ ^ 2 + x₃ ^ 2 + x₄ ^ 2 = a * b') :
    QRep (3 * N * (N + b) + 2 * b) (u * ((x₁ : ℚ) / b')) ∧ QRep (3 * N * (N + b) + 2 * b) (u * ((x₂ : ℚ) / b')) ∧
    QRep (3 * N * (N + b) + 2 * b) (u * ((x₃ : ℚ) / b')) ∧ QRep (3 * N * (N + b) + 2 * b) (u * ((x₄ : ℚ) / b')) := by
  obtain ⟨h1, h2, h3, h4⟩ := lemma25_entry_bits hu hb ha hbb hx
  have e : N * (N + b) + 2 * (N * (N + b) + b) = 3 * N * (N + b) + 2 * b := by ring
  rw [e] at h1 h2 h3 h4
  exact ⟨h1, h2, h3, h4⟩

/-! ### B3. Running time of Theorem 21(c) -/

section Thm21Cost
open CycG

variable {Q O InstA OutA InstC OutC : Type}

/-- **Cited hypothesis** (the running-time claim of [7, Theorem 10.2] with the changes 1 to 6): for every
oracle that answers each query of the `MSIS` oracle at unit cost, the algorithm `run x` (a program with oracle
calls, `CycG.Prog`) has total cost (own steps plus one step per oracle call) at most `c (|x| + par x + 1)^e`,
where `|x|` is the bit length of the input and `par x = m + ⌈1/δ⌉`. -/
def Thm21aCost (cA eA : ℕ) (size par : InstA → ℕ) (run : InstA → Prog Q O OutA) : Prop :=
  ∀ (x : InstA) (o : Q → O × ℕ), (∀ y, (o y).2 ≤ 1) →
    Prog.cost o (run x) ≤ cA * (size x + par x + 1) ^ eA

/-- The program of Theorem 21(c): compute `S` (Lemma 25, cost `samp x`), run the algorithm (a) on the
embedded lattice `S ℤ^{4nd}` with the oracle for `MSIS_{4d}`, project the output (cost `proj x`). -/
def progC (embed : InstC → InstA) (run : InstA → Prog Q O OutA) (samp proj : InstC → ℕ)
    (post : InstC → OutA → OutC) (x : InstC) : Prog Q O OutC :=
  .tick (samp x) (Prog.bind (run (embed x)) (fun r => .tick (proj x) (.ret (post x r))))

theorem cost_progC (o : Q → O × ℕ) (embed : InstC → InstA) (run : InstA → Prog Q O OutA)
    (samp proj : InstC → ℕ) (post : InstC → OutA → OutC) (x : InstC) :
    Prog.cost o (progC embed run samp proj post x) = samp x + Prog.cost o (run (embed x)) + proj x := by
  obtain ⟨-, -, h3, h4⟩ := Prog.trace_bind o (run (embed x)) (fun r => .tick (proj x) (.ret (post x r)))
  simp only [Prog.cost, progC, Prog.trace]
  rw [h3, h4]
  simp [Prog.trace]
  ring

/-- Explicit total bound of Theorem 21(c). -/
def costBoundC (cs es cA eA ce ee cp ep : ℕ) (s : ℕ) : ℕ :=
  cs * (s + 1) ^ es + cA * (ce * (s + 1) ^ ee + s + 1) ^ eA + cp * (s + 1) ^ ep

/-- **Theorem 21(c), running time.**  Let `s x = |x| + par x` for the input of (c).  Assume the cited cost of
(a) (`Thm21aCost`), that the embedded instance has bit length at most `ce (s+1)^ee` (Lemma 25, bit lengths,
`lemma25_S_bits`) with the same `m, 1/δ`, and that computing `S` and projecting cost at most
`cs (s+1)^es` and `cp (s+1)^ep` (the sampler: `sampler_cost_poly`).  Then the total cost of (c) against a
unit-cost oracle is at most `costBoundC ...`, a polynomial in `s`. -/
theorem thm21c_cost {cA eA cs es ce ee cp ep : ℕ} (sizeA parA : InstA → ℕ) (sizeC parC : InstC → ℕ)
    (embed : InstC → InstA) (run : InstA → Prog Q O OutA) (samp proj : InstC → ℕ)
    (post : InstC → OutA → OutC) (hA : Thm21aCost cA eA sizeA parA run)
    (hsize : ∀ x, sizeA (embed x) ≤ ce * (sizeC x + parC x + 1) ^ ee) (hpar : ∀ x, parA (embed x) ≤ parC x)
    (hs : ∀ x, samp x ≤ cs * (sizeC x + parC x + 1) ^ es) (hp : ∀ x, proj x ≤ cp * (sizeC x + parC x + 1) ^ ep)
    (x : InstC) (o : Q → O × ℕ) (ho : ∀ y, (o y).2 ≤ 1) :
    Prog.cost o (progC embed run samp proj post x) ≤ costBoundC cs es cA eA ce ee cp ep (sizeC x + parC x) := by
  rw [cost_progC]
  have h1 := hA (embed x) o ho
  have h2 : cA * (sizeA (embed x) + parA (embed x) + 1) ^ eA ≤
      cA * (ce * (sizeC x + parC x + 1) ^ ee + (sizeC x + parC x) + 1) ^ eA := by
    refine Nat.mul_le_mul_left _ (Nat.pow_le_pow_left ?_ _)
    have := hsize x; have := hpar x; omega
  unfold costBoundC
  have := hs x; have := hp x
  omega

theorem costBoundC_poly (cs es cA eA ce ee cp ep : ℕ) : PolyBd (costBoundC cs es cA eA ce ee cp ep) := by
  have hpb : ∀ c e : ℕ, PolyBd (fun s => c * (s + 1) ^ e) := fun c e => ⟨c, e, fun s => le_rfl⟩
  have h1 : PolyBd (fun s => ce * (s + 1) ^ ee + s) := (hpb ce ee).add PolyBd.id
  have h2 := (hpb cA eA).comp h1
  exact (((hpb cs es).add h2).add (hpb cp ep))


/-- Cost of the sampler of Lemma 25: for each of the `N` entries of `D`, up to `2N + 1` trials of the algorithm
of [8], each stopped after twice its expected time `T` (so each trial costs at most `2T`). -/
def samplerCost (N T : ℕ) : ℕ := N * ((2 * N + 1) * (2 * T))

/-- The sampler cost is polynomial: `N ≤ s`, `T ≤ ct (s+1)^et` give `samplerCost N T ≤ 4 ct (s+1)^(et+2)`. -/
theorem sampler_cost_le {N T s ct et : ℕ} (hN : N ≤ s) (hT : T ≤ ct * (s + 1) ^ et) :
    samplerCost N T ≤ 4 * ct * (s + 1) ^ (et + 2) := by
  unfold samplerCost
  calc N * ((2 * N + 1) * (2 * T)) ≤ (s + 1) * ((2 * (s + 1)) * (2 * (ct * (s + 1) ^ et))) := by
        gcongr <;> omega
    _ = 4 * ct * (s + 1) ^ (et + 2) := by ring

theorem cost_tick {I O α : Type} (o : I → O × ℕ) (k : ℕ) (p : Prog I O α) :
    Prog.cost o (.tick k p) = k + Prog.cost o p := by
  simp [Prog.cost, Prog.trace]; ring

theorem cost_ret {I O α : Type} (o : I → O × ℕ) (a : α) : Prog.cost o (.ret a : Prog I O α) = 0 := by
  simp [Prog.cost, Prog.trace]

/-- Non-vacuity of `thm21c_cost`: an algorithm (a) of cost `x` (hypothesis `Thm21aCost 1 1` holds), identity
embedding, free sampler and projection; the total cost is exactly `x`, within the bound `2 s + 2`. -/
theorem thm21c_cost_content :
    Thm21aCost (Q := Unit) (O := Unit) 1 1 (id : ℕ → ℕ) (fun _ => 0) (fun x => (.tick x (.ret x) : Prog Unit Unit ℕ)) ∧
    ∀ (x : ℕ) (o : Unit → Unit × ℕ), Prog.cost o (progC (id : ℕ → ℕ) (fun x => (.tick x (.ret x) : Prog Unit Unit ℕ))
        (fun _ => 0) (fun _ => 0) (fun _ r => r) x) = x := by
  refine ⟨fun x o _ => ?_, fun x o => ?_⟩
  · simp [cost_tick, cost_ret]
  · rw [cost_progC]; simp [cost_tick, cost_ret]

/-- The conclusion of `thm21c_cost` fails without the cost hypothesis on (a): the program of cost `3(x+1)`
violates `Thm21aCost 1 1`, and at `x = 0` its total cost `3` exceeds the bound `costBoundC 0 0 1 1 1 1 0 0 0 = 2`. -/
theorem thm21c_cost_fails :
    ¬ Thm21aCost (Q := Unit) (O := Unit) 1 1 (id : ℕ → ℕ) (fun _ => 0)
        (fun x => (.tick (3 * (x + 1)) (.ret x) : Prog Unit Unit ℕ)) ∧
    ∃ o : Unit → Unit × ℕ, ¬ Prog.cost o (progC (id : ℕ → ℕ)
        (fun x => (.tick (3 * (x + 1)) (.ret x) : Prog Unit Unit ℕ))
        (fun _ => 0) (fun _ => 0) (fun _ r => r) 0) ≤ costBoundC 0 0 1 1 1 1 0 0 (0 + 0) := by
  constructor
  · intro h
    have := h 0 (fun _ => ((), 0)) (fun _ => by simp)
    simp [cost_tick, cost_ret] at this
  · refine ⟨fun _ => ((), 0), ?_⟩
    rw [cost_progC]
    simp [cost_tick, cost_ret, costBoundC]

end Thm21Cost


/-! ### B4. Theorem 1 (conductor `2^a m`): bit length of the restricted instance and the step bound -/

/-- Entries of a power of an integer matrix: if all entries of `A` are at most `B` in absolute value, those of
`A^j` are at most `(N B)^j`. -/
theorem matpow_entry_le {N : ℕ} (A : Matrix (Fin N) (Fin N) ℤ) {B : ℤ} (hB : 0 ≤ B)
    (hA : ∀ i j, |A i j| ≤ B) (j : ℕ) : ∀ r s, |(A ^ j) r s| ≤ ((N : ℤ) * B) ^ j := by
  induction j with
  | zero =>
    intro r s
    by_cases h : r = s
    · subst h; simp
    · simp [Matrix.one_apply, h]
  | succ j ih =>
    intro r s
    rw [pow_succ, Matrix.mul_apply]
    calc |∑ t, (A ^ j) r t * A t s| ≤ ∑ t, |(A ^ j) r t * A t s| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _t : Fin N, ((N : ℤ) * B) ^ j * B := by
          refine Finset.sum_le_sum fun t _ => ?_
          rw [abs_mul]
          exact mul_le_mul (ih r t) (hA t s) (abs_nonneg _) (by positivity)
      _ = ((N : ℤ) * B) ^ (j + 1) := by simp [pow_succ]; ring

/-- **Bit length of the restricted instance (Theorem 1, Lemma 1).**  If the entries of the matrix of `ζ` are at
most `2^b` in absolute value, those of `ζ^m` are at most `2^(m (N + b))`: the matrix of the isometry `ζ^m`
(for the module lattice of conductor `2^a` of Lemma 1) has polynomial bit length when `m ≤ c ≤ 2 n²`. -/
theorem restrict_bits {N b : ℕ} (Z : Matrix (Fin N) (Fin N) ℤ) (hZ : ∀ i j, |Z i j| ≤ 2 ^ b) (m : ℕ) :
    ∀ r s, |(Z ^ m) r s| ≤ 2 ^ (m * (N + b)) := by
  intro r s
  refine (matpow_entry_le Z (by positivity) hZ m r s).trans ?_
  have h1 : (N : ℤ) ≤ 2 ^ N := by exact_mod_cast (Nat.lt_two_pow_self (n := N)).le
  calc ((N : ℤ) * 2 ^ b) ^ m ≤ (2 ^ N * 2 ^ b) ^ m := by gcongr
    _ = 2 ^ (m * (N + b)) := by rw [← pow_add, ← pow_mul]; ring_nf

/-- **Theorem 1, number of steps.**  Let `n' ≤ n` (`n' = 2^{a-1}`, `n = φ(2^a m)`), `k'` the rank over the power-of-two
ring, and let `S` satisfy the cited cost bound of [1, Theorem A] (`CycB.ThmAOracleCost`).  Then with
`m* = mStar C n' k' 2` (ring degree `n'`, rank `k'`, `r = 2`) the number of steps is at most
`2^{2 C' log₂² m*} β^{C'}`; `m*(n') ≤ m*(n)`; and if `k' + 2 ≤ (ln 2n)^A` with `ln 2n ≥ 1` it is at most
`2^{18 C' C² (ln 2n)^{8A+2}} β^{C'}`, quasi-polynomial in `n`. -/
theorem theorem1_steps (C A : ℕ) (C' : ℝ) (n n' k' β : ℕ) (hn' : 1 ≤ n') (hnn : n' ≤ n) (hC : 1 ≤ C) (hC' : 0 ≤ C')
    (S : ℕ → ℕ → ℕ → ℝ) (hA : CycB.ThmAOracleCost C' S) (hβ : 1 ≤ β)
    (hΛ : 1 ≤ Real.log (2 * n)) (hK : ((k' + 2 : ℕ) : ℝ) ≤ Real.log (2 * n) ^ A) :
    S n' (CycB.mStar C n' k' 2) β ≤
      (2 : ℝ) ^ (2 * C' * (Real.logb 2 (CycB.mStar C n' k' 2)) ^ 2) * (β : ℝ) ^ C' ∧
    CycB.mStar C n' k' 2 ≤ CycB.mStar C n k' 2 ∧
    S n' (CycB.mStar C n' k' 2) β ≤
      (2 : ℝ) ^ (18 * C' * (C : ℝ) ^ 2 * Real.log (2 * n) ^ (8 * A + 2)) * (β : ℝ) ^ C' := by
  have h3 := CycB.theorem3 C n' k' 2 β C' hC' S hA hn' hC (by omega) hβ
  have hmono : CycB.mStar C n' k' 2 ≤ CycB.mStar C n k' 2 := by
    unfold CycB.mStar
    exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by omega) _)
  have hn1 : 1 ≤ n := hn'.trans hnn
  have hlog : Real.log (CycB.mStar C n' k' 2) ≤ 2 * C * Real.log (2 * n) ^ (4 * A + 1) := by
    refine (Real.log_le_log (by exact_mod_cast CycB.mStar_pos C n' k' 2 hn') (by exact_mod_cast hmono : (CycB.mStar C n' k' 2 : ℝ) ≤ CycB.mStar C n k' 2)).trans ?_
    exact CycB.quasi_forward C n k' 2 A hn1 hΛ (by simpa using hK)
  have hpos : 0 < (CycB.mStar C n' k' 2 : ℝ) := by exact_mod_cast CycB.mStar_pos C n' k' 2 hn'
  have hl2 : (2:ℝ) / 3 ≤ Real.log 2 := by have := Real.log_two_gt_d9; linarith
  have hlb : Real.logb 2 (CycB.mStar C n' k' 2) ≤ 3 * C * Real.log (2 * n) ^ (4 * A + 1) := by
    rw [Real.logb, div_le_iff₀ (by linarith)]
    have h0 : 0 ≤ (C : ℝ) * Real.log (2 * n) ^ (4 * A + 1) := by positivity
    nlinarith
  have hlb0 : 0 ≤ Real.logb 2 (CycB.mStar C n' k' 2) := by
    apply Real.logb_nonneg (by norm_num)
    exact_mod_cast (by have := CycB.two_n_le_mStar C n' k' 2 hn' hC (by omega); omega : 1 ≤ CycB.mStar C n' k' 2)
  refine ⟨h3.2.2.2, hmono, h3.2.2.2.trans ?_⟩
  have hb0 : (0:ℝ) ≤ (β : ℝ) ^ C' := by positivity
  refine mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_) hb0
  have e : (3 * C * Real.log (2 * n) ^ (4 * A + 1)) ^ 2 = 9 * (C : ℝ) ^ 2 * Real.log (2 * n) ^ (8 * A + 2) := by
    rw [mul_pow, mul_pow, ← pow_mul]; ring_nf
  have := pow_le_pow_left₀ hlb0 hlb 2
  rw [e] at this
  nlinarith


/-! ### Content lemmas for Part B -/

/-- `draws_poly` is not vacuous: its hypotheses hold (`C = 3`, `q = 2`, `δ = 1`, `w = 2`, `c = 2`, `n = 1`,
`m = 1`, `nd = 2`). -/
theorem draws_poly_content :
    2 * (3:ℝ) * Real.exp (4 * 2) * Real.sqrt (Real.log (2 * 2)) * ((2:ℕ) + Real.log ((1:ℕ) / 1)) ≤
      2 * 3 * Real.exp 4 * (2 * ((1:ℕ) : ℝ) ^ 2) ^ 6 * (Real.log (2 * 2) + 1) * ((2:ℕ) + Real.log ((1:ℕ) / 1)) :=
  draws_poly (c := 2) (n := 1) (m := 1) (nd := 2) (by norm_num) (by norm_num) (by norm_num)
    (by simp [Real.logb_self_eq_one]; norm_num) (by norm_num) le_rfl one_pos le_rfl

/-- The hypothesis `w ≤ log₂ c + 1` of `exp_four_w_le` is needed: for `w = 10`, `c = 1` the conclusion fails. -/
theorem exp_four_w_le_fails : ¬ Real.exp (4 * 10) ≤ Real.exp 4 * (1:ℝ) ^ 6 := by
  rw [one_pow, mul_one, not_le]
  exact Real.exp_lt_exp.mpr (by norm_num)

/-- `theorem1_steps` is not vacuous: `S = 0` satisfies the cited cost bound and the quasi-polynomial bound
holds (`C = C' = 1`, `n = n' = 2`, `k' = 1`, `A = 4`: `3 ≤ (ln 4)^4`). -/
theorem theorem1_steps_content :
    ∃ S : ℕ → ℕ → ℕ → ℝ, CycB.ThmAOracleCost 1 S ∧
      S 2 (CycB.mStar 1 2 1 2) 1 ≤ (2 : ℝ) ^ (18 * (1:ℝ) * ((1:ℕ) : ℝ) ^ 2 * Real.log (2 * (2:ℕ)) ^ (8 * 4 + 2)) *
        ((1:ℕ) : ℝ) ^ (1:ℝ) := by
  refine ⟨fun _ _ _ => 0, CycB.theorem3_content.1, ?_⟩
  simp only [le_refl]
  positivity

/-- The cited cost bound is needed in `theorem1_steps`: with `C' = 0` (bound `1`) the oracle cost `S = 5` violates
it, and the step bound `5 ≤ 2^0 β^0 = 1` fails. -/
theorem theorem1_steps_needs_cost :
    ¬ CycB.ThmAOracleCost 0 (fun _ _ _ => 5) ∧
    ¬ ((fun (_ _ _ : ℕ) => (5:ℝ)) 1 (CycB.mStar 1 1 0 2) 1 ≤
        (2 : ℝ) ^ (2 * (0:ℝ) * (Real.logb 2 (CycB.mStar 1 1 0 2)) ^ 2) * ((1:ℕ) : ℝ) ^ (0:ℝ)) := by
  constructor
  · intro h
    have := h 1 2 1 le_rfl le_rfl le_rfl
    simp at this
  · simp

/-- `restrict_bits` is not vacuous and the growth is real: `Z = [[2,1],[0,2]]` has entries at most `2^2`, and
`(Z^3)_{01} = 12 ≤ 2^(3 (2 + 2))`. -/
theorem restrict_bits_content :
    ∃ Z : Matrix (Fin 2) (Fin 2) ℤ, (∀ i j, |Z i j| ≤ 2 ^ 2) ∧ (Z ^ 3) 0 1 = 12 ∧ |(Z ^ 3) 0 1| ≤ 2 ^ (3 * (2 + 2)) := by
  refine ⟨!![2, 1; 0, 2], ?_, ?_, ?_⟩
  · intro i j; fin_cases i <;> fin_cases j <;> norm_num
  · simp [pow_succ, Matrix.mul_apply, Fin.sum_univ_two]
  · simp [pow_succ, Matrix.mul_apply, Fin.sum_univ_two]

end Cost

end CycJ

#print axioms CycJ.approxMinima_card
#print axioms CycJ.approx_project
#print axioms CycJ.cover_of_select
#print axioms CycJ.minK_mono
#print axioms CycJ.project_good
#print axioms CycJ.thm21c_prob_min
#print axioms CycJ.approxMinima_std'
#print axioms CycJ.approxMinima_fails
#print axioms CycJ.project_good_content
#print axioms CycJ.Prog.trace_bind
#print axioms CycJ.Prog.cost_bind
#print axioms CycJ.PolyBd.comp
#print axioms CycJ.draws_poly
#print axioms CycJ.exp_four_w_le
#print axioms CycJ.exp_four_w_le_fails
#print axioms CycJ.draws_poly_content
#print axioms CycJ.det_bits
#print axioms CycJ.QRep.mul
#print axioms CycJ.lemma25_entry_bits
#print axioms CycJ.lemma25_S_bits
#print axioms CycJ.cost_progC
#print axioms CycJ.thm21c_cost
#print axioms CycJ.costBoundC_poly
#print axioms CycJ.sampler_cost_le
#print axioms CycJ.thm21c_cost_content
#print axioms CycJ.thm21c_cost_fails
#print axioms CycJ.matpow_entry_le
#print axioms CycJ.restrict_bits
#print axioms CycJ.restrict_bits_content
#print axioms CycJ.theorem1_steps
#print axioms CycJ.theorem1_steps_content
#print axioms CycJ.theorem1_steps_needs_cost
