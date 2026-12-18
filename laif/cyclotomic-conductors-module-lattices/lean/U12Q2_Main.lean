import Mathlib
import U12Q2_Defs
import U12Q2_Basic
import U12Q2_Lat
import U12Q2_Num
import U12Q2_Run
import U12Q2_Peel
import U12Q2_Pres
import U12Q2_Call
import U12Q2_Count
import U12Q2_Reach

/-!
# DilateReduce for module lattices: the properties of the run (Theorem 4.5 (a), (b), (c))
-/

open Finset InnerProductSpace Submodule

namespace U12Q2

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

lemma span_img_eq (e : E ≃ₗ[ℝ] E) (M : Submodule ℤ E) :
    span ℝ (img e.toLinearMap M : Set E) = (span ℝ (M : Set E)).map e.toLinearMap := by
  rw [Submodule.map_span]
  congr 1

/-- The output of a run that returns a list `u`: with `L' = A^{-1} M`, a basis `A^{-1} B` of the primitive
sublattice `L'` of `L` that contains `L(s)`, and the vectors `A^{-1} v`, `v ∈ u`, of norm at most `2 γ0 s` that
span the real span of `L'`. -/
def OutputSpec (P : Par E) (Th : LatThy E) (S : St E) (u : List E) : Prop :=
  let L' := img S.A.symm.toLinearMap (lat S.B S.r)
  Ls P Th ≤ L' ∧ Prim L' (lat P.B0 P.r0) ∧
  IsBasis (fun i => S.A.symm (S.B i)) S.r ∧ lat (fun i => S.A.symm (S.B i)) S.r = L' ∧
  (∀ v ∈ u, S.A.symm v ∈ L' ∧ ‖S.A.symm v‖ ≤ 2 * P.γ0 * (P.η * P.d)) ∧
  span ℝ {x | ∃ v ∈ u, x = S.A.symm v} = span ℝ (L' : Set E)

/-- The content of Theorem 4.5 (a), (b), (c) for the run of DilateReduce with module dilations, at every state
`S` of the run. (a) holds for arbitrary answers: at most `3 n^2 + 1` calls, `L' = A^{-1} M` primitive in `L`,
`‖A^{-1}‖ ≤ 1`, `M` a module lattice, `‖B~‖ ≤ max (initial, 2^{(n+3)/2} d)`, admissible pairs at the calls.
(b) if all answers so far are correct, `L(s) ⊆ L'` and `‖A y‖^2 ≤ (1 + 0.07/n^2)^J ‖y‖^2`, hence `‖A y‖ ≤ 1.2 ‖y‖`,
on `span L(s)`. (c) if all answers are correct with factor `γ0`, the run does not fail, `J ≤ 2 n^2` at every
call, it returns `{0}` only if `L(s) = {0}`, and otherwise returns the output described by `OutputSpec`. -/
def RunProperties (P : Par E) (Th : LatThy E) : Prop :=
  ∀ S : St E, Reach P Th S →
    (S.calls ≤ 3 * P.n ^ 2 + 1 ∧ S.J ≤ 3 * P.n ^ 2 ∧
      Prim (img S.A.symm.toLinearMap (lat S.B S.r)) (lat P.B0 P.r0) ∧ (∀ y, ‖S.A.symm y‖ ≤ ‖y‖) ∧
      TStable P.T (lat S.B S.r) ∧ GSle S.B S.r (max P.G0 (2 * hh P.n * P.d)) ∧
      (S.st = Status.run → S.pre = false →
        1 ≤ S.r ∧ Siegel S.B S.r ∧ GSle S.B S.r (hh P.n * P.d))) ∧
    (S.ok → Ls P Th ≤ img S.A.symm.toLinearMap (lat S.B S.r) ∧
      ∀ y ∈ span ℝ (Ls P Th : Set E), ‖S.A y‖ ^ 2 ≤ (1 + 0.07 / (P.n : ℝ) ^ 2) ^ S.J * ‖y‖ ^ 2 ∧
        ‖S.A y‖ ≤ 1.2 * ‖y‖) ∧
    (S.ok → S.st ≠ Status.fail ∧ (S.st = Status.run → S.pre = false → S.J ≤ 2 * P.n ^ 2) ∧
      (S.st = Status.zero → Ls P Th = ⊥) ∧ ∀ u, S.st = Status.out u → OutputSpec P Th S u)

theorem run_properties {P : Par E} {Th : LatThy E} (H : Hyps P Th) : RunProperties P Th := by
  intro S hR
  obtain ⟨hI, hPost⟩ := reach_inv_post H hR
  have hn1 : 1 ≤ P.n := by have := H.n2; omega
  refine ⟨⟨by have := hI.calls_le; have := hI.J_le; omega, hI.J_le, hI.prim, hI.ainv, hI.tst, hI.gs0, ?_⟩,
    fun hok => ?_, fun hok => ⟨hPost.2.2 hok, ?_, ?_, ?_⟩⟩
  · intro h1 h2
    obtain ⟨a, b, c⟩ := hI.adm h1 h2
    exact ⟨a, b, by rw [← Gc_eq hn1]; exact c⟩
  · obtain ⟨h1, h2⟩ := hI.smb hok
    refine ⟨?_, fun y hy => ⟨h2 y hy, norm_le_of_growth hn1 hI.J_le (norm_nonneg _) (h2 y hy) (norm_nonneg _)⟩⟩
    intro x hx
    have := img_le_img (T := S.A.symm.toLinearMap) h1
    rw [img_symm_img] at this
    exact this hx
  · intro h1 h2; exact count_le H hI h1 h2 hok
  · intro hz
    have hr := hPost.1 hz
    have h1 := (hI.smb hok).1
    have hr' : lat S.B S.r = ⊥ := by rw [hr]; exact lat_zero _
    rw [hr'] at h1
    rw [Submodule.eq_bot_iff]
    intro x hx
    have : S.A x ∈ img S.A.toLinearMap (Ls P Th) := mem_img.2 ⟨x, hx, rfl⟩
    have h0 := h1 this
    simp only [Submodule.mem_bot] at h0
    simpa using h0
  · intro u hu
    have hsp := hPost.2.1 u hu hok
    have hsm := (hI.smb hok).1
    refine ⟨?_, hI.prim, isBasis_comp S.A.symm.injective hI.basis, ?_, fun v hv => ⟨?_, ?_⟩, ?_⟩
    · intro x hx
      have := img_le_img (T := S.A.symm.toLinearMap) hsm
      rw [img_symm_img] at this
      exact this hx
    · exact (img_lat _ _ _).symm
    · exact mem_img.2 ⟨v, (hsp.1 v hv).1, rfl⟩
    · calc ‖S.A.symm v‖ ≤ ‖v‖ := hI.ainv v
        _ ≤ P.γ0 * (2 * (P.η * P.d)) := (hsp.1 v hv).2
        _ = 2 * P.γ0 * (P.η * P.d) := by ring
    · have e1 : {x | ∃ v ∈ u, x = S.A.symm v} = S.A.symm.toLinearMap '' {x | x ∈ u} := by
        ext x; simp [eq_comm]
      rw [e1, ← Submodule.map_span, hsp.2, ← span_img_eq]

end U12Q2
