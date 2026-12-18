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

/-!
# DilateReduce for module lattices: the invariants hold along every run
-/

open Finset InnerProductSpace Submodule

namespace U12Q2

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Facts about the status along a run. -/
def Post (P : Par E) (Th : LatThy E) (S : St E) : Prop :=
  (S.st = Status.zero → S.r = 0) ∧
  (∀ u, S.st = Status.out u → S.ok → SpanOK P (lat S.B S.r) u) ∧
  (S.ok → S.st ≠ Status.fail)

lemma step1_status {P : Par E} {S S' : St E} (hs : Step1 P S S') :
    (S'.st = Status.run ∨ S'.st = Status.zero) ∧ (S'.st = Status.zero → S'.r = 0) := by
  obtain ⟨hrun, hpre, Bl, hBl, hlat, hsieg, hgs, k, hk, hk0, hkg, hk1, hk2⟩ := hs
  rcases Nat.lt_or_ge k S.r with hlt | hge
  · obtain ⟨B', r', hB', hlat', hsieg', hgs', rfl⟩ := hk2 hlt
    by_cases h : r' = 0
    · simp [h]
    · simp [h]
  · obtain rfl := hk1 (le_antisymm hk hge)
    by_cases h : S.r = 0
    · simp [h]
    · simp [h]

lemma reach_inv_post {P : Par E} {Th : LatThy E} (H : Hyps P Th) {S : St E} (hR : Reach P Th S) :
    Inv P Th S ∧ Post P Th S := by
  induction hR with
  | init => exact ⟨inv_init H, by simp [Post, init]⟩
  | step1 hR hs ih =>
    rename_i S S'
    refine ⟨inv_step1 H ih.1 hs, ?_⟩
    obtain ⟨h1, h2⟩ := step1_status hs
    have hst : S'.ok → S.ok := by
      intro h
      obtain ⟨hrun, hpre, Bl, hBl, hlat, hsieg, hgs, k, hk, hk0, hkg, hk1, hk2⟩ := hs
      rcases Nat.lt_or_ge k S.r with hlt | hge
      · obtain ⟨B', r', hB', hlat', hsieg', hgs', rfl⟩ := hk2 hlt
        exact h
      · obtain rfl := hk1 (le_antisymm hk hge)
        exact h
    refine ⟨h2, fun u hu => ?_, fun _ => ?_⟩
    · rcases h1 with h | h <;> rw [h] at hu <;> simp at hu
    · rcases h1 with h | h <;> rw [h] <;> simp
  | call ans hR hc ih =>
    rename_i S S'
    obtain ⟨hrun, hpre, hS'⟩ := hc
    have hn2 := H.n2
    cases ans with
    | span u =>
      dsimp only at hS'
      have hI' := inv_call_stop H ih.1 hrun hpre (Status.out u) (by simp) (S.ok ∧ SpanOK P (lat S.B S.r) u)
        (fun h => h.1) hS'
      refine ⟨hI', ?_⟩
      subst hS'
      refine ⟨fun h => by simp at h, fun u' hu' hok => ?_, fun _ => by simp⟩
      have : u' = u := by
        have h' : u = u' := by simpa using hu'
        exact h'.symm
      subst this
      exact hok.2
    | orth a =>
      dsimp only at hS'
      rcases hS' with ⟨ha, hJ, hS'⟩ | ⟨hfail, hS'⟩
      · have hI' := inv_call_dil H ih.1 hrun hpre a ha hJ hS'
        refine ⟨hI', ?_⟩
        subst hS'
        refine ⟨fun h => by simp [hrun] at h, fun u hu => by simp [hrun] at hu, fun _ => by simp [hrun]⟩
      · have hI' := inv_call_stop H ih.1 hrun hpre Status.fail (by simp) (S.ok ∧ OrthOK P Th (lat S.B S.r) a)
          (fun h => h.1) hS'
        refine ⟨hI', ?_⟩
        subst hS'
        refine ⟨fun h => by simp at h, fun u hu => by simp at hu, fun hok => ?_⟩
        exfalso
        have hcnt := count_le H ih.1 hrun hpre hok.1
        rcases hfail with h0 | h0
        · exact hok.2.1 h0
        · have : 2 * P.n ^ 2 < 3 * P.n ^ 2 := by nlinarith
          omega

end U12Q2
