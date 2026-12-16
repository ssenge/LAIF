import Mathlib
import UnitriHSPMain
import Targets.QModel
import Units.T07_PrepD

/-!
# All stages

The blocks of one stage act on disjoint prefix classes, so together they rotate qubit `k` by the
angle of its prefix; the stages in sequence turn the first basis state into the target amplitudes.
-/

namespace Targets
open scoped Classical

variable (w : ℕ)

theorem Mt_update {k K : ℕ} (hK : K < w) (hk : k ≤ K) (v : Bits w) (b : Bits (2 * w + 1)) (c : Bool) :
    Mt w k v (Function.update b (dq w K) c) ↔ Mt w k v b := by
  unfold Mt
  refine forall_congr' fun j => imp_congr_right fun hj => ?_
  rw [Function.update_of_ne (dq_ne w (by omega) (by omega) (by omega))]

theorem rot_congr {n : ℕ} (t : Fin n) (θ : ℝ) (φ ψ : Bits n → ℂ) (b : Bits n)
    (h : ∀ c, φ (Function.update b t c) = ψ (Function.update b t c)) :
    rot t θ φ b = rot t θ ψ b := by
  unfold rot
  simp [h]

theorem flat_run (O : Bits 0 → Bits 0) {k : ℕ} (hk : k < w) (θ : Bits w → ℝ)
    (ang : Bits (2 * w + 1) → ℝ) :
    ∀ (vs : List (Bits w)), vs.Nodup →
      (∀ v ∈ vs, ∀ v' ∈ vs, ∀ b, Mt w k v b → Mt w k v' b → v = v') →
      (∀ v ∈ vs, ∀ b, Mt w k v b → ang b = θ v) →
      ∀ ψ : Bits (2 * w + 1) → ℂ, (∀ b, ¬ Zc w b → ψ b = 0) →
      run O (vs.flatMap (fun v => blk w v k (θ v))) ψ =
        fun b => if Zc w b ∧ (∃ v ∈ vs, Mt w k v b) then rot (dq w k) (ang b) ψ b else ψ b
  | [], _, _, _, ψ, _ => by
    funext b
    simp [run]
  | v :: vs, hnd, hex, hang, ψ, hψ => by
    rw [List.flatMap_cons, run_append, blk_run w O v hk (θ v) ψ hψ]
    set φ : Bits (2 * w + 1) → ℂ := fun b =>
      if Zc w b ∧ Mt w k v b then rot (dq w k) (θ v) ψ b else ψ b with hφ
    show run O (vs.flatMap (fun v => blk w v k (θ v))) φ = _
    have hφ0 : ∀ b, ¬ Zc w b → φ b = 0 := by
      intro b hb
      simp [hφ, hb, hψ b hb]
    have hnd' := List.nodup_cons.mp hnd
    rw [flat_run O hk θ ang vs hnd'.2
      (fun a ha a' ha' b h1 h2 => hex a (List.mem_cons_of_mem _ ha) a' (List.mem_cons_of_mem _ ha') b h1 h2)
      (fun a ha b h => hang a (List.mem_cons_of_mem _ ha) b h) φ hφ0]
    funext b
    by_cases hz : Zc w b
    · by_cases hv : Mt w k v b
      · have hno : ¬ ∃ v' ∈ vs, Mt w k v' b := by
          rintro ⟨v', hv', hm⟩
          have := hex v (by simp) v' (List.mem_cons_of_mem _ hv') b hv hm
          subst this
          exact hnd'.1 hv'
        have ha := hang v (by simp) b hv
        have h1 : ¬ (Zc w b ∧ ∃ v' ∈ vs, Mt w k v' b) := fun h => hno h.2
        have h2 : Zc w b ∧ ∃ v'' ∈ v :: vs, Mt w k v'' b := ⟨hz, v, by simp, hv⟩
        rw [if_neg h1, if_pos h2, ha]
        simp [hφ, hz, hv]
      · by_cases hex' : ∃ v' ∈ vs, Mt w k v' b
        · have h1 : Zc w b ∧ ∃ v' ∈ vs, Mt w k v' b := ⟨hz, hex'⟩
          have h2 : Zc w b ∧ ∃ v'' ∈ v :: vs, Mt w k v'' b := by
            obtain ⟨v', hv', hm⟩ := hex'
            exact ⟨hz, v', List.mem_cons_of_mem _ hv', hm⟩
          rw [if_pos h1, if_pos h2]
          apply rot_congr
          intro c
          have : ¬ (Zc w (Function.update b (dq w k) c) ∧ Mt w k v (Function.update b (dq w k) c)) := by
            rintro ⟨_, h⟩
            exact hv ((Mt_update w hk le_rfl v b c).mp h)
          simp [hφ, this]
        · have h1 : ¬ (Zc w b ∧ ∃ v' ∈ vs, Mt w k v' b) := fun h => hex' h.2
          have h2 : ¬ (Zc w b ∧ ∃ v'' ∈ v :: vs, Mt w k v'' b) := by
            rintro ⟨_, v'', hv'', hm⟩
            rcases List.mem_cons.mp hv'' with rfl | h
            · exact hv hm
            · exact hex' ⟨v'', h, hm⟩
          rw [if_neg h1, if_neg h2]
          simp [hφ, hv]
    · have h1 : ¬ (Zc w b ∧ ∃ v' ∈ vs, Mt w k v' b) := fun h => hz h.1
      have h2 : ¬ (Zc w b ∧ ∃ v'' ∈ v :: vs, Mt w k v'' b) := fun h => hz h.1
      rw [if_neg h1, if_neg h2]
      simp [hφ, hz]

/-- Prefix representatives of stage `k`: strings that vanish from position `k` on. -/
def reps (k : ℕ) : Finset (Bits w) :=
  Finset.univ.filter (fun v => ∀ j : Fin w, k ≤ j.val → v j = false)

/-- All blocks of stage `k`. -/
noncomputable def stageC (S : Finset (Bits w)) (k : ℕ) : List (Instr (2 * w + 1) 0 0) :=
  (reps w k).toList.flatMap (fun v => blk w v k (thf S k v))

theorem stage_run (O : Bits 0 → Bits 0) (S : Finset (Bits w)) {k : ℕ} (hk : k < w)
    (ψ : Bits (2 * w + 1) → ℂ) (hψ : ∀ b, ¬ Zc w b → ψ b = 0) :
    run O (stageC w S k) ψ = fun b =>
      if Zc w b then rot (dq w k) (thf S k (data w b)) ψ b else ψ b := by
  have hget : ∀ (v : Bits w) (j : Fin w), getBit v j.val = v j := by
    intro v j; simp [getBit, j.2]
  unfold stageC
  rw [flat_run w O hk (fun v => thf S k v) (fun b => thf S k (data w b)) _
    (Finset.nodup_toList _) ?_ ?_ ψ hψ]
  · funext b
    by_cases hz : Zc w b
    · have : ∃ v ∈ (reps w k).toList, Mt w k v b := by
        refine ⟨fun j => if j.val < k then b (dq w j.val) else false, ?_, ?_⟩
        · rw [Finset.mem_toList]
          simp only [reps, Finset.mem_filter, Finset.mem_univ, true_and]
          intro j hj
          simp [not_lt.mpr hj]
        · intro j hj
          rw [show getBit (fun j : Fin w => if j.val < k then b (dq w j.val) else false) j =
            (fun j : Fin w => if j.val < k then b (dq w j.val) else false) ⟨j, by omega⟩ from by
              simp [getBit, show j < w by omega]]
          simp [hj]
      rw [if_pos ⟨hz, this⟩, if_pos hz]
    · rw [if_neg (fun h => hz h.1), if_neg hz]
  · intro v hv v' hv' b h1 h2
    rw [Finset.mem_toList] at hv hv'
    simp only [reps, Finset.mem_filter, Finset.mem_univ, true_and] at hv hv'
    funext j
    by_cases hj : j.val < k
    · rw [← hget v j, ← hget v' j, ← h1 j hj, ← h2 j hj]
    · rw [hv j (not_lt.mp hj), hv' j (not_lt.mp hj)]
  · intro v hv b h1
    apply thf_congr
    intro j hj
    simp only [data]
    rw [h1 j hj, hget]

/-- All stages below `K`. -/
noncomputable def stagesC (S : Finset (Bits w)) : ℕ → List (Instr (2 * w + 1) 0 0)
  | 0 => []
  | K + 1 => stagesC S K ++ stageC w S K

theorem psi_supp (S : Finset (Bits w)) (k : ℕ) : ∀ b, ¬ Zc w b → psi w S k b = 0 := by
  intro b hb
  simp [psi, hb]

theorem stages_run (O : Bits 0 → Bits 0) (S : Finset (Bits w)) (hS : 0 < S.card) :
    ∀ K, K ≤ w → run O (stagesC w S K) (psi w S 0) = psi w S K
  | 0, _ => rfl
  | K + 1, hK => by
    rw [stagesC, run_append, stages_run O S hS K (by omega),
      stage_run w O S (show K < w by omega) _ (psi_supp w S K)]
    funext b
    exact psi_step w S hS (show K < w by omega) b

theorem stagesC_wf (S : Finset (Bits w)) : ∀ K, K ≤ w → ∀ g ∈ stagesC w S K, g.WF
  | 0, _ => by simp [stagesC]
  | K + 1, hK => by
    intro g hg
    simp only [stagesC, List.mem_append] at hg
    rcases hg with hg | hg
    · exact stagesC_wf S K (by omega) g hg
    · simp only [stageC, List.mem_flatMap] at hg
      obtain ⟨v, _, hg⟩ := hg
      simp only [blk, List.mem_append, List.mem_cons, List.mem_reverse] at hg
      rcases hg with hg | hg | hg
      · exact (ladder_gates w v (show K < w by omega) K le_rfl g hg).2.1
      · subst hg
        simp only [Instr.WF]
        exact dq_ne w (by omega) (by omega) (by omega)
      · exact (ladder_gates w v (show K < w by omega) K le_rfl g hg).2.1

end Targets
