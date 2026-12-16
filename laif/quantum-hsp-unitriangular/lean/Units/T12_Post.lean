import Mathlib
import Targets.QModel
import Units.T12_Circ
import Units.T12_Subst

/-!
# Classical post-processing of a measured register

A lookup circuit, attached to a register of a circuit with a fresh block of qubits, applies a function to the
measured register: the outcome distribution of the new register is the push-forward of the old one.
-/

namespace Targets
open scoped Classical

section Post
variable {N1 nP k k' m l : ℕ}

theorem run_lift (O : Bits m → Bits l) (p : ℕ) :
    ∀ (T : Circ N1 m l) (ψ : Bits N1 → ℂ),
      run O (T.map (Instr.lift p)) (extZ p ψ) = extZ p (run O T ψ)
  | [], ψ => by simp [run]
  | i :: T, ψ => by
      rw [List.map_cons, run_cons, run_cons, Instr.apply_lift]
      exact run_lift O p T _

theorem outProb_eq {n : ℕ} {k : ℕ} (O : Bits m → Bits l) (C : Circ n m l) (out : Fin k → Fin n) (w : Bits k) :
    outProb O C out w = ∑ b : Bits n, ‖run O C (basis (fun _ => false)) b‖ ^ 2 *
      (if ∀ j, b (out j) = w j then 1 else 0) := by
  unfold outProb
  refine Finset.sum_congr rfl fun b _ => ?_
  split_ifs <;> simp

theorem post_process (T : Circ N1 m l) (outT : Fin k → Fin N1)
    (cs : List (CG nP)) (hcs : ∀ c ∈ cs, c.WF) (inP : Fin k → Fin nP) (outP : Fin k' → Fin nP)
    (hin : Function.Injective inP) (hout : Function.Injective outP) (hd : ∀ x y, inP x ≠ outP y)
    (houtT : Function.Injective outT)
    (F : Bits k → Bits k') (hC : Computes noOracle (cs.map CG.toI) inP outP F) :
    ∃ (T2 : Circ (N1 + nP) m l) (out2 : Fin k' → Fin (N1 + nP)),
      ((∀ i ∈ T, i.WF) → ∀ i ∈ T2, i.WF) ∧ Function.Injective out2 ∧ queries T2 = queries T ∧
      T2.length = T.length + cs.length ∧
      ∀ (O : Bits m → Bits l) (w' : Bits k'),
        outProb O T2 out2 w' = ∑ w : Bits k, if F w = w' then outProb O T outT w else 0 := by
  set e := embedE outT inP with he_def
  have he : Function.Injective e := embedE_inj houtT hin
  set L : Circ (N1 + nP) m l := (cs.map (CG.map e)).map CG.toI with hL
  have hLpw : ∀ i ∈ L, i.IsPerm ∧ i.WF :=
    effC_wf_perm _ (fun c hc => by
      obtain ⟨c', hc', rfl⟩ := List.mem_map.mp hc
      exact CG.wf_map _ he c' (hcs c' hc'))
  refine ⟨T.map (Instr.lift nP) ++ L, fun j => e (outP j), ?_, he.comp hout, ?_, ?_, ?_⟩
  · intro hT i hi
    rcases List.mem_append.mp hi with hi | hi
    · obtain ⟨i', hi', rfl⟩ := List.mem_map.mp hi
      exact Instr.lift_wf nP i' (hT i' hi')
    · exact (hLpw i hi).2
  · unfold queries
    rw [List.countP_append, List.countP_map]
    simp only [hL, countP_toI', add_zero]
    congr 1
    funext i
    exact Instr.lift_isQuery nP i
  · simp [hL]
  · intro O w'
    set ψT := run O T (basis (fun _ => false)) with hψT
    have hrun : run O (T.map (Instr.lift nP) ++ L) (basis (fun _ => false)) =
        fun b => extZ nP ψT (effs O L.reverse b) := by
      rw [run_append_circ, ← ext_basis_zero nP, run_lift, run_perm O L (fun i hi => (hLpw i hi).1)]
    have key : ∀ (c0 : Bits N1) (j : Fin k'),
        effs O L (joinZ nP c0) (e (outP j)) = F (fun a => c0 (outT a)) j := by
      intro c0 j
      have h1 : effs O L (joinZ nP c0) = effC (cs.map (CG.map e)) (joinZ nP c0) := effs_map_toI O _ _
      obtain ⟨h2, _⟩ := effC_map e he cs (joinZ nP c0)
      have hz : ∀ q, (∀ j, inP j ≠ q) → (∀ j, outP j ≠ q) → (joinZ nP c0 ∘ e) q = false := by
        intro q hq _
        simp only [Function.comp, he_def]
        rw [embedE_out outT q hq]; exact joinZ_nat nP c0 q
      have h3 := effC_lookup cs hcs inP outP F hC (joinZ nP c0 ∘ e) hz
      have h4 : readReg inP (joinZ nP c0 ∘ e) = fun a => c0 (outT a) := by
        funext a
        simp only [readReg, Function.comp, he_def]
        rw [embedE_in outT hin]; exact joinZ_cast nP c0 (outT a)
      have h5 := congrFun h2 (outP j)
      simp only [Function.comp] at h5
      rw [h1, h5, h3, h4, xorInto_out outP hout]
      have : joinZ nP c0 (e (outP j)) = false := by
        rw [he_def, embedE_out outT _ (fun j' => hd j' j)]; exact joinZ_nat nP c0 _
      simp only [Function.comp]
      rw [this]; simp
    have hR : ∀ (c : Bits N1), ∑ w : Bits k, (if F w = w' then ‖ψT c‖ ^ 2 *
        (if ∀ j, c (outT j) = w j then 1 else 0) else 0) =
        ‖ψT c‖ ^ 2 * (if F (fun a => c (outT a)) = w' then 1 else 0) := by
      intro c
      rw [Finset.sum_eq_single (fun a => c (outT a))]
      · simp
      · intro w _ hw
        have : ¬ ∀ j, c (outT j) = w j := fun h => hw (funext fun j => (h j).symm)
        simp [this]
      · simp
    rw [outProb_eq, hrun]
    have step : ∀ g : Bits (N1 + nP) → ℝ, ∑ b : Bits (N1 + nP), ‖extZ nP ψT (effs O L.reverse b)‖ ^ 2 * g b =
        ∑ c : Bits (N1 + nP), ‖extZ nP ψT c‖ ^ 2 * g (effs O L c) := by
      intro g
      rw [← Equiv.sum_comp (permEquiv O L hLpw)]
      refine Finset.sum_congr rfl fun c _ => ?_
      show ‖extZ nP ψT (effs O L.reverse (effs O L c))‖ ^ 2 * g (effs O L c) = _
      rw [effs_rev_effs O L hLpw]
    rw [step (fun b => if ∀ j, b (e (outP j)) = w' j then 1 else 0)]
    rw [sum_ext nP ψT (fun c => if ∀ j, effs O L c (e (outP j)) = w' j then 1 else 0)]
    have hcond : ∀ c0 : Bits N1, (∀ j, effs O L (joinZ nP c0) (e (outP j)) = w' j) ↔
        F (fun a => c0 (outT a)) = w' := by
      intro c0
      simp only [key]
      exact ⟨fun h => funext h, fun h j => by rw [h]⟩
    have hrhs : ∀ w : Bits k, (if F w = w' then outProb O T outT w else 0) =
        ∑ c : Bits N1, (if F w = w' then ‖ψT c‖ ^ 2 * (if ∀ j, c (outT j) = w j then 1 else 0) else 0) := by
      intro w
      rw [outProb_eq]
      split_ifs <;> simp [hψT]
    simp only [hrhs]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun c0 _ => ?_
    rw [hR c0]
    simp only [hcond]
end Post
end Targets
