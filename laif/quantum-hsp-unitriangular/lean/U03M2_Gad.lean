import Mathlib
import Targets.QModel
import Units.T12_Circ
import Units.T12_Subst
import U03M2_Lin

/-!
# A lookup gadget with a wide input register

The lookup circuit reads an input register of `a` qubits, lying on arbitrary qubits of the circuit, writes a
value of `k` bits into a clean block register, one oracle query on that block register xors the answer into
a register of the circuit, and the lookup is undone.
-/

namespace U03M2
open Targets
open scoped Classical

variable {nS nΦ a k l : ℕ}

/-- The lookup gadget replacing a query with output register `out`, reading the qubits `src`. -/
noncomputable def gadgetG (cs : List (CG nΦ)) (regIn : Fin a → Fin nΦ) (outΦ : Fin k → Fin nΦ)
    (src : Fin a → Fin nS) (out : Fin l → Fin nS) : Circ (nS + nΦ) k l :=
  (cs.map (CG.map (embedE src regIn))).map CG.toI ++
    [Instr.query (fun j => embedE src regIn (outΦ j)) (fun j => Fin.castAdd nΦ (out j))] ++
    (cs.map (CG.map (embedE src regIn))).map CG.toI

section
variable (cs : List (CG nΦ)) (hcs : ∀ c ∈ cs, c.WF) {regIn : Fin a → Fin nΦ} {outΦ : Fin k → Fin nΦ}
  (hin : Function.Injective regIn) (hout : Function.Injective outΦ) (hd : ∀ x y, regIn x ≠ outΦ y)
  (FΦ : Bits a → Bits k) (hC : Computes noOracle (cs.map CG.toI) regIn outΦ FΦ)
  {src : Fin a → Fin nS} (hsrc : Function.Injective src) {out : Fin l → Fin nS}
  (hdo : ∀ x j, src x ≠ out j)

include hcs hin hout hd hC hsrc hdo in
theorem gadgetG_effs (Or : Bits k → Bits l) (G : Bits a → Bits l) (hFG : ∀ z, Or (FΦ z) = G z)
    (c : Bits (nS + nΦ)) (hc : Blank nΦ c) :
    effs Or (gadgetG cs regIn outΦ src out) c =
      xorInto (fun j => Fin.castAdd nΦ (out j)) (G (fun x => c (Fin.castAdd nΦ (src x)))) c := by
  have he : Function.Injective (embedE src regIn) := embedE_inj hsrc hin
  set e := embedE src regIn with he_def
  unfold gadgetG
  rw [effs_append, effs_append, effs_map_toI, effs_map_toI]
  set z : Bits a := fun x => c (Fin.castAdd nΦ (src x)) with hz
  have hcc : ∀ q, (∀ j, regIn j ≠ q) → c (e q) = false := fun q hq => by
    rw [he_def, embedE_out src q hq]; exact hc _
  have hzero : ∀ q, (∀ j, regIn j ≠ q) → (∀ j, outΦ j ≠ q) → (c ∘ e) q = false :=
    fun q hq _ => hcc q hq
  have hread : readReg regIn (c ∘ e) = z := by
    funext j; simp [readReg, hz, he_def, embedE_in src hin]
  have hL : effC cs (c ∘ e) = xorInto outΦ (FΦ z) (c ∘ e) := by
    rw [effC_lookup cs hcs regIn outΦ FΦ hC _ hzero, hread]
  obtain ⟨h1, h1'⟩ := effC_map e he cs c
  set c1 := effC (cs.map (CG.map e)) c with hc1
  rw [hL] at h1
  have hq1 : (fun j => c1 (e (outΦ j))) = FΦ z := by
    funext j
    have := congrFun h1 (outΦ j)
    simp only [Function.comp] at this
    rw [this, xorInto_out outΦ hout]
    simp only [Function.comp]
    rw [hcc _ (fun i => hd i j)]
    simp
  have hstep : effs Or [Instr.query (fun j => e (outΦ j)) (fun j => Fin.castAdd nΦ (out j))] c1 =
      xorInto (fun j => Fin.castAdd nΦ (out j)) (G z) c1 := by
    show xorInto _ (Or fun j => c1 (e (outΦ j))) c1 = _
    rw [hq1, hFG]
  rw [hstep]
  set c2 := xorInto (fun j => Fin.castAdd nΦ (out j)) (G z) c1 with hc2
  obtain ⟨h3, h3'⟩ := effC_map e he cs c2
  have hc2e : c2 ∘ e = c1 ∘ e := by
    funext q
    exact xorInto_of_not _ _ _ _ (fun j => castAdd_out_ne_embedE hin hdo j q)
  have hL2 : effC cs (c2 ∘ e) = c ∘ e := by
    rw [hc2e, h1]
    have hz2 : ∀ q, (∀ j, regIn j ≠ q) → (∀ j, outΦ j ≠ q) →
        (xorInto outΦ (FΦ z) (c ∘ e)) q = false := fun q hq hq' => by
      rw [xorInto_of_not _ _ _ _ hq']; exact hzero q hq hq'
    rw [effC_lookup cs hcs regIn outΦ FΦ hC _ hz2]
    have : readReg regIn (xorInto outΦ (FΦ z) (c ∘ e)) = z := by
      rw [← hread]; funext j
      simp only [readReg]
      exact xorInto_of_not _ _ _ _ (fun j' => hd j j' |>.symm)
    rw [this, xorInto_twice]
  funext q
  by_cases hq : q ∈ Set.range e
  · obtain ⟨q', rfl⟩ := hq
    have := congrFun (h3.trans hL2) q'
    simp only [Function.comp] at this
    rw [this]
    exact (xorInto_of_not _ _ _ _ (fun j => castAdd_out_ne_embedE hin hdo j q')).symm
  · rw [h3' q hq, hc2]
    simp only [xorInto]
    rw [h1' q hq]

include hcs hin hout hd hsrc hdo in
theorem gadgetG_perm_wf (houtS : Function.Injective out) :
    ∀ i ∈ gadgetG cs regIn outΦ src out, i.IsPerm ∧ i.WF := by
  have he : Function.Injective (embedE src regIn) := embedE_inj hsrc hin
  have hrel : ∀ i ∈ (cs.map (CG.map (embedE src regIn))).map (CG.toI : CG (nS + nΦ) → Instr _ k l),
      i.IsPerm ∧ i.WF :=
    effC_wf_perm _ (fun c hc => by
      obtain ⟨c', hc', rfl⟩ := List.mem_map.mp hc
      exact CG.wf_map _ he c' (hcs c' hc'))
  intro i hi
  unfold gadgetG at hi
  simp only [List.mem_append, List.mem_singleton] at hi
  rcases hi with (hi | rfl) | hi
  · exact hrel i hi
  · refine ⟨trivial, ?_, ?_, ?_⟩
    · exact he.comp hout
    · exact fun x y h => houtS (Fin.castAdd_injective _ _ h)
    · exact fun x j h => castAdd_out_ne_embedE hin hdo j (outΦ x) h.symm
  · exact hrel i hi

include hcs hin hout hd hC hsrc hdo in
/-- The gadget acts on a state with blank block as the permutation `c ↦ xorInto out (G (src c)) c`. -/
theorem gadgetG_run (houtS : Function.Injective out) (Or : Bits k → Bits l) (G : Bits a → Bits l)
    (hFG : ∀ z, Or (FΦ z) = G z) (ψ : Bits nS → ℂ) :
    run Or (gadgetG cs regIn outΦ src out) (extZ nΦ ψ) =
      extZ nΦ (fun c => ψ (xorInto out (G (readReg src c)) c)) := by
  have hpw := gadgetG_perm_wf cs hcs hin hout hd hsrc hdo houtS
  rw [run_perm Or _ (fun i hi => (hpw i hi).1)]
  funext b
  by_cases hb : Blank nΦ b
  · set zb : Bits a := fun x => b (Fin.castAdd nΦ (src x)) with hzb
    set c0 := xorInto (fun j => Fin.castAdd nΦ (out j)) (G zb) b with hc0
    have hbl : Blank nΦ c0 := (blank_xor nΦ b out _).mpr hb
    have hzc : (fun x => c0 (Fin.castAdd nΦ (src x))) = zb := by
      funext x
      exact xorInto_of_not _ _ _ _ (fun j h => hdo x j (Fin.castAdd_injective _ _ h).symm)
    have h1 := gadgetG_effs cs hcs hin hout hd FΦ hC hsrc hdo Or G hFG c0 hbl
    rw [hzc, hc0, xorInto_twice] at h1
    have h2 : effs Or (gadgetG cs regIn outΦ src out).reverse b = c0 := by
      rw [← h1]; exact effs_rev_effs Or _ hpw c0
    rw [h2]
    show (if Blank nΦ c0 then ψ (restr nΦ c0) else 0) =
      (if Blank nΦ b then ψ (xorInto out (G (readReg src (restr nΦ b))) (restr nΦ b)) else 0)
    rw [if_pos hbl, if_pos hb, hc0, restr_xor]
    rfl
  · have : ¬ Blank nΦ (effs Or (gadgetG cs regIn outΦ src out).reverse b) := by
      intro hbl
      have h1 := gadgetG_effs cs hcs hin hout hd FΦ hC hsrc hdo Or G hFG _ hbl
      rw [effs_effs_rev Or _ hpw] at h1
      exact hb (h1 ▸ (blank_xor nΦ _ out _).mpr hbl)
    simp only [extZ, if_neg this, if_neg hb]

end

theorem queries_gadgetG (cs : List (CG nΦ)) (regIn : Fin a → Fin nΦ) (outΦ : Fin k → Fin nΦ)
    (src : Fin a → Fin nS) (out : Fin l → Fin nS) : queries (gadgetG cs regIn outΦ src out) = 1 := by
  unfold queries gadgetG
  rw [List.countP_append, List.countP_append, countP_toI']
  simp [Instr.isQuery]

theorem length_gadgetG (cs : List (CG nΦ)) (regIn : Fin a → Fin nΦ) (outΦ : Fin k → Fin nΦ)
    (src : Fin a → Fin nS) (out : Fin l → Fin nS) :
    (gadgetG cs regIn outΦ src out).length = 2 * cs.length + 1 := by
  unfold gadgetG
  simp
  omega

end U03M2
