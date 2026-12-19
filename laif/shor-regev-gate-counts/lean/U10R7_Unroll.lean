import U10R0_Iface
import U10T1_Init
import U10R7_StepSim

/-!
# Unrolling oblivious multitape machines into circuits of fan-in and fan-out at most 2

Combining the initialization step, the register-program step simulation and the output decoding
steps via `U10T1.lemma1` and `U10T1.fanout_two` yields a circuit of fan-in and fan-out at most 2
with size at most `unrollConst |Q| |Γ| d * (τ + n + 1)`.
-/

namespace U10R7

open U10T1 U10R

/-- Linear chain of OR gates computing whether any input `j < k` with `pred j = true` is `true`. -/
def orMaskGates (m : ℕ) (pred : ℕ → Bool) : ℕ → List Gate
  | 0 => [Gate.const false]
  | j + 1 => orMaskGates m pred j ++
      [if pred j then Gate.bin (· || ·) (m + j) j else Gate.un id (m + j)]

lemma orMaskGates_length (m : ℕ) (pred : ℕ → Bool) (k : ℕ) :
    (orMaskGates m pred k).length = k + 1 := by
  induction k with
  | zero => rfl
  | succ k ih => simp [orMaskGates, ih]

lemma orMaskGates_gwf (m : ℕ) (pred : ℕ → Bool) :
    ∀ k ≤ m, GWF m (orMaskGates m pred k) := by
  intro k
  induction k with
  | zero =>
    intro _ i hi s hs
    simp [orMaskGates] at hi
    subst hi
    simp [orMaskGates, Gate.srcs] at hs
  | succ k ih =>
    intro hk
    refine GWF_append (ih (by omega)) ?_
    rw [orMaskGates_length]
    intro i hi s hs
    simp only [List.length_singleton, Nat.lt_one_iff] at hi
    subst hi
    simp only [List.getElem_cons_zero] at hs
    split_ifs at hs
    · simp only [Gate.srcs, List.mem_cons, List.not_mem_nil, or_false] at hs
      rcases hs with rfl | rfl <;> omega
    · simp only [Gate.srcs, List.mem_singleton] at hs
      omega

lemma orMaskGates_eval (m : ℕ) (pred : ℕ → Bool) (xs : List Bool) (hxs : xs.length = m) :
    ∀ k ≤ m,
      (wires xs (orMaskGates m pred k)).getD (m + k) false =
        decide (∃ t < k, pred t = true ∧ xs.getD t false = true) := by
  intro k
  induction k with
  | zero =>
    intro _
    rw [add_zero, ← hxs]
    simp [orMaskGates, wires, Gate.eval, List.getD_eq_getElem?_getD]
  | succ k ih =>
    intro hk
    have ih' := ih (by omega)
    set w := wires xs (orMaskGates m pred k) with hw
    have hwl : w.length = m + (k + 1) := by
      rw [hw, wires_length, hxs, orMaskGates_length]
    have hprev : w.getD (m + k) false = decide (∃ t < k, pred t = true ∧ xs.getD t false = true) :=
      ih'
    have hxk : w.getD k false = xs.getD k false := by
      rw [hw, wires_getD_lt xs _ (by omega)]
    rw [orMaskGates, wires_concat, ← hw]
    have hidx : (w ++ [(if pred k then Gate.bin (· || ·) (m + k) k else Gate.un id (m + k)).eval w]).getD
        (m + (k + 1)) false =
        (if pred k then Gate.bin (· || ·) (m + k) k else Gate.un id (m + k)).eval w := by
      rw [show m + (k + 1) = w.length by omega]
      simp [List.getD_eq_getElem?_getD]
    rw [hidx]
    cases hp : pred k with
    | true =>
      change (Gate.bin (· || ·) (m + k) k).eval w = _
      simp only [Gate.eval, hprev, hxk]
      have hiff : ((∃ t < k, pred t = true ∧ xs.getD t false = true) ∨ xs.getD k false = true) ↔
          (∃ t < k + 1, pred t = true ∧ xs.getD t false = true) := by
        constructor
        · rintro (⟨t, ht, hpt, hxt⟩ | hk')
          · exact ⟨t, by omega, hpt, hxt⟩
          · exact ⟨k, Nat.lt_succ_self k, hp, hk'⟩
        · rintro ⟨t, ht, hpt, hxt⟩
          by_cases htk : t < k
          · exact Or.inl ⟨t, htk, hpt, hxt⟩
          · have : t = k := by omega
            subst this; exact Or.inr hxt
      by_cases hq : ∃ t < k + 1, pred t = true ∧ xs.getD t false = true
      · rw [decide_eq_true hq]
        rcases hiff.mpr hq with hP | hk'
        · rw [decide_eq_true hP]; rfl
        · rw [hk']; exact Bool.or_true _
      · rw [decide_eq_false hq]
        have hP : ¬ (∃ t < k, pred t = true ∧ xs.getD t false = true) :=
          fun h => hq (hiff.mp (Or.inl h))
        have hk' : xs.getD k false = false := by
          cases hx : xs.getD k false
          · rfl
          · exact absurd (hiff.mp (Or.inr hx)) hq
        rw [decide_eq_false hP, hk']; rfl
    | false =>
      change (Gate.un id (m + k)).eval w = _
      simp only [Gate.eval, id, hprev]
      apply decide_eq_decide.mpr
      constructor
      · rintro ⟨t, ht, hpt, hxt⟩; exact ⟨t, by omega, hpt, hxt⟩
      · rintro ⟨t, ht, hpt, hxt⟩
        by_cases htk : t < k
        · exact ⟨t, htk, hpt, hxt⟩
        · have : t = k := by omega
          subst this; rw [hp] at hpt; exact absurd hpt Bool.false_ne_true

/-- Output-decoding circuit for cell `(i, u)` of a template. -/
noncomputable def outStep {d : ℕ} {Q Γ : Type} [DecidableEq Q] [DecidableEq Γ]
    [Fintype Q] [Fintype Γ] (T : Template d Q Γ) (i : Fin d) (u : ℤ) (k : ℕ) :
    Step (Reg d Q Γ) :=
  let Γl := (Finset.univ : Finset Γ).toList
  let m := Γl.length
  let pred : ℕ → Bool := fun j => T.dec (Γl.getD j T.blank)
  { Ωi := Γl.map (fun a => Reg.cell i u a)
    Ωo := [Reg.out k]
    C := ⟨orMaskGates m pred m, [m + m]⟩
    hwf := by
      have hm : (Γl.map (fun a => (Reg.cell i u a : Reg d Q Γ))).length = m := by simp [m]
      refine ⟨?_, ?_⟩
      · rw [hm]; exact orMaskGates_gwf m pred m le_rfl
      · intro o ho
        simp only [List.mem_singleton] at ho
        subst ho
        rw [hm, orMaskGates_length]; omega
    hout := rfl }

lemma outStep_size {d : ℕ} {Q Γ : Type} [DecidableEq Q] [DecidableEq Γ]
    [Fintype Q] [Fintype Γ] (T : Template d Q Γ) (i : Fin d) (u : ℤ) (k : ℕ) :
    (outStep T i u k).C.size = Fintype.card Γ + 1 := by
  simp [outStep, Circuit.size, orMaskGates_length, Finset.length_toList]

lemma outStep_sem_eq {d : ℕ} {Q Γ : Type} [DecidableEq Q] [DecidableEq Γ]
    [Fintype Q] [Fintype Γ] (T : Template d Q Γ) (i : Fin d) (u : ℤ) (k : ℕ)
    (c : Cfg d Q Γ) (x : ℕ → Bool) (V : Reg d Q Γ → Bool)
    (hV : ∀ a : Γ, V (Reg.cell i u a) = encCfg c x (Reg.cell i u a)) :
    (outStep T i u k).sem V (Reg.out k) = T.dec (c.tape i u) := by
  set Γl := (Finset.univ : Finset Γ).toList with hΓl
  set m := Γl.length with hm
  set pred : ℕ → Bool := fun j => T.dec (Γl.getD j T.blank) with hpred
  set xs := (Γl.map (fun a => Reg.cell i u a)).map V with hxs
  have hxsl : xs.length = m := by simp [hxs, hm]
  have hxs_getD : ∀ t < m, xs.getD t false = decide (c.tape i u = Γl.getD t T.blank) := by
    intro t ht
    have ht' : t < Γl.length := ht
    have h1 : xs.getD t false = V (Reg.cell i u (Γl[t]'ht')) := by
      simp [hxs, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem ht']
    have h2 : Γl.getD t T.blank = Γl[t]'ht' := by
      simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem ht']
    rw [h1, h2, hV, encCfg]
  have hev := orMaskGates_eval m pred xs hxsl m le_rfl
  have hmem_out : Reg.out k ∈ (outStep T i u k).Ωo := List.mem_singleton.mpr rfl
  unfold Step.sem
  simp only [hmem_out, ite_true]
  simp only [outStep, List.idxOf_cons_self, Circuit.eval,
    List.map_cons, List.map_nil, List.getD_cons_zero]
  change (wires xs (orMaskGates m pred m)).getD (m + m) false = T.dec (c.tape i u)
  rw [hev]
  have hmem : c.tape i u ∈ Γl := Finset.mem_toList.mpr (Finset.mem_univ _)
  obtain ⟨t0, ht0, hΓt0⟩ := List.getElem_of_mem hmem
  cases hd : T.dec (c.tape i u)
  · apply decide_eq_false
    rintro ⟨t, ht, hpt, hxt⟩
    rw [hxs_getD t ht] at hxt
    have hxt' : c.tape i u = Γl.getD t T.blank := of_decide_eq_true hxt
    simp only [hpred, ← hxt', hd] at hpt
    exact Bool.false_ne_true hpt
  · apply decide_eq_true
    refine ⟨t0, ht0, ?_, ?_⟩
    · have : Γl.getD t0 T.blank = c.tape i u := by
        simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem ht0, hΓt0]
      simp only [hpred, this, hd]
    · rw [hxs_getD t0 ht0]
      apply decide_eq_true
      simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem ht0, hΓt0]

lemma outStep_sem_ne {d : ℕ} {Q Γ : Type} [DecidableEq Q] [DecidableEq Γ]
    [Fintype Q] [Fintype Γ] (T : Template d Q Γ) (i : Fin d) (u : ℤ) (k : ℕ)
    (V : Reg d Q Γ → Bool) {r : Reg d Q Γ} (hr : r ≠ Reg.out k) :
    (outStep T i u k).sem V r = V r := by
  unfold Step.sem
  simp [outStep, hr]

/-- The list of output-decoding steps for `k = 0, ..., r - 1`. -/
noncomputable def outProg {d : ℕ} {Q Γ : Type} [DecidableEq Q] [DecidableEq Γ]
    [Fintype Q] [Fintype Γ] (T : Template d Q Γ) (n : ℕ) : ℕ → List (Step (Reg d Q Γ))
  | 0 => []
  | r + 1 => outProg T n r ++ [outStep T (T.outLoc n r).1 (T.outLoc n r).2 r]

lemma outProg_size {d : ℕ} {Q Γ : Type} [DecidableEq Q] [DecidableEq Γ]
    [Fintype Q] [Fintype Γ] (T : Template d Q Γ) (n r : ℕ) :
    progSize (outProg T n r) = r * (Fintype.card Γ + 1) := by
  induction r with
  | zero => simp [outProg, progSize]
  | succ r ih =>
    simp only [outProg, progSize, List.map_append, List.map_cons, List.map_nil,
      List.sum_append, List.sum_cons, List.sum_nil, add_zero] at ih ⊢
    rw [ih, outStep_size]
    ring

lemma outProg_sem {d : ℕ} {Q Γ : Type} [DecidableEq Q] [DecidableEq Γ]
    [Fintype Q] [Fintype Γ] (T : Template d Q Γ) (n : ℕ) (c : Cfg d Q Γ) (x : ℕ → Bool)
    (V : Reg d Q Γ → Bool)
    (hV : ∀ k < 2 * n, ∀ a : Γ,
      V (Reg.cell (T.outLoc n k).1 (T.outLoc n k).2 a) =
        encCfg c x (Reg.cell (T.outLoc n k).1 (T.outLoc n k).2 a)) :
    ∀ r ≤ 2 * n,
      (∀ i u a, progSem (outProg T n r) V (Reg.cell i u a) = V (Reg.cell i u a)) ∧
      (∀ k < r, progSem (outProg T n r) V (Reg.out k) =
        T.dec (c.tape (T.outLoc n k).1 (T.outLoc n k).2)) := by
  intro r
  induction r with
  | zero => intro _; exact ⟨fun _ _ _ => rfl, fun _ hk => by omega⟩
  | succ r ih =>
    intro hr
    obtain ⟨ih1, ih2⟩ := ih (by omega)
    have hps : ∀ reg, progSem (outProg T n (r + 1)) V reg =
        (outStep T (T.outLoc n r).1 (T.outLoc n r).2 r).sem (progSem (outProg T n r) V) reg := by
      intro reg; simp [outProg, progSem, List.foldl_append]
    refine ⟨?_, ?_⟩
    · intro i u a
      rw [hps, outStep_sem_ne _ _ _ _ _ (by simp), ih1]
    · intro k hk
      rw [hps]
      by_cases hkr : k = r
      · subst hkr
        exact outStep_sem_eq T _ _ _ c x _ (fun a => by rw [ih1]; exact hV k (by omega) a)
      · rw [outStep_sem_ne _ _ _ _ _ (by simp [hkr])]
        exact ih2 k (by omega)

lemma liveRegs_length {d : ℕ} {Q Γ : Type} [DecidableEq Q] [DecidableEq Γ]
    [Fintype Q] [Fintype Γ] (Cells : Finset (Fin d × ℤ)) :
    (liveRegs (Q := Q) (Γ := Γ) Cells).length =
      Cells.card * (Fintype.card Γ + 1) + Fintype.card Q := by
  unfold liveRegs
  rw [List.length_append, List.length_map, Finset.length_toList, Finset.card_univ]
  congr 1
  rw [length_flatMap_const _ _ (Fintype.card Γ + 1) (fun c _ => by
    simp [Finset.length_toList])]
  rw [Finset.length_toList]

/-- Unrolling: given step simulation, any oblivious multitape machine running for `τ` steps is
equivalent to a Boolean circuit of fan-in and fan-out at most 2 with at most
`unrollConst (Fintype.card Q) (Fintype.card Γ) d * (τ + n + 1)` gates. -/
theorem unroll_of_stepsim (hStep : I_StepSim) : I_Unroll := by
  intro d Q Γ _ _ _ _ T n τ hObl
  let x0 : ℕ → Bool := fun _ => false
  let visitCells : Finset (Fin d × ℤ) :=
    (Finset.range (τ + 1)).biUnion fun t =>
      Finset.univ.image fun i : Fin d => (i, (runCfg T n x0 t).head i)
  let outCells : Finset (Fin d × ℤ) := (Finset.range (2 * n)).image (T.outLoc n)
  let Cells : Finset (Fin d × ℤ) := visitCells ∪ outCells
  have hCells_visit : ∀ x t, t ≤ τ → ∀ i, (i, (runCfg T n x t).head i) ∈ Cells := by
    intro x t ht i
    apply Finset.mem_union_left
    refine Finset.mem_biUnion.mpr ⟨t, Finset.mem_range.mpr (by omega), ?_⟩
    refine Finset.mem_image.mpr ⟨i, Finset.mem_univ i, ?_⟩
    have hh := hObl x x0 t ht
    rw [hh]
  have hCells_out : ∀ k < 2 * n, T.outLoc n k ∈ Cells := by
    intro k hk
    apply Finset.mem_union_right
    exact Finset.mem_image.mpr ⟨k, Finset.mem_range.mpr hk, rfl⟩
  have hCells_card : Cells.card ≤ (τ + 1) * d + 2 * n := by
    have h1 : visitCells.card ≤ (τ + 1) * d := by
      calc visitCells.card
          ≤ ∑ _t ∈ Finset.range (τ + 1),
              (Finset.univ.image fun i : Fin d => (i, (runCfg T n x0 _t).head i)).card :=
            Finset.card_biUnion_le
        _ ≤ ∑ _t ∈ Finset.range (τ + 1), d := by
            refine Finset.sum_le_sum fun t _ => ?_
            exact Finset.card_image_le.trans (by simp)
        _ = (τ + 1) * d := by simp
    have h2 : outCells.card ≤ 2 * n :=
      Finset.card_image_le.trans (by simp)
    exact (Finset.card_union_le _ _).trans (Nat.add_le_add h1 h2)
  obtain ⟨Pmid, hPmid_size, _, hPmid_sem⟩ := hStep T n τ Cells hObl hCells_visit
  let sInit := initStep T n Cells
  let Pout := outProg T n (2 * n)
  let P : List (Step (Reg d Q Γ)) := sInit :: Pmid ++ Pout
  let st0 : St (Reg d Q Γ) :=
    ⟨[Gate.const false], fun r => match r with
      | .inp k => if k < 2 * n then k else 2 * n
      | _ => 2 * n⟩
  let stF := build (2 * n) P st0
  let C0 : Circuit (2 * n) := ⟨stF.gs, (List.range (2 * n)).map (fun k => stF.ρ (Reg.out k))⟩
  have hInv0 : ∀ x : ℕ → Bool,
      let V0 : Reg d Q Γ → Bool := fun r => match r with
        | .inp k => if k < 2 * n then x k else false
        | _ => false
      Inv (2 * n) ((List.range (2 * n)).map x) st0 V0 := by
    intro x V0
    have hconst : (wires ((List.range (2 * n)).map x) [Gate.const false]).getD (2 * n) false = false := by
      have hlen : ((List.range (2 * n)).map x).length = 2 * n := by simp
      rw [← hlen]
      simp [wires, Gate.eval, List.getD_eq_getElem?_getD]
    refine ⟨by simp, ?_, ?_⟩
    · intro i hi s hs
      simp only [st0, List.length_singleton, Nat.lt_one_iff] at hi
      subst hi
      simp [st0, Gate.srcs] at hs
    · intro r
      cases r with
      | inp k =>
        by_cases hk : k < 2 * n
        · refine ⟨by simp only [st0, hk, ite_true, List.length_singleton]; omega, ?_⟩
          simp only [st0, hk, ite_true, V0]
          rw [wires_getD_lt _ _ (by simp; omega)]
          simp [List.getD_eq_getElem?_getD, hk]
        · refine ⟨by simp only [st0, hk, ite_false, List.length_singleton]; omega, ?_⟩
          simp only [st0, hk, ite_false, V0]
          exact hconst
      | cell i u a =>
        exact ⟨by simp only [st0, List.length_singleton]; omega, hconst⟩
      | mark i u =>
        exact ⟨by simp only [st0, List.length_singleton]; omega, hconst⟩
      | st q =>
        exact ⟨by simp only [st0, List.length_singleton]; omega, hconst⟩
      | out k =>
        exact ⟨by simp only [st0, List.length_singleton]; omega, hconst⟩
  have hlem := fun x : ℕ → Bool => lemma1 P st0
    (fun r => match r with | .inp k => if k < 2 * n then x k else false | _ => false) (hInv0 x)
  have hC0_wf : C0.WF := by
    obtain ⟨⟨_, hGWF, hρ⟩, _⟩ := hlem x0
    refine ⟨hGWF, ?_⟩
    intro o ho
    simp only [C0, List.mem_map, List.mem_range] at ho
    obtain ⟨k, _, rfl⟩ := ho
    exact (hρ (Reg.out k)).1
  have hC0_out : C0.outs.length = 2 * n := by simp [C0]
  have hC0_eval : ∀ x : ℕ → Bool, C0.eval ((List.range (2 * n)).map x) =
      (List.range (2 * n)).map
        (fun k => T.dec ((runCfg T n x τ).tape (T.outLoc n k).1 (T.outLoc n k).2)) := by
    intro x
    let V0 : Reg d Q Γ → Bool := fun r => match r with
      | .inp k => if k < 2 * n then x k else false
      | _ => false
    obtain ⟨⟨_, _, hρ⟩, _⟩ := hlem x
    have hInitAgree : AgreeOn (CellRegs Cells) (sInit.sem V0) (encCfg (T.init n x) x) := by
      intro r hr
      have hrlive : r ∈ liveRegs Cells := by
        rcases hr with ⟨i, u, a, rfl, hiu⟩ | ⟨q, rfl⟩
        · exact mem_liveRegs.mpr (Or.inl ⟨i, u, hiu, Or.inr ⟨a, rfl⟩⟩)
        · exact mem_liveRegs.mpr (Or.inr ⟨q, rfl⟩)
      exact initStep_sem T n Cells x V0 (fun k hk => by simp [V0, hk]) hrlive
    have hMidAgree : AgreeOn (CellRegs Cells) (progSem Pmid (sInit.sem V0))
        (encCfg (runCfg T n x τ) x) := hPmid_sem x (sInit.sem V0) hInitAgree
    have hOutVal := (outProg_sem T n (runCfg T n x τ) x (progSem Pmid (sInit.sem V0))
      (fun k hk a => hMidAgree _ (Or.inl ⟨(T.outLoc n k).1, (T.outLoc n k).2, a, rfl,
        hCells_out k hk⟩)) (2 * n) le_rfl).2
    have hprog : progSem P V0 = progSem Pout (progSem Pmid (sInit.sem V0)) := by
      simp [P, progSem, List.foldl_append]
    unfold Circuit.eval
    simp only [C0, List.map_map]
    apply List.map_congr_left
    intro k hk
    have hk' : k < 2 * n := List.mem_range.mp hk
    show (wires ((List.range (2 * n)).map x) stF.gs).getD (stF.ρ (Reg.out k)) false = _
    rw [(hρ (Reg.out k)).2, hprog]
    exact hOutVal k hk'
  have hC0_size : C0.size = 1 + sInit.C.size + progSize Pmid + progSize Pout := by
    have hlen := (hlem x0).2
    show stF.gs.length = _
    rw [hlen]
    simp only [st0, List.length_singleton, P, progSize, List.map_cons, List.map_append,
      List.sum_cons, List.sum_append]
    omega
  obtain ⟨C', hWF', hFO', hOut', hSz', hEv'⟩ := fanout_two C0 hC0_wf
  refine ⟨C', hWF', hFO', by rw [hOut', hC0_out], ?_, ?_⟩
  · set q := Fintype.card Q
    set g := Fintype.card Γ
    set B := (q + d * g + 2) * (d + 1) * (g + 1) * 2 ^ (q + d * g)
    have hpow : 1 ≤ 2 ^ (q + d * g) := Nat.one_le_two_pow
    have h1 : 1 ≤ B := by
      have : 1 * 1 * 1 * 1 ≤ B := by
        apply Nat.mul_le_mul _ hpow
        apply Nat.mul_le_mul _ (by omega)
        exact Nat.mul_le_mul (by omega) (by omega)
      simpa using this
    have hdg : (d + 1) * (g + 1) ≤ B := by
      have : 1 * ((d + 1) * (g + 1)) * 1 ≤ (q + d * g + 2) * ((d + 1) * (g + 1)) * 2 ^ (q + d * g) := by
        apply Nat.mul_le_mul _ hpow
        exact Nat.mul_le_mul (by omega) le_rfl
      calc (d + 1) * (g + 1) = 1 * ((d + 1) * (g + 1)) * 1 := by ring
        _ ≤ (q + d * g + 2) * ((d + 1) * (g + 1)) * 2 ^ (q + d * g) := this
        _ = B := by ring
    have hg1 : g + 1 ≤ B := by
      calc g + 1 = 1 * (g + 1) := by ring
        _ ≤ (d + 1) * (g + 1) := Nat.mul_le_mul_right _ (by omega)
        _ ≤ B := hdg
    have hqB : q ≤ B := by
      have : q * 1 * 1 * 1 ≤ B := by
        apply Nat.mul_le_mul _ hpow
        apply Nat.mul_le_mul _ (by omega)
        exact Nat.mul_le_mul (by omega) (by omega)
      simpa using this
    have hstepB : (q + d * g) * 2 ^ (q + d * g) ≤ B := by
      have : (q + d * g) * 1 * 1 * 2 ^ (q + d * g) ≤ B := by
        apply Nat.mul_le_mul _ le_rfl
        apply Nat.mul_le_mul _ (by omega)
        exact Nat.mul_le_mul (by omega) (by omega)
      simpa using this
    have hsInit : sInit.C.size = Cells.card * (g + 1) + q := by
      simp [sInit, initStep, Circuit.size, liveRegs_length, q, g]
    have hsOut : progSize Pout = 2 * n * (g + 1) := outProg_size T n (2 * n)
    have hStepSize : progSize Pmid ≤ 5 * B * τ := by
      calc progSize Pmid ≤ stepConst q g d * τ := hPmid_size
        _ = 5 * ((q + d * g) * 2 ^ (q + d * g)) * τ := by unfold stepConst; ring
        _ ≤ 5 * B * τ := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hstepB)
    have hCellsTerm : Cells.card * (g + 1) ≤ (τ + 1) * B + 2 * n * B := by
      have hA : (τ + 1) * d * (g + 1) ≤ (τ + 1) * B := by
        calc (τ + 1) * d * (g + 1) = (τ + 1) * (d * (g + 1)) := by ring
          _ ≤ (τ + 1) * ((d + 1) * (g + 1)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (by omega))
          _ ≤ (τ + 1) * B := Nat.mul_le_mul_left _ hdg
      have hC : 2 * n * (g + 1) ≤ 2 * n * B := Nat.mul_le_mul_left _ hg1
      calc Cells.card * (g + 1) ≤ ((τ + 1) * d + 2 * n) * (g + 1) :=
            Nat.mul_le_mul_right _ hCells_card
        _ = (τ + 1) * d * (g + 1) + 2 * n * (g + 1) := by ring
        _ ≤ (τ + 1) * B + 2 * n * B := Nat.add_le_add hA hC
    have hOutTerm : progSize Pout ≤ 2 * n * B := by
      rw [hsOut]; exact Nat.mul_le_mul_left _ hg1
    have hC0_le : C0.size ≤ B + ((τ + 1) * B + 2 * n * B) + B + 5 * B * τ + 2 * n * B := by
      rw [hC0_size, hsInit]
      omega
    have hnB : 8 * n ≤ 8 * n * B := by
      calc 8 * n = 8 * n * 1 := by ring
        _ ≤ 8 * n * B := Nat.mul_le_mul_left _ h1
    have hC' : C'.size ≤ 3 * C0.size + 8 * n := by
      rw [hC0_out] at hSz'
      omega
    calc C'.size ≤ 3 * C0.size + 8 * n := hC'
      _ ≤ 3 * (B + ((τ + 1) * B + 2 * n * B) + B + 5 * B * τ + 2 * n * B) + 8 * n * B := by
          omega
      _ = 18 * (B * τ) + 20 * (B * n) + 9 * B := by ring
      _ ≤ 1000 * (B * τ) + 1000 * (B * n) + 1000 * B := by omega
      _ = unrollConst q g d * (τ + n + 1) := by unfold unrollConst; ring
  · intro x
    rw [hEv' _ (by simp), hC0_eval x]

end U10R7
