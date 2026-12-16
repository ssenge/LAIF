import Mathlib
import Targets.QModel
import Units.T12_Circ

/-!
# Replacing the oracle of a circuit by a lookup gadget

A query to an oracle `G` is replaced by a classical lookup circuit that computes a preimage `F z` of the
query string `z` in a clean block, one query to the real oracle `O` with `O (F z) = G z`, and the same
lookup again to clean the block. The lookup takes its input directly from the query register.
-/

namespace Targets
open scoped Classical

section Subst
variable {nS nΦ m l : ℕ}

theorem xorInto_of_not {n k : ℕ} (out : Fin k → Fin n) (v : Bits k) (b : Bits n) (q : Fin n)
    (h : ∀ j, out j ≠ q) : xorInto out v b q = b q := by
  have : ¬ ∃ j, out j = q ∧ v j = true := fun ⟨j, hj, _⟩ => h j hj
  simp [xorInto, this]

theorem xorInto_out {n k : ℕ} (out : Fin k → Fin n) (hout : Function.Injective out) (v : Bits k)
    (b : Bits n) (a : Fin k) : xorInto out v b (out a) = xor (b (out a)) (v a) := by
  have : (∃ j, out j = out a ∧ v j = true) ↔ v a = true :=
    ⟨fun ⟨j, hj, hv⟩ => by rw [hout hj] at hv; exact hv, fun h => ⟨a, rfl, h⟩⟩
  simp [xorInto, this]

theorem xorInto_twice {n k : ℕ} (out : Fin k → Fin n) (v : Bits k) (b : Bits n) :
    xorInto out v (xorInto out v b) = b := by
  funext q; simp [xorInto]

/-- Positions of the lookup circuit: the input register lies on the query register, the rest in the block. -/
noncomputable def embedE (inp : Fin m → Fin nS) (inΦ : Fin m → Fin nΦ) (q : Fin nΦ) : Fin (nS + nΦ) :=
  if h : ∃ j, inΦ j = q then Fin.castAdd nΦ (inp h.choose) else Fin.natAdd nS q

theorem embedE_in (inp : Fin m → Fin nS) {inΦ : Fin m → Fin nΦ} (hin : Function.Injective inΦ) (j : Fin m) :
    embedE inp inΦ (inΦ j) = Fin.castAdd nΦ (inp j) := by
  have h : ∃ j', inΦ j' = inΦ j := ⟨j, rfl⟩
  unfold embedE
  rw [dif_pos h, hin h.choose_spec]

theorem embedE_out (inp : Fin m → Fin nS) {inΦ : Fin m → Fin nΦ} (q : Fin nΦ) (hq : ∀ j, inΦ j ≠ q) :
    embedE inp inΦ q = Fin.natAdd nS q := by
  have h : ¬ ∃ j', inΦ j' = q := fun ⟨j, hj⟩ => hq j hj
  unfold embedE
  rw [dif_neg h]

theorem embedE_inj {inp : Fin m → Fin nS} {inΦ : Fin m → Fin nΦ} (hinp : Function.Injective inp)
    (hin : Function.Injective inΦ) : Function.Injective (embedE inp inΦ) := by
  intro q1 q2 h
  by_cases h1 : ∃ j, inΦ j = q1 <;> by_cases h2 : ∃ j, inΦ j = q2
  · obtain ⟨j1, rfl⟩ := h1
    obtain ⟨j2, rfl⟩ := h2
    rw [embedE_in inp hin, embedE_in inp hin] at h
    exact congrArg inΦ (hinp (Fin.castAdd_injective _ _ h))
  · obtain ⟨j1, rfl⟩ := h1
    rw [embedE_in inp hin, embedE_out inp q2 (fun j hj => h2 ⟨j, hj⟩)] at h
    exact (natAdd_ne_castAdd nΦ (inp j1) q2 h.symm).elim
  · obtain ⟨j2, rfl⟩ := h2
    rw [embedE_in inp hin, embedE_out inp q1 (fun j hj => h1 ⟨j, hj⟩)] at h
    exact (natAdd_ne_castAdd nΦ (inp j2) q1 h).elim
  · rw [embedE_out inp q1 (fun j hj => h1 ⟨j, hj⟩), embedE_out inp q2 (fun j hj => h2 ⟨j, hj⟩)] at h
    exact Fin.ext (by have := congrArg Fin.val h; simpa using this)

/-- The gadget replacing a query with registers `inp` and `out`. -/
noncomputable def gadget (cs : List (CG nΦ)) (inΦ outΦ : Fin m → Fin nΦ) (inp : Fin m → Fin nS)
    (out : Fin l → Fin nS) : Circ (nS + nΦ) m l :=
  (cs.map (CG.map (embedE inp inΦ))).map CG.toI ++
    [Instr.query (fun a => embedE inp inΦ (outΦ a)) (fun j => Fin.castAdd nΦ (out j))] ++
    (cs.map (CG.map (embedE inp inΦ))).map CG.toI

theorem effC_lookup {a k : ℕ} (cs : List (CG nΦ)) (hcs : ∀ c ∈ cs, c.WF) (inΦ : Fin a → Fin nΦ)
    (outΦ : Fin k → Fin nΦ) (FΦ : Bits a → Bits k) (hC : Computes noOracle (cs.map CG.toI) inΦ outΦ FΦ) (b : Bits nΦ)
    (hb : ∀ q, (∀ j, inΦ j ≠ q) → (∀ j, outΦ j ≠ q) → b q = false) :
    effC cs b = xorInto outΦ (FΦ (readReg inΦ b)) b := by
  have := computes_effs (cs.map CG.toI) (effC_wf_perm cs hcs) inΦ outΦ FΦ hC b hb
  rwa [effs_map_toI] at this

section
variable (cs : List (CG nΦ)) (hcs : ∀ c ∈ cs, c.WF) {inΦ outΦ : Fin m → Fin nΦ}
  (hin : Function.Injective inΦ) (hout : Function.Injective outΦ) (hd : ∀ x y, inΦ x ≠ outΦ y)
  (FΦ : Bits m → Bits m) (hC : Computes noOracle (cs.map CG.toI) inΦ outΦ FΦ)
  {inp : Fin m → Fin nS} (hinp : Function.Injective inp) {out : Fin l → Fin nS}
  (hdo : ∀ a j, inp a ≠ out j)

include hin hdo in
theorem castAdd_out_ne_embedE (j : Fin l) (q : Fin nΦ) :
    Fin.castAdd nΦ (out j) ≠ embedE inp inΦ q := by
  by_cases h : ∃ j', inΦ j' = q
  · obtain ⟨j', rfl⟩ := h
    rw [embedE_in inp hin]
    exact fun h' => hdo j' j (Fin.castAdd_injective _ _ h').symm
  · rw [embedE_out inp q (fun j hj => h ⟨j, hj⟩)]
    exact fun h' => natAdd_ne_castAdd nΦ (out j) q h'.symm

include hcs hin hout hd hC hinp hdo in
theorem gadget_effs (Or G : Bits m → Bits l) (hFG : ∀ z, Or (FΦ z) = G z) (c : Bits (nS + nΦ))
    (hc : Blank nΦ c) :
    effs Or (gadget cs inΦ outΦ inp out) c =
      xorInto (fun j => Fin.castAdd nΦ (out j)) (G (fun a => c (Fin.castAdd nΦ (inp a)))) c := by
  have he : Function.Injective (embedE inp inΦ) := embedE_inj hinp hin
  set e := embedE inp inΦ with he_def
  unfold gadget
  rw [effs_append, effs_append, effs_map_toI, effs_map_toI]
  set z : Bits m := fun a => c (Fin.castAdd nΦ (inp a)) with hz
  have hcc : ∀ q, (∀ j, inΦ j ≠ q) → c (e q) = false := fun q hq => by
    rw [he_def, embedE_out inp q hq]; exact hc _
  have hzero : ∀ q, (∀ j, inΦ j ≠ q) → (∀ j, outΦ j ≠ q) → (c ∘ e) q = false :=
    fun q hq _ => hcc q hq
  have hread : readReg inΦ (c ∘ e) = z := by
    funext j; simp [readReg, hz, he_def, embedE_in inp hin]
  have hL : effC cs (c ∘ e) = xorInto outΦ (FΦ z) (c ∘ e) := by
    rw [effC_lookup cs hcs inΦ outΦ FΦ hC _ hzero, hread]
  obtain ⟨h1, h1'⟩ := effC_map e he cs c
  set c1 := effC (cs.map (CG.map e)) c with hc1
  rw [hL] at h1
  have hq1 : (fun a => c1 (e (outΦ a))) = FΦ z := by
    funext a
    have := congrFun h1 (outΦ a)
    simp only [Function.comp] at this
    rw [this, xorInto_out outΦ hout]
    simp only [Function.comp]
    rw [hcc _ (fun j => hd j a)]
    simp
  have hstep : effs Or [Instr.query (fun a => e (outΦ a)) (fun j => Fin.castAdd nΦ (out j))] c1 =
      xorInto (fun j => Fin.castAdd nΦ (out j)) (G z) c1 := by
    show xorInto _ (Or fun a => c1 (e (outΦ a))) c1 = _
    rw [hq1, hFG]
  rw [hstep]
  set c2 := xorInto (fun j => Fin.castAdd nΦ (out j)) (G z) c1 with hc2
  obtain ⟨h3, h3'⟩ := effC_map e he cs c2
  have hc2e : c2 ∘ e = c1 ∘ e := by
    funext q
    exact xorInto_of_not _ _ _ _ (fun j => castAdd_out_ne_embedE hin hdo j q)
  have hL2 : effC cs (c2 ∘ e) = c ∘ e := by
    rw [hc2e, h1]
    have hz2 : ∀ q, (∀ j, inΦ j ≠ q) → (∀ j, outΦ j ≠ q) →
        (xorInto outΦ (FΦ z) (c ∘ e)) q = false := fun q hq hq' => by
      rw [xorInto_of_not _ _ _ _ hq']; exact hzero q hq hq'
    rw [effC_lookup cs hcs inΦ outΦ FΦ hC _ hz2]
    have : readReg inΦ (xorInto outΦ (FΦ z) (c ∘ e)) = z := by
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

include hcs hin hout hd hinp hdo in
theorem gadget_perm_wf (houtS : Function.Injective out) :
    ∀ i ∈ gadget cs inΦ outΦ inp out, i.IsPerm ∧ i.WF := by
  have he : Function.Injective (embedE inp inΦ) := embedE_inj hinp hin
  have hrel : ∀ i ∈ (cs.map (CG.map (embedE inp inΦ))).map (CG.toI : CG (nS + nΦ) → Instr _ m l),
      i.IsPerm ∧ i.WF :=
    effC_wf_perm _ (fun c hc => by
      obtain ⟨c', hc', rfl⟩ := List.mem_map.mp hc
      exact CG.wf_map _ he c' (hcs c' hc'))
  intro i hi
  unfold gadget at hi
  simp only [List.mem_append, List.mem_singleton] at hi
  rcases hi with (hi | rfl) | hi
  · exact hrel i hi
  · refine ⟨trivial, ?_, ?_, ?_⟩
    · exact he.comp hout
    · exact fun a b h => houtS (Fin.castAdd_injective _ _ h)
    · exact fun a j h => castAdd_out_ne_embedE hin hdo j (outΦ a) h.symm
  · exact hrel i hi

theorem blank_xor (k : ℕ) {n : ℕ} {l : ℕ} (b : Bits (n + k)) (out : Fin l → Fin n) (v : Bits l) :
    Blank k (xorInto (fun j => Fin.castAdd k (out j)) v b) ↔ Blank k b := by
  unfold Blank
  refine forall_congr' fun j => ?_
  have : ¬ ∃ j', Fin.castAdd k (out j') = Fin.natAdd n j ∧ v j' = true := fun ⟨j', h, _⟩ =>
    natAdd_ne_castAdd k (out j') j h.symm
  simp [xorInto, this]

theorem restr_xor (k : ℕ) {n : ℕ} {l : ℕ} (b : Bits (n + k)) (out : Fin l → Fin n) (v : Bits l) :
    restr k (xorInto (fun j => Fin.castAdd k (out j)) v b) = xorInto out v (restr k b) := by
  funext q
  simp [restr, xorInto, Fin.ext_iff]

include hcs hin hout hd hC hinp hdo in
theorem gadget_run (houtS : Function.Injective out) (Or G : Bits m → Bits l)
    (hFG : ∀ z, Or (FΦ z) = G z) (ψ : Bits nS → ℂ) :
    run Or (gadget cs inΦ outΦ inp out) (extZ nΦ ψ) = extZ nΦ ((Instr.query inp out).apply G ψ) := by
  have hpw := gadget_perm_wf cs hcs hin hout hd hinp hdo houtS
  rw [run_perm Or _ (fun i hi => (hpw i hi).1)]
  funext b
  by_cases hb : Blank nΦ b
  · set zb : Bits m := fun a => b (Fin.castAdd nΦ (inp a)) with hzb
    set c0 := xorInto (fun j => Fin.castAdd nΦ (out j)) (G zb) b with hc0
    have hbl : Blank nΦ c0 := (blank_xor nΦ b out _).mpr hb
    have hzc : (fun a => c0 (Fin.castAdd nΦ (inp a))) = zb := by
      funext a
      exact xorInto_of_not _ _ _ _ (fun j h => hdo a j (Fin.castAdd_injective _ _ h).symm)
    have h1 := gadget_effs cs hcs hin hout hd FΦ hC hinp hdo Or G hFG c0 hbl
    rw [hzc, hc0, xorInto_twice] at h1
    have h2 : effs Or (gadget cs inΦ outΦ inp out).reverse b = c0 := by
      rw [← h1]; exact effs_rev_effs Or _ hpw c0
    rw [h2]
    show (if Blank nΦ c0 then ψ (restr nΦ c0) else 0) =
      (if Blank nΦ b then ((Instr.query inp out).apply G ψ) (restr nΦ b) else 0)
    rw [if_pos hbl, if_pos hb, hc0, restr_xor]
    rfl
  · have : ¬ Blank nΦ (effs Or (gadget cs inΦ outΦ inp out).reverse b) := by
      intro hbl
      have h1 := gadget_effs cs hcs hin hout hd FΦ hC hinp hdo Or G hFG _ hbl
      rw [effs_effs_rev Or _ hpw] at h1
      exact hb (h1 ▸ (blank_xor nΦ _ out _).mpr hbl)
    simp only [extZ, if_neg this, if_neg hb]

end

theorem Instr.apply_oracle_irrel (O O' : Bits m → Bits l) (i : Instr nS m l) (hi : i.isQuery = false)
    (ψ : Bits nS → ℂ) : i.apply O ψ = i.apply O' ψ := by
  cases i <;> first | rfl | (simp [Instr.isQuery] at hi)

/-- The circuit after replacing every query by the gadget. -/
noncomputable def subI (cs : List (CG nΦ)) (inΦ outΦ : Fin m → Fin nΦ) : Instr nS m l → Circ (nS + nΦ) m l
  | .query inp out => gadget cs inΦ outΦ inp out
  | i => [i.lift nΦ]

/-- Substituted circuit. -/
noncomputable def substC (cs : List (CG nΦ)) (inΦ outΦ : Fin m → Fin nΦ) (S : Circ nS m l) :
    Circ (nS + nΦ) m l := S.flatMap (subI cs inΦ outΦ)

theorem subI_nonquery (cs : List (CG nΦ)) (inΦ outΦ : Fin m → Fin nΦ) (i : Instr nS m l)
    (hi : i.isQuery = false) : subI cs inΦ outΦ i = [i.lift nΦ] := by
  cases i <;> first | rfl | (simp [Instr.isQuery] at hi)

section
variable (cs : List (CG nΦ)) (hcs : ∀ c ∈ cs, c.WF) {inΦ outΦ : Fin m → Fin nΦ}
  (hin : Function.Injective inΦ) (hout : Function.Injective outΦ) (hd : ∀ x y, inΦ x ≠ outΦ y)
  (FΦ : Bits m → Bits m) (hC : Computes noOracle (cs.map CG.toI) inΦ outΦ FΦ)

include hcs hin hout hd hC in
theorem substC_run (Or G : Bits m → Bits l) (hFG : ∀ z, Or (FΦ z) = G z) :
    ∀ (S : Circ nS m l), (∀ i ∈ S, i.WF) → ∀ ψ : Bits nS → ℂ,
      run Or (substC cs inΦ outΦ S) (extZ nΦ ψ) = extZ nΦ (run G S ψ)
  | [], _, ψ => by simp [substC, run]
  | i :: S, h, ψ => by
      have hS : ∀ j ∈ S, j.WF := fun j hj => h j (by simp [hj])
      have hi := h i (by simp)
      have IH := substC_run Or G hFG S hS
      unfold substC at IH ⊢
      rw [List.flatMap_cons, run_append_circ, run_cons]
      by_cases hq : i.isQuery = true
      · cases i with
        | query inp out =>
          have := gadget_run cs hcs hin hout hd FΦ hC hi.1 hi.2.2 hi.2.1 Or G hFG ψ
          simp only [subI]
          rw [this]
          exact IH _
        | _ => simp [Instr.isQuery] at hq
      · have hq' : i.isQuery = false := by simpa using hq
        rw [subI_nonquery cs inΦ outΦ i hq']
        have h1 : run Or [i.lift nΦ] (extZ nΦ ψ) = extZ nΦ (i.apply G ψ) := by
          show (i.lift nΦ).apply Or (extZ nΦ ψ) = _
          rw [Instr.apply_lift, Instr.apply_oracle_irrel Or G i hq']
        rw [h1]
        exact IH _

end

theorem countP_toI (cs : List (CG nΦ)) (m l : ℕ) :
    ((cs.map (CG.toI : CG nΦ → Instr nΦ m l)).countP Instr.isQuery) = 0 := by
  rw [List.countP_eq_zero]
  intro a ha
  obtain ⟨c, _, rfl⟩ := List.mem_map.mp ha
  cases c <;> simp [CG.toI, Instr.isQuery]

theorem countP_toI' {N : ℕ} (cs : List (CG N)) :
    ((cs.map (CG.toI : CG N → Instr N m l)).countP Instr.isQuery) = 0 := countP_toI cs m l

theorem queries_gadget (cs : List (CG nΦ)) (inΦ outΦ : Fin m → Fin nΦ) (inp : Fin m → Fin nS)
    (out : Fin l → Fin nS) : queries (gadget cs inΦ outΦ inp out) = 1 := by
  unfold queries gadget
  rw [List.countP_append, List.countP_append, countP_toI']
  simp [Instr.isQuery]

theorem length_gadget (cs : List (CG nΦ)) (inΦ outΦ : Fin m → Fin nΦ) (inp : Fin m → Fin nS)
    (out : Fin l → Fin nS) : (gadget cs inΦ outΦ inp out).length = 2 * cs.length + 1 := by
  unfold gadget
  simp
  omega

theorem queries_substC (cs : List (CG nΦ)) (inΦ outΦ : Fin m → Fin nΦ) :
    ∀ S : Circ nS m l, queries (substC cs inΦ outΦ S) = queries S
  | [] => by simp [substC, queries]
  | i :: S => by
      have IH := queries_substC cs inΦ outΦ S
      unfold substC at IH ⊢
      unfold queries at IH ⊢
      rw [List.flatMap_cons, List.countP_append, List.countP_cons, IH]
      by_cases hq : i.isQuery = true
      · cases i with
        | query inp out =>
          have := queries_gadget cs inΦ outΦ inp out
          unfold queries at this
          simp only [subI]
          rw [this]; simp [Instr.isQuery]; omega
        | _ => simp [Instr.isQuery] at hq
      · have hq' : i.isQuery = false := by simpa using hq
        rw [subI_nonquery cs inΦ outΦ i hq']
        simp [Instr.lift_isQuery, hq']

theorem length_substC (cs : List (CG nΦ)) (inΦ outΦ : Fin m → Fin nΦ) :
    ∀ S : Circ nS m l, (substC cs inΦ outΦ S).length ≤ S.length + 2 * cs.length * queries S
  | [] => by simp [substC, queries]
  | i :: S => by
      have IH := length_substC cs inΦ outΦ S
      unfold substC at IH ⊢
      rw [List.flatMap_cons, List.length_append]
      unfold queries at IH ⊢
      rw [List.countP_cons, List.length_cons]
      by_cases hq : i.isQuery = true
      · cases i with
        | query inp out =>
          simp only [subI, length_gadget, Instr.isQuery]
          simp only [List.countP_cons_of_pos, if_true, List.length_cons]
          nlinarith
        | _ => simp [Instr.isQuery] at hq
      · have hq' : i.isQuery = false := by simpa using hq
        rw [subI_nonquery cs inΦ outΦ i hq']
        simp only [hq', List.length_cons, List.length_nil, Bool.false_eq_true, if_false, add_zero]
        omega

theorem wf_substC (cs : List (CG nΦ)) (hcs : ∀ c ∈ cs, c.WF) {inΦ outΦ : Fin m → Fin nΦ}
    (hin : Function.Injective inΦ) (hout : Function.Injective outΦ) (hd : ∀ x y, inΦ x ≠ outΦ y)
    (S : Circ nS m l) (hS : ∀ i ∈ S, i.WF) : ∀ j ∈ substC cs inΦ outΦ S, j.WF := by
  intro j hj
  unfold substC at hj
  obtain ⟨i, hiS, hji⟩ := List.mem_flatMap.mp hj
  have hi := hS i hiS
  by_cases hq : i.isQuery = true
  · cases i with
    | query inp out =>
      simp only [subI] at hji
      exact (gadget_perm_wf cs hcs hin hout hd hi.1 hi.2.2 hi.2.1 j hji).2
    | _ => simp [Instr.isQuery] at hq
  · have hq' : i.isQuery = false := by simpa using hq
    rw [subI_nonquery cs inΦ outΦ i hq'] at hji
    simp at hji
    subst hji
    exact Instr.lift_wf nΦ i hi

end Subst
end Targets
