import Mathlib
import Targets.QModel
import Units.T12_Circ
import Units.T12_Subst
import U03M2_Lin
import U03M2_Sub
import U03M2_Gad

/-!
# Query substitution with a lookup controlled by a register

The lookup function depends on the value of a control register `ctl` of the circuit that no instruction
changes. Each query is replaced by the lookup gates reading the control register and the query register, one
query to the oracle on the block register, and the lookup gates again.
-/

namespace U03M2
open Targets
open scoped Classical

variable {nS nΦ w m k l : ℕ}

/-- No qubit of the register `ctl` is a target of the instruction. -/
def FrozenBy (ctl : Fin w → Fin nS) : Instr nS m l → Prop
  | .x i => ∀ j, ctl j ≠ i
  | .h i => ∀ j, ctl j ≠ i
  | .t i => ∀ j, ctl j ≠ i
  | .cnot _ j => ∀ q, ctl q ≠ j
  | .ccx _ _ k => ∀ q, ctl q ≠ k
  | .ry i _ => ∀ j, ctl j ≠ i
  | .cry _ i _ => ∀ j, ctl j ≠ i
  | .query _ out => ∀ q j, ctl q ≠ out j

/-- The query input register of the instruction does not meet the register `ctl`. -/
def QAvoid (ctl : Fin w → Fin nS) : Instr nS m l → Prop
  | .query inp _ => ∀ a j, inp a ≠ ctl j
  | _ => True

/-- The amplitude vector is supported on basis states whose control register holds `ρ`. -/
def Supp (ctl : Fin w → Fin nS) (ρ : Bits w) (ψ : Bits nS → ℂ) : Prop :=
  ∀ b, ψ b ≠ 0 → readReg ctl b = ρ

theorem readReg_update (ctl : Fin w → Fin nS) (b : Bits nS) (i : Fin nS) (v : Bool)
    (h : ∀ j, ctl j ≠ i) : readReg ctl (Function.update b i v) = readReg ctl b := by
  funext j; simp [readReg, Function.update_of_ne (h j)]

theorem readReg_xorInto (ctl : Fin w → Fin nS) (b : Bits nS) (out : Fin l → Fin nS) (v : Bits l)
    (h : ∀ q j, ctl q ≠ out j) : readReg ctl (xorInto out v b) = readReg ctl b := by
  funext j; exact xorInto_of_not _ _ _ _ (fun j' => (h j j').symm)

theorem supp_apply (ctl : Fin w → Fin nS) (ρ : Bits w) (O : Bits m → Bits l) (i : Instr nS m l)
    (hi : FrozenBy ctl i) (ψ : Bits nS → ℂ) (hψ : Supp ctl ρ ψ) : Supp ctl ρ (i.apply O ψ) := by
  intro b hb
  by_contra hne
  apply hb
  have hz : ∀ b', readReg ctl b' = readReg ctl b → ψ b' = 0 := by
    intro b' hb'
    by_contra h0
    exact hne (hb' ▸ hψ b' h0)
  cases i with
  | x i => exact hz _ (readReg_update ctl b i _ hi) |>.symm ▸ rfl
  | h i =>
    have := hz (Function.update b i false) (readReg_update ctl b i _ hi)
    have h2 := hz (Function.update b i true) (readReg_update ctl b i _ hi)
    simp [Instr.apply, this, h2]
  | t i => simp [Instr.apply, hz b rfl]
  | cnot i j => exact hz _ (readReg_update ctl b j _ hi)
  | ccx i j k => exact hz _ (readReg_update ctl b k _ hi)
  | ry i θ =>
    have := hz (Function.update b i false) (readReg_update ctl b i _ hi)
    have h2 := hz (Function.update b i true) (readReg_update ctl b i _ hi)
    simp [Instr.apply, this, h2]
  | cry c i θ =>
    have := hz (Function.update b i false) (readReg_update ctl b i _ hi)
    have h2 := hz (Function.update b i true) (readReg_update ctl b i _ hi)
    simp [Instr.apply, this, h2, hz b rfl]
  | query inp out => exact hz _ (readReg_xorInto ctl b out _ hi)

/-- The instruction as an instruction for a different oracle input width; queries give the empty list. -/
def retL (k : ℕ) : Instr nS m l → List (Instr nS k l)
  | .x i => [.x i]
  | .h i => [.h i]
  | .t i => [.t i]
  | .cnot i j => [.cnot i j]
  | .ccx i j q => [.ccx i j q]
  | .ry i θ => [.ry i θ]
  | .cry c i θ => [.cry c i θ]
  | .query _ _ => []

/-- Substitution of one instruction. -/
noncomputable def subK (cs : List (CG nΦ)) (ctl : Fin w → Fin nS) (ctlΦ : Fin w → Fin nΦ)
    (inΦ : Fin m → Fin nΦ) (outΦ : Fin k → Fin nΦ) : Instr nS m l → Circ (nS + nΦ) k l
  | .query inp out => gadgetG cs (Fin.append ctlΦ inΦ) outΦ (Fin.append ctl inp) out
  | i => (retL k i).map (Instr.lift nΦ)

/-- The circuit after replacing every query by the controlled lookup gadget. -/
noncomputable def substCtl (cs : List (CG nΦ)) (ctl : Fin w → Fin nS) (ctlΦ : Fin w → Fin nΦ)
    (inΦ : Fin m → Fin nΦ) (outΦ : Fin k → Fin nΦ) (S : Circ nS m l) : Circ (nS + nΦ) k l :=
  S.flatMap (subK cs ctl ctlΦ inΦ outΦ)

theorem subK_nonquery (cs : List (CG nΦ)) (ctl : Fin w → Fin nS) (ctlΦ : Fin w → Fin nΦ)
    (inΦ : Fin m → Fin nΦ) (outΦ : Fin k → Fin nΦ) (i : Instr nS m l) (hi : i.isQuery = false) :
    subK cs ctl ctlΦ inΦ outΦ i = (retL k i).map (Instr.lift nΦ) := by
  cases i <;> first | rfl | (simp [Instr.isQuery] at hi)

theorem retL_run (i : Instr nS m l) (hi : i.isQuery = false) (Or : Bits k → Bits l) (G : Bits m → Bits l)
    (ψ : Bits nS → ℂ) :
    run Or ((retL k i).map (Instr.lift nΦ)) (extZ nΦ ψ) = extZ nΦ (i.apply G ψ) := by
  cases i with
  | x q => exact Instr.apply_lift nΦ Or (Instr.x q) ψ
  | h q => exact Instr.apply_lift nΦ Or (Instr.h q) ψ
  | t q => exact Instr.apply_lift nΦ Or (Instr.t q) ψ
  | cnot q r => exact Instr.apply_lift nΦ Or (Instr.cnot q r) ψ
  | ccx q r s => exact Instr.apply_lift nΦ Or (Instr.ccx q r s) ψ
  | ry q θ => exact Instr.apply_lift nΦ Or (Instr.ry q θ) ψ
  | cry c q θ => exact Instr.apply_lift nΦ Or (Instr.cry c q θ) ψ
  | query _ _ => simp [Instr.isQuery] at hi

theorem retL_facts (i : Instr nS m l) (hi : i.isQuery = false) :
    ((retL k i).map (Instr.lift nΦ)).length = 1 ∧ queries ((retL k i).map (Instr.lift nΦ)) = 0 := by
  cases i <;> simp [retL, queries, Instr.lift, Instr.isQuery] at hi ⊢

theorem retL_wf (i : Instr nS m l) (hi : i.isQuery = false) (hw : i.WF) :
    ∀ j ∈ (retL k i).map (Instr.lift nΦ), j.WF := by
  intro j hj
  obtain ⟨j', hj', rfl⟩ := List.mem_map.mp hj
  apply Instr.lift_wf
  cases i <;> simp [retL, Instr.isQuery] at hi hj' <;> subst hj' <;> exact hw

section
variable (cs : List (CG nΦ)) (ctl : Fin w → Fin nS) {ctlΦ : Fin w → Fin nΦ} {inΦ : Fin m → Fin nΦ} {outΦ : Fin k → Fin nΦ}
  (F : Bits w → Bits m → Bits k)

/-- The lookup relation used by the gadget. -/
abbrev FΦ (F : Bits w → Bits m → Bits k) : Bits (w + m) → Bits k :=
  fun x => F (fun j => x (Fin.castAdd m j)) (fun j => x (Fin.natAdd w j))

theorem append_disj {a b c : ℕ} {α : Type*} (f : Fin a → α) (g : Fin b → α) (h : Fin c → α)
    (h1 : ∀ x y, f x ≠ h y) (h2 : ∀ x y, g x ≠ h y) : ∀ x y, Fin.append f g x ≠ h y := by
  intro x y
  induction x using Fin.addCases with
  | left i => simpa using h1 i y
  | right j => simpa using h2 j y

theorem readReg_append (ctl : Fin w → Fin nS) (inp : Fin m → Fin nS) (c : Bits nS) :
    readReg (Fin.append ctl inp) c = Fin.append (readReg ctl c) (readReg inp c) := by
  funext x
  induction x using Fin.addCases with
  | left i => simp [readReg]
  | right j => simp [readReg]

variable (hcs : ∀ c ∈ cs, c.WF)
  (hctlΦ : Function.Injective ctlΦ) (hinΦ : Function.Injective inΦ) (houtΦ : Function.Injective outΦ)
  (hci : ∀ x y, ctlΦ x ≠ inΦ y) (hco : ∀ x y, ctlΦ x ≠ outΦ y) (hio : ∀ x y, inΦ x ≠ outΦ y)
  (hC : Computes noOracle (cs.map CG.toI) (Fin.append ctlΦ inΦ) outΦ (FΦ F))

include hcs hctlΦ hinΦ houtΦ hci hco hio hC in
theorem gadgetCtl_run {inp : Fin m → Fin nS} {out : Fin l → Fin nS} (hctl : Function.Injective ctl)
    (hinp : Function.Injective inp) (hout : Function.Injective out) (hq : ∀ a j, inp a ≠ ctl j)
    (hfz : ∀ q j, ctl q ≠ out j) (hio' : ∀ a j, inp a ≠ out j)
    (Or : Bits k → Bits l) (G : Bits w → Bits m → Bits l) (hFG : ∀ ρ z, Or (F ρ z) = G ρ z)
    (ρ : Bits w) (ψ : Bits nS → ℂ) (hψ : Supp ctl ρ ψ) :
    run Or (gadgetG cs (Fin.append ctlΦ inΦ) outΦ (Fin.append ctl inp) out) (extZ nΦ ψ) =
      extZ nΦ ((Instr.query inp out).apply (G ρ) ψ) := by
  have hreg := append_inj ctlΦ inΦ hctlΦ hinΦ hci
  have hsrc := append_inj ctl inp hctl hinp (fun x y => (hq y x).symm)
  have hd : ∀ x y, Fin.append ctlΦ inΦ x ≠ outΦ y := append_disj ctlΦ inΦ outΦ hco hio
  have hdo : ∀ x j, Fin.append ctl inp x ≠ out j := append_disj ctl inp out hfz hio'
  rw [gadgetG_run cs hcs hreg houtΦ hd (FΦ F) hC hsrc hdo hout Or
    (fun x => G (fun j => x (Fin.castAdd m j)) (fun j => x (Fin.natAdd w j))) (fun x => hFG _ _) ψ]
  congr 1
  funext c
  simp only [Instr.apply]
  by_cases hc : readReg ctl c = ρ
  · rw [readReg_append, hc]
    simp [readReg]
  · have h1 : ψ (xorInto out (G (fun j => readReg (Fin.append ctl inp) c (Fin.castAdd m j))
        (fun j => readReg (Fin.append ctl inp) c (Fin.natAdd w j))) c) = 0 := by
      by_contra h0
      exact hc (by rw [← readReg_xorInto ctl c out _ hfz]; exact hψ _ h0)
    have h2 : ψ (xorInto out (G ρ fun a => c (inp a)) c) = 0 := by
      by_contra h0
      exact hc (by rw [← readReg_xorInto ctl c out _ hfz]; exact hψ _ h0)
    rw [h1, h2]


include hcs hctlΦ hinΦ houtΦ hci hco hio hC in
theorem substCtl_run_aux (hctl : Function.Injective ctl)
    (Or : Bits k → Bits l) (G : Bits w → Bits m → Bits l) (hFG : ∀ ρ z, Or (F ρ z) = G ρ z)
    (ρ : Bits w) :
    ∀ (S : Circ nS m l), (∀ i ∈ S, i.WF) → (∀ i ∈ S, FrozenBy ctl i) → (∀ i ∈ S, QAvoid ctl i) →
      ∀ ψ : Bits nS → ℂ, Supp ctl ρ ψ →
      run Or (substCtl cs ctl ctlΦ inΦ outΦ S) (extZ nΦ ψ) = extZ nΦ (run (G ρ) S ψ)
  | [], _, _, _, ψ, _ => by simp [substCtl, run]
  | i :: S, h, hf, hqa, ψ, hψ => by
      have hS : ∀ j ∈ S, j.WF := fun j hj => h j (by simp [hj])
      have hfS : ∀ j ∈ S, FrozenBy ctl j := fun j hj => hf j (by simp [hj])
      have hqS : ∀ j ∈ S, QAvoid ctl j := fun j hj => hqa j (by simp [hj])
      have hi := h i (by simp)
      have hfi := hf i (by simp)
      have hqi := hqa i (by simp)
      have hψ' := supp_apply ctl ρ (G ρ) i hfi ψ hψ
      have IH := substCtl_run_aux hctl Or G hFG ρ S hS hfS hqS
      unfold substCtl at IH ⊢
      rw [List.flatMap_cons, run_append_circ, run_cons]
      by_cases hq : i.isQuery = true
      · cases i with
        | query inp out =>
          have := gadgetCtl_run cs ctl F hcs hctlΦ hinΦ houtΦ hci hco hio hC hctl hi.1 hi.2.1 hqi hfi hi.2.2
            Or G hFG ρ ψ hψ
          simp only [subK]
          rw [this]
          exact IH _ hψ'
        | _ => simp [Instr.isQuery] at hq
      · have hq' : i.isQuery = false := by simpa using hq
        rw [subK_nonquery cs ctl ctlΦ inΦ outΦ i hq']
        rw [retL_run i hq' Or (G ρ) ψ]
        exact IH _ hψ'

end

theorem queries_substCtl (cs : List (CG nΦ)) (ctl : Fin w → Fin nS) (ctlΦ : Fin w → Fin nΦ)
    (inΦ : Fin m → Fin nΦ) (outΦ : Fin k → Fin nΦ) :
    ∀ S : Circ nS m l, queries (substCtl cs ctl ctlΦ inΦ outΦ S) = queries S
  | [] => by simp [substCtl, queries]
  | i :: S => by
      have IH := queries_substCtl cs ctl ctlΦ inΦ outΦ S
      unfold substCtl at IH ⊢
      unfold queries at IH ⊢
      rw [List.flatMap_cons, List.countP_append, List.countP_cons, IH]
      by_cases hq : i.isQuery = true
      · cases i with
        | query inp out =>
          have := queries_gadgetG cs (Fin.append ctlΦ inΦ) outΦ (Fin.append ctl inp) out
          unfold queries at this
          simp only [subK]
          rw [this]; simp [Instr.isQuery]; omega
        | _ => simp [Instr.isQuery] at hq
      · have hq' : i.isQuery = false := by simpa using hq
        rw [subK_nonquery cs ctl ctlΦ inΦ outΦ i hq']
        have h0 := (retL_facts (k := k) (nΦ := nΦ) i hq').2
        unfold queries at h0
        simp [h0, hq']

theorem length_substCtl_le (cs : List (CG nΦ)) (ctl : Fin w → Fin nS) (ctlΦ : Fin w → Fin nΦ)
    (inΦ : Fin m → Fin nΦ) (outΦ : Fin k → Fin nΦ) :
    ∀ S : Circ nS m l, (substCtl cs ctl ctlΦ inΦ outΦ S).length ≤ S.length + 2 * cs.length * queries S
  | [] => by simp [substCtl, queries]
  | i :: S => by
      have IH := length_substCtl_le cs ctl ctlΦ inΦ outΦ S
      unfold substCtl at IH ⊢
      rw [List.flatMap_cons, List.length_append]
      unfold queries at IH ⊢
      rw [List.countP_cons, List.length_cons]
      by_cases hq : i.isQuery = true
      · cases i with
        | query inp out =>
          simp only [subK, length_gadgetG, Instr.isQuery]
          simp only [if_true]
          nlinarith
        | _ => simp [Instr.isQuery] at hq
      · have hq' : i.isQuery = false := by simpa using hq
        rw [subK_nonquery cs ctl ctlΦ inΦ outΦ i hq']
        simp only [hq', Bool.false_eq_true, if_false, add_zero, (retL_facts i hq').1]
        omega

theorem length_substCtl (cs : List (CG nΦ)) (ctl : Fin w → Fin nS) (ctlΦ : Fin w → Fin nΦ)
    (inΦ : Fin m → Fin nΦ) (outΦ : Fin k → Fin nΦ) (S : Circ nS m l) :
    (substCtl cs ctl ctlΦ inΦ outΦ S).length ≤ S.length + 2 * cs.length * queries S + queries S := by
  have := length_substCtl_le cs ctl ctlΦ inΦ outΦ S
  omega

theorem wf_substCtl (cs : List (CG nΦ)) (ctl : Fin w → Fin nS) {ctlΦ : Fin w → Fin nΦ}
    {inΦ : Fin m → Fin nΦ} {outΦ : Fin k → Fin nΦ} (hcs : ∀ c ∈ cs, c.WF)
    (hctlΦ : Function.Injective ctlΦ) (hinΦ : Function.Injective inΦ) (houtΦ : Function.Injective outΦ)
    (hci : ∀ x y, ctlΦ x ≠ inΦ y) (hco : ∀ x y, ctlΦ x ≠ outΦ y) (hio : ∀ x y, inΦ x ≠ outΦ y)
    (hctl : Function.Injective ctl) (S : Circ nS m l) (hS : ∀ i ∈ S, i.WF)
    (hf : ∀ i ∈ S, FrozenBy ctl i) (hqa : ∀ i ∈ S, QAvoid ctl i) :
    ∀ j ∈ substCtl cs ctl ctlΦ inΦ outΦ S, j.WF := by
  intro j hj
  unfold substCtl at hj
  obtain ⟨i, hiS, hji⟩ := List.mem_flatMap.mp hj
  have hi := hS i hiS
  have hfi := hf i hiS
  have hqi := hqa i hiS
  by_cases hq : i.isQuery = true
  · cases i with
    | query inp out =>
      simp only [subK] at hji
      have hreg := append_inj ctlΦ inΦ hctlΦ hinΦ hci
      have hsrc := append_inj ctl inp hctl hi.1 (fun x y => (hqi y x).symm)
      have hd : ∀ x y, Fin.append ctlΦ inΦ x ≠ outΦ y := append_disj ctlΦ inΦ outΦ hco hio
      have hdo : ∀ x j, Fin.append ctl inp x ≠ out j := append_disj ctl inp out hfi hi.2.2
      exact (gadgetG_perm_wf cs hcs hreg houtΦ hd hsrc hdo hi.2.1 j hji).2
    | _ => simp [Instr.isQuery] at hq
  · have hq' : i.isQuery = false := by simpa using hq
    rw [subK_nonquery cs ctl ctlΦ inΦ outΦ i hq'] at hji
    exact retL_wf i hq' hi j hji

end U03M2
