import Mathlib
import Targets.QModel
import Units.T12_Circ
import Units.T12_Subst
import U03M2_Lin
import U03M2_Reloc
import U03M2_Sub
import U03M2_Gad
import U03M2_Ctl
import U03M2_Main

/-!
# Concrete instances of the substitution theorems

A one-bit control register and a one-bit lookup `z ↦ z xor ρ`, and a one-bit oracle given by a single query.
-/

namespace U03M2
open Targets
open scoped Classical

/-- The lookup `F ρ z = z xor ρ` on one bit. -/
def Fb : Bits 1 → Bits 1 → Bits 1 := fun ρ z j => xor (z j) (ρ 0)

/-- Two CNOTs computing the lookup into the qubit `2` from the qubits `0` (control) and `1` (input). -/
def csB : List (CG 3) := [CG.cnot 1 2, CG.cnot 0 2]

def ctlΦB : Fin 1 → Fin 3 := fun _ => 0
def inΦB : Fin 1 → Fin 3 := fun _ => 1
def outΦB : Fin 1 → Fin 3 := fun _ => 2

theorem csB_wf : ∀ c ∈ csB, c.WF := by
  intro c hc
  simp only [csB, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl <;> simp [CG.WF]

theorem app0 : Fin.append ctlΦB inΦB (0 : Fin (1 + 1)) = 0 := by decide
theorem app1 : Fin.append ctlΦB inΦB (1 : Fin (1 + 1)) = 1 := by decide

theorem hC_B : Computes noOracle (csB.map CG.toI) (Fin.append ctlΦB inΦB) outΦB
    (fun x => Fb (fun j => x (Fin.castAdd 1 j)) (fun j => x (Fin.natAdd 1 j))) := by
  intro b _
  rw [run_perm_basis noOracle _ (effC_wf_perm csB csB_wf), effs_map_toI]
  congr 1
  funext q
  fin_cases q <;> simp [csB, effC, CG.eff, xorInto, readReg, Fb, outΦB, Function.update, app0, app1] <;>
    cases b 0 <;> cases b 1 <;> cases b 2 <;> simp


/-- One query to a one-bit oracle, reading qubit `1` and writing qubit `2`; qubit `0` is the control. -/
def SB : Circ 3 1 1 := [Instr.query (fun _ => 1) (fun _ => 2)]

def ctlB : Fin 1 → Fin 3 := fun _ => 0

/-- The one-bit oracle: the identity. -/
def OrB : Bits 1 → Bits 1 := fun x => x

def GB : Bits 1 → Bits 1 → Bits 1 := fun ρ z => OrB (Fb ρ z)

theorem inj_fin1 {α : Type*} (f : Fin 1 → α) : Function.Injective f := fun a b _ => Subsingleton.elim a b

theorem SB_wf : ∀ i ∈ SB, i.WF := by
  intro i hi
  simp only [SB, List.mem_singleton] at hi
  subst hi
  refine ⟨inj_fin1 _, inj_fin1 _, ?_⟩
  intro a j; show (1 : Fin 3) ≠ 2; decide

theorem SB_frozen : ∀ i ∈ SB, FrozenBy ctlB i := by
  intro i hi
  simp only [SB, List.mem_singleton] at hi
  subst hi
  intro q j; show (0 : Fin 3) ≠ 2; decide

theorem SB_avoid : ∀ i ∈ SB, QAvoid ctlB i := by
  intro i hi
  simp only [SB, List.mem_singleton] at hi
  subst hi
  intro q j; show (1 : Fin 3) ≠ 0; decide

/-- Instance of the controlled substitution theorem for a one-bit control register. -/
theorem nonvac_substCtl (ρ : Bits 1) (ψ : Bits 3 → ℂ) (hψ : ∀ b, ψ b ≠ 0 → readReg ctlB b = ρ) :
    run OrB (substCtl csB ctlB ctlΦB inΦB outΦB SB) (extZ 3 ψ) = extZ 3 (run (GB ρ) SB ψ) :=
  substCtl_run csB ctlB Fb csB_wf (inj_fin1 _) (inj_fin1 _) (inj_fin1 _) (by decide) (by decide) (by decide)
    hC_B (inj_fin1 _) SB SB_wf SB_frozen SB_avoid OrB GB (fun _ _ => rfl) ρ ψ hψ

/-- A basis state with control bit `ρ`, input bit `z` and output bit `false`. -/
def stB (ρ z : Bool) : Bits 3 := fun q => if q = 0 then ρ else if q = 1 then z else false

/-- Both values of the control bit. -/
theorem nonvac_substCtl_both (ρ : Bool) :
    run OrB (substCtl csB ctlB ctlΦB inΦB outΦB SB) (extZ 3 (basis (stB ρ false))) =
      extZ 3 (run (GB (fun _ => ρ)) SB (basis (stB ρ false))) := by
  refine nonvac_substCtl _ _ fun b hb => ?_
  have : b = stB ρ false := by by_contra h; exact hb (by simp [basis, h])
  subst this
  funext j
  simp [readReg, ctlB, stB]

theorem extZ_joinZ (k : ℕ) {n : ℕ} (ψ : Bits n → ℂ) (c : Bits n) : extZ k ψ (joinZ k c) = ψ c := by
  simp [extZ, blank_joinZ, restr_joinZ]


theorem run_SB (O : Bits 1 → Bits 1) (φ : Bits 3 → ℂ) :
    run O SB φ = fun b => φ (xorInto (fun _ => (2 : Fin 3)) (O fun _ => b 1) b) := rfl

/-- The conclusion of the controlled substitution fails for a state whose support is not on `ctl = ρ`. -/
theorem fail_substCtl :
    ¬ (run OrB (substCtl csB ctlB ctlΦB inΦB outΦB SB) (extZ 3 (basis (stB true false))) =
      extZ 3 (run (GB (fun _ => false)) SB (basis (stB true false)))) := by
  intro h
  have hs := substCtl_run_sum csB ctlB Fb csB_wf (inj_fin1 _) (inj_fin1 _) (inj_fin1 _) (by decide)
    (by decide) (by decide) hC_B (inj_fin1 _) SB SB_wf SB_frozen SB_avoid OrB GB (fun _ _ => rfl)
    (basis (stB true false))
  set c1 : Bits 3 := fun q => if q = 1 then false else true with hc1
  have h2 := congrFun h (joinZ 3 c1)
  rw [hs] at h2
  simp only [extZ_joinZ] at h2
  rw [Finset.sum_eq_single (fun _ => true)] at h2
  · simp only [run_SB, basis, readReg, ctlB, stB] at h2
    simp [xorInto, GB, OrB, Fb, hc1, funext_iff, Fin.forall_fin_succ] at h2
    simp [stB, readReg, ctlB, xorInto, Fb] at h2
  · intro ρ _ hρ
    have : (fun c : Bits 3 => if readReg ctlB c = ρ then basis (stB true false) c else 0) = 0 := by
      funext c
      by_cases hc : c = stB true false
      · subst hc
        have : readReg ctlB (stB true false) ≠ ρ := by
          intro e; apply hρ; rw [← e]; funext j; simp [readReg, ctlB, stB]
        simp [this]
      · simp [basis, hc]
    rw [this, run_SB]
    simp [extZ_joinZ]
  · simp


/-- Instance of linearity: a Hadamard gate on the sum of the two basis states of one qubit. -/
theorem nonvac_run_sum :
    run noOracle ([Instr.h (0 : Fin 1)] : Circ 1 0 0) (fun b => ∑ i : Bool, basis (fun _ : Fin 1 => i) b) =
      fun b => ∑ i : Bool, run noOracle ([Instr.h (0 : Fin 1)] : Circ 1 0 0) (basis (fun _ : Fin 1 => i)) b :=
  run_sum noOracle _ (fun i : Bool => basis (fun _ : Fin 1 => i))

theorem nonvac_run_smul :
    run noOracle ([Instr.h (0 : Fin 1)] : Circ 1 0 0) ((2 : ℂ) • basis (fun _ : Fin 1 => false)) =
      (2 : ℂ) • run noOracle ([Instr.h (0 : Fin 1)] : Circ 1 0 0) (basis (fun _ : Fin 1 => false)) :=
  run_smul noOracle _ 2 _

/-! ### Substitution by a circuit -/

/-- The circuit `R`: a single query, reading qubit `0` and writing qubit `1`. -/
def RC : Circ 2 1 1 := [Instr.query (fun _ => 0) (fun _ => 1)]
def rinC : Fin 1 → Fin 2 := fun _ => 0
def routC : Fin 1 → Fin 2 := fun _ => 1

theorem RC_wf : ∀ i ∈ RC, i.WF := by
  intro i hi
  simp only [RC, List.mem_singleton] at hi
  subst hi
  refine ⟨inj_fin1 _, inj_fin1 _, ?_⟩
  intro a j; show (0 : Fin 2) ≠ 1; decide

theorem hR_C : Computes OrB RC rinC routC OrB := by
  intro b _
  rw [run_perm_basis OrB RC (fun i hi => ⟨by simp only [RC, List.mem_singleton] at hi; subst hi; trivial, RC_wf i hi⟩)]
  rfl

theorem rd_C : ∀ a j, rinC a ≠ routC j := by
  intro a j; show (0 : Fin 2) ≠ 1; decide

/-- A circuit with a Hadamard gate and one query on two qubits. -/
def SC : Circ 2 1 1 := [Instr.h 0, Instr.query (fun _ => 0) (fun _ => 1)]

theorem SC_wf : ∀ i ∈ SC, i.WF := by
  intro i hi
  simp only [SC, List.mem_cons, List.not_mem_nil, or_false] at hi
  rcases hi with rfl | rfl
  · trivial
  · refine ⟨inj_fin1 _, inj_fin1 _, ?_⟩
    intro a j; show (0 : Fin 2) ≠ 1; decide

theorem nonvac_substSub (ψ : Bits 2 → ℂ) :
    run OrB (substSub RC rinC routC SC) (extZ 2 ψ) = extZ 2 (run OrB SC ψ) :=
  substSub_run RC OrB OrB hR_C (inj_fin1 _) (inj_fin1 _) rd_C SC SC_wf ψ

/-- The circuit with a single query. -/
def SC1 : Circ 2 1 1 := [Instr.query (fun _ => 0) (fun _ => 1)]

theorem SC1_wf : ∀ i ∈ SC1, i.WF := by
  intro i hi
  simp only [SC1, List.mem_singleton] at hi
  subst hi
  refine ⟨inj_fin1 _, inj_fin1 _, ?_⟩
  intro a j; show (0 : Fin 2) ≠ 1; decide

/-- A wrong function: the negation of the oracle. -/
def GrWrong : Bits 1 → Bits 1 := fun x _ => !(x 0)

/-- With a function that the circuit does not compute, the conclusion fails. -/
theorem fail_substSub :
    ¬ (run OrB (substSub RC rinC routC SC1) (extZ 2 (basis (fun _ => false))) =
      extZ 2 (run GrWrong SC1 (basis (fun _ => false)))) := by
  intro h
  rw [substSub_run RC OrB OrB hR_C (inj_fin1 _) (inj_fin1 _) rd_C SC1 SC1_wf] at h
  have h2 := congrFun h (joinZ 2 (fun _ => false))
  simp only [extZ_joinZ] at h2
  have e1 : ∀ O : Bits 1 → Bits 1, run O SC1 (basis (fun _ : Fin 2 => false)) =
      fun b => basis (fun _ : Fin 2 => false) (xorInto (fun _ => (1 : Fin 2)) (O fun _ => b 0) b) := fun O => rfl
  rw [e1, e1] at h2
  simp [basis, xorInto, OrB, GrWrong, funext_iff, Fin.forall_fin_succ] at h2

/-! ### Both substitutions -/

theorem nonvac_substCtlSub (ρ : Bits 1) (ψ : Bits 3 → ℂ) (hψ : ∀ b, ψ b ≠ 0 → readReg ctlB b = ρ) :
    run OrB (substCtlSub csB ctlB ctlΦB inΦB outΦB RC rinC routC SB) (extZ 2 (extZ 3 ψ)) =
      extZ 2 (extZ 3 (run (fun z => OrB (Fb ρ z)) SB ψ)) :=
  substCtlSub_run csB ctlB Fb csB_wf (inj_fin1 _) (inj_fin1 _) (inj_fin1 _) (by decide) (by decide) (by decide)
    hC_B (inj_fin1 _) RC OrB OrB hR_C (inj_fin1 _) (inj_fin1 _) rd_C SB SB_wf SB_frozen SB_avoid ρ ψ hψ

theorem nonvac_queries : queries (substCtlSub csB ctlB ctlΦB inΦB outΦB RC rinC routC SB) = 1 := by
  rw [queries_substCtlSub]
  decide


/-! ### Why the query input must avoid the control register -/

/-- If a query reads the control qubit, two distinct qubits of the lookup block land on the same qubit of
the circuit, so the lookup gates are not faithfully relocated. -/
theorem overlap_embed_merges :
    embedE (Fin.append (fun _ : Fin 1 => (0 : Fin 2)) (fun _ : Fin 1 => (0 : Fin 2)))
        (Fin.append ctlΦB inΦB) (0 : Fin 3) =
      embedE (Fin.append (fun _ : Fin 1 => (0 : Fin 2)) (fun _ : Fin 1 => (0 : Fin 2)))
        (Fin.append ctlΦB inΦB) (1 : Fin 3) ∧ (0 : Fin 3) ≠ 1 := by
  have hreg : Function.Injective (Fin.append ctlΦB inΦB) :=
    append_inj ctlΦB inΦB (inj_fin1 _) (inj_fin1 _) (by intro x y; show (0 : Fin 3) ≠ 1; decide)
  have h0 := embedE_in (Fin.append (fun _ : Fin 1 => (0 : Fin 2)) (fun _ : Fin 1 => (0 : Fin 2))) hreg 0
  have h1 := embedE_in (Fin.append (fun _ : Fin 1 => (0 : Fin 2)) (fun _ : Fin 1 => (0 : Fin 2))) hreg 1
  rw [app0] at h0
  rw [app1] at h1
  refine ⟨?_, by decide⟩
  rw [h0, h1]
  congr 1

end U03M2
