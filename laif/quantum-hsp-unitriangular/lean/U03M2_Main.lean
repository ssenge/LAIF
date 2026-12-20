import Mathlib
import Targets.QModel
import Units.T12_Circ
import Units.T12_Subst
import U03M2_Lin
import U03M2_Reloc
import U03M2_Sub
import U03M2_Gad
import U03M2_Ctl

/-!
# Query substitution by register-controlled lookups and by oracle-implementing circuits

* `run_sum`, `run_smul`: runs of circuits are linear (module `U03M2_Lin`).
* `substCtl_run`, `substCtl_run_sum`: every query is replaced by a lookup whose function depends on a frozen
  control register. The query input registers are required to avoid the control register (`QAvoid`): if a
  query reads a control qubit, two distinct lookup qubits land on one qubit (`overlap_embed_merges`).
* `substSub_run`: every query is replaced by a circuit that computes the oracle reversibly.
* `substCtlSub_run`: a lookup with register control followed by such a circuit.
-/

namespace U03M2
open Targets
open scoped Classical

variable {nS nΦ nR w m m' k l : ℕ}

theorem extZ_sum (k : ℕ) {n : ℕ} {ι : Type*} [Fintype ι] (φ : ι → Bits n → ℂ) :
    extZ k (fun b => ∑ i, φ i b) = fun b => ∑ i, extZ k (φ i) b := by
  funext b
  simp only [extZ]
  split_ifs <;> simp

section CtlGen
variable (cs : List (CG nΦ)) (ctl : Fin w → Fin nS) {ctlΦ : Fin w → Fin nΦ} {inΦ : Fin m → Fin nΦ}
  {outΦ : Fin k → Fin nΦ} (F : Bits w → Bits m → Bits k)
  (hcs : ∀ c ∈ cs, c.WF)
  (hctlΦ : Function.Injective ctlΦ) (hinΦ : Function.Injective inΦ) (houtΦ : Function.Injective outΦ)
  (hci : ∀ x y, ctlΦ x ≠ inΦ y) (hco : ∀ x y, ctlΦ x ≠ outΦ y) (hio : ∀ x y, inΦ x ≠ outΦ y)
  (hC : Computes noOracle (cs.map CG.toI) (Fin.append ctlΦ inΦ) outΦ
    (fun x => F (fun j => x (Fin.castAdd m j)) (fun j => x (Fin.natAdd w j))))
  (hctl : Function.Injective ctl) (S : Circ nS m l) (hS : ∀ i ∈ S, i.WF)
  (hfroz : ∀ i ∈ S, FrozenBy ctl i) (hqa : ∀ i ∈ S, QAvoid ctl i)

include hcs hctlΦ hinΦ houtΦ hci hco hio hC hctl hS hfroz hqa in
/-- Replacing every query by the lookup controlled by the register `ctl` simulates the circuit with the
oracle `G ρ`, on states whose control register holds `ρ`. -/
theorem substCtl_run_gen (Or : Bits k → Bits l) (G : Bits w → Bits m → Bits l)
    (hFG : ∀ ρ z, Or (F ρ z) = G ρ z) (ρ : Bits w) (ψ : Bits nS → ℂ)
    (hψ : ∀ b, ψ b ≠ 0 → readReg ctl b = ρ) :
    run Or (substCtl cs ctl ctlΦ inΦ outΦ S) (extZ nΦ ψ) = extZ nΦ (run (G ρ) S ψ) :=
  substCtl_run_aux cs ctl F hcs hctlΦ hinΦ houtΦ hci hco hio hC hctl Or G hFG ρ S hS hfroz hqa ψ hψ

include hcs hctlΦ hinΦ houtΦ hci hco hio hC hctl hS hfroz hqa in
/-- Superposition form: the run splits along the value of the control register. -/
theorem substCtl_run_sum_gen (Or : Bits k → Bits l) (G : Bits w → Bits m → Bits l)
    (hFG : ∀ ρ z, Or (F ρ z) = G ρ z) (ψ : Bits nS → ℂ) :
    run Or (substCtl cs ctl ctlΦ inΦ outΦ S) (extZ nΦ ψ) =
      fun b => ∑ ρ : Bits w, extZ nΦ (run (G ρ) S (fun c => if readReg ctl c = ρ then ψ c else 0)) b := by
  have hdec : ψ = fun c => ∑ ρ : Bits w, (if readReg ctl c = ρ then ψ c else 0) := by
    funext c; simp
  have h1 : extZ nΦ ψ = fun b => ∑ ρ : Bits w,
      extZ nΦ (fun c => if readReg ctl c = ρ then ψ c else 0) b := by
    conv_lhs => rw [hdec]
    exact extZ_sum nΦ (fun (ρ : Bits w) c => if readReg ctl c = ρ then ψ c else 0)
  rw [h1, run_sum]
  funext b
  refine Finset.sum_congr rfl fun ρ _ => ?_
  rw [substCtl_run_aux cs ctl F hcs hctlΦ hinΦ houtΦ hci hco hio hC hctl Or G hFG ρ S hS hfroz hqa]
  intro c hc
  by_contra hne
  exact hc (by simp [hne])

end CtlGen
section Ctl
variable (cs : List (CG nΦ)) (ctl : Fin w → Fin nS) {ctlΦ : Fin w → Fin nΦ} {inΦ : Fin m → Fin nΦ}
  {outΦ : Fin m → Fin nΦ} (F : Bits w → Bits m → Bits m)
  (hcs : ∀ c ∈ cs, c.WF)
  (hctlΦ : Function.Injective ctlΦ) (hinΦ : Function.Injective inΦ) (houtΦ : Function.Injective outΦ)
  (hci : ∀ x y, ctlΦ x ≠ inΦ y) (hco : ∀ x y, ctlΦ x ≠ outΦ y) (hio : ∀ x y, inΦ x ≠ outΦ y)
  (hC : Computes noOracle (cs.map CG.toI) (Fin.append ctlΦ inΦ) outΦ
    (fun x => F (fun j => x (Fin.castAdd m j)) (fun j => x (Fin.natAdd w j))))
  (hctl : Function.Injective ctl) (S : Circ nS m l) (hS : ∀ i ∈ S, i.WF)
  (hfroz : ∀ i ∈ S, FrozenBy ctl i) (hqa : ∀ i ∈ S, QAvoid ctl i)

include hcs hctlΦ hinΦ houtΦ hci hco hio hC hctl hS hfroz hqa in
/-- Replacing every query by the lookup controlled by the register `ctl` simulates the circuit with the
oracle `G ρ`, on states whose control register holds `ρ`. -/
theorem substCtl_run (Or : Bits m → Bits l) (G : Bits w → Bits m → Bits l)
    (hFG : ∀ ρ z, Or (F ρ z) = G ρ z) (ρ : Bits w) (ψ : Bits nS → ℂ)
    (hψ : ∀ b, ψ b ≠ 0 → readReg ctl b = ρ) :
    run Or (substCtl cs ctl ctlΦ inΦ outΦ S) (extZ nΦ ψ) = extZ nΦ (run (G ρ) S ψ) :=
  substCtl_run_gen cs ctl F hcs hctlΦ hinΦ houtΦ hci hco hio hC hctl S hS hfroz hqa Or G hFG ρ ψ hψ

include hcs hctlΦ hinΦ houtΦ hci hco hio hC hctl hS hfroz hqa in
/-- Superposition form: the run splits along the value of the control register. -/
theorem substCtl_run_sum (Or : Bits m → Bits l) (G : Bits w → Bits m → Bits l)
    (hFG : ∀ ρ z, Or (F ρ z) = G ρ z) (ψ : Bits nS → ℂ) :
    run Or (substCtl cs ctl ctlΦ inΦ outΦ S) (extZ nΦ ψ) =
      fun b => ∑ ρ : Bits w, extZ nΦ (run (G ρ) S (fun c => if readReg ctl c = ρ then ψ c else 0)) b :=
  substCtl_run_sum_gen cs ctl F hcs hctlΦ hinΦ houtΦ hci hco hio hC hctl S hS hfroz hqa Or G hFG ψ

end Ctl

section Sub
variable (R : Circ nR m' l) {rin : Fin m' → Fin nR} {rout : Fin l → Fin nR} (Oraw Gr : Bits m' → Bits l)
  (hR : Computes Oraw R rin rout Gr)
  (hrin : Function.Injective rin) (hrout : Function.Injective rout) (hrd : ∀ a j, rin a ≠ rout j)

include hR hrin hrout hrd in
/-- Replacing every query by the circuit `R` that computes the oracle leaves the action unchanged. -/
theorem substSub_run (S : Circ nS m' l) (hS : ∀ i ∈ S, i.WF) (ψ : Bits nS → ℂ) :
    run Oraw (substSub R rin rout S) (extZ nR ψ) = extZ nR (run Gr S ψ) :=
  substSub_run_aux R Oraw Gr hR hrin hrout hrd S hS ψ

end Sub

/-- Lookup with register control followed by a circuit that computes the oracle: the circuit after
substituting the lookup and then the circuit `R`. -/
noncomputable def substCtlSub (cs : List (CG nΦ)) (ctl : Fin w → Fin nS) (ctlΦ : Fin w → Fin nΦ)
    (inΦ : Fin m → Fin nΦ) (outΦ : Fin m' → Fin nΦ) (R : Circ nR m' l) (rin : Fin m' → Fin nR)
    (rout : Fin l → Fin nR) (S : Circ nS m l) : Circ (nS + nΦ + nR) m' l :=
  substSub R rin rout (substCtl cs ctl ctlΦ inΦ outΦ S)

section CtlSub
variable (cs : List (CG nΦ)) (ctl : Fin w → Fin nS) {ctlΦ : Fin w → Fin nΦ} {inΦ : Fin m → Fin nΦ}
  {outΦ : Fin m' → Fin nΦ} (F : Bits w → Bits m → Bits m')
  (hcs : ∀ c ∈ cs, c.WF)
  (hctlΦ : Function.Injective ctlΦ) (hinΦ : Function.Injective inΦ) (houtΦ : Function.Injective outΦ)
  (hci : ∀ x y, ctlΦ x ≠ inΦ y) (hco : ∀ x y, ctlΦ x ≠ outΦ y) (hio : ∀ x y, inΦ x ≠ outΦ y)
  (hC : Computes noOracle (cs.map CG.toI) (Fin.append ctlΦ inΦ) outΦ
    (fun x => F (fun j => x (Fin.castAdd m j)) (fun j => x (Fin.natAdd w j))))
  (hctl : Function.Injective ctl)
  (R : Circ nR m' l) (hRwf : ∀ i ∈ R, i.WF) {rin : Fin m' → Fin nR} {rout : Fin l → Fin nR}
  (Oraw Gr : Bits m' → Bits l) (hR : Computes Oraw R rin rout Gr)
  (hrin : Function.Injective rin) (hrout : Function.Injective rout) (hrd : ∀ a j, rin a ≠ rout j)
  (S : Circ nS m l) (hS : ∀ i ∈ S, i.WF)
  (hfroz : ∀ i ∈ S, FrozenBy ctl i) (hqa : ∀ i ∈ S, QAvoid ctl i)

include hcs hctlΦ hinΦ houtΦ hci hco hio hC hctl hR hrin hrout hrd hS hfroz hqa in
/-- The combined substitution simulates the circuit with the oracle `ρ, z ↦ Gr (F ρ z)`. -/
theorem substCtlSub_run (ρ : Bits w) (ψ : Bits nS → ℂ) (hψ : ∀ b, ψ b ≠ 0 → readReg ctl b = ρ) :
    run Oraw (substCtlSub cs ctl ctlΦ inΦ outΦ R rin rout S) (extZ nR (extZ nΦ ψ)) =
      extZ nR (extZ nΦ (run (fun z => Gr (F ρ z)) S ψ)) := by
  unfold substCtlSub
  rw [substSub_run R Oraw Gr hR hrin hrout hrd _
    (wf_substCtl cs ctl hcs hctlΦ hinΦ houtΦ hci hco hio hctl S hS hfroz hqa)]
  rw [substCtl_run_gen cs ctl F hcs hctlΦ hinΦ houtΦ hci hco hio hC hctl S hS hfroz hqa Gr
    (fun ρ z => Gr (F ρ z)) (fun _ _ => rfl) ρ ψ hψ]

include hcs hctlΦ hinΦ houtΦ hci hco hio hC hctl hR hrin hrout hrd hS hfroz hqa in
/-- Superposition form of the combined substitution. -/
theorem substCtlSub_run_sum (ψ : Bits nS → ℂ) :
    run Oraw (substCtlSub cs ctl ctlΦ inΦ outΦ R rin rout S) (extZ nR (extZ nΦ ψ)) =
      fun b => ∑ ρ : Bits w, extZ nR (extZ nΦ
        (run (fun z => Gr (F ρ z)) S (fun c => if readReg ctl c = ρ then ψ c else 0))) b := by
  unfold substCtlSub
  rw [substSub_run R Oraw Gr hR hrin hrout hrd _
    (wf_substCtl cs ctl hcs hctlΦ hinΦ houtΦ hci hco hio hctl S hS hfroz hqa)]
  rw [substCtl_run_sum_gen cs ctl F hcs hctlΦ hinΦ houtΦ hci hco hio hC hctl S hS hfroz hqa Gr
    (fun ρ z => Gr (F ρ z)) (fun _ _ => rfl) ψ]
  exact extZ_sum nR _

theorem queries_substCtlSub : queries (substCtlSub cs ctl ctlΦ inΦ outΦ R rin rout S) =
    queries S * queries R := by
  unfold substCtlSub
  rw [queries_substSub, queries_substCtl]

theorem length_substCtlSub : (substCtlSub cs ctl ctlΦ inΦ outΦ R rin rout S).length ≤
    S.length + queries S * (2 * cs.length + R.length) := by
  unfold substCtlSub
  have h1 := length_substSub R rin rout (substCtl cs ctl ctlΦ inΦ outΦ S)
  have h2 := length_substCtl_le cs ctl ctlΦ inΦ outΦ S
  rw [queries_substCtl] at h1
  nlinarith

include hcs hctlΦ hinΦ houtΦ hci hco hio hctl hRwf hrin hrout hrd hS hfroz hqa in
theorem wf_substCtlSub : ∀ j ∈ substCtlSub cs ctl ctlΦ inΦ outΦ R rin rout S, j.WF :=
  wf_substSub R hRwf hrin hrout hrd _
    (wf_substCtl cs ctl hcs hctlΦ hinΦ houtΦ hci hco hio hctl S hS hfroz hqa)

end CtlSub

end U03M2
