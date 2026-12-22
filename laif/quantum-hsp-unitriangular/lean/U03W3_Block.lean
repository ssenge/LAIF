import Mathlib
import Targets.QModel
import Targets.Hyp
import Units.T12_Post
import U03M2_Main
import U03W3_Group
import U03W3_Norm
import U03W3_Cls
import U03W3_Tail
import U03W3_Prep

/-!
# The search circuit: preparation, substituted solver and tail

The circuit prepares the uniform superposition over the ratios, runs the solver circuit on the twisted oracle controlled by the
ratio register, and then the classical tail sets a flag when a generator is accepted. All oracle instructions are replaced by
a lookup circuit controlled by the ratio register followed by the circuit that computes the residual oracle.
The probability of the flag together with the ratio splits as a sum over the ratios.
-/

namespace U03W3
open Targets UnitriHSP U03M3 U03M2
open scoped Classical

section Cast
variable {n : ℕ}

/-- The preparation circuit as a circuit with an oracle of arbitrary sizes: oracle instructions of size zero are dropped. -/
def castI (m' l' : ℕ) : Instr n 0 0 → List (Instr n m' l')
  | .x i => [.x i]
  | .h i => [.h i]
  | .t i => [.t i]
  | .cnot i j => [.cnot i j]
  | .ccx i j k => [.ccx i j k]
  | .ry i θ => [.ry i θ]
  | .cry c i θ => [.cry c i θ]
  | .query _ _ => []

def castC (m' l' : ℕ) (C : Circ n 0 0) : Circ n m' l' := C.flatMap (castI m' l')

theorem castI_run (m' l' : ℕ) (O : Bits m' → Bits l') (i : Instr n 0 0) (ψ : Bits n → ℂ) :
    run O (castI m' l' i) ψ = i.apply noOracle ψ := by
  cases i with
  | query inp out =>
    funext b
    simp only [castI, run, List.foldl_nil, Instr.apply]
    congr 1
    funext q
    simp [xorInto]
  | _ => rfl

theorem castC_run (m' l' : ℕ) (O : Bits m' → Bits l') :
    ∀ (C : Circ n 0 0) (ψ : Bits n → ℂ), run O (castC m' l' C) ψ = run noOracle C ψ
  | [], ψ => rfl
  | i :: C, ψ => by
    unfold castC at *
    rw [List.flatMap_cons, run_append_circ, castI_run]
    exact castC_run m' l' O C _

theorem castC_wf (m' l' : ℕ) (C : Circ n 0 0) (h : ∀ i ∈ C, i.WF) : ∀ i ∈ castC m' l' C, i.WF := by
  intro j hj
  unfold castC at hj
  obtain ⟨i, hi, hj⟩ := List.mem_flatMap.mp hj
  have := h i hi
  cases i <;> simp [castI] at hj <;> subst hj <;> assumption

theorem castC_queries (m' l' : ℕ) (C : Circ n 0 0) : queries (castC m' l' C) = 0 := by
  unfold queries castC
  rw [List.countP_eq_zero]
  intro j hj
  obtain ⟨i, hi, hj⟩ := List.mem_flatMap.mp hj
  cases i <;> simp [castI] at hj <;> subst hj <;> simp [Instr.isQuery]

theorem castC_length (m' l' : ℕ) : ∀ (C : Circ n 0 0), (castC m' l' C).length ≤ C.length
  | [] => by simp [castC]
  | i :: C => by
    have ih := castC_length m' l' C
    have h1 : castC m' l' (i :: C) = castI m' l' i ++ castC m' l' C := by
      unfold castC; rw [List.flatMap_cons]
    rw [h1, List.length_append, List.length_cons]
    cases i <;> simp [castI] <;> omega

end Cast


section Split
variable {nS nΦ nR w : ℕ}

/-- The state of an orthogonal family indexed by the control register: only the term of the observed control value
contributes to the mass of the flag together with the control value. -/
theorem mass_split (ctl : Fin w → Fin nS) (fl : Fin nS) (k : Bits w → ℂ) (Ψ : Bits w → Bits nS → ℂ)
    (hΨ : ∀ ρ, Supp ctl ρ (Ψ ρ)) (σ : Bits w) :
    ∑ b : Bits (nS + nΦ + nR),
      (if b (Fin.castAdd nR (Fin.castAdd nΦ fl)) = true ∧
          readReg (fun j => Fin.castAdd nR (Fin.castAdd nΦ (ctl j))) b = σ then
        ‖∑ ρ : Bits w, k ρ * extZ nR (extZ nΦ (Ψ ρ)) b‖ ^ 2 else 0) =
      ‖k σ‖ ^ 2 * ∑ c : Bits nS, (if c fl = true ∧ readReg ctl c = σ then ‖Ψ σ c‖ ^ 2 else 0) := by
  classical
  have hterm : ∀ b : Bits (nS + nΦ + nR),
      readReg (fun j => Fin.castAdd nR (Fin.castAdd nΦ (ctl j))) b = σ →
      ∑ ρ : Bits w, k ρ * extZ nR (extZ nΦ (Ψ ρ)) b = k σ * extZ nR (extZ nΦ (Ψ σ)) b := by
    intro b hb
    refine Finset.sum_eq_single σ ?_ (fun h => absurd (Finset.mem_univ σ) h)
    intro ρ _ hρ
    have : extZ nR (extZ nΦ (Ψ ρ)) b = 0 := by
      unfold extZ
      by_cases h1 : Blank nR b
      · rw [if_pos h1]
        by_cases h2 : Blank nΦ (restr nR b)
        · rw [if_pos h2]
          by_contra hne
          have := hΨ ρ _ hne
          apply hρ
          rw [← this, ← hb]
          rfl
        · rw [if_neg h2]
      · rw [if_neg h1]
    rw [this, mul_zero]
  have h1 : ∀ b : Bits (nS + nΦ + nR),
      (if b (Fin.castAdd nR (Fin.castAdd nΦ fl)) = true ∧
          readReg (fun j => Fin.castAdd nR (Fin.castAdd nΦ (ctl j))) b = σ then
        ‖∑ ρ : Bits w, k ρ * extZ nR (extZ nΦ (Ψ ρ)) b‖ ^ 2 else 0) =
      ‖k σ‖ ^ 2 * (‖extZ nR (extZ nΦ (Ψ σ)) b‖ ^ 2 *
        (if b (Fin.castAdd nR (Fin.castAdd nΦ fl)) = true ∧
          readReg (fun j => Fin.castAdd nR (Fin.castAdd nΦ (ctl j))) b = σ then 1 else 0)) := by
    intro b
    by_cases hc : b (Fin.castAdd nR (Fin.castAdd nΦ fl)) = true ∧
        readReg (fun j => Fin.castAdd nR (Fin.castAdd nΦ (ctl j))) b = σ
    · rw [if_pos hc, if_pos hc, hterm b hc.2, norm_mul, mul_pow]; ring
    · rw [if_neg hc, if_neg hc]; ring
  simp only [h1]
  rw [← Finset.mul_sum]
  congr 1
  rw [sum_ext nR (extZ nΦ (Ψ σ)) (fun b => if b (Fin.castAdd nR (Fin.castAdd nΦ fl)) = true ∧
      readReg (fun j => Fin.castAdd nR (Fin.castAdd nΦ (ctl j))) b = σ then 1 else 0)]
  have h2 : ∀ c' : Bits (nS + nΦ), ‖extZ nΦ (Ψ σ) c'‖ ^ 2 *
      (if joinZ nR c' (Fin.castAdd nR (Fin.castAdd nΦ fl)) = true ∧
        readReg (fun j => Fin.castAdd nR (Fin.castAdd nΦ (ctl j))) (joinZ nR c') = σ then (1 : ℝ) else 0) =
      ‖extZ nΦ (Ψ σ) c'‖ ^ 2 * (if c' (Fin.castAdd nΦ fl) = true ∧
        readReg (fun j => Fin.castAdd nΦ (ctl j)) c' = σ then 1 else 0) := by
    intro c'
    have e1 : joinZ nR c' (Fin.castAdd nR (Fin.castAdd nΦ fl)) = c' (Fin.castAdd nΦ fl) := joinZ_cast nR c' _
    have e2 : readReg (fun j => Fin.castAdd nR (Fin.castAdd nΦ (ctl j))) (joinZ nR c') =
        readReg (fun j => Fin.castAdd nΦ (ctl j)) c' := by
      funext j; exact joinZ_cast nR c' _
    rw [e1, e2]
  simp only [h2]
  rw [sum_ext nΦ (Ψ σ) (fun c' => if c' (Fin.castAdd nΦ fl) = true ∧
      readReg (fun j => Fin.castAdd nΦ (ctl j)) c' = σ then 1 else 0)]
  refine Finset.sum_congr rfl fun c _ => ?_
  have e1 : joinZ nΦ c (Fin.castAdd nΦ fl) = c fl := joinZ_cast nΦ c _
  have e2 : readReg (fun j => Fin.castAdd nΦ (ctl j)) (joinZ nΦ c) = readReg ctl c := by
    funext j; exact joinZ_cast nΦ c _
  rw [e1, e2]
  by_cases hc : c fl = true ∧ readReg ctl c = σ <;> simp [hc]

end Split


section Restrict
variable {p : ℕ} [Fact p.Prime] {nP nS : ℕ}

/-- The amplitude of the prepared ratio. -/
noncomputable def alpha (p : ℕ) : ℂ := (((Real.sqrt (p - 1 : ℝ))⁻¹ : ℝ) : ℂ)

/-- The ratio register value is a nonzero residue. -/
def ValidR (p : ℕ) (ρ : Bits (wid p)) : Prop := 1 ≤ natOfBits ρ ∧ natOfBits ρ < p

theorem prep_restrict (posP : Fin nP → Fin nS) (hposP : Function.Injective posP)
    (reg : Fin (wid p) → Fin nP) (hreg : Function.Injective reg) (ψprep : Bits nP → ℂ)
    (hψ : ψprep = fun b => if (∀ q, (∀ j, reg j ≠ q) → b q = false) ∧
        1 ≤ natOfBits (readReg reg b) ∧ natOfBits (readReg reg b) < p then alpha p else 0)
    (ρ : Bits (wid p)) :
    (fun c => if readReg (posP ∘ reg) c = ρ then tens posP (fun _ => false) ψprep c else 0) =
      fun c => (if ValidR p ρ then alpha p else 0) *
        basis (xorInto (posP ∘ reg) ρ (fun _ => false)) c := by
  classical
  have hctl : Function.Injective (posP ∘ reg) := hposP.comp hreg
  funext c
  by_cases hc : c = xorInto (posP ∘ reg) ρ (fun _ => false)
  · subst hc
    have hr : readReg (posP ∘ reg) (xorInto (posP ∘ reg) ρ (fun _ => false)) = ρ := by
      funext j
      have := xorInto_out (posP ∘ reg) hctl ρ (fun _ => false) j
      simpa [readReg] using this
    rw [if_pos hr]
    have hoff : ∀ q, (∀ j, (posP ∘ reg) j ≠ q) → xorInto (posP ∘ reg) ρ (fun _ => false) q = false :=
      fun q hq => xorInto_of_not _ _ _ _ hq
    have hreg' : readReg reg (fun a => xorInto (posP ∘ reg) ρ (fun _ => false) (posP a)) = ρ := by
      funext j
      have := congrFun hr j
      simpa [readReg] using this
    unfold tens
    rw [if_pos]
    · rw [hψ]
      simp only [hreg']
      have hq1 : ∀ q, (∀ j, reg j ≠ q) → xorInto (posP ∘ reg) ρ (fun _ => false) (posP q) = false := by
        intro q hq
        apply hoff
        intro j hj
        exact hq j (hposP hj)
      by_cases hv : ValidR p ρ
      · rw [if_pos ⟨hq1, hv.1, hv.2⟩, if_pos hv]
        simp [basis]
      · rw [if_neg (fun h => hv ⟨h.2.1, h.2.2⟩), if_neg hv]
        simp
    · intro q hq
      apply hoff
      intro j hj
      exact hq ⟨reg j, hj⟩
  · rw [basis, if_neg hc, mul_zero]
    by_cases h1 : readReg (posP ∘ reg) c = ρ
    · rw [if_pos h1]
      unfold tens
      by_cases h2 : ∀ q, q ∉ Set.range posP → c q = (fun _ => false) q
      · rw [if_pos h2, hψ]
        simp only
        by_cases h3 : (∀ q, (∀ j, reg j ≠ q) → c (posP q) = false) ∧
            1 ≤ natOfBits (readReg reg (fun a => c (posP a))) ∧ natOfBits (readReg reg (fun a => c (posP a))) < p
        · exfalso
          apply hc
          funext q
          by_cases hq : ∃ j, (posP ∘ reg) j = q
          · obtain ⟨j, rfl⟩ := hq
            have e1 := congrFun h1 j
            have e2 := xorInto_out (posP ∘ reg) hctl ρ (fun _ => false) j
            simp only [readReg] at e1
            rw [e1, e2]; simp
          · have hq' : ∀ j, (posP ∘ reg) j ≠ q := fun j hj => hq ⟨j, hj⟩
            rw [xorInto_of_not _ _ _ _ hq']
            by_cases hq2 : q ∈ Set.range posP
            · obtain ⟨q', rfl⟩ := hq2
              apply h3.1
              intro j hj
              exact hq' j (by simp [hj])
            · exact h2 q hq2
        · rw [if_neg h3]
      · rw [if_neg h2]
    · rw [if_neg h1]

end Restrict


section SearchBlock
variable {p : ℕ} [Fact p.Prime]

/-- The weight `1 / (p - 1)` of a nonzero ratio and zero for the other register values. -/
noncomputable def wt (p : ℕ) (σ : Bits (wid p)) : ℝ := if ValidR p σ then 1 / ((p : ℝ) - 1) else 0

theorem norm_alpha_sq (hp : 5 ≤ p) : ‖alpha p‖ ^ 2 = 1 / ((p : ℝ) - 1) := by
  unfold alpha
  rw [Complex.norm_real, Real.norm_eq_abs, sq_abs, inv_pow, Real.sq_sqrt]
  · simp
  · have : (5 : ℝ) ≤ p := by exact_mod_cast hp
    linarith

theorem extZ_smul (k : ℕ) {n : ℕ} (a : ℂ) (ψ : Bits n → ℂ) : extZ k (a • ψ) = a • extZ k ψ := by
  funext b
  unfold extZ
  by_cases h : Blank k b
  · simp [h]
  · simp [h]

theorem queries_lift (k : ℕ) {n m l : ℕ} (T : Circ n m l) : queries (T.map (Instr.lift k)) = queries T := by
  unfold queries
  rw [List.countP_map]
  congr 1
  funext i
  simp [Instr.lift_isQuery]

theorem run_prepA {nP nS nΦ nR m' l' : ℕ} (Cp : Circ nP 0 0) (posP : Fin nP → Fin nS)
    (hposP : Function.Injective posP) (O : Bits m' → Bits l') :
    run O ((((castC m' l' Cp).map (mapI posP)).map (Instr.lift nΦ)).map (Instr.lift nR))
        (basis (fun _ : Fin (nS + nΦ + nR) => false)) =
      extZ nR (extZ nΦ (tens posP (fun _ => false) (run noOracle Cp (basis (fun _ => false))))) := by
  have e0 : basis (fun _ : Fin (nS + nΦ + nR) => false) =
      extZ nR (extZ nΦ (basis (fun _ : Fin nS => false))) := by
    rw [ext_basis_zero nΦ, ext_basis_zero nR]
  rw [e0, run_lift O nR, run_lift O nΦ, run_map_basis posP hposP O (fun _ => false), castC_run]

theorem search_block {c : ℕ} (hc : MulModCirc c) (hp : 5 ≤ p) {l nC : ℕ} (C : Circ nC (6 * wid p) l)
    (hCwf : ∀ i ∈ C, i.WF) (out : Fin (6 * (6 * wid p)) → Fin nC) (hout : Function.Injective out)
    (known : U4 p) {nR : ℕ} (R : Circ nR (6 * wid p) l) (hRwf : ∀ i ∈ R, i.WF)
    (rin : Fin (6 * wid p) → Fin nR) (rout : Fin l → Fin nR)
    (hrin : Function.Injective rin) (hrout : Function.Injective rout) (hrd : ∀ a j, rin a ≠ rout j) :
    ∃ (n : ℕ) (A : Circ n (6 * wid p) l) (fl : Fin n) (res : Fin (wid p) → Fin n),
      (∀ i ∈ A, i.WF) ∧ Function.Injective res ∧
      n ≤ nC + (2 * wid p + 1) + Kt c * Bq p l + No c p + nR ∧
      (∃ c₁ : ℕ, A.length ≤ c₁ * wid p ^ 2 + c₁ + (C.length + Kt c * Bq p l +
          (queries C + 7) * (2 * No c p + R.length))) ∧
      queries A = (queries C + 7) * queries R ∧
      ∀ (f f' : U4 p → Bits l), Computes (bitOracle f) R rin rout (bitOracle f') →
        ∀ σ : Bits (wid p), goodMass (bitOracle f) A fl res σ = wt p σ *
          ∑ w : Bits (6 * (6 * wid p)),
            (if flagB known (fun z => bitOracle f' (Fo p σ z)) σ w = true then
              outProb (fun z => bitOracle f' (Fo p σ z)) C out w else 0) := by
  classical
  obtain ⟨c₁, Cp, reg, hCpwf, hreg, hClen, hCprun⟩ := prep_uniform_n p hp
  obtain ⟨nS, S, posP, fl, hposP, hSwf, hSfrz, hnS, hSlen, hSq, hSsem⟩ :=
    tail_exists hc hp C hCwf out hout known reg hreg
  obtain ⟨nΦ, cs, ctlΦ, inΦ, outΦ, hcswf, hctlΦ, hinΦ, houtΦ, d1, d2, d3, hnΦ, hcsl, hcomp⟩ :=
    Cap.computes_split (Cap_ora p hc hp)
  have hC' : Computes noOracle (cs.map CG.toI) (Fin.append ctlΦ inΦ) outΦ
      (fun x : Bits (wid p + 6 * wid p) =>
        Fo p (fun j => x (Fin.castAdd _ j)) (fun j => x (Fin.natAdd _ j))) := by
    have : (fun x : Bits (wid p + 6 * wid p) =>
        Fo p (fun j => x (Fin.castAdd _ j)) (fun j => x (Fin.natAdd _ j))) = oraF p := by
      funext x
      unfold Fo
      rw [Fin.append_castAdd_natAdd]
    rw [this]; exact hcomp
  have hctl : Function.Injective (posP ∘ reg) := hposP.comp hreg
  set prepS : Circ nS (6 * wid p) l := (castC (6 * wid p) l Cp).map (mapI posP) with hprepS
  set prepA : Circ (nS + nΦ + nR) (6 * wid p) l := (prepS.map (Instr.lift nΦ)).map (Instr.lift nR) with hprepA
  set SubS := substCtlSub cs (posP ∘ reg) ctlΦ inΦ outΦ R rin rout S with hSubS
  have hSubwf : ∀ i ∈ SubS, i.WF :=
    wf_substCtlSub cs (posP ∘ reg) hcswf hctlΦ hinΦ houtΦ d1 d2 d3 hctl R hRwf hrin hrout hrd S hSwf
      (fun i hi => (hSfrz i hi).1) (fun i hi => (hSfrz i hi).2)
  refine ⟨nS + nΦ + nR, prepA ++ SubS, Fin.castAdd nR (Fin.castAdd nΦ fl),
    fun j => Fin.castAdd nR (Fin.castAdd nΦ ((posP ∘ reg) j)), ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i hi
    rw [List.mem_append] at hi
    rcases hi with hi | hi
    · obtain ⟨i1, hi1, rfl⟩ := List.mem_map.mp hi
      refine Instr.lift_wf _ _ ?_
      obtain ⟨i2, hi2, rfl⟩ := List.mem_map.mp hi1
      refine Instr.lift_wf _ _ ?_
      obtain ⟨i3, hi3, rfl⟩ := List.mem_map.mp hi2
      exact mapI_wf posP hposP i3 (castC_wf _ _ Cp hCpwf i3 hi3)
    · exact hSubwf i hi
  · intro a b hab
    exact hctl ((Fin.castAdd_injective _ _ (Fin.castAdd_injective _ _ hab)))
  · have := hnS
    omega
  · refine ⟨c₁, ?_⟩
    have h1 : prepA.length = prepS.length := by simp [hprepA]
    have h2 : prepS.length ≤ Cp.length := by
      simp only [hprepS, List.length_map]; exact castC_length _ _ Cp
    have h3 := length_substCtlSub cs (posP ∘ reg) (ctlΦ := ctlΦ) (inΦ := inΦ) (outΦ := outΦ) R
      (rin := rin) (rout := rout) S
    rw [List.length_append, h1]
    have h4 : queries S * (2 * cs.length + R.length) ≤ (queries C + 7) * (2 * No c p + R.length) := by
      rw [hSq]
      exact Nat.mul_le_mul_left _ (by omega)
    have h5 : SubS.length ≤ S.length + (queries C + 7) * (2 * No c p + R.length) :=
      h3.trans (Nat.add_le_add_left h4 _)
    linarith [h2, hClen, hSlen, h5]
  · have hq1 : queries prepA = 0 := by
      simp only [hprepA, hprepS, queries_lift, queries_map, castC_queries]
    unfold queries at hq1 ⊢
    rw [List.countP_append, hq1]
    have := queries_substCtlSub (rin := rin) (rout := rout) (ctlΦ := ctlΦ) (inΦ := inΦ) (outΦ := outΦ) cs (posP ∘ reg) R S
    unfold queries at this hSq
    rw [hSubS, this, hSq]
    ring
  · intro f f' hRc σ
    have hψ : run noOracle Cp (basis (fun _ => false)) = fun b => if (∀ q, (∀ j, reg j ≠ q) → b q = false) ∧
        1 ≤ natOfBits (readReg reg b) ∧ natOfBits (readReg reg b) < p then alpha p else 0 := by
      rw [hCprun]; rfl
    have hrun : run (bitOracle f) (prepA ++ SubS) (basis (fun _ => false)) = fun b =>
        ∑ ρ : Bits (wid p), (if ValidR p ρ then alpha p else 0) *
          extZ nR (extZ nΦ (run (fun z => bitOracle f' (Fo p ρ z)) S
            (basis (xorInto (posP ∘ reg) ρ (fun _ => false))))) b := by
      rw [run_append_circ, hprepA, hprepS, run_prepA Cp posP hposP]
      have := substCtlSub_run_sum cs (posP ∘ reg) (Fo p) hcswf hctlΦ hinΦ houtΦ d1 d2 d3 hC' hctl R
        (bitOracle f) (bitOracle f') hRc hrin hrout hrd S hSwf (fun i hi => (hSfrz i hi).1)
        (fun i hi => (hSfrz i hi).2) (tens posP (fun _ => false) (run noOracle Cp (basis (fun _ => false))))
      rw [hSubS, this]
      funext b
      refine Finset.sum_congr rfl fun ρ _ => ?_
      rw [prep_restrict posP hposP reg hreg _ hψ ρ]
      have hsm : (fun c => (if ValidR p ρ then alpha p else 0) *
          basis (xorInto (posP ∘ reg) ρ (fun _ => false)) c) =
          (if ValidR p ρ then alpha p else 0) • basis (xorInto (posP ∘ reg) ρ (fun _ => false)) := rfl
      rw [hsm, run_smul, extZ_smul, extZ_smul]
      rfl
    unfold goodMass
    rw [hrun]
    rw [mass_split (nΦ := nΦ) (nR := nR) (posP ∘ reg) fl (fun ρ => if ValidR p ρ then alpha p else 0)
      (fun ρ => run (fun z => bitOracle f' (Fo p ρ z)) S (basis (xorInto (posP ∘ reg) ρ (fun _ => false))))
      (fun ρ => (hSsem (fun z => bitOracle f' (Fo p ρ z)) ρ).1) σ]
    rw [(hSsem (fun z => bitOracle f' (Fo p σ z)) σ).2 σ, if_pos rfl]
    congr 1
    unfold wt
    by_cases hv : ValidR p σ
    · simp only [hv, if_true]; exact norm_alpha_sq hp
    · simp [hv]

end SearchBlock

end U03W3
