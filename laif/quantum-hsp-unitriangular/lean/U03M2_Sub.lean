import Mathlib
import Targets.QModel
import Units.T12_Circ
import Units.T12_Subst
import U03M2_Lin
import U03M2_Reloc

/-!
# Substituting a circuit that implements the oracle for the oracle queries

Every query of a circuit `S` is replaced by a circuit `R`, moved so that its input register lands on the
query input register, its output register on the query output register, and all its other qubits on a fresh
block of `nR` qubits that starts and ends in the zero state.
-/

namespace U03M2
open Targets
open scoped Classical

variable {nS nR m' l : ℕ}

theorem extZ_eq_sum (k : ℕ) {n : ℕ} (ψ : Bits n → ℂ) :
    extZ k ψ = fun b => ∑ c : Bits n, ψ c * basis (joinZ k c) b := by
  funext b
  by_cases hb : Blank k b
  · rw [Finset.sum_eq_single (restr k b)]
    · simp [extZ, hb, basis, joinZ_restr k b hb]
    · intro c _ hc
      have : ¬ (b = joinZ k c) := fun h => hc (by rw [h, restr_joinZ])
      simp [basis, this, Ne.symm, eq_comm]
    · simp
  · rw [Finset.sum_eq_zero]
    · simp [extZ, hb]
    · intro c _
      have : b ≠ joinZ k c := fun h => hb (h ▸ blank_joinZ k c)
      simp [basis, this, Ne.symm, eq_comm]

/-- Positions of the relocated circuit: its input and output registers lie on the query registers. -/
noncomputable def embedR (inp : Fin m' → Fin nS) (out : Fin l → Fin nS) (rin : Fin m' → Fin nR)
    (rout : Fin l → Fin nR) : Fin nR → Fin (nS + nR) :=
  embedE (Fin.append inp out) (Fin.append rin rout)

theorem append_inj {α : Type*} {a b : ℕ} (f : Fin a → α) (g : Fin b → α) (hf : Function.Injective f)
    (hg : Function.Injective g) (hd : ∀ x y, f x ≠ g y) : Function.Injective (Fin.append f g) := by
  intro x y h
  induction x using Fin.addCases with
  | left i =>
    induction y using Fin.addCases with
    | left i' => simp at h; rw [hf h]
    | right j' => simp at h; exact (hd _ _ h).elim
  | right j =>
    induction y using Fin.addCases with
    | left i' => simp at h; exact (hd _ _ h.symm).elim
    | right j' => simp at h; rw [hg h]

section
variable {inp : Fin m' → Fin nS} {out : Fin l → Fin nS} {rin : Fin m' → Fin nR} {rout : Fin l → Fin nR}
  (hrin : Function.Injective rin) (hrout : Function.Injective rout) (hrd : ∀ a j, rin a ≠ rout j)

include hrin hrout hrd in
theorem embedR_in' (a : Fin m') :
    embedR inp out rin rout (rin a) = Fin.castAdd nR (inp a) := by
  have := embedE_in (Fin.append inp out) (append_inj rin rout hrin hrout hrd) (Fin.castAdd l a)
  simpa [embedR] using this

include hrin hrout hrd in
theorem embedR_out' (j : Fin l) :
    embedR inp out rin rout (rout j) = Fin.castAdd nR (out j) := by
  have := embedE_in (Fin.append inp out) (append_inj rin rout hrin hrout hrd) (Fin.natAdd m' j)
  simpa [embedR] using this

theorem embedR_other (q : Fin nR) (h1 : ∀ a, rin a ≠ q) (h2 : ∀ j, rout j ≠ q) :
    embedR inp out rin rout q = Fin.natAdd nS q := by
  refine embedE_out (Fin.append inp out) q ?_
  intro k
  induction k using Fin.addCases with
  | left a => simpa using h1 a
  | right j => simpa using h2 j

include hrin hrout hrd in
theorem embedR_inj' (hinp : Function.Injective inp) (hout : Function.Injective out)
    (hd : ∀ a j, inp a ≠ out j) : Function.Injective (embedR inp out rin rout) :=
  embedE_inj (append_inj inp out hinp hout hd) (append_inj rin rout hrin hrout hrd)

end

/-- Substitute a query by the relocated circuit. -/
noncomputable def subR (R : Circ nR m' l) (rin : Fin m' → Fin nR) (rout : Fin l → Fin nR) :
    Instr nS m' l → Circ (nS + nR) m' l
  | .query inp out => R.map (mapI (embedR inp out rin rout))
  | i => [i.lift nR]

/-- The circuit after replacing every query by the relocated circuit `R`. -/
noncomputable def substSub (R : Circ nR m' l) (rin : Fin m' → Fin nR) (rout : Fin l → Fin nR)
    (S : Circ nS m' l) : Circ (nS + nR) m' l := S.flatMap (subR R rin rout)

theorem subR_nonquery (R : Circ nR m' l) (rin : Fin m' → Fin nR) (rout : Fin l → Fin nR)
    (i : Instr nS m' l) (hi : i.isQuery = false) : subR R rin rout i = [i.lift nR] := by
  cases i <;> first | rfl | (simp [Instr.isQuery] at hi)

section
variable (R : Circ nR m' l) {rin : Fin m' → Fin nR} {rout : Fin l → Fin nR} (Oraw Gr : Bits m' → Bits l)
  (hR : Computes Oraw R rin rout Gr)
  (hrin : Function.Injective rin) (hrout : Function.Injective rout) (hrd : ∀ a j, rin a ≠ rout j)
  {inp : Fin m' → Fin nS} {out : Fin l → Fin nS}
  (hinp : Function.Injective inp) (hout : Function.Injective out) (hd : ∀ a j, inp a ≠ out j)

include hR hrin hrout hrd hinp hout hd in
theorem relocated_basis (c : Bits nS) :
    run Oraw (R.map (mapI (embedR inp out rin rout))) (basis (joinZ nR c)) =
      basis (joinZ nR (xorInto out (Gr (fun a => c (inp a))) c)) := by
  have he := embedR_inj' hrin hrout hrd hinp hout hd
  rw [run_map_basis _ he]
  set e := embedR inp out rin rout with hedef
  set b' : Bits nR := fun a => joinZ nR c (e a) with hb'
  have hclean : ∀ q, (∀ j, rin j ≠ q) → (∀ j, rout j ≠ q) → b' q = false := by
    intro q h1 h2
    simp only [hb', hedef]
    rw [embedR_other q h1 h2]; exact joinZ_nat nR c q
  have hread : readReg rin b' = fun a => c (inp a) := by
    funext a
    simp only [readReg, hb', hedef]
    rw [embedR_in' hrin hrout hrd, joinZ_cast]
  rw [hR b' hclean, hread]
  set v := Gr (fun a => c (inp a))
  set c2 := joinZ nR (xorInto out v c) with hc2
  have hc2e : (fun a => c2 (e a)) = xorInto rout v b' := by
    funext q
    by_cases h1 : ∃ a, rin a = q
    · obtain ⟨a, rfl⟩ := h1
      simp only [hc2, hedef, embedR_in' hrin hrout hrd, joinZ_cast]
      rw [xorInto_of_not _ _ _ _ (fun j => (hd a j).symm), xorInto_of_not _ _ _ _ (fun j => (hrd a j).symm)]
      simp only [hb', hedef, embedR_in' hrin hrout hrd, joinZ_cast]
    · by_cases h2 : ∃ j, rout j = q
      · obtain ⟨j, rfl⟩ := h2
        simp only [hc2, hedef, embedR_out' hrin hrout hrd, joinZ_cast]
        rw [xorInto_out out hout, xorInto_out rout hrout]
        simp only [hb', hedef, embedR_out' hrin hrout hrd, joinZ_cast]
      · have h1' : ∀ a, rin a ≠ q := fun a h => h1 ⟨a, h⟩
        have h2' : ∀ j, rout j ≠ q := fun j h => h2 ⟨j, h⟩
        simp only [hc2, hedef, embedR_other q h1' h2', joinZ_nat]
        rw [xorInto_of_not _ _ _ _ h2']
        exact (hclean q h1' h2').symm
  have hoff : ∀ q, q ∉ Set.range e → c2 q = joinZ nR c q := by
    intro q hq
    induction q using Fin.addCases with
    | left s =>
      simp only [hc2, joinZ_cast]
      refine xorInto_of_not _ _ _ _ (fun j hj => hq ?_)
      exact ⟨rout j, by rw [hedef, embedR_out' hrin hrout hrd, hj]⟩
    | right t => simp [hc2, joinZ_nat]
  rw [← hc2e]
  have : tens e (joinZ nR c) (basis fun a => c2 (e a)) = tens e c2 (basis fun a => c2 (e a)) := by
    funext x
    simp only [tens]
    refine if_congr ?_ rfl rfl
    exact forall_congr' fun q => imp_congr_right fun hq => by rw [hoff q hq]
  rw [this, tens_basis]


include hR hrin hrout hrd hinp hout hd in
theorem subR_query_run (ψ : Bits nS → ℂ) :
    run Oraw (R.map (mapI (embedR inp out rin rout))) (extZ nR ψ) =
      extZ nR ((Instr.query inp out).apply Gr ψ) := by
  rw [extZ_eq_sum]
  have h1 := run_sum Oraw (R.map (mapI (embedR inp out rin rout)))
    (fun c : Bits nS => ψ c • basis (joinZ nR c))
  have h2 : (fun b => ∑ c : Bits nS, ψ c * basis (joinZ nR c) b) =
      fun b => ∑ c : Bits nS, (ψ c • basis (joinZ nR c)) b := rfl
  rw [h2, h1]
  simp only [run_smul, relocated_basis R Oraw Gr hR hrin hrout hrd hinp hout hd]
  funext b
  simp only [Pi.smul_apply, smul_eq_mul]
  by_cases hb : Blank nR b
  · set c0 := xorInto out (Gr (fun a => restr nR b (inp a))) (restr nR b) with hc0
    have hz : ∀ c, xorInto out (Gr (fun a => c (inp a))) c = restr nR b →
        c = c0 := by
      intro c hc
      have hzc : (fun a => c (inp a)) = fun a => restr nR b (inp a) := by
        funext a
        rw [← hc]
        exact (xorInto_of_not _ _ _ _ (fun j h => hd a j h.symm)).symm
      rw [hzc] at hc
      rw [hc0]
      conv_lhs => rw [← xorInto_twice out (Gr fun a => restr nR b (inp a)) c]
      rw [hc]
    rw [Finset.sum_eq_single c0]
    · have hzc : (fun a => c0 (inp a)) = fun a => restr nR b (inp a) := by
        funext a
        exact xorInto_of_not _ _ _ _ (fun j h => hd a j h.symm)
      simp only [extZ, hb, if_true, Instr.apply, basis]
      rw [hzc, hc0, xorInto_twice, joinZ_restr nR b hb]
      simp [restr]
    · intro c _ hc
      have : ¬ (b = joinZ nR (xorInto out (Gr fun a => c (inp a)) c)) := by
        intro h
        apply hc
        apply hz
        rw [h, restr_joinZ]
      simp [basis, this]
    · simp
  · rw [Finset.sum_eq_zero]
    · simp [extZ, hb]
    · intro c _
      have : b ≠ joinZ nR (xorInto out (Gr fun a => c (inp a)) c) := fun h => hb (h ▸ blank_joinZ nR _)
      simp [basis, this]

end


section
variable (R : Circ nR m' l) {rin : Fin m' → Fin nR} {rout : Fin l → Fin nR} (Oraw Gr : Bits m' → Bits l)
  (hR : Computes Oraw R rin rout Gr)
  (hrin : Function.Injective rin) (hrout : Function.Injective rout) (hrd : ∀ a j, rin a ≠ rout j)

include hR hrin hrout hrd in
/-- Substituting a circuit that computes the oracle `Gr` for every query leaves the action unchanged. -/
theorem substSub_run_aux : ∀ (S : Circ nS m' l), (∀ i ∈ S, i.WF) → ∀ ψ : Bits nS → ℂ,
    run Oraw (substSub R rin rout S) (extZ nR ψ) = extZ nR (run Gr S ψ)
  | [], _, ψ => by simp [substSub, run]
  | i :: S, h, ψ => by
      have hS : ∀ j ∈ S, j.WF := fun j hj => h j (by simp [hj])
      have hi := h i (by simp)
      have IH := substSub_run_aux S hS
      unfold substSub at IH ⊢
      rw [List.flatMap_cons, run_append_circ, run_cons]
      by_cases hq : i.isQuery = true
      · cases i with
        | query inp out =>
          have := subR_query_run R Oraw Gr hR hrin hrout hrd hi.1 hi.2.1 hi.2.2 ψ
          simp only [subR]
          rw [this]
          exact IH _
        | _ => simp [Instr.isQuery] at hq
      · have hq' : i.isQuery = false := by simpa using hq
        rw [subR_nonquery R rin rout i hq']
        have h1 : run Oraw [i.lift nR] (extZ nR ψ) = extZ nR (i.apply Gr ψ) := by
          show (i.lift nR).apply Oraw (extZ nR ψ) = _
          rw [Instr.apply_lift, Instr.apply_oracle_irrel Oraw Gr i hq']
        rw [h1]
        exact IH _

end

theorem queries_map {N : ℕ} (e : Fin nR → Fin N) (R : Circ nR m' l) :
    queries (R.map (mapI e)) = queries R := by
  unfold queries
  rw [List.countP_map]
  congr 1
  funext i
  simp [mapI_isQuery]

theorem queries_substSub (R : Circ nR m' l) (rin : Fin m' → Fin nR) (rout : Fin l → Fin nR) :
    ∀ S : Circ nS m' l, queries (substSub R rin rout S) = queries S * queries R
  | [] => by simp [substSub, queries]
  | i :: S => by
      have IH := queries_substSub R rin rout S
      unfold substSub at IH ⊢
      unfold queries at IH ⊢
      rw [List.flatMap_cons, List.countP_append, IH, List.countP_cons]
      by_cases hq : i.isQuery = true
      · cases i with
        | query inp out =>
          simp only [subR, Instr.isQuery]
          have := queries_map (embedR inp out rin rout) R
          unfold queries at this
          rw [this]; simp [Instr.isQuery]; ring
        | _ => simp [Instr.isQuery] at hq
      · have hq' : i.isQuery = false := by simpa using hq
        rw [subR_nonquery R rin rout i hq']
        simp [Instr.lift_isQuery, hq']

theorem length_substSub (R : Circ nR m' l) (rin : Fin m' → Fin nR) (rout : Fin l → Fin nR) :
    ∀ S : Circ nS m' l, (substSub R rin rout S).length ≤ S.length + queries S * R.length
  | [] => by simp [substSub, queries]
  | i :: S => by
      have IH := length_substSub R rin rout S
      unfold substSub at IH ⊢
      rw [List.flatMap_cons, List.length_append]
      unfold queries at IH ⊢
      rw [List.countP_cons, List.length_cons]
      by_cases hq : i.isQuery = true
      · cases i with
        | query inp out =>
          simp only [subR, List.length_map, Instr.isQuery]
          simp only [if_true]
          nlinarith
        | _ => simp [Instr.isQuery] at hq
      · have hq' : i.isQuery = false := by simpa using hq
        rw [subR_nonquery R rin rout i hq']
        simp only [hq', List.length_cons, List.length_nil, Bool.false_eq_true, if_false, add_zero]
        omega

theorem wf_substSub (R : Circ nR m' l) (hRwf : ∀ i ∈ R, i.WF) {rin : Fin m' → Fin nR}
    {rout : Fin l → Fin nR} (hrin : Function.Injective rin) (hrout : Function.Injective rout)
    (hrd : ∀ a j, rin a ≠ rout j) (S : Circ nS m' l) (hS : ∀ i ∈ S, i.WF) :
    ∀ j ∈ substSub R rin rout S, j.WF := by
  intro j hj
  unfold substSub at hj
  obtain ⟨i, hiS, hji⟩ := List.mem_flatMap.mp hj
  have hi := hS i hiS
  by_cases hq : i.isQuery = true
  · cases i with
    | query inp out =>
      simp only [subR, List.mem_map] at hji
      obtain ⟨j', hj', rfl⟩ := hji
      exact mapI_wf _ (embedR_inj' hrin hrout hrd hi.1 hi.2.1 hi.2.2) j' (hRwf j' hj')
    | _ => simp [Instr.isQuery] at hq
  · have hq' : i.isQuery = false := by simpa using hq
    rw [subR_nonquery R rin rout i hq'] at hji
    simp at hji
    subst hji
    exact Instr.lift_wf nR i hi

end U03M2
