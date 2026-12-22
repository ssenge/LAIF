import Mathlib
import Targets.QModel
import Targets.Hyp
import U03W3_Group
import U03W3_Cls
import U03W3_Eval
import U03W3_Main

/-!
# Non-vacuity, a failing case, and the gap in the unconstrained statement

* `nonvac_validOut`: for `p = 5` the trivial residual instance (one query to the oracle, known generator `1`,
  constant decoding map) is valid for the injective hiding function of the trivial subgroup, with injective and
  disjoint registers; the residual subgroup is the known cyclic group, so every good mass vanishes.
* `accept_needs_notKnown`: without the test that the candidate lies outside the known group, the identity is accepted at
  every ratio, although nothing marked exists.
* `computes_degenerate`: if the input register of the residual circuit is not injective, the circuit computes two
  different oracles; the residual oracle is then not determined by the circuit.
-/

namespace U03W3
open Targets UnitriHSP U03M3 U03M2
open scoped Classical

instance fact_prime_five' : Fact (Nat.Prime 5) := ⟨by norm_num⟩

/-- Acceptance without the test that the candidate lies outside the known group. -/
def acceptNoK {p : ℕ} [Fact p.Prime] {l : ℕ} (f' : U4 p → Bits l) (r : (ZMod p)ˣ) (gs : Fin 6 → U4 p) : Prop :=
  ∃ i, inF (r : ZMod p) (cand r (gs i)) ∧ f' 1 = f' (cand r (gs i))

theorem accept_needs_notKnown {l : ℕ} (f' : U4 5 → Bits l) (r : (ZMod 5)ˣ) :
    acceptNoK f' r (fun _ => (1 : U4 5)) ∧ ¬ accept f' (1 : U4 5) r (fun _ => (1 : U4 5)) := by
  constructor
  · refine ⟨0, ?_, ?_⟩
    · rw [cand_one]
      show (1 : U4 5).c2 = (r : ZMod 5) * (1 : U4 5).b1
      show (0 : ZMod 5) = (r : ZMod 5) * 0
      simp
    · rw [cand_one]
  · rintro ⟨i, -, hn, -⟩
    apply hn
    rw [cand_one]
    refine ⟨rfl, rfl, rfl, 0, ?_, ?_, ?_⟩ <;> simp <;> rfl

theorem xorInto_zero {n k : ℕ} (out : Fin k → Fin n) (b : Bits n) : xorInto out (fun _ => false) b = b := by
  funext q; simp [xorInto]

/-- A degenerate residual circuit computes two different oracles. -/
theorem computes_degenerate (O : Bits 2 → Bits 1) :
    ∃ G₁ G₂ : Bits 2 → Bits 1, G₁ ≠ G₂ ∧
      Computes O ([] : Circ 2 2 1) (fun _ : Fin 2 => (0 : Fin 2)) (fun _ : Fin 1 => (1 : Fin 2)) G₁ ∧
      Computes O ([] : Circ 2 2 1) (fun _ : Fin 2 => (0 : Fin 2)) (fun _ : Fin 1 => (1 : Fin 2)) G₂ := by
  refine ⟨fun _ _ => false, fun x _ => decide (x 0 ≠ x 1), ?_, ?_, ?_⟩
  · intro h
    have := congrFun (congrFun h (fun i => if i = 0 then true else false)) 0
    simp at this
  · intro b _
    simp [run, xorInto_zero]
  · intro b _
    have : (fun x : Bits 2 => fun _ : Fin 1 => decide (x 0 ≠ x 1)) (readReg (fun _ : Fin 2 => (0 : Fin 2)) b) =
        fun _ => false := by
      funext _; simp [readReg]
    simp only [this, run, xorInto_zero]
    rfl


/-- The label length of the instance. -/
abbrev L5 : ℕ := 6 * wid 5

def rin5 : Fin (6 * wid 5) → Fin (6 * wid 5 + L5) := fun a => Fin.castAdd _ a
def rout5 : Fin L5 → Fin (6 * wid 5 + L5) := fun j => Fin.natAdd _ j

/-- The simplest residual instance: the residual oracle is the oracle itself, obtained by one query; the known
generator is the identity and the decoding map is constant. -/
noncomputable abbrev ro5 : Residual 5 L5 where
  known := 1
  n := 6 * wid 5 + L5
  R := [Instr.query rin5 rout5]
  rin := rin5
  rout := rout5
  n' := 1
  D := []
  din := fun _ => 0
  dout := fun _ => 0
  dec := fun _ => 1

theorem rin5_inj : Function.Injective rin5 := fun a b h => Fin.castAdd_injective _ _ h
theorem rout5_inj : Function.Injective rout5 := fun a b h => Fin.natAdd_injective _ _ h
theorem rd5 : ∀ a j, rin5 a ≠ rout5 j := fun a j h => natAdd_ne_castAdd L5 a j h.symm

theorem wid_five : wid 5 = 3 := by decide

theorem ro5_small : SmallCirc 2 5 L5 ro5.R := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp [ro5, Budget, wid_five, L5]
  · simp [ro5, Budget, wid_five, L5]
  · simp [ro5, queries, Budget, wid_five, L5, Instr.isQuery]
  · intro i hi
    have hi' : i ∈ [Instr.query rin5 rout5] := hi
    rw [List.mem_singleton] at hi'
    subst hi'
    exact ⟨rin5_inj, rout5_inj, rd5⟩

theorem ro5_perm : ∀ i ∈ ro5.R, i.IsPerm ∧ i.WF := by
  intro i hi
  have hi' : i ∈ [Instr.query rin5 rout5] := hi
  rw [List.mem_singleton] at hi'
  subst hi'
  exact ⟨trivial, rin5_inj, rout5_inj, rd5⟩

theorem ro5_computes (O : Bits (6 * wid 5) → Bits L5) :
    Computes O ro5.R ro5.rin ro5.rout O := by
  intro b _
  rw [run_perm_basis O ro5.R ro5_perm b]
  simp [ro5, effs, Instr.eff, readReg, rin5, rout5]
  rfl

/-- Non-vacuity: for `p = 5` the trivial residual instance is valid for the injective hiding function of the trivial
subgroup. -/
theorem nonvac_validOut : ValidOut 2 (encodeU : U4 5 → Bits L5) ⊥ (RedOut.search ro5) := by
  refine ⟨ro5_small, ?_, ?_, encodeU, ?_, ?_, ⊥, ?_, ?_, ?_⟩
  · simp [ro5]
  · intro x y; simp [ro5]
  · exact ro5_computes _
  · intro b _
    have : (fun x : Bits (6 * wid 5) => encodeU (ro5.dec (decodeU 5 (getBit x)))) = fun _ => fun _ => false := by
      funext x
      show encodeU (1 : U4 5) = _
      exact encodeU_one
    rw [this]
    show run _ ([] : Circ 1 0 0) (basis b) = basis (xorInto (fun _ : Fin (6 * wid 5) => (0 : Fin 1)) (fun _ => false) b)
    rw [xorInto_zero]
    rfl
  · intro x y
    constructor
    · intro h
      have := encodeU_injective 5 (by simpa [bitOracle] using h)
      subst this
      simp
    · intro h
      rw [Subgroup.mem_bot, inv_mul_eq_one] at h
      rw [h]
  · exact Or.inl Subgroup.zpowers_one_eq_bot.symm
  · rw [Subgroup.closure_eq_bot_iff]
    intro x hx
    simp [ro5] at hx
    simp [hx]


theorem basis_inj' {n : ℕ} {a b : Bits n} (h : basis a = basis b) : a = b := by
  have := congrFun h a
  simp only [basis, if_true] at this
  by_contra hne
  rw [if_neg hne] at this
  exact one_ne_zero this

/-- In the instance the residual oracle is the oracle itself. -/
theorem ro5_f'_eq (f' : U4 5 → Bits L5)
    (h : Computes (bitOracle (encodeU : U4 5 → Bits L5)) ro5.R ro5.rin ro5.rout (bitOracle f')) (x : U4 5) :
    f' x = encodeU x := by
  let b : Bits (6 * wid 5 + L5) := Fin.append (encodeU x) (fun _ => false)
  have hclean : ∀ q, (∀ j, rin5 j ≠ q) → (∀ j, rout5 j ≠ q) → b q = false := by
    intro q
    refine Fin.addCases (fun a => ?_) (fun j => ?_) q
    · intro h1 h2
      exact absurd rfl (h1 a)
    · intro h1 h2
      exact absurd rfl (h2 j)
  have e1 := h b hclean
  have e2 := ro5_computes (bitOracle (encodeU : U4 5 → Bits L5)) b hclean
  have e3 := basis_inj' (e1.symm.trans e2)
  have hr : readReg ro5.rin b = encodeU x := by
    funext a; simp [readReg, rin5, b, Fin.append_left]
  rw [hr] at e3
  have e4 : bitOracle f' (encodeU x) = bitOracle (encodeU : U4 5 → Bits L5) (encodeU x) := by
    funext j
    have h1 := congrFun e3 (rout5 j)
    rw [xorInto_out rout5 rout5_inj, xorInto_out rout5 rout5_inj] at h1
    have h2 : b (rout5 j) = false := by
      show Fin.append (encodeU x) (fun _ => false) (Fin.natAdd (6 * wid 5) j) = false
      rw [Fin.append_right]
    rw [h2] at h1
    simpa using h1
  rw [bitOracle_encodeU, bitOracle_encodeU] at e4
  exact e4

/-- Non-vacuity of the main statement, for the instance: the conclusion for the injective hiding function of the
trivial subgroup is the vanishing of all good masses. -/
theorem nonvac_searchA {c0 : ℕ} (hc : MulModCirc c0)
    (hS : SolverCirc 5 2 L5 (Fsub ((1 : ZMod 5), (1 : ZMod 5)))) :
    ∃ (n : ℕ) (A : Circ n (6 * wid 5) L5) (fl : Fin n) (res : Fin (wid 5) → Fin n),
      ∀ σ, goodMass (bitOracle (encodeU : U4 5 → Bits L5)) A fl res σ = 0 := by
  obtain ⟨n, A, fl, res, -, -, -, -, -, hall⟩ := searchA hc (by norm_num) hS ro5 ro5_small
    (by simp) rin5_inj rout5_inj rd5
  obtain ⟨f', T, hcomp, hf, hrem, hcl, hZ, hS2⟩ := hall encodeU ⊥ nonvac_validOut
  have hfe : ∀ x, f' x = encodeU x := ro5_f'_eq f' hcomp
  have hT : T = ⊥ := by
    rw [eq_bot_iff]
    intro t ht
    have := (hf 1 t).mpr (by simpa using ht)
    rw [hfe, hfe] at this
    have := encodeU_injective 5 this
    rw [Subgroup.mem_bot]
    exact this.symm
  exact ⟨n, A, fl, res, hZ (by rw [hT]; exact bot_le)⟩

end U03W3
