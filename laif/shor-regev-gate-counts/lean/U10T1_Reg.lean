import U10T1_Machine
import U10T1_Prog

/-!
# Registers carrying a machine configuration

A configuration is encoded by one bit per (tape, cell, symbol), one bit per (tape, cell) for the
head mark, and one bit per state.  A phase step of a register program acts on the registers of a
window of cells.
-/

namespace U10T1

/-- Registers: symbol bits, head marks and state bits of the machine, input bits, output bits. -/
inductive Reg (d : ℕ) (Q Γ : Type) : Type
  | cell (i : Fin d) (u : ℤ) (a : Γ)
  | mark (i : Fin d) (u : ℤ)
  | st (q : Q)
  | inp (k : ℕ)
  | out (k : ℕ)
  deriving DecidableEq

variable {d : ℕ} {Q Γ : Type} [DecidableEq Q] [DecidableEq Γ]

/-- The register valuation of a configuration (one-hot symbols, head marks, one-hot state); the input
registers carry the input bits `x`, the output registers are `false`. -/
def encCfg (c : Cfg d Q Γ) (x : ℕ → Bool) : Reg d Q Γ → Bool
  | .cell i u a => decide (c.tape i u = a)
  | .mark i u => decide (c.head i = u)
  | .st q => decide (c.q = q)
  | .inp k => x k
  | .out _ => false

variable [Fintype Q] [Fintype Γ]

/-- The registers of a window of cells (symbol bits, head marks) and the state registers. -/
noncomputable def winRegs (W : Fin d → Finset ℤ) : List (Reg d Q Γ) :=
  (Finset.univ.toList.flatMap fun i => (W i).toList.flatMap fun u =>
      Reg.mark i u :: (Finset.univ.toList.map fun a => Reg.cell i u a)) ++
  (Finset.univ.toList.map fun q => Reg.st q)

lemma mem_winRegs {W : Fin d → Finset ℤ} {r : Reg d Q Γ} :
    r ∈ winRegs W ↔
      (∃ i u, u ∈ W i ∧ (r = Reg.mark i u ∨ ∃ a, r = Reg.cell i u a)) ∨ ∃ q, r = Reg.st q := by
  simp only [winRegs, List.mem_append, List.mem_flatMap, List.mem_cons, List.mem_map,
    Finset.mem_toList, Finset.mem_univ, true_and]
  constructor
  · rintro (⟨i, u, hu, h⟩ | ⟨q, rfl⟩)
    · left; refine ⟨i, u, hu, ?_⟩
      rcases h with h | ⟨a, h⟩
      · exact Or.inl h
      · exact Or.inr ⟨a, h.symm⟩
    · right; exact ⟨q, rfl⟩
  · rintro (⟨i, u, hu, h⟩ | ⟨q, rfl⟩)
    · left; refine ⟨i, u, hu, ?_⟩
      rcases h with h | ⟨a, h⟩
      · exact Or.inl h
      · exact Or.inr ⟨a, h.symm⟩
    · right; exact ⟨q, rfl⟩

/-- Agreement of two register valuations on a set of registers. -/
def AgreeOn (S : Reg d Q Γ → Prop) (V V' : Reg d Q Γ → Bool) : Prop := ∀ r, S r → V r = V' r

/-- A phase step of a register program on the window `W`: if the circuit computes the phase map on the
encodings of a configuration whose phase stays in `W`, then the step carries a valuation that agrees
with the encoding of the configuration at the start (on a set of registers containing the window)
to one that agrees with the encoding of the configuration at the end of the phase. -/
theorem win_step (M : TM d Q Γ) (Qb : Q → Bool) (W : Fin d → Finset ℤ) (τ : ℕ)
    (c : Cfg d Q Γ) (x : ℕ → Bool) (s : Step (Reg d Q Γ))
    (hΩi : s.Ωi = winRegs W) (hΩo : s.Ωo = winRegs W)
    (hspec : s.C.eval ((winRegs W).map (fun r => encCfg c x r)) =
      (winRegs W).map (fun r => encCfg (pcfg M Qb c τ) x r))
    (hheads : ∀ s' ≤ τ, ∀ i, (pcfg M Qb c s').head i ∈ W i)
    (S : Reg d Q Γ → Prop) (hS : ∀ r ∈ winRegs W, S r) (V : Reg d Q Γ → Bool)
    (hV : AgreeOn S V (encCfg c x)) :
    AgreeOn S (s.sem V) (encCfg (pcfg M Qb c τ) x) := by
  intro r hr
  set c' := pcfg M Qb c τ with hc'
  by_cases hin : r ∈ winRegs W
  · have hmap : s.Ωi.map V = (winRegs W).map (encCfg c x) := by
      rw [hΩi]; exact List.map_congr_left (fun r' hr' => hV r' (hS r' hr'))
    have hidx : s.Ωo.idxOf r = (winRegs W).idxOf r := by rw [hΩo]
    have hspec' : s.C.eval (s.Ωi.map V) = (winRegs W).map (encCfg c' x) := by
      rw [hmap]; exact hspec
    have hlt : (winRegs W).idxOf r < (winRegs W).length := List.idxOf_lt_length_iff.mpr hin
    unfold Step.sem
    rw [if_pos (hΩo ▸ hin), hspec', hidx]
    simp [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hlt]
  · have hnin : r ∉ s.Ωo := hΩo ▸ hin
    unfold Step.sem
    rw [if_neg hnin, hV r hr]
    have hW : ∀ i, c.head i ∈ W i := fun i => by
      have := hheads 0 (Nat.zero_le _) i
      simpa [pcfg] using this
    obtain ⟨_, _, h3⟩ := phase_local M Qb (fun i => (↑(W i) : Set ℤ)) c c
      (Agree.mk rfl (fun _ => rfl) (fun _ _ _ => rfl)) τ
      (by intro s' hs' i; simpa using hheads s' hs' i)
    cases r with
    | cell i u a =>
      have hu : u ∉ W i := fun hu => hin (mem_winRegs.mpr (Or.inl ⟨i, u, hu, Or.inr ⟨a, rfl⟩⟩))
      have := h3 i u (by simpa using hu)
      simp [encCfg, hc', this]
    | mark i u =>
      have hu : u ∉ W i := fun hu => hin (mem_winRegs.mpr (Or.inl ⟨i, u, hu, Or.inl rfl⟩))
      have e1 : c.head i ≠ u := fun e => hu (e ▸ hW i)
      have e2 : c'.head i ≠ u := fun e => hu (e ▸ hheads τ le_rfl i)
      simp [encCfg, e1, e2]
    | st q => exact absurd (mem_winRegs.mpr (Or.inr ⟨q, rfl⟩)) hin
    | inp k => simp [encCfg]
    | out k => simp [encCfg]

end U10T1
