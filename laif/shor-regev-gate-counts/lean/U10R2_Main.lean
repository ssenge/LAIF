import Mathlib
import U10R0_Iface
import U10R2_Or
import U10R2_Unroll
import U10T1_Init
import U10R2_Adder

/-!
# Unrolling an oblivious multitape machine into a circuit
-/

namespace U10R2
open U10T1 U10R

/-- Unrolling: the step simulation gives the unrolling of every oblivious machine into a circuit of
fan-in and fan-out at most 2 whose size is linear in `τ + n + 1`. -/
theorem unroll_of_stepsim (h : I_StepSim) : I_Unroll := by
  intro d Q Γ _ _ _ _ T n τ hobl
  set Cells := cellsOf T n τ with hCells
  obtain ⟨P, hPsize, -, hPsem⟩ := h T n τ Cells hobl (head_mem_cellsOf T n τ hobl)
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · refine ⟨⟨[], []⟩, ⟨by simp, by simp⟩, ?_, rfl, by simp [Circuit.size], ?_⟩
    · intro u; simp [tr, srcCount]
    · intro x; simp [Circuit.eval]
  -- the program
  set Pf : List (Step (Reg d Q Γ)) := [initStep T n Cells] ++ P ++ outSteps T n with hPf
  let ρ0 : Reg d Q Γ → ℕ := fun r => match r with
    | .inp k => if k < 2 * n then k else 0
    | _ => 0
  have hρ0 : ∀ r, ρ0 r < 2 * n := by
    intro r; cases r <;> simp [ρ0] <;> first | omega | (split_ifs <;> omega)
  let st0 : St (Reg d Q Γ) := ⟨[], ρ0⟩
  let B := build (2 * n) Pf st0
  have hinv : ∀ x : ℕ → Bool, Inv (2 * n) ((List.range (2 * n)).map x) B
      (progSem Pf (fun r => x (ρ0 r))) := by
    intro x
    refine (lemma1 (n := 2 * n) (x := (List.range (2 * n)).map x) Pf st0 _ ?_).1
    refine ⟨by simp, by intro i hi; simp [st0] at hi, ?_⟩
    intro r
    refine ⟨by simpa [st0] using hρ0 r, ?_⟩
    simp [st0, wires_nil, List.getD_eq_getElem?_getD, hρ0 r]
  let C0 : Circuit (2 * n) := ⟨B.gs, (List.range (2 * n)).map (fun k => B.ρ (Reg.out k))⟩
  have hWF0 : C0.WF := by
    have := hinv (fun _ => false)
    refine ⟨this.2.1, ?_⟩
    intro o ho
    obtain ⟨k, _, rfl⟩ := List.mem_map.mp ho
    exact (this.2.2 _).1
  have hsize0 : C0.size = progSize Pf := by
    have := (lemma1 (n := 2 * n) (x := (List.range (2 * n)).map (fun _ => false)) Pf st0
      (fun r => false) (by
        refine ⟨by simp, by intro i hi; simp [st0] at hi, ?_⟩
        intro r
        refine ⟨by simpa [st0] using hρ0 r, ?_⟩
        simp [st0, wires_nil, List.getD_eq_getElem?_getD, hρ0 r])).2
    simpa [Circuit.size, C0, st0] using this
  have hev : ∀ x : ℕ → Bool, C0.eval ((List.range (2 * n)).map x) =
      (List.range (2 * n)).map
        (fun k => T.dec ((runCfg T n x τ).tape (T.outLoc n k).1 (T.outLoc n k).2)) := by
    intro x
    have hI := hinv x
    set V0 : Reg d Q Γ → Bool := fun r => x (ρ0 r) with hV0
    set V1 := (initStep T n Cells).sem V0 with hV1
    set V2 := progSem P V1 with hV2
    have hag1 : AgreeOn (CellRegs Cells) V1 (encCfg (T.init n x) x) := by
      intro r hr
      refine initStep_sem T n Cells x V0 (fun k hk => ?_) ?_
      · simp [hV0, ρ0, hk]
      · rcases hr with ⟨i, u, a, rfl, hm⟩ | ⟨q, rfl⟩
        · exact mem_liveRegs.mpr (Or.inl ⟨i, u, hm, Or.inr ⟨a, rfl⟩⟩)
        · exact mem_liveRegs.mpr (Or.inr ⟨q, rfl⟩)
    have hag2 := hPsem x V1 hag1
    have hprog : progSem Pf V0 = progSem (outSteps T n) V2 := by
      rw [hPf, progSem_append, progSem_append]; rfl
    unfold Circuit.eval
    simp only [C0, List.map_map]
    apply List.map_congr_left
    intro k hk
    have hk' : k < 2 * n := List.mem_range.mp hk
    have := (hI.2.2 (Reg.out k)).2
    simp only [Function.comp]
    rw [this, hprog]
    unfold outSteps
    rw [outs_value T n _ (List.nodup_range) V2 hk]
    exact outIn_any T n k V2 _ x (fun a => hag2 _ (Or.inl ⟨_, _, a, rfl,
      outLoc_mem_cellsOf T n τ k hk'⟩))
  -- size
  have hq : 1 ≤ Fintype.card Q := Fintype.card_pos_iff.mpr ⟨T.M.q0⟩
  have hg : 1 ≤ Fintype.card Γ := Fintype.card_pos_iff.mpr ⟨T.blank⟩
  have hsz : C0.size ≤ (d * (τ + 1) + 2 * n) * (Fintype.card Γ + 1) + Fintype.card Q +
      stepConst (Fintype.card Q) (Fintype.card Γ) d * τ + 2 * n * (Fintype.card Γ + 1) := by
    rw [hsize0, hPf]
    simp only [progSize, List.map_append, List.sum_append, List.map_cons, List.map_nil,
      List.sum_cons, List.sum_nil] at hPsize ⊢
    have h1 : (initStep T n Cells).C.size = Cells.card * (Fintype.card Γ + 1) + Fintype.card Q := by
      show ((liveRegs (Q := Q) (Γ := Γ) Cells).map (gateFor T n)).length = _
      rw [List.length_map, liveRegs_length]
    have h2 := outSteps_size T n
    unfold progSize at h2
    have h3 : Cells.card * (Fintype.card Γ + 1) ≤ (d * (τ + 1) + 2 * n) * (Fintype.card Γ + 1) :=
      Nat.mul_le_mul_right _ (cellsOf_card T n τ)
    omega
  obtain ⟨C', hW', hF', hl', hs', he'⟩ := fanout_two C0 hWF0
  refine ⟨C', hW', hF', by simpa [C0] using hl', ?_, ?_⟩
  · refine hs'.trans ?_
    have := size_arith (Fintype.card Q) (Fintype.card Γ) d τ n hq hg
    have hl : C0.outs.length = 2 * n := by simp [C0]
    rw [hl]
    calc 3 * (C0.size + 2 * n) + 2 * n
        ≤ 3 * (((d * (τ + 1) + 2 * n) * (Fintype.card Γ + 1) + Fintype.card Q +
          stepConst (Fintype.card Q) (Fintype.card Γ) d * τ +
          2 * n * (Fintype.card Γ + 1)) + 2 * n) + 2 * n := by omega
      _ ≤ _ := by linarith
  · intro x
    rw [he' _ (by simp), hev x]

/-- The bit adder is an oblivious machine family computing the sum bits in `n + 1 ≤ 2 n` steps. -/
theorem oblMachine_add : OblMachine addFn (fun n => (n : ℝ)) := by
  refine ⟨2, Bool, Bool, inferInstance, inferInstance, inferInstance, inferInstance, addT', 2, 1, ?_⟩
  intro n hn
  refine ⟨n + 1, ?_, addT'_oblivious n _, addT'_computes n⟩
  have : (1 : ℝ) ≤ n := by exact_mod_cast hn
  push_cast
  linarith

/-- The step simulation gives a circuit of fan-in and fan-out at most 2 for the sum of two
`4`-bit numbers. -/
theorem adder_circuit_four (h : I_StepSim) :
    ∃ C : Circuit (2 * 4), C.WF ∧ FanOut2 C ∧ ComputesFn 4 addFn C := by
  obtain ⟨C, hwf, hfo, hlen, -, hev⟩ := unroll_of_stepsim h addT' 4 5 (addT'_oblivious 4 5)
  refine ⟨C, hwf, hfo, hlen, fun x => ?_⟩
  rw [hev x]
  apply List.map_congr_left
  intro k hk
  exact addT'_computes 4 x k (by simpa using hk)

example (h : I_StepSim) : ∃ C : Circuit (2 * 4), C.WF ∧ FanOut2 C ∧ ComputesFn 4 addFn C :=
  adder_circuit_four h

end U10R2
