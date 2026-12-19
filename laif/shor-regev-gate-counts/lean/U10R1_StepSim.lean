import Mathlib
import U10R0_Iface
import U10R1_MultiFn

/-!
# One local register step per machine step

For head positions `pos` the window of a step consists of the state registers and the symbol
registers of the cell under each head.  On a one-hot window the next window is a function of the
current one, realised by a circuit whose outputs are the circuits of all window bits side by side.
-/

namespace U10R1
open U10T1 U10R

variable {d : ℕ} {Q Γ : Type} [DecidableEq Q] [DecidableEq Γ] [Fintype Q] [Fintype Γ]

/-- The window registers at head positions `pos`: state registers, then the symbol registers of the
cell under each head. -/
noncomputable def winL (pos : Fin d → ℤ) : List (Reg d Q Γ) :=
  (Finset.univ.toList.map (fun q => Reg.st q)) ++
  (Finset.univ.toList.flatMap fun i => Finset.univ.toList.map fun a => Reg.cell i (pos i) a)

lemma mem_winL {pos : Fin d → ℤ} {r : Reg d Q Γ} :
    r ∈ winL pos ↔ (∃ q, r = Reg.st q) ∨ ∃ i a, r = Reg.cell i (pos i) a := by
  simp only [winL, List.mem_append, List.mem_map, List.mem_flatMap, Finset.mem_toList,
    Finset.mem_univ, true_and]
  constructor
  · rintro (⟨q, rfl⟩ | ⟨i, a, rfl⟩)
    · exact Or.inl ⟨q, rfl⟩
    · exact Or.inr ⟨i, a, rfl⟩
  · rintro (⟨q, rfl⟩ | ⟨i, a, rfl⟩)
    · exact Or.inl ⟨q, rfl⟩
    · exact Or.inr ⟨i, a, rfl⟩

lemma winL_length (pos : Fin d → ℤ) :
    (winL pos : List (Reg d Q Γ)).length = Fintype.card Q + d * Fintype.card Γ := by
  simp [winL, List.length_flatMap, Finset.length_toList]

/-- The pair (state, symbols under the heads). -/
abbrev Loc (d : ℕ) (Q Γ : Type) := Q × (Fin d → Γ)

/-- Value of a window register for a state and the symbols under the heads. -/
def regVal (a : Loc d Q Γ) : Reg d Q Γ → Bool
  | .st q => decide (a.1 = q)
  | .cell i _ a' => decide (a.2 i = a')
  | _ => false

/-- One-hot encoding of a state and the symbols under the heads on the window. -/
noncomputable def encA (pos : Fin d → ℤ) (a : Loc d Q Γ) : List Bool :=
  (winL pos : List (Reg d Q Γ)).map (regVal a)

lemma encA_length (pos : Fin d → ℤ) (a : Loc d Q Γ) :
    (encA pos a).length = (winL pos : List (Reg d Q Γ)).length := by simp [encA]

lemma encA_inj (pos : Fin d → ℤ) {a a' : Loc d Q Γ} (h : encA pos a = encA pos a') : a = a' := by
  have h' := (List.map_inj_left.mp h)
  have h1 := h' (Reg.st a.1) (mem_winL.mpr (Or.inl ⟨_, rfl⟩))
  have h2 : ∀ i, a.2 i = a'.2 i := by
    intro i
    have := h' (Reg.cell i (pos i) (a.2 i)) (mem_winL.mpr (Or.inr ⟨i, _, rfl⟩))
    exact (by simpa [regVal] using this : a'.2 i = a.2 i).symm
  simp [regVal] at h1
  exact Prod.ext h1.symm (funext h2)

/-- The next state and written symbols. -/
def nxt (M : TM d Q Γ) (a : Loc d Q Γ) : Loc d Q Γ :=
  ((M.δ a.1 a.2).1, (M.δ a.1 a.2).2.1)

/-- The window map on bit lists: next window on one-hot windows, anything on other lists. -/
noncomputable def fWin (M : TM d Q Γ) (pos : Fin d → ℤ) (w : List Bool) : List Bool :=
  if h : ∃ a : Loc d Q Γ, encA pos a = w then encA pos (nxt M (Classical.choose h))
  else List.replicate (winL pos : List (Reg d Q Γ)).length false

lemma fWin_len (M : TM d Q Γ) (pos : Fin d → ℤ) (w : List Bool) :
    (fWin M pos w).length = (winL pos : List (Reg d Q Γ)).length := by
  unfold fWin; split_ifs <;> simp [encA_length]

lemma fWin_enc (M : TM d Q Γ) (pos : Fin d → ℤ) (a : Loc d Q Γ) :
    fWin M pos (encA pos a) = encA pos (nxt M a) := by
  have h : ∃ a' : Loc d Q Γ, encA pos a' = encA pos a := ⟨a, rfl⟩
  unfold fWin
  rw [dif_pos h, encA_inj pos (Classical.choose_spec h)]

lemma multi_win (M : TM d Q Γ) (pos : Fin d → ℤ) :
    ∃ C : Circuit (winL pos : List (Reg d Q Γ)).length, C.WF ∧
      C.outs.length = (winL pos : List (Reg d Q Γ)).length ∧
      C.size ≤ (winL pos : List (Reg d Q Γ)).length * 5 * 2 ^ (winL pos : List (Reg d Q Γ)).length ∧
      ∀ x : List Bool, x.length = (winL pos : List (Reg d Q Γ)).length →
        C.eval x = fWin M pos x :=
  multi_fn _ _ (fWin M pos) (fun x _ => fWin_len M pos x)

/-- The step circuit for head positions `pos`. -/
noncomputable def stepAt (M : TM d Q Γ) (pos : Fin d → ℤ) : Step (Reg d Q Γ) :=
  ⟨winL pos, winL pos, Classical.choose (multi_win M pos), (Classical.choose_spec (multi_win M pos)).1,
    (Classical.choose_spec (multi_win M pos)).2.1⟩

lemma stepAt_size (M : TM d Q Γ) (pos : Fin d → ℤ) :
    (stepAt M pos).C.size ≤ stepConst (Fintype.card Q) (Fintype.card Γ) d := by
  have h0 := (Classical.choose_spec (multi_win M pos)).2.2.1
  have hl := winL_length (Q := Q) (Γ := Γ) pos
  have h1 : (stepAt M pos).C.size ≤ (winL pos : List (Reg d Q Γ)).length * 5 *
      2 ^ (winL pos : List (Reg d Q Γ)).length := h0
  refine le_trans h1 (le_of_eq ?_)
  rw [hl]
  unfold stepConst
  ring

lemma map_getD_idxOf {α : Type} [DecidableEq α] (L : List α) (g : α → Bool) {r : α} (hr : r ∈ L) :
    (L.map g).getD (L.idxOf r) false = g r := by
  have hlt : L.idxOf r < L.length := List.idxOf_lt_length_iff.mpr hr
  simp [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hlt]

lemma enc_win (c : Cfg d Q Γ) (x : ℕ → Bool) (pos : Fin d → ℤ) (hc : ∀ i, c.head i = pos i) :
    (winL pos : List (Reg d Q Γ)).map (encCfg c x) = encA pos (c.q, fun i => c.tape i (c.head i)) := by
  unfold encA
  apply List.map_congr_left
  intro r hr
  rcases mem_winL.mp hr with ⟨q, rfl⟩ | ⟨i, a, rfl⟩
  · simp [encCfg, regVal]
  · simp [encCfg, regVal, hc i]

lemma enc_win_step (M : TM d Q Γ) (c : Cfg d Q Γ) (x : ℕ → Bool) (pos : Fin d → ℤ)
    (hc : ∀ i, c.head i = pos i) :
    (winL pos : List (Reg d Q Γ)).map (encCfg (M.step c) x) =
      encA pos (nxt M (c.q, fun i => c.tape i (c.head i))) := by
  unfold encA
  apply List.map_congr_left
  intro r hr
  rcases mem_winL.mp hr with ⟨q, rfl⟩ | ⟨i, a, rfl⟩
  · simp [encCfg, regVal, nxt, TM.step]; congr
  · simp [encCfg, regVal, nxt, TM.step, hc i]; congr

lemma stepAt_sem_win (M : TM d Q Γ) (c : Cfg d Q Γ) (x : ℕ → Bool) (pos : Fin d → ℤ)
    (hc : ∀ i, c.head i = pos i) (V : Reg d Q Γ → Bool)
    (hV : ∀ r ∈ (winL pos : List (Reg d Q Γ)), V r = encCfg c x r) :
    ∀ r ∈ (winL pos : List (Reg d Q Γ)), (stepAt M pos).sem V r = encCfg (M.step c) x r := by
  intro r hr
  have hmap : (winL pos : List (Reg d Q Γ)).map V = (winL pos : List (Reg d Q Γ)).map (encCfg c x) :=
    List.map_congr_left hV
  have hev : (stepAt M pos).C.eval ((winL pos : List (Reg d Q Γ)).map V) =
      (winL pos : List (Reg d Q Γ)).map (encCfg (M.step c) x) := by
    rw [hmap, enc_win c x pos hc]
    have hl : (encA pos (c.q, fun i => c.tape i (c.head i))).length =
        (winL pos : List (Reg d Q Γ)).length := encA_length _ _
    have := (Classical.choose_spec (multi_win M pos)).2.2.2 _ hl
    have h2 : (stepAt M pos).C.eval (encA pos (c.q, fun i => c.tape i (c.head i))) =
        fWin M pos (encA pos (c.q, fun i => c.tape i (c.head i))) := this
    rw [h2, fWin_enc, enc_win_step M c x pos hc]
  unfold Step.sem
  rw [if_pos (show r ∈ (stepAt M pos).Ωo from hr)]
  have hev' : (stepAt M pos).C.eval ((stepAt M pos).Ωi.map V) =
      (winL pos : List (Reg d Q Γ)).map (encCfg (M.step c) x) := hev
  rw [hev']
  have hro : r ∈ (stepAt M pos).Ωo := hr
  have : (stepAt M pos).Ωo.idxOf r = (winL pos : List (Reg d Q Γ)).idxOf r := rfl
  rw [this]
  exact map_getD_idxOf _ _ hr

lemma stepAt_agree (M : TM d Q Γ) (Cells : Finset (Fin d × ℤ)) (c : Cfg d Q Γ) (x : ℕ → Bool)
    (pos : Fin d → ℤ) (hc : ∀ i, c.head i = pos i) (hCells : ∀ i, (i, pos i) ∈ Cells)
    (V : Reg d Q Γ → Bool) (hV : AgreeOn (CellRegs Cells) V (encCfg c x)) :
    AgreeOn (CellRegs Cells) ((stepAt M pos).sem V) (encCfg (M.step c) x) := by
  have hwin : ∀ r ∈ (winL pos : List (Reg d Q Γ)), CellRegs Cells r := by
    intro r hr
    rcases mem_winL.mp hr with ⟨q, rfl⟩ | ⟨i, a, rfl⟩
    · exact Or.inr ⟨q, rfl⟩
    · exact Or.inl ⟨i, pos i, a, rfl, hCells i⟩
  intro r hr
  by_cases hin : r ∈ (winL pos : List (Reg d Q Γ))
  · exact stepAt_sem_win M c x pos hc V (fun r' h' => hV r' (hwin r' h')) r hin
  · have hnin : r ∉ (stepAt M pos).Ωo := hin
    unfold Step.sem
    rw [if_neg hnin, hV r hr]
    rcases hr with ⟨i, u, a, rfl, _⟩ | ⟨q, rfl⟩
    · have hu : u ≠ pos i := fun h => hin (mem_winL.mpr (Or.inr ⟨i, a, by rw [h]⟩))
      have hu' : u ≠ c.head i := by rwa [hc i]
      simp [encCfg, TM.step, hu']
    · exact absurd (mem_winL.mpr (Or.inl ⟨q, rfl⟩)) hin

end U10R1
