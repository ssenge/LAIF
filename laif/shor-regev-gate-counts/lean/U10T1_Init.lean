import U10T1_RP

/-!
# Initialization step: input bits to the registers of the initial configuration
-/

namespace U10T1

lemma Gate.eval_append_left (g : Gate) (xs t : List Bool) (h : ∀ s ∈ g.srcs, s < xs.length) :
    g.eval (xs ++ t) = g.eval xs := by
  cases g with
  | const b => rfl
  | un f a =>
    have := h a (by simp [Gate.srcs])
    simp [Gate.eval, List.getD_eq_getElem?_getD, List.getElem?_append_left this]
  | bin f a b =>
    have h1 := h a (by simp [Gate.srcs])
    have h2 := h b (by simp [Gate.srcs])
    simp [Gate.eval, List.getD_eq_getElem?_getD, List.getElem?_append_left h1,
      List.getElem?_append_left h2]

/-- Gates reading only the inputs are evaluated on the inputs. -/
lemma wires_flat (xs : List Bool) (gs : List Gate) (h : ∀ g ∈ gs, ∀ s ∈ g.srcs, s < xs.length) :
    wires xs gs = xs ++ gs.map (fun g => g.eval xs) := by
  induction gs using List.reverseRecOn with
  | nil => simp [wires_nil]
  | append_singleton gs g ih =>
    have h1 : ∀ g' ∈ gs, ∀ s ∈ g'.srcs, s < xs.length := fun g' hg' => h g' (by simp [hg'])
    have hg : ∀ s ∈ g.srcs, s < xs.length := h g (by simp)
    rw [wires_concat, ih h1, Gate.eval_append_left g xs _ hg]
    simp

lemma wires_flat_getD (xs : List Bool) (gs : List Gate)
    (h : ∀ g ∈ gs, ∀ s ∈ g.srcs, s < xs.length) {t : ℕ} (ht : t < gs.length) :
    (wires xs gs).getD (xs.length + t) false = (gs[t]).eval xs := by
  rw [wires_flat xs gs h]
  simp [List.getD_eq_getElem?_getD, List.getElem?_append_right, ht]

variable {d : ℕ} {Q Γ : Type} [DecidableEq Q] [DecidableEq Γ] [Fintype Q] [Fintype Γ]

/-- The registers of the cells of `Cells` (symbol bits and head marks) and the state registers. -/
noncomputable def liveRegs (Cells : Finset (Fin d × ℤ)) : List (Reg d Q Γ) :=
  (Cells.toList.flatMap fun c =>
      Reg.mark c.1 c.2 :: (Finset.univ.toList.map fun a => Reg.cell c.1 c.2 a)) ++
  (Finset.univ.toList.map fun q => Reg.st q)

lemma mem_liveRegs {Cells : Finset (Fin d × ℤ)} {r : Reg d Q Γ} :
    r ∈ liveRegs Cells ↔
      (∃ i u, (i, u) ∈ Cells ∧ (r = Reg.mark i u ∨ ∃ a, r = Reg.cell i u a)) ∨ ∃ q, r = Reg.st q := by
  simp only [liveRegs, List.mem_append, List.mem_flatMap, List.mem_cons, List.mem_map,
    Finset.mem_toList, Finset.mem_univ, true_and]
  constructor
  · rintro (⟨⟨i, u⟩, hu, h⟩ | ⟨q, rfl⟩)
    · left; refine ⟨i, u, hu, ?_⟩
      rcases h with h | ⟨a, h⟩
      · exact Or.inl h
      · exact Or.inr ⟨a, h.symm⟩
    · right; exact ⟨q, rfl⟩
  · rintro (⟨i, u, hu, h⟩ | ⟨q, rfl⟩)
    · left; refine ⟨⟨i, u⟩, hu, ?_⟩
      rcases h with h | ⟨a, h⟩
      · exact Or.inl h
      · exact Or.inr ⟨a, h.symm⟩
    · right; exact ⟨q, rfl⟩

/-- The gate computing the initial value of a register from the input wires. -/
noncomputable def gateFor (T : Template d Q Γ) (n : ℕ) : Reg d Q Γ → Gate
  | .cell i u a =>
    if h : ∃ k, k < 2 * n ∧ T.inLoc n k = (i, u) then
      (if a = T.enc true then Gate.un id (Classical.choose h)
       else if a = T.enc false then Gate.un (fun b => !b) (Classical.choose h)
       else Gate.const false)
    else Gate.const (decide (T.blank = a))
  | .mark i u => Gate.const (decide (T.h0 n i = u))
  | .st q => Gate.const (decide (T.M.q0 = q))
  | .inp _ => Gate.const false
  | .out _ => Gate.const false

lemma gateFor_srcs (T : Template d Q Γ) (n : ℕ) (r : Reg d Q Γ) :
    ∀ s ∈ (gateFor T n r).srcs, s < 2 * n := by
  intro s hs
  cases r with
  | cell i u a =>
    simp only [gateFor] at hs
    split_ifs at hs with h h1 h2
    · simp [Gate.srcs] at hs; subst hs; exact (Classical.choose_spec h).1
    · simp [Gate.srcs] at hs; subst hs; exact (Classical.choose_spec h).1
    · simp [Gate.srcs] at hs
    · simp [Gate.srcs] at hs
  | mark i u => simp [gateFor, Gate.srcs] at hs
  | st q => simp [gateFor, Gate.srcs] at hs
  | inp k => simp [gateFor, Gate.srcs] at hs
  | out k => simp [gateFor, Gate.srcs] at hs

/-- The value of the gate of a register on the input bits is the register of the initial
configuration. -/
lemma gateFor_eval (T : Template d Q Γ) (n : ℕ) (x : ℕ → Bool) {r : Reg d Q Γ}
    (hr : ∀ k, r ≠ Reg.inp k ∧ r ≠ Reg.out k) :
    (gateFor T n r).eval ((List.range (2 * n)).map x) = encCfg (T.init n x) x r := by
  have hxs : ∀ k, k < 2 * n → ((List.range (2 * n)).map x).getD k false = x k := by
    intro k hk
    simp [List.getD_eq_getElem?_getD, hk]
  cases r with
  | cell i u a =>
    by_cases h : ∃ k, k < 2 * n ∧ T.inLoc n k = (i, u)
    · have hk := (Classical.choose_spec h).1
      have hT : (T.init n x).tape i u = T.enc (x (Classical.choose h)) := by
        simp [Template.init, h]
      have hne : T.enc true ≠ T.enc false := T.enc_inj.ne (by decide)
      simp only [encCfg, hT, gateFor, dif_pos h]
      generalize Classical.choose h = k at hk ⊢
      have hxk := hxs k hk
      split_ifs with h1 h2
      · subst h1
        simp only [Gate.eval, id, hxk]
        cases x k <;> simp [hne, hne.symm]
      · subst h2
        simp only [Gate.eval, hxk]
        cases x k <;> simp [hne, hne.symm]
      · simp only [Gate.eval]
        cases x k <;> simp [Ne.symm h1, Ne.symm h2]
    · have hT : (T.init n x).tape i u = T.blank := by simp [Template.init, h]
      simp [encCfg, hT, gateFor, dif_neg h, Gate.eval]
  | mark i u => simp [encCfg, gateFor, Gate.eval, Template.init]; congr
  | st q => simp [encCfg, gateFor, Gate.eval, Template.init]; congr
  | inp k => exact absurd rfl (hr k).1
  | out k => exact absurd rfl (hr k).2


/-- The initialization step: from the input registers to the registers of the live cells. -/
noncomputable def initStep (T : Template d Q Γ) (n : ℕ) (Cells : Finset (Fin d × ℤ)) :
    Step (Reg d Q Γ) where
  Ωi := (List.range (2 * n)).map Reg.inp
  Ωo := liveRegs Cells
  C := ⟨(liveRegs (Q := Q) (Γ := Γ) Cells).map (gateFor T n),
        (List.range (liveRegs (Q := Q) (Γ := Γ) Cells).length).map (· + 2 * n)⟩
  hwf := by
    refine ⟨?_, ?_⟩
    · intro i hi s hs
      have hi' : i < (liveRegs (Q := Q) (Γ := Γ) Cells).length := by simpa using hi
      have hs' : s ∈ (gateFor T n ((liveRegs (Q := Q) (Γ := Γ) Cells)[i]'hi')).srcs := by
        simpa using hs
      have := gateFor_srcs T n _ s hs'
      simp only [List.length_map, List.length_range]
      omega
    · intro o ho
      simp only [List.mem_map, List.mem_range] at ho
      obtain ⟨t, ht, rfl⟩ := ho
      simp only [List.length_map, List.length_range]
      omega
  hout := by simp

lemma initStep_sem (T : Template d Q Γ) (n : ℕ) (Cells : Finset (Fin d × ℤ)) (x : ℕ → Bool)
    (V : Reg d Q Γ → Bool) (hV : ∀ k, k < 2 * n → V (Reg.inp k) = x k) {r : Reg d Q Γ}
    (hr : r ∈ liveRegs Cells) :
    (initStep T n Cells).sem V r = encCfg (T.init n x) x r := by
  have hnot : ∀ k, r ≠ Reg.inp k ∧ r ≠ Reg.out k := by
    intro k
    rcases mem_liveRegs.mp hr with ⟨i, u, _, h | ⟨a, h⟩⟩ | ⟨q, h⟩ <;> subst h <;> simp
  have hmap : ((initStep T n Cells).Ωi).map V = (List.range (2 * n)).map x := by
    simp only [initStep, List.map_map]
    apply List.map_congr_left
    intro k hk
    exact hV k (List.mem_range.mp hk)
  have hlt : (liveRegs (Q := Q) (Γ := Γ) Cells).idxOf r < (liveRegs (Q := Q) (Γ := Γ) Cells).length :=
    List.idxOf_lt_length_iff.mpr hr
  unfold Step.sem
  rw [if_pos (by exact hr), hmap]
  set xs := (List.range (2 * n)).map x with hxs
  have hxl : xs.length = 2 * n := by simp [hxs]
  have hgs : ∀ g ∈ (liveRegs (Q := Q) (Γ := Γ) Cells).map (gateFor T n), ∀ s ∈ g.srcs, s < xs.length := by
    intro g hg s hs
    obtain ⟨r', _, rfl⟩ := List.mem_map.mp hg
    rw [hxl]; exact gateFor_srcs T n r' s hs
  have hidx : (liveRegs (Q := Q) (Γ := Γ) Cells).idxOf r = (liveRegs (Q := Q) (Γ := Γ) Cells).idxOf r := rfl
  simp only [initStep, Circuit.eval, List.getD_eq_getElem?_getD, List.getElem?_map,
    List.getElem?_range hlt, Option.map_some, Option.getD_some]
  have := wires_flat_getD xs ((liveRegs (Q := Q) (Γ := Γ) Cells).map (gateFor T n)) hgs
    (t := (liveRegs (Q := Q) (Γ := Γ) Cells).idxOf r) (by simpa using hlt)
  rw [hxl] at this
  rw [show (liveRegs (Q := Q) (Γ := Γ) Cells).idxOf r + 2 * n = 2 * n + (liveRegs (Q := Q) (Γ := Γ) Cells).idxOf r by omega]
  simp only [List.getD_eq_getElem?_getD] at this
  rw [this]
  simp only [List.getElem_map, List.getElem_idxOf]
  exact gateFor_eval T n x hnot

end U10T1
