import U10R0_Iface

/-!
# Step simulation of oblivious multitape machines by register programs

Each step of an oblivious multitape machine reads and writes only the state registers and the
symbol registers of the cells currently under the heads, whose positions depend only on the input
length and the step index.  Hence every step is realized by a single local circuit step whose size
depends only on the numbers of states, tape symbols and tapes.
-/

namespace U10R7

open U10T1 U10R

lemma length_flatMap_const {α β : Type*} (l : List α) (f : α → List β) (m : ℕ)
    (h : ∀ a ∈ l, (f a).length = m) : (l.flatMap f).length = l.length * m := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.flatMap_cons, List.length_append, List.length_cons]
    rw [h a (by simp), ih (fun b hb => h b (by simp [hb]))]
    ring

/-- Any list of Boolean functions on `b` bits is computed by a single circuit of size at most
`fs.length * (5 * 2^b)`. -/
theorem multi_fn (b : ℕ) (fs : List (List Bool → Bool)) :
    ∃ C : Circuit b, C.WF ∧ C.size ≤ fs.length * (5 * 2 ^ b) ∧ C.outs.length = fs.length ∧
      ∀ x : List Bool, x.length = b → C.eval x = fs.map (fun f => f x) := by
  induction fs with
  | nil =>
    refine ⟨⟨[], []⟩, ⟨fun _ hi => by simp at hi, fun _ ho => by simp at ho⟩,
      by simp [Circuit.size], rfl, fun _ _ => rfl⟩
  | cons f fs ih =>
    obtain ⟨C1, hC1, hs1, ho1, he1⟩ := any_fn b f
    obtain ⟨o1, ho1'⟩ := List.length_eq_one_iff.mp ho1
    obtain ⟨C2, hC2, hs2, ho2, he2⟩ := ih
    set ins : List ℕ := List.range b with hins
    have hinsl : ins.length = b := List.length_range
    have hins_lt : ∀ j ∈ ins, j < b := fun j hj => by simpa [hins] using hj
    let off := b + C1.gates.length
    let gs := C1.gates ++ inst C2.gates ins off
    let outs := o1 :: C2.outs.map (instMap ins off)
    have hgs_len : gs.length = C1.gates.length + C2.gates.length := by
      simp [gs, inst_length]
    refine ⟨⟨gs, outs⟩, ⟨?_, ?_⟩, ?_, ?_, ?_⟩
    · refine GWF_append hC1.1 ?_
      exact GWF_inst hinsl hC2.1 (fun j hj => by have := hins_lt j hj; omega)
    · intro o ho
      simp only [outs, List.mem_cons, List.mem_map] at ho
      rcases ho with rfl | ⟨t, ht, rfl⟩
      · have := hC1.2 o (by simp [ho1'])
        show o < b + gs.length
        rw [hgs_len]; omega
      · have ht' := hC2.2 t ht
        have := instMap_lt (off := off) (fun j hj => by have := hins_lt j hj; omega) hinsl ht'
        show instMap ins off t < b + gs.length
        rw [hgs_len]
        dsimp only [off] at this ⊢
        omega
    · show gs.length ≤ (fs.length + 1) * (5 * 2 ^ b)
      have h1 : C1.gates.length ≤ 5 * 2 ^ b := by
        change C1.size ≤ 5 * 2 ^ b; omega
      have h2 : C2.gates.length ≤ fs.length * (5 * 2 ^ b) := hs2
      rw [hgs_len]
      have : (fs.length + 1) * (5 * 2 ^ b) = 5 * 2 ^ b + fs.length * (5 * 2 ^ b) := by ring
      omega
    · simp [outs, ho2]
    · intro x hx
      set w1 := wires x C1.gates with hw1
      have hw1l : w1.length = off := by rw [hw1, wires_length, hx]
      have hins_w1 : ∀ j ∈ ins, j < w1.length := fun j hj => by
        have := hins_lt j hj; omega
      have hmap : ins.map (fun j => w1.getD j false) = x := by
        apply List.ext_getElem
        · simp [hinsl, hx]
        · intro i h1 h2
          have hi : i < b := by simpa [hinsl] using h1
          rw [List.getElem_map]
          simp only [hins, List.getElem_range]
          rw [hw1, wires_getD_lt x C1.gates (by omega)]
          simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (show i < x.length by omega)]
      have hcall := (call_spec C2 hC2 w1 ins hinsl hins_w1).2
      rw [hw1l, hmap, he2 x hx] at hcall
      have ho1_val : w1.getD o1 false = f x := by
        have := he1 x hx
        unfold Circuit.eval at this
        rw [ho1'] at this
        simpa [hw1] using this
      have ho1_lt : o1 < w1.length := by
        rw [hw1l]; exact hC1.2 o1 (by simp [ho1'])
      unfold Circuit.eval
      simp only [outs, List.map_cons, List.map_map, gs, wires_append, ← hw1]
      rw [wires_getD_lt w1 _ ho1_lt, ho1_val]
      exact congrArg (f x :: ·) (by simpa [Function.comp_def] using hcall)

section StepSim

variable {d : ℕ} {Q Γ : Type} [DecidableEq Q] [DecidableEq Γ] [Fintype Q] [Fintype Γ]

/-- The window of registers read and written at a machine step with head positions `h`:
all state registers and the symbol registers of the `d` cells under the heads. -/
noncomputable def stepRegs (h : Fin d → ℤ) : List (Reg d Q Γ) :=
  (Finset.univ.toList.map Reg.st) ++
    (Finset.univ.toList.flatMap fun i : Fin d =>
      Finset.univ.toList.map fun a : Γ => Reg.cell i (h i) a)

omit [DecidableEq Q] [DecidableEq Γ] in
lemma stepRegs_length (h : Fin d → ℤ) :
    (stepRegs (Q := Q) (Γ := Γ) h).length = Fintype.card Q + d * Fintype.card Γ := by
  unfold stepRegs
  rw [List.length_append, List.length_map, Finset.length_toList, Finset.card_univ]
  congr 1
  rw [length_flatMap_const _ _ (Fintype.card Γ) (fun i _ => by
    rw [List.length_map, Finset.length_toList, Finset.card_univ])]
  rw [Finset.length_toList, Finset.card_univ, Fintype.card_fin]

omit [DecidableEq Q] [DecidableEq Γ] in
lemma stepRegs_nodup (h : Fin d → ℤ) : (stepRegs (Q := Q) (Γ := Γ) h).Nodup := by
  unfold stepRegs
  rw [List.nodup_append']
  refine ⟨?_, ?_, ?_⟩
  · exact (Finset.nodup_toList _).map (fun _ _ heq => by cases heq; rfl)
  · rw [List.nodup_flatMap]
    refine ⟨fun i _ => (Finset.nodup_toList _).map (fun _ _ heq => by cases heq; rfl), ?_⟩
    exact (Finset.nodup_toList _).imp fun {i j} hij r hr1 hr2 => by
      simp only [List.mem_map] at hr1 hr2
      obtain ⟨a, _, rfl⟩ := hr1
      obtain ⟨b, _, heq⟩ := hr2
      cases heq
      exact hij rfl
  · intro r hr1 hr2
    simp only [List.mem_map, List.mem_flatMap] at hr1 hr2
    obtain ⟨q, _, rfl⟩ := hr1
    obtain ⟨i, _, a, _, heq⟩ := hr2
    cases heq

omit [DecidableEq Q] [DecidableEq Γ] in
lemma mem_stepRegs {h : Fin d → ℤ} {r : Reg d Q Γ} :
    r ∈ stepRegs h ↔ (∃ q, r = Reg.st q) ∨ (∃ i a, r = Reg.cell i (h i) a) := by
  simp only [stepRegs, List.mem_append, List.mem_map, List.mem_flatMap,
    Finset.mem_toList, Finset.mem_univ, true_and]
  constructor
  · rintro (⟨q, rfl⟩ | ⟨i, a, rfl⟩)
    · exact Or.inl ⟨q, rfl⟩
    · exact Or.inr ⟨i, a, rfl⟩
  · rintro (⟨q, rfl⟩ | ⟨i, a, rfl⟩)
    · exact Or.inl ⟨q, rfl⟩
    · exact Or.inr ⟨i, a, rfl⟩

lemma getD_map_idxOf {α : Type*} [DecidableEq α] {l : List α} (f : α → Bool) {r : α} (hr : r ∈ l) :
    (l.map f).getD (l.idxOf r) false = f r := by
  have hlt : l.idxOf r < l.length := List.idxOf_lt_length_iff.mpr hr
  simp [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hlt]

lemma find_eq_some_of_mem {α : Type*} [DecidableEq α] (l : List α) (a : α) (ha : a ∈ l) :
    l.find? (fun x => decide (a = x)) = some a := by
  induction l with
  | nil => simp at ha
  | cons b l ih =>
    simp only [List.find?_cons]
    by_cases h : a = b
    · subst h; simp
    · simp only [decide_eq_false h]
      exact ih (by simpa [h] using ha)

/-- Decode the machine state from the one-hot window bits. -/
noncomputable def decodeQ (T : Template d Q Γ) (h : Fin d → ℤ) (xs : List Bool) : Q :=
  match Finset.univ.toList.find?
      (fun q => xs.getD ((stepRegs (Q := Q) (Γ := Γ) h).idxOf (Reg.st q)) false) with
  | some q => q
  | none => T.M.q0

/-- Decode the symbol under head `i` from the one-hot window bits. -/
noncomputable def decodeSym (T : Template d Q Γ) (h : Fin d → ℤ) (xs : List Bool) (i : Fin d) : Γ :=
  match Finset.univ.toList.find?
      (fun a => xs.getD ((stepRegs (Q := Q) (Γ := Γ) h).idxOf (Reg.cell i (h i) a)) false) with
  | some a => a
  | none => T.blank

lemma decodeQ_encCfg (T : Template d Q Γ) (h : Fin d → ℤ) (c : Cfg d Q Γ) (x : ℕ → Bool) :
    decodeQ T h ((stepRegs h).map (encCfg c x)) = c.q := by
  unfold decodeQ
  have heq : (fun q => ((stepRegs (Q := Q) (Γ := Γ) h).map (encCfg c x)).getD
        ((stepRegs (Q := Q) (Γ := Γ) h).idxOf (Reg.st q)) false) =
      (fun q => decide (c.q = q)) := by
    funext q
    rw [getD_map_idxOf (encCfg c x) (mem_stepRegs.mpr (Or.inl ⟨q, rfl⟩))]
    rfl
  rw [heq, find_eq_some_of_mem _ c.q (Finset.mem_toList.mpr (Finset.mem_univ _))]

lemma decodeSym_encCfg (T : Template d Q Γ) (h : Fin d → ℤ) (c : Cfg d Q Γ) (x : ℕ → Bool)
    (i : Fin d) :
    decodeSym T h ((stepRegs h).map (encCfg c x)) i = c.tape i (h i) := by
  unfold decodeSym
  have heq : (fun a => ((stepRegs (Q := Q) (Γ := Γ) h).map (encCfg c x)).getD
        ((stepRegs (Q := Q) (Γ := Γ) h).idxOf (Reg.cell i (h i) a)) false) =
      (fun a => decide (c.tape i (h i) = a)) := by
    funext a
    rw [getD_map_idxOf (encCfg c x) (mem_stepRegs.mpr (Or.inr ⟨i, a, rfl⟩))]
    rfl
  rw [heq, find_eq_some_of_mem _ (c.tape i (h i)) (Finset.mem_toList.mpr (Finset.mem_univ _))]

/-- The next-step value of register `r` computed from the one-hot window bits. -/
noncomputable def nextVal (T : Template d Q Γ) (h : Fin d → ℤ) (r : Reg d Q Γ) (xs : List Bool) :
    Bool :=
  let o := T.M.δ (decodeQ T h xs) (decodeSym T h xs)
  match r with
  | .st q => decide (o.1 = q)
  | .cell i _ a => decide (o.2.1 i = a)
  | _ => false

lemma nextVal_encCfg (T : Template d Q Γ) (h : Fin d → ℤ) (c : Cfg d Q Γ) (x : ℕ → Bool)
    (hh : c.head = h) {r : Reg d Q Γ} (hr : r ∈ stepRegs h) :
    nextVal T h r ((stepRegs h).map (encCfg c x)) = encCfg (T.M.step c) x r := by
  have hq := decodeQ_encCfg T h c x
  have hs : decodeSym T h ((stepRegs h).map (encCfg c x)) = fun i => c.tape i (c.head i) := by
    funext i; rw [decodeSym_encCfg, hh]
  rcases mem_stepRegs.mp hr with ⟨q, rfl⟩ | ⟨i, a, rfl⟩
  · by_cases h1 : (T.M.δ c.q fun i => c.tape i (c.head i)).1 = q <;>
      simp [nextVal, hq, hs, TM.step, encCfg, h1]
  · by_cases h1 : (T.M.δ c.q fun i => c.tape i (c.head i)).2.1 i = a <;>
      simp [nextVal, hq, hs, TM.step, encCfg, hh, h1]

/-- Existence of a single local register-program step simulating one machine step at head positions `h`. -/
lemma exists_oneStep (T : Template d Q Γ) (h : Fin d → ℤ) :
    ∃ s : Step (Reg d Q Γ),
      s.Ωi = stepRegs h ∧ s.Ωo = stepRegs h ∧
      s.C.size ≤ stepConst (Fintype.card Q) (Fintype.card Γ) d ∧
      ∀ (Cells : Finset (Fin d × ℤ)) (c : Cfg d Q Γ) (x : ℕ → Bool) (V : Reg d Q Γ → Bool),
        c.head = h → (∀ i, (i, h i) ∈ Cells) →
        AgreeOn (CellRegs Cells) V (encCfg c x) →
        AgreeOn (CellRegs Cells) (s.sem V) (encCfg (T.M.step c) x) := by
  set Ω := stepRegs (Q := Q) (Γ := Γ) h with hΩ
  obtain ⟨C, hWF, hSz, hOut, hEval⟩ := multi_fn Ω.length (Ω.map (nextVal T h))
  have hSz' : C.size ≤ stepConst (Fintype.card Q) (Fintype.card Γ) d := by
    refine le_trans hSz (le_of_eq ?_)
    rw [List.length_map, hΩ, stepRegs_length]
    unfold stepConst
    ring
  refine ⟨⟨Ω, Ω, C, hWF, by simpa using hOut⟩, rfl, rfl, hSz', ?_⟩
  intro Cells c x V hh hCells hAgree r hr
  have hΩsub : ∀ r' ∈ Ω, CellRegs Cells r' := by
    intro r' hr'
    rcases mem_stepRegs.mp hr' with ⟨q, rfl⟩ | ⟨i, a, rfl⟩
    · exact Or.inr ⟨q, rfl⟩
    · exact Or.inl ⟨i, h i, a, rfl, hCells i⟩
  by_cases hin : r ∈ Ω
  · have hmap : Ω.map V = Ω.map (encCfg c x) :=
      List.map_congr_left (fun r' hr' => hAgree r' (hΩsub r' hr'))
    have hev : C.eval (Ω.map V) = Ω.map (encCfg (T.M.step c) x) := by
      rw [hmap, hEval _ (by simp), List.map_map]
      apply List.map_congr_left
      intro r' hr'
      exact nextVal_encCfg T h c x hh hr'
    unfold Step.sem
    simp only [hin, ite_true, hev]
    exact getD_map_idxOf (encCfg (T.M.step c) x) hin
  · unfold Step.sem
    simp only [hin, ite_false]
    rw [hAgree r hr]
    rcases hr with ⟨i, u, a, rfl, _⟩ | ⟨q, rfl⟩
    · have hne : u ≠ c.head i := by
        intro heq
        apply hin
        rw [hΩ]
        exact mem_stepRegs.mpr (Or.inr ⟨i, a, by rw [heq, hh]⟩)
      simp [encCfg, TM.step, hne]
    · exact absurd (mem_stepRegs.mpr (Or.inl ⟨q, rfl⟩)) hin

end StepSim

/-- Step simulation: an oblivious multitape machine running for `τ` steps is simulated by a
register program of `τ` local steps whose total circuit size is at most
`stepConst (Fintype.card Q) (Fintype.card Γ) d * τ`. -/
theorem stepsim : I_StepSim := by
  intro d Q Γ _ _ _ _ T n τ Cells hObl hCells
  induction τ with
  | zero =>
    refine ⟨[], by simp [progSize], fun _ hs => by simp at hs, ?_⟩
    intro x V hV
    simpa [progSem, runCfg] using hV
  | succ τ ih =>
    have hObl' : Oblivious T n τ := fun x y t ht => hObl x y t (by omega)
    have hCells' : ∀ x t, t ≤ τ → ∀ i, (i, (runCfg T n x t).head i) ∈ Cells :=
      fun x t ht => hCells x t (by omega)
    obtain ⟨P, hPsize, hPregs, hPsem⟩ := ih hObl' hCells'
    let h := (runCfg T n (fun _ => false) τ).head
    obtain ⟨s, hΩi, hΩo, hsSize, hsSem⟩ := exists_oneStep T h
    refine ⟨P ++ [s], ?_, ?_, ?_⟩
    · have h1 : progSize (P ++ [s]) = progSize P + s.C.size := by simp [progSize]
      rw [h1, Nat.mul_succ]
      omega
    · intro s' hs' r hr
      simp only [List.mem_append, List.mem_singleton] at hs'
      rcases hs' with hs' | rfl
      · exact hPregs s' hs' r hr
      · rw [hΩi, hΩo, List.mem_append] at hr
        have hr' : r ∈ stepRegs h := hr.elim id id
        rcases mem_stepRegs.mp hr' with ⟨q, rfl⟩ | ⟨i, a, rfl⟩
        · exact Or.inr ⟨q, rfl⟩
        · exact Or.inl ⟨i, h i, a, rfl, hCells (fun _ => false) τ (by omega) i⟩
    · intro x V hV
      have hmid := hPsem x V hV
      have hh : (runCfg T n x τ).head = h := hObl x (fun _ => false) τ (by omega)
      have hstep : runCfg T n x (τ + 1) = T.M.step (runCfg T n x τ) := by
        simp [runCfg, Function.iterate_succ_apply']
      have hps : progSem (P ++ [s]) V = s.sem (progSem P V) := by
        simp [progSem, List.foldl_append]
      rw [hps, hstep]
      exact hsSem Cells (runCfg T n x τ) x (progSem P V) hh
        (fun i => hCells (fun _ => false) τ (by omega) i) hmid

end U10R7
