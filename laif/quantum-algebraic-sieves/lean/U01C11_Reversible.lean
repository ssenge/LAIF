import U01C11_Circuit

/-!
# Compute, copy, uncompute

For a Boolean circuit `C` with `u` inputs, `s` gates and `w` outputs, the reversible circuit
`R_C` maps `|x>|y>|0^s>` to `|x>|y xor C(x)>|0^s>` with at most `4 s + w` gates. Wires: inputs
`0, ..., u-1`, targets `u, ..., u+w-1`, ancillas `u+w, ..., u+w+s-1`.
-/

namespace U01C11

/-- Physical wire of the circuit wire `j`: inputs stay, gate wires move to the ancilla block. -/
def wm (u zb j : ℕ) : ℕ := if j < u then j else zb + (j - u)

/-- Reversible gates computing one Boolean gate into ancilla `zb + k`. -/
def compGate (u zb k : ℕ) : BGate → List RGate
  | .and p q => [.ccnot (wm u zb p) (wm u zb q) (zb + k)]
  | .xor p q => [.cnot (wm u zb p) (zb + k), .cnot (wm u zb q) (zb + k)]
  | .not p => [.x (zb + k), .cnot (wm u zb p) (zb + k)]

/-- Forward part: compute all gate values into the ancillas. -/
def compGates (u zb : ℕ) : ℕ → List BGate → List RGate
  | _, [] => []
  | k, g :: gs => compGate u zb k g ++ compGates u zb (k + 1) gs

/-- Copy the output wires onto the target block, starting at target `j`. -/
def copyGates (u zb : ℕ) : ℕ → List ℕ → List RGate
  | _, [] => []
  | j, o :: os => .cnot (wm u zb o) (u + j) :: copyGates u zb (j + 1) os

/-- The reversible circuit `R_C`. -/
def BCircuit.rev (C : BCircuit) : List RGate :=
  compGates C.u (C.u + C.width) 0 C.gates ++ copyGates C.u (C.u + C.width) 0 C.outs ++
    (compGates C.u (C.u + C.width) 0 C.gates).reverse

theorem compGate_length (u zb k : ℕ) (g : BGate) : (compGate u zb k g).length ≤ 2 := by
  cases g <;> simp [compGate]

theorem compGates_length (u zb : ℕ) (gs : List BGate) (k : ℕ) :
    (compGates u zb k gs).length ≤ 2 * gs.length := by
  induction gs generalizing k with
  | nil => simp [compGates]
  | cons g gs ih =>
    simp only [compGates, List.length_append, List.length_cons]
    have := compGate_length u zb k g
    have := ih (k + 1)
    omega

theorem copyGates_length (u zb : ℕ) (os : List ℕ) (j : ℕ) : (copyGates u zb j os).length = os.length := by
  induction os generalizing j with
  | nil => rfl
  | cons o os ih => simp [copyGates, ih]

/-- Gate count of `R_C`: at most `4 s + w`. -/
theorem BCircuit.rev_length (C : BCircuit) : C.rev.length ≤ 4 * C.size + C.width := by
  unfold BCircuit.rev
  simp only [List.length_append, List.length_reverse, copyGates_length]
  have := compGates_length C.u (C.u + C.width) C.gates 0
  unfold BCircuit.size BCircuit.width at *
  omega

/-! ### Correctness of the forward part -/

section forward

variable (u zb : ℕ) (hzb : u ≤ zb) (s0 : ℕ → Bool)

/-- Invariant: the first `k` ancillas hold the values of the first `k` gates. -/
def Inv (k : ℕ) (w : ℕ → Bool) (s : ℕ → Bool) : Prop :=
  (∀ j, s j = if zb ≤ j ∧ j < zb + k then w (u + (j - zb)) else s0 j) ∧ (∀ j, j < u → w j = s0 j)

include hzb in
theorem wm_val {k : ℕ} {w s : ℕ → Bool} (h : Inv u zb s0 k w s) {p : ℕ} (hp : p < u + k) :
    s (wm u zb p) = w p := by
  rcases h with ⟨h1, h2⟩
  unfold wm
  by_cases hpu : p < u
  · simp only [hpu, if_true]
    rw [h1 p]
    have : ¬ (zb ≤ p ∧ p < zb + k) := by omega
    simp [this, h2 p hpu]
  · simp only [hpu, if_false]
    rw [h1]
    have : zb ≤ zb + (p - u) ∧ zb + (p - u) < zb + k := by omega
    simp only [this, and_self, if_true]
    congr 1; omega

include hzb in
theorem compGate_step {k : ℕ} {w s : ℕ → Bool} (h : Inv u zb s0 k w s) (hz : s0 (zb + k) = false)
    (g : BGate) (hg : g.Below (u + k)) :
    Inv u zb s0 (k + 1) (Function.update w (u + k) (g.val w)) (applyList (compGate u zb k g) s) := by
  have hk : s (zb + k) = false := by
    rw [h.1 (zb + k)]; simp [hz]
  have key : applyList (compGate u zb k g) s = Function.update s (zb + k) (g.val w) := by
    cases g with
    | and p q =>
      obtain ⟨hp, hq⟩ := hg
      simp [compGate, applyList, RGate.apply, hk, wm_val u zb hzb s0 h hp, wm_val u zb hzb s0 h hq,
        BGate.val]
    | xor p q =>
      obtain ⟨hp, hq⟩ := hg
      have hne1 : wm u zb p ≠ zb + k := by unfold wm; split_ifs <;> omega
      have hne2 : wm u zb q ≠ zb + k := by unfold wm; split_ifs <;> omega
      simp [compGate, applyList, RGate.apply, hk, hne2, wm_val u zb hzb s0 h hp,
        wm_val u zb hzb s0 h hq, BGate.val, Function.update_idem, Function.update_self]
    | not p =>
      have hp : p < u + k := hg
      have hne1 : wm u zb p ≠ zb + k := by unfold wm; split_ifs <;> omega
      simp [compGate, applyList, RGate.apply, hk, hne1, wm_val u zb hzb s0 h hp, BGate.val]
  rw [key]
  refine ⟨fun j => ?_, fun j hj => ?_⟩
  · by_cases hj : j = zb + k
    · subst hj
      simp
    · have hj' : ¬ (zb ≤ j ∧ j < zb + (k + 1)) ∨ (zb ≤ j ∧ j < zb + k) := by omega
      rw [Function.update_of_ne hj]
      rw [h.1 j]
      rcases hj' with hj' | hj'
      · have : ¬ (zb ≤ j ∧ j < zb + k) := fun hh => hj' ⟨hh.1, by omega⟩
        rw [if_neg this, if_neg hj']
      · have h2 : zb ≤ j ∧ j < zb + (k + 1) := ⟨hj'.1, by omega⟩
        have : u + (j - zb) ≠ u + k := by omega
        rw [if_pos hj', if_pos h2, Function.update_of_ne this]
  · have : j ≠ u + k := by omega
    rw [Function.update_of_ne this]
    exact h.2 j hj

include hzb in
theorem forward {gs : List BGate} {k : ℕ} {w s : ℕ → Bool} (hwf : WF gs (u + k))
    (hz : ∀ i, i < gs.length → s0 (zb + k + i) = false) (h : Inv u zb s0 k w s) :
    Inv u zb s0 (k + gs.length) (run gs (u + k) w) (applyList (compGates u zb k gs) s) := by
  induction gs generalizing k w s with
  | nil => simpa [run, compGates, applyList] using h
  | cons g gs ih =>
    obtain ⟨hg, hwf'⟩ := hwf
    have h1 := compGate_step u zb hzb s0 h (by simpa using hz 0 (by simp)) g hg
    have h2 := ih (k := k + 1) (w := Function.update w (u + k) (g.val w)) hwf'
      (fun i hi => by
        have := hz (i + 1) (by simp; omega)
        rwa [show zb + k + (i + 1) = zb + (k + 1) + i by omega] at this) h1
    simp only [compGates, applyList_append, run, List.length_cons]
    rw [show k + (gs.length + 1) = k + 1 + gs.length by omega]
    exact h2

end forward

/-- Every gate of `compGate` is well formed and touches only input or ancilla wires. -/
theorem compGate_ok (u zb k : ℕ) (hzb : u ≤ zb) (g : BGate) (hg : g.Below (u + k)) :
    ∀ r ∈ compGate u zb k g, r.Ok ∧ ∀ j, r.touches j → j < u ∨ zb ≤ j := by
  have hw : ∀ p, p < u + k → wm u zb p ≠ zb + k ∧ (wm u zb p < u ∨ zb ≤ wm u zb p) := by
    intro p hp; unfold wm; split_ifs <;> omega
  cases g with
  | and p q =>
    obtain ⟨hp, hq⟩ := hg
    intro r hr
    simp only [compGate, List.mem_singleton] at hr; subst hr
    refine ⟨⟨(hw p hp).1, (hw q hq).1⟩, fun j hj => ?_⟩
    simp only [RGate.touches] at hj
    rcases hj with rfl | rfl | rfl
    · exact (hw p hp).2
    · exact (hw q hq).2
    · right; omega
  | xor p q =>
    obtain ⟨hp, hq⟩ := hg
    intro r hr
    simp only [compGate, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
    · refine ⟨(hw p hp).1, fun j hj => ?_⟩
      simp only [RGate.touches] at hj
      rcases hj with rfl | rfl
      · exact (hw p hp).2
      · right; omega
    · refine ⟨(hw q hq).1, fun j hj => ?_⟩
      simp only [RGate.touches] at hj
      rcases hj with rfl | rfl
      · exact (hw q hq).2
      · right; omega
  | not p =>
    have hp : p < u + k := hg
    intro r hr
    simp only [compGate, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
    · refine ⟨trivial, fun j hj => ?_⟩
      simp only [RGate.touches] at hj
      right; omega
    · refine ⟨(hw p hp).1, fun j hj => ?_⟩
      simp only [RGate.touches] at hj
      rcases hj with rfl | rfl
      · exact (hw p hp).2
      · right; omega

theorem compGates_ok (u zb : ℕ) (hzb : u ≤ zb) (gs : List BGate) (k : ℕ) (hwf : WF gs (u + k)) :
    ∀ r ∈ compGates u zb k gs, r.Ok ∧ ∀ j, r.touches j → j < u ∨ zb ≤ j := by
  induction gs generalizing k with
  | nil => simp [compGates]
  | cons g gs ih =>
    obtain ⟨hg, hwf'⟩ := hwf
    intro r hr
    simp only [compGates, List.mem_append] at hr
    rcases hr with hr | hr
    · exact compGate_ok u zb k hzb g hg r hr
    · exact ih (k + 1) hwf' r hr

theorem copyGates_ok (u zb : ℕ) (os : List ℕ) (j : ℕ) (hzb : u ≤ zb) (hj : u + j + os.length ≤ zb)
    (ho : ∀ o ∈ os, wm u zb o < u ∨ zb ≤ wm u zb o) :
    ∀ r ∈ copyGates u zb j os, r.Ok := by
  induction os generalizing j with
  | nil => simp [copyGates]
  | cons o os ih =>
    intro r hr
    simp only [copyGates, List.mem_cons] at hr
    rcases hr with rfl | hr
    · have := ho o (List.mem_cons_self ..)
      simp only [RGate.Ok]
      simp at hj; omega
    · exact ih (j + 1) (by simp at hj; omega) (fun o' h' => ho o' (List.mem_cons_of_mem _ h')) r hr

theorem copyGates_apply (u zb : ℕ) (os : List ℕ) (j : ℕ) (hj : u + j + os.length ≤ zb)
    (ho : ∀ o ∈ os, wm u zb o < u ∨ zb ≤ wm u zb o) (s : ℕ → Bool) :
    applyList (copyGates u zb j os) s =
      xorT (fun i => u + j ≤ i ∧ i < u + j + os.length)
        (fun i => s (wm u zb (os.getD (i - (u + j)) 0))) s := by
  induction os generalizing j s with
  | nil => funext i; simp [copyGates, applyList, xorT]
  | cons o os ih =>
    have hj' : u + (j + 1) + os.length ≤ zb := by simp at hj; omega
    have ho' : ∀ o' ∈ os, wm u zb o' < u ∨ zb ≤ wm u zb o' :=
      fun o' h' => ho o' (List.mem_cons_of_mem _ h')
    have hoo := ho o (List.mem_cons_self ..)
    simp only [copyGates, applyList]
    rw [ih (j + 1) hj' ho']
    funext i
    simp only [RGate.apply, xorT]
    have hne : ∀ o' ∈ os, wm u zb o' ≠ u + j := by
      intro o' ho'' h
      have := ho o' (List.mem_cons_of_mem _ ho'')
      simp at hj; omega
    by_cases hi0 : i = u + j
    · subst hi0
      have h1 : ¬ (u + j + 1 ≤ u + j ∧ u + j < u + (j + 1) + os.length) := by omega
      have h2 : u + j ≤ u + j ∧ u + j < u + j + (o :: os).length := by simp
      simp [h1, h2, Function.update]
    · by_cases hi : u + (j + 1) ≤ i ∧ i < u + (j + 1) + os.length
      · have h2 : u + j ≤ i ∧ i < u + j + (o :: os).length := by simp; omega
        have hidx : (o :: os).getD (i - (u + j)) 0 = os.getD (i - (u + (j + 1))) 0 := by
          obtain ⟨m, hm⟩ : ∃ m, i - (u + j) = m + 1 := ⟨i - (u + j) - 1, by omega⟩
          rw [hm, show i - (u + (j + 1)) = m by omega]; simp
        simp only [if_pos hi, if_pos h2, Function.update_of_ne hi0, hidx]
        have : wm u zb (os.getD (i - (u + (j + 1))) 0) ≠ u + j := by
          by_cases hm : i - (u + (j + 1)) < os.length
          · exact hne _ (by rw [List.getD_eq_getElem _ _ hm]; exact List.getElem_mem hm)
          · omega
        rw [Function.update_of_ne this]
      · have h2 : ¬ (u + j ≤ i ∧ i < u + j + (o :: os).length) := by simp; omega
        simp only [if_neg hi, if_neg h2, Function.update_of_ne hi0]

/-- Correctness of the compute, copy, uncompute circuit. The wires are `0..u-1` (inputs),
`u..u+w-1` (targets), `u+w..u+w+s-1` (ancillas, initially `false`). -/
theorem BCircuit.rev_correct (C : BCircuit) (s0 : ℕ → Bool)
    (hanc : ∀ i, i < C.size → s0 (C.u + C.width + i) = false) :
    applyList C.rev s0 =
      xorT (fun j => C.u ≤ j ∧ j < C.u + C.width) (fun j => (C.eval s0).getD (j - C.u) false) s0 := by
  set u := C.u
  set zb := u + C.width with hzb
  have hzu : u ≤ zb := by omega
  set w0 : ℕ → Bool := fun j => if j < u then s0 j else false with hw0
  have hinv0 : Inv u zb s0 0 w0 s0 :=
    ⟨fun j => by simp, fun j hj => by simp [hw0, hj]⟩
  have hF := forward u zb hzu s0 (k := 0) (gs := C.gates) (by simpa using C.wf)
    (fun i hi => by simpa using hanc i hi) hinv0
  simp only [zero_add, Nat.add_zero] at hF
  set sF := applyList (compGates u zb 0 C.gates) s0 with hsF
  set wF := run C.gates u w0 with hwF
  have hout : ∀ o ∈ C.outs, wm u zb o < u ∨ zb ≤ wm u zb o := by
    intro o _; unfold wm; split_ifs <;> omega
  have hcopy := copyGates_apply u zb C.outs 0 (by simp [BCircuit.width, hzb]) hout sF
  have hok1 := compGates_ok u zb hzu C.gates 0 (by simpa using C.wf)
  have hokc := copyGates_ok u zb C.outs 0 hzu (by simp [BCircuit.width, hzb]) hout
  unfold BCircuit.rev
  simp only [applyList_append]
  have hT : ∀ g ∈ (compGates u zb 0 C.gates).reverse, ∀ j, g.touches j →
      ¬ (fun j => u ≤ j ∧ j < u + C.width) j := by
    intro g hg j hj
    rw [List.mem_reverse] at hg
    have := (hok1 g hg).2 j hj
    simp only; omega
  have hcT : ∀ i, u ≤ i ∧ i < zb →
      sF (wm u zb (C.outs.getD (i - (u + 0)) 0)) = (C.eval s0).getD (i - u) false := by
    intro i hi
    have hlt : i - u < C.outs.length := by simp [BCircuit.width, hzb] at *; omega
    have hmem : C.outs.getD (i - (u + 0)) 0 ∈ C.outs := by
      rw [Nat.add_zero, List.getD_eq_getElem _ _ hlt]; exact List.getElem_mem hlt
    rw [wm_val u zb hzu s0 hF (by have := C.outs_lt _ hmem; simpa [BCircuit.size] using this)]
    simp only [BCircuit.eval, Nat.add_zero]
    rw [List.getD_eq_getElem _ _ (by simpa using hlt)]
    rw [List.getD_eq_getElem _ _ (by simpa using hlt), List.getElem_map]
  have hx : ∀ (c c' : ℕ → Bool) (s : ℕ → Bool), (∀ j, u ≤ j ∧ j < zb → c j = c' j) →
      xorT (fun j => u ≤ j ∧ j < zb) c s = xorT (fun j => u ≤ j ∧ j < zb) c' s := by
    intro c c' s h; funext j; unfold xorT; split_ifs with hj
    · rw [h j hj]
    · rfl
  have hcopy' : applyList (copyGates u zb 0 C.outs) sF =
      xorT (fun j => u ≤ j ∧ j < zb) (fun j => (C.eval s0).getD (j - u) false) sF := by
    rw [hcopy]
    exact hx _ _ _ hcT
  have hmain : applyList (compGates u zb 0 C.gates).reverse
      (xorT (fun j => u ≤ j ∧ j < zb) (fun j => (C.eval s0).getD (j - u) false) sF) =
      xorT (fun j => u ≤ j ∧ j < zb) (fun j => (C.eval s0).getD (j - u) false) s0 := by
    rw [applyList_xorT _ _ _ hT, applyList_reverse_apply _ (fun g hg => (hok1 g hg).1)]
  have hfin : applyList (compGates u zb 0 C.gates).reverse
      (applyList (copyGates u zb 0 C.outs) sF) =
      xorT (fun j => u ≤ j ∧ j < zb) (fun j => (C.eval s0).getD (j - u) false) s0 := by
    rw [hcopy']; exact hmain
  exact hfin


theorem compGates_touch (u zb : ℕ) (gs : List BGate) (k : ℕ) (hwf : WF gs (u + k)) :
    ∀ r ∈ compGates u zb k gs, ∀ j, r.touches j → j < u ∨ (zb ≤ j ∧ j < zb + k + gs.length) := by
  induction gs generalizing k with
  | nil => simp [compGates]
  | cons g gs ih =>
    obtain ⟨hg, hwf'⟩ := hwf
    intro r hr j hj
    simp only [compGates, List.mem_append] at hr
    have hw : ∀ p, p < u + k → wm u zb p < u ∨ (zb ≤ wm u zb p ∧ wm u zb p < zb + k) := by
      intro p hp; unfold wm; split_ifs <;> omega
    simp only [List.length_cons]
    rcases hr with hr | hr
    · cases g with
      | and p q =>
        obtain ⟨hp, hq⟩ := hg
        simp only [compGate, List.mem_singleton] at hr; subst hr
        simp only [RGate.touches] at hj
        rcases hj with rfl | rfl | rfl
        · rcases hw p hp with h | h <;> [left; right] <;> omega
        · rcases hw q hq with h | h <;> [left; right] <;> omega
        · right; omega
      | xor p q =>
        obtain ⟨hp, hq⟩ := hg
        simp only [compGate, List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl <;> simp only [RGate.touches] at hj <;> rcases hj with rfl | rfl
        · rcases hw p hp with h | h <;> [left; right] <;> omega
        · right; omega
        · rcases hw q hq with h | h <;> [left; right] <;> omega
        · right; omega
      | not p =>
        have hp : p < u + k := hg
        simp only [compGate, List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl
        · simp only [RGate.touches] at hj; right; omega
        · simp only [RGate.touches] at hj
          rcases hj with rfl | rfl
          · rcases hw p hp with h | h <;> [left; right] <;> omega
          · right; omega
    · rcases ih (k + 1) hwf' r hr j hj with h | h
      · left; exact h
      · right; omega

theorem copyGates_touch (u zb N : ℕ) (os : List ℕ) (j : ℕ)
    (hb : ∀ o ∈ os, wm u zb o < u ∨ (zb ≤ wm u zb o ∧ wm u zb o < N)) :
    ∀ r ∈ copyGates u zb j os, ∀ i, r.touches i → i < u + j + os.length ∨ i < u ∨ (zb ≤ i ∧ i < N) := by
  induction os generalizing j with
  | nil => simp [copyGates]
  | cons o os ih =>
    intro r hr i hi
    simp only [copyGates, List.mem_cons] at hr
    rcases hr with rfl | hr
    · simp only [RGate.touches] at hi
      rcases hi with rfl | rfl
      · rcases hb o (List.mem_cons_self ..) with h | h
        · right; left; exact h
        · right; right; exact h
      · left; simp
    · rcases ih (j + 1) (fun o' h' => hb o' (List.mem_cons_of_mem _ h')) r hr i hi with h | h
      · left; simp at h ⊢; omega
      · right; exact h


theorem BCircuit.rev_ok (C : BCircuit) : AllOk C.rev := by
  have hzu : C.u ≤ C.u + C.width := by omega
  have hout : ∀ o ∈ C.outs, wm C.u (C.u + C.width) o < C.u ∨ C.u + C.width ≤ wm C.u (C.u + C.width) o := by
    intro o _; unfold wm; split_ifs <;> omega
  have h1 := compGates_ok C.u (C.u + C.width) hzu C.gates 0 (by simpa using C.wf)
  have h2 := copyGates_ok C.u (C.u + C.width) C.outs 0 hzu (by simp [BCircuit.width]) hout
  intro g hg
  unfold BCircuit.rev at hg
  simp only [List.mem_append, List.mem_reverse] at hg
  rcases hg with (hg | hg) | hg
  · exact (h1 g hg).1
  · exact h2 g hg
  · exact (h1 g hg).1

theorem BCircuit.rev_touch (C : BCircuit) :
    ∀ g ∈ C.rev, ∀ j, g.touches j → j < C.u + C.width + C.size := by
  have h1 := compGates_touch C.u (C.u + C.width) C.gates 0 (by simpa using C.wf)
  have h2 := copyGates_touch C.u (C.u + C.width) (C.u + C.width + C.size) C.outs 0 (by
    intro o ho
    have := C.outs_lt o ho
    unfold wm; unfold BCircuit.size; split_ifs <;> omega)
  intro g hg j hj
  unfold BCircuit.rev at hg
  simp only [List.mem_append, List.mem_reverse] at hg
  unfold BCircuit.size BCircuit.width at *
  rcases hg with (hg | hg) | hg
  · rcases h1 g hg j hj with h | h <;> omega
  · rcases h2 g hg j hj with h | h | h <;> simp at * <;> omega
  · rcases h1 g hg j hj with h | h <;> omega

end U01C11
