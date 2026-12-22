import Mathlib
import U03W1_Inv

/-!
# Reflection about the zero state with clean ancillas

On `n + n` qubits (the first `n` hold data, the last `n` are ancillas in the zero state) the circuit
`zeroRefl` applies the sign `-1` to the basis state with all data qubits zero and leaves every other
basis state unchanged: X on all data qubits, a ladder of Toffoli gates computing the conjunction of the
flipped data into the ancillas, a controlled phase flip written as H, CNOT, H, the uncomputation of the
ladder, and X on all data qubits. The sign produced is exactly `-1` on the zero state.
-/

namespace U03W1
open Targets
open scoped Classical

variable {n m l : ℕ}

/-- Data qubit `j` of `n + n` qubits. -/
def dat (n j : ℕ) (h : j < n) : Fin (n + n) := Fin.castAdd n ⟨j, h⟩

/-- Ancilla qubit `j` of `n + n` qubits. -/
def anc (n j : ℕ) (h : j < n) : Fin (n + n) := Fin.natAdd n ⟨j, h⟩

@[simp] theorem dat_val (n j : ℕ) (h : j < n) : (dat n j h).val = j := rfl
@[simp] theorem anc_val (n j : ℕ) (h : j < n) : (anc n j h).val = n + j := rfl

theorem dat_ne_anc (n j k : ℕ) (h : j < n) (h' : k < n) : dat n j h ≠ anc n k h' := by
  intro e; have := congrArg Fin.val e; simp at this; omega

theorem anc_ne_dat (n j k : ℕ) (h : j < n) (h' : k < n) : anc n j h ≠ dat n k h' :=
  fun e => dat_ne_anc n k j h' h e.symm

theorem dat_inj (n j k : ℕ) (h : j < n) (h' : k < n) : dat n j h = dat n k h' ↔ j = k := by
  simp [Fin.ext_iff]

theorem anc_inj (n j k : ℕ) (h : j < n) (h' : k < n) : anc n j h = anc n k h' ↔ j = k := by
  simp [Fin.ext_iff]

/-- The gate X on data qubit `j` (empty if `j` is out of range). -/
def xg (n m l j : ℕ) : Circ (n + n) m l := if h : j < n then [Instr.x (dat n j h)] else []

/-- X on the data qubits below `t`. -/
def XL (n m l t : ℕ) : Circ (n + n) m l := (List.range t).flatMap (xg n m l)

/-- Step `j` of the Toffoli ladder (empty if `j + 1 ≥ n`): ancilla `j` receives the conjunction of data
qubits `0, ..., j`. -/
def lg (n m l j : ℕ) : Circ (n + n) m l :=
  if h : j + 1 < n then
    [if j = 0 then Instr.cnot (dat n 0 (by omega)) (anc n 0 (by omega))
     else Instr.ccx (anc n (j - 1) (by omega)) (dat n j (by omega)) (anc n j (by omega))]
  else []

/-- The first `t` steps of the ladder. -/
def LD (n m l t : ℕ) : Circ (n + n) m l := (List.range t).flatMap (lg n m l)

/-- The controlled phase flip on the last data qubit controlled by the last ladder ancilla (a sign gate
for `n = 1`). -/
def czC (n m l : ℕ) : Circ (n + n) m l :=
  if h1 : n = 1 then signGate (dat n 0 (by omega))
  else if h2 : 2 ≤ n then
    [Instr.h (dat n (n - 1) (by omega)), Instr.cnot (anc n (n - 2) (by omega)) (dat n (n - 1) (by omega)),
     Instr.h (dat n (n - 1) (by omega))]
  else []

/-- The permutation part of the reflection. -/
def permPart (n m l : ℕ) : Circ (n + n) m l := XL n m l n ++ LD n m l (n - 1)

/-- Reflection about the zero state of the first `n` qubits, using `n` clean ancillas. -/
def zeroRefl (n m l : ℕ) : Circ (n + n) m l :=
  permPart n m l ++ czC n m l ++ (permPart n m l).reverse

/-! ### Membership facts -/

theorem mem_xg {i : Instr (n + n) m l} {j : ℕ} (h : i ∈ xg n m l j) :
    i.IsPerm ∧ i.WF ∧ i.isQuery = false := by
  unfold xg at h
  split_ifs at h with hj
  · simp at h; subst h; simp [Instr.IsPerm, Instr.WF, Instr.isQuery]
  · simp at h

theorem mem_lg {i : Instr (n + n) m l} {j : ℕ} (h : i ∈ lg n m l j) :
    i.IsPerm ∧ i.WF ∧ i.isQuery = false := by
  unfold lg at h
  split_ifs at h with hj hj0
  · simp at h; subst h
    simp only [Instr.IsPerm, Instr.WF, Instr.isQuery, true_and, and_true]
    exact fun e => dat_ne_anc n 0 0 _ _ e
  · simp at h; subst h
    simp only [Instr.IsPerm, Instr.WF, Instr.isQuery, true_and, and_true]
    refine ⟨?_, ?_, ?_⟩
    · exact fun e => anc_ne_dat n _ _ _ _ e
    · exact fun e => by have := congrArg Fin.val e; simp at this; omega
    · exact fun e => dat_ne_anc n _ _ _ _ e
  · simp at h

theorem mem_XL {i : Instr (n + n) m l} {t : ℕ} (h : i ∈ XL n m l t) :
    i.IsPerm ∧ i.WF ∧ i.isQuery = false := by
  obtain ⟨j, _, hj⟩ := List.mem_flatMap.mp h
  exact mem_xg hj

theorem mem_LD {i : Instr (n + n) m l} {t : ℕ} (h : i ∈ LD n m l t) :
    i.IsPerm ∧ i.WF ∧ i.isQuery = false := by
  obtain ⟨j, _, hj⟩ := List.mem_flatMap.mp h
  exact mem_lg hj

theorem mem_permPart {i : Instr (n + n) m l} (h : i ∈ permPart n m l) :
    i.IsPerm ∧ i.WF ∧ i.isQuery = false := by
  unfold permPart at h
  rcases List.mem_append.mp h with h | h
  · exact mem_XL h
  · exact mem_LD h

theorem mem_czC {i : Instr (n + n) m l} (h : i ∈ czC n m l) : i.WF ∧ i.isQuery = false := by
  unfold czC at h
  split_ifs at h with h1 h2
  · simp [signGate] at h; subst h; simp [Instr.WF, Instr.isQuery]
  · simp at h
    rcases h with h | h | h <;> subst h <;> simp [Instr.WF, Instr.isQuery]
    exact fun e => anc_ne_dat n _ _ _ _ e
  · simp at h

/-- All instructions of the reflection are well formed. -/
theorem wf_zeroRefl (n m l : ℕ) : ∀ i ∈ zeroRefl n m l, i.WF := by
  intro i hi
  unfold zeroRefl at hi
  simp only [List.mem_append, List.mem_reverse] at hi
  rcases hi with (h | h) | h
  · exact (mem_permPart h).2.1
  · exact (mem_czC h).1
  · exact (mem_permPart h).2.1

/-- The reflection contains no oracle instruction. -/
theorem queries_zeroRefl (n m l : ℕ) : queries (zeroRefl n m l) = 0 := by
  unfold queries
  rw [List.countP_eq_zero]
  intro i hi
  unfold zeroRefl at hi
  simp only [List.mem_append, List.mem_reverse] at hi
  rcases hi with (h | h) | h
  · simp [(mem_permPart h).2.2]
  · simp [(mem_czC h).2]
  · simp [(mem_permPart h).2.2]

theorem length_XL (t : ℕ) : (XL n m l t).length ≤ t := by
  induction t with
  | zero => simp [XL]
  | succ t ih =>
    simp only [XL, List.range_succ, List.flatMap_append, List.length_append] at ih ⊢
    have : (List.flatMap (xg n m l) [t]).length ≤ 1 := by
      simp only [List.flatMap_singleton, xg]; split_ifs <;> simp
    omega

theorem length_LD (t : ℕ) : (LD n m l t).length ≤ t := by
  induction t with
  | zero => simp [LD]
  | succ t ih =>
    simp only [LD, List.range_succ, List.flatMap_append, List.length_append] at ih ⊢
    have : (List.flatMap (lg n m l) [t]).length ≤ 1 := by
      simp only [List.flatMap_singleton, lg]; split_ifs <;> simp
    omega

theorem length_czC (n m l : ℕ) : (czC n m l).length ≤ 4 := by
  unfold czC; split_ifs <;> simp [signGate]

/-- Length of the reflection. -/
theorem length_zeroRefl (n m l : ℕ) : (zeroRefl n m l).length ≤ 4 * n + 20 := by
  have h1 := length_XL (n := n) (m := m) (l := l) n
  have h2 := length_LD (n := n) (m := m) (l := l) (n - 1)
  have h3 := length_czC n m l
  simp only [zeroRefl, permPart, List.length_append, List.length_reverse]
  omega


/-! ### Effect on basis states -/

theorem XL_succ (t : ℕ) : XL n m l (t + 1) = XL n m l t ++ xg n m l t := by
  simp [XL, List.range_succ]

theorem LD_succ (t : ℕ) : LD n m l (t + 1) = LD n m l t ++ lg n m l t := by
  simp [LD, List.range_succ]

theorem effs_XL (O : Bits m → Bits l) (t : ℕ) (ht : t ≤ n) (b : Bits (n + n)) :
    effs O (XL n m l t) b = fun q => if q.val < t then !b q else b q := by
  induction t generalizing b with
  | zero => simp [XL, effs]
  | succ t ih =>
    rw [XL_succ, effs_append, ih (by omega)]
    have hl : t < n := by omega
    have hx : xg n m l t = [Instr.x (dat n t hl)] := by simp [xg, hl]
    rw [hx, effs_cons]
    funext q
    simp only [Instr.eff, effs, List.foldl_nil, Function.update_apply]
    by_cases hq : q = dat n t hl
    · subst hq; simp
    · have : q.val ≠ t := fun e => hq (Fin.ext (by simpa using e))
      simp only [hq, ite_false]
      by_cases h2 : q.val < t
      · simp [h2] <;> omega
      · simp [h2] <;> omega

/-- Conjunction of the data qubits `0, ..., j`. -/
noncomputable def andUpTo (c : Bits (n + n)) (j : ℕ) : Bool :=
  decide (∀ q : Fin (n + n), q.val ≤ j → q.val < n → c q = true)

theorem andUpTo_zero (c : Bits (n + n)) (h : 0 < n) : andUpTo c 0 = c (dat n 0 h) := by
  unfold andUpTo
  by_cases hc : c (dat n 0 h) = true
  · simp only [hc, decide_eq_true_eq]
    intro q hq _
    have : q = dat n 0 h := Fin.ext (by simp; omega)
    rw [this]; exact hc
  · have : c (dat n 0 h) = false := by simpa using hc
    rw [this]
    simp only [decide_eq_false_iff_not]
    intro hall
    have := hall (dat n 0 h) (by simp) (by simp [h])
    simp_all

theorem andUpTo_succ (c : Bits (n + n)) (t : ℕ) (h : t < n) (ht : 1 ≤ t) :
    andUpTo c t = (andUpTo c (t - 1) && c (dat n t h)) := by
  unfold andUpTo
  by_cases h1 : ∀ q : Fin (n + n), q.val ≤ t → q.val < n → c q = true
  · have h2 : ∀ q : Fin (n + n), q.val ≤ t - 1 → q.val < n → c q = true :=
      fun q hq hqn => h1 q (by omega) hqn
    have h3 : c (dat n t h) = true := h1 _ (by simp) (by simp [h])
    rw [decide_eq_true h1, decide_eq_true h2]; simp [h3]
  · have : ¬ ((∀ q : Fin (n + n), q.val ≤ t - 1 → q.val < n → c q = true) ∧ c (dat n t h) = true) := by
      rintro ⟨ha, hb⟩
      apply h1
      intro q hq hqn
      by_cases hqt : q.val = t
      · have : q = dat n t h := Fin.ext (by simp [hqt])
        rw [this]; exact hb
      · exact ha q (by omega) hqn
    simp [h1]
    intro ha
    by_contra hb
    exact this ⟨ha, by simpa using hb⟩

theorem effs_LD (O : Bits m → Bits l) (t : ℕ) (ht : t ≤ n - 1) (c : Bits (n + n))
    (hc : ∀ q : Fin (n + n), n ≤ q.val → c q = false) :
    effs O (LD n m l t) c = fun q => if n ≤ q.val ∧ q.val - n < t then andUpTo c (q.val - n) else c q := by
  induction t with
  | zero => funext q; simp [LD, effs]
  | succ t ih =>
    rw [LD_succ, effs_append, ih (by omega)]
    have hl : t + 1 < n := by omega
    have hl' : t < n := by omega
    funext q
    by_cases h0 : t = 0
    · subst h0
      have hg : lg n m l 0 = [Instr.cnot (dat n 0 (by omega)) (anc n 0 (by omega))] := by simp [lg, hl]
      rw [hg, effs_cons]
      simp only [Instr.eff, effs, List.foldl_nil, Function.update_apply]
      have e1 : (anc n 0 (by omega)).val = n := by simp
      by_cases hq : q = anc n 0 (by omega)
      · subst hq
        have hca : c (anc n 0 (by omega)) = false := hc _ (by simp)
        simp [hca, andUpTo_zero c (by omega : 0 < n)]
      · have : ¬ (n ≤ q.val ∧ q.val - n < 0 + 1) := by
          rintro ⟨h1, h2⟩
          exact hq (Fin.ext (by simp; omega))
        simp [hq, this]
        intro h1 h2
        exact absurd (Fin.ext (by simp; omega)) hq
    · have hg : lg n m l t = [Instr.ccx (anc n (t - 1) (by omega)) (dat n t (by omega)) (anc n t (by omega))] := by
        simp [lg, hl, h0]
      rw [hg, effs_cons]
      simp only [Instr.eff, effs, List.foldl_nil, Function.update_apply]
      by_cases hq : q = anc n t hl'
      · subst hq
        have hA : c (anc n t hl') = false := hc _ (by simp)
        have e2 : n + (t - 1) - n < t := by omega
        have e3 : ¬ n ≤ t := by omega
        have := andUpTo_succ c t hl' (by omega)
        have e4 : 0 < t := by omega
        simp [hA, e2, e3, this, e4]
      · simp only [hq, ite_false]
        have : n ≤ q.val ∧ q.val - n < t + 1 ↔ n ≤ q.val ∧ q.val - n < t := by
          constructor
          · rintro ⟨h1, h2⟩
            refine ⟨h1, ?_⟩
            by_contra h3
            exact hq (Fin.ext (by simp; omega))
          · rintro ⟨h1, h2⟩; exact ⟨h1, by omega⟩
        simp only [this]


/-! ### Diagonal part and conjugation by a permutation circuit -/

theorem run_cz {N : ℕ} (O : Bits m → Bits l) (c t : Fin N) (hct : c ≠ t) (φ : Bits N → ℂ) (b : Bits N) :
    run O ([Instr.h t, Instr.cnot c t, Instr.h t] : Circ N m l) φ b =
      if (b c && b t) then -φ b else φ b := by
  have hc : ∀ v, Function.update b t v c = b c := fun v => Function.update_of_ne hct _ _
  have h2 := sqrt2_inv_sq
  have e0 : ∀ v, Function.update (Function.update b t v) t = Function.update b t := by
    intro v; funext w; simp
  cases hbt : b t <;> cases hbc : b c
  all_goals
    have hu := Function.update_eq_self t b
    rw [hbt] at hu
    simp only [run, List.foldl_cons, List.foldl_nil, Instr.apply, hc, hbc, Function.update_idem,
      Function.update_self]
    simp only [hbt, hbc, hu]
    simp
    ring_nf
    simp only [h2]
    ring

theorem sandwich (O : Bits m → Bits l) {N : ℕ} (L D : Circ N m l) (hL : ∀ i ∈ L, i.IsPerm ∧ i.WF)
    (d : Bits N → ℂ) (hD : ∀ φ b, run O D φ b = d b * φ b) (φ : Bits N → ℂ) (b : Bits N) :
    run O (L ++ D ++ L.reverse) φ b = d (effs O L b) * φ b := by
  rw [run_append_circ, run_append_circ]
  rw [run_perm O L.reverse (fun i hi => (hL i (List.mem_reverse.mp hi)).1)]
  simp only [List.reverse_reverse]
  rw [hD, run_perm O L (fun i hi => (hL i hi).1)]
  simp only [effs_rev_effs O L hL]


theorem blank_iff (b : Bits (n + n)) : Blank n b ↔ ∀ q : Fin (n + n), n ≤ q.val → b q = false := by
  constructor
  · intro h q hq
    have : q = Fin.natAdd n ⟨q.val - n, by omega⟩ := Fin.ext (by simp; omega)
    rw [this]; exact h _
  · intro h j
    exact h _ (by simp)

theorem restr_zero_iff (b : Bits (n + n)) :
    restr n b = (fun _ => false) ↔ ∀ q : Fin (n + n), q.val < n → b q = false := by
  constructor
  · intro h q hq
    have := congrFun h ⟨q.val, hq⟩
    simpa [restr, Fin.castAdd] using this
  · intro h
    funext q
    exact h _ (by simp)

/-- Data qubits flipped. -/
def flipD (n : ℕ) (b : Bits (n + n)) : Bits (n + n) := fun q => if q.val < n then !b q else b q

theorem effs_perm_blank (O : Bits m → Bits l) (b : Bits (n + n)) (hb : Blank n b) :
    effs O (permPart n m l) b =
      fun q => if n ≤ q.val ∧ q.val - n < n - 1 then andUpTo (flipD n b) (q.val - n) else flipD n b q := by
  unfold permPart
  rw [effs_append, effs_XL O n le_rfl b]
  have := effs_LD (n := n) (m := m) (l := l) O (n - 1) le_rfl (flipD n b) (by
    intro q hq
    have := (blank_iff b).mp hb q hq
    simp [flipD, this]; omega)
  exact this

theorem andUpTo_iff (b : Bits (n + n)) (j : ℕ) :
    andUpTo (flipD n b) j = true ↔ ∀ q : Fin (n + n), q.val ≤ j → q.val < n → b q = false := by
  unfold andUpTo
  simp only [decide_eq_true_eq]
  refine forall_congr' fun q => ?_
  refine imp_congr_right fun _ => imp_congr_right fun hq => ?_
  simp [flipD, hq]

theorem flipD_data (b : Bits (n + n)) (q : Fin (n + n)) (hq : q.val < n) : flipD n b q = !b q := by
  simp [flipD, hq]

theorem czC_diag (hn : 1 ≤ n) (O : Bits m → Bits l) :
    ∃ d : Bits (n + n) → ℂ, (∀ φ b, run O (czC n m l) φ b = d b * φ b) ∧
      ∀ b, Blank n b → d (effs O (permPart n m l) b) = if restr n b = (fun _ => false) then -1 else 1 := by
  by_cases h1 : n = 1
  · have hc : czC n m l = signGate (dat n 0 (by omega)) := by unfold czC; simp [h1]
    have hlt : 0 < n := by omega
    refine ⟨fun b => if b (dat n 0 hlt) then -1 else 1, ?_, ?_⟩
    · intro φ b'
      rw [hc, run_signGate]
      by_cases hx : b' (dat n 0 hlt) = true <;> simp [hx]
    · intro b hb
      have hE := effs_perm_blank O b hb
      have hB : effs O (permPart n m l) b (dat n 0 hlt) = !b (dat n 0 hlt) := by
        rw [hE]; dsimp only
        rw [if_neg (by simp only [dat_val]; omega)]
        exact flipD_data b _ (by simp [hlt])
      simp only [hB]
      have : (b (dat n 0 hlt) = false) ↔ restr n b = (fun _ => false) := by
        rw [restr_zero_iff]
        constructor
        · intro h q hq
          have : q = dat n 0 hlt := Fin.ext (by simp; omega)
          rw [this]; exact h
        · intro h; exact h _ (by simp [hlt])
      cases hb0 : b (dat n 0 hlt)
      · have := this.mp hb0; simp [this]
      · have : ¬ restr n b = (fun _ => false) := fun h => by
          have := this.mpr h; simp_all
        simp [this]
  · have h2 : 2 ≤ n := by omega
    have hc : czC n m l = [Instr.h (dat n (n - 1) (by omega)),
        Instr.cnot (anc n (n - 2) (by omega)) (dat n (n - 1) (by omega)),
        Instr.h (dat n (n - 1) (by omega))] := by unfold czC; simp [h1, h2]
    refine ⟨fun b => if (b (anc n (n - 2) (by omega)) && b (dat n (n - 1) (by omega))) then -1 else 1, ?_, ?_⟩
    · intro φ b'
      rw [hc, run_cz O _ _ (anc_ne_dat n _ _ _ _) φ b']
      cases hx : b' (anc n (n - 2) (by omega)) <;> cases hy : b' (dat n (n - 1) (by omega)) <;> simp [hx, hy]
    · intro b hb
      have hE := effs_perm_blank O b hb
      have hA : effs O (permPart n m l) b (anc n (n - 2) (by omega)) = andUpTo (flipD n b) (n - 2) := by
        rw [hE]; dsimp only
        rw [if_pos (by simp only [anc_val]; omega)]
        congr 1; simp only [anc_val]; omega
      have hB : effs O (permPart n m l) b (dat n (n - 1) (by omega)) = !b (dat n (n - 1) (by omega)) := by
        rw [hE]; dsimp only
        rw [if_neg (by simp only [dat_val]; omega)]
        exact flipD_data b _ (by simp; omega)
      simp only [hA, hB]
      have hiff : (andUpTo (flipD n b) (n - 2) = true ∧ (!b (dat n (n - 1) (by omega))) = true) ↔
          restr n b = (fun _ => false) := by
        rw [andUpTo_iff, restr_zero_iff]
        constructor
        · rintro ⟨h1, h2'⟩ q hq
          by_cases hq2 : q.val ≤ n - 2
          · exact h1 q hq2 hq
          · have : q = dat n (n - 1) (by omega) := Fin.ext (by simp; omega)
            rw [this]; simpa using h2'
        · intro h
          exact ⟨fun q _ hq => h q hq, by simpa using h _ (by simp; omega)⟩
      by_cases hz : restr n b = (fun _ => false)
      · have := hiff.mpr hz
        rw [if_pos hz, if_pos (by simpa using this)]
      · rw [if_neg hz, if_neg]
        intro h
        exact hz (hiff.mp (by simpa using h))

/-- The reflection about zero acts as the sign `-1` on the zero state of the data qubits, for states with
blank ancillas. -/
theorem run_zeroRefl (hn : 1 ≤ n) (O : Bits m → Bits l) (ψ : Bits n → ℂ) :
    run O (zeroRefl n m l) (extZ n ψ) =
      extZ n (fun b => if b = (fun _ => false) then -ψ b else ψ b) := by
  have hL : ∀ i ∈ permPart n m l, i.IsPerm ∧ i.WF :=
    fun i hi => ⟨(mem_permPart hi).1, (mem_permPart hi).2.1⟩
  obtain ⟨d, hD, hd⟩ := czC_diag (m := m) (l := l) hn O
  funext b
  unfold zeroRefl
  rw [sandwich O _ _ hL d hD]
  by_cases hb : Blank n b
  · rw [hd b hb]
    simp only [extZ, hb, ite_true]
    split_ifs <;> simp
  · simp [extZ, hb]

end U03W1
