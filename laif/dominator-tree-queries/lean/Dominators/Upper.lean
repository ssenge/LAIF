import Dominators.Totals
import Dominators.ProgLaw

/-!
# Quantum query programs for the dominator tree

Programs are `QueryModel.Prog` trees over two query kinds. A `search` query at `(v, S)` runs quantum search over
the out-entries of `v` for an out-neighbour outside `S`; its answer is the vertex found, or `none`, and the number
of queries the run used. A `minf` query at `(w, key)` runs minimum finding over the in-entries of `w` with the
classical key `key`. The program sees the hidden digraph `E` only through these answers. A specification is a
hypothesis on the answer laws (`SearchSpec`, `MinSpec`); a program is correct with high probability when every
answer meets its specification, and its cost is the sum of the numbers of queries that it reads off the answers.
-/

open scoped ENNReal
open QueryModel QueryModel.Prog

namespace Dominators

/-- The two kinds of subroutine calls. -/
inductive DQ (V : Type) : Type
  | search (v : V) (S : Finset V)
  | isearch (v : V) (S : Finset V)
  | minf (w : V) (key : V → WithTop ℕ)

/-- An answer: a vertex or none, and the number of queries used (zero for minimum finding, whose cost the
program accounts by its budget). -/
abbrev DR {V : Type} (_ : DQ V) : Type := Option V × ℕ

/-- Programs over the two subroutines. -/
abbrev DProg (V : Type) (α : Type) : Type := Prog (DQ V) (fun q => DR q) α

section Spec

variable {V : Type} [Fintype V] [DecidableEq V]

/-- **Quantum search, in the form that the program uses** (Brassard, Høyer, Mosca, Tapp; the form `BBHT` of
`Model.lean`). A run at `(v, S)` over `N v` entries, with `t` out-neighbours of `v` outside `S`, never names a
wrong vertex; uses at most `3 C √(N v)` queries; if `t ≥ 1` it uses `C √(N v / t)` queries in expectation and
answers `none` with probability at most `1/3`. -/
def SearchSpecQ (mk : V → Finset V → DQ V) (E : V → V → Prop) (N : V → ℝ) (C : ℝ) (ans : (q : DQ V) → PMF (DR q)) : Prop :=
  ∀ v S,
    (∀ x ∈ (ans (mk v S)).support, ∀ w, x.1 = some w → E v w ∧ w ∉ S) ∧
    (∀ x ∈ (ans (mk v S)).support, (x.2 : ℝ) ≤ 3 * C * Real.sqrt (N v)) ∧
    (1 ≤ (unvisitedNbrs E v S).card →
      (∑' x, ans (mk v S) x * (x.2 : ℝ≥0∞)) ≤
          ENNReal.ofReal (C * Real.sqrt (N v / (unvisitedNbrs E v S).card)) ∧
        (ans (mk v S)).toOuterMeasure {x | x.1 = none} ≤ 1 / 3)

/-- Quantum search over the out-entries. -/
abbrev SearchSpec (E : V → V → Prop) (N : V → ℝ) (C : ℝ) (ans : (q : DQ V) → PMF (DR q)) : Prop :=
  SearchSpecQ DQ.search E N C ans

/-- The answer `a` to a search at `(v, S)` is right: a vertex found is an out-neighbour outside `S`, and `none`
means that there is none. -/
def SearchOK (E : V → V → Prop) (v : V) (S : Finset V) : Option V → Prop
  | some w => E v w ∧ w ∉ S
  | none => ∀ w, E v w → w ∈ S

/-- The answer `a` to minimum finding at `w`, followed by one query that checks the entry, is right: it is an
in-neighbour of least key, or `none` when every in-neighbour has key `⊤`. -/
def MinOK (E : V → V → Prop) (w : V) (key : V → WithTop ℕ) (a : Option V) : Prop :=
  (∃ i, a = some i ∧ E i w ∧ ∀ j, E j w → key i ≤ key j) ∨ (a = none ∧ ∀ j, E j w → key j = ⊤)

/-- **Minimum finding, in the form that the program uses** (Dürr, Høyer; the form `DurrHoyer` of `Model.lean`).
The answer at `(w, key)` is right with probability at least `1 - δ`. Its cost is the budget
`minBudget Cm δ (Nin w)` that the program pays, and one query that checks the entry found. -/
def MinSpec (E : V → V → Prop) (δ : ℝ) (ans : (q : DQ V) → PMF (DR q)) : Prop :=
  ∀ w key, (ans (.minf w key)).toOuterMeasure {x | ¬ MinOK E w key x.1} ≤ ENNReal.ofReal δ

/-- The number of queries of minimum finding over `N` entries with error `δ`. -/
noncomputable def minBudget (Cm δ N : ℝ) : ℕ := ⌈Cm * Real.sqrt N * (1 + Real.log (1 / δ))⌉₊

end Spec

/-! ## One search with amplification -/

section LV

variable {V : Type} [Fintype V] [DecidableEq V]

/-- At most `r` attempts of the quantum search at `(v, S)`, stopping at the first vertex found. The result is
the answer and the total number of queries used. -/
def lvTry (mk : V → Finset V → DQ V) (v : V) (S : Finset V) : ℕ → DProg V (Option V × ℕ)
  | 0 => .pure (none, 0)
  | r + 1 => .query (mk v S) fun x =>
      match x.1 with
      | some w => .pure (some w, x.2)
      | none => (lvTry mk v S r).bind fun y => .pure (y.1, x.2 + y.2)

variable {mk : V → Finset V → DQ V} {E : V → V → Prop} {N : V → ℝ} {C : ℝ} {ans : (q : DQ V) → PMF (DR q)}

theorem unvisited_card_zero_iff (v : V) (S : Finset V) :
    (unvisitedNbrs E v S).card = 0 ↔ ∀ w, E v w → w ∈ S := by
  classical
  simp only [unvisitedNbrs, Finset.card_eq_zero, Finset.filter_eq_empty_iff, Finset.mem_univ, true_implies]
  constructor
  · intro h w hw
    by_contra hn
    exact h ⟨hw, hn⟩
  · rintro h w ⟨hw, hn⟩
    exact hn (h w hw)

theorem searchOK_none_iff (v : V) (S : Finset V) :
    SearchOK E v S none ↔ (unvisitedNbrs E v S).card = 0 := by
  rw [unvisited_card_zero_iff]
  rfl

open Classical in
/-- Failure of one amplified search: with `t ≥ 1` solutions, all `r` attempts answer `none` with probability at
most `3^{-r}`; with none, the answer is right. -/
theorem lvTry_bad (hS : SearchSpecQ mk E N C ans) (v : V) (S : Finset V) (r : ℕ) :
    exp ans (lvTry mk v S r) (fun x => if SearchOK E v S x.1 then 0 else 1) ≤
      if (unvisitedNbrs E v S).card = 0 then 0 else (1 / 3 : ℝ≥0∞) ^ r := by
  induction r with
  | zero =>
    simp only [lvTry, exp_pure, pow_zero]
    by_cases h0 : (unvisitedNbrs E v S).card = 0
    · have : SearchOK E v S none := (searchOK_none_iff v S).mpr h0
      simp [h0, this]
    · simp [h0]
      split_ifs <;> simp
  | succ r ih =>
    obtain ⟨h1, h2, h3⟩ := hS v S
    simp only [lvTry, exp_query]
    set B : ℝ≥0∞ := (if (unvisitedNbrs E v S).card = 0 then 0 else (1 / 3 : ℝ≥0∞) ^ r) with hB
    have hterm : ∀ x : Option V × ℕ, ans (mk v S) x * exp ans (match x.1 with
          | some w => (Prog.pure (some w, x.2) : DProg V (Option V × ℕ))
          | none => (lvTry mk v S r).bind fun y => Prog.pure (y.1, x.2 + y.2))
          (fun x => if SearchOK E v S x.1 then 0 else 1) ≤
        ans (mk v S) x * (if x.1 = none then B else 0) := by
      intro x
      by_cases hx : ans (mk v S) x = 0
      · simp [hx]
      · have hxs : x ∈ (ans (mk v S)).support := (PMF.mem_support_iff _ _).2 hx
        refine mul_le_mul' le_rfl ?_
        rcases x with ⟨_ | w, n⟩
        · simp only [exp_bind, exp_pure, ite_true]
          exact ih
        · have hv := h1 (some w, n) hxs w rfl
          have : SearchOK E v S (some w) := hv
          simp [exp_pure, this]
    refine (ENNReal.tsum_le_tsum hterm).trans ?_
    by_cases h0 : (unvisitedNbrs E v S).card = 0
    · have : B = 0 := by simp [hB, h0]
      simp [this, h0]
    · have hP := (h3 (Nat.pos_of_ne_zero h0)).2
      have hB' : B = (1 / 3 : ℝ≥0∞) ^ r := by simp [hB, h0]
      have : ∑' x : Option V × ℕ, ans (mk v S) x * (if x.1 = none then B else 0)
          = B * (ans (mk v S)).toOuterMeasure {x | x.1 = none} := by
        rw [PMF.toOuterMeasure_apply, ← ENNReal.tsum_mul_left]
        refine tsum_congr fun x => ?_
        by_cases hx : x.1 = none <;> simp [hx, Set.indicator, mul_comm]
      rw [this, hB']
      simp only [h0, if_false]
      calc (1 / 3 : ℝ≥0∞) ^ r * (ans (mk v S)).toOuterMeasure {x | x.1 = none}
          ≤ (1 / 3 : ℝ≥0∞) ^ r * (1 / 3) := mul_le_mul' le_rfl hP
        _ = (1 / 3 : ℝ≥0∞) ^ (r + 1) := by rw [pow_succ]

theorem exp_add_const {α : Type} (p : DProg V α) (c : ℝ≥0∞) (g : α → ℝ≥0∞) :
    exp ans p (fun a => c + g a) = c + exp ans p g := by
  have := exp_add ans p (fun _ => c) g
  simpa [exp_const] using this

theorem arith_geom {c : ℝ} (hc : 0 ≤ c) :
    ENNReal.ofReal c + ENNReal.ofReal (3 / 2 * c) * (1 / 3) = ENNReal.ofReal (3 / 2 * c) := by
  have h13 : (1 / 3 : ℝ≥0∞) = ENNReal.ofReal (1 / 3) := by
    rw [ENNReal.ofReal_div_of_pos (by norm_num)]; simp
  rw [h13, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add hc (by positivity)]
  congr 1; ring

open Classical in
/-- Expected cost of one amplified search: `1.5 C √(N/t)` with `t ≥ 1` solutions, at most `r` cutoffs with none. -/
theorem lvTry_used (hC : 0 ≤ C) (hS : SearchSpecQ mk E N C ans) (v : V) (S : Finset V) (r : ℕ) :
    exp ans (lvTry mk v S r) (fun x => (x.2 : ℝ≥0∞)) ≤
      if (unvisitedNbrs E v S).card = 0 then (r : ℝ≥0∞) * ENNReal.ofReal (3 * C * Real.sqrt (N v))
      else ENNReal.ofReal (3 / 2 * (C * Real.sqrt (N v / (unvisitedNbrs E v S).card))) := by
  induction r with
  | zero => simp [lvTry]
  | succ r ih =>
    obtain ⟨h1, h2, h3⟩ := hS v S
    simp only [lvTry, exp_query]
    have hcont : ∀ x : Option V × ℕ, exp ans (match x.1 with
          | some w => (Prog.pure (some w, x.2) : DProg V (Option V × ℕ))
          | none => (lvTry mk v S r).bind fun y => Prog.pure (y.1, x.2 + y.2)) (fun x => (x.2 : ℝ≥0∞))
        = (x.2 : ℝ≥0∞) + (if x.1 = none then exp ans (lvTry mk v S r) (fun x => (x.2 : ℝ≥0∞)) else 0) := by
      rintro ⟨_ | w, n⟩
      · simp only [exp_bind, exp_pure, ite_true]
        have : (fun y : Option V × ℕ => ((n + y.2 : ℕ) : ℝ≥0∞)) = fun y => (n : ℝ≥0∞) + (y.2 : ℝ≥0∞) := by
          funext y; push_cast; rfl
        rw [this, exp_add_const]
      · simp
    simp only [hcont]
    by_cases h0 : (unvisitedNbrs E v S).card = 0
    · simp only [h0, if_true] at ih ⊢
      set K := ENNReal.ofReal (3 * C * Real.sqrt (N v)) with hK
      have hterm : ∀ x : Option V × ℕ, ans (mk v S) x * ((x.2 : ℝ≥0∞) + (if x.1 = none then
            exp ans (lvTry mk v S r) (fun x => (x.2 : ℝ≥0∞)) else 0)) ≤ ans (mk v S) x * ((r + 1 : ℕ) * K) := by
        intro x
        by_cases hx : ans (mk v S) x = 0
        · simp [hx]
        · have hxs : x ∈ (ans (mk v S)).support := (PMF.mem_support_iff _ _).2 hx
          refine mul_le_mul' le_rfl ?_
          have hxK : (x.2 : ℝ≥0∞) ≤ K := by
            rw [hK, ← ENNReal.ofReal_natCast]
            exact ENNReal.ofReal_le_ofReal (h2 x hxs)
          rcases x with ⟨_ | w, n⟩
          · simp only [ite_true] at hxK ⊢
            calc (n : ℝ≥0∞) + exp ans (lvTry mk v S r) (fun x => (x.2 : ℝ≥0∞)) ≤ K + r * K := add_le_add hxK ih
              _ = ((r + 1 : ℕ) : ℝ≥0∞) * K := by push_cast; ring
          · exfalso
            have := h1 (some w, n) hxs w rfl
            have hw : w ∈ unvisitedNbrs E v S := by simp [unvisitedNbrs, this.1, this.2]
            exact absurd (Finset.card_eq_zero.mp h0) (Finset.ne_empty_of_mem hw)
      refine (ENNReal.tsum_le_tsum hterm).trans ?_
      rw [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
    · simp only [h0, if_false] at ih ⊢
      obtain ⟨hu, hP⟩ := h3 (Nat.pos_of_ne_zero h0)
      set c := C * Real.sqrt (N v / (unvisitedNbrs E v S).card) with hc
      have hc0 : 0 ≤ c := by positivity
      set Er := ENNReal.ofReal (3 / 2 * c) with hEr
      have hterm : ∀ x : Option V × ℕ, ans (mk v S) x * ((x.2 : ℝ≥0∞) + (if x.1 = none then
            exp ans (lvTry mk v S r) (fun x => (x.2 : ℝ≥0∞)) else 0)) ≤
          ans (mk v S) x * (x.2 : ℝ≥0∞) + Er * (ans (mk v S) x * (if x.1 = none then 1 else 0)) := by
        intro x
        by_cases hx : x.1 = none
        · simp only [hx, ite_true, mul_add, mul_one]
          exact add_le_add le_rfl (by rw [mul_comm]; exact mul_le_mul' ih le_rfl)
        · simp [hx]
      refine (ENNReal.tsum_le_tsum hterm).trans ?_
      rw [ENNReal.tsum_add, ENNReal.tsum_mul_left]
      have hPn : ∑' x : Option V × ℕ, ans (mk v S) x * (if x.1 = none then 1 else 0)
          = (ans (mk v S)).toOuterMeasure {x | x.1 = none} := by
        rw [PMF.toOuterMeasure_apply]
        refine tsum_congr fun x => ?_
        by_cases hx : x.1 = none <;> simp [hx, Set.indicator]
      rw [hPn]
      calc _ ≤ ENNReal.ofReal c + Er * (1 / 3) := add_le_add hu (mul_le_mul' le_rfl hP)
        _ = Er := arith_geom hc0

/-- The expected number of queries of an amplified search, in terms of the charge of `Cost.lean`. -/
theorem lvTry_charge (hC : 0 ≤ C) (hS : SearchSpecQ mk E N C ans) (v : V) (S : Finset V) {r : ℕ} (hr : 1 ≤ r) :
    exp ans (lvTry mk v S r) (fun x => (x.2 : ℝ≥0∞)) ≤ ENNReal.ofReal (3 * r * C * charge E N v S) := by
  refine (lvTry_used hC hS v S r).trans ?_
  have hr' : (1 : ℝ) ≤ r := by exact_mod_cast hr
  unfold charge
  split_ifs with h0
  · rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity)]
    exact ENNReal.ofReal_le_ofReal (by nlinarith [Real.sqrt_nonneg (N v)])
  · refine ENNReal.ofReal_le_ofReal ?_
    have := Real.sqrt_nonneg (N v / (unvisitedNbrs E v S).card)
    nlinarith [mul_nonneg hC this]

/-! ## The depth-first search as a program -/

/-- The answers received so far, as a table: the answer to a search at `(v, S)`, if there was one. -/
abbrev STbl (V : Type) := V → Finset V → Option (Option V)

/-- All recorded answers are right. -/
def TValid (E : V → V → Prop) (T : STbl V) : Prop := ∀ v S a, T v S = some a → SearchOK E v S a

/-- `T'` records everything that `T` records. -/
def TExt (T T' : STbl V) : Prop := ∀ v S a, T v S = some a → T' v S = some a

/-- Record the answer `a` at `(v, S)`. -/
def upd (T : STbl V) (v : V) (S : Finset V) (a : Option V) : STbl V :=
  fun v' S' => if v' = v ∧ S' = S then some a else T v' S'

/-- One step of the depth-first search with the answer `a` of the search at the top of the stack. -/
def stepA (a : Option V) (s : St V) : St V :=
  match s.stack with
  | [] => s
  | v :: rest =>
    match a with
    | some w => { s.push w (some v) with searches := s.searches + 1 }
    | none => { s with stack := rest, finished := v :: s.finished, searches := s.searches + 1 }

/-- The depth-first search with fuel, as a program. The state is the search state, the table of answers
received, and the number of queries used. An answer is asked for at most once at each `(v, S)`; the table makes
that true by construction. -/
def runM (r : ℕ) : ℕ → St V → STbl V → ℕ → DProg V (St V × STbl V × ℕ)
  | 0, s, T, sp => .pure (s, T, sp)
  | k + 1, s, T, sp =>
    match s.stack with
    | [] => .pure (s, T, sp)
    | v :: _ =>
      match T v s.visited with
      | some a => runM r k (stepA a s) T sp
      | none => (lvTry DQ.search v s.visited r).bind fun x =>
          runM r k (stepA x.1 s) (upd T v s.visited x.1) (sp + x.2)

/-- Depth-first search from `root`, with `fuel` steps and `r` attempts per search. -/
def dfsM (r fuel : ℕ) (root : V) : DProg V (St V × STbl V × ℕ) :=
  runM r fuel (St.init.push root none) (fun _ _ => none) 0

open Classical in
/-- A search that answers by the table where it can, and by any right answer elsewhere. -/
noncomputable def searchOf (E : V → V → Prop) (T : STbl V) : V → Finset V → Option V := fun v S =>
  match T v S with
  | some a => a
  | none => if h : ∃ w, E v w ∧ w ∉ S then some h.choose else none

theorem searchOf_of_some {T : STbl V} {v : V} {S : Finset V} {a : Option V} (h : T v S = some a) :
    searchOf E T v S = a := by
  simp [searchOf, h]

theorem isSearch_searchOf {T : STbl V} (hT : TValid E T) : IsSearch E (searchOf E T) := by
  classical
  constructor
  · intro v S w h
    cases hT' : T v S with
    | some a => rw [searchOf_of_some hT'] at h; subst h; exact hT v S _ hT'
    | none =>
      simp only [searchOf, hT'] at h
      split_ifs at h with hex
      · cases h; exact hex.choose_spec
  · intro v S h w hw
    cases hT' : T v S with
    | some a => rw [searchOf_of_some hT'] at h; subst h; exact hT v S _ hT' w hw
    | none =>
      simp only [searchOf, hT'] at h
      split_ifs at h with hex
      by_contra hn
      exact hex ⟨w, hw, hn⟩

theorem step_searchOf {T : STbl V} {s : St V} {v : V} {rest : List V} {a : Option V}
    (hst : s.stack = v :: rest) (h : T v s.visited = some a) : step (searchOf E T) s = stepA a s := by
  rw [step, stepA, hst]
  simp only [searchOf_of_some h]
  cases a <;> rfl

theorem tExt_refl (T : STbl V) : TExt T T := fun _ _ _ h => h

theorem TExt.trans {T T' T'' : STbl V} (h : TExt T T') (h' : TExt T' T'') : TExt T T'' :=
  fun v S a hh => h' v S a (h v S a hh)

theorem tExt_upd {T : STbl V} {v : V} {S : Finset V} (h : T v S = none) (a : Option V) :
    TExt T (upd T v S a) := by
  intro v' S' a' hh
  by_cases hc : v' = v ∧ S' = S
  · obtain ⟨rfl, rfl⟩ := hc
    rw [h] at hh; exact absurd hh (by simp)
  · simp [upd, hc, hh]

theorem upd_self (T : STbl V) (v : V) (S : Finset V) (a : Option V) : upd T v S a v S = some a := by
  simp [upd]

theorem tValid_upd {T : STbl V} (hT : TValid E T) {v : V} {S : Finset V} {a : Option V}
    (ha : SearchOK E v S a) : TValid E (upd T v S a) := by
  intro v' S' a' hh
  by_cases hc : v' = v ∧ S' = S
  · obtain ⟨rfl, rfl⟩ := hc
    simp only [upd, and_self, if_true, Option.some.injEq] at hh
    subst hh; exact ha
  · simp only [upd, hc, if_false] at hh
    exact hT v' S' a' hh

theorem TValid.of_ext {T T' : STbl V} (h : TValid E T') (hx : TExt T T') : TValid E T :=
  fun v S a hh => h v S a (hx v S a hh)

/-- Every possible outcome of the program is the pure depth-first search with the recorded answers, if those
are all right. -/
theorem runM_outs (r : ℕ) (k : ℕ) : ∀ (s : St V) (T : STbl V) (sp : ℕ) (o : St V × STbl V × ℕ),
    Outs (runM r k s T sp) o → TExt T o.2.1 ∧ (TValid E o.2.1 → o.1 = run (searchOf E o.2.1) k s) := by
  induction k with
  | zero =>
    intro s T sp o ho
    simp only [runM] at ho
    cases ho
    exact ⟨tExt_refl _, fun _ => rfl⟩
  | succ k ih =>
    intro s T sp o ho
    simp only [runM] at ho
    cases hst : s.stack with
    | nil =>
      rw [hst] at ho
      simp only at ho
      cases ho
      refine ⟨tExt_refl _, fun _ => ?_⟩
      rw [run, step_nil hst, run_of_nil hst]
    | cons v rest =>
      rw [hst] at ho
      simp only at ho
      cases hT : T v s.visited with
      | some a =>
        rw [hT] at ho
        simp only at ho
        obtain ⟨h1, h2⟩ := ih _ _ _ o ho
        refine ⟨h1, fun hv => ?_⟩
        rw [run, step_searchOf hst (h1 v _ a hT)]
        exact h2 hv
      | none =>
        rw [hT] at ho
        simp only at ho
        obtain ⟨x, hx, ho⟩ := outs_bind.1 ho
        obtain ⟨h1, h2⟩ := ih _ _ _ o ho
        have hext := tExt_upd hT x.1
        refine ⟨hext.trans h1, fun hv => ?_⟩
        rw [run, step_searchOf hst (h1 v _ x.1 (upd_self T v s.visited x.1))]
        exact h2 hv

open Classical in
/-- **Failure probability of the depth-first search program.** With `k` fuel, some recorded answer is wrong with
probability at most `k 3^{-r}`: at most `k` searches are asked, and each fails with probability at most `3^{-r}`. -/
theorem runM_bad (hS : SearchSpec E N C ans) (r k : ℕ) : ∀ (s : St V) (T : STbl V) (sp : ℕ), TValid E T →
    exp ans (runM r k s T sp) (fun o => if TValid E o.2.1 then 0 else 1) ≤ (k : ℝ≥0∞) * (1 / 3) ^ r := by
  induction k with
  | zero =>
    intro s T sp hT
    simp [runM, hT]
  | succ k ih =>
    intro s T sp hT
    simp only [runM]
    cases hst : s.stack with
    | nil => simp [hT]
    | cons v rest =>
      simp only
      cases hTv : T v s.visited with
      | some a =>
        simp only
        refine (ih _ _ _ hT).trans ?_
        gcongr
        simp
      | none =>
        simp only [exp_bind]
        have hbound : ∀ x : Option V × ℕ,
            exp ans (runM r k (stepA x.1 s) (upd T v s.visited x.1) (sp + x.2))
              (fun o => if TValid E o.2.1 then 0 else 1) ≤
            (k : ℝ≥0∞) * (1 / 3) ^ r + (if SearchOK E v s.visited x.1 then 0 else 1) := by
          intro x
          by_cases hx : SearchOK E v s.visited x.1
          · simpa [hx] using ih _ _ _ (tValid_upd hT hx)
          · simp only [hx, if_false]
            refine (exp_le_of_le ans _ (c := 1) fun o => ?_).trans le_add_self
            split_ifs <;> simp
        refine (exp_mono ans _ hbound).trans ?_
        rw [exp_add_const]
        have hl := lvTry_bad hS v s.visited r
        have : (if (unvisitedNbrs E v s.visited).card = 0 then (0 : ℝ≥0∞) else (1 / 3) ^ r) ≤ (1 / 3) ^ r := by
          split_ifs <;> simp
        calc _ ≤ (k : ℝ≥0∞) * (1 / 3) ^ r + (1 / 3) ^ r := add_le_add le_rfl (hl.trans this)
          _ = ((k + 1 : ℕ) : ℝ≥0∞) * (1 / 3) ^ r := by push_cast; ring

theorem charge_nonneg (E : V → V → Prop) (N : V → ℝ) (v : V) (S : Finset V) : 0 ≤ charge E N v S := by
  unfold charge; split_ifs <;> exact Real.sqrt_nonneg _

theorem runCharge_nonneg (E : V → V → Prop) (N : V → ℝ) (f : V → Finset V → Option V) (k : ℕ) :
    ∀ s : St V, 0 ≤ runCharge E N f k s := by
  induction k with
  | zero => intro s; simp [runCharge]
  | succ k ih =>
    intro s
    rw [runCharge]
    refine add_nonneg ?_ (ih _)
    split
    · exact le_rfl
    · exact charge_nonneg _ _ _ _

theorem runCharge_succ_cons (E : V → V → Prop) (N : V → ℝ) (f : V → Finset V → Option V) (k : ℕ) {s : St V}
    {v : V} {rest : List V} (hst : s.stack = v :: rest) :
    runCharge E N f (k + 1) s = charge E N v s.visited + runCharge E N f k (step f s) := by
  rw [runCharge, hst]

open Classical in
/-- **Expected queries of the depth-first search program**, over the outcomes whose recorded answers are all
right. If every pure search that agrees with the answers received has total charge at most `Bq`, then the expected
number of queries used is at most `3 r C Bq`, in addition to the `sp` already used. -/
theorem runM_used (hC : 0 ≤ C) (hS : SearchSpec E N C ans) {r : ℕ} (hr : 1 ≤ r) (k : ℕ) :
    ∀ (s : St V) (T : STbl V) (sp : ℕ) (Bq : ℝ), TValid E T →
      (∀ T', TValid E T' → TExt T T' → runCharge E N (searchOf E T') k s ≤ Bq) →
      exp ans (runM r k s T sp) (fun o => if TValid E o.2.1 then (o.2.2 : ℝ≥0∞) else 0) ≤
        (sp : ℝ≥0∞) + ENNReal.ofReal (3 * r * C * Bq) := by
  induction k with
  | zero =>
    intro s T sp Bq hT _
    simp [runM, hT]
  | succ k ih =>
    intro s T sp Bq hT hB
    simp only [runM]
    cases hst : s.stack with
    | nil => simp [hT]
    | cons v rest =>
      simp only
      have hch := charge_nonneg E N v s.visited
      have hB0 := hB T hT (tExt_refl T)
      rw [runCharge_succ_cons E N _ k hst] at hB0
      have hBq : charge E N v s.visited ≤ Bq := by
        have := runCharge_nonneg E N (searchOf E T) k (step (searchOf E T) s)
        linarith
      cases hTv : T v s.visited with
      | some a =>
        simp only
        refine ih _ _ _ Bq hT fun T' hT' hext => ?_
        have h1 := hB T' hT' hext
        rw [runCharge_succ_cons E N _ k hst, step_searchOf hst (hext v _ a hTv)] at h1
        have := charge_nonneg E N v s.visited
        linarith
      | none =>
        simp only [exp_bind]
        set ch := charge E N v s.visited with hchdef
        have hchild : ∀ x : Option V × ℕ,
            exp ans (runM r k (stepA x.1 s) (upd T v s.visited x.1) (sp + x.2))
              (fun o => if TValid E o.2.1 then (o.2.2 : ℝ≥0∞) else 0) ≤
            ((sp : ℝ≥0∞) + ENNReal.ofReal (3 * r * C * (Bq - ch))) + (x.2 : ℝ≥0∞) := by
          intro x
          by_cases hx : SearchOK E v s.visited x.1
          · have := ih (stepA x.1 s) (upd T v s.visited x.1) (sp + x.2) (Bq - ch) (tValid_upd hT hx) (by
              intro T' hT' hext
              have hext' : TExt T T' := (tExt_upd hTv x.1).trans hext
              have h1 := hB T' hT' hext'
              rw [runCharge_succ_cons E N _ k hst,
                step_searchOf hst (hext v _ x.1 (upd_self T v s.visited x.1))] at h1
              linarith)
            refine this.trans ?_
            push_cast
            refine le_of_eq ?_
            ring
          · have h0 : exp ans (runM r k (stepA x.1 s) (upd T v s.visited x.1) (sp + x.2))
                (fun o : St V × STbl V × ℕ => if TValid E o.2.1 then (o.2.2 : ℝ≥0∞) else 0) = 0 := by
              apply exp_eq_zero_of_outs
              intro o ho
              obtain ⟨hext, -⟩ := runM_outs (E := E) r k _ _ _ o ho
              have : ¬ TValid E o.2.1 := fun hv =>
                hx ((hv.of_ext hext) v s.visited x.1 (upd_self T v s.visited x.1))
              simp [this]
            rw [h0]
            exact bot_le
        refine (exp_mono ans _ hchild).trans ?_
        have hform : (fun x : Option V × ℕ => ((sp : ℝ≥0∞) + ENNReal.ofReal (3 * r * C * (Bq - ch))) + (x.2 : ℝ≥0∞))
            = fun x => ((sp : ℝ≥0∞) + ENNReal.ofReal (3 * r * C * (Bq - ch))) + (x.2 : ℝ≥0∞) := rfl
        rw [exp_add_const]
        have hl := lvTry_charge hC hS v s.visited hr
        calc ((sp : ℝ≥0∞) + ENNReal.ofReal (3 * r * C * (Bq - ch))) +
              exp ans (lvTry DQ.search v s.visited r) (fun x => (x.2 : ℝ≥0∞))
            ≤ ((sp : ℝ≥0∞) + ENNReal.ofReal (3 * r * C * (Bq - ch))) + ENNReal.ofReal (3 * r * C * ch) :=
              add_le_add le_rfl hl
          _ = (sp : ℝ≥0∞) + ENNReal.ofReal (3 * r * C * Bq) := by
              have hr0 : (0 : ℝ) ≤ 3 * r * C := by positivity
              rw [add_assoc, ← ENNReal.ofReal_add (mul_nonneg hr0 (by linarith)) (mul_nonneg hr0 hch)]
              congr 2; ring

/-! ## The semidominator pass as a program -/

/-- The answers of minimum finding, by vertex: the key used and the answer. -/
abbrev MTbl (V : Type) := V → Option ((V → WithTop ℕ) × Option V)

/-- The value of an answer: the key of the vertex found, `⊤` for none. -/
def minVal (key : V → WithTop ℕ) : Option V → WithTop ℕ
  | some i => key i
  | none => ⊤

/-- All recorded answers of minimum finding are right. -/
def MValid (E : V → V → Prop) (M : MTbl V) : Prop := ∀ w k a, M w = some (k, a) → MinOK E w k a

open Classical in
/-- Minimum finding with the answers recorded, which is all that the program can compute from. -/
noncomputable def minRec (M : MTbl V) : V → (V → WithTop ℕ) → WithTop ℕ := fun w key =>
  match M w with
  | some (k, a) => if k = key then minVal key a else ⊤
  | none => ⊤

open Classical in
/-- Minimum finding with the answers recorded, and the true minimum elsewhere. -/
noncomputable def minTrue (E : V → V → Prop) (M : MTbl V) : V → (V → WithTop ℕ) → WithTop ℕ := fun w key =>
  match M w with
  | some (k, a) => if k = key then minVal key a else (Finset.univ.filter fun v => E v w).inf key
  | none => (Finset.univ.filter fun v => E v w).inf key

open Classical in
theorem isMinFind_minTrue {M : MTbl V} (hM : MValid E M) : IsMinFind E (minTrue E M) := by
  constructor
  · intro w f v hv
    have hinf : (Finset.univ.filter fun v => E v w).inf f ≤ f v :=
      Finset.inf_le (by simp [hv])
    simp only [minTrue]
    cases hMw : M w with
    | none => exact hinf
    | some ka =>
      obtain ⟨k, a⟩ := ka
      simp only
      split_ifs with hk
      · subst hk
        rcases hM w k a hMw with ⟨i, rfl, hi, hle⟩ | ⟨rfl, hall⟩
        · exact hle v hv
        · simp [minVal, hall v hv]
      · exact hinf
  · intro w f
    have hinf : (Finset.univ.filter fun v => E v w).inf f = ⊤ ∨
        ∃ v, E v w ∧ (Finset.univ.filter fun v => E v w).inf f = f v := by
      by_cases hne : (Finset.univ.filter fun v => E v w).Nonempty
      · obtain ⟨i, hi, he⟩ := Finset.exists_mem_eq_inf _ hne f
        exact Or.inr ⟨i, by simpa using hi, he⟩
      · rw [Finset.not_nonempty_iff_eq_empty] at hne
        simp [hne]
    simp only [minTrue]
    cases hMw : M w with
    | none => exact hinf
    | some ka =>
      obtain ⟨k, a⟩ := ka
      simp only
      split_ifs with hk
      · subst hk
        rcases hM w k a hMw with ⟨i, rfl, hi, hle⟩ | ⟨rfl, hall⟩
        · exact Or.inr ⟨i, hi, rfl⟩
        · exact Or.inl rfl
      · exact hinf

variable (Cm δ : ℝ) (Nin : V → ℝ)

/-- The semidominator pass over the vertices `ws`, in order. Each vertex costs one minimum finding at its budget
and one check of the entry found. -/
noncomputable def sdomM (T : DfsTree V) :
    List V → (V → WithTop ℕ) → MTbl V → ℕ → DProg V ((V → WithTop ℕ) × MTbl V × ℕ)
  | [], sd, M, sp => .pure (sd, M, sp)
  | w :: ws, sd, M, sp =>
    .query (.minf w (fval T sd w)) fun x =>
      sdomM T ws (Function.update sd w (minVal (fval T sd w) x.1))
        (Function.update M w (some (fval T sd w, x.1))) (sp + (minBudget Cm δ (Nin w) + 1))

theorem sdomM_outs (T : DfsTree V) (ws : List V) : ∀ (sd : V → WithTop ℕ) (M : MTbl V) (sp : ℕ)
    (o : (V → WithTop ℕ) × MTbl V × ℕ), Outs (sdomM Cm δ Nin T ws sd M sp) o →
      (∀ w, w ∉ ws → o.2.1 w = M w) ∧
      o.2.2 = sp + (ws.map fun w => minBudget Cm δ (Nin w) + 1).sum ∧
      (ws.Nodup → ∀ F : V → (V → WithTop ℕ) → WithTop ℕ,
        (∀ w ∈ ws, ∀ k a, o.2.1 w = some (k, a) → F w k = minVal k a) → o.1 = sdomPass F T ws sd) := by
  induction ws with
  | nil =>
    intro sd M sp o ho
    simp only [sdomM] at ho
    cases ho
    simp [sdomPass]
  | cons w ws ih =>
    intro sd M sp o ho
    simp only [sdomM] at ho
    cases ho with
    | query _ _ x _ ho =>
      obtain ⟨h1, h2, h3⟩ := ih _ _ _ o ho
      refine ⟨fun w' hw' => ?_, ?_, fun hnd F hF => ?_⟩
      · rw [List.mem_cons, not_or] at hw'
        rw [h1 w' hw'.2, Function.update_of_ne hw'.1]
      · rw [h2]; simp; ring
      · rw [List.nodup_cons] at hnd
        have hMw : o.2.1 w = some (fval T sd w, x.1) := by
          rw [h1 w hnd.1, Function.update_self]
        have := hF w (List.mem_cons_self) _ _ hMw
        rw [sdomPass, this]
        exact h3 hnd.2 F fun w' hw' => hF w' (List.mem_cons_of_mem _ hw')

open Classical in
/-- Failure probability of the semidominator pass: at most `|ws| δ`. -/
theorem sdomM_bad (hM : MinSpec E δ ans) (T : DfsTree V) (ws : List V) :
    ∀ (sd : V → WithTop ℕ) (M : MTbl V) (sp : ℕ), MValid E M →
      exp ans (sdomM Cm δ Nin T ws sd M sp) (fun o => if MValid E o.2.1 then 0 else 1) ≤
        (ws.length : ℝ≥0∞) * ENNReal.ofReal δ := by
  induction ws with
  | nil =>
    intro sd M sp hV
    simp [sdomM, hV]
  | cons w ws ih =>
    intro sd M sp hV
    simp only [sdomM, exp_query]
    set key := fval T sd w
    have hterm : ∀ x : Option V × ℕ, ans (.minf w key) x * exp ans
        (sdomM Cm δ Nin T ws (Function.update sd w (minVal key x.1))
          (Function.update M w (some (key, x.1))) (sp + (minBudget Cm δ (Nin w) + 1)))
        (fun o => if MValid E o.2.1 then 0 else 1) ≤
        ans (.minf w key) x * ((ws.length : ℝ≥0∞) * ENNReal.ofReal δ +
          (if MinOK E w key x.1 then 0 else 1)) := by
      intro x
      refine mul_le_mul' le_rfl ?_
      by_cases hx : MinOK E w key x.1
      · have hV' : MValid E (Function.update M w (some (key, x.1))) := by
          intro w' k a h
          by_cases hw : w' = w
          · subst hw
            simp only [Function.update_self, Option.some.injEq, Prod.mk.injEq] at h
            obtain ⟨rfl, rfl⟩ := h
            exact hx
          · rw [Function.update_of_ne hw] at h
            exact hV w' k a h
        simpa [hx] using ih _ _ _ hV'
      · simp only [hx, if_false]
        refine (exp_le_of_le ans _ (c := 1) fun o => ?_).trans le_add_self
        split_ifs <;> simp
    refine (ENNReal.tsum_le_tsum hterm).trans ?_
    simp only [mul_add]
    rw [ENNReal.tsum_add, ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
    have hP : ∑' x : Option V × ℕ, ans (.minf w key) x * (if MinOK E w key x.1 then 0 else 1)
        = (ans (.minf w key)).toOuterMeasure {x | ¬ MinOK E w key x.1} := by
      rw [PMF.toOuterMeasure_apply]
      refine tsum_congr fun x => ?_
      by_cases hx : MinOK E w key x.1 <;> simp [hx, Set.indicator]
    rw [hP]
    calc (ws.length : ℝ≥0∞) * ENNReal.ofReal δ + (ans (.minf w key)).toOuterMeasure {x | ¬ MinOK E w key x.1}
        ≤ (ws.length : ℝ≥0∞) * ENNReal.ofReal δ + ENNReal.ofReal δ := add_le_add le_rfl (hM w key)
      _ = ((ws.length + 1 : ℕ) : ℝ≥0∞) * ENNReal.ofReal δ := by push_cast; ring

/-- The immediate dominators from the semidominator table, as the algorithm computes them. -/
noncomputable def idomOfSd (T : DfsTree V) (root : V) (sd : V → WithTop ℕ) : V → Option V :=
  let order := T.order.filter (· ≠ root)
  let d := idomPass T sd order.reverse id
  fun w => if w ∈ order then some (d w) else none

theorem idomOfTree_eq (F : V → (V → WithTop ℕ) → WithTop ℕ) (T : DfsTree V) (root : V) :
    idomOfTree F T root = idomOfSd T root (sdomTable F T root) := rfl

/-- **The dominator program.** A depth-first search from `root` with `fuel` steps and `r` attempts per search,
then the semidominator pass over the tree, then the immediate dominators. The output is the table of immediate
dominators, the number of queries used, and, for the analysis, the tables of answers received. -/
noncomputable def domAug (r fuel : ℕ) (root : V) :
    DProg V ((V → Option V) × ℕ × STbl V × MTbl V) :=
  (dfsM r fuel root).bind fun o =>
    (sdomM Cm δ Nin o.1.tree (o.1.tree.order.filter (· ≠ root)) (fun _ => ⊤) (fun _ => none) o.2.2).bind
      fun p => .pure (idomOfSd o.1.tree root p.1, p.2.2, o.2.1, p.2.1)

theorem dfsM_state {r fuel : ℕ} {root : V} {o : St V × STbl V × ℕ} (ho : Outs (dfsM r fuel root) o)
    (hT : TValid E o.2.1) : o.1 = dfs (searchOf E o.2.1) fuel root := by
  obtain ⟨-, h⟩ := runM_outs (E := E) r fuel _ _ _ o ho
  rw [h hT]
  simp [dfs, visit, St.init]

/-- **Correctness of the dominator program.** Every possible outcome whose recorded answers are right, and
given `2n` fuel, is the table of immediate dominators. -/
theorem domAug_correct {r fuel : ℕ} (hf : 2 * Fintype.card V ≤ fuel) {root : V}
    {o : (V → Option V) × ℕ × STbl V × MTbl V} (ho : Outs (domAug Cm δ Nin r fuel root) o)
    (hT : TValid E o.2.2.1) (hM : MValid E o.2.2.2) : ∀ u w, o.1 w = some u ↔ IsIdom E root u w := by
  simp only [domAug] at ho
  obtain ⟨o1, h1, ho⟩ := outs_bind.1 ho
  obtain ⟨p, hp, ho⟩ := outs_bind.1 ho
  cases ho
  simp only at hT hM ⊢
  have hS := isSearch_searchOf hT
  have hstate := dfsM_state (E := E) h1 hT
  have htree : IsDfsTree E root o1.1.tree := by
    rw [hstate]; exact dfs_isDfsTree hS hf root
  obtain ⟨-, -, h3⟩ := sdomM_outs Cm δ Nin o1.1.tree _ _ _ _ _ hp
  have hnd : (o1.1.tree.order.filter (· ≠ root)).Nodup := htree.calls_nodup
  have hF := isMinFind_minTrue hM
  have hsd := h3 hnd (minTrue E p.2.1) (by
    intro w _ k a hMw
    simp [minTrue, hMw])
  intro u w
  rw [← idomOfTree_spec htree hF u w, idomOfTree_eq]
  show idomOfSd o1.1.tree root p.1 w = some u ↔ idomOfSd o1.1.tree root (sdomTable (minTrue E p.2.1) _ root) w = some u
  rw [hsd]
  rfl

theorem dfsM_tree {r fuel : ℕ} (hf : 2 * Fintype.card V ≤ fuel) {root : V} {o : St V × STbl V × ℕ}
    (ho : Outs (dfsM r fuel root) o) (hT : TValid E o.2.1) : IsDfsTree E root o.1.tree := by
  rw [dfsM_state (E := E) ho hT]
  exact dfs_isDfsTree (isSearch_searchOf hT) hf root

open Classical in
/-- **Failure probability of the dominator program**: some recorded answer is wrong with probability at most
`fuel 3^{-r} + n δ`. -/
theorem domAug_bad (hS : SearchSpec E N C ans) (hMs : MinSpec E δ ans) {r fuel : ℕ}
    (hf : 2 * Fintype.card V ≤ fuel) (root : V) :
    exp ans (domAug Cm δ Nin r fuel root)
      (fun o => if TValid E o.2.2.1 ∧ MValid E o.2.2.2 then 0 else 1) ≤
      (fuel : ℝ≥0∞) * (1 / 3) ^ r + (Fintype.card V : ℝ≥0∞) * ENNReal.ofReal δ := by
  set c : ℝ≥0∞ := (Fintype.card V : ℝ≥0∞) * ENNReal.ofReal δ with hc
  unfold domAug
  rw [exp_bind]
  refine (exp_mono_outs ans _ (g' := fun o1 => c + (if TValid E o1.2.1 then 0 else 1)) ?_).trans ?_
  · intro o1 ho1
    by_cases hT : TValid E o1.2.1
    · simp only [hT, if_true, add_zero]
      rw [exp_bind]
      simp only [exp_pure, hT, true_and]
      have htree := dfsM_tree (E := E) hf ho1 hT
      refine (sdomM_bad Cm δ Nin hMs _ _ _ _ _ (fun w k a h => by simp at h)).trans ?_
      exact mul_le_mul' (by exact_mod_cast minFind_calls_le htree) le_rfl
    · simp only [hT, if_false]
      refine (exp_le_of_le ans _ (c := 1) fun p => ?_).trans le_add_self
      split_ifs <;> simp
  · rw [exp_add_const]
    have := runM_bad hS r fuel (St.init.push root none) (fun _ _ => none) 0 (by intro v S a h; simp at h)
    rw [add_comm]
    exact add_le_add this le_rfl

open Classical in
/-- **Expected queries of the dominator program**, over the outcomes whose recorded answers are all right:
at most `3 r C Bq` for the searches, where `Bq` bounds the charge of every depth-first search, plus `Mp` for
minimum finding, where `Mp` bounds the sum of the budgets over a tree. -/
theorem domAug_cost (hC : 0 ≤ C) (hS : SearchSpec E N C ans) {r fuel : ℕ} (hr : 1 ≤ r)
    (root : V) {Bq Mp : ℝ}
    (hBq : ∀ T', TValid E T' → runCharge E N (searchOf E T') fuel (St.init.push root none) ≤ Bq)
    (hMp : ∀ T : DfsTree V, IsDfsTree E root T →
      ((((T.order.filter (· ≠ root)).map fun w => minBudget Cm δ (Nin w) + 1).sum : ℕ) : ℝ) ≤ Mp)
    (hf : 2 * Fintype.card V ≤ fuel) :
    exp ans (domAug Cm δ Nin r fuel root)
      (fun o => if TValid E o.2.2.1 ∧ MValid E o.2.2.2 then (o.2.1 : ℝ≥0∞) else 0) ≤
      ENNReal.ofReal (3 * r * C * Bq) + ENNReal.ofReal Mp := by
  unfold domAug
  rw [exp_bind]
  refine (exp_mono_outs ans _ (g' := fun o1 => (if TValid E o1.2.1 then (o1.2.2 : ℝ≥0∞) else 0) +
    ENNReal.ofReal Mp) ?_).trans ?_
  · intro o1 ho1
    by_cases hT : TValid E o1.2.1
    · simp only [hT, if_true]
      rw [exp_bind]
      have htree := dfsM_tree (E := E) hf ho1 hT
      refine (exp_mono_outs ans _ (g' := fun _ => (o1.2.2 : ℝ≥0∞) + ENNReal.ofReal Mp) ?_).trans
        (exp_const ans _ _).le
      intro p hp
      simp only [exp_pure, hT, true_and]
      split_ifs
      · obtain ⟨-, h2, -⟩ := sdomM_outs Cm δ Nin o1.1.tree _ _ _ _ _ hp
        rw [h2, Nat.cast_add]
        refine add_le_add le_rfl ?_
        rw [← ENNReal.ofReal_natCast]
        exact ENNReal.ofReal_le_ofReal (hMp _ htree)
      · exact bot_le
    · simp only [hT, ite_false, zero_add]
      rw [exp_bind]
      refine (exp_eq_zero_of_outs ans _ (fun p _ => ?_)).trans_le bot_le
      simp [hT]
  · rw [exp_add ans _ (fun o1 : St V × STbl V × ℕ => if TValid E o1.2.1 then (o1.2.2 : ℝ≥0∞) else 0)
      (fun _ => ENNReal.ofReal Mp), exp_const]
    have := runM_used hC hS hr fuel (St.init.push root none) (fun _ _ => none) 0 Bq
      (by intro v S a h; simp at h) (fun T' hT' _ => hBq T' hT')
    simp only [Nat.cast_zero, zero_add] at this
    exact add_le_add this le_rfl

/-- The dominator program, with its output reduced to the table of immediate dominators and the number of
queries used. -/
noncomputable def domProg (r fuel : ℕ) (root : V) : DProg V ((V → Option V) × ℕ) :=
  (domAug Cm δ Nin r fuel root).bind fun o => .pure (o.1, o.2.1)

open Classical in
/-- **The dominator program succeeds with a bounded number of queries**, in the abstract form. If some recorded
answer is wrong with probability at most `e1`, and the expected number of queries over right outcomes is at most
`Θ e2`, then with probability at least `1 - e1 - e2` the output is the table of immediate dominators and at most
`Θ` queries were used. -/
theorem domProg_prob (hC : 0 ≤ C) (hS : SearchSpec E N C ans) (hMs : MinSpec E δ ans) {r fuel : ℕ}
    (hr : 1 ≤ r) (hf : 2 * Fintype.card V ≤ fuel) (root : V) {Bq Mp Θ : ℝ} {e1 e2 : ℝ≥0∞} (hΘ : 0 < Θ)
    (hBq : ∀ T', TValid E T' → runCharge E N (searchOf E T') fuel (St.init.push root none) ≤ Bq)
    (hMp : ∀ T : DfsTree V, IsDfsTree E root T →
      ((((T.order.filter (· ≠ root)).map fun w => minBudget Cm δ (Nin w) + 1).sum : ℕ) : ℝ) ≤ Mp)
    (he1 : (fuel : ℝ≥0∞) * (1 / 3) ^ r + (Fintype.card V : ℝ≥0∞) * ENNReal.ofReal δ ≤ e1)
    (he2 : ENNReal.ofReal (3 * r * C * Bq) + ENNReal.ofReal Mp ≤ ENNReal.ofReal Θ * e2) :
    exp ans (domProg Cm δ Nin r fuel root)
      (fun o => if (∀ u w, o.1 w = some u ↔ IsIdom E root u w) ∧ (o.2 : ℝ) ≤ Θ then 0 else 1) ≤ e1 + e2 := by
  unfold domProg
  rw [exp_bind]
  simp only [exp_pure]
  set Good : (V → Option V) × ℕ × STbl V × MTbl V → Prop := fun o => TValid E o.2.2.1 ∧ MValid E o.2.2.2 with hGood
  have h1 := domAug_bad Cm δ Nin hS hMs hf root (r := r)
  have h2 := domAug_cost Cm δ Nin hC hS hr root hBq hMp hf (ans := ans)
  have hsplit := exp_mono_outs ans (domAug Cm δ Nin r fuel root)
    (g := fun o => if (∀ u w, o.1 w = some u ↔ IsIdom E root u w) ∧ (o.2.1 : ℝ) ≤ Θ then 0 else 1)
    (g' := fun o => (if Good o then 0 else 1) + (if Good o ∧ ¬ ((o.2.1 : ℝ) ≤ Θ) then 1 else 0)) (by
      intro o ho
      by_cases hg : Good o
      · have hc := domAug_correct Cm δ Nin hf ho hg.1 hg.2
        by_cases hb : (o.2.1 : ℝ) ≤ Θ
        · simp [hc, hb]
        · simp [hg, hb]
      · simp only [hg, if_false]
        split_ifs <;> simp)
  rw [exp_add] at hsplit
  have hbad : exp ans (domAug Cm δ Nin r fuel root) (fun o => if Good o then 0 else 1) ≤ e1 :=
    h1.trans he1
  have hbig : exp ans (domAug Cm δ Nin r fuel root) (fun o => if Good o ∧ ¬ ((o.2.1 : ℝ) ≤ Θ) then 1 else 0) ≤ e2 := by
    have hm : ENNReal.ofReal Θ * exp ans (domAug Cm δ Nin r fuel root)
        (fun o => if Good o ∧ ¬ ((o.2.1 : ℝ) ≤ Θ) then 1 else 0) ≤ ENNReal.ofReal Θ * e2 := by
      rw [← exp_const_mul]
      refine (exp_mono ans _ (g' := fun o => if Good o then (o.2.1 : ℝ≥0∞) else 0) ?_).trans (h2.trans he2)
      intro o
      by_cases hg : Good o
      · by_cases hb : (o.2.1 : ℝ) ≤ Θ
        · simp [hg, hb]
        · have : ENNReal.ofReal Θ ≤ (o.2.1 : ℝ≥0∞) := by
            rw [← ENNReal.ofReal_natCast]
            exact ENNReal.ofReal_le_ofReal (not_le.mp hb).le
          simpa [hg, hb] using this
      · simp [hg]
    exact (ENNReal.mul_le_mul_iff_right (by simpa using hΘ) ENNReal.ofReal_ne_top).1 hm
  exact hsplit.trans (add_le_add hbad hbig)

/-! ## Theorem 2: the explicit bounds -/

/-- The number of attempts per search: `⌈log₃ (24 n)⌉`, so that `3^{-r} ≤ 1/(24 n)`. -/
def rAmp (n : ℕ) : ℕ := Nat.clog 3 (24 * n)

theorem one_le_rAmp {n : ℕ} (hn : 1 ≤ n) : 1 ≤ rAmp n :=
  Nat.clog_pos (by norm_num) (by omega)

theorem pow_ge_rAmp (n : ℕ) : (24 * n : ℝ) ≤ 3 ^ rAmp n := by
  have := Nat.le_pow_clog (b := 3) (by norm_num) (24 * n)
  exact_mod_cast this

theorem error_budget {n : ℕ} (hn : 1 ≤ n) :
    ((2 * n : ℕ) : ℝ≥0∞) * (1 / 3) ^ rAmp n + (n : ℝ≥0∞) * ENNReal.ofReal (1 / (12 * n)) ≤ 1 / 6 := by
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have h13 : (1 / 3 : ℝ≥0∞) = ENNReal.ofReal (1 / 3) := by
    rw [ENNReal.ofReal_div_of_pos (by norm_num)]; simp
  have h16 : (1 / 6 : ℝ≥0∞) = ENNReal.ofReal (1 / 6) := by
    rw [ENNReal.ofReal_div_of_pos (by norm_num)]; simp
  rw [h13, h16, ← ENNReal.ofReal_pow (by norm_num), ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_natCast,
    ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  have h3 := pow_ge_rAmp n
  have hp : (0 : ℝ) < 3 ^ rAmp n := by positivity
  have : (1 / 3 : ℝ) ^ rAmp n ≤ 1 / (24 * n) := by
    rw [one_div, inv_pow, ← one_div]
    exact one_div_le_one_div_of_le (by positivity) h3
  push_cast
  calc 2 * (n : ℝ) * (1 / 3) ^ rAmp n + n * (1 / (12 * n)) ≤ 2 * n * (1 / (24 * n)) + n * (1 / (12 * n)) := by
        gcongr
    _ = 1 / 6 := by field_simp; norm_num

theorem budget_sum_le (hCm : 0 ≤ Cm) (hδ : 0 < δ) (hδ1 : δ ≤ 1) (l : List V) :
    (((l.map fun w => minBudget Cm δ (Nin w) + 1).sum : ℕ) : ℝ) ≤
      Cm * (1 + Real.log (1 / δ)) * (l.map fun w => Real.sqrt (Nin w)).sum + 2 * l.length := by
  have hL : 0 ≤ Real.log (1 / δ) := Real.log_nonneg (by rw [le_div_iff₀ hδ]; simpa using hδ1)
  induction l with
  | nil => simp
  | cons w l ih =>
    simp only [List.map_cons, List.sum_cons, Nat.cast_add, Nat.cast_one, List.length_cons]
    have hx : 0 ≤ Cm * Real.sqrt (Nin w) * (1 + Real.log (1 / δ)) := by positivity
    have hmb : ((minBudget Cm δ (Nin w) : ℕ) : ℝ) < Cm * Real.sqrt (Nin w) * (1 + Real.log (1 / δ)) + 1 :=
      Nat.ceil_lt_add_one hx
    nlinarith [hmb, ih]

theorem one_sixth_add : (1 / 6 : ℝ≥0∞) + 1 / 6 = 1 / 3 := by
  have h6 : (1 / 6 : ℝ≥0∞) = ENNReal.ofReal (1 / 6) := by
    rw [ENNReal.ofReal_div_of_pos (by norm_num)]; simp
  have h3 : (1 / 3 : ℝ≥0∞) = ENNReal.ofReal (1 / 3) := by
    rw [ENNReal.ofReal_div_of_pos (by norm_num)]; simp
  rw [h6, h3, ← ENNReal.ofReal_add (by norm_num) (by norm_num)]
  congr 1; norm_num

open Classical in
/-- The dominator program with the parameters of Theorem 2, in abstract bounds `Bq` for the charge of a
depth-first search and `Mp` for the budgets of minimum finding. With probability at least `2/3` the output is
the table of immediate dominators and at most `6 (3 r C Bq + Mp + 1)` queries were used. -/
theorem domProg_main (hC : 0 ≤ C) {n : ℕ} (hn : n = Fintype.card V) (hn1 : 1 ≤ n) (root : V)
    (hS : SearchSpec E N C ans) (hMs : MinSpec E (1 / (12 * n)) ans) {Bq Mp : ℝ}
    (hBq0 : 0 ≤ Bq) (hMp0 : 0 ≤ Mp)
    (hBq : ∀ T', TValid E T' → runCharge E N (searchOf E T') (2 * n) (St.init.push root none) ≤ Bq)
    (hMp : ∀ T : DfsTree V, IsDfsTree E root T →
      ((((T.order.filter (· ≠ root)).map fun w => minBudget Cm (1 / (12 * n)) (Nin w) + 1).sum : ℕ) : ℝ) ≤ Mp) :
    exp ans (domProg Cm (1 / (12 * n)) Nin (rAmp n) (2 * n) root)
      (fun o => if (∀ u w, o.1 w = some u ↔ IsIdom E root u w) ∧
        (o.2 : ℝ) ≤ 6 * (3 * (rAmp n : ℝ) * C * Bq + Mp + 1) then 0 else 1) ≤ 1 / 3 := by
  subst hn
  have hr := one_le_rAmp hn1
  have hr' : (0 : ℝ) ≤ rAmp (Fintype.card V) := by positivity
  have hA : 0 < 3 * (rAmp (Fintype.card V) : ℝ) * C * Bq + Mp + 1 := by positivity
  have h := domProg_prob Cm (1 / (12 * (Fintype.card V : ℝ))) Nin hC hS hMs hr (fuel := 2 * Fintype.card V)
    (le_refl _) root (Bq := Bq) (Mp := Mp) (Θ := 6 * (3 * (rAmp (Fintype.card V) : ℝ) * C * Bq + Mp + 1))
    (e1 := 1 / 6) (e2 := 1 / 6) (by positivity) hBq hMp (error_budget hn1) (by
      have h6 : (1 / 6 : ℝ≥0∞) = ENNReal.ofReal (1 / 6) := by
        rw [ENNReal.ofReal_div_of_pos (by norm_num)]; simp
      rw [h6, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (by positivity) hMp0]
      exact ENNReal.ofReal_le_ofReal (by nlinarith))
  rwa [one_sixth_add] at h

theorem inv_start (root : V) : Inv E (St.init.push root none : St V) :=
  Inv.push_root Inv.init rfl (by simp [St.init])

/-- The bound on the number of queries in Theorem 2, array model. -/
noncomputable def thetaArray (E : V → V → Prop) (Cs Cm : ℝ) : ℝ :=
  6 * (3 * (rAmp (Fintype.card V) : ℝ) * Cs * (3 * Real.sqrt (2 * Fintype.card V * edgeCount E)) +
    (Cm * (1 + Real.log (12 * Fintype.card V)) * Real.sqrt (Fintype.card V * edgeCount E) +
      2 * Fintype.card V) + 1)

open Classical in
/-- **Theorem 2, array model, upper bound.** The program `domProg` reads the hidden digraph only through quantum
search over out-lists and minimum finding over in-lists, whose answers meet `SearchSpec` and `MinSpec`. With
probability at least `2/3` it outputs the immediate dominator of every vertex, and it makes at most
`6 (9 r Cs √(2nm) + Cm (1 + log (12n)) √(nm) + 2n + 1)` queries, where `r = ⌈log₃ (24 n)⌉`. That is
`O(√(nm) log n)`. -/
theorem theorem2_array (hn1 : 1 ≤ Fintype.card V) (root : V) {Cs Cm : ℝ} (hCs : 0 ≤ Cs) (hCm : 0 ≤ Cm)
    (hS : SearchSpec E (fun v => (outDeg E v : ℝ)) Cs ans)
    (hMs : MinSpec E (1 / (12 * (Fintype.card V : ℝ))) ans) :
    exp ans (domProg Cm (1 / (12 * (Fintype.card V : ℝ))) (fun w => (inDeg E w : ℝ)) (rAmp (Fintype.card V))
        (2 * Fintype.card V) root)
      (fun o => if (∀ u w, o.1 w = some u ↔ IsIdom E root u w) ∧ (o.2 : ℝ) ≤ thetaArray E Cs Cm then 0 else 1)
      ≤ 1 / 3 := by
  have hn' : (1 : ℝ) ≤ Fintype.card V := by exact_mod_cast hn1
  have hδ : (0 : ℝ) < 1 / (12 * (Fintype.card V : ℝ)) := by positivity
  have hδ1 : 1 / (12 * (Fintype.card V : ℝ)) ≤ 1 := by
    rw [div_le_one (by positivity)]; linarith
  have hlog : 0 ≤ Real.log (12 * (Fintype.card V : ℝ)) := Real.log_nonneg (by linarith)
  exact domProg_main (Cm := Cm) (Nin := fun w => (inDeg E w : ℝ)) hCs rfl hn1 root hS hMs
    (Bq := 3 * Real.sqrt (2 * Fintype.card V * edgeCount E))
    (Mp := Cm * (1 + Real.log (12 * Fintype.card V)) * Real.sqrt (Fintype.card V * edgeCount E) +
      2 * Fintype.card V) (by positivity) (by positivity)
    (fun T' hT' => dfs_charge_array (isSearch_searchOf hT') _ _ (inv_start root))
    (fun T hT => by
      refine (budget_sum_le Cm _ (fun w => (inDeg E w : ℝ)) hCm hδ hδ1 _).trans ?_
      have h1 := minFind_charge_le hT
      have h2 : (((T.order.filter (· ≠ root)).length : ℕ) : ℝ) ≤ Fintype.card V := by
        exact_mod_cast minFind_calls_le hT
      rw [one_div_one_div]
      have hL : 0 ≤ Cm * (1 + Real.log (12 * (Fintype.card V : ℝ))) := by positivity
      nlinarith [mul_le_mul_of_nonneg_left h1 hL])

/-- The bound on the number of queries in Theorem 2, matrix model. -/
noncomputable def thetaMatrix (V : Type) [Fintype V] (Cs Cm : ℝ) : ℝ :=
  6 * (3 * (rAmp (Fintype.card V) : ℝ) * Cs * (3 * Real.sqrt (2 * Fintype.card V * (Fintype.card V : ℝ) ^ 2)) +
    ((Fintype.card V : ℝ) * (Cm * (1 + Real.log (12 * Fintype.card V)) * Real.sqrt (Fintype.card V) + 2)) + 1)

open Classical in
/-- **Theorem 2, matrix model, upper bound.** The same program, with searches and minimum finding over `n`
entries. With probability at least `2/3` it outputs the immediate dominator of every vertex, and it makes at
most `6 (9 r Cs √(2 n³) + n (Cm (1 + log (12n)) √n + 2) + 1)` queries, where `r = ⌈log₃ (24 n)⌉`. That is
`O(n^{3/2} log n)`. -/
theorem theorem2_matrix (hn1 : 1 ≤ Fintype.card V) (root : V) {Cs Cm : ℝ} (hCs : 0 ≤ Cs) (hCm : 0 ≤ Cm)
    (hS : SearchSpec E (fun _ => (Fintype.card V : ℝ)) Cs ans)
    (hMs : MinSpec E (1 / (12 * (Fintype.card V : ℝ))) ans) :
    exp ans (domProg Cm (1 / (12 * (Fintype.card V : ℝ))) (fun _ => (Fintype.card V : ℝ))
        (rAmp (Fintype.card V)) (2 * Fintype.card V) root)
      (fun o => if (∀ u w, o.1 w = some u ↔ IsIdom E root u w) ∧ (o.2 : ℝ) ≤ thetaMatrix V Cs Cm then 0 else 1)
      ≤ 1 / 3 := by
  have hn' : (1 : ℝ) ≤ Fintype.card V := by exact_mod_cast hn1
  have hδ : (0 : ℝ) < 1 / (12 * (Fintype.card V : ℝ)) := by positivity
  have hδ1 : 1 / (12 * (Fintype.card V : ℝ)) ≤ 1 := by
    rw [div_le_one (by positivity)]; linarith
  have hlog : 0 ≤ Real.log (12 * (Fintype.card V : ℝ)) := Real.log_nonneg (by linarith)
  exact domProg_main (Cm := Cm) (Nin := fun _ => (Fintype.card V : ℝ)) hCs rfl hn1 root hS hMs
    (Bq := 3 * Real.sqrt (2 * Fintype.card V * (Fintype.card V : ℝ) ^ 2))
    (Mp := (Fintype.card V : ℝ) * (Cm * (1 + Real.log (12 * Fintype.card V)) * Real.sqrt (Fintype.card V) + 2))
    (by positivity) (by positivity)
    (fun T' hT' => dfs_charge_matrix (isSearch_searchOf hT') _ _ (inv_start root))
    (fun T hT => by
      refine (budget_sum_le Cm _ (fun _ => (Fintype.card V : ℝ)) hCm hδ hδ1 _).trans ?_
      have h2 : (((T.order.filter (· ≠ root)).length : ℕ) : ℝ) ≤ Fintype.card V := by
        exact_mod_cast minFind_calls_le hT
      have h1 : ((T.order.filter (· ≠ root)).map fun _ => Real.sqrt (Fintype.card V : ℝ)).sum ≤
          (Fintype.card V : ℝ) * Real.sqrt (Fintype.card V) := by
        rw [List.map_const', List.sum_replicate, nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right h2 (Real.sqrt_nonneg _)
      rw [one_div_one_div]
      have hL : 0 ≤ Cm * (1 + Real.log (12 * (Fintype.card V : ℝ))) := by positivity
      nlinarith [mul_le_mul_of_nonneg_left h1 hL])

/-! ## Theorem 1 and Lemma 1: the depth-first search alone -/

/-- The depth-first search program, with output the final state and the number of queries used. -/
def dfsProg (r fuel : ℕ) (root : V) : DProg V (St V × ℕ) :=
  (dfsM r fuel root).bind fun o => .pure (o.1, o.2.2)

/-- What a depth-first search from `root` delivers: a depth-first tree of the reachable vertices, using at most
`2n` searches. -/
def DfsGood (E : V → V → Prop) (root : V) (s : St V) : Prop :=
  IsDfsTree E root s.tree ∧ (∀ x, x ∈ s.visited ↔ Reach E root x) ∧ s.searches ≤ 2 * Fintype.card V

open Classical in
/-- **Lemma 1 and the search part of Theorem 1, abstract form.** -/
theorem dfsProg_main (hC : 0 ≤ C) {n : ℕ} (hn : n = Fintype.card V) (hn1 : 1 ≤ n) (root : V)
    (hS : SearchSpec E N C ans) {Bq : ℝ} (hBq0 : 0 ≤ Bq)
    (hBq : ∀ T', TValid E T' → runCharge E N (searchOf E T') (2 * n) (St.init.push root none) ≤ Bq) :
    exp ans (dfsProg (rAmp n) (2 * n) root)
      (fun o => if DfsGood E root o.1 ∧ (o.2 : ℝ) ≤ 6 * (3 * (rAmp n : ℝ) * C * Bq + 1) then 0 else 1)
      ≤ 1 / 3 := by
  subst hn
  have hr := one_le_rAmp hn1
  have hr' : (0 : ℝ) ≤ rAmp (Fintype.card V) := by positivity
  set Θ : ℝ := 6 * (3 * (rAmp (Fintype.card V) : ℝ) * C * Bq + 1) with hΘ
  have hΘ0 : 0 < Θ := by positivity
  unfold dfsProg
  rw [exp_bind]
  simp only [exp_pure]
  set Good : St V × STbl V × ℕ → Prop := fun o => TValid E o.2.1 with hGood
  have hbad := runM_bad hS (rAmp (Fintype.card V)) (2 * Fintype.card V) (St.init.push root none)
    (fun _ _ => none) 0 (by intro v S a h; simp at h)
  have hbad' : exp ans (dfsM (rAmp (Fintype.card V)) (2 * Fintype.card V) root)
      (fun o => if Good o then 0 else 1) ≤ 1 / 6 :=
    hbad.trans (le_trans (by
      have : ((2 * Fintype.card V : ℕ) : ℝ≥0∞) * (1 / 3) ^ rAmp (Fintype.card V) ≤
        ((2 * Fintype.card V : ℕ) : ℝ≥0∞) * (1 / 3) ^ rAmp (Fintype.card V) +
          (Fintype.card V : ℝ≥0∞) * ENNReal.ofReal (1 / (12 * (Fintype.card V : ℝ))) := le_self_add
      exact this) (error_budget hn1))
  have hcost := runM_used hC hS hr (2 * Fintype.card V) (St.init.push root none) (fun _ _ => none) 0 Bq
    (by intro v S a h; simp at h) (fun T' hT' _ => hBq T' hT')
  simp only [Nat.cast_zero, zero_add] at hcost
  have hsplit := exp_mono_outs ans (dfsM (rAmp (Fintype.card V)) (2 * Fintype.card V) root)
    (g := fun o => if DfsGood E root o.1 ∧ (o.2.2 : ℝ) ≤ Θ then 0 else 1)
    (g' := fun o => (if Good o then 0 else 1) + (if Good o ∧ ¬ ((o.2.2 : ℝ) ≤ Θ) then 1 else 0)) (by
      intro o ho
      by_cases hg : Good o
      · have hs := dfsM_state (E := E) ho hg
        have hsearch := isSearch_searchOf hg
        have hf : 2 * Fintype.card V ≤ 2 * Fintype.card V := le_rfl
        have hgood : DfsGood E root o.1 := by
          rw [hs]
          exact ⟨dfs_isDfsTree hsearch hf root, fun x => by rw [dfs_visited_iff hsearch hf root x],
            dfs_searches_le hsearch _ root⟩
        by_cases hb : (o.2.2 : ℝ) ≤ Θ
        · simp [hgood, hb]
        · simp [hg, hb]
      · simp only [hg, if_false]
        split_ifs <;> simp)
  rw [exp_add] at hsplit
  have hbig : exp ans (dfsM (rAmp (Fintype.card V)) (2 * Fintype.card V) root)
      (fun o => if Good o ∧ ¬ ((o.2.2 : ℝ) ≤ Θ) then 1 else 0) ≤ 1 / 6 := by
    have hm : ENNReal.ofReal Θ * exp ans (dfsM (rAmp (Fintype.card V)) (2 * Fintype.card V) root)
        (fun o => if Good o ∧ ¬ ((o.2.2 : ℝ) ≤ Θ) then 1 else 0) ≤ ENNReal.ofReal Θ * (1 / 6) := by
      rw [← exp_const_mul]
      refine (exp_mono ans _ (g' := fun o => if Good o then (o.2.2 : ℝ≥0∞) else 0) ?_).trans
        (hcost.trans ?_)
      · intro o
        by_cases hg : Good o
        · by_cases hb : (o.2.2 : ℝ) ≤ Θ
          · simp [hg, hb]
          · have : ENNReal.ofReal Θ ≤ (o.2.2 : ℝ≥0∞) := by
              rw [← ENNReal.ofReal_natCast]
              exact ENNReal.ofReal_le_ofReal (not_le.mp hb).le
            simpa [hg, hb] using this
        · simp [hg]
      · have h6 : (1 / 6 : ℝ≥0∞) = ENNReal.ofReal (1 / 6) := by
          rw [ENNReal.ofReal_div_of_pos (by norm_num)]; simp
        rw [h6, ← ENNReal.ofReal_mul (by positivity)]
        refine ENNReal.ofReal_le_ofReal ?_
        rw [hΘ]; nlinarith
    exact (ENNReal.mul_le_mul_iff_right (by simpa using hΘ0) ENNReal.ofReal_ne_top).1 hm
  rw [← one_sixth_add]
  exact hsplit.trans (add_le_add hbad' hbig)

/-- The bound on the number of queries in Lemma 1, array model. -/
noncomputable def thetaDfsArray (E : V → V → Prop) (Cs : ℝ) : ℝ :=
  6 * (3 * (rAmp (Fintype.card V) : ℝ) * Cs * (3 * Real.sqrt (2 * Fintype.card V * edgeCount E)) + 1)

/-- The bound on the number of queries in Lemma 1, matrix model. -/
noncomputable def thetaDfsMatrix (V : Type) [Fintype V] (Cs : ℝ) : ℝ :=
  6 * (3 * (rAmp (Fintype.card V) : ℝ) * Cs * (3 * Real.sqrt (2 * Fintype.card V * (Fintype.card V : ℝ) ^ 2)) + 1)

open Classical in
/-- **Lemma 1, array model** (also the search part of Theorem 1). The depth-first search program, with at most
`6 (9 r Cs √(2nm) + 1)` queries, `r = ⌈log₃ (24 n)⌉`, produces a depth-first tree of the vertices reachable from
`root`, with probability at least `2/3`. That is `O(√(nm) log n)`. -/
theorem lemma1_array_program (hn1 : 1 ≤ Fintype.card V) (root : V) {Cs : ℝ} (hCs : 0 ≤ Cs)
    (hS : SearchSpec E (fun v => (outDeg E v : ℝ)) Cs ans) :
    exp ans (dfsProg (rAmp (Fintype.card V)) (2 * Fintype.card V) root)
      (fun o => if DfsGood E root o.1 ∧ (o.2 : ℝ) ≤ thetaDfsArray E Cs then 0 else 1) ≤ 1 / 3 :=
  dfsProg_main hCs rfl hn1 root hS (Bq := 3 * Real.sqrt (2 * Fintype.card V * edgeCount E)) (by positivity)
    (fun T' hT' => dfs_charge_array (isSearch_searchOf hT') _ _ (inv_start root))

open Classical in
/-- **Lemma 1, matrix model.** At most `6 (9 r Cs √(2 n³) + 1)` queries, that is `O(n^{3/2} log n)`. -/
theorem lemma1_matrix_program (hn1 : 1 ≤ Fintype.card V) (root : V) {Cs : ℝ} (hCs : 0 ≤ Cs)
    (hS : SearchSpec E (fun _ => (Fintype.card V : ℝ)) Cs ans) :
    exp ans (dfsProg (rAmp (Fintype.card V)) (2 * Fintype.card V) root)
      (fun o => if DfsGood E root o.1 ∧ (o.2 : ℝ) ≤ thetaDfsMatrix V Cs then 0 else 1) ≤ 1 / 3 :=
  dfsProg_main hCs rfl hn1 root hS (Bq := 3 * Real.sqrt (2 * Fintype.card V * (Fintype.card V : ℝ) ^ 2))
    (by positivity) (fun T' hT' => dfs_charge_matrix (isSearch_searchOf hT') _ _ (inv_start root))

/-! ## Theorem 3: the bridge test as a program -/

/-- `v` is an ancestor of `w` in the tree whose parent table is `id`. -/
def DomAnc (id : V → Option V) (v w : V) : Prop := Relation.ReflTransGen (fun a b => id b = some a) v w

open Classical in
/-- The in-neighbours of `v` that show that the edge from its immediate dominator is no bridge: reachable, not
the immediate dominator, and not dominated by `v`, read off the tree of immediate dominators `id`. -/
noncomputable def badSet (root : V) (id : V → Option V) (v : V) : Finset V :=
  Finset.univ.filter fun w => (w = root ∨ id w ≠ none) ∧ id v ≠ some w ∧ ¬ DomAnc id v w

/-- The excluded set of the in-search at `v`. -/
noncomputable def okSet (root : V) (id : V → Option V) (v : V) : Finset V := (badSet root id v)ᶜ

open Classical in
/-- The vertices that are reachable from the root and are not the root. -/
noncomputable def bridgeList (id : V → Option V) : List V :=
  (Finset.univ.filter fun v => id v ≠ none).toList

open Classical in
/-- The bridge test over the vertices `vs`: for each, one amplified in-search for a witness. If none is found,
the edge from the immediate dominator is a bridge. The tables record the bridges and the answers. -/
noncomputable def bridgeM (r : ℕ) (root : V) (id : V → Option V) :
    List V → (V → Option V) → (V → Option (Option V)) → ℕ →
      DProg V ((V → Option V) × (V → Option (Option V)) × ℕ)
  | [], br, ba, sp => .pure (br, ba, sp)
  | v :: vs, br, ba, sp => (lvTry DQ.isearch v (okSet root id v) r).bind fun x =>
      bridgeM r root id vs (if x.1 = none then Function.update br v (id v) else br)
        (Function.update ba v (some x.1)) (sp + x.2)

/-- All recorded answers of the in-searches are right. -/
def BValid (E : V → V → Prop) (root : V) (id : V → Option V) (ba : V → Option (Option V)) : Prop :=
  ∀ v a, ba v = some a → SearchOK (fun x y => E y x) v (okSet root id v) a

open Classical in
theorem bridgeM_outs (r : ℕ) (root : V) (id : V → Option V) (vs : List V) :
    ∀ (br : V → Option V) (ba : V → Option (Option V)) (sp : ℕ)
      (o : (V → Option V) × (V → Option (Option V)) × ℕ), Outs (bridgeM r root id vs br ba sp) o →
      (∀ v, v ∉ vs → o.1 v = br v ∧ o.2.1 v = ba v) ∧
      (vs.Nodup → ∀ v ∈ vs, ∃ a, o.2.1 v = some a ∧ o.1 v = if a = none then id v else br v) := by
  induction vs with
  | nil =>
    intro br ba sp o ho
    simp only [bridgeM] at ho
    cases ho
    simp
  | cons w vs ih =>
    intro br ba sp o ho
    simp only [bridgeM] at ho
    obtain ⟨x, -, ho⟩ := outs_bind.1 ho
    obtain ⟨h1, h2⟩ := ih _ _ _ o ho
    refine ⟨fun v hv => ?_, fun hnd v hv => ?_⟩
    · rw [List.mem_cons, not_or] at hv
      obtain ⟨a, b⟩ := h1 v hv.2
      rw [a, b, Function.update_of_ne hv.1]
      refine ⟨?_, rfl⟩
      split_ifs
      · rw [Function.update_of_ne hv.1]
      · rfl
    · rw [List.nodup_cons] at hnd
      rcases List.mem_cons.1 hv with rfl | hv'
      · obtain ⟨a, b⟩ := h1 v hnd.1
        refine ⟨x.1, ?_, ?_⟩
        · rw [b, Function.update_self]
        · rw [a]
          split_ifs with h
          · rw [Function.update_self]
          · rfl
      · obtain ⟨a, ha, hb⟩ := h2 hnd.2 v hv'
        have hvw : v ≠ w := fun h => hnd.1 (h ▸ hv')
        refine ⟨a, ha, ?_⟩
        rw [hb]
        by_cases h : a = none
        · simp [h]
        · simp only [h, if_false]
          split_ifs
          · rw [Function.update_of_ne hvw]
          · rfl

open Classical in
theorem charge_le_sqrt (E : V → V → Prop) (N : V → ℝ) (hN : ∀ v, 0 ≤ N v) (v : V) (S : Finset V) :
    charge E N v S ≤ Real.sqrt (N v) := by
  unfold charge
  split_ifs with h
  · exact le_rfl
  · refine Real.sqrt_le_sqrt ?_
    have : (1 : ℝ) ≤ (unvisitedNbrs E v S).card := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr h
    exact div_le_self (hN v) this

open Classical in
/-- Failure probability of the bridge test: at most `|vs| 3^{-r}`. -/
theorem bridgeM_bad {E' : V → V → Prop} (hS : SearchSpecQ DQ.isearch E' N C ans) (r : ℕ) (root : V)
    (id : V → Option V) (hE : E' = fun x y => E y x) (vs : List V) :
    ∀ (br : V → Option V) (ba : V → Option (Option V)) (sp : ℕ), BValid E root id ba →
      exp ans (bridgeM r root id vs br ba sp) (fun o => if BValid E root id o.2.1 then 0 else 1) ≤
        (vs.length : ℝ≥0∞) * (1 / 3) ^ r := by
  subst hE
  induction vs with
  | nil =>
    intro br ba sp hV
    simp [bridgeM, hV]
  | cons w vs ih =>
    intro br ba sp hV
    simp only [bridgeM, exp_bind]
    have hbound : ∀ x : Option V × ℕ,
        exp ans (bridgeM r root id vs (if x.1 = none then Function.update br w (id w) else br)
          (Function.update ba w (some x.1)) (sp + x.2)) (fun o => if BValid E root id o.2.1 then 0 else 1) ≤
        (vs.length : ℝ≥0∞) * (1 / 3) ^ r + (if SearchOK (fun a b => E b a) w (okSet root id w) x.1 then 0 else 1) := by
      intro x
      by_cases hx : SearchOK (fun a b => E b a) w (okSet root id w) x.1
      · have hV' : BValid E root id (Function.update ba w (some x.1)) := by
          intro v a h
          by_cases hw : v = w
          · subst hw
            simp only [Function.update_self, Option.some.injEq] at h
            subst h; exact hx
          · rw [Function.update_of_ne hw] at h
            exact hV v a h
        simpa [hx] using ih _ _ _ hV'
      · simp only [hx, if_false]
        refine (exp_le_of_le ans _ (c := 1) fun o => ?_).trans le_add_self
        split_ifs <;> simp
    refine (exp_mono ans _ hbound).trans ?_
    rw [exp_add_const]
    have hl := lvTry_bad hS w (okSet root id w) r
    have : (if (unvisitedNbrs (fun a b => E b a) w (okSet root id w)).card = 0 then (0 : ℝ≥0∞) else (1 / 3) ^ r)
        ≤ (1 / 3) ^ r := by split_ifs <;> simp
    calc _ ≤ (vs.length : ℝ≥0∞) * (1 / 3) ^ r + (1 / 3) ^ r := add_le_add le_rfl (hl.trans this)
      _ = ((vs.length + 1 : ℕ) : ℝ≥0∞) * (1 / 3) ^ r := by push_cast; ring

open Classical in
/-- Expected queries of the bridge test: the sum of the charges of its in-searches. -/
theorem bridgeM_used {E' : V → V → Prop} (hC : 0 ≤ C) (hN : ∀ v, 0 ≤ N v)
    (hS : SearchSpecQ DQ.isearch E' N C ans) {r : ℕ} (hr : 1 ≤ r) (root : V) (id : V → Option V)
    (vs : List V) : ∀ (br : V → Option V) (ba : V → Option (Option V)) (sp : ℕ),
      exp ans (bridgeM r root id vs br ba sp) (fun o => (o.2.2 : ℝ≥0∞)) ≤
        (sp : ℝ≥0∞) + ENNReal.ofReal (3 * r * C * (vs.map fun v => Real.sqrt (N v)).sum) := by
  induction vs with
  | nil =>
    intro br ba sp
    simp [bridgeM]
  | cons w vs ih =>
    intro br ba sp
    simp only [bridgeM, exp_bind]
    set Sq := (vs.map fun v => Real.sqrt (N v)).sum with hSq
    have hSq0 : 0 ≤ Sq := List.sum_nonneg fun x hx => by
      obtain ⟨v, -, rfl⟩ := List.mem_map.1 hx
      exact Real.sqrt_nonneg _
    have hr0 : (0 : ℝ) ≤ 3 * r * C := by positivity
    have hchild : ∀ x : Option V × ℕ,
        exp ans (bridgeM r root id vs (if x.1 = none then Function.update br w (id w) else br)
          (Function.update ba w (some x.1)) (sp + x.2)) (fun o => (o.2.2 : ℝ≥0∞)) ≤
        ((sp : ℝ≥0∞) + ENNReal.ofReal (3 * r * C * Sq)) + (x.2 : ℝ≥0∞) := by
      intro x
      refine (ih _ _ _).trans ?_
      push_cast
      refine le_of_eq ?_
      ring
    refine (exp_mono ans _ hchild).trans ?_
    rw [exp_add_const]
    have hl := lvTry_charge hC hS w (okSet root id w) hr
    calc ((sp : ℝ≥0∞) + ENNReal.ofReal (3 * r * C * Sq)) +
          exp ans (lvTry DQ.isearch w (okSet root id w) r) (fun x => (x.2 : ℝ≥0∞))
        ≤ ((sp : ℝ≥0∞) + ENNReal.ofReal (3 * r * C * Sq)) +
            ENNReal.ofReal (3 * r * C * Real.sqrt (N w)) :=
          add_le_add le_rfl (hl.trans (ENNReal.ofReal_le_ofReal (by
            have := charge_le_sqrt E' N hN w (okSet root id w)
            nlinarith)))
      _ = (sp : ℝ≥0∞) + ENNReal.ofReal (3 * r * C * (Real.sqrt (N w) + Sq)) := by
          rw [add_assoc, ← ENNReal.ofReal_add (by positivity) (by positivity)]
          congr 2; ring
      _ = _ := by simp [hSq]

section BridgeCorrect

variable {root : V} {id : V → Option V} {T : DfsTree V}

theorem dominates_of_domAnc (hid : ∀ u w, id w = some u ↔ IsIdom E root u w) {v w : V}
    (h : DomAnc id v w) : Dominates E root v w := by
  induction h with
  | refl => exact Dominates.refl _ _
  | tail _ hstep ih => exact ih.trans ((hid _ _).1 hstep).2.2.1

theorem domAnc_of_dominates (hid : ∀ u w, id w = some u ↔ IsIdom E root u w) (htree : IsDfsTree E root T)
    (w : V) (hw : Reach E root w) (v : V) (hv : Dominates E root v w) : DomAnc id v w := by
  induction' hpre : T.pre w using Nat.strong_induction_on with k ih generalizing w v
  by_cases hwr : w = root
  · subst hwr
    have : v = w := by simpa using hv (Walk.nil w)
    rw [this]; exact Relation.ReflTransGen.refl
  · obtain ⟨u, hu⟩ := exists_idom hw hwr
    by_cases hvw : v = w
    · rw [hvw]; exact Relation.ReflTransGen.refl
    · have hvu : Dominates E root v u := hu.2.2.2 v hvw hv
      have hur : Reach E root u := Dominates.reach hw hu.2.2.1
      have hanc := htree.anc_le hw (htree.anc_of_dominates hw hu.2.2.1)
      have hlt : T.pre u < T.pre w := hanc.2.1 hu.2.1
      exact (ih _ (hpre ▸ hlt) u hur v hvu rfl).tail ((hid u w).2 hu)

theorem id_ne_none_iff (hid : ∀ u w, id w = some u ↔ IsIdom E root u w) (w : V) :
    id w ≠ none ↔ Reach E root w ∧ w ≠ root := by
  constructor
  · intro h
    obtain ⟨u, hu⟩ := Option.ne_none_iff_exists'.1 h
    have := (hid u w).1 hu
    exact ⟨this.1, fun hwr => not_isIdom_root u (hwr ▸ this)⟩
  · rintro ⟨hw, hwr⟩
    obtain ⟨u, hu⟩ := exists_idom hw hwr
    rw [(hid u w).2 hu]
    simp

open Classical in
/-- **Correctness of the bridge test.** If the table `id` is the table of immediate dominators and every answer
of the in-searches is right, the edge `(u, v)` is recorded as a bridge exactly when it is a bridge of the flow
graph from `root`. -/
theorem bridge_correct (hid : ∀ u w, id w = some u ↔ IsIdom E root u w) (htree : IsDfsTree E root T)
    {br : V → Option V} {ba : V → Option (Option V)} (hB : BValid E root id ba)
    (hout : (∀ v, v ∉ bridgeList id → br v = none ∧ ba v = none) ∧
      (∀ v ∈ bridgeList id, ∃ a, ba v = some a ∧ br v = if a = none then id v else none)) :
    ∀ u v, br v = some u ↔ IsBridge E root u v := by
  intro u v
  have hmem : ∀ x, x ∈ bridgeList id ↔ id x ≠ none := by
    intro x; simp [bridgeList]
  by_cases hv : v ∈ bridgeList id
  · have hv' := (id_ne_none_iff hid v).1 ((hmem v).1 hv)
    obtain ⟨a, ha, hbr⟩ := hout.2 v hv
    rw [isBridge_iff_test hv'.1 hv'.2, ← hid u v, hbr]
    have hSOK := hB v a ha
    by_cases hu : id v = some u
    · have hbad : ∀ w, E w v → (w ∈ badSet root id v ↔ (Reach E root w ∧ w ≠ u ∧ ¬ Dominates E root v w)) := by
        intro w hwv
        simp only [badSet, Finset.mem_filter, Finset.mem_univ, true_and]
        have hreach : (w = root ∨ id w ≠ none) ↔ Reach E root w := by
          constructor
          · rintro (rfl | h)
            · exact Reach.refl _ _
            · exact ((id_ne_none_iff hid w).1 h).1
          · intro h
            by_cases hwr : w = root
            · exact Or.inl hwr
            · exact Or.inr ((id_ne_none_iff hid w).2 ⟨h, hwr⟩)
        have hne : id v ≠ some w ↔ w ≠ u := by
          rw [hu]
          constructor
          · intro h hh; exact h (by rw [hh])
          · intro h hh; exact h (Option.some.inj hh).symm
        constructor
        · rintro ⟨h1, h2, h3⟩
          exact ⟨hreach.1 h1, hne.1 h2, fun hd => h3 (domAnc_of_dominates hid htree w (hreach.1 h1) v hd)⟩
        · rintro ⟨h1, h2, h3⟩
          exact ⟨hreach.2 h1, hne.2 h2, fun hd => h3 (dominates_of_domAnc hid hd)⟩
      have hW : (∃ w, Reach E root w ∧ E w v ∧ w ≠ u ∧ ¬ Dominates E root v w) ↔ a ≠ none := by
        constructor
        · rintro ⟨w, h1, h2, h3, h4⟩ hnone
          subst hnone
          have hw : w ∈ okSet root id v := hSOK w h2
          simp only [okSet, Finset.mem_compl] at hw
          exact hw ((hbad w h2).2 ⟨h1, h3, h4⟩)
        · intro hne
          cases a with
          | none => exact absurd rfl hne
          | some w' =>
            obtain ⟨h1, h2⟩ := hSOK
            have h1' : E w' v := h1
            simp only [okSet, Finset.mem_compl, not_not] at h2
            obtain ⟨hr, hu', hd⟩ := (hbad w' h1').1 h2
            exact ⟨w', hr, h1', hu', hd⟩
      by_cases hnone : a = none
      · subst hnone
        have : ¬ (∃ w, Reach E root w ∧ E w v ∧ w ≠ u ∧ ¬ Dominates E root v w) := fun h => hW.1 h rfl
        simp [hu, this]
      · have := hW.2 hnone
        simp [hnone, this]
    · by_cases hnone : a = none
      · subst hnone
        simp [hu]
      · simp [hnone, hu]
  · obtain ⟨h1, -⟩ := hout.1 v hv
    rw [h1]
    have hn : ¬ (Reach E root v ∧ v ≠ root) := fun h => hv ((hmem v).2 ((id_ne_none_iff hid v).2 h))
    constructor
    · simp
    · rintro ⟨-, hr, hall⟩
      by_cases hvr : v = root
      · subst hvr
        have := hall (Walk.nil v)
        simp at this
      · exact absurd ⟨hr, hvr⟩ hn

end BridgeCorrect

/-- A depth-first tree exists for every outcome of the dominator program whose recorded searches are right. -/
theorem domAug_tree {r fuel : ℕ} (hf : 2 * Fintype.card V ≤ fuel) {root : V}
    {o : (V → Option V) × ℕ × STbl V × MTbl V} (ho : Outs (domAug Cm δ Nin r fuel root) o)
    (hT : TValid E o.2.2.1) : ∃ T : DfsTree V, IsDfsTree E root T := by
  simp only [domAug] at ho
  obtain ⟨o1, h1, ho⟩ := outs_bind.1 ho
  obtain ⟨p, hp, ho⟩ := outs_bind.1 ho
  cases ho
  exact ⟨_, dfsM_tree (E := E) hf h1 hT⟩

/-- **The program for the bridges of the flow graph from `root`** (Theorem 3, flow-graph bridges): the dominator
program, then the bridge test of Lemma 2 over the reachable vertices. The output is the table of bridges, the number of
queries used, and for the analysis the tables of answers received. -/
noncomputable def bridgeAug (r fuel : ℕ) (root : V) :
    DProg V ((V → Option V) × ℕ × (V → Option V) × STbl V × MTbl V × (V → Option (Option V))) :=
  (domAug Cm δ Nin r fuel root).bind fun o =>
    (bridgeM r root o.1 (bridgeList o.1) (fun _ => none) (fun _ => none) o.2.1).bind fun p =>
      .pure (p.1, p.2.2, o.1, o.2.2.1, o.2.2.2, p.2.1)

/-- The bridge program, with its output reduced to the table of bridges and the number of queries used. `br v =
some u` means that `(u, v)` is a bridge. -/
noncomputable def bridgeProg (r fuel : ℕ) (root : V) : DProg V ((V → Option V) × ℕ) :=
  (bridgeAug Cm δ Nin r fuel root).bind fun o => .pure (o.1, o.2.1)

/-- Every outcome of the bridge program whose recorded answers are right is the table of bridges. -/
theorem bridgeAug_correct {r fuel : ℕ} (hf : 2 * Fintype.card V ≤ fuel) {root : V}
    {o : (V → Option V) × ℕ × (V → Option V) × STbl V × MTbl V × (V → Option (Option V))}
    (ho : Outs (bridgeAug Cm δ Nin r fuel root) o)
    (hT : TValid E o.2.2.2.1) (hM : MValid E o.2.2.2.2.1) (hB : BValid E root o.2.2.1 o.2.2.2.2.2) :
    ∀ u v, o.1 v = some u ↔ IsBridge E root u v := by
  simp only [bridgeAug] at ho
  obtain ⟨o1, h1, ho⟩ := outs_bind.1 ho
  obtain ⟨p, hp, ho⟩ := outs_bind.1 ho
  cases ho
  simp only at hT hM hB ⊢
  have hid := domAug_correct Cm δ Nin hf h1 hT hM
  obtain ⟨T, hTree⟩ := domAug_tree Cm δ Nin hf h1 hT
  obtain ⟨h2, h3⟩ := bridgeM_outs r root o1.1 (bridgeList o1.1) _ _ _ p hp
  have hnd : (bridgeList o1.1).Nodup := Finset.nodup_toList _
  refine bridge_correct hid hTree hB ⟨fun v hv => ?_, fun v hv => ?_⟩
  · simpa using h2 v hv
  · obtain ⟨a, ha, hb⟩ := h3 hnd v hv
    exact ⟨a, ha, by simpa using hb⟩

open Classical in
/-- **The bridge program succeeds with a bounded number of queries**, in the abstract form: as `domProg_prob`, with
the in-searches of the bridge test and their bound `Sb` on the sum of the roots of their sizes. -/
theorem bridgeProg_prob {N' : V → ℝ} {Cb : ℝ} (hC : 0 ≤ C) (hCb : 0 ≤ Cb) (hN' : ∀ v, 0 ≤ N' v)
    (hS : SearchSpec E N C ans) (hMs : MinSpec E δ ans)
    (hSB : SearchSpecQ DQ.isearch (fun x y => E y x) N' Cb ans) {r fuel : ℕ}
    (hr : 1 ≤ r) (hf : 2 * Fintype.card V ≤ fuel) (root : V) {Bq Mp Sb Θ : ℝ} {e1 e2 : ℝ≥0∞} (hΘ : 0 < Θ)
    (hBq : ∀ T', TValid E T' → runCharge E N (searchOf E T') fuel (St.init.push root none) ≤ Bq)
    (hMp : ∀ T : DfsTree V, IsDfsTree E root T →
      ((((T.order.filter (· ≠ root)).map fun w => minBudget Cm δ (Nin w) + 1).sum : ℕ) : ℝ) ≤ Mp)
    (hSb : ∀ l : List V, l.Nodup → (l.map fun v => Real.sqrt (N' v)).sum ≤ Sb)
    (he1 : (fuel : ℝ≥0∞) * (1 / 3) ^ r + (Fintype.card V : ℝ≥0∞) * ENNReal.ofReal δ +
      (Fintype.card V : ℝ≥0∞) * (1 / 3) ^ r ≤ e1)
    (he2 : ENNReal.ofReal (3 * r * C * Bq) + ENNReal.ofReal Mp + ENNReal.ofReal (3 * r * Cb * Sb) ≤
      ENNReal.ofReal Θ * e2) :
    exp ans (bridgeProg Cm δ Nin r fuel root)
      (fun o => if (∀ u v, o.1 v = some u ↔ IsBridge E root u v) ∧ (o.2 : ℝ) ≤ Θ then 0 else 1) ≤ e1 + e2 := by
  unfold bridgeProg
  rw [exp_bind]
  simp only [exp_pure]
  set Good : (V → Option V) × ℕ × (V → Option V) × STbl V × MTbl V × (V → Option (Option V)) → Prop :=
    fun o => TValid E o.2.2.2.1 ∧ MValid E o.2.2.2.2.1 ∧ BValid E root o.2.2.1 o.2.2.2.2.2 with hGood
  have hlen : ∀ id : V → Option V, ((bridgeList id).length : ℝ≥0∞) ≤ (Fintype.card V : ℝ≥0∞) := by
    intro id
    have : (bridgeList id).length ≤ Fintype.card V := by
      classical
      simp only [bridgeList, Finset.length_toList]
      exact Finset.card_le_univ _
    exact_mod_cast this
  have hbad : exp ans (bridgeAug Cm δ Nin r fuel root) (fun o => if Good o then 0 else 1) ≤ e1 := by
    unfold bridgeAug
    rw [exp_bind]
    refine (exp_mono_outs ans _ (g' := fun o1 => (Fintype.card V : ℝ≥0∞) * (1 / 3) ^ r +
      (if TValid E o1.2.2.1 ∧ MValid E o1.2.2.2 then 0 else 1)) ?_).trans ?_
    · intro o1 ho1
      by_cases hDG : TValid E o1.2.2.1 ∧ MValid E o1.2.2.2
      · simp only [hDG, and_self, if_true, add_zero]
        rw [exp_bind]
        simp only [exp_pure, hGood, hDG.1, hDG.2, true_and]
        refine (bridgeM_bad hSB r root _ rfl _ _ _ _ (fun v a h => by simp at h)).trans ?_
        exact mul_le_mul' (hlen _) le_rfl
      · simp only [hDG, if_false]
        refine (exp_le_of_le ans _ (c := 1) fun p => ?_).trans le_add_self
        split_ifs <;> simp
    · rw [exp_add_const]
      have := domAug_bad Cm δ Nin hS hMs hf root (r := r)
      calc _ ≤ (Fintype.card V : ℝ≥0∞) * (1 / 3) ^ r + ((fuel : ℝ≥0∞) * (1 / 3) ^ r +
            (Fintype.card V : ℝ≥0∞) * ENNReal.ofReal δ) := add_le_add le_rfl (by
              refine le_trans (le_of_eq ?_) this
              congr 1)
        _ ≤ e1 := (le_of_eq (by ring)).trans he1
  have hsplit := exp_mono_outs ans (bridgeAug Cm δ Nin r fuel root)
    (g := fun o => if (∀ u v, o.1 v = some u ↔ IsBridge E root u v) ∧ (o.2.1 : ℝ) ≤ Θ then 0 else 1)
    (g' := fun o => (if Good o then 0 else 1) + (if Good o ∧ ¬ ((o.2.1 : ℝ) ≤ Θ) then 1 else 0)) (by
      intro o ho
      by_cases hg : Good o
      · have hc := bridgeAug_correct Cm δ Nin hf ho hg.1 hg.2.1 hg.2.2
        by_cases hb : (o.2.1 : ℝ) ≤ Θ
        · simp [hc, hb]
        · simp [hg, hb]
      · simp only [hg, if_false]
        split_ifs <;> simp)
  rw [exp_add] at hsplit
  have hbig : exp ans (bridgeAug Cm δ Nin r fuel root)
      (fun o => if Good o ∧ ¬ ((o.2.1 : ℝ) ≤ Θ) then 1 else 0) ≤ e2 := by
    have hcost : exp ans (bridgeAug Cm δ Nin r fuel root)
        (fun o => if Good o then (o.2.1 : ℝ≥0∞) else 0) ≤
        ENNReal.ofReal (3 * r * C * Bq) + ENNReal.ofReal Mp + ENNReal.ofReal (3 * r * Cb * Sb) := by
      unfold bridgeAug
      rw [exp_bind]
      refine (exp_mono_outs ans _ (g' := fun o1 =>
        (if TValid E o1.2.2.1 ∧ MValid E o1.2.2.2 then (o1.2.1 : ℝ≥0∞) else 0) +
          ENNReal.ofReal (3 * r * Cb * Sb)) ?_).trans ?_
      · intro o1 ho1
        by_cases hDG : TValid E o1.2.2.1 ∧ MValid E o1.2.2.2
        · simp only [hDG, and_self, if_true]
          rw [exp_bind]
          refine (exp_mono ans _ (g' := fun p => (p.2.2 : ℝ≥0∞)) ?_).trans ?_
          · intro p
            simp only [exp_pure]
            split_ifs <;> simp
          · refine (bridgeM_used hCb hN' hSB hr root _ _ _ _ _).trans ?_
            exact add_le_add le_rfl (ENNReal.ofReal_le_ofReal (by
              have := hSb (bridgeList o1.1) (Finset.nodup_toList _)
              have h0 : (0 : ℝ) ≤ 3 * r * Cb := by positivity
              nlinarith))
        · simp only [hDG, if_false, zero_add]
          rw [exp_bind]
          refine le_trans (le_of_eq (exp_eq_zero_of_outs ans _ fun p _ => ?_)) bot_le
          rw [exp_pure]
          exact if_neg (fun h => hDG ⟨h.1, h.2.1⟩)
      · rw [exp_add ans _ (fun o1 : (V → Option V) × ℕ × STbl V × MTbl V =>
          if TValid E o1.2.2.1 ∧ MValid E o1.2.2.2 then (o1.2.1 : ℝ≥0∞) else 0)
          (fun _ => ENNReal.ofReal (3 * r * Cb * Sb)), exp_const]
        exact add_le_add (domAug_cost Cm δ Nin hC hS hr root hBq hMp hf) le_rfl
    have hm : ENNReal.ofReal Θ * exp ans (bridgeAug Cm δ Nin r fuel root)
        (fun o => if Good o ∧ ¬ ((o.2.1 : ℝ) ≤ Θ) then 1 else 0) ≤ ENNReal.ofReal Θ * e2 := by
      rw [← exp_const_mul]
      refine (exp_mono ans _ (g' := fun o => if Good o then (o.2.1 : ℝ≥0∞) else 0) ?_).trans (hcost.trans he2)
      intro o
      by_cases hg : Good o
      · by_cases hb : (o.2.1 : ℝ) ≤ Θ
        · simp [hg, hb]
        · have : ENNReal.ofReal Θ ≤ (o.2.1 : ℝ≥0∞) := by
            rw [← ENNReal.ofReal_natCast]
            exact ENNReal.ofReal_le_ofReal (not_le.mp hb).le
          simpa [hg, hb] using this
      · simp [hg]
    exact (ENNReal.mul_le_mul_iff_right (by simpa using hΘ) ENNReal.ofReal_ne_top).1 hm
  exact hsplit.trans (add_le_add hbad hbig)

theorem eps_budget {n : ℕ} (hn : 1 ≤ n) : (n : ℝ≥0∞) * (1 / 3) ^ rAmp n ≤ 1 / 24 := by
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have h13 : (1 / 3 : ℝ≥0∞) = ENNReal.ofReal (1 / 3) := by
    rw [ENNReal.ofReal_div_of_pos (by norm_num)]; simp
  have h24 : (1 / 24 : ℝ≥0∞) = ENNReal.ofReal (1 / 24) := by
    rw [ENNReal.ofReal_div_of_pos (by norm_num)]; simp
  rw [h13, h24, ← ENNReal.ofReal_pow (by norm_num), ← ENNReal.ofReal_natCast,
    ← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  have h3 := pow_ge_rAmp n
  have hp : (0 : ℝ) < 3 ^ rAmp n := by positivity
  have : (1 / 3 : ℝ) ^ rAmp n ≤ 1 / (24 * n) := by
    rw [one_div, inv_pow, ← one_div]
    exact one_div_le_one_div_of_le (by positivity) h3
  calc (n : ℝ) * (1 / 3) ^ rAmp n ≤ n * (1 / (24 * n)) := by gcongr
    _ = 1 / 24 := by field_simp

theorem total_third : (1 / 6 + 1 / 24 + 1 / 8 : ℝ≥0∞) = 1 / 3 := by
  have h6 : (1 / 6 : ℝ≥0∞) = ENNReal.ofReal (1 / 6) := by
    rw [ENNReal.ofReal_div_of_pos (by norm_num)]; simp
  have h24 : (1 / 24 : ℝ≥0∞) = ENNReal.ofReal (1 / 24) := by
    rw [ENNReal.ofReal_div_of_pos (by norm_num)]; simp
  have h8 : (1 / 8 : ℝ≥0∞) = ENNReal.ofReal (1 / 8) := by
    rw [ENNReal.ofReal_div_of_pos (by norm_num)]; simp
  have h3 : (1 / 3 : ℝ≥0∞) = ENNReal.ofReal (1 / 3) := by
    rw [ENNReal.ofReal_div_of_pos (by norm_num)]; simp
  rw [h6, h24, h8, h3, ← ENNReal.ofReal_add (by norm_num) (by norm_num),
    ← ENNReal.ofReal_add (by norm_num) (by norm_num)]
  congr 1; norm_num

open Classical in
/-- **The bridge program with the parameters of Theorem 3, in abstract bounds.** With probability at least `2/3`
the output is the table of bridges of the flow graph from `root`, and at most
`8 (3 r C Bq + Mp + 3 r Cb Sb + 1)` queries were used. -/
theorem bridgeProg_main {N' : V → ℝ} {Cb : ℝ} (hC : 0 ≤ C) (hCb : 0 ≤ Cb) (hN' : ∀ v, 0 ≤ N' v)
    (hS : SearchSpec E N C ans) {n : ℕ} (hn : n = Fintype.card V) (hn1 : 1 ≤ n)
    (hMs : MinSpec E (1 / (12 * n)) ans)
    (hSB : SearchSpecQ DQ.isearch (fun x y => E y x) N' Cb ans) (root : V) {Bq Mp Sb : ℝ}
    (hBq0 : 0 ≤ Bq) (hMp0 : 0 ≤ Mp) (hSb0 : 0 ≤ Sb)
    (hBq : ∀ T', TValid E T' → runCharge E N (searchOf E T') (2 * n) (St.init.push root none) ≤ Bq)
    (hMp : ∀ T : DfsTree V, IsDfsTree E root T →
      ((((T.order.filter (· ≠ root)).map fun w => minBudget Cm (1 / (12 * n)) (Nin w) + 1).sum : ℕ) : ℝ) ≤ Mp)
    (hSb : ∀ l : List V, l.Nodup → (l.map fun v => Real.sqrt (N' v)).sum ≤ Sb) :
    exp ans (bridgeProg Cm (1 / (12 * n)) Nin (rAmp n) (2 * n) root)
      (fun o => if (∀ u v, o.1 v = some u ↔ IsBridge E root u v) ∧
        (o.2 : ℝ) ≤ 8 * (3 * (rAmp n : ℝ) * C * Bq + Mp + 3 * (rAmp n : ℝ) * Cb * Sb + 1) then 0 else 1)
      ≤ 1 / 3 := by
  subst hn
  have hr := one_le_rAmp hn1
  have hr' : (0 : ℝ) ≤ rAmp (Fintype.card V) := by positivity
  have hA : 0 < 3 * (rAmp (Fintype.card V) : ℝ) * C * Bq + Mp + 3 * (rAmp (Fintype.card V) : ℝ) * Cb * Sb + 1 := by
    positivity
  have h := bridgeProg_prob Cm (1 / (12 * (Fintype.card V : ℝ))) Nin hC hCb hN' hS hMs hSB hr (le_refl _) root
    (Bq := Bq) (Mp := Mp) (Sb := Sb)
    (Θ := 8 * (3 * (rAmp (Fintype.card V) : ℝ) * C * Bq + Mp + 3 * (rAmp (Fintype.card V) : ℝ) * Cb * Sb + 1))
    (e1 := 1 / 6 + 1 / 24) (e2 := 1 / 8) (by positivity) hBq hMp hSb
    (by
      have := error_budget hn1
      have h2 := eps_budget hn1
      calc _ = (((2 * Fintype.card V : ℕ) : ℝ≥0∞) * (1 / 3) ^ rAmp (Fintype.card V) +
            (Fintype.card V : ℝ≥0∞) * ENNReal.ofReal (1 / (12 * (Fintype.card V : ℝ)))) +
            (Fintype.card V : ℝ≥0∞) * (1 / 3) ^ rAmp (Fintype.card V) := rfl
        _ ≤ 1 / 6 + 1 / 24 := add_le_add this h2)
    (by
      have h8 : (1 / 8 : ℝ≥0∞) = ENNReal.ofReal (1 / 8) := by
        rw [ENNReal.ofReal_div_of_pos (by norm_num)]; simp
      rw [h8, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (by positivity) hMp0,
        ← ENNReal.ofReal_add (by positivity) (by positivity)]
      exact ENNReal.ofReal_le_ofReal (by nlinarith))
  rwa [show (1 / 6 + 1 / 24 + 1 / 8 : ℝ≥0∞) = 1 / 3 from total_third] at h

theorem mp_array (hn1 : 1 ≤ Fintype.card V) {root : V} {Cm : ℝ} (hCm : 0 ≤ Cm) {T : DfsTree V}
    (hT : IsDfsTree E root T) :
    ((((T.order.filter (· ≠ root)).map fun w =>
        minBudget Cm (1 / (12 * (Fintype.card V : ℝ))) ((fun w => (inDeg E w : ℝ)) w) + 1).sum : ℕ) : ℝ) ≤
      Cm * (1 + Real.log (12 * Fintype.card V)) * Real.sqrt (Fintype.card V * edgeCount E) +
        2 * Fintype.card V := by
  have hn' : (1 : ℝ) ≤ Fintype.card V := by exact_mod_cast hn1
  have hδ : (0 : ℝ) < 1 / (12 * (Fintype.card V : ℝ)) := by positivity
  have hδ1 : 1 / (12 * (Fintype.card V : ℝ)) ≤ 1 := by
    rw [div_le_one (by positivity)]; linarith
  have hlog : 0 ≤ Real.log (12 * (Fintype.card V : ℝ)) := Real.log_nonneg (by linarith)
  refine (budget_sum_le Cm _ (fun w => (inDeg E w : ℝ)) hCm hδ hδ1 _).trans ?_
  have h1 := minFind_charge_le hT
  have h2 : (((T.order.filter (· ≠ root)).length : ℕ) : ℝ) ≤ Fintype.card V := by
    exact_mod_cast minFind_calls_le hT
  rw [one_div_one_div]
  have hL : 0 ≤ Cm * (1 + Real.log (12 * (Fintype.card V : ℝ))) := by positivity
  nlinarith [mul_le_mul_of_nonneg_left h1 hL]

theorem mp_matrix (hn1 : 1 ≤ Fintype.card V) {root : V} {Cm : ℝ} (hCm : 0 ≤ Cm) {T : DfsTree V}
    (hT : IsDfsTree E root T) :
    ((((T.order.filter (· ≠ root)).map fun w =>
        minBudget Cm (1 / (12 * (Fintype.card V : ℝ))) ((fun _ => (Fintype.card V : ℝ)) w) + 1).sum : ℕ) : ℝ) ≤
      (Fintype.card V : ℝ) * (Cm * (1 + Real.log (12 * Fintype.card V)) * Real.sqrt (Fintype.card V) + 2) := by
  have hn' : (1 : ℝ) ≤ Fintype.card V := by exact_mod_cast hn1
  have hδ : (0 : ℝ) < 1 / (12 * (Fintype.card V : ℝ)) := by positivity
  have hδ1 : 1 / (12 * (Fintype.card V : ℝ)) ≤ 1 := by
    rw [div_le_one (by positivity)]; linarith
  have hlog : 0 ≤ Real.log (12 * (Fintype.card V : ℝ)) := Real.log_nonneg (by linarith)
  refine (budget_sum_le Cm _ (fun _ => (Fintype.card V : ℝ)) hCm hδ hδ1 _).trans ?_
  have h2 : (((T.order.filter (· ≠ root)).length : ℕ) : ℝ) ≤ Fintype.card V := by
    exact_mod_cast minFind_calls_le hT
  have h1 : ((T.order.filter (· ≠ root)).map fun _ => Real.sqrt (Fintype.card V : ℝ)).sum ≤
      (Fintype.card V : ℝ) * Real.sqrt (Fintype.card V) := by
    rw [List.map_const', List.sum_replicate, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right h2 (Real.sqrt_nonneg _)
  rw [one_div_one_div]
  have hL : 0 ≤ Cm * (1 + Real.log (12 * (Fintype.card V : ℝ))) := by positivity
  nlinarith [mul_le_mul_of_nonneg_left h1 hL]

theorem sb_array (E : V → V → Prop) (l : List V) (hl : l.Nodup) :
    (l.map fun v => Real.sqrt ((inDeg E v : ℝ))).sum ≤ Real.sqrt (Fintype.card V * edgeCount E) := by
  classical
  rw [← List.sum_toFinset _ hl]
  exact (Finset.sum_le_univ_sum_of_nonneg (fun x => Real.sqrt_nonneg _)).trans (sum_sqrt_inDeg_le E)

theorem sb_matrix (l : List V) (hl : l.Nodup) :
    (l.map fun _ => Real.sqrt ((Fintype.card V : ℝ))).sum ≤ (Fintype.card V : ℝ) * Real.sqrt (Fintype.card V) := by
  rw [List.map_const', List.sum_replicate, nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hl.length_le_card) (Real.sqrt_nonneg _)

/-- The bound on the number of queries in Theorem 3, bridges of a flow graph, array model. -/
noncomputable def thetaBridgeArray (E : V → V → Prop) (Cs Cm Cb : ℝ) : ℝ :=
  8 * (3 * (rAmp (Fintype.card V) : ℝ) * Cs * (3 * Real.sqrt (2 * Fintype.card V * edgeCount E)) +
    (Cm * (1 + Real.log (12 * Fintype.card V)) * Real.sqrt (Fintype.card V * edgeCount E) +
      2 * Fintype.card V) +
    3 * (rAmp (Fintype.card V) : ℝ) * Cb * Real.sqrt (Fintype.card V * edgeCount E) + 1)

/-- The bound on the number of queries in Theorem 3, bridges of a flow graph, matrix model. -/
noncomputable def thetaBridgeMatrix (V : Type) [Fintype V] (Cs Cm Cb : ℝ) : ℝ :=
  8 * (3 * (rAmp (Fintype.card V) : ℝ) * Cs * (3 * Real.sqrt (2 * Fintype.card V * (Fintype.card V : ℝ) ^ 2)) +
    ((Fintype.card V : ℝ) * (Cm * (1 + Real.log (12 * Fintype.card V)) * Real.sqrt (Fintype.card V) + 2)) +
    3 * (rAmp (Fintype.card V) : ℝ) * Cb * ((Fintype.card V : ℝ) * Real.sqrt (Fintype.card V)) + 1)

open Classical in
/-- **Theorem 3, bridges of the flow graph from `root`, array model, upper bound.** The program makes at most
`thetaBridgeArray` queries, `O(√(nm) log n)`, and with probability at least `2/3` outputs exactly the bridges. -/
theorem theorem3_bridges_array (hn1 : 1 ≤ Fintype.card V) (root : V) {Cs Cm Cb : ℝ} (hCs : 0 ≤ Cs)
    (hCm : 0 ≤ Cm) (hCb : 0 ≤ Cb) (hS : SearchSpec E (fun v => (outDeg E v : ℝ)) Cs ans)
    (hMs : MinSpec E (1 / (12 * (Fintype.card V : ℝ))) ans)
    (hSB : SearchSpecQ DQ.isearch (fun x y => E y x) (fun v => (inDeg E v : ℝ)) Cb ans) :
    exp ans (bridgeProg Cm (1 / (12 * (Fintype.card V : ℝ))) (fun w => (inDeg E w : ℝ)) (rAmp (Fintype.card V))
        (2 * Fintype.card V) root)
      (fun o => if (∀ u v, o.1 v = some u ↔ IsBridge E root u v) ∧ (o.2 : ℝ) ≤ thetaBridgeArray E Cs Cm Cb
        then 0 else 1) ≤ 1 / 3 :=
  bridgeProg_main (Cm := Cm) (Nin := fun w => (inDeg E w : ℝ)) hCs hCb (fun v => by positivity) hS rfl hn1 hMs hSB
    root (Bq := 3 * Real.sqrt (2 * Fintype.card V * edgeCount E))
    (Mp := Cm * (1 + Real.log (12 * Fintype.card V)) * Real.sqrt (Fintype.card V * edgeCount E) +
      2 * Fintype.card V) (Sb := Real.sqrt (Fintype.card V * edgeCount E)) (by positivity) (by
        have : (1 : ℝ) ≤ Fintype.card V := by exact_mod_cast hn1
        have : 0 ≤ Real.log (12 * (Fintype.card V : ℝ)) := Real.log_nonneg (by linarith)
        positivity) (by positivity)
    (fun T' hT' => dfs_charge_array (isSearch_searchOf hT') _ _ (inv_start root))
    (fun T hT => mp_array hn1 hCm hT) (fun l hl => sb_array E l hl)

open Classical in
/-- **Theorem 3, bridges of the flow graph from `root`, matrix model, upper bound**: `O(n^{3/2} log n)`. -/
theorem theorem3_bridges_matrix (hn1 : 1 ≤ Fintype.card V) (root : V) {Cs Cm Cb : ℝ} (hCs : 0 ≤ Cs)
    (hCm : 0 ≤ Cm) (hCb : 0 ≤ Cb) (hS : SearchSpec E (fun _ => (Fintype.card V : ℝ)) Cs ans)
    (hMs : MinSpec E (1 / (12 * (Fintype.card V : ℝ))) ans)
    (hSB : SearchSpecQ DQ.isearch (fun x y => E y x) (fun _ => (Fintype.card V : ℝ)) Cb ans) :
    exp ans (bridgeProg Cm (1 / (12 * (Fintype.card V : ℝ))) (fun _ => (Fintype.card V : ℝ))
        (rAmp (Fintype.card V)) (2 * Fintype.card V) root)
      (fun o => if (∀ u v, o.1 v = some u ↔ IsBridge E root u v) ∧ (o.2 : ℝ) ≤ thetaBridgeMatrix V Cs Cm Cb
        then 0 else 1) ≤ 1 / 3 :=
  bridgeProg_main (Cm := Cm) (Nin := fun _ => (Fintype.card V : ℝ)) hCs hCb (fun v => by positivity) hS rfl hn1 hMs hSB
    root (Bq := 3 * Real.sqrt (2 * Fintype.card V * (Fintype.card V : ℝ) ^ 2))
    (Mp := (Fintype.card V : ℝ) * (Cm * (1 + Real.log (12 * Fintype.card V)) * Real.sqrt (Fintype.card V) + 2))
    (Sb := (Fintype.card V : ℝ) * Real.sqrt (Fintype.card V)) (by positivity) (by
        have : (1 : ℝ) ≤ Fintype.card V := by exact_mod_cast hn1
        have : 0 ≤ Real.log (12 * (Fintype.card V : ℝ)) := Real.log_nonneg (by linarith)
        positivity) (by positivity)
    (fun T' hT' => dfs_charge_matrix (isSearch_searchOf hT') _ _ (inv_start root))
    (fun T hT => mp_matrix hn1 hCm hT) (fun l hl => sb_matrix l hl)

end LV

end Dominators
