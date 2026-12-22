import GameLB.Lower

/-!
# The quantum upper bound

A solution of the filtered `γ₂` program for all positions of a game is written down explicitly, with cost
`∑ j ≤ n, √j`. The step from a solution to a query algorithm is the theorem of [5], the hypothesis
`StateConversion`.
-/

namespace GameLB

open Finset

/-- `u`, `v` solve the filtered `γ₂` program [5, 6] for `f` on the inputs `x d`, with cost at most `W` at every
input. -/
def Solves {I D E K : Type} [Fintype I] [Fintype K] [DecidableEq E] (x : D → I → Bool) (f : D → E)
    (u v : D → I → K → ℝ) (W : ℝ) : Prop :=
  (∀ a b, ∑ i, (if x a i ≠ x b i then ∑ c, u a i c * v b i c else 0) = if f a ≠ f b then 1 else 0) ∧
  (∀ a, ∑ i, ∑ c, u a i c ^ 2 ≤ W) ∧ (∀ a, ∑ i, ∑ c, v a i c ^ 2 ≤ W)

/-- The upper bound of [5] for one function on one domain: a solution of cost `W` gives a bounded-error quantum
query algorithm with at most `C (W + 1)` queries. -/
def StateConversionAt (C : ℝ) {I D E : Type} [Fintype I] [DecidableEq I] [DecidableEq E]
    (x : D → I → Bool) (f : D → E) : Prop :=
  ∀ (K : Type) [Fintype K] (u v : D → I → K → ℝ) (W : ℝ), 0 ≤ W → Solves x f u v W →
    ∃ (A : Algo I E) (T : ℕ), (T : ℝ) ≤ C * (W + 1) ∧ A.Computes T x f

/-- The theorem of [5] for all finite domains, with the constant `C`. -/
def StateConversion (C : ℝ) : Prop :=
  ∀ (I D E : Type) [Fintype I] [DecidableEq I] [Fintype D] [DecidableEq E] [Nonempty E]
    (x : D → I → Bool) (f : D → E), StateConversionAt C x f

/-! ## The solution -/

variable {n : ℕ}

/-- The values of all positions. -/
def winVec (Γ : Tri n → Bool) : Fin (n + 1) → Bool := fun j => win (game Γ) j

/-- The values of the positions below `j`. -/
def pre (Γ : Tri n → Bool) (j : Fin (n + 1)) : Fin (n + 1) → Bool :=
  fun m => if m < j then win (game Γ) m else false

/-- The moves from `j` that may reach a losing position: the earlier losing positions. -/
def losers (Γ : Tri n → Bool) (j : Fin (n + 1)) : Finset (Fin j.val) :=
  univ.filter (fun i => win (game Γ) i = false)

theorem win_eq_true_iff (Γ : Tri n → Bool) (j : Fin (n + 1)) :
    win (game Γ) j = true ↔ ∃ i ∈ losers Γ j, Γ ⟨j, i⟩ = true := by
  rw [win_iff]
  have e : ∀ i : Fin j.val, game Γ j i = Γ ⟨j, i⟩ := fun i => by simp [game, j.isLt, i.isLt]
  constructor
  · rintro ⟨i, hi, hg, hw⟩
    exact ⟨⟨i, hi⟩, by simpa [losers] using hw, by rw [← e]; exact hg⟩
  · rintro ⟨i, hi, hg⟩
    exact ⟨i, i.isLt, by rw [e]; exact hg, by simpa [losers] using hi⟩

/-- The fourth root of the number of earlier losing positions. -/
noncomputable def root (Γ : Tri n → Bool) (j : Fin (n + 1)) : ℝ :=
  Real.sqrt (Real.sqrt (losers Γ j).card)

/-- The chosen winning move from a winning position. -/
def IsChosen (Γ : Tri n → Bool) (j : Fin (n + 1)) (i : Fin j.val) : Prop :=
  ∃ h : ((losers Γ j).filter (fun i => Γ ⟨j, i⟩ = true)).Nonempty,
    i = ((losers Γ j).filter (fun i => Γ ⟨j, i⟩ = true)).min' h

instance (Γ : Tri n → Bool) (j : Fin (n + 1)) (i : Fin j.val) : Decidable (IsChosen Γ j i) := by
  unfold IsChosen; infer_instance

/-- The vectors of the OR of the moves to losing positions. The flag `c` separates the two sides. -/
noncomputable def orVec (side : Bool) (Γ : Tri n → Bool) (j : Fin (n + 1)) (i : Fin j.val) (c : Bool) : ℝ :=
  if i ∈ losers Γ j then
    if win (game Γ) j = true then
      if IsChosen Γ j i ∧ c = !side then root Γ j else 0
    else if c = side then (root Γ j)⁻¹ else 0
  else 0

/-- The solution: the OR vectors of row `j`, tensored with the values of the positions below `j`. -/
noncomputable def sol (side : Bool) (Γ : Tri n → Bool) (p : Tri n)
    (c : Bool × (Fin (n + 1) → Bool)) : ℝ :=
  if c.2 = pre Γ p.1 then orVec side Γ p.1 p.2 c.1 else 0

theorem losers_congr {Γ Δ : Tri n → Bool} {j : Fin (n + 1)} (h : pre Γ j = pre Δ j) :
    losers Γ j = losers Δ j := by
  refine filter_congr fun i _ => ?_
  have hi : (⟨i.val, lt_trans i.isLt j.isLt⟩ : Fin (n + 1)) < j := i.isLt
  have := congrFun h ⟨i.val, lt_trans i.isLt j.isLt⟩
  simp only [pre, if_pos hi] at this
  rw [this]

/-- One row, two inputs with the same earlier values: the sum is one iff the values of `j` differ. -/
theorem row_sum {Γ Δ : Tri n → Bool} {j : Fin (n + 1)} (h : pre Γ j = pre Δ j) :
    (∑ i : Fin j.val, if Γ ⟨j, i⟩ ≠ Δ ⟨j, i⟩ then
        ∑ c, orVec false Γ j i c * orVec true Δ j i c else 0) =
      if win (game Γ) j ≠ win (game Δ) j then 1 else 0 := by
  have hl : losers Γ j = losers Δ j := losers_congr h
  have hr : root Γ j = root Δ j := by unfold root; rw [hl]
  have key : ∀ (Γ Δ : Tri n → Bool), losers Γ j = losers Δ j → root Γ j = root Δ j →
      win (game Γ) j = true → win (game Δ) j = false → ∀ (s t : Bool), s ≠ t →
      (∑ i : Fin j.val, if Γ ⟨j, i⟩ ≠ Δ ⟨j, i⟩ then
        ∑ c, orVec s Γ j i c * orVec t Δ j i c else 0) = 1 := by
    intro Γ Δ hl hr hΓ hΔ s t hst
    obtain ⟨i₀, hi₀, hg⟩ := (win_eq_true_iff Γ j).1 hΓ
    have hne : ((losers Γ j).filter (fun i => Γ ⟨j, i⟩ = true)).Nonempty :=
      ⟨i₀, mem_filter.2 ⟨hi₀, hg⟩⟩
    set m := ((losers Γ j).filter (fun i => Γ ⟨j, i⟩ = true)).min' hne with hm
    have hmem := mem_filter.1 (min'_mem _ hne)
    rw [← hm] at hmem
    have hΔm : Δ ⟨j, m⟩ = false := by
      cases hc : Δ ⟨j, m⟩
      · rfl
      · have := (win_eq_true_iff Δ j).2 ⟨m, hl ▸ hmem.1, hc⟩
        rw [hΔ] at this
        exact absurd this (by decide)
    have hpos : 0 < root Γ j := by
      unfold root
      have : 0 < (losers Γ j).card := card_pos.2 ⟨m, hmem.1⟩
      positivity
    rw [sum_eq_single m]
    · rw [if_pos (by rw [hmem.2, hΔm]; decide)]
      have hc : IsChosen Γ j m := ⟨hne, hm⟩
      have hmΔ : m ∈ losers Δ j := hl ▸ hmem.1
      simp only [Fintype.sum_bool, orVec, if_pos hmem.1, if_pos hmΔ, hΓ, hΔ, ← hr, hc]
      cases s <;> cases t <;> simp [hpos.ne'] at hst ⊢
    · intro i _ hi
      have : ¬ IsChosen Γ j i := by
        rintro ⟨_, e⟩
        exact hi e
      simp [orVec, hΓ, this]
    · simp
  cases hΓ : win (game Γ) j <;> cases hΔ : win (game Δ) j
  · rw [if_neg (by simp)]
    refine sum_eq_zero fun i _ => ?_
    simp [Fintype.sum_bool, orVec, hΓ, hΔ]
  · rw [if_pos (by simp)]
    have := key Δ Γ hl.symm hr.symm hΔ hΓ true false (by decide)
    rw [← this]
    refine sum_congr rfl fun i _ => ?_
    simp only [ne_comm (a := Γ ⟨j, i⟩), mul_comm]
  · rw [if_pos (by simp)]
    exact key Γ Δ hl hr hΓ hΔ false true (by decide)
  · rw [if_neg (by simp)]
    refine sum_eq_zero fun i _ => ?_
    simp [Fintype.sum_bool, orVec, hΓ, hΔ]

theorem sol_inner (Γ Δ : Tri n → Bool) (p : Tri n) :
    ∑ c, sol false Γ p c * sol true Δ p c =
      if pre Γ p.1 = pre Δ p.1 then ∑ c, orVec false Γ p.1 p.2 c * orVec true Δ p.1 p.2 c else 0 := by
  rw [Fintype.sum_prod_type]
  split_ifs with h
  · refine sum_congr rfl fun c _ => ?_
    rw [sum_eq_single (pre Γ p.1)]
    · simp [sol, ← h]
    · intro e _ he
      simp [sol, he]
    · simp
  · refine sum_eq_zero fun c _ => sum_eq_zero fun e _ => ?_
    unfold sol
    by_cases h1 : e = pre Γ p.1
    · have h2 : e ≠ pre Δ p.1 := fun h2 => h (h1.symm.trans h2)
      simp [h2]
    · simp [h1]

/-- The constraint of the filtered `γ₂` program. -/
theorem sol_constraint (Γ Δ : Tri n → Bool) :
    (∑ p : Tri n, if Γ p ≠ Δ p then ∑ c, sol false Γ p c * sol true Δ p c else 0) =
      if winVec Γ ≠ winVec Δ then 1 else 0 := by
  have hrow : ∀ j : Fin (n + 1), (∑ i : Fin j.val, if Γ ⟨j, i⟩ ≠ Δ ⟨j, i⟩ then
      ∑ c, sol false Γ ⟨j, i⟩ c * sol true Δ ⟨j, i⟩ c else 0) =
      if pre Γ j = pre Δ j ∧ win (game Γ) j ≠ win (game Δ) j then 1 else 0 := by
    intro j
    simp only [sol_inner]
    by_cases h : pre Γ j = pre Δ j
    · simp only [if_pos h, h, if_true, true_and]
      rw [row_sum h]
    · simp [h]
  rw [Fintype.sum_sigma]
  simp only [hrow]
  split_ifs with h
  · have hex : (univ.filter (fun j : Fin (n + 1) => win (game Γ) j ≠ win (game Δ) j)).Nonempty := by
      obtain ⟨j, hj⟩ := Function.ne_iff.1 h
      exact ⟨j, mem_filter.2 ⟨mem_univ _, hj⟩⟩
    set m := (univ.filter (fun j : Fin (n + 1) => win (game Γ) j ≠ win (game Δ) j)).min' hex with hm
    have hmd : win (game Γ) m ≠ win (game Δ) m := (mem_filter.1 (min'_mem _ hex)).2
    have hlt : ∀ j < m, win (game Γ) j = win (game Δ) j := by
      intro j hj
      by_contra c
      exact absurd (min'_le _ j (mem_filter.2 ⟨mem_univ _, c⟩)) (not_le.2 (hm ▸ hj))
    have hpre : pre Γ m = pre Δ m := by
      funext i
      unfold pre
      split_ifs with hi
      · exact hlt i hi
      · rfl
    rw [sum_eq_single m]
    · rw [if_pos ⟨hpre, hmd⟩]
    · intro j _ hj
      rw [if_neg]
      rintro ⟨hp, hd⟩
      have hmj : m < j := lt_of_le_of_ne (min'_le _ j (mem_filter.2 ⟨mem_univ _, hd⟩)) hj.symm
      have := congrFun hp m
      simp only [pre, if_pos hmj] at this
      exact hmd this
    · simp
  · refine sum_eq_zero fun j _ => if_neg fun c => c.2 ?_
    exact congrFun (not_not.1 h) j

theorem orVec_cost (side : Bool) (Γ : Tri n → Bool) (j : Fin (n + 1)) :
    ∑ i : Fin j.val, ∑ c, orVec side Γ j i c ^ 2 ≤ Real.sqrt j.val := by
  have hcard : (losers Γ j).card ≤ j.val := le_trans (card_filter_le _ _) (by simp)
  refine le_trans ?_ (Real.sqrt_le_sqrt (Nat.cast_le.2 hcard))
  have hsq : root Γ j ^ 2 = Real.sqrt (losers Γ j).card := Real.sq_sqrt (Real.sqrt_nonneg _)
  cases hw : win (game Γ) j
  · have : ∀ i : Fin j.val, ∑ c, orVec side Γ j i c ^ 2 =
        if i ∈ losers Γ j then (Real.sqrt (losers Γ j).card)⁻¹ else 0 := by
      intro i
      by_cases hi : i ∈ losers Γ j
      · cases side <;> simp [orVec, hi, hw, inv_pow, hsq]
      · simp [orVec, hi]
    simp only [this]
    rw [sum_ite_mem, univ_inter, sum_const, nsmul_eq_mul, ← div_eq_mul_inv, Real.div_sqrt]
  · obtain ⟨i₀, hi₀, hg⟩ := (win_eq_true_iff Γ j).1 hw
    have hne : ((losers Γ j).filter (fun i => Γ ⟨j, i⟩ = true)).Nonempty :=
      ⟨i₀, mem_filter.2 ⟨hi₀, hg⟩⟩
    set m := ((losers Γ j).filter (fun i => Γ ⟨j, i⟩ = true)).min' hne with hm
    have hmem := mem_filter.1 (min'_mem _ hne)
    rw [← hm] at hmem
    rw [sum_eq_single m]
    · have hc : IsChosen Γ j m := ⟨hne, hm⟩
      cases side <;> simp [orVec, hmem.1, hw, hc, hsq]
    · intro i _ hi
      have : ¬ IsChosen Γ j i := by
        rintro ⟨_, e⟩
        exact hi e
      simp [orVec, hw, this]
    · simp

theorem sol_cost (side : Bool) (Γ : Tri n → Bool) :
    ∑ p : Tri n, ∑ c, sol side Γ p c ^ 2 ≤ (n : ℝ) * Real.sqrt n := by
  rw [Fintype.sum_sigma]
  have h : ∀ j : Fin (n + 1), ∑ i : Fin j.val, ∑ c, sol side Γ ⟨j, i⟩ c ^ 2 ≤ Real.sqrt j.val := by
    intro j
    refine le_trans (le_of_eq (sum_congr rfl fun i _ => ?_)) (orVec_cost side Γ j)
    rw [Fintype.sum_prod_type]
    refine sum_congr rfl fun c _ => ?_
    rw [sum_eq_single (pre Γ j)]
    · simp [sol]
    · intro e _ he
      simp [sol, he]
    · simp
  refine le_trans (sum_le_sum fun j _ => h j) ?_
  rw [Fin.sum_univ_succ]
  simp only [Fin.val_zero, Nat.cast_zero, Real.sqrt_zero, zero_add]
  refine le_trans (sum_le_card_nsmul _ _ (Real.sqrt n) fun j _ => ?_) (by simp)
  exact Real.sqrt_le_sqrt (Nat.cast_le.2 (by simp))

/-- All values of a game have a solution of cost `n √n`. -/
theorem solves_winVec (n : ℕ) :
    Solves (fun Γ : Tri n → Bool => Γ) winVec (sol false) (sol true) ((n : ℝ) * Real.sqrt n) :=
  ⟨sol_constraint, sol_cost false, sol_cost true⟩

/-- **Theorem 3.** All values `Win(Γ, j)`, `j ≤ n`, are computed with error at most `1/3` by a quantum algorithm
with at most `C (n^{3/2} + 1)` queries, where `C` is the constant of the theorem of [5]. -/
theorem theorem3 (C : ℝ) (n : ℕ)
    (conv : StateConversionAt C (fun Γ : Tri n → Bool => Γ) winVec) :
    ∃ (A : Algo (Tri n) (Fin (n + 1) → Bool)) (T : ℕ), (T : ℝ) ≤ C * ((n : ℝ) * Real.sqrt n + 1) ∧
      A.Computes T (fun Γ : Tri n → Bool => Γ) winVec :=
  conv _ _ _ _ (by positivity) (solves_winVec n)

/-- Theorem 3 for the value `Win(Γ) = Win(Γ, n)`. -/
theorem theorem3_top (C : ℝ) (n : ℕ)
    (conv : StateConversionAt C (fun Γ : Tri n → Bool => Γ) winVec) :
    ∃ (A : Algo (Tri n) Bool) (T : ℕ), (T : ℝ) ≤ C * ((n : ℝ) * Real.sqrt n + 1) ∧
      A.Computes T (fun Γ : Tri n → Bool => Γ) (fun Γ => win (game Γ) n) := by
  obtain ⟨A, T, hT, hA⟩ := theorem3 C n conv
  exact ⟨A.map (fun w => w (Fin.last n)), T, hT, A.computes_map _ hA⟩

/-! ## The greedy independent set -/

/-- Membership of all vertices in the lexicographically first maximal independent set. -/
def setVec (G : {G : Fin (n + 1) × Fin (n + 1) → Bool // IsGraph G}) : Fin (n + 1) → Bool :=
  fun j => inL (graph G.1) j

/-- The game of a graph. -/
def toGame (G : Fin (n + 1) × Fin (n + 1) → Bool) : Tri n → Bool :=
  fun p => G (p.1, ⟨p.2.val, lt_trans p.2.isLt p.1.isLt⟩)

theorem setVec_eq (G : {G : Fin (n + 1) × Fin (n + 1) → Bool // IsGraph G}) (j : Fin (n + 1)) :
    setVec G j = !winVec (toGame G.1) j := by
  unfold setVec winVec
  rw [inL_eq]
  refine congrArg _ (win_congr (n := n) (fun a ha i hi => ?_) j (by omega))
  simp [graph, game, toGame, show a < n + 1 by omega, show i < n + 1 by omega, hi]

/-- The solution for a graph: the vectors of the game on the entries below the diagonal. -/
noncomputable def graphSol (side : Bool) (G : {G : Fin (n + 1) × Fin (n + 1) → Bool // IsGraph G})
    (p : Fin (n + 1) × Fin (n + 1)) (c : Bool × (Fin (n + 1) → Bool)) : ℝ :=
  if h : p.2.val < p.1.val then sol side (toGame G.1) ⟨p.1, ⟨p.2.val, h⟩⟩ c else 0

/-- A sum over all pairs that vanishes on and above the diagonal is a sum over the moves. -/
theorem sum_pairs (F : Fin (n + 1) × Fin (n + 1) → ℝ) (g : Tri n → ℝ)
    (hg : ∀ p : Tri n, F (p.1, ⟨p.2.val, lt_trans p.2.isLt p.1.isLt⟩) = g p)
    (h0 : ∀ p : Fin (n + 1) × Fin (n + 1), ¬ p.2.val < p.1.val → F p = 0) :
    ∑ p, F p = ∑ p, g p := by
  symm
  refine sum_of_injOn (fun p : Tri n => (p.1, ⟨p.2.val, lt_trans p.2.isLt p.1.isLt⟩)) ?_ (by simp)
    (fun p _ hp => ?_) (fun p _ => (hg p).symm)
  · rintro ⟨a, b⟩ _ ⟨c, d⟩ _ h
    simp only [Prod.mk.injEq, Fin.mk.injEq] at h
    obtain ⟨rfl, h2⟩ := h
    rw [Fin.ext h2]
  · refine h0 p fun h => hp ?_
    exact ⟨⟨p.1, ⟨p.2.val, h⟩⟩, by simp, rfl⟩

theorem solves_setVec (n : ℕ) :
    Solves (fun G : {G : Fin (n + 1) × Fin (n + 1) → Bool // IsGraph G} => G.1) setVec
      (graphSol false) (graphSol true) ((n : ℝ) * Real.sqrt n) := by
  have cost : ∀ side (G : {G : Fin (n + 1) × Fin (n + 1) → Bool // IsGraph G}),
      ∑ p, ∑ c, graphSol side G p c ^ 2 ≤ (n : ℝ) * Real.sqrt n := by
    intro side G
    rw [sum_pairs _ (fun p => ∑ c, sol side (toGame G.1) p c ^ 2)]
    · exact sol_cost side _
    · intro p
      simp [graphSol, p.2.isLt]
    · intro p hp
      simp [graphSol, hp]
  refine ⟨fun G H => ?_, cost false, cost true⟩
  have e : setVec G ≠ setVec H ↔ winVec (toGame G.1) ≠ winVec (toGame H.1) := by
    refine not_congr ⟨fun h => funext fun j => ?_, fun h => funext fun j => ?_⟩
    · have := congrFun h j
      rw [setVec_eq, setVec_eq] at this
      exact Bool.not_inj this
    · rw [setVec_eq, setVec_eq, h]
  simp only [e]
  rw [← sol_constraint]
  refine sum_pairs _ _ (fun p => ?_) (fun p hp => ?_)
  · simp only [graphSol, p.2.isLt, dif_pos, toGame, Fin.eta, ne_eq]
    rfl
  · simp [graphSol, hp]

/-- **Corollary 2, upper bound.** The lexicographically first maximal independent set of a graph on `n + 1`
vertices is computed with error at most `1/3` with at most `C (n^{3/2} + 1)` queries to the adjacency matrix. -/
theorem corollary2_upper (C : ℝ) (n : ℕ)
    (conv : StateConversionAt C
      (fun G : {G : Fin (n + 1) × Fin (n + 1) → Bool // IsGraph G} => G.1) setVec) :
    ∃ (A : Algo (Fin (n + 1) × Fin (n + 1)) (Fin (n + 1) → Bool)) (T : ℕ),
      (T : ℝ) ≤ C * ((n : ℝ) * Real.sqrt n + 1) ∧
      A.Computes T (fun G : {G : Fin (n + 1) × Fin (n + 1) → Bool // IsGraph G} => G.1) setVec :=
  conv _ _ _ _ (by positivity) (solves_setVec n)

/-- Corollary 2, upper bound, for the last vertex. -/
theorem corollary2_upper_last (C : ℝ) (n : ℕ)
    (conv : StateConversionAt C
      (fun G : {G : Fin (n + 1) × Fin (n + 1) → Bool // IsGraph G} => G.1) setVec) :
    ∃ (A : Algo (Fin (n + 1) × Fin (n + 1)) Bool) (T : ℕ),
      (T : ℝ) ≤ C * ((n : ℝ) * Real.sqrt n + 1) ∧
      A.Computes T (fun G : {G : Fin (n + 1) × Fin (n + 1) → Bool // IsGraph G} => G.1)
        (fun G => inL (graph G.1) n) := by
  obtain ⟨A, T, hT, hA⟩ := corollary2_upper C n conv
  exact ⟨A.map (fun w => w (Fin.last n)), T, hT, A.computes_map _ hA⟩

end GameLB
