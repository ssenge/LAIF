import MinCutLB.Main
import MinCutArray.NonVacuity

/-!
# Content of the hypotheses

For all admissible parameters and every order of the neighbour lists there is a quantum algorithm in the query model
that computes `λ`, `λ_st` and decides `λ < Λ`: it reads all `t d` bits, one query each. Reading the whole
array likewise computes `λ` on the class of graphs of Corollary 2. So the hypotheses on the algorithms are
satisfiable. No algorithm without queries does so, hence the conclusion of the lower bounds fails for a
wrong algorithm only because the hypothesis fails. The hypothesis `CountDegreeWith c` fails for `c = 2`.
-/

open Finset

namespace MinCutLB

open MinCutArray

variable {t d p : ℕ} [NeZero t] {T : ℕ} {S : Type} [Fintype S] [DecidableEq S]

/-! ## A reflection that maps basis states to superpositions -/

/-- For an involution `σ` that flips `side`, the matrix sending `e_s` to `(±e_s + e_{σ s}) / √2`. -/
noncomputable def hMat (σ : S → S) (side : S → Bool) : Matrix S S ℂ := fun a b =>
  ((Real.sqrt 2)⁻¹ : ℂ) * ((if b = a then (if side a then -1 else 1) else 0) + if b = σ a then 1 else 0)

theorem hMat_mulVec (σ : S → S) (side : S → Bool) (v : S → ℂ) (a : S) :
    (hMat σ side).mulVec v a = ((Real.sqrt 2)⁻¹ : ℂ) * ((if side a then -1 else 1) * v a + v (σ a)) := by
  simp only [Matrix.mulVec, dotProduct, hMat, mul_assoc, ← mul_sum, add_mul, sum_add_distrib, ite_mul,
    zero_mul, one_mul, sum_ite_eq', mem_univ, if_true]

theorem inv_sqrt_two : ((Real.sqrt 2)⁻¹ : ℂ) * ((Real.sqrt 2)⁻¹ : ℂ) = 2⁻¹ := by
  rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]
  norm_num

theorem hMat_mul_self (σ : S → S) (side : S → Bool) (hσ : ∀ a, σ (σ a) = a) (hside : ∀ a, side (σ a) = !side a) :
    hMat σ side * hMat σ side = 1 := by
  refine Matrix.ext_iff_mulVec.2 fun v => funext fun a => ?_
  rw [← Matrix.mulVec_mulVec, Matrix.one_mulVec, hMat_mulVec, hMat_mulVec, hMat_mulVec, hσ, hside]
  cases side a <;> simp only [Bool.not_false, Bool.not_true, if_true, Bool.false_eq_true, if_false] <;>
    linear_combination (2 * v a) * inv_sqrt_two

theorem hMat_unitary (σ : S → S) (side : S → Bool) (hσ : ∀ a, σ (σ a) = a) (hside : ∀ a, side (σ a) = !side a) :
    hMat σ side ∈ Matrix.unitaryGroup S ℂ := by
  have hH : star (hMat σ side) = hMat σ side := by
    ext a b
    rw [Matrix.star_apply]
    have h1 : (b = σ a) ↔ (a = σ b) := by
      constructor <;> intro h <;> rw [h, hσ]
    have h2 : (if a = b then (if side b then -1 else 1) else (0 : ℂ))
        = if b = a then (if side a then -1 else 1) else 0 := by
      by_cases h : a = b
      · subst h; rfl
      · rw [if_neg h, if_neg (Ne.symm h)]
    have h3 : (if a = σ b then (1 : ℂ) else 0) = if b = σ a then 1 else 0 := if_congr h1.symm rfl rfl
    have hreal : ∀ (c : Prop) [Decidable c] (s : Bool),
        star (if c then (if s then -1 else 1) else (0 : ℂ)) = if c then (if s then -1 else 1) else 0 := by
      intro c _ s
      split_ifs <;> simp
    have hreal' : ∀ (c : Prop) [Decidable c], star (if c then (1 : ℂ) else 0) = if c then 1 else 0 := by
      intro c _
      split_ifs <;> simp
    unfold hMat
    rw [star_mul', star_add, hreal, hreal', h2, h3]
    congr 1
    rw [Complex.star_def, map_inv₀, Complex.conj_ofReal]
  rw [Matrix.mem_unitaryGroup_iff, hH]
  exact hMat_mul_self σ side hσ hside

/-! ## The algorithm that reads every bit -/

section Read

variable {V B : Type} [DecidableEq V] [Fintype B] [DecidableEq B]

variable (B)

/-- The number of questions. -/
abbrev nBits : ℕ := Fintype.card B

/-- The basis: the index of the question to be asked next and one memory bit for each question. -/
abbrev RState := Fin (nBits B) × (Fin (nBits B) → Bool)

/-- The `j`-th question. -/
noncomputable def bitAt (j : Fin (nBits B)) : B := (Fintype.equivFin B).symm j

variable {B}

/-- Flip the `j`-th memory bit. -/
def flip (j : Fin (nBits B)) (s : RState B) : RState B := (s.1, Function.update s.2 j (!s.2 j))

theorem flip_flip (j : Fin (nBits B)) (s : RState B) : flip j (flip j s) = s := by
  simp [flip]

noncomputable def hadamard (j : Fin (nBits B)) : Matrix.unitaryGroup (RState B) ℂ :=
  ⟨hMat (flip j) (fun s => s.2 j), hMat_unitary _ _ (flip_flip j) (fun s => by simp [flip])⟩

/-- A permutation matrix of an involution. -/
def swapMat (f : RState B → RState B) : Matrix (RState B) (RState B) ℂ :=
  fun a b => if b = f a then 1 else 0

theorem swapMat_mulVec (f : RState B → RState B) (v : RState B → ℂ) (a : RState B) :
    (swapMat f).mulVec v a = v (f a) := by
  simp only [Matrix.mulVec, dotProduct, swapMat, ite_mul, one_mul, zero_mul, sum_ite_eq', mem_univ, if_true]

theorem swapMat_unitary (f : RState B → RState B) (hf : ∀ a, f (f a) = a) :
    swapMat f ∈ Matrix.unitaryGroup (RState B) ℂ := by
  have hH : star (swapMat f) = swapMat f := by
    ext a b
    rw [Matrix.star_apply]
    have h1 : (a = f b) ↔ (b = f a) := by
      constructor <;> intro h <;> rw [h, hf]
    simp only [swapMat, h1]
    split_ifs <;> simp
  rw [Matrix.mem_unitaryGroup_iff, hH]
  refine Matrix.ext_iff_mulVec.2 fun v => funext fun a => ?_
  rw [← Matrix.mulVec_mulVec, Matrix.one_mulVec, swapMat_mulVec, swapMat_mulVec, hf]

/-- Move the query index from `j` to `j'`. -/
def advance (j j' : Fin (nBits B)) : RState B → RState B := fun s => (Equiv.swap j j' s.1, s.2)

noncomputable def move (j j' : Fin (nBits B)) : Matrix.unitaryGroup (RState B) ℂ :=
  ⟨swapMat (advance j j'), swapMat_unitary _ (fun s => by simp [advance])⟩

variable [hN : NeZero (nBits B)]

/-- A natural number as a cell index. -/
def idx (m : ℕ) : Fin (nBits B) := Fin.ofNat (nBits B) m

/-- Ask, for every `b`, whether the answer at position `pos b` is `target b`, and output `f` of the answers. -/
noncomputable def reader (pos : B → QPos V) (target : B → Ans V) (f : (B → Bool) → ℕ) :
    QAlg V (nBits B) (RState B) where
  pos s := pos (bitAt B s.1)
  phase s r := if s.2 s.1 = true ∧ r = target (bitAt B s.1) then -1 else 1
  normSq_phase s r := by split_ifs <;> simp
  U k :=
    if k.val = 0 then hadamard (idx 0)
    else if k.val < nBits B then hadamard (idx k.val) * move (idx (k.val - 1)) (idx k.val) * hadamard (idx (k.val - 1))
    else hadamard (idx (k.val - 1))
  init := (idx 0, fun _ => false)
  out s := f fun b => s.2 (Fintype.equivFin B b)

variable (pos : B → QPos V) (target : B → Ans V)

/-- The true answers to the questions on the array `a`. -/
def answers (a : AdjArray V) : B → Bool := fun b => decide (a.entry (pos b) = target b)

/-- The memory after `k` queries: the first `k` bits of `x`. -/
noncomputable def memory (x : B → Bool) (k : ℕ) : Fin (nBits B) → Bool :=
  fun j => if j.val < k then x (bitAt B j) else false

theorem idx_val {m : ℕ} (hm : m < nBits B) : (idx (B := B) m).val = m := by
  unfold idx
  rw [Fin.val_ofNat]
  exact Nat.mod_eq_of_lt hm

theorem memory_succ (x : B → Bool) (k : ℕ) (hk : k < nBits B) :
    memory x (k + 1) = Function.update (memory x k) (idx k) (x (bitAt B (idx k))) := by
  funext j
  by_cases h : j = idx k
  · subst h
    simp [memory, idx_val hk]
  · have hne : j.val ≠ k := fun h' => h (Fin.ext (by rw [idx_val hk, h']))
    have : j.val < k + 1 ↔ j.val < k := by omega
    simp [memory, h, this]

/-- The query turns the superposition for bit `0` into the superposition for the true bit. -/
theorem oracle_hadamard (f : (B → Bool) → ℕ) (a : AdjArray V)
    (j : Fin (nBits B)) (y : Fin (nBits B) → Bool) (hy : y j = false) :
    (fun s => (reader pos target f).oracle a s * (hadamard j).val.mulVec (Pi.single (j, y) 1) s)
      = (hadamard j).val.mulVec (Pi.single (j, Function.update y j (answers pos target a (bitAt B j))) 1) := by
  obtain ⟨x, hx⟩ : ∃ x, answers pos target a = x := ⟨_, rfl⟩
  rw [hx]
  funext s
  obtain ⟨k, z⟩ := s
  change _ * (hMat _ _).mulVec _ _ = (hMat _ _).mulVec _ _
  rw [hMat_mulVec, hMat_mulVec]
  by_cases hk : k = j
  swap
  · simp [flip, Prod.ext_iff, hk]
  subst hk
  have hor : (reader pos target f).oracle a (k, z)
      = if z k = true ∧ x (bitAt B k) = true then -1 else 1 := by
    subst hx
    simp only [QAlg.oracle, reader, answers, decide_eq_true_eq]
  rw [hor]
  have hz : ∀ w : Fin (nBits B) → Bool, z = w ↔ z k = w k ∧ ∀ i, i ≠ k → z i = w i := by
    intro w
    constructor
    · rintro rfl
      exact ⟨rfl, fun _ _ => rfl⟩
    · rintro ⟨h1, h2⟩
      funext i
      by_cases hi : i = k
      · rw [hi, h1]
      · exact h2 i hi
  have hflip : ∀ w : Fin (nBits B) → Bool, Function.update z k (!z k) = w
      ↔ (!z k) = w k ∧ ∀ i, i ≠ k → z i = w i := by
    intro w
    rw [Function.update_eq_iff]
  have hw : ∀ i, i ≠ k → Function.update y k (x (bitAt B k)) i = y i := fun i hi =>
    Function.update_of_ne hi _ _
  have hrest : (∀ i, i ≠ k → z i = Function.update y k (x (bitAt B k)) i) ↔ ∀ i, i ≠ k → z i = y i :=
    forall₂_congr fun i hi => by rw [hw i hi]
  simp only [flip, Pi.single_apply, Prod.mk.injEq, true_and, hz y, hz (Function.update y k _), hflip,
    Function.update_self, hy, hrest]
  by_cases hr : ∀ i, i ≠ k → z i = y i
  · simp only [eq_true hr, and_true]
    rcases Bool.eq_false_or_eq_true (z k) with hzk | hzk <;>
      rcases Bool.eq_false_or_eq_true (x (bitAt B k)) with hxk | hxk <;> simp [hzk, hxk]
  · simp only [eq_false hr, and_false, if_false, add_zero, mul_zero]

theorem hadamard_hadamard (j : Fin (nBits B)) (v : RState B → ℂ) :
    (hadamard j).val.mulVec ((hadamard j).val.mulVec v) = v := by
  rw [Matrix.mulVec_mulVec]
  change (hMat (flip j) (fun s => s.2 j) * hMat (flip j) (fun s => s.2 j)).mulVec v = v
  rw [hMat_mul_self _ _ (flip_flip j) (fun s => by simp [flip]), Matrix.one_mulVec]

theorem move_single (j j' : Fin (nBits B)) (y : Fin (nBits B) → Bool) :
    (move j j').val.mulVec (Pi.single (j, y) 1) = Pi.single (j', y) 1 := by
  funext s
  change (swapMat _).mulVec _ s = _
  rw [swapMat_mulVec]
  obtain ⟨k, z⟩ := s
  simp only [advance, Pi.single_apply, Prod.mk.injEq]
  refine if_congr (and_congr_left fun _ => ?_) rfl rfl
  rw [Equiv.swap_apply_eq_iff, Equiv.swap_apply_left]

/-- Before the last query is finished, the state is the superposition at the current cell. -/
theorem reader_state (f : (B → Bool) → ℕ) (a : AdjArray V) :
    ∀ (k : ℕ) (hk : k < nBits B),
      (reader pos target f).state a k hk.le
        = (hadamard (idx k)).val.mulVec (Pi.single (idx k, memory (answers pos target a) k) 1) := by
  intro k
  induction k with
  | zero =>
    intro hk
    have hm : memory (answers pos target a) 0 = fun _ => false := by
      funext j
      simp [memory]
    rw [hm]
    rfl
  | succ k ih =>
    intro hk
    have hk' : k < nBits B := by omega
    have hy : memory (answers pos target a) k (idx k) = false := by simp [memory, idx_val hk']
    have hU : (reader pos target f).U ⟨k + 1, Nat.succ_lt_succ hk.le⟩
        = hadamard (idx (k + 1)) * move (idx k) (idx (k + 1)) * hadamard (idx k) := by
      simp only [reader, Nat.add_one_ne_zero, if_false, if_pos hk, Nat.add_sub_cancel]
    simp only [QAlg.state]
    rw [ih hk', hU, oracle_hadamard pos target f a (idx k) _ hy, ← memory_succ (answers pos target a) k hk']
    simp only [Submonoid.coe_mul, ← Matrix.mulVec_mulVec]
    rw [hadamard_hadamard, move_single]

/-- After all queries the memory holds `x`. -/
theorem reader_final (f : (B → Bool) → ℕ) (a : AdjArray V) :
    (reader pos target f).state a (nBits B) le_rfl
      = Pi.single (idx (nBits B - 1), memory (answers pos target a) (nBits B)) 1 := by
  have key : ∀ (n : ℕ) (hn : n + 1 = nBits B),
      (reader pos target f).state a (n + 1) hn.le = Pi.single (idx n, memory (answers pos target a) (n + 1)) 1 := by
    intro n hn
    have hn' : n < nBits B := by omega
    have hy : memory (answers pos target a) n (idx n) = false := by simp [memory, idx_val hn']
    have hU : (reader pos target f).U ⟨n + 1, by omega⟩ = hadamard (idx n) := by
      simp only [reader, Nat.add_one_ne_zero, if_false, Nat.add_sub_cancel,
        if_neg (show ¬ n + 1 < nBits B by omega)]
    simp only [QAlg.state]
    rw [reader_state pos target f a n hn', hU, oracle_hadamard pos target f a (idx n) _ hy, ← memory_succ (answers pos target a) n hn',
      hadamard_hadamard]
  have hpos : 0 < nBits B := Nat.pos_of_ne_zero hN.out
  have all : ∀ (m : ℕ) (hm : m = nBits B), (reader pos target f).state a m hm.le
      = Pi.single (idx (m - 1), memory (answers pos target a) m) 1 := by
    intro m hm
    obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, by omega⟩
    simpa using key n hm
  exact all _ rfl

/-- The reader outputs `f` of the true answers with certainty. -/
theorem reader_prob (f : (B → Bool) → ℕ) (a : AdjArray V) (P : ℕ → Prop) [DecidablePred P]
    (h : P (f (answers pos target a))) : (reader pos target f).prob a P = 1 := by
  have hout : (reader pos target f).out (idx (nBits B - 1), memory (answers pos target a) (nBits B))
      = f (answers pos target a) := by
    change f _ = f _
    congr 1
    funext b
    have hlt : ((Fintype.equivFin B) b).val < nBits B := Fin.isLt _
    simp only [memory, hlt, if_true, bitAt, Equiv.symm_apply_apply]
  unfold QAlg.prob
  rw [reader_final, sum_eq_single (idx (nBits B - 1), memory (answers pos target a) (nBits B))]
  · rw [hout, if_pos h]
    simp
  · intro b _ hb
    rw [Pi.single_eq_of_ne hb]
    simp
  · simp

end Read

/-! ## The family: one question for each cell -/

/-- The position holding the edge of cell `c` at its vertex in class `A`. -/
def cellPos (e : Order t d p) (c : Cell t d) : QPos (Vx t) :=
  .inr ((.A, c.1), ((e (.A, c.1)).symm (.inr (.inl ⟨c, by simp [corner]⟩))).val)

/-- The answer at that position when the bit of the cell is `1`. -/
def cellAns (c : Cell t d) : Ans (Vx t) := .inr (some ((.B, corner .B c), 1))

theorem answers_cell (e : Order t d p) (x : Cell t d → Bool) :
    answers (cellPos e) cellAns (arr e x) = x := by
  funext c
  have hlt := ((e (.A, c.1)).symm (.inr (.inl ⟨c, by simp [corner]⟩))).2
  have h : (arr e x).entry (cellPos e c) = .inr (some ((mate (x c) .A, corner (mate (x c) .A) c), 1)) := by
    simp only [cellPos, AdjArray.entry, arr, hlt, ↓reduceDIte, Fin.eta, Equiv.apply_symm_apply]
    rfl
  unfold answers
  rw [h]
  cases x c <;> simp [mate, cellAns, corner]

theorem cells_ne_zero (h : Params t d p) : NeZero (nBits (Cell t d)) := by
  refine ⟨?_⟩
  have := h.cells
  have := h.pos
  have hc : nBits (Cell t d) = t * d := by simp [ZMod.card]
  omega

/-- The hypothesis on the algorithm is satisfiable, for each of the three problems, with `t d` queries. -/
theorem exists_algorithm (h : Params t d p) (e : Order t d p) :
    (∃ q : QAlg (Vx t) (nBits (Cell t d)) (RState (Cell t d)), ComputesLambda h e q) ∧
    (∃ q : QAlg (Vx t) (nBits (Cell t d)) (RState (Cell t d)), ComputesST h e q) ∧
    (∃ q : QAlg (Vx t) (nBits (Cell t d)) (RState (Cell t d)), DecidesLT h e q) := by
  have := cells_ne_zero h
  have promise_le : ∀ x : Cell t d → Bool, Promise p x → weight x ≤ p + 1 := by
    intro x hx
    rcases hx with hx | hx <;> omega
  have hcut : ∀ x : Cell t d → Bool, weight x ≤ p + 1 → ∀ m, (graph p h.lt x).IsMinCut m →
      m = min (2 * p) (2 * weight x) := by
    intro x hx m hm
    obtain ⟨⟨X, hX, hX', hc⟩, hmin⟩ := hm
    obtain ⟨⟨Y, hY, hY', hc'⟩, hmin'⟩ := isMinCut h x hx
    have h1 := hmin Y hY hY'
    have h2 := hmin' X hX hX'
    omega
  have hst : ∀ x : Cell t d → Bool, weight x ≤ p + 1 → ∀ m,
      IsMinSTCut (graph p h.lt x) (src t) (tgt t) m → m = min (2 * p) (2 * weight x) := by
    intro x hx m hm
    obtain ⟨⟨X, hX, hX', hc⟩, hmin⟩ := hm
    obtain ⟨⟨Y, hY, hY', hc'⟩, hmin'⟩ := isMinSTCut h x hx
    have h1 := hmin Y hY hY'
    have h2 := hmin' X hX hX'
    omega
  refine ⟨⟨reader (cellPos e) cellAns fun x => min (2 * p) (2 * weight x), ?_⟩,
    ⟨reader (cellPos e) cellAns fun x => min (2 * p) (2 * weight x), ?_⟩,
    ⟨reader (cellPos e) cellAns fun x => if min (2 * p) (2 * weight x) < 2 * p then 1 else 0, ?_⟩⟩
  · intro x hx m hm
    rw [reader_prob]
    · norm_num
    · rw [answers_cell]
      exact (hcut x (promise_le x hx) m hm).symm
  · intro x hx m hm
    rw [reader_prob]
    · norm_num
    · rw [answers_cell]
      exact (hst x (promise_le x hx) m hm).symm
  · intro x hx m hm
    rw [reader_prob]
    · norm_num
    · rw [answers_cell]
      rw [hcut x (promise_le x hx) m hm]

/-! ## The class of graphs of Corollary 2 -/

section Class

variable {V : Type} [Fintype V] [DecidableEq V]

/-- The size of a cut read from the answers to the questions "is `u` the `i`-th neighbour of `v`". -/
def cutOfAnswers (y : V × Fin (Fintype.card V) × V → Bool) (X : Finset V) : ℕ :=
  ∑ u ∈ X, ∑ v ∈ Xᶜ, if ∃ i, y (u, i, v) = true then 1 else 0

theorem cutOfAnswers_eq (G : WGraph V) (a : AdjArray V) (hG : G.RatioAtMost 1) (ha : G.Represents a)
    (X : Finset V) :
    cutOfAnswers (answers (fun b => .inr (b.1, b.2.1.val)) (fun b => .inr (some (b.2.2, 1))) a) X = G.cut X := by
  refine sum_congr rfl fun u _ => sum_congr rfl fun v _ => ?_
  have hdeg : a.deg u ≤ Fintype.card V := by
    have hex : ∀ i : Fin (a.deg u), ∃ w, a.nbr u i.val = some (w, G.w u w) := fun i => by
      obtain ⟨w, hw, _⟩ := (ha u).1 i.val i.2
      exact ⟨w, hw⟩
    choose f hf using hex
    have hf' : Function.Injective f := fun i j hij => by
      refine Fin.ext ((ha u).2.2.1 i.val j.val (f i) (G.w u (f i)) (G.w u (f i)) (hf i) ?_)
      rw [hij]
      exact hf j
    simpa using Fintype.card_le_of_injective f hf'
  have key : (∃ i : Fin (Fintype.card V), a.nbr u i.val = some (v, 1)) ↔ G.w u v = 1 := by
    constructor
    · rintro ⟨i, hi⟩
      by_cases hlt : i.val < a.deg u
      · obtain ⟨w, hw, _⟩ := (ha u).1 i.val hlt
        rw [hi] at hw
        have h1 : v = w := congrArg Prod.fst (Option.some.inj hw)
        have h2 : 1 = G.w u w := congrArg Prod.snd (Option.some.inj hw)
        rw [h1, ← h2]
      · rw [(ha u).2.1 i.val (Nat.not_lt.1 hlt)] at hi
        cases hi
    · intro h1
      obtain ⟨i, c, hi⟩ := (ha u).2.2.2 v (by omega)
      have hlt : i < a.deg u := by
        by_contra hlt
        rw [(ha u).2.1 i (Nat.not_lt.1 hlt)] at hi
        cases hi
      obtain ⟨w, hw, _⟩ := (ha u).1 i hlt
      rw [hi] at hw
      have h2 : v = w := congrArg Prod.fst (Option.some.inj hw)
      have h3 : c = G.w u w := congrArg Prod.snd (Option.some.inj hw)
      refine ⟨⟨i, lt_of_lt_of_le hlt hdeg⟩, ?_⟩
      show a.nbr u i = some (v, 1)
      rw [hi, h3, ← h2, h1]
  have h01 : G.w u v = 0 ∨ G.w u v = 1 := by
    rcases hG u v with h | h
    · exact Or.inl h
    · exact Or.inr (by omega)
  simp only [answers, AdjArray.entry, decide_eq_true_eq, Sum.inr.injEq, key]
  rcases h01 with h | h <;> simp [h]

/-- The hypothesis of Corollary 2 on the algorithm is satisfiable: reading the whole array computes `λ` on the
class. -/
theorem exists_class_algorithm [Nonempty V] (δ Λ : ℕ) :
    ∃ (T : ℕ) (S : Type) (_ : Fintype S) (_ : DecidableEq S) (q : QAlg V T S), ComputesOnClass δ Λ q := by
  have : NeZero (nBits (V × Fin (Fintype.card V) × V)) := by
    refine ⟨?_⟩
    have : Nonempty (Fin (Fintype.card V)) := ⟨⟨0, Fintype.card_pos⟩⟩
    exact Fintype.card_ne_zero
  refine ⟨_, _, inferInstance, inferInstance,
    reader (B := V × Fin (Fintype.card V) × V) (fun b => .inr (b.1, b.2.1.val))
      (fun b => .inr (some (b.2.2, 1)))
      (fun y => sInf {m | ∃ X : Finset V, X.Nonempty ∧ Xᶜ.Nonempty ∧ cutOfAnswers y X = m}), ?_⟩
  intro G a m hG ha hm
  rw [reader_prob]
  · norm_num
  · simp only [cutOfAnswers_eq G a hG.simple ha]
    obtain ⟨⟨X, hX, hX', hc⟩, hmin⟩ := hm
    refine le_antisymm (Nat.sInf_le ⟨X, hX, hX', hc⟩) (le_csInf ⟨m, X, hX, hX', hc⟩ ?_)
    rintro k ⟨Y, hY, hY', rfl⟩
    exact hmin Y hY hY'

end Class

/-! ## Instances -/

/-- There are inputs of both Hamming weights. -/
theorem exists_weight (w : ℕ) (hw : w ≤ t * d) : ∃ x : Cell t d → Bool, weight x = w := by
  have hc : Fintype.card (Cell t d) = t * d := by simp [ZMod.card]
  obtain ⟨s, _, hs⟩ := exists_subset_card_eq (s := (univ : Finset (Cell t d))) (n := w) (by rw [card_univ, hc]; exact hw)
  refine ⟨fun c => decide (c ∈ s), ?_⟩
  have : ∀ c : Cell t d, ind (decide (c ∈ s)) = if c ∈ s then 1 else 0 := by
    intro c
    by_cases h : c ∈ s <;> simp [ind, h]
  simp only [weight, this]
  rw [sum_boole, filter_univ_mem, hs]
  rfl

/-- A concrete instance: `n = 25`, `δ = 4`, `Λ = 2`. The parameters are admissible, both promise classes are
inhabited, and the edge connectivities are `0` and `2`. -/
theorem instance_exists : ∃ h : Params 5 4 1, ∃ x y : Cell 5 4 → Bool,
    Promise 1 x ∧ Promise 1 y ∧ (graph 1 h.lt x).IsMinCut 0 ∧ (graph 1 h.lt y).IsMinCut 2 := by
  have h : Params 5 4 1 := ⟨⟨2, rfl⟩, le_rfl, le_rfl, le_rfl, le_rfl⟩
  obtain ⟨x, hx⟩ := exists_weight (t := 5) (d := 4) 0 (by norm_num)
  obtain ⟨y, hy⟩ := exists_weight (t := 5) (d := 4) 2 (by norm_num)
  refine ⟨h, x, y, Or.inl (by omega), Or.inr hy, ?_, ?_⟩
  · have := isMinCut h x (by omega)
    rwa [hx] at this
  · have := isMinCut h y (by omega)
    rwa [hy] at this

/-- The conclusion fails for a wrong algorithm: without queries no algorithm computes `λ`. -/
theorem no_zero_query_algorithm (h : Params t d p) (e : Order t d p) (q : QAlg (Vx t) 0 S) :
    ¬ ComputesLambda h e q := by
  intro hq
  have hN := h.cells
  have hp := h.pos
  obtain ⟨x, hx⟩ := exists_weight (t := t) (d := d) (p - 1) (by omega)
  obtain ⟨y, hy⟩ := exists_weight (t := t) (d := d) (p + 1) (by omega)
  have h1 := hq x (Or.inl (by omega)) _ (isMinCut h x (by omega))
  have h2 := hq y (Or.inr hy) _ (isMinCut h y hy.le)
  have same : ∀ (P : ℕ → Prop) [DecidablePred P], q.prob (arr e x) P = q.prob (arr e y) P := by
    intro P _
    rfl
  rw [← same] at h2
  have h3 := q.prob_add_le (arr e x) (· = min (2 * p) (2 * weight x)) (· = min (2 * p) (2 * weight y))
    (fun m hm hm' => by omega)
  linarith

/-- The degree bound is a real constraint: it fails for the constant `2`. -/
theorem countDegree_not_trivial : ¬ CountDegreeWith 2 := not_countDegreeWith_two

end MinCutLB
