import QueryModel
import SmallCut.Certificate

/-!
# The adjacency array model and reasoning rules for query programs

The graph is given by neighbour lists `arr v`. The queries are: the degree of a vertex and the `i`-th entry of a
list (cost 1 each); the search `find X P ℓ` over a set `X` of list positions for an entry leading to a vertex `w`
with `P u w` (the answer carries the number of queries it used); and `charge t`, of cost `t`, by which a program
pays for that number.
-/

open Classical
open scoped ENNReal

namespace SmallCut

open QueryModel QueryModel.Prog

/-! ## Expectations -/

section Generic

variable {Q : Type} {R : Q → Type} {α β : Type} (ans : (q : Q) → PMF (R q)) (cost : Q → ℕ)

/-- Expectation of `g (output) (cost)`. -/
noncomputable def Ex (p : Prog Q R α) (g : α → ℕ → ℝ≥0∞) : ℝ≥0∞ :=
  ∑' x, eval ans cost p x * g x.1 x.2

theorem tsum_bind_mul {a b : Type*} (p : PMF a) (f : a → PMF b) (g : b → ℝ≥0∞) :
    ∑' y, (p.bind f) y * g y = ∑' x, p x * ∑' y, f x y * g y := by
  calc ∑' y, (p.bind f) y * g y = ∑' y, ∑' x, p x * f x y * g y := by
        refine tsum_congr fun y => ?_
        rw [PMF.bind_apply, ENNReal.tsum_mul_right]
    _ = ∑' x, ∑' y, p x * f x y * g y := ENNReal.tsum_comm
    _ = _ := by
        refine tsum_congr fun x => ?_
        rw [← ENNReal.tsum_mul_left]
        exact tsum_congr fun y => mul_assoc _ _ _

theorem tsum_pure_mul {a : Type*} (x : a) (g : a → ℝ≥0∞) : ∑' y, (PMF.pure x) y * g y = g x := by
  rw [tsum_eq_single x]
  · simp
  · intro y hy; simp [hy]

theorem tsum_map_mul {a b : Type*} (p : PMF a) (f : a → b) (g : b → ℝ≥0∞) :
    ∑' y, (p.map f) y * g y = ∑' x, p x * g (f x) := by
  rw [← PMF.bind_pure_comp, tsum_bind_mul]
  simp only [Function.comp, tsum_pure_mul]

@[simp] theorem Ex_pure (a : α) (g : α → ℕ → ℝ≥0∞) : Ex ans cost (Prog.pure a) g = g a 0 := by
  unfold Ex
  rw [eval, tsum_pure_mul]

theorem Ex_query (q : Q) (k : R q → Prog Q R α) (g : α → ℕ → ℝ≥0∞) :
    Ex ans cost (Prog.query q k) g
      = ∑' r, ans q r * Ex ans cost (k r) (fun a n => g a (n + cost q)) := by
  unfold Ex
  rw [eval, tsum_bind_mul]
  refine tsum_congr fun r => ?_
  rw [tsum_map_mul]

theorem Ex_bind (p : Prog Q R α) (f : α → Prog Q R β) (g : β → ℕ → ℝ≥0∞) :
    Ex ans cost (Prog.bind p f) g
      = Ex ans cost p (fun a n => Ex ans cost (f a) (fun b m => g b (m + n))) := by
  induction p generalizing g with
  | pure a => simp [Prog.bind]
  | query q k ih =>
    simp only [Prog.bind, Ex_query]
    refine tsum_congr fun r => ?_
    rw [ih]
    simp only [add_assoc]

theorem Ex_mono_supp (p : Prog Q R α) {g g' : α → ℕ → ℝ≥0∞}
    (h : ∀ a n, g a n ≤ g' a n) : Ex ans cost p g ≤ Ex ans cost p g' :=
  ENNReal.tsum_le_tsum fun x => mul_le_mul' le_rfl (h _ _)

theorem tsum_le_of_supp {a : Type*} (p : PMF a) (g : a → ℝ≥0∞) (B : ℝ≥0∞)
    (h : ∀ x ∈ p.support, g x ≤ B) : ∑' x, p x * g x ≤ B := by
  calc ∑' x, p x * g x ≤ ∑' x, p x * B := by
        refine ENNReal.tsum_le_tsum fun x => ?_
        by_cases hx : x ∈ p.support
        · exact mul_le_mul' le_rfl (h x hx)
        · rw [PMF.mem_support_iff, not_not] at hx; simp [hx]
    _ = B := by rw [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]

theorem Ex_le_const (p : Prog Q R α) (g : α → ℕ → ℝ≥0∞) (B : ℝ≥0∞) (h : ∀ a n, g a n ≤ B) :
    Ex ans cost p g ≤ B :=
  tsum_le_of_supp _ _ _ (fun x _ => h x.1 x.2)

theorem Ex_add_const (p : Prog Q R α) (g : α → ℕ → ℝ≥0∞) (c : ℝ≥0∞) :
    Ex ans cost p (fun a n => g a n + c) = Ex ans cost p g + c := by
  unfold Ex
  simp only [mul_add]
  rw [ENNReal.tsum_add, ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]

theorem Ex_ind_le_one (p : Prog Q R α) (P : α → ℕ → Prop) :
    Ex ans cost p (fun a n => if P a n then 0 else 1) ≤ 1 :=
  Ex_le_const ans cost p _ 1 (fun a n => by split_ifs <;> simp)

theorem Ex_mono_on (p : Prog Q R α) {g g' : α → ℕ → ℝ≥0∞}
    (h : ∀ x ∈ (eval ans cost p).support, g x.1 x.2 ≤ g' x.1 x.2) :
    Ex ans cost p g ≤ Ex ans cost p g' := by
  refine ENNReal.tsum_le_tsum fun x => ?_
  by_cases hx : x ∈ (eval ans cost p).support
  · exact mul_le_mul' le_rfl (h x hx)
  · rw [PMF.mem_support_iff, not_not] at hx; simp [hx]

/-! ## Failure probability -/

/-- `post` fails for the output and cost with probability at most `ε`. -/
def Tri (p : Prog Q R α) (post : α → ℕ → Prop) (ε : ℝ≥0∞) : Prop :=
  Ex ans cost p (fun a n => if post a n then 0 else 1) ≤ ε

variable {ans cost}

theorem Tri.pure {a : α} {post : α → ℕ → Prop} (h : post a 0) (ε : ℝ≥0∞) :
    Tri ans cost (Prog.pure a) post ε := by
  simp [Tri, h]

theorem Tri.mono {p : Prog Q R α} {post post' : α → ℕ → Prop} {ε ε' : ℝ≥0∞}
    (h : Tri ans cost p post ε) (hp : ∀ a n, post a n → post' a n) (he : ε ≤ ε') :
    Tri ans cost p post' ε' := by
  refine le_trans (Ex_mono_supp ans cost p fun a n => ?_) (le_trans h he)
  by_cases h1 : post a n
  · simp [h1, hp a n h1]
  · simp only [h1, if_false]; split_ifs <;> simp

theorem Tri.bind {p : Prog Q R α} {f : α → Prog Q R β} {P : α → ℕ → Prop} {post : β → ℕ → Prop}
    {ε₁ ε₂ : ℝ≥0∞} (h : Tri ans cost p P ε₁)
    (hf : ∀ a n, P a n → Tri ans cost (f a) (fun b m => post b (m + n)) ε₂) :
    Tri ans cost (Prog.bind p f) post (ε₁ + ε₂) := by
  unfold Tri at h ⊢
  rw [Ex_bind]
  calc _ ≤ Ex ans cost p (fun a n => (if P a n then 0 else 1) + ε₂) := by
        refine Ex_mono_supp ans cost p fun a n => ?_
        by_cases hP : P a n
        · simp only [hP, if_true, zero_add]; exact hf a n hP
        · simp only [hP, if_false]
          refine le_trans ?_ le_self_add
          exact Ex_ind_le_one _ _ _ _
    _ = Ex ans cost p (fun a n => if P a n then 0 else 1) + ε₂ := Ex_add_const _ _ _ _ _
    _ ≤ ε₁ + ε₂ := add_le_add h le_rfl

/-- One query: the answer is in `good` except with probability at most `δ`. -/
theorem Tri.query {q : Q} {k : R q → Prog Q R α} {post : α → ℕ → Prop} {ε δ : ℝ≥0∞}
    (good : R q → Prop) (hg : (ans q).toOuterMeasure {r | ¬ good r} ≤ δ)
    (hk : ∀ r ∈ (ans q).support, good r → Tri ans cost (k r) (fun a n => post a (n + cost q)) ε) :
    Tri ans cost (Prog.query q k) post (ε + δ) := by
  unfold Tri
  rw [Ex_query]
  calc _ ≤ ∑' r, (ans q r * ε + Set.indicator {r | ¬ good r} (ans q) r) := by
        refine ENNReal.tsum_le_tsum fun r => ?_
        by_cases hr : r ∈ (ans q).support
        · by_cases hgr : good r
          · exact le_trans (mul_le_mul' le_rfl (hk r hr hgr)) le_self_add
          · refine le_trans ?_ le_add_self
            rw [Set.indicator_of_mem (by exact hgr)]
            calc _ ≤ ans q r * 1 := mul_le_mul' le_rfl
                  (Ex_ind_le_one _ _ _ _)
              _ = _ := mul_one _
        · rw [PMF.mem_support_iff, not_not] at hr; simp [hr]
    _ = ε + (ans q).toOuterMeasure {r | ¬ good r} := by
        rw [ENNReal.tsum_add, ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul,
          PMF.toOuterMeasure_apply]
    _ ≤ ε + δ := add_le_add le_rfl hg

theorem Tri.toOuterMeasure {p : Prog Q R α} {post : α → ℕ → Prop} {ε : ℝ≥0∞}
    (h : Tri ans cost p post ε) :
    (eval ans cost p).toOuterMeasure {x | ¬ post x.1 x.2} ≤ ε := by
  refine le_of_eq_of_le ?_ h
  rw [PMF.toOuterMeasure_apply]
  refine tsum_congr fun x => ?_
  by_cases hx : post x.1 x.2 <;> simp [hx, Set.indicator]

/-! ## Deterministic programs -/

variable (ans cost) in
/-- The program returns a fixed value with a fixed cost, and these satisfy `post`. -/
def Det (p : Prog Q R α) (post : α → ℕ → Prop) : Prop :=
  ∃ a n, (∀ g, Ex ans cost p g = g a n) ∧ post a n

theorem Det.pure {a : α} {post : α → ℕ → Prop} (h : post a 0) : Det ans cost (Prog.pure a) post :=
  ⟨a, 0, fun g => Ex_pure ans cost a g, h⟩

theorem Det.query {q : Q} {k : R q → Prog Q R α} {post : α → ℕ → Prop} (r : R q)
    (hr : ans q = PMF.pure r) (h : Det ans cost (k r) (fun a n => post a (n + cost q))) :
    Det ans cost (Prog.query q k) post := by
  obtain ⟨a, n, h1, h2⟩ := h
  refine ⟨a, n + cost q, fun g => ?_, h2⟩
  rw [Ex_query, hr, tsum_pure_mul, h1]

theorem Det.bind {p : Prog Q R α} {f : α → Prog Q R β} {P : α → ℕ → Prop} {post : β → ℕ → Prop}
    (h : Det ans cost p P)
    (hf : ∀ a n, P a n → Det ans cost (f a) (fun b m => post b (m + n))) :
    Det ans cost (Prog.bind p f) post := by
  obtain ⟨a, n, h1, h2⟩ := h
  obtain ⟨b, m, h3, h4⟩ := hf a n h2
  refine ⟨b, m + n, fun g => ?_, h4⟩
  rw [Ex_bind, h1, h3]

theorem Det.mono' {p : Prog Q R α} {post post' : α → ℕ → Prop} (h : Det ans cost p post)
    (hp : ∀ a n, post a n → post' a n) : Det ans cost p post' := by
  obtain ⟨a, n, h1, h2⟩ := h
  exact ⟨a, n, h1, hp a n h2⟩

theorem Det.tri {p : Prog Q R α} {post : α → ℕ → Prop} (h : Det ans cost p post) :
    Tri ans cost p post 0 := by
  obtain ⟨a, n, h1, h2⟩ := h
  unfold Tri
  rw [h1]; simp [h2]

theorem Det.bind_tri {p : Prog Q R α} {f : α → Prog Q R β} {P : α → ℕ → Prop} {post : β → ℕ → Prop}
    {ε : ℝ≥0∞} (h : Det ans cost p P)
    (hf : ∀ a n, P a n → Tri ans cost (f a) (fun b m => post b (m + n)) ε) :
    Tri ans cost (Prog.bind p f) post ε := by
  simpa using Tri.bind h.tri hf

/-! ## Cut-off -/

variable (cost) in
/-- Run `p`, but stop before the cost exceeds `B`. -/
def trunc : ℕ → Prog Q R α → Prog Q R (Option α)
  | _, Prog.pure a => Prog.pure (some a)
  | B, Prog.query q k =>
      if cost q ≤ B then Prog.query q (fun r => trunc (B - cost q) (k r)) else Prog.pure none

theorem trunc_costLE (p : Prog Q R α) (B : ℕ) : CostLE cost (trunc cost B p) B := by
  induction p generalizing B with
  | pure a => exact CostLE.pure _ _
  | query q k ih =>
    unfold trunc
    split_ifs with h
    · exact CostLE.query _ _ _ h fun r => ih r _
    · exact CostLE.pure _ _

/-- The cut-off run fails `post` with the output present only if `p` fails `post`. -/
theorem Ex_trunc_some (p : Prog Q R α) (B : ℕ) (g : α → ℕ → ℝ≥0∞) :
    Ex ans cost (trunc cost B p) (fun o n => o.elim 0 (fun a => g a n)) ≤ Ex ans cost p g := by
  induction p generalizing B g with
  | pure a => simp [trunc]
  | query q k ih =>
    unfold trunc
    split_ifs with h
    · rw [Ex_query, Ex_query]
      exact ENNReal.tsum_le_tsum fun r => mul_le_mul' le_rfl (ih r _ _)
    · simp

/-- The cut-off happens only if the cost of `p` exceeds `B`. -/
theorem Ex_trunc_none (p : Prog Q R α) (B : ℕ) :
    Ex ans cost (trunc cost B p) (fun o _ => if o = none then 1 else 0)
      ≤ Ex ans cost p (fun _ n => if B < n then 1 else 0) := by
  induction p generalizing B with
  | pure a => simp [trunc]
  | query q k ih =>
    unfold trunc
    split_ifs with h
    · rw [Ex_query, Ex_query]
      refine ENNReal.tsum_le_tsum fun r => mul_le_mul' le_rfl (le_trans (ih r _) ?_)
      refine Ex_mono_supp _ _ _ fun a n => ?_
      by_cases h1 : B - cost q < n
      · rw [if_pos h1, if_pos (by omega)]
      · simp [h1]
    · simp only [Ex_pure, if_true]
      rw [Ex_query]
      refine le_of_eq ?_
      have : ∀ r, Ex ans cost (k r) (fun _ n => if B < n + cost q then (1 : ℝ≥0∞) else 0) = 1 := by
        intro r
        have : (fun (_ : α) n => if B < n + cost q then (1 : ℝ≥0∞) else 0) = fun _ _ => 1 := by
          funext a n; rw [if_pos (by omega)]
        rw [this]; unfold Ex; simp [PMF.tsum_coe]
      simp [this, PMF.tsum_coe]

theorem Ex_trunc_elim (p : Prog Q R α) (B : ℕ) (g : α → ℕ → ℝ≥0∞) :
    Ex ans cost (trunc cost B p) (fun o n => o.elim 1 (fun a => g a n))
      ≤ Ex ans cost p (fun a n => if n ≤ B then g a n else 1) := by
  induction p generalizing B g with
  | pure a => simp [trunc]
  | query q k ih =>
    unfold trunc
    split_ifs with h
    · rw [Ex_query, Ex_query]
      refine ENNReal.tsum_le_tsum fun r => mul_le_mul' le_rfl (le_trans (ih r _ _) ?_)
      refine Ex_mono_supp _ _ _ fun a n => le_of_eq ?_
      exact if_congr (by omega) rfl rfl
    · rw [Ex_pure, Ex_query]
      have : ∀ r, Ex ans cost (k r) (fun a n => if n + cost q ≤ B then g a (n + cost q) else 1) = 1 := by
        intro r
        have : (fun a n => if n + cost q ≤ B then g a (n + cost q) else (1 : ℝ≥0∞))
            = fun _ _ => 1 := by
          funext a n; rw [if_neg (by omega)]
        rw [this]; unfold Ex; simp [PMF.tsum_coe]
      simp [this, PMF.tsum_coe]

/-- A cut-off that the good runs do not reach. -/
theorem Tri.trunc {p : Prog Q R α} {post : α → ℕ → Prop} {ε : ℝ≥0∞} {B : ℕ}
    (h : Tri ans cost p (fun a n => post a n ∧ n ≤ B) ε) :
    Tri ans cost (SmallCut.trunc cost B p) (fun o n => ∃ a, o = some a ∧ post a n) ε := by
  refine le_trans ?_ (le_trans (Ex_trunc_elim (ans := ans) (cost := cost) p B
    (fun a n => if post a n then 0 else 1)) ?_)
  · refine Ex_mono_supp _ _ _ fun o n => le_of_eq ?_
    cases o <;> simp
  · refine le_trans (Ex_mono_supp _ _ _ fun a n => le_of_eq ?_) h
    by_cases h1 : n ≤ B <;> simp [h1]

theorem Tri.map {p : Prog Q R α} {f : α → β} {P : α → ℕ → Prop} {post : β → ℕ → Prop} {ε : ℝ≥0∞}
    (h : Tri ans cost p P ε) (hp : ∀ a n, P a n → post (f a) n) :
    Tri ans cost (Prog.bind p fun a => Prog.pure (f a)) post ε := by
  have := Tri.bind (post := post) (f := fun a => Prog.pure (f a)) (ε₂ := 0) h
    (fun a n ha => Tri.pure (by simpa using hp a n ha) 0)
  simpa using this

/-- Markov's inequality for the cost. -/
theorem Ex_cost_markov (p : Prog Q R α) (B : ℕ) (E : ℝ≥0∞)
    (h : Ex ans cost p (fun _ n => (n : ℝ≥0∞)) ≤ E) :
    Ex ans cost p (fun _ n => if B < n then 1 else 0) ≤ E / (B + 1 : ℕ) := by
  rw [ENNReal.le_div_iff_mul_le (Or.inl (by positivity)) (Or.inl (ENNReal.natCast_ne_top _))]
  refine le_trans ?_ h
  unfold Ex
  rw [← ENNReal.tsum_mul_right]
  refine ENNReal.tsum_le_tsum fun x => ?_
  rw [mul_assoc]
  refine mul_le_mul' le_rfl ?_
  dsimp only; split_ifs with hx
  · rw [one_mul]; exact_mod_cast hx
  · simp

end Generic

/-! ## The adjacency array model -/

variable (V : Type)

/-- The queries. -/
inductive Qr where
  | deg (v : V)
  | entry (v : V) (i : ℕ)
  | find (X : Finset (V × ℕ)) (P : V → V → Bool) (ℓ : ℕ)
  | charge (t : ℕ)

variable {V}

/-- The answer types. -/
def Rs : Qr V → Type
  | .deg _ => ℕ
  | .entry _ _ => Option V
  | .find _ _ _ => Option (V × ℕ × V) × ℕ
  | .charge _ => Unit

/-- The number of queries charged. A search is paid through `charge`. -/
def qc : Qr V → ℕ
  | .deg _ => 1
  | .entry _ _ => 1
  | .find _ _ _ => 0
  | .charge t => t

/-- `⌈√N⌉`. -/
noncomputable def csqrt (N : ℕ) : ℕ := ⌈Real.sqrt N⌉₊

/-- The positions of `X` whose entry satisfies `P`. -/
noncomputable def marked (arr : V → List V) (X : Finset (V × ℕ)) (P : V → V → Bool) :
    Finset (V × ℕ) :=
  X.filter fun p => ∃ w, (arr p.1)[p.2]? = some w ∧ P p.1 w = true

/-- **Quantum search [7]**, for an unknown number of solutions, over `N = |X|` entries, cut off after
`c ⌈√N⌉ ℓ` queries: a returned entry is a solution (it is checked by one query); a solution is missed with
probability at most `2^(-ℓ)`; and while there are `j ≥ 1` solutions the expected number of queries is at most
`c √(N/j)`. -/
structure FindSpec (c : ℕ) (arr : V → List V) (X : Finset (V × ℕ)) (P : V → V → Bool) (ℓ : ℕ)
    (a : PMF (Option (V × ℕ × V) × ℕ)) : Prop where
  cap : ∀ r ∈ a.support, r.2 ≤ c * csqrt X.card * ℓ
  sound : ∀ r ∈ a.support, ∀ u i w, r.1 = some (u, i, w) →
    (u, i) ∈ X ∧ (arr u)[i]? = some w ∧ P u w = true
  miss : (marked arr X P).Nonempty → a.toOuterMeasure {r | r.1 = none} ≤ (2⁻¹ : ℝ≥0∞) ^ ℓ
  mean : (marked arr X P).Nonempty →
    ∑' r, a r * (r.2 : ℝ≥0∞) ≤ ENNReal.ofReal (c * Real.sqrt (X.card / (marked arr X P).card))

/-- The answer laws of the adjacency array model with the search of [7] of constant `c`. -/
structure Oracle (c : ℕ) (arr : V → List V) (ans : (q : Qr V) → PMF (Rs q)) : Prop where
  deg : ∀ v, ans (.deg v) = PMF.pure (show Rs (.deg v) from (arr v).length)
  entry : ∀ v i, ans (.entry v i) = PMF.pure (show Rs (.entry v i) from (arr v)[i]?)
  find : ∀ X P ℓ, FindSpec c arr X P ℓ (ans (.find X P ℓ))

/-- `arr` lists the neighbours of every vertex of `G`, each once, in an arbitrary order. -/
structure Lists (G : SimpleGraph V) (arr : V → List V) : Prop where
  nodup : ∀ v, (arr v).Nodup
  mem : ∀ v w, w ∈ arr v ↔ G.Adj v w

end SmallCut
