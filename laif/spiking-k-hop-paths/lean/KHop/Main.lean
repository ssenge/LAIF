import Mathlib

/-!
# Shortest paths with at most `k` edges on a network of integrate-and-fire neurons

A network of `n + m + 2` leaky integrate-and-fire neurons and `5 m + 3` synapses for a directed graph with `n` vertices
and `m` edges of positive integer length. The neuron of the vertex `v` fires exactly at the times `4 ρ + 8 d`, where
`ρ ≤ k` and `d` is the least length of a walk from the source to `v` with at most `k - ρ` edges.
-/

namespace KHop

open Finset

open scoped Classical in
/-- `1` if `p` holds and `0` otherwise. -/
noncomputable def ind (p : Prop) : ℤ := if p then 1 else 0

theorem ind_pos {p : Prop} (h : p) : ind p = 1 := by simp [ind, h]

theorem ind_neg {p : Prop} (h : ¬ p) : ind p = 0 := by simp [ind, h]

theorem ind_congr {p q : Prop} (h : p ↔ q) : ind p = ind q := by rw [propext h]

/-! ## The neuron model -/

/-- A network of leaky integrate-and-fire neurons `N` with synapses `S`. -/
structure Net (N S : Type) where
  thr : N → ℝ
  decay : N → ℝ
  src : S → N
  dst : S → N
  wt : S → ℤ
  delay : S → ℕ

variable {N S : Type} [Fintype S]

/-- The sum of the weights of the spikes that reach neuron `i` at time `t`. -/
noncomputable def Net.input (G : Net N S) (fire : ℕ → N → Prop) (t : ℕ) (i : N) : ℤ :=
  ∑ s, ind (G.dst s = i ∧ G.delay s ≤ t ∧ fire (t - G.delay s) (G.src s)) * G.wt s

/-- The voltage of neuron `i` at time `t + 1` before a possible spike. -/
noncomputable def Net.pot (G : Net N S) (fire : ℕ → N → Prop) (volt : ℕ → N → ℝ) (t : ℕ) (i : N) : ℝ :=
  volt t i - G.decay i * volt t i + (G.input fire (t + 1) i : ℝ)

/-- `fire` and `volt` describe the run in which the neurons in `start` are made to fire at time `0`. -/
structure Net.Run (G : Net N S) (start : N → Prop) (fire : ℕ → N → Prop) (volt : ℕ → N → ℝ) : Prop where
  volt_zero : ∀ i, volt 0 i = 0
  fire_zero : ∀ i, fire 0 i ↔ start i
  fire_succ : ∀ t i, fire (t + 1) i ↔ G.thr i < G.pot fire volt t i
  volt_spike : ∀ t i, fire (t + 1) i → volt (t + 1) i = 0
  volt_rest : ∀ t i, ¬ fire (t + 1) i → volt (t + 1) i = G.pot fire volt t i

/-- A network with positive delays has at most one run. -/
theorem Net.Run.unique {G : Net N S} (hd : ∀ s, 1 ≤ G.delay s) {start : N → Prop} {f f' : ℕ → N → Prop}
    {v v' : ℕ → N → ℝ} (h : G.Run start f v) (h' : G.Run start f' v') :
    ∀ t, (∀ i, f t i ↔ f' t i) ∧ ∀ i, v t i = v' t i := by
  intro t
  induction t using Nat.strong_induction_on with
  | _ t ih =>
    cases t with
    | zero =>
      exact ⟨fun i => (h.fire_zero i).trans (h'.fire_zero i).symm, fun i => by rw [h.volt_zero, h'.volt_zero]⟩
    | succ t =>
      have hp : ∀ i, G.pot f v t i = G.pot f' v' t i := by
        intro i
        have h1 : G.input f (t + 1) i = G.input f' (t + 1) i := by
          unfold Net.input
          refine sum_congr rfl fun s _ => ?_
          congr 1
          refine ind_congr ?_
          have := (ih (t + 1 - G.delay s) (by have := hd s; omega)).1 (G.src s)
          tauto
        unfold Net.pot
        rw [h1, (ih t (Nat.lt_succ_self t)).2 i]
      have hf : ∀ i, f (t + 1) i ↔ f' (t + 1) i := fun i => by rw [h.fire_succ, h'.fire_succ, hp i]
      refine ⟨hf, fun i => ?_⟩
      by_cases hi : f (t + 1) i
      · rw [h.volt_spike t i hi, h'.volt_spike t i ((hf i).1 hi)]
      · rw [h.volt_rest t i hi, h'.volt_rest t i (fun h2 => hi ((hf i).2 h2)), hp i]

/-! ## Graphs and walks -/

/-- A directed graph with positive integer edge lengths and a source that no edge enters. -/
structure Graph (V E : Type) where
  src : E → V
  dst : E → V
  len : E → ℕ
  len_pos : ∀ e, 1 ≤ len e
  s : V
  dst_ne : ∀ e, dst e ≠ s

variable {V E : Type} (g : Graph V E) (k : ℕ)

/-- `Walk g h v d`: there is a walk from the source to `v` with at most `h` edges and length `d`. -/
inductive Walk : ℕ → V → ℕ → Prop
  | nil (h : ℕ) : Walk h g.s 0
  | snoc {h d : ℕ} (e : E) : Walk h (g.src e) d → Walk (h + 1) (g.dst e) (d + g.len e)

variable {g k}

theorem Walk.mono {h : ℕ} {v : V} {d : ℕ} (w : Walk g h v d) : ∀ {h' : ℕ}, h ≤ h' → Walk g h' v d := by
  induction w with
  | nil h => intro h' _; exact Walk.nil h'
  | snoc e _ ih =>
    intro h' hh
    obtain ⟨j, rfl⟩ : ∃ j, h' = j + 1 := ⟨h' - 1, by omega⟩
    exact Walk.snoc e (ih (by omega))

variable (g k)

/-- Spike number `ρ` of `v` is due up to period `a`. -/
def Due (v : V) (ρ a : ℕ) : Prop := ρ ≤ k ∧ ∃ d, Walk g (k - ρ) v d ∧ ρ + 2 * d ≤ a

open scoped Classical in
/-- The number of spikes of `v` that are due up to period `a`. -/
noncomputable def cnt (v : V) (a : ℕ) : ℕ := #{ρ ∈ range (k + 1) | Due g k v ρ a}

variable {g k}

theorem Due.le {v : V} {ρ ρ' a : ℕ} (h : Due g k v ρ a) (hr : ρ' ≤ ρ) : Due g k v ρ' a := by
  obtain ⟨h1, d, w, h2⟩ := h
  exact ⟨by omega, d, w.mono (by omega), by omega⟩

theorem Due.down {v : V} {ρ a : ℕ} (h : Due g k v (ρ + 1) (a + 1)) : Due g k v ρ a := by
  obtain ⟨h1, d, w, h2⟩ := h
  exact ⟨by omega, d, w.mono (by omega), by omega⟩

theorem Due.later {v : V} {ρ a b : ℕ} (h : Due g k v ρ a) (hab : a ≤ b) : Due g k v ρ b := by
  obtain ⟨h1, d, w, h2⟩ := h
  exact ⟨h1, d, w, by omega⟩

theorem lt_cnt {v : V} {ρ a : ℕ} : ρ < cnt g k v a ↔ Due g k v ρ a := by
  classical
  constructor
  · intro h
    by_contra hn
    have h1 : ({ρ ∈ range (k + 1) | Due g k v ρ a} : Finset ℕ) ⊆ range ρ := by
      intro x hx
      rw [mem_range]
      by_contra hx2
      exact hn ((mem_filter.1 hx).2.le (not_lt.1 hx2))
    have h2 := card_le_card h1
    rw [card_range] at h2
    unfold cnt at h
    convert absurd h (not_lt.2 _)
    convert h2
  · intro h
    have h1 : range (ρ + 1) ⊆ ({ρ ∈ range (k + 1) | Due g k v ρ a} : Finset ℕ) := by
      intro x hx
      have hx' := mem_range.1 hx
      have h3 := h.1
      exact mem_filter.2 ⟨mem_range.2 (by omega), h.le (by omega)⟩
    have h2 := card_le_card h1
    rw [card_range] at h2
    have h3 := Nat.lt_of_succ_le h2
    unfold cnt
    convert h3

theorem cnt_mono {v : V} (a : ℕ) : cnt g k v a ≤ cnt g k v (a + 1) := by
  by_contra h
  exact lt_irrefl _ (lt_cnt.2 ((lt_cnt.1 (not_le.1 h)).later (Nat.le_succ a)))

theorem cnt_succ_le {v : V} (a : ℕ) : cnt g k v (a + 1) ≤ cnt g k v a + 1 := by
  by_contra h
  exact lt_irrefl _ (lt_cnt.2 (lt_cnt.1 (not_le.1 h)).down)

theorem cnt_source (a : ℕ) : cnt g k g.s a = min (a + 1) (k + 1) := by
  have h : ∀ ρ, ρ < cnt g k g.s a ↔ ρ < min (a + 1) (k + 1) := by
    intro ρ
    rw [lt_cnt]
    constructor
    · rintro ⟨h1, d, _, h2⟩
      omega
    · intro h
      exact ⟨by omega, 0, Walk.nil _, by omega⟩
  have h1 := h (cnt g k g.s a)
  have h2 := h (min (a + 1) (k + 1))
  omega

theorem Walk.zero {h : ℕ} {v : V} {d : ℕ} (w : Walk g h v d) (hd : d = 0) : v = g.s := by
  cases w with
  | nil => rfl
  | snoc e _ => have := g.len_pos e; omega

theorem cnt_zero {v : V} (hv : v ≠ g.s) : cnt g k v 0 = 0 := by
  by_contra h
  obtain ⟨_, d, w, h2⟩ := lt_cnt.1 (Nat.pos_of_ne_zero h)
  exact hv (w.zero (by omega))

/-- A spike of `v` is due one period after a later spike of a predecessor has arrived. -/
theorem due_iff {v : V} (hv : v ≠ g.s) (ρ a : ℕ) :
    Due g k v ρ (a + 1) ↔
      ∃ e, g.dst e = v ∧ 2 * g.len e ≤ a + 2 ∧ Due g k (g.src e) (ρ + 1) (a + 2 - 2 * g.len e) := by
  constructor
  · rintro ⟨h1, d, w, h2⟩
    generalize hh : k - ρ = h at w
    cases w with
    | nil => exact absurd rfl hv
    | @snoc h d e w =>
      refine ⟨e, rfl, by omega, by omega, d, ?_, by omega⟩
      have : k - (ρ + 1) = h := by omega
      rw [this]
      exact w
  · rintro ⟨e, rfl, h1, h2, d, w, h3⟩
    refine ⟨by omega, d + g.len e, ?_, by omega⟩
    have : k - ρ = k - (ρ + 1) + 1 := by omega
    rw [this]
    exact Walk.snoc e w

variable (g k)

/-- The number of spikes of `v` that are due before period `a`. -/
noncomputable def before (v : V) : ℕ → ℕ
  | 0 => 0
  | a + 1 => cnt g k v a

/-- `v` fires in period `a`. -/
def Sp (v : V) (a : ℕ) : Prop := before g k v a < cnt g k v a

/-- The number of spikes that have reached the edge neuron `e` up to period `a`. -/
noncomputable def arr (e : E) (a : ℕ) : ℕ :=
  if 2 * g.len e ≤ a + 2 then cnt g k (g.src e) (a + 2 - 2 * g.len e) else 0

/-- The voltage of the edge neuron `e` in period `a` before a possible spike. -/
noncomputable def pre (e : E) (a : ℕ) : ℤ := arr g k e a - cnt g k (g.dst e) a - 1

/-- The edge neuron `e` fires in period `a`. -/
def Ef (e : E) (a : ℕ) : Prop := 1 ≤ pre g k e a

/-- The voltage of the edge neuron `e` in period `a` after a possible spike. -/
noncomputable def post (e : E) (a : ℕ) : ℤ := pre g k e a - ind (Ef g k e a)

variable {g k}

theorem cnt_eq (v : V) (a : ℕ) : (cnt g k v a : ℤ) = before g k v a + ind (Sp g k v a) := by
  have h : before g k v a ≤ cnt g k v a ∧ cnt g k v a ≤ before g k v a + 1 := by
    cases a with
    | zero =>
      refine ⟨Nat.zero_le _, ?_⟩
      by_contra h
      obtain ⟨_, d, _, h2⟩ := lt_cnt.1 (not_le.1 h)
      simp only [before] at h2
      omega
    | succ a => exact ⟨cnt_mono a, cnt_succ_le a⟩
  by_cases hs : Sp g k v a
  · rw [ind_pos hs]
    unfold Sp at hs
    omega
  · rw [ind_neg hs]
    unfold Sp at hs
    omega

theorem sp_zero (v : V) : Sp g k v 0 ↔ v = g.s := by
  change 0 < cnt g k v 0 ↔ v = g.s
  constructor
  · intro h
    by_contra hv
    rw [cnt_zero hv] at h
    exact lt_irrefl _ h
  · rintro rfl
    rw [cnt_source]
    omega

theorem sp_source (a : ℕ) : Sp g k g.s a ↔ a ≤ k := by
  cases a with
  | zero => rw [sp_zero]; simp
  | succ a =>
    change cnt g k g.s a < cnt g k g.s (a + 1) ↔ a + 1 ≤ k
    rw [cnt_source, cnt_source]
    omega

theorem arr_zero (e : E) : (arr g k e 0 : ℤ) = ind (2 * g.len e ≤ 2 ∧ Sp g k (g.src e) (2 - 2 * g.len e)) := by
  have hl := g.len_pos e
  unfold arr
  by_cases h : 2 * g.len e ≤ 2
  · have h1 : 2 - 2 * g.len e = 0 := by omega
    rw [if_pos (by omega), Nat.zero_add, h1, cnt_eq]
    simp only [before, Nat.cast_zero, zero_add]
    exact ind_congr (by simp [h])
  · rw [if_neg (by omega), ind_neg (fun h2 => h h2.1), Nat.cast_zero]

theorem arr_succ (e : E) (a : ℕ) : (arr g k e (a + 1) : ℤ) =
    arr g k e a + ind (2 * g.len e ≤ a + 3 ∧ Sp g k (g.src e) (a + 3 - 2 * g.len e)) := by
  unfold arr
  by_cases h : 2 * g.len e ≤ a + 2
  · have h1 : a + 1 + 2 - 2 * g.len e = (a + 2 - 2 * g.len e) + 1 := by omega
    have h3 : 2 * g.len e ≤ a + 3 := by omega
    rw [if_pos (by omega), if_pos h, h1, cnt_eq]
    simp only [before]
    congr 1
    exact ind_congr (by simp [h3])
  · rw [if_neg h, Nat.cast_zero, zero_add]
    by_cases h3 : 2 * g.len e ≤ a + 3
    · have h1 : a + 1 + 2 - 2 * g.len e = 0 := by omega
      rw [if_pos (by omega), h1, cnt_eq]
      simp only [before, Nat.cast_zero, zero_add]
      exact ind_congr (by simp [h3])
    · rw [if_neg (by omega), ind_neg (fun h4 => h3 h4.1), Nat.cast_zero]

theorem lt_arr {e : E} {ρ a : ℕ} :
    ρ < arr g k e a ↔ 2 * g.len e ≤ a + 2 ∧ Due g k (g.src e) ρ (a + 2 - 2 * g.len e) := by
  unfold arr
  by_cases h : 2 * g.len e ≤ a + 2
  · rw [if_pos h, lt_cnt]
    exact ⟨fun h1 => ⟨h, h1⟩, fun h1 => h1.2⟩
  · rw [if_neg h]
    exact ⟨fun h1 => absurd h1 (Nat.not_lt_zero _), fun h1 => absurd h1.1 h⟩

theorem ef_iff {e : E} {a : ℕ} : Ef g k e a ↔ cnt g k (g.dst e) a + 1 < arr g k e a := by
  unfold Ef pre
  omega

/-- The voltage of an edge neuron never exceeds `1`. -/
theorem pre_le (e : E) (a : ℕ) : pre g k e a ≤ 1 := by
  by_contra h
  have h1 : cnt g k (g.dst e) a + 1 + 1 < arr g k e a := by unfold pre at h; omega
  obtain ⟨h2, h3⟩ := lt_arr.1 h1
  have h4 := (due_iff (g.dst_ne e) _ a).2 ⟨e, rfl, h2, h3⟩
  exact lt_irrefl _ (lt_cnt.2 h4.down)

theorem sp_succ {v : V} (hv : v ≠ g.s) (a : ℕ) : Sp g k v (a + 1) ↔ ∃ e, g.dst e = v ∧ Ef g k e a := by
  change cnt g k v a < cnt g k v (a + 1) ↔ _
  rw [lt_cnt, due_iff hv]
  constructor
  · rintro ⟨e, rfl, h1, h2⟩
    exact ⟨e, rfl, ef_iff.2 (lt_arr.2 ⟨h1, h2⟩)⟩
  · rintro ⟨e, rfl, h⟩
    exact ⟨e, rfl, lt_arr.1 (ef_iff.1 h)⟩

theorem pre_succ (e : E) (a : ℕ) : pre g k e (a + 1) =
    post g k e a + ind (2 * g.len e ≤ a + 3 ∧ Sp g k (g.src e) (a + 3 - 2 * g.len e)) -
      ind (Sp g k (g.dst e) (a + 1)) + ind (Ef g k e a) := by
  have h1 := cnt_eq (g := g) (k := k) (g.dst e) (a + 1)
  simp only [before] at h1
  unfold post
  unfold pre
  rw [arr_succ, h1]
  ring

theorem post_eq (e : E) (a : ℕ) (h : Ef g k e a) : post g k e a = 0 := by
  have h1 := pre_le (g := g) (k := k) e a
  unfold post
  rw [ind_pos h]
  unfold Ef at h
  omega

/-! ## The network -/

/-- One neuron per vertex, one per edge, the input neuron `inr (inr false)` and the counter `inr (inr true)`. -/
abbrev Neuron (V E : Type) := V ⊕ E ⊕ Bool

/-- Five synapses per edge and three at the source. -/
abbrev Syn (E : Type) := E ⊕ E ⊕ E ⊕ E ⊕ E ⊕ Unit ⊕ Unit ⊕ Unit

variable (g k)

/-- The network for the graph `g` and the bound `k`. -/
noncomputable def net : Net (Neuron V E) (Syn E) where
  thr
    | .inr (.inr true) => k + 1 / 2
    | _ => 1 / 2
  decay
    | .inl _ => 1
    | .inr (.inl _) => 0
    | .inr (.inr false) => 1
    | .inr (.inr true) => 0
  src
    | .inl e => .inl (g.src e)
    | .inr (.inl e) => .inr (.inl e)
    | .inr (.inr (.inl e)) => .inl (g.dst e)
    | .inr (.inr (.inr (.inl e))) => .inr (.inl e)
    | .inr (.inr (.inr (.inr (.inl _)))) => .inr (.inr false)
    | .inr (.inr (.inr (.inr (.inr (.inl _))))) => .inl g.s
    | .inr (.inr (.inr (.inr (.inr (.inr (.inl _)))))) => .inl g.s
    | .inr (.inr (.inr (.inr (.inr (.inr (.inr _)))))) => .inr (.inr true)
  dst
    | .inl e => .inr (.inl e)
    | .inr (.inl e) => .inl (g.dst e)
    | .inr (.inr (.inl e)) => .inr (.inl e)
    | .inr (.inr (.inr (.inl e))) => .inr (.inl e)
    | .inr (.inr (.inr (.inr (.inl e)))) => .inr (.inl e)
    | .inr (.inr (.inr (.inr (.inr (.inl _))))) => .inl g.s
    | .inr (.inr (.inr (.inr (.inr (.inr (.inl _)))))) => .inr (.inr true)
    | .inr (.inr (.inr (.inr (.inr (.inr (.inr _)))))) => .inl g.s
  wt
    | .inl _ => 1
    | .inr (.inl _) => 1
    | .inr (.inr (.inl _)) => -1
    | .inr (.inr (.inr (.inl _))) => 1
    | .inr (.inr (.inr (.inr (.inl _)))) => -1
    | .inr (.inr (.inr (.inr (.inr (.inl _))))) => 1
    | .inr (.inr (.inr (.inr (.inr (.inr (.inl _)))))) => 1
    | .inr (.inr (.inr (.inr (.inr (.inr (.inr _)))))) => -1
  delay
    | .inl e => 8 * g.len e - 6
    | .inr (.inl _) => 2
    | .inr (.inr (.inl _)) => 2
    | .inr (.inr (.inr (.inl _))) => 4
    | .inr (.inr (.inr (.inr (.inl _)))) => 2
    | .inr (.inr (.inr (.inr (.inr (.inl _))))) => 4
    | .inr (.inr (.inr (.inr (.inr (.inr (.inl _)))))) => 2
    | .inr (.inr (.inr (.inr (.inr (.inr (.inr _)))))) => 2

/-- The source and the input neuron are made to fire at time `0`. -/
def start : Neuron V E → Prop
  | .inl v => v = g.s
  | .inr (.inl _) => False
  | .inr (.inr b) => b = false

/-- The spikes of the run. -/
def F (t : ℕ) : Neuron V E → Prop
  | .inl v => t % 4 = 0 ∧ Sp g k v (t / 4)
  | .inr (.inl e) => t % 4 = 2 ∧ Ef g k e (t / 4)
  | .inr (.inr false) => t = 0
  | .inr (.inr true) => t = 4 * k + 2

/-- The voltages of the run. -/
noncomputable def U (t : ℕ) : Neuron V E → ℤ
  | .inl _ => 0
  | .inr (.inl e) => if t < 2 then 0 else post g k e ((t - 2) / 4)
  | .inr (.inr false) => 0
  | .inr (.inr true) => if t < 2 then 0 else if (t - 2) / 4 < k then ((t - 2) / 4 : ℕ) + 1 else 0

variable {g k}
variable [Fintype E]

theorem sum_edge (e : E) (p : E → Prop) (w : ℤ) :
    ∑ e' : E, ind ((Sum.inr (Sum.inl e') : Neuron V E) = .inr (.inl e) ∧ p e') * w = ind (p e) * w := by
  classical
  rw [sum_eq_single e]
  · congr 1
    exact ind_congr (by simp)
  · intro b _ hb
    rw [ind_neg (fun h => hb (Sum.inl.inj (Sum.inr.inj h.1))), zero_mul]
  · intro h
    exact absurd (mem_univ e) h

theorem ind_false_and {a : Prop} (ha : ¬ a) (b : Prop) : ind (a ∧ b) = 0 := ind_neg fun h => ha h.1

theorem ind_true_and {a : Prop} (ha : a) (b : Prop) : ind (a ∧ b) = ind b :=
  ind_congr ⟨fun h => h.2, fun h => ⟨ha, h⟩⟩

theorem input_edge (f : ℕ → Neuron V E → Prop) (t : ℕ) (e : E) : (net g k).input f t (.inr (.inl e)) =
    ind (8 * g.len e - 6 ≤ t ∧ f (t - (8 * g.len e - 6)) (.inl (g.src e))) -
      ind (2 ≤ t ∧ f (t - 2) (.inl (g.dst e))) + ind (4 ≤ t ∧ f (t - 4) (.inr (.inl e))) -
      ind (2 ≤ t ∧ f (t - 2) (.inr (.inr false))) := by
  have h1 := sum_edge (V := V) e (fun e' => 8 * g.len e' - 6 ≤ t ∧ f (t - (8 * g.len e' - 6)) (.inl (g.src e'))) 1
  have h2 := sum_edge (V := V) e (fun e' => 2 ≤ t ∧ f (t - 2) (.inl (g.dst e'))) (-1)
  have h3 := sum_edge (V := V) e (fun e' => 4 ≤ t ∧ f (t - 4) (.inr (.inl e'))) 1
  have h4 := sum_edge (V := V) e (fun _ => 2 ≤ t ∧ f (t - 2) (.inr (.inr false))) (-1)
  have h5 : ∑ e' : E, ind ((Sum.inl (g.dst e') : Neuron V E) = .inr (.inl e) ∧ 2 ≤ t ∧ f (t - 2) (.inr (.inl e'))) *
      (1 : ℤ) = 0 := sum_eq_zero fun e' _ => by rw [ind_false_and (by simp), zero_mul]
  have h6 : ∀ b : Prop, ind ((Sum.inl g.s : Neuron V E) = .inr (.inl e) ∧ b) = 0 := fun b => ind_false_and (by simp) b
  have h7 : ∀ b : Prop, ind ((Sum.inr (Sum.inr true) : Neuron V E) = .inr (.inl e) ∧ b) = 0 :=
    fun b => ind_false_and (by simp) b
  unfold Net.input
  simp only [Fintype.sum_sum_type, univ_unique, sum_singleton, net]
  rw [h1, h2, h3, h4, h5, h6, h6, h7]
  ring

theorem input_vert (f : ℕ → Neuron V E → Prop) (t : ℕ) (v : V) : (net g k).input f t (.inl v) =
    ∑ e, ind (g.dst e = v ∧ 2 ≤ t ∧ f (t - 2) (.inr (.inl e))) +
      ind (g.s = v ∧ 4 ≤ t ∧ f (t - 4) (.inl g.s)) - ind (g.s = v ∧ 2 ≤ t ∧ f (t - 2) (.inr (.inr true))) := by
  have h0 : ∀ (p : E → Prop) (w : ℤ),
      ∑ e' : E, ind ((Sum.inr (Sum.inl e') : Neuron V E) = .inl v ∧ p e') * w = 0 :=
    fun p w => sum_eq_zero fun e' _ => by rw [ind_false_and (by simp), zero_mul]
  have h1 := h0 (fun e' => 8 * g.len e' - 6 ≤ t ∧ f (t - (8 * g.len e' - 6)) (.inl (g.src e'))) 1
  have h2 := h0 (fun e' => 2 ≤ t ∧ f (t - 2) (.inl (g.dst e'))) (-1)
  have h3 := h0 (fun e' => 4 ≤ t ∧ f (t - 4) (.inr (.inl e'))) 1
  have h4 := h0 (fun _ => 2 ≤ t ∧ f (t - 2) (.inr (.inr false))) (-1)
  have h5 : ∑ e' : E, ind ((Sum.inl (g.dst e') : Neuron V E) = .inl v ∧ 2 ≤ t ∧ f (t - 2) (.inr (.inl e'))) * (1 : ℤ) =
      ∑ e', ind (g.dst e' = v ∧ 2 ≤ t ∧ f (t - 2) (.inr (.inl e'))) :=
    sum_congr rfl fun e' _ => by rw [mul_one]; exact ind_congr (by rw [Sum.inl.injEq])
  have h6 : ∀ b : Prop, ind ((Sum.inl g.s : Neuron V E) = .inl v ∧ b) = ind (g.s = v ∧ b) :=
    fun b => ind_congr (by rw [Sum.inl.injEq])
  have h7 : ∀ b : Prop, ind ((Sum.inr (Sum.inr true) : Neuron V E) = .inl v ∧ b) = 0 :=
    fun b => ind_false_and (by simp) b
  unfold Net.input
  simp only [Fintype.sum_sum_type, univ_unique, sum_singleton, net]
  rw [h1, h2, h3, h4, h5, h6, h6, h7]
  ring

theorem input_bool (f : ℕ → Neuron V E → Prop) (t : ℕ) (b : Bool) : (net g k).input f t (.inr (.inr b)) =
    ind (b = true ∧ 2 ≤ t ∧ f (t - 2) (.inl g.s)) := by
  have h0 : ∀ (p : E → Prop) (w : ℤ),
      ∑ e' : E, ind ((Sum.inr (Sum.inl e') : Neuron V E) = .inr (.inr b) ∧ p e') * w = 0 :=
    fun p w => sum_eq_zero fun e' _ => by rw [ind_false_and (by simp), zero_mul]
  have h1 := h0 (fun e' => 8 * g.len e' - 6 ≤ t ∧ f (t - (8 * g.len e' - 6)) (.inl (g.src e'))) 1
  have h2 := h0 (fun e' => 2 ≤ t ∧ f (t - 2) (.inl (g.dst e'))) (-1)
  have h3 := h0 (fun e' => 4 ≤ t ∧ f (t - 4) (.inr (.inl e'))) 1
  have h4 := h0 (fun _ => 2 ≤ t ∧ f (t - 2) (.inr (.inr false))) (-1)
  have h5 : ∑ e' : E, ind ((Sum.inl (g.dst e') : Neuron V E) = .inr (.inr b) ∧ 2 ≤ t ∧ f (t - 2) (.inr (.inl e'))) *
      (1 : ℤ) = 0 := sum_eq_zero fun e' _ => by rw [ind_false_and (by simp), zero_mul]
  have h6 : ∀ c : Prop, ind ((Sum.inl g.s : Neuron V E) = .inr (.inr b) ∧ c) = 0 := fun c => ind_false_and (by simp) c
  have h7 : ∀ c : Prop, ind ((Sum.inr (Sum.inr true) : Neuron V E) = .inr (.inr b) ∧ c) = ind (b = true ∧ c) :=
    fun c => ind_congr (by simp [eq_comm])
  unfold Net.input
  simp only [Fintype.sum_sum_type, univ_unique, sum_singleton, net]
  rw [h1, h2, h3, h4, h5, h6, h6, h7]
  ring

theorem half_lt (z : ℤ) : (1 / 2 : ℝ) < z ↔ 1 ≤ z := by
  constructor
  · intro h
    by_contra h1
    have h2 : (z : ℝ) ≤ 0 := by exact_mod_cast (by omega : z ≤ 0)
    linarith
  · intro h
    have h2 : (1 : ℝ) ≤ z := by exact_mod_cast h
    linarith

theorem add_half_lt (z : ℤ) : (k : ℝ) + 1 / 2 < z ↔ (k : ℤ) + 1 ≤ z := by
  have h := half_lt (z - k)
  push_cast at h
  constructor
  · intro h1
    have := h.1 (by linarith)
    omega
  · intro h1
    have := h.2 (by omega)
    linarith

/-- The input of an edge neuron outside its phase. -/
theorem input_edge_off (e : E) {t : ℕ} (ht : t % 4 ≠ 2) : (net g k).input (F g k) t (.inr (.inl e)) = 0 := by
  have hl := g.len_pos e
  rw [input_edge]
  simp only [F]
  rw [ind_neg (fun h => ht (by omega)), ind_neg (fun h => ht (by omega)), ind_neg (fun h => ht (by omega)),
    ind_neg (fun h => ht (by omega))]
  rfl

theorem input_edge_zero (e : E) : (net g k).input (F g k) 2 (.inr (.inl e)) = pre g k e 0 := by
  have hl := g.len_pos e
  have h1 := cnt_eq (g := g) (k := k) (g.dst e) 0
  simp only [before, Nat.cast_zero, zero_add] at h1
  rw [input_edge]
  unfold pre
  rw [arr_zero, h1]
  have e1 : ind (8 * g.len e - 6 ≤ 2 ∧ F g k (2 - (8 * g.len e - 6)) (.inl (g.src e))) =
      ind (2 * g.len e ≤ 2 ∧ Sp g k (g.src e) (2 - 2 * g.len e)) := by
    refine ind_congr ?_
    by_cases h : g.len e = 1
    · rw [h]
      exact ⟨fun h2 => ⟨le_rfl, h2.2.2⟩, fun h2 => ⟨le_rfl, rfl, h2.2⟩⟩
    · exact ⟨fun h2 => absurd h2.1 (by omega), fun h2 => absurd h2.1 (by omega)⟩
  have e2 : ind (2 ≤ 2 ∧ F g k (2 - 2) (.inl (g.dst e))) = ind (Sp g k (g.dst e) 0) :=
    ind_congr ⟨fun h => h.2.2, fun h => ⟨le_rfl, rfl, h⟩⟩
  have e3 : ind (4 ≤ 2 ∧ F g k (2 - 4) (.inr (.inl e))) = 0 := ind_neg fun h => absurd h.1 (by norm_num)
  have e4 : ind (2 ≤ 2 ∧ F g k (2 - 2) (.inr (.inr false) : Neuron V E)) = 1 := ind_pos ⟨le_rfl, rfl⟩
  rw [e1, e2, e3, e4]
  ring

theorem input_edge_succ (e : E) (a : ℕ) : (net g k).input (F g k) (4 * a + 6) (.inr (.inl e)) =
    pre g k e (a + 1) - post g k e a := by
  have hl := g.len_pos e
  rw [input_edge, pre_succ]
  simp only [F]
  have e1 : ind (8 * g.len e - 6 ≤ 4 * a + 6 ∧ (4 * a + 6 - (8 * g.len e - 6)) % 4 = 0 ∧
      Sp g k (g.src e) ((4 * a + 6 - (8 * g.len e - 6)) / 4)) =
      ind (2 * g.len e ≤ a + 3 ∧ Sp g k (g.src e) (a + 3 - 2 * g.len e)) := by
    refine ind_congr ?_
    by_cases h : 2 * g.len e ≤ a + 3
    · have h1 : (4 * a + 6 - (8 * g.len e - 6)) / 4 = a + 3 - 2 * g.len e := by omega
      have h2 : (4 * a + 6 - (8 * g.len e - 6)) % 4 = 0 := by omega
      have h3 : 8 * g.len e - 6 ≤ 4 * a + 6 := by omega
      rw [h1]
      exact ⟨fun h4 => ⟨h, h4.2.2⟩, fun h4 => ⟨h3, h2, h4.2⟩⟩
    · exact ⟨fun h4 => absurd h4.1 (by omega), fun h4 => absurd h4.1 h⟩
  have e2 : ind (2 ≤ 4 * a + 6 ∧ (4 * a + 6 - 2) % 4 = 0 ∧ Sp g k (g.dst e) ((4 * a + 6 - 2) / 4)) =
      ind (Sp g k (g.dst e) (a + 1)) := by
    refine ind_congr ?_
    have h1 : (4 * a + 6 - 2) / 4 = a + 1 := by omega
    rw [h1]
    exact ⟨fun h => h.2.2, fun h => ⟨by omega, by omega, h⟩⟩
  have e3 : ind (4 ≤ 4 * a + 6 ∧ (4 * a + 6 - 4) % 4 = 2 ∧ Ef g k e ((4 * a + 6 - 4) / 4)) = ind (Ef g k e a) := by
    refine ind_congr ?_
    have h1 : (4 * a + 6 - 4) / 4 = a := by omega
    rw [h1]
    exact ⟨fun h => h.2.2, fun h => ⟨by omega, by omega, h⟩⟩
  rw [e1, e2, e3, ind_neg (p := 2 ≤ 4 * a + 6 ∧ 4 * a + 6 - 2 = 0) (fun h => by omega)]
  ring

/-- The voltage of an edge neuron before a possible spike. -/
theorem edge_step (e : E) (t : ℕ) : U g k t (.inr (.inl e)) + (net g k).input (F g k) (t + 1) (.inr (.inl e)) =
    if (t + 1) % 4 = 2 then pre g k e ((t + 1) / 4) else U g k (t + 1) (.inr (.inl e)) := by
  by_cases h : (t + 1) % 4 = 2
  · rw [if_pos h]
    obtain ⟨a, ha⟩ : ∃ a, t + 1 = 4 * a + 2 := ⟨(t + 1) / 4, by omega⟩
    cases a with
    | zero =>
      have ht : t = 1 := by omega
      subst ht
      rw [input_edge_zero]
      simp [U]
    | succ a =>
      have ht : t = 4 * a + 5 := by omega
      subst ht
      have h1 : 4 * a + 5 + 1 = 4 * a + 6 := by omega
      have h2 : (4 * a + 6) / 4 = a + 1 := by omega
      have h3 : (4 * a + 5 - 2) / 4 = a := by omega
      rw [h1, input_edge_succ, h2]
      simp only [U]
      rw [if_neg (by omega), h3]
      ring
  · rw [if_neg h, input_edge_off e h, add_zero]
    simp only [U]
    by_cases h1 : t < 2
    · rw [if_pos h1, if_pos (by omega)]
    · have h2 : (t + 1 - 2) / 4 = (t - 2) / 4 := by omega
      rw [if_neg h1, if_neg (by omega), h2]

theorem U_edge_spike (e : E) {t : ℕ} (h : t % 4 = 2) : U g k t (.inr (.inl e)) = post g k e (t / 4) := by
  have h1 : (t - 2) / 4 = t / 4 := by omega
  simp only [U]
  rw [if_neg (by omega), h1]

/-- The input of a vertex neuron is `1` if it fires and `0` otherwise, or it is at least `1` if it fires. -/
theorem input_vert_iff (v : V) (t : ℕ) : (1 ≤ (net g k).input (F g k) (t + 1) (.inl v) ↔ F g k (t + 1) (.inl v)) ∧
    0 ≤ (net g k).input (F g k) (t + 1) (.inl v) := by
  classical
  rw [input_vert]
  by_cases hv : g.s = v
  · subst hv
    have h0 : ∑ e, ind (g.dst e = g.s ∧ 2 ≤ t + 1 ∧ F g k (t + 1 - 2) (.inr (.inl e))) = 0 :=
      sum_eq_zero fun e _ => ind_neg fun h => g.dst_ne e h.1
    rw [h0, ind_true_and rfl, ind_true_and rfl]
    simp only [F, sp_source]
    by_cases h1 : 4 ≤ t + 1 ∧ (t + 1 - 4) % 4 = 0 ∧ (t + 1 - 4) / 4 ≤ k
    · by_cases h2 : 2 ≤ t + 1 ∧ t + 1 - 2 = 4 * k + 2
      · rw [ind_pos h1, ind_pos h2]
        constructor
        · constructor
          · intro h; omega
          · intro h; omega
        · omega
      · rw [ind_pos h1, ind_neg h2]
        constructor
        · constructor
          · intro _; omega
          · intro _; omega
        · omega
    · have h2 : ¬ (2 ≤ t + 1 ∧ t + 1 - 2 = 4 * k + 2) := by omega
      rw [ind_neg h1, ind_neg h2]
      constructor
      · constructor
        · intro h; omega
        · intro h; omega
      · omega
  · rw [ind_false_and hv, ind_false_and hv, add_zero, sub_zero]
    have hn : ∀ e ∈ (univ : Finset E), 0 ≤ ind (g.dst e = v ∧ 2 ≤ t + 1 ∧ F g k (t + 1 - 2) (.inr (.inl e))) := by
      intro e _
      unfold ind
      split_ifs <;> norm_num
    refine ⟨?_, sum_nonneg hn⟩
    have key : F g k (t + 1) (.inl v) ↔ ∃ e, g.dst e = v ∧ 2 ≤ t + 1 ∧ F g k (t + 1 - 2) (.inr (.inl e)) := by
      simp only [F]
      constructor
      · rintro ⟨h1, h2⟩
        obtain ⟨a, ha⟩ : ∃ a, t + 1 = 4 * a + 4 := ⟨t / 4, by omega⟩
        have h3 : (t + 1) / 4 = a + 1 := by omega
        rw [h3, sp_succ (Ne.symm hv)] at h2
        obtain ⟨e, he, h4⟩ := h2
        have h5 : (t + 1 - 2) / 4 = a := by omega
        exact ⟨e, he, by omega, by omega, by rw [h5]; exact h4⟩
      · rintro ⟨e, he, h1, h2, h3⟩
        have h4 : (t + 1) / 4 = (t + 1 - 2) / 4 + 1 := by omega
        refine ⟨by omega, ?_⟩
        rw [h4, sp_succ (Ne.symm hv)]
        exact ⟨e, he, h3⟩
    rw [key]
    constructor
    · intro h
      by_contra hne
      have : ∑ e, ind (g.dst e = v ∧ 2 ≤ t + 1 ∧ F g k (t + 1 - 2) (.inr (.inl e))) = 0 :=
        sum_eq_zero fun e _ => ind_neg fun h2 => hne ⟨e, h2⟩
      omega
    · rintro ⟨e, he⟩
      have := single_le_sum hn (mem_univ e)
      rwa [ind_pos he] at this

theorem input_vert_rest (v : V) (t : ℕ) (h : ¬ F g k (t + 1) (.inl v)) :
    (net g k).input (F g k) (t + 1) (.inl v) = 0 := by
  obtain ⟨h1, h2⟩ := input_vert_iff (g := g) (k := k) v t
  have h3 : ¬ 1 ≤ (net g k).input (F g k) (t + 1) (.inl v) := fun h4 => h (h1.1 h4)
  omega

theorem start_iff (i : Neuron V E) : F g k 0 i ↔ start g i := by
  rcases i with v | e | b
  · change (0 % 4 = 0 ∧ Sp g k v (0 / 4)) ↔ v = g.s
    exact ⟨fun h => (sp_zero v).1 h.2, fun h => ⟨rfl, (sp_zero v).2 h⟩⟩
  · simp only [F, start]
    exact ⟨fun h => by omega, fun h => h.elim⟩
  · cases b
    · simp [F, start]
    · simp only [F, start]
      constructor
      · intro h; omega
      · intro h; exact absurd h (by decide)

/-- The voltage of the counter before a possible spike. -/
theorem counter_step (t : ℕ) : U g k t (.inr (.inr true)) + (net g k).input (F g k) (t + 1) (.inr (.inr true)) =
    if t + 1 = 4 * k + 2 then (k : ℤ) + 1 else U g k (t + 1) (.inr (.inr true)) := by
  rw [input_bool, ind_true_and rfl]
  simp only [F, sp_source, U]
  by_cases h : 2 ≤ t + 1 ∧ (t + 1 - 2) % 4 = 0 ∧ (t + 1 - 2) / 4 ≤ k
  · rw [ind_pos h]
    split_ifs <;> omega
  · rw [ind_neg h]
    split_ifs <;> omega

/-- The predicted spikes and voltages are a run of the network. -/
theorem run_pred : (net g k).Run (start g) (F g k) (fun t i => (U g k t i : ℝ)) where
  volt_zero i := by
    rcases i with v | e | b
    · simp [U]
    · simp [U]
    · cases b <;> simp [U]
  fire_zero := start_iff
  fire_succ t i := by
    rcases i with v | e | b
    · have h : (net g k).pot (F g k) (fun t i => (U g k t i : ℝ)) t (.inl v) =
          ((net g k).input (F g k) (t + 1) (.inl v) : ℤ) := by simp [Net.pot, U]
      rw [h]
      exact ((half_lt _).trans (input_vert_iff v t).1).symm
    · have h : (net g k).pot (F g k) (fun t i => (U g k t i : ℝ)) t (.inr (.inl e)) =
          ((U g k t (.inr (.inl e)) + (net g k).input (F g k) (t + 1) (.inr (.inl e)) : ℤ) : ℝ) := by
        unfold Net.pot
        have h0 : (net g k).decay (.inr (.inl e)) = 0 := rfl
        rw [h0]
        push_cast
        ring
      rw [h, edge_step]
      refine Iff.trans ?_ (half_lt _).symm
      by_cases h1 : (t + 1) % 4 = 2
      · rw [if_pos h1]
        exact ⟨fun h2 => h2.2, fun h2 => ⟨h1, h2⟩⟩
      · rw [if_neg h1]
        refine ⟨fun h2 => absurd h2.1 h1, fun h2 => ?_⟩
        exfalso
        simp only [U] at h2
        by_cases h3 : t + 1 < 2
        · rw [if_pos h3] at h2
          omega
        · rw [if_neg h3] at h2
          by_cases h4 : Ef g k e ((t + 1 - 2) / 4)
          · rw [post_eq e _ h4] at h2
            omega
          · unfold post at h2
            rw [ind_neg h4] at h2
            unfold Ef at h4
            omega
    · cases b
      · have h : (net g k).pot (F g k) (fun t i => (U g k t i : ℝ)) t (.inr (.inr false)) = ((0 : ℤ) : ℝ) := by
          unfold Net.pot
          rw [input_bool, ind_false_and (by decide)]
          simp [U]
        rw [h]
        refine Iff.trans ?_ (half_lt _).symm
        simp only [F]
        omega
      · have h : (net g k).pot (F g k) (fun t i => (U g k t i : ℝ)) t (.inr (.inr true)) =
            ((U g k t (.inr (.inr true)) + (net g k).input (F g k) (t + 1) (.inr (.inr true)) : ℤ) : ℝ) := by
          unfold Net.pot
          have h0 : (net g k).decay (.inr (.inr true)) = 0 := rfl
          rw [h0]
          push_cast
          ring
        rw [h, counter_step]
        refine Iff.trans ?_ (add_half_lt _).symm
        simp only [F, U]
        split_ifs <;> omega
  volt_spike t i hi := by
    rcases i with v | e | b
    · simp [U]
    · have h1 : (t + 1) % 4 = 2 := hi.1
      show ((U g k (t + 1) (.inr (.inl e)) : ℤ) : ℝ) = 0
      rw [U_edge_spike e h1, post_eq e _ hi.2, Int.cast_zero]
    · cases b
      · simp [U]
      · have h1 : t + 1 = 4 * k + 2 := hi
        have h2 : U g k (t + 1) (.inr (.inr true)) = 0 := by
          simp only [U]
          split_ifs <;> omega
        show ((U g k (t + 1) (.inr (.inr true)) : ℤ) : ℝ) = 0
        rw [h2, Int.cast_zero]
  volt_rest t i hi := by
    rcases i with v | e | b
    · simp [Net.pot, U, input_vert_rest v t hi]
    · have h : (net g k).pot (F g k) (fun t i => (U g k t i : ℝ)) t (.inr (.inl e)) =
          ((U g k t (.inr (.inl e)) + (net g k).input (F g k) (t + 1) (.inr (.inl e)) : ℤ) : ℝ) := by
        unfold Net.pot
        have h0 : (net g k).decay (.inr (.inl e)) = 0 := rfl
        rw [h0]
        push_cast
        ring
      rw [h, edge_step]
      show ((U g k (t + 1) (.inr (.inl e)) : ℤ) : ℝ) = _
      congr 1
      by_cases h1 : (t + 1) % 4 = 2
      · rw [if_pos h1, U_edge_spike e h1]
        unfold post
        rw [ind_neg (fun h2 => hi ⟨h1, h2⟩), sub_zero]
      · rw [if_neg h1]
    · cases b
      · unfold Net.pot
        rw [input_bool, ind_false_and (by decide)]
        simp [U]
      · have h : (net g k).pot (F g k) (fun t i => (U g k t i : ℝ)) t (.inr (.inr true)) =
            ((U g k t (.inr (.inr true)) + (net g k).input (F g k) (t + 1) (.inr (.inr true)) : ℤ) : ℝ) := by
          unfold Net.pot
          have h0 : (net g k).decay (.inr (.inr true)) = 0 := rfl
          rw [h0]
          push_cast
          ring
        have h1 : ¬ t + 1 = 4 * k + 2 := hi
        rw [h, counter_step, if_neg h1]

theorem delay_pos (s : Syn E) : 1 ≤ (net g k).delay s := by
  rcases s with e | e | e | e | e | u | u | u
  · have := g.len_pos e
    show 1 ≤ 8 * g.len e - 6
    omega
  all_goals (simp only [net]; norm_num)

/-- `v` fires in period `a` if and only if one of its spikes is due exactly then. -/
theorem sp_iff (v : V) (a : ℕ) :
    Sp g k v a ↔ ∃ ρ ≤ k, ∃ d, IsLeast {d | Walk g (k - ρ) v d} d ∧ a = ρ + 2 * d := by
  constructor
  · intro h
    obtain ⟨h1, d, w, h2⟩ := lt_cnt.1 h
    have hlow : ∀ d', Walk g (k - before g k v a) v d' → a ≤ before g k v a + 2 * d' := by
      intro d' w'
      by_contra h3
      cases a with
      | zero => omega
      | succ a =>
        exact lt_irrefl (cnt g k v a) (lt_cnt.2 ⟨h1, d', w', by simp only [before] at h3 ⊢; omega⟩)
    have h4 := hlow d w
    refine ⟨before g k v a, h1, d, ⟨w, fun d' w' => ?_⟩, by omega⟩
    have := hlow d' w'
    omega
  · rintro ⟨ρ, h1, d, ⟨w, hl⟩, rfl⟩
    have h2 : ρ < cnt g k v (ρ + 2 * d) := lt_cnt.2 ⟨h1, d, w, le_rfl⟩
    have h3 : before g k v (ρ + 2 * d) ≤ ρ := by
      cases h : ρ + 2 * d with
      | zero => exact Nat.zero_le _
      | succ a =>
        by_contra h4
        obtain ⟨_, d', w', h5⟩ := lt_cnt.1 (not_le.1 h4)
        have h6 : d ≤ d' := hl w'
        omega
    exact lt_of_le_of_lt h3 h2

/-- **Main theorem.** In every run of the network the neuron of `v` fires exactly at the times `4 ρ + 8 d`, where `ρ ≤ k`
and `d` is the least length of a walk from the source to `v` with at most `k - ρ` edges. -/
theorem fires_iff {fire : ℕ → Neuron V E → Prop} {volt : ℕ → Neuron V E → ℝ}
    (h : (net g k).Run (start g) fire volt) (t : ℕ) (v : V) :
    fire t (.inl v) ↔ ∃ ρ ≤ k, ∃ d, IsLeast {d | Walk g (k - ρ) v d} d ∧ t = 4 * ρ + 8 * d := by
  rw [(h.unique delay_pos run_pred t).1 (.inl v)]
  simp only [F]
  rw [sp_iff]
  constructor
  · rintro ⟨h0, ρ, h1, d, h2, h3⟩
    exact ⟨ρ, h1, d, h2, by omega⟩
  · rintro ⟨ρ, h1, d, h2, h3⟩
    exact ⟨by omega, ρ, h1, d, h2, by omega⟩

/-- The first spike of `v` is at time `8 d`, where `d` is the least length of a walk with at most `k` edges. -/
theorem first_spike {fire : ℕ → Neuron V E → Prop} {volt : ℕ → Neuron V E → ℝ}
    (h : (net g k).Run (start g) fire volt) (v : V) (d : ℕ) (hd : IsLeast {d | Walk g k v d} d) :
    IsLeast {t | fire t (.inl v)} (8 * d) := by
  constructor
  · exact (fires_iff h _ v).2 ⟨0, Nat.zero_le _, d, hd, by omega⟩
  · intro t ht
    obtain ⟨ρ, _, d', h2, h3⟩ := (fires_iff h t v).1 ht
    have h4 : d ≤ d' := hd.2 (Walk.mono h2.1 (Nat.sub_le k ρ))
    omega

/-- If no walk with at most `k` edges leads to `v`, its neuron never fires. -/
theorem never_fires {fire : ℕ → Neuron V E → Prop} {volt : ℕ → Neuron V E → ℝ}
    (h : (net g k).Run (start g) fire volt) (v : V) (hv : ∀ d, ¬ Walk g k v d) (t : ℕ) : ¬ fire t (.inl v) := by
  intro ht
  obtain ⟨ρ, _, d, h2, _⟩ := (fires_iff h t v).1 ht
  exact hv d (Walk.mono h2.1 (Nat.sub_le k ρ))

/-- The network has a run. -/
theorem exists_run : ∃ fire volt, (net g k).Run (start g) fire volt := ⟨_, _, run_pred⟩

theorem card_neuron [Fintype V] : Fintype.card (Neuron V E) = Fintype.card V + Fintype.card E + 2 := by
  simp only [Fintype.card_sum, Fintype.card_bool]
  ring

theorem card_syn : Fintype.card (Syn E) = 5 * Fintype.card E + 3 := by
  simp only [Fintype.card_sum, Fintype.card_unit]
  ring

/-- A path of two short edges beside one long edge: the bound on the edges changes the answer. -/
def demo : Graph (Fin 3) (Fin 3) where
  src := ![0, 1, 0]
  dst := ![1, 2, 2]
  len := ![1, 1, 5]
  len_pos := by decide
  s := 0
  dst_ne := by decide

example : Walk demo 2 2 2 := Walk.snoc (g := demo) 1 (Walk.snoc (g := demo) 0 (Walk.nil 0))

example : Walk demo 1 2 5 := Walk.snoc (g := demo) 2 (Walk.nil 0)


end KHop
