import NeuralSynchronizer.Synchronizer

/-!
# Every synchronizer needs `L` gates

* `Simulates`: a network simulates a given network for all latencies in `{1, ..., L}`. Phases may be of any length and may depend on
  the latencies and on the values of the inputs.
* `every_synchronizer`: a network that simulates the network with one input and one NOT gate has at least `L` gates, beside its start
  neurons and the input.
* `exists_simulates`: for every network there is one with `4 n + 16 L + 2` neurons that simulates it. So the hypotheses of
  `every_synchronizer` can be met (`not_simulated`).
-/

noncomputable section

namespace NeuralSynchronizer

open Finset Classical

universe u

/-- The network `(w', b', S')` contains the neurons of `(w, b, S)` by `g` and simulates it for all latencies in `{1, ..., L}`. For all latencies
and all values `x` of the inputs `I` there are phases, beginning in the rounds `A 0 = 0 < A 1 < ...`, such that for all rounds `e` in which
the inputs fire according to `Follows`, a neuron fires in phase `p` if and only if it fires in round `p` of `(w, b, S)` with all latencies `1`. -/
def Simulates {V V' : Type*} [Fintype V] [Fintype V'] (w : V → V → ℝ) (b : V → ℝ) (S : Finset V) (I : V → Prop)
    (w' : V' → V' → ℝ) (b' : V' → ℝ) (S' : Finset V') (g : V ↪ V') (L : ℕ) : Prop :=
  ∀ l : V' → V' → ℕ, (∀ u v, 1 ≤ l u v ∧ l u v ≤ L) → ∀ x : ℕ → V → Prop,
    ∃ A : ℕ → ℕ, A 0 = 0 ∧ (∀ p, A p < A (p + 1)) ∧
      ∀ e : ℕ → V → Prop, (∀ v, I v → ∀ p, Follows A L (fun q => x q v) (fun σ => e σ v) p) →
        ∀ p v, (∃ τ, A p ≤ τ ∧ τ < A (p + 1) ∧
          FiresE w' b' S' (fun y => ∃ v, I v ∧ g v = y) (fun τ y => ∃ v, e τ v ∧ g v = y) l τ (g v)) ↔
            FiresE w b S I x (fun _ _ => 1) p v

/-- For every network there is one with `4 n + 16 L + 2` neurons that simulates it. -/
theorem exists_simulates {V : Type u} [Fintype V] (w : V → V → ℝ) (b : V → ℝ) (S : Finset V) (hb : ∀ v, 0 ≤ b v)
    (I : V → Prop) {L : ℕ} (hL : 1 ≤ L) :
    ∃ (V' : Type u) (_ : Fintype V') (w' : V' → V' → ℝ) (b' : V' → ℝ) (S' : Finset V') (g : V ↪ V'),
      Fintype.card V' = 4 * Fintype.card V + 16 * L + 2 ∧ (∀ v, 0 ≤ b' v) ∧ Simulates w b S I w' b' S' g L := by
  obtain ⟨V', i, w', b', S', _, g, hc, _, hb', _, h⟩ := synchronizer_inputs w b S hb (fun _ => False) I hL
  refine ⟨V', i, w', b', S', g, hc, hb', fun l hl x => ?_⟩
  obtain ⟨A, h0, hA, hx⟩ := h l hl
  exact ⟨A, h0, fun p => by have := (hA p).1; omega, fun e he => (hx x e he).2⟩

/-- Weights of the network with the input `true` and the NOT gate `false`, which has threshold `0`. -/
def notW (u v : Bool) : ℝ := if u = true ∧ v = false then -1 else 0

/-- For a constant input, the NOT gate fires in every round `≥ 1` if the input is silent, and never if it fires. -/
theorem not_state (on : Prop) (p : ℕ) :
    FiresE notW (fun _ => 0) ∅ (fun v => v = true) (fun _ _ => on) (fun _ _ => 1) p false ↔ (p ≠ 0 ∧ ¬ on) := by
  cases p with
  | zero =>
    rw [firesE_zero _ _ _ _ _ _ (by simp)]
    simp
  | succ p =>
    have h1 : FiresE notW (fun _ => 0) ∅ (fun v => v = true) (fun _ _ => on) (fun _ _ => 1) p true ↔ on :=
      firesE_input notW (fun _ => 0) ∅ (fun v => v = true) (fun _ _ => on) (fun _ _ => 1) (v := true) rfl p
    rw [firesE_succ _ _ _ _ _ _ (by simp), Fintype.sum_bool]
    by_cases h : on
    · obtain rfl : on = True := eq_true h
      have h2 := h1.2 trivial
      simp [notW, lat, h2]
    · obtain rfl : on = False := eq_false h
      simp [notW, lat]
      split_ifs with h3
      · exact absurd (h1.1 h3) h
      · exact le_rfl

theorem sum_split {V : Type*} [Fintype V] (a : V) (f : V → ℝ) : ∑ u, f u = (∑ u : {u // u ≠ a}, f u.1) + f a := by
  rw [← Finset.add_sum_erase univ f (mem_univ a), add_comm]
  congr 1
  exact Finset.sum_subtype (univ.erase a) (fun x => by simp) f

/-- A network with one constant input `a`, seen as a network on the other neurons with an additional input. -/
theorem firesE_iff_firesIn {V : Type*} [Fintype V] (w : V → V → ℝ) (b : V → ℝ) (S : Finset V) (a : V) (on : Bool)
    (I : V → Prop) (e : ℕ → V → Prop) (hI : ∀ v, I v ↔ v = a) (he : ∀ τ, e τ a ↔ on = true)
    (l : V → V → ℕ) (h1 : ∀ u v, 1 ≤ l u v) :
    ∀ τ (v : {v // v ≠ a}), FiresE w b S I e l τ v.1 ↔
      FiresIn (fun u v : {v // v ≠ a} => w u.1 v.1) (fun v => b v.1) (univ.filter (fun v => v.1 ∈ S))
        (fun u v => l u.1 v.1) (fun v => w a v.1) (fun v => l a v.1) on τ v := by
  intro τ
  induction τ using Nat.strong_induction_on with
  | _ τ ih =>
    intro v
    have hv : ¬ I v.1 := fun h => v.2 ((hI _).1 h)
    cases τ with
    | zero =>
      rw [firesE_zero _ _ _ _ _ _ hv, FiresIn, mem_filter]
      exact ⟨fun h => ⟨mem_univ _, h⟩, fun h => h.2⟩
    | succ τ =>
      rw [firesE_succ _ _ _ _ _ _ hv, FiresIn, sum_split a]
      have hlat : ∀ u : {v // v ≠ a}, lat l u.1 v.1 = lat (fun u v : {v // v ≠ a} => l u.1 v.1) u v := fun u => by
        simp only [lat, Subtype.ext_iff]
      have ha : lat l a v.1 = l a v.1 := by
        have : a ≠ v.1 := fun h => v.2 h.symm
        simp [lat, this]
      have e1 : (if 1 ≤ lat l a v.1 ∧ lat l a v.1 ≤ τ + 1 ∧ FiresE w b S I e l (τ + 1 - lat l a v.1) a then w a v.1 else 0) =
          if on = true ∧ l a v.1 ≤ τ + 1 then w a v.1 else 0 := by
        refine if_congr ?_ rfl rfl
        rw [ha, firesE_input _ _ _ _ _ _ ((hI a).2 rfl), he]
        exact ⟨fun h => ⟨h.2.2, h.2.1⟩, fun h => ⟨h1 _ _, h.2, h.1⟩⟩
      have e2 : ∀ u : {v // v ≠ a},
          (if 1 ≤ lat l u.1 v.1 ∧ lat l u.1 v.1 ≤ τ + 1 ∧ FiresE w b S I e l (τ + 1 - lat l u.1 v.1) u.1 then w u.1 v.1 else 0) =
          if h : 1 ≤ lat (fun u v : {v // v ≠ a} => l u.1 v.1) u v ∧ lat (fun u v : {v // v ≠ a} => l u.1 v.1) u v ≤ τ + 1 then
            (if FiresIn (fun u v : {v // v ≠ a} => w u.1 v.1) (fun v => b v.1) (univ.filter (fun v => v.1 ∈ S))
              (fun u v => l u.1 v.1) (fun v => w a v.1) (fun v => l a v.1) on
              (τ + 1 - lat (fun u v : {v // v ≠ a} => l u.1 v.1) u v) u then w u.1 v.1 else 0) else 0 := by
        intro u
        rw [hlat u]
        by_cases h : 1 ≤ lat (fun u v : {v // v ≠ a} => l u.1 v.1) u v ∧
            lat (fun u v : {v // v ≠ a} => l u.1 v.1) u v ≤ τ + 1
        · rw [dif_pos h]
          exact if_congr ⟨fun h' => (ih _ (by omega) u).1 h'.2.2, fun h' => ⟨h.1, h.2, (ih _ (by omega) u).2 h'⟩⟩ rfl rfl
        · rw [dif_neg h, if_neg (fun h' => h ⟨h'.1, h'.2.1⟩)]
      rw [e1, Finset.sum_congr rfl (fun u _ => e2 u)]

/-- Every round lies in a phase. -/
theorem exists_phase {A : ℕ → ℕ} (h0 : A 0 = 0) (hA : ∀ p, A p < A (p + 1)) (τ : ℕ) : ∃ p, A p ≤ τ ∧ τ < A (p + 1) := by
  induction τ with
  | zero => exact ⟨0, by omega, by have := hA 0; omega⟩
  | succ τ ih =>
    obtain ⟨p, h1, h2⟩ := ih
    rcases Nat.lt_or_ge (τ + 1) (A (p + 1)) with h | h
    · exact ⟨p, by omega, h⟩
    · exact ⟨p + 1, h, by have := hA (p + 1); omega⟩

/-- **Every synchronizer needs `L` gates.** A network with nonnegative thresholds that simulates the network with one input and one NOT gate,
for all latencies in `{1, ..., L}`, has at least `L` neurons that are neither start neurons nor the input. -/
theorem every_synchronizer {V' : Type*} [Fintype V'] (w' : V' → V' → ℝ) (b' : V' → ℝ) (S' : Finset V') (hb' : ∀ v, 0 ≤ b' v)
    (g : Bool ↪ V') {L : ℕ} (hL : 1 ≤ L)
    (h : Simulates notW (fun _ => 0) ∅ (fun v => v = true) w' b' S' g L) :
    L ≤ (univ.filter (fun v => v ∉ S' ∧ v ≠ g true)).card := by
  have hne : g false ≠ g true := fun h' => by simpa using g.injective h'
  let y : {v // v ≠ g true} := ⟨g false, hne⟩
  let I' : V' → Prop := fun z => ∃ v, v = true ∧ g v = z
  have hI' : ∀ v, I' v ↔ v = g true := fun v =>
    ⟨fun ⟨u, hu, huv⟩ => by rw [← huv, hu], fun hv => ⟨true, rfl, hv.symm⟩⟩
  -- the output in all rounds, for a constant input
  have run : ∀ (on : Bool) (l : V' → V' → ℕ), (∀ u v, 1 ≤ l u v ∧ l u v ≤ L) →
      ∃ A : ℕ → ℕ, A 0 = 0 ∧ (∀ p, A p < A (p + 1)) ∧ ∀ p, (∃ τ, A p ≤ τ ∧ τ < A (p + 1) ∧
        FiresIn (fun u v : {v // v ≠ g true} => w' u.1 v.1) (fun v => b' v.1) (univ.filter (fun v => v.1 ∈ S'))
          (fun u v => l u.1 v.1) (fun v => w' (g true) v.1) (fun v => l (g true) v.1) on τ y) ↔ (p ≠ 0 ∧ ¬ on = true) := by
    intro on l hl
    obtain ⟨A, h0, hA, hs⟩ := h l hl (fun _ _ => on = true)
    refine ⟨A, h0, hA, fun p => ?_⟩
    have hf : ∀ v, v = true → ∀ p, Follows A L (fun _ => on = true) (fun _ => on = true) p := fun _ _ p =>
      ⟨fun h' => ⟨A p, le_rfl, Nat.le_add_right _ _, h'⟩, fun _ _ _ h' => ⟨h', Or.inr h'⟩⟩
    rw [← not_state (on = true) p, ← hs (fun _ _ => on = true) hf p false]
    refine exists_congr fun τ => and_congr_right fun _ => and_congr_right fun _ => ?_
    exact (firesE_iff_firesIn w' b' S' (g true) on I' (fun _ z => ∃ v : Bool, on = true ∧ g v = z) hI'
      (fun _ => ⟨fun ⟨_, h', _⟩ => h', fun h' => ⟨true, h', rfl⟩⟩) l (fun u v => (hl u v).1) τ y).symm
  -- latencies on all neurons from latencies on the gates and on the edges of the input
  have ext : ∀ (l : {v // v ≠ g true} → {v // v ≠ g true} → ℕ) (m : {v // v ≠ g true} → ℕ),
      (∀ u v, 1 ≤ l u v ∧ l u v ≤ L) → (∀ v, 1 ≤ m v ∧ m v ≤ L) →
      ∃ l' : V' → V' → ℕ, (∀ u v, 1 ≤ l' u v ∧ l' u v ≤ L) ∧ (fun u v : {v // v ≠ g true} => l' u.1 v.1) = l ∧
        (fun v : {v // v ≠ g true} => l' (g true) v.1) = m := by
    intro l m hl hm
    refine ⟨fun u v => if hv : v = g true then 1 else if hu : u = g true then m ⟨v, hv⟩ else l ⟨u, hu⟩ ⟨v, hv⟩, ?_, ?_, ?_⟩
    · intro u v
      by_cases hv : v = g true
      · simp only [hv, dite_true]
        exact ⟨le_rfl, hL⟩
      · by_cases hu : u = g true
        · simp only [hv, hu, dite_true, dite_false]
          exact hm _
        · simp only [hv, hu, dite_false]
          exact hl _ _
    · funext u v
      simp [u.2, v.2]
    · funext v
      simp [v.2]
  have hy : y ∉ univ.filter (fun v : {v // v ≠ g true} => v.1 ∈ S') := by
    intro hy
    obtain ⟨A, h0, hA, hp⟩ := run false (fun _ _ => 1) (fun _ _ => ⟨le_rfl, hL⟩)
    have h2 := (hp 0).1 ⟨0, by omega, by have := hA 0; omega, by rw [FiresIn]; exact hy⟩
    exact h2.1 rfl
  have hcard : Fintype.card {v // v ≠ g true} = (univ.filter (fun v : {v // v ≠ g true} => v.1 ∈ S')).card +
      (univ.filter (fun v : {v // v ≠ g true} => ¬ v.1 ∈ S')).card := by
    rw [Finset.card_filter_add_card_filter_not, card_univ]
  have hle : (univ.filter (fun v : {v // v ≠ g true} => ¬ v.1 ∈ S')).card ≤
      (univ.filter (fun v => v ∉ S' ∧ v ≠ g true)).card := by
    refine Finset.card_le_card_of_injOn Subtype.val ?_ Subtype.val_injective.injOn
    intro v hv
    have hv' := (mem_filter.1 (Finset.mem_coe.1 hv)).2
    exact Finset.mem_coe.2 (mem_filter.2 ⟨mem_univ _, hv', v.2⟩)
  refine le_trans ?_ hle
  refine not_lower_bound (fun u v : {v // v ≠ g true} => w' u.1 v.1) (fun v => b' v.1)
    (univ.filter (fun v => v.1 ∈ S')) (fun v => hb' v.1) (fun v => w' (g true) v.1) hcard hL hy ?_ ?_
  · intro l m hl hm
    obtain ⟨l', hl', e1, e2⟩ := ext l m hl hm
    obtain ⟨A, h0, hA, hp⟩ := run false l' hl'
    rw [e1, e2] at hp
    obtain ⟨τ, h1, _, h3⟩ := (hp 1).2 ⟨one_ne_zero, by simp⟩
    exact ⟨τ, by have := hA 0; rw [zero_add] at this; omega, h3⟩
  · intro l m hl hm τ _ hf
    obtain ⟨l', hl', e1, e2⟩ := ext l m hl hm
    obtain ⟨A, h0, hA, hp⟩ := run true l' hl'
    rw [e1, e2] at hp
    obtain ⟨p, h1, h2⟩ := exists_phase h0 hA τ
    exact ((hp p).1 ⟨τ, h1, h2, hf⟩).2 rfl

/-- The hypotheses of `every_synchronizer` can be met for every `L ≥ 1`, by a network with `16 L + 10` neurons. -/
theorem not_simulated {L : ℕ} (hL : 1 ≤ L) :
    ∃ (V' : Type) (_ : Fintype V') (w' : V' → V' → ℝ) (b' : V' → ℝ) (S' : Finset V') (g : Bool ↪ V'),
      Fintype.card V' = 16 * L + 10 ∧ (∀ v, 0 ≤ b' v) ∧
        Simulates notW (fun _ => 0) ∅ (fun v => v = true) w' b' S' g L := by
  obtain ⟨V', i, w', b', S', g, hc, hb', h⟩ :=
    exists_simulates notW (fun _ => 0) ∅ (fun _ => le_rfl) (fun v => v = true) hL
  exact ⟨V', i, w', b', S', g, by rw [hc, Fintype.card_bool]; omega, hb', h⟩

end NeuralSynchronizer
