import NeuralSynchronizer.Examples
import NeuralSynchronizer.Synchronizer

/-!
# Timers need `Θ(min(t, L) + log t)` gates

* `timer_log_bound`: a timer with parameter `t` on `V` has `t < 2 ^ |V|`.
* `counter_out`: a network with `2 k` threshold gates and all latencies `1` counts the rounds modulo `2 ^ k`, and one of its gates fires
  for the first time in round `2 ^ k`.
* `timer_upper_bound`: for all `t, L ≥ 1` there is a timer with one start neuron and at most `17 min(t, L) + 8 ⌈log₂ t⌉` further
  gates. Its output fires for the first time in a round between `t` and `33 L t`, for all latencies in `{1, ..., L}`.
-/

noncomputable section

namespace NeuralSynchronizer

open Finset Classical

/-- With all latencies `1`, the state in one round determines the next one. -/
theorem fires_sync {V : Type*} [Fintype V] (w : V → V → ℝ) (b : V → ℝ) (S : Finset V) (τ : ℕ) (v : V) :
    Fires w b S (fun _ _ => 1) (τ + 1) v ↔ b v ≤ ∑ u, if Fires w b S (fun _ _ => 1) τ u then w u v else 0 := by
  rw [fires_succ, pot]
  have e : (∑ u, if 1 ≤ lat (fun _ _ => 1) u v ∧ lat (fun _ _ => 1) u v ≤ τ + 1 ∧
      Fires w b S (fun _ _ => 1) (τ + 1 - lat (fun _ _ => 1) u v) u then w u v else 0) =
      ∑ u, if Fires w b S (fun _ _ => 1) τ u then w u v else 0 := by
    refine Finset.sum_congr rfl (fun u _ => if_congr ?_ rfl rfl)
    simp [lat]
  rw [e]

/-- If `y` fires when all latencies are `1`, and never before round `t`, then `t < 2 ^ |V|`. -/
theorem timer_log_bound {V : Type*} [Fintype V] (w : V → V → ℝ) (b : V → ℝ) (S : Finset V) {t : ℕ} {y : V}
    (hfire : ∃ τ, Fires w b S (fun _ _ => 1) τ y) (hlate : ∀ τ < t, ¬ Fires w b S (fun _ _ => 1) τ y) :
    t < 2 ^ Fintype.card V := by
  let st : ℕ → Finset V := fun τ => univ.filter (fun v => Fires w b S (fun _ _ => 1) τ v)
  have hst : ∀ τ v, v ∈ st τ ↔ Fires w b S (fun _ _ => 1) τ v := fun τ v => by simp [st]
  have next : ∀ i j, st i = st j → st (i + 1) = st (j + 1) := by
    intro i j h
    ext v
    rw [hst, hst, fires_sync, fires_sync]
    have e : ∀ u, Fires w b S (fun _ _ => 1) i u ↔ Fires w b S (fun _ _ => 1) j u := fun u => by rw [← hst, ← hst, h]
    rw [Finset.sum_congr rfl (fun u _ => if_congr (e u) rfl rfl)]
  have shift : ∀ d i j, st i = st j → st (i + d) = st (j + d) := by
    intro d
    induction d with
    | zero => exact fun i j h => h
    | succ d ih => exact fun i j h => next _ _ (ih i j h)
  let T := Nat.find hfire
  have hT : Fires w b S (fun _ _ => 1) T y := Nat.find_spec hfire
  have hmin : ∀ τ < T, ¬ Fires w b S (fun _ _ => 1) τ y := fun τ h => Nat.find_min hfire h
  have htT : t ≤ T := by
    by_contra h
    exact hlate T (by omega) hT
  have ne : ∀ i j, i < j → j ≤ T → st i ≠ st j := by
    intro i j hij hj h
    have h1 := shift (T - j) i j h
    rw [show j + (T - j) = T by omega] at h1
    exact hmin (i + (T - j)) (by omega) ((hst _ _).1 (h1 ▸ (hst T y).2 hT))
  have inj : Set.InjOn st (range (T + 1) : Finset ℕ) := by
    intro i hi j hj h
    have hi' : i < T + 1 := by simpa using hi
    have hj' : j < T + 1 := by simpa using hj
    rcases lt_trichotomy i j with h1 | h1 | h1
    · exact absurd h (ne i j h1 (by omega))
    · exact h1
    · exact absurd h.symm (ne j i h1 (by omega))
  have h1 := card_le_card (subset_univ ((range (T + 1)).image st))
  rw [card_image_of_injOn inj, card_range, card_univ, Fintype.card_finset] at h1
  omega

/-! ### A counter with two gates per bit -/

/-- Weights of the counter. The gates `(j, true)` and `(j, false)` count `2 ^ j` and `- 2 ^ j` for all bits from `j` on. -/
def cw (k : ℕ) (u v : Fin k × Bool) : ℝ := if u.1.1 < v.1.1 + 1 then (if u.2 = true then 2 ^ u.1.1 else -2 ^ u.1.1) else 0

/-- Thresholds of the counter. -/
def cb (k : ℕ) (v : Fin k × Bool) : ℝ := if v.2 = true then 2 ^ v.1.1 - 1 else 2 ^ (v.1.1 + 1) - 1

/-- Firing in the counter. -/
def cf (k τ : ℕ) (v : Fin k × Bool) : Prop := Fires (cw k) (cb k) ∅ (fun _ _ => 1) τ v

/-- Contribution of bit `j`. -/
def cd (k τ : ℕ) (j : Fin k) : ℝ := (if cf k τ (j, true) then 2 ^ j.1 else 0) + (if cf k τ (j, false) then -2 ^ j.1 else 0)

theorem tele {k n : ℕ} (hn : n ≤ k) (g : ℕ → ℝ) :
    (∑ j : Fin k, if j.1 < n then g (j.1 + 1) - g j.1 else 0) = g n - g 0 := by
  rw [Fin.sum_univ_eq_sum_range (fun j => if j < n then g (j + 1) - g j else 0) k, ← Finset.sum_filter]
  have e : (range k).filter (fun j => j < n) = range n := by
    ext j
    simp only [mem_filter, mem_range]
    omega
  rw [e, Finset.sum_range_sub]

theorem bit_step (j τ : ℕ) :
    ((if (2 : ℝ) ^ j - 1 ≤ ((τ % 2 ^ (j + 1) : ℕ) : ℝ) then (2 : ℝ) ^ j else 0) +
      (if (2 : ℝ) ^ (j + 1) - 1 ≤ ((τ % 2 ^ (j + 1) : ℕ) : ℝ) then -(2 : ℝ) ^ j else 0)) =
      (((τ + 1) % 2 ^ (j + 1) : ℕ) : ℝ) - (((τ + 1) % 2 ^ j : ℕ) : ℝ) := by
  have hM : 0 < 2 ^ j := Nat.pos_of_ne_zero (by positivity)
  have e2 : 2 ^ (j + 1) = 2 * 2 ^ j := by ring
  have hr : ((2 : ℝ) ^ j) = ((2 ^ j : ℕ) : ℝ) := by push_cast; rfl
  have hr2 : ((2 : ℝ) ^ (j + 1)) = ((2 * 2 ^ j : ℕ) : ℝ) := by push_cast; ring
  have hdvd : (τ + 1) % 2 ^ j = ((τ + 1) % (2 * 2 ^ j)) % 2 ^ j := (Nat.mod_mod_of_dvd _ (Dvd.intro_left 2 rfl)).symm
  have hs : (τ + 1) % (2 * 2 ^ j) = (τ % (2 * 2 ^ j) + 1) % (2 * 2 ^ j) := (Nat.mod_add_mod _ _ _).symm
  rw [hr, hr2, e2, hdvd, hs]
  have hm : τ % (2 * 2 ^ j) < 2 * 2 ^ j := Nat.mod_lt _ (by omega)
  generalize τ % (2 * 2 ^ j) = m at *
  generalize 2 ^ j = M at *
  have c1 : (((M : ℕ) : ℝ) - 1 ≤ (m : ℝ)) ↔ M ≤ m + 1 := by
    rw [sub_le_iff_le_add]; exact_mod_cast Iff.rfl
  have c2 : (((2 * M : ℕ) : ℝ) - 1 ≤ (m : ℝ)) ↔ 2 * M ≤ m + 1 := by
    rw [sub_le_iff_le_add]; exact_mod_cast Iff.rfl
  simp only [c1, c2]
  rcases Nat.lt_or_ge (m + 1) M with h | h
  · rw [if_neg (by omega), if_neg (by omega), Nat.mod_eq_of_lt (show m + 1 < 2 * M by omega), Nat.mod_eq_of_lt h]
    ring
  · rcases Nat.lt_or_ge (m + 1) (2 * M) with h' | h'
    · have e3 : (m + 1) % M = m + 1 - M := by
        rw [Nat.mod_eq_sub_mod h, Nat.mod_eq_of_lt (by omega)]
      rw [if_pos h, if_neg (by omega), Nat.mod_eq_of_lt h', e3, Nat.cast_sub h]
      ring
    · have e3 : m + 1 = 2 * M := by omega
      rw [if_pos h, if_pos h', e3, Nat.mod_self, Nat.zero_mod]
      ring

theorem cf_succ (k τ : ℕ) (v : Fin k × Bool) (h : ∀ j : Fin k, cd k τ j = ((τ % 2 ^ (j.1 + 1) : ℕ) : ℝ) - ((τ % 2 ^ j.1 : ℕ) : ℝ)) :
    cf k (τ + 1) v ↔ cb k v ≤ ((τ % 2 ^ (v.1.1 + 1) : ℕ) : ℝ) := by
  rw [cf, fires_sync]
  have e : (∑ u, if Fires (cw k) (cb k) ∅ (fun _ _ => 1) τ u then cw k u v else 0) = ((τ % 2 ^ (v.1.1 + 1) : ℕ) : ℝ) := by
    rw [Fintype.sum_prod_type]
    have e1 : ∀ j : Fin k, (∑ c : Bool, if Fires (cw k) (cb k) ∅ (fun _ _ => 1) τ (j, c) then cw k (j, c) v else 0) =
        if j.1 < v.1.1 + 1 then ((τ % 2 ^ (j.1 + 1) : ℕ) : ℝ) - ((τ % 2 ^ j.1 : ℕ) : ℝ) else 0 := by
      intro j
      rw [Fintype.sum_bool, ← h j]
      by_cases hj : j.1 < v.1.1 + 1
      · simp [cw, cd, cf, hj]
        rfl
      · simp [cw, hj]
    rw [Finset.sum_congr rfl (fun j _ => e1 j),
      tele (show v.1.1 + 1 ≤ k from v.1.2) (fun n => ((τ % 2 ^ n : ℕ) : ℝ))]
    simp [Nat.mod_one]
  rw [e]

/-- The counter counts the rounds. -/
theorem counter (k τ : ℕ) : ∀ j : Fin k, cd k τ j = ((τ % 2 ^ (j.1 + 1) : ℕ) : ℝ) - ((τ % 2 ^ j.1 : ℕ) : ℝ) := by
  induction τ with
  | zero =>
    intro j
    have h : ∀ v, ¬ cf k 0 v := fun v hv => by
      rw [cf, fires_zero] at hv
      simp at hv
    simp [cd, h]
  | succ τ ih =>
    intro j
    have h1 : cf k (τ + 1) (j, true) ↔ (2 : ℝ) ^ j.1 - 1 ≤ ((τ % 2 ^ (j.1 + 1) : ℕ) : ℝ) := by
      rw [cf_succ k τ _ ih]; simp [cb]
    have h2 : cf k (τ + 1) (j, false) ↔ (2 : ℝ) ^ (j.1 + 1) - 1 ≤ ((τ % 2 ^ (j.1 + 1) : ℕ) : ℝ) := by
      rw [cf_succ k τ _ ih]; simp [cb]
    rw [← bit_step]
    simp only [cd, h1, h2]

/-- The last gate of the counter fires for the first time in round `2 ^ (k + 1)`. -/
theorem counter_out (k : ℕ) :
    cf (k + 1) (2 ^ (k + 1)) (Fin.last k, false) ∧ ∀ τ < 2 ^ (k + 1), ¬ cf (k + 1) τ (Fin.last k, false) := by
  have hM : 0 < 2 ^ (k + 1) := Nat.pos_of_ne_zero (by positivity)
  have key : ∀ τ < 2 ^ (k + 1), (cf (k + 1) (τ + 1) (Fin.last k, false) ↔ 2 ^ (k + 1) ≤ τ + 1) := by
    intro τ hτ
    rw [cf_succ (k + 1) τ _ (counter (k + 1) τ)]
    simp only [cb, Fin.val_last, Bool.false_eq_true, if_false]
    rw [Nat.mod_eq_of_lt hτ, sub_le_iff_le_add]
    exact_mod_cast Iff.rfl
  constructor
  · have h := (key (2 ^ (k + 1) - 1) (by omega)).2 (by omega)
    rwa [Nat.sub_add_cancel hM] at h
  · intro τ hτ h
    cases τ with
    | zero =>
      rw [cf, fires_zero] at h
      simp at h
    | succ τ =>
      have := (key τ (by omega)).1 h
      omega

theorem cb_nonneg (k : ℕ) (v : Fin k × Bool) : 0 ≤ cb k v := by
  have h1 : (1 : ℝ) ≤ 2 ^ v.1.1 := one_le_pow₀ (by norm_num)
  have h2 : (1 : ℝ) ≤ 2 ^ (v.1.1 + 1) := one_le_pow₀ (by norm_num)
  unfold cb
  split_ifs <;> linarith

theorem signed_cw (k : ℕ) : Signed (cw k) (fun v => v.2 = false) := by
  intro u v
  have h1 : (0 : ℝ) < 2 ^ u.1.1 := by positivity
  constructor
  · intro h
    have h' : u.2 = false := h
    simp only [cw, h']
    split_ifs <;> simp_all
  · intro h
    have h' : u.2 = true := by simpa using h
    simp only [cw, h']
    split_ifs <;> simp_all

/-! ### The timer -/

theorem signed_chainW (n : ℕ) : Signed (chainW n) (fun _ => False) := by
  intro u v
  refine ⟨fun h => h.elim, fun _ => ?_⟩
  unfold chainW
  split_ifs <;> norm_num

/-- **Timers with few gates.** For all `t, L ≥ 1` there is a network of excitatory and inhibitory gates with one start neuron and at most
`17 min(t, L) + 8 ⌈log₂ t⌉` further gates. For all latencies in `{1, ..., L}` its output is silent before round `t` and fires in
some round up to `33 L t`. -/
theorem timer_upper_bound {t L : ℕ} (ht : 1 ≤ t) (hL : 1 ≤ L) :
    ∃ (V : Type) (_ : Fintype V) (w : V → V → ℝ) (b : V → ℝ) (S : Finset V) (inh : V → Prop) (y : V),
      S.card = 1 ∧ y ∉ S ∧ (∀ v, 0 ≤ b v) ∧ Signed w inh ∧
      Fintype.card V ≤ S.card + (17 * min t L + 8 * Nat.clog 2 t) ∧
      ∀ l : V → V → ℕ, (∀ u v, 1 ≤ l u v ∧ l u v ≤ L) →
        (∃ τ ≤ 33 * (L * t), Fires w b S l τ y) ∧ ∀ τ < t, ¬ Fires w b S l τ y := by
  rcases Nat.lt_or_ge L t with hlt | hle
  · -- the counter with `k + 1` bits, synchronized
    have hex : ∃ k, t ≤ L * 2 ^ k := ⟨t, by
      have := (Nat.lt_two_pow_self (n := t)).le
      nlinarith⟩
    obtain ⟨k, hk1, hk2⟩ : ∃ k, t ≤ L * 2 ^ (k + 1) ∧ L * 2 ^ k < t := by
      have h1 := Nat.find_spec hex
      cases h : Nat.find hex with
      | zero => rw [h] at h1; simp at h1; omega
      | succ k => exact ⟨k, h ▸ h1, not_le.1 (Nat.find_min hex (by omega))⟩
    have hclog : k + 1 ≤ Nat.clog 2 t := by
      have h1 : 2 ^ k < t := lt_of_le_of_lt (Nat.le_mul_of_pos_left _ hL) hk2
      exact (Nat.lt_clog_iff_pow_lt (by norm_num)).2 h1
    obtain ⟨V', i, w', b', S', inh', g, hc, hs, hb', hsg, h⟩ :=
      synchronizer (cw (k + 1)) (cb (k + 1)) ∅ (cb_nonneg (k + 1)) (fun v => v.2 = false) hL
    have hs1 : S'.card = 1 := by simpa using hs
    have hpow : 2 ^ (k + 1) = 2 * 2 ^ k := by ring
    have hP : 1 ≤ 2 ^ k := Nat.one_le_two_pow
    have main : ∀ l : V' → V' → ℕ, (∀ u v, 1 ≤ l u v ∧ l u v ≤ L) →
        (∃ τ ≤ 33 * (L * t), Fires w' b' S' l τ (g (Fin.last k, false))) ∧
          ∀ τ < t, ¬ Fires w' b' S' l τ (g (Fin.last k, false)) := by
      intro l hl
      obtain ⟨A, h0, hA, hburst, hp⟩ := h l hl
      have up : ∀ p, A p ≤ 16 * L ^ 2 * p := by
        intro p
        induction p with
        | zero => simp [h0]
        | succ p ih =>
          have := (hA p).2
          rw [Nat.mul_succ]
          omega
      have low : ∀ p, L * p ≤ A p := by
        intro p
        induction p with
        | zero => simp
        | succ p ih =>
          have := (hA p).1
          rw [Nat.mul_succ]
          omega
      have mono : Monotone A := monotone_nat_of_le_succ (fun p => by have := (hA p).1; omega)
      have out := counter_out k
      constructor
      · obtain ⟨τ, h1, h2, h3⟩ := (hp (2 ^ (k + 1)) (Fin.last k, false)).2 out.1
        obtain ⟨q, h4, h5⟩ := hburst τ _ h3
        have hq : q ≤ 2 ^ (k + 1) := by
          by_contra hcon
          have := mono (show 2 ^ (k + 1) + 1 ≤ q by omega)
          omega
        refine ⟨τ, ?_, h3⟩
        have h6 : A q ≤ 16 * L ^ 2 * 2 ^ (k + 1) := (mono hq).trans (up _)
        have h7 : 16 * L ^ 2 * 2 ^ (k + 1) = 32 * (L * (L * 2 ^ k)) := by rw [hpow]; ring
        have h8 : L * (L * 2 ^ k) ≤ L * t := Nat.mul_le_mul_left L hk2.le
        have h9 : L ≤ L * t := Nat.le_mul_of_pos_right L ht
        omega
      · intro τ hτ hf
        obtain ⟨q, h4, h5⟩ := hburst τ _ hf
        have hq : 2 ^ (k + 1) ≤ q := by
          by_contra hcon
          have h6 := (hA q).1
          exact out.2 q (by omega) ((hp q _).1 ⟨τ, h4, by omega, hf⟩)
        have h6 := low q
        have h7 : L * 2 ^ (k + 1) ≤ L * q := Nat.mul_le_mul_left L hq
        omega
    refine ⟨V', i, w', b', S', inh', g (Fin.last k, false), hs1, ?_, hb', hsg (signed_cw (k + 1)), ?_, main⟩
    · intro hy
      exact (main (fun _ _ => 1) (fun _ _ => ⟨le_rfl, hL⟩)).2 0 (by omega) ((fires_zero _ _ _ _ _).2 hy)
    · rw [hc, hs1, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool, Nat.min_eq_right hlt.le]
      omega
  · refine ⟨Fin (t + 1), inferInstance, chainW t, fun _ => 1, {0}, fun _ => False, Fin.last t, card_singleton _, ?_,
      fun _ => zero_le_one, signed_chainW t, ?_, ?_⟩
    · rw [mem_singleton, Fin.ext_iff, Fin.val_last]
      simp
      omega
    · rw [Fintype.card_fin, card_singleton, Nat.min_eq_left hle]
      omega
    · intro l hl
      refine ⟨?_, (chain_attains t l (fun u v => (hl u v).1)).2⟩
      obtain ⟨τ, h1, h2⟩ := chain_fires_le t l (fun u v => (hl u v).1) (fun u v => (hl u v).2) t (Nat.lt_succ_self t)
      exact ⟨τ, by omega, h2⟩

end NeuralSynchronizer
