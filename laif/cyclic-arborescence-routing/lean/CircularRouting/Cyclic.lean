import Mathlib

/-!
# Circular arborescence routing with cyclically adjacent arborescences

Trees `0, …, k-1` are given by parent maps `par i : V → V` towards the root `d` (`reach`), arc-disjoint at every
vertex other than `d` (`disj`). The order is cyclically adjacent (`adj`): if an edge carries an arc `v → w` of tree
`i` and the reverse arc `w → v` of tree `j`, then `j = i + 1` or `i = j + 1` modulo `k`.

A packet state is a vertex and a counter `c`; the packet uses tree `c % k`. At `v ≠ d` it follows the arc of its
tree if that edge has not failed, and otherwise switches to the next tree at the same vertex (`step`).

* `hits_false`: there is no infinite sequence of hits on fewer than `k` failed edges (the combinatorial core).
* `circular_delivers`: for `k ≥ 3` and fewer than `k` failed edges, every packet reaches `d`.
* `circular_delivers_nonvacuous`: three arc-disjoint trees of `K₄` satisfy all hypotheses, and
  `k_failures_can_cut` shows that `k` failed edges can keep a packet away from `d` in the same instance.
-/

namespace CircularRouting

variable {V : Type*} [DecidableEq V]

/-- One routing step: stay at the root, switch tree on a failed edge, otherwise follow the tree. -/
def step (k : ℕ) (d : V) (par : ℕ → V → V) (F : Finset (Sym2 V)) (s : V × ℕ) : V × ℕ :=
  if s.1 = d then s
  else if s(s.1, par (s.2 % k) s.1) ∈ F then (s.1, s.2 + 1)
  else (par (s.2 % k) s.1, s.2)

lemma mod_ne_of_lt {k c g : ℕ} (h0 : 0 < g) (hg : g < k) : (c + g) % k ≠ c % k := by
  intro h
  have h2 : c + g ≡ c + 0 [MOD k] := by rw [add_zero]; exact h
  have h3 := Nat.ModEq.add_left_cancel' c h2
  unfold Nat.ModEq at h3
  rw [Nat.mod_eq_of_lt hg, Nat.zero_mod] at h3
  omega

lemma iter_ne_of_cycle {f : V → V} {a d : V} {m : ℕ} (hc : f^[m + 1] a = a)
    (hne : ∀ j ≤ m, f^[j] a ≠ d) (n : ℕ) : f^[n] a ≠ d := by
  have hp : Function.IsPeriodicPt f (m + 1) a := hc
  rw [← hp.iterate_mod_apply]
  exact hne _ (by have := Nat.mod_lt n (by omega : 0 < m + 1); omega)

section Core

variable (k : ℕ) (d : V) (par : ℕ → V → V) (F : Finset (Sym2 V))

/-- No infinite hit sequence: hit `t` is at `x t` on tree `(c₀ + t) % k`, on a failed edge, and the packet walks
from hit `t` to hit `t + 1` along tree `(c₀ + t + 1) % k` without visiting `d`. -/
theorem hits_false (hk : 3 ≤ k)
    (reach : ∀ i < k, ∀ v, ∃ n, (par i)^[n] v = d)
    (disj : ∀ i < k, ∀ j < k, ∀ v, v ≠ d → par i v = par j v → i = j)
    (adj : ∀ i < k, ∀ j < k, ∀ v, v ≠ d → par i v ≠ d → par j (par i v) = v →
      j = (i + 1) % k ∨ i = (j + 1) % k)
    (hF : F.card < k) (c₀ : ℕ) (x : ℕ → V) (hx : ∀ t, x t ≠ d)
    (hfail : ∀ t, s(x t, par ((c₀ + t) % k) (x t)) ∈ F)
    (hmove : ∀ t, ∃ m, x (t + 1) = (par ((c₀ + t + 1) % k))^[m] (x t) ∧
      ∀ j ≤ m, (par ((c₀ + t + 1) % k))^[j] (x t) ≠ d) : False := by
  have hk0 : 0 < k := by omega
  have trlt : ∀ t, (c₀ + t) % k < k := fun t => Nat.mod_lt _ hk0
  set e : ℕ → Sym2 V := fun t => s(x t, par ((c₀ + t) % k) (x t)) with he
  -- two hits `a < a + g` with `g < k` lie on different trees
  have trne : ∀ a g, 0 < g → g < k → (c₀ + (a + g)) % k ≠ (c₀ + a) % k := by
    intro a g h0 hg; rw [← add_assoc]; exact mod_ne_of_lt h0 hg
  -- a shared edge of two different trees is used in opposite directions
  have opp : ∀ a b, (c₀ + a) % k ≠ (c₀ + b) % k → e a = e b →
      x a = par ((c₀ + b) % k) (x b) ∧ par ((c₀ + a) % k) (x a) = x b := by
    intro a b hab hab'
    rcases Sym2.eq_iff.1 hab' with ⟨h1, h2⟩ | h
    · exact absurd (disj _ (trlt a) _ (trlt b) (x a) (hx a) (by rw [h2, h1])) hab
    · exact h
  -- consecutive hits never share an edge: the tree would contain a cycle
  have G1 : ∀ a, e a ≠ e (a + 1) := by
    intro a h
    have hne : (c₀ + a) % k ≠ (c₀ + (a + 1)) % k := fun h' => trne a 1 one_pos (by omega) h'.symm
    obtain ⟨h1, _⟩ := opp a (a + 1) hne h
    obtain ⟨m, hm, hjm⟩ := hmove a
    set f := par ((c₀ + a + 1) % k)
    have hc : f^[m + 1] (x a) = x a := by
      rw [Function.iterate_succ_apply', ← hm, h1, ← add_assoc]
    obtain ⟨n, hn⟩ := reach _ (Nat.mod_lt _ hk0) (x a)
    exact iter_ne_of_cycle hc hjm n hn
  -- two hits at distance `g < k` on one edge are at distance `k - 1`
  have gap : ∀ a g, 0 < g → g < k → e a = e (a + g) → g = k - 1 := by
    intro a g h0 hg h
    obtain ⟨h1, h2⟩ := opp a (a + g) (fun h' => trne a g h0 hg h'.symm) h
    have hw : par ((c₀ + a) % k) (x a) ≠ d := by rw [h2]; exact hx _
    have := adj _ (trlt a) _ (trlt (a + g)) (x a) (hx a) hw (by rw [h2, ← h1])
    rcases this with h3 | h3
    · rw [Nat.mod_add_mod, ← add_assoc] at h3
      have h4 := Nat.ModEq.add_left_cancel' (c₀ + a) (h3 : c₀ + a + g ≡ c₀ + a + 1 [MOD k])
      unfold Nat.ModEq at h4
      rw [Nat.mod_eq_of_lt hg, Nat.mod_eq_of_lt (by omega : 1 < k)] at h4
      subst h4; exact absurd h (G1 a)
    · have h4 : (c₀ + a) + (g + 1) ≡ (c₀ + a) + 0 [MOD k] := by
        unfold Nat.ModEq
        rw [Nat.mod_add_mod] at h3
        rw [add_zero, h3]; congr 1; omega
      have h5 := Nat.ModEq.add_left_cancel' (c₀ + a) h4
      unfold Nat.ModEq at h5
      rw [Nat.zero_mod] at h5
      by_contra hne
      rw [Nat.mod_eq_of_lt (by omega : g + 1 < k)] at h5
      omega
  -- every window of `k` hits contains a repeated edge, which forces `e t = e (t + (k - 1))`
  have G2 : ∀ t, e t = e (t + (k - 1)) := by
    intro t
    have hmaps : ∀ j ∈ Finset.range k, e (t + j) ∈ F := fun j _ => hfail (t + j)
    obtain ⟨i, hi, j, hj, hij, hij'⟩ :=
      Finset.exists_ne_map_eq_of_card_lt_of_maps_to (by simpa using hF) hmaps
    simp only [Finset.mem_range] at hi hj
    rcases lt_or_gt_of_ne hij with h | h
    · have := gap (t + i) (j - i) (by omega) (by omega) (by rw [show t + i + (j - i) = t + j by omega]; exact hij')
      have hi0 : i = 0 := by omega
      have hj1 : j = k - 1 := by omega
      subst hi0; subst hj1; simpa using hij'
    · have := gap (t + j) (i - j) (by omega) (by omega)
        (by rw [show t + j + (i - j) = t + i by omega]; exact hij'.symm)
      have hj0 : j = 0 := by omega
      have hi1 : i = k - 1 := by omega
      subst hj0; subst hi1; simpa using hij'.symm
  -- hits `0`, `k - 1` and `2k - 2` use one edge on three different trees
  have h01 := G2 0
  have h12 := G2 (0 + (k - 1))
  simp only [zero_add] at h01 h12
  have t01 : (c₀ + 0) % k ≠ (c₀ + (k - 1)) % k := fun h' => trne 0 (k - 1) (by omega) (by omega) (by simpa using h'.symm)
  have t02 : (c₀ + 0) % k ≠ (c₀ + (k - 1 + (k - 1))) % k := by
    intro h'
    have : (c₀ + (k - 1 + (k - 1))) % k = (c₀ + (k - 2)) % k := by
      rw [show c₀ + (k - 1 + (k - 1)) = c₀ + (k - 2) + k by omega, Nat.add_mod_right]
    rw [this] at h'
    exact trne 0 (k - 2) (by omega) (by omega) (by simpa using h'.symm)
  have t12 : (c₀ + (k - 1)) % k ≠ (c₀ + (k - 1 + (k - 1))) % k := fun h' =>
    trne (k - 1) (k - 1) (by omega) (by omega) h'.symm
  obtain ⟨a1, a2⟩ := opp 0 (k - 1) t01 h01
  obtain ⟨b1, b2⟩ := opp 0 (k - 1 + (k - 1)) t02 (h01.trans h12)
  have hxx : x (k - 1) = x (k - 1 + (k - 1)) := a2.symm.trans b2
  apply t12
  refine disj _ (trlt _) _ (trlt _) (x (k - 1)) (hx _) ?_
  rw [← a1, hxx, ← b1]

/-- Circular arborescence routing with cyclically adjacent arborescences delivers every packet when fewer than
`k` edges have failed. -/
theorem circular_delivers (hk : 3 ≤ k)
    (reach : ∀ i < k, ∀ v, ∃ n, (par i)^[n] v = d)
    (disj : ∀ i < k, ∀ j < k, ∀ v, v ≠ d → par i v = par j v → i = j)
    (adj : ∀ i < k, ∀ j < k, ∀ v, v ≠ d → par i v ≠ d → par j (par i v) = v →
      j = (i + 1) % k ∨ i = (j + 1) % k)
    (hF : F.card < k) (s : V × ℕ) : ∃ n, ((step k d par F)^[n] s).1 = d := by
  have hk0 : 0 < k := by omega
  by_contra hno
  push_neg at hno
  let R : V × ℕ → Prop := fun p => ∃ n, (step k d par F)^[n] s = p
  have Rne : ∀ p, R p → p.1 ≠ d := by rintro p ⟨n, rfl⟩; exact hno n
  have Rstep : ∀ p, R p → R (step k d par F p) := by
    rintro p ⟨n, rfl⟩; exact ⟨n + 1, Function.iterate_succ_apply' _ _ _⟩
  -- from a reachable state, the packet hits a failed edge on its current tree
  have F1 : ∀ p : V × ℕ, R p → ∃ m, (∀ j ≤ m, R ((par (p.2 % k))^[j] p.1, p.2)) ∧
      s((par (p.2 % k))^[m] p.1, par (p.2 % k) ((par (p.2 % k))^[m] p.1)) ∈ F := by
    rintro ⟨v, c⟩ hp
    set f := par (c % k)
    have walk : ∀ j, (∀ j' < j, s(f^[j'] v, f (f^[j'] v)) ∉ F) → R (f^[j] v, c) := by
      intro j
      induction j with
      | zero => intro _; simpa using hp
      | succ j ih =>
        intro hj
        have hr := ih (fun j' hj' => hj j' (by omega))
        have hs := Rstep _ hr
        have hnd : f^[j] v ≠ d := Rne _ hr
        have hn2 : s(f^[j] v, par (c % k) (f^[j] v)) ∉ F := hj j (by omega)
        have heq : step k d par F (f^[j] v, c) = (par (c % k) (f^[j] v), c) := by
          unfold step; dsimp only; rw [if_neg hnd, if_neg hn2]
        rw [heq] at hs
        rwa [Function.iterate_succ_apply']
    have hex : ∃ j, s(f^[j] v, f (f^[j] v)) ∈ F := by
      by_contra hn
      push_neg at hn
      obtain ⟨n, hn'⟩ := reach _ (Nat.mod_lt c hk0) v
      exact Rne _ (walk n (fun j' _ => hn j')) hn'
    classical
    refine ⟨Nat.find hex, fun j hj => walk j (fun j' hj' => Nat.find_min hex (by omega)), Nat.find_spec hex⟩
  choose! M hM using F1
  obtain ⟨v₀, c₀⟩ := s
  -- `y t` is the vertex at which the packet starts to use counter `c₀ + t`
  let y : ℕ → V := fun t => Nat.rec v₀ (fun t yt => (par ((c₀ + t) % k))^[M (yt, c₀ + t)] yt) t
  have yR : ∀ t, R (y t, c₀ + t) := by
    intro t
    induction t with
    | zero => exact ⟨0, rfl⟩
    | succ t ih =>
      obtain ⟨hall, hf⟩ := hM _ ih
      have hr := hall _ le_rfl
      have hs := Rstep _ hr
      dsimp only at hr hf
      have hnd := Rne _ hr
      dsimp only at hnd
      have heq : step k d par F ((par ((c₀ + t) % k))^[M (y t, c₀ + t)] (y t), c₀ + t) =
          ((par ((c₀ + t) % k))^[M (y t, c₀ + t)] (y t), c₀ + t + 1) := by
        unfold step; dsimp only; rw [if_neg hnd, if_pos hf]
      rw [heq] at hs
      exact hs
  refine hits_false k d par F hk reach disj adj hF c₀ (fun t => y (t + 1)) (fun t => Rne _ (yR (t + 1)))
    (fun t => (hM _ (yR t)).2) (fun t => ⟨M (y (t + 1), c₀ + (t + 1)), rfl, fun j hj => ?_⟩)
  exact Rne _ ((hM _ (yR (t + 1))).1 j hj)

end Core

/-! ## The hypotheses can hold, and `k` failures can cut the root off -/

/-- Three arc-disjoint spanning in-trees of `K₄` rooted at `0`. -/
def k4par (i : ℕ) (v : Fin 4) : Fin 4 :=
  if i = 0 then ![0, 0, 1, 1] v else if i = 1 then ![0, 2, 0, 2] v else ![0, 3, 3, 0] v

/-- The root edges of `K₄`. -/
def k4cut : Finset (Sym2 (Fin 4)) := {s(1, 0), s(2, 0), s(3, 0)}

theorem k4_reach : ∀ i < 3, ∀ v, ∃ n, (k4par i)^[n] v = 0 := by
  intro i hi v; exact ⟨2, by interval_cases i <;> fin_cases v <;> rfl⟩

theorem k4_disj : ∀ i < 3, ∀ j < 3, ∀ v : Fin 4, v ≠ 0 → k4par i v = k4par j v → i = j := by
  intro i hi j hj v; interval_cases i <;> interval_cases j <;> fin_cases v <;> decide

theorem k4_adj : ∀ i < 3, ∀ j < 3, ∀ v : Fin 4, v ≠ 0 → k4par i v ≠ 0 → k4par j (k4par i v) = v →
    j = (i + 1) % 3 ∨ i = (j + 1) % 3 := by
  intro i hi j hj v; interval_cases i <;> interval_cases j <;> fin_cases v <;> decide

/-- All hypotheses of `circular_delivers` hold for `K₄` with `k = 3` and two failed root edges. -/
theorem circular_delivers_nonvacuous :
    ∃ (par : ℕ → Fin 4 → Fin 4) (F : Finset (Sym2 (Fin 4))), F.card = 2 ∧
      (∀ i < 3, ∀ v, ∃ n, (par i)^[n] v = 0) ∧
      (∀ i < 3, ∀ j < 3, ∀ v, v ≠ 0 → par i v = par j v → i = j) ∧
      (∀ i < 3, ∀ j < 3, ∀ v, v ≠ 0 → par i v ≠ 0 → par j (par i v) = v →
        j = (i + 1) % 3 ∨ i = (j + 1) % 3) :=
  ⟨k4par, {s(1, 0), s(2, 0)}, by decide, k4_reach, k4_disj, k4_adj⟩

/-- With `k = 3` failed edges (all root edges of `K₄`) a packet started at `1` never reaches the root. -/
theorem k_failures_can_cut (n c : ℕ) : ((step 3 0 k4par k4cut)^[n] (1, c)).1 ≠ 0 := by
  have hcut : ∀ v : Fin 4, v ≠ 0 → s(v, 0) ∈ k4cut := by decide
  have inv : ∀ p : Fin 4 × ℕ, p.1 ≠ 0 → (step 3 0 k4par k4cut p).1 ≠ 0 := by
    rintro ⟨v, c⟩ hv
    simp only at hv
    unfold step
    simp only [if_neg hv]
    split_ifs with h
    · exact hv
    · intro h0; exact h (by simp only at h0 ⊢; rw [h0]; exact hcut v hv)
  induction n with
  | zero => exact (by decide : (1 : Fin 4) ≠ 0)
  | succ n ih => rw [Function.iterate_succ_apply']; exact inv _ ih

end CircularRouting
