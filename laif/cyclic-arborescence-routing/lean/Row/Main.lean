import Mathlib

/-!
# Circular failover routing along arc-disjoint arborescences

A family of `k` spanning arborescences rooted at a destination `d` on a vertex type `V` is given
by parent maps `P i : V → V` (`i : Fin k`). A packet is in a state `(v, i)`: it sits at `v` and
is routed along arborescence `i`. Failures form a finite set `F` of undirected edges. In circular
routing, a packet at `v ≠ d` forwards along the arc `v → P i v` if its edge is not failed, and
otherwise switches to arborescence `i + 1` (indices modulo `k`) and stays at `v`.

Main result: if the arborescences are arc-disjoint and any two arborescences sharing an
undirected edge are cyclically consecutive, then for `k ≥ 3` every packet reaches `d` whenever at
most `k - 1` edges fail.
-/

namespace CyclicRouting

open Fin.NatCast

variable {V : Type*} [DecidableEq V] {k : ℕ} [NeZero k]

/-- One forwarding step of circular routing. -/
def step (P : Fin k → V → V) (d : V) (F : Finset (Sym2 V)) (s : V × Fin k) : V × Fin k :=
  if s.1 = d then s
  else if s(s.1, P s.2 s.1) ∈ F then (s.1, s.2 + 1)
  else (P s.2 s.1, s.2)

/-- Each `P i` is the parent map of a spanning arborescence rooted at `d`: the root is fixed and
every vertex reaches the root by following parents. -/
def IsArborescenceFamily (P : Fin k → V → V) (d : V) : Prop :=
  (∀ i, P i d = d) ∧ ∀ i v, ∃ N, (P i)^[N] v = d

/-- The arborescences are arc-disjoint: no arc `v → w` with `v ≠ d` lies in two of them. -/
def ArcDisjoint (P : Fin k → V → V) (d : V) : Prop :=
  ∀ v, v ≠ d → ∀ i j, P i v = P j v → i = j

/-- Two distinct arborescences containing the same undirected edge are cyclically consecutive. -/
def SharedEdgesConsecutive (P : Fin k → V → V) (d : V) : Prop :=
  ∀ i j v w, v ≠ d → w ≠ d → i ≠ j → s(v, P i v) = s(w, P j w) → j = i + 1 ∨ i = j + 1

lemma cycle_root {P : Fin k → V → V} {d : V} (hA : IsArborescenceFamily P d) (i : Fin k)
    (x : V) (m : ℕ) (h : (P i)^[m + 1] x = x) : x = d := by
  obtain ⟨N, hN⟩ := hA.2 i x
  have hper : Function.IsPeriodicPt (P i) ((m + 1) * N) x :=
    (show Function.IsPeriodicPt (P i) (m + 1) x from h).mul_const N
  have hd : ∀ n, (P i)^[n] d = d := fun n => Function.iterate_fixed (hA.1 i) n
  have e : (m + 1) * N = m * N + N := by ring
  have : (P i)^[(m + 1) * N] x = d := by
    rw [e, Function.iterate_add_apply, hN, hd]
  exact hper.eq.symm.trans this

lemma climb (P : Fin k → V → V) (d : V) (F : Finset (Sym2 V)) (i : Fin k) :
    ∀ N v, (P i)^[N] v = d →
    (∃ n, ((step P d F)^[n] (v, i)).1 = d) ∨
    (∃ j, (P i)^[j] v ≠ d ∧ s((P i)^[j] v, P i ((P i)^[j] v)) ∈ F ∧
       (step P d F)^[j + 1] (v, i) = ((P i)^[j] v, i + 1)) := by
  intro N
  induction N with
  | zero => intro v hv; left; exact ⟨0, by simpa using hv⟩
  | succ N ih =>
    intro v hv
    by_cases hvd : v = d
    · left; exact ⟨0, by simpa using hvd⟩
    by_cases hf : s(v, P i v) ∈ F
    · right
      refine ⟨0, by simpa using hvd, by simpa using hf, ?_⟩
      simp [step, hvd, hf]
    · have hs : step P d F (v, i) = (P i v, i) := by simp [step, hvd, hf]
      rw [Function.iterate_succ_apply] at hv
      rcases ih (P i v) hv with ⟨n, hn⟩ | ⟨j, h1, h2, h3⟩
      · left
        exact ⟨n + 1, by rw [Function.iterate_succ_apply, hs]; exact hn⟩
      · right
        refine ⟨j + 1, ?_, ?_, ?_⟩
        · rw [Function.iterate_succ_apply]; exact h1
        · rw [Function.iterate_succ_apply]; exact h2
        · show (step P d F)^[(j + 1) + 1] (v, i) = ((P i)^[j + 1] v, i + 1)
          rw [Function.iterate_succ_apply, hs, h3, Function.iterate_succ_apply]

lemma three_arbs {P : Fin k → V → V} {d : V} (hD : ArcDisjoint P d) {p q r : V}
    {a b c : Fin k} (hp : p ≠ d) (hq : q ≠ d) (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c)
    (h1 : s(p, P a p) = s(q, P b q)) (h2 : s(p, P a p) = s(r, P c r)) : False := by
  rcases Sym2.eq_iff.1 h1 with ⟨e1, e2⟩ | ⟨e1, e2⟩
  · subst e1; exact hab (hD _ hp _ _ e2)
  rcases Sym2.eq_iff.1 h2 with ⟨f1, f2⟩ | ⟨f1, f2⟩
  · subst f1; exact hac (hD _ hp _ _ f2)
  have hqr : q = r := e2.symm.trans f2
  subst hqr
  exact hbc (hD _ hq _ _ (e1.symm.trans f1))

/-- The combinatorial core: an infinite sequence of switches, the `t`-th one leaving
arborescence `b t` at vertex `x (t + 1)` over a failed edge, is impossible. -/
lemma core (hk : 3 ≤ k) {P : Fin k → V → V} {d : V} {F : Finset (Sym2 V)}
    (hA : IsArborescenceFamily P d) (hD : ArcDisjoint P d) (hS : SharedEdgesConsecutive P d)
    (hF : F.card ≤ k - 1) (x : ℕ → V) (b : ℕ → Fin k)
    (hb : ∀ t, b (t + 1) = b t + 1) (hq : ∀ t, x (t + 1) ≠ d)
    (hmem : ∀ t, s(x (t + 1), P (b t) (x (t + 1))) ∈ F)
    (hcl : ∀ t, ∃ j, x (t + 1) = (P (b t))^[j] (x t)) : False := by
  have hbadd : ∀ t m, b (t + m) = b t + (m : Fin k) := by
    intro t m
    induction m with
    | zero => simp
    | succ m ih =>
      show b (t + m + 1) = _
      rw [hb, ih, Nat.cast_succ, add_assoc]
  have hne_gen : ∀ t m, ¬ k ∣ m → b t ≠ b (t + m) := by
    intro t m hm h
    rw [hbadd] at h
    have : ((m : ℕ) : Fin k) = 0 := by
      have h' := h.symm
      simpa using h'
    exact hm (Fin.natCast_eq_zero.1 this)
  have hne : ∀ t m, 0 < m → m < k → b t ≠ b (t + m) := by
    intro t m h0 hlt
    apply hne_gen
    intro hd
    exact absurd (Nat.eq_zero_of_dvd_of_lt hd hlt) (by omega)
  -- consecutive switches leave over different edges
  have hA1 : ∀ t, s(x (t + 1), P (b t) (x (t + 1))) ≠
      s(x (t + 1 + 1), P (b (t + 1)) (x (t + 1 + 1))) := by
    intro t h
    obtain ⟨j, hj⟩ := hcl (t + 1)
    rcases Sym2.eq_iff.1 h with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [← h1] at h2
      exact hne t 1 (by norm_num) (by omega) (hD _ (hq t) _ _ h2)
    · apply hq t
      apply cycle_root hA (b (t + 1)) (x (t + 1)) j
      rw [Function.iterate_succ_apply', ← hj]
      exact h1.symm
  -- in every window of `k` consecutive switches, the first and last edge coincide
  have hpair : ∀ T a n, a + n < k → 0 < n →
      s(x (T + a + 1), P (b (T + a)) (x (T + a + 1))) =
        s(x (T + a + n + 1), P (b (T + a + n)) (x (T + a + n + 1))) → a = 0 ∧ n = k - 1 := by
    intro T a n hlt hn heq
    have hij : b (T + a) ≠ b (T + a + n) := hne (T + a) n hn (by omega)
    rcases hS _ _ _ _ (hq _) (hq _) hij heq with h | h
    · rw [hbadd] at h
      have h1 : ((n : ℕ) : Fin k) = 1 := add_left_cancel h
      have e : n = (n - 1) + 1 := by omega
      rw [e] at h1
      push_cast at h1
      have h0 : ((n - 1 : ℕ) : Fin k) = 0 := by simpa using h1
      have h00 : n - 1 = 0 :=
        Nat.eq_zero_of_dvd_of_lt (Fin.natCast_eq_zero.1 h0) (by omega)
      have hn1 : n = 1 := by omega
      subst hn1
      exact absurd heq (hA1 (T + a))
    · rw [hbadd (T + a) n, add_assoc] at h
      have h0 : ((n : Fin k) + 1) = 0 := by
        have h' := h.symm
        simpa using h'
      have h0' : ((n + 1 : ℕ) : Fin k) = 0 := by exact_mod_cast h0
      have hle := Nat.le_of_dvd (by omega) (Fin.natCast_eq_zero.1 h0')
      omega
  have hw : ∀ T, s(x (T + 1), P (b T) (x (T + 1))) =
      s(x (T + (k - 1) + 1), P (b (T + (k - 1))) (x (T + (k - 1) + 1))) := by
    intro T
    have hmaps : ∀ a ∈ Finset.range k,
        (fun a => s(x (T + a + 1), P (b (T + a)) (x (T + a + 1)))) a ∈ F :=
      fun a _ => hmem _
    have hcard : F.card < (Finset.range k).card := by simp; omega
    obtain ⟨a, ha, c, hc, hac, heq⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to hcard hmaps
    simp only [Finset.mem_range] at ha hc
    rcases lt_or_gt_of_ne hac with h | h
    · obtain ⟨n, rfl⟩ : ∃ n, c = a + n := ⟨c - a, by omega⟩
      simp only [← add_assoc] at heq
      obtain ⟨rfl, rfl⟩ := hpair T a n hc (by omega) heq
      simpa using heq
    · obtain ⟨n, rfl⟩ : ∃ n, a = c + n := ⟨a - c, by omega⟩
      simp only [← add_assoc] at heq
      obtain ⟨rfl, rfl⟩ := hpair T c n ha (by omega) heq.symm
      simpa using heq.symm
  have w0 := hw 0
  have w1 := hw (k - 1)
  simp only [zero_add] at w0
  have hb01 : b 0 ≠ b (k - 1) := by
    have := hne 0 (k - 1) (by omega) (by omega); rwa [zero_add] at this
  have hb12 : b (k - 1) ≠ b (k - 1 + (k - 1)) := hne (k - 1) (k - 1) (by omega) (by omega)
  have hb02 : b 0 ≠ b (k - 1 + (k - 1)) := by
    have := hne_gen 0 (k - 1 + (k - 1)) (by
      intro hd
      have h2 : k ∣ 2 * k - (k - 1 + (k - 1)) := Nat.dvd_sub (dvd_mul_left k 2) hd
      have e : 2 * k - (k - 1 + (k - 1)) = 2 := by omega
      rw [e] at h2
      have := Nat.le_of_dvd (by norm_num) h2
      omega)
    rwa [zero_add] at this
  exact three_arbs hD (p := x 1) (q := x (k - 1 + 1)) (r := x (k - 1 + (k - 1) + 1))
    (hq 0) (hq (k - 1)) hb01 hb12 hb02 w0 (w0.trans w1)

/-- Circular routing along `k ≥ 3` arc-disjoint spanning arborescences rooted at `d`, in which
any two arborescences sharing an edge are cyclically consecutive, delivers every packet to `d`
from every start vertex and start arborescence whenever at most `k - 1` edges fail. -/
theorem circular_routing_resilient (hk : 3 ≤ k) (P : Fin k → V → V) (d : V)
    (F : Finset (Sym2 V)) (hA : IsArborescenceFamily P d) (hD : ArcDisjoint P d)
    (hS : SharedEdgesConsecutive P d) (hF : F.card ≤ k - 1) (v : V) (i : Fin k) :
    ∃ n, ((step P d F)^[n] (v, i)).1 = d := by
  by_contra H
  push Not at H
  have key : ∀ s : V × Fin k, (∃ m, (step P d F)^[m] (v, i) = s) →
      ∃ s' : V × Fin k, (∃ m, (step P d F)^[m] (v, i) = s') ∧ s'.2 = s.2 + 1 ∧ s'.1 ≠ d ∧
        s(s'.1, P s.2 s'.1) ∈ F ∧ ∃ j, s'.1 = (P s.2)^[j] s.1 := by
    rintro ⟨y, a⟩ ⟨m, hm⟩
    obtain ⟨N, hN⟩ := hA.2 a y
    rcases climb P d F a N y hN with ⟨n, hn⟩ | ⟨j, h1, h2, h3⟩
    · exact absurd (by rw [Function.iterate_add_apply, hm]; exact hn) (H (n + m))
    · refine ⟨((P a)^[j] y, a + 1), ⟨j + 1 + m, ?_⟩, rfl, h1, h2, j, rfl⟩
      rw [Function.iterate_add_apply, hm, h3]
  have key' : ∀ s : {s : V × Fin k // ∃ m, (step P d F)^[m] (v, i) = s},
      ∃ s' : {s : V × Fin k // ∃ m, (step P d F)^[m] (v, i) = s},
        s'.1.2 = s.1.2 + 1 ∧ s'.1.1 ≠ d ∧ s(s'.1.1, P s.1.2 s'.1.1) ∈ F ∧
          ∃ j, s'.1.1 = (P s.1.2)^[j] s.1.1 := by
    intro s
    obtain ⟨s', hs', h⟩ := key s.1 s.2
    exact ⟨⟨s', hs'⟩, h⟩
  choose G hG using key'
  let seq : ℕ → {s : V × Fin k // ∃ m, (step P d F)^[m] (v, i) = s} :=
    fun t => G^[t] ⟨(v, i), 0, rfl⟩
  have hseq : ∀ t, seq (t + 1) = G (seq t) := fun t => Function.iterate_succ_apply' G t _
  exact core hk hA hD hS hF (fun t => (seq t).1.1) (fun t => (seq t).1.2)
    (fun t => by
      show (seq (t + 1)).1.2 = (seq t).1.2 + 1
      rw [hseq]; exact (hG (seq t)).1)
    (fun t => by
      show (seq (t + 1)).1.1 ≠ d
      rw [hseq]; exact (hG (seq t)).2.1)
    (fun t => by
      show s((seq (t + 1)).1.1, P (seq t).1.2 (seq (t + 1)).1.1) ∈ F
      rw [hseq]; exact (hG (seq t)).2.2.1)
    (fun t => by
      show ∃ j, (seq (t + 1)).1.1 = (P (seq t).1.2)^[j] (seq t).1.1
      rw [hseq]; exact (hG (seq t)).2.2.2)

/-! ## Non-vacuity -/

/-- Three arc-disjoint spanning arborescences of the complete graph on `Fin 4`, rooted at `0`. -/
def exP : Fin 3 → Fin 4 → Fin 4 := ![![0, 0, 1, 2], ![0, 2, 0, 1], ![0, 3, 3, 0]]

/-- Two failed edges. -/
def exF : Finset (Sym2 (Fin 4)) := {s(1, 0), s(2, 0)}

/-- The hypotheses of `circular_routing_resilient` hold together for `k = 3` with exactly
`k - 1 = 2` failed edges. -/
lemma nonvacuous :
    IsArborescenceFamily exP 0 ∧ ArcDisjoint exP 0 ∧ SharedEdgesConsecutive exP 0 ∧
      exF.card = 3 - 1 := by
  refine ⟨⟨by decide, fun i v => ⟨3, by revert i v; decide⟩⟩,
    by unfold ArcDisjoint; decide, by unfold SharedEdgesConsecutive; decide, by decide⟩

/-- Three failed edges at vertex `1`. -/
def exF3 : Finset (Sym2 (Fin 4)) := {s(1, 0), s(1, 2), s(1, 3)}

/-- With `k = 3` failed edges the conclusion fails: a packet at vertex `1` never reaches `0`. -/
lemma fails_with_k_failures (a : Fin 3) (n : ℕ) : ((step exP 0 exF3)^[n] (1, a)).1 = 1 := by
  have h : ∀ a : Fin 3, step exP 0 exF3 (1, a) = (1, a + 1) := by decide
  induction n generalizing a with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply, h]; exact ih _

end CyclicRouting
