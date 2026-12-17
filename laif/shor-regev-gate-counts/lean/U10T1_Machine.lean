import Mathlib

/-!
# Multitape machines, phases, and locality of a phase

A `d`-tape machine over a finite state type `Q` and tape alphabet `Γ`.  A phase is the run from a
configuration up to the first later configuration whose state lies in the set of boundary states.
If the heads stay inside a window of cells during a phase, then the configuration at the end of the
phase, restricted to the window, depends only on the configuration at its start restricted to the window,
and cells outside the window are unchanged.
-/

namespace U10T1

/-- Deterministic `d`-tape machine; each head moves by at most one cell per step. -/
structure TM (d : ℕ) (Q Γ : Type) where
  q0 : Q
  δ : Q → (Fin d → Γ) → Q × (Fin d → Γ) × (Fin d → ℤ)
  δ_move : ∀ q a i, |((δ q a).2.2) i| ≤ 1

/-- Configuration: state, the content of every tape, the head position on every tape. -/
structure Cfg (d : ℕ) (Q Γ : Type) where
  q : Q
  tape : Fin d → ℤ → Γ
  head : Fin d → ℤ

variable {d : ℕ} {Q Γ : Type}

/-- One step: read the symbols under the heads, write, move, change state. -/
def TM.step (M : TM d Q Γ) (c : Cfg d Q Γ) : Cfg d Q Γ :=
  let o := M.δ c.q (fun i => c.tape i (c.head i))
  ⟨o.1, fun i u => if u = c.head i then o.2.1 i else c.tape i u, fun i => c.head i + o.2.2 i⟩

/-- One step of the phase iteration: configuration and a flag recording that the boundary was reached
(after the flag is set the configuration is frozen). -/
def pstep (M : TM d Q Γ) (Qb : Q → Bool) (p : Cfg d Q Γ × Bool) : Cfg d Q Γ × Bool :=
  if p.2 then p else (M.step p.1, Qb (M.step p.1).q)

/-- Configuration after `s` steps of the phase started in `c` (frozen at the first boundary visit). -/
def pcfg (M : TM d Q Γ) (Qb : Q → Bool) (c : Cfg d Q Γ) (s : ℕ) : Cfg d Q Γ :=
  ((pstep M Qb)^[s] (c, false)).1

/-- Whether the boundary has been reached within `s` steps of the phase started in `c`. -/
def pdone (M : TM d Q Γ) (Qb : Q → Bool) (c : Cfg d Q Γ) (s : ℕ) : Bool :=
  ((pstep M Qb)^[s] (c, false)).2

/-- Agreement of two configurations on state, heads and the cells of the window `W`. -/
structure Agree (W : Fin d → Set ℤ) (c c' : Cfg d Q Γ) : Prop where
  q : c.q = c'.q
  head : ∀ i, c.head i = c'.head i
  tape : ∀ i, ∀ u ∈ W i, c.tape i u = c'.tape i u

lemma step_local (M : TM d Q Γ) {W : Fin d → Set ℤ} {c c' : Cfg d Q Γ}
    (hW : ∀ i, c.head i ∈ W i) (h : Agree W c c') :
    Agree W (M.step c) (M.step c') ∧ (∀ i u, u ∉ W i → (M.step c).tape i u = c.tape i u) := by
  have hr : (fun i => c.tape i (c.head i)) = (fun i => c'.tape i (c'.head i)) := by
    funext i; rw [← h.head i]; exact h.tape i _ (hW i)
  have hδ : M.δ c.q (fun i => c.tape i (c.head i)) = M.δ c'.q (fun i => c'.tape i (c'.head i)) := by
    rw [h.q, hr]
  refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
  · simp only [TM.step]; rw [hδ]
  · intro i; simp only [TM.step]; rw [hδ, h.head i]
  · intro i u hu
    simp only [TM.step]
    rw [hδ]
    by_cases hc : u = c.head i
    · simp [hc, h.head i]
    · have : u ≠ c'.head i := by rwa [← h.head i]
      simp [hc, this, h.tape i u hu]
  · intro i u hu
    simp only [TM.step]
    have : u ≠ c.head i := fun e => hu (e ▸ hW i)
    simp [this]

lemma pstep_local (M : TM d Q Γ) (Qb : Q → Bool) {W : Fin d → Set ℤ} {p p' : Cfg d Q Γ × Bool}
    (hW : ∀ i, p.1.head i ∈ W i) (h : Agree W p.1 p'.1) (hb : p.2 = p'.2) :
    Agree W (pstep M Qb p).1 (pstep M Qb p').1 ∧ (pstep M Qb p).2 = (pstep M Qb p').2 ∧
      (∀ i u, u ∉ W i → (pstep M Qb p).1.tape i u = p.1.tape i u) := by
  by_cases hd : p.2 = true
  · have hd' : p'.2 = true := by rw [← hb]; exact hd
    rw [show pstep M Qb p = p by simp [pstep, hd], show pstep M Qb p' = p' by simp [pstep, hd']]
    exact ⟨h, hb, fun i u _ => rfl⟩
  · have hd' : ¬ p'.2 = true := by rw [← hb]; exact hd
    obtain ⟨a1, a2⟩ := step_local M hW h
    have e1 : pstep M Qb p = (M.step p.1, Qb (M.step p.1).q) := by simp [pstep, hd]
    have e2 : pstep M Qb p' = (M.step p'.1, Qb (M.step p'.1).q) := by simp [pstep, hd']
    rw [e1, e2]
    exact ⟨a1, by simp [a1.q], a2⟩

/-- Locality of a phase (Lemma 4 of the proof): if during the first `s` steps of the phase
started in `c` all heads stay in `W`, then the phases started in two configurations that agree on
`W` agree on `W` after `s` steps, reach the boundary at the same time, and leave the cells outside
`W` unchanged. -/
theorem phase_local (M : TM d Q Γ) (Qb : Q → Bool) (W : Fin d → Set ℤ) (c c' : Cfg d Q Γ)
    (hag : Agree W c c') :
    ∀ s : ℕ, (∀ s' ≤ s, ∀ i, (pcfg M Qb c s').head i ∈ W i) →
      Agree W (pcfg M Qb c s) (pcfg M Qb c' s) ∧ pdone M Qb c s = pdone M Qb c' s ∧
        (∀ i u, u ∉ W i → (pcfg M Qb c s).tape i u = c.tape i u) := by
  intro s
  induction s with
  | zero =>
    intro _
    exact ⟨by simpa [pcfg] using hag, by simp [pdone], by simp [pcfg]⟩
  | succ s ih =>
    intro hh
    obtain ⟨a1, a2, a3⟩ := ih (fun s' hs' => hh s' (by omega))
    have hW : ∀ i, ((pstep M Qb)^[s] (c, false)).1.head i ∈ W i := fun i => hh s (by omega) i
    obtain ⟨b1, b2, b3⟩ := pstep_local M Qb hW a1 (by simpa [pdone] using a2)
    refine ⟨?_, ?_, ?_⟩
    · simpa only [pcfg, Function.iterate_succ_apply'] using b1
    · simpa only [pdone, Function.iterate_succ_apply'] using b2
    · intro i u hu
      have := b3 i u hu
      simp only [pcfg, Function.iterate_succ_apply']
      rw [this]
      exact a3 i u hu

end U10T1
