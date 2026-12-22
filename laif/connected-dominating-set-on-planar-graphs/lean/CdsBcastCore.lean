import Mathlib
import CdsTabRec

/-!
# One iteration of the tables from a local view

* `tab_succ`: `tab (k + 1) p q h` is `body (tab k) p q h` if `ρ q ≤ ρ p`, and `⊤` otherwise.
* `body_congr`: `body f (v, s) q h` only depends on the adjacency of `v`, on membership in `T`
  of `v` and its neighbours, on `ctr` at `v` and its neighbours, and on the values of `f` at the
  neighbours of `v` with at most `h` crossing edges.
* `body_top`: if `(v, s) ≠ q` and these values of `f` are `⊤`, then `body f (v, s) q h = ⊤`.
* `tab_val`: every entry is `⊤`, `⊥` or the key of a pair of vertices.
-/

namespace CdsBcastCore

open SimpleGraph Finset CdsConnect CdsLocal CdsCongest CdsTables CdsTabRec
open Classical

variable {V : Type} [Fintype V] [DecidableEq V] [Nonempty V]
variable (G : SimpleGraph V) (T : Finset V) (ctr : V → V) (id : V → ℕ) (ρ : V → ℕ)

/-- The recursion without the rank test. -/
noncomputable def body (f : V × S3 → V × S3 → ℕ → Val) (p q : V × S3) (h : ℕ) : Val :=
  min (if p = q ∧ h = 0 then ((⊥ : WithBot Key) : Val) else ⊤)
    ((steps G T ctr p).inf (fun r => contrib T ctr id (fun r' h' => f r' q h') p r h))

theorem tab_succ (k : ℕ) (p q : V × S3) (h : ℕ) :
    tab G T ctr id ρ (k + 1) p q h =
      if ρ q.1 ≤ ρ p.1 then body G T ctr id (tab G T ctr id ρ k) p q h else ⊤ := rfl

theorem tab_zero (p q : V × S3) (h : ℕ) :
    tab G T ctr id ρ 0 p q h =
      if p = q ∧ h = 0 ∧ ρ q.1 ≤ ρ p.1 then ((⊥ : WithBot Key) : Val) else ⊤ := rfl

/-- Two views agree around `v`. -/
structure AgreeAt (G' : SimpleGraph V) (T' : Finset V) (ctr' : V → V) (v : V) : Prop where
  adj : ∀ w, G'.Adj v w ↔ G.Adj v w
  memv : v ∈ T' ↔ v ∈ T
  memw : ∀ w, G.Adj v w → (w ∈ T' ↔ w ∈ T)
  ctrv : ctr' v = ctr v
  ctrw : ∀ w, G.Adj v w → ctr' w = ctr w

variable {G T ctr}

theorem step_congr {G' : SimpleGraph V} {T' : Finset V} {ctr' : V → V} {v : V}
    (ha : AgreeAt G T ctr G' T' ctr' v) (s : S3) (r : V × S3) :
    Step G' T' ctr' (v, s) r ↔ Step G T ctr (v, s) r := by
  unfold Step
  constructor
  · rintro ⟨hadj, hrest⟩
    have hadj' : G.Adj v r.1 := (ha.adj r.1).mp hadj
    refine ⟨hadj', ?_⟩
    simpa only [ha.ctrv, ha.ctrw _ hadj', ha.memw _ hadj'] using hrest
  · rintro ⟨hadj, hrest⟩
    refine ⟨(ha.adj r.1).mpr hadj, ?_⟩
    simpa only [ha.ctrv, ha.ctrw _ hadj, ha.memw _ hadj] using hrest

theorem steps_congr {G' : SimpleGraph V} {T' : Finset V} {ctr' : V → V} {v : V}
    (ha : AgreeAt G T ctr G' T' ctr' v) (s : S3) :
    steps G' T' ctr' (v, s) = steps G T ctr (v, s) := by
  ext r
  simp only [steps, Finset.mem_filter, Finset.mem_univ, true_and]
  exact step_congr ha s r

theorem stepVal_congr {G' : SimpleGraph V} {T' : Finset V} {ctr' : V → V} {v : V}
    (ha : AgreeAt G T ctr G' T' ctr' v) (s : S3) {r : V × S3} (hr : G.Adj v r.1) :
    stepVal T' ctr' id (v, s) r = stepVal T ctr id (v, s) r := by
  simp only [stepVal, key5, tri, cost, ha.ctrv, ha.ctrw _ hr, ha.memv, ha.memw _ hr]
  split_ifs <;> rfl

theorem body_congr {G' : SimpleGraph V} {T' : Finset V} {ctr' : V → V} {v : V}
    (ha : AgreeAt G T ctr G' T' ctr' v) (f f' : V × S3 → V × S3 → ℕ → Val) (s : S3)
    (q : V × S3) (h : ℕ) (hf : ∀ r, G.Adj v r.1 → ∀ h' ≤ h, f' r q h' = f r q h') :
    body G' T' ctr' id f' (v, s) q h = body G T ctr id f (v, s) q h := by
  unfold body
  rw [steps_congr ha s]
  congr 1
  apply Finset.inf_congr rfl
  intro r hr
  have hadj : G.Adj v r.1 := (Finset.mem_filter.mp hr).2.1
  simp only [contrib, stepVal_congr id ha s hadj, hf r hadj h le_rfl, hf r hadj (h - 1) (by omega),
    ha.ctrv, ha.ctrw _ hadj]

theorem body_top (f : V × S3 → V × S3 → ℕ → Val) {v : V} {s : S3} {q : V × S3} (hq : (v, s) ≠ q)
    (h : ℕ) (hf : ∀ r, G.Adj v r.1 → ∀ h' ≤ h, f r q h' = ⊤) :
    body G T ctr id f (v, s) q h = ⊤ := by
  unfold body
  rw [if_neg (fun h' => hq h'.1), min_eq_right le_top, Finset.inf_eq_top_iff]
  intro r hr
  have hadj : G.Adj v r.1 := (Finset.mem_filter.mp hr).2.1
  unfold contrib
  dsimp only
  split_ifs
  · rfl
  · rw [hf r hadj (h - 1) (by omega), max_top_right]
  · exact hf r hadj h le_rfl

/-- If the rank of the target is unknown only when the body is `⊤`, a local rank gives the same
entry. -/
theorem ite_rank (b : Val) (a a' c : ℕ) (h : b ≠ ⊤ → a' = a) :
    (if a' ≤ c then b else ⊤) = (if a ≤ c then b else ⊤) := by
  by_cases hb : b = ⊤
  · subst hb; simp
  · rw [h hb]

/-! ## Values of entries -/

/-- The key of a crossing edge from its data: cost, the centres and the ends. -/
def keyD (c : ℕ) (a b u w : V) : Key :=
  toLex (toLex (c, toLex (max (id a) (id b), min (id a) (id b))),
    toLex (min (id u) (id w), max (id u) (id w)))

theorem key5_eq_keyD (e : V × V) :
    key5 T ctr id e = keyD id (cost T e) (ctr e.1) (ctr e.2) e.1 e.2 := rfl

theorem cost_le (e : V × V) : cost T e ≤ 2 := by
  unfold cost; split_ifs <;> omega

/-- Values that are `⊥` or keys of pairs. -/
def IsKeyVal (x : Val) : Prop :=
  x = ⊤ ∨ x = ((⊥ : WithBot Key) : Val) ∨ ∃ e : V × V, x = ((key5 T ctr id e : WithBot Key) : Val)

variable (G T ctr) in
theorem tab_val : ∀ k p q h, IsKeyVal (T := T) (ctr := ctr) id (tab G T ctr id ρ k p q h)
  | 0, p, q, h => by
    rw [tab_zero]; split_ifs
    · exact Or.inr (Or.inl rfl)
    · exact Or.inl rfl
  | k + 1, p, q, h => by
    rw [tab_succ]
    split_ifs
    · unfold body
      have hmin : ∀ x y : Val, IsKeyVal (T := T) (ctr := ctr) id x →
          IsKeyVal (T := T) (ctr := ctr) id y → IsKeyVal (T := T) (ctr := ctr) id (min x y) := by
        intro x y hx hy
        rcases min_choice x y with h' | h' <;> rw [h'] <;> assumption
      apply hmin
      · split_ifs
        · exact Or.inr (Or.inl rfl)
        · exact Or.inl rfl
      · rcases (steps G T ctr p).eq_empty_or_nonempty with he | hne
        · rw [he, Finset.inf_empty]; exact Or.inl rfl
        · obtain ⟨r, -, hr⟩ := Finset.exists_mem_eq_inf _ hne
            (fun r => contrib T ctr id (fun r' h' => tab G T ctr id ρ k r' q h') p r h)
          rw [hr]
          unfold contrib
          split_ifs with hc
          · exact Or.inl rfl
          · rcases max_choice (stepVal T ctr id p r) (tab G T ctr id ρ k r q (h - 1)) with h' | h' <;>
              rw [h']
            · unfold stepVal
              rw [if_pos hc]
              exact Or.inr (Or.inr ⟨_, rfl⟩)
            · exact tab_val k r q (h - 1)
          · exact tab_val k r q h
    · exact Or.inl rfl

end CdsBcastCore
