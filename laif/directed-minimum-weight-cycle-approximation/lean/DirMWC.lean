import Mathlib

/-!
# Closed walks and directed cycles

A walk in a directed graph is a list of vertices in which consecutive vertices are joined by an arc.
Weights are natural numbers. A closed walk with at least one arc contains a directed cycle whose
weight is at most the weight of the walk. This is the step that turns a proposal
`dist(u, x) + dist(x, u)` with `x ≠ u` into a lower bound on the minimum weight cycle.
-/

namespace DirMWC

variable {V : Type*}

/-- Weight of a walk given as its list of vertices. -/
def wt (w : V → V → ℕ) : List V → ℕ
  | a :: b :: t => w a b + wt w (b :: t)
  | _ => 0

/-- A closed walk with at least one arc. -/
def IsClosedWalk (Adj : V → V → Prop) (l : List V) : Prop :=
  List.IsChain Adj l ∧ 2 ≤ l.length ∧ l.head? = l.getLast?

/-- A directed cycle: a closed walk whose vertices, apart from the repeated endpoint, are distinct. -/
def IsCycle (Adj : V → V → Prop) (l : List V) : Prop :=
  IsClosedWalk Adj l ∧ l.dropLast.Nodup

theorem wt_le_cons (w : V → V → ℕ) (x : V) : ∀ l : List V, wt w l ≤ wt w (x :: l)
  | [] => Nat.zero_le _
  | b :: t => by
      show wt w (b :: t) ≤ w x b + wt w (b :: t)
      omega

theorem wt_le_append_left (w : V → V → ℕ) (r : List V) : ∀ l : List V, wt w r ≤ wt w (l ++ r)
  | [] => le_rfl
  | x :: l => (wt_le_append_left w r l).trans (wt_le_cons w x (l ++ r))

theorem wt_le_append_right (w : V → V → ℕ) : ∀ l r : List V, wt w l ≤ wt w (l ++ r)
  | [], _ => Nat.zero_le _
  | [_], _ => Nat.zero_le _
  | a :: b :: t, r => by
      have h := wt_le_append_right w (b :: t) r
      show w a b + wt w (b :: t) ≤ w a b + wt w (b :: t ++ r)
      omega

theorem wt_le_of_infix (w : V → V → ℕ) {s l : List V} (h : s <:+: l) : wt w s ≤ wt w l := by
  obtain ⟨p, q, rfl⟩ := h
  calc wt w s ≤ wt w (s ++ q) := wt_le_append_right w s q
    _ ≤ wt w (p ++ (s ++ q)) := wt_le_append_left w _ p
    _ = wt w (p ++ s ++ q) := by rw [List.append_assoc]

/-- Every closed walk with at least one arc contains a directed cycle of at most its weight. -/
theorem exists_cycle_wt_le (Adj : V → V → Prop) (w : V → V → ℕ) :
    ∀ n : ℕ, ∀ l : List V, l.length = n → IsClosedWalk Adj l →
      ∃ c : List V, IsCycle Adj c ∧ wt w c ≤ wt w l ∧ c <:+: l := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro l hn hl
  by_cases hnd : l.dropLast.Nodup
  · exact ⟨l, ⟨hl, hnd⟩, le_rfl, List.infix_refl l⟩
  · rw [List.nodup_iff_injective_get] at hnd
    simp only [Function.Injective, not_forall] at hnd
    obtain ⟨a, b, hab, hne⟩ := hnd
    have hlen : l.dropLast.length = l.length - 1 := List.length_dropLast
    -- order the two positions
    obtain ⟨i, j, hij, hj, heq⟩ : ∃ i j : ℕ, i < j ∧ j < l.length - 1 ∧ l[i]? = l[j]? := by
      have ha := a.2
      have hb := b.2
      have hga : l.dropLast[a.1]? = l[a.1]? := by
        rw [List.getElem?_dropLast]; simp only [show (a.1) < l.length - 1 by omega, ↓reduceIte]
      have hgb : l.dropLast[b.1]? = l[b.1]? := by
        rw [List.getElem?_dropLast]; simp only [show (b.1) < l.length - 1 by omega, ↓reduceIte]
      have hab' : l.dropLast[a.1]? = l.dropLast[b.1]? := by
        simp only [List.get_eq_getElem] at hab
        rw [List.getElem?_eq_getElem ha, List.getElem?_eq_getElem hb, hab]
      have hne' : a.1 ≠ b.1 := fun h => hne (Fin.ext h)
      rcases Nat.lt_or_gt_of_ne hne' with h | h
      · exact ⟨a.1, b.1, h, by omega, by rw [← hga, ← hgb, hab']⟩
      · exact ⟨b.1, a.1, h, by omega, by rw [← hga, ← hgb, hab']⟩
    set s := (l.take (j + 1)).drop i with hs
    have hinf : s <:+: l :=
      (List.drop_suffix i _).isInfix.trans (List.take_prefix (j + 1) l).isInfix
    have hslen : s.length = j + 1 - i := by
      simp only [hs, List.length_drop, List.length_take]; omega
    have hsw : IsClosedWalk Adj s := by
      refine ⟨hl.1.infix hinf, by omega, ?_⟩
      rw [List.head?_eq_getElem?, List.getLast?_eq_getElem?, hslen]
      simp only [hs, List.getElem?_drop, List.getElem?_take]
      have h2 : i + (j + 1 - i - 1) = j := by omega
      simp only [h2, show j < j + 1 by omega, show i < j + 1 by omega, ↓reduceIte, Nat.add_zero]
      exact heq
    obtain ⟨c, hc, hcw, hci⟩ := ih s.length (by omega) s rfl hsw
    exact ⟨c, hc, hcw.trans (wt_le_of_infix w hinf), hci.trans hinf⟩

theorem wt_join (w : V → V → ℕ) (x : V) (b : List V) :
    ∀ a : List V, wt w (a ++ [x]) + wt w (x :: b) = wt w (a ++ x :: b)
  | [] => by show 0 + wt w (x :: b) = wt w (x :: b); omega
  | [y] => by show (w y x + 0) + wt w (x :: b) = w y x + wt w (x :: b); omega
  | y :: z :: t => by
      have h := wt_join w x b (z :: t)
      show (w y z + wt w (z :: t ++ [x])) + wt w (x :: b) = w y z + wt w (z :: t ++ x :: b)
      omega

/-- A proposal `dist(u, x) + dist(x, u)` with `x ≠ u` is at least the weight of some directed
cycle. The walk from `u` to `x` is `u :: p ++ [x]` and the walk back is `x :: q ++ [u]`; each has
at least one arc, which is where `x ≠ u` enters. Together they form a closed walk. -/
theorem proposal_ge_cycle (Adj : V → V → Prop) (w : V → V → ℕ) {u x : V}
    (p q : List V) (hp : List.IsChain Adj (u :: p ++ [x])) (hq : List.IsChain Adj (x :: q ++ [u])) :
    ∃ c : List V, IsCycle Adj c ∧ wt w c ≤ wt w (u :: p ++ [x]) + wt w (x :: q ++ [u]) := by
  set l := u :: p ++ x :: q ++ [u] with hl
  have hch : List.IsChain Adj l := by
    have h := List.IsChain.append_overlap (l₁ := u :: p) (l₂ := [x]) (l₃ := q ++ [u])
      (by simpa using hp) (by simpa using hq) (by simp)
    simpa [hl] using h
  have hcw : IsClosedWalk Adj l := by
    refine ⟨hch, by simp only [hl, List.length_append, List.length_cons, List.length_nil]; omega, ?_⟩
    rw [hl, List.getLast?_concat]; simp
  obtain ⟨c, hc, hle, -⟩ := exists_cycle_wt_le Adj w l.length l rfl hcw
  refine ⟨c, hc, hle.trans (le_of_eq ?_)⟩
  have h := wt_join w x (q ++ [u]) (u :: p)
  rw [hl]
  simp only [List.cons_append, List.append_assoc] at h ⊢
  omega

/-- Content check: a closed walk that is not a cycle, and a cycle inside it. -/
theorem dirmwc_nonvacuous :
    IsClosedWalk (fun _ _ : ℕ => True) [0, 1, 0, 2, 0] ∧
    ¬ IsCycle (fun _ _ : ℕ => True) [0, 1, 0, 2, 0] ∧
    IsCycle (fun _ _ : ℕ => True) [0, 1, 0] ∧
    wt (fun _ _ : ℕ => 1) [0, 1, 0] = 2 := by
  refine ⟨⟨by simp, by simp, rfl⟩, ?_, ⟨⟨by simp, by simp, rfl⟩, by decide⟩, rfl⟩
  rintro ⟨-, h⟩
  revert h
  decide

end DirMWC
