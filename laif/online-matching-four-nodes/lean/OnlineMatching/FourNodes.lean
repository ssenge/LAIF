import OnlineMatching.Model

/-!
# Fractional online matching with edge arrivals on four nodes: the upper bound `2/3`

Each theorem says: for every fractional online algorithm that is `c`-competitive on the listed adversary
menu, `c` is at most the stated value. The menu is a tree of edge sequences with branching; the proof is a
nonnegative combination of the competitiveness and capacity inequalities.

* `n4_bound`: 4 nodes, `c ≤ 2/3` (two stops with matching sizes 1 and 2; two capacity inequalities).
-/

namespace OnlineMatching

def S4a : List Edge := [(0, 1)]
def S4b : List Edge := [(0, 1), (1, 2), (0, 3)]
def T4 : List (List Edge) := [S4a, S4b]

theorem n4_bound (A : Alg) (c : ℝ) (h : Competitive A c T4) : c ≤ 2 / 3 := by
  have h1 := h.ratio S4a (by simp [T4])
  have h2 := h.ratio S4b (by simp [T4])
  have l0 := h.capacity S4b (by simp [T4]) 0
  have l1 := h.capacity S4b (by simp [T4]) 1
  have m1 : matchingNumber S4a = 1 := by decide
  have m2 : matchingNumber S4b = 2 := by decide
  have p1 : prefixes S4a = [[(0, 1)]] := by decide
  have p2 : prefixes S4b = [[(0, 1)], [(0, 1), (1, 2)], [(0, 1), (1, 2), (0, 3)]] := by decide
  simp only [algValue, load, p1, p2, m1, m2] at h1 h2 l0 l1
  simp [touches, S4a, S4b] at h1 h2 l0 l1
  linarith

end OnlineMatching
