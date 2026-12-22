import U13W1_Data

namespace U13W1

/-- The `i`-th coefficient vector. -/
def vecA (i : ℕ) : List ℤ := (vecs.getD i (0, [])).2

/-- The prime attached to the `i`-th coefficient vector. -/
def vecP (i : ℕ) : ℕ := (vecs.getD i (0, [])).1

end U13W1
