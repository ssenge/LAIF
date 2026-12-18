import Mathlib

/-!
# Lean: cost model with named primitive costs

Operation counts, in ring operations of `R = (K[X]/(f))`, for the interval product of
`U05V_Blocks`. The primitives are:

* `ringMul`, `ringSub`: one ring multiplication or subtraction costs one operation;
* `prodTree m`: the number of ring operations to form `∏_{l < m} (Z - c_l)` (named bound
  `ProdTreeCost`);
* `derivCost m = m`: the derivative of a polynomial of degree `m` costs one multiplication by a
  natural number per coefficient;
* `mpe m k`: the number of ring operations to evaluate a polynomial of degree `m` at `k` points
  (named bound `MultipointCost`, the cost of fast multipoint evaluation).
-/

namespace U05V

/-- Named primitive bound for forming `∏_{l<m} (Z - c_l)` with a product tree and fast polynomial
multiplication: at most `P1 * m * (log₂ m)^2 + P2 * m` ring operations. Source: the classical
subproduct tree, used in the interval-product step of [2, Lemma 4.3]. -/
def ProdTreeCost (P1 P2 : ℕ) (prodTree : ℕ → ℕ) : Prop :=
  ∀ m, prodTree m ≤ P1 * m * (Nat.log 2 m) ^ 2 + P2 * m

/-- Named primitive bound for fast multipoint evaluation of a polynomial of degree `m` at `k`
points: at most `M1 * (m + k) * (log₂ (m + k))^2 + M2 * (m + k)` ring operations. Source: [2, Lemma 4.3],
that is, classical fast multipoint evaluation in `O((m + k) log^2 (m + k))` ring operations. -/
def MultipointCost (M1 M2 : ℕ) (mpe : ℕ → ℕ → ℕ) : Prop :=
  ∀ m k, mpe m k ≤ M1 * (m + k) * (Nat.log 2 (m + k)) ^ 2 + M2 * (m + k)

/-- Cost of the derivative of a polynomial of degree `m`. -/
def derivCost (m : ℕ) : ℕ := m

/-- Number of ring operations for the left partial block `j = a0, ..., a - 1`
(one subtraction and one multiplication each). -/
def leftCost (a lo : ℕ) : ℕ := 2 * (a - lo % a)

/-- Number of ring operations for the right partial block `j = 0, ..., b0`. -/
def rightCost (a hi : ℕ) : ℕ := 2 * (hi % a + 1)

/-- Number of full blocks `a1 < l < b1`. -/
def midLen (a lo hi : ℕ) : ℕ := hi / a - lo / a - 1

/-- Total number of ring operations: the partial blocks, the polynomial `p` (`prodTree`), its
derivative, the evaluations of `p` and `p'` at the `a` points (`2 * mpe`), the product of the `a`
point values, and the two products that combine left, middle and right. If the interval lies in one
block, only that block is multiplied (one subtraction and one multiplication per factor). -/
def ringOps (prodTree : ℕ → ℕ) (mpe : ℕ → ℕ → ℕ) (a lo hi : ℕ) : ℕ :=
  if lo / a = hi / a then 2 * (hi % a + 1 - lo % a)
  else leftCost a lo + rightCost a hi + prodTree (midLen a lo hi) + derivCost (midLen a lo hi)
    + 2 * mpe (midLen a lo hi) a + a + 2

/-- Total ring operations are at most `C * (a + b) * log₂(a + b)^2 + C' * (a + b)` with
`C = P1 + 2 * M1` and `C' = P2 + 2 * M2 + 8`, for every interval `lo ≤ hi < a * b`. -/
theorem ringOps_le {P1 P2 M1 M2 : ℕ} {prodTree : ℕ → ℕ} {mpe : ℕ → ℕ → ℕ}
    (hP : ProdTreeCost P1 P2 prodTree) (hM : MultipointCost M1 M2 mpe)
    {a b lo hi : ℕ} (ha : 0 < a) (hlohi : lo ≤ hi) (hhi : hi < a * b) :
    ringOps prodTree mpe a lo hi ≤
      (P1 + 2 * M1) * (a + b) * (Nat.log 2 (a + b)) ^ 2 + (P2 + 2 * M2 + 8) * (a + b) := by
  have hb1 : hi / a < b := by
    rw [Nat.div_lt_iff_lt_mul ha]; linarith [Nat.mul_comm a b]
  have hlo : lo / a ≤ hi / a := Nat.div_le_div_right hlohi
  have hlt0 : lo % a < a := Nat.mod_lt _ ha
  have hlt1 : hi % a < a := Nat.mod_lt _ ha
  unfold ringOps
  split_ifs with h
  · have : 2 * (hi % a + 1 - lo % a) ≤ 8 * (a + b) := by omega
    have h0 : 0 ≤ (P1 + 2 * M1) * (a + b) * (Nat.log 2 (a + b)) ^ 2 := Nat.zero_le _
    nlinarith [Nat.zero_le (P2 + 2 * M2), Nat.zero_le ((P2 + 2 * M2) * (a + b))]
  · set m := midLen a lo hi with hm
    unfold midLen at hm
    clear_value m
    have hmb : m + a ≤ a + b := by
      generalize hi / a = B at *
      generalize lo / a = A at *
      omega
    have hmN : m ≤ a + b := by omega
    have hlogm : Nat.log 2 m ≤ Nat.log 2 (a + b) := Nat.log_mono_right hmN
    have hlogma : Nat.log 2 (m + a) ≤ Nat.log 2 (a + b) := Nat.log_mono_right hmb
    set N := a + b with hN
    set L := Nat.log 2 N with hL
    have h1 : prodTree m ≤ P1 * N * L ^ 2 + P2 * N :=
      (hP m).trans (by gcongr)
    have h2 : mpe m a ≤ M1 * N * L ^ 2 + M2 * N :=
      (hM m a).trans (by gcongr)
    have h3 : leftCost a lo + rightCost a hi ≤ 4 * N := by unfold leftCost rightCost; omega
    have h4 : derivCost m ≤ N := hmN
    have h5 : a + 2 ≤ 3 * N := by omega
    calc leftCost a lo + rightCost a hi + prodTree m + derivCost m + 2 * mpe m a + a + 2
        ≤ 4 * N + (P1 * N * L ^ 2 + P2 * N) + N + 2 * (M1 * N * L ^ 2 + M2 * N) + 3 * N := by omega
      _ = (P1 + 2 * M1) * N * L ^ 2 + (P2 + 2 * M2 + 8) * N := by ring

end U05V
