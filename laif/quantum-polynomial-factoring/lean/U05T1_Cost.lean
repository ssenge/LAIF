import Mathlib
import PolyFactorMain
import PolyFactorFix
import U05T1_Depth
/-!
# Cost of the recursion with gcd computations

Each node of the recursion tree performs order finding, the factorization of the order, and gcd computations, one
for each prime divisor of the order plus two. The number of prime divisors of the order is below the number of
bits `ell n t`. Together with the cost of the squarefree and equal-degree stages, the total cost is bounded by
`n ^ (1 + gamma / (1 + gamma))` times a polylogarithmic factor.
-/
namespace U05T1
open PolyFactor

/-- Cost of a gcd of polynomials of degree at most `m ≤ n` inside the factorization of a polynomial of degree `n`:
at most `C · lam n · m` (fast gcd with fast polynomial arithmetic over `F_q`, with `lam n = n ^ {o(1)}`;
[3] with half-gcd). -/
def GcdBound (C : ℝ) (lam : ℕ → ℝ) (gcdc : ℕ → ℕ → ℝ) : Prop :=
  ∀ n m : ℕ, m ≤ n → gcdc n m ≤ C * lam n * m

/-- The squarefree factorization stage for a polynomial of degree `n` costs at most `C · lam n · n`
([1], proof of Theorem 1). -/
def SquarefreeBound (C : ℝ) (lam : ℕ → ℝ) (sqf : ℕ → ℝ) : Prop :=
  ∀ n : ℕ, sqf n ≤ C * lam n * n

/-- The equal-degree factorization stage for a polynomial of degree `n` costs at most `C · lam n · n`
([1], proof of Theorem 1). -/
def EqualDegreeBound (C : ℝ) (lam : ℕ → ℝ) (edf : ℕ → ℝ) : Prop :=
  ∀ n : ℕ, edf n ≤ C * lam n * n

theorem card_primeFactors_lt {d N : ℕ} (hd : d < 2 ^ N) (h0 : d ≠ 0) : d.primeFactors.card < N := by
  have h1 : 2 ^ d.primeFactors.card ≤ ∏ p ∈ d.primeFactors, p :=
    Finset.pow_card_le_prod _ _ _ (fun p hp => (Nat.prime_of_mem_primeFactors hp).two_le)
  have h2 : ∏ p ∈ d.primeFactors, p ≤ d := Nat.le_of_dvd (Nat.pos_of_ne_zero h0) (Nat.prod_primeFactors_dvd d)
  exact (Nat.pow_lt_pow_iff_right (by norm_num)).1 (lt_of_le_of_lt (h1.trans h2) hd)

/-- Gcd cost at a node: one gcd for each prime divisor of the order, plus two. -/
def nodeGcd (gcdc : ℕ → ℕ → ℝ) (n : ℕ) (K : RT) : ℝ :=
  ((K.d.primeFactors.card + 2 : ℕ) : ℝ) * gcdc n K.degs.sum

/-- Total cost over the first `D` generations of the recursion tree `T`: extraction, then at every node order
finding, factorization of the order and the gcd computations. -/
def treeCost (ext : ℕ → ℕ → ℝ) (ordf : ℕ → ℕ → ℕ → ℝ) (fac : ℕ → ℝ) (gcdc : ℕ → ℕ → ℝ) (n t : ℕ) (T : RT)
    (D : ℕ) : ℝ :=
  ext n t + ((List.range D).map fun k =>
    ((levelAt k [T]).map fun K => nodeCostN ordf fac n t K.degs + nodeGcd gcdc n K).sum).sum

/-- Order finding with the gcd computations folded in. -/
def ordfG (ordf : ℕ → ℕ → ℕ → ℝ) (gcdc : ℕ → ℕ → ℝ) (n ℓ m : ℕ) : ℝ := ordf n ℓ m + 2 * ℓ * gcdc n m

theorem ordfG_bound {Co Cg : ℝ} {lam : ℕ → ℝ} {ordf : ℕ → ℕ → ℕ → ℝ} {gcdc : ℕ → ℕ → ℝ}
    (hCo : 0 ≤ Co) (hCg : 0 ≤ Cg) (hlam : ∀ n, 0 ≤ lam n)
    (ho : OrderFindingBoundN Co lam ordf) (hg : GcdBound Cg lam gcdc) :
    OrderFindingBoundN (Co + 2 * Cg) lam (ordfG ordf gcdc) := by
  intro n ℓ m hm
  unfold ordfG
  have h1 := ho n ℓ m hm
  have h2 := hg n m hm
  have hl : (0 : ℝ) ≤ ℓ := Nat.cast_nonneg _
  have : 2 * (ℓ : ℝ) * gcdc n m ≤ 2 * ℓ * (Cg * lam n * m) := by
    exact mul_le_mul_of_nonneg_left h2 (by positivity)
  nlinarith

theorem node_le {n t : ℕ} (ht : 0 < t) {ordf : ℕ → ℕ → ℕ → ℝ} {fac : ℕ → ℝ} {gcdc : ℕ → ℕ → ℝ}
    (hg0 : ∀ n m, 0 ≤ gcdc n m) {K : RT} (hK : Wf n t K) (hsum : K.degs.sum ≤ n) :
    nodeCostN ordf fac n t K.degs + nodeGcd gcdc n K ≤ nodeCostN (ordfG ordf gcdc) fac n t K.degs := by
  unfold nodeCostN nodeGcd ordfG
  have hlcm : lcmList K.degs < 2 ^ ell n t := lcmList_lt_two_pow ht hK.degs_gt hsum
  have hpos : ∀ x ∈ K.degs, 0 < x := fun x hx => (Nat.zero_le _).trans_lt (hK.degs_gt x hx)
  have hl0 : lcmList K.degs ≠ 0 := lcmList_ne_zero _ hpos
  have hd0 : K.d ≠ 0 := by
    intro h0; have := hK.d_dvd; rw [h0] at this; exact hl0 (Nat.eq_zero_of_zero_dvd this)
  have hdlt : K.d < 2 ^ ell n t :=
    lt_of_le_of_lt (Nat.le_of_dvd (Nat.pos_of_ne_zero hl0) hK.d_dvd) hlcm
  have hc := card_primeFactors_lt hdlt hd0
  have hell : 1 ≤ ell n t := by unfold ell; omega
  have h3 : ((K.d.primeFactors.card + 2 : ℕ) : ℝ) ≤ 2 * (ell n t : ℝ) := by
    have : K.d.primeFactors.card + 2 ≤ 2 * ell n t := by omega
    exact_mod_cast this
  have := mul_le_mul_of_nonneg_right h3 (hg0 n K.degs.sum)
  linarith

theorem treeCost_le {n t : ℕ} (ht : 0 < t) {ext : ℕ → ℕ → ℝ} {ordf : ℕ → ℕ → ℕ → ℝ} {fac : ℕ → ℝ}
    {gcdc : ℕ → ℕ → ℝ} (hg0 : ∀ n m, 0 ≤ gcdc n m) {T : RT} (hT : Wf n t T) (hroot : T.degs.sum ≤ n) (D : ℕ) :
    treeCost ext ordf fac gcdc n t T D ≤ algCostN ext (ordfG ordf gcdc) fac n t (levels T D) := by
  unfold treeCost algCostN levels
  refine add_le_add le_rfl ?_
  rw [List.map_map]
  refine sum_map_le _ _ _ ?_
  intro k _
  obtain ⟨hw, hs⟩ := levelAt_wf (n := n) (t := t) k [T] (by simpa using hT)
  simp only [Function.comp_def, List.map_map]
  refine sum_map_le _ _ _ ?_
  intro K hK
  refine node_le ht hg0 (hw K hK) ?_
  have h1 : K.degs.sum ≤ degSum (levelAt k [T]) := by
    unfold degSum
    exact List.le_sum_of_mem (List.mem_map.2 ⟨K, hK, rfl⟩)
  have h2 : degSum [T] = T.degs.sum := by simp [degSum]
  omega

/-- Doubling the number of levels at most doubles the bound of `total_costN`. -/
theorem total_cost_double {γ Cx Co Cf : ℝ} {lam : ℕ → ℝ} {ext : ℕ → ℕ → ℝ} {ordf : ℕ → ℕ → ℕ → ℝ}
    {fac : ℕ → ℝ} (hγ : 0 ≤ γ) (hCx : 0 ≤ Cx) (hCo : 0 ≤ Co) (hCf : 0 ≤ Cf) (hlam : ∀ n, 0 ≤ lam n)
    (hext : ∀ n t, 0 ≤ ext n t)
    (hx : ExtractionBound γ Cx lam ext) (ho : OrderFindingBoundN Co lam ordf) (hf : FactorBound Cf lam fac)
    {n t : ℕ} (hn : 2 ≤ n) (ht : t = ⌈(n : ℝ) ^ (1 / (1 + γ))⌉₊)
    {levels : List (List (List ℕ))} (hD : levels.length ≤ 2 * Nat.log 2 n + 1)
    (hv : ∀ lv ∈ levels, ValidLevel n t lv) :
    algCostN ext ordf fac n t levels ≤
      2 * (lam n * (n : ℝ) ^ (1 + γ / (1 + γ)) * ((Cx * 2 ^ γ + Co + Cf) * ((Nat.log 2 n : ℝ) + 2) ^ 2)) := by
  have hsplit : algCostN ext ordf fac n t levels =
      algCostN ext ordf fac n t (levels.take (Nat.log 2 n + 1)) +
      algCostN ext ordf fac n t (levels.drop (Nat.log 2 n + 1)) - ext n t := by
    unfold algCostN
    conv_lhs => rw [← List.take_append_drop (Nat.log 2 n + 1) levels]
    rw [List.map_append, List.sum_append]
    ring
  have h1 := total_costN hγ hCx hCo hCf hlam hx ho hf hn ht
    (levels := levels.take (Nat.log 2 n + 1)) (by simp)
    (fun lv hlv => hv lv (List.mem_of_mem_take hlv))
  have h2 := total_costN hγ hCx hCo hCf hlam hx ho hf hn ht
    (levels := levels.drop (Nat.log 2 n + 1)) (by simp; omega)
    (fun lv hlv => hv lv (List.mem_of_mem_drop hlv))
  have := hext n t
  linarith

end U05T1
