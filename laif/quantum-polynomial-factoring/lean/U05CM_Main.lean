import U05CM_Average

/-!
Lean: cost model with named primitive costs.

* Small-degree extraction with a check, Theorem 1, [3] and [2, Theorem 4.8].
* Polynomial arithmetic [3], squarefree and equal-degree factorization [1, Theorem 1].
* Order finding [1, Algorithm 1, Proposition 2], power sequences and splitting
  [1, Algorithm 3, Lemma 7, Proposition 8, Theorem 10].
* Shape distribution [1, Theorem 4].
* Uniform strong divisor hypothesis [2, Conjecture 3.3].
* Frobenius powers, multipoint evaluation and leaf factorization
  [2, Proposition 1.2, Lemma 4.3, Theorem 4.8].
* Smooth integer factorization [1, Proposition 9] and polynomial-time
  classical factorization for bounded degree.
-/

universe u

namespace U05CM
open Filter Topology U05C2

/-- The expected cost on each coefficient vector outside the exceptional set. -/
def Typical (γ : ℝ) (P : Prims) (A : Small) (s : ShapeOrders) : Prop :=
  Sparse s ∧ ∃ (η : ℕ → ℝ) (D : ℕ), Tendsto η atTop (𝓝 0) ∧
    ∀ n q : ℕ, 2 ≤ n → IsPrimePow q → ∀ x : Fin n → Fin q, x ∉ exceptional s n q →
      ∀ R : Trace n (tpar γ n) (s n q x),
        expected P A R (fieldLog q) ≤ (n : ℝ) ^ (1 + η n) * fieldLog q ^ D

/-- Theorem 1. The plain and capped recursions have worst-case expected
exponent 1 + γ/(1+γ). Outside a uniformly vanishing fraction the capped
recursion has expected exponent 1. The checked extraction charge includes
all rejected trials. -/
theorem theorem1 {γ : ℝ} (hγ : 0 ≤ γ) (_hhalf : γ ≤ 1 / 2)
    (P : Prims) (hc : ReductionCosts P) (A : Small) (ha : SmallDegreeBound γ A)
    (s : ShapeOrders) (hs : ShapeTail s) :
    TimeBounds γ P A ∧ Typical γ P A s ∧
    (∀ n M (R : Trace n (tpar γ n) M), 2 ≤ n →
      ∀ k (a : U05T1.RT), a ∈ U05T1.levelAt k R.slow.roots → a.d < 2 ^ PolyFactor.ell n (tpar γ n)) ∧
    (∀ m t L, checked A m t L = (A.attempt m t L + A.check m t L) / A.p) := by
  have ht := time_bounds hc hγ ha
  refine ⟨ht, ⟨exceptional_sparse hs, ?_⟩, ?_, ?_⟩
  · obtain ⟨_, η, _, D, _, hη, hb⟩ := ht
    refine ⟨η, D, hη, ?_⟩
    intro n q hn hq x hx R
    apply (hb n q hn hq _ R).2.2
    exact lt_of_not_ge (fun h => hx (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩))
  · intro n M R hn k a h
    exact slow_precision R.slow (one_le_tpar hγ (by omega)) k a h
  · intro m t L
    exact repeatCost_eq (by linarith [ha.1] : 0 < A.p) ha.2.1 _

/-- [1, Propositions 2, 8, 9 and Theorems 1, 10], [2, Proposition 1.2,
Lemma 4.3 and Theorem 4.8], [3] and the bounded-degree classical fallback. -/
def DivisorCosts (P : Prims) : Prop := Cited P

/-- Expected bit cost for every finite field and every input of positive
degree, including the classical range below the cutoff. -/
def DivisorTime (α β : ℝ) (prep : ℕ → ℕ → ℝ) (P : Prims) (c7 : ℕ) : Prop :=
  ∃ (D : DivisorData α β prep) (n0 : ℕ) (ε : ℕ → ℝ) (C : ℕ),
    Tendsto ε atTop (𝓝 0) ∧
    ∀ (K : Type u) [Field K] [Fintype K] [DecidableEq K] (n : ℕ), 1 ≤ n →
      ∀ R : Run K n (tpar (max α β) n) (GC D (max α β) n) c7,
        let L := fieldLog (Fintype.card K)
        let T := algCost P D n0 c7 n L R
        T ≤ (n : ℝ) ^ (1 + max α β / (1 + max α β) + ε n) * L ^ C ∧
        (max α β = 1 / 3 → T ≤ (n : ℝ) ^ (5 / 4 + ε n) * L ^ C)

/-- Corollary 2, including exponent 5/4 at α = β = 1/3. The length
products, progression counts, element sizes and construction cost are
those of the uniform version of [2, Conjecture 3.3]. -/
theorem corollary2 {α β : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β) (P : Prims)
    (hc : DivisorCosts P) {prep : ℕ → ℕ → ℝ} (hd : DivisorHyp α β prep) (c7 : ℕ) :
    DivisorTime.{u} α β prep P c7 := by
  obtain ⟨D, n0, ε, C, _, hε, hb⟩ := U05C2.corollary2.{u} hα hβ P hc hd c7
  obtain ⟨k, H, hfb⟩ := (show Cited P from hc).fallback
  refine ⟨D, max 2 n0, ε, C + (k + H), hε, ?_⟩
  intro K _ _ _ n hn R
  let L := fieldLog (Fintype.card K)
  have hl : 2 ≤ L := fieldLog_ge Fintype.card_pos
  have hl1 : 1 ≤ L := by linarith
  have h : algCost P D (max 2 n0) c7 n L R ≤
      (n : ℝ) ^ (1 + max α β / (1 + max α β) + ε n) * L ^ (C + (k + H)) := by
    by_cases hn2 : 2 ≤ n
    · have he : algCost P D (max 2 n0) c7 n L R = algCost P D n0 c7 n L R := by
        unfold algCost
        by_cases hlt : n < n0
        · rw [if_pos (by omega : n < max 2 n0), if_pos hlt]
        · rw [if_neg (by omega : ¬ n < max 2 n0), if_neg hlt]
      rw [he]
      exact (hb K n hn2 R).trans (mul_le_mul_of_nonneg_left
        (pow_le_pow_right₀ hl1 (by omega)) (by positivity))
    · have hn' : n = 1 := by omega
      subst n
      unfold algCost
      rw [if_pos (by omega : 1 < max 2 n0), Nat.cast_one, Real.one_rpow, one_mul]
      have hsmall := (hfb 1 L hl).2
      rw [Nat.cast_one, one_add_one_eq_two] at hsmall
      calc
        _ ≤ (2 : ℝ) ^ k * L ^ H := hsmall
        _ ≤ L ^ k * L ^ H :=
          mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by norm_num) hl k) (by positivity)
        _ = L ^ (k + H) := (pow_add _ _ _).symm
        _ ≤ _ := pow_le_pow_right₀ hl1 (by omega)
  refine ⟨h, ?_⟩
  intro hthird
  have he : 1 + max α β / (1 + max α β) = (5 / 4 : ℝ) := by
    rw [hthird]
    norm_num
  rw [he] at h
  exact h

end U05CM
