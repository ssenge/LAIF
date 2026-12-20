import U05Z_Run
import U05T1_Main
import U05CM_Main

/-!
# The main theorems with the executable recursion

`theorem1_tree_of_proved` is `U05T1.theorem1_tree` with the well-formed tree and its root condition replaced by
the tree `buildTree` built from the degrees of the rest `h`: the tree is well formed, and the cost bound holds
for it. `theorem1_of_proved` is `U05CM.theorem1` with the abstract traces replaced by the traces of runs
(`runTrace`): the expected cost bound outside the exceptional set and the precision bound hold for them.
-/

namespace U05Z.Rec
open PolyFactor U05T1 Polynomial

section Tree

variable {K : Type*} [Field K] [Fintype K] [DecidableEq K]

/-- The irreducible degrees of `h`, as a list. -/
noncomputable def degList (h : K[X]) : List ℕ :=
  ((UniqueFactorizationMonoid.normalizedFactors h).map natDegree).toList

theorem buildTree_wf {n t : ℕ} (hn : 1 ≤ n) {degs : List ℕ} (hne : degs ≠ []) (hgt : ∀ x ∈ degs, t < x)
    (hsum : degs.sum ≤ n) : Wf n t (buildTree n degs) :=
  build_wf n t _ 1 degs ⟨one_pos, hn, hne, hgt, hsum⟩

/-- **The well-formedness hypothesis is proved.** With the cost hypotheses of `U05T1.theorem1_tree`, for the
rest `h` of `f`: when `h` has an irreducible factor, the executable recursion on the degrees of `h` is a
well-formed tree, and the total cost for this tree is at most the bound of `theorem1_tree`. -/
theorem theorem1_tree_of_proved {γ Cx Co Cg Cf Cs Ce : ℝ} {lam : ℕ → ℝ} {ext : ℕ → ℕ → ℝ}
    {ordf : ℕ → ℕ → ℕ → ℝ} {fac : ℕ → ℝ} {gcdc : ℕ → ℕ → ℝ} {sqf edf : ℕ → ℝ}
    (hγ : 0 ≤ γ) (hCx : 0 ≤ Cx) (hCo : 0 ≤ Co) (hCg : 0 ≤ Cg) (hCf : 0 ≤ Cf) (hCs : 0 ≤ Cs) (hCe : 0 ≤ Ce)
    (hlam : ∀ n, 0 ≤ lam n) (hext : ∀ n t, 0 ≤ ext n t) (hg0 : ∀ n m, 0 ≤ gcdc n m)
    (hx : ExtractionBound γ Cx lam ext) (ho : OrderFindingBoundN Co lam ordf) (hfb : FactorBound Cf lam fac)
    (hg : GcdBound Cg lam gcdc) (hs : SquarefreeBound Cs lam sqf) (he : EqualDegreeBound Ce lam edf)
    (f : K[X]) (hf : f.Monic) (hsq : Squarefree f) {n t : ℕ} (hn : 2 ≤ n) (hdeg : f.natDegree ≤ n)
    (ht : t = ⌈(n : ℝ) ^ (1 / (1 + γ))⌉₊) (S T : Finset ℕ)
    (hS : ∀ s ∈ S, 0 < s) (hT : ∀ s ∈ T, 0 < s)
    (hcov : DivisorCover t (S.image (fun s : ℕ => (s : ℤ))) (T.image (fun s : ℕ => (s : ℤ)))) :
    ∃ h : K[X], f = smallPart f S T * h ∧ h.Monic ∧ Squarefree h ∧
      (∀ p : K[X], Irreducible p → p ∣ h → t < p.natDegree) ∧
      (UniqueFactorizationMonoid.normalizedFactors h).card ≤ n / t ∧
      (∃ L : ℕ, L < 2 ^ ell n t ∧ 0 < L ∧ ∀ a : AdjoinRoot h, a ^ (Fintype.card K ^ L) = a) ∧
      (UniqueFactorizationMonoid.normalizedFactors h ≠ 0 →
        Wf n t (buildTree n (degList h)) ∧
        sqf n + treeCost ext ordf fac gcdc n t (buildTree n (degList h)) (2 * Nat.log 2 n + 1) + edf n ≤
          lam n * (n : ℝ) ^ (1 + γ / (1 + γ)) *
            (2 * ((Cx * 2 ^ γ + (Co + 2 * Cg) + Cf) * ((Nat.log 2 n : ℝ) + 2) ^ 2) + Cs + Ce)) := by
  obtain ⟨h, hfh, hhm, hhs, hbig, hcard, hL, H⟩ := theorem1_tree hγ hCx hCo hCg hCf hCs hCe hlam hext hg0 hx ho
    hfb hg hs he f hf hsq hn hdeg ht S T hS hT hcov
  refine ⟨h, hfh, hhm, hhs, hbig, hcard, hL, fun hne => ?_⟩
  have hdegh : h.natDegree ≤ n :=
    (Polynomial.natDegree_le_of_dvd ⟨smallPart f S T, hfh.trans (mul_comm _ _)⟩ hf.ne_zero).trans hdeg
  have hroot : ((buildTree n (degList h)).degs : Multiset ℕ) =
      (UniqueFactorizationMonoid.normalizedFactors h).map natDegree := by
    simp [buildTree, build_degs, degList]
  have hsum : (degList h).sum ≤ n := by
    have := sum_degs_eq h hhm _ hroot
    simpa [buildTree, build_degs] using this.trans_le hdegh
  have hL0 : degList h ≠ [] := by
    intro he0
    apply hne
    have : (UniqueFactorizationMonoid.normalizedFactors h).map natDegree = 0 :=
      Multiset.toList_eq_nil.1 he0
    exact Multiset.map_eq_zero.1 this
  have hgt : ∀ x ∈ degList h, t < x := by
    intro x hx
    obtain ⟨p, hp, rfl⟩ := Multiset.mem_map.1 (Multiset.mem_toList.1 hx)
    exact hbig p (UniqueFactorizationMonoid.irreducible_of_normalized_factor p hp)
      (UniqueFactorizationMonoid.dvd_of_mem_normalizedFactors hp)
  have hwf := buildTree_wf (by omega) hL0 hgt hsum
  exact ⟨hwf, H _ hwf hroot⟩

end Tree

section Trace

open Filter Topology U05CM U05C2

/-- **The trace hypothesis is proved.** `U05CM.theorem1` for the traces of runs of the executable recursion:
the time bounds, the expected cost bound outside the exceptional set for every run on every admissible input
(pieces whose degrees divide the order bound `s n q x`), the precision bound for the slow recursion of every
run, and the charge of a checked attempt. -/
theorem theorem1_of_proved {γ : ℝ} (hγ : 0 ≤ γ) (hhalf : γ ≤ 1 / 2)
    (P : Prims) (hc : ReductionCosts P) (A : Small) (ha : SmallDegreeBound γ A)
    (s : ShapeOrders) (hs : ShapeTail s) :
    TimeBounds γ P A ∧
    (∃ (η : ℕ → ℝ) (D : ℕ), Tendsto η atTop (𝓝 0) ∧
      ∀ n q : ℕ, 2 ≤ n → IsPrimePow q → ∀ x : Fin n → Fin q, x ∉ exceptional s n q →
        ∀ (I : RunInput n) (hM0 : 0 < s n q x) (hM : ∀ l ∈ I.pieces, ∀ y ∈ l, y ∣ s n q x),
          expected P A (runTrace n (tpar γ n) (s n q x) I hM0 hM) (fieldLog q) ≤
            (n : ℝ) ^ (1 + η n) * fieldLog q ^ D) ∧
    (∀ n M (I : RunInput n) (hM0 : 0 < M) (hM : ∀ l ∈ I.pieces, ∀ y ∈ l, y ∣ M), 2 ≤ n →
      ∀ k (a : RT), a ∈ levelAt k (runTrace n (tpar γ n) M I hM0 hM).slow.roots →
        a.d < 2 ^ PolyFactor.ell n (tpar γ n)) ∧
    (∀ m t L, checked A m t L = (A.attempt m t L + A.check m t L) / A.p) := by
  obtain ⟨h1, ⟨_, η, D, hη, hb⟩, h3, h4⟩ := U05CM.theorem1 hγ hhalf P hc A ha s hs
  exact ⟨h1, ⟨η, D, hη, fun n q hn hq x hx I hM0 hM => hb n q hn hq x hx _⟩,
    fun n M I hM0 hM hn k a hk => h3 n M _ hn k a hk, h4⟩

end Trace

end U05Z.Rec
