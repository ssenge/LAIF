import Mathlib
import PolyFactor
import PolyFactorMain

/-!
# Correctness of the recursion of the factorization algorithm

Let `K` be a finite field with `q` elements and `f` a monic squarefree polynomial over `K`. The algorithm has two
phases.

* Small degrees. A classical subroutine returns a monic divisor `g` of `f` that contains every irreducible factor of
  `f` of degree at most `t`, together with the distinct-degree pieces of `g`.
* Large degrees. The rest `h = f / g` has only irreducible factors of degree greater than `t`. The recursion computes
  the order `r` of the Frobenius map `a ↦ a ^ q` on `K[X] / (h)` (the least `r > 0` with `h ∣ X ^ (q ^ r) - X`) and
  the prime divisors of `r`. For a prime `p` dividing `r` it forms `gcd (h, X ^ (q ^ (r / p)) - X)`, the product of
  the irreducible factors of `h` whose degree divides `r / p`. If this divisor is proper and nonconstant, `h` is split
  into it and the cofactor and both parts are treated in the same way. If no prime gives a proper divisor, all
  irreducible factors of the node have the same degree `r`.

Every piece with irreducible factors of one degree is finished by equal-degree factorization.

The subroutines enter as functions together with their correctness statements as hypotheses: `ExtractCorrect`,
`OrderCorrect`, `FactorOrderCorrect`, `EDFCorrect`. The recursion itself (`buildTree`) is defined here and its
correctness is proved.

* `frobPoly_dvd_iff`: an irreducible polynomial divides `X ^ (q ^ m) - X` exactly when its degree divides `m`.
* `buildTree_leaf_spec`: in a leaf all irreducible factors have degree equal to the order of the leaf.
* `buildTree_leaves_prod`, `nodesAt_degree_sum_le`: the product of the leaves is the root; the nodes of one level
  are divisors of the root of total degree at most the degree of the root.
* `factorAlg_correct`: the output consists of monic irreducible polynomials, is pairwise coprime, has product `f`,
  and contains every monic irreducible divisor of `f`.
* `recLevels_valid`: the levels of the recursion tree are valid levels of the cost model.
* `factor_correct_and_cost`: correctness and the cost bound of `algCost_le` and `total_cost` in one statement.
* `exists_subroutines`, `factorAlg_correct_content`: the hypotheses are satisfiable; `no_factorization_of_sq`: the
  conclusion fails for a polynomial that is not squarefree.
-/

namespace PolyFactor
open Polynomial

variable {K : Type*} [Field K] [Fintype K] [DecidableEq K]

/-! ## Frobenius polynomials and divisors -/

/-- The polynomial `X ^ (q ^ m) - X`, the product of all monic irreducible polynomials whose degree divides `m`. -/
noncomputable def frobPoly (K : Type*) [Field K] [Fintype K] (m : ℕ) : K[X] :=
  X ^ (Fintype.card K ^ m) - X

/-- An irreducible polynomial divides `X ^ (q ^ m) - X` exactly when its degree divides `m`. -/
theorem frobPoly_dvd_iff {g : K[X]} (hg : Irreducible g) (m : ℕ) :
    g ∣ frobPoly K m ↔ g.natDegree ∣ m := by
  have := hg.natDegree_dvd_iff_dvd_X_pow_card_pow_sub_X (n := m)
  rw [Nat.card_eq_fintype_card] at this
  exact this.symm


theorem pow_card_pow_eq_expand (p : K[X]) (m : ℕ) : p ^ (Fintype.card K ^ m) = expand K (Fintype.card K ^ m) p := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ, pow_mul, ih, ← FiniteField.expand_card (expand K (Fintype.card K ^ m) p),
      ← expand_mul, mul_comm]

/-- `h ∣ X ^ (q ^ m) - X` holds exactly when `a ^ (q ^ m) = a` for all `a` in `K[X]/(h)`; so the least positive such
`m` is the order of the Frobenius map `a ↦ a ^ q` of `K[X]/(h)`. -/
theorem frobPoly_dvd_iff_frobenius (h : K[X]) (m : ℕ) :
    h ∣ frobPoly K m ↔ ∀ a : AdjoinRoot h, a ^ (Fintype.card K ^ m) = a := by
  constructor
  · intro hd a
    obtain ⟨p, rfl⟩ := AdjoinRoot.mk_surjective a
    rw [← map_pow, AdjoinRoot.mk_eq_mk, pow_card_pow_eq_expand, expand_eq_comp_X_pow]
    refine hd.trans ?_
    have := sub_dvd_eval_sub ((X : K[X]) ^ (Fintype.card K ^ m)) X (p.map C)
    rw [← eval₂_eq_eval_map, ← eval₂_eq_eval_map] at this
    simpa [frobPoly, Polynomial.comp] using this
  · intro H
    have := H (AdjoinRoot.root h)
    rw [← AdjoinRoot.mk_X, ← map_pow, AdjoinRoot.mk_eq_mk] at this
    exact this

/-- `L` is the order of the Frobenius map on `K[X]/(h)`: the least positive `L` with `h ∣ X ^ (q ^ L) - X`. -/
def IsFrobOrder (h : K[X]) (L : ℕ) : Prop :=
  0 < L ∧ h ∣ frobPoly K L ∧ ∀ L' : ℕ, 0 < L' → h ∣ frobPoly K L' → L ≤ L'

/-! ## The recursion tree -/

/-- Binary tree whose nodes carry polynomials. -/
inductive RTree (K : Type*) [Field K] where
  | leaf : K[X] → RTree K
  | node : K[X] → RTree K → RTree K → RTree K

namespace RTree
variable {K : Type*} [Field K]

/-- The polynomial at the root. -/
def root : RTree K → K[X]
  | leaf h => h
  | node h _ _ => h

/-- The leaves, from left to right. -/
def leaves : RTree K → List K[X]
  | leaf h => [h]
  | node _ a b => a.leaves ++ b.leaves

/-- Depth (number of edges of a longest path from the root). -/
def depth : RTree K → ℕ
  | leaf _ => 0
  | node _ a b => max a.depth b.depth + 1

/-- The nodes at depth `k`, from left to right. -/
def nodesAt : RTree K → ℕ → List K[X]
  | t, 0 => [t.root]
  | leaf _, _ + 1 => []
  | node _ a b, k + 1 => a.nodesAt k ++ b.nodesAt k

end RTree

variable (ord : K[X] → ℕ) (fo : ℕ → List ℕ)

open Classical in
/-- The divisor of `h` cut out by the prime `p` of the order: the gcd of `h` and `X ^ (q ^ (r / p)) - X`, where
`r` is the order of `h`. -/
noncomputable def candP (h : K[X]) (p : ℕ) : K[X] := gcd h (frobPoly K (ord h / p))

theorem natDegree_cofactor_lt {h g : K[X]} (hd : g ∣ h) (hg : 0 < g.natDegree) (hh : h ≠ 0) :
    (h / g).natDegree < h.natDegree := by
  obtain ⟨c, hc⟩ := hd
  have hg0 : g ≠ 0 := by rintro rfl; simp at hg
  have hc0 : c ≠ 0 := by rintro rfl; simp [hc] at hh
  have e : h / g = c := by rw [hc]; exact mul_div_cancel_left₀ c hg0
  rw [e]
  have : h.natDegree = g.natDegree + c.natDegree := by rw [hc]; exact natDegree_mul hg0 hc0
  omega

open Classical in
/-- The recursion of the algorithm. A node `h` is split when some prime `p` of the order of `h` gives a divisor of
positive degree smaller than the degree of `h`; the two parts are the divisor and the cofactor. Otherwise `h` is a
leaf. -/
noncomputable def buildTree (h : K[X]) : RTree K :=
  if hex : ∃ p ∈ fo (ord h), 0 < (candP ord h p).natDegree ∧ (candP ord h p).natDegree < h.natDegree then
    RTree.node h (buildTree (candP ord h (Classical.choose hex)))
      (buildTree (h / candP ord h (Classical.choose hex)))
  else RTree.leaf h
termination_by h.natDegree
decreasing_by
  · exact (Classical.choose_spec hex).2.2
  · have hs := (Classical.choose_spec hex).2
    refine natDegree_cofactor_lt (gcd_dvd_left _ _) hs.1 ?_
    rintro rfl
    simp at hs


theorem buildTree_eq (h : K[X]) :
    buildTree ord fo h =
      if hex : ∃ p ∈ fo (ord h), 0 < (candP ord h p).natDegree ∧ (candP ord h p).natDegree < h.natDegree then
        RTree.node h (buildTree ord fo (candP ord h (Classical.choose hex)))
          (buildTree ord fo (h / candP ord h (Classical.choose hex)))
      else RTree.leaf h := by
  rw [buildTree]

theorem candP_dvd (h : K[X]) (p : ℕ) : candP ord h p ∣ h := gcd_dvd_left _ _

theorem candP_dvd_frob (h : K[X]) (p : ℕ) : candP ord h p ∣ frobPoly K (ord h / p) := gcd_dvd_right _ _

theorem candP_monic {h : K[X]} (hm : h.Monic) (p : ℕ) : (candP ord h p).Monic := by
  have h0 : candP ord h p ≠ 0 := by
    intro e
    exact hm.ne_zero ((gcd_eq_zero_iff _ _).1 e).1
  exact (normalize_eq_self_iff_monic h0).1 (normalize_gcd _ _)

/-- An irreducible polynomial divides `candP ord h p` iff it divides `h` and its degree divides `ord h / p`. -/
theorem dvd_candP_iff {h x : K[X]} (hx : Irreducible x) (p : ℕ) :
    x ∣ candP ord h p ↔ x ∣ h ∧ x.natDegree ∣ ord h / p := by
  unfold candP
  rw [dvd_gcd_iff, frobPoly_dvd_iff hx]

theorem div_spec {h g : K[X]} (hg : g ∣ h) (hg0 : g ≠ 0) : g * (h / g) = h :=
  EuclideanDomain.mul_div_cancel' hg0 hg

/-- In a leaf all irreducible factors have degree equal to the order. -/
theorem leaf_spec {h : K[X]} (hm : h.Monic) (hord : IsFrobOrder h (ord h))
    (hfo : ∀ ℓ : ℕ, ℓ.Prime → ℓ ∣ ord h → ℓ ∈ fo (ord h))
    (hleaf : ¬ ∃ p ∈ fo (ord h), 0 < (candP ord h p).natDegree ∧ (candP ord h p).natDegree < h.natDegree)
    (x : K[X]) (hx : Irreducible x) (hxh : x ∣ h) : x.natDegree = ord h := by
  obtain ⟨hr0, hrdvd, hrmin⟩ := hord
  have hdr : x.natDegree ∣ ord h := (frobPoly_dvd_iff hx _).1 (hxh.trans hrdvd)
  by_contra hne
  have hdpos : 0 < x.natDegree := hx.natDegree_pos
  obtain ⟨c, hc⟩ := hdr
  have hc1 : c ≠ 1 := by
    rintro rfl
    exact hne (by simpa using hc.symm)
  obtain ⟨ℓ, hℓ, hℓc⟩ := Nat.exists_prime_and_dvd hc1
  have hℓr : ℓ ∣ ord h := by rw [hc]; exact (hℓc.mul_left _)
  have hmem := hfo ℓ hℓ hℓr
  obtain ⟨e, he⟩ := hℓc
  have hcpos : 0 < c := by
    rcases Nat.eq_zero_or_pos c with rfl | h'
    · simp at hc; omega
    · exact h'
  have hepos : 0 < e := by
    rcases Nat.eq_zero_or_pos e with rfl | h'
    · simp at he; omega
    · exact h'
  have hdiv : ord h / ℓ = x.natDegree * e := by
    rw [hc, he]
    have : x.natDegree * (ℓ * e) = ℓ * (x.natDegree * e) := by ring
    rw [this, Nat.mul_div_cancel_left _ hℓ.pos]
  have hxc : x ∣ candP ord h ℓ := (dvd_candP_iff ord hx ℓ).2 ⟨hxh, by rw [hdiv]; exact dvd_mul_right _ _⟩
  have hc0 : candP ord h ℓ ≠ 0 := (candP_monic ord hm ℓ).ne_zero
  have hpos : 0 < (candP ord h ℓ).natDegree :=
    lt_of_lt_of_le hdpos (natDegree_le_of_dvd hxc hc0)
  have hh0 : h ≠ 0 := hm.ne_zero
  have hle : (candP ord h ℓ).natDegree ≤ h.natDegree := natDegree_le_of_dvd (candP_dvd ord h ℓ) hh0
  have hge : h.natDegree ≤ (candP ord h ℓ).natDegree := by
    by_contra hlt
    exact hleaf ⟨ℓ, hmem, hpos, not_le.1 hlt⟩
  have heq : h = candP ord h ℓ :=
    eq_of_monic_of_dvd_of_natDegree_le (candP_monic ord hm ℓ) hm (candP_dvd ord h ℓ) hge
  have hdvd : h ∣ frobPoly K (ord h / ℓ) := (dvd_of_eq heq).trans (candP_dvd_frob ord h ℓ)
  have hq0 : 0 < ord h / ℓ := by rw [hdiv]; exact Nat.mul_pos hdpos hepos
  have hlt : ord h / ℓ < ord h := Nat.div_lt_self hr0 hℓ.one_lt
  have := hrmin _ hq0 hdvd
  omega


/-- Correctness form of order finding [1, Algorithm 1]: for monic squarefree `h`, `ord h` is the order of the
Frobenius map of `K[X]/(h)`, the least positive `L` with `h ∣ X ^ (q ^ L) - X`. -/
def OrderCorrect (ord : K[X] → ℕ) : Prop :=
  ∀ h : K[X], h.Monic → Squarefree h → IsFrobOrder h (ord h)

/-- Correctness form of the factorization of the order [1, Proposition 9]: for `m > 0`, `fo m` lists exactly the
prime divisors of `m`. -/
def FactorOrderCorrect (fo : ℕ → List ℕ) : Prop :=
  ∀ m : ℕ, 0 < m → (∀ p ∈ fo m, p.Prime ∧ p ∣ m) ∧ ∀ p : ℕ, p.Prime → p ∣ m → p ∈ fo m

theorem buildTree_root (h : K[X]) : (buildTree ord fo h).root = h := by
  rw [buildTree_eq]
  split_ifs <;> rfl

theorem buildTree_node_data {h : K[X]}
    (hex : ∃ p ∈ fo (ord h), 0 < (candP ord h p).natDegree ∧ (candP ord h p).natDegree < h.natDegree)
    (hm : h.Monic) (c : K[X]) (hc : c = candP ord h (Classical.choose hex)) :
    c ∣ h ∧ c.Monic ∧ (h / c).Monic ∧ (h / c) ∣ h ∧ c * (h / c) = h ∧ c.natDegree < h.natDegree ∧
      0 < c.natDegree ∧ (h / c).natDegree < h.natDegree ∧ 0 < (h / c).natDegree := by
  subst hc
  have hs := (Classical.choose_spec hex).2
  have hcd : candP ord h (Classical.choose hex) ∣ h := candP_dvd ord h _
  have hcm : (candP ord h (Classical.choose hex)).Monic := candP_monic ord hm _
  set c := candP ord h (Classical.choose hex) with hc
  have hprod : c * (h / c) = h := div_spec hcd hcm.ne_zero
  have hdm : (h / c).Monic := Monic.of_mul_monic_left hcm (by rw [hprod]; exact hm)
  have hlt : (h / c).natDegree < h.natDegree := natDegree_cofactor_lt hcd hs.1 hm.ne_zero
  refine ⟨hcd, hcm, hdm, Dvd.intro_left _ hprod, hprod, hs.2, hs.1, hlt, ?_⟩
  have := congrArg natDegree hprod
  rw [natDegree_mul hcm.ne_zero hdm.ne_zero] at this
  omega

/-- The tree built from a monic squarefree `h`: its root is `h`, the product of its leaves is `h`, and every leaf is
monic and squarefree with all irreducible factors of degree equal to the order of the leaf. -/
theorem buildTree_spec {ord : K[X] → ℕ} {fo : ℕ → List ℕ} (hO : OrderCorrect ord) (hF : FactorOrderCorrect fo) :
    ∀ h : K[X], h.Monic → Squarefree h →
      (buildTree ord fo h).leaves.prod = h ∧
      ∀ l ∈ (buildTree ord fo h).leaves, l.Monic ∧ Squarefree l ∧
        ∀ x : K[X], Irreducible x → x ∣ l → x.natDegree = ord l := by
  intro h
  induction' hN : h.natDegree using Nat.strong_induction_on with N ih generalizing h
  intro hm hsq
  rw [buildTree_eq]
  by_cases hex : ∃ p ∈ fo (ord h),
      0 < (candP ord h p).natDegree ∧ (candP ord h p).natDegree < h.natDegree
  · rw [dif_pos hex]
    obtain ⟨hcd, hcm, hdm, hdd, hprod, hlt1, -, hlt2, -⟩ := buildTree_node_data ord fo hex hm _ rfl
    set c := candP ord h (Classical.choose hex) with hc
    have h1 := ih _ (hN ▸ hlt1) c rfl hcm (hsq.squarefree_of_dvd hcd)
    have h2 := ih _ (hN ▸ hlt2) (h / c) rfl hdm (hsq.squarefree_of_dvd hdd)
    refine ⟨?_, ?_⟩
    · simp only [RTree.leaves, List.prod_append, h1.1, h2.1]
      exact hprod
    · intro l hl
      simp only [RTree.leaves, List.mem_append] at hl
      rcases hl with hl | hl
      · exact h1.2 l hl
      · exact h2.2 l hl
  · rw [dif_neg hex]
    have hord := hO h hm hsq
    have hr0 := hord.1
    have hfo : ∀ ℓ : ℕ, ℓ.Prime → ℓ ∣ ord h → ℓ ∈ fo (ord h) := fun ℓ hℓ hd => (hF _ hr0).2 ℓ hℓ hd
    refine ⟨by simp [RTree.leaves], ?_⟩
    intro l hl
    simp only [RTree.leaves, List.mem_singleton] at hl
    subst hl
    exact ⟨hm, hsq, leaf_spec ord fo hm hord hfo hex⟩

/-- Nodes of the tree at every depth: divisors of the root, monic, of positive degree, with total degree at most the
degree of the root. -/
theorem buildTree_nodes (ord : K[X] → ℕ) (fo : ℕ → List ℕ) :
    ∀ h : K[X], h.Monic → 0 < h.natDegree → ∀ k : ℕ,
      (∀ x ∈ (buildTree ord fo h).nodesAt k, x ∣ h ∧ x.Monic ∧ 0 < x.natDegree) ∧
      (((buildTree ord fo h).nodesAt k).map natDegree).sum ≤ h.natDegree := by
  intro h
  induction' hN : h.natDegree using Nat.strong_induction_on with N ih generalizing h
  intro hm hpos k
  rw [buildTree_eq]
  by_cases hex : ∃ p ∈ fo (ord h),
      0 < (candP ord h p).natDegree ∧ (candP ord h p).natDegree < h.natDegree
  · rw [dif_pos hex]
    obtain ⟨hcd, hcm, hdm, hdd, hprod, hlt1, hp1, hlt2, hp2⟩ := buildTree_node_data ord fo hex hm _ rfl
    set c := candP ord h (Classical.choose hex) with hc
    cases k with
    | zero => simp [RTree.nodesAt, RTree.root, hm, hpos, hN]
    | succ k =>
      have h1 := ih _ (hN ▸ hlt1) c rfl hcm hp1 k
      have h2 := ih _ (hN ▸ hlt2) (h / c) rfl hdm hp2 k
      have hdeg : c.natDegree + (h / c).natDegree = h.natDegree := by
        have := congrArg natDegree hprod
        rwa [natDegree_mul hcm.ne_zero hdm.ne_zero] at this
      simp only [RTree.nodesAt, List.mem_append, List.map_append, List.sum_append]
      refine ⟨?_, by omega⟩
      rintro x (hx | hx)
      · obtain ⟨a, b, d⟩ := h1.1 x hx
        exact ⟨a.trans hcd, b, d⟩
      · obtain ⟨a, b, d⟩ := h2.1 x hx
        exact ⟨a.trans hdd, b, d⟩
  · rw [dif_neg hex]
    cases k with
    | zero => simp [RTree.nodesAt, RTree.root, hm, hpos, hN]
    | succ k => simp [RTree.nodesAt]


/-! ## The algorithm and its correctness -/

/-- Correctness form of the small-degree extraction [2, Lemma 4.2, Lemma 4.3, Theorem 2.1, Theorem 4.8], [3]: for
monic squarefree `f` and `t`, `ext f t = (g, pieces)` where `g` is a monic divisor of `f` containing every irreducible
factor of `f` of degree at most `t`, and `pieces` is a list of pairs `(d, g_d)` of monic polynomials with product `g`
such that all irreducible factors of `g_d` have degree `d` (the distinct-degree factorization of `g`). -/
def ExtractCorrect (ext : K[X] → ℕ → K[X] × List (ℕ × K[X])) : Prop :=
  ∀ (f : K[X]) (t : ℕ), f.Monic → Squarefree f →
    (ext f t).1.Monic ∧ (ext f t).1 ∣ f ∧
    (∀ p : K[X], Irreducible p → p ∣ f → p.natDegree ≤ t → p ∣ (ext f t).1) ∧
    ((ext f t).2.map Prod.snd).prod = (ext f t).1 ∧
    ∀ pr ∈ (ext f t).2, pr.2.Monic ∧ ∀ x : K[X], Irreducible x → x ∣ pr.2 → x.natDegree = pr.1

/-- Correctness form of equal-degree factorization (see [3] for the running time): for monic
squarefree `m` all of whose irreducible factors have degree `d`, `edf d m` is a list of monic irreducible polynomials
with product `m`. -/
def EDFCorrect (edf : ℕ → K[X] → List K[X]) : Prop :=
  ∀ (d : ℕ) (m : K[X]), m.Monic → Squarefree m → (∀ x : K[X], Irreducible x → x ∣ m → x.natDegree = d) →
    (∀ x ∈ edf d m, x.Monic ∧ Irreducible x) ∧ (edf d m).prod = m

/-- The algorithm: equal-degree factorization of the pieces of the small part, and of the leaves of the recursion
tree of the rest `f / g`, each leaf with its order as the degree. -/
noncomputable def factorAlg (ext : K[X] → ℕ → K[X] × List (ℕ × K[X])) (ord : K[X] → ℕ) (fo : ℕ → List ℕ)
    (edf : ℕ → K[X] → List K[X]) (f : K[X]) (t : ℕ) : List K[X] :=
  ((ext f t).2.flatMap fun pr => edf pr.1 pr.2) ++
    ((buildTree ord fo (f / (ext f t).1)).leaves.flatMap fun l => edf (ord l) l)

/-- `out` is the full factorization of `f`: monic irreducible pairwise coprime factors with product `f`, and every
monic irreducible divisor of `f` occurs. -/
def FactorizationOf (f : K[X]) (out : List K[X]) : Prop :=
  (∀ x ∈ out, x.Monic ∧ Irreducible x) ∧ out.Pairwise IsCoprime ∧ out.prod = f ∧
    ∀ p : K[X], p.Monic → Irreducible p → p ∣ f → p ∈ out

theorem prod_flatMap_eq {α : Type*} (l : List α) (F : α → List K[X]) :
    (l.flatMap F).prod = (l.map fun a => (F a).prod).prod := by
  induction l with
  | nil => simp
  | cons a l ih => simp [List.flatMap_cons, List.prod_append, ih]

/-- A list whose product is squarefree is pairwise coprime. -/
theorem pairwise_isCoprime_of_squarefree_prod :
    ∀ l : List K[X], Squarefree l.prod → l.Pairwise IsCoprime
  | [], _ => List.Pairwise.nil
  | a :: l, h => by
    rw [List.prod_cons] at h
    obtain ⟨hrel, -, hsl⟩ := squarefree_mul_iff.1 h
    have hc : IsCoprime a l.prod := hrel.isCoprime
    refine List.Pairwise.cons (fun x hx => ?_) (pairwise_isCoprime_of_squarefree_prod l hsl)
    exact hc.of_isCoprime_of_dvd_right (List.dvd_prod hx)

theorem isCoprime_prod_of_forall (a : K[X]) :
    ∀ l : List K[X], (∀ x ∈ l, IsCoprime a x) → IsCoprime a l.prod
  | [], _ => by simpa using isCoprime_one_right
  | b :: l, h => by
    rw [List.prod_cons]
    exact (h b (by simp)).mul_right
      (isCoprime_prod_of_forall a l fun x hx => h x (List.mem_cons_of_mem _ hx))

/-- A pairwise coprime list of squarefree polynomials has squarefree product. -/
theorem squarefree_prod_of_pairwise_isCoprime :
    ∀ l : List K[X], l.Pairwise IsCoprime → (∀ x ∈ l, Squarefree x) → Squarefree l.prod
  | [], _, _ => by simp
  | a :: l, hp, hs => by
    rw [List.prod_cons]
    rw [List.pairwise_cons] at hp
    refine squarefree_mul_iff.2 ⟨?_, hs a (by simp), ?_⟩
    · exact (isCoprime_prod_of_forall a l hp.1).isRelPrime
    · exact squarefree_prod_of_pairwise_isCoprime l hp.2 fun x hx => hs x (List.mem_cons_of_mem _ hx)

/-- Correctness of the algorithm. For a monic squarefree `f` the output is the full factorization of `f`. -/
theorem factorAlg_correct {ext : K[X] → ℕ → K[X] × List (ℕ × K[X])} {ord : K[X] → ℕ} {fo : ℕ → List ℕ}
    {edf : ℕ → K[X] → List K[X]} (hE : ExtractCorrect ext) (hO : OrderCorrect ord)
    (hF : FactorOrderCorrect fo) (hD : EDFCorrect edf) (f : K[X]) (t : ℕ) (hm : f.Monic)
    (hsq : Squarefree f) : FactorizationOf f (factorAlg ext ord fo edf f t) := by
  obtain ⟨hgm, hgd, -, hgprod, hpieces⟩ := hE f t hm hsq
  set g := (ext f t).1 with hg
  have hg0 : g ≠ 0 := hgm.ne_zero
  have hfg : g * (f / g) = f := div_spec hgd hg0
  have hhm : (f / g).Monic := Monic.of_mul_monic_left hgm (by rw [hfg]; exact hm)
  have hhd : (f / g) ∣ f := Dvd.intro_left _ hfg
  have hhsq : Squarefree (f / g) := hsq.squarefree_of_dvd hhd
  obtain ⟨hleafprod, hleaves⟩ := buildTree_spec hO hF (f / g) hhm hhsq
  -- the pieces
  have hpc : ∀ pr ∈ (ext f t).2, (∀ x ∈ edf pr.1 pr.2, x.Monic ∧ Irreducible x) ∧
      (edf pr.1 pr.2).prod = pr.2 := by
    intro pr hpr
    obtain ⟨hpm, hpdeg⟩ := hpieces pr hpr
    have hdvd : pr.2 ∣ f := by
      have : pr.2 ∣ ((ext f t).2.map Prod.snd).prod := List.dvd_prod (List.mem_map_of_mem hpr)
      rw [hgprod] at this
      exact this.trans hgd
    exact hD pr.1 pr.2 hpm (hsq.squarefree_of_dvd hdvd) hpdeg
  have hlc : ∀ l ∈ (buildTree ord fo (f / g)).leaves, (∀ x ∈ edf (ord l) l, x.Monic ∧ Irreducible x) ∧
      (edf (ord l) l).prod = l := by
    intro l hl
    obtain ⟨hlm, hlsq, hldeg⟩ := hleaves l hl
    exact hD (ord l) l hlm hlsq hldeg
  have hprod : (factorAlg ext ord fo edf f t).prod = f := by
    unfold factorAlg
    rw [List.prod_append, prod_flatMap_eq, prod_flatMap_eq]
    have e1 : ((ext f t).2.map fun pr => (edf pr.1 pr.2).prod) = (ext f t).2.map Prod.snd :=
      List.map_congr_left fun pr hpr => (hpc pr hpr).2
    have e2 : ((buildTree ord fo (f / g)).leaves.map fun l => (edf (ord l) l).prod) =
        (buildTree ord fo (f / g)).leaves :=
      (List.map_congr_left fun l hl => (hlc l hl).2).trans (List.map_id _)
    rw [e1, e2, hgprod, hleafprod, hfg]
  have hall : ∀ x ∈ factorAlg ext ord fo edf f t, x.Monic ∧ Irreducible x := by
    intro x hx
    unfold factorAlg at hx
    rw [List.mem_append, List.mem_flatMap, List.mem_flatMap] at hx
    rcases hx with ⟨pr, hpr, hx⟩ | ⟨l, hl, hx⟩
    · exact (hpc pr hpr).1 x hx
    · exact (hlc l hl).1 x hx
  refine ⟨hall, ?_, hprod, ?_⟩
  · exact pairwise_isCoprime_of_squarefree_prod _ (by rw [hprod]; exact hsq)
  · intro p hpm hpirr hpf
    have hpp : Prime p := hpirr.prime
    rw [← hprod] at hpf
    obtain ⟨x, hx, hpx⟩ := (hpp.dvd_prod_iff).1 hpf
    obtain ⟨hxm, hxirr⟩ := hall x hx
    have hassoc : Associated p x := hpirr.associated_of_dvd hxirr hpx
    rw [eq_of_monic_of_associated hpm hxm hassoc]
    exact hx


/-! ## Levels of the recursion tree and the cost bound -/

/-- The degrees of the irreducible factors of a monic polynomial: the node of the cost model. -/
noncomputable def degList (x : K[X]) : List ℕ :=
  (UniqueFactorizationMonoid.normalizedFactors x).toList.map natDegree

/-- The levels of the recursion tree of `h` as lists of nodes, each node the list of its factor degrees. A constant
`h` has no levels. -/
noncomputable def recLevelsOf (ord : K[X] → ℕ) (fo : ℕ → List ℕ) (h : K[X]) : List (List (List ℕ)) :=
  if h.natDegree = 0 then []
  else (List.range ((buildTree ord fo h).depth + 1)).map fun k => ((buildTree ord fo h).nodesAt k).map degList

theorem degList_sum {x : K[X]} (hx : x.Monic) : (degList x).sum = x.natDegree :=
  (natDegree_eq_sum_factors x hx).symm

theorem mem_degList {x : K[X]} {d : ℕ} (hd : d ∈ degList x) :
    ∃ p : K[X], Irreducible p ∧ p ∣ x ∧ p.natDegree = d := by
  obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hd
  have hp' : p ∈ UniqueFactorizationMonoid.normalizedFactors x := by simpa using hp
  exact ⟨p, UniqueFactorizationMonoid.irreducible_of_normalized_factor p hp',
    UniqueFactorizationMonoid.dvd_of_mem_normalizedFactors hp', rfl⟩

/-- Every level of the recursion tree of the rest is a valid level of the cost model: the nodes are nonempty lists of
degrees greater than `t`, and the total degree is at most `n`. -/
theorem recLevels_valid (ord : K[X] → ℕ) (fo : ℕ → List ℕ) {h : K[X]} (hm : h.Monic) {n t : ℕ}
    (hbig : ∀ p : K[X], Irreducible p → p ∣ h → t < p.natDegree) (hdeg : h.natDegree ≤ n) :
    ∀ lv ∈ recLevelsOf ord fo h, ValidLevel n t lv := by
  intro lv hlv
  unfold recLevelsOf at hlv
  by_cases h0 : h.natDegree = 0
  · rw [if_pos h0] at hlv; exact (List.not_mem_nil hlv).elim
  rw [if_neg h0] at hlv
  obtain ⟨k, -, rfl⟩ := List.mem_map.1 hlv
  have hpos : 0 < h.natDegree := Nat.pos_of_ne_zero h0
  obtain ⟨hnodes, hsum⟩ := buildTree_nodes ord fo h hm hpos k
  refine ⟨?_, ?_⟩
  · intro node hnode
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hnode
    obtain ⟨hxd, hxm, hxpos⟩ := hnodes x hx
    refine ⟨?_, ?_⟩
    · intro hnil
      have := degList_sum hxm
      rw [hnil] at this
      simp at this
      omega
    · intro d hd
      obtain ⟨p, hp, hpx, rfl⟩ := mem_degList hd
      exact hbig p hp (hpx.trans hxd)
  · rw [List.sum_flatten, List.map_map]
    have e : ((buildTree ord fo h).nodesAt k).map ((fun l : List ℕ => l.sum) ∘ degList) =
        ((buildTree ord fo h).nodesAt k).map natDegree :=
      List.map_congr_left fun x hx => degList_sum (hnodes x hx).2.1
    rw [e]
    exact hsum.trans hdeg


/-- **Theorem 1 (correctness and cost).** Let `f` be monic and squarefree of degree at most `n`, and
`t = ⌈n ^ (1 / (1 + γ))⌉`. With the subroutines `ext`, `ord`, `fo`, `edf` correct, the output of the algorithm is the
full factorization of `f` (monic irreducible pairwise coprime factors with product `f`, every monic irreducible divisor
of `f` occurring). The levels of the recursion tree of the rest `f / g` are valid levels of the cost model; if there are
at most `⌊log₂ n⌋ + 1` of them, as bounded in [1, Lemma 7], the cost of the algorithm is at most
`lam n · n ^ (1 + γ / (1 + γ)) · (C_x 2 ^ γ + C_o + C_f) · (⌊log₂ n⌋ + 2) ^ 2` under the three cost hypotheses. -/
theorem factor_correct_and_cost {γ Cx Co Cf : ℝ} {lam : ℕ → ℝ} {extC : ℕ → ℕ → ℝ} {ordf : ℕ → ℕ → ℝ}
    {fac : ℕ → ℝ} (hγ : 0 ≤ γ) (hCx : 0 ≤ Cx) (hCo : 0 ≤ Co) (hCf : 0 ≤ Cf) (hlam : ∀ n, 0 ≤ lam n)
    (hx : ExtractionBound γ Cx lam extC) (ho : OrderFindingBound Co lam ordf) (hfb : FactorBound Cf lam fac)
    {ext : K[X] → ℕ → K[X] × List (ℕ × K[X])} {ord : K[X] → ℕ} {fo : ℕ → List ℕ}
    {edf : ℕ → K[X] → List K[X]} (hE : ExtractCorrect ext) (hO : OrderCorrect ord)
    (hF : FactorOrderCorrect fo) (hD : EDFCorrect edf)
    (f : K[X]) (hm : f.Monic) (hsq : Squarefree f) {n t : ℕ} (hn : 2 ≤ n) (hdeg : f.natDegree ≤ n)
    (ht : t = ⌈(n : ℝ) ^ (1 / (1 + γ))⌉₊)
    (hdepth : (recLevelsOf ord fo (f / (ext f t).1)).length ≤ Nat.log 2 n + 1) :
    FactorizationOf f (factorAlg ext ord fo edf f t) ∧
    algCost extC ordf fac n t (recLevelsOf ord fo (f / (ext f t).1)) ≤
      lam n * (n : ℝ) ^ (1 + γ / (1 + γ)) * ((Cx * 2 ^ γ + Co + Cf) * ((Nat.log 2 n : ℝ) + 2) ^ 2) := by
  have htpos : 0 < t := by
    rw [ht]
    apply Nat.ceil_pos.2
    have : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
    positivity
  refine ⟨factorAlg_correct hE hO hF hD f t hm hsq, ?_⟩
  obtain ⟨hgm, hgd, hcov, -, -⟩ := hE f t hm hsq
  have hfg : (ext f t).1 * (f / (ext f t).1) = f := div_spec hgd hgm.ne_zero
  obtain ⟨hhm, -, hbig, -⟩ := rest_correct f (ext f t).1 (f / (ext f t).1) hm hsq hgm hfg.symm htpos hdeg hcov
  have hhdeg : (f / (ext f t).1).natDegree ≤ n :=
    (natDegree_le_of_dvd (Dvd.intro_left _ hfg) hm.ne_zero).trans hdeg
  exact total_cost hγ hCx hCo hCf hlam hx ho hfb hn ht hdepth (recLevels_valid ord fo hhm hbig hhdeg)


/-! ## Non-vacuity: the hypotheses are satisfiable -/

theorem normalizedFactors_monic {f x : K[X]}
    (hx : x ∈ UniqueFactorizationMonoid.normalizedFactors f) : x.Monic := by
  have h1 := Polynomial.monic_normalize
    (UniqueFactorizationMonoid.irreducible_of_normalized_factor x hx).ne_zero
  rwa [UniqueFactorizationMonoid.normalize_normalized_factor x hx] at h1

theorem normalizedFactors_toList_prod {f : K[X]} (hf : f.Monic) :
    (UniqueFactorizationMonoid.normalizedFactors f).toList.prod = f := by
  rw [Multiset.prod_toList, UniqueFactorizationMonoid.prod_normalizedFactors_eq hf.ne_zero,
    normalize_eq_self_iff_monic hf.ne_zero |>.mpr hf]

/-- Two irreducible polynomials, one dividing the other, have the same degree. -/
theorem natDegree_eq_of_dvd_irreducible {x p : K[X]} (hx : Irreducible x) (hp : Irreducible p) (h : x ∣ p) :
    x.natDegree = p.natDegree := by
  have ha : Associated x p := hx.associated_of_dvd hp h
  exact le_antisymm (natDegree_le_of_dvd ha.dvd hp.ne_zero) (natDegree_le_of_dvd ha.symm.dvd hx.ne_zero)

/-- Small-degree extraction that returns all of `f` with the pieces given by its irreducible factors. -/
noncomputable def stdExt (f : K[X]) (_ : ℕ) : K[X] × List (ℕ × K[X]) :=
  (f, (UniqueFactorizationMonoid.normalizedFactors f).toList.map fun p => (p.natDegree, p))

theorem stdExt_correct : ExtractCorrect (stdExt (K := K)) := by
  intro f t hm hsq
  refine ⟨hm, dvd_rfl, fun p _ hp _ => hp, ?_, ?_⟩
  · simp only [stdExt, List.map_map, Function.comp_def, List.map_id']
    exact normalizedFactors_toList_prod hm
  · intro pr hpr
    simp only [stdExt, List.mem_map, Multiset.mem_toList] at hpr
    obtain ⟨p, hp, rfl⟩ := hpr
    refine ⟨normalizedFactors_monic hp, fun x hx hxp => ?_⟩
    exact natDegree_eq_of_dvd_irreducible hx (UniqueFactorizationMonoid.irreducible_of_normalized_factor p hp) hxp

/-- Order finding: the least positive `L` with `h ∣ X ^ (q ^ L) - X`, and `1` if there is none. -/
noncomputable def stdOrd (h : K[X]) : ℕ :=
  open Classical in
  if hex : ∃ L : ℕ, 0 < L ∧ h ∣ frobPoly K L then Nat.find hex else 1

theorem exists_frobOrder {h : K[X]} (hm : h.Monic) (hsq : Squarefree h) :
    ∃ L : ℕ, 0 < L ∧ h ∣ frobPoly K L := by
  obtain ⟨L, hL, hall⟩ := frobenius_order_dvd_lcm h hm hsq 0
  refine ⟨L, ?_, ?_⟩
  · rw [hL, ← lcmList_eq_foldr]
    apply lcmList_pos
    intro d hd
    obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hd
    have hp' : p ∈ UniqueFactorizationMonoid.normalizedFactors h := by simpa using hp
    exact (UniqueFactorizationMonoid.irreducible_of_normalized_factor p hp').natDegree_pos
  · have := hall (AdjoinRoot.root h)
    unfold frobPoly
    rw [← AdjoinRoot.mk_eq_zero, map_sub, map_pow, AdjoinRoot.mk_X, this, sub_self]

theorem stdOrd_correct : OrderCorrect (stdOrd (K := K)) := by
  classical
  intro h hm hsq
  have hex := exists_frobOrder hm hsq
  unfold stdOrd
  rw [dif_pos hex]
  exact ⟨(Nat.find_spec hex).1, (Nat.find_spec hex).2, fun L' hL' hd => Nat.find_min' hex ⟨hL', hd⟩⟩

/-- The prime divisors of a number. -/
noncomputable def stdFo (m : ℕ) : List ℕ := m.primeFactors.toList

theorem stdFo_correct : FactorOrderCorrect stdFo := by
  intro m hm
  refine ⟨fun p hp => ?_, fun p hp hd => ?_⟩
  · rw [stdFo, Finset.mem_toList, Nat.mem_primeFactors] at hp
    exact ⟨hp.1, hp.2.1⟩
  · rw [stdFo, Finset.mem_toList, Nat.mem_primeFactors]
    exact ⟨hp, hd, hm.ne'⟩

/-- Equal-degree factorization: the irreducible factors. -/
noncomputable def stdEdf (_ : ℕ) (m : K[X]) : List K[X] :=
  (UniqueFactorizationMonoid.normalizedFactors m).toList

theorem stdEdf_correct : EDFCorrect (stdEdf (K := K)) := by
  intro d m hm _ _
  refine ⟨fun x hx => ?_, normalizedFactors_toList_prod hm⟩
  have hx' : x ∈ UniqueFactorizationMonoid.normalizedFactors m := by simpa [stdEdf] using hx
  exact ⟨normalizedFactors_monic hx', UniqueFactorizationMonoid.irreducible_of_normalized_factor x hx'⟩

/-- The four correctness hypotheses are satisfiable together over every finite field. -/
theorem exists_subroutines :
    ∃ (ext : K[X] → ℕ → K[X] × List (ℕ × K[X])) (ord : K[X] → ℕ) (fo : ℕ → List ℕ)
      (edf : ℕ → K[X] → List K[X]),
      ExtractCorrect ext ∧ OrderCorrect ord ∧ FactorOrderCorrect fo ∧ EDFCorrect edf :=
  ⟨stdExt, stdOrd, stdFo, stdEdf, stdExt_correct, stdOrd_correct, stdFo_correct, stdEdf_correct⟩


/-- An explicit instance of all hypotheses of `factor_correct_and_cost`: the field `F_2`, `f = X ^ 2 + X + 1`
(monic, squarefree, irreducible), `n = 2`, `γ = 1`, `t = ⌈n ^ (1 / 2)⌉ = 2`, the subroutines `stdExt`, `stdOrd`,
`stdFo`, `stdEdf`, and cost functions equal to their bounds. The output is a nonempty factorization of `f`. -/
theorem factor_correct_and_cost_content :
    ∃ (f : (ZMod 2)[X]) (n t : ℕ), f.Monic ∧ Squarefree f ∧ f.natDegree = 2 ∧ 2 ≤ n ∧ f.natDegree ≤ n ∧
      t = ⌈(n : ℝ) ^ (1 / (1 + (1 : ℝ)))⌉₊ ∧
      (recLevelsOf stdOrd stdFo (f / (stdExt f t).1)).length ≤ Nat.log 2 n + 1 ∧
      ExtractionBound 1 1 (fun _ => 1) (fun n t => (n : ℝ) * (t : ℝ) ^ (1 : ℝ)) ∧
      OrderFindingBound 1 (fun _ => 1) (fun ℓ m => (ℓ : ℝ) * m) ∧
      FactorBound 1 (fun _ => 1) (fun n => (n : ℝ)) ∧
      FactorizationOf f (factorAlg stdExt stdOrd stdFo stdEdf f t) ∧
      factorAlg stdExt stdOrd stdFo stdEdf f t ≠ [] ∧
      algCost (fun n t => (n : ℝ) * (t : ℝ) ^ (1 : ℝ)) (fun ℓ m => (ℓ : ℝ) * m) (fun n => (n : ℝ)) n t
          (recLevelsOf stdOrd stdFo (f / (stdExt f t).1)) ≤
        1 * (n : ℝ) ^ (1 + (1 : ℝ) / (1 + 1)) *
          ((1 * 2 ^ (1 : ℝ) + 1 + 1) * ((Nat.log 2 n : ℝ) + 2) ^ 2) := by
  set f : (ZMod 2)[X] := X ^ 2 + X + 1 with hfdef
  have hmon : f.Monic := by rw [hfdef]; monicity!
  have hdeg : f.natDegree = 2 := by rw [hfdef]; compute_degree!
  have hirr : Irreducible f := by
    apply irreducible_of_degree_le_three_of_not_isRoot
    · rw [hdeg]; simp
    · intro x
      rw [hfdef]
      simp only [IsRoot, eval_add, eval_pow, eval_X, eval_one]
      revert x; decide
  set t : ℕ := ⌈((2 : ℕ) : ℝ) ^ (1 / (1 + (1 : ℝ)))⌉₊ with htdef
  have hs := hyps_hold 1
  have hdepth : (recLevelsOf stdOrd stdFo (f / (stdExt f t).1)).length ≤ Nat.log 2 2 + 1 := by
    have h1 : f / (stdExt f t).1 = 1 := by
      show f / f = 1
      exact EuclideanDomain.div_self hmon.ne_zero
    rw [h1]
    simp [recLevelsOf]
  have hmain := factor_correct_and_cost (K := ZMod 2) (γ := 1) (Cx := 1) (Co := 1) (Cf := 1)
    (lam := fun _ => 1) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (fun _ => by norm_num)
    hs.1 hs.2.1 hs.2.2 (stdExt_correct) (stdOrd_correct) (stdFo_correct) (stdEdf_correct)
    f hmon hirr.squarefree (n := 2) (t := t) le_rfl (by rw [hdeg]) htdef hdepth
  refine ⟨f, 2, t, hmon, hirr.squarefree, hdeg, le_rfl, by rw [hdeg], htdef, hdepth, hs.1, hs.2.1, hs.2.2,
    hmain.1, ?_, hmain.2⟩
  intro hnil
  have := hmain.1.2.2.1
  rw [hnil] at this
  have h2 := congrArg natDegree this
  simp [hdeg] at h2

/-- The squarefree hypothesis cannot be dropped: no list of monic irreducible pairwise coprime polynomials has
product `X ^ 2` over `F_2`, so no output of any algorithm is a factorization of `X ^ 2` in the sense of
`FactorizationOf`. -/
theorem no_factorization_of_sq (out : List (ZMod 2)[X]) : ¬ FactorizationOf ((X : (ZMod 2)[X]) ^ 2) out := by
  rintro ⟨hirr, hcop, hprod, -⟩
  have hsq : Squarefree out.prod :=
    squarefree_prod_of_pairwise_isCoprime out hcop fun x hx => (hirr x hx).2.squarefree
  rw [hprod] at hsq
  have := hsq X (by rw [← pow_two])
  exact not_isUnit_X this

/-- Consequently the conclusion of `factor_correct_and_cost` fails for `f = X ^ 2` whatever the subroutines are. -/
theorem factorAlg_needs_squarefree (ext : (ZMod 2)[X] → ℕ → (ZMod 2)[X] × List (ℕ × (ZMod 2)[X]))
    (ord : (ZMod 2)[X] → ℕ) (fo : ℕ → List ℕ) (edf : ℕ → (ZMod 2)[X] → List (ZMod 2)[X]) (t : ℕ) :
    ¬ FactorizationOf ((X : (ZMod 2)[X]) ^ 2) (factorAlg ext ord fo edf (X ^ 2) t) :=
  no_factorization_of_sq _

end PolyFactor
