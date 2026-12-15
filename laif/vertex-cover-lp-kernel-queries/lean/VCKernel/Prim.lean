import QueryModel
import VCKernel.Kernel

/-!
# The query alphabet, the specifications of the cited primitives, and program logic

The programs of `QueryModel.Prog` over the alphabet `Query V`: adjacency queries of the input graph and
calls to the cited primitives (matching procedures and quantum search). A weighted union bound
(`SafeW`) replaces the uniform union bound `QueryModel.Prog.fail_le`, since the primitives have different
failure probabilities.
-/

namespace VCKernel

open QueryModel QueryModel.Prog
open scoped Classical ENNReal
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.deprecated false

/-! ## Weighted union bound and composition -/

section Logic

variable {Q : Type} {R : Q → Type} {α β : Type}

/-- Along every path whose answers are all good, the output satisfies `P`; the query `q` is charged the
failure weight `δ q`, and `b` bounds the total weight. -/
inductive SafeW (good : (q : Q) → R q → Prop) (δ : Q → ℝ≥0∞) (P : α → Prop) :
    Prog Q R α → ℝ≥0∞ → Prop
  | pure (a : α) (ha : P a) (b : ℝ≥0∞) : SafeW good δ P (Prog.pure a) b
  | query (q : Q) (k : R q → Prog Q R α) (b b' : ℝ≥0∞) (hb : δ q + b' ≤ b)
      (hk : ∀ r, good q r → SafeW good δ P (k r) b') : SafeW good δ P (Prog.query q k) b

variable {good : (q : Q) → R q → Prop} {δ : Q → ℝ≥0∞}

theorem SafeW.mono {P : α → Prop} {p : Prog Q R α} {b b' : ℝ≥0∞} (h : SafeW good δ P p b)
    (hb : b ≤ b') : SafeW good δ P p b' := by
  cases h with
  | pure a ha _ => exact SafeW.pure a ha b'
  | query q k _ b'' hb'' hk => exact SafeW.query q k b' b'' (hb''.trans hb) hk

theorem SafeW.bind {P₁ : α → Prop} {P₂ : β → Prop} {p : Prog Q R α} {f : α → Prog Q R β}
    {b₁ b₂ : ℝ≥0∞} (hp : SafeW good δ P₁ p b₁) (hf : ∀ a, P₁ a → SafeW good δ P₂ (f a) b₂) :
    SafeW good δ P₂ (p.bind f) (b₁ + b₂) := by
  induction hp with
  | pure a ha b => exact (hf a ha).mono le_add_self
  | query q k b b' hb hk ih =>
    refine SafeW.query q _ (b + b₂) (b' + b₂) ?_ fun r hr => ih r hr
    calc δ q + (b' + b₂) = (δ q + b') + b₂ := (add_assoc _ _ _).symm
      _ ≤ b + b₂ := add_le_add hb le_rfl

theorem SafeW.imp {P P' : α → Prop} {p : Prog Q R α} {b : ℝ≥0∞} (h : SafeW good δ P p b)
    (hP : ∀ a, P a → P' a) : SafeW good δ P' p b := by
  induction h with
  | pure a ha b => exact SafeW.pure a (hP a ha) b
  | query q k b b' hb hk ih => exact SafeW.query q k b b' hb fun r hr => ih r hr

/-- Weighted union bound. -/
theorem SafeW.fail_le {P : α → Prop} (ans : (q : Q) → PMF (R q)) (cost : Q → ℕ)
    (hans : ∀ q, (ans q).toOuterMeasure {r | ¬ good q r} ≤ δ q) {p : Prog Q R α} {b : ℝ≥0∞}
    (h : SafeW good δ P p b) : (eval ans cost p).toOuterMeasure {x | ¬ P x.1} ≤ b := by
  induction h with
  | pure a ha b => simp [eval, PMF.toOuterMeasure_pure_apply, ha]
  | query q k b b' hb hk ih =>
    rw [eval, PMF.toOuterMeasure_bind_apply]
    have hsplit : ∀ r, ((eval ans cost (k r)).map fun x => (x.1, x.2 + cost q)).toOuterMeasure
        {x | ¬ P x.1} ≤ (if good q r then b' else 1) := by
      intro r
      rw [PMF.toOuterMeasure_map_apply]
      split_ifs with hg
      · simpa [Set.preimage] using ih r hg
      · calc _ ≤ (eval ans cost (k r)).toOuterMeasure Set.univ :=
              PMF.toOuterMeasure_mono _ (by simp)
          _ = 1 := (PMF.toOuterMeasure_apply_eq_one_iff _ _).2 (Set.subset_univ _)
    calc ∑' r, ans q r * ((eval ans cost (k r)).map fun x => (x.1, x.2 + cost q)).toOuterMeasure
          {x | ¬ P x.1}
        ≤ ∑' r, ans q r * (if good q r then b' else 1) :=
          ENNReal.tsum_le_tsum fun r => mul_le_mul' le_rfl (hsplit r)
      _ ≤ ∑' r, (ans q r * b' + ans q r * Set.indicator {r | ¬ good q r} 1 r) := by
          refine ENNReal.tsum_le_tsum fun r => ?_
          by_cases hg : good q r <;> simp [hg]
      _ = b' + (ans q).toOuterMeasure {r | ¬ good q r} := by
          rw [ENNReal.tsum_add, ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul,
            PMF.toOuterMeasure_apply]
          congr 1
          refine tsum_congr fun r => ?_
          by_cases hg : good q r <;> simp [hg, Set.indicator]
      _ ≤ b' + δ q := by gcongr; exact hans q
      _ ≤ b := by rw [add_comm]; exact hb

variable {cost : Q → ℕ}

theorem CostLE.bind {p : Prog Q R α} {f : α → Prog Q R β} {n₁ n₂ : ℕ} (hp : CostLE cost p n₁)
    (hf : ∀ a, CostLE cost (f a) n₂) : CostLE cost (p.bind f) (n₁ + n₂) := by
  induction hp with
  | pure a n => exact CostLE.mono cost (hf a) (by omega)
  | query q k n hq hk ih =>
    refine CostLE.query q _ (n + n₂) (by omega) fun r => ?_
    have := ih r
    have e : n + n₂ - cost q = n - cost q + n₂ := by omega
    rw [e]; exact this

end Logic

/-! ## The query alphabet -/

/-- Queries: `adj u w` reads one entry of the adjacency matrix; `kMatch t` and `maxMatch b` call the
matching procedures of [1, Thms 5.3, 1.9] on the double cover; `search A u m` finds a neighbour of `u` in
`A` with failure probability `1/m`; `findAll A u m` finds all neighbours of `u` in `A` with failure
probability `1/m`; `charge x` accounts `x` further queries. -/
inductive Query (V : Type) : Type
  | adj (u w : V)
  | kMatch (t : ℕ)
  | maxMatch (b : ℕ)
  | search (A : Finset V) (u : V) (m : ℕ)
  | findAll (A : Finset V) (u : V) (m : ℕ)
  | charge (x : ℕ)

/-- The answer types. -/
abbrev Ans (V : Type) : Query V → Type
  | .adj _ _ => Bool
  | .kMatch _ => Finset (V × V)
  | .maxMatch _ => Finset (V × V)
  | .search _ _ _ => Option V
  | .findAll _ _ _ => Finset V
  | .charge _ => Unit

/-- Query costs; `c` is the constant hidden in the `O(.)` of the cited bounds and `n = |V|`. An adjacency
query costs 1; `kMatch t` and `maxMatch b` cost `c (√t n + t²)` respectively `c (√b n + b²)` ([1, Thms 5.3
and 1.9] on the double cover with `2n` vertices and a matching of at most `t`, `b` edges); `search A` costs
`c √|A| log m` ([3]); the cost of `findAll`, `c √(|A| (t + 1)) log m` for `t` found elements ([3, 4]),
is charged by the following `charge` query, with `t` the number of elements the program accepts. -/
def qcost (c n : ℕ) : Query V → ℕ
  | .adj _ _ => 1
  | .kMatch t => c * ((Nat.sqrt t + 1) * n + t ^ 2)
  | .maxMatch b => c * ((Nat.sqrt b + 1) * n + b ^ 2)
  | .search A _ m => c * (Nat.sqrt A.card + 1) * (Nat.log 2 m + 1)
  | .findAll _ _ _ => 0
  | .charge x => x

/-! ## Specifications of the cited primitives (hypotheses) -/

variable {V : Type} [Fintype V]

/-- The adjacency oracle answers correctly. -/
def AdjSpec (adj : V → V → Prop) (ans : (q : Query V) → PMF (Ans V q)) : Prop :=
  ∀ u w, (ans (.adj u w) : PMF Bool) = PMF.pure (decide (adj u w))

/-- [1, Thm 5.3], k-matching in the matrix model: the returned set is
a matching of the double cover, and when the double cover has a matching of size at least `t`, the returned
matching has at least `t` edges with probability at least `9/10`. -/
def KMatchSpec (adj : V → V → Prop) (ans : (q : Query V) → PMF (Ans V q)) : Prop :=
  ∀ t, (∀ r ∈ (ans (.kMatch t) : PMF (Finset (V × V))).support, IsMatch adj r) ∧
    ((∃ M, IsMatch adj M ∧ t ≤ M.card) →
      (ans (.kMatch t) : PMF (Finset (V × V))).toOuterMeasure {r | r.card < t} ≤ 1 / 10)

/-- [1, Thm 1.9], maximum matching in the matrix model: the returned set is a matching of the double
cover, and when every matching has at most `b` edges it is a maximum matching with probability at least
`9/10`. -/
def MaxMatchSpec (adj : V → V → Prop) (ans : (q : Query V) → PMF (Ans V q)) : Prop :=
  ∀ b, (∀ r ∈ (ans (.maxMatch b) : PMF (Finset (V × V))).support, IsMatch adj r) ∧
    ((∀ M, IsMatch adj M → M.card ≤ b) →
      (ans (.maxMatch b) : PMF (Finset (V × V))).toOuterMeasure
        {r | ∃ M, IsMatch adj M ∧ r.card < M.card} ≤ 1 / 10)

/-- [3], quantum search: a returned element of `A` is a neighbour of
`u`, and if `A` contains a neighbour of `u`, some element is returned with probability at least
`1 - 1/m`. -/
def SearchSpec (adj : V → V → Prop) (ans : (q : Query V) → PMF (Ans V q)) : Prop :=
  ∀ A u m, (∀ r ∈ (ans (.search A u m) : PMF (Option V)).support, ∀ v, r = some v → v ∈ A ∧ adj u v) ∧
    ((∃ v ∈ A, adj u v) →
      (ans (.search A u m) : PMF (Option V)).toOuterMeasure {r | r = none} ≤ (m : ℝ≥0∞)⁻¹)

/-- [3, 4], finding all marked elements: the returned
set consists of neighbours of `u` in `A`, and it is the set of all of them with probability at least
`1 - 1/m`. -/
def FindAllSpec (adj : V → V → Prop) (ans : (q : Query V) → PMF (Ans V q)) : Prop :=
  ∀ A u m, (∀ T ∈ (ans (.findAll A u m) : PMF (Finset V)).support, T ⊆ A.filter (adj u)) ∧
    (ans (.findAll A u m) : PMF (Finset V)).toOuterMeasure {T | T ≠ A.filter (adj u)} ≤ (m : ℝ≥0∞)⁻¹

/-- Good answers. -/
def good (adj : V → V → Prop) : (q : Query V) → Ans V q → Prop
  | .adj u w, r => r = decide (adj u w)
  | .kMatch t, r => IsMatch adj r ∧ ((∃ M, IsMatch adj M ∧ t ≤ M.card) → t ≤ r.card)
  | .maxMatch b, r => IsMatch adj r ∧
      ((∀ M, IsMatch adj M → M.card ≤ b) → ∀ M, IsMatch adj M → M.card ≤ r.card)
  | .search A u _, r => (∀ v, r = some v → v ∈ A ∧ adj u v) ∧ ((∃ v ∈ A, adj u v) → r ≠ none)
  | .findAll A u _, r => r = A.filter (adj u)
  | .charge _, _ => True

/-- Failure weights of the queries. -/
noncomputable def qδ : Query V → ℝ≥0∞
  | .adj _ _ => 0
  | .kMatch _ => 1 / 10
  | .maxMatch _ => 1 / 10
  | .search _ _ m => (m : ℝ≥0∞)⁻¹
  | .findAll _ _ m => (m : ℝ≥0∞)⁻¹
  | .charge _ => 0

theorem bad_le {α : Type} (p : PMF α) (G : α → Prop) (B : Set α) {d : ℝ≥0∞}
    (hB : ∀ r ∈ p.support, ¬ G r → r ∈ B) (h : p.toOuterMeasure B ≤ d) :
    p.toOuterMeasure {r | ¬ G r} ≤ d :=
  (PMF.toOuterMeasure_mono p (t := B) (fun r hr => hB r hr.2 hr.1)).trans h

/-- All primitives meet their specifications: the answers are bad with probability at most `qδ q`. -/
theorem wgood {adj : V → V → Prop} {ans : (q : Query V) → PMF (Ans V q)} (h1 : AdjSpec adj ans)
    (h2 : KMatchSpec adj ans) (h3 : MaxMatchSpec adj ans) (h4 : SearchSpec adj ans)
    (h5 : FindAllSpec adj ans) :
    ∀ q, (ans q).toOuterMeasure {r | ¬ good adj q r} ≤ qδ q := by
  intro q
  cases q with
  | adj u w =>
    have e := h1 u w
    simp only [good, qδ]
    rw [e]
    simp [PMF.toOuterMeasure_pure_apply]
  | kMatch t =>
    obtain ⟨hs, hc⟩ := h2 t
    simp only [good, qδ]
    by_cases hE : ∃ M, IsMatch adj M ∧ t ≤ M.card
    · refine bad_le (ans (.kMatch t) : PMF (Finset (V × V))) _ {r | r.card < t} ?_ (hc hE)
      intro r hr hn
      have := hs r hr
      simp only [Set.mem_setOf_eq]
      by_contra hlt
      exact hn ⟨this, fun _ => not_lt.1 hlt⟩
    · refine bad_le (ans (.kMatch t) : PMF (Finset (V × V))) _ ∅ ?_ (by simp)
      intro r hr hn
      exact absurd ⟨hs r hr, fun h => absurd h hE⟩ hn
  | maxMatch b =>
    obtain ⟨hs, hc⟩ := h3 b
    simp only [good, qδ]
    by_cases hE : ∀ M, IsMatch adj M → M.card ≤ b
    · refine bad_le (ans (.maxMatch b) : PMF (Finset (V × V))) _
        {r | ∃ M, IsMatch adj M ∧ r.card < M.card} ?_ (hc hE)
      intro r hr hn
      have := hs r hr
      simp only [Set.mem_setOf_eq]
      by_contra hlt
      push_neg at hlt
      exact hn ⟨this, fun _ M hM => hlt M hM⟩
    · refine bad_le (ans (.maxMatch b) : PMF (Finset (V × V))) _ ∅ ?_ (by simp)
      intro r hr hn
      exact absurd ⟨hs r hr, fun h => absurd h hE⟩ hn
  | search A u m =>
    obtain ⟨hs, hc⟩ := h4 A u m
    simp only [good, qδ]
    by_cases hE : ∃ v ∈ A, adj u v
    · refine bad_le (ans (.search A u m) : PMF (Option V)) _ {r | r = none} ?_ (hc hE)
      intro r hr hn
      simp only [Set.mem_setOf_eq]
      by_contra hne
      exact hn ⟨hs r hr, fun _ => hne⟩
    · refine bad_le (ans (.search A u m) : PMF (Option V)) _ ∅ ?_ (by simp)
      intro r hr hn
      exact absurd ⟨hs r hr, fun h => absurd h hE⟩ hn
  | findAll A u m =>
    obtain ⟨hs, hc⟩ := h5 A u m
    simp only [good, qδ]
    refine bad_le (ans (.findAll A u m) : PMF (Finset V)) _ {T | T ≠ A.filter (adj u)} ?_ hc
    intro r hr hn
    exact hn
  | charge x => simp [good, qδ]

end VCKernel
