import U12W_Descent
import U12W_Cost

/-!
# Rank two and the canonical polygon

Lean: cost model with named primitive costs. The primitives are canonical
filtration at the input conductor and reading the returned chain.
The integer rank of a sublattice is the dimension of its real span.
-/

noncomputable section
namespace U12R
open U12W U12XT20 Module Polynomial
variable {E H : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] {c k : ℕ}

def realSpan (A : Submodule ℤ H) := Submodule.span ℝ (A : Set H)
def rk (A : Submodule ℤ H) := finrank ℝ (realSpan A)

/-- A Euclidean module lattice in ambient coordinates, with its normalized
determinants on saturated submodules. -/
structure Input (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℝ H] where
  M : Submodule ℤ H
  nd : Submodule ℤ H → ℝ

variable (X : Input H) (Q : Level H)

def RankTwo (c : ℕ) : Prop :=
  rk X.M = 2 * c.totient ∧ X.M.map Q.act = X.M ∧
  ∀ x ∈ X.M, ‖Q.act x‖ = ‖x‖ ∧ (aeval Q.act (cyclotomic c ℤ)) x = 0

def Saturated (A : Submodule ℤ H) : Prop :=
  A ≤ X.M ∧ A.map Q.act = A ∧ ∀ x ∈ X.M, x ∈ realSpan A → x ∈ A

def Line (c : ℕ) (A : Submodule ℤ H) : Prop :=
  Saturated X Q A ∧ rk A = c.totient

def Dense (c : ℕ) (A : Submodule ℤ H) : Prop :=
  Line X Q c A ∧ X.nd A < X.nd X.M

def Semistable : Prop :=
  ∀ A, Saturated X Q A → A ≠ ⊥ → X.nd X.M ≤ X.nd A

def Interior (A : Submodule ℤ H) : Prop :=
  ∃ i, 0 < i ∧ i < Q.s ∧ Q.T.F i = A

/-- [1, Theorem 10.1, Lemma 10.5 and Lemma 11.5(a)].
The last term, integer ranks, covolumes and the first minimum of the chain.
The determinant identity beyond the cut is additivity for the quotient metric. -/
def Profile (c : ℕ) : Prop :=
  Q.T.F Q.s = X.M ∧
  (∀ i, i ≤ Q.s → Q.rank i = rk (Q.T.F i)) ∧
  (∀ i, i < Q.s → Q.rank i < Q.rank (i+1)) ∧
  (∀ i, i ≤ Q.s → i ≠ Q.cut → (Q.T.F i).map Q.act = Q.T.F i →
    c.totient ∣ Q.rank i) ∧
  (∀ i, 1 ≤ i → i ≤ Q.s → 0 < Q.T.ν i ∧ 0 < X.nd (Q.T.F i) ∧
    Q.det i = X.nd (Q.T.F i) ^ Q.rank i) ∧
  (∀ i, Q.cut ≤ i → i < Q.s →
    Q.det (i+1) = Q.det i * Q.T.ν (i+1) ^ (Q.rank (i+1) - Q.rank i)) ∧
  (∀ A, Saturated X Q A → A ≠ ⊥ → Q.T.ν 1 ≤ X.nd A)

/-- [1, Corollary 11.4(a) and Lemma 11.5(c)].
At any break, a saturated line outside the term has normalized
determinant at least the next slope. -/
def LineBound (c : ℕ) : Prop :=
  ∀ i, i < Q.s → ∀ A, Line X Q c A → ¬ A ≤ Q.T.F i → Q.T.ν (i+1) ≤ X.nd A

variable [FiniteDimensional ℝ H]

theorem rk_bot : rk (⊥ : Submodule ℤ H) = 0 := by
  have hs : realSpan (⊥ : Submodule ℤ H) = ⊥ := by simp [realSpan]
  rw [rk, hs, finrank_bot]

theorem line_ne {A : Submodule ℤ H} (hc : 3 ≤ c) (h : Line X Q c A) : A ≠ ⊥ := by
  intro he
  have hp := CycG.two_le_totient c hc
  have hr := h.2
  rw [he, rk_bot] at hr
  omega

theorem line_eq {A B : Submodule ℤ H} (ha : Line X Q c A) (hb : Line X Q c B)
    (h : A ≤ B) : A = B := by
  have hsub : (A : Set H) ⊆ (B : Set H) := h
  have he : realSpan A = realSpan B :=
    Submodule.eq_of_le_of_finrank_eq (Submodule.span_mono hsub) (ha.2.trans hb.2.symm)
  refine le_antisymm h fun x hx => ha.1.2.2 x (hb.1.1 hx) ?_
  rw [he]
  exact Submodule.subset_span hx

theorem saturated_term (g : Q.T.Good) (ht : Q.T.F Q.s = X.M)
    (ha : ∀ i, (Q.T.F i).map Q.act = Q.T.F i) {i : ℕ} (hi : i ≤ Q.s) :
    Saturated X Q (Q.T.F i) := by
  refine ⟨(g.mono_le hi).trans ht.le, ha i, ?_⟩
  intro x hx hs
  rw [← ht] at hx
  suffices ∀ j, i ≤ j → j ≤ Q.s → x ∈ Q.T.F j → x ∈ Q.T.F i from
    this Q.s hi le_rfl hx
  intro j hij
  induction hij with
  | refl => exact fun _ h => h
  | @step j hij ih =>
    intro hj hm
    apply ih (by omega)
    have hsub : (Q.T.F i : Set H) ⊆ (Q.T.F j : Set H) := g.mono_le hij
    have hsp : x ∈ Q.T.span j := Submodule.span_mono (R := ℝ) hsub hs
    exact g.primitive (j+1) (by omega) hj x hm hsp

/-- The arithmetic of ranks and determinants over the entire chain. -/
structure Chain (c : ℕ) : Prop where
  good : Q.T.Good
  sat : ∀ i, i ≤ Q.s → Saturated X Q (Q.T.F i)
  zero : Q.rank 0 = 0
  unitDet : Q.det 0 = 1
  top : Q.rank Q.s = 2 * c.totient
  jump : ∀ i, i < Q.s → Q.rank i + c.totient ≤ Q.rank (i+1)
  mul : ∀ i, i < Q.s →
    Q.det (i+1) = Q.det i * Q.T.ν (i+1) ^ (Q.rank (i+1) - Q.rank i)

theorem chain_of_run (R : Run E H c k) (hx : RankTwo X (R.Q R.t) c)
    (p : Profile X (R.Q R.t) c) (h : N1 R) (u : N2 R) (e : E1 R) (b : E23 R) :
    Chain X (R.Q R.t) c := by
  let q := R.Q R.t
  obtain ⟨g, _, _, _, hcan, hmap, _⟩ := h.2.2 R.t le_rfl
  have ha : ∀ i, (q.T.F i).map q.act = q.T.F i :=
    congrFun (u R.t le_rfl _ _ hmap hcan)
  obtain ⟨h0, hd, he, _⟩ := e R.t le_rfl
  obtain ⟨ht, hr, hinc, hdiv, _, hmul, _⟩ := p
  have hdvd : ∀ i, i ≤ q.s → c.totient ∣ q.rank i := by
    intro i hi
    by_cases hc : i = q.cut
    · subst i
      have hh := (b R.t le_rfl (stable R h u R.t le_rfl)).2
      rw [R.chain.top] at hh
      change c.totient ∣ (R.Q R.t).rank (R.Q R.t).cut
      rcases hh with ⟨hr', _⟩ | ⟨hr', _⟩ <;> rw [hr'] <;> exact dvd_mul_left _ _
    exact hdiv i hi hc (ha i)
  refine ⟨g, fun i hi => saturated_term X q g ht ha hi, h0, hd, ?_, ?_, ?_⟩
  · rw [hr _ le_rfl, ht, hx.1]
  · intro i hi
    have hh := hinc i hi
    have hd' := Nat.le_of_dvd (Nat.sub_pos_of_lt hh)
      (Nat.dvd_sub (hdvd (i+1) hi) (hdvd i hi.le))
    omega
  · intro i hi
    rcases lt_or_ge i q.cut with hl | hl
    · exact (he i hl).2
    · exact hmul i hl hi

theorem shape (hc : 3 ≤ c) (a : Chain X Q c) :
    Q.s = 1 ∨ (Q.s = 2 ∧ Q.rank 1 = c.totient) := by
  have hn := CycG.two_le_totient c hc
  have h0 := a.zero
  have ht := a.top
  have bound : ∀ i, i ≤ Q.s → Q.rank i ≤ Q.rank Q.s := by
    intro i hi
    induction hi using Nat.decreasingInduction with
    | self => exact le_rfl
    | of_succ j hj ih =>
      have h := a.jump j hj
      omega
  by_cases hs : Q.s = 0
  · rw [hs] at ht
    omega
  have h1 : Q.rank 0 + c.totient ≤ Q.rank 1 := a.jump 0 (by omega)
  by_cases he : Q.s = 1
  · exact Or.inl he
  have h2 : Q.rank 1 + c.totient ≤ Q.rank 2 := a.jump 1 (by omega)
  have hle := bound 2 (by omega)
  have hs2 : Q.s = 2 := by
    by_contra hn2
    have h3 : Q.rank 2 + c.totient ≤ Q.rank 3 := a.jump 2 (by omega)
    have := bound 3 (by omega)
    omega
  exact Or.inr ⟨hs2, by omega⟩

theorem first_nd (hc : 3 ≤ c) (p : Profile X Q c) (a : Chain X Q c) :
    X.nd (Q.T.F 1) = Q.T.ν 1 := by
  have hs : 1 ≤ Q.s := by have := shape X Q hc a; omega
  have hr : Q.rank 1 ≠ 0 := by
    have h1 : Q.rank 0 + c.totient ≤ Q.rank 1 := a.jump 0 hs
    have := CycG.two_le_totient c hc
    omega
  obtain ⟨hv, hx, hd⟩ := p.2.2.2.2.1 1 le_rfl hs
  have h1 := a.mul 0 hs
  rw [a.zero, a.unitDet, Nat.sub_zero, one_mul] at h1
  have he := hd.symm.trans h1
  exact le_antisymm (le_of_pow_le_pow_left₀ hr hv.le he.le)
    (le_of_pow_le_pow_left₀ hr hx.le he.ge)

theorem gap (hc : 3 ≤ c) (p : Profile X Q c) (a : Chain X Q c)
    (hs : Q.s = 2) (hr : Q.rank 1 = c.totient) :
    Q.T.ν 1 < X.nd X.M ∧ X.nd X.M < Q.T.ν 2 := by
  have hn : 0 < c.totient := Nat.totient_pos.mpr (by omega)
  have ht := a.top
  rw [hs] at ht
  have hf : Q.T.F 2 = X.M := (congrArg Q.T.F hs.symm).trans p.1
  obtain ⟨h1, _, hd1⟩ := p.2.2.2.2.1 1 le_rfl (by omega)
  obtain ⟨h2, hm, hd2⟩ := p.2.2.2.2.1 2 (by decide) (by omega)
  rw [hf] at hm hd2
  rw [first_nd X Q hc p a, hr] at hd1
  have eq := a.mul 1 (by omega)
  change Q.det 2 = Q.det 1 * Q.T.ν 2 ^ (Q.rank 2 - Q.rank 1) at eq
  rw [hd2, hd1, ht, hr, show 2*c.totient - c.totient = c.totient by omega,
    ← mul_pow, pow_mul] at eq
  have prod : X.nd X.M ^ 2 = Q.T.ν 1 * Q.T.ν 2 :=
    le_antisymm (le_of_pow_le_pow_left₀ hn.ne' (mul_pos h1 h2).le eq.le)
      (le_of_pow_le_pow_left₀ hn.ne' (sq_nonneg _) eq.ge)
  have hlt : Q.T.ν 1 < Q.T.ν 2 := a.good.increasing 1 le_rfl (by omega)
  constructor
  · apply lt_of_pow_lt_pow_left₀ 2 hm.le
    rw [prod, sq]
    exact mul_lt_mul_of_pos_left hlt h1
  · apply lt_of_pow_lt_pow_left₀ 2 h2.le
    rw [prod, sq]
    exact mul_lt_mul_of_pos_right hlt h2

end U12R
