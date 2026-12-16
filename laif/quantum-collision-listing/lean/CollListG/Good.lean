import CollListG.Model

/-!
# Good answers

An answer is good if it has the property the analysis uses: levels return sound extractions, the test passes
only when the marked fraction is at most `2η` and fails only when it exceeds `η`, the Grover searches return all
preimages, the certification returns nothing only when no class is left, and a scan returns the classes. Every
answer is good except with a small probability, which gives the union bound of the correctness theorem.
-/

namespace CollListG

open QueryModel QueryModel.Prog CollList CollListMain
open scoped ENNReal

variable {α β : Type} [DecidableEq α] [DecidableEq β]

/-- An extraction `X` for the domain `D` and subsets of size `s`: a subset of `D` with at most `s` elements,
every element of which shares its value with another element of `X`. -/
def Sound (f : α → β) (D : Finset α) (s : ℕ) (X : Finset α) : Prop :=
  X ⊆ D ∧ Admissible f X ∧ X.card ≤ s

/-- The conditions under which the certification is reliable: subsets of size `s ≥ 2` of the current
domain, at most `N` elements, marked fraction at most `1/2`, and a level `i` with `8 N < s 2^i`. -/
def CertApp (f : α → β) (N : ℕ) (D : Finset α) (s i : ℕ) : Prop :=
  2 ≤ s ∧ s ≤ D.card ∧ D.card ≤ N ∧ (8 * N : ℝ) < s * 2 ^ i ∧ markedFrac f D s ≤ 1 / 2

/-- Good answers to the queries. -/
def goodG (f : α → β) (N : ℕ) (rr : ℕ → ℕ) : (q : GQ α β) → GR α β q → Prop
  | .lvl q, r => ∀ X, (r : Option (Finset α)) = some X → Sound f q.D q.s X
  | .test D i, r => ((r : Bool) = true → markedFrac f D (rr i) ≤ 2 * (1 / 1500)) ∧
      ((r : Bool) = false → 1 / 1500 < markedFrac f D (rr i))
  | .setup _ _, _ => True
  | .grover D U, T => (T : Finset (β × Finset α)) = groverAns D f U
  | .cert D s i, r => (∀ X, (r : Option (Finset α)) = some X → Sound f D s X) ∧
      ((r : Option (Finset α)) = none → (classes D f).card = 0 ∨ ¬ CertApp f N D s i)
  | .read D, T => (T : Finset (β × Finset α)) = table D f

/-- Soundness of the levels of the search: a level that returns an extraction returns one that is sound,
the vertex measured after a successful check being marked [1, Section 4]. -/
def LevelSound (f : α → β) (aL : LQ α → PMF (Option (Finset α))) : Prop :=
  ∀ q X, aL q (some X) ≠ 0 → Sound f q.D q.s X

/-- Boyer, Brassard, Høyer and Tapp [6]: the search for all preimages of the values of `U` in `D` returns
them all, except with probability at most `δ`. -/
def GroverSpec (f : α → β) (aG : Finset α → Finset β → PMF (Finset (β × Finset α))) (δ : ℝ≥0∞) : Prop :=
  ∀ D U, (aG D U).toOuterMeasure {T | T ≠ groverAns D f U} ≤ δ

theorem certLaw_none (a : PMF (Option (Finset α))) (n : ℕ) : certLaw a n none = a none ^ n := by
  induction n with
  | zero => simp [certLaw]
  | succ n ih =>
    simp only [certLaw, PMF.bind_apply]
    rw [tsum_eq_single none]
    · simp [ih, pow_succ, mul_comm]
    · intro o ho
      cases o with
      | none => exact absurd rfl ho
      | some X => simp

theorem certLaw_some (a : PMF (Option (Finset α))) (n : ℕ) (X : Finset α) (h : certLaw a n (some X) ≠ 0) :
    a (some X) ≠ 0 := by
  induction n with
  | zero => simp [certLaw] at h
  | succ n ih =>
    simp only [certLaw, PMF.bind_apply] at h
    by_contra hc
    apply h
    refine ENNReal.tsum_eq_zero.2 fun o => ?_
    cases o with
    | none =>
      by_cases h0 : certLaw a n (some X) = 0
      · simp [h0]
      · exact absurd hc (ih h0)
    | some Y =>
      by_cases hXY : Y = X
      · subst hXY; simp [hc]
      · have hne : ¬ X = Y := fun h => hXY h.symm
        simp [PMF.pure_apply, hne]

/-- A level of a reliable certification returns nothing with probability at most `2/3`. -/
theorem lvl_none_le {f : α → β} {aL : LQ α → PMF (Option (Finset α))} (hph : PhaseSearchSpec f aL)
    {N : ℕ} {D : Finset α} {s i : ℕ} (hL : 1 ≤ (classes D f).card) (h : CertApp f N D s i) :
    aL ⟨D, s, i⟩ none ≤ 2 / 3 := by
  obtain ⟨hs2, hsD, hDN, hi, hε1⟩ := h
  have hl2 := lemma2 (f := f) hs2 hsD hL
  have hq := pairProb_ge hs2 hsD
  have hs : (2 : ℝ) ≤ s := by exact_mod_cast hs2
  have hN : (s : ℝ) ≤ N := by exact_mod_cast hsD.trans hDN
  have hD0 : (0 : ℝ) < D.card := by exact_mod_cast (by omega : 0 < D.card)
  have hN0 : (0 : ℝ) < N := by linarith
  set ε := markedFrac f D s with hε
  have hqq : (s : ℝ) ^ 2 / (2 * N ^ 2) ≤ pairProb D.card s := by
    refine le_trans ?_ hq
    have hDN' : (D.card : ℝ) ≤ N := by exact_mod_cast hDN
    gcongr
  have hLq : (s : ℝ) ^ 2 / (2 * N ^ 2) ≤ ((classes D f).card : ℝ) * pairProb D.card s := by
    have : (1 : ℝ) ≤ (classes D f).card := by exact_mod_cast hL
    have hp0 : 0 ≤ pairProb D.card s := le_trans (by positivity) hq
    nlinarith
  have hsmall : (s : ℝ) ^ 2 / (2 * N ^ 2) ≤ 1 := by
    rw [div_le_one (by positivity)]
    nlinarith
  have hmin : (s : ℝ) ^ 2 / (2 * N ^ 2) ≤ min 1 (((classes D f).card : ℝ) * pairProb D.card s) :=
    le_min hsmall hLq
  have hεlow : (s : ℝ) ^ 2 / (4 * N ^ 2) ≤ ε := by
    have : min 1 (((classes D f).card : ℝ) * pairProb D.card s) / 2 ≤ ε := hl2
    have h2 : (s : ℝ) ^ 2 / (2 * N ^ 2) / 2 ≤ min 1 (((classes D f).card : ℝ) * pairProb D.card s) / 2 :=
      div_le_div_of_nonneg_right hmin (by norm_num)
    refine le_trans (le_of_eq ?_) (h2.trans this)
    field_simp
    ring
  have hε0 : 0 < ε := lt_of_lt_of_le (by positivity) hεlow
  have hsq : (s : ℝ) / (2 * N) ≤ Real.sqrt ε := by
    apply Real.le_sqrt_of_sq_le
    rw [div_pow, mul_pow]
    refine le_trans (le_of_eq ?_) hεlow
    field_simp
    ring
  have hθ : Real.sqrt ε ≤ Real.arcsin (Real.sqrt ε) := by
    have hpos := Real.arcsin_pos.2 (Real.sqrt_pos.2 hε0)
    have := Real.sin_le hpos.le
    rwa [Real.sin_arcsin (by linarith [Real.sqrt_nonneg ε]) (by rw [Real.sqrt_le_one]; linarith)] at this
  refine hph D s i hε0 hε1 ?_
  have h2i : (1 / 2 : ℝ) ^ i = 1 / 2 ^ i := by rw [one_div_pow]
  rw [h2i]
  have hpow : (0 : ℝ) < 2 ^ i := by positivity
  have h1 : 1 / (2 : ℝ) ^ i < (s : ℝ) / (8 * N) := by
    rw [div_lt_div_iff₀ hpow (by positivity)]
    nlinarith
  have h3 : (s : ℝ) / (8 * N) = (s : ℝ) / (2 * N) / 4 := by field_simp; ring
  have h4 := hsq.trans hθ
  rw [h3] at h1
  linarith

theorem test_bad_le {ε : ℝ} {mT : ℕ} {δ : ℝ≥0∞} (hT : ENNReal.ofReal (Real.exp (-(mT : ℝ) / 24000)) ≤ δ) :
    (testLaw ε mT).toOuterMeasure
      {r : Bool | ¬ ((r = true → ε ≤ 2 * (1 / 1500)) ∧ (r = false → 1 / 1500 < ε))} ≤ δ := by
  by_cases h1 : ε ≤ 1 / 1500
  · refine le_trans (PMF.toOuterMeasure_mono _ (t := {false}) ?_) ((test_fail_prob h1 mT).trans hT)
    intro r hr
    have hr := hr.1
    cases r
    · rfl
    · exfalso; apply hr
      exact ⟨fun _ => by linarith, fun h => absurd h (by decide)⟩
  · by_cases h2 : 1 / 750 < ε
    · refine le_trans (PMF.toOuterMeasure_mono _ (t := {true}) ?_) ((test_pass_prob h2 mT).trans hT)
      intro r hr
      have hr := hr.1
      cases r
      · exfalso; apply hr
        exact ⟨fun h => absurd h (by decide), fun _ => by linarith⟩
      · rfl
    · have hempty : {r : Bool | ¬ ((r = true → ε ≤ 2 * (1 / 1500)) ∧ (r = false → 1 / 1500 < ε))} = ∅ := by
        ext r
        cases r
        · simp only [Set.mem_ofPred_eq]
          constructor
          · intro h; exfalso; apply h; exact ⟨fun h => absurd h (by decide), fun _ => by linarith⟩
          · intro h; exact h.elim
        · simp only [Set.mem_ofPred_eq]
          constructor
          · intro h; exfalso; apply h; exact ⟨fun _ => by linarith, fun h => absurd h (by decide)⟩
          · intro h; exact h.elim
      rw [hempty, PMF.toOuterMeasure_apply]
      simp

theorem goodAnswers_ansG {f : α → β} {aL : LQ α → PMF (Option (Finset α))}
    {aG : Finset α → Finset β → PMF (Finset (β × Finset α))} {rr : ℕ → ℕ} {mT mC N : ℕ} {δ : ℝ≥0∞}
    (hlev : LevelSound f aL) (hph : PhaseSearchSpec f aL) (hG : GroverSpec f aG δ)
    (hT : ENNReal.ofReal (Real.exp (-(mT : ℝ) / 24000)) ≤ δ)
    (hC : ENNReal.ofReal ((2 / 3 : ℝ) ^ mC) ≤ δ) :
    GoodAnswers (ansG f aL aG rr mT mC) (goodG f N rr) δ := by
  intro q
  cases q with
  | lvl q =>
    have : (aL q).toOuterMeasure {r | ¬ (∀ X, r = some X → Sound f q.D q.s X)} = 0 := by
      rw [PMF.toOuterMeasure_apply_eq_zero_iff, Set.disjoint_left]
      intro r hr hbad
      apply hbad
      intro X hX
      subst hX
      exact hlev q X ((PMF.mem_support_iff _ _).1 hr)
    exact this.le.trans zero_le
  | test D i => exact test_bad_le hT
  | setup D i =>
    refine le_trans (PMF.toOuterMeasure_mono _ (t := ∅) ?_) (by simp)
    intro r hr
    exact absurd trivial hr.1
  | grover D U => exact hG D U
  | cert D s i =>
    have hsound : ∀ r ∈ (certLaw (aL ⟨D, s, i⟩) mC).support, ∀ X, r = some X → Sound f D s X := by
      intro r hr X hX
      subst hX
      exact hlev ⟨D, s, i⟩ X (certLaw_some _ _ X ((PMF.mem_support_iff _ _).1 hr))
    by_cases hcase : (classes D f).card ≠ 0 ∧ CertApp f N D s i
    · refine le_trans (PMF.toOuterMeasure_mono _ (t := {none}) ?_) ?_
      · intro r hr
        obtain ⟨hbad, hsupp⟩ := hr
        cases r with
        | none => rfl
        | some X =>
          exfalso; apply hbad
          exact ⟨hsound _ hsupp, fun h => by cases h⟩
      · show (certLaw (aL ⟨D, s, i⟩) mC).toOuterMeasure {none} ≤ δ
        rw [PMF.toOuterMeasure_apply_singleton, certLaw_none]
        have h23 := lvl_none_le hph (N := N) (by omega) hcase.2
        refine le_trans (pow_le_pow_left' h23 mC) (le_trans ?_ hC)
        rw [ENNReal.ofReal_pow (by norm_num), ENNReal.ofReal_div_of_pos (by norm_num)]
        simp
    · have : (certLaw (aL ⟨D, s, i⟩) mC).toOuterMeasure
          {r | ¬ goodG f N rr (GQ.cert D s i) r} = 0 := by
        rw [PMF.toOuterMeasure_apply_eq_zero_iff, Set.disjoint_left]
        intro r hr hbad
        apply hbad
        refine ⟨hsound r hr, fun hn => ?_⟩
        by_contra hcon
        push_neg at hcon
        exact hcase ⟨hcon.1 |> fun h => by omega, hcon.2⟩
      exact this.le.trans zero_le
  | read D =>
    refine le_trans (PMF.toOuterMeasure_mono _ (t := ∅) ?_) (by simp)
    intro r hr
    obtain ⟨hbad, hs⟩ := hr
    apply absurd _ hbad
    have h2 : r ∈ (PMF.pure (table D f)).support := hs
    rw [PMF.support_pure] at h2
    exact h2

end CollListG
