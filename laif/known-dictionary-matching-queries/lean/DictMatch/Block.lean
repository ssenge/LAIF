import DictMatch.Lemma1

/-!
# The block decision (README section 1, remark on `α*` and `β*`, step 5 of Theorem 1)

For a block with first start `b`, `s = b + w - 1` and `L = m - w + 1`, the common part is `M = x[s, s + L)`. The
windows `y[δ, δ + L)` that equal `M` define the sets `Δ_y`. The run `[ℓ_y, r_y)` of `y` is taken at the least
element of `Δ_y`; `run_contains` shows that it contains the window at every element of `Δ_y` (Lemma 1 of the
known-pattern problem, `windows_period`). `DecBlock` decides the block from `M`, `λ`, `ρ` and the longest left and
right parts `α*`, `β*`, with no access to the text. `block_decide_iff` shows that it is correct.
-/

namespace DictMatch

open KnownPattern Classical

variable {α : Type*} [Inhabited α]

/-- A pattern of length `m` as a string on `ℕ`. -/
def pat {m : ℕ} (y : Fin m → α) : ℕ → α := fun k => if h : k < m then y ⟨k, h⟩ else default

/-- The window `f[δ, δ + L)` as a list. -/
def wnd (f : ℕ → α) (δ L : ℕ) : List α := (List.range L).map fun k => f (δ + k)

/-- First start of a block `b`: `s = b + w - 1`. -/
def blockS (m b : ℕ) : ℕ := b + blockW m - 1

/-- Length `L = m - w + 1` of the common part. -/
def blockL (m : ℕ) : ℕ := m - blockW m + 1

theorem blockW_facts {m : ℕ} (hm : 1 ≤ m) :
    1 ≤ blockW m ∧ blockL m + blockW m = m + 1 ∧ 1 ≤ blockL m ∧ blockW m ≤ blockL m ∧
      3 * blockW m ≤ m + 3 := by
  unfold blockL blockW
  omega

/-- A positive period `p` of the list `M`. -/
def ListPeriod (M : List α) (p : ℕ) : Prop := ∀ k, k + p < M.length → M[k]? = M[k + p]?

/-- The least positive period of a list. -/
noncomputable def lp (M : List α) : ℕ :=
  Nat.find (⟨M.length + 1, by omega, fun k hk => by omega⟩ : ∃ p, 0 < p ∧ ListPeriod M p)

theorem lp_spec (M : List α) : 0 < lp M ∧ ListPeriod M (lp M) ∧ ∀ p, 0 < p → p < lp M → ¬ ListPeriod M p := by
  have h : ∃ p, 0 < p ∧ ListPeriod M p := ⟨M.length + 1, by omega, fun k hk => by omega⟩
  refine ⟨(Nat.find_spec h).1, (Nat.find_spec h).2, fun p hp hlt hper => ?_⟩
  exact Nat.find_min h hlt ⟨hp, hper⟩

theorem lp_le (M : List α) (hL : 1 ≤ M.length) : lp M ≤ M.length := by
  have h : ∃ p, 0 < p ∧ ListPeriod M p := ⟨M.length + 1, by omega, fun k hk => by omega⟩
  exact Nat.find_min' h ⟨hL, fun k hk => by omega⟩

theorem wnd_length (f : ℕ → α) (δ L : ℕ) : (wnd f δ L).length = L := by simp [wnd]

theorem wnd_getElem? (f : ℕ → α) (δ L k : ℕ) (hk : k < L) : (wnd f δ L)[k]? = some (f (δ + k)) := by
  simp [wnd, hk]

/-- A period of the list of a window is a period of the function on the window. -/
theorem listPeriod_wnd {f : ℕ → α} {δ L p : ℕ} :
    ListPeriod (wnd f δ L) p ↔ HasPeriod f δ (δ + L) p := by
  constructor
  · intro h k h1 h2
    have e := h (k - δ) (by rw [wnd_length]; omega)
    rw [wnd_getElem? _ _ _ _ (by omega), wnd_getElem? _ _ _ _ (by omega)] at e
    have e1 : δ + (k - δ) = k := by omega
    have e2 : δ + (k - δ + p) = k + p := by omega
    rw [e1, e2] at e
    exact Option.some.inj e
  · intro h k hk
    rw [wnd_length] at hk
    rw [wnd_getElem? _ _ _ _ (by omega), wnd_getElem? _ _ _ _ (by omega)]
    have := h (δ + k) (by omega) (by omega)
    rw [this, add_assoc]

/-- The window of `pat y` at `δ` equals the list `M`. -/
def WinEq {m : ℕ} (y : Fin m → α) (M : List α) (δ : ℕ) : Prop := wnd (pat y) δ M.length = M

/-- `Δ_y`: the offsets `δ < w` at which the window of `y` equals `M` and the start `s - δ` fits in the text. -/
noncomputable def deltaSet (m n b : ℕ) (y : Fin m → α) (M : List α) : Finset ℕ :=
  (Finset.range (blockW m)).filter fun δ => blockS m b - δ + m ≤ n ∧ WinEq y M δ

/-- The least element of `Δ_y`. -/
noncomputable def deltaMin (m n b : ℕ) (y : Fin m → α) (M : List α) : ℕ :=
  if h : (deltaSet m n b y M).Nonempty then (deltaSet m n b y M).min' h else 0

/-- The run bounds chosen for an interval `[lo, hi)`. -/
noncomputable def runPair (f : ℕ → α) (q m lo hi : ℕ) : ℕ × ℕ :=
  if h : ∃ ℓ r, IsMaxRun f q m lo hi ℓ r then
    (Classical.choose h, Classical.choose (Classical.choose_spec h))
  else (0, 0)

/-- Existence of a maximal run containing a periodic interval of length at least `q`. -/
theorem exists_maxrun {f : ℕ → α} {q m lo hi : ℕ} (hq : q ≤ hi - lo) (hhi : hi ≤ m) (hlo : lo ≤ hi)
    (hper : HasPeriod f lo hi q) : ∃ ℓ r, IsMaxRun f q m lo hi ℓ r := by
  classical
  let S : Finset (ℕ × ℕ) := ((Finset.range (lo + 1)) ×ˢ (Finset.range (m + 1))).filter
    fun p => p.1 ≤ lo ∧ hi ≤ p.2 ∧ p.2 ≤ m ∧ HasPeriod f p.1 p.2 q
  have hne : S.Nonempty := ⟨(lo, hi), by
    simp only [S, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
    exact ⟨⟨by omega, by omega⟩, le_rfl, le_rfl, hhi, hper⟩⟩
  obtain ⟨⟨ℓ, r⟩, hmem, hmax⟩ := S.exists_max_image (fun p => p.2 - p.1) hne
  simp only [S, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hmem
  obtain ⟨_, hℓ, hr, hrm, hp⟩ := hmem
  refine ⟨ℓ, r, hℓ, hr, hrm, hp, fun hpos => ?_, fun hrlt => ?_⟩
  · intro heq
    have := hmax (ℓ - 1, r) (by
      simp only [S, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
      refine ⟨⟨by omega, by omega⟩, by omega, hr, hrm, ?_⟩
      intro k h1 h2
      by_cases hk : k = ℓ - 1
      · subst hk; exact heq
      · exact hp k (by omega) h2)
    simp only at this
    omega
  · intro heq
    have := hmax (ℓ, r + 1) (by
      simp only [S, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
      refine ⟨⟨by omega, by omega⟩, hℓ, by omega, by omega, ?_⟩
      intro k h1 h2
      by_cases hk : k + q = r
      · have : k = r - q := by omega
        rw [this, show r - q + q = r by omega]; exact heq
      · exact hp k h1 (by omega))
    simp only at this
    omega

theorem runPair_spec {f : ℕ → α} {q m lo hi : ℕ} (hq : q ≤ hi - lo) (hhi : hi ≤ m) (hlo : lo ≤ hi)
    (hper : HasPeriod f lo hi q) :
    IsMaxRun f q m lo hi (runPair f q m lo hi).1 (runPair f q m lo hi).2 := by
  have h := exists_maxrun hq hhi hlo hper
  unfold runPair
  rw [dif_pos h]
  exact Classical.choose_spec (Classical.choose_spec h)


/-- The run `[ℓ_y, r_y)` of `y`, taken at the least element of `Δ_y`. -/
noncomputable def runOf (m n b : ℕ) (y : Fin m → α) (M : List α) : ℕ × ℕ :=
  runPair (pat y) (lp M) m (deltaMin m n b y M) (deltaMin m n b y M + M.length)

theorem deltaMin_mem {m n b : ℕ} {y : Fin m → α} {M : List α} (h : (deltaSet m n b y M).Nonempty) :
    deltaMin m n b y M ∈ deltaSet m n b y M := by
  unfold deltaMin; rw [dif_pos h]; exact Finset.min'_mem _ _

theorem deltaMin_le {m n b δ : ℕ} {y : Fin m → α} {M : List α} (h : δ ∈ deltaSet m n b y M) :
    deltaMin m n b y M ≤ δ := by
  unfold deltaMin; rw [dif_pos ⟨δ, h⟩]; exact Finset.min'_le _ _ h

theorem mem_deltaSet {m n b δ : ℕ} {y : Fin m → α} {M : List α} :
    δ ∈ deltaSet m n b y M ↔ δ < blockW m ∧ blockS m b - δ + m ≤ n ∧ WinEq y M δ := by
  simp [deltaSet, and_assoc]

theorem winEq_get {m : ℕ} {y : Fin m → α} {M : List α} {δ : ℕ} (h : WinEq y M δ) {k : ℕ} (hk : k < M.length) :
    pat y (δ + k) = M.getD k default := by
  have := wnd_getElem? (pat y) δ M.length k hk
  rw [h] at this
  simp [List.getElem?_eq_getElem hk] at this
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk, this]

/-- The run at the least offset contains the window at every offset of `Δ_y`. -/
theorem run_contains {m n b δ : ℕ} {y : Fin m → α} {M : List α} (hm : 1 ≤ m) (hLM : M.length = blockL m)
    (hδ : δ ∈ deltaSet m n b y M) :
    IsMaxRun (pat y) (lp M) m δ (δ + M.length) (runOf m n b y M).1 (runOf m n b y M).2 := by
  obtain ⟨hW1, hLw, hL1, hwL, h3w⟩ := blockW_facts hm
  have hne : (deltaSet m n b y M).Nonempty := ⟨δ, hδ⟩
  set δ₀ := deltaMin m n b y M with hδ₀
  have h0 := deltaMin_mem hne
  have h0le : δ₀ ≤ δ := deltaMin_le hδ
  rw [mem_deltaSet] at h0 hδ
  obtain ⟨h0w, _, h0eq⟩ := h0
  obtain ⟨hδw, _, hδeq⟩ := hδ
  have hq := lp_spec M
  have hLM' : 1 ≤ M.length := by omega
  have hqL : lp M ≤ M.length := lp_le M hLM'
  have hper0 : HasPeriod (pat y) δ₀ (δ₀ + M.length) (lp M) := by
    rw [← listPeriod_wnd]; rw [h0eq]; exact hq.2.1
  have hmin0 : ∀ p, 0 < p → p < lp M → ¬ HasPeriod (pat y) δ₀ (δ₀ + M.length) p := by
    intro p hp hlt hh
    rw [← listPeriod_wnd, h0eq] at hh
    exact hq.2.2 p hp hlt hh
  have hspec := runPair_spec (f := pat y) (q := lp M) (m := m) (lo := δ₀) (hi := δ₀ + M.length)
    (by omega) (by omega) (by omega) hper0
  change IsMaxRun (pat y) (lp M) m δ₀ (δ₀ + M.length) (runOf m n b y M).1 (runOf m n b y M).2 at hspec
  obtain ⟨hℓ, hr, hrm, hper, hlb, hrb⟩ := hspec
  -- the windows at δ₀ and δ agree
  have hw : ∀ k < M.length, pat y (δ₀ + k) = pat y (δ + k) := by
    intro k hk
    rw [winEq_get h0eq hk, winEq_get hδeq hk]
  have hdq : lp M + (δ - δ₀) ≤ M.length := by
    rcases Nat.eq_zero_or_pos (δ - δ₀) with hd | hd
    · omega
    · have hdper : HasPeriod (pat y) δ₀ (δ₀ + M.length) (δ - δ₀) := by
        intro k h1 h2
        have := hw (k - δ₀) (by omega)
        have e1 : δ₀ + (k - δ₀) = k := by omega
        have e2 : δ + (k - δ₀) = k + (δ - δ₀) := by omega
        rw [e1, e2] at this; exact this
      have : lp M ≤ δ - δ₀ := by
        by_contra hcon
        exact hmin0 _ hd (by omega) hdper
      omega
  have hwp := windows_period (y := pat y) (δ := δ₀) (δ' := δ) (L := M.length) (q := lp M) h0le hw hper0
    hq.1 hmin0 hdq
  have hδr : δ + M.length ≤ (runOf m n b y M).2 := by
    by_contra hcon
    have hrlt : (runOf m n b y M).2 < m := by omega
    have := hrb hrlt
    apply this
    have e := hwp.2 ((runOf m n b y M).2 - lp M) (by omega) (by omega)
    have h4 : (runOf m n b y M).2 - lp M + lp M = (runOf m n b y M).2 := by omega
    rw [h4] at e
    exact e
  exact ⟨by omega, hδr, hrm, hper, hlb, hrb⟩

end DictMatch
