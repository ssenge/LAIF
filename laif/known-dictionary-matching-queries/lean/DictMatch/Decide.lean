import DictMatch.Parts

/-!
# The block decision from `M`, `λ`, `ρ`, `α*`, `β*` (Theorem 1, step 5)

`DecBlock` uses no access to the text: only the dictionary, the common part `M`, the breaks `λ`, `ρ` and the longest
left and right parts. `block_decide_iff` shows that it holds iff a pattern of the dictionary occurs at some start of
the block. `leftParts_card_le` and `rightParts_card_le` give the bound `k ≤ d` on the number of parts used by
Lemma 2.
-/

namespace DictMatch

open KnownPattern Classical

variable {α : Type*} [Inhabited α]

/-- The left parts `y[0, ℓ_y)` with `ℓ_y > 0`, over the patterns `y` with `Δ_y` not empty. -/
noncomputable def leftParts (m n b : ℕ) (D : Finset (Fin m → α)) (M : List α) : Finset (List α) :=
  (D.filter fun y => (deltaSet m n b y M).Nonempty ∧ 0 < (runOf m n b y M).1).image
    fun y => (List.ofFn y).take (runOf m n b y M).1

/-- The right parts `y[r_y, m)` with `r_y < m`, over the patterns `y` with `Δ_y` not empty. -/
noncomputable def rightParts (m n b : ℕ) (D : Finset (Fin m → α)) (M : List α) : Finset (List α) :=
  (D.filter fun y => (deltaSet m n b y M).Nonempty ∧ (runOf m n b y M).2 < m).image
    fun y => (List.ofFn y).drop (runOf m n b y M).2

theorem leftParts_card_le (m n b : ℕ) (D : Finset (Fin m → α)) (M : List α) :
    (leftParts m n b D M).card ≤ D.card :=
  (Finset.card_image_le).trans (Finset.card_filter_le _ _)

theorem rightParts_card_le (m n b : ℕ) (D : Finset (Fin m → α)) (M : List α) :
    (rightParts m n b D M).card ≤ D.card :=
  (Finset.card_image_le).trans (Finset.card_filter_le _ _)

/-- Left condition with the part checked against `α*`. -/
def LeftOKp (lam : Option ℕ) (t ℓ : ℕ) (p αs : List α) : Prop :=
  (0 < ℓ ∧ lam = some (t + ℓ - 1) ∧ p <:+ αs) ∨ (ℓ = 0 ∧ (lam = none ∨ ∃ l, lam = some l ∧ l < t))

/-- Right condition with the part checked against `β*`. -/
def RightOKp (rho : Option ℕ) (t r m : ℕ) (p βs : List α) : Prop :=
  (r < m ∧ rho = some (t + r) ∧ p <+: βs) ∨ (r = m ∧ (rho = none ∨ ∃ p', rho = some p' ∧ t + m ≤ p'))

/-- The decision of a block, from `M`, `λ`, `ρ`, `α*`, `β*` and the known dictionary only. -/
def DecBlock (m n b : ℕ) (D : Finset (Fin m → α)) (M : List α) (lam rho : Option ℕ) (αs βs : List α) : Prop :=
  ∃ y ∈ D, ∃ δ ∈ deltaSet m n b y M,
    LeftOKp lam (blockS m b - δ) (runOf m n b y M).1 ((List.ofFn y).take (runOf m n b y M).1) αs ∧
    RightOKp rho (blockS m b - δ) (runOf m n b y M).2 m ((List.ofFn y).drop (runOf m n b y M).2) βs

theorem pat_getElem? {m : ℕ} (y : Fin m → α) {k : ℕ} (hk : k < m) : (List.ofFn y)[k]? = some (pat y k) := by
  simp [List.getElem?_ofFn, hk, pat]

theorem wnd_eq_of_getD {f g : ℕ → α} {δ s L : ℕ} (h : ∀ k < L, f (δ + k) = g (s + k)) :
    wnd f δ L = wnd g s L := by
  apply List.ext_getElem?
  intro k
  by_cases hk : k < L
  · rw [wnd_getElem? _ _ _ _ hk, wnd_getElem? _ _ _ _ hk, h k hk]
  · rw [List.getElem?_eq_none (by simp [wnd]; omega), List.getElem?_eq_none (by simp [wnd]; omega)]

/-- A pattern and an offset that pass the decision give an occurrence at `s - δ`. -/
theorem dec_occ_at {x : ℕ → α} {m n b : ℕ} (D : Finset (Fin m → α)) (hm : 1 ≤ m) (hbn : b + m ≤ n)
    {M : List α} (hM : M = wnd x (blockS m b) (blockL m)) {lam rho : Option ℕ} {αs βs : List α}
    (hlam : IsLam x (lp M) (blockS m b) m lam) (hrho : IsRho x (lp M) (blockS m b) (blockL m) m n rho)
    (hα : ∀ l, lam = some l → IsLongestEnding x l (leftParts m n b D M) αs)
    (hβ : ∀ r, rho = some r → IsLongestStarting x n r (rightParts m n b D M) βs)
    {y : Fin m → α} (hy : y ∈ D) {δ : ℕ} (hδ : δ ∈ deltaSet m n b y M)
    (hleft : LeftOKp lam (blockS m b - δ) (runOf m n b y M).1 ((List.ofFn y).take (runOf m n b y M).1) αs)
    (hright : RightOKp rho (blockS m b - δ) (runOf m n b y M).2 m ((List.ofFn y).drop (runOf m n b y M).2) βs) :
    OccAt x (pat y) m (blockS m b - δ) := by
  obtain ⟨hW1, hLw, hL1, hwL, h3w⟩ := blockW_facts hm
  have hMlen : M.length = blockL m := by rw [hM, wnd_length]
  have hq := lp_spec M
  have hqL : lp M ≤ blockL m := by have := lp_le M (by omega); omega
  have hxM : HasPeriod x (blockS m b) (blockS m b + blockL m) (lp M) := by
    rw [← listPeriod_wnd, ← hM]; exact hq.2.1
  have hs : blockS m b = b + blockW m - 1 := rfl
  have hδ' := hδ
  rw [mem_deltaSet] at hδ'
  obtain ⟨hδw, hδn, hδeq⟩ := hδ'
  have hrun := run_contains hm hMlen hδ
  set ℓ := (runOf m n b y M).1 with hℓ
  set r := (runOf m n b y M).2 with hr
  have hrm : r ≤ m := hrun.2.2.1
  have hℓδ : ℓ ≤ δ := hrun.1
  have hδr : δ + blockL m ≤ r := by rw [← hMlen]; exact hrun.2.1
  have hne : (deltaSet m n b y M).Nonempty := ⟨δ, hδ⟩
  have hwin : ∀ k < blockL m, x (blockS m b + k) = pat y (δ + k) := by
    intro k hk
    have := winEq_get hδeq (k := k) (by omega)
    rw [this, hM]
    simp [wnd, List.getD_eq_getElem?_getD, hk]
  have hL : LeftOK x (pat y) lam (blockS m b - δ) ℓ := by
    rcases hleft with ⟨hℓ0, hlam', hsuf⟩ | ⟨h0, h1⟩
    · left
      refine ⟨hℓ0, hlam', ?_⟩
      have hmem : (List.ofFn y).take ℓ ∈ leftParts m n b D M := by
        unfold leftParts
        exact Finset.mem_image.2 ⟨y, Finset.mem_filter.2 ⟨hy, hne, hℓ0⟩, rfl⟩
      have hlen : ((List.ofFn y).take ℓ).length = ℓ := by simp; omega
      have hends := (ends_iff_suffix (hα _ hlam') hmem (by
        intro h0; rw [h0] at hlen; simp at hlen; omega)).2 hsuf
      intro k hk
      have e := hends.2 k (by omega)
      rw [List.getElem?_take_of_lt hk, pat_getElem? y (by omega)] at e
      have e2 : blockS m b - δ + ℓ - 1 + 1 - ((List.ofFn y).take ℓ).length + k = blockS m b - δ + k := by
        rw [hlen]; omega
      rw [e2] at e
      exact (Option.some.inj e).symm
    · right; exact ⟨h0, h1⟩
  have hR : RightOK x (pat y) rho (blockS m b - δ) r m := by
    rcases hright with ⟨hrl, hrho', hpre⟩ | ⟨h0, h1⟩
    · left
      refine ⟨hrl, hrho', ?_⟩
      have hmem : (List.ofFn y).drop r ∈ rightParts m n b D M := by
        unfold rightParts
        exact Finset.mem_image.2 ⟨y, Finset.mem_filter.2 ⟨hy, hne, hrl⟩, rfl⟩
      have hlen : ((List.ofFn y).drop r).length = m - r := by simp
      have hsts := (starts_iff_prefix (hβ _ hrho') hmem (by
        intro h0; rw [h0] at hlen; simp at hlen; omega)).2 hpre
      intro k h1 h2
      have e := hsts.2 (k - r) (by omega)
      rw [List.getElem?_drop, show r + (k - r) = k by omega, pat_getElem? y h2] at e
      have e2 : blockS m b - δ + r + (k - r) = blockS m b - δ + k := by omega
      rw [e2] at e
      exact (Option.some.inj e).symm
    · right; exact ⟨h0, h1⟩
  exact (lemma1 hLw hL1 hδw (by omega) hδn (by omega) hqL hxM hwin
    (run_contains hm hMlen hδ |> fun h => by rw [hMlen] at h; exact h) hlam hrho).2 ⟨hL, hR⟩

/-- **Correctness of the block decision** (Lemma 1 with the remark on `α*`, `β*`). -/
theorem block_decide_iff {x : ℕ → α} {m n b : ℕ} (D : Finset (Fin m → α)) (hm : 1 ≤ m) (hbn : b + m ≤ n)
    {M : List α} (hM : M = wnd x (blockS m b) (blockL m)) {lam rho : Option ℕ} {αs βs : List α}
    (hlam : IsLam x (lp M) (blockS m b) m lam) (hrho : IsRho x (lp M) (blockS m b) (blockL m) m n rho)
    (hα : ∀ l, lam = some l → IsLongestEnding x l (leftParts m n b D M) αs)
    (hβ : ∀ r, rho = some r → IsLongestStarting x n r (rightParts m n b D M) βs) :
    DecBlock m n b D M lam rho αs βs ↔
      ∃ t, b ≤ t ∧ t < b + blockW m ∧ t + m ≤ n ∧ ∃ y ∈ D, OccAt x (pat y) m t := by
  obtain ⟨hW1, hLw, hL1, hwL, h3w⟩ := blockW_facts hm
  have hMlen : M.length = blockL m := by rw [hM, wnd_length]
  have hq := lp_spec M
  have hqL : lp M ≤ blockL m := by have := lp_le M (by omega); omega
  have hxM : HasPeriod x (blockS m b) (blockS m b + blockL m) (lp M) := by
    rw [← listPeriod_wnd, ← hM]; exact hq.2.1
  have hs : blockS m b = b + blockW m - 1 := rfl
  constructor
  · rintro ⟨y, hy, δ, hδ, hleft, hright⟩
    have hδ' := hδ
    rw [mem_deltaSet] at hδ'
    obtain ⟨hδw, hδn, hδeq⟩ := hδ'
    exact ⟨blockS m b - δ, by omega, by omega, hδn, y, hy,
      dec_occ_at D hm hbn hM hlam hrho hα hβ hy hδ hleft hright⟩
  · rintro ⟨t, hbt, htb, htn, y, hy, hocc⟩
    set δ := blockS m b - t with hδdef
    have hδw : δ < blockW m := by omega
    have hwinEq : WinEq y M δ := by
      unfold WinEq
      rw [hMlen, hM]
      apply wnd_eq_of_getD
      intro k hk
      have := hocc (δ + k) (by omega)
      have e : t + (δ + k) = blockS m b + k := by omega
      rw [e] at this
      exact this.symm
    have hδ : δ ∈ deltaSet m n b y M := mem_deltaSet.2 ⟨hδw, by omega, hwinEq⟩
    have hne : (deltaSet m n b y M).Nonempty := ⟨δ, hδ⟩
    have hrun := run_contains hm hMlen hδ
    set ℓ := (runOf m n b y M).1 with hℓ
    set r := (runOf m n b y M).2 with hr
    have hwin : ∀ k < blockL m, x (blockS m b + k) = pat y (δ + k) := by
      intro k hk
      have := hocc (δ + k) (by omega)
      have e : t + (δ + k) = blockS m b + k := by omega
      rw [e] at this
      exact this
    have hrun' : IsMaxRun (pat y) (lp M) m δ (δ + blockL m) ℓ r := by rw [← hMlen]; exact hrun
    have hiff := lemma1 hLw hL1 hδw (by omega) htn (by omega) hqL hxM hwin hrun' hlam hrho
    have ⟨hL, hR⟩ := hiff.1 hocc
    have e : blockS m b - δ = t := by omega
    refine ⟨y, hy, δ, hδ, ?_, ?_⟩
    · rw [e]
      rcases hL with ⟨hℓ0, hlam', hxy⟩ | ⟨h0, h1⟩
      · left
        refine ⟨hℓ0, hlam', ?_⟩
        have hmem : (List.ofFn y).take ℓ ∈ leftParts m n b D M := by
          unfold leftParts
          exact Finset.mem_image.2 ⟨y, Finset.mem_filter.2 ⟨hy, hne, hℓ0⟩, rfl⟩
        have hlen : ((List.ofFn y).take ℓ).length = ℓ := by
          have : ℓ ≤ m := by have := hrun.1; have := hrun.2.1; have := hrun.2.2.1; omega
          simp; omega
        refine (ends_iff_suffix (hα _ hlam') hmem (by
          intro h0; rw [h0] at hlen; simp at hlen; omega)).1 ⟨by omega, fun k hk => ?_⟩
        rw [hlen] at hk
        rw [List.getElem?_take_of_lt hk, pat_getElem? y (by
          have : ℓ ≤ m := by have := hrun.1; have := hrun.2.1; have := hrun.2.2.1; omega
          omega)]
        have e2 : t + ℓ - 1 + 1 - ((List.ofFn y).take ℓ).length + k = t + k := by rw [hlen]; omega
        rw [e2, hxy k hk]
      · right; exact ⟨h0, h1⟩
    · rw [e]
      rcases hR with ⟨hrl, hrho', hxy⟩ | ⟨h0, h1⟩
      · left
        refine ⟨hrl, hrho', ?_⟩
        have hmem : (List.ofFn y).drop r ∈ rightParts m n b D M := by
          unfold rightParts
          exact Finset.mem_image.2 ⟨y, Finset.mem_filter.2 ⟨hy, hne, hrl⟩, rfl⟩
        have hlen : ((List.ofFn y).drop r).length = m - r := by simp
        refine (starts_iff_prefix (hβ _ hrho') hmem (by
          intro h0; rw [h0] at hlen; simp at hlen; omega)).1 ⟨by rw [hlen]; omega, fun k hk => ?_⟩
        rw [hlen] at hk
        have hh := hxy (r + k) (by omega) (by omega)
        rw [List.getElem?_drop, pat_getElem? y (by omega), add_assoc, hh]
      · right; exact ⟨h0, h1⟩

end DictMatch
