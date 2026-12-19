import Mathlib
import CycA
import U12A1_Defs
import U12Y2_Hyp
import U12Y2_Sub
import U12Y2_Prim
import U12Y2_Chain
import U12Y2_L115

/-!
# Theorem 11(b): module lattices of rank two and the filtration oracle

For a module lattice `M` of rank two, the canonical chain has one or two steps. The output
`rank2Out` of the oracle is `none` exactly when `M` is semistable; otherwise it is the first term,
the unique saturated rank-one submodule of normalized determinant below that of `M`.
-/

open CycA U12A1

namespace U12Y2

/-- The output of the rank-two algorithm: the first term of the oracle's chain if it has two
steps, and `none` otherwise. -/
noncomputable def rank2Out (CF : FiltOracle) (L : EucLat) : Option (Submodule ℤ L.Λ) :=
  open Classical in if (CF L).s = 2 then some ((CF L).X 1) else none

theorem rank2Out_eq_some {CF : FiltOracle} {L : EucLat} {Lx : Submodule ℤ L.Λ}
    (h : rank2Out CF L = some Lx) : (CF L).s = 2 ∧ Lx = (CF L).X 1 := by
  unfold rank2Out at h
  split_ifs at h with hs
  · exact ⟨hs, (Option.some.inj h).symm⟩

theorem rank2Out_eq_none {CF : FiltOracle} {L : EucLat} :
    rank2Out CF L = none ↔ (CF L).s ≠ 2 := by
  unfold rank2Out
  split_ifs with hs <;> simp [hs]

/-- `nd(M)^2 = nd(X) · nd(M/X)` for a sublattice `X` of half the rank. -/
theorem nd_sq_eq (L : EucLat) (V : Submodule ℤ L.Λ) {r : ℕ} (hr : 0 < r)
    (hV : rkL L V = r) (hT : rkL L ⊤ = 2 * r) :
    nd L ⊤ ^ 2 = nd L V * ndQ L V ⊤ := by
  have hrR : (0 : ℝ) < r := by exact_mod_cast hr
  have hD := detSq_pos L ⊤
  have hD1 := detSq_pos L V
  unfold nd ndQ
  rw [hV, hT]
  push_cast
  have e1 : (2 * (2 * (r : ℝ))) ≠ 0 := by positivity
  have e2 : ((2 : ℝ) * r) ≠ 0 := by positivity
  have e3 : ((2 : ℝ) * (2 * r - r)) = 2 * r := by ring
  rw [e3, ← Real.rpow_natCast, ← Real.rpow_mul hD.le, ← Real.mul_rpow hD1.le (div_pos hD hD1).le,
    mul_div_cancel₀ _ hD1.ne']
  congr 1
  push_cast
  field_simp

/-- The canonical chain of a rank-two module lattice has one or two steps; with two steps the
first term has rank `φ(c)` and `nd X₁ < nd M < nd(M/X₁) = nd(M)²/nd(X₁)`. -/
theorem chain_two (hU : CanonUnique) {L : EucLat} {c : ℕ} (M : ModLat L c 2) (hc : 0 < c)
    (C : Chain L) (hC : IsCanonChain L C) :
    (C.s = 1 ∨ C.s = 2) ∧ (C.s = 2 → rkL L (C.X 1) = Nat.totient c ∧
      nd L (C.X 1) < nd L ⊤ ∧ nd L ⊤ < ndQ L (C.X 1) ⊤ ∧
      nd L ⊤ ^ 2 = nd L (C.X 1) * ndQ L (C.X 1) ⊤) := by
  have hφ : 0 < Nat.totient c := Nat.totient_pos.2 hc
  have hrank := chain_rank hU M hc C hC
  have htop : rkL L (C.X C.s) = 2 * Nat.totient c := by
    rw [hC.2.1, rkL_top, M.rank]
  have hs2 : C.s ≤ 2 := by
    have := (hrank C.s le_rfl).2
    rw [htop] at this
    by_contra hcon
    have : 3 * Nat.totient c ≤ C.s * Nat.totient c := Nat.mul_le_mul_right _ (by omega)
    omega
  have hs0 : C.s ≠ 0 := by
    intro h0
    have h1 : rkL L (C.X 0) = 0 := by rw [hC.1]; exact rkL_bot _
    have h2 : rkL L (C.X 0) = rkL L (C.X C.s) := by rw [h0]
    omega
  refine ⟨by omega, fun hs => ?_⟩
  have hX2 : C.X 2 = ⊤ := by have := hC.2.1; rwa [hs] at this
  obtain ⟨hd1, hl1⟩ := hrank 1 (by omega)
  obtain ⟨h1lt, hprim, _⟩ := hC.2.2.1 1 (by omega)
  have hlt : rkL L (C.X 1) < rkL L (C.X 2) := finrank_lt_of_prim hprim h1lt
  have hr2 : rkL L (C.X 2) = 2 * Nat.totient c := by rw [hX2, rkL_top, M.rank]
  have hr1 : rkL L (C.X 1) = Nat.totient c := by
    obtain ⟨a, ha⟩ := hd1
    rw [ha] at hl1 hlt ⊢
    rw [hr2] at hlt
    have h3 : 1 ≤ a := by
      by_contra h; have : a = 0 := by omega
      subst this; simp at hl1; omega
    have h4 : a < 2 := by
      by_contra h
      have := Nat.mul_le_mul_left (Nat.totient c) (show 2 ≤ a by omega)
      omega
    have : a = 1 := by omega
    rw [this, mul_one]
  have hsq := nd_sq_eq L (C.X 1) hφ hr1 (by rw [rkL_top, M.rank])
  have hα : ndQ L (C.X 0) (C.X 1) < ndQ L (C.X 1) (C.X 2) := hC.2.2.2 0 (by omega)
  rw [hC.1, ndQ_bot, hX2] at hα
  have hpos1 := nd_pos L (C.X 1)
  have hposQ := ndQ_pos L (C.X 1) ⊤
  have hposM := nd_pos L ⊤
  refine ⟨hr1, ?_, ?_, hsq⟩
  · nlinarith
  · nlinarith

/-- `X^{≤λ}` for a chain with two steps ([1, Corollary 11.4(a)]). -/
theorem Xle_two {L : EucLat} (C : Chain L) (hs : C.s = 2)
    (hα : ndQ L (C.X 0) (C.X 1) < ndQ L (C.X 1) (C.X 2)) (lam : ℝ) :
    (lam < ndQ L (C.X 0) (C.X 1) → Xle L C lam = C.X 0) ∧
    (ndQ L (C.X 0) (C.X 1) ≤ lam → lam < ndQ L (C.X 1) (C.X 2) → Xle L C lam = C.X 1) := by
  have hle := XleIdx_le L C lam
  have hspec := XleIdx_spec L C lam
  refine ⟨fun h => ?_, fun h1 h2 => ?_⟩
  · unfold Xle
    have : XleIdx L C lam = 0 := by
      by_contra hne
      have h12 : XleIdx L C lam = 1 ∨ XleIdx L C lam = 2 := by omega
      rcases hspec with h0 | h0
      · exact hne h0
      · rcases h12 with h3 | h3
        · rw [h3] at h0; simp at h0; linarith
        · rw [h3] at h0; simp at h0; linarith
    rw [this]
  · unfold Xle
    have hge : 1 ≤ XleIdx L C lam := le_XleIdx L C lam (by omega) (Or.inr (by simpa using h1))
    have hne : XleIdx L C lam ≠ 2 := by
      intro h3
      rcases hspec with h0 | h0
      · omega
      · rw [h3] at h0; simp at h0; linarith
    have : XleIdx L C lam = 1 := by omega
    rw [this]

/-- Theorem 11(b) for a rank-two module lattice relative to the filtration oracle. -/
theorem theorem11b (hU : CanonUnique) (h112 : Cor112aSemi) (h105 : L105Idx)
    {CF : FiltOracle} (hCF : IsCanonFilt CF) {L : EucLat} {c : ℕ} (M : ModLat L c 2)
    (hc : 0 < c) :
    (rank2Out CF L = none ↔ SemistableQ L ⊥ ⊤) ∧
    (SemistableQ L ⊥ ⊤ → ∀ W, Line M W → nd L ⊤ ≤ nd L W) ∧
    (∀ Lx, rank2Out CF L = some Lx → Line M Lx ∧ nd L Lx < nd L ⊤ ∧
      (∀ W, Line M W → nd L W < nd L ⊤ → W = Lx) ∧
      (∀ W, Line M W → nd L W < nd L ⊤ ^ 2 / nd L Lx → W ≤ Lx) ∧
      (∀ z : L.Λ, z ≠ 0 → nd L (Rz M z) < nd L ⊤ ^ 2 / nd L Lx → z ∈ Lx)) := by
  have hφ : 0 < Nat.totient c := Nat.totient_pos.2 hc
  have hC := hCF L
  obtain ⟨hs12, h2⟩ := chain_two hU M hc (CF L) hC
  have hLinePos : ∀ W, Line M W → ⊥ < W := fun W hW => by
    refine bot_lt_iff_ne_bot.2 fun h => ?_
    have := hW.2.2; rw [h, rkL_bot] at this; omega
  refine ⟨?_, ?_, ?_⟩
  · rw [rank2Out_eq_none]
    constructor
    · intro hne
      have hs1 : (CF L).s = 1 := by omega
      obtain ⟨_, _, hsem⟩ := hC.2.2.1 0 (by omega)
      have hX1 : (CF L).X 1 = ⊤ := by have := hC.2.1; rwa [hs1] at this
      rw [hC.1, hX1] at hsem
      exact hsem
    · intro hsem hs2
      obtain ⟨_, hlt, _, _⟩ := h2 hs2
      have := hsem ((CF L).X 1) (by
        rw [← hC.1]
        have := (hC.2.2.1 0 (by omega)).1
        exact this) le_top
      rw [ndQ_bot] at this
      rw [ndQ_bot] at this
      linarith
  · intro hsem W hW
    have := hsem W (hLinePos W hW) le_top
    rwa [ndQ_bot, ndQ_bot] at this
  · intro Lx hLx
    obtain ⟨hs2, rfl⟩ := rank2Out_eq_some hLx
    obtain ⟨hr1, hlt, hgt, hsq⟩ := h2 hs2
    have hX2 : (CF L).X 2 = ⊤ := by have := hC.2.1; rwa [hs2] at this
    have hα : ndQ L ((CF L).X 0) ((CF L).X 1) < ndQ L ((CF L).X 1) ((CF L).X 2) :=
      hC.2.2.2 0 (by omega)
    have hline : Line M ((CF L).X 1) :=
      ⟨chain_stable hU M hc _ hC 1 (by omega), (hC.2.2.1 1 (by omega)).2.1, hr1⟩
    have hα2 : nd L ⊤ ^ 2 / nd L ((CF L).X 1) = ndQ L ((CF L).X 1) ⊤ := by
      rw [hsq]; field_simp [(nd_pos L ((CF L).X 1)).ne']
    have hcontain : ∀ W, Line M W → nd L W < nd L ⊤ ^ 2 / nd L ((CF L).X 1) →
        W ≤ (CF L).X 1 := by
      intro W hW hWlt
      rw [hα2] at hWlt
      have hsemi := rank_one_semistable hU hCF M hc hW
      have hpos := nd_pos L W
      have hWbot : W ≠ ⊥ := (hLinePos W hW).ne'
      have hmem := h112 L (CF L) hC (nd L W) hpos W hWbot hsemi le_rfl
      have hα1 : ndQ L ((CF L).X 0) ((CF L).X 1) = nd L ((CF L).X 1) := by
        rw [hC.1, ndQ_bot]
      obtain ⟨ha, hb⟩ := Xle_two (CF L) hs2 hα (nd L W)
      rw [hX2] at hb hα
      by_cases hcase : nd L W < ndQ L ((CF L).X 0) ((CF L).X 1)
      · rw [ha hcase, hC.1] at hmem
        exact absurd (le_bot_iff.mp hmem) hWbot
      · rw [hb (not_lt.mp hcase) hWlt] at hmem
        exact hmem
    refine ⟨hline, hlt, ?_, hcontain, ?_⟩
    · intro W hW hWlt
      have hle := hcontain W hW (by
        have : nd L ⊤ < nd L ⊤ ^ 2 / nd L ((CF L).X 1) := by rw [hα2]; exact hgt
        linarith)
      exact eq_of_prim_finrank_eq hW.2.1 hle (by
        have h1 := hW.2.2; have h2 := hr1
        unfold rkL at h1 h2; omega)
    · intro z hz hlt'
      have hl := line_sat_Rz M hc hz
      have hnd := nd_sat_Rz_le h105 M z
      have := hcontain _ hl (by linarith)
      exact this (mem_sat_Rz M z)

end U12Y2
