import Mathlib
import CycB
import U12L6_Core
import U12L6_Lemma6

/-!
# Lemma 6 (the rank-one branch), full statement

`F' ⊆ F`, `r' = [F : F']`, `n` the degree bound of Lemma 4(d), `M` an `O`-lattice of `F`-rank two and
degree `0` with the canonical filtration `CF` of `Res M`, and `ℓ0 ⊆ M` a saturated submodule of rank
one with `D0 = deg ℓ0`.

(a) `μmax(Res(M/ℓ0)) ≤ -D0 + ½ ln r'` and `μmin(Res ℓ0) ≥ D0 - ln n`.

(b) If `D0 > ½ ln n + ¼ ln r' + 3/16`, then `Res ℓ0` is a term of the canonical filtration and the
slopes of the canonical polygon on the two sides of its rank differ by more than `3/8`.

(c) For a chain `W` of terms containing every term with slope gap above `3/8`, with least nonzero
element `Y1`, and `κ ≥ 0`: if `Y1 ≠ Res M` and `μ(Y1) > κ + ½ ln n + ln r' + 1`, then
`ℓ = M ∩ F·Y1` is a saturated submodule of rank one with `deg ℓ > κ`.
-/

open Module

namespace U12L6

variable {O F' F V : Type*} [CommRing O] [Field F'] [Field F] [Algebra F' F] [Algebra O F]
  [AddCommGroup V] [Module O V] [Module F V] [Module F' V] [IsScalarTower O F V]
  [IsScalarTower F' F V]

/-- **Lemma 6 (the rank-one branch).** -/
theorem lemma6 {dO : Submodule O V → ℝ} {dR : AddSubgroup V → ℝ} {r' n : ℕ}
    (hr' : 1 ≤ r') (hn : 1 ≤ n)
    (h4c : Lemma4c (F' := F') (F := F) dO dR r') (h4d : Lemma4d (F' := F') (F := F) dO dR n)
    (M : Submodule O V) (hM2 : finrank F (Submodule.span F (M : Set V)) = 2)
    (hdM : dO M = 0) (hd0 : dR ⊥ = 0)
    (CF : CanFilt F' dR M.toAddSubgroup) (h107 : Thm107 (F' := F') F dR M CF) :
    (∀ ℓ0 : Submodule O V, ℓ0 ≤ M → CycB.Saturated F M ℓ0 → CycB.IsLine F (ℓ0 : Set V) →
      (MuMaxLE (F' := F') dR M.toAddSubgroup ℓ0.toAddSubgroup (-dO ℓ0 + Real.log r' / 2) ∧
        MuMinGE (F' := F') dR ℓ0.toAddSubgroup (dO ℓ0 - Real.log n)) ∧
      (Real.log n / 2 + Real.log r' / 4 + 3 / 16 < dO ℓ0 →
        ∃ j, j + 1 < CF.k ∧ CF.X (j + 1) = ℓ0.toAddSubgroup ∧
          3 / 8 < CF.slope j - CF.slope (j + 1))) ∧
    (0 < CF.k → FirstTermIneq F dO M (CF.X 1) (CF.slope 0) (Real.log r' / 2) →
      ∀ W : Set (AddSubgroup V), IsChain (· ≤ ·) W →
      (∀ T ∈ W, ∃ i, i ≤ CF.k ∧ CF.X i = T) →
      (∀ j, j + 1 < CF.k → 3 / 8 < CF.slope j - CF.slope (j + 1) → CF.X (j + 1) ∈ W) →
      ∀ Y1 : AddSubgroup V, Y1 ∈ W → Y1 ≠ ⊥ → (∀ T ∈ W, T ≠ ⊥ → Y1 ≤ T) →
      Y1 ≠ M.toAddSubgroup → ∀ κ : ℝ, 0 ≤ κ →
      κ + Real.log n / 2 + Real.log r' + 1 < dR Y1 / (rk' (F' := F') Y1 : ℝ) →
      ∃ ℓ : Submodule O V, ℓ ≤ M ∧ CycB.Saturated F M ℓ ∧ CycB.IsLine F (ℓ : Set V) ∧
        (ℓ : Set V) = (M : Set V) ∩ (Submodule.span F (Y1 : Set V) : Set V) ∧ κ < dO ℓ) := by
  refine ⟨fun ℓ0 hle hsat hline => ⟨lemma6a h4c h4d M ℓ0 hM2 hdM hle hsat hline,
    fun hD0 => lemma6b h4c h4d M ℓ0 hM2 hdM hle hsat hline CF h107 hD0⟩, ?_⟩
  intro hk hFT W hWc hWt hWall Y1 hY1W hY1ne hY1min hY1M κ hκ hbig
  exact lemma6c hr' hn h4c h4d M hM2 hdM hd0 CF hk h107 hFT W hWc hWt hWall Y1 hY1W hY1ne hY1min
    hY1M κ hκ hbig

end U12L6
