import Mathlib
import CycA
import U12A1_Defs
import U12A6_Dec

set_option linter.unusedSimpArgs false
set_option linter.deprecated false

/-!
# Decoding for conductors divisible by 4 via `CycA.lemma1`

For a module lattice `(L, ζ)` of conductor `c = 2^a * m'` (`2 ≤ a`, `m'` odd) and rank `k`,
Lemma 1 (`CycA.lemma1`) yields a module lattice `(L, ζ^(m'))` of conductor `2^a` (ring degree
`n' = 2^(a-1)` over `ℤ[y]/(y^(n') + 1)`) and rank `k * φ(m')` on the same Euclidean lattice `L`.
Applying a decoder satisfying `Thm1114aSpec` ([1, Theorem 11.14 (a)], stated only for power-of-two
ring degree `n' = 2^(a-1)`) yields `decode_4dvd`, and for `J = 1` with `γ0 > 2` (`ν'_c = 1`)
yields a list of size at most one (`decode_4dvd_J1`).
-/

open CycA U12A1

namespace U12A6

/-- A rational target point `t = (1 / denom) • num ∈ L.Λ ⊗ ℚ` for an abstract Euclidean lattice
`L`. -/
structure RatTarget (L : EucLat) where
  num : L.Λ
  denom : ℕ
  denom_pos : 0 < denom

/-- Squared Euclidean distance `‖t - x‖² = (1 / t.denom²) * B(t.num - t.denom • x, ...)` on `L`. -/
noncomputable def distSq (L : EucLat) (t : RatTarget L) (x : L.Λ) : ℝ :=
  ((L.B (t.num - (t.denom : ℤ) • x) (t.num - (t.denom : ℤ) • x) : ℚ) : ℝ) / (t.denom : ℝ) ^ 2

theorem distSq_nonneg (L : EucLat) (t : RatTarget L) (x : L.Λ) : 0 ≤ distSq L t x := by
  unfold distSq
  exact div_nonneg (Rat.cast_nonneg.mpr (B_self_nonneg L _)) (sq_nonneg _)

/-- Zero target point `0 ∈ L.Λ ⊗ ℚ`. -/
def RatTarget.zero (L : EucLat) : RatTarget L where
  num := 0
  denom := 1
  denom_pos := Nat.one_pos

theorem distSq_zero (L : EucLat) (x : L.Λ) :
    distSq L (RatTarget.zero L) x = ((L.B x x : ℚ) : ℝ) := by
  unfold distSq RatTarget.zero
  simp

/-- The threshold factor `v_J = (J + 1)^((J + 1)/(2J)) / J^(1/2)` of [1, Definition 11.7]. -/
noncomputable def vJ (J : ℕ) : ℝ :=
  ((J : ℝ) + 1) ^ (((J : ℝ) + 1) / (2 * (J : ℝ))) / Real.sqrt (J : ℝ)

/-- [1, Definition 11.7]: `v_1 = 2`. -/
theorem vJ_one : vJ 1 = 2 := by
  unfold vJ
  rw [Nat.cast_one]
  have h : ((1 : ℝ) + 1) / (2 * (1 : ℝ)) = 1 := by norm_num
  rw [h, Real.rpow_one, Real.sqrt_one]
  norm_num

/-- Type of a list decoder for module lattices of conductor `2^a` (`a ≥ 2`, ring degree
`n' = 2^(a-1)` over `ℤ[y]/(y^(n') + 1)`). -/
def Pow2Decoder :=
  ∀ (L : EucLat) (a k' : ℕ), 2 ≤ a → ModLat L (2 ^ a) k' →
    RatTarget L → (ϱ : ℝ) → (r : ℚ) → 0 < ϱ → ϱ ^ 2 = (r : ℝ) → (J : ℕ) → 1 ≤ J → DecOut L.Λ

/-- Pointwise form of [1, Theorem 11.14 (a)] for one module lattice of conductor `2^a` (`a ≥ 2`),
target `t`, radius `ϱ`, and parameter `J ≥ 1`. -/
def Thm1114aSpecAt (L : EucLat) (a k' : ℕ) (ha : 2 ≤ a) (M' : ModLat L (2 ^ a) k')
    (t : RatTarget L) (ϱ : ℝ) (r : ℚ) (hϱ : 0 < ϱ) (hϱr : ϱ ^ 2 = (r : ℝ))
    (J : ℕ) (hJ : 1 ≤ J) (out : DecOut L.Λ) : Prop :=
  (∀ S, out = DecOut.list S → (S : Set L.Λ) = {x : L.Λ | distSq L t x ≤ ϱ ^ 2}) ∧
  (∀ W, out = DecOut.sub W → W ≠ ⊥ ∧ nd L W ≤ vJ J * ϱ) ∧
  (vJ J * ϱ < ndmin L →
    ∃ S, out = DecOut.list S ∧ (S.card : ℝ) ≤ (1 + 2 / vJ J) ^ (J - 1))

/-- [1, Theorem 11.14 (a)] for module lattices of ring degree `n' = 2^(a-1)` (`a ≥ 2`, conductor
`2^a`, ring `ℤ[y]/(y^(n') + 1)`).
Source (Theorem 11.14 (a)): "It returns the list of all x ∈ Λ with ‖t - x‖ ≤ ϱ, or a sublattice
W ≠ 0 of Λ with nd(W) ≤ v_J ϱ. If v_J ϱ < ndmin(Λ), it returns the list, which has at most
(1 + 2/v_J)^(J-1) elements." -/
def Thm1114aSpec (Dec : Pow2Decoder) : Prop :=
  ∀ (L : EucLat) (a k' : ℕ) (ha : 2 ≤ a) (M' : ModLat L (2 ^ a) k')
    (t : RatTarget L) (ϱ : ℝ) (r : ℚ) (hϱ : 0 < ϱ) (hϱr : ϱ ^ 2 = (r : ℝ))
    (J : ℕ) (hJ : 1 ≤ J),
    Thm1114aSpecAt L a k' ha M' t ϱ r hϱ hϱr J hJ (Dec L a k' ha M' t ϱ r hϱ hϱr J hJ)

/-- Restriction of a module lattice of conductor `2^a * m'` (`2 ≤ a`, `m'` odd) and rank `k`
to conductor `2^a` (ring degree `2^(a-1)`) and rank `k * φ(m')` via `CycA.lemma1`. -/
noncomputable def modRestrict4 {L : EucLat} (a m' k : ℕ) (ha : 2 ≤ a) (hm' : Odd m')
    (M : ModLat L (2 ^ a * m') k) : ModLat L (2 ^ a) (k * Nat.totient m') where
  ζ := M.ζ ^ m'
  iso := CycA.iso_pow M m'
  root := by
    have h := (CycA.lemma1 a m' k ha hm' M).choose_spec.1
    rw [← h]
    exact (CycA.lemma1 a m' k ha hm' M).choose.root
  rank := (CycA.lemma1 a m' k ha hm' M).choose.rank

theorem modRestrict4_zeta {L : EucLat} (a m' k : ℕ) (ha : 2 ≤ a) (hm' : Odd m')
    (M : ModLat L (2 ^ a * m') k) :
    (modRestrict4 a m' k ha hm' M).ζ = M.ζ ^ m' := rfl

theorem modRestrict4_finrank {L : EucLat} (a m' k : ℕ) (ha : 2 ≤ a) (hm' : Odd m')
    (M : ModLat L (2 ^ a * m') k) :
    Module.finrank ℤ L.Λ = (k * Nat.totient m') * 2 ^ (a - 1) :=
  (CycA.lemma1 a m' k ha hm' M).choose_spec.2

/-- Explicit decoder for conductor `c = 2^a * m'` (`2 ≤ a`, `m'` odd): restricts `(L, ζ)` to
`(L, ζ^(m'))` of ring degree `2^(a-1)` and rank `k * φ(m')` via `modRestrict4` and calls `Dec`. -/
noncomputable def decode4 (Dec : Pow2Decoder) {L : EucLat}
    (a m' k : ℕ) (ha : 2 ≤ a) (hm' : Odd m') (M : ModLat L (2 ^ a * m') k)
    (t : RatTarget L) (ϱ : ℝ) (r : ℚ) (hϱ : 0 < ϱ) (hϱr : ϱ ^ 2 = (r : ℝ))
    (J : ℕ) (hJ : 1 ≤ J) : DecOut L.Λ :=
  Dec L a (k * Nat.totient m') ha (modRestrict4 a m' k ha hm' M) t ϱ r hϱ hϱr J hJ

/-- Decoding for conductors `c = 2^a * m'` (`2 ≤ a`, `m'` odd) from [1, Theorem 11.14 (a)] on
power-of-two ring degree `n' = 2^(a-1)` via `CycA.lemma1`: `decode4` satisfies all clauses of
[1, Theorem 11.14 (a)] on `(L, ζ)`. -/
theorem decode_4dvd (Dec : Pow2Decoder) (hDec : Thm1114aSpec Dec)
    {L : EucLat} (a m' k : ℕ) (ha : 2 ≤ a) (hm' : Odd m') (M : ModLat L (2 ^ a * m') k)
    (t : RatTarget L) (ϱ : ℝ) (r : ℚ) (hϱ : 0 < ϱ) (hϱr : ϱ ^ 2 = (r : ℝ))
    (J : ℕ) (hJ : 1 ≤ J) :
    Module.finrank ℤ L.Λ = (k * Nat.totient m') * 2 ^ (a - 1) ∧
    (∀ S, decode4 Dec a m' k ha hm' M t ϱ r hϱ hϱr J hJ = DecOut.list S →
      (S : Set L.Λ) = {x : L.Λ | distSq L t x ≤ ϱ ^ 2}) ∧
    (∀ W, decode4 Dec a m' k ha hm' M t ϱ r hϱ hϱr J hJ = DecOut.sub W →
      W ≠ ⊥ ∧ nd L W ≤ vJ J * ϱ) ∧
    (vJ J * ϱ < ndmin L →
      ∃ S, decode4 Dec a m' k ha hm' M t ϱ r hϱ hϱr J hJ = DecOut.list S ∧
        (S.card : ℝ) ≤ (1 + 2 / vJ J) ^ (J - 1)) := by
  have hspec := hDec L a (k * Nat.totient m') ha (modRestrict4 a m' k ha hm' M)
    t ϱ r hϱ hϱr J hJ
  exact ⟨modRestrict4_finrank a m' k ha hm' M, hspec.1, hspec.2.1, hspec.2.2⟩

/-- Specialization of `decode_4dvd` to `J = 1`: when `4 ∣ c` (`ν'_c = 1`) and `γ0 * 1 > 2`,
if `γ0 * ϱ < ndmin L` then `decode4` returns the exact ball of radius `ϱ`, with at most one
element. -/
theorem decode_4dvd_J1 (Dec : Pow2Decoder) (hDec : Thm1114aSpec Dec)
    {L : EucLat} (a m' k : ℕ) (ha : 2 ≤ a) (hm' : Odd m') (M : ModLat L (2 ^ a * m') k)
    (t : RatTarget L) (ϱ : ℝ) (r : ℚ) (hϱ : 0 < ϱ) (hϱr : ϱ ^ 2 = (r : ℝ))
    (γ0 : ℝ) (hγ : 2 < γ0) (hnd : γ0 * ϱ < ndmin L) :
    ∃ S, decode4 Dec a m' k ha hm' M t ϱ r hϱ hϱr 1 le_rfl = DecOut.list S ∧
      (S : Set L.Λ) = {x : L.Λ | distSq L t x ≤ ϱ ^ 2} ∧ S.card ≤ 1 := by
  have h := decode_4dvd Dec hDec a m' k ha hm' M t ϱ r hϱ hϱr 1 le_rfl
  have hvlt : vJ 1 * ϱ < ndmin L := by
    rw [vJ_one]; nlinarith
  obtain ⟨S, hS, hcard⟩ := h.2.2.2 hvlt
  have hcard1 : S.card ≤ 1 := by
    rw [Nat.sub_self, pow_zero] at hcard
    exact_mod_cast hcard
  exact ⟨S, hS, h.2.1 S hS, hcard1⟩

end U12A6
