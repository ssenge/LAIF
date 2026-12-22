import Mathlib
import U03W5_Add

/-!
# Conditional subtraction

`condSubS T nK one t0 W` replaces the value `v` of the register `T` (`W` bits) by `v - K` if `K ≤ v` and by `v`
otherwise. The register `nK` holds the bitwise complement of the constant `K`, and the wire `one` holds `1`:
the sum `v + (2 ^ W - 1 - K) + 1` has carry out `1` exactly if `K ≤ v`.
-/

namespace U03W5
open Targets U03M3

/-- Conditional subtraction program. -/
def condSubS (T nK : ℕ → ℕ) (one t0 W : ℕ) : List St :=
  addS T nK one t0 W ++ muxS T (fun j => t0 + 5 * j + 1) (carryRef one t0 W) (t0 + 5 * W) W

/-- Wires holding the result of `condSubS`. -/
def condOut (t0 W : ℕ) : ℕ → ℕ := fun j => t0 + 5 * W + 3 * j + 2

theorem condSubS_length (T nK : ℕ → ℕ) (one t0 W : ℕ) : (condSubS T nK one t0 W).length = 8 * W := by
  simp [condSubS, addS_length, muxS_length]; ring

theorem condSubS_ok (T nK : ℕ → ℕ) (one t0 W : ℕ) (hT : ∀ j, j < W → T j < t0) (hK : ∀ j, j < W → nK j < t0)
    (hone : one < t0) : OkS t0 (condSubS T nK one t0 W) := by
  unfold condSubS
  rw [OkS_append, addS_length]
  refine ⟨addS_ok T nK one t0 W hT hK hone, ?_⟩
  apply muxS_ok
  · intro j hj; have := hT j hj; omega
  · intro j hj; omega
  · rcases carryRef_lt one t0 W hone with h | ⟨_, h⟩ <;> omega

theorem condSubS_spec (T nK : ℕ → ℕ) (one t0 W Kv : ℕ) (ev0 : ℕ → Bool)
    (hT : ∀ j, j < W → T j < t0) (hK : ∀ j, j < W → nK j < t0) (hone : one < t0) (h1 : ev0 one = true)
    (hKv : nb (fun j => ev0 (nK j)) W + Kv + 1 = 2 ^ W) :
    let ev := evalS ev0 t0 (condSubS T nK one t0 W)
    (∀ q, q < t0 → ev q = ev0 q) ∧
    nb (fun j => ev (condOut t0 W j)) W =
      if Kv ≤ nb (fun j => ev0 (T j)) W then nb (fun j => ev0 (T j)) W - Kv else nb (fun j => ev0 (T j)) W := by
  intro ev
  have hA := addS_eval T nK one t0 ev0 W hT hK hone
  set ev1 := evalS ev0 t0 (addS T nK one t0 W) with hev1
  obtain ⟨a1, a2, a3⟩ := hA
  have hc : carryRef one t0 W < t0 + 5 * W := by
    rcases carryRef_lt one t0 W hone with h | ⟨h1, h⟩
    · exact h
    · omega
  have hM := muxS_eval T (fun j => t0 + 5 * j + 1) (carryRef one t0 W) (t0 + 5 * W) ev1 W
    (fun j hj => by have := hT j hj; omega) (fun j hj => by omega) hc
  have hev : ev = evalS ev1 (t0 + 5 * W) (muxS T (fun j => t0 + 5 * j + 1) (carryRef one t0 W) (t0 + 5 * W) W) := by
    simp only [ev, condSubS, evalS_append, addS_length]
    rfl
  obtain ⟨m1, m2⟩ := hM
  rw [← hev] at m1 m2
  refine ⟨fun q hq => ?_, ?_⟩
  · rw [m1 q (by omega), a1 q hq]
  · have e1 : nb (fun j => ev (condOut t0 W j)) W =
        nb (fun j => if ev1 (carryRef one t0 W) then ev1 (t0 + 5 * j + 1) else ev1 (T j)) W := by
      apply nb_congr
      intro j hj
      exact m2 j hj
    rw [e1, nb_ite]
    have hT1 : nb (fun j => ev1 (T j)) W = nb (fun j => ev0 (T j)) W := by
      apply nb_congr; intro j hj; exact a1 _ (hT j hj)
    have hD1 : nb (fun j => ev1 (t0 + 5 * j + 1)) W =
        nb (sumb (fun j => ev0 (T j)) (fun j => ev0 (nK j)) (ev0 one)) W := by
      apply nb_congr; intro j hj; exact a2 j hj
    rw [hT1, hD1]
    have hadd := add_nb (fun j => ev0 (T j)) (fun j => ev0 (nK j)) (ev0 one) W
    rw [h1] at hadd
    rw [a3, h1] at *
    have hlt := nb_lt (sumb (fun j => ev0 (T j)) (fun j => ev0 (nK j)) true) W
    have hlt2 := nb_lt (fun j => ev0 (T j)) W
    generalize 2 ^ W = N at *
    generalize nb (sumb (fun j => ev0 (T j)) (fun j => ev0 (nK j)) true) W = D at *
    generalize nb (fun j => ev0 (T j)) W = Tv at *
    generalize nb (fun j => ev0 (nK j)) W = Bv at *
    by_cases hk : Kv ≤ Tv
    · cases hcar : carry (fun j => ev0 (T j)) (fun j => ev0 (nK j)) true W <;> simp [hcar, hk] at hadd ⊢ <;> omega
    · cases hcar : carry (fun j => ev0 (T j)) (fun j => ev0 (nK j)) true W <;> simp [hcar, hk] at hadd ⊢ <;> omega
