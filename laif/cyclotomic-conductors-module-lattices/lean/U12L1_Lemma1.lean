import Mathlib
import CycA
import CycJ
set_option linter.unusedSimpArgs false
/-! Lemma 1 (encoding) for cyclotomic conductors `c = 2^a m`, `a ≥ 2`, `m` odd.

A module lattice of conductor `c` and rank `k` is a Euclidean lattice with an isometry `ζ`,
`Φ_c(ζ) = 0`, of `ℤ`-rank `k φ(c)`.  Then `(Λ, ζ^m)` is a module lattice over
`ℤ[y]/(y^{n'} + 1)`, `n' = 2^(a-1)`, of rank `k φ(m)`, on the same Euclidean lattice, and its
matrix in any basis is the `m`-th power of that of `ζ`.  The power is computed by square and
multiply with at most `2 (log₂ m + 1)` matrix products, and its entries have polynomial bit length.
-/
open Polynomial

namespace U12L1

/-- Square and multiply: the power `Z^n` together with the number of matrix products used. -/
def sqMul {R : Type*} [Semiring R] {N : ℕ} (Z : Matrix (Fin N) (Fin N) R) :
    ℕ → Matrix (Fin N) (Fin N) R × ℕ
  | 0 => (1, 0)
  | n + 1 =>
    let r := sqMul Z ((n + 1) / 2)
    if (n + 1) % 2 = 0 then (r.1 * r.1, r.2 + 1) else (r.1 * r.1 * Z, r.2 + 2)
termination_by n => n
decreasing_by omega

theorem sqMul_val {R : Type*} [CommRing R] {N : ℕ} (Z : Matrix (Fin N) (Fin N) R) (n : ℕ) :
    (sqMul Z n).1 = Z ^ n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    cases n with
    | zero => simp [sqMul]
    | succ n =>
      have h := ih ((n + 1) / 2) (by omega)
      rw [sqMul]
      rw [h]
      split_ifs with h2
      · rw [← pow_add]; exact congrArg (Z ^ ·) (by omega)
      · rw [← pow_add, ← pow_succ]; exact congrArg (Z ^ ·) (by omega)

theorem sqMul_cost {R : Type*} [CommRing R] {N : ℕ} (Z : Matrix (Fin N) (Fin N) R) (n : ℕ) :
    (sqMul Z n).2 ≤ 2 * (Nat.log 2 n + 1) := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    cases n with
    | zero => simp [sqMul]
    | succ n =>
      have h := ih ((n + 1) / 2) (by omega)
      rw [sqMul]
      rcases Nat.eq_zero_or_pos n with rfl | hn
      · simp [sqMul]
      · have hlog : Nat.log 2 (n + 1) = Nat.log 2 ((n + 1) / 2) + 1 :=
          Nat.log_of_one_lt_of_le (by norm_num) (by omega)
        split_ifs <;> omega

/-- **Lemma 1.**  `c = 2^a m`, `a ≥ 2`, `m` odd, `n' = 2^(a-1)`.  A module lattice `(Λ, ζ)` of conductor
`c` and rank `k` gives the module lattice `(Λ, ζ^m)` of conductor `2^a` (ring `ℤ[y]/(y^{n'}+1)`) and
rank `k φ(m)` on the same Euclidean lattice: `ζ^m` is an isometry with `(ζ^m)^{n'} = -1`, the `ℤ`-rank is
`(k φ(m)) n'`, and in every finite basis the matrix of `ζ^m` is the `m`-th power of that of `ζ`.  The
power is obtained by square and multiply with at most `2 (log₂ m + 1)` matrix products, and
if the entries of the matrix of `ζ` are at most `2^b` in absolute value, those of `ζ^m` are at most
`2^(m (N + b))`, where `N` is the `ℤ`-rank. -/
theorem lemma1 {L : CycA.EucLat} (a m k : ℕ) (ha : 2 ≤ a) (hm : Odd m)
    (M : CycA.ModLat L (2 ^ a * m) k) :
    ∃ M' : CycA.ModLat L (2 ^ a) (k * Nat.totient m),
      M'.ζ = M.ζ ^ m ∧
      (∀ x y, L.B (M'.ζ x) (M'.ζ y) = L.B x y) ∧
      M'.ζ ^ (2 ^ (a - 1)) + 1 = 0 ∧
      Module.finrank ℤ L.Λ = (k * Nat.totient m) * 2 ^ (a - 1) ∧
      (∀ {N : ℕ} (b : Module.Basis (Fin N) ℤ L.Λ),
        LinearMap.toMatrix b b M'.ζ = (LinearMap.toMatrix b b M.ζ) ^ m ∧
        (sqMul (LinearMap.toMatrix b b M.ζ) m).1 = LinearMap.toMatrix b b M'.ζ ∧
        (sqMul (LinearMap.toMatrix b b M.ζ) m).2 ≤ 2 * (Nat.log 2 m + 1) ∧
        ∀ e : ℕ, (∀ i j, |LinearMap.toMatrix b b M.ζ i j| ≤ 2 ^ e) →
          ∀ i j, |LinearMap.toMatrix b b M'.ζ i j| ≤ 2 ^ (m * (N + e))) := by
  obtain ⟨c, rfl⟩ : ∃ c, a = c + 1 := ⟨a - 1, by omega⟩
  obtain ⟨M', hζ, hr⟩ := CycA.lemma1 (L := L) (c + 1) m k ha hm M
  refine ⟨M', hζ, M'.iso, ?_, hr, ?_⟩
  · have h := M'.root
    rw [CycA.cyclotomic_two_pow] at h
    simpa using h
  · intro N b
    have hmat : LinearMap.toMatrix b b M'.ζ = (LinearMap.toMatrix b b M.ζ) ^ m := by
      rw [hζ]; exact (LinearMap.toMatrixAlgEquiv b).map_pow M.ζ m
    refine ⟨hmat, by rw [sqMul_val, hmat], sqMul_cost _ m, ?_⟩
    intro e he i j
    rw [hmat]
    exact CycJ.restrict_bits _ he m i j

/-! ### Non-vacuity -/

/-- The hypotheses hold in a module lattice of conductor `12 = 2^2 · 3`, rank `1`, and the lemma
applies there: `n' = 2`, rank `φ(3) = 2`. -/
theorem lemma1_instance :
    ∃ M' : CycA.ModLat CycA.euc12 (2 ^ 2) (1 * Nat.totient 3),
      M'.ζ = CycA.mod12.ζ ^ 3 ∧ M'.ζ ^ (2 ^ (2 - 1)) + 1 = 0 :=
  let ⟨M', h1, _, h3, _⟩ := lemma1 (L := CycA.euc12) 2 3 1 le_rfl (by decide) CycA.mod12
  ⟨M', h1, h3⟩

/-- The Euclidean lattice `ℤ` with the form `xy`. -/
def euc1 : CycA.EucLat where
  Λ := ℤ
  B := LinearMap.mk₂ ℤ (fun x y => ((x * y : ℤ) : ℚ))
    (by intro x x' y; push_cast; ring) (by intro c x y; simp [Int.cast_mul]; ring)
    (by intro x y y'; push_cast; ring) (by intro c x y; simp [Int.cast_mul]; ring)
  symm := by intro x y; simp [mul_comm]
  pos := by
    intro x hx
    simp only [LinearMap.mk₂_apply]
    exact_mod_cast mul_self_pos.2 hx

/-- Without the condition `Φ_c(ζ) = 0` the conclusion `(ζ^m)^{n'} = -1` fails: the identity of `ℤ`
is an isometry, and `(id^3)^2 + 1 = 2 ≠ 0`. -/
theorem lemma1_needs_root :
    (∀ x y, euc1.B ((LinearMap.id : Module.End ℤ ℤ) x) ((LinearMap.id : Module.End ℤ ℤ) y) =
      euc1.B x y) ∧
    ¬ (((LinearMap.id : Module.End ℤ ℤ) ^ 3) ^ (2 ^ (2 - 1)) + 1 = (0 : Module.End ℤ ℤ)) := by
  refine ⟨fun x y => rfl, fun h => ?_⟩
  have := congrArg (fun f : Module.End ℤ ℤ => f 1) h
  simp at this

end U12L1
