import Mathlib
import CycA
import CycB
import CycE
import CycG
import CycJ
set_option linter.unusedSimpArgs false
set_option linter.deprecated false
/-! Theorem 1 (conductors `2^a m`): the encoding of Lemma 1 and the step count

Statements:
* `CycL.powTrace m`, `CycL.powMat Z m`: binary exponentiation of an integer matrix, as the list of the
  matrix products `Z^i * Z^j` that it performs (exponent pairs `(i, j)`) and the matrix that it
  returns.  `powMat_eq`: the result is `Z^m`.  `powTrace_length_le`: at most `2 (log₂ m + 1)` products.
  `powTrace_sum_le`: every product has `i + j ≤ m`.
* `CycL.powRun_bits`: if the entries of `Z` (size `N × N`) have absolute value at most `2^b`, every integer
  that occurs in the run (entries of the factors, the terms and the partial sums of the entries of the
  products) has absolute value at most `2^(m (N + b) + N)`.  The number of integer operations of one matrix
  product is `2 N^3` and the bit cost of one operation is at most `(m (N + b) + N + 2)^2`, so the whole
  run costs at most `4 (log₂ m + 1) N^3 (m (N + b) + N + 2)^2` bit operations (`encodeBitOps`).
* `CycL.lemma1_encoding`: for a module lattice of conductor `2^a m` and rank `k` and any `ℤ`-basis, the
  matrix of `ζ^m` in the same basis is the output of the run on the matrix of `ζ`; the Euclidean form is
  unchanged; the ring degree is `n' = 2^(a-1)` and the rank is `k φ(m)`, with `φ(m)` computed by `m`
  gcd tests; the matrix of `ζ^m` has entries of absolute value at most `2^(m (N + b))`, so the encoding
  has at most `N^2 (m (N + b) + 2)` bits, polynomial in `N`, `b`, `m` (and in `n` when `m ≤ c ≤ 2 n^2`).
* `CycL.theorem1_closed`: from the cost bound of [1, Theorem A] (`CycB.ThmAOracleCost`) the number of steps
  at ring degree `n' = 2^(a-1)` and rank `k'` is at most
  `2^(2 C' (C (k'+2)^2 a + C (k'+2)^4)^2) β^C'`, in closed form; and the degree chain of `ℚ(ζ_{2^a})`
  has `t + 1 ≤ a` levels (`exists_degChain_smooth`).
* `CycL.theorem1_total`: encoding bit operations plus oracle steps, with the quasi-polynomial bound of
  `CycJ.theorem1_steps` in `n = φ(c)`.

Non-vacuity: `powRun_content`, `powRun_fails`, `lemma1_encoding_content`, `theorem1_closed_content`,
`theorem1_closed_needs_cost`, `theorem1_total_content`.
-/
open Polynomial

namespace CycL

/-! ### Binary exponentiation of an integer matrix -/

/-- The exponent pairs `(i, j)` of the matrix products `Z^i * Z^j` performed by binary exponentiation
of `Z^m`. -/
def powTrace : ℕ → List (ℕ × ℕ)
  | 0 => []
  | m + 1 =>
    powTrace ((m + 1) / 2) ++
      (if (m + 1) % 2 = 0 then [((m + 1) / 2, (m + 1) / 2)]
       else [((m + 1) / 2, (m + 1) / 2), (2 * ((m + 1) / 2), 1)])
decreasing_by omega

/-- The matrix returned by binary exponentiation. -/
def powMat {N : ℕ} (Z : Matrix (Fin N) (Fin N) ℤ) : ℕ → Matrix (Fin N) (Fin N) ℤ
  | 0 => 1
  | m + 1 =>
    if (m + 1) % 2 = 0 then powMat Z ((m + 1) / 2) * powMat Z ((m + 1) / 2)
    else powMat Z ((m + 1) / 2) * powMat Z ((m + 1) / 2) * Z
decreasing_by all_goals omega

theorem powMat_eq {N : ℕ} (Z : Matrix (Fin N) (Fin N) ℤ) (m : ℕ) : powMat Z m = Z ^ m := by
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    rcases m with _ | m
    · simp [powMat]
    · rw [powMat]
      have h := ih ((m + 1) / 2) (by omega)
      rw [h]
      by_cases hp : (m + 1) % 2 = 0
      · rw [if_pos hp, ← pow_add]
        congr 1; omega
      · rw [if_neg hp, ← pow_add, ← pow_succ]
        congr 1; omega

theorem powTrace_length_le (m : ℕ) (hm : 1 ≤ m) : (powTrace m).length ≤ 2 * (Nat.log 2 m + 1) := by
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    rcases m with _ | m
    · omega
    · rw [powTrace]
      by_cases h1 : m + 1 = 1
      · have : m = 0 := by omega
        subst this
        simp [powTrace]
      · have hh : 1 ≤ (m + 1) / 2 := by omega
        have h := ih ((m + 1) / 2) (by omega) hh
        have hlog : Nat.log 2 (m + 1) = Nat.log 2 ((m + 1) / 2) + 1 := by
          have := Nat.log_div_base 2 (m + 1)
          have hpos : 0 < Nat.log 2 (m + 1) := Nat.log_pos (by norm_num) (by omega)
          omega
        by_cases hp : (m + 1) % 2 = 0
        · rw [if_pos hp]; simp only [List.length_append, List.length_singleton]; omega
        · rw [if_neg hp]; simp only [List.length_append, List.length_cons, List.length_nil]; omega

theorem powTrace_sum_le (m : ℕ) : ∀ p ∈ powTrace m, p.1 + p.2 ≤ m := by
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    rcases m with _ | m
    · simp [powTrace]
    · intro p hp
      rw [powTrace] at hp
      rcases List.mem_append.1 hp with h | h
      · have := ih ((m + 1) / 2) (by omega) p h
        omega
      · by_cases hq : (m + 1) % 2 = 0
        · rw [if_pos hq] at h
          simp at h; subst h; simp; omega
        · rw [if_neg hq] at h
          simp at h
          rcases h with h | h <;> subst h <;> simp <;> omega

/-! ### Size of the integers in the run -/

/-- Integer entries of `Z^i * Z^j` with `i + j ≤ m`, in every partial sum: the terms and the partial sums of
the entries of the product `Z^i * Z^j` are at most `2^(m (N + b) + N)` in absolute value, and the factors
at most `2^(m (N + b))`. -/
theorem powRun_bits {N b : ℕ} (Z : Matrix (Fin N) (Fin N) ℤ) (hZ : ∀ i j, |Z i j| ≤ 2 ^ b) (m : ℕ) :
    ∀ p ∈ powTrace m, ∀ r t : Fin N,
      |(Z ^ p.1) r t| ≤ 2 ^ (m * (N + b)) ∧ |(Z ^ p.2) r t| ≤ 2 ^ (m * (N + b)) ∧
      (∀ u : Fin N, |(Z ^ p.1) r u * (Z ^ p.2) u t| ≤ 2 ^ (m * (N + b))) ∧
      (∀ T : Finset (Fin N), |∑ u ∈ T, (Z ^ p.1) r u * (Z ^ p.2) u t| ≤ 2 ^ (m * (N + b) + N)) := by
  intro p hp r t
  have hs := powTrace_sum_le m p hp
  have hle : ∀ j, j ≤ m → ∀ r s, |(Z ^ j) r s| ≤ 2 ^ (j * (N + b)) := fun j _ r s =>
    CycJ.restrict_bits Z hZ j r s
  have hmono : ∀ j, j ≤ m → (2 : ℤ) ^ (j * (N + b)) ≤ 2 ^ (m * (N + b)) := fun j hj =>
    pow_le_pow_right₀ (by norm_num) (Nat.mul_le_mul_right _ hj)
  have h1 : |(Z ^ p.1) r t| ≤ 2 ^ (m * (N + b)) := (hle p.1 (by omega) r t).trans (hmono _ (by omega))
  have h2 : |(Z ^ p.2) r t| ≤ 2 ^ (m * (N + b)) := (hle p.2 (by omega) r t).trans (hmono _ (by omega))
  have hterm : ∀ u : Fin N, |(Z ^ p.1) r u * (Z ^ p.2) u t| ≤ 2 ^ (m * (N + b)) := by
    intro u
    rw [abs_mul]
    calc |(Z ^ p.1) r u| * |(Z ^ p.2) u t| ≤ 2 ^ (p.1 * (N + b)) * 2 ^ (p.2 * (N + b)) :=
          mul_le_mul (hle p.1 (by omega) r u) (hle p.2 (by omega) u t) (abs_nonneg _) (by positivity)
      _ = 2 ^ ((p.1 + p.2) * (N + b)) := by rw [← pow_add]; ring_nf
      _ ≤ 2 ^ (m * (N + b)) := pow_le_pow_right₀ (by norm_num) (Nat.mul_le_mul_right _ hs)
  refine ⟨h1, h2, hterm, fun T => ?_⟩
  calc |∑ u ∈ T, (Z ^ p.1) r u * (Z ^ p.2) u t| ≤ ∑ u ∈ T, |(Z ^ p.1) r u * (Z ^ p.2) u t| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _u ∈ T, (2 : ℤ) ^ (m * (N + b)) := Finset.sum_le_sum fun u _ => hterm u
    _ = T.card * 2 ^ (m * (N + b)) := by simp
    _ ≤ 2 ^ N * 2 ^ (m * (N + b)) := by
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        have : T.card ≤ N := by simpa using Finset.card_le_univ T
        calc (T.card : ℤ) ≤ N := by exact_mod_cast this
          _ ≤ 2 ^ N := by exact_mod_cast (Nat.lt_two_pow_self (n := N)).le
    _ = 2 ^ (m * (N + b) + N) := by rw [pow_add]; ring

/-- Bit operations of the run, in the cost model of operation counts: a product of two `N × N` matrices
takes `2 N^3` integer operations (multiplications and additions), and one operation on integers of
absolute value at most `2^s'` costs at most `(s' + 2)^2` bit operations (schoolbook arithmetic). -/
def encodeBitOps (N b m : ℕ) : ℕ := 2 * (Nat.log 2 m + 1) * (2 * N ^ 3) * (m * (N + b) + N + 2) ^ 2

/-- Number of bit operations of the run, as a sum over the products of the trace: each product costs
`2 N^3 (s + N + 2)^2` with `s = m (N + b)`. -/
def traceBitOps (N s : ℕ) (tr : List (ℕ × ℕ)) : ℕ := tr.length * (2 * N ^ 3 * (s + N + 2) ^ 2)

theorem traceBitOps_le (N b m : ℕ) (hm : 1 ≤ m) :
    traceBitOps N (m * (N + b)) (powTrace m) ≤ encodeBitOps N b m := by
  unfold traceBitOps encodeBitOps
  have := powTrace_length_le m hm
  calc (powTrace m).length * (2 * N ^ 3 * (m * (N + b) + N + 2) ^ 2)
      ≤ (2 * (Nat.log 2 m + 1)) * (2 * N ^ 3 * (m * (N + b) + N + 2) ^ 2) :=
        Nat.mul_le_mul_right _ this
    _ = _ := by ring

/-- `encodeBitOps` is polynomial in `N`, `b` and `m`. -/
theorem encodeBitOps_poly (N b m : ℕ) :
    encodeBitOps N b m ≤ 4 * (m + 1) * N ^ 3 * (m * (N + b) + N + 2) ^ 2 := by
  unfold encodeBitOps
  have : Nat.log 2 m + 1 ≤ m + 1 := by
    have := Nat.log_le_self 2 m
    omega
  calc 2 * (Nat.log 2 m + 1) * (2 * N ^ 3) * (m * (N + b) + N + 2) ^ 2
      ≤ 2 * (m + 1) * (2 * N ^ 3) * (m * (N + b) + N + 2) ^ 2 := by gcongr
    _ = _ := by ring

/-! ### Lemma 1: the encoding of the restricted module lattice -/

/-- Bits of the encoding of an `N × N` integer matrix whose entries have absolute value at most `2^s`
(sign and `s + 1` bits per entry). -/
def matBits (N s : ℕ) : ℕ := N ^ 2 * (s + 2)

/-- **Lemma 1, encoding.**  Let `(Λ, ζ)` be a module lattice of conductor `2^a m` (`a ≥ 2`, `m` odd) and rank
`k`, given by a `ℤ`-basis of `Λ` (of size `N = k φ(2^a m)`), the Gram matrix of the form, and the matrix of `ζ`,
whose entries have absolute value at most `2^b`.  Then `(Λ, ζ^m)` is a module lattice of conductor `2^a` and
rank `k φ(m)` over the same Euclidean lattice (same Gram matrix), its matrix is the output of binary
exponentiation applied to the matrix of `ζ`, performed with at most `2 (log₂ m + 1)` matrix products whose
integers have absolute value at most `2^(m (N + b) + N)`, with at most `encodeBitOps N b m` bit operations;
the entries of the new matrix have absolute value at most `2^(m (N + b))`, so the new encoding has
`matBits N (m (N + b))` bits for the matrix.  The parameters are `n' = 2^(a-1)` and `k' = k φ(m)`,
where `φ(m)` is the number of `j < m` coprime to `m` (`m` gcd tests), and `n' k' = N`. -/
theorem lemma1_encoding {L : CycA.EucLat} (a m k : ℕ) (ha : 2 ≤ a) (hm : Odd m)
    (M : CycA.ModLat L (2 ^ a * m) k) {N : ℕ} (B : Module.Basis (Fin N) ℤ L.Λ) {b : ℕ}
    (hZ : ∀ i j, |LinearMap.toMatrix B B M.ζ i j| ≤ 2 ^ b) :
    ∃ M' : CycA.ModLat L (2 ^ a) (k * Nat.totient m),
      M'.ζ = M.ζ ^ m ∧
      LinearMap.toMatrix B B M'.ζ = powMat (LinearMap.toMatrix B B M.ζ) m ∧
      (∀ i j, |LinearMap.toMatrix B B M'.ζ i j| ≤ 2 ^ (m * (N + b))) ∧
      (powTrace m).length ≤ 2 * (Nat.log 2 m + 1) ∧
      (∀ p ∈ powTrace m, p.1 + p.2 ≤ m) ∧
      (∀ p ∈ powTrace m, ∀ r t : Fin N,
        (∀ T : Finset (Fin N), |∑ u ∈ T, (LinearMap.toMatrix B B M.ζ ^ p.1) r u *
          (LinearMap.toMatrix B B M.ζ ^ p.2) u t| ≤ 2 ^ (m * (N + b) + N))) ∧
      traceBitOps N (m * (N + b)) (powTrace m) ≤ encodeBitOps N b m ∧
      encodeBitOps N b m ≤ 4 * (m + 1) * N ^ 3 * (m * (N + b) + N + 2) ^ 2 ∧
      N = k * Nat.totient (2 ^ a * m) ∧
      N = (k * Nat.totient m) * 2 ^ (a - 1) ∧
      Nat.totient m = ((Finset.range m).filter (Nat.Coprime m)).card ∧ (Finset.range m).card = m := by
  obtain ⟨M', hM', hrank⟩ := CycA.lemma1 a m k ha hm M
  have hm1 : 1 ≤ m := hm.pos
  have hN : N = k * Nat.totient (2 ^ a * m) := by
    have h1 := Module.finrank_eq_card_basis B
    rw [M.rank] at h1
    simpa using h1.symm
  have hmat : LinearMap.toMatrix B B M'.ζ = powMat (LinearMap.toMatrix B B M.ζ) m := by
    rw [hM', powMat_eq]
    exact (LinearMap.toMatrixAlgEquiv B).map_pow M.ζ m
  refine ⟨M', hM', hmat, ?_, powTrace_length_le m hm1, powTrace_sum_le m, ?_,
    traceBitOps_le N b m hm1, encodeBitOps_poly N b m, hN, ?_, ?_, by simp⟩
  · intro i j
    rw [hmat, powMat_eq]
    exact CycJ.restrict_bits _ hZ m i j
  · intro p hp r t T
    exact (powRun_bits _ hZ m p hp r t).2.2.2 T
  · have h1 := Module.finrank_eq_card_basis B
    have : Module.finrank ℤ L.Λ = N := by simpa using h1
    omega
  · exact Nat.totient_eq_card_coprime m

/-! ### Theorem 1: the closed step bound -/

theorem bigP_two_pow (a : ℕ) (ha : 1 ≤ a) : CycE.bigP (2 ^ a) = 2 := by
  unfold CycE.bigP
  rw [Nat.primeFactors_prime_pow (by omega) Nat.prime_two]
  simp

/-- `m* = 2^(a C (k'+2)^2 + C (k'+2)^4)` at ring degree `n' = 2^(a-1)` and `r = 2`. -/
theorem mStar_pow (C a k' : ℕ) (ha : 1 ≤ a) :
    CycB.mStar C (2 ^ (a - 1)) k' 2 = 2 ^ (a * (C * (k' + 2) ^ 2) + C * (k' + 2) ^ 4) := by
  unfold CycB.mStar
  have h2 : 2 * 2 ^ (a - 1) = 2 ^ a := by
    obtain ⟨c, rfl⟩ : ∃ c, a = c + 1 := ⟨a - 1, by omega⟩
    simp [pow_succ, mul_comm]
  rw [h2, ← pow_mul, ← pow_add]

/-- **Theorem 1, number of steps, closed form.**  Under the cost bound of [1, Theorem A] (`CycB.ThmAOracleCost`)
the number of steps at ring degree `n' = 2^(a-1)` and rank `k'` with `m* = mStar C n' k' 2` is at most
`2^(2 C' (C (k'+2)^2 a + C (k'+2)^4)^2) β^C'`; and the degree chain of `ℚ(ζ_{2^a})` has steps of degree
`2` and `t + 1 ≤ a` levels. -/
theorem theorem1_closed (C : ℕ) (C' : ℝ) (a k' β : ℕ) (ha : 2 ≤ a) (hC : 1 ≤ C) (hC' : 0 ≤ C')
    (S : ℕ → ℕ → ℕ → ℝ) (hA : CycB.ThmAOracleCost C' S) (hβ : 1 ≤ β) :
    S (2 ^ (a - 1)) (CycB.mStar C (2 ^ (a - 1)) k' 2) β ≤
      (2 : ℝ) ^ (2 * C' * ((C : ℝ) * ((k' : ℝ) + 2) ^ 2 * a + C * ((k' : ℝ) + 2) ^ 4) ^ 2) * (β : ℝ) ^ C' ∧
    ∃ (t : ℕ) (D : ℕ → ℕ), CycG.DegChain 2 t D ∧ D t = 2 ^ (a - 1) ∧ t + 1 ≤ a := by
  have hn : 1 ≤ 2 ^ (a - 1) := Nat.one_le_two_pow
  refine ⟨?_, ?_⟩
  · have h3 := (CycB.theorem3 C (2 ^ (a - 1)) k' 2 β C' hC' S hA hn hC (by omega) hβ).2.2.2
    refine h3.trans ?_
    have hlog : Real.logb 2 (CycB.mStar C (2 ^ (a - 1)) k' 2) =
        (C : ℝ) * ((k' : ℝ) + 2) ^ 2 * a + C * ((k' : ℝ) + 2) ^ 4 := by
      rw [mStar_pow C a k' (by omega)]
      push_cast
      rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num)]
      push_cast; ring
    rw [hlog]
  · obtain ⟨t, D, hch, hD⟩ := CycG.exists_degChain_smooth (2 ^ a) Nat.one_le_two_pow
    rw [bigP_two_pow a (by omega)] at hch
    have htot : Nat.totient (2 ^ a) = 2 ^ (a - 1) := by
      rw [Nat.totient_prime_pow Nat.prime_two (by omega)]; simp
    rw [htot] at hD
    refine ⟨t, D, hch, hD, ?_⟩
    have h1 := hch.length_le
    rw [hD] at h1
    have : t ≤ a - 1 := (Nat.pow_le_pow_iff_right (by norm_num)).1 h1
    omega

/-- **Theorem 1, total.**  For `c = 2^a m` (`a ≥ 2`, `m` odd), `n = φ(c)`, `n' = 2^(a-1)`, `k' = k φ(m)`: the
encoding of Lemma 1 costs at most `encodeBitOps N b m` bit operations (`N = k n`), the oracle steps are at most the
closed form of `theorem1_closed` and, if `k' + 2 ≤ (ln 2n)^A`, at most `2^(18 C' C² (ln 2n)^(8A+2)) β^C'`
(quasi-polynomial in `n`); so the total is at most their sum. -/
theorem theorem1_total (C A : ℕ) (C' : ℝ) (a m k β b : ℕ) (hm : Odd m) (ha : 2 ≤ a) (hC : 1 ≤ C) (hC' : 0 ≤ C')
    (S : ℕ → ℕ → ℕ → ℝ) (hA : CycB.ThmAOracleCost C' S) (hβ : 1 ≤ β)
    (hΛ : 1 ≤ Real.log (2 * (Nat.totient (2 ^ a * m) : ℕ)))
    (hK : (((k * Nat.totient m) + 2 : ℕ) : ℝ) ≤ Real.log (2 * (Nat.totient (2 ^ a * m) : ℕ)) ^ A) :
    (encodeBitOps (k * Nat.totient (2 ^ a * m)) b m : ℝ) +
        S (2 ^ (a - 1)) (CycB.mStar C (2 ^ (a - 1)) (k * Nat.totient m) 2) β ≤
      (encodeBitOps (k * Nat.totient (2 ^ a * m)) b m : ℝ) +
        (2 : ℝ) ^ (2 * C' * ((C : ℝ) * (((k * Nat.totient m : ℕ) : ℝ) + 2) ^ 2 * a +
          C * (((k * Nat.totient m : ℕ) : ℝ) + 2) ^ 4) ^ 2) * (β : ℝ) ^ C' ∧
    S (2 ^ (a - 1)) (CycB.mStar C (2 ^ (a - 1)) (k * Nat.totient m) 2) β ≤
      (2 : ℝ) ^ (18 * C' * (C : ℝ) ^ 2 * Real.log (2 * (Nat.totient (2 ^ a * m) : ℕ)) ^ (8 * A + 2)) *
        (β : ℝ) ^ C' := by
  have hclosed := (theorem1_closed C C' a (k * Nat.totient m) β ha hC hC' S hA hβ).1
  obtain ⟨b', rfl⟩ : ∃ b', a = b' + 1 := ⟨a - 1, by omega⟩
  have htot := CycA.totient_two_pow_mul b' m hm
  have hn' : 2 ^ (b' + 1 - 1) ≤ Nat.totient (2 ^ (b' + 1) * m) := by
    rw [htot]; simp
    exact Nat.totient_pos.2 hm.pos
  refine ⟨by linarith, ?_⟩
  exact (CycJ.theorem1_steps C A C' (Nat.totient (2 ^ (b' + 1) * m)) (2 ^ (b' + 1 - 1))
    (k * Nat.totient m) β Nat.one_le_two_pow hn' hC hC' S hA hβ hΛ hK).2.2

/-! ### Non-vacuity -/

/-- The run is not vacuous: `Z = [[2,1],[0,2]]` has entries at most `2^2`; for `m = 3` the run is
`(0,0), (0,1), (1,1), (2,1)` (four products, `2 (log₂ 3 + 1) = 4`), the result is `Z^3 = [[8,12],[0,8]]`, and
its entries are at most `2^(3 (2 + 2))`. -/
theorem powRun_content :
    ∃ Z : Matrix (Fin 2) (Fin 2) ℤ, (∀ i j, |Z i j| ≤ 2 ^ 2) ∧ powTrace 3 = [(0, 0), (0, 1), (1, 1), (2, 1)] ∧
      powMat Z 3 = !![8, 12; 0, 8] ∧ (∀ i j, |powMat Z 3 i j| ≤ 2 ^ (3 * (2 + 2))) ∧
      (powTrace 3).length ≤ 2 * (Nat.log 2 3 + 1) := by
  refine ⟨!![2, 1; 0, 2], ?_, ?_, ?_, ?_, powTrace_length_le 3 (by norm_num)⟩
  · intro i j; fin_cases i <;> fin_cases j <;> norm_num
  · simp [powTrace]
  · rw [powMat_eq]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [pow_succ, Matrix.mul_apply, Fin.sum_univ_two]
  · intro i j
    rw [powMat_eq]
    refine CycJ.restrict_bits _ ?_ 3 i j
    intro i j; fin_cases i <;> fin_cases j <;> norm_num
  
/-- The size hypothesis is needed: for `Z = [8]` (`N = 1`) the entry `8` exceeds `2^1`, and the conclusion
`|Z^1| ≤ 2^(1 (1 + 1))` of `powRun_bits` fails. -/
theorem powRun_fails :
    ¬ (∀ i j, |(!![8] : Matrix (Fin 1) (Fin 1) ℤ) i j| ≤ 2 ^ 1) ∧
    ¬ (∀ i j, |((!![8] : Matrix (Fin 1) (Fin 1) ℤ) ^ 1) i j| ≤ 2 ^ (1 * (1 + 1))) := by
  constructor
  · intro h; have := h 0 0; norm_num at this
  · intro h; have := h 0 0; norm_num at this

theorem mod12_matrix :
    LinearMap.toMatrix (Pi.basisFun ℤ (Fin 4)) (Pi.basisFun ℤ (Fin 4)) CycA.mod12.ζ = CycA.Z12 := by
  rw [LinearMap.toMatrix_eq_toMatrix']
  exact LinearMap.toMatrix'_toLin' CycA.Z12

/-- `lemma1_encoding` is not vacuous: the module lattice of conductor `12 = 2^2 · 3`, rank `1`, with the
standard basis (`N = 4`) and `b = 1`; the new lattice has conductor `4`, rank `φ(3) = 2`, `n' = 2`. -/
theorem lemma1_encoding_content :
    ∃ M' : CycA.ModLat CycA.euc12 (2 ^ 2) (1 * Nat.totient 3),
      M'.ζ = CycA.mod12.ζ ^ 3 ∧
      (∀ i j, |LinearMap.toMatrix (Pi.basisFun ℤ (Fin 4)) (Pi.basisFun ℤ (Fin 4)) M'.ζ i j| ≤ 2 ^ (3 * (4 + 1))) ∧
      (powTrace 3).length ≤ 4 ∧
      traceBitOps 4 (3 * (4 + 1)) (powTrace 3) ≤ encodeBitOps 4 1 3 ∧
      4 = (1 * Nat.totient 3) * 2 ^ (2 - 1) := by
  have hZ : ∀ i j, |LinearMap.toMatrix (Pi.basisFun ℤ (Fin 4)) (Pi.basisFun ℤ (Fin 4)) CycA.mod12.ζ i j| ≤ 2 ^ 1 := by
    rw [mod12_matrix]
    intro i j; fin_cases i <;> fin_cases j <;> norm_num [CycA.Z12]
  obtain ⟨M', h1, -, h3, h4, -, -, h7, -, -, h10, -⟩ :=
    lemma1_encoding (L := CycA.euc12) 2 3 1 le_rfl (by decide) CycA.mod12 (Pi.basisFun ℤ (Fin 4)) hZ
  refine ⟨M', h1, h3, ?_, h7, ?_⟩
  · have := powTrace_length_le 3 (by norm_num)
    have h : Nat.log 2 3 = 1 := by decide
    omega
  · simpa using h10

/-- `theorem1_closed` is not vacuous: `S = 0` satisfies the cost bound and the step bound holds for
`a = 2`, `k' = 2`, `C = C' = 1`, `β = 1`. -/
theorem theorem1_closed_content :
    ∃ S : ℕ → ℕ → ℕ → ℝ, CycB.ThmAOracleCost 1 S ∧
      S (2 ^ (2 - 1)) (CycB.mStar 1 (2 ^ (2 - 1)) 2 2) 1 ≤
        (2 : ℝ) ^ (2 * (1 : ℝ) * (((1 : ℕ) : ℝ) * (((2 : ℕ) : ℝ) + 2) ^ 2 * (2 : ℕ) +
          ((1 : ℕ) : ℝ) * (((2 : ℕ) : ℝ) + 2) ^ 4) ^ 2) * (((1 : ℕ) : ℝ)) ^ (1 : ℝ) ∧
      ∃ (t : ℕ) (D : ℕ → ℕ), CycG.DegChain 2 t D ∧ D t = 2 ^ (2 - 1) ∧ t + 1 ≤ 2 :=
  ⟨fun _ _ _ => 0, CycB.theorem3_content.1,
    theorem1_closed 1 1 2 2 1 le_rfl le_rfl zero_le_one _ CycB.theorem3_content.1 le_rfl⟩

/-- The cost hypothesis is needed in `theorem1_closed`: `S = 5` violates it for `C' = 0` and exceeds the bound
`2^0 · 1^0 = 1`. -/
theorem theorem1_closed_needs_cost :
    ¬ CycB.ThmAOracleCost 0 (fun _ _ _ => 5) ∧
    ¬ ((fun (_ _ _ : ℕ) => (5 : ℝ)) (2 ^ (2 - 1)) (CycB.mStar 1 (2 ^ (2 - 1)) 0 2) 1 ≤
      (2 : ℝ) ^ (2 * (0 : ℝ) * (((1 : ℕ) : ℝ) * (((0 : ℕ) : ℝ) + 2) ^ 2 * (2 : ℕ) +
        ((1 : ℕ) : ℝ) * (((0 : ℕ) : ℝ) + 2) ^ 4) ^ 2) * (((1 : ℕ) : ℝ)) ^ (0 : ℝ)) := by
  constructor
  · intro h
    have := h 1 2 1 le_rfl le_rfl le_rfl
    simp at this
  · simp

/-- `theorem1_total` is not vacuous: conductor `12 = 2^2 · 3`, `k = 1`, `n = 4`, `A = 4`, `C = C' = 1`, `S = 0`. -/
theorem theorem1_total_content :
    ∃ S : ℕ → ℕ → ℕ → ℝ, CycB.ThmAOracleCost 1 S ∧
      1 ≤ Real.log (2 * (Nat.totient (2 ^ 2 * 3) : ℕ)) ∧
      (((1 * Nat.totient 3) + 2 : ℕ) : ℝ) ≤ Real.log (2 * (Nat.totient (2 ^ 2 * 3) : ℕ)) ^ 4 := by
  refine ⟨fun _ _ _ => 0, CycB.theorem3_content.1, ?_, ?_⟩
  all_goals
    have ht : Nat.totient (2 ^ 2 * 3) = 4 := by decide
    rw [ht]
    have h8 : Real.log (2 * ((4 : ℕ) : ℝ)) = 3 * Real.log 2 := by
      rw [show (2 * ((4 : ℕ) : ℝ)) = 2 ^ 3 by norm_num, Real.log_pow]; norm_num
    rw [h8]
    have := Real.log_two_gt_d9
  · linarith
  · have h2 : (2 : ℝ) ≤ 3 * Real.log 2 := by linarith
    have : (2 : ℝ) ^ 4 ≤ (3 * Real.log 2) ^ 4 := pow_le_pow_left₀ (by norm_num) h2 4
    have h3 : Nat.totient 3 = 2 := by decide
    rw [h3]; push_cast; linarith

end CycL
