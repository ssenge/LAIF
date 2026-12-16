import Mathlib
import CycA
import U12T1_Gram
import U12T1_Hn
import U12T1_Solver
set_option linter.unusedSimpArgs false
set_option linter.deprecated false
/-! Theorem 1 (conductors `2^a m`).

Let `c = 2^a m` with `a ≥ 2` and `m` odd, `n = φ(c)`, `n' = 2^(a-1)` and `k' = k φ(m)`.
Given a solver for the statements of Theorems A and B of [1] on the lattice `L` (for conductors
`2^a`), the module lattice `(L, ζ)` of conductor `c` and rank `k` is solved at `(n', k')`: the output
is correct on `L` with the factor and the number of steps of `(n', k')`, the factor is at most
`C k n` when it is at most `C k' n'`, `k' n' = k n`, and the terms of the canonical filtration
are `ℤ[ζ_c]`-submodules.
-/
open CycA Polynomial

namespace U12T1

theorem zeta_pow_neg_one {L : EucLat} (b m k : ℕ) (hm : Odd m) (M : ModLat L (2 ^ (b + 1) * m) k) :
    M.ζ ^ (2 ^ b * m) + 1 = 0 := by
  have h := congrArg (fun p => aeval M.ζ p) (cyclotomic_dvd_pow_add_one b m hm).choose_spec
  simp only [map_mul, M.root, zero_mul, map_add, map_pow, aeval_X, map_one] at h
  simpa using h

/-- The terms of a canonical filtration are stable under `ℤ[ζ]` for every isometry `ζ` of finite
order with `ζ^N = -1`, when the canonical filtration is unique. -/
theorem terms_stable {L : EucLat} (hU : HNUnique L) {c k : ℕ} (M : ModLat L c k) (N : ℕ)
    (hN : 1 ≤ N) (hζ : M.ζ ^ N + 1 = 0) {F : ℕ → Submodule ℤ L.Λ} (hF : IsHN L F) (i : ℕ)
    (p : ℤ[X]) (x : L.Λ) (hx : x ∈ F i) : aeval M.ζ p x ∈ F i := by
  refine mem_of_zeta_stable M (F i) ?_ p x hx
  intro y hy
  have hfix : (fun j => (F j).map ((zetaEquiv M N hN hζ : L.Λ ≃ₗ[ℤ] L.Λ) : L.Λ →ₗ[ℤ] L.Λ)) = F :=
    hU _ _ (isHN_map (zetaEquiv M N hN hζ) (fun x y => M.iso x y) hF) hF
  have := congrFun hfix i
  rw [← this]
  exact ⟨y, hy, rfl⟩

/-- **Theorem 1 (conductors `2^a m`).** -/
theorem theorem1 (γ : ℕ → ℕ → ℝ) (T : ℕ → ℕ → ℕ) (S : Solver) (L : EucLat)
    (hAB : ThmAB γ T S L) (hU : HNUnique L) (C : ℝ)
    (hγ : ∀ n' k', 1 ≤ n' → 1 ≤ k' → γ n' k' ≤ C * ((k' : ℝ) * n'))
    (a m k : ℕ) (ha : 2 ≤ a) (hm : Odd m) (M : ModLat L (2 ^ a * m) k) :
    ∃ (M' : ModLat L (2 ^ a) (k * Nat.totient m)) (o : Out L) (s : ℕ),
      M'.ζ = M.ζ ^ m ∧
      Correct L (γ (2 ^ (a - 1)) (k * Nat.totient m)) o ∧
      s ≤ T (2 ^ (a - 1)) (k * Nat.totient m) ∧
      (1 ≤ k → γ (2 ^ (a - 1)) (k * Nat.totient m) ≤ C * ((k : ℝ) * Nat.totient (2 ^ a * m))) ∧
      2 ^ (a - 1) * (k * Nat.totient m) = k * Nat.totient (2 ^ a * m) ∧
      (∀ i, ∀ p : ℤ[X], ∀ x ∈ o.F i, aeval M.ζ p x ∈ o.F i) := by
  obtain ⟨b, rfl⟩ : ∃ b, a = b + 1 := ⟨a - 1, by omega⟩
  have htot := totient_two_pow_mul b m hm
  have hmain := hAB (b + 1) (k * Nat.totient m) ha (restrict L b m k hm M)
  have h1 : 1 ≤ 2 ^ b * m := Nat.one_le_iff_ne_zero.2 (by have := hm.pos; positivity)
  have hkn : 2 ^ (b + 1 - 1) * (k * Nat.totient m) = k * Nat.totient (2 ^ (b + 1) * m) := by
    rw [htot]; simp; ring
  refine ⟨restrict L b m k hm M, (S L (b + 1) (k * Nat.totient m) (restrict L b m k hm M)).1,
    (S L (b + 1) (k * Nat.totient m) (restrict L b m k hm M)).2, rfl, hmain.1, hmain.2, ?_, hkn, ?_⟩
  · intro hk
    have hφ : 0 < Nat.totient m := Nat.totient_pos.2 hm.pos
    refine (hγ _ _ (Nat.one_le_two_pow) (by nlinarith)).trans (le_of_eq ?_)
    have h : ((k * Nat.totient m : ℕ) : ℝ) * ((2 ^ (b + 1 - 1) : ℕ) : ℝ) =
        (k : ℝ) * ((Nat.totient (2 ^ (b + 1) * m) : ℕ) : ℝ) := by
      exact_mod_cast (by rw [mul_comm]; exact hkn)
    rw [h]
  · intro i p x hx
    exact terms_stable hU M _ h1 (zeta_pow_neg_one b m k hm M) hmain.1.1 i p x hx

end U12T1
