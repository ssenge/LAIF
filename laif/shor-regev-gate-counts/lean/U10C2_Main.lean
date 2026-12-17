import Mathlib
import ShorB
import U10C2_Est
import U10C2_PartA
import U10C2_PartB

/-!
# Corollary 2: gate counts for multiplication and for controlled modular multiplication

Assuming Theorem 1 (multiplier circuits of size at most `K m (log m)^(1/2+ε)` for every `ε > 0`),
we build reversible circuits over the gates `not`, `cnot`, `tof`:

* (a) a circuit of at most `(8K+2) L` gates and at most `K L` ancillas mapping
  `|x, y, z⟩ ↦ |x, y, z ⊕ xy⟩` for `x, y < 2^n`, `z < 2^(2n)` (with `z = 0` this is `|x,y,0^(2n)⟩ ↦ |x,y,xy⟩`);
* (b) for an `n`-bit modulus `N` and `a` coprime to `N`, a circuit of at most `(144K+487) L` gates
  with `n + s ≤ (6K+21) L` ancillas mapping `|c, y, 0^n, 0^s⟩ ↦ |c, a^c y mod N, 0^n, 0^s⟩`
  for every bit `c` and every `y < N`.

Here `L = n (log n)^(1/2+ε)`, `ε ∈ (0, 1/2]`, and the statement holds for all `n ≥ n0`.
-/

namespace U10C2

open ShorB

/-- Theorem 1, the cited result used as hypothesis: for every `ε > 0` there are `K` and `N` such that
for all `n ≥ N` some circuit of size at most `K n (log n)^(1/2+ε)` multiplies two `n`-bit numbers. -/
def T1Stmt : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ K : ℝ, ∃ N : ℕ, ∀ n ≥ N, ∃ c : List Ins, ValidC c (2 * n) ∧ ComputesMul n c ∧
    (sizeC c : ℝ) ≤ K * n * (Real.log n) ^ (1 / 2 + ε)

/-- The size scale `L = n (log n)^(1/2+ε)`. -/
noncomputable def Lb (n : ℕ) (ε : ℝ) : ℝ := n * (Real.log n) ^ (1 / 2 + ε)

lemma t1_of_assumption1 (h : Assumption1) : T1Stmt := fun _ hε => theorem1 h hε

/-- Corollary 2. -/
theorem corollary2 (hT : T1Stmt) (ε : ℝ) (hε : 0 < ε) (hε2 : ε ≤ 1 / 2) :
    ∃ K : ℝ, 1 ≤ K ∧ ∃ n0 : ℕ, 6 ≤ n0 ∧ ∀ n ≥ n0,
      (∃ (C : List RG) (w : ℕ), (∀ g ∈ C, g.Wf (4 * n + w)) ∧
        (C.length : ℝ) ≤ (8 * K + 2) * Lb n ε ∧ (w : ℝ) ≤ K * Lb n ε ∧
        ∀ x y z : ℕ, x < 2 ^ n → y < 2 ^ n → z < 2 ^ (2 * n) →
          runR C (regsA n x y z) = regsA n x y (z ^^^ (x * y))) ∧
      (∀ N a : ℕ, 2 ^ (n - 1) ≤ N → N < 2 ^ n → Nat.Coprime a N →
        ∃ (C : List RG) (m : ℕ), (∀ g ∈ C, g.Wf m) ∧ 2 * n + 1 ≤ m ∧
          ((n + (m - (2 * n + 1)) : ℕ) : ℝ) ≤ (6 * K + 21) * Lb n ε ∧
          (C.length : ℝ) ≤ (144 * K + 487) * Lb n ε ∧
          ∀ (c : Bool) (y : ℕ), y < N →
            runR C (regsB n c y 0) = regsB n c (bif c then a * y % N else y) 0) := by
  obtain ⟨K0, N0, hK0⟩ := hT ε hε
  refine ⟨max K0 1, le_max_right _ _, max N0 6, le_max_right _ _, fun n hn => ?_⟩
  have hn6 : 6 ≤ n := le_trans (le_max_right _ _) hn
  have hnN : N0 ≤ n := le_trans (le_max_left _ _) hn
  have h2n : N0 ≤ 2 * n := by omega
  obtain ⟨c1, hv1, hm1, hs1⟩ := hK0 n hnN
  obtain ⟨c2, hv2, hm2, hs2⟩ := hK0 (2 * n) h2n
  set K := max K0 1 with hK
  have hK1 : 1 ≤ K := le_max_right _ _
  have hKK : K0 ≤ K := le_max_left _ _
  have hnr : (6 : ℝ) ≤ n := by exact_mod_cast hn6
  have hLn : (n : ℝ) ≤ Lb n ε := n_le_L (by omega) _ (by linarith)
  have hL0 : 0 ≤ Lb n ε := by linarith
  have e1 : (sizeC c1 : ℝ) ≤ K * Lb n ε := by
    have hp : 0 ≤ (n : ℝ) * (Real.log n) ^ (1 / 2 + ε) := hL0
    calc (sizeC c1 : ℝ) ≤ K0 * n * (Real.log n) ^ (1 / 2 + ε) := hs1
      _ = K0 * ((n : ℝ) * (Real.log n) ^ (1 / 2 + ε)) := by ring
      _ ≤ K * Lb n ε := by unfold Lb; exact mul_le_mul_of_nonneg_right hKK hp
  have e2 : (sizeC c2 : ℝ) ≤ 4 * (K * Lb n ε) := by
    have hp : 0 ≤ ((2 * n : ℕ) : ℝ) * (Real.log ((2 * n : ℕ) : ℝ)) ^ (1 / 2 + ε) := by
      apply mul_nonneg (by positivity)
      apply Real.rpow_nonneg
      apply Real.log_nonneg
      have : ((2 * n : ℕ) : ℝ) = 2 * n := by push_cast; ring
      rw [this]; linarith
    have h' : (sizeC c2 : ℝ) ≤ K * ((2 * n : ℕ) : ℝ) * (Real.log ((2 * n : ℕ) : ℝ)) ^ (1 / 2 + ε) := by
      calc (sizeC c2 : ℝ) ≤ K0 * ((2 * n : ℕ) : ℝ) * (Real.log ((2 * n : ℕ) : ℝ)) ^ (1 / 2 + ε) := hs2
        _ = K0 * (((2 * n : ℕ) : ℝ) * (Real.log ((2 * n : ℕ) : ℝ)) ^ (1 / 2 + ε)) := by ring
        _ ≤ K * (((2 * n : ℕ) : ℝ) * (Real.log ((2 * n : ℕ) : ℝ)) ^ (1 / 2 + ε)) :=
            mul_le_mul_of_nonneg_right hKK hp
        _ = _ := by ring
    exact double_bound (by omega) K (by linarith) ε hε hε2 _ h'
  have hKL : 0 ≤ K * Lb n ε := by positivity
  refine ⟨?_, ?_⟩
  · obtain ⟨C, w, hw, hl, hwb, hrun⟩ := partA_core n (by omega) c1 hv1 hm1
    refine ⟨C, w, hw, ?_, ?_, hrun⟩
    · have : (C.length : ℝ) ≤ 8 * (sizeC c1 : ℝ) + 2 * n := by exact_mod_cast hl
      nlinarith
    · have : (w : ℝ) ≤ sizeC c1 := by exact_mod_cast hwb
      linarith
  · intro N a hN1 hN2 hcop
    have H : BHyp n N c1 c2 := ⟨by omega, hN1, hN2, hv1, hm1, hv2, hm2⟩
    obtain ⟨C, m, hw, hm0, hmB, hlen, hrun⟩ := partB_core H hcop
    refine ⟨C, m, hw, hm0, ?_, ?_, hrun⟩
    · have hB : ((sizeB n c1 c2 : ℕ) : ℝ) = 2 * (sizeC c1 : ℝ) + sizeC c2 + (4 * n + 1)
          + 10 * (n + 1) + 3 * n := by
        simp only [sizeB]; push_cast; ring
      have : ((n + (m - (2 * n + 1)) : ℕ) : ℝ) ≤ n + ((sizeB n c1 c2 : ℕ) : ℝ) + 2 := by
        have : n + (m - (2 * n + 1)) ≤ n + sizeB n c1 c2 + 2 := by omega
        exact_mod_cast this
      nlinarith
    · have hB : ((sizeB n c1 c2 : ℕ) : ℝ) = 2 * (sizeC c1 : ℝ) + sizeC c2 + (4 * n + 1)
          + 10 * (n + 1) + 3 * n := by
        simp only [sizeB]; push_cast; ring
      have : (C.length : ℝ) ≤ 24 * ((sizeB n c1 c2 : ℕ) : ℝ) + 6 * n + 2 := by exact_mod_cast hlen
      nlinarith

end U10C2
