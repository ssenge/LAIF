import Mathlib
import U05C2_Final3

/-!
# Corollary 2: quantum factoring under the divisor hypothesis

Under `D(α, β)` and the cited cost statements, with `γ = max α β`, the expected number of bit operations of the
algorithm on a polynomial of degree `n ≥ 2` over a field with `q` elements is at most
`n ^ (1 + γ/(1+γ) + ε(n)) * (log₂ q + 2) ^ C0`, where `ε(n) → 0` and `C0` do not depend on `q`, `n` or the input.
-/

universe u

namespace U05C2
open Filter Topology

theorem tpar_ge_of_large {γ : ℝ} (hγ : 0 ≤ γ) {t0 n : ℕ} (h : (t0 : ℝ) ^ (1 + γ) ≤ n) : t0 ≤ tpar γ n := by
  have h1 : (t0 : ℝ) ≤ (n : ℝ) ^ (1 / (1 + γ)) := by
    have h0 : (0 : ℝ) ≤ (t0 : ℝ) ^ (1 + γ) := by positivity
    calc (t0 : ℝ) = ((t0 : ℝ) ^ (1 + γ)) ^ (1 / (1 + γ)) := by
          rw [← Real.rpow_mul (by positivity)]; field_simp; simp
      _ ≤ (n : ℝ) ^ (1 / (1 + γ)) := Real.rpow_le_rpow h0 h (by positivity)
  have : (t0 : ℝ) ≤ tpar γ n := h1.trans (Nat.le_ceil _)
  exact_mod_cast this

/-- The expected cost of the algorithm: the classical fallback below `n0`, the cost of the run otherwise. -/
noncomputable def algCost (P : Prims) {α β : ℝ} {prep : ℕ → ℕ → ℝ} (D : DivisorData α β prep) (n0 c7 : ℕ)
    {K : Type u} [Field K] (n : ℕ) (L : ℝ) (run : Run K n (tpar (max α β) n) (GC D (max α β) n) c7) : ℝ :=
  if n < n0 then P.Cfb n L else mainCost P D run L

section
variable {P : Prims} (U : UData P) {α β : ℝ} {prep : ℕ → ℕ → ℝ} (D : DivisorData α β prep) (γ : ℝ)

theorem mainBound_eq {n : ℕ} (c7 : ℕ) (L : ℝ) (h : D.t0 ≤ tpar γ n) :
    mainBound U D n (tpar γ n) c7 (GC D γ n) L = mainBoundC U D γ c7 n L := by
  unfold mainBound mainBoundC preCost
  simp only [cC, NC, bC, numProgC, sizeProgC, bitBC, NN, prepC, if_pos h]
  push_cast
  ring

end

/-- **Corollary 2.** Assume `D(α, β)` with `α, β ≥ 0`, the cited cost statements, and the depth constant `c7` of
[1, Lemma 7]. Put `γ = max α β`. There are sets `S`, `T` as in `D(α, β)`, a degree `n0`, a function
`ε(n) → 0` and an exponent `C0` such that, for every finite field `K` with `q` elements, every `n ≥ 2` and every
run of the algorithm on a polynomial of degree at most `n` (with `t = ⌈n ^ (1/(1+γ))⌉`), the expected number of
bit operations is at most `n ^ (1 + γ/(1+γ) + ε(n)) * (log₂ q + 2) ^ C0`. Below `n0` the cost is that of a
classical algorithm. `ε` and `C0` do not depend on `q`, `n` or the run. -/
theorem corollary2 {α β : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β) (P : Prims) (hC : Cited P) {prep : ℕ → ℕ → ℝ}
    (hD : DivisorHyp α β prep) (c7 : ℕ) :
    ∃ (D : DivisorData α β prep) (n0 : ℕ) (ε : ℕ → ℝ) (C0 : ℕ),
      (∀ n, 0 ≤ ε n) ∧ Tendsto ε atTop (𝓝 0) ∧
      ∀ (K : Type u) [Field K] [Fintype K] [DecidableEq K] (n : ℕ), 2 ≤ n →
        ∀ run : Run K n (tpar (max α β) n) (GC D (max α β) n) c7,
          algCost P D n0 c7 n (Real.logb 2 (Fintype.card K) + 2) run ≤
            (n : ℝ) ^ (1 + max α β / (1 + max α β) + ε n) * (Real.logb 2 (Fintype.card K) + 2) ^ C0 := by
  obtain ⟨D⟩ := hD
  obtain ⟨U⟩ := hC.udata
  set γ := max α β with hγdef
  have hγ : 0 ≤ γ := le_max_of_le_left hα
  obtain ⟨k, Cfb, hfb⟩ := hC.fallback
  set n0 := ⌈(D.t0 : ℝ) ^ (1 + γ)⌉₊ + 1 with hn0
  set F : ℕ → ℝ → ℝ := fun n L => mainBoundC U D γ c7 n L + ((n0 : ℝ) + 1) ^ k * L ^ Cfb with hF
  have hB : Bnd (1 + γ / (1 + γ)) F := by
    have h1 := bnd_mainBoundC U D hγ hα hβ (le_max_left _ _) (le_max_right _ _) c7 hC.multi
    have h2 : Bnd 0 (fun (_ : ℕ) (L : ℝ) => ((n0 : ℝ) + 1) ^ k * L ^ Cfb) :=
      Bnd.mulE (bnd_const _ (by positivity)) (bnd_powL Cfb) (by simp)
    exact Bnd.addE h1 h2 le_rfl (by have : 0 ≤ γ / (1 + γ) := by positivity
                                    linarith)
  obtain ⟨C0, ε, hε0, hεt, hε⟩ := exists_eps_of_bnd hB
  refine ⟨D, n0, ε, C0, hε0, hεt, ?_⟩
  intro K _ _ _ n hn run
  set L := Real.logb 2 (Fintype.card K) + 2 with hL
  have hL2 : 2 ≤ L := by
    have : 0 ≤ Real.logb 2 (Fintype.card K) :=
      Real.logb_nonneg (by norm_num) (by exact_mod_cast Fintype.card_pos)
    linarith
  have hn1 : 1 ≤ n := by omega
  have hmain0 : 0 ≤ mainBoundC U D γ c7 n L := (bnd_mainBoundC U D hγ hα hβ (le_max_left _ _) (le_max_right _ _) c7
    hC.multi).nonneg hn1 hL2
  refine le_trans ?_ (hε n hn L hL2)
  unfold algCost
  split_ifs with hlt
  · obtain ⟨_, hcf⟩ := hfb n L hL2
    have h1 : ((n : ℝ) + 1) ^ k ≤ ((n0 : ℝ) + 1) ^ k := by
      apply pow_le_pow_left₀ (by positivity)
      have : (n : ℝ) ≤ n0 := by exact_mod_cast hlt.le
      linarith
    have hLC : 0 ≤ L ^ Cfb := by positivity
    simp only [hF]
    nlinarith [mul_le_mul_of_nonneg_right h1 hLC]
  · have hlt' : n0 ≤ n := not_lt.1 hlt
    have hbig : (D.t0 : ℝ) ^ (1 + γ) ≤ n := by
      have : ((⌈(D.t0 : ℝ) ^ (1 + γ)⌉₊ : ℕ) : ℝ) ≤ n := by
        exact_mod_cast (by omega : ⌈(D.t0 : ℝ) ^ (1 + γ)⌉₊ ≤ n)
      exact (Nat.le_ceil _).trans this
    have ht0 : D.t0 ≤ tpar γ n := tpar_ge_of_large hγ hbig
    have ht1 : 1 ≤ tpar γ n := one_le_tpar hγ hn1
    have hsz : 1 ≤ sizeProg D (tpar γ n) := by
      unfold sizeProg
      have h1 := lenProd_pos (D.S (tpar γ n)) (fun p hp => (D.shape _ ht0 p (List.mem_append_left _ hp)).2)
      omega
    have hRops : 0 ≤ P.Rops (sizeProg D (tpar γ n)) := by
      have := hC.multi.nonneg hsz hL2
      simpa using this
    have hprep : 0 ≤ prep n (tpar γ n) := (D.compute _ n ht0 (tpar_le_n hγ hn1)).1
    have h1 := mainCost_le U D run ht1 hL2 hn1 hRops hprep
    rw [mainBound_eq U D γ c7 L ht0] at h1
    have hpos : 0 ≤ ((n0 : ℝ) + 1) ^ k * L ^ Cfb := by positivity
    simp only [hF]
    linarith

end U05C2
