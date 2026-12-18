import Mathlib
import U12S_Run

/-!
# Theorem 11(a): short vectors in the kernel of a Module-SIS matrix

For integers `1 <= d < k`, `q >= 2` and an arbitrary `A` in `R_q^{d x k}`, a vector `y != 0` of `R^k` with
`A y = 0 mod q` is computed with zero error within `2^{C log^2 m*} beta^C` steps, and it satisfies
* `‖y‖ <= Φ_{kn} (ν_c / ν'_c) q^{d/k}`,
* every coordinate of `y` in the orthonormal basis is at most `Φ^∞_{kn} (ν_c / ν'_c) q^{d/k}`,
* every coefficient of `y` is at most `μ_c Φ^∞_{kn} (ν_c / ν'_c) q^{d/k}` in absolute value.

Lean: cost model with named primitive costs.  The primitives are the filtration of the kernel (Theorem 3(a)),
the arithmetic of the widths, one Gaussian sample (Theorem 3(b), [1, Theorem B(d)]) and one test; each is
bounded by `2^{C log^2 m*} beta^C` in the hypotheses `FiltrationHyp`, `SamplerHyp` and `PrimHyp`.  Proved
here: the index of the kernel, the interval for `nd(X)`, the existence and size of the widths, the three
bounds on `y` from the tests, the probability that all `25` samples fail, and the total cost.
-/

noncomputable section

open Matrix CycH Real

namespace U12S

variable {c k d q : ℕ}

/-- **Theorem 11(a).**  Every run of the algorithm that returns `y` returns a nonzero kernel vector with
the three bounds; it returns `none` with probability less than `1/4`; and the total number of steps is at
most `2^{(C+9) log^2 m*} beta^(C+9)`.  The kernel step gives `nu_c <= nd(X) <= nu_c q^{d/k}`, and
`nu_c / nu'_c <= 1`. -/
theorem theorem11a (hc : 3 ≤ c) (hd : 1 ≤ d) (hdk : d < k) (hq : 2 ≤ q) (R : Run c k d q)
    (hC : 1 ≤ R.C) (hβ : 1 ≤ R.β)
    (hNd : R.NdHyp) (hSem : R.SemistableHyp) (hFilt : R.FiltrationHyp) (hMu : R.MuHyp)
    (hW : R.WidthHyp) (hSamp : R.SamplerHyp) (hTail : R.TailHyp) (hZero : R.ZeroHyp)
    (hPrim : R.PrimHyp) :
    (CycE.nu c ≤ R.nd R.X ∧ R.nd R.X ≤ CycE.nu c * (q : ℝ) ^ ((d : ℝ) / k)) ∧
    CycE.nu c / nuPrime c ≤ 1 ∧
    (∀ f : Fin 25 → R.Ω, ∀ y, (R.run f).res = some y →
      y ≠ 0 ∧ R.φ y = 0 ∧
      Real.sqrt (R.Fr.emb y ⬝ᵥ R.Fr.emb y) ≤
        PhiR (k * c.totient) * (CycE.nu c / nuPrime c * (q : ℝ) ^ ((d : ℝ) / k)) ∧
      (∀ m, |R.Fr.emb y m| ≤
        PhiInf (k * c.totient) * (CycE.nu c / nuPrime c * (q : ℝ) ^ ((d : ℝ) / k))) ∧
      (∀ i j, |((y i j : ℤ) : ℝ)| ≤
        R.μ * (PhiInf (k * c.totient) * (CycE.nu c / nuPrime c * (q : ℝ) ^ ((d : ℝ) / k))))) ∧
    (R.D.pi 25).pr (fun f => (R.run f).res = none) < 1 / 4 ∧
    (∀ f : Fin 25 → R.Ω, (R.run f).out.2 ≤ U12M.budget (R.C + 9) R.M R.β) := by
  haveI : NeZero q := ⟨by omega⟩
  have hk : 0 < k := by omega
  have htot : 2 ≤ c.totient := CycG.two_le_totient c hc
  have hn : 0 < c.totient := by omega
  have hν : 0 < CycE.nu c := CycE.nu_pos c
  have hpos : 0 < nuPrime c := nuPrime_pos c
  obtain ⟨hMk, hX, hfilt⟩ := hFilt
  -- (i), (ii): the interval for `nd X`
  have hnd := lambda_interval hk hn hν R.φ hNd hSem hMk hX
  have hXM : R.X ≤ R.φ.ker := by
    obtain ⟨h, -, -, -⟩ := hX
    exact h
  have hlam : R.lam' ≤ CycE.nu c / nuPrime c * (q : ℝ) ^ ((d : ℝ) / k) := by
    calc R.lam' = R.nd R.X * (nuPrime c)⁻¹ := by unfold Run.lam'; rw [div_eq_mul_inv]
      _ ≤ (CycE.nu c * (q : ℝ) ^ ((d : ℝ) / k)) * (nuPrime c)⁻¹ :=
          mul_le_mul_of_nonneg_right hnd.2 (inv_nonneg.2 hpos.le)
      _ = CycE.nu c / nuPrime c * (q : ℝ) ^ ((d : ℝ) / k) := by rw [div_eq_mul_inv]; ring
  -- the widths and the sampler
  have hW' : WidthSpec (k * c.totient) R.lam' R.ς R.τ R.τ' := hW
  obtain ⟨⟨hς, hτ, hτ'⟩, hlo, hnorm, hcoord, htau, htau'⟩ := hW'
  obtain ⟨hS, hmem, hsamp⟩ := hSamp hlo
  obtain ⟨hμ0, hμ⟩ := hMu
  have hr : 0 < k * c.totient := Nat.mul_pos hk hn
  -- Step 4: a sample passes all the tests with probability above 0.055
  have hpass : (0.055 : ℝ) < R.D.pr (fun ω => PassY R.Fr R.τ R.τ' R.μ (R.S ω)) :=
    pass_prob R.Fr R.D R.Z R.S hr hTail hμ hnorm hcoord hZero hS
  have hdraws := thm11a_draws R.D (fun ω => PassY R.Fr R.τ R.τ' R.μ (R.S ω)) hpass
  have hΦR : 0 ≤ PhiR (k * c.totient) := by unfold PhiR; positivity
  have hΦI : 0 ≤ PhiInf (k * c.totient) := by unfold PhiInf; positivity
  have hτb : R.τ ≤ PhiR (k * c.totient) * (CycE.nu c / nuPrime c * (q : ℝ) ^ ((d : ℝ) / k)) :=
    htau.trans (mul_le_mul_of_nonneg_left hlam hΦR)
  have hτ'b : R.τ' ≤ PhiInf (k * c.totient) * (CycE.nu c / nuPrime c * (q : ℝ) ^ ((d : ℝ) / k)) :=
    htau'.trans (mul_le_mul_of_nonneg_left hlam hΦI)
  refine ⟨hnd, ratio_le_one c, ?_, ?_, ?_⟩
  · intro f y hy
    obtain ⟨_, hrun, _⟩ := R.run_facts f
    obtain ⟨hp, i, hyi⟩ := hrun y hy
    obtain ⟨hy0, hn2, hco, hcf⟩ := hp
    refine ⟨hy0, ?_, ?_, ?_, ?_⟩
    · have hyX : y ∈ R.X := by rw [hyi]; exact hmem _
      exact AddMonoidHom.mem_ker.1 (hXM hyX)
    · have h2 : R.Fr.emb y ⬝ᵥ R.Fr.emb y ≤ R.τ ^ 2 := hn2
      have hs : Real.sqrt (R.Fr.emb y ⬝ᵥ R.Fr.emb y) ≤ R.τ :=
        (Real.sqrt_le_sqrt h2).trans_eq (Real.sqrt_sq hτ.le)
      exact hs.trans hτb
    · intro m
      exact (abs_le_of_sq hτ'.le (hco m)).trans hτ'b
    · intro i j
      have h1 : |((y i j : ℤ) : ℝ)| ≤ R.μ * R.τ' :=
        abs_le_of_sq (mul_nonneg hμ0 hτ'.le) (hcf i j)
      exact h1.trans (mul_le_mul_of_nonneg_left hτ'b hμ0)
  · refine lt_of_le_of_lt ((R.D.pi 25).pr_mono (fun f hf => ?_)) hdraws
    exact ((R.run_facts f).2.2.1 hf)
  · intro f
    obtain ⟨hcost, _, _⟩ := R.run_facts f
    have hM1 : 1 ≤ R.M :=
      Nat.succ_le_of_lt (CycB.mStar_pos R.C c.totient (k + 1) (CycE.bigP c) (by omega))
    have hkn : k * c.totient ≤ R.M ^ 2 := kn_le_sq_thm3 R.C c k hC hc
    have hb := budget_total (C := R.C) (M := R.M) (β := R.β) (kn := k * c.totient) hβ hM1 hkn
      hfilt hPrim.1 hsamp hPrim.2
    exact hcost.trans hb

end U12S
