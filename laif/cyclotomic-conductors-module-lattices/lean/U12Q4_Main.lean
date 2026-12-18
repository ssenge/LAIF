import Mathlib
import CycF
import U12Q4_Chain
import U12Q4_Trace
import U12Q4_Trunc
import U12Q4_Tail
import U12Q4_Final

/-! # Subspace avoidance, truncation and the final constants (arithmetic)

Main theorem `subspace_avoidance_arith`.  Inputs of the theory of Gaussians on lattices:
`Lemma56Hyp` (Lemma 5.6 summed over the answers), `LargeWidthsHyp` (large widths),
`Fact23cHyp` (tail of the Gaussian sample), `DrawFailHyp` (failure of the draw of the family `g`),
and the orthogonality bound for the conditional expectation.  Everything else is proved.
-/

open Matrix Polynomial Finset

namespace U12Q4

open Classical

variable {Ω : Type*} [Fintype Ω]

/-- The constants of the strong trial: `0.99 · 0.494 ≥ 1.1 · 0.4`, `2 · 10^{-4} ≤ 0.4/200`,
`0.494 ≥ 1.1 · 0.4`, and `0.495 - 10^{-4} ≥ 0.494`. -/
theorem final_constants :
    (11 / 10 : ℝ) * (4 / 10) ≤ 99 / 100 * (494 / 1000) ∧ (2 : ℝ) / 10 ^ 4 ≤ (4 / 10) / 200 ∧
    (11 / 10 : ℝ) * (4 / 10) ≤ 494 / 1000 ∧ (494 : ℝ) / 1000 ≤ 495 / 1000 - 1 / 10 ^ 4 := by
  norm_num

/-- Failure of the draw of the family `g` (Lemma 13(b) of the module reduction): the probability
`pFail` of not finding a family with determinant prime to `p` is at most `1/100`. -/
def DrawFailHyp (pFail : ℝ) : Prop := 0 ≤ pFail ∧ pFail ≤ 1 / 100

lemma nrm_smul' {n : ℕ} (c : ℝ) (v : Fin n → ℝ) : CycF.nrm (c • v) = |c| * CycF.nrm v := by
  unfold CycF.nrm CycF.nsq
  rw [smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul,
    show c * (c * (v ⬝ᵥ v)) = c ^ 2 * (v ⬝ᵥ v) by ring, Real.sqrt_mul (sq_nonneg c),
    Real.sqrt_sq_eq_abs]

/-- The event `χ = 1` and `‖u‖ > b s`. -/
def bigEv (chi : Ω → Prop) (b s : ℝ) (u2 : Ω → ℝ) : Ω → Prop :=
  fun ω => chi ω ∧ (b * s) ^ 2 < u2 ω

/-- **Subspace avoidance, truncation and final constants.**

Data: the finite model `P` of the randomness at `b = 0`; for the answer `z ω` of the oracle
(`‖z‖² = nz`, `∑ sigmaSq = S`), `û = uh` with `‖û‖² = ‖u‖²/(s² ‖z‖²)`; the random matrix `R`
before step 5, its truncation at the event `E`; the trace of the compression to the span `P'` of
the lattice is computed by the trace formula of Lemma 24(b).

Conclusions, with `κ = 0.4 δ`:
(i) conditionally on a successful draw, `tr E[R'] + 10 p_S ≥ 0.494 δ`;
(ii) unconditionally, `tr E[R''] + 10 p_S'' ≥ 1.1 κ`;
(iii) `‖E[R'']ᵀ w‖ ≤ κ ‖w‖ / (200 n²)` for the vectors `w` of the span `W`. -/
theorem subspace_avoidance_arith {Z : Type*} [Fintype Z] {n m c k' mz : ℕ} (hn : 2 ≤ n)
    (hm : 1 ≤ m) (hc : 0 < c) {δ ε Υ C0 T s b β2 τ2 pFail pS Fp : ℝ}
    (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) (hΥ : 0 ≤ Υ) (hC0 : 1 ≤ C0)
    (hε : ε ≤ δ / (10 ^ 5 * (n : ℝ) ^ 3 * (m : ℝ) ^ 2))
    (hs : 0 < s) (hb0 : 0 ≤ b) (hbβ : β2 * n ≤ b ^ 2) (hk0 : (0 : ℝ) ≤ k') (hkτ : k' * τ2 ≤ n)
    (ζ P' : Matrix (Fin n) (Fin n) ℝ) (hζ : ζᵀ * ζ = 1) (hΦ : aeval ζ (cyclotomic c ℝ) = 0)
    (hTr : CycF.TraceFormula c k' ζ P')
    (P : Wts Ω) (chi inS : Ω → Prop) (ans : Ω → Z)
    (z : Ω → Fin mz → ℝ[X]) (nz u2 : Ω → ℝ) (uh : Ω → Fin n → ℝ)
    (hz : ∀ ω, chi ω → 0 < nz ω ∧ nz ω ≤ β2 ∧ (∑ i, CycF.sigmaSq c (z ω i)) ≤ τ2 * nz ω ∧
      0 ≤ u2 ω)
    (hP' : ∀ ω, P' *ᵥ uh ω = uh ω) (huh : ∀ ω, uh ω ⬝ᵥ uh ω = u2 ω / (s ^ 2 * nz ω))
    (R : Ω → Matrix (Fin n) (Fin n) ℝ) (f f' : Ω → ℝ)
    (htrE : trace (exM P R) =
      (P.ex (fun ω => trace (P' * R0 n (ind chi ω) (nz ω) (uh ω) (CycF.Sigma ζ (z ω)))) +
        (Fp - P.pr chi)) / 2)
    (hp : pS = 1 / 2 * P.pr (fun ω => chi ω ∧ ¬ bigEv chi b s u2 ω ∧ ¬ inS ω))
    (hL56 : Lemma56Hyp P chi inS ans) (hLW : LargeWidthsHyp n m ε δ Fp)
    (hR : P.ex (fun ω => fnsq (R ω)) ≤ C0 * (Υ + 1) ^ 2 * ((m : ℝ) * n) ^ 2)
    (hf : Fact23cHyp P f (m * n)) (hf' : Fact23cHyp P f' (m * n))
    (hT : Tthr n m δ Υ C0 ≤ T)
    (W : (Fin n → ℝ) → Prop)
    (hOrth : ∀ w : Fin n → ℝ, W w → CycF.nrm (w ᵥ* exM P R) ≤ 1 / 10 ^ 4 * δ / (n : ℝ) ^ 2 * CycF.nrm w)
    (hDF : DrawFailHyp pFail) :
    494 / 1000 * δ ≤ trace (exM P (trunc (fun ω => T < f ω ∨ T < f' ω) R)) + 10 * pS ∧
    11 / 10 * (4 / 10 * δ) ≤ (1 - pFail) * trace (exM P (trunc (fun ω => T < f ω ∨ T < f' ω) R)) +
      10 * ((1 - pFail) * pS) ∧
    ∀ w : Fin n → ℝ, W w → CycF.nrm (w ᵥ* ((1 - pFail) • exM P (trunc (fun ω => T < f ω ∨ T < f' ω) R)))
      ≤ (4 / 10 * δ) / (200 * (n : ℝ) ^ 2) * CycF.nrm w := by
  have hn1 : 1 ≤ n := by omega
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn1
  set tr0 : Ω → ℝ := fun ω => trace (P' * R0 n (ind chi ω) (nz ω) (uh ω) (CycF.Sigma ζ (z ω)))
    with htr0def
  have htr0 : ∀ ω, tr0 ω = 8 / 5 * ind chi ω *
      (2 * Real.pi * (u2 ω / (s ^ 2 * nz ω)) - k' * (∑ i, CycF.sigmaSq c (z ω i)) / nz ω) / n := by
    intro ω
    simp only [htr0def]
    rw [trace_R0_module hc hζ hΦ hTr (z ω) n (ind chi ω) (nz ω) (uh ω) (hP' ω), huh]
  have hbig : ∀ ω, bigEv chi b s u2 ω → chi ω := fun ω h => h.1
  have h1 : ∀ ω, -(8 / 5) * ind chi ω ≤ tr0 ω := by
    intro ω
    by_cases hc' : chi ω
    · obtain ⟨hnz, hzb, hS, hu⟩ := hz ω hc'
      rw [htr0]
      have hi : ind chi ω = 1 := by simp [ind, hc']
      rw [hi]
      have := trace_lower_pt (chi := 1) (by norm_num) (by norm_num) (uh2 := u2 ω / (s ^ 2 * nz ω))
        (T := k' * ∑ i, CycF.sigmaSq c (z ω i)) (nz := nz ω) (n := n) hnpos hnz
        (eff_rank_le hnz hk0 hS hkτ) (by positivity)
      simpa using this
    · have hi : ind chi ω = 0 := by simp [ind, hc']
      rw [htr0, hi]; simp
  have h2 : ∀ ω, bigEv chi b s u2 ω → 8 / 5 * (2 * Real.pi - 1) ≤ tr0 ω := by
    intro ω hB
    obtain ⟨hc', hbs⟩ := hB
    obtain ⟨hnz, hzb, hS, hu⟩ := hz ω hc'
    have hi : ind chi ω = 1 := by simp [ind, hc']
    rw [htr0, hi]
    have hgt := uhat_sq_gt hs hnz hzb hb0 hbβ hnpos.le hbs
    have := trace_lower_big (uh2 := u2 ω / (s ^ 2 * nz ω)) (T := k' * ∑ i, CycF.sigmaSq c (z ω i))
      (nz := nz ω) (n := n) hnpos hnz (eff_rank_le hnz hk0 hS hkτ) hgt
    exact this
  -- the chain
  have htr := trace_chain P chi (bigEv chi b s u2) hbig tr0 h1 h2 (Fp := Fp) (trE := trace (exM P R)) htrE
  have hav := lemma56_sum P chi inS ans hL56
  have hpS := pS_lower P chi (bigEv chi b s u2) inS hbig hp hav
  have hFp := largeWidths_bound hn1 hm hδ0.le hε hLW
  have hch := chain_numbers (P.pr_nonneg _) (P.pr_nonneg _) htr hpS hFp
  -- the truncation
  have htrunc := truncation_trace hn hm hδ0 hδ1 hΥ hC0 P R f f' hR hf hf' hT
  have hcond : 494 / 1000 * δ ≤ trace (exM P (trunc (fun ω => T < f ω ∨ T < f' ω) R)) + 10 * pS := by
    have := hch.2.2
    have h := final_constants
    have : 0 < δ := hδ0
    nlinarith [hch.2.2, htrunc]
  refine ⟨hcond, ?_, ?_⟩
  · obtain ⟨hp0, hp1⟩ := hDF
    have hq : (0 : ℝ) ≤ 494 / 1000 * δ := by positivity
    have hx : 0 ≤ trace (exM P (trunc (fun ω => T < f ω ∨ T < f' ω) R)) + 10 * pS := by linarith
    have : (1 - pFail) * (trace (exM P (trunc (fun ω => T < f ω ∨ T < f' ω) R)) + 10 * pS) ≥
        99 / 100 * (494 / 1000 * δ) := by
      calc (1 - pFail) * (trace (exM P (trunc (fun ω => T < f ω ∨ T < f' ω) R)) + 10 * pS)
          ≥ 99 / 100 * (trace (exM P (trunc (fun ω => T < f ω ∨ T < f' ω) R)) + 10 * pS) :=
            mul_le_mul_of_nonneg_right (by linarith) hx
        _ ≥ 99 / 100 * (494 / 1000 * δ) := by linarith
    nlinarith [final_constants.1]
  · intro w hw'
    obtain ⟨hp0, hp1⟩ := hDF
    have hO := truncation_orth hn hm hδ0 hδ1 hΥ hC0 P R f f' hR hf hf' hT w
    have hO2 := hOrth w hw'
    rw [Matrix.vecMul_smul, nrm_smul', abs_of_nonneg (by linarith : (0 : ℝ) ≤ 1 - pFail)]
    have hw := CycF.nrm_nonneg w
    have hq : (0 : ℝ) ≤ 1 / 10 ^ 4 * δ / (n : ℝ) ^ 2 := by positivity
    have e : (4 / 10 * δ) / (200 * (n : ℝ) ^ 2) = 2 * (1 / 10 ^ 4 * δ / (n : ℝ) ^ 2) * 10 := by
      field_simp; ring
    have h3 : CycF.nrm (w ᵥ* exM P (trunc (fun ω => T < f ω ∨ T < f' ω) R)) ≤
        2 * (1 / 10 ^ 4 * δ / (n : ℝ) ^ 2) * CycF.nrm w := by linarith
    have h4 : (1 - pFail) * CycF.nrm (w ᵥ* exM P (trunc (fun ω => T < f ω ∨ T < f' ω) R)) ≤
        1 * (2 * (1 / 10 ^ 4 * δ / (n : ℝ) ^ 2) * CycF.nrm w) :=
      mul_le_mul (by linarith) h3 (CycF.nrm_nonneg _) (by norm_num)
    rw [e]
    nlinarith [mul_nonneg hq hw]

end U12Q4
