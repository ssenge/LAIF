import Mathlib
import U11C4_Iter
/-! The restricted one-round statement in a concrete lattice world.

The lattice of conductor `c` and rank `d` is `ℤ^d` in `ℝ^d` (module `MlweJ`).  The smoothing
parameter of `ℤ^d` is at least `√(ln(1/ε)/π)`: the dual vector `e₀` alone has Gaussian mass
`exp(-π s²)`.  Hence the standard basis is an output within every factor
`f ≥ √(π/ln(1/ε))`.  With `C₁ = 1` and `C_e = 10` all factors that occur in rounds of the
iteration (`1/s(r/q) ≥ 2 C₁ κ`, `κ² ≥ ln(1/ε)`) exceed this bound, so `Prop22Fl` holds for every
solver world, and Corollary 6 follows with the concrete output predicate. -/
open Real MlweC MlweE MlweH MlweJ

namespace U11C4

/-- `e_i` is a dual vector of the lattice `ℤ^d`. -/
lemma basis_mem_dual {d : ℕ} (i : Fin d) :
    EuclideanSpace.basisFun (Fin d) ℝ i ∈ dualSet (lat (fun j : Fin d => EuclideanSpace.basisFun (Fin d) ℝ j)) := by
  intro x hx
  unfold lat at hx
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨j, rfl⟩ := hx
    by_cases h : i = j
    · exact ⟨1, by simp [h]⟩
    · exact ⟨0, by simp [EuclideanSpace.inner_single_left, h]⟩
  | zero => exact ⟨0, by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨a, ha⟩ := hx; obtain ⟨b, hb⟩ := hy
    exact ⟨a + b, by rw [inner_add_right, ha, hb]; push_cast; ring⟩
  | smul a x _ hx =>
    obtain ⟨b, hb⟩ := hx
    exact ⟨a * b, by rw [← Int.cast_smul_eq_zsmul ℝ a x, inner_smul_right, hb]; push_cast; ring⟩

/-- The smoothing parameter of `ℤ^d` (`d ≥ 1`) is at least `√(ln(1/ε)/π)`. -/
lemma eta_Zd_ge {d : ℕ} (hd : 1 ≤ d) {ε : ℝ} (hε0 : 0 < ε) :
    ENNReal.ofReal (sqrt (log (1 / ε) / π)) ≤
      eta (lat (fun j : Fin d => EuclideanSpace.basisFun (Fin d) ℝ j)) ε := by
  refine le_sInf ?_
  rintro t ⟨s, hs, rfl, hg⟩
  set i0 : Fin d := ⟨0, hd⟩
  have hmem : (⟨EuclideanSpace.basisFun (Fin d) ℝ i0, basis_mem_dual i0, by
      intro h; have := congrArg (fun v => v i0) h; simp at this⟩ :
      {y : E d // y ∈ dualSet (lat (fun j : Fin d => EuclideanSpace.basisFun (Fin d) ℝ j)) ∧ y ≠ 0}) =
      ⟨EuclideanSpace.basisFun (Fin d) ℝ i0, basis_mem_dual i0, by
      intro h; have := congrArg (fun v => v i0) h; simp at this⟩ := rfl
  have h1 : ENNReal.ofReal (Real.exp (-π * s ^ 2 * ‖EuclideanSpace.basisFun (Fin d) ℝ i0‖ ^ 2)) ≤
      dualG (lat (fun j : Fin d => EuclideanSpace.basisFun (Fin d) ℝ j)) s :=
    ENNReal.le_tsum (f := fun y : {y : E d // y ∈ dualSet (lat (fun j : Fin d => EuclideanSpace.basisFun (Fin d) ℝ j)) ∧ y ≠ 0} =>
      ENNReal.ofReal (Real.exp (-π * s ^ 2 * ‖y.1‖ ^ 2))) ⟨EuclideanSpace.basisFun (Fin d) ℝ i0, basis_mem_dual i0, by
      intro h; have := congrArg (fun v => v i0) h; simp at this⟩
  have h2 := h1.trans hg
  rw [ENNReal.ofReal_le_ofReal_iff hε0.le] at h2
  have hn : ‖EuclideanSpace.basisFun (Fin d) ℝ i0‖ = 1 := by simp
  rw [hn] at h2
  have h3 : -π * s ^ 2 * 1 ^ 2 ≤ log ε := by
    rw [← Real.log_exp (-π * s ^ 2 * 1 ^ 2)]
    exact Real.log_le_log (Real.exp_pos _) h2
  have h4 : log (1 / ε) ≤ π * s ^ 2 := by
    rw [one_div, Real.log_inv]; nlinarith
  apply ENNReal.ofReal_le_ofReal
  apply Real.sqrt_le_iff.2
  refine ⟨hs.le, ?_⟩
  rw [div_le_iff₀ Real.pi_pos]; linarith

/-- The standard basis of `ℤ^d` is an output within every factor `f ≥ √(π/ln(1/ε))`
(for `0 < ε < 1`). -/
lemma outL_Zd {d : ℕ} (hd : 1 ≤ d) {ε f : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1)
    (hf : sqrt (π / log (1 / ε)) ≤ f) :
    OutL (lat (fun j : Fin d => EuclideanSpace.basisFun (Fin d) ℝ j)) d ε f := by
  have hL : 0 < log (1 / ε) := Real.log_pos (by rw [lt_div_iff₀ hε0]; linarith)
  refine ⟨fun j => EuclideanSpace.basisFun (Fin d) ℝ j,
    (EuclideanSpace.basisFun (Fin d) ℝ).toBasis.linearIndependent, fun i => ⟨?_, ?_⟩⟩
  · exact Submodule.subset_span ⟨i, rfl⟩
  · have hη := eta_Zd_ge hd hε0
    have hf0 : 0 ≤ f := le_trans (Real.sqrt_nonneg _) hf
    calc ENNReal.ofReal ‖EuclideanSpace.basisFun (Fin d) ℝ i‖ = ENNReal.ofReal 1 := by simp
      _ ≤ ENNReal.ofReal f * ENNReal.ofReal (sqrt (log (1 / ε) / π)) := by
          rw [← ENNReal.ofReal_mul hf0]
          apply ENNReal.ofReal_le_ofReal
          have hp := Real.pi_pos
          calc (1 : ℝ) = sqrt (π / log (1 / ε)) * sqrt (log (1 / ε) / π) := by
                rw [← Real.sqrt_mul (by positivity)]
                rw [show π / log (1 / ε) * (log (1 / ε) / π) = 1 by field_simp]; simp
            _ ≤ f * sqrt (log (1 / ε) / π) := by gcongr
      _ ≤ _ := by gcongr

section
open MlweH.SWorld

/-- Corollary-6 constants: `C₁ = 1`, `C_e = 10`.  Every round of the iteration at a radius
`r ≥ q` outputs a factor `1/s(r/q) ≥ 2κ ≥ 2 √(ln(1/ε))`, which exceeds `√(π/ln(1/ε))`
because `ln(1/ε) = C_e ln X ≥ 2.78`. -/
theorem factor_ge {c : ℕ} {P : Par} (hc : Cond c P) {r : ℝ} (hqr : (P.q : ℝ) ≤ r) :
    sqrt (π / log (1 / eps 10 P)) ≤ 1 / sw 1 (kappa 10 P) P (r / P.q) := by
  have hb := hc.2.2
  have hα : 0 < P.α := hb.2.2.2.2.2.2.1
  have hα1 : P.α < 1 := hb.2.2.2.2.2.2.2.1
  have hn2 : (2 : ℝ) ≤ P.n := by exact_mod_cast hb.2.2.2.2.1
  have hq : (0 : ℝ) < P.q := by
    have := hb.2.2.2.1; exact_mod_cast (by omega : 0 < P.q)
  have hlog := log_inv_eps (C := 10) hb
  have hX := logX_ge hb
  have hL : 2.78 ≤ log (1 / eps 10 P) := by rw [hlog]; linarith
  have hκsq : log (1 / eps 10 P) ≤ kappa 10 P ^ 2 := by
    unfold kappa kappaSq
    rw [Real.sq_sqrt]
    · have : 0 ≤ log (P.ℓ : ℝ) := Real.log_nonneg (by exact_mod_cast hb.2.2.2.2.2.1)
      linarith
    · have : 0 ≤ log (P.ℓ : ℝ) := Real.log_nonneg (by exact_mod_cast hb.2.2.2.2.2.1)
      linarith
  set L := log (1 / eps 10 P) with hLdef
  have hκ0 := kappa_nonneg 10 P
  have hκ : sqrt L ≤ kappa 10 P := Real.sqrt_le_iff.2 ⟨hκ0, hκsq⟩
  rw [inv_sw _ hα]
  have hrq : 1 ≤ r / P.q := by rw [le_div_iff₀ hq]; linarith
  have hsn : sqrt 2 ≤ sqrt (P.n : ℝ) := Real.sqrt_le_sqrt hn2
  have hs2 : sqrt 2 * sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  have hs2p : 0 < sqrt 2 := by positivity
  have hsL : 0 ≤ sqrt L := Real.sqrt_nonneg _
  have h1 : 2 * sqrt L ≤ sqrt 2 * (r / P.q) * 1 * sqrt (P.n : ℝ) * kappa 10 P / P.α := by
    rw [le_div_iff₀ hα]
    have : 2 * sqrt L ≤ sqrt 2 * (r / P.q) * 1 * sqrt (P.n : ℝ) * kappa 10 P := by
      calc 2 * sqrt L = (sqrt 2 * sqrt 2) * 1 * sqrt L := by rw [hs2]; ring
        _ ≤ (sqrt 2 * (r / P.q)) * 1 * sqrt (P.n : ℝ) * kappa 10 P := by
            have := mul_le_mul hsn hκ hsL (Real.sqrt_nonneg _)
            have h3 : sqrt 2 * 1 ≤ sqrt 2 * (r / P.q) := by gcongr
            calc (sqrt 2 * sqrt 2) * 1 * sqrt L = sqrt 2 * 1 * (sqrt 2 * sqrt L) := by ring
              _ ≤ (sqrt 2 * (r / P.q)) * (sqrt (P.n : ℝ) * kappa 10 P) := by
                  apply mul_le_mul h3 (by nlinarith) (by positivity) (by positivity)
              _ = _ := by ring
    nlinarith [mul_le_mul_of_nonneg_left hα1.le (show 0 ≤ sqrt 2 * (r / P.q) * 1 * sqrt (P.n : ℝ) * kappa 10 P by positivity)]
  refine le_trans ?_ h1
  have hLp : 0 < L := by linarith
  have h4 : π / L ≤ 4 * L := by
    rw [div_le_iff₀ hLp]; nlinarith [Real.pi_lt_four]
  calc sqrt (π / L) ≤ sqrt (4 * L) := Real.sqrt_le_sqrt h4
    _ = 2 * sqrt L := by
        rw [Real.sqrt_mul (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]

/-- **`Prop22Fl` holds in the lattice world `ℤ^d`**, for every solver world `W`, with `C₁ = 1`
and `C_e = 10`: the output predicate is `d` independent vectors of `ℤ^d` within the factor `f`
of `η_ε(ℤ^d)`. -/
theorem prop22Fl_lattice (W : SWorld) : Prop22Fl (D0.world W) 1 10 := by
  intro c P hc s hs ha hE r hqr hr hO
  have hb := hc.2.2
  have hd : 1 ≤ P.d := hb.1
  have hε0 := eps_pos (C := 10) hb
  have hlog := log_inv_eps (C := 10) hb
  have hX := logX_ge hb
  have hε1 : eps 10 P < 1 := by
    have : 0 < log (1 / eps 10 P) := by rw [hlog]; linarith
    by_contra h; push_neg at h
    have : log (1 / eps 10 P) ≤ 0 := Real.log_nonpos (by positivity) (by
      rw [div_le_one hε0]; exact h)
    linarith
  exact outL_Zd hd hε0 hε1 (factor_ge hc hqr)

end

end U11C4
