import Mathlib
import U11N4_Iface
import U11N4_Step2
import U11N4_Model

/-!
# A nearly orthogonal vector from a segment that is not decodable

If the segment is not decodable, the widths are as required, and the three medians of means are
within `3 ε` of their means except with probability `ε₀`, the algorithm returns a nonzero vector
nearly orthogonal to `span X(σ₀/2)` with probability at least `1 - ε₀`.
-/

open Finset

namespace U11N4

open U11G

/-- `1 ≤ h` for `N ≥ 1`. -/
theorem one_le_hh {N : ℕ} (hN : 1 ≤ N) : 1 ≤ hh N :=
  (MlweConstants.h_facts (N := (N : ℝ)) (α := 0) (by exact_mod_cast hN) le_rfl).1

/-- `e^h ≤ 3 n^{1/2}` for `N ≤ n`. -/
theorem exp_hh_le {n N : ℕ} (hN : 1 ≤ N) (hNn : N ≤ n) : Real.exp (hh N) ≤ 3 * Real.sqrt n := by
  have h := (MlweConstants.h_facts (N := (N : ℝ)) (α := 0) (by exact_mod_cast hN) le_rfl).2.1
  have hs : Real.sqrt N ≤ Real.sqrt n := Real.sqrt_le_sqrt (by exact_mod_cast hNn)
  unfold hh; linarith

namespace NearOrthModel

variable {n N : ℕ} (g : NearOrthModel n N)

/-- A good draw returns a nonzero vector nearly orthogonal to `span X(σ₀/2)`. -/
theorem good_nearOrth (hn : 16 ≤ n) (hN : 2 ≤ N) (h2N : 2 * N ≤ n)
    {m' ε' C ρ σmin : ℝ}
    (hϖ : 0 < g.ϖ) (hm : 0 < m') (hε0 : 0 ≤ ε') (hC : 100000 ≤ C)
    (hε : ε' ≤ g.ϖ / (C * (n : ℝ) ^ 3 * m' * hh N))
    (hnd : ¬ g.seg.Decodable g.ϖ) (hσ0 : ρ ≤ g.σ0) (hσ : σmin ≤ g.σplus)
    (hgap : g.ϖ ≤ |g.seg.lnF0 (hh N) - g.seg.lnF0 0|)
    (hb : g.seg.Prop209b m' ε')
    (ha : I_Prop209a (WidthOK ρ σmin g.σ0 g.σplus) g.Gm g.lnFend (fun b => g.seg.lnF (mu (N := N) b)))
    (hc : I_Prop209c (WidthOK ρ σmin g.σ0 g.σplus) m' ε' g.lnFend
      (fun b => g.seg.lnF0 (mu (N := N) b)))
    (hbG : I_Prop209b (WidthOK ρ σmin g.σ0 g.σplus) g.seg.spanX m' ε' g.Gm)
    (ω : g.Ω) (hω : g.Good ω) : NearOrth n g.seg.spanX (g.output ω) := by
  classical
  have hn0 : 0 < n := by omega
  haveI : NeZero n := ⟨by omega⟩
  have hNn : N ≤ n := by omega
  have hh1 := one_le_hh (N := N) (by omega : 1 ≤ N)
  have heh := exp_hh_le (n := n) (by omega : 1 ≤ N) hNn
  have hwok : WidthOK ρ σmin g.σ0 g.σplus := ⟨hσ0, hσ⟩
  have hmε : 0 ≤ m' * ε' := by positivity
  obtain ⟨hG1, hG2, hG3⟩ := hω
  have hθ : g.θ0 = U11F.theta0 g.ϖ (hh N) := rfl
  have hmom : U11F.MoMAcc (U11F.theta0 g.ϖ (hh N)) g.seg.Θ (g.Θ' ω) (U11AD.toEsp g.seg.W)
      (U11AD.toEsp (g.W' ω)) := by
    rw [U11AD.moMAcc_toEsp]
    exact ⟨hG1, hG2⟩
  have hbd : U11F.Bound5d g.seg.spanX (U11AD.toEsp g.seg.W) m' ε' (hh N) g.seg.Θ := by
    rw [U11AD.bound5d_toEsp]
    intro y w hw
    exact g.seg.lemma5d hN hmε hb y hw
  have hdich : U11F.Dich (g.seg.Decodable g.ϖ) (U11F.theta0 g.ϖ (hh N)) g.seg.Θ
      (U11AD.toEsp g.seg.W) := by
    rw [U11AD.dich_toEsp]
    rcases g.seg.lemma5b hN hϖ with h | h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · refine Or.inr (Or.inr (lt_of_le_of_lt ?_ h))
      have hΘ := g.seg.Θ_nonneg hN
      have hnr : (16 : ℝ) ≤ n := by exact_mod_cast hn
      have hs : 4 ≤ Real.sqrt n := by
        rw [show (4:ℝ) = Real.sqrt 16 by
          rw [show (16:ℝ) = 4^2 by norm_num, Real.sqrt_sq (by norm_num)]]
        exact Real.sqrt_le_sqrt hnr
      exact div_le_div_of_nonneg_left hΘ (by norm_num) (by linarith)
  by_cases hp : g.Pass ω
  · -- the first step returns a vector
    have hout : g.output ω = g.step1 ω := by simp [NearOrthModel.output, hp]
    rw [hout]
    have hpass : U11F.TestPasses (U11F.theta0 g.ϖ (hh N)) (g.Θ' ω) (U11AD.toEsp (g.W' ω)) := by
      rw [U11AD.testPasses_toEsp]
      exact hp
    obtain ⟨k, hk1, hk2⟩ := pickMax_spec
      (fun k : Fin (n + N) => ‖g.W' ω (U11AD.esBasis n N k)‖)
      (fun k => g.W' ω (U11AD.esBasis n N k)) (Finite.exists_max _)
    have hk3 : ∀ j, ‖U11F.col (U11AD.toEsp (g.W' ω)) j‖ ≤ ‖U11F.col (U11AD.toEsp (g.W' ω)) k‖ := by
      intro j
      simp only [U11AD.col_toEsp]
      exact hk2 j
    have := U11F.partA hn h2N hϖ hh1 hm hε0 hC hε heh g.seg.spanX (U11AD.toEsp g.seg.W)
      (U11AD.toEsp (g.W' ω)) hmom hbd hpass k hk3
    obtain ⟨-, hpos, horth⟩ := this
    simp only [U11AD.col_toEsp] at hpos horth
    show g.step1 ω ≠ 0 ∧ _
    unfold NearOrthModel.step1
    rw [hk1]
    exact ⟨norm_pos_iff.mp hpos, horth⟩
  · -- the first step returns no vector
    have hout : g.output ω = g.step2 ω := by simp [NearOrthModel.output, hp]
    rw [hout]
    have hlt : g.seg.Θ < U11F.theta0 g.ϖ (hh N) := by
      rcases U11F.nearly_orthogonal_step7 hn h2N hϖ hh1 hm hε0 hC hε heh g.seg.spanX
        (U11AD.toEsp g.seg.W) (U11AD.toEsp (g.W' ω)) (g.seg.Decodable g.ϖ) hmom hbd hdich hnd
        with h | h
      · exact h
      · exact absurd ((U11AD.testPasses_toEsp).1 h.1) hp
    -- one end of the segment has a large gap
    have hhpos : 0 < hh N := lt_of_lt_of_le one_pos hh1
    have hchange := g.seg.lnF_change hN
    have h5c := MlweConstants.step5c hhpos hϖ hlt
    have hend := MlweConstants.endpoint (a0 := g.seg.lnF 0) (a1 := g.seg.lnF (hh N))
      (b0 := g.seg.lnF0 0) (b1 := g.seg.lnF0 (hh N)) (ϖ := g.ϖ)
      (lt_of_le_of_lt hchange h5c) hgap
    have htr : ∃ b₀, g.ϖ / 4 - 3 * m' * ε' ≤ |Matrix.trace (g.Gm b₀)| := by
      have key : ∀ b₀ : Bool, g.ϖ / 4 ≤ |g.seg.lnF (mu (N := N) b₀) - g.seg.lnF0 (mu (N := N) b₀)| →
          g.ϖ / 4 - 3 * m' * ε' ≤ |Matrix.trace (g.Gm b₀)| := by
        intro b₀ hb₀
        have e1 := ha hwok b₀
        have e2 := hc hwok b₀
        simp only at e1 e2
        rw [e1]
        have : |g.seg.lnF (mu (N := N) b₀) - g.seg.lnF0 (mu (N := N) b₀)| ≤
            |g.lnFend b₀ - g.seg.lnF (mu (N := N) b₀)| + |g.lnFend b₀ - g.seg.lnF0 (mu (N := N) b₀)| := by
          have := abs_sub_le (g.seg.lnF (mu (N := N) b₀)) (g.lnFend b₀) (g.seg.lnF0 (mu (N := N) b₀))
          rw [abs_sub_comm (g.seg.lnF (mu (N := N) b₀)) (g.lnFend b₀)] at this
          exact this
        linarith
      rcases hend with h | h
      · exact ⟨false, key false (by simpa [mu] using h)⟩
      · exact ⟨true, key true (by simpa [mu] using h)⟩
    have hGw : ∀ b, ∀ w ∈ g.seg.spanX, ‖vecM (g.Gm b) w‖ ≤ 30 * m' * ε' * ‖w‖ :=
      fun b w hw => hbG hwok b w hw
    obtain ⟨b, hb1, hb2⟩ := pickMax_spec (fun b : Bool => |Matrix.trace (g.G' ω b)|)
      (fun b => pickMax (fun k : Fin n => |g.G' ω b k k|) (fun k => colM (g.G' ω b) k))
      (Finite.exists_max _)
    obtain ⟨k, hk1, hk2⟩ := pickMax_spec (fun k : Fin n => |g.G' ω b k k|)
      (fun k => colM (g.G' ω b) k) (Finite.exists_max _)
    have hres := nearly_orthogonal_step2 (N := N) hn h2N hϖ hh1 hm hε0 hC hε heh g.seg.spanX
      g.Gm (g.G' ω) hG3 htr hGw b hb2 k hk2
    obtain ⟨hlow, horth⟩ := hres
    have hpos : 0 < ‖colM (g.G' ω b) k‖ := lt_of_lt_of_le (by
      have : (0:ℝ) < n := by exact_mod_cast hn0
      positivity) hlow
    show g.step2 ω ≠ 0 ∧ _
    unfold NearOrthModel.step2
    rw [hb1, hk1]
    exact ⟨norm_pos_iff.mp hpos, horth⟩

/-- Proposition 21.12 for the model: if the segment is not decodable, the widths are as required
and the draws are within `3 ε` of the means except with probability `ε₀`, the output is a nonzero
vector nearly orthogonal to `span X(σ₀/2)` with probability at least `1 - ε₀`. -/
theorem nearProb_ge (hn : 16 ≤ n) (hN : 2 ≤ N) (h2N : 2 * N ≤ n)
    {m' ε' C ρ σmin ε0 : ℝ}
    (hϖ : 0 < g.ϖ) (hm : 0 < m') (hε0 : 0 ≤ ε') (hC : 100000 ≤ C)
    (hε : ε' ≤ g.ϖ / (C * (n : ℝ) ^ 3 * m' * hh N))
    (hnd : ¬ g.seg.Decodable g.ϖ) (hσ0 : ρ ≤ g.σ0) (hσ : σmin ≤ g.σplus)
    (hgap : g.ϖ ≤ |g.seg.lnF0 (hh N) - g.seg.lnF0 0|)
    (hb : g.seg.Prop209b m' ε')
    (ha : I_Prop209a (WidthOK ρ σmin g.σ0 g.σplus) g.Gm g.lnFend (fun b => g.seg.lnF (mu (N := N) b)))
    (hc : I_Prop209c (WidthOK ρ σmin g.σ0 g.σplus) m' ε' g.lnFend
      (fun b => g.seg.lnF0 (mu (N := N) b)))
    (hbG : I_Prop209b (WidthOK ρ σmin g.σ0 g.σplus) g.seg.spanX m' ε' g.Gm)
    (hmom : I_NearMoM g.wt g.Good ε0) :
    1 - ε0 ≤ g.nearOrthProb := by
  classical
  have h1 : ∑ ω, g.wt ω = ∑ ω, ((if g.Good ω then g.wt ω else 0) + (if g.Good ω then 0 else g.wt ω)) := by
    refine Finset.sum_congr rfl fun ω _ => ?_
    by_cases h : g.Good ω <;> simp [h]
  rw [Finset.sum_add_distrib, g.wt_sum] at h1
  have h2 : ∑ ω, (if g.Good ω then g.wt ω else 0) ≤ g.nearOrthProb := by
    unfold nearOrthProb
    refine Finset.sum_le_sum fun ω _ => ?_
    by_cases h : g.Good ω
    · rw [if_pos h, if_pos (g.good_nearOrth hn hN h2N hϖ hm hε0 hC hε hnd hσ0 hσ hgap hb ha hc hbG ω h)]
    · rw [if_neg h]
      split_ifs
      · exact g.wt_nonneg ω
      · exact le_rfl
  have h3 : ∑ ω, (if g.Good ω then 0 else g.wt ω) ≤ ε0 := by
    have := hmom
    unfold I_NearMoM at this
    simpa using this
  linarith

end NearOrthModel

end U11N4
