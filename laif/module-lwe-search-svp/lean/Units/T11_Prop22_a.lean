import Mathlib
import MlweJ
import MlweB
import Targets.LatDefs
import Units.LatAux
/-!
# Unit T11_Prop22_a: non-vacuity of the one-round hypothesis `Prop22`

Statement: `Prop22L` ([1, Proposition 22.2], one round, in the form used by the iteration: from
vectors within the factor `r` and a solver, vectors within the factor `√2 C₁ n^{1/2} κ r/(α q)`)
is a pure implication on factors.  For a concrete module lattice with a solver parameter `P`
that meets the standing conditions, a factor `r` just above the threshold of `OutLat` gives a
conclusion factor below the threshold, so the implication is false: `Prop22L` can only hold when
no solver exists for any parameter in range.  This documents that the hypothesis in this form is
satisfiable only vacuously, so the final assembly needs the statement of
[1, Proposition 22.2] in its true form (a statement about the output of the round, with its own
success alternative).  The unit proves: (a) the inconsistency; (b) vacuous truth when no solver
exists; (c) `OutLat` has a positive threshold: not all factors work.
Proof: README, proof of Theorem 1, step 8; `MlweB.lean`
(`LWEToGaussian`, `contr_le`).
Depends on: T11_Out_a.
-/
open MlweTargets MlweJ MlweUnits

noncomputable section
namespace MlweUnits

/-- The smoothing parameter decreases when passing to a larger lattice. -/
lemma eta_mono_sub {n : ℕ} {L L' : Submodule ℤ (E n)} (h : L' ≤ L) (ε : ℝ) :
    eta L ε ≤ eta L' ε := by
  refine sInf_le_sInf ?_
  rintro t ⟨s, hs, ht, hg⟩
  refine ⟨s, hs, ht, le_trans ?_ hg⟩
  unfold dualG
  have hinc : ∀ y : {y : E n // y ∈ dualSet L ∧ y ≠ 0}, y.1 ∈ dualSet L' ∧ y.1 ≠ 0 :=
    fun y => ⟨fun x hx => y.2.1 x (h hx), y.2.2⟩
  have := ENNReal.tsum_comp_le_tsum_of_injective
    (f := fun y : {y : E n // y ∈ dualSet L ∧ y ≠ 0} => (⟨y.1, hinc y⟩ :
      {y : E n // y ∈ dualSet L' ∧ y ≠ 0}))
    (fun a b hab => Subtype.ext (by simpa using congrArg Subtype.val hab))
    (fun y : {y : E n // y ∈ dualSet L' ∧ y ≠ 0} =>
      ENNReal.ofReal (Real.exp (-Real.pi * s ^ 2 * ‖y.1‖ ^ 2)))
  exact le_trans (le_of_eq rfl) (by simpa using this)

/-- A lattice basis gives an output with some positive factor. -/
lemma outFilt_exists {n : ℕ} (b : Fin n → E n) (hb : LinearIndependent ℝ b) (hn : 1 ≤ n)
    (ε : ℝ) : ∃ f : ℝ, 0 < f ∧ OutFilt (lat b) ε f := by
  have hmem : ∀ i, b i ∈ lat b := fun i => Submodule.subset_span ⟨i, rfl⟩
  obtain ⟨s0, hs0, hle⟩ := eta_pos b hb hn ε
  have hS : 0 ≤ ∑ i, ‖b i‖ := Finset.sum_nonneg fun i _ => norm_nonneg _
  refine ⟨(∑ i, ‖b i‖ + 1) / s0, by positivity, b, hb, hmem, fun L' hL' _ => ?_⟩
  have hall : ∀ i, ENNReal.ofReal ‖b i‖ ≤
      ENNReal.ofReal ((∑ i, ‖b i‖ + 1) / s0) * eta L' ε := by
    intro i
    have h1 : eta (lat b) ε ≤ eta L' ε := eta_mono_sub hL' ε
    calc ENNReal.ofReal ‖b i‖ ≤ ENNReal.ofReal ((∑ i, ‖b i‖ + 1) / s0) * ENNReal.ofReal s0 := by
          rw [← ENNReal.ofReal_mul (by positivity), div_mul_cancel₀ _ hs0.ne']
          apply ENNReal.ofReal_le_ofReal
          have := Finset.single_le_sum (f := fun i => ‖b i‖) (fun i _ => norm_nonneg _)
            (Finset.mem_univ i)
          linarith
      _ ≤ _ := mul_le_mul' le_rfl (hle.trans h1)
  have hset : {w | ∃ i, w = b i ∧ ENNReal.ofReal ‖b i‖ ≤
      ENNReal.ofReal ((∑ i, ‖b i‖ + 1) / s0) * eta L' ε} = Set.range b := by
    ext w; constructor
    · rintro ⟨i, rfl, _⟩; exact ⟨i, rfl⟩
    · rintro ⟨i, rfl⟩; exact ⟨i, rfl, hall i⟩
  rw [hset, (bas_coe b hb).symm, Module.Basis.span_eq]
  intro x _; simp

/-- Every output of a full-rank lattice has a factor bounded below by a positive constant. -/
lemma outFilt_lower {n : ℕ} (b : Fin n → E n) (hb : LinearIndependent ℝ b) (hn : 1 ≤ n)
    (ε : ℝ) (hε : 0 < ε) : ∃ f0 : ℝ, 0 < f0 ∧ ∀ f, OutFilt (lat b) ε f → f0 ≤ f := by
  obtain ⟨l, hl, hmin⟩ := lat_min b hb
  obtain ⟨s, hs, hsm⟩ := dualG_small b hb ε hε
  have heta : eta (lat b) ε ≤ ENNReal.ofReal s :=
    sInf_le ⟨s, hs, rfl, hsm⟩
  refine ⟨l / s, by positivity, fun f ⟨v, hv, hvm, hspan⟩ => ?_⟩
  have h0 : b ⟨0, hn⟩ ∈ lat b := Submodule.subset_span ⟨_, rfl⟩
  have hne : lat b ≠ ⊥ := by
    intro h
    rw [h] at h0
    exact hb.ne_zero ⟨0, hn⟩ (by simpa using h0)
  have hb0 := hspan (lat b) le_rfl hne h0
  have hset : {w | ∃ i, w = v i ∧ ENNReal.ofReal ‖v i‖ ≤ ENNReal.ofReal f * eta (lat b) ε}.Nonempty := by
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty] at hemp
    rw [hemp] at hb0
    simp at hb0
    exact hb.ne_zero ⟨0, hn⟩ hb0
  obtain ⟨w, i, rfl, hi⟩ := hset
  have hvne : 0 < ‖v i‖ := norm_pos_iff.2 (hv.ne_zero i)
  have h1 : ENNReal.ofReal ‖v i‖ ≤ ENNReal.ofReal (f * s) := by
    rw [ENNReal.ofReal_mul' hs.le]
    exact hi.trans (mul_le_mul' le_rfl heta)
  have h2 : ‖v i‖ ≤ f * s := by
    rcases (ENNReal.ofReal_le_ofReal_iff' ).1 h1 with h | h
    · exact h
    · exact absurd h (not_le.2 hvne)
  have h3 : l ≤ ‖v i‖ := hmin _ (hvm i) (hv.ne_zero i)
  rw [div_le_iff₀ hs]; linarith

end MlweUnits

namespace MlweTargets

lemma nn_pos {c d : ℕ} (hc : 3 ≤ c) (hd : 1 ≤ d) : 1 ≤ nn c d := by
  have : 0 < Nat.totient c := Nat.totient_pos.2 (by omega)
  unfold nn; nlinarith

theorem prop22L_vacuous (C1 Ce : ℝ) (Solv : ℕ → MlweC.Par → Prop) (h : ∀ c P, ¬ Solv c P) :
    Prop22L C1 Ce Solv := by
  intro c P _ hS
  exact absurd hS (h c P)

/-- Non-vacuity: for a module lattice the set of factors with an output is nonempty and does not
contain `0`, so the implication has content. -/
theorem prop22_threshold (c d ℓ : ℕ) (hc : 3 ≤ c) (hd : 1 ≤ d) (ε : ℝ) (hε : 0 < ε)
    (L : ModLat c d) :
    (∃ r : ℝ, OutLat L ε r) ∧ ¬ OutLat L ε 0 := by
  have hn := nn_pos hc hd
  refine ⟨?_, fun h => ?_⟩
  · obtain ⟨f, _, hf⟩ := outFilt_exists L.b L.indep hn ε
    exact ⟨f, hf⟩
  · obtain ⟨f0, hf0, hlow⟩ := outFilt_lower L.b L.indep hn ε hε
    exact absurd (hlow 0 h) (not_le.2 hf0)

theorem prop22L_inconsistent (C1 Ce : ℝ) (hC1 : 0 < C1) (Solv : ℕ → MlweC.Par → Prop) (c : ℕ)
    (P : MlweC.Par) (hP : MlweC.Cond c P) (hS : Solv c P) (L : ModLat c P.d) (hL : L.BitLen P.ℓ)
    (hκ : 0 ≤ MlweC.kappa Ce P)
    (hcontr : MlweB.contr C1 P.n (MlweC.kappa Ce P) P.α P.q ≤ 1 / √2) :
    ¬ Prop22L C1 Ce Solv := by
  intro hProp
  obtain ⟨hc, hN, hd, hdk, hm, hq, hn2, hl, ha0, ha1, hδ0, hδ1⟩ := hP
  have hε : 0 < MlweC.eps Ce P := by
    unfold MlweC.eps
    apply Real.rpow_pos_of_pos
    have h1 : (0 : ℝ) < P.n := by exact_mod_cast (by omega : 0 < P.n)
    have h2 : (0 : ℝ) < P.m := by exact_mod_cast (by omega : 0 < P.m)
    have h3 : 0 < Real.log (2 / P.α) := by
      apply Real.log_pos
      rw [lt_div_iff₀ ha0]; linarith
    positivity
  have hnn : 1 ≤ nn c P.d := nn_pos hc hd
  obtain ⟨f0, hf0, hlow⟩ := outFilt_lower L.b L.indep hnn _ hε
  obtain ⟨r0, hr0, hr0o⟩ := outFilt_exists L.b L.indep hnn (MlweC.eps Ce P)
  set g := MlweB.contr C1 P.n (MlweC.kappa Ce P) P.α P.q with hg
  have hq0 : (0 : ℝ) < P.q := by exact_mod_cast (by omega : 0 < P.q)
  have hg0 : 0 ≤ g := by
    rw [hg]; unfold MlweB.contr; positivity
  have hs2 : (0 : ℝ) < √2 := by positivity
  have hg1 : g < 1 := lt_of_le_of_lt hcontr (by
    rw [div_lt_one hs2]
    rw [show (1 : ℝ) = √1 by simp]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num))
  have key : ∀ k : ℕ, OutLat L (MlweC.eps Ce P) (g ^ k * r0) := by
    intro k
    induction k with
    | zero => rw [pow_zero, one_mul]; exact hr0o
    | succ k ih =>
      have hpos : 0 < g ^ k * r0 := lt_of_lt_of_le hf0 (hlow _ ih)
      have hstep := hProp c P ⟨hc, hN, hd, hdk, hm, hq, hn2, hl, ha0, ha1, hδ0, hδ1⟩ hS L hL
        (g ^ k * r0) hpos (by
          rw [MlweB.invS_div _ _ _ _ _ _ hq0.ne']
          rw [← hg]
          calc g * (g ^ k * r0) ≤ 1 / √2 * (g ^ k * r0) := by gcongr
            _ = _ := by ring) ih
      rw [MlweB.invS_div _ _ _ _ _ _ hq0.ne', ← hg] at hstep
      simpa [pow_succ', mul_assoc] using hstep
  obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one (div_pos hf0 hr0) (show (1 / √2 : ℝ) < 1 by
    rw [div_lt_one hs2]
    rw [show (1 : ℝ) = √1 by simp]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num))
  have h1 : g ^ k ≤ (1 / √2) ^ k := pow_le_pow_left₀ hg0 hcontr k
  have h2 := hlow _ (key k)
  rw [lt_div_iff₀ hr0] at hk
  nlinarith [mul_le_mul_of_nonneg_right h1 hr0.le]

end MlweTargets
end
