import Mathlib
import U11N8_Next

/-!
# One round, decoder branch

The test of Proposition 21.10 followed by the accuracy of the next sampler.
-/

open MeasureTheory

namespace U11N8

open U11Q

lemma prob_ge_of_compl {Ω : Type*} [Fintype Ω] {w : Ω → ℝ} (hw : ∀ ω, 0 ≤ w ω)
    (h1 : ∑ ω, w ω = 1) {T G : Ω → Prop} (h : ∀ ω, ¬ T ω → G ω) :
    1 - prob w T ≤ prob w G := by
  have : prob w (fun ω => ¬ T ω) = 1 - prob w T := by
    unfold prob
    simp_rw [ind_not, mul_sub, mul_one, Finset.sum_sub_distrib, h1]
  rw [← this]
  exact prob_mono hw h

/-- `f ≤ f0 < 1` gives a positive success probability. -/
lemma S_pos_of_f {m : ℕ} {Gd : AddSubgroup (U11M2.Eu m)} (D : U11M2.Decoder Gd)
    (G : AddSubgroup (U11M2.Eu m)) (s f0 : ℝ) (hf : D.f G s ≤ f0) (h1 : f0 < 1) : 0 < D.S G s := by
  unfold U11M2.Decoder.f at hf
  linarith

section
open Classical

variable {S : ℕ} {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [NeZero S]

/-- **R1.** Except with probability `ε0`, the test returns a nondecodable segment, or the
failure probability of the decoder is at most `f0` and the next sampler is accurate. -/
theorem R1 (M : DecoderModel S F) {P : MlweC.Par} [NeZero P.N] (X : U11M3.ModLat P) (R : ℝ)
    {m : ℕ} {Gd : AddSubgroup (U11M2.Eu m)} (G : AddSubgroup (U11M2.Eu m))
    (qs : ∀ (_ : U11M2.Decoder Gd) (_ : ℝ) (N : ℕ), (Fin N → ℝ) → Measure (Fin N → En P.n))
    (Dec : M.W → U11M2.Decoder Gd)
    (hsd : I_sd_map) (h196 : I_Thm196b X R G qs)
    {θ0 d0 B q0 f0 ε0 s lo hi : ℝ} {I N1 N : ℕ}
    {Θs : ℕ → Fin S → (Fin S → F) → ℝ} {As : ℕ → Fin S → (Fin S → F) → F}
    (hFL : I_FailLe M Dec G s d0 I)
    (hθ0 : 0 < θ0) (hd0 : 0 < d0) (hB : 0 < B)
    (hf0 : 0 < f0) (hf1 : f0 ≤ 1 / 4) (hε0 : 0 < ε0) (hε1 : ε0 ≤ 1 / 4)
    (hIB : 2.1 * B * d0 ≤ 4 ^ I) (hN1 : 2 * Real.log (5 / ε0) / f0 ≤ N1)
    (hq : M.Fact23b d0 q0) (hq0 : q0 ≤ f0 / 2) (hBab : M.Babai B)
    (hM : M.MoMFailAll θ0 d0 (ε0 / (5 * (I + 1) * N1)) Θs As I)
    (hs : 0 < s) (hqpos : 0 < P.q) (hf0N : f0 ≤ 1 / (3072 * (N : ℝ))) (hN : 1 ≤ N)
    (hn : (N : ℝ) * 2 ^ (-(P.n : ℝ)) ≤ 1 / 32)
    (hlo : 1 / s ≤ (P.q : ℝ) * lo)
    (hDisc : ∀ σ, lo ≤ σ → σ ≤ hi → Discr X R ((P.q : ℝ) * σ)) :
    1 - ε0 ≤ prob (M.space N1) (fun x =>
      (M.fail d0 I x.1 ≤ f0 ∧ U11M3.Accurate X (next qs (Dec x.1) s) lo hi N) ∨
      ∃ k, M.Ret d0 I x.1 (x.2 k) ∧ M.SegND θ0 d0 I Θs As x.1 (x.2 k)) := by
  have ht := M.test_decoder hθ0 hd0 hB hf0 hf1 hε0 hε1 hIB hN1 hq hq0 hBab hM
  have hw := M.space_nonneg N1
  have h1 : ∑ x, M.space N1 x = 1 := pw_sum N1 M.μ_sum M.kap_sum
  refine (sub_le_sub_left ht 1).trans (prob_ge_of_compl hw h1 ?_)
  intro x hx
  push_neg at hx
  obtain ⟨hx1, hx2⟩ := hx
  by_cases hfl : M.fail d0 I x.1 ≤ f0
  · left
    refine ⟨hfl, accurate_next X R G qs hsd h196 (Dec x.1) hs hqpos
      ((hFL x.1).trans hfl) hf0N hN hn (S_pos_of_f _ G s f0 ((hFL x.1).trans hfl) (by linarith))
      hlo hDisc⟩
  · right
    have hlt : f0 < M.fail d0 I x.1 := not_le.1 hfl
    obtain ⟨k, hk⟩ := hx1 hlt
    exact ⟨k, hk, hx2 k (Finset.mem_univ k) hk⟩

/-- **R3 (smooth case).** The test returns no segment with probability at least `1 - ε0`
and, on that event, the failure probability of the decoder is at most `f0` and the next sampler
is accurate. -/
theorem R3 (M : DecoderModel S F) {P : MlweC.Par} [NeZero P.N] (X : U11M3.ModLat P) (R : ℝ)
    {m : ℕ} {Gd : AddSubgroup (U11M2.Eu m)} (G : AddSubgroup (U11M2.Eu m))
    (qs : ∀ (_ : U11M2.Decoder Gd) (_ : ℝ) (N : ℕ), (Fin N → ℝ) → Measure (Fin N → En P.n))
    (Dec : M.W → U11M2.Decoder Gd)
    (hsd : I_sd_map) (h196 : I_Thm196b X R G qs)
    {θ0 d0 B q0 f0 ε0 s lo hi : ℝ} {I N1 N : ℕ}
    {Θs : ℕ → Fin S → (Fin S → F) → ℝ} {As : ℕ → Fin S → (Fin S → F) → F}
    (hFL : I_FailLe M Dec G s d0 I)
    (hθ0 : 0 < θ0) (hd0 : 0 < d0) (hB : 0 < B)
    (hf0 : 0 < f0) (hf1 : f0 ≤ 1 / 4) (hε0 : 0 < ε0) (hε1 : ε0 ≤ 1 / 4)
    (hIB : 2.1 * B * d0 ≤ 4 ^ I) (hN1 : 2 * Real.log (5 / ε0) / f0 ≤ N1)
    (hq : M.Fact23b d0 q0) (hq0 : q0 ≤ f0 / 2) (hBab : M.Babai B)
    (hM : M.MoMFailAll θ0 d0 (ε0 / (5 * (I + 1) * N1)) Θs As I)
    (hsm : I_Lemma213e θ0 Θs As)
    (hs : 0 < s) (hqpos : 0 < P.q) (hf0N : f0 ≤ 1 / (3072 * (N : ℝ))) (hN : 1 ≤ N)
    (hn : (N : ℝ) * 2 ^ (-(P.n : ℝ)) ≤ 1 / 32)
    (hlo : 1 / s ≤ (P.q : ℝ) * lo)
    (hDisc : ∀ σ, lo ≤ σ → σ ≤ hi → Discr X R ((P.q : ℝ) * σ)) :
    1 - ε0 ≤ prob (M.space N1) (fun x =>
      (M.fail d0 I x.1 ≤ f0 ∧ U11M3.Accurate X (next qs (Dec x.1) s) lo hi N) ∧
      ∀ k, ¬ M.Ret d0 I x.1 (x.2 k)) := by
  have ht := M.test_decoder_smooth hθ0 hd0 hB hf0 hf1 hε0 hε1 hIB hN1 hq hq0 hBab hM hsm
  have hw := M.space_nonneg N1
  have h1 : ∑ x, M.space N1 x = 1 := pw_sum N1 M.μ_sum M.kap_sum
  refine (sub_le_sub_left ht 1).trans (prob_ge_of_compl hw h1 ?_)
  intro x hx
  push_neg at hx
  obtain ⟨hx1, hx2⟩ := hx
  have hnr : ∀ k, ¬ M.Ret d0 I x.1 (x.2 k) := fun k hk => hx2 k (Finset.mem_univ k) hk
  have hfl : M.fail d0 I x.1 ≤ f0 := by
    by_contra hfl
    obtain ⟨k, hk⟩ := hx1 (not_le.1 hfl)
    exact hnr k hk
  exact ⟨⟨hfl, accurate_next X R G qs hsd h196 (Dec x.1) hs hqpos
      ((hFL x.1).trans hfl) hf0N hN hn (S_pos_of_f _ G s f0 ((hFL x.1).trans hfl) (by linarith))
      hlo hDisc⟩, hnr⟩

end

end U11N8
