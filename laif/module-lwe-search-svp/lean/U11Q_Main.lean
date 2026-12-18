import Mathlib
import U11Q_Prob
import U11Q_Det

/-!
# Testing the decoder (Proposition 21.10, slot version)

A decoder is described by a finite space `W` of random choices `ω` (the medians of means), a
finite space `Err` of error vectors with law `ν` (independent of `ω`), and, for each `ω` and error,
a finite space `T` of outcomes of the runs of the circuit with law `lam ω e`.  The test draws
`ω`, then `N₁` independent pairs (error, run outcome), and returns the first segment found, or the
decoder.
-/

noncomputable section
open Finset Classical

namespace U11Q

universe u

/-- The finite model of a decoder and its test. -/
structure DecoderModel (S : ℕ) (F : Type u) [NormedAddCommGroup F] [NormedSpace ℝ F] where
  W : Type
  T : Type
  Err : Type
  [fW : Fintype W]
  [fT : Fintype T]
  [fE : Fintype Err]
  /-- law of the random choices `ω` -/
  μ : W → ℝ
  /-- law of the error vector -/
  ν : Err → ℝ
  /-- law of the outcomes of the runs, given `ω` and the error -/
  lam : W → Err → T → ℝ
  ev : Err → Fin S → F
  /-- the estimates `Θ'` of stage `i`, slot `j` -/
  th : ℕ → Fin S → W → Err → T → ℝ
  /-- the estimates `A'` of stage `i`, slot `j` -/
  A : ℕ → Fin S → W → Err → T → F
  /-- the rounding of the final state (the output of the decoder as a function of `ξ_I`) -/
  dec : Err → (Fin S → F) → (Fin S → F)
  μ_nonneg : ∀ a, 0 ≤ μ a
  μ_sum : ∑ a, μ a = 1
  ν_nonneg : ∀ e, 0 ≤ ν e
  ν_sum : ∑ e, ν e = 1
  lam_nonneg : ∀ a e τ, 0 ≤ lam a e τ
  lam_sum : ∀ a e, ∑ τ, lam a e τ = 1

attribute [instance] DecoderModel.fW DecoderModel.fT DecoderModel.fE

namespace DecoderModel
variable {S : ℕ} {F : Type u} [NormedAddCommGroup F] [NormedSpace ℝ F] [NeZero S]
variable (M : DecoderModel S F)

/-- The law of one repetition (error and run outcome) given `ω`. -/
def kap (a : M.W) (z : M.Err × M.T) : ℝ := M.ν z.1 * M.lam a z.1 z.2

lemma kap_nonneg (a : M.W) (z : M.Err × M.T) : 0 ≤ M.kap a z :=
  mul_nonneg (M.ν_nonneg _) (M.lam_nonneg _ _ _)

lemma kap_sum (a : M.W) : ∑ z, M.kap a z = 1 := by
  unfold kap
  rw [Fintype.sum_prod_type]
  simp_rw [← Finset.mul_sum, M.lam_sum, mul_one]
  exact M.ν_sum

/-- The states of the run `(a, z)`. -/
def xi (d0 : ℝ) (a : M.W) (z : M.Err × M.T) : ℕ → Fin S → F :=
  xiSeq d0 (fun i j => M.th i j a z.1 z.2) (fun i j => M.A i j a z.1 z.2)

/-- The decoder fails on the run: the output is not the error. -/
def Fl (d0 : ℝ) (I : ℕ) (a : M.W) (z : M.Err × M.T) : Prop :=
  M.dec z.1 (M.xi d0 a z I) ≠ M.ev z.1

/-- The error is too large for the test. -/
def Big (d0 : ℝ) (z : M.Err × M.T) : Prop := d0 < tn (M.ev z.1)

/-- The test returns a segment on this run. -/
def Ret (d0 : ℝ) (I : ℕ) (a : M.W) (z : M.Err × M.T) : Prop := M.Fl d0 I a z ∧ ¬ M.Big d0 z

/-- Outcome (i) or (ii) of the correctness lemma for the run. -/
def Correct (θ0 d0 : ℝ) (I : ℕ) (Θs : ℕ → Fin S → (Fin S → F) → ℝ)
    (As : ℕ → Fin S → (Fin S → F) → F) (a : M.W) (z : M.Err × M.T) : Prop :=
  CaseI d0 I (M.dec z.1) (M.ev z.1) (fun i j => M.th i j a z.1 z.2) (fun i j => M.A i j a z.1 z.2) ∨
  CaseII θ0 d0 I Θs As (M.ev z.1) (fun i j => M.th i j a z.1 z.2) (fun i j => M.A i j a z.1 z.2)

/-- The segment of outcome (ii) on the run is not decodable. -/
def SegND (θ0 d0 : ℝ) (I : ℕ) (Θs : ℕ → Fin S → (Fin S → F) → ℝ)
    (As : ℕ → Fin S → (Fin S → F) → F) (a : M.W) (z : M.Err × M.T) : Prop :=
  CaseII θ0 d0 I Θs As (M.ev z.1) (fun i j => M.th i j a z.1 z.2) (fun i j => M.A i j a z.1 z.2)

/-- The failure probability `f(ω)` of the decoder `Dec_ω`. -/
def fail (d0 : ℝ) (I : ℕ) (a : M.W) : ℝ := ∑ z, M.kap a z * ind (M.Fl d0 I a z)

/-- The probability space of the test: `ω` and the `N₁` repetitions. -/
def space (N1 : ℕ) : M.W × (Fin N1 → M.Err × M.T) → ℝ := pw N1 M.μ M.kap

/-! ### Named hypotheses -/

/-- Median of means ([1, Lemma 21.5], with the independence of the random choices of a stage from
the earlier ones): for every error with `|||e||| ≤ d₀` the stage hypothesis `MoMFail` holds with
probability parameter `p`, for the laws of `ω` and of the runs given `e`. -/
def MoMFailAll (θ0 d0 p : ℝ) (Θs : ℕ → Fin S → (Fin S → F) → ℝ)
    (As : ℕ → Fin S → (Fin S → F) → F) (I : ℕ) : Prop :=
  ∀ e, tn (M.ev e) ≤ d0 →
    MoMFail (fun y : M.W × M.T => M.μ y.1 * M.lam y.1 e y.2) θ0 d0 p Θs As (M.ev e)
      (fun i j y => M.th i j y.1 e y.2) (fun i j y => M.A i j y.1 e y.2) I

/-- Concentration of the error vector ([1, Fact 2.3(b)] with the slot norm): the error exceeds `d₀`
in the norm `|||.|||` with probability at most `q₀`. -/
def Fact23b (d0 q0 : ℝ) : Prop := ∑ e, M.ν e * ind (d0 < tn (M.ev e)) ≤ q0

/-- Rounding ([1, Fact 2.1(d) and (g)]): a state within Euclidean distance `1/(2B)` of the error
is rounded to the error. -/
def Babai (B : ℝ) : Prop := ∀ e x, en (M.ev e - x) < 1 / (2 * B) → M.dec e x = M.ev e

end DecoderModel

/-- ([1, Lemma 21.3(e)]) Every slot segment with `|||ū||| ≤ 1` is decodable (the conclusion for a
smooth lattice). -/
def Lemma213e {S : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [NeZero S]
    (θ0 : ℝ) (Θs : ℕ → Fin S → (Fin S → F) → ℝ) (As : ℕ → Fin S → (Fin S → F) → F) : Prop :=
  ∀ i j u, tn u ≤ 1 → Dec θ0 Θs As i j u

lemma dd_lt_of_I {B d0 : ℝ} (hB : 0 < B) (hd0 : 0 < d0) {I : ℕ} (h : 2.1 * B * d0 ≤ 4 ^ I) :
    dd d0 I < 1 / (2 * B) := by
  unfold dd
  have h4 : (0 : ℝ) < 4 ^ I := by positivity
  rw [div_lt_div_iff₀ h4 (by positivity)]
  nlinarith [mul_pos hB hd0]

lemma tn_ubar_le {S : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [NeZero S]
    {d0 : ℝ} (hd0 : 0 < d0) (e ξ : Fin S → F) (i : ℕ) (h : tn (e - ξ) ≤ dd d0 i) :
    tn (ubar d0 e ξ i) ≤ 1 := by
  have hdi := dd_pos hd0 i
  rw [tn_le_iff]
  intro j
  have h1 := (tn_le_iff _).1 h j
  simp only [ubar, Pi.smul_apply, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hdi.le)]
  calc (dd d0 i)⁻¹ * ‖(e - ξ) j‖ ≤ (dd d0 i)⁻¹ * dd d0 i :=
        mul_le_mul_of_nonneg_left h1 (inv_nonneg.2 hdi.le)
    _ = 1 := inv_mul_cancel₀ hdi.ne'

namespace DecoderModel
variable {S : ℕ} {F : Type u} [NormedAddCommGroup F] [NormedSpace ℝ F] [NeZero S]
variable (M : DecoderModel S F)

/-- Splitting the probability over the error. -/
lemma prob_split (Qe : M.Err → M.W → M.T → Prop) :
    prob (fun x : M.W × (M.Err × M.T) => M.μ x.1 * M.kap x.1 x.2) (fun x => Qe x.2.1 x.1 x.2.2)
      = ∑ e, M.ν e * prob (fun y : M.W × M.T => M.μ y.1 * M.lam y.1 e y.2)
          (fun y => Qe e y.1 y.2) := by
  unfold prob kap
  simp only [Fintype.sum_prod_type]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun e _ => ?_)
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl (fun a _ => ?_)
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl (fun τ _ => ?_)
  ring

lemma space_nonneg (N1 : ℕ) (x) : 0 ≤ M.space N1 x :=
  pw_nonneg N1 M.μ_nonneg M.kap_nonneg x

/-- For an error with `|||e||| ≤ d₀`, the correctness lemma holds with failure probability
`I p`, over `ω` and the runs. -/
lemma bad_given_error {θ0 d0 p B : ℝ} (hθ0 : 0 < θ0) (hd0 : 0 < d0) (hp : 0 ≤ p) {I : ℕ}
    {Θs : ℕ → Fin S → (Fin S → F) → ℝ} {As : ℕ → Fin S → (Fin S → F) → F}
    (hM : M.MoMFailAll θ0 d0 p Θs As I) (hBab : M.Babai B) (hI : dd d0 I < 1 / (2 * B))
    (e : M.Err) :
    prob (fun y : M.W × M.T => M.μ y.1 * M.lam y.1 e y.2)
      (fun y => ¬ M.Big d0 (e, y.2) ∧ ¬ M.Correct θ0 d0 I Θs As y.1 (e, y.2)) ≤ I * p := by
  have hw : ∀ y : M.W × M.T, 0 ≤ M.μ y.1 * M.lam y.1 e y.2 :=
    fun y => mul_nonneg (M.μ_nonneg _) (M.lam_nonneg _ _ _)
  by_cases hb : d0 < tn (M.ev e)
  · have h0 : prob (fun y : M.W × M.T => M.μ y.1 * M.lam y.1 e y.2)
        (fun y => ¬ M.Big d0 (e, y.2) ∧ ¬ M.Correct θ0 d0 I Θs As y.1 (e, y.2)) = 0 := by
      unfold prob
      refine Finset.sum_eq_zero (fun y _ => ?_)
      have : ¬ (¬ M.Big d0 (e, y.2) ∧ ¬ M.Correct θ0 d0 I Θs As y.1 (e, y.2)) :=
        fun h => h.1 hb
      simp [ind, this]
    rw [h0]; exact mul_nonneg (Nat.cast_nonneg I) hp
  · have hw1 : ∑ y : M.W × M.T, M.μ y.1 * M.lam y.1 e y.2 = 1 := by
      rw [Fintype.sum_prod_type]
      simp_rw [← Finset.mul_sum, M.lam_sum, mul_one]
      exact M.μ_sum
    have hL := lemma21_8 hw hw1 hθ0 hd0 hp (not_lt.1 hb) (hBab e) hI (hM e (not_lt.1 hb))
    exact (prob_mono hw (fun y h => h.2)).trans hL

/-- The probability that a single repetition of the test is bad, over `ω`, the error and the
runs, is at most `I p`. -/
lemma marginal_bad {θ0 d0 p B : ℝ} (hθ0 : 0 < θ0) (hd0 : 0 < d0) (hp : 0 ≤ p) {I : ℕ}
    {Θs : ℕ → Fin S → (Fin S → F) → ℝ} {As : ℕ → Fin S → (Fin S → F) → F}
    (hM : M.MoMFailAll θ0 d0 p Θs As I) (hBab : M.Babai B) (hI : dd d0 I < 1 / (2 * B)) :
    prob (fun x : M.W × (M.Err × M.T) => M.μ x.1 * M.kap x.1 x.2)
      (fun x => ¬ M.Big d0 x.2 ∧ ¬ M.Correct θ0 d0 I Θs As x.1 x.2) ≤ I * p := by
  have := M.prob_split (fun e a τ => ¬ M.Big d0 (e, τ) ∧ ¬ M.Correct θ0 d0 I Θs As a (e, τ))
  refine le_of_eq_of_le this ?_
  calc ∑ e, M.ν e * prob (fun y : M.W × M.T => M.μ y.1 * M.lam y.1 e y.2)
        (fun y => ¬ M.Big d0 (e, y.2) ∧ ¬ M.Correct θ0 d0 I Θs As y.1 (e, y.2))
      ≤ ∑ e, M.ν e * (I * p) :=
        Finset.sum_le_sum (fun e _ => mul_le_mul_of_nonneg_left
          (M.bad_given_error hθ0 hd0 hp hM hBab hI e) (M.ν_nonneg e))
    _ = I * p := by rw [← Finset.sum_mul, M.ν_sum, one_mul]


lemma sum_big (d0 : ℝ) (a : M.W) :
    ∑ z, M.kap a z * ind (M.Big d0 z) = ∑ e, M.ν e * ind (d0 < tn (M.ev e)) := by
  unfold kap Big
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl (fun e _ => ?_)
  have : ∀ τ, M.ν (e, τ).1 * M.lam a (e, τ).1 (e, τ).2 * ind (d0 < tn (M.ev (e, τ).1))
      = M.ν e * ind (d0 < tn (M.ev e)) * M.lam a e τ := by intro τ; simp only; ring
  simp_rw [this]
  rw [← Finset.mul_sum, M.lam_sum, mul_one]

/-- Each repetition returns a segment with probability at least `f(ω) - q₀`. -/
lemma ret_lower {d0 q0 : ℝ} (hq : M.Fact23b d0 q0) (I : ℕ) (a : M.W) :
    M.fail d0 I a - q0 ≤ ∑ z, M.kap a z * ind (M.Ret d0 I a z) := by
  have h1 : M.fail d0 I a ≤ ∑ z, M.kap a z * ind (M.Ret d0 I a z) + ∑ z, M.kap a z * ind (M.Big d0 z) := by
    unfold fail
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum (fun z _ => ?_)
    rw [← mul_add]
    refine mul_le_mul_of_nonneg_left ?_ (M.kap_nonneg a z)
    by_cases hb : M.Big d0 z
    · have := ind_nonneg (M.Ret d0 I a z)
      have h2 : ind (M.Big d0 z) = 1 := by simp [ind, hb]
      have := ind_le_one (M.Fl d0 I a z)
      linarith
    · have : ind (M.Fl d0 I a z) ≤ ind (M.Ret d0 I a z) :=
        ind_mono (fun h => ⟨h, hb⟩)
      have := ind_nonneg (M.Big d0 z)
      linarith
  have h2 := M.sum_big d0 a
  have : ∑ z, M.kap a z * ind (M.Big d0 z) ≤ q0 := by rw [h2]; exact hq
  linarith

/-- **Proposition 21.10(b).**  Whatever the laws of the random choices and of the runs, the
decoder is returned with failure probability above `f₀` with probability at most
`(1 - f₀/2)^{N₁} ≤ e^{-f₀ N₁/2}`, provided `q₀ ≤ f₀/2`. -/
theorem prop21_10b {d0 q0 f0 : ℝ} (hq : M.Fact23b d0 q0) (hq0 : q0 ≤ f0 / 2) (hf0 : 0 < f0)
    (hf1 : f0 ≤ 2) (I N1 : ℕ) :
    prob (M.space N1) (fun x => f0 < M.fail d0 I x.1 ∧ ∀ k, ¬ M.Ret d0 I x.1 (x.2 k))
      ≤ (1 - f0 / 2) ^ N1 := by
  unfold space
  rw [pw_none N1 M.μ M.kap M.kap_sum (fun a z => M.Ret d0 I a z) (fun a => f0 < M.fail d0 I a)]
  have hb : ∀ a, M.μ a * ind (f0 < M.fail d0 I a) *
      (1 - ∑ z, M.kap a z * ind (M.Ret d0 I a z)) ^ N1 ≤ M.μ a * (1 - f0 / 2) ^ N1 := by
    intro a
    have hμ := M.μ_nonneg a
    by_cases hf : f0 < M.fail d0 I a
    · have hr : f0 / 2 ≤ ∑ z, M.kap a z * ind (M.Ret d0 I a z) := by
        have := M.ret_lower hq I a; linarith
      have hr1 : ∑ z, M.kap a z * ind (M.Ret d0 I a z) ≤ 1 := by
        calc _ ≤ ∑ z, M.kap a z := Finset.sum_le_sum (fun z _ => by
              have := ind_le_one (M.Ret d0 I a z); have := M.kap_nonneg a z; nlinarith)
          _ = 1 := M.kap_sum a
      have h0 : 0 ≤ 1 - ∑ z, M.kap a z * ind (M.Ret d0 I a z) := by linarith
      have : (1 - ∑ z, M.kap a z * ind (M.Ret d0 I a z)) ^ N1 ≤ (1 - f0 / 2) ^ N1 :=
        pow_le_pow_left₀ h0 (by linarith) N1
      have hind : ind (f0 < M.fail d0 I a) = 1 := by simp [ind, hf]
      rw [hind, mul_one]
      exact mul_le_mul_of_nonneg_left this hμ
    · have : ind (f0 < M.fail d0 I a) = 0 := by simp [ind, hf]
      rw [this, mul_zero, zero_mul]
      exact mul_nonneg hμ (pow_nonneg (by linarith) _)
  calc _ ≤ ∑ a, M.μ a * (1 - f0 / 2) ^ N1 := Finset.sum_le_sum (fun a _ => hb a)
    _ = (1 - f0 / 2) ^ N1 := by rw [← Finset.sum_mul, M.μ_sum, one_mul]


lemma ret_not_segND {θ0 d0 : ℝ} {I : ℕ} {Θs : ℕ → Fin S → (Fin S → F) → ℝ}
    {As : ℕ → Fin S → (Fin S → F) → F} {a : M.W} {z : M.Err × M.T}
    (hr : M.Ret d0 I a z) (hn : ¬ M.SegND θ0 d0 I Θs As a z) :
    ¬ M.Big d0 z ∧ ¬ M.Correct θ0 d0 I Θs As a z := by
  refine ⟨hr.2, ?_⟩
  rintro (h | h)
  · exact hr.1 h
  · exact hn h

lemma ret_smooth {θ0 d0 : ℝ} (hd0 : 0 < d0) {I : ℕ} {Θs : ℕ → Fin S → (Fin S → F) → ℝ}
    {As : ℕ → Fin S → (Fin S → F) → F} (hsm : Lemma213e θ0 Θs As) {a : M.W} {z : M.Err × M.T}
    (hr : M.Ret d0 I a z) : ¬ M.Big d0 z ∧ ¬ M.Correct θ0 d0 I Θs As a z := by
  refine ⟨hr.2, ?_⟩
  rintro (h | h)
  · exact hr.1 h
  · obtain ⟨i, -, hle, -, -, j, -, hnd⟩ := h
    exact hnd (hsm i j _ (tn_ubar_le hd0 _ _ i hle))

/-- A bad repetition among the `N₁` has probability at most `N₁ (I p)`. -/
lemma rep_bad {θ0 d0 p B : ℝ} (hθ0 : 0 < θ0) (hd0 : 0 < d0) (hp : 0 ≤ p) {I : ℕ}
    {Θs : ℕ → Fin S → (Fin S → F) → ℝ} {As : ℕ → Fin S → (Fin S → F) → F}
    (hM : M.MoMFailAll θ0 d0 p Θs As I) (hBab : M.Babai B) (hI : dd d0 I < 1 / (2 * B))
    (N1 : ℕ) :
    prob (M.space N1) (fun x => ∃ k ∈ (Finset.univ : Finset (Fin N1)),
      ¬ M.Big d0 (x.2 k) ∧ ¬ M.Correct θ0 d0 I Θs As x.1 (x.2 k)) ≤ N1 * (I * p) := by
  have hU := prob_exists_le (pw_nonneg N1 M.μ_nonneg M.kap_nonneg) (Finset.univ : Finset (Fin N1))
    (fun k (x : M.W × (Fin N1 → M.Err × M.T)) =>
      ¬ M.Big d0 (x.2 k) ∧ ¬ M.Correct θ0 d0 I Θs As x.1 (x.2 k))
  refine hU.trans ?_
  have : ∀ k : Fin N1, prob (pw N1 M.μ M.kap) (fun x : M.W × (Fin N1 → M.Err × M.T) =>
      ¬ M.Big d0 (x.2 k) ∧ ¬ M.Correct θ0 d0 I Θs As x.1 (x.2 k)) ≤ I * p := by
    intro k
    rw [pw_marginal N1 M.μ M.kap M.kap_sum k
      (fun a z => ¬ M.Big d0 z ∧ ¬ M.Correct θ0 d0 I Θs As a z)]
    exact M.marginal_bad hθ0 hd0 hp hM hBab hI
  calc _ ≤ ∑ _k : Fin N1, (I * p) := Finset.sum_le_sum (fun k _ => this k)
    _ = N1 * (I * p) := by simp

end DecoderModel

lemma exp_bound {f0 ε0 : ℝ} {N1 : ℕ} (hf0 : 0 < f0) (hf1 : f0 ≤ 2) (hε0 : 0 < ε0)
    (hN1 : 2 * Real.log (5 / ε0) / f0 ≤ N1) : (1 - f0 / 2) ^ N1 ≤ ε0 / 5 := by
  have h1 : 1 - f0 / 2 ≤ Real.exp (-(f0 / 2)) := Real.one_sub_le_exp_neg _
  have h2 : (1 - f0 / 2) ^ N1 ≤ Real.exp (-(f0 / 2)) ^ N1 :=
    pow_le_pow_left₀ (by linarith) h1 N1
  rw [← Real.exp_nat_mul] at h2
  have h3 : Real.log (5 / ε0) ≤ f0 / 2 * N1 := by
    rw [div_le_iff₀ hf0] at hN1; linarith
  have h4 : Real.exp (N1 * -(f0 / 2)) ≤ Real.exp (-Real.log (5 / ε0)) :=
    Real.exp_le_exp.2 (by linarith)
  have h5 : Real.exp (-Real.log (5 / ε0)) = ε0 / 5 := by
    rw [Real.exp_neg, Real.exp_log (by positivity)]; field_simp
  linarith

namespace DecoderModel
variable {S : ℕ} {F : Type u} [NormedAddCommGroup F] [NormedSpace ℝ F] [NeZero S]
variable (M : DecoderModel S F)

lemma Nat_pos_of_bound {f0 ε0 : ℝ} {N1 : ℕ} (hf0 : 0 < f0) (hε0 : 0 < ε0) (hε1 : ε0 ≤ 1 / 4)
    (hN1 : 2 * Real.log (5 / ε0) / f0 ≤ N1) : 0 < N1 := by
  have h1 : (1 : ℝ) < 5 / ε0 := by rw [lt_div_iff₀ hε0]; linarith
  have h2 : 0 < Real.log (5 / ε0) := Real.log_pos h1
  have h3 : (0 : ℝ) < N1 := lt_of_lt_of_le (by positivity) hN1
  exact_mod_cast h3

lemma bad_bound {I N1 : ℕ} {ε0 : ℝ} (hε0 : 0 < ε0) (hN : 0 < N1) :
    (N1 : ℝ) * (I * (ε0 / (5 * (I + 1) * N1))) ≤ ε0 / 5 := by
  have hN' : (0 : ℝ) < N1 := by exact_mod_cast hN
  have hI : (0 : ℝ) ≤ I := Nat.cast_nonneg I
  have : (N1 : ℝ) * (I * (ε0 / (5 * (I + 1) * N1))) = ε0 / 5 * (I / (I + 1)) := by
    field_simp
  rw [this]
  have : (I : ℝ) / (I + 1) ≤ 1 := by rw [div_le_one (by linarith)]; linarith
  nlinarith

/-- **Proposition 21.10(a), main theorem of the test (slot version).**  Let `p = ε₀/(5 (I+1) N₁)`
and `N₁ ≥ 2 ln(5/ε₀)/f₀`.  Except with probability `ε₀`, the test does not return a decoder whose
failure probability exceeds `f₀`, and a segment that it returns (the segment of outcome (ii) for the
least stage with large error) is not decodable. -/
theorem test_decoder {θ0 d0 B q0 f0 ε0 : ℝ} (hθ0 : 0 < θ0) (hd0 : 0 < d0) (hB : 0 < B)
    (hf0 : 0 < f0) (hf1 : f0 ≤ 1 / 4) (hε0 : 0 < ε0) (hε1 : ε0 ≤ 1 / 4) {I N1 : ℕ}
    {Θs : ℕ → Fin S → (Fin S → F) → ℝ} {As : ℕ → Fin S → (Fin S → F) → F}
    (hIB : 2.1 * B * d0 ≤ 4 ^ I) (hN1 : 2 * Real.log (5 / ε0) / f0 ≤ N1)
    (hq : M.Fact23b d0 q0) (hq0 : q0 ≤ f0 / 2) (hBab : M.Babai B)
    (hM : M.MoMFailAll θ0 d0 (ε0 / (5 * (I + 1) * N1)) Θs As I) :
    prob (M.space N1) (fun x =>
      (f0 < M.fail d0 I x.1 ∧ ∀ k, ¬ M.Ret d0 I x.1 (x.2 k)) ∨
      ∃ k ∈ (Finset.univ : Finset (Fin N1)),
        M.Ret d0 I x.1 (x.2 k) ∧ ¬ M.SegND θ0 d0 I Θs As x.1 (x.2 k)) ≤ ε0 := by
  have hN := Nat_pos_of_bound hf0 hε0 hε1 hN1
  have hN' : (0 : ℝ) < N1 := by exact_mod_cast hN
  have hp : 0 ≤ ε0 / (5 * (I + 1) * N1) := by positivity
  have hI := dd_lt_of_I hB hd0 hIB
  have hw := M.space_nonneg N1
  refine (prob_or_le hw _ _).trans ?_
  have hb := M.prop21_10b hq hq0 hf0 (by linarith) I N1
  have hb2 := exp_bound (N1 := N1) hf0 (by linarith) hε0 hN1
  have hr := M.rep_bad hθ0 hd0 hp hM hBab hI N1
  have hr2 := bad_bound (I := I) hε0 hN
  have hsub : prob (M.space N1) (fun x => ∃ k ∈ (Finset.univ : Finset (Fin N1)),
        M.Ret d0 I x.1 (x.2 k) ∧ ¬ M.SegND θ0 d0 I Θs As x.1 (x.2 k)) ≤
      prob (M.space N1) (fun x => ∃ k ∈ (Finset.univ : Finset (Fin N1)),
        ¬ M.Big d0 (x.2 k) ∧ ¬ M.Correct θ0 d0 I Θs As x.1 (x.2 k)) :=
    prob_mono hw (fun x ⟨k, hk, h1, h2⟩ => ⟨k, hk, M.ret_not_segND h1 h2⟩)
  linarith

/-- With the conclusion of the smoothness lemma (every slot segment decodable), the test returns a
decoder of failure probability at most `f₀`, except with probability `ε₀`. -/
theorem test_decoder_smooth {θ0 d0 B q0 f0 ε0 : ℝ} (hθ0 : 0 < θ0) (hd0 : 0 < d0) (hB : 0 < B)
    (hf0 : 0 < f0) (hf1 : f0 ≤ 1 / 4) (hε0 : 0 < ε0) (hε1 : ε0 ≤ 1 / 4) {I N1 : ℕ}
    {Θs : ℕ → Fin S → (Fin S → F) → ℝ} {As : ℕ → Fin S → (Fin S → F) → F}
    (hIB : 2.1 * B * d0 ≤ 4 ^ I) (hN1 : 2 * Real.log (5 / ε0) / f0 ≤ N1)
    (hq : M.Fact23b d0 q0) (hq0 : q0 ≤ f0 / 2) (hBab : M.Babai B)
    (hM : M.MoMFailAll θ0 d0 (ε0 / (5 * (I + 1) * N1)) Θs As I)
    (hsm : Lemma213e θ0 Θs As) :
    prob (M.space N1) (fun x =>
      (f0 < M.fail d0 I x.1 ∧ ∀ k, ¬ M.Ret d0 I x.1 (x.2 k)) ∨
      ∃ k ∈ (Finset.univ : Finset (Fin N1)), M.Ret d0 I x.1 (x.2 k)) ≤ ε0 := by
  have hN := Nat_pos_of_bound hf0 hε0 hε1 hN1
  have hN' : (0 : ℝ) < N1 := by exact_mod_cast hN
  have hp : 0 ≤ ε0 / (5 * (I + 1) * N1) := by positivity
  have hI := dd_lt_of_I hB hd0 hIB
  have hw := M.space_nonneg N1
  refine (prob_or_le hw _ _).trans ?_
  have hb := M.prop21_10b hq hq0 hf0 (by linarith) I N1
  have hb2 := exp_bound (N1 := N1) hf0 (by linarith) hε0 hN1
  have hr := M.rep_bad hθ0 hd0 hp hM hBab hI N1
  have hr2 := bad_bound (I := I) hε0 hN
  have hsub : prob (M.space N1) (fun x => ∃ k ∈ (Finset.univ : Finset (Fin N1)),
        M.Ret d0 I x.1 (x.2 k)) ≤
      prob (M.space N1) (fun x => ∃ k ∈ (Finset.univ : Finset (Fin N1)),
        ¬ M.Big d0 (x.2 k) ∧ ¬ M.Correct θ0 d0 I Θs As x.1 (x.2 k)) :=
    prob_mono hw (fun x ⟨k, hk, h1⟩ => ⟨k, hk, M.ret_smooth hd0 hsm h1⟩)
  linarith

end DecoderModel

/-! ### Non-vacuity -/

section NonVac

lemma ind_of_not {P : Prop} (h : ¬ P) : ind P = 0 := by unfold ind; simp [h]

/-- A concrete model: one slot (`N = 2`), real slot vectors, one random choice, the error `0`;
the estimates equal the invariants of the segments exactly, and the rounding returns `0`. -/
def M0 : DecoderModel 1 ℝ where
  W := Unit
  T := Unit
  Err := Unit
  μ := fun _ => 1
  ν := fun _ => 1
  lam := fun _ _ _ => 1
  ev := fun _ => 0
  th := fun _ _ _ _ _ => 1
  A := fun _ _ _ _ _ => 0
  dec := fun _ _ => 0
  μ_nonneg := fun _ => zero_le_one
  μ_sum := by simp
  ν_nonneg := fun _ => zero_le_one
  ν_sum := by simp
  lam_nonneg := fun _ _ _ => zero_le_one
  lam_sum := by simp

/-- Invariants of the segments in the concrete model: `Θ = 1`, `A = ū/2`. -/
def Θ0 : ℕ → Fin 1 → (Fin 1 → ℝ) → ℝ := fun _ _ _ => 1
def A0 : ℕ → Fin 1 → (Fin 1 → ℝ) → ℝ := fun _ j u => u j / 2

lemma xi0 (i : ℕ) :
    xiSeq (S := 1) (F := ℝ) (1 : ℝ) (fun _ _ => (1 : ℝ)) (fun _ _ => (0 : ℝ)) i = 0 := by
  induction i with
  | zero => rfl
  | succ i ih => funext j; simp [xiSeq, ih]

lemma M0_mom (p : ℝ) (hp : 0 ≤ p) (I : ℕ) :
    M0.MoMFailAll 1 1 p Θ0 A0 I := by
  intro e _ i _ x _
  have hxi : ∀ ω : M0.W × M0.T, xiO (1 : ℝ) (fun i j y => M0.th i j y.1 e y.2)
      (fun i j y => M0.A i j y.1 e y.2) ω i = 0 := fun ω => xi0 i
  have hclose : ∀ ω : M0.W × M0.T, ∀ j, CloseO 1 1 Θ0 A0 (M0.ev e)
      (fun i j y => M0.th i j y.1 e y.2) (fun i j y => M0.A i j y.1 e y.2) ω i j := by
    intro ω j
    unfold CloseO Close
    have : xiSeq (1 : ℝ) (fun i j => M0.th i j ω.1 e ω.2) (fun i j => M0.A i j ω.1 e ω.2) i = 0 := xi0 i
    rw [this]
    simp [M0, Θ0, A0, ubar]
  have h0 : prob (fun y : M0.W × M0.T => M0.μ y.1 * M0.lam y.1 e y.2)
      (fun ω => xiO (1 : ℝ) (fun i j y => M0.th i j y.1 e y.2)
        (fun i j y => M0.A i j y.1 e y.2) ω i = x ∧ ∃ j, ¬ CloseO 1 1 Θ0 A0 (M0.ev e)
          (fun i j y => M0.th i j y.1 e y.2) (fun i j y => M0.A i j y.1 e y.2) ω i j) = 0 := by
    unfold prob
    refine Finset.sum_eq_zero (fun ω _ => ?_)
    have : ¬ (xiO (1 : ℝ) (fun i j y => M0.th i j y.1 e y.2)
        (fun i j y => M0.A i j y.1 e y.2) ω i = x ∧ ∃ j, ¬ CloseO 1 1 Θ0 A0 (M0.ev e)
          (fun i j y => M0.th i j y.1 e y.2) (fun i j y => M0.A i j y.1 e y.2) ω i j) := by
      rintro ⟨-, j, hj⟩; exact hj (hclose ω j)
    rw [ind_of_not this, mul_zero]
  rw [h0]
  exact mul_nonneg hp (prob_nonneg (fun ω => by simp [M0]) _)

lemma M0_babai : M0.Babai 1 := by intro e x _; rfl

lemma M0_fact : M0.Fact23b 1 (0.18 ^ 16) := by
  unfold DecoderModel.Fact23b
  have : ¬ ((1 : ℝ) < tn (M0.ev ())) := by
    have : tn (M0.ev ()) = 0 := by
      apply le_antisymm
      · rw [tn_le_iff]; intro j; simp [M0]
      · exact tn_nonneg _
    rw [this]; norm_num
  have h0 : ∑ e : M0.Err, M0.ν e * ind ((1 : ℝ) < tn (M0.ev e)) = 0 :=
    Finset.sum_eq_zero (fun e _ => by rw [ind_of_not (show ¬ (1 : ℝ) < tn (M0.ev e) from this), mul_zero])
  rw [h0]; positivity

lemma M0_smooth : Lemma213e (1 : ℝ) Θ0 A0 := by
  intro i j u _
  unfold Dec Θ0 A0
  refine ⟨by norm_num, ?_⟩
  simp
  norm_num [abs_of_nonneg]
  have : (2 : ℝ) * (u j / 2) - u j = 0 := by ring
  rw [this]; norm_num

lemma log20 : Real.log 20 ≤ 3 := by
  rw [Real.log_le_iff_le_exp (by norm_num)]
  have h := Real.exp_one_gt_d9
  have : Real.exp 3 = Real.exp 1 ^ 3 := by rw [← Real.exp_nat_mul]; norm_num
  rw [this]
  have h3 : (2.7182818283 : ℝ) ^ 3 ≤ Real.exp 1 ^ 3 := pow_le_pow_left₀ (by norm_num) h.le 3
  norm_num at h3
  linarith

/-- Concrete instance (`n = 16`, `N = 2`, `I = 3`, `f₀ = ε₀ = 1/4`, `N₁ = 24`): all hypotheses of
`test_decoder` hold together, and the conclusion follows. -/
theorem nonvac_test_decoder :
    prob (M0.space 24) (fun x =>
      ((1 / 4 : ℝ) < M0.fail 1 3 x.1 ∧ ∀ k, ¬ M0.Ret 1 3 x.1 (x.2 k)) ∨
      ∃ k ∈ (Finset.univ : Finset (Fin 24)),
        M0.Ret 1 3 x.1 (x.2 k) ∧ ¬ M0.SegND 1 1 3 Θ0 A0 x.1 (x.2 k)) ≤ 1 / 4 := by
  refine M0.test_decoder (θ0 := 1) (d0 := 1) (B := 1) (q0 := 0.18 ^ 16) (f0 := 1 / 4)
    (ε0 := 1 / 4) (I := 3) (N1 := 24) (Θs := Θ0) (As := A0) one_pos one_pos one_pos
    (by norm_num) le_rfl (by norm_num) le_rfl (by norm_num) ?_ M0_fact (by norm_num) M0_babai
    (M0_mom _ (by positivity) _)
  have := log20
  have h : (2 : ℝ) * Real.log (5 / (1 / 4)) / (1 / 4) ≤ 24 := by
    have : (5 : ℝ) / (1 / 4) = 20 := by norm_num
    rw [this]; linarith
  exact_mod_cast h

/-- The same instance satisfies the smoothness conclusion, so a decoder is returned. -/
theorem nonvac_test_decoder_smooth :
    prob (M0.space 24) (fun x =>
      ((1 / 4 : ℝ) < M0.fail 1 3 x.1 ∧ ∀ k, ¬ M0.Ret 1 3 x.1 (x.2 k)) ∨
      ∃ k ∈ (Finset.univ : Finset (Fin 24)), M0.Ret 1 3 x.1 (x.2 k)) ≤ 1 / 4 := by
  refine M0.test_decoder_smooth (θ0 := 1) (d0 := 1) (B := 1) (q0 := 0.18 ^ 16) (f0 := 1 / 4)
    (ε0 := 1 / 4) (I := 3) (N1 := 24) (Θs := Θ0) (As := A0) one_pos one_pos one_pos
    (by norm_num) le_rfl (by norm_num) le_rfl (by norm_num) ?_ M0_fact (by norm_num) M0_babai
    (M0_mom _ (by positivity) _) M0_smooth
  have := log20
  have h : (2 : ℝ) * Real.log (5 / (1 / 4)) / (1 / 4) ≤ 24 := by
    have : (5 : ℝ) / (1 / 4) = 20 := by norm_num
    rw [this]; linarith
  exact_mod_cast h

/-- With `N₁ = 1` repetition the bound fails: `f₀ = ε₀ = 1/4`, the requirement
`N₁ ≥ 2 ln(5/ε₀)/f₀ = 8 ln 20 > 8` is violated, and `(1 - f₀/2)^{N₁} = 7/8 > 1/20 = ε₀/5`
(also `e^{-f₀ N₁/2} = e^{-1/8} > 7/8 > 1/20`). -/
theorem nonvac_N1_too_small :
    ¬ (2 * Real.log (5 / (1 / 4 : ℝ)) / (1 / 4) ≤ ((1 : ℕ) : ℝ)) ∧
    ¬ ((1 - (1 / 4 : ℝ) / 2) ^ 1 ≤ (1 / 4) / 5) ∧
    ¬ (Real.exp (-((1 / 4 : ℝ) * ((1 : ℕ) : ℝ) / 2)) ≤ (1 / 4) / 5) := by
  refine ⟨?_, by norm_num, ?_⟩
  · intro h
    have h20 : (5 : ℝ) / (1 / 4) = 20 := by norm_num
    rw [h20] at h
    have : (1 : ℝ) < Real.log 20 := by
      rw [Real.lt_log_iff_exp_lt (by norm_num)]
      have := Real.exp_one_lt_d9
      linarith
    push_cast at h
    linarith
  · intro h
    have h1 := Real.add_one_le_exp (-((1 / 4 : ℝ) * ((1 : ℕ) : ℝ) / 2))
    push_cast at h h1
    linarith

end NonVac

end U11Q
