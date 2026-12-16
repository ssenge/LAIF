import Mathlib
import HctrD1
import HctrD2
/-! Proposition 9, part 3: Markov and eps <= 2^{1-n/2}


Statements:
* `markov_gamma`: Pr[Gamma >= 2^k] <= 4 / 2^k   (k = n/2, so 2^{2-n/2}).
* `prop9_part3`: with n = 2k, 8k <= 2^k, E[Gamma] < 4, Pr[D* >= 4n] <= 2^-900 and
  eps <= (D* + Gamma)/2^n pointwise, Pr[eps > 2^{1-n/2}] <= 2^{2-n/2} + 2^-900.
* `prop9_part3_dec`: the same for the decryption, where the key space is acted on by the
  exchange of h1 and h2 (an equivalence of the key space).
* `prop9_part3_content`, `prop9_part3_fails`: non-vacuity. -/
namespace HctrD3

open Finset

variable {Ω : Type*} [Fintype Ω] [DecidableEq Ω]

/-- Hypothesis from part 2 (HctrD2): `E[Gamma] < 4` under the uniform law on keys. -/
def ExpGammaLt4 (Γ : Ω → ℕ) : Prop := (∑ ω, Γ ω) < 4 * Fintype.card Ω

/-- Hypothesis from part 1 (HctrD1): `D* < 4n` except with probability `2^-900`. -/
def DstarTail (n : ℕ) (D : Ω → ℕ) : Prop :=
  (((univ.filter fun ω => 4 * n ≤ D ω).card : ℕ) : ℝ) ≤ (Fintype.card Ω : ℝ) / 2 ^ 900

/-- Markov, counting form. -/
lemma markov_card (Γ : Ω → ℕ) (M : ℕ) :
    (univ.filter fun ω => M ≤ Γ ω).card * M ≤ ∑ ω, Γ ω := by
  calc (univ.filter fun ω => M ≤ Γ ω).card * M
      = ∑ _ω ∈ univ.filter (fun ω => M ≤ Γ ω), M := by simp [mul_comm]
    _ ≤ ∑ ω ∈ univ.filter (fun ω => M ≤ Γ ω), Γ ω :=
        Finset.sum_le_sum fun ω hω => (Finset.mem_filter.1 hω).2
    _ ≤ ∑ ω, Γ ω := Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)

/-- Markov for `Gamma`: `Pr[Gamma >= 2^k] <= 4/2^k`. -/
lemma markov_gamma (Γ : Ω → ℕ) (h : ExpGammaLt4 Γ) (k : ℕ) :
    (((univ.filter fun ω => 2 ^ k ≤ Γ ω).card : ℕ) : ℝ) ≤ 4 * (Fintype.card Ω : ℝ) / 2 ^ k := by
  have h1 := markov_card Γ (2 ^ k)
  have h2 : (univ.filter fun ω => 2 ^ k ≤ Γ ω).card * 2 ^ k < 4 * Fintype.card Ω :=
    lt_of_le_of_lt h1 h
  have h3 : ((univ.filter fun ω => 2 ^ k ≤ Γ ω).card : ℝ) * 2 ^ k ≤ 4 * Fintype.card Ω := by
    exact_mod_cast h2.le
  rw [le_div_iff₀ (by positivity)]
  exact h3

/-- Arithmetic: `(4n + 2^k)/2^(2k) <= 2/2^k` when `n = 2k` and `8k <= 2^k`. -/
lemma eps_arith (k : ℕ) (hk : 8 * k ≤ 2 ^ k) :
    ((4 * (2 * k : ℕ) : ℝ) + 2 ^ k) / 2 ^ (2 * k) ≤ 2 / 2 ^ k := by
  have hk' : (8 * k : ℝ) ≤ 2 ^ k := by exact_mod_cast hk
  have hp : (0 : ℝ) < 2 ^ k := by positivity
  rw [div_le_div_iff₀ (by positivity) hp, pow_mul']
  push_cast
  nlinarith [hp]

/-- Pointwise step: on the good event, `eps <= 2^{1-n/2}`. -/
lemma eps_good (k : ℕ) (hk : 8 * k ≤ 2 ^ k) (eps : ℝ) (D Γ : ℕ)
    (hε : eps ≤ ((D : ℝ) + Γ) / 2 ^ (2 * k))
    (hD : D < 4 * (2 * k)) (hΓ : Γ < 2 ^ k) : eps ≤ 2 / 2 ^ k := by
  refine hε.trans (le_trans ?_ (eps_arith k hk))
  apply div_le_div_of_nonneg_right _ (by positivity)
  have : (D : ℝ) ≤ ((4 * (2 * k) : ℕ) : ℝ) := by exact_mod_cast hD.le
  have h2 : (Γ : ℝ) ≤ 2 ^ k := by exact_mod_cast hΓ.le
  push_cast at this ⊢
  linarith

/-- Proposition 9 (HCTR++), third part. With `n = 2k`, `8k <= 2^k` (true for `n = 128`, `k = 64`),
`E[Gamma] < 4`, `Pr[D* >= 4n] <= 2^-900` and `eps <= (D* + Gamma)/2^n`:
`Pr[eps > 2^{1-n/2}] <= 2^{2-n/2} + 2^-900`. -/
theorem prop9_part3 (k : ℕ) (hk : 8 * k ≤ 2 ^ k) (Γ D : Ω → ℕ) (eps : Ω → ℝ)
    (hΓ : ExpGammaLt4 Γ) (hD : DstarTail (2 * k) D)
    (hε : ∀ ω, eps ω ≤ ((D ω : ℝ) + Γ ω) / 2 ^ (2 * k)) :
    (((univ.filter fun ω => 2 / (2 : ℝ) ^ k < eps ω).card : ℕ) : ℝ) / Fintype.card Ω
      ≤ 4 / 2 ^ k + 1 / 2 ^ 900 := by
  have hN : (0 : ℝ) < Fintype.card Ω := by
    rcases isEmpty_or_nonempty Ω with h | h
    · -- empty space: the hypothesis `ExpGammaLt4` fails
      exfalso
      simp [ExpGammaLt4] at hΓ
    · exact_mod_cast Fintype.card_pos
  have hsub : (univ.filter fun ω => 2 / (2 : ℝ) ^ k < eps ω) ⊆
      (univ.filter fun ω => 2 ^ k ≤ Γ ω) ∪ (univ.filter fun ω => 4 * (2 * k) ≤ D ω) := by
    intro ω hω
    simp only [mem_filter, mem_univ, true_and, mem_union] at hω ⊢
    by_contra hcon
    simp only [not_or, not_le] at hcon
    exact absurd (eps_good k hk (eps ω) (D ω) (Γ ω) (hε ω) hcon.2 hcon.1) (not_le.2 hω)
  have hc := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
  have hc' : (((univ.filter fun ω => 2 / (2 : ℝ) ^ k < eps ω).card : ℕ) : ℝ) ≤
      ((univ.filter fun ω => 2 ^ k ≤ Γ ω).card : ℝ) +
      ((univ.filter fun ω => 4 * (2 * k) ≤ D ω).card : ℝ) := by exact_mod_cast hc
  have m := markov_gamma Γ hΓ k
  rw [div_le_iff₀ hN]
  have : (4 * (Fintype.card Ω : ℝ) / 2 ^ k + (Fintype.card Ω : ℝ) / 2 ^ 900) =
      (4 / 2 ^ k + 1 / 2 ^ 900) * Fintype.card Ω := by ring
  unfold DstarTail at hD
  linarith [hD, m]

/-- Decryption: exchanging `h1` and `h2` is an equivalence `σ` of the key space; if the decryption
quantities are the encryption quantities composed with `σ`, the same bound holds. -/
theorem prop9_part3_dec (k : ℕ) (hk : 8 * k ≤ 2 ^ k) (σ : Ω ≃ Ω) (Γ D : Ω → ℕ) (eps : Ω → ℝ)
    (hΓ : ExpGammaLt4 Γ) (hD : DstarTail (2 * k) D)
    (hε : ∀ ω, eps ω ≤ ((D ω : ℝ) + Γ ω) / 2 ^ (2 * k)) :
    (((univ.filter fun ω => 2 / (2 : ℝ) ^ k < eps (σ ω)).card : ℕ) : ℝ) / Fintype.card Ω
      ≤ 4 / 2 ^ k + 1 / 2 ^ 900 := by
  have h := prop9_part3 k hk Γ D eps hΓ hD hε
  have hc : (univ.filter fun ω => 2 / (2 : ℝ) ^ k < eps (σ ω)).card =
      (univ.filter fun ω => 2 / (2 : ℝ) ^ k < eps ω).card := by
    apply Finset.card_equiv σ
    intro a
    simp
  rw [hc]; exact h

/-- Non-vacuity: all hypotheses hold on a one-point space for `k = 64` (`n = 128`). -/
lemma prop9_part3_content :
    ExpGammaLt4 (Ω := Unit) (fun _ => 0) ∧ DstarTail (Ω := Unit) 128 (fun _ => 0) ∧
      8 * 64 ≤ 2 ^ 64 := by
  refine ⟨?_, ?_, by norm_num⟩
  · simp [ExpGammaLt4]
  · simp [DstarTail]

/-- Non-vacuity: without the hypotheses the conclusion fails (`eps = 1` on a point). -/
lemma prop9_part3_fails :
    ¬ ((((univ.filter fun _ : Unit => 2 / (2 : ℝ) ^ 64 < (fun _ => (1:ℝ)) ()).card : ℕ) : ℝ)
        / Fintype.card Unit ≤ 4 / 2 ^ 64 + 1 / 2 ^ 900) := by
  have h1 : (2 : ℝ) ^ 900 ≥ 2 := by
    calc (2:ℝ) = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ 900 := pow_le_pow_right₀ (by norm_num) (by norm_num)
  have h2 : (1 : ℝ) / 2 ^ 900 ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) h1
  intro h
  have hlt : (2:ℝ) / 2 ^ 64 < 1 := by norm_num
  simp [hlt] at h
  rw [← one_div] at h
  have h3 : (1 : ℝ) / 2 ^ 64 ≤ 1 / 4 :=
    one_div_le_one_div_of_le (by norm_num) (by norm_num)
  have h4 : (4 : ℝ) / 2 ^ 64 = 4 * (1 / 2 ^ 64) := by ring
  linarith

#print axioms markov_gamma
#print axioms prop9_part3
#print axioms prop9_part3_dec
#print axioms prop9_part3_content
#print axioms prop9_part3_fails

end HctrD3
