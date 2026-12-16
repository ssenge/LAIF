import Mathlib
import MlweA
/-! Theorem 1 iteration (steps 1-8) and final norm bound

Statements, all in namespace MlweB:
* `LWEToGaussian`   : hypothesis [1, Proposition 22.2], one round: from vectors of norm at most `r`
                      and a Gaussian width `s` one obtains vectors of norm at most `1/s`.
* `invS`            : 1/s(rho) = sqrt2 * C1 * n^{1/2} * kappa * rho / alpha  (error width of step 6, d_0 = alpha/(sqrt2 rho)).
* `step8_radius`    : 1/s(rho_i) <= r_i/sqrt2 for rho_i = r_i/q, under alpha q >= C n^{1/2} kappa, C >= 2 C1.
* `radii_decay`     : r_i <= r_0 / (sqrt2)^i.
* `rounds_bound`    : number of rounds: 2^I >= (r_0/t)^2 gives r_I <= t; such I exists.
* `final_norm`      : sqrt(2n)/s(rho) = 2 C1 n kappa rho / alpha.
* `theorem1_iteration` : the iteration reaches every target radius, with final vectors of norm at most
                      2 C1 n kappa rho / alpha.
* `iteration_nonvacuous`, `iteration_needs_hyp` : non-vacuity.
Constants: C >= 4 C1 as in step 8 (so C >= 2 C1 holds). -/
namespace MlweB

open Real

/-- Hypothesis, [1, Proposition 22.2] (one round of the iteration), in the abstract form used by step 8:
`Good r` says that linearly independent lattice vectors of norm at most `r` are available.
Given such vectors and a Gaussian width `s > 0`, the round returns vectors of norm at most `1/s`
(the width `s` is admissible once `1/s <= r/sqrt 2`, which is what step 8 verifies). -/
def LWEToGaussian (Good : ℝ → Prop) : Prop :=
  ∀ r s : ℝ, 0 < r → 0 < s → 1 / s ≤ r / √2 → Good r → Good (1 / s)

/-- Inverse error width of step 6 in step 8: `1/s(ρ) = √2 C₁ n^{1/2} κ ρ / α`. -/
noncomputable def invS (C1 n κ α ρ : ℝ) : ℝ := √2 * C1 * √n * κ * ρ / α

/-- Contraction factor of one round, `√2 C₁ n^{1/2} κ / (α q)`. -/
noncomputable def contr (C1 n κ α q : ℝ) : ℝ := √2 * C1 * √n * κ / (α * q)

/-- Radii of the rounds: `r_{i+1} = 1/s(r_i / q)`. -/
noncomputable def radius (C1 n κ α q r0 : ℝ) : ℕ → ℝ
  | 0 => r0
  | i + 1 => invS C1 n κ α (radius C1 n κ α q r0 i / q)

lemma invS_div (C1 n κ α q r : ℝ) (hq : q ≠ 0) :
    invS C1 n κ α (r / q) = contr C1 n κ α q * r := by
  unfold invS contr; field_simp

lemma radius_succ (C1 n κ α q r0 : ℝ) (i : ℕ) (hq : q ≠ 0) :
    radius C1 n κ α q r0 (i + 1) = contr C1 n κ α q * radius C1 n κ α q r0 i := by
  simp only [radius]; exact invS_div _ _ _ _ _ _ hq

lemma radius_eq (C1 n κ α q r0 : ℝ) (hq : q ≠ 0) (i : ℕ) :
    radius C1 n κ α q r0 i = contr C1 n κ α q ^ i * r0 := by
  induction i with
  | zero => simp [radius]
  | succ i ih => rw [radius_succ _ _ _ _ _ _ _ hq, ih]; ring

/-- Step 8: `1/s(ρ_i) ≤ r_i/√2` under `α q ≥ C n^{1/2} κ` and `C ≥ 2 C₁`. -/
lemma contr_le {C1 C n κ α q : ℝ} (hC1 : 0 < C1) (hC : 2 * C1 ≤ C) (hn : 0 ≤ n) (hκ : 0 ≤ κ)
    (hα : 0 < α) (hq : 0 < q) (h : C * √n * κ ≤ α * q) :
    contr C1 n κ α q ≤ 1 / √2 := by
  have h2 : (0:ℝ) < √2 := by positivity
  have hs : √2 * √2 = 2 := Real.mul_self_sqrt (by norm_num)
  unfold contr
  rw [div_le_div_iff₀ (by positivity) h2]
  have h3 : 2 * C1 * √n * κ ≤ α * q := by
    have : 2 * C1 * √n * κ ≤ C * √n * κ := by
      have := Real.sqrt_nonneg n
      have : 0 ≤ √n * κ := by positivity
      nlinarith
    linarith
  have e : √2 * C1 * √n * κ * √2 = 2 * C1 * √n * κ := by
    calc √2 * C1 * √n * κ * √2 = (√2 * √2) * C1 * √n * κ := by ring
      _ = _ := by rw [hs]
  rw [e]; linarith

lemma step8_radius {C1 C n κ α q r : ℝ} (hC1 : 0 < C1) (hC : 2 * C1 ≤ C) (hn : 0 ≤ n)
    (hκ : 0 ≤ κ) (hα : 0 < α) (hq : 0 < q) (hr : 0 ≤ r) (h : C * √n * κ ≤ α * q) :
    invS C1 n κ α (r / q) ≤ r / √2 := by
  rw [invS_div _ _ _ _ _ _ hq.ne']
  have := contr_le hC1 hC hn hκ hα hq h
  calc contr C1 n κ α q * r ≤ 1 / √2 * r := by gcongr
    _ = r / √2 := by ring

lemma contr_nonneg {C1 n κ α q : ℝ} (hC1 : 0 ≤ C1) (hκ : 0 ≤ κ) (hα : 0 < α) (hq : 0 < q) :
    0 ≤ contr C1 n κ α q := by unfold contr; positivity

/-- The radii decay by `√2` per round. -/
lemma radii_decay {C1 C n κ α q r0 : ℝ} (hC1 : 0 < C1) (hC : 2 * C1 ≤ C) (hn : 0 ≤ n)
    (hκ : 0 ≤ κ) (hα : 0 < α) (hq : 0 < q) (hr0 : 0 ≤ r0) (h : C * √n * κ ≤ α * q) (i : ℕ) :
    radius C1 n κ α q r0 i ≤ r0 / √2 ^ i := by
  rw [radius_eq _ _ _ _ _ _ hq.ne']
  have hc := contr_le hC1 hC hn hκ hα hq h
  have h0 := contr_nonneg (n := n) hC1.le hκ hα hq
  calc contr C1 n κ α q ^ i * r0 ≤ (1 / √2) ^ i * r0 := by gcongr
    _ = r0 / √2 ^ i := by rw [one_div, inv_pow]; ring

lemma radii_pos {C1 n κ α q r0 : ℝ} (hC1 : 0 < C1) (hn : 0 < n) (hκ : 0 < κ) (hα : 0 < α)
    (hq : 0 < q) (hr0 : 0 < r0) (i : ℕ) : 0 < radius C1 n κ α q r0 i := by
  rw [radius_eq _ _ _ _ _ _ hq.ne']
  have : 0 < contr C1 n κ α q := by unfold contr; positivity
  positivity

/-- Number of rounds: if `2^I ≥ (r₀/t)²` then `r_I ≤ t`. -/
lemma rounds_bound {C1 C n κ α q r0 t : ℝ} (hC1 : 0 < C1) (hC : 2 * C1 ≤ C) (hn : 0 ≤ n)
    (hκ : 0 ≤ κ) (hα : 0 < α) (hq : 0 < q) (hr0 : 0 ≤ r0) (ht : 0 < t)
    (h : C * √n * κ ≤ α * q) (I : ℕ) (hI : (r0 / t) ^ 2 ≤ 2 ^ I) :
    radius C1 n κ α q r0 I ≤ t := by
  refine (radii_decay hC1 hC hn hκ hα hq hr0 h I).trans ?_
  have hp : (0:ℝ) < √2 ^ I := by positivity
  rw [div_le_iff₀ hp]
  have hsq : (√2 ^ I) ^ 2 = 2 ^ I := by
    rw [← pow_mul, mul_comm, pow_mul, Real.sq_sqrt (by norm_num)]
  have : (r0 / t) ^ 2 ≤ (√2 ^ I) ^ 2 := by rw [hsq]; exact hI
  have h2 : r0 / t ≤ √2 ^ I := (sq_le_sq₀ (div_nonneg hr0 ht.le) hp.le).1 this
  rw [div_le_iff₀ ht] at h2
  linarith

/-- Such a number of rounds exists. -/
lemma rounds_exists (r0 t : ℝ) : ∃ I : ℕ, (r0 / t) ^ 2 ≤ 2 ^ I := by
  obtain ⟨I, hI⟩ := pow_unbounded_of_one_lt ((r0 / t) ^ 2) (by norm_num : (1:ℝ) < 2)
  exact ⟨I, hI.le⟩

/-- Final norm bound: `√(2n) / s(ϱ) = 2 C₁ n κ ϱ / α`. -/
lemma final_norm {C1 n κ α ρ : ℝ} (hn : 0 ≤ n) (hα : 0 < α) :
    √(2 * n) * invS C1 n κ α ρ = 2 * C1 * n * κ * ρ / α := by
  unfold invS
  have h2 : √(2 * n) = √2 * √n := Real.sqrt_mul (by norm_num) n
  have hs : √2 * √2 = 2 := Real.mul_self_sqrt (by norm_num)
  have hn' : √n * √n = n := Real.mul_self_sqrt hn
  rw [h2]
  calc √2 * √n * (√2 * C1 * √n * κ * ρ / α)
      = (√2 * √2) * (√n * √n) * C1 * κ * ρ / α := by ring
    _ = _ := by rw [hs, hn']; ring

/-- The constant of Theorem 1 is at least `4 C₁`, in particular at least `2 C₁`. -/
lemma C_ge {C1 C : ℝ} (hC1 : 0 < C1) (hC : 4 * C1 ≤ C) : 2 * C1 ≤ C := by linarith

/-- Theorem 1, iteration (steps 6 to 8). Under `α q ≥ C n^{1/2} κ`, `C ≥ 4 C₁`, and the round hypothesis
`LWEToGaussian`, starting from vectors of norm at most `r₀` the iteration reaches any target radius `t`
after `I` rounds whenever `2^I ≥ (r₀/t)²`; in each round the width is admissible, and the vectors of the
last round have norm at most `√(2n)/s(ϱ) = 2 C₁ n κ ϱ / α`. -/
theorem theorem1_iteration {Good : ℝ → Prop} (hG : LWEToGaussian Good)
    {C1 C n κ α q r0 t : ℝ} (hC1 : 0 < C1) (hC : 4 * C1 ≤ C) (hn : 0 < n) (hκ : 0 < κ)
    (hα : 0 < α) (hq : 0 < q) (hr0 : 0 < r0) (ht : 0 < t)
    (h : C * √n * κ ≤ α * q) (h0 : Good r0) :
    ∃ I : ℕ, Good (radius C1 n κ α q r0 I) ∧ radius C1 n κ α q r0 I ≤ t ∧
      ∀ ρ, ρ = radius C1 n κ α q r0 (I - 1) / q →
        √(2 * n) * invS C1 n κ α ρ = 2 * C1 * n * κ * ρ / α := by
  have hC' := C_ge hC1 hC
  obtain ⟨I, hI⟩ := rounds_exists r0 t
  have key : ∀ i, Good (radius C1 n κ α q r0 i) := by
    intro i
    induction i with
    | zero => exact h0
    | succ i ih =>
      have hrp := radii_pos hC1 hn hκ hα hq hr0 i
      have hs : 0 < contr C1 n κ α q := by unfold contr; positivity
      have hc := contr_le hC1 hC' hn.le hκ.le hα hq h
      have hinv : 1 / (1 / (contr C1 n κ α q * radius C1 n κ α q r0 i)) =
          contr C1 n κ α q * radius C1 n κ α q r0 i := by
        rw [one_div_one_div]
      have := hG (radius C1 n κ α q r0 i) (1 / (contr C1 n κ α q * radius C1 n κ α q r0 i)) hrp
        (by positivity) (by
          rw [hinv]
          calc contr C1 n κ α q * radius C1 n κ α q r0 i
              ≤ 1 / √2 * radius C1 n κ α q r0 i := by gcongr
            _ = _ := by ring) ih
      rw [hinv] at this
      rw [radius_succ _ _ _ _ _ _ _ hq.ne']
      exact this
  exact ⟨I, key I, rounds_bound hC1 hC' hn.le hκ.le hα hq hr0.le ht h I hI,
    fun ρ _ => final_norm hn.le hα⟩

/-- Non-vacuity (instance): `C₁ = 1`, `C = 4`, `n = 2`, `κ = 1`, `α = 1/2`, `q = 12`:
the hypothesis `α q ≥ C n^{1/2} κ` holds and the contraction factor is at most `1/√2`. -/
lemma iteration_nonvacuous :
    (4 : ℝ) * √2 * 1 ≤ 1 / 2 * 12 ∧ contr 1 2 1 (1 / 2) 12 ≤ 1 / √2 := by
  have h2 : √2 < 3/2 := by
    rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have hC : (2:ℝ) * 1 ≤ 4 := by norm_num
  have hh : (4:ℝ) * √2 * 1 ≤ 1 / 2 * 12 := by nlinarith
  exact ⟨hh, contr_le one_pos hC (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by simpa using hh)⟩

/-- Without the hypothesis `α q ≥ C n^{1/2} κ` the radii need not decay: with `α q = 1/2`
(`C₁ = n = κ = 1`) the contraction factor exceeds `1/√2`. -/
lemma iteration_needs_hyp : ¬ contr 1 1 1 (1 / 2) 1 ≤ 1 / √2 := by
  unfold contr
  simp only [Real.sqrt_one, mul_one]
  have h2 : (1:ℝ) < √2 := by
    rw [Real.lt_sqrt (by norm_num)]; norm_num
  intro h
  have hp : 0 < √2 := by positivity
  rw [show √2 / (1 / 2) = 2 * √2 by ring, le_div_iff₀ hp] at h
  nlinarith [Real.mul_self_sqrt (show (0:ℝ) ≤ 2 by norm_num)]

end MlweB

#print axioms MlweB.theorem1_iteration
#print axioms MlweB.step8_radius
#print axioms MlweB.final_norm
#print axioms MlweB.iteration_nonvacuous
#print axioms MlweB.iteration_needs_hyp
