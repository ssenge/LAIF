import Mathlib
import MlweE
/-! Finite product laws (helper for `MlweH`): pushforward of a product law, and the tensorization
`|E_{p^m}[G] - E_{q^m}[G]| <= m tv(p,q)` for `G` with values in `[0,1]`. -/
open Finset MlweE

namespace MlweH

section Push
variable {Qs X : Type} [Fintype Qs] [Fintype X] [DecidableEq X]

/-- Pushforward of a product weight along a coordinatewise map. -/
theorem mean_pi_map (ws : Qs → ℝ) (g : Qs → X) (m : ℕ) (G : (Fin m → X) → ℝ) :
    ∑ qs : Fin m → Qs, (∏ i, ws (qs i)) * G (fun i => g (qs i)) =
      ∑ x : Fin m → X, (∏ i, ∑ q with g q = x i, ws q) * G x := by
  classical
  have h1 : ∀ x : Fin m → X, (∏ i, ∑ q with g q = x i, ws q) =
      ∑ qs ∈ Fintype.piFinset (fun i => Finset.univ.filter (fun q => g q = x i)),
        ∏ i, ws (qs i) := fun x => Finset.prod_univ_sum _ _
  simp_rw [h1, Finset.sum_mul]
  rw [Finset.sum_comm' (t' := Finset.univ) (s' := fun qs => Finset.univ.filter
    (fun x : Fin m → X => x = fun i => g (qs i)))]
  · refine Finset.sum_congr rfl fun qs _ => ?_
    rw [Finset.filter_eq' ]
    simp
  · intro x qs
    simp [Fintype.mem_piFinset, funext_iff, eq_comm]

end Push

section Tensor
variable {X : Type} [Fintype X]

/-- Expectation of `G` under the product of `m` copies of `p`. -/
def Epow (p : X → ℝ) (m : ℕ) (G : (Fin m → X) → ℝ) : ℝ := ∑ x : Fin m → X, (∏ i, p (x i)) * G x

lemma Epow_succ (p : X → ℝ) (m : ℕ) (G : (Fin (m + 1) → X) → ℝ) :
    Epow p (m + 1) G = ∑ x₀ : X, p x₀ * Epow p m (fun y => G (Fin.cons x₀ y)) := by
  unfold Epow
  rw [← (Fin.consEquiv (fun _ : Fin (m + 1) => X)).sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun x₀ _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  simp [Fin.consEquiv, Fin.prod_univ_succ, mul_assoc]

lemma Epow_mem {p : X → ℝ} (hp : IsLaw p) (m : ℕ) {G : (Fin m → X) → ℝ}
    (hG : ∀ x, 0 ≤ G x ∧ G x ≤ 1) : 0 ≤ Epow p m G ∧ Epow p m G ≤ 1 := by
  have hnn : ∀ x : Fin m → X, 0 ≤ ∏ i, p (x i) := fun x => Finset.prod_nonneg fun i _ => hp.1 _
  have hsum : ∑ x : Fin m → X, ∏ i, p (x i) = 1 := by
    have := (Finset.prod_univ_sum (fun _ : Fin m => (Finset.univ : Finset X)) (fun _ x => p x)).symm
    rw [Fintype.piFinset_univ] at this
    rw [this]; simp [hp.2]
  refine ⟨Finset.sum_nonneg fun x _ => mul_nonneg (hnn x) (hG x).1, ?_⟩
  calc Epow p m G ≤ ∑ x : Fin m → X, ∏ i, p (x i) :=
        Finset.sum_le_sum fun x _ => by
          have := mul_le_mul_of_nonneg_left (hG x).2 (hnn x); simpa using this
    _ = 1 := hsum

/-- **Tensorization of the statistical distance.** -/
theorem tv_pi_le {p q : X → ℝ} (hp : IsLaw p) (hq : IsLaw q) :
    ∀ (m : ℕ) (G : (Fin m → X) → ℝ), (∀ x, 0 ≤ G x ∧ G x ≤ 1) →
      |Epow p m G - Epow q m G| ≤ m * tv p q := by
  intro m
  induction m with
  | zero =>
    intro G hG
    simp [Epow]
  | succ m ih =>
    intro G hG
    rw [Epow_succ, Epow_succ]
    have hh : ∀ x₀, 0 ≤ Epow q m (fun y => G (Fin.cons x₀ y)) ∧
        Epow q m (fun y => G (Fin.cons x₀ y)) ≤ 1 := fun x₀ => Epow_mem hq m fun y => hG _
    have e : ∑ x₀, p x₀ * Epow p m (fun y => G (Fin.cons x₀ y)) -
        ∑ x₀, q x₀ * Epow q m (fun y => G (Fin.cons x₀ y)) =
        (mean p (fun x₀ => Epow q m (fun y => G (Fin.cons x₀ y))) -
          mean q (fun x₀ => Epow q m (fun y => G (Fin.cons x₀ y)))) +
        ∑ x₀, p x₀ * (Epow p m (fun y => G (Fin.cons x₀ y)) -
          Epow q m (fun y => G (Fin.cons x₀ y))) := by
      simp only [mean, mul_sub, Finset.sum_sub_distrib]
      ring
    rw [e]
    have h1 := transfer_le hp hq (s := fun x₀ => Epow q m (fun y => G (Fin.cons x₀ y)))
      (fun x₀ => hh x₀)
    have h2 : |∑ x₀, p x₀ * (Epow p m (fun y => G (Fin.cons x₀ y)) -
          Epow q m (fun y => G (Fin.cons x₀ y)))| ≤ m * tv p q := by
      calc _ ≤ ∑ x₀, |p x₀ * (Epow p m (fun y => G (Fin.cons x₀ y)) -
            Epow q m (fun y => G (Fin.cons x₀ y)))| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ x₀, p x₀ * (m * tv p q) := by
            refine Finset.sum_le_sum fun x₀ _ => ?_
            rw [abs_mul, abs_of_nonneg (hp.1 x₀)]
            exact mul_le_mul_of_nonneg_left (ih _ fun y => hG _) (hp.1 x₀)
        _ = m * tv p q := by rw [← Finset.sum_mul, hp.2, one_mul]
    calc _ ≤ |mean p (fun x₀ => Epow q m (fun y => G (Fin.cons x₀ y))) -
            mean q (fun x₀ => Epow q m (fun y => G (Fin.cons x₀ y)))| +
          |∑ x₀, p x₀ * (Epow p m (fun y => G (Fin.cons x₀ y)) -
            Epow q m (fun y => G (Fin.cons x₀ y)))| := abs_add_le _ _
      _ ≤ tv p q + m * tv p q := add_le_add h1 h2
      _ = ((m + 1 : ℕ) : ℝ) * tv p q := by push_cast; ring

end Tensor
end MlweH
