import TTNSTest.Shuffle

/-!
# Acceptance of the joint cut test on classical letter configurations

Edges `K`, alphabet `A` (linearly ordered), configurations `K → A` drawn from a law `p`.
`N` independent copies `x : Fin N → K → A` have weight `wtN p x = ∏ c, p (x c)`, and the word at
edge `k` is `fun c => x c k`. For a set `S` of edges,

`AccS p r N S = ∑ x, wtN p x * ∏ k ∈ S, shuf r (fun c => x c k)`.

`S = univ` is the acceptance of the test, `S = {k}` the acceptance of the test at edge `k` alone.

* `sum_wtN`: the weights of `N` copies sum to `1`.
* `AccS_nonneg`, `AccS_le_one`.
* `AccS_mono_set`: removing edges does not decrease `AccS`.
* `AccS_succ_le` and `AccS_antitone`: more copies do not increase `AccS`.
* `AccS_zero`: with no copies the acceptance is `1` (content: the quantity is not identically small).
-/

namespace TTNSTest

open Finset

variable {K A : Type*} [Fintype K] [DecidableEq K] [Fintype A] [LinearOrder A]

/-- Weight of `N` independent copies. -/
def wtN (p : (K → A) → ℝ) {N : ℕ} (x : Fin N → K → A) : ℝ := ∏ c, p (x c)

/-- Acceptance at the edges in `S` with `N` copies. -/
noncomputable def AccS (p : (K → A) → ℝ) (r N : ℕ) (S : Finset K) : ℝ :=
  ∑ x : Fin N → K → A, wtN p x * ∏ k ∈ S, shuf r (fun c => x c k)

variable {p : (K → A) → ℝ}

theorem wtN_nonneg (hp : ∀ y, 0 ≤ p y) {N : ℕ} (x : Fin N → K → A) : 0 ≤ wtN p x :=
  prod_nonneg fun c _ => hp _

theorem sum_wtN (hsum : ∑ y, p y = 1) (N : ℕ) : ∑ x : Fin N → K → A, wtN p x = 1 := by
  unfold wtN
  have := Fintype.prod_sum (fun (_ : Fin N) (y : K → A) => p y)
  rw [← this]
  simp [hsum]

theorem prod_shuf_nonneg (r : ℕ) {N : ℕ} (S : Finset K) (x : Fin N → K → A) :
    0 ≤ ∏ k ∈ S, shuf r (fun c => x c k) :=
  prod_nonneg fun k _ => shuf_nonneg r _

theorem prod_shuf_le_one (r : ℕ) {N : ℕ} (S : Finset K) (x : Fin N → K → A) :
    ∏ k ∈ S, shuf r (fun c => x c k) ≤ 1 :=
  prod_le_one₀ (fun k _ => shuf_nonneg r _) fun k _ => shuf_le_one r _

theorem AccS_nonneg (hp : ∀ y, 0 ≤ p y) (r N : ℕ) (S : Finset K) : 0 ≤ AccS p r N S :=
  sum_nonneg fun x _ => mul_nonneg (wtN_nonneg hp x) (prod_shuf_nonneg r S x)

theorem AccS_le_one (hp : ∀ y, 0 ≤ p y) (hsum : ∑ y, p y = 1) (r N : ℕ) (S : Finset K) :
    AccS p r N S ≤ 1 := by
  calc AccS p r N S ≤ ∑ x : Fin N → K → A, wtN p x * 1 :=
        sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (prod_shuf_le_one r S x) (wtN_nonneg hp x)
    _ = 1 := by simp [sum_wtN hsum]

/-- Removing edges does not decrease the acceptance. -/
theorem AccS_mono_set (hp : ∀ y, 0 ≤ p y) (r N : ℕ) {S T : Finset K} (hST : S ⊆ T) :
    AccS p r N T ≤ AccS p r N S := by
  refine sum_le_sum fun x _ => mul_le_mul_of_nonneg_left ?_ (wtN_nonneg hp x)
  rw [← prod_sdiff hST]
  calc (∏ k ∈ T \ S, shuf r (fun c => x c k)) * ∏ k ∈ S, shuf r (fun c => x c k)
      ≤ 1 * ∏ k ∈ S, shuf r (fun c => x c k) :=
        mul_le_mul_of_nonneg_right (prod_shuf_le_one r _ x) (prod_shuf_nonneg r S x)
    _ = ∏ k ∈ S, shuf r (fun c => x c k) := one_mul _

/-- One more copy does not increase the acceptance. -/
theorem AccS_succ_le (hp : ∀ y, 0 ≤ p y) (hsum : ∑ y, p y = 1) (r N : ℕ) (S : Finset K) :
    AccS p r (N + 1) S ≤ AccS p r N S := by
  unfold AccS
  rw [← (Fin.consEquiv fun _ : Fin (N + 1) => K → A).sum_comp, Fintype.sum_prod_type]
  have hstep : ∀ (a : K → A) (t : Fin N → K → A),
      wtN p ((Fin.consEquiv fun _ : Fin (N + 1) => K → A) (a, t)) *
          ∏ k ∈ S, shuf r (fun c => (Fin.consEquiv fun _ : Fin (N + 1) => K → A) (a, t) c k)
        ≤ p a * (wtN p t * ∏ k ∈ S, shuf r (fun c => t c k)) := by
    intro a t
    have hw : wtN p ((Fin.consEquiv fun _ : Fin (N + 1) => K → A) (a, t)) = p a * wtN p t := by
      simp [wtN, Fin.consEquiv, Fin.prod_univ_succ]
    rw [hw, mul_assoc]
    refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ (wtN_nonneg hp t)) (hp a)
    refine prod_le_prod₀ (fun k _ => shuf_nonneg r _) fun k _ => ?_
    have := shuf_le_restrict r (fun c => (Fin.consEquiv fun _ : Fin (N + 1) => K → A) (a, t) c k)
      Fin.succ (Fin.succ_injective N)
    simpa [Fin.consEquiv, Function.comp_def] using this
  calc ∑ a : K → A, ∑ t : Fin N → K → A,
        wtN p ((Fin.consEquiv fun _ : Fin (N + 1) => K → A) (a, t)) *
          ∏ k ∈ S, shuf r (fun c => (Fin.consEquiv fun _ : Fin (N + 1) => K → A) (a, t) c k)
      ≤ ∑ a : K → A, ∑ t : Fin N → K → A,
          p a * (wtN p t * ∏ k ∈ S, shuf r (fun c => t c k)) :=
        sum_le_sum fun a _ => sum_le_sum fun t _ => hstep a t
    _ = (∑ a : K → A, p a) * ∑ t : Fin N → K → A, wtN p t * ∏ k ∈ S, shuf r (fun c => t c k) := by
        rw [sum_mul]; refine sum_congr rfl fun a _ => ?_; rw [mul_sum]
    _ = ∑ t : Fin N → K → A, wtN p t * ∏ k ∈ S, shuf r (fun c => t c k) := by rw [hsum, one_mul]

/-- The acceptance is antitone in the number of copies. -/
theorem AccS_antitone (hp : ∀ y, 0 ≤ p y) (hsum : ∑ y, p y = 1) (r : ℕ) (S : Finset K) :
    Antitone fun N => AccS p r N S :=
  antitone_nat_of_succ_le fun N => AccS_succ_le hp hsum r N S

/-- Content: with no copies the acceptance is `1`. -/
theorem AccS_zero (hsum : ∑ y, p y = 1) {r : ℕ} (hr : 0 < r) [Nonempty A] (S : Finset K) :
    AccS p r 0 S = 1 := by
  have hs : ∀ (w : Fin 0 → A), shuf r w = 1 := fun w => by
    obtain ⟨a⟩ := ‹Nonempty A›
    have : w = fun _ => a := funext fun c => c.elim0
    rw [this]; exact shuf_const hr a
  unfold AccS
  simp only [hs, prod_const_one, mul_one]
  exact sum_wtN hsum 0

end TTNSTest
