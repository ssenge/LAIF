import Mathlib
import QueryModel

/-!
# Safe programs: correct output and bounded cost along every good path

`SafeCost good P cost p m B`: along every path of `p` all of whose answers satisfy `good`, the program makes at
most `m` queries, its output satisfies `P`, and the total cost is at most `B`. When each answer is bad with
probability at most `δ`, the program violates `P` or exceeds the cost `B` with probability at most `m δ`.
-/

namespace QueryModel
namespace Prog

open scoped ENNReal

variable {Q : Type} {R : Q → Type} {α β : Type}

/-- Output satisfies `P` and cost is at most `B` along every good path with at most `m` queries. -/
inductive SafeCost (good : (q : Q) → R q → Prop) (P : α → Prop) (cost : Q → ℕ) :
    Prog Q R α → ℕ → ℕ → Prop
  | pure (a : α) (ha : P a) (m B : ℕ) : SafeCost good P cost (pure a) m B
  | query (q : Q) (k : R q → Prog Q R α) (m B : ℕ) (hq : cost q ≤ B)
      (hk : ∀ r, good q r → SafeCost good P cost (k r) m (B - cost q)) :
      SafeCost good P cost (query q k) (m + 1) B

variable {good : (q : Q) → R q → Prop} {P : α → Prop} {cost : Q → ℕ}

theorem SafeCost.mono {p : Prog Q R α} {m B : ℕ} (h : SafeCost good P cost p m B) {m' B' : ℕ}
    (hm : m ≤ m') (hB : B ≤ B') : SafeCost good P cost p m' B' := by
  induction h generalizing m' B' with
  | pure a ha m B => exact SafeCost.pure a ha _ _
  | query q k m B hq hk ih =>
    obtain ⟨m'', rfl⟩ : ∃ m'', m' = m'' + 1 := ⟨m' - 1, by omega⟩
    exact SafeCost.query q k m'' B' (le_trans hq hB) fun r hr => ih r hr (by omega) (by omega)

theorem SafeCost.weaken {P' : α → Prop} (hP : ∀ a, P a → P' a) {p : Prog Q R α} {m B : ℕ}
    (h : SafeCost good P cost p m B) : SafeCost good P' cost p m B := by
  induction h with
  | pure a ha m B => exact SafeCost.pure a (hP a ha) _ _
  | query q k m B hq hk ih => exact SafeCost.query q k m B hq fun r hr => ih r hr

theorem SafeCost.bind {P' : β → Prop} {p : Prog Q R α} {f : α → Prog Q R β} {m B m' B' : ℕ}
    (hp : SafeCost good P cost p m B) (hf : ∀ a, P a → SafeCost good P' cost (f a) m' B') :
    SafeCost good P' cost (p.bind f) (m + m') (B + B') := by
  induction hp with
  | pure a ha m B =>
    exact (hf a ha).mono (by omega) (by omega)
  | query q k m B hq hk ih =>
    have e : m + 1 + m' = (m + m') + 1 := by omega
    rw [e, Prog.bind]
    refine SafeCost.query q _ _ _ (by omega) fun r hr => ?_
    have := ih r hr
    refine this.mono le_rfl (le_of_eq ?_)
    omega

variable (ans : (q : Q) → PMF (R q))

/-- Union bound: a program that is safe within `m` queries and cost `B` has an unsafe run with probability at
most `m δ`. -/
theorem SafeCost.fail_le {δ : ℝ≥0∞} (hans : GoodAnswers ans good δ) {p : Prog Q R α} {m B : ℕ}
    (h : SafeCost good P cost p m B) :
    (eval ans cost p).toOuterMeasure {x | ¬ P x.1 ∨ B < x.2} ≤ m * δ := by
  induction h with
  | pure a ha m B =>
    simp [eval, PMF.toOuterMeasure_pure_apply, ha]
  | query q k m B hq hk ih =>
    classical
    rw [eval, PMF.toOuterMeasure_bind_apply]
    have hsplit : ∀ r, ((eval ans cost (k r)).map fun x => (x.1, x.2 + cost q)).toOuterMeasure
        {x | ¬ P x.1 ∨ B < x.2} ≤ (if good q r then (m : ℝ≥0∞) * δ else 1) := by
      intro r
      rw [PMF.toOuterMeasure_map_apply]
      split_ifs with hg
      · refine le_trans (PMF.toOuterMeasure_mono _ ?_) (ih r hg)
        intro y hy
        simp only [Set.mem_preimage, Set.mem_setOf_eq] at hy ⊢
        rcases hy with hy | hy
        · exact Or.inl hy
        · have hy' : B < y.2 + cost q := hy
          exact Or.inr (by omega)
      · calc _ ≤ (eval ans cost (k r)).toOuterMeasure Set.univ :=
              PMF.toOuterMeasure_mono _ (by simp)
          _ = 1 := (PMF.toOuterMeasure_apply_eq_one_iff _ _).2 (Set.subset_univ _)
    calc ∑' r, ans q r * ((eval ans cost (k r)).map fun x => (x.1, x.2 + cost q)).toOuterMeasure
          {x | ¬ P x.1 ∨ B < x.2}
        ≤ ∑' r, ans q r * (if good q r then (m : ℝ≥0∞) * δ else 1) :=
          ENNReal.tsum_le_tsum fun r => mul_le_mul' le_rfl (hsplit r)
      _ ≤ ∑' r, (ans q r * ((m : ℝ≥0∞) * δ) + ans q r * Set.indicator {r | ¬ good q r} 1 r) := by
          refine ENNReal.tsum_le_tsum fun r => ?_
          by_cases hg : good q r <;> simp [hg]
      _ = (m : ℝ≥0∞) * δ + (ans q).toOuterMeasure {r | ¬ good q r} := by
          rw [ENNReal.tsum_add, ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul,
            PMF.toOuterMeasure_apply]
          congr 1
          refine tsum_congr fun r => ?_
          by_cases hg : good q r <;> simp [hg, Set.indicator]
      _ ≤ (m : ℝ≥0∞) * δ + δ := by gcongr; exact hans q
      _ = ((m + 1 : ℕ) : ℝ≥0∞) * δ := by push_cast; ring

end Prog
end QueryModel
