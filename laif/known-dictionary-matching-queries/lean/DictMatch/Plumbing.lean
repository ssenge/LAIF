import DictMatch.Spec

/-!
# Composition lemmas for programs of the query model

Sequential composition preserves the cost bound (`costLE_bind`) and the safety bound (`safe_bind`); a program over
the block queries is embedded into the programs over all queries by `lift`, with the same law and cost
(`eval_lift`, `costLE_lift`). `fail_query_bind` is the union bound for one query with its own error.
-/

namespace DictMatch

open QueryModel QueryModel.Prog
open scoped ENNReal

section
variable {Q : Type} {R : Q → Type} {α β : Type}

theorem safe_mono {good : (q : Q) → R q → Prop} {P : α → Prop} {p : Prog Q R α} {m m' : ℕ}
    (h : SafeWithin good P p m) (hm : m ≤ m') : SafeWithin good P p m' := by
  induction h generalizing m' with
  | pure a ha m => exact SafeWithin.pure a ha m'
  | query q k m hk ih =>
    obtain ⟨m'', rfl⟩ : ∃ m'', m' = m'' + 1 := ⟨m' - 1, by omega⟩
    exact SafeWithin.query q k m'' fun r hr => ih r hr (by omega)

theorem safe_bind {good : (q : Q) → R q → Prop} {P : α → Prop} {P' : β → Prop} {p : Prog Q R α}
    {f : α → Prog Q R β} {m n : ℕ} (hp : SafeWithin good P p m)
    (hf : ∀ a, P a → SafeWithin good P' (f a) n) : SafeWithin good P' (p.bind f) (m + n) := by
  induction hp with
  | pure a ha m => exact safe_mono (hf a ha) (by omega)
  | query q k m hk ih =>
    have : m + 1 + n = (m + n) + 1 := by omega
    rw [this]
    exact SafeWithin.query q _ (m + n) fun r hr => ih r hr

theorem costLE_bind {cost : Q → ℕ} {p : Prog Q R α} {f : α → Prog Q R β} {m n : ℕ}
    (hp : CostLE cost p m) (hf : ∀ a, CostLE cost (f a) n) : CostLE cost (p.bind f) (m + n) := by
  induction hp with
  | pure a m => exact (hf a).mono _ (by omega)
  | query q k m hq hk ih =>
    refine CostLE.query q _ (m + n) (by omega) fun r => ?_
    exact (ih r).mono _ (by omega)

/-- The union bound for one query with its own error `a`, followed by a continuation with error `b` on good answers. -/
theorem fail_query_bind (ans : (q : Q) → PMF (R q)) (cost : Q → ℕ) (q : Q) (k : R q → Prog Q R α)
    (P : α → Prop) (good : R q → Prop) (a b : ℝ≥0∞)
    (h1 : (ans q).toOuterMeasure {r | ¬ good r} ≤ a)
    (h2 : ∀ r, good r → (eval ans cost (k r)).toOuterMeasure {x | ¬ P x.1} ≤ b) :
    (eval ans cost (Prog.query q k)).toOuterMeasure {x | ¬ P x.1} ≤ b + a := by
  classical
  rw [eval, PMF.toOuterMeasure_bind_apply]
  have hsplit : ∀ r, ((eval ans cost (k r)).map fun x => (x.1, x.2 + cost q)).toOuterMeasure
      {x | ¬ P x.1} ≤ (if good r then b else 1) := by
    intro r
    rw [PMF.toOuterMeasure_map_apply]
    split_ifs with hg
    · simpa [Set.preimage] using h2 r hg
    · calc _ ≤ (eval ans cost (k r)).toOuterMeasure Set.univ :=
            PMF.toOuterMeasure_mono _ (by simp)
        _ = 1 := (PMF.toOuterMeasure_apply_eq_one_iff _ _).2 (Set.subset_univ _)
  calc ∑' r, ans q r * ((eval ans cost (k r)).map fun x => (x.1, x.2 + cost q)).toOuterMeasure
        {x | ¬ P x.1}
      ≤ ∑' r, ans q r * (if good r then b else 1) :=
        ENNReal.tsum_le_tsum fun r => mul_le_mul' le_rfl (hsplit r)
    _ ≤ ∑' r, (ans q r * b + ans q r * Set.indicator {r | ¬ good r} 1 r) := by
        refine ENNReal.tsum_le_tsum fun r => ?_
        by_cases hg : good r <;> simp [hg]
    _ = b + (ans q).toOuterMeasure {r | ¬ good r} := by
        rw [ENNReal.tsum_add, ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul, PMF.toOuterMeasure_apply]
        congr 1
        refine tsum_congr fun r => ?_
        by_cases hg : good r <;> simp [hg, Set.indicator]
    _ ≤ b + a := by gcongr

end

variable {α : Type}

/-- Embed a program over the block queries into the programs over all queries. -/
def lift {β : Type} : Prog (Q0 α) (R0 α) β → Prog (Q1 α) (R1 α) β
  | .pure a => .pure a
  | .query q k => .query (Q1.base q) fun r => lift (k r)

theorem eval_lift {β : Type} (ans : (q : Q1 α) → PMF (R1 α q)) (cost : Q1 α → ℕ) (p : Prog (Q0 α) (R0 α) β) :
    eval ans cost (lift p) = eval (fun q => ans (Q1.base q)) (fun q => cost (Q1.base q)) p := by
  induction p with
  | pure a => rfl
  | query q k ih =>
    simp only [lift, eval]
    congr 1
    funext r
    rw [ih r]

theorem costLE_lift {β : Type} (cost : Q1 α → ℕ) {p : Prog (Q0 α) (R0 α) β} {n : ℕ}
    (h : CostLE (fun q => cost (Q1.base q)) p n) : CostLE cost (lift p) n := by
  induction h with
  | pure a n => exact CostLE.pure a n
  | query q k n hq hk ih => exact CostLE.query (Q1.base q) _ n hq fun r => ih r

end DictMatch
