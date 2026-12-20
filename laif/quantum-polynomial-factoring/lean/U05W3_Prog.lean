import Mathlib

namespace U05W3
open scoped ENNReal
open Filter

/-- Priced probabilistic programs without state. `flip p a b` runs `a` with probability `p` and `b`
otherwise. `until p body` runs `body` and then stops with probability `p`, otherwise repeats. -/
inductive Prog : Type
  | skip : Prog
  | charge (c : ℝ≥0∞) : Prog
  | seq (a b : Prog) : Prog
  | flip (p : ℝ≥0∞) (hp : p ≤ 1) (a b : Prog) : Prog
  | until (p : ℝ≥0∞) (hp : p ≤ 1) (body : Prog) : Prog

/-- The monotone map `X ↦ c + q * X` on `ℝ≥0∞`. -/
noncomputable def stepMap (c q : ℝ≥0∞) : ℝ≥0∞ →o ℝ≥0∞ :=
  ⟨fun X => c + q * X, fun _ _ h => by dsimp only; gcongr⟩

/-- Expected total charge. A loop is the least fixed point of `X ↦ ert body + (1 - p) * X`. -/
noncomputable def ert : Prog → ℝ≥0∞
  | .skip => 0
  | .charge c => c
  | .seq a b => ert a + ert b
  | .flip p _ a b => p * ert a + (1 - p) * ert b
  | .until p _ body => OrderHom.lfp (stepMap (ert body) (1 - p))

/-- The `k`-fold unrolling of a loop: at most `k` runs of the body. -/
def unrollProg (p : ℝ≥0∞) (hp : p ≤ 1) (body : Prog) : ℕ → Prog
  | 0 => .skip
  | k + 1 => .seq body (.flip p hp .skip (unrollProg p hp body k))

/-- The least fixed point of `X ↦ c + q * X` is the geometric series `c * (1 - q)⁻¹`. -/
theorem lfp_stepMap (c q : ℝ≥0∞) :
    OrderHom.lfp (stepMap c q) = c * (1 - q)⁻¹ := by
  have hS : (∑' k : ℕ, q ^ k * c) = c * (1 - q)⁻¹ := by
    rw [← ENNReal.tsum_geometric, ← ENNReal.tsum_mul_left]
    exact tsum_congr fun k => mul_comm _ _
  rw [← hS]
  have hfix : stepMap c q (∑' k : ℕ, q ^ k * c) = ∑' k : ℕ, q ^ k * c := by
    have h1 : (∑' k : ℕ, q ^ k * c) = q ^ 0 * c + ∑' k : ℕ, q ^ (k + 1) * c :=
      tsum_eq_zero_add' (f := fun k : ℕ => q ^ k * c) ENNReal.summable
    have h2 : (∑' k : ℕ, q ^ (k + 1) * c) = q * ∑' k : ℕ, q ^ k * c := by
      rw [← ENNReal.tsum_mul_left]
      exact tsum_congr fun k => by rw [pow_succ]; ring
    have h3 : stepMap c q (∑' k : ℕ, q ^ k * c) = c + q * ∑' k : ℕ, q ^ k * c := rfl
    rw [h3]
    conv_rhs => rw [h1, h2]
    simp
  apply le_antisymm
  · exact OrderHom.lfp_le_fixed _ hfix
  · have hl : stepMap c q (OrderHom.lfp (stepMap c q)) = OrderHom.lfp (stepMap c q) :=
      OrderHom.map_lfp _
    set x := OrderHom.lfp (stepMap c q)
    have hpart : ∀ n : ℕ, (∑ k ∈ Finset.range n, q ^ k * c) ≤ x := by
      intro n
      induction n with
      | zero => simp
      | succ n ih =>
        rw [Finset.sum_range_succ']
        calc (∑ k ∈ Finset.range n, q ^ (k + 1) * c) + q ^ 0 * c
            = c + q * ∑ k ∈ Finset.range n, q ^ k * c := by
              rw [Finset.mul_sum, add_comm]
              congr 1
              · simp
              · exact Finset.sum_congr rfl fun k _ => by rw [pow_succ]; ring
          _ ≤ c + q * x := by gcongr
          _ = x := (hl : c + q * x = x)
    rw [ENNReal.tsum_eq_iSup_nat]
    exact iSup_le hpart

/-- Expected charge of a loop, for every continuation probability. -/
theorem ert_until_gen (p : ℝ≥0∞) (hp : p ≤ 1) (body : Prog) :
    ert (.until p hp body) = ert body * p⁻¹ := by
  show OrderHom.lfp (stepMap (ert body) (1 - p)) = _
  rw [lfp_stepMap _ _, ENNReal.sub_sub_cancel ENNReal.one_ne_top hp]

/-- Target (1): `ert (until p body) = ert body / p` for `p ≠ 0`. -/
theorem ert_until {p : ℝ≥0∞} (hp : p ≤ 1) (_h0 : p ≠ 0) (body : Prog) :
    ert (.until p hp body) = ert body / p := by
  rw [ert_until_gen, div_eq_mul_inv]

/-- A loop that never stops charges `⊤` unless its body charges nothing. -/
theorem ert_until_zero (body : Prog) :
    ert (.until 0 zero_le_one body) = if ert body = 0 then 0 else ⊤ := by
  rw [ert_until_gen]
  split_ifs with h
  · simp [h]
  · simp [h]

/-- Fixed point equation of the loop. -/
theorem ert_until_fix (p : ℝ≥0∞) (hp : p ≤ 1) (body : Prog) :
    ert (.until p hp body) = ert body + (1 - p) * ert (.until p hp body) := by
  have := OrderHom.map_lfp (stepMap (ert body) (1 - p))
  exact this.symm

/-- Expected charge of the `k`-fold unrolling. -/
theorem ert_unrollProg (p : ℝ≥0∞) (hp : p ≤ 1) (body : Prog) (k : ℕ) :
    ert (unrollProg p hp body k) = ert body * ∑ i ∈ Finset.range k, (1 - p) ^ i := by
  induction k with
  | zero => simp [unrollProg, ert]
  | succ k ih =>
    simp only [unrollProg, ert, ih, zero_add, mul_zero]
    rw [Finset.sum_range_succ', mul_add, pow_zero, mul_one, add_comm]
    congr 1
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring_nf

theorem ert_unrollProg_mono (p : ℝ≥0∞) (hp : p ≤ 1) (body : Prog) :
    Monotone fun k => ert (unrollProg p hp body k) := by
  intro a b hab
  show ert _ ≤ ert _
  rw [ert_unrollProg, ert_unrollProg]
  gcongr

/-- The expected charge of the `k`-fold unrolling increases to `ert`. -/
theorem ert_unroll_tendsto (p : ℝ≥0∞) (hp : p ≤ 1) (body : Prog) :
    Tendsto (fun k => ert (unrollProg p hp body k)) atTop (nhds (ert (.until p hp body))) := by
  have : ert (.until p hp body) = ⨆ k, ert (unrollProg p hp body k) := by
    rw [ert_until_gen]
    simp only [ert_unrollProg]
    rw [← ENNReal.mul_iSup]
    have h1 : 1 - (1 - p) = p := ENNReal.sub_sub_cancel ENNReal.one_ne_top hp
    have hg : p⁻¹ = ∑' i : ℕ, (1 - p) ^ i := by rw [ENNReal.tsum_geometric, h1]
    rw [hg, ENNReal.tsum_eq_iSup_nat]
  rw [this]
  exact tendsto_atTop_iSup (ert_unrollProg_mono p hp body)

end U05W3
