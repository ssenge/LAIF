import U05M2_Generic
import U05CM_Cost

/-!
# Cost bounds with free constants `c0` and `p0`

The order-finding success probability is at least `c0 ∈ (0, 1)` and the
small-degree extraction succeeds with probability at least `p0 ∈ (0, 1]`.
-/

namespace U05CM
open PolyFactor U05C2

/-- Small-degree interface with success probability at least `p0`. -/
def SmallDegreeBoundC (p0 γ : ℝ) (A : Small) : Prop :=
  p0 ≤ A.p ∧ A.p ≤ 1 ∧ ∃ U : ℕ → ℝ → ℝ, Bnd 0 U ∧
    ∀ n m t : ℕ, ∀ L : ℝ, 1 ≤ t → t ≤ m → m ≤ n → 2 ≤ L →
      (0 ≤ A.attempt m t L ∧ A.attempt m t L ≤ m * (t : ℝ) ^ γ * U n L) ∧
      (0 ≤ A.check m t L ∧ A.check m t L ≤ m * (t : ℝ) ^ γ * U n L)

/-- Reduction costs with order-finding success probability at least `c0`. -/
def ReductionCostsC (c0 : ℝ) (P : Prims) : Prop :=
  OrderBound P ∧ c0 ≤ P.pc1 ∧ StepBound P ∧ SqEdfBound P ∧ ArithBound P

theorem checked_leC {p0 : ℝ} (hp0 : 0 < p0) {A : Small} {m t : ℕ} {L T : ℝ}
    (hp : p0 ≤ A.p) (hp1 : A.p ≤ 1)
    (ha : 0 ≤ A.attempt m t L ∧ A.attempt m t L ≤ T)
    (hv : 0 ≤ A.check m t L ∧ A.check m t L ≤ T) :
    checked A m t L ≤ (1 / p0) * (A.attempt m t L + A.check m t L) ∧
    checked A m t L ≤ (2 / p0) * T := by
  unfold checked
  rw [repeatCost_eq (by linarith : 0 < A.p) hp1]
  have h := repeatCost_le hp0 hp (add_nonneg ha.1 hv.1)
  constructor
  · exact h.trans (le_of_eq (by ring))
  · have e : (2 / p0) * T = (2 * T) / p0 := by ring
    refine h.trans ?_
    rw [e]
    gcongr
    linarith [ha.2, hv.2]

/-- With success probability zero the checked cost evaluates to `0`, although every
attempt costs `1`: the hypothesis `0 < p0` cannot be dropped. -/
theorem checked_zero_p (m t : ℕ) (L : ℝ) :
    checked ⟨0, fun _ _ _ => 1, fun _ _ _ => 1⟩ m t L = 0 := by
  unfold checked repeatCost
  simp

/-- With positive success probability every attempt is paid for. -/
theorem checked_ge {A : Small} {m t : ℕ} {L : ℝ} (hp : 0 < A.p) (hp1 : A.p ≤ 1)
    (ha : 0 ≤ A.attempt m t L) (hv : 0 ≤ A.check m t L) :
    A.attempt m t L + A.check m t L ≤ checked A m t L := by
  unfold checked
  rw [repeatCost_eq hp hp1]
  have h : (A.attempt m t L + A.check m t L) / 1 ≤ (A.attempt m t L + A.check m t L) / A.p :=
    div_le_div_of_nonneg_left (add_nonneg ha hv) hp hp1
  simpa using h

noncomputable def fastCostC (c0 : ℝ) (P : Prims) {n t M : ℕ} (R : Trace n t M) (L : ℝ) :=
  P.Csq n L + charge R.fast (node P n (bits n) (trialsC c0 n) L)

noncomputable def weightC (c0 : ℝ) (P : Prims) {n t M : ℕ} (R : Trace n t M) :=
  if M < 2 ^ bits n then miss P.pc1 (trialsC c0 n) (nodes R.fast) else 1

noncomputable def expectedC (c0 : ℝ) (P : Prims) (A : Small) {n t M : ℕ} (R : Trace n t M)
    (L : ℝ) :=
  fastCostC c0 P R L + weightC c0 P R * slowCost P A R L

theorem piece_boundC {P : Prims} (har : ArithBound P) {γ p0 : ℝ} (hγ : 0 ≤ γ) (hp0 : 0 < p0)
    {A : Small} (ha : SmallDegreeBoundC p0 γ A) :
    ∃ V, Bnd (1 + γ / (1 + γ)) V ∧ ∀ (n : ℕ) (L : ℝ), 1 ≤ n → 2 ≤ L →
      ∀ M (R : Trace n (tpar γ n) M), (R.pieces.map (piece A P (tpar γ n) L)).sum ≤ V n L := by
  obtain ⟨hp, hp1, X, hx, hX⟩ := ha
  obtain ⟨Y, hy, hY⟩ := har
  have hc2 : (0 : ℝ) ≤ 2 / p0 := by positivity
  let U := fun (n : ℕ) (L : ℝ) => (2 / p0) * ((tpar γ n : ℝ) ^ γ * X n L) + 2 * Y n L
  have ht : Bnd (γ / (1 + γ)) (fun n _ => (tpar γ n : ℝ) ^ γ) := by
    refine (Bnd.const_mul ((2 : ℝ) ^ γ) (by positivity) (bnd_rpow (γ / (1 + γ)))).of_le
      (fun n L => by positivity) (fun n L hn _ => tpar_rpow_le hγ hn hγ)
  have hu : Bnd (γ / (1 + γ)) U :=
    Bnd.add (Bnd.const_mul (2 / p0) hc2 (Bnd.mulE ht hx (by simp)))
      ((Bnd.const_mul 2 (by norm_num) hy).mono_exp (by positivity))
  refine ⟨_, Bnd.mul Bnd.nat hu, ?_⟩
  intro n L hn hL M R
  refine (sum_le_mul_of_le R.pieces (piece A P (tpar γ n) L) (U n L) ?_).trans
    (mul_le_mul_of_nonneg_right (by exact_mod_cast R.sum_le) (hu.nonneg hn hL))
  intro m hm
  have hm1 := R.positive m hm
  have hmn := (List.le_sum_of_mem hm).trans R.sum_le
  obtain ⟨h1, h2⟩ := hX n m (min (tpar γ n) m) L
    (le_min (one_le_tpar hγ hn) hm1) (min_le_right _ _) hmn hL
  have h3 := (checked_leC hp0 hp hp1 h1 h2).2
  have h4 := (hY n m L hm1 hmn hL).2.2
  have h6 : ((min (tpar γ n) m : ℕ) : ℝ) ^ γ ≤ (tpar γ n : ℝ) ^ γ :=
    Real.rpow_le_rpow (by positivity) (by exact_mod_cast min_le_left (tpar γ n) m) hγ
  have h7 := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left h6 (Nat.cast_nonneg m : (0 : ℝ) ≤ m)) (hx.nonneg hn hL)
  unfold piece U
  calc
    _ ≤ (2 / p0) * (m * (tpar γ n : ℝ) ^ γ * X n L) + 2 * (m * Y n L) :=
      add_le_add (h3.trans (mul_le_mul_of_nonneg_left h7 hc2))
        (mul_le_mul_of_nonneg_left h4 (by norm_num))
    _ = _ := by ring

theorem slow_boundC {c0 p0 : ℝ} (hp0 : 0 < p0) {P : Prims} (hc : ReductionCostsC c0 P)
    {γ : ℝ} (hγ : 0 ≤ γ) {A : Small} (ha : SmallDegreeBoundC p0 γ A) :
    ∃ V, Bnd (1 + γ / (1 + γ)) V ∧ ∀ (n : ℕ) (L : ℝ), 1 ≤ n → 2 ≤ L →
      ∀ M (R : Trace n (tpar γ n) M), slowCost P A R L ≤ V n L := by
  obtain ⟨ho, _, hs, hq, har⟩ := hc
  have hg : 0 ≤ γ / (1 + γ) := by positivity
  have hr : Bnd 0 (fun _ _ => repeatCost P.pc1 1) := by
    rw [repeatCost_eq ho.2.1 ho.2.2]
    exact bnd_const _ (by have := ho.2.1; positivity)
  obtain ⟨V, hv, hV⟩ := recursion_bound ho hs hg (b := fun n => ell n (tpar γ n))
    (sb_ell γ hγ).toBnd (fun n => one_le_ell _ _) (r := fun _ => repeatCost P.pc1 1) hr
  obtain ⟨W, hw, hW⟩ := piece_boundC har hγ hp0 ha
  obtain ⟨Q, hq', hQ⟩ := outer_bound hq
  refine ⟨_, Bnd.add (Bnd.add (hq'.mono_exp (by linarith)) hw) hv, ?_⟩
  intro n L hn hL M R
  exact add_le_add (add_le_add (hQ n L hn hL) (hW n L hn hL M R)) (hV n L hn hL _ R.slow)

theorem fast_boundC {c0 : ℝ} (h0 : 0 < c0) (h1 : c0 < 1) {P : Prims}
    (hc : ReductionCostsC c0 P) :
    ∃ V, Bnd 1 V ∧ ∀ (n : ℕ) (L : ℝ), 1 ≤ n → 2 ≤ L →
      ∀ t M (R : Trace n t M), fastCostC c0 P R L ≤ V n L := by
  obtain ⟨ho, _, hs, hq, _⟩ := hc
  obtain ⟨V, hv, hV⟩ := recursion_bound ho hs (le_refl (0 : ℝ)) (b := bits) bits_bnd
    (fun n => one_le_pow₀ (by omega : 1 ≤ Nat.log 2 n + 2)) (r := fun n => (trialsC c0 n : ℝ))
    (trialsC_bnd h0 h1)
  obtain ⟨Q, hq', hQ⟩ := outer_bound hq
  rw [add_zero] at hv
  refine ⟨_, Bnd.add hq' hv, ?_⟩
  intro n L hn hL t M R
  exact add_le_add (hQ n L hn hL) (hV n L hn hL _ R.fast)

end U05CM
