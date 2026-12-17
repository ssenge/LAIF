import U05CM_Levels

namespace U05CM
open PolyFactor U05C2

/-- The probability of a correct output per independent trial, the capped
small-degree cost, and the cost of checking the output. -/
structure Small where
  p : ℝ
  attempt : ℕ → ℕ → ℝ → ℝ
  check : ℕ → ℕ → ℝ → ℝ

/-- Theorem 1 small-degree interface, [3] at γ = 1/2 and the checked
variant of [2, Theorem 4.8]. A trial passes exactly on a correct output.
For deterministic extraction p = 1 and the check costs zero. -/
def SmallDegreeBound (γ : ℝ) (A : Small) : Prop :=
  1 / 2 ≤ A.p ∧ A.p ≤ 1 ∧ ∃ U : ℕ → ℝ → ℝ, Bnd 0 U ∧
    ∀ n m t : ℕ, ∀ L : ℝ, 1 ≤ t → t ≤ m → m ≤ n → 2 ≤ L →
      (0 ≤ A.attempt m t L ∧ A.attempt m t L ≤ m * (t : ℝ) ^ γ * U n L) ∧
      (0 ≤ A.check m t L ∧ A.check m t L ≤ m * (t : ℝ) ^ γ * U n L)

/-- [1, Algorithm 1, Proposition 2, Proposition 8, proofs of Theorems 1 and 10]
and [3] for polynomial arithmetic. Independent order trials succeed with
probability at least 1/2 at sufficient precision. -/
def ReductionCosts (P : Prims) : Prop :=
  OrderBound P ∧ 1 / 2 ≤ P.pc1 ∧ StepBound P ∧ SqEdfBound P ∧ ArithBound P

noncomputable def checked (A : Small) (m t : ℕ) (L : ℝ) :=
  repeatCost A.p (A.attempt m t L + A.check m t L)

theorem checked_le {A : Small} {m t : ℕ} {L T : ℝ} (hp : 1 / 2 ≤ A.p) (hp1 : A.p ≤ 1)
    (ha : 0 ≤ A.attempt m t L ∧ A.attempt m t L ≤ T)
    (hv : 0 ≤ A.check m t L ∧ A.check m t L ≤ T) :
    checked A m t L ≤ 2 * (A.attempt m t L + A.check m t L) ∧
    checked A m t L ≤ 4 * T := by
  unfold checked
  rw [repeatCost_eq (by linarith : 0 < A.p) hp1]
  have h := repeatCost_le (by norm_num : (0 : ℝ) < 1 / 2) hp (add_nonneg ha.1 hv.1)
  constructor <;> linarith [ha.2, hv.2]

/-- Extraction at the local cutoff, division and the total merge charge. -/
noncomputable def piece (A : Small) (P : Prims) (t : ℕ) (L : ℝ) (m : ℕ) :=
  checked A m (min t m) L + 2 * P.Cmul m L

/-- Per node, the order calls, the power sequences and gcds, and up to 2m
trial divisions of an (ℓ + 1)-bit dividend by a divisor of at most log₂ n + 1 bits. -/
noncomputable def node (P : Prims) (n ℓ : ℕ) (r L : ℝ) (m : ℕ) :=
  r * P.Cord m ℓ L + P.Cstep m ℓ L +
    2 * (m : ℝ) * ((ℓ : ℝ) + 1) * ((Nat.log 2 n : ℝ) + 1)

noncomputable def slowCost (P : Prims) (A : Small) {n t M : ℕ} (R : Trace n t M) (L : ℝ) :=
  P.Csq n L + (R.pieces.map (piece A P t L)).sum +
    charge R.slow (node P n (ell n t) (repeatCost P.pc1 1) L)

/-- The capped recursion includes the squarefree and equal-degree stages. -/
noncomputable def fastCost (P : Prims) {n t M : ℕ} (R : Trace n t M) (L : ℝ) :=
  P.Csq n L + charge R.fast (node P n (bits n) (trials n) L)

/-- On an exceptional input the entire fallback is charged. On other inputs
the independent blocks of trials give the probability of at least one abort. -/
noncomputable def weight (P : Prims) {n t M : ℕ} (R : Trace n t M) :=
  if M < 2 ^ bits n then miss P.pc1 (trials n) (nodes R.fast) else 1

/-- Expected bit budget with a fresh fallback on any abort. -/
noncomputable def expected (P : Prims) (A : Small) {n t M : ℕ} (R : Trace n t M) (L : ℝ) :=
  fastCost P R L + weight P R * slowCost P A R L

theorem depth_bnd : Bnd 0 (fun n _ => (depth n : ℝ)) := by
  refine (Bnd.const_mul 2 (by norm_num) Bnd.logn).of_le (fun n L => by positivity) ?_
  intro n L _ _
  unfold depth
  push_cast
  linarith

theorem bits_bnd : Bnd 0 (fun n _ => (bits n : ℝ)) := by
  simpa only [bits, Nat.cast_pow, Nat.cast_add, Nat.cast_ofNat] using bnd_polylog 2

theorem trials_bnd : Bnd 0 (fun n _ => (trials n : ℝ)) := by
  simpa only [trials, Nat.cast_mul, Nat.cast_add, Nat.cast_ofNat] using
    Bnd.const_mul 2 (by norm_num) Bnd.log2

theorem recursion_bound {P : Prims} (ho : OrderBound P) (hs : StepBound P)
    {g : ℝ} (hg : 0 ≤ g) {b : ℕ → ℕ} (hb : Bnd g (fun n _ => (b n : ℝ)))
    (hb1 : ∀ n, 1 ≤ b n) {r : ℕ → ℝ} (hr : Bnd 0 (fun n _ => r n)) :
    ∃ V, Bnd (1 + g) V ∧ ∀ (n : ℕ) (L : ℝ), 1 ≤ n → 2 ≤ L → ∀ t (F : Forest n t),
      charge F (node P n (b n) (r n) L) ≤ V n L := by
  obtain ⟨⟨O, hO, hOrd⟩, _⟩ := ho
  obtain ⟨S, hS, hStep⟩ := hs
  let U := fun (n : ℕ) (L : ℝ) =>
    (b n : ℝ) * (r n * O n L + S n L) +
      ((b n : ℝ) + 1) * (2 * ((Nat.log 2 n : ℝ) + 1))
  have hu : Bnd g U := by
    have hc : Bnd 0 (fun n L => r n * O n L + S n L) :=
      Bnd.add (Bnd.mulE hr hO (by norm_num)) hS
    have hd := Bnd.add hb (Bnd.constE 1 zero_le_one hg)
    exact Bnd.add (Bnd.mulE hb hc (by simp))
      (Bnd.mulE hd (Bnd.const_mul 2 (by norm_num) Bnd.logn) (by simp))
  refine ⟨fun n L => (depth n : ℝ) * (n * U n L),
    Bnd.mulE depth_bnd (Bnd.mul Bnd.nat hu) (by simp), ?_⟩
  intro n L hn hL t F
  apply charge_le F (hu.nonneg hn hL)
  intro m hm hmn
  have h1 := (hOrd n m (b n) L hm hmn (hb1 n) hL).2
  have h2 := (hStep n m (b n) L hm hmn (hb1 n) hL).2
  have h3 := mul_le_mul_of_nonneg_left h1 (hr.nonneg hn hL)
  unfold node U
  calc
    _ ≤ r n * (m * (b n : ℝ) * O n L) + m * (b n : ℝ) * S n L +
        2 * (m : ℝ) * ((b n : ℝ) + 1) * ((Nat.log 2 n : ℝ) + 1) :=
      add_le_add (add_le_add h3 h2) le_rfl
    _ = _ := by ring

theorem piece_bound {P : Prims} (har : ArithBound P) {γ : ℝ} (hγ : 0 ≤ γ)
    {A : Small} (ha : SmallDegreeBound γ A) :
    ∃ V, Bnd (1 + γ / (1 + γ)) V ∧ ∀ (n : ℕ) (L : ℝ), 1 ≤ n → 2 ≤ L →
      ∀ M (R : Trace n (tpar γ n) M), (R.pieces.map (piece A P (tpar γ n) L)).sum ≤ V n L := by
  obtain ⟨hp, hp1, X, hx, hX⟩ := ha
  obtain ⟨Y, hy, hY⟩ := har
  let U := fun (n : ℕ) (L : ℝ) => 4 * ((tpar γ n : ℝ) ^ γ * X n L) + 2 * Y n L
  have ht : Bnd (γ / (1 + γ)) (fun n _ => (tpar γ n : ℝ) ^ γ) := by
    refine (Bnd.const_mul ((2 : ℝ) ^ γ) (by positivity) (bnd_rpow (γ / (1 + γ)))).of_le
      (fun n L => by positivity) (fun n L hn _ => tpar_rpow_le hγ hn hγ)
  have hu : Bnd (γ / (1 + γ)) U :=
    Bnd.add (Bnd.const_mul 4 (by norm_num) (Bnd.mulE ht hx (by simp)))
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
  have h3 := (checked_le hp hp1 h1 h2).2
  have h4 := (hY n m L hm1 hmn hL).2.2
  have h6 : ((min (tpar γ n) m : ℕ) : ℝ) ^ γ ≤ (tpar γ n : ℝ) ^ γ :=
    Real.rpow_le_rpow (by positivity) (by exact_mod_cast min_le_left (tpar γ n) m) hγ
  have h7 := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left h6 (Nat.cast_nonneg m : (0 : ℝ) ≤ m)) (hx.nonneg hn hL)
  unfold piece U
  calc
    _ ≤ 4 * (m * (tpar γ n : ℝ) ^ γ * X n L) + 2 * (m * Y n L) :=
      add_le_add (h3.trans (mul_le_mul_of_nonneg_left h7 (by norm_num)))
        (mul_le_mul_of_nonneg_left h4 (by norm_num))
    _ = _ := by ring

theorem outer_bound {P : Prims} (hs : SqEdfBound P) :
    ∃ V, Bnd 1 V ∧ ∀ (n : ℕ) (L : ℝ), 1 ≤ n → 2 ≤ L → P.Csq n L ≤ V n L := by
  obtain ⟨U, hu, h⟩ := hs
  exact ⟨_, Bnd.mulE Bnd.nat hu (by norm_num), fun n L hn hL => (h n L hn hL).2⟩

theorem slow_bound {P : Prims} (hc : ReductionCosts P) {γ : ℝ} (hγ : 0 ≤ γ)
    {A : Small} (ha : SmallDegreeBound γ A) :
    ∃ V, Bnd (1 + γ / (1 + γ)) V ∧ ∀ (n : ℕ) (L : ℝ), 1 ≤ n → 2 ≤ L →
      ∀ M (R : Trace n (tpar γ n) M), slowCost P A R L ≤ V n L := by
  obtain ⟨ho, _, hs, hq, har⟩ := hc
  have hg : 0 ≤ γ / (1 + γ) := by positivity
  have hr : Bnd 0 (fun _ _ => repeatCost P.pc1 1) := by
    rw [repeatCost_eq ho.2.1 ho.2.2]
    exact bnd_const _ (by have := ho.2.1; positivity)
  obtain ⟨V, hv, hV⟩ := recursion_bound ho hs hg (b := fun n => ell n (tpar γ n))
    (sb_ell γ hγ).toBnd (fun n => one_le_ell _ _) (r := fun _ => repeatCost P.pc1 1) hr
  obtain ⟨W, hw, hW⟩ := piece_bound har hγ ha
  obtain ⟨Q, hq', hQ⟩ := outer_bound hq
  refine ⟨_, Bnd.add (Bnd.add (hq'.mono_exp (by linarith)) hw) hv, ?_⟩
  intro n L hn hL M R
  exact add_le_add (add_le_add (hQ n L hn hL) (hW n L hn hL M R)) (hV n L hn hL _ R.slow)

theorem fast_bound {P : Prims} (hc : ReductionCosts P) :
    ∃ V, Bnd 1 V ∧ ∀ (n : ℕ) (L : ℝ), 1 ≤ n → 2 ≤ L →
      ∀ t M (R : Trace n t M), fastCost P R L ≤ V n L := by
  obtain ⟨ho, _, hs, hq, _⟩ := hc
  obtain ⟨V, hv, hV⟩ := recursion_bound ho hs (le_refl (0 : ℝ)) (b := bits) bits_bnd
    (fun n => one_le_pow₀ (by omega : 1 ≤ Nat.log 2 n + 2)) (r := fun n => trials n) trials_bnd
  obtain ⟨Q, hq', hQ⟩ := outer_bound hq
  rw [add_zero] at hv
  refine ⟨_, Bnd.add hq' hv, ?_⟩
  intro n L hn hL t M R
  exact add_le_add (hQ n L hn hL) (hV n L hn hL _ R.fast)

end U05CM
