import Mathlib
import U11E_Gauss
import U11E_Tail

/-!
# Error width and concentration over the slots

A random error `e` (finite sample space, weights `p`) whose laws satisfy the moment bound of a
discrete Gaussian of width `s` (hypothesis `Fact23c`) has, in each slot, a projection onto a
space of dimension at most `2d` whose squared norm is at most `s^2 (2d + t)` except with
probability `exp(-t)`.  With the slot norm `|x|_j^2 = (N/2) ||P_j x||^2`, a union bound over the
`N/2` slots shows that the maximum slot norm of `e` is at most `d_0` except with probability
at most `f_0 / 10`, when `s = d_0 / (C_1 n^(1/2) kappa)`, `n = N d`, `C_1 >= 2` and
`kappa^2 >= ln(40 N / f_0)`.
-/

noncomputable section

open Real

namespace U11E

variable {Ω : Type} [Fintype Ω] {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Moment bound of a discrete Gaussian of width `s` on a lattice (the first inequality of
[1, Fact 2.3(c)]): for `x` distributed as `D_{Λ,s}` and every vector `y`,
`E exp(2π ⟨x,y⟩/s) ≤ exp(π ‖y‖²)`.  Here the law of `x` is the finite law `p` and `x` is `e`. -/
def Fact23c (p : Ω → ℝ) (e : Ω → E) (s : ℝ) : Prop :=
  ∀ y : E, ∑ ω, p ω * exp (2 * π / s * inner ℝ (e ω) y) ≤ exp (π * ‖y‖ ^ 2)

/-- A slot: an orthonormal family of `r ≤ 2d` vectors, spanning the space `P_j V`. -/
structure Slot (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] (d : ℕ) where
  r : ℕ
  hr : r ≤ 2 * d
  b : Fin r → E
  orth : Orthonormal ℝ b

namespace Slot
variable {d : ℕ}

/-- The orthogonal projection onto the span of the slot. -/
def proj (S : Slot E d) (x : E) : E := ∑ i, inner ℝ (S.b i) x • S.b i

lemma norm_sum_sq (S : Slot E d) (c : Fin S.r → ℝ) : ‖∑ i, c i • S.b i‖ ^ 2 = ∑ i, c i ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, sum_inner]
  simp_rw [inner_sum, inner_smul_left, inner_smul_right]
  have := orthonormal_iff_ite.mp S.orth
  simp_rw [this]
  simp [sq]

lemma norm_proj_sq (S : Slot E d) (x : E) : ‖S.proj x‖ ^ 2 = ∑ i, inner ℝ (S.b i) x ^ 2 :=
  norm_sum_sq S _

end Slot

/-- The squared slot norm `|x|_j^2 = (N/2) ‖P_j x‖^2`. -/
def slotSq (N : ℕ) {d : ℕ} (S : Slot E d) (x : E) : ℝ := (N / 2 : ℝ) * ‖S.proj x‖ ^ 2

/-- The maximum of the slot norms over the `N/2` slots. -/
def tripleNorm (N : ℕ) {d : ℕ} (S : Fin (N / 2) → Slot E d) (x : E) : ℝ :=
  ⨆ j, √(slotSq N (S j) x)

variable {d : ℕ}

lemma subG_of_fact (p : Ω → ℝ) (e : Ω → E) {s : ℝ} (h : Fact23c p e s) (S : Slot E d) :
    SubG p (fun ω i => inner ℝ (e ω) (S.b i)) s := by
  intro y
  have := h (∑ i, y i • S.b i)
  rw [Slot.norm_sum_sq] at this
  convert this using 4 with ω
  rw [inner_sum]
  simp_rw [inner_smul_right]

/-- Chernoff bound for one slot: `‖P_j e‖² ≤ s² (2d + t)` except with probability `exp(-t)`. -/
theorem slot_tail (p : Ω → ℝ) (hp : ∀ ω, 0 ≤ p ω) (e : Ω → E) {s : ℝ} (hs : 0 < s)
    (h : Fact23c p e s) (S : Slot E d) {t : ℝ} (ht : 0 ≤ t) :
    prob p (fun ω => s ^ 2 * (2 * d + t) < ‖S.proj (e ω)‖ ^ 2) ≤ exp (-t) := by
  have := chisq_tail p hp (fun ω i => inner ℝ (e ω) (S.b i)) hs (subG_of_fact p e h S) ht
  refine le_trans (prob_mono p hp fun ω hω => ?_) this
  have hr : (S.r : ℝ) ≤ 2 * d := by exact_mod_cast S.hr
  rw [Slot.norm_proj_sq] at hω
  have e1 : ∀ i, inner ℝ (S.b i) (e ω) = inner ℝ (e ω) (S.b i) := fun i => real_inner_comm _ _
  simp_rw [e1] at hω
  have : s ^ 2 * (S.r + t) ≤ s ^ 2 * (2 * d + t) := by
    apply mul_le_mul_of_nonneg_left _ (sq_nonneg s); linarith
  show s ^ 2 * (S.r + t) < _
  linarith

/-- **Concentration over the slots.**  Let `e` satisfy the moment bound `Fact23c` at the width
`s = d_0 / (C_1 n^(1/2) κ)`, where `n = N d`, `C_1 ≥ 2`, and `κ² ≥ ln(40 N / f_0)`.  Then the
maximum slot norm of `e` exceeds `d_0` with probability at most `f_0 / 10`. -/
theorem slot_concentration (p : Ω → ℝ) (hp : ∀ ω, 0 ≤ p ω) (e : Ω → E)
    (N d : ℕ) (hN : 2 ≤ N) (hd : 1 ≤ d) (C1 κ f0 d0 s : ℝ) (hC1 : 2 ≤ C1) (hκ : 1 ≤ κ)
    (hf0 : 0 < f0) (hf1 : f0 ≤ 1) (hd0 : 0 < d0)
    (hk : Real.log (40 * N / f0) ≤ κ ^ 2) (hs : s = d0 / (C1 * √((N * d : ℕ) : ℝ) * κ))
    (S : Fin (N / 2) → Slot E d) (hF : Fact23c p e s) :
    prob p (fun ω => d0 < tripleNorm N S (e ω)) ≤ f0 / 10 := by
  have hNr : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have hdr : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hn : (0 : ℝ) < ((N * d : ℕ) : ℝ) := by push_cast; positivity
  have hsp : 0 < s := by rw [hs]; positivity
  have hs2 : s ^ 2 = d0 ^ 2 / (C1 ^ 2 * (N * d) * κ ^ 2) := by
    rw [hs, div_pow, mul_pow, mul_pow, Real.sq_sqrt hn.le]; push_cast; ring
  set t : ℝ := Real.log (5 * N / f0) with ht
  have h5 : 1 ≤ 5 * (N : ℝ) / f0 := by
    rw [le_div_iff₀ hf0]; nlinarith
  have ht0 : 0 ≤ t := Real.log_nonneg h5
  have htk : t ≤ κ ^ 2 := by
    refine le_trans (Real.log_le_log (by positivity) ?_) hk
    rw [div_le_div_iff_of_pos_right hf0]; nlinarith
  have hexp : exp (-t) = f0 / (5 * N) := by
    rw [Real.exp_neg, ht, Real.exp_log (by positivity)]
    field_simp
  -- per slot
  have hslot : ∀ j, (∀ ω, d0 < √(slotSq N (S j) (e ω)) →
      s ^ 2 * (2 * d + t) < ‖(S j).proj (e ω)‖ ^ 2) := by
    intro j ω hω
    by_contra hcon
    push_neg at hcon
    have h1 : slotSq N (S j) (e ω) ≤ (N / 2 : ℝ) * (s ^ 2 * (2 * d + t)) :=
      mul_le_mul_of_nonneg_left hcon (by positivity)
    have h2 : (N / 2 : ℝ) * (s ^ 2 * (2 * d + t)) ≤ d0 ^ 2 := by
      rw [hs2]
      have hden : 0 < C1 ^ 2 * (N * d) * κ ^ 2 := by positivity
      have hC : 4 ≤ C1 ^ 2 := by nlinarith
      have hκ2 : 1 ≤ κ ^ 2 := by nlinarith
      have : (2 * (d : ℝ) + t) ≤ 3 * d * κ ^ 2 := by nlinarith
      have h3 : (N / 2 : ℝ) * (2 * d + t) ≤ C1 ^ 2 * (N * d) * κ ^ 2 := by
        have : (2 * (d : ℝ) + t) ≤ 2 * C1 ^ 2 * d * κ ^ 2 := by nlinarith
        calc (N / 2 : ℝ) * (2 * d + t) ≤ (N / 2 : ℝ) * (2 * C1 ^ 2 * d * κ ^ 2) :=
              mul_le_mul_of_nonneg_left this (by positivity)
          _ = C1 ^ 2 * (N * d) * κ ^ 2 := by ring
      calc (N / 2 : ℝ) * (d0 ^ 2 / (C1 ^ 2 * (N * d) * κ ^ 2) * (2 * d + t))
          = d0 ^ 2 * (((N / 2 : ℝ) * (2 * d + t)) / (C1 ^ 2 * (N * d) * κ ^ 2)) := by
            field_simp
        _ ≤ d0 ^ 2 * 1 := mul_le_mul_of_nonneg_left ((div_le_one hden).mpr h3) (sq_nonneg _)
        _ = d0 ^ 2 := mul_one _
    have h4 : slotSq N (S j) (e ω) ≤ d0 ^ 2 := h1.trans h2
    have h5 : √(slotSq N (S j) (e ω)) ≤ d0 :=
      Real.sqrt_le_iff.mpr ⟨hd0.le, h4⟩
    linarith
  have hexists : ∀ ω, d0 < tripleNorm N S (e ω) →
      ∃ j, s ^ 2 * (2 * d + t) < ‖(S j).proj (e ω)‖ ^ 2 := by
    intro ω hω
    have hne : Nonempty (Fin (N / 2)) := ⟨⟨0, by omega⟩⟩
    obtain ⟨j, hj⟩ := exists_lt_of_lt_ciSup hω
    exact ⟨j, hslot j ω hj⟩
  refine le_trans (prob_mono p hp hexists) (le_trans (prob_exists_le p hp _) ?_)
  have hj : ∀ j, prob p (fun ω => s ^ 2 * (2 * d + t) < ‖(S j).proj (e ω)‖ ^ 2) ≤ f0 / (5 * N) :=
    fun j => hexp ▸ slot_tail p hp e hsp hF (S j) ht0
  calc ∑ j, prob p (fun ω => s ^ 2 * (2 * d + t) < ‖(S j).proj (e ω)‖ ^ 2)
      ≤ ∑ _j : Fin (N / 2), f0 / (5 * N) := Finset.sum_le_sum fun j _ => hj j
    _ = ((N / 2 : ℕ) : ℝ) * (f0 / (5 * N)) := by simp
    _ ≤ (N / 2 : ℝ) * (f0 / (5 * N)) :=
        mul_le_mul_of_nonneg_right (Nat.cast_div_le) (by positivity)
    _ = f0 / 10 := by field_simp; norm_num


/-! ### Non-vacuity and failing cases -/

/-- The one slot of dimension one in the line `ℝ`. -/
def lineSlot : Slot ℝ 1 where
  r := 1
  hr := by norm_num
  b := fun _ => 1
  orth := by
    rw [orthonormal_iff_ite]
    intro i j
    have : i = j := Subsingleton.elim _ _
    subst this
    simp

/-- Two-point error `± a` with equal weights. -/
def twoPoint (a : ℝ) (ω : Bool) : ℝ := if ω then a else -a

/-- The two-point law with weights `1/2`. -/
def half : Bool → ℝ := fun _ => 1 / 2

lemma twoPoint_fact23c {s : ℝ} (hs : 0 < s) : Fact23c half (twoPoint (s / 3)) s := by
  intro y
  have hc : ∑ ω : Bool, half ω * exp (2 * π / s * inner ℝ (twoPoint (s / 3) ω) y)
      = Real.cosh (2 * π / 3 * y) := by
    simp only [half, twoPoint, Fintype.sum_bool, if_true, Bool.false_eq_true, if_false,
      real_inner_eq_re_inner, RCLike.inner_apply, conj_trivial, Real.cosh_eq]
    have e1 : 2 * π / s * (y * (s / 3)) = 2 * π / 3 * y := by field_simp
    have e2 : 2 * π / s * (y * (-(s / 3))) = -(2 * π / 3 * y) := by field_simp
    simp only [inner_apply, RCLike.inner_apply, conj_trivial, e1, e2, mul_comm y]
    ring_nf
    have h : π * s * s⁻¹ = π := by field_simp
    simp only [h]
  rw [hc]
  refine (Real.cosh_le_exp_half_sq _).trans (Real.exp_le_exp.mpr ?_)
  have : ‖y‖ ^ 2 = y ^ 2 := by simp
  rw [this]
  nlinarith [sq_nonneg y, Real.pi_gt_three, Real.pi_lt_four]

/-- The data of the instance: `N = 2`, `d = 1`, `C_1 = 2`, `κ = 9`, `f_0 = 1`, `d_0 = 1`. -/
def instS : ℝ := 1 / (2 * √((2 * 1 : ℕ) : ℝ) * 9)

lemma instS_pos : 0 < instS := by unfold instS; positivity

/-- **Non-vacuity.**  All hypotheses of `slot_concentration` hold together for the two-point error
of width `s / 3` in the line: the conclusion follows. -/
theorem slot_concentration_instance :
    prob half (fun ω => 1 < tripleNorm 2 (fun _ : Fin (2 / 2) => lineSlot)
      (twoPoint (instS / 3) ω)) ≤ 1 / 10 := by
  have h := slot_concentration (E := ℝ) half (fun _ => by simp [half]) (twoPoint (instS / 3))
    2 1 le_rfl le_rfl 2 9 1 1 instS le_rfl (by norm_num) one_pos le_rfl one_pos
    (by
      have : Real.log (40 * ((2 : ℕ) : ℝ) / 1) ≤ 80 := by
        have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 40 * ((2 : ℕ) : ℝ) / 1 by norm_num)
        norm_num at this ⊢; linarith
      nlinarith)
    rfl (fun _ => lineSlot) (twoPoint_fact23c instS_pos)
  simpa using h

/-- **Failing case 1: the moment bound cannot be dropped.**  The constant error `100` in the line
(`N = 2`, `d = 1`) has maximal slot norm `100 > d_0 = 1` with probability `1`, which exceeds
`f_0 / 10 = 1/10`; the moment bound fails for it at every width. -/
theorem fails_without_fact23c :
    prob (fun _ : Unit => (1 : ℝ)) (fun _ => 1 < tripleNorm 2 (fun _ : Fin (2 / 2) => lineSlot)
      (100 : ℝ)) = 1 ∧ ¬ Fact23c (fun _ : Unit => (1 : ℝ)) (fun _ => (100 : ℝ)) 1 := by
  have key : slotSq 2 lineSlot (100 : ℝ) = 10000 := by
    unfold slotSq
    rw [Slot.norm_proj_sq]
    change ((2 : ℕ) : ℝ) / 2 * ∑ i : Fin 1, (inner ℝ (1 : ℝ) (100 : ℝ)) ^ 2 = 10000
    simp
    norm_num
  have hT : tripleNorm 2 (fun _ : Fin (2 / 2) => lineSlot) (100 : ℝ) = √10000 := by
    have hne : Nonempty (Fin (2 / 2)) := ⟨0⟩
    unfold tripleNorm
    rw [ciSup_const, key]
  have hlt : 1 < tripleNorm 2 (fun _ : Fin (2 / 2) => lineSlot) (100 : ℝ) := by
    rw [hT, Real.lt_sqrt (by norm_num)]; norm_num
  constructor
  · simp [prob, hlt]
  · intro h
    have := h 1
    simp only [Finset.univ_unique, Finset.sum_singleton, one_mul, norm_one] at this
    have h2 : inner ℝ (100 : ℝ) (1 : ℝ) = 100 := by simp
    rw [h2, Real.exp_le_exp] at this
    nlinarith [Real.pi_pos]

/-- **Failing case 2: the union bound over the `N/2` slots cannot be dropped.**  If every slot fails
with probability `f_0/10` and the slots are independent, the probability that some slot fails is
`1 - (1 - q)^M`, which exceeds `q = f_0/10` as soon as `M = N/2 ≥ 2`. -/
theorem union_needs_factor (q : ℝ) (hq0 : 0 < q) (hq1 : q < 1) (M : ℕ) (hM : 2 ≤ M) :
    q < 1 - (1 - q) ^ M := by
  have h : (1 - q) ^ M < 1 - q := by
    calc (1 - q) ^ M ≤ (1 - q) ^ 2 := pow_le_pow_of_le_one (by linarith) (by linarith) hM
      _ < 1 - q := by nlinarith
  linarith

/-- If `M q ≥ 1` then `(1 - q)^M ≤ 1/2` (for `0 ≤ q ≤ 1`). -/
lemma pow_le_half (q : ℝ) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (M : ℕ) (h : 1 ≤ M * q) :
    (1 - q) ^ M ≤ 1 / 2 := by
  have h1 : 1 + M * q ≤ (1 + q) ^ M := one_add_mul_le_pow (by linarith) M
  have h2 : ((1 - q) * (1 + q)) ^ M ≤ 1 :=
    pow_le_one₀ (by nlinarith) (by nlinarith)
  rw [mul_pow] at h2
  have h3 : 0 ≤ (1 - q) ^ M := pow_nonneg (by linarith) M
  nlinarith

/-- Numbers: `N = 2000`, `f_0 = 1/100`, `M = N/2 = 1000` slots, each failing with probability
`f_0/10 = 1/1000`: the probability that some slot fails is at least `1/2`, while the bound
`f_0/10` is `1/1000`. -/
theorem union_needs_factor_numbers :
    (1 : ℝ) / 1000 < 1 - (1 - 1 / 1000) ^ 1000 ∧ (1 : ℝ) / 2 ≤ 1 - (1 - 1 / 1000) ^ 1000 := by
  have h := pow_le_half (1 / 1000) (by norm_num) (by norm_num) 1000 (by norm_num)
  generalize ((1 : ℝ) - 1 / 1000) ^ 1000 = x at h ⊢
  constructor <;> linarith

end U11E
