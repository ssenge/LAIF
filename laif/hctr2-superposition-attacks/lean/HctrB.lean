import Mathlib
import SimonHCTR.Simon


/-!
# Lemma 4 and Theorem 5: Simon's algorithm with known dimension

## Statements

Setting: `f : (ZMod 2)^D → β`, `S` a subspace with `f (x + s) = f x` for `s ∈ S`,
`P y = simonProb f y` the law of one Simon sample, `p t = pcoll f t`,
`S^⊥ = perpSub S` (a subspace), `d = dim S^⊥`.

* `lemma4_support`: every sample lies in `S^⊥` (`P y = 0` for `y ∉ S^⊥`).
* `lemma4`: if `p t ≤ ε` for all `t ∉ S`, and `Y ⊆ S^⊥` has dimension `j < d`, then
  `Pr[y ∈ Y] = Σ_{y ∈ Y} P y ≤ 2^{j-d} + ε`.
* `theorem5`: samples are drawn independently with law `P`; the stopping time `T` is the first
  `n` at which the first `n` samples span a space of dimension `d`; the output is the orthogonal
  complement of that span. The model is finite and elementary:
  `tailProb f d n = Pr[T > n] = Σ_{w : Fin n → (ZMod 2)^D} (Π_i P (w i)) [dim span w < d]`, and
  `E[T] = expectedSamples f d = Σ_{n ≥ 0} Pr[T > n]`.
  For `0 ≤ ε ≤ 1/8`: (a) whenever the samples are in the support of `P` and span a space of
  dimension `d`, its orthogonal complement is exactly `S`; (b) `E[T]` is finite and
  `E[T] ≤ Σ_{i=1}^{d} 1/(1 - 2^{-i} - ε) ≤ d + 1.61 + 6 d ε`.
* `lemma4_content`, `theorem5_content`: non-vacuity (an explicit instance where all hypotheses
  hold, and an instance where dropping the `ε` hypothesis makes `E[T]` infinite).
-/

open Finset Matrix SimonHCTR.Simon
open Classical

namespace HctrB

noncomputable section

variable {D : ℕ}

/-! ## The orthogonal complement as a subspace -/

/-- `S^⊥ = {t : ∀ s ∈ S, t · s = 0}` as a subspace of `(ZMod 2)^D`. -/
def perpSub (S : Submodule (ZMod 2) (Vec D)) : Submodule (ZMod 2) (Vec D) where
  carrier := {t | ∀ s ∈ S, t ⬝ᵥ s = 0}
  add_mem' := by
    intro a b ha hb s hs
    rw [add_dotProduct, ha s hs, hb s hs, add_zero]
  zero_mem' := by intro s _; simp
  smul_mem' := by
    intro c x hx s hs
    rw [smul_dotProduct, hx s hs, smul_zero]

theorem mem_perpSub {S : Submodule (ZMod 2) (Vec D)} {t : Vec D} :
    t ∈ perpSub S ↔ t ∈ perp S := by
  rw [mem_perp]; rfl

/-- The finite set `perp S` and the subspace `perpSub S` have the same cardinality. -/
theorem card_perp_eq (S : Submodule (ZMod 2) (Vec D)) :
    (perp S).card = Fintype.card (perpSub S) := by
  rw [Fintype.card_subtype]
  congr 1
  ext t
  simp [mem_perpSub]

/-- `|S^⊥| = 2^d` where `d = dim S^⊥`. -/
theorem card_perp_pow (S : Submodule (ZMod 2) (Vec D)) (d : ℕ)
    (hd : Module.finrank (ZMod 2) (perpSub S) = d) : ((perp S).card : ℝ) = 2 ^ d := by
  rw [card_perp_eq, Module.card_eq_pow_finrank (K := ZMod 2) (V := perpSub S), hd,
    ZMod.card]
  push_cast; rfl

/-- `|Y| = 2^j` where `j = dim Y`. -/
theorem card_sub_pow (Y : Submodule (ZMod 2) (Vec D)) (j : ℕ)
    (hj : Module.finrank (ZMod 2) Y = j) : (Fintype.card Y : ℝ) = 2 ^ j := by
  rw [Module.card_eq_pow_finrank (K := ZMod 2) (V := Y), hj, ZMod.card]
  push_cast; rfl

/-- Double orthogonal complement: `(S^⊥)^⊥ = S`. -/
theorem perp_perpSub (S : Submodule (ZMod 2) (Vec D)) (t : Vec D) :
    t ∈ perp (perpSub S) ↔ t ∈ S := by
  constructor
  · intro ht
    by_contra hS
    have hsub : (univ.filter (fun t => t ∈ S) : Finset (Vec D)) ⊆ perp (perpSub S) := by
      intro s hs
      rw [mem_perp]
      intro y hy
      rw [dotProduct_comm]
      exact hy s (by simpa using hs)
    have hc1 := card_mul_card_perp S
    have hc2 := card_mul_card_perp (perpSub S)
    have hcard : Fintype.card S = (univ.filter (fun t => t ∈ S)).card := by
      rw [Fintype.card_subtype]
    have hp : (perp S).card = Fintype.card (perpSub S) := card_perp_eq S
    have hlt : (univ.filter (fun t => t ∈ S)).card < (perp (perpSub S)).card := by
      apply Finset.card_lt_card
      refine ⟨hsub, ?_⟩
      intro h
      exact hS (by simpa using h ht)
    have hpos : (0 : ℝ) < Fintype.card (perpSub S) := by exact_mod_cast Fintype.card_pos
    have h3 : (Fintype.card S : ℝ) < (perp (perpSub S)).card := by
      rw [hcard]; exact_mod_cast hlt
    rw [← hp] at hc2
    have hp' : (0 : ℝ) < (perp S).card := by rw [hp]; exact hpos
    nlinarith
  · intro hs
    rw [mem_perp]
    intro y hy
    rw [dotProduct_comm]
    exact hy t hs

/-! ## Lemma 4 -/

variable {β : Type*} [Fintype β] [DecidableEq β] (f : Vec D → β)

/-- Lemma 4, first part: if `f` is `S`-invariant, every sample lies in `S^⊥`. -/
theorem lemma4_support (S : Submodule (ZMod 2) (Vec D))
    (hinv : ∀ s ∈ S, ∀ x, f (x + s) = f x) (y : Vec D) (hy : y ∉ perpSub S) :
    simonProb f y = 0 := by
  apply simonProb_eq_zero f S hinv y
  intro h
  apply hy
  intro s hs
  rw [dotProduct_comm]
  exact h s hs

/-- Lemma 4, general form: for every subspace `Y` of dimension `j`, with `d = dim S^⊥`,
`Pr[y ∈ Y] ≤ 2^{j-d} + ε`. -/
theorem lemma4_general (S Y : Submodule (ZMod 2) (Vec D)) (ε : ℝ) (hε0 : 0 ≤ ε)
    (hε : ∀ t, t ∉ S → pcoll f t ≤ ε) (d j : ℕ)
    (hd : Module.finrank (ZMod 2) (perpSub S) = d) (hj : Module.finrank (ZMod 2) Y = j) :
    ∑ y ∈ univ.filter (fun y => y ∈ Y), simonProb f y ≤ (2 : ℝ) ^ ((j : ℤ) - d) + ε := by
  have h := sum_simonProb_le' f S Y ε hε0 hε
  rw [card_sub_pow Y j hj, card_perp_pow S d hd] at h
  rw [Finset.sum_subtype (univ.filter (fun y => y ∈ Y)) (p := fun y => y ∈ Y) (by simp)]
  rw [zpow_sub₀ (by norm_num), zpow_natCast, zpow_natCast]
  exact h

/-- **Lemma 4.** If `f` is `S`-invariant and `p t ≤ ε` for all `t ∉ S`, `d = dim S^⊥`, and
`Y ⊆ S^⊥` is a subspace of dimension `j < d`, then `Pr[y ∈ Y] ≤ 2^{j-d} + ε`. -/
theorem lemma4 (S Y : Submodule (ZMod 2) (Vec D)) (ε : ℝ) (hε0 : 0 ≤ ε)
    (_hinv : ∀ s ∈ S, ∀ x, f (x + s) = f x)
    (hε : ∀ t, t ∉ S → pcoll f t ≤ ε) (d j : ℕ)
    (hd : Module.finrank (ZMod 2) (perpSub S) = d) (_hY : Y ≤ perpSub S)
    (hj : Module.finrank (ZMod 2) Y = j) (_hjd : j < d) :
    ∑ y ∈ univ.filter (fun y => y ∈ Y), simonProb f y ≤ (2 : ℝ) ^ ((j : ℤ) - d) + ε :=
  lemma4_general f S Y ε hε0 hε d j hd hj


/-! ## The sampling process (stopping-time model) -/

/-- The indicator that a span has not yet reached dimension `d`. -/
def ind (d : ℕ) (A : Submodule (ZMod 2) (Vec D)) : ℝ :=
  if Module.finrank (ZMod 2) A < d then 1 else 0

theorem ind_congr (d : ℕ) {A B : Submodule (ZMod 2) (Vec D)} (h : A = B) : ind d A = ind d B := by
  subst h; rfl

theorem ind_nonneg (d : ℕ) (A : Submodule (ZMod 2) (Vec D)) : 0 ≤ ind d A := by
  unfold ind; split_ifs <;> norm_num

theorem ind_of_lt {d : ℕ} {A : Submodule (ZMod 2) (Vec D)} (h : Module.finrank (ZMod 2) A < d) :
    ind d A = 1 := by
  simp [ind, h]

theorem ind_of_ge {d : ℕ} {A : Submodule (ZMod 2) (Vec D)} (h : d ≤ Module.finrank (ZMod 2) A) :
    ind d A = 0 := by
  simp [ind, not_lt.2 h]

/-- `tailFrom f d V n`: the probability that, starting from the current span `V`, `n` further
independent samples of law `P = simonProb f` do not yet bring the span to dimension `d`:
`Σ_{w : Fin n → (ZMod 2)^D} (Π_i P (w i)) [dim (V ⊔ span w) < d]`. -/
def tailFrom (d : ℕ) (V : Submodule (ZMod 2) (Vec D)) (n : ℕ) : ℝ :=
  ∑ w : Fin n → Vec D, (∏ i, simonProb f (w i)) *
    ind d (V ⊔ Submodule.span (ZMod 2) (Set.range w))

/-- `Pr[T > n]` for the stopping time `T` = first time the samples span a space of dimension
`d`. (Since the dimension of the span is monotone, `T > n` iff the first `n` samples span a
space of dimension `< d`.) -/
def tailProb (d : ℕ) (n : ℕ) : ℝ := tailFrom f d ⊥ n

/-- The expected number of samples `E[T] = Σ_{n ≥ 0} Pr[T > n]`. -/
def expectedSamples (d : ℕ) : ℝ := ∑' n, tailProb f d n

/-- The partial sums of the numeric bound of Theorem 5. -/
def Gsum (ε : ℝ) (k : ℕ) : ℝ := ∑ i ∈ Icc 1 k, 1 / (1 - 1 / (2 : ℝ) ^ i - ε)

theorem simonProb_nonneg (y : Vec D) : 0 ≤ simonProb f y :=
  Finset.sum_nonneg (fun _ _ => sq_nonneg _)

omit [Fintype β] in
theorem pcoll_zero : pcoll f 0 = 1 := by
  unfold pcoll
  have h : (univ.filter (fun x => f (x + 0) = f x)) = (univ : Finset (Vec D)) := by
    ext x; simp
  rw [h, Finset.card_univ, Fintype.card_fun, ZMod.card, Fintype.card_fin]
  push_cast; field_simp

/-- `P` is a probability distribution on `(ZMod 2)^D`. -/
theorem sum_simonProb_one : ∑ y : Vec D, simonProb f y = 1 := by
  have h := sum_simonProb f (⊤ : Submodule (ZMod 2) (Vec D))
  have hperp : perp (⊤ : Submodule (ZMod 2) (Vec D)) = {0} := by
    ext t
    rw [mem_perp, Finset.mem_singleton]
    constructor
    · intro ht
      funext i
      have := ht (Pi.single i 1) trivial
      simpa [dotProduct_single] using this
    · rintro rfl y _; simp
  rw [hperp] at h
  simp only [Finset.card_singleton, Nat.cast_one, div_one, Finset.sum_singleton, pcoll_zero,
    mul_one] at h
  rw [← h]
  exact (Finset.sum_subtype (univ : Finset (Vec D)) (p := fun y => y ∈ (⊤ : Submodule (ZMod 2) (Vec D))) (by simp) (simonProb f))

/-- The product measure on `n` samples is a probability distribution. -/
theorem sum_prod_simonProb_eq_one (n : ℕ) :
    ∑ w : Fin n → Vec D, ∏ i, simonProb f (w i) = 1 := by
  have h := Finset.prod_univ_sum (fun (_ : Fin n) => (univ : Finset (Vec D)))
    (fun _ y => simonProb f y)
  rw [Fintype.piFinset_univ] at h
  simp only [sum_simonProb_one, Finset.prod_const_one] at h
  exact h.symm

theorem tailFrom_nonneg (d : ℕ) (V : Submodule (ZMod 2) (Vec D)) (n : ℕ) :
    0 ≤ tailFrom f d V n := by
  unfold tailFrom
  refine Finset.sum_nonneg (fun w _ => ?_)
  exact mul_nonneg (Finset.prod_nonneg (fun i _ => simonProb_nonneg f _)) (ind_nonneg _ _)

theorem tailFrom_zero (d : ℕ) (V : Submodule (ZMod 2) (Vec D)) :
    tailFrom f d V 0 = ind d V := by
  unfold tailFrom
  rw [Fintype.sum_unique]
  have h : V ⊔ Submodule.span (ZMod 2) (Set.range (default : Fin 0 → Vec D)) = V := by
    simp [Set.range_eq_empty]
  simp

/-- One step of the process: condition on the first sample. -/
theorem tailFrom_succ (d : ℕ) (V : Submodule (ZMod 2) (Vec D)) (n : ℕ) :
    tailFrom f d V (n + 1) =
      ∑ y : Vec D, simonProb f y * tailFrom f d (V ⊔ Submodule.span (ZMod 2) {y}) n := by
  unfold tailFrom
  rw [← (Fin.consEquiv (fun _ : Fin (n + 1) => Vec D)).sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl (fun y _ => ?_)
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl (fun w _ => ?_)
  have hr : Set.range (Fin.cons y w : Fin (n + 1) → Vec D) = insert y (Set.range w) :=
    Fin.range_cons y w
  have hs : V ⊔ Submodule.span (ZMod 2) (Set.range ((Fin.consEquiv fun _ : Fin (n + 1) => Vec D) (y, w)))
      = V ⊔ Submodule.span (ZMod 2) {y} ⊔ Submodule.span (ZMod 2) (Set.range w) := by
    rw [Fin.consEquiv_apply, hr, Submodule.span_insert, ← sup_assoc]
  simp only [Fin.consEquiv_apply, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ]
  rw [Fin.consEquiv_apply] at hs
  rw [ind_congr d hs]
  ring

/-! ## The dimension bookkeeping -/

theorem Gsum_succ (ε : ℝ) (m : ℕ) :
    Gsum ε (m + 1) = Gsum ε m + 1 / (1 - 1 / (2 : ℝ) ^ (m + 1) - ε) := by
  unfold Gsum
  rw [Finset.sum_Icc_succ_top (by omega)]

theorem denom_pos (ε : ℝ) (h1 : ε ≤ 1 / 8) (i : ℕ) (hi : 1 ≤ i) :
    0 < 1 - 1 / (2 : ℝ) ^ i - ε := by
  have : 1 / (2 : ℝ) ^ i ≤ 1 / 2 := by
    apply one_div_le_one_div_of_le (by norm_num)
    calc (2 : ℝ) = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ i := pow_le_pow_right₀ (by norm_num) hi
  linarith

theorem Gsum_nonneg (ε : ℝ) (h1 : ε ≤ 1 / 8) (k : ℕ) : 0 ≤ Gsum ε k := by
  unfold Gsum
  refine Finset.sum_nonneg (fun i hi => ?_)
  have := denom_pos ε h1 i (Finset.mem_Icc.1 hi).1
  positivity

theorem Gsum_mono (ε : ℝ) (h1 : ε ≤ 1 / 8) {k k' : ℕ} (h : k ≤ k') : Gsum ε k ≤ Gsum ε k' := by
  unfold Gsum
  refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc_right h) (fun i hi _ => ?_)
  have := denom_pos ε h1 i (Finset.mem_Icc.1 hi).1
  positivity

/-- The arithmetic of one stage: if the progress probability is at least
`q = 1 - 2^{-(m+1)} - ε` then the expected cost `1/q` of the stage closes the induction. -/
theorem stage_arith (ε p : ℝ) (h1 : ε ≤ 1 / 8) (m : ℕ)
    (hp : p ≤ 1 / (2 : ℝ) ^ (m + 1) + ε) :
    1 + p * Gsum ε (m + 1) + (1 - p) * Gsum ε m ≤ Gsum ε (m + 1) := by
  have hq := denom_pos ε h1 (m + 1) (by omega)
  set q := 1 - 1 / (2 : ℝ) ^ (m + 1) - ε with hqdef
  rw [Gsum_succ]
  have hr : q * (1 / q) = 1 := by field_simp
  have hr0 : 0 ≤ 1 / q := by positivity
  have h1p : q ≤ 1 - p := by rw [hqdef]; linarith
  have : 1 ≤ (1 - p) * (1 / q) := by nlinarith
  nlinarith

/-! ## The expectation bound -/

variable (S : Submodule (ZMod 2) (Vec D))

theorem finrank_le_of_le (V : Submodule (ZMod 2) (Vec D)) (hV : V ≤ perpSub S) :
    Module.finrank (ZMod 2) V ≤ Module.finrank (ZMod 2) (perpSub S) :=
  Submodule.finrank_mono hV

/-- Samples in the support of `P` lie in `S^⊥`. -/
theorem mem_perpSub_of_ne_zero (hinv : ∀ s ∈ S, ∀ x, f (x + s) = f x) (y : Vec D)
    (hy : simonProb f y ≠ 0) : y ∈ perpSub S := by
  by_contra h
  exact hy (lemma4_support f S hinv y h)

/-- The key induction: from any current span `V ⊆ S^⊥`, the expected number of further samples
(truncated at horizon `N`) is at most `Σ_{i=1}^{d - dim V} 1/(1 - 2^{-i} - ε)`. -/
theorem partial_sum_le (ε : ℝ) (hε0 : 0 ≤ ε) (h1 : ε ≤ 1 / 8)
    (hinv : ∀ s ∈ S, ∀ x, f (x + s) = f x)
    (hε : ∀ t, t ∉ S → pcoll f t ≤ ε) (d : ℕ)
    (hd : Module.finrank (ZMod 2) (perpSub S) = d) (N : ℕ) :
    ∀ V : Submodule (ZMod 2) (Vec D), V ≤ perpSub S →
      ∑ n ∈ range N, tailFrom f d V n ≤ Gsum ε (d - Module.finrank (ZMod 2) V) := by
  induction N with
  | zero =>
    intro V _
    simpa using Gsum_nonneg ε h1 _
  | succ N ih =>
    intro V hV
    have hjd : Module.finrank (ZMod 2) V ≤ d := hd ▸ finrank_le_of_le S V hV
    rcases Nat.lt_or_ge (Module.finrank (ZMod 2) V) d with hlt | hge
    · -- progress is still needed
      obtain ⟨m, hm⟩ : ∃ m, d - Module.finrank (ZMod 2) V = m + 1 := ⟨d - Module.finrank (ZMod 2) V - 1, by omega⟩
      rw [hm]
      rw [Finset.sum_range_succ', tailFrom_zero, ind_of_lt hlt]
      simp only [tailFrom_succ]
      rw [Finset.sum_comm]
      have hstep : ∀ y : Vec D, ∑ n ∈ range N, simonProb f y *
          tailFrom f d (V ⊔ Submodule.span (ZMod 2) {y}) n ≤
          simonProb f y * (if y ∈ V then Gsum ε (m + 1) else Gsum ε m) := by
        intro y
        rw [← Finset.mul_sum]
        by_cases hy0 : simonProb f y = 0
        · simp [hy0]
        · apply mul_le_mul_of_nonneg_left _ (simonProb_nonneg f y)
          have hyS := mem_perpSub_of_ne_zero f S hinv y hy0
          have hle : V ⊔ Submodule.span (ZMod 2) {y} ≤ perpSub S :=
            sup_le hV ((Submodule.span_singleton_le_iff_mem y _).2 hyS)
          by_cases hyV : y ∈ V
          · rw [if_pos hyV]
            have : V ⊔ Submodule.span (ZMod 2) {y} = V :=
              sup_eq_left.2 ((Submodule.span_singleton_le_iff_mem y V).2 hyV)
            rw [this]
            have := ih V hV
            rwa [hm] at this
          · rw [if_neg hyV]
            have h := ih _ hle
            have hr : Module.finrank (ZMod 2) ↥(V ⊔ Submodule.span (ZMod 2) {y}) =
                Module.finrank (ZMod 2) V + 1 := Submodule.finrank_sup_span_singleton hyV
            rw [hr] at h
            have : d - (Module.finrank (ZMod 2) V + 1) = m := by omega
            rwa [this] at h
      calc (∑ y : Vec D, ∑ n ∈ range N, simonProb f y *
              tailFrom f d (V ⊔ Submodule.span (ZMod 2) {y}) n) + 1
          ≤ (∑ y : Vec D, simonProb f y * (if y ∈ V then Gsum ε (m + 1) else Gsum ε m)) + 1 := by
            have := Finset.sum_le_sum (fun y (_ : y ∈ (univ : Finset (Vec D))) => hstep y)
            linarith
        _ ≤ Gsum ε (m + 1) := by
            set pV : ℝ := ∑ y ∈ univ.filter (fun y => y ∈ V), simonProb f y with hpV
            have hsplit : ∑ y : Vec D, simonProb f y * (if y ∈ V then Gsum ε (m + 1) else Gsum ε m)
                = pV * Gsum ε (m + 1) + (1 - pV) * Gsum ε m := by
              have hs := sum_simonProb_one f
              rw [← Finset.sum_filter_add_sum_filter_not univ (fun y => y ∈ V)] at hs ⊢
              have e1 : ∑ y ∈ univ.filter (fun y => y ∈ V), simonProb f y * (if y ∈ V then Gsum ε (m + 1) else Gsum ε m)
                  = pV * Gsum ε (m + 1) := by
                rw [hpV, Finset.sum_mul]
                refine Finset.sum_congr rfl (fun y hy => ?_)
                rw [if_pos (Finset.mem_filter.1 hy).2]
              have e2 : ∑ y ∈ univ.filter (fun y => ¬ y ∈ V), simonProb f y * (if y ∈ V then Gsum ε (m + 1) else Gsum ε m)
                  = (∑ y ∈ univ.filter (fun y => ¬ y ∈ V), simonProb f y) * Gsum ε m := by
                rw [Finset.sum_mul]
                refine Finset.sum_congr rfl (fun y hy => ?_)
                rw [if_neg (Finset.mem_filter.1 hy).2]
              rw [e1, e2]
              congr 2
              linarith
            have hpb : pV ≤ 1 / (2 : ℝ) ^ (m + 1) + ε := by
              have := lemma4_general f S V ε hε0 hε d (Module.finrank (ZMod 2) V) hd rfl
              have e : (2 : ℝ) ^ (((Module.finrank (ZMod 2) V : ℕ) : ℤ) - d) = 1 / 2 ^ (m + 1) := by
                have : (((Module.finrank (ZMod 2) V : ℕ) : ℤ) - d) = -((m + 1 : ℕ) : ℤ) := by omega
                rw [this, _root_.zpow_neg, zpow_natCast, one_div]
              rw [e] at this
              exact this
            rw [hsplit]
            have := stage_arith ε pV h1 m hpb
            linarith
    · -- already at dimension d: nothing left to do
      have heq : Module.finrank (ZMod 2) V = d := le_antisymm hjd hge
      have hz : ∀ n, tailFrom f d V n = 0 := by
        intro n
        unfold tailFrom
        refine Finset.sum_eq_zero (fun w _ => ?_)
        have : d ≤ Module.finrank (ZMod 2) ↥(V ⊔ Submodule.span (ZMod 2) (Set.range w)) := by
          rw [← heq]; exact Submodule.finrank_mono le_sup_left
        rw [ind_of_ge this, mul_zero]
      simp only [hz, Finset.sum_const_zero]
      exact Gsum_nonneg ε h1 _


/-- Truncated expectation from the empty span: `Σ_{n < N} Pr[T > n] ≤ Σ_{i=1}^d 1/(1-2^{-i}-ε)`. -/
theorem tail_partial_sum_le (ε : ℝ) (hε0 : 0 ≤ ε) (h1 : ε ≤ 1 / 8)
    (hinv : ∀ s ∈ S, ∀ x, f (x + s) = f x)
    (hε : ∀ t, t ∉ S → pcoll f t ≤ ε) (d : ℕ)
    (hd : Module.finrank (ZMod 2) (perpSub S) = d) (N : ℕ) :
    ∑ n ∈ range N, tailProb f d n ≤ Gsum ε d := by
  have := partial_sum_le f S ε hε0 h1 hinv hε d hd N ⊥ bot_le
  simpa [tailProb] using this

theorem tailProb_nonneg (d n : ℕ) : 0 ≤ tailProb f d n := tailFrom_nonneg f d ⊥ n

/-- **Theorem 5, expectation part.** `E[T]` is finite and at most
`Σ_{i=1}^{d} 1/(1 - 2^{-i} - ε)`. -/
theorem expectedSamples_le (ε : ℝ) (hε0 : 0 ≤ ε) (h1 : ε ≤ 1 / 8)
    (hinv : ∀ s ∈ S, ∀ x, f (x + s) = f x)
    (hε : ∀ t, t ∉ S → pcoll f t ≤ ε) (d : ℕ)
    (hd : Module.finrank (ZMod 2) (perpSub S) = d) :
    Summable (tailProb f d) ∧
      expectedSamples f d ≤ ∑ i ∈ Icc 1 d, 1 / (1 - 1 / (2 : ℝ) ^ i - ε) := by
  have hb := tail_partial_sum_le f S ε hε0 h1 hinv hε d hd
  exact ⟨summable_of_sum_range_le (tailProb_nonneg f d) hb,
    Real.tsum_le_of_sum_range_le (tailProb_nonneg f d) hb⟩

/-- **Theorem 5, output part.** If the samples lie in the support of `P` and span a space of
dimension `d = dim S^⊥`, the orthogonal complement of the span is exactly `S`. -/
theorem output_eq (hinv : ∀ s ∈ S, ∀ x, f (x + s) = f x) (d : ℕ)
    (hd : Module.finrank (ZMod 2) (perpSub S) = d) {n : ℕ} (w : Fin n → Vec D)
    (hw : ∀ i, simonProb f (w i) ≠ 0)
    (hdim : Module.finrank (ZMod 2) (Submodule.span (ZMod 2) (Set.range w)) = d) (t : Vec D) :
    t ∈ perp (Submodule.span (ZMod 2) (Set.range w)) ↔ t ∈ S := by
  have hle : Submodule.span (ZMod 2) (Set.range w) ≤ perpSub S := by
    rw [Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    exact mem_perpSub_of_ne_zero f S hinv _ (hw i)
  have heq : Submodule.span (ZMod 2) (Set.range w) = perpSub S :=
    Submodule.eq_of_le_of_finrank_eq hle (hdim.trans hd.symm)
  rw [heq]
  exact perp_perpSub S t


/-- **Theorem 5.** Let `f` be `S`-invariant with `p t ≤ ε` for `t ∉ S`, `0 ≤ ε ≤ 1/8`, and
`d = dim S^⊥`. Sample until the samples span a space of dimension `d` and output its
orthogonal complement.
(a) The output is exactly `S`.
(b) The expected number of samples `E[T]` is finite and
`E[T] ≤ Σ_{i=1}^{d} 1/(1 - 2^{-i} - ε) ≤ d + 1.61 + 6 d ε`. -/
theorem theorem5 (ε : ℝ) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1 / 8)
    (hinv : ∀ s ∈ S, ∀ x, f (x + s) = f x)
    (hε : ∀ t, t ∉ S → pcoll f t ≤ ε) (d : ℕ)
    (hd : Module.finrank (ZMod 2) (perpSub S) = d) :
    (∀ (n : ℕ) (w : Fin n → Vec D), (∀ i, simonProb f (w i) ≠ 0) →
        Module.finrank (ZMod 2) (Submodule.span (ZMod 2) (Set.range w)) = d →
        ∀ t, t ∈ perp (Submodule.span (ZMod 2) (Set.range w)) ↔ t ∈ S) ∧
    Summable (tailProb f d) ∧
    expectedSamples f d ≤ ∑ i ∈ Icc 1 d, 1 / (1 - 1 / (2 : ℝ) ^ i - ε) ∧
    ∑ i ∈ Icc 1 d, 1 / (1 - 1 / (2 : ℝ) ^ i - ε) ≤ d + 161 / 100 + 6 * d * ε := by
  obtain ⟨hs, he⟩ := expectedSamples_le f S ε hε0 hε1 hinv hε d hd
  exact ⟨fun n w hw hdim t => output_eq f S hinv d hd w hw hdim t, hs, he,
    lasVegas_sum_le d ε hε0 hε1⟩

/-! ## Non-vacuity -/

omit [Fintype β] [DecidableEq β] in
theorem finrank_vec_one : Module.finrank (ZMod 2) (Vec 1) = 1 := by
  simp

theorem perpSub_bot : perpSub (⊥ : Submodule (ZMod 2) (Vec D)) = ⊤ := by
  rw [Submodule.eq_top_iff']
  intro t s hs
  rw [Submodule.mem_bot] at hs
  subst hs; simp

theorem finrank_perpSub_bot_one :
    Module.finrank (ZMod 2) (perpSub (⊥ : Submodule (ZMod 2) (Vec 1))) = 1 := by
  rw [perpSub_bot, finrank_top, finrank_vec_one]

/-- The identity function on `(ZMod 2)^1` is `⊥`-invariant and has no nonzero collisions. -/
theorem id_pcoll (t : Vec D) (ht : t ≠ 0) : pcoll (id : Vec D → Vec D) t = 0 := by
  unfold pcoll
  rw [div_eq_zero_iff]; left; norm_cast
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro x _ h
  exact ht (by simpa using h)

/-- For a constant function the sample is `0` with probability `1`. -/
theorem simonProb_const (y : Vec D) :
    simonProb (fun _ : Vec D => ()) y = if y = 0 then 1 else 0 := by
  unfold simonProb
  simp only [Finset.univ_unique, Finset.sum_singleton, Finset.filter_true, sum_chi_all]
  split_ifs with hy
  · simp
  · simp

/-- A constant function has all collision probabilities `1`. -/
theorem pcoll_const (t : Vec D) : pcoll (fun _ : Vec D => ()) t = 1 := by
  unfold pcoll
  simp [Fintype.card_fun, ZMod.card]

/-- For a constant function, nothing is ever learned: `tailFrom` is constant in `n`. -/
theorem tailFrom_const (d : ℕ) (V : Submodule (ZMod 2) (Vec D)) (n : ℕ) :
    tailFrom (fun _ : Vec D => ()) d V n = ind d V := by
  induction n generalizing V with
  | zero => exact tailFrom_zero _ d V
  | succ n ih =>
    rw [tailFrom_succ, Fintype.sum_eq_single (0 : Vec D)]
    · rw [simonProb_const, if_pos rfl, Submodule.span_zero_singleton, sup_bot_eq, ih]
      simp
    · intro y hy
      rw [simonProb_const, if_neg hy, zero_mul]

/-- **Non-vacuity of Lemma 4.** (1) The hypotheses hold in a concrete instance with `j < d`
(`D = 1`, `f = id`, `S = ⊥`, `Y = ⊥`, `ε = 0`), so the conclusion is available there.
(2) Without the hypothesis on `ε` the conclusion fails: for the constant function on
`(ZMod 2)^1` one has `Pr[y ∈ ⊥] = 1 > 2^{0-1} + 1/8`. -/
theorem lemma4_content :
    (∃ (f : Vec 1 → Vec 1) (S Y : Submodule (ZMod 2) (Vec 1)) (d j : ℕ),
      (∀ s ∈ S, ∀ x, f (x + s) = f x) ∧ (∀ t, t ∉ S → pcoll f t ≤ 0) ∧
      Module.finrank (ZMod 2) (perpSub S) = d ∧ Y ≤ perpSub S ∧
      Module.finrank (ZMod 2) Y = j ∧ j < d ∧
      ∑ y ∈ univ.filter (fun y => y ∈ Y), simonProb f y ≤ (2 : ℝ) ^ ((j : ℤ) - d) + 0) ∧
    (∃ (f : Vec 1 → Unit) (S Y : Submodule (ZMod 2) (Vec 1)) (d j : ℕ),
      (∀ s ∈ S, ∀ x, f (x + s) = f x) ∧
      Module.finrank (ZMod 2) (perpSub S) = d ∧ Y ≤ perpSub S ∧
      Module.finrank (ZMod 2) Y = j ∧ j < d ∧
      ¬ (∑ y ∈ univ.filter (fun y => y ∈ Y), simonProb f y ≤ (2 : ℝ) ^ ((j : ℤ) - d) + 1 / 8)) := by
  constructor
  · have hinv : ∀ s ∈ (⊥ : Submodule (ZMod 2) (Vec 1)), ∀ x, (id : Vec 1 → Vec 1) (x + s) = id x := by
      intro s hs x; rw [Submodule.mem_bot] at hs; subst hs; simp
    have hε : ∀ t, t ∉ (⊥ : Submodule (ZMod 2) (Vec 1)) → pcoll (id : Vec 1 → Vec 1) t ≤ 0 := by
      intro t ht
      rw [id_pcoll t (by simpa using ht)]
    have hd := finrank_perpSub_bot_one
    refine ⟨id, ⊥, ⊥, 1, 0, hinv, hε, hd, bot_le, by simp, by norm_num, ?_⟩
    exact lemma4 id ⊥ ⊥ 0 le_rfl hinv hε 1 0 hd bot_le (by simp) (by norm_num)
  · refine ⟨fun _ => (), ⊥, ⊥, 1, 0, ?_, finrank_perpSub_bot_one, bot_le, by simp, by norm_num, ?_⟩
    · intro s _ x; rfl
    · have hfilt : (univ.filter (fun y => y ∈ (⊥ : Submodule (ZMod 2) (Vec 1)))) = {0} := by
        ext y; simp
      rw [hfilt, Finset.sum_singleton, simonProb_const, if_pos rfl]
      norm_num

/-- **Non-vacuity of Theorem 5.** (1) In the concrete instance `D = 1`, `f = id`, `S = ⊥`,
`ε = 0`, `d = 1` the hypotheses hold, so the theorem applies. (2) Without the hypothesis on `ε`
the conclusion fails: for the constant function on `(ZMod 2)^1` (with `S = ⊥`, `d = 1`, all
other hypotheses true) the stopping time is never reached, `Pr[T > n] = 1` for all `n`, and
`E[T]` is infinite (the tail series is not summable). -/
theorem theorem5_content :
    (∃ (f : Vec 1 → Vec 1) (S : Submodule (ZMod 2) (Vec 1)) (ε : ℝ) (d : ℕ),
      0 ≤ ε ∧ ε ≤ 1 / 8 ∧ (∀ s ∈ S, ∀ x, f (x + s) = f x) ∧
      (∀ t, t ∉ S → pcoll f t ≤ ε) ∧ Module.finrank (ZMod 2) (perpSub S) = d ∧ 0 < d) ∧
    (∃ (f : Vec 1 → Unit) (S : Submodule (ZMod 2) (Vec 1)) (d : ℕ),
      (∀ s ∈ S, ∀ x, f (x + s) = f x) ∧ Module.finrank (ZMod 2) (perpSub S) = d ∧ 0 < d ∧
      ¬ (∀ t, t ∉ S → pcoll f t ≤ 1 / 8) ∧ ¬ Summable (tailProb f d)) := by
  constructor
  · have hinv : ∀ s ∈ (⊥ : Submodule (ZMod 2) (Vec 1)), ∀ x, (id : Vec 1 → Vec 1) (x + s) = id x := by
      intro s hs x; rw [Submodule.mem_bot] at hs; subst hs; simp
    refine ⟨id, ⊥, 0, 1, le_rfl, by norm_num, hinv, ?_, finrank_perpSub_bot_one, by norm_num⟩
    intro t ht
    rw [id_pcoll t (by simpa using ht)]
  · refine ⟨fun _ => (), ⊥, 1, ?_, finrank_perpSub_bot_one, by norm_num, ?_, ?_⟩
    · intro s _ x; rfl
    · intro h
      have h1 := h 1 (by
        intro h1; rw [Submodule.mem_bot] at h1
        exact absurd (congrFun h1 0) (by simp))
      rw [pcoll_const] at h1
      norm_num at h1
    · intro hs
      have h1 : ∀ n, tailProb (fun _ : Vec 1 => ()) 1 n = 1 := by
        intro n
        unfold tailProb
        rw [tailFrom_const]
        exact ind_of_lt (by simp)
      have hfun : tailProb (fun _ : Vec 1 => ()) 1 = fun _ => (1 : ℝ) := funext h1
      rw [hfun] at hs
      have := hs.tendsto_atTop_zero
      exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds this)

end

end HctrB

#print axioms HctrB.lemma4_support
#print axioms HctrB.lemma4_general
#print axioms HctrB.expectedSamples_le
#print axioms HctrB.output_eq
#print axioms HctrB.lemma4
#print axioms HctrB.lemma4_content
#print axioms HctrB.theorem5
#print axioms HctrB.theorem5_content
