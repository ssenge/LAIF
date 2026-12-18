import Mathlib
import MlweConstants
import U11Q_Prob

/-!
# The decoder invariant and the correctness probability (Lemma 21.8, slot version)

A decoder state is a family of `S` slot vectors in a normed space `F`; the slot norm of the `j`-th
slot is the norm of `F` and `tn v = max_j ‖v j‖` is the maximum over the slots.  A stage replaces
the state `ξ` by `ξ + d_i (2/Θ'_j) A'_j` in slot `j` when `Θ'_j > 0`, where `(Θ'_j, A'_j)` are the
estimates of the stage, and `d_i = d₀ / 4^i`.
-/

noncomputable section
open Finset Classical

namespace U11Q

variable {S : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The maximum slot norm `|||v|||`. -/
def tn [NeZero S] (v : Fin S → F) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (fun j => ‖v j‖)

/-- The Euclidean norm of a state whose slot `j` has squared norm `S ‖v j‖²`-normalised weight:
`‖v‖² = (1/S) ∑_j ‖v j‖²`. -/
def en (v : Fin S → F) : ℝ := Real.sqrt ((∑ j, ‖v j‖ ^ 2) / S)

lemma norm_le_tn [NeZero S] (v : Fin S → F) (j : Fin S) : ‖v j‖ ≤ tn v :=
  Finset.le_sup' (fun j => ‖v j‖) (Finset.mem_univ j)

lemma tn_le_iff [NeZero S] (v : Fin S → F) {d : ℝ} : tn v ≤ d ↔ ∀ j, ‖v j‖ ≤ d := by
  unfold tn; rw [Finset.sup'_le_iff]; simp

lemma lt_tn_iff [NeZero S] (v : Fin S → F) {d : ℝ} : d < tn v ↔ ∃ j, d < ‖v j‖ := by
  unfold tn; rw [Finset.lt_sup'_iff]; simp

lemma tn_nonneg [NeZero S] (v : Fin S → F) : 0 ≤ tn v := by
  obtain ⟨j⟩ : Nonempty (Fin S) := Finset.univ_nonempty_iff.1 Finset.univ_nonempty
  exact (norm_nonneg _).trans (norm_le_tn v j)

/-- The Euclidean norm is at most the maximum slot norm: `‖e‖ ≤ |||e|||`. -/
lemma en_le_tn [NeZero S] (v : Fin S → F) : en v ≤ tn v := by
  unfold en
  have hS : (0 : ℝ) < S := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne S)
  apply Real.sqrt_le_iff.2
  refine ⟨tn_nonneg v, ?_⟩
  rw [div_le_iff₀ hS]
  calc ∑ j, ‖v j‖ ^ 2 ≤ ∑ _j : Fin S, tn v ^ 2 :=
        Finset.sum_le_sum (fun j _ => pow_le_pow_left₀ (norm_nonneg _) (norm_le_tn v j) 2)
    _ = tn v ^ 2 * S := by simp [mul_comm]

/-- The widths `d_i = d₀ / 4^i`. -/
def dd (d0 : ℝ) (i : ℕ) : ℝ := d0 / 4 ^ i

lemma dd_succ (d0 : ℝ) (i : ℕ) : dd d0 (i + 1) = dd d0 i / 4 := by
  unfold dd; rw [pow_succ]; field_simp

lemma dd_pos {d0 : ℝ} (h : 0 < d0) (i : ℕ) : 0 < dd d0 i := by unfold dd; positivity

/-- The states `ξ_i` of a run with the estimates `th i j = Θ'` and `A i j = A'`. -/
def xiSeq (d0 : ℝ) (th : ℕ → Fin S → ℝ) (A : ℕ → Fin S → F) : ℕ → (Fin S → F)
  | 0 => 0
  | i + 1 => fun j => if 0 < th i j then
      xiSeq d0 th A i j + dd d0 i • ((2 / th i j) • A i j) else xiSeq d0 th A i j

/-- The rescaled offset `ū = (e - ξ_i) / d_i`. -/
def ubar (d0 : ℝ) (e ξ : Fin S → F) (i : ℕ) : Fin S → F := (dd d0 i)⁻¹ • (e - ξ)

/-- A slot segment `(i, j, ū)` is decodable: `Θ ≥ 0.4 θ₀` and `|(2/Θ) A - ū_j| ≤ 1/8`, where
`Θ = Θs i j ū` and `A = As i j ū` are the invariants of the segment. -/
def Dec (θ0 : ℝ) (Θs : ℕ → Fin S → (Fin S → F) → ℝ) (As : ℕ → Fin S → (Fin S → F) → F)
    (i : ℕ) (j : Fin S) (u : Fin S → F) : Prop :=
  0.4 * θ0 ≤ Θs i j u ∧ ‖(2 / Θs i j u) • As i j u - u j‖ ≤ 1 / 8

/-- The estimates of slot `j` at stage `i` lie within `θ₀/400` of the invariants of the segment
`(i, j, (e - ξ_i)/d_i)`. -/
def Close (θ0 d0 : ℝ) (Θs : ℕ → Fin S → (Fin S → F) → ℝ) (As : ℕ → Fin S → (Fin S → F) → F)
    (e : Fin S → F) (th : ℕ → Fin S → ℝ) (A : ℕ → Fin S → F) (i : ℕ) (j : Fin S) : Prop :=
  |th i j - Θs i j (ubar d0 e (xiSeq d0 th A i) i)| ≤ θ0 / 400 ∧
  ‖A i j - As i j (ubar d0 e (xiSeq d0 th A i) i)‖ ≤ θ0 / 400

/-- Outcome (i) of the correctness lemma: the output is `e`.  The output is the function `dec` of the
final state. -/
def CaseI (d0 : ℝ) (I : ℕ) (dec : (Fin S → F) → (Fin S → F)) (e : Fin S → F)
    (th : ℕ → Fin S → ℝ) (A : ℕ → Fin S → F) : Prop :=
  dec (xiSeq d0 th A I) = e

/-- Outcome (ii): for the least stage `i` whose new error exceeds `d_{i+1}`, a slot of exceeding
error has a segment that is not decodable. -/
def CaseII [NeZero S] (θ0 d0 : ℝ) (I : ℕ) (Θs : ℕ → Fin S → (Fin S → F) → ℝ)
    (As : ℕ → Fin S → (Fin S → F) → F) (e : Fin S → F) (th : ℕ → Fin S → ℝ)
    (A : ℕ → Fin S → F) : Prop :=
  ∃ i < I, tn (e - xiSeq d0 th A i) ≤ dd d0 i ∧ dd d0 (i + 1) < tn (e - xiSeq d0 th A (i + 1)) ∧
    (∀ i' < i, tn (e - xiSeq d0 th A (i' + 1)) ≤ dd d0 (i' + 1)) ∧
    ∃ j, dd d0 (i + 1) < ‖(e - xiSeq d0 th A (i + 1)) j‖ ∧
      ¬ Dec θ0 Θs As i j (ubar d0 e (xiSeq d0 th A i) i)

/-- One stage: if the segment of slot `j` is decodable and the estimates are close, the slot
error shrinks below `d_{i+1}`. -/
lemma stage_step [NeZero S] {θ0 d0 : ℝ} (hθ0 : 0 < θ0) (hd0 : 0 < d0)
    {Θs : ℕ → Fin S → (Fin S → F) → ℝ} {As : ℕ → Fin S → (Fin S → F) → F}
    {e : Fin S → F} {th : ℕ → Fin S → ℝ} {A : ℕ → Fin S → F} {i : ℕ} {j : Fin S}
    (hi : tn (e - xiSeq d0 th A i) ≤ dd d0 i) (hc : Close θ0 d0 Θs As e th A i j)
    (hdec : Dec θ0 Θs As i j (ubar d0 e (xiSeq d0 th A i) i)) :
    ‖(e - xiSeq d0 th A (i + 1)) j‖ < dd d0 (i + 1) := by
  set ξ := xiSeq d0 th A i with hξ
  set u := ubar d0 e ξ i with hu
  have hdi : 0 < dd d0 i := dd_pos hd0 i
  have huj : ‖u j‖ ≤ 1 := by
    have : u j = (dd d0 i)⁻¹ • (e j - ξ j) := by simp [hu, ubar]
    rw [this, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hdi.le)]
    have h1 : ‖e j - ξ j‖ ≤ dd d0 i := by
      have := (tn_le_iff (e - ξ)).1 hi j; simpa using this
    calc (dd d0 i)⁻¹ * ‖e j - ξ j‖ ≤ (dd d0 i)⁻¹ * dd d0 i :=
          mul_le_mul_of_nonneg_left h1 (inv_nonneg.2 hdi.le)
      _ = 1 := inv_mul_cancel₀ hdi.ne'
  obtain ⟨hΘ, hdj⟩ := hdec
  obtain ⟨h1, h2⟩ := hc
  obtain ⟨hpos, -, hlt⟩ := MlweConstants.decode_5a (E := F) (A := As i j u) (A' := A i j)
    (u := u j) hθ0 hΘ h1 h2 hdj huj
  have hx : xiSeq d0 th A (i + 1) j = ξ j + dd d0 i • ((2 / th i j) • A i j) := by
    simp [xiSeq, hξ, hpos]
  have hv : (e - xiSeq d0 th A (i + 1)) j = dd d0 i • (u j - (2 / th i j) • A i j) := by
    rw [Pi.sub_apply, hx]
    have : u j = (dd d0 i)⁻¹ • (e j - ξ j) := by simp [hu, ubar]
    rw [this, smul_sub, smul_smul, smul_smul, mul_inv_cancel₀ hdi.ne', one_smul]
    abel
  rw [hv, norm_smul, Real.norm_of_nonneg hdi.le, dd_succ, norm_sub_rev]
  have := mul_lt_mul_of_pos_left hlt hdi
  linarith

/-- The deterministic part of the correctness lemma: if no stage estimate is far from its segment
(for a stage whose offset satisfies the invariant), then (i) or (ii) holds.  `hB` is the rounding
property of the final step. -/
lemma invariant_det [NeZero S] {θ0 d0 : ℝ} (hθ0 : 0 < θ0) (hd0 : 0 < d0) {I : ℕ}
    {Θs : ℕ → Fin S → (Fin S → F) → ℝ} {As : ℕ → Fin S → (Fin S → F) → F}
    {e : Fin S → F} (he : tn e ≤ d0) {th : ℕ → Fin S → ℝ} {A : ℕ → Fin S → F}
    {dec : (Fin S → F) → (Fin S → F)} {B : ℝ}
    (hround : ∀ x, en (e - x) < 1 / (2 * B) → dec x = e) (hI : dd d0 I < 1 / (2 * B))
    (hgood : ∀ i < I, tn (e - xiSeq d0 th A i) ≤ dd d0 i → ∀ j, Close θ0 d0 Θs As e th A i j) :
    CaseI d0 I dec e th A ∨ CaseII θ0 d0 I Θs As e th A := by
  classical
  by_cases hall : ∀ i ≤ I, tn (e - xiSeq d0 th A i) ≤ dd d0 i
  · left
    apply hround
    exact lt_of_le_of_lt ((en_le_tn _).trans (hall I le_rfl)) hI
  · right
    push_neg at hall
    have hex : ∃ m, m ≤ I ∧ dd d0 m < tn (e - xiSeq d0 th A m) := by
      obtain ⟨m, hm, h⟩ := hall; exact ⟨m, hm, h⟩
    let m := Nat.find hex
    have hm : m ≤ I ∧ dd d0 m < tn (e - xiSeq d0 th A m) := Nat.find_spec hex
    have hmin : ∀ i < m, ¬ (i ≤ I ∧ dd d0 i < tn (e - xiSeq d0 th A i)) := fun i hi => Nat.find_min hex hi
    have hm0 : m ≠ 0 := by
      intro h0
      have := hm.2
      rw [h0] at this
      simp [xiSeq, dd] at this
      linarith
    obtain ⟨i, hi⟩ : ∃ i, m = i + 1 := Nat.exists_eq_succ_of_ne_zero hm0
    have hiI : i < I := by have := hm.1; omega
    have hle : ∀ i' < i + 1, tn (e - xiSeq d0 th A i') ≤ dd d0 i' := by
      intro i' hi'
      have := hmin i' (by omega)
      push_neg at this
      exact this (by omega)
    have hlt : dd d0 (i + 1) < tn (e - xiSeq d0 th A (i + 1)) := by
      have := hm.2; rwa [hi] at this
    obtain ⟨j, hj⟩ := (lt_tn_iff _).1 hlt
    refine ⟨i, hiI, hle i (by omega), hlt, fun i' hi' => hle (i' + 1) (by omega), j, hj, ?_⟩
    intro hdec
    have := stage_step hθ0 hd0 (hle i (by omega)) (hgood i hiI (hle i (by omega)) j) hdec
    linarith


/-! ### Probability of a bad stage -/

section ProbPart
variable {Ω : Type*} [Fintype Ω]

/-- The states of the run `ω`. -/
def xiO (d0 : ℝ) (th : ℕ → Fin S → Ω → ℝ) (A : ℕ → Fin S → Ω → F) (ω : Ω) : ℕ → Fin S → F :=
  xiSeq d0 (fun i j => th i j ω) (fun i j => A i j ω)

/-- Slot `j` of stage `i` is close in the run `ω`. -/
def CloseO (θ0 d0 : ℝ) (Θs : ℕ → Fin S → (Fin S → F) → ℝ) (As : ℕ → Fin S → (Fin S → F) → F)
    (e : Fin S → F) (th : ℕ → Fin S → Ω → ℝ) (A : ℕ → Fin S → Ω → F) (ω : Ω) (i : ℕ)
    (j : Fin S) : Prop :=
  Close θ0 d0 Θs As e (fun i j => th i j ω) (fun i j => A i j ω) i j

/-- Median of means ([1, Lemma 21.5], with the independence of the random choices of a
stage from the earlier ones): given the state `ξ_i = x` with `|||e - x||| ≤ d_i`, the estimates of
stage `i` are within `θ₀/400` of the invariants of the segments, except with conditional
probability `p`, i.e. `P(ξ_i = x, some slot far) ≤ p P(ξ_i = x)`. -/
def MoMFail [NeZero S] (w : Ω → ℝ) (θ0 d0 p : ℝ) (Θs : ℕ → Fin S → (Fin S → F) → ℝ)
    (As : ℕ → Fin S → (Fin S → F) → F) (e : Fin S → F) (th : ℕ → Fin S → Ω → ℝ)
    (A : ℕ → Fin S → Ω → F) (I : ℕ) : Prop :=
  ∀ i < I, ∀ x : Fin S → F, tn (e - x) ≤ dd d0 i →
    prob w (fun ω => xiO d0 th A ω i = x ∧ ∃ j, ¬ CloseO θ0 d0 Θs As e th A ω i j)
      ≤ p * prob w (fun ω => xiO d0 th A ω i = x)

/-- The same hypothesis per slot: each single slot estimate fails with conditional probability
`p'`. -/
def MoMFailSlot [NeZero S] (w : Ω → ℝ) (θ0 d0 p' : ℝ) (Θs : ℕ → Fin S → (Fin S → F) → ℝ)
    (As : ℕ → Fin S → (Fin S → F) → F) (e : Fin S → F) (th : ℕ → Fin S → Ω → ℝ)
    (A : ℕ → Fin S → Ω → F) (I : ℕ) : Prop :=
  ∀ i < I, ∀ j, ∀ x : Fin S → F, tn (e - x) ≤ dd d0 i →
    prob w (fun ω => xiO d0 th A ω i = x ∧ ¬ CloseO θ0 d0 Θs As e th A ω i j)
      ≤ p' * prob w (fun ω => xiO d0 th A ω i = x)

lemma fiber_prob (w : Ω → ℝ) (g : Ω → Fin S → F) (x : Fin S → F) (P : Ω → Prop) :
    ∑ ω ∈ Finset.univ.filter (fun ω => g ω = x), w ω * ind (P ω)
      = prob w (fun ω => g ω = x ∧ P ω) := by
  classical
  unfold prob
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl (fun ω _ => ?_)
  by_cases h : g ω = x
  · simp [h, ind_and, ind]
  · simp [h, ind]

/-- Total weight of the fibres. -/
lemma sum_fiber (w : Ω → ℝ) (g : Ω → Fin S → F) (f : Ω → ℝ) :
    ∑ x ∈ Finset.univ.image g, ∑ ω ∈ Finset.univ.filter (fun ω => g ω = x), f ω
      = ∑ ω, f ω := by
  classical
  exact Finset.sum_fiberwise_of_maps_to (fun ω _ => Finset.mem_image_of_mem g (Finset.mem_univ ω)) f

/-- The probability that stage `i` starts within the invariant and has a far estimate is at
most `p`. -/
lemma prob_bad_stage [NeZero S] {w : Ω → ℝ} (hw : ∀ ω, 0 ≤ w ω) (hw1 : ∑ ω, w ω = 1)
    {θ0 d0 p : ℝ} (hp : 0 ≤ p) {Θs : ℕ → Fin S → (Fin S → F) → ℝ}
    {As : ℕ → Fin S → (Fin S → F) → F} {e : Fin S → F} {th : ℕ → Fin S → Ω → ℝ}
    {A : ℕ → Fin S → Ω → F} {I : ℕ} (hM : MoMFail w θ0 d0 p Θs As e th A I) {i : ℕ} (hi : i < I) :
    prob w (fun ω => tn (e - xiO d0 th A ω i) ≤ dd d0 i ∧
      ∃ j, ¬ CloseO θ0 d0 Θs As e th A ω i j) ≤ p := by
  classical
  set g : Ω → Fin S → F := fun ω => xiO d0 th A ω i with hg
  set Bad : Ω → Prop := fun ω => tn (e - g ω) ≤ dd d0 i ∧ ∃ j, ¬ CloseO θ0 d0 Θs As e th A ω i j
    with hBad
  have h1 : prob w Bad = ∑ x ∈ Finset.univ.image g,
      ∑ ω ∈ Finset.univ.filter (fun ω => g ω = x), w ω * ind (Bad ω) := by
    rw [sum_fiber w g (fun ω => w ω * ind (Bad ω))]; rfl
  have h2 : ∀ x ∈ Finset.univ.image g,
      ∑ ω ∈ Finset.univ.filter (fun ω => g ω = x), w ω * ind (Bad ω)
        ≤ p * ∑ ω ∈ Finset.univ.filter (fun ω => g ω = x), w ω := by
    intro x _
    have hfib : ∑ ω ∈ Finset.univ.filter (fun ω => g ω = x), w ω
        = prob w (fun ω => g ω = x) := by
      unfold prob
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl (fun ω _ => ?_)
      by_cases h : g ω = x <;> simp [h, ind]
    rw [hfib]
    by_cases hx : tn (e - x) ≤ dd d0 i
    · have : ∑ ω ∈ Finset.univ.filter (fun ω => g ω = x), w ω * ind (Bad ω)
          = ∑ ω ∈ Finset.univ.filter (fun ω => g ω = x),
              w ω * ind (∃ j, ¬ CloseO θ0 d0 Θs As e th A ω i j) := by
        refine Finset.sum_congr rfl (fun ω hω => ?_)
        have hω' : g ω = x := (Finset.mem_filter.1 hω).2
        have : Bad ω ↔ ∃ j, ¬ CloseO θ0 d0 Θs As e th A ω i j := by
          simp only [hBad, hω', hx, true_and]
        rw [show ind (Bad ω) = ind (∃ j, ¬ CloseO θ0 d0 Θs As e th A ω i j) from by
          unfold ind; simp [this]]
      rw [this, fiber_prob w g x]
      exact hM i hi x hx
    · have : ∑ ω ∈ Finset.univ.filter (fun ω => g ω = x), w ω * ind (Bad ω) = 0 := by
        refine Finset.sum_eq_zero (fun ω hω => ?_)
        have hω' : g ω = x := (Finset.mem_filter.1 hω).2
        have : ¬ Bad ω := fun h => hx (by simpa [hBad, hω'] using h.1)
        simp [ind, this]
      rw [this]
      exact mul_nonneg hp (prob_nonneg hw _)
  calc prob w Bad ≤ ∑ x ∈ Finset.univ.image g, p * ∑ ω ∈ Finset.univ.filter (fun ω => g ω = x), w ω := by
        rw [h1]; exact Finset.sum_le_sum h2
    _ = p * ∑ ω, w ω := by rw [← Finset.mul_sum, sum_fiber w g w]
    _ = p := by rw [hw1, mul_one]

/-- A per-slot hypothesis gives the stage hypothesis with `S p'`. -/
lemma MoMFail_of_slot [NeZero S] {w : Ω → ℝ} (hw : ∀ ω, 0 ≤ w ω) {θ0 d0 p' : ℝ}
    {Θs : ℕ → Fin S → (Fin S → F) → ℝ} {As : ℕ → Fin S → (Fin S → F) → F} {e : Fin S → F}
    {th : ℕ → Fin S → Ω → ℝ} {A : ℕ → Fin S → Ω → F} {I : ℕ}
    (h : MoMFailSlot w θ0 d0 p' Θs As e th A I) :
    MoMFail w θ0 d0 (S * p') Θs As e th A I := by
  intro i hi x hx
  have hU := prob_exists_le hw (Finset.univ : Finset (Fin S))
    (fun j ω => (fun ω => xiO d0 th A ω i = x) ω ∧ ¬ CloseO θ0 d0 Θs As e th A ω i j)
  calc prob w (fun ω => xiO d0 th A ω i = x ∧ ∃ j, ¬ CloseO θ0 d0 Θs As e th A ω i j)
      ≤ prob w (fun ω => ∃ j ∈ (Finset.univ : Finset (Fin S)),
          xiO d0 th A ω i = x ∧ ¬ CloseO θ0 d0 Θs As e th A ω i j) :=
        prob_mono hw (fun ω ⟨h1, j, h2⟩ => ⟨j, Finset.mem_univ j, h1, h2⟩)
    _ ≤ ∑ j : Fin S, prob w (fun ω => xiO d0 th A ω i = x ∧ ¬ CloseO θ0 d0 Θs As e th A ω i j) := hU
    _ ≤ ∑ _j : Fin S, p' * prob w (fun ω => xiO d0 th A ω i = x) :=
        Finset.sum_le_sum (fun j _ => h i hi j x hx)
    _ = S * p' * prob w (fun ω => xiO d0 th A ω i = x) := by simp [mul_assoc]

/-- **Lemma 21.8 (correctness of the decoder), slot version.**  Let `|||e||| ≤ d₀`.  Outside an
event of probability at most `I p`, the output is `e` or, for the least stage `i` with
`|||e - ξ_{i+1}||| > d_{i+1}`, a slot segment of the stage is not decodable.  Since the estimates
of a stage form one vector (the medians of means of all slots together fail with probability
`p`), the factor is `I p`; with independent medians of means per slot, each failing with `p'`, the
factor is `I S p'` (`lemma21_8_slot`). -/
theorem lemma21_8 [NeZero S] {w : Ω → ℝ} (hw : ∀ ω, 0 ≤ w ω) (hw1 : ∑ ω, w ω = 1)
    {θ0 d0 p B : ℝ} (hθ0 : 0 < θ0) (hd0 : 0 < d0) (hp : 0 ≤ p) {I : ℕ}
    {Θs : ℕ → Fin S → (Fin S → F) → ℝ} {As : ℕ → Fin S → (Fin S → F) → F}
    {e : Fin S → F} (he : tn e ≤ d0) {th : ℕ → Fin S → Ω → ℝ} {A : ℕ → Fin S → Ω → F}
    {dec : (Fin S → F) → (Fin S → F)}
    (hround : ∀ x, en (e - x) < 1 / (2 * B) → dec x = e) (hI : dd d0 I < 1 / (2 * B))
    (hM : MoMFail w θ0 d0 p Θs As e th A I) :
    prob w (fun ω => ¬ (CaseI d0 I dec e (fun i j => th i j ω) (fun i j => A i j ω) ∨
      CaseII θ0 d0 I Θs As e (fun i j => th i j ω) (fun i j => A i j ω))) ≤ I * p := by
  have hsub : ∀ ω, ¬ (CaseI d0 I dec e (fun i j => th i j ω) (fun i j => A i j ω) ∨
      CaseII θ0 d0 I Θs As e (fun i j => th i j ω) (fun i j => A i j ω)) →
      ∃ i ∈ Finset.range I, tn (e - xiO d0 th A ω i) ≤ dd d0 i ∧
        ∃ j, ¬ CloseO θ0 d0 Θs As e th A ω i j := by
    intro ω hω
    by_contra hcon
    apply hω
    refine invariant_det hθ0 hd0 he hround hI ?_
    intro i hi hle j
    by_contra hnc
    exact hcon ⟨i, Finset.mem_range.2 hi, hle, j, hnc⟩
  calc _ ≤ prob w (fun ω => ∃ i ∈ Finset.range I, tn (e - xiO d0 th A ω i) ≤ dd d0 i ∧
          ∃ j, ¬ CloseO θ0 d0 Θs As e th A ω i j) := prob_mono hw hsub
    _ ≤ ∑ i ∈ Finset.range I, prob w (fun ω => tn (e - xiO d0 th A ω i) ≤ dd d0 i ∧
          ∃ j, ¬ CloseO θ0 d0 Θs As e th A ω i j) :=
        prob_exists_le hw _ (fun i ω => tn (e - xiO d0 th A ω i) ≤ dd d0 i ∧
          ∃ j, ¬ CloseO θ0 d0 Θs As e th A ω i j)
    _ ≤ ∑ _i ∈ Finset.range I, p :=
        Finset.sum_le_sum (fun i hi => prob_bad_stage hw hw1 hp hM (Finset.mem_range.1 hi))
    _ = I * p := by simp

/-- Lemma 21.8 with independent medians of means per slot, each failing with probability `p'`:
the bound is `I S p'`. -/
theorem lemma21_8_slot [NeZero S] {w : Ω → ℝ} (hw : ∀ ω, 0 ≤ w ω) (hw1 : ∑ ω, w ω = 1)
    {θ0 d0 p' B : ℝ} (hθ0 : 0 < θ0) (hd0 : 0 < d0) (hp : 0 ≤ p') {I : ℕ}
    {Θs : ℕ → Fin S → (Fin S → F) → ℝ} {As : ℕ → Fin S → (Fin S → F) → F}
    {e : Fin S → F} (he : tn e ≤ d0) {th : ℕ → Fin S → Ω → ℝ} {A : ℕ → Fin S → Ω → F}
    {dec : (Fin S → F) → (Fin S → F)}
    (hround : ∀ x, en (e - x) < 1 / (2 * B) → dec x = e) (hI : dd d0 I < 1 / (2 * B))
    (hM : MoMFailSlot w θ0 d0 p' Θs As e th A I) :
    prob w (fun ω => ¬ (CaseI d0 I dec e (fun i j => th i j ω) (fun i j => A i j ω) ∨
      CaseII θ0 d0 I Θs As e (fun i j => th i j ω) (fun i j => A i j ω))) ≤ I * (S * p') :=
  lemma21_8 hw hw1 hθ0 hd0 (mul_nonneg (Nat.cast_nonneg S) hp) he hround hI (MoMFail_of_slot hw hM)

end ProbPart

end U11Q
