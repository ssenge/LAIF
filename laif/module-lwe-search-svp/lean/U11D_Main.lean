import Mathlib
import MlweConstants
import MlweB

/-!
# Decoder invariant: the stage induction in a finite slot model

There are `m = N/2` slots.  A vector is a family `v : Fin m → E` of slot components, `|v|_j = ‖v j‖`
is the slot norm and `|||v||| = max_j |v|_j`.  In stage `i` the decoder holds `ξ_i` and the slot
segments use the offset `u_i = (e - ξ_i)/d_i`, with `d_{i+1} = d_i/4`.  A slot segment with data
`(Θ, A, u)` is decodable if `Θ ≥ 0.4 θ₀` and `‖(2/Θ) A - u‖ ≤ 1/8`.  If the estimates `Θ'`, `A'`
of a decodable slot segment are within `θ₀/400` of `Θ`, `A`, the update
`ξ_{i+1} = ξ_i + d_i (2/Θ') A'` gives `‖e - ξ_{i+1}‖_j < d_i/4` (`decode_5a`).

Main results: `decoder_invariant` (for every number of stages), `decoder_all_decodable`,
`decoder_final`, `norm_le_tnorm`, `width_eq`, `stages_exist`, and the instance and failing case
`decoder_example`, `decoder_accuracy_fails`.
-/

namespace U11D

open Finset

section Model

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {m : ℕ} [NeZero m]

/-- The norm `|||v||| = max_j |v|_j` over the `m = N/2` slots. -/
noncomputable def tnorm (v : Fin m → E) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (fun j => ‖v j‖)

lemma le_tnorm (v : Fin m → E) (j : Fin m) : ‖v j‖ ≤ tnorm v :=
  Finset.le_sup' (fun j => ‖v j‖) (Finset.mem_univ j)

lemma tnorm_le_iff (v : Fin m → E) (d : ℝ) : tnorm v ≤ d ↔ ∀ j, ‖v j‖ ≤ d := by
  unfold tnorm
  rw [Finset.sup'_le_iff]
  simp

lemma tnorm_lt_iff (v : Fin m → E) (d : ℝ) : tnorm v < d ↔ ∀ j, ‖v j‖ < d := by
  unfold tnorm
  rw [Finset.sup'_lt_iff]
  simp

/-- The stage widths `d_i = d_0 / 4^i`. -/
noncomputable def dd (d0 : ℝ) (i : ℕ) : ℝ := d0 / 4 ^ i

lemma dd_succ (d0 : ℝ) (i : ℕ) : dd d0 (i + 1) = dd d0 i / 4 := by
  unfold dd; rw [pow_succ]; field_simp

lemma dd_pos {d0 : ℝ} (h : 0 < d0) (i : ℕ) : 0 < dd d0 i := by unfold dd; positivity

/-- A slot segment with data `(Θ, A)` and offset `u` is decodable (step 5). -/
def Dec (θ0 Θ : ℝ) (A u : E) : Prop :=
  0.4 * θ0 ≤ Θ ∧ ‖(2 / Θ) • A - u‖ ≤ 1 / 8

/-- The update `ξ + d (2/Θ') A'` of the decoder in one stage, slot by slot. -/
noncomputable def step (d : ℝ) (Θ' : Fin m → ℝ) (A' : Fin m → E) (ξ : Fin m → E) : Fin m → E :=
  fun j => ξ j + (d * (2 / Θ' j)) • A' j

/-- The decoder state after `i` stages, from `ξ_0`, with estimates `Θ' i j`, `A' i j`. -/
noncomputable def xi (d0 : ℝ) (ξ0 : Fin m → E) (Θ' : ℕ → Fin m → ℝ) (A' : ℕ → Fin m → E) :
    ℕ → Fin m → E
  | 0 => ξ0
  | i + 1 => step (dd d0 i) (Θ' i) (A' i) (xi d0 ξ0 Θ' A' i)

/-- The offset of the slot segments of stage `i`: `u_i = (e - ξ_i)/d_i`. -/
noncomputable def offset (d0 : ℝ) (e ξ : Fin m → E) (i : ℕ) (j : Fin m) : E :=
  (dd d0 i)⁻¹ • (e j - ξ j)

/-- Decodability of the slot segment `(i, j)`: data `Θ i j`, `A i j`, offset `u_i`. -/
def SegDec (θ0 d0 : ℝ) (e ξ0 : Fin m → E) (Θ' : ℕ → Fin m → ℝ) (A' : ℕ → Fin m → E)
    (Θ : ℕ → Fin m → ℝ) (A : ℕ → Fin m → E) (i : ℕ) (j : Fin m) : Prop :=
  Dec θ0 (Θ i j) (A i j) (offset d0 e (xi d0 ξ0 Θ' A' i) i j)

/-- The good event of the estimates: on a decodable slot segment, `Θ'` and `A'` are within
`θ₀/400` of `Θ` and `A`. -/
def EstGood (θ0 d0 : ℝ) (e ξ0 : Fin m → E) (Θ' : ℕ → Fin m → ℝ) (A' : ℕ → Fin m → E)
    (Θ : ℕ → Fin m → ℝ) (A : ℕ → Fin m → E) (acc : ℝ) : Prop :=
  ∀ i j, SegDec θ0 d0 e ξ0 Θ' A' Θ A i j →
    |Θ' i j - Θ i j| ≤ acc ∧ ‖A' i j - A i j‖ ≤ acc

/-- The error after one update, in terms of the offset. -/
lemma err_step {d : ℝ} (hd : d ≠ 0) (Θ' : Fin m → ℝ) (A' : Fin m → E) (e ξ : Fin m → E)
    (j : Fin m) :
    e j - step d Θ' A' ξ j = -(d • ((2 / Θ' j) • A' j - (d⁻¹ • (e j - ξ j)))) := by
  simp only [step, smul_sub, smul_smul, smul_inv_smul₀ hd]
  rw [mul_comm d (2 / Θ' j)]
  abel

/-- One slot of one stage: if the error is within `d` and the segment is decodable with accurate
estimates, then the new error of the slot is below `d/4`. -/
lemma slot_contract {θ0 d : ℝ} (hθ0 : 0 < θ0) (hd : 0 < d) {Θ Θ' : ℝ} {A A' : E} {e ξ : E}
    (hinv : ‖e - ξ‖ ≤ d) (hdec : Dec θ0 Θ A (d⁻¹ • (e - ξ)))
    (hΘ' : |Θ' - Θ| ≤ θ0 / 400) (hA' : ‖A' - A‖ ≤ θ0 / 400) :
    ‖e - (ξ + (d * (2 / Θ')) • A')‖ < d / 4 := by
  have hu : ‖d⁻¹ • (e - ξ)‖ ≤ 1 := by
    rw [norm_smul, norm_inv, Real.norm_of_nonneg hd.le]
    rw [inv_mul_le_iff₀ hd]; linarith
  obtain ⟨_, _, h3⟩ := MlweConstants.decode_5a hθ0 hdec.1 hΘ' hA' hdec.2 hu
  have : e - (ξ + (d * (2 / Θ')) • A') = -(d • ((2 / Θ') • A' - (d⁻¹ • (e - ξ)))) := by
    simp only [smul_sub, smul_smul, smul_inv_smul₀ hd.ne']
    rw [mul_comm d (2 / Θ')]; abel
  rw [this, norm_neg, norm_smul, Real.norm_of_nonneg hd.le]
  nlinarith


/-- The invariant of the decoder, for every number `I` of stages: from `|||e - ξ_0||| ≤ d_0`, either
`|||e - ξ_I||| ≤ d_I`, or some stage `i < I` has a slot `j` with `|e - ξ_{i+1}|_j > d_{i+1}`, and
then the slot segment `(σ_0, u_i = (e - ξ_i)/d_i, j)` is not decodable. -/
theorem decoder_invariant {θ0 d0 : ℝ} {e ξ0 : Fin m → E} {Θ' : ℕ → Fin m → ℝ}
    {A' : ℕ → Fin m → E} {Θ : ℕ → Fin m → ℝ} {A : ℕ → Fin m → E}
    (hθ0 : 0 < θ0) (hd0 : 0 < d0)
    (hest : EstGood θ0 d0 e ξ0 Θ' A' Θ A (θ0 / 400))
    (h0 : tnorm (e - ξ0) ≤ d0) (I : ℕ) :
    tnorm (e - xi d0 ξ0 Θ' A' I) ≤ dd d0 I ∨
      ∃ i < I, ∃ j, ¬ SegDec θ0 d0 e ξ0 Θ' A' Θ A i j ∧
        dd d0 (i + 1) < ‖e j - xi d0 ξ0 Θ' A' (i + 1) j‖ := by
  induction I with
  | zero => left; simpa [xi, dd] using h0
  | succ I ih =>
    rcases ih with h | ⟨i, hi, hj⟩
    · by_cases hall : ∀ j, ‖e j - xi d0 ξ0 Θ' A' (I + 1) j‖ ≤ dd d0 (I + 1)
      · left; rw [tnorm_le_iff]; simpa using hall
      · right
        push_neg at hall
        obtain ⟨j, hj⟩ := hall
        refine ⟨I, Nat.lt_succ_self I, j, ?_, hj⟩
        intro hdec
        obtain ⟨h1, h2⟩ := hest I j hdec
        have hinv : ‖e j - xi d0 ξ0 Θ' A' I j‖ ≤ dd d0 I := by
          have := (tnorm_le_iff _ _).1 h j
          simpa using this
        have := slot_contract hθ0 (dd_pos hd0 I) hinv hdec h1 h2
        have hx : xi d0 ξ0 Θ' A' (I + 1) j
            = xi d0 ξ0 Θ' A' I j + (dd d0 I * (2 / Θ' I j)) • A' I j := rfl
        rw [← dd_succ] at this
        rw [hx] at hj
        linarith
    · exact Or.inr ⟨i, Nat.lt_succ_of_lt hi, hj⟩

/-- If all slot segments of stages `0, ..., I` are decodable, then
`|||e - ξ_{I+1}||| < d_I/4 = d_{I+1}`. -/
theorem decoder_all_decodable {θ0 d0 : ℝ} {e ξ0 : Fin m → E} {Θ' : ℕ → Fin m → ℝ}
    {A' : ℕ → Fin m → E} {Θ : ℕ → Fin m → ℝ} {A : ℕ → Fin m → E}
    (hθ0 : 0 < θ0) (hd0 : 0 < d0)
    (hest : EstGood θ0 d0 e ξ0 Θ' A' Θ A (θ0 / 400))
    (h0 : tnorm (e - ξ0) ≤ d0) (I : ℕ)
    (hdec : ∀ i < I + 1, ∀ j, SegDec θ0 d0 e ξ0 Θ' A' Θ A i j) :
    tnorm (e - xi d0 ξ0 Θ' A' (I + 1)) < dd d0 (I + 1) := by
  have hI : tnorm (e - xi d0 ξ0 Θ' A' I) ≤ dd d0 I := by
    rcases decoder_invariant hθ0 hd0 hest h0 I with h | ⟨i, hi, j, hn, _⟩
    · exact h
    · exact absurd (hdec i (by omega) j) hn
  rw [tnorm_lt_iff]
  intro j
  obtain ⟨h1, h2⟩ := hest I j (hdec I (Nat.lt_succ_self I) j)
  have hinv : ‖e j - xi d0 ξ0 Θ' A' I j‖ ≤ dd d0 I := by
    simpa using (tnorm_le_iff _ _).1 hI j
  have := slot_contract hθ0 (dd_pos hd0 I) hinv (hdec I (Nat.lt_succ_self I) j) h1 h2
  have hx : xi d0 ξ0 Θ' A' (I + 1) j
      = xi d0 ξ0 Θ' A' I j + (dd d0 I * (2 / Θ' I j)) • A' I j := rfl
  rw [dd_succ]
  simpa [hx] using this

/-- The Euclidean norm from the slot norms: `‖v‖² = ∑_j ‖P_j v‖²` with `|v|_j² = m ‖P_j v‖²`,
so `‖P_j v‖ = |v|_j / √m`. -/
noncomputable def eucl (v : Fin m → E) : ℝ :=
  √(∑ j, (‖v j‖ / √(m : ℝ)) ^ 2)

/-- `|v|_j² = m ‖P_j v‖²`. -/
lemma slot_sq (v : Fin m → E) (j : Fin m) :
    ‖v j‖ ^ 2 = (m : ℝ) * (‖v j‖ / √(m : ℝ)) ^ 2 := by
  have hm : (0 : ℝ) < m := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne m)
  rw [div_pow, Real.sq_sqrt hm.le]
  field_simp

/-- `‖v‖ ≤ |||v|||`. -/
theorem norm_le_tnorm (v : Fin m → E) : eucl v ≤ tnorm v := by
  have hm : (0 : ℝ) < m := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne m)
  have h0 : 0 ≤ tnorm v := (norm_nonneg _).trans (le_tnorm v ⟨0, Nat.pos_of_ne_zero (NeZero.ne m)⟩)
  unfold eucl
  rw [Real.sqrt_le_left h0]
  calc ∑ j, (‖v j‖ / √(m : ℝ)) ^ 2 ≤ ∑ _j : Fin m, (tnorm v / √(m : ℝ)) ^ 2 := by
        apply Finset.sum_le_sum
        intro j _
        gcongr
        exact le_tnorm v j
    _ = tnorm v ^ 2 := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, div_pow,
          Real.sq_sqrt hm.le]
        field_simp

/-- Final bound: on the invariant, `‖e - ξ_I‖ ≤ |||e - ξ_I||| ≤ d_I`; otherwise a slot segment
of some stage is not decodable. -/
theorem decoder_final {θ0 d0 : ℝ} {e ξ0 : Fin m → E} {Θ' : ℕ → Fin m → ℝ}
    {A' : ℕ → Fin m → E} {Θ : ℕ → Fin m → ℝ} {A : ℕ → Fin m → E}
    (hθ0 : 0 < θ0) (hd0 : 0 < d0)
    (hest : EstGood θ0 d0 e ξ0 Θ' A' Θ A (θ0 / 400))
    (h0 : tnorm (e - ξ0) ≤ d0) (I : ℕ) :
    eucl (e - xi d0 ξ0 Θ' A' I) ≤ dd d0 I ∨
      ∃ i < I, ∃ j, ¬ SegDec θ0 d0 e ξ0 Θ' A' Θ A i j := by
  rcases decoder_invariant hθ0 hd0 hest h0 I with h | ⟨i, hi, j, hn, _⟩
  · exact Or.inl ((norm_le_tnorm _).trans h)
  · exact Or.inr ⟨i, hi, j, hn⟩

end Model

/-! ### Width and number of stages -/

/-- The error width `s(ϱ) = d_0 / (C₁ n^{1/2} κ)`. -/
noncomputable def width (d0 C1 n κ : ℝ) : ℝ := d0 / (C1 * √n * κ)

/-- With `d_0 = α / (√2 ϱ)`, the width `s(ϱ)` is the inverse of `1/s(ϱ) = √2 C₁ n^{1/2} κ ϱ / α`. -/
theorem width_eq {C1 n κ α ρ : ℝ} (hC1 : 0 < C1) (hn : 0 < n) (hκ : 0 < κ) (hα : 0 < α)
    (hρ : 0 < ρ) :
    width (α / (√2 * ρ)) C1 n κ = 1 / MlweB.invS C1 n κ α ρ := by
  unfold width MlweB.invS
  have h2 : 0 < √2 := by positivity
  have hs : 0 < √n := Real.sqrt_pos.2 hn
  field_simp

/-- Number of stages: if `d_0/t ≤ 4^I` then `d_I ≤ t`; such an `I` exists. -/
theorem stages_bound {d0 t : ℝ} (ht : 0 < t) {I : ℕ} (h : d0 / t ≤ 4 ^ I) : dd d0 I ≤ t := by
  unfold dd
  rw [div_le_iff₀ (by positivity)]
  rw [div_le_iff₀ ht] at h
  linarith

theorem stages_exist (d0 t : ℝ) (ht : 0 < t) : ∃ I : ℕ, dd d0 I ≤ t := by
  obtain ⟨I, hI⟩ := pow_unbounded_of_one_lt (d0 / t) (by norm_num : (1 : ℝ) < 4)
  exact ⟨I, stages_bound ht hI.le⟩

/-! ### Non-vacuity: `N = 2` (one slot), three stages -/

section Example

/-- Data: `e = 1`, `ξ_0 = 0`, `d_0 = θ₀ = 1`, `Θ = 1`, `A_0 = 1/2`, `A_i = 0` for `i ≥ 1`;
estimates equal to the data. -/
noncomputable def exA : ℕ → Fin 1 → ℝ := fun i _ => if i = 0 then 1 / 2 else 0
noncomputable def exΘ : ℕ → Fin 1 → ℝ := fun _ _ => 1
noncomputable def exE : Fin 1 → ℝ := fun _ => 1
noncomputable def exξ0 : Fin 1 → ℝ := fun _ => 0

lemma ex_xi (i : ℕ) (j : Fin 1) : xi 1 exξ0 exΘ exA (i + 1) j = 1 := by
  induction i with
  | zero => simp [xi, step, exΘ, exA, exξ0, dd]
  | succ i ih =>
    have : xi 1 exξ0 exΘ exA (i + 1 + 1) j
        = xi 1 exξ0 exΘ exA (i + 1) j + (dd 1 (i + 1) * (2 / exΘ (i + 1) j)) • exA (i + 1) j := rfl
    rw [this, ih]; simp [exA]

lemma ex_dec (i : ℕ) (j : Fin 1) : SegDec 1 1 exE exξ0 exΘ exA exΘ exA i j := by
  rcases Nat.eq_zero_or_pos i with rfl | hpos
  · simp [SegDec, Dec, offset, xi, dd, exΘ, exA, exE, exξ0]; norm_num
  · obtain ⟨k, rfl⟩ : ∃ k, i = k + 1 := ⟨i - 1, by omega⟩
    have := ex_xi k j
    simp [SegDec, Dec, offset, exΘ, exA, exE, this]; norm_num

/-- All hypotheses hold together, and the conclusion holds for three stages. -/
theorem decoder_example :
    EstGood 1 1 exE exξ0 exΘ exA exΘ exA (1 / 400) ∧ tnorm (exE - exξ0) ≤ 1 ∧
    (∀ i < 3, ∀ j, SegDec 1 1 exE exξ0 exΘ exA exΘ exA i j) ∧
    tnorm (exE - xi 1 exξ0 exΘ exA 3) ≤ dd 1 3 := by
  have h0 : tnorm (exE - exξ0) ≤ 1 := by rw [tnorm_le_iff]; simp [exE, exξ0]
  refine ⟨fun i j _ => by simp, h0, fun i _ j => ex_dec i j, ?_⟩
  rcases decoder_invariant (θ0 := 1) (d0 := 1) (e := exE) (ξ0 := exξ0) (Θ' := exΘ) (A' := exA)
      (Θ := exΘ) (A := exA) one_pos one_pos (fun i j _ => by simp) h0 3 with h | ⟨i, _, j, hn, _⟩
  · exact h
  · exact absurd (ex_dec i j) hn

/-- Failing case: with estimate accuracy `θ₀` instead of `θ₀/400` (`θ₀ = 1`, `Θ = 2/5 = 0.4 θ₀`,
`A = 1/5`, `Θ' = 7/5`, `A' = A`, `e = 1`, `ξ_0 = 0`, `d_0 = 1`) the first stage is decodable
and accurate to `θ₀`, but `|e - ξ_1| = 5/7 > 1/4 = d_1`: the contraction to `d_i/4` fails. -/
theorem decoder_accuracy_fails :
    EstGood 1 1 exE exξ0 (fun _ _ => 7 / 5) (fun _ _ => 1 / 5) (fun _ _ => 2 / 5)
      (fun _ _ => 1 / 5) 1 ∧
    SegDec 1 1 exE exξ0 (fun _ _ => 7 / 5) (fun _ _ => 1 / 5) (fun _ _ => 2 / 5)
      (fun _ _ => 1 / 5) 0 0 ∧
    ¬ tnorm (exE - xi 1 exξ0 (fun _ _ => 7 / 5) (fun _ _ => (1 : ℝ) / 5) 1) ≤ dd 1 1 := by
  refine ⟨?_, ?_, ?_⟩
  · intro i j _; norm_num
  · simp [SegDec, Dec, offset, xi, dd, exE, exξ0]; norm_num
  · rw [tnorm_le_iff]
    intro h
    have := h 0
    simp [xi, step, dd, exE, exξ0] at this
    norm_num [abs_of_pos] at this

end Example

end U11D
