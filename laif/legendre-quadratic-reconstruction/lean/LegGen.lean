import Mathlib
import LegMain

/-! # Probability that the random normals and offset of Theorem 3 (n odd) are generic

Sampling: the three normals `ν₀, ν₁, ν₂ ∈ F^n` and the offset `β ∈ F` are
independent and uniform. `LegOdd.Generic` asks for linearly independent normals, `Q*(νᵢ) ≠ 0` and
`D_H ≠ 0` on the four phase-1 hyperplanes `(ν₀,β), (ν₀,β+1), (ν₁,β), (ν₁,β+1)`.

Counting (all in finite uniform spaces):
* `Q*(ν) = 0` for at most `2 q^{n-1}` of the `q^n` vectors (cone bound, `LegendreRecon.rank_cone_bound`):
  probability `≤ 2/q` each, `6/q` for the three normals;
* for fixed `ν`, at most two `β` give `D_H(ν, β + c) = 0`: probability `≤ 2/q` for each of the four hyperplanes, `8/q`;
* dependent normals (`n ≥ 3`): `ν₀ ∈ span(ν₁,ν₂)` has probability `≤ q²/qⁿ ≤ 1/q`, `ν₁ ∈ span ν₂` and `ν₂ = 0`
  at most `1/q` each, `3/q` in total.
Sum: `Pr[not generic] ≤ 17/q`. Combined with `LegMain.theorem3_odd`:
the failure probability over the random choice is at most `δ + (14 M + 17)/q`.
-/

namespace LegGen

open Finset Matrix LegModel
open scoped Classical

variable {F : Type*} [Field F] [Fintype F]

/-! ### Finite probability -/

/-- Probability of an event in the uniform space on a finite type. -/
noncomputable def pr {X : Type*} [Fintype X] (P : X → Prop) : ℝ :=
  (∑ x, if P x then (1 : ℝ) else 0) / Fintype.card X

theorem pr_eq_card {X : Type*} [Fintype X] (P : X → Prop) [DecidablePred P] :
    pr P = ((univ.filter P).card : ℝ) / Fintype.card X := by
  unfold pr; congr 1; rw [← Finset.sum_boole]; exact sum_congr rfl fun x _ => by congr

theorem pr_or {X : Type*} [Fintype X] [Nonempty X] (P Q : X → Prop) :
    pr (fun x => P x ∨ Q x) ≤ pr P + pr Q := by
  unfold pr
  rw [← add_div]
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  rw [← Finset.sum_add_distrib]
  refine sum_le_sum fun x _ => ?_
  by_cases hp : P x <;> by_cases hq : Q x <;> simp [hp, hq]

theorem pr_mono {X : Type*} [Fintype X] {P Q : X → Prop} (h : ∀ x, P x → Q x) : pr P ≤ pr Q := by
  unfold pr
  refine div_le_div_of_nonneg_right (sum_le_sum fun x _ => ?_) (by positivity)
  by_cases hp : P x
  · simp [hp, h x hp]
  · simp only [hp, ite_false]; split_ifs <;> norm_num

theorem pr_nonneg {X : Type*} [Fintype X] (P : X → Prop) : 0 ≤ pr P := by
  unfold pr
  exact div_nonneg (sum_nonneg fun x _ => by split_ifs <;> norm_num) (by positivity)

/-- Fibre bound along the first factor. -/
theorem pr_prod_left {X Y : Type*} [Fintype X] [Fintype Y] [Nonempty X] [Nonempty Y] (P : X × Y → Prop) (ε : ℝ)
    (h : ∀ y, pr (fun x => P (x, y)) ≤ ε) : pr P ≤ ε := by
  have hX : (0 : ℝ) < Fintype.card X := by exact_mod_cast Fintype.card_pos
  have hY : (0 : ℝ) < Fintype.card Y := by exact_mod_cast Fintype.card_pos
  unfold pr at *
  rw [div_le_iff₀ (by rw [Fintype.card_prod]; push_cast; positivity), Fintype.sum_prod_type_right,
    Fintype.card_prod]
  have : ∀ y, (∑ x, if P (x, y) then (1 : ℝ) else 0) ≤ ε * Fintype.card X := fun y => by
    have := h y; rwa [div_le_iff₀ hX] at this
  calc ∑ y : Y, ∑ x : X, (if P (x, y) then (1 : ℝ) else 0) ≤ ∑ _y : Y, ε * Fintype.card X :=
        sum_le_sum fun y _ => this y
    _ = ε * ((Fintype.card X * Fintype.card Y : ℕ) : ℝ) := by
        simp; ring

/-- Fibre bound along the second factor. -/
theorem pr_prod_right {X Y : Type*} [Fintype X] [Fintype Y] [Nonempty X] [Nonempty Y] (P : X × Y → Prop) (ε : ℝ)
    (h : ∀ x, pr (fun y => P (x, y)) ≤ ε) : pr P ≤ ε := by
  have hX : (0 : ℝ) < Fintype.card X := by exact_mod_cast Fintype.card_pos
  have hY : (0 : ℝ) < Fintype.card Y := by exact_mod_cast Fintype.card_pos
  unfold pr at *
  rw [div_le_iff₀ (by rw [Fintype.card_prod]; push_cast; positivity), Fintype.sum_prod_type,
    Fintype.card_prod]
  have : ∀ x, (∑ y, if P (x, y) then (1 : ℝ) else 0) ≤ ε * Fintype.card Y := fun x => by
    have := h x; rwa [div_le_iff₀ hY] at this
  calc ∑ x : X, ∑ y : Y, (if P (x, y) then (1 : ℝ) else 0) ≤ ∑ _x : X, ε * Fintype.card Y :=
        sum_le_sum fun x _ => this x
    _ = ε * ((Fintype.card X * Fintype.card Y : ℕ) : ℝ) := by
        simp; ring

/-! ### Counting lemmas -/

/-- At most `2 q^{n-1}` vectors `ν` of `F^n` have `νᵀ A⁻¹ ν = 0` (`n ≥ 1`, odd characteristic, `A` symmetric
invertible): probability at most `2 / q`. -/
theorem pr_Qstar [DecidableEq F] (h2 : (2 : F) ≠ 0) {n : ℕ} (hn : 1 ≤ n) (A : Matrix (Fin n) (Fin n) F)
    (hA : A.IsSymm) (hdet : IsUnit A.det) :
    pr (fun ν : Fin n → F => LegE.Qstar A ν = 0) ≤ 2 / Fintype.card F := by
  have hne : A⁻¹ ≠ 0 := by
    intro h
    have := Matrix.nonsing_inv_mul A hdet
    rw [h, zero_mul] at this
    have h0 : (0 : Matrix (Fin n) (Fin n) F) = 1 := this
    have := congrFun (congrFun h0 ⟨0, hn⟩) ⟨0, hn⟩
    simp at this
  have hcone := LegendreRecon.rank_cone_bound h2 hn (0 : Fin n → F) A⁻¹ hA.inv (Or.inr hne)
  have hq : (0 : ℝ) < Fintype.card F := by exact_mod_cast Fintype.card_pos
  rw [pr_eq_card, Fintype.card_fun, Fintype.card_fin]
  have hsub : (univ.filter fun ν : Fin n → F => LegE.Qstar A ν = 0) ⊆
      univ.filter fun k : Fin n → F => k ⬝ᵥ (0 : Fin n → F) = 0 ∧ (k ⬝ᵥ (A⁻¹ *ᵥ k)) = 0 := by
    intro ν hν; have hν' := (mem_filter.1 hν).2; simp only [mem_filter, mem_univ, true_and, LegE.Qstar] at hν' ⊢; simpa using hν'
  have h1 := (card_le_card hsub).trans hcone
  have h1' : ((univ.filter fun ν : Fin n → F => LegE.Qstar A ν = 0).card : ℝ) ≤
      2 * (Fintype.card F : ℝ) ^ (n - 1) := by exact_mod_cast h1
  rw [div_le_div_iff₀ (by positivity) hq]
  have hpow : (Fintype.card F : ℝ) ^ n = (Fintype.card F : ℝ) ^ (n - 1) * Fintype.card F := by
    rw [← pow_succ]; congr 1; omega
  push_cast
  rw [hpow]
  nlinarith [h1']

/-- Given `ν`, at most two offsets `b` give `D_H(ν, b + c) = 0`. -/
theorem card_DH_zero [DecidableEq F] {n : ℕ} (A : Matrix (Fin n) (Fin n) F) (s : Fin n → F) {D : F} (hD : D ≠ 0)
    (ν : Fin n → F) (c : F) :
    (univ.filter fun b : F => LegE.DH A s D ν (b + c) = 0).card ≤ 2 := by
  by_cases hne : (univ.filter fun b : F => LegE.DH A s D ν (b + c) = 0).Nonempty
  · obtain ⟨b0, hb0⟩ := hne
    have hQ : LegE.Qstar A ν ≠ 0 := by
      intro hq0
      simp only [mem_filter, mem_univ, true_and, LegE.DH, hq0, div_zero, sub_zero] at hb0
      exact hD hb0
    have key : ∀ b, LegE.DH A s D ν (b + c) = 0 → (b + c + ν ⬝ᵥ s) ^ 2 = D * LegE.Qstar A ν := by
      intro b hb
      simp only [LegE.DH] at hb
      field_simp at hb; linear_combination -hb
    have h0 := key b0 (by simpa using hb0)
    refine (card_le_card (t := {b0, -b0 - 2 * (c + ν ⬝ᵥ s)}) ?_).trans (card_insert_le _ _ |>.trans (by simp))
    intro b hb
    have hb' := key b (by simpa using hb)
    have : (b + c + ν ⬝ᵥ s - (b0 + c + ν ⬝ᵥ s)) * (b + c + ν ⬝ᵥ s + (b0 + c + ν ⬝ᵥ s)) = 0 := by
      linear_combination hb' - h0
    rcases mul_eq_zero.1 this with h | h
    · simp [show b = b0 by linear_combination h]
    · simp [show b = -b0 - 2 * (c + ν ⬝ᵥ s) by linear_combination h]
  · rw [not_nonempty_iff_eq_empty] at hne; rw [hne]; simp

theorem pr_DH [DecidableEq F] {n : ℕ} (A : Matrix (Fin n) (Fin n) F) (s : Fin n → F) {D : F} (hD : D ≠ 0)
    (ν : Fin n → F) (c : F) :
    pr (fun b : F => LegE.DH A s D ν (b + c) = 0) ≤ 2 / Fintype.card F := by
  rw [pr_eq_card]
  have := card_DH_zero A s hD ν c
  exact div_le_div_of_nonneg_right (by exact_mod_cast this) (by positivity)

/-- Image of a two-parameter family has at most `q²` points. -/
theorem card_span_two {n : ℕ} (v w : Fin n → F) :
    (univ.filter fun u : Fin n → F => ∃ c d : F, u = c • v + d • w).card ≤ Fintype.card F ^ 2 := by
  classical
  have : (univ.filter fun u : Fin n → F => ∃ c d : F, u = c • v + d • w) ⊆
      (univ : Finset (F × F)).image fun p => p.1 • v + p.2 • w := by
    intro u hu
    simp only [mem_filter, mem_univ, true_and] at hu
    obtain ⟨c, d, rfl⟩ := hu
    exact mem_image.2 ⟨(c, d), mem_univ _, rfl⟩
  refine (card_le_card this).trans (card_image_le.trans ?_)
  simp [Fintype.card_prod, sq]

theorem card_span_one {n : ℕ} (v : Fin n → F) :
    (univ.filter fun u : Fin n → F => ∃ c : F, u = c • v).card ≤ Fintype.card F := by
  classical
  have : (univ.filter fun u : Fin n → F => ∃ c : F, u = c • v) ⊆
      (univ : Finset F).image fun c => c • v := by
    intro u hu
    simp only [mem_filter, mem_univ, true_and] at hu
    obtain ⟨c, rfl⟩ := hu
    exact mem_image.2 ⟨c, mem_univ _, rfl⟩
  exact (card_le_card this).trans (card_image_le.trans (by simp))

theorem qpow_le {q n k : ℕ} (hq : 1 ≤ q) (hk : k ≤ n) : q ^ k ≤ q ^ n := Nat.pow_le_pow_right hq hk

/-- `pr` of a set bounded by `q^k` in `F^n`: at most `q^k / q^n`. -/
theorem pr_le_of_card {n : ℕ} (P : (Fin n → F) → Prop) [DecidablePred P] (k : ℕ) (hk : (univ.filter P).card ≤ Fintype.card F ^ k) :
    pr P ≤ (Fintype.card F : ℝ) ^ k / (Fintype.card F : ℝ) ^ n := by
  rw [pr_eq_card, Fintype.card_fun, Fintype.card_fin]
  push_cast
  exact div_le_div_of_nonneg_right (by exact_mod_cast hk) (by positivity)

theorem pr_span {n : ℕ} (P : (Fin n → F) → Prop) [DecidablePred P] (k : ℕ) (hk3 : k + 1 ≤ n)
    (h : (univ.filter P).card ≤ Fintype.card F ^ k) : pr P ≤ 1 / Fintype.card F := by
  refine (pr_le_of_card P k h).trans ?_
  have hq : (1 : ℝ) ≤ Fintype.card F := by exact_mod_cast Fintype.card_pos
  have hq0 : (0 : ℝ) < Fintype.card F := by linarith
  rw [div_le_div_iff₀ (by positivity) hq0, one_mul]
  have : (Fintype.card F : ℝ) ^ k * Fintype.card F ≤ (Fintype.card F : ℝ) ^ n := by
    rw [← pow_succ]; exact pow_le_pow_right₀ hq hk3
  exact this

/-! ### Lifting to the sample space `F^n × F^n × F^n × F` -/

section Lift

variable {V : Type*} [Fintype V] [Nonempty V] [Nonempty F]

/-- The sample space of the three normals and the offset. -/
abbrev Samp (V F : Type*) := V × (V × (V × F))

theorem lift1 (P : V → V → V → F → Prop) (ε : ℝ) (h : ∀ b c β, pr (fun a => P a b c β) ≤ ε) :
    pr (fun ω : Samp V F => P ω.1 ω.2.1 ω.2.2.1 ω.2.2.2) ≤ ε :=
  pr_prod_left (fun ω : V × (V × (V × F)) => P ω.1 ω.2.1 ω.2.2.1 ω.2.2.2) ε fun y => h y.1 y.2.1 y.2.2

theorem lift2 (P : V → V → V → F → Prop) (ε : ℝ) (h : ∀ a c β, pr (fun b => P a b c β) ≤ ε) :
    pr (fun ω : Samp V F => P ω.1 ω.2.1 ω.2.2.1 ω.2.2.2) ≤ ε :=
  pr_prod_right (fun ω : V × (V × (V × F)) => P ω.1 ω.2.1 ω.2.2.1 ω.2.2.2) ε fun a =>
    pr_prod_left (fun y : V × (V × F) => P a y.1 y.2.1 y.2.2) ε fun y => h a y.1 y.2

theorem lift3 (P : V → V → V → F → Prop) (ε : ℝ) (h : ∀ a b β, pr (fun c => P a b c β) ≤ ε) :
    pr (fun ω : Samp V F => P ω.1 ω.2.1 ω.2.2.1 ω.2.2.2) ≤ ε :=
  pr_prod_right (fun ω : V × (V × (V × F)) => P ω.1 ω.2.1 ω.2.2.1 ω.2.2.2) ε fun a =>
    pr_prod_right (fun y : V × (V × F) => P a y.1 y.2.1 y.2.2) ε fun b =>
      pr_prod_left (fun z : V × F => P a b z.1 z.2) ε fun β => h a b β

theorem lift4 (P : V → V → V → F → Prop) (ε : ℝ) (h : ∀ a b c, pr (fun β => P a b c β) ≤ ε) :
    pr (fun ω : Samp V F => P ω.1 ω.2.1 ω.2.2.1 ω.2.2.2) ≤ ε :=
  pr_prod_right (fun ω : V × (V × (V × F)) => P ω.1 ω.2.1 ω.2.2.1 ω.2.2.2) ε fun a =>
    pr_prod_right (fun y : V × (V × F) => P a y.1 y.2.1 y.2.2) ε fun b =>
      pr_prod_right (fun z : V × F => P a b z.1 z.2) ε fun c => h a b c

end Lift

theorem pr_or_le {X : Type*} [Fintype X] [Nonempty X] {P Q : X → Prop} {a b : ℝ} (hP : pr P ≤ a) (hQ : pr Q ≤ b) :
    pr (fun x => P x ∨ Q x) ≤ a + b := (pr_or P Q).trans (add_le_add hP hQ)

/-! ### Genericity -/

section Gen

variable [DecidableEq F] {m : ℕ}

/-- If the data is not generic, one of ten explicit degenerate events occurs. -/
theorem not_generic {A : Matrix (Fin (m + 1)) (Fin (m + 1)) F} {s : Fin (m + 1) → F} {D : F} {a b c : Fin (m + 1) → F} {β : F}
    (h : ¬ LegOdd.Generic A s D ![a, b, c] β) :
    LegE.Qstar A a = 0 ∨ LegE.Qstar A b = 0 ∨ LegE.Qstar A c = 0 ∨ (∃ x y : F, a = x • b + y • c) ∨
      (∃ x : F, b = x • c) ∨ c = 0 ∨ LegE.DH A s D a (β + 0) = 0 ∨ LegE.DH A s D a (β + 1) = 0 ∨
      LegE.DH A s D b (β + 0) = 0 ∨ LegE.DH A s D b (β + 1) = 0 := by
  by_contra hcon
  simp only [not_or, not_exists, add_zero] at hcon
  obtain ⟨hQa, hQb, hQc, hL0, hL1, hc0, hD00, hD01, hD10, hD11⟩ := hcon
  apply h
  refine ⟨?_, ?_, hD00, hD01, hD10, hD11⟩
  · rw [Fintype.linearIndependent_iff]
    intro g hg
    simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons] at hg
    have g0 : g 0 = 0 := by
      by_contra h0
      refine hL0 (-(g 1) / g 0) (-(g 2) / g 0) ?_ 
      have : g 0 • a = -(g 1 • b + g 2 • c) := by
        rw [eq_neg_iff_add_eq_zero]; rw [add_assoc] at hg; simpa [add_assoc] using hg
      calc a = (g 0)⁻¹ • (g 0 • a) := by rw [smul_smul, inv_mul_cancel₀ h0, one_smul]
        _ = _ := by rw [this]; simp [smul_add, smul_smul, div_eq_inv_mul, neg_smul]; abel
    rw [g0, zero_smul, zero_add] at hg
    have g1 : g 1 = 0 := by
      by_contra h1
      refine hL1 (-(g 2) / g 1) ?_
      have : g 1 • b = -(g 2 • c) := by rw [eq_neg_iff_add_eq_zero]; exact hg
      calc b = (g 1)⁻¹ • (g 1 • b) := by rw [smul_smul, inv_mul_cancel₀ h1, one_smul]
        _ = _ := by rw [this]; simp [smul_smul, div_eq_inv_mul, neg_smul]
    rw [g1, zero_smul, zero_add] at hg
    have g2 : g 2 = 0 := (smul_eq_zero.1 hg).resolve_right hc0
    intro i; fin_cases i <;> simp [g0, g1, g2]
  · intro i; fin_cases i
    · exact hQa
    · exact hQb
    · exact hQc
variable [Nonempty F]

/-- **Counting bound.** For `m ≥ 2` (`n = m + 1 ≥ 3` coordinates), `A` symmetric invertible, `D ≠ 0`, odd
characteristic, the probability over independent uniform `ν₀, ν₁, ν₂ ∈ F^n` and `β ∈ F` that the choice is not
generic is at most `17 / q`: `6/q` for `Q*(νᵢ) = 0`, `8/q` for the four hyperplanes with `D_H = 0`, and `3/q`
for dependent normals. -/
theorem pr_not_generic (h2 : (2 : F) ≠ 0) (hm2 : 2 ≤ m) (A : Matrix (Fin (m + 1)) (Fin (m + 1)) F)
    (hA : A.IsSymm) (hdet : IsUnit A.det) {D : F} (hD : D ≠ 0) (s : Fin (m + 1) → F) :
    pr (fun ω : Samp (Fin (m + 1) → F) F => ¬ LegOdd.Generic A s D ![ω.1, ω.2.1, ω.2.2.1] ω.2.2.2) ≤
      17 / Fintype.card F := by
  have hq : (0 : ℝ) < Fintype.card F := by exact_mod_cast Fintype.card_pos
  have hQ := pr_Qstar h2 (Nat.succ_pos m) A hA hdet
  have hDH0 : ∀ ν : Fin (m + 1) → F, pr (fun β : F => LegE.DH A s D ν (β + 0) = 0) ≤ 2 / Fintype.card F :=
    fun ν => pr_DH A s hD ν 0
  have hDH1 : ∀ ν : Fin (m + 1) → F, pr (fun β : F => LegE.DH A s D ν (β + 1) = 0) ≤ 2 / Fintype.card F :=
    fun ν => pr_DH A s hD ν 1
  have hn3 : 3 ≤ m + 1 := by omega
  -- the ten events
  have e1 := lift1 (V := Fin (m + 1) → F) (F := F) (fun a _ _ _ => LegE.Qstar A a = 0) _ (fun _ _ _ => hQ)
  have e2 := lift2 (V := Fin (m + 1) → F) (F := F) (fun _ b _ _ => LegE.Qstar A b = 0) _ (fun _ _ _ => hQ)
  have e3 := lift3 (V := Fin (m + 1) → F) (F := F) (fun _ _ c _ => LegE.Qstar A c = 0) _ (fun _ _ _ => hQ)
  have e4 := lift1 (V := Fin (m + 1) → F) (F := F) (fun a b c _ => ∃ x y : F, a = x • b + y • c) (1 / Fintype.card F)
    (fun b c _ => by
      refine pr_span _ 2 (by omega) ?_
      convert card_span_two b c using 3)
  have e5 := lift2 (V := Fin (m + 1) → F) (F := F) (fun _ b c _ => ∃ x : F, b = x • c) (1 / Fintype.card F)
    (fun _ c _ => by
      refine pr_span _ 1 (by omega) ?_
      convert (pow_one (Fintype.card F)).symm ▸ card_span_one c using 3)
  have e6 := lift3 (V := Fin (m + 1) → F) (F := F) (fun _ _ c _ => c = 0) (1 / Fintype.card F)
    (fun _ _ _ => by
      refine pr_span _ 0 (by omega) ?_
      simp only [pow_zero]
      exact card_le_one.2 fun x hx y hy => by simp at hx hy; rw [hx, hy])
  have e7 := lift4 (V := Fin (m + 1) → F) (F := F) (fun a _ _ β => LegE.DH A s D a (β + 0) = 0) _ (fun a _ _ => hDH0 a)
  have e8 := lift4 (V := Fin (m + 1) → F) (F := F) (fun a _ _ β => LegE.DH A s D a (β + 1) = 0) _ (fun a _ _ => hDH1 a)
  have e9 := lift4 (V := Fin (m + 1) → F) (F := F) (fun _ b _ β => LegE.DH A s D b (β + 0) = 0) _ (fun _ b _ => hDH0 b)
  have e10 := lift4 (V := Fin (m + 1) → F) (F := F) (fun _ b _ β => LegE.DH A s D b (β + 1) = 0) _ (fun _ b _ => hDH1 b)
  have u9 := pr_or_le (X := Samp (Fin (m + 1) → F) F) e9 e10
  have u8 := pr_or_le (X := Samp (Fin (m + 1) → F) F) e8 u9
  have u7 := pr_or_le (X := Samp (Fin (m + 1) → F) F) e7 u8
  have u6 := pr_or_le (X := Samp (Fin (m + 1) → F) F) e6 u7
  have u5 := pr_or_le (X := Samp (Fin (m + 1) → F) F) e5 u6
  have u4 := pr_or_le (X := Samp (Fin (m + 1) → F) F) e4 u5
  have u3 := pr_or_le (X := Samp (Fin (m + 1) → F) F) e3 u4
  have u2 := pr_or_le (X := Samp (Fin (m + 1) → F) F) e2 u3
  have u := pr_or_le (X := Samp (Fin (m + 1) → F) F) e1 u2
  refine le_trans (pr_mono (fun ω hω => not_generic hω) ) (u.trans (le_of_eq ?_))
  field_simp; ring

/-- The failure probability of the odd-`n` algorithm is a probability: at most `1`, for every choice of the
normals and the offset. -/
theorem oddFail_le_one (χ : MulChar F ℂ) (ψ : AddChar F ℂ) (hψ : ψ.IsPrimitive) (A : Matrix (Fin (m + 1)) (Fin (m + 1)) F)
    (s : Fin (m + 1) → F) (D : F) (ν : Fin 3 → Fin (m + 1) → F) (β : F) (M : ℕ) :
    LegOdd.oddFail χ ψ A s D ν β M ≤ 1 := by
  have hs1 : ∀ i b, ∑ x, LegOdd.hpP ψ A s D ν i b x = 1 := fun i b => runProb_sum ψ _ _ _ hψ
  have hp0 : ∀ i b x, 0 ≤ LegOdd.hpP ψ A s D ν i b x := fun i b x => runProb_nonneg ψ _ _ _ hψ x
  have hmu1_nn : ∀ β x, 0 ≤ LegOdd.mu1 ψ A s D ν β x := by
    intro β x; unfold LegOdd.mu1 LegOdd.pairPmf
    exact mul_nonneg (mul_nonneg (hp0 _ _ _) (hp0 _ _ _)) (mul_nonneg (hp0 _ _ _) (hp0 _ _ _))
  have hmu2_nn : ∀ s' x, 0 ≤ LegOdd.mu2 ψ A s D ν s' x := by
    intro s' x; unfold LegOdd.mu2 LegOdd.pairPmf
    exact mul_nonneg (mul_nonneg (hp0 _ _ _) (hp0 _ _ _)) (hp0 _ _ _)
  have hmu2_sum : ∀ s', ∑ x, LegOdd.mu2 ψ A s D ν s' x = 1 := by
    intro s'; unfold LegOdd.mu2
    rw [LegOdd.pairPmf_sum, LegOdd.pairPmf_sum, hs1, hs1, hs1]; norm_num
  have hmu1_sum : ∀ β, ∑ x, LegOdd.mu1 ψ A s D ν β x = 1 := by
    intro β; unfold LegOdd.mu1
    rw [LegOdd.pairPmf_sum, LegOdd.pairPmf_sum, LegOdd.pairPmf_sum, hs1, hs1, hs1, hs1]; norm_num
  unfold LegOdd.oddFail
  refine le_trans (runsExp_mono (hmu1_nn β) M (g' := fun _ => (1 : ℝ)) fun L _ => ?_) (runsExp_one (hmu1_sum β) M).le
  refine le_trans (runsExp_mono (hmu2_nn _) M (g' := fun _ => (1 : ℝ)) fun R _ => ?_) (runsExp_one (hmu2_sum _) M).le
  split_ifs <;> norm_num

/-- **Theorem 3, `n = m + 1` odd, over the random choice of the normals and the offset.** Draw the three normals
`ν₀, ν₁, ν₂ ∈ F^n` and the offset `β ∈ F` independently and uniformly. For `q ≥ 62` and
`M ≥ 8 (m + m(m+1)/2) + 16 ln(7/δ)` rounds per phase, the expected failure probability of the two-phase
algorithm (average of `LegOdd.oddFail` over the sample space) is at most `δ + (14 M + 17) / q`. -/
theorem theorem3_odd_random (χ : MulChar F ℂ) (hχ : χ ≠ 1) (hq : χ.IsQuadratic) (ψ : AddChar F ℂ)
    (hψ : ψ.IsPrimitive) (h2 : (2 : F) ≠ 0) (hm : Even m) (hm2 : 2 ≤ m)
    (A : Matrix (Fin (m + 1)) (Fin (m + 1)) F) (hA : A.IsSymm) (hdet : IsUnit A.det) {D : F} (hD : D ≠ 0)
    (s : Fin (m + 1) → F) (hq62 : (62 : ℝ) ≤ Fintype.card F) (δ : ℝ) (hδ : 0 < δ) (hδ1 : δ ≤ 1) (M : ℕ)
    (hM : 8 * (numUnknowns m : ℝ) + 16 * Real.log (7 / δ) ≤ M) :
    (∑ ω : Samp (Fin (m + 1) → F) F, LegOdd.oddFail χ ψ A s D ![ω.1, ω.2.1, ω.2.2.1] ω.2.2.2 M) /
        Fintype.card (Samp (Fin (m + 1) → F) F) ≤ δ + (14 * M + 17) / Fintype.card F := by
  have hqpos : (0 : ℝ) < Fintype.card F := by linarith
  set ε₀ : ℝ := δ + 14 * M / Fintype.card F with hε₀
  have hε0 : 0 ≤ ε₀ := by positivity
  have hN : (0 : ℝ) < Fintype.card (Samp (Fin (m + 1) → F) F) := by exact_mod_cast Fintype.card_pos
  have hpt : ∀ ω : Samp (Fin (m + 1) → F) F,
      LegOdd.oddFail χ ψ A s D ![ω.1, ω.2.1, ω.2.2.1] ω.2.2.2 M ≤
        ε₀ + (if ¬ LegOdd.Generic A s D ![ω.1, ω.2.1, ω.2.2.1] ω.2.2.2 then (1 : ℝ) else 0) := by
    intro ω
    by_cases hg : LegOdd.Generic A s D ![ω.1, ω.2.1, ω.2.2.1] ω.2.2.2
    · rw [if_neg (not_not.2 hg), add_zero]
      exact LegMain.theorem3_odd χ hχ hq ψ hψ h2 hm hm2 A hA hdet hD s _ _ hg hq62 δ hδ hδ1 M hM
    · rw [if_pos hg]
      linarith [oddFail_le_one χ ψ hψ A s D ![ω.1, ω.2.1, ω.2.2.1] ω.2.2.2 M]
  have hpr := pr_not_generic h2 hm2 A hA hdet hD s
  unfold pr at hpr
  calc (∑ ω : Samp (Fin (m + 1) → F) F, LegOdd.oddFail χ ψ A s D ![ω.1, ω.2.1, ω.2.2.1] ω.2.2.2 M) /
        Fintype.card (Samp (Fin (m + 1) → F) F)
      ≤ (Fintype.card (Samp (Fin (m + 1) → F) F) * ε₀ + ∑ ω : Samp (Fin (m + 1) → F) F,
          (if ¬ LegOdd.Generic A s D ![ω.1, ω.2.1, ω.2.2.1] ω.2.2.2 then (1 : ℝ) else 0)) /
          Fintype.card (Samp (Fin (m + 1) → F) F) := by
        refine div_le_div_of_nonneg_right ?_ hN.le
        calc _ ≤ ∑ ω : Samp (Fin (m + 1) → F) F, (ε₀ + (if ¬ LegOdd.Generic A s D ![ω.1, ω.2.1, ω.2.2.1] ω.2.2.2
              then (1 : ℝ) else 0)) := sum_le_sum fun ω _ => hpt ω
          _ = _ := by rw [sum_add_distrib]; simp
    _ = ε₀ + (∑ ω : Samp (Fin (m + 1) → F) F,
          (if ¬ LegOdd.Generic A s D ![ω.1, ω.2.1, ω.2.2.1] ω.2.2.2 then (1 : ℝ) else 0)) /
          Fintype.card (Samp (Fin (m + 1) → F) F) := by field_simp
    _ ≤ ε₀ + 17 / Fintype.card F := by
        have := add_le_add (le_refl ε₀) hpr
        convert this using 3
        exact sum_congr rfl fun x _ => by congr
    _ = δ + (14 * M + 17) / Fintype.card F := by rw [hε₀]; ring

end Gen

/-! ### Non-vacuity and a failing case -/

theorem two_ne_zero_67 : (2 : ZMod 67) ≠ 0 := by decide
theorem two_ne_zero_19 : (2 : ZMod 19) ≠ 0 := by decide

/-- Non-vacuity of `pr_not_generic`: in `F = ZMod 67`, `n = 3`, `A = 1`, `D = 1`, `s = 0` all hypotheses hold and the
bound `17/67 < 1` is not trivial. -/
theorem pr_not_generic_content :
    have : Fact (Nat.Prime 67) := ⟨by norm_num⟩
    (2 : ZMod 67) ≠ 0 ∧ 2 ≤ 2 ∧ (1 : Matrix (Fin 3) (Fin 3) (ZMod 67)).IsSymm ∧
      IsUnit (1 : Matrix (Fin 3) (Fin 3) (ZMod 67)).det ∧ (1 : ZMod 67) ≠ 0 ∧
      pr (fun ω : Samp (Fin 3 → ZMod 67) (ZMod 67) =>
          ¬ LegOdd.Generic (1 : Matrix (Fin 3) (Fin 3) (ZMod 67)) (0 : Fin 3 → ZMod 67) 1
            ![ω.1, ω.2.1, ω.2.2.1] ω.2.2.2) ≤ 17 / Fintype.card (ZMod 67) ∧
      (17 : ℝ) / Fintype.card (ZMod 67) < 1 := by
  have hp : Fact (Nat.Prime 67) := ⟨by norm_num⟩
  have h2 : (2 : ZMod 67) ≠ 0 := two_ne_zero_67
  refine ⟨h2, le_rfl, Matrix.isSymm_one, by simp, one_ne_zero, ?_, ?_⟩
  · exact pr_not_generic (m := 2) h2 le_rfl 1 Matrix.isSymm_one (by simp) one_ne_zero 0
  · rw [ZMod.card]; norm_num

/-- Non-vacuity of `theorem3_odd_random`: `F = ZMod 67`, `n = 3`, `A = 1`, `D = 1`, `s = 0`, `δ = 1/2`, `M = 300`;
all hypotheses hold and the conclusion is the averaged failure bound `1/2 + (14·300 + 17)/67`. -/
theorem theorem3_odd_random_content :
    have : Fact (Nat.Prime 67) := ⟨by norm_num⟩
    ∃ (χ : MulChar (ZMod 67) ℂ) (ψ : AddChar (ZMod 67) ℂ),
      χ ≠ 1 ∧ χ.IsQuadratic ∧ ψ.IsPrimitive ∧ (2 : ZMod 67) ≠ 0 ∧ Even 2 ∧ 2 ≤ 2 ∧
      (1 : Matrix (Fin 3) (Fin 3) (ZMod 67)).IsSymm ∧ IsUnit (1 : Matrix (Fin 3) (Fin 3) (ZMod 67)).det ∧
      (1 : ZMod 67) ≠ 0 ∧ (62 : ℝ) ≤ Fintype.card (ZMod 67) ∧
      (8 * (numUnknowns 2 : ℝ) + 16 * Real.log (7 / (1 / 2 : ℝ)) ≤ (300 : ℕ)) ∧
      (∑ ω : Samp (Fin 3 → ZMod 67) (ZMod 67), LegOdd.oddFail χ ψ (1 : Matrix (Fin 3) (Fin 3) (ZMod 67))
          (0 : Fin 3 → ZMod 67) 1 ![ω.1, ω.2.1, ω.2.2.1] ω.2.2.2 300) /
        Fintype.card (Samp (Fin 3 → ZMod 67) (ZMod 67)) ≤ 1 / 2 + (14 * (300 : ℕ) + 17) / Fintype.card (ZMod 67) := by
  have hp : Fact (Nat.Prime 67) := ⟨by norm_num⟩
  have hring : ringChar (ZMod 67) ≠ 2 := by rw [ZMod.ringChar_zmod_n]; norm_num
  obtain ⟨hχ, hq, -⟩ := LegendreRecon.gauss_hypotheses hring
  have hψ : (ZMod.stdAddChar (N := 67) : AddChar (ZMod 67) ℂ).IsPrimitive := ZMod.isPrimitive_stdAddChar 67
  have h2 : (2 : ZMod 67) ≠ 0 := two_ne_zero_67
  have hcard : (62 : ℝ) ≤ Fintype.card (ZMod 67) := by rw [ZMod.card]; norm_num
  have hlog : Real.log (7 / (1 / 2 : ℝ)) ≤ 13 := by
    have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 7 / (1 / 2))
    norm_num at this ⊢; linarith
  have hM : (8 * (numUnknowns 2 : ℝ) + 16 * Real.log (7 / (1 / 2 : ℝ)) ≤ (300 : ℕ)) := by
    have : numUnknowns 2 = 5 := by decide
    rw [this]; norm_num; norm_num at hlog; linarith
  refine ⟨_, ZMod.stdAddChar (N := 67), hχ, hq, hψ, h2, even_two, le_rfl, Matrix.isSymm_one, by simp,
    one_ne_zero, hcard, hM, ?_⟩
  exact theorem3_odd_random (m := 2) _ hχ hq _ hψ h2 even_two le_rfl 1 Matrix.isSymm_one (by simp) one_ne_zero 0
    hcard (1 / 2) (by norm_num) (by norm_num) 300 hM

/-- The bound of `pr_not_generic` fails without `2 ≤ m`: for `n = 2` (`m = 1`) three vectors of `F²` are never
independent, so every choice is non-generic (probability `1`), while `17/q < 1` for `F = ZMod 19`; the other
hypotheses (`q` odd, `A = 1`, `D = 1`) hold. -/
theorem pr_not_generic_fails_n2 :
    have : Fact (Nat.Prime 19) := ⟨by norm_num⟩
    (2 : ZMod 19) ≠ 0 ∧ ¬ (2 ≤ 1) ∧ (1 : Matrix (Fin 2) (Fin 2) (ZMod 19)).IsSymm ∧
      IsUnit (1 : Matrix (Fin 2) (Fin 2) (ZMod 19)).det ∧ (1 : ZMod 19) ≠ 0 ∧
      ¬ (pr (fun ω : Samp (Fin 2 → ZMod 19) (ZMod 19) =>
          ¬ LegOdd.Generic (1 : Matrix (Fin 2) (Fin 2) (ZMod 19)) (0 : Fin 2 → ZMod 19) 1
            ![ω.1, ω.2.1, ω.2.2.1] ω.2.2.2) ≤ 17 / Fintype.card (ZMod 19)) := by
  have hp : Fact (Nat.Prime 19) := ⟨by norm_num⟩
  have h2 : (2 : ZMod 19) ≠ 0 := two_ne_zero_19
  refine ⟨h2, by norm_num, Matrix.isSymm_one, by simp, one_ne_zero, ?_⟩
  have hall : ∀ ω : Samp (Fin 2 → ZMod 19) (ZMod 19),
      ¬ LegOdd.Generic (1 : Matrix (Fin 2) (Fin 2) (ZMod 19)) (0 : Fin 2 → ZMod 19) 1
        ![ω.1, ω.2.1, ω.2.2.1] ω.2.2.2 := by
    intro ω hg
    have := hg.ind.fintype_card_le_finrank
    simp at this
  have h1 : pr (fun ω : Samp (Fin 2 → ZMod 19) (ZMod 19) =>
      ¬ LegOdd.Generic (1 : Matrix (Fin 2) (Fin 2) (ZMod 19)) (0 : Fin 2 → ZMod 19) 1
        ![ω.1, ω.2.1, ω.2.2.1] ω.2.2.2) = 1 := by
    unfold pr
    simp only [hall, not_false_eq_true, ite_true, sum_const, card_univ, nsmul_eq_mul, mul_one]
    have : (0 : ℝ) < Fintype.card (Samp (Fin 2 → ZMod 19) (ZMod 19)) := by exact_mod_cast Fintype.card_pos
    field_simp
  rw [h1, ZMod.card]; norm_num

end LegGen

#print axioms LegGen.pr_Qstar
#print axioms LegGen.card_DH_zero
#print axioms LegGen.pr_not_generic
#print axioms LegGen.oddFail_le_one
#print axioms LegGen.theorem3_odd_random
#print axioms LegGen.pr_not_generic_content
#print axioms LegGen.theorem3_odd_random_content
#print axioms LegGen.pr_not_generic_fails_n2
