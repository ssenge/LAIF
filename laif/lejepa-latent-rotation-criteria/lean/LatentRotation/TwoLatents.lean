import LatentRotation.RootMeanSquare
import LatentRotation.Worlds

/-! # Theorem 1 and Proposition 5: two latents -/

open MeasureTheory ProbabilityTheory Matrix Finset

namespace LatentRotation

/-! ## Orthogonal 2 x 2 matrices -/

section Planar

variable {U : Matrix (Fin 2) (Fin 2) ℝ}

theorem planar (hU : U ∈ orthogonalGroup (Fin 2) ℝ) : U 0 0 ^ 2 + U 1 0 ^ 2 = 1 ∧
    ∃ δ : ℝ, (δ = 1 ∨ δ = -1) ∧ U 0 1 = -(δ * U 1 0) ∧ U 1 1 = δ * U 0 0 := by
  have h1 := col_sq hU 0
  have h2 := col_sq hU 1
  have h3 := col_mul hU 0 1
  rw [Fin.sum_univ_two] at h1 h2 h3
  rw [if_neg (by decide)] at h3
  refine ⟨h1, U 0 0 * U 1 1 - U 1 0 * U 0 1, ?_, ?_, ?_⟩
  · have : (U 0 0 * U 1 1 - U 1 0 * U 0 1 - 1) * (U 0 0 * U 1 1 - U 1 0 * U 0 1 + 1) = 0 := by
      linear_combination (U 0 1 ^ 2 + U 1 1 ^ 2) * h1 + h2 - (U 0 0 * U 0 1 + U 1 0 * U 1 1) * h3
    rcases mul_eq_zero.1 this with h | h
    · left; linarith
    · right; linarith
  · linear_combination (-U 0 1) * h1 + U 0 0 * h3
  · linear_combination (-U 1 1) * h1 + U 1 0 * h3

/-- `c` and `s` are the larger and the smaller absolute entry of the first column (and of the second one). -/
def Shape (U : Matrix (Fin 2) (Fin 2) ℝ) (c s : ℝ) : Prop :=
  0 ≤ s ∧ s ≤ c ∧ c ^ 2 + s ^ 2 = 1 ∧ ((|U 0 0| = c ∧ |U 1 0| = s) ∨ (|U 0 0| = s ∧ |U 1 0| = c))

theorem exists_shape (hU : U ∈ orthogonalGroup (Fin 2) ℝ) : ∃ c s, Shape U c s := by
  have h := (planar hU).1
  rcases le_total |U 1 0| |U 0 0| with h1 | h1
  · exact ⟨_, _, abs_nonneg _, h1, by simpa only [sq_abs] using h, Or.inl ⟨rfl, rfl⟩⟩
  · exact ⟨_, _, abs_nonneg _, h1, by simpa only [sq_abs, add_comm] using h, Or.inr ⟨rfl, rfl⟩⟩

theorem signed_iff (hU : U ∈ orthogonalGroup (Fin 2) ℝ) {c s : ℝ} (h : Shape U c s) : IsSignedPerm U ↔ s = 0 := by
  obtain ⟨h1, δ, hδ, h01, h11⟩ := planar hU
  obtain ⟨hs, hsc, hcs, hor⟩ := h
  constructor
  · rintro ⟨σ, t, ht, hU'⟩
    have hz : U 0 0 = 0 ∨ U 1 0 = 0 := by
      by_cases h0 : (0 : Fin 2) = σ 0
      · right; rw [hU', if_neg]; rw [← h0]; decide
      · left; rw [hU', if_neg h0]
    have hc : c ≠ 0 := by rintro rfl; nlinarith
    rcases hor with ⟨a0, a1⟩ | ⟨a0, a1⟩ <;> rcases hz with hz | hz <;> simp only [hz, abs_zero] at a0 a1
    · exact absurd a0.symm hc
    · exact a1.symm
    · exact a0.symm
    · exact absurd a1.symm hc
  · intro h0
    rcases hor with ⟨a0, a1⟩ | ⟨a0, a1⟩
    · rw [h0, abs_eq_zero] at a1
      refine signed_of hU 1 fun k i hk => ?_
      fin_cases k <;> fin_cases i <;> simp at hk ⊢
      · rw [h01, a1]; ring
      · exact a1
    · rw [h0, abs_eq_zero] at a0
      refine signed_of hU (Equiv.swap 0 1) fun k i hk => ?_
      fin_cases k <;> fin_cases i <;> simp at hk ⊢
      · exact a0
      · rw [h11, a0]; ring

/-- The rotation matrix with cosine `c` and sine `s`. -/
def rot (c s : ℝ) : Matrix (Fin 2) (Fin 2) ℝ := !![c, -s; s, c]

theorem rot_orth {c s : ℝ} (h : c ^ 2 + s ^ 2 = 1) : rot c s ∈ orthogonalGroup (Fin 2) ℝ := by
  refine mem_orth_of fun i j => ?_
  rw [Fin.sum_univ_two]
  fin_cases i <;> fin_cases j <;> simp [rot] <;> linarith

theorem rot_shape {c s : ℝ} (h : c ^ 2 + s ^ 2 = 1) (hs : 0 ≤ s) (hsc : s ≤ c) : Shape (rot c s) c s :=
  ⟨hs, hsc, h, Or.inl ⟨by simp [rot, abs_of_nonneg (hs.trans hsc)], by simp [rot, abs_of_nonneg hs]⟩⟩

theorem one_shape : Shape (1 : Matrix (Fin 2) (Fin 2) ℝ) 1 0 :=
  ⟨le_rfl, zero_le_one, by norm_num, Or.inl ⟨by simp, by simp⟩⟩

/-- A criterion that depends on `c` and `s` only and is smallest at `(1, 0)` is correct. -/
theorem planar_correct {F : Matrix (Fin 2) (Fin 2) ℝ → ℝ} {f : ℝ → ℝ → ℝ}
    (hF : ∀ U ∈ orthogonalGroup (Fin 2) ℝ, ∀ c s, Shape U c s → F U = f c s)
    (hf : ∀ c s, 0 < s → s ≤ c → c ^ 2 + s ^ 2 = 1 → f 1 0 < f c s) : Correct F := by
  have hc : ∀ c s : ℝ, 0 ≤ s → s ≤ c → c ^ 2 + s ^ 2 = 1 → f 1 0 ≤ f c s := fun c s h0 h1 h2 => by
    rcases h0.eq_or_lt with h | h
    · subst h
      have : c = 1 := by nlinarith
      rw [this]
    · exact (hf c s h h1 h2).le
  intro U
  constructor
  · intro hU
    obtain ⟨c, s, h⟩ := exists_shape hU.1
    rw [signed_iff hU.1 h]
    by_contra h0
    have h2 := hU.2 1 one_orth
    rw [hF U hU.1 c s h, hF 1 one_orth 1 0 one_shape] at h2
    exact absurd (hf c s (lt_of_le_of_ne h.1 (Ne.symm h0)) h.2.1 h.2.2.1) (not_lt.2 h2)
  · intro hU
    refine ⟨hU.orth, fun V hV => ?_⟩
    obtain ⟨c, s, h⟩ := exists_shape hU.orth
    obtain ⟨c', s', h'⟩ := exists_shape hV
    have h0 := (signed_iff hU.orth h).1 hU
    have hc1 : c = 1 := by
      have h2 := h.2.2.1
      have h3 := h.1.trans h.2.1
      rw [h0] at h2
      nlinarith
    rw [hF U hU.orth c s h, hF V hV c' s' h', h0, hc1]
    exact hc c' s' h'.1 h'.2.1 h'.2.2.1

/-- The largest angle between a column of `U` and the same column of `P`. If `U = P` times the rotation by `t`,
`|t| ≤ π`, it is `|t|`. -/
noncomputable def colAngle (U P : Matrix (Fin 2) (Fin 2) ℝ) : ℝ := ⨆ i, Real.arccos (∑ k, P k i * U k i)

/-- The angle of `U` to the nearest signed permutation is `θ`. -/
def NearestAngle (U : Matrix (Fin 2) (Fin 2) ℝ) (θ : ℝ) : Prop :=
  IsLeast {t | ∃ P, IsSignedPerm P ∧ t = colAngle U P} θ

theorem nearestAngle (hU : U ∈ orthogonalGroup (Fin 2) ℝ) {c s : ℝ} (h : Shape U c s) :
    NearestAngle U (Real.arccos c) := by
  obtain ⟨h1, δ, hδ, h01, h11⟩ := planar hU
  obtain ⟨hs, hsc, hcs, hor⟩ := h
  have hd : |δ| = 1 := by rcases hδ with h | h <;> rw [h] <;> simp
  have a01 : |U 0 1| = |U 1 0| := by rw [h01, abs_neg, abs_mul, hd, one_mul]
  have a11 : |U 1 1| = |U 0 0| := by rw [h11, abs_mul, hd, one_mul]
  have hval : ∀ (P : Matrix (Fin 2) (Fin 2) ℝ) (σ : Equiv.Perm (Fin 2)) (t : Fin 2 → ℝ),
      (∀ k i, P k i = if k = σ i then t i else 0) → ∀ i, ∑ k, P k i * U k i = t i * U (σ i) i := by
    intro P σ t hP i
    rw [sum_eq_single (σ i) (fun k _ hk => by rw [hP, if_neg hk, zero_mul]) (by simp), hP, if_pos rfl]
  constructor
  · -- the permutation that takes the larger entries
    obtain ⟨σ, hσ⟩ : ∃ σ : Equiv.Perm (Fin 2), ∀ i, |U (σ i) i| = c := by
      rcases hor with ⟨a0, a1⟩ | ⟨a0, a1⟩
      · exact ⟨1, fun i => by fin_cases i; exacts [a0, a11.trans a0]⟩
      · exact ⟨Equiv.swap 0 1, fun i => by fin_cases i; exacts [by simpa using a1, by simpa using a01.trans a1]⟩
    refine ⟨Matrix.of fun k i => if k = σ i then (if 0 ≤ U (σ i) i then 1 else -1) else 0,
      ⟨σ, fun i => if 0 ≤ U (σ i) i then 1 else -1, fun i => ?_, fun k i => rfl⟩, ?_⟩
    · dsimp only
      split_ifs
      exacts [Or.inl rfl, Or.inr rfl]
    · unfold colAngle
      have : ∀ i, ∑ k, (Matrix.of fun k i => if k = σ i then (if 0 ≤ U (σ i) i then (1 : ℝ) else -1) else 0) k i * U k i
          = c := fun i => by
        refine (hval _ σ (fun i => if 0 ≤ U (σ i) i then 1 else -1) (fun k i => rfl) i).trans ?_
        rw [← hσ i]
        split_ifs with hp
        · rw [one_mul, abs_of_nonneg hp]
        · rw [abs_of_neg (not_le.1 hp)]; ring
      simp_rw [this]
      exact (ciSup_const).symm
  · rintro t ⟨P, ⟨σ, t, ht, hP⟩, rfl⟩
    have h2 : ∑ k, P k 0 * U k 0 ≤ c := by
      rw [hval P σ t hP]
      have h3 : |U (σ 0) 0| ≤ c := by
        have : σ 0 = 0 ∨ σ 0 = 1 := by omega
        rcases hor with ⟨a0, a1⟩ | ⟨a0, a1⟩ <;> rcases this with h | h <;> rw [h] <;> linarith
      have h4 := abs_le.1 h3
      rcases ht 0 with h | h <;> rw [h] <;> linarith
    exact (Real.arccos_le_arccos h2).trans
      (le_ciSup (f := fun i => Real.arccos (∑ k, P k i * U k i)) (Set.finite_range _).bddAbove 0)

end Planar

/-! ## Values of the criteria -/

section Values

variable {S B C : Type*} [Fintype S] [Fintype B] [Fintype C]
  {ν : Fin 2 → Measure ℝ} [∀ i, IsProbabilityMeasure (ν i)] [∀ i, NullSingletonClass (ν i)]
  (hs : ∀ i, (ν i).map (fun t => -t) = ν i) {ψ : ℝ → ℝ}

theorem abs_pair (p q : ℝ) : |p + q| + |p - q| = 2 * max |p| |q| := by
  rcases le_total |p| |q| with h | h
  · rw [max_eq_right h]
    rcases abs_cases p with ⟨a, _⟩ | ⟨a, _⟩ <;> rcases abs_cases q with ⟨b, _⟩ | ⟨b, _⟩ <;>
      rcases abs_cases (p + q) with ⟨c, _⟩ | ⟨c, _⟩ <;> rcases abs_cases (p - q) with ⟨d, _⟩ | ⟨d, _⟩ <;> linarith
  · rw [max_eq_left h]
    rcases abs_cases p with ⟨a, _⟩ | ⟨a, _⟩ <;> rcases abs_cases q with ⟨b, _⟩ | ⟨b, _⟩ <;>
      rcases abs_cases (p + q) with ⟨c, _⟩ | ⟨c, _⟩ <;> rcases abs_cases (p - q) with ⟨d, _⟩ | ⟨d, _⟩ <;> linarith

/-- The sum of the absolute entries for given derivatives `e₁`, `e₂`. -/
theorem abs_sum (α : S → ℝ) (ρ : ℝ) (β : B → ℝ) (γ : C → ℝ) {U : Matrix (Fin 2) (Fin 2) ℝ}
    (hU : U ∈ orthogonalGroup (Fin 2) ℝ) (e₁ e₂ : ℝ) : ∑ r, ∑ i, |(sJ α ρ β γ e₁ e₂ * U) r i|
      = (∑ r, |α r|) * (|e₁ * U 0 0 + ρ * e₂ * U 1 0| + |e₂ * (ρ * U 0 0) - e₁ * U 1 0|)
        + (∑ r, |β r| + ∑ r, |γ r|) * (|U 0 0| + |U 1 0|) := by
  obtain ⟨h1, δ, hδ, h01, h11⟩ := planar hU
  have hd : |δ| = 1 := by rcases hδ with h | h <;> rw [h] <;> simp
  rw [Fintype.sum_sum_type, Fintype.sum_sum_type, sum_mul, add_mul, sum_mul, sum_mul]
  congr 1
  · refine sum_congr rfl fun r _ => ?_
    simp only [Fin.sum_univ_two, Matrix.mul_apply, sJ, Matrix.of_apply, Sum.elim_inl, cons_val_zero, cons_val_one]
    rw [h01, h11, show α r * e₁ * U 0 0 + α r * (ρ * e₂) * U 1 0 = α r * (e₁ * U 0 0 + ρ * e₂ * U 1 0) by ring,
      show α r * e₁ * -(δ * U 1 0) + α r * (ρ * e₂) * (δ * U 0 0) = α r * (δ * (e₂ * (ρ * U 0 0) - e₁ * U 1 0)) by ring,
      abs_mul, abs_mul, abs_mul, hd]
    ring
  congr 1
  · refine sum_congr rfl fun r _ => ?_
    simp only [Fin.sum_univ_two, Matrix.mul_apply, sJ, Matrix.of_apply, Sum.elim_inl, Sum.elim_inr, cons_val_zero,
      cons_val_one, zero_mul, add_zero]
    rw [h01, abs_mul, abs_mul, abs_neg, abs_mul, hd]
    ring
  · refine sum_congr rfl fun r _ => ?_
    simp only [Fin.sum_univ_two, Matrix.mul_apply, sJ, Matrix.of_apply, Sum.elim_inr, cons_val_zero,
      cons_val_one, zero_mul, zero_add]
    rw [h11, abs_mul, abs_mul, abs_mul, hd]
    ring

include hs in
theorem l1_value {a b : ℝ} (hψm : Measurable ψ) (hψ : TwoVal ψ a b) (α : S → ℝ) (ρ : ℝ) (β : B → ℝ) (γ : C → ℝ)
    {U : Matrix (Fin 2) (Fin 2) ℝ} (hU : U ∈ orthogonalGroup (Fin 2) ℝ) :
    l1 (Measure.pi ν) (fun z => sJ α ρ β γ (ψ (z 0)) (ψ (z 1))) U
      = (∑ r, |α r|) * ((|a * U 0 0 + ρ * a * U 1 0| + |a * (ρ * U 0 0) - a * U 1 0|)
          + (|a * U 0 0 + ρ * b * U 1 0| + |b * (ρ * U 0 0) - a * U 1 0|)
          + (|b * U 0 0 + ρ * a * U 1 0| + |a * (ρ * U 0 0) - b * U 1 0|)
          + (|b * U 0 0 + ρ * b * U 1 0| + |b * (ρ * U 0 0) - b * U 1 0|)) / 4
        + (∑ r, |β r| + ∑ r, |γ r|) * (|U 0 0| + |U 1 0|) := by
  have h := (coin_int hs hψm hψ (fun x y => ∑ r, ∑ i, |(sJ α ρ β γ x y * U) r i|) (by
    have := continuous_sJ α ρ β γ
    simp only [Matrix.mul_apply]
    fun_prop)).2
  refine h.trans ?_
  simp only [abs_sum α ρ β γ hU]
  ring

end Values

/-! ## Theorem 1 -/

section Abs

/-- `ℓ1` as a function of the larger and the smaller entry. -/
noncomputable def f1 (A ρ B c s : ℝ) : ℝ := A * (c + max s (ρ * c)) + B * (c + s)

variable {A ρ B ω : ℝ}

theorem f1_one (hρ : 0 < ρ) : f1 A ρ B 1 0 = A * (1 + ρ) + B := by
  rw [f1, mul_one, max_eq_right hρ.le]; ring

theorem f1_high (hA : 0 ≤ A) (hB : 0 < B) (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) (hω : 0 < ω) (hω2 : ω ^ 2 = 1 + ρ ^ 2) {c s : ℝ}
    (hs : 0 ≤ s) (hsc : s ≤ c) (hcs : c ^ 2 + s ^ 2 = 1) (h : ρ * c ≤ s) :
    (A + B) * (1 + ρ) ≤ ω * f1 A ρ B c s ∧ (ρ * c < s → (A + B) * (1 + ρ) < ω * f1 A ρ B c s) := by
  have hc : 0 < c := by nlinarith
  have hAB : 0 < A + B := by linarith
  have e : ω * f1 A ρ B c s = (A + B) * (ω * (c + s)) := by rw [f1, max_eq_left h]; ring
  have h1 : (ω * (c + s)) ^ 2 - (1 + ρ) ^ 2 = 2 * ((s - ρ * c) * (c - ρ * s)) := by
    rw [mul_pow, hω2]; linear_combination (1 + ρ ^ 2 + 2 * ρ) * hcs
  have h2 : ρ * s ≤ s := by nlinarith
  have h3 : 0 ≤ ω * (c + s) := by positivity
  rw [e]
  constructor
  · refine mul_le_mul_of_nonneg_left ?_ hAB.le
    refine le_of_sq_le_sq ?_ h3
    nlinarith [mul_nonneg (sub_nonneg.2 h) (sub_nonneg.2 (h2.trans hsc))]
  · intro hlt
    refine mul_lt_mul_of_pos_left ?_ hAB
    refine lt_of_pow_lt_pow_left₀ 2 h3 ?_
    have h4 : ρ * s < c := by
      rcases hρ1.eq_or_lt with h5 | h5
      · subst h5; exfalso; linarith
      · have : 0 < s := lt_of_le_of_lt (by positivity) hlt
        nlinarith
    nlinarith [mul_pos (sub_pos.2 hlt) (sub_pos.2 h4)]
where
  le_of_sq_le_sq {x y : ℝ} (h : x ^ 2 ≤ y ^ 2) (hy : 0 ≤ y) : x ≤ y := (abs_le_of_sq_le_sq' h hy).2

/-- On the first piece `f1` is a combination of its two end values with weights of sum at least one. -/
theorem f1_low (hρ : 0 < ρ) (hω1 : 1 ≤ ω) (hω2 : ω ^ 2 = 1 + ρ ^ 2) {c s : ℝ}
    (hs : 0 ≤ s) (hcs : c ^ 2 + s ^ 2 = 1) (h : s ≤ ρ * c) :
    ∃ u v : ℝ, 0 ≤ u ∧ 0 ≤ v ∧ 1 ≤ v + ω * u ∧ s = ρ * u ∧ c = v + u ∧
      f1 A ρ B c s = v * (A * (1 + ρ) + B) + u * ((A + B) * (1 + ρ)) := by
  have hu : s = ρ * (s / ρ) := by field_simp
  have hu0 : 0 ≤ s / ρ := by positivity
  have huc : s / ρ ≤ c := by rw [div_le_iff₀ hρ]; linarith
  refine ⟨s / ρ, c - s / ρ, hu0, sub_nonneg.2 huc, ?_, hu, by ring, ?_⟩
  · set u := s / ρ with hudef
    have h1 : (c + (ω - 1) * u) ^ 2 - 1 = (ω - 1) * u * (2 * (c - u)) := by
      rw [hu] at hcs
      linear_combination hcs + u ^ 2 * hω2
    have h2 : 0 ≤ (ω - 1) * u * (2 * (c - u)) :=
      mul_nonneg (mul_nonneg (sub_nonneg.2 hω1) hu0) (by linarith)
    have h3 : 0 ≤ c + (ω - 1) * u := add_nonneg (hu0.trans huc) (mul_nonneg (sub_nonneg.2 hω1) hu0)
    nlinarith
  · rw [f1, max_eq_right h]
    nth_rewrite 1 [hu]
    ring

theorem abs_twoVal : TwoVal (deriv fun t : ℝ => |t|) 1 (-1) := by
  intro t ht
  rcases lt_or_gt_of_ne ht with h | h
  · exact Or.inr ⟨(hasDerivAt_abs_neg h).deriv, (hasDerivAt_abs_pos (neg_pos.2 h)).deriv⟩
  · exact Or.inl ⟨(hasDerivAt_abs_pos h).deriv, (hasDerivAt_abs_neg (neg_neg_iff_pos.2 h)).deriv⟩

theorem abs_diff {t : ℝ} (ht : t ≠ 0) : DifferentiableAt ℝ (fun t : ℝ => |t|) t := by
  rcases lt_or_gt_of_ne ht with h | h
  exacts [(hasDerivAt_abs_neg h).differentiableAt, (hasDerivAt_abs_pos h).differentiableAt]

variable {S B' C : Type*} [Fintype S] [Fintype B'] [Fintype C]
  {ν : Fin 2 → Measure ℝ} [∀ i, IsProbabilityMeasure (ν i)] [∀ i, NullSingletonClass (ν i)]

/-- The Jacobian of the family with `|z₁|`, `|z₂|`, at almost every `z`. -/
theorem abs_jac (α : S → ℝ) (ρ : ℝ) (β : B' → ℝ) (γ : C → ℝ) :
    ∀ᵐ z ∂(Measure.pi ν), DifferentiableAt ℝ (world (fun t => |t|) α ρ β γ) z ∧
      jac (world (fun t => |t|) α ρ β γ) z
        = sJ α ρ β γ (deriv (fun t : ℝ => |t|) (z 0)) (deriv (fun t : ℝ => |t|) (z 1)) := by
  filter_upwards [ae_ne (ν := ν)] with z hz
  exact world_jac _ α ρ β γ fun i => abs_diff (hz i)

variable (hs : ∀ i, (ν i).map (fun t => -t) = ν i) {α : S → ℝ} (hα : ∀ r, 0 < α r) {β : B' → ℝ} {γ : C → ℝ}
include hs

omit [∀ i, IsProbabilityMeasure (ν i)] [∀ i, NullSingletonClass (ν i)] hs in
theorem strengths_pos [Nonempty B'] (hβ : ∀ r, β r ≠ 0) : 0 < ∑ r, |β r| + ∑ r, |γ r| :=
  add_pos_of_pos_of_nonneg (sum_pos (fun r _ => abs_pos.2 (hβ r)) univ_nonempty) (sum_nonneg fun r _ => abs_nonneg _)

include hα in
theorem abs_l1_value (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) {U : Matrix (Fin 2) (Fin 2) ℝ} (hU : U ∈ orthogonalGroup (Fin 2) ℝ)
    {c s : ℝ} (h : Shape U c s) : l1 (Measure.pi ν) (jac (world (fun t => |t|) α ρ β γ)) U
      = f1 (∑ r, α r) ρ (∑ r, |β r| + ∑ r, |γ r|) c s := by
  rw [l1_congr ((abs_jac α ρ β γ).mono fun z hz => hz.2), l1_value hs (measurable_deriv _) abs_twoVal α ρ β γ hU]
  have hαs : ∑ r, |α r| = ∑ r, α r := sum_congr rfl fun r _ => abs_of_pos (hα r)
  have e1 := abs_pair (U 0 0) (ρ * U 1 0)
  have e2 := abs_pair (ρ * U 0 0) (U 1 0)
  have n1 : |-U 0 0 - ρ * U 1 0| = |U 0 0 + ρ * U 1 0| := by rw [← abs_neg]; congr 1; ring
  have n2 : |-U 0 0 + ρ * U 1 0| = |U 0 0 - ρ * U 1 0| := by rw [← abs_neg]; congr 1; ring
  have n3 : |-(ρ * U 0 0) - U 1 0| = |ρ * U 0 0 + U 1 0| := by rw [← abs_neg]; congr 1; ring
  have n4 : |-(ρ * U 0 0) + U 1 0| = |ρ * U 0 0 - U 1 0| := by rw [← abs_neg]; congr 1; ring
  have r1 : (1 : ℝ) * U 0 0 + ρ * 1 * U 1 0 = U 0 0 + ρ * U 1 0 := by ring
  have r2 : (1 : ℝ) * (ρ * U 0 0) - 1 * U 1 0 = ρ * U 0 0 - U 1 0 := by ring
  have r3 : (1 : ℝ) * U 0 0 + ρ * (-1) * U 1 0 = U 0 0 - ρ * U 1 0 := by ring
  have r4 : (-1 : ℝ) * (ρ * U 0 0) - 1 * U 1 0 = -(ρ * U 0 0) - U 1 0 := by ring
  have r5 : (-1 : ℝ) * U 0 0 + ρ * 1 * U 1 0 = -U 0 0 + ρ * U 1 0 := by ring
  have r6 : (1 : ℝ) * (ρ * U 0 0) - (-1) * U 1 0 = ρ * U 0 0 + U 1 0 := by ring
  have r7 : (-1 : ℝ) * U 0 0 + ρ * (-1) * U 1 0 = -U 0 0 - ρ * U 1 0 := by ring
  have r8 : (-1 : ℝ) * (ρ * U 0 0) - (-1) * U 1 0 = -(ρ * U 0 0) + U 1 0 := by ring
  rw [hαs, r1, r2, r3, r4, r5, r6, r7, r8, n1, n2, n3, n4]
  rw [abs_mul, abs_of_pos hρ] at e1 e2
  obtain ⟨hs0, hsc, hcs, hor⟩ := h
  have hρs : ρ * s ≤ c := by nlinarith
  have hsum : (|U 0 0 + ρ * U 1 0| + |U 0 0 - ρ * U 1 0|) + (|ρ * U 0 0 + U 1 0| + |ρ * U 0 0 - U 1 0|)
      = 2 * (c + max s (ρ * c)) := by
    rw [e1, e2]
    rcases hor with ⟨a0, a1⟩ | ⟨a0, a1⟩ <;> rw [a0, a1]
    · rw [max_eq_left hρs, max_comm (ρ * c)]; ring
    · rw [max_eq_right hρs]; ring
  have hsum2 : |U 0 0| + |U 1 0| = c + s := by
    rcases hor with ⟨a0, a1⟩ | ⟨a0, a1⟩ <;> rw [a0, a1]
    ring
  rw [hsum2, f1]
  linear_combination (∑ r, α r) / 2 * hsum

omit [∀ i, IsProbabilityMeasure (ν i)] [∀ i, NullSingletonClass (ν i)] [Fintype S] [Fintype B'] [Fintype C] hs in
theorem omega_facts (hρ : 0 < ρ) : 1 < √(1 + ρ ^ 2) ∧ √(1 + ρ ^ 2) ^ 2 = 1 + ρ ^ 2 := by
  have h : √(1 + ρ ^ 2) ^ 2 = 1 + ρ ^ 2 := Real.sq_sqrt (by positivity)
  refine ⟨?_, h⟩
  have h0 := Real.sqrt_nonneg (1 + ρ ^ 2)
  have : 0 < ρ ^ 2 := by positivity
  nlinarith

/-- **Theorem 1**, assumptions: `x` determines `z`, `x` is differentiable at almost every `z`, the derivatives are
square integrable, and (A1) and (A2) hold. -/
theorem abs_assumptions [Nonempty B'] [Nonempty C] (hα : ∀ r, 0 < α r) (hρ : 0 < ρ) (hβ : ∀ r, β r ≠ 0)
    (hγ : ∀ r, γ r ≠ 0) : Function.Injective (world (fun t => |t|) α ρ β γ) ∧
      (∀ᵐ z ∂(Measure.pi ν), DifferentiableAt ℝ (world (fun t => |t|) α ρ β γ) z) ∧
      SqInt (Measure.pi ν) (jac (world (fun t => |t|) α ρ β γ)) ∧
      A1 (Measure.pi ν) (jac (world (fun t => |t|) α ρ β γ)) ∧
      A2 (Measure.pi ν) (jac (world (fun t => |t|) α ρ β γ)) := by
  have hJ := (abs_jac (ν := ν) α ρ β γ).mono fun z hz => hz.2
  have h := sJ_assumptions hs (measurable_deriv _) abs_twoVal α ρ β γ (by norm_num) (fun r => (hα r).ne') hρ.ne' hβ hγ
  exact ⟨world_injective _ α ρ hβ hγ, (abs_jac α ρ β γ).mono fun z hz => hz.1,
    sqInt_congr hJ (sJ_sqInt hs (measurable_deriv _) abs_twoVal α ρ β γ), A1_congr hJ h.1, A2_congr hJ h.2⟩

/-- **Theorem 1**, first case: with `A = Σ α_r`, `B = Σ |β_r| + Σ |γ_r|` and `ω = (1 + ρ²)^(1/2)`, the minimizers of `ℓ1`
are exactly the signed permutations if `A (1 + ρ)(ω - 1) < B (1 + ρ - ω)`. -/
theorem l1_correct [Nonempty B'] [Nonempty C] (hα : ∀ r, 0 < α r) (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) (hβ : ∀ r, β r ≠ 0)
    (h : (∑ r, α r) * (1 + ρ) * (√(1 + ρ ^ 2) - 1) < (∑ r, |β r| + ∑ r, |γ r|) * (1 + ρ - √(1 + ρ ^ 2))) :
    Correct (l1 (Measure.pi ν) (jac (world (fun t => |t|) α ρ β γ))) := by
  have hA : 0 ≤ ∑ r, α r := sum_nonneg fun r _ => (hα r).le
  have hB : 0 < ∑ r, |β r| + ∑ r, |γ r| := strengths_pos hβ
  obtain ⟨hω1, hω2⟩ := omega_facts hρ
  refine planar_correct (f := f1 (∑ r, α r) ρ (∑ r, |β r| + ∑ r, |γ r|))
    (fun U hU c s hsh => abs_l1_value hs hα hρ hρ1 hU hsh) fun c s hs0 hsc hcs => ?_
  set A := ∑ r, α r
  set B := ∑ r, |β r| + ∑ r, |γ r|
  set ω := √(1 + ρ ^ 2)
  rw [f1_one hρ]
  have hlt : ω * (A * (1 + ρ) + B) < (A + B) * (1 + ρ) := by linarith
  have h1 : 0 < A * (1 + ρ) + B := by positivity
  rcases le_total s (ρ * c) with hr | hr
  · obtain ⟨u, v, hu, hv, huv, hsu, -, hf⟩ := f1_low (A := A) (B := B) hρ hω1.le hω2 hs0.le hcs hr
    have hu' : 0 < u := by
      rcases hu.eq_or_lt with h0 | h0
      · rw [← h0, mul_zero] at hsu; exact absurd hsu hs0.ne'
      · exact h0
    rw [hf]
    nlinarith [mul_lt_mul_of_pos_left hlt hu', mul_le_mul_of_nonneg_right huv h1.le]
  · have h2 := (f1_high hA hB hρ hρ1 (by linarith) hω2 hs0.le hsc hcs hr).1
    exact lt_of_mul_lt_mul_left (hlt.trans_le h2) (by linarith)

/-- **Theorem 1**, second case: if `A (1 + ρ)(ω - 1) > B (1 + ρ - ω)`, every minimizer of `ℓ1` has the angle `arctan ρ`
to the nearest signed permutation, and minimizers exist. -/
theorem l1_fails [Nonempty B'] [Nonempty C] (hα : ∀ r, 0 < α r) (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) (hβ : ∀ r, β r ≠ 0)
    (h : (∑ r, |β r| + ∑ r, |γ r|) * (1 + ρ - √(1 + ρ ^ 2)) < (∑ r, α r) * (1 + ρ) * (√(1 + ρ ^ 2) - 1)) :
    (∀ U, IsMinimizer (l1 (Measure.pi ν) (jac (world (fun t => |t|) α ρ β γ))) U → NearestAngle U (Real.arctan ρ)) ∧
      ∃ U, IsMinimizer (l1 (Measure.pi ν) (jac (world (fun t => |t|) α ρ β γ))) U := by
  have hA : 0 ≤ ∑ r, α r := sum_nonneg fun r _ => (hα r).le
  have hB : 0 < ∑ r, |β r| + ∑ r, |γ r| := strengths_pos hβ
  have hω3 := Real.arctan_eq_arccos hρ.le
  obtain ⟨hω1, hω2⟩ := omega_facts hρ
  have hval : ∀ U ∈ orthogonalGroup (Fin 2) ℝ, ∀ c s, Shape U c s →
      l1 (Measure.pi ν) (jac (world (fun t => |t|) α ρ β γ)) U = f1 (∑ r, α r) ρ (∑ r, |β r| + ∑ r, |γ r|) c s :=
    fun U hU c s hsh => abs_l1_value hs hα hρ hρ1 hU hsh
  set A := ∑ r, α r
  set B := ∑ r, |β r| + ∑ r, |γ r|
  set ω := √(1 + ρ ^ 2)
  have hω0 : 0 < ω := by linarith
  have hlt : (A + B) * (1 + ρ) < ω * (A * (1 + ρ) + B) := by linarith
  have h0 : 0 < (A + B) * (1 + ρ) := by positivity
  have hstrict : ∀ c s, 0 ≤ s → s ≤ c → c ^ 2 + s ^ 2 = 1 →
      (A + B) * (1 + ρ) ≤ ω * f1 A ρ B c s ∧ (s ≠ ρ * c → (A + B) * (1 + ρ) < ω * f1 A ρ B c s) := by
    intro c s hs0 hsc hcs
    rcases le_total s (ρ * c) with hr | hr
    · obtain ⟨u, v, hu, hv, huv, hsu, hcu, hf⟩ := f1_low (A := A) (B := B) hρ hω1.le hω2 hs0 hcs hr
      have e1 := mul_le_mul_of_nonneg_right huv h0.le
      have e2 := mul_le_mul_of_nonneg_left hlt.le hv
      rw [hf]
      refine ⟨by linarith, fun hne => ?_⟩
      have hv' : 0 < v := by
        rcases hv.eq_or_lt with h1 | h1
        · exact absurd (by rw [hsu, hcu, ← h1, zero_add]) hne
        · exact h1
      have e3 := mul_lt_mul_of_pos_left hlt hv'
      linarith
    · have h2 := f1_high hA hB hρ hρ1 hω0 hω2 hs0 hsc hcs hr
      exact ⟨h2.1, fun hne => h2.2 (lt_of_le_of_ne hr (Ne.symm hne))⟩
  -- the point `(1/ω, ρ/ω)`
  have hp : (ω⁻¹) ^ 2 + (ρ * ω⁻¹) ^ 2 = 1 := by
    have : (ω⁻¹) ^ 2 + (ρ * ω⁻¹) ^ 2 = (1 + ρ ^ 2) * (ω ^ 2)⁻¹ := by rw [← inv_pow]; ring
    rw [this, hω2, mul_inv_cancel₀ (by positivity)]
  have hp0 : 0 ≤ ρ * ω⁻¹ := by positivity
  have hpc : ρ * ω⁻¹ ≤ ω⁻¹ := by nlinarith [inv_pos.2 hω0]
  have hUo := rot_orth hp
  have hUv := hval _ hUo _ _ (rot_shape hp hp0 hpc)
  have hUe : ω * f1 A ρ B ω⁻¹ (ρ * ω⁻¹) = (A + B) * (1 + ρ) := by
    rw [f1, max_self]
    field_simp
  refine ⟨fun U hU => ?_, rot ω⁻¹ (ρ * ω⁻¹), hUo, fun V hV => ?_⟩
  · obtain ⟨c, s, hsh⟩ := exists_shape hU.1
    have h1 := hU.2 _ hUo
    rw [hUv, hval U hU.1 c s hsh] at h1
    have h2 : s = ρ * c := by
      by_contra hne
      have h3 := (hstrict c s hsh.1 hsh.2.1 hsh.2.2.1).2 hne
      rw [← hUe] at h3
      exact absurd (lt_of_mul_lt_mul_left h3 hω0.le) (not_lt.2 h1)
    have hc : c = ω⁻¹ := by
      have h3 := hsh.2.2.1
      have h4 : 0 ≤ c := hsh.1.trans hsh.2.1
      rw [h2] at h3
      have h5 : (c * ω) ^ 2 = 1 := by rw [mul_pow, hω2]; linarith
      have h6 : c * ω = 1 := by
        have : 0 ≤ c * ω := by positivity
        nlinarith
      exact eq_inv_of_mul_eq_one_left h6
    rw [hω3, ← hc]
    exact nearestAngle hU.1 hsh
  · obtain ⟨c, s, hsh⟩ := exists_shape hV
    rw [hUv, hval V hV c s hsh]
    have h1 := (hstrict c s hsh.1 hsh.2.1 hsh.2.2.1).1
    rw [← hUe] at h1
    exact le_of_mul_le_mul_left h1 hω0

omit [∀ i, IsProbabilityMeasure (ν i)] [∀ i, NullSingletonClass (ν i)] [Fintype S] [Fintype B'] [Fintype C] hs in
/-- **Theorem 1**, `ρ = 1`: the condition is `A < B / 2^(1/2)`. -/
theorem condition_one (A B : ℝ) :
    A * (1 + 1) * (√(1 + 1 ^ 2) - 1) < B * (1 + 1 - √(1 + 1 ^ 2)) ↔ A < B / √2 := by
  have h2 : (0 : ℝ) < √2 := by positivity
  have h3 : √2 ^ 2 = (2 : ℝ) := Real.sq_sqrt (by norm_num)
  have h1 : (1 : ℝ) < √2 := by nlinarith
  rw [show (1 : ℝ) + 1 ^ 2 = 2 by norm_num, lt_div_iff₀ h2]
  have e : B * (1 + 1 - √2) - A * (1 + 1) * (√2 - 1) = √2 * (√2 - 1) * (B - A * √2) := by
    linear_combination (A * √2 - A - B) * h3
  have hp : 0 < √2 * (√2 - 1) := mul_pos h2 (sub_pos.2 h1)
  constructor
  · intro h
    have : 0 < √2 * (√2 - 1) * (B - A * √2) := by linarith
    have := pos_of_mul_pos_of_pos_left' this hp
    linarith
  · intro h
    have := mul_pos hp (sub_pos.2 h)
    linarith
where
  pos_of_mul_pos_of_pos_left' {x y : ℝ} (h : 0 < x * y) (hx : 0 < x) : 0 < y := (mul_pos_iff_of_pos_left hx).1 h

/-- In the family of Theorem 1 all `G_r` are diagonal. -/
theorem abs_diagonal (r : S ⊕ (B' ⊕ C)) (k l : Fin 2) (hkl : k ≠ l) :
    energy (Measure.pi ν) (jac (world (fun t => |t|) α ρ β γ)) r k l = 0 := by
  rw [energy_congr ((abs_jac (ν := ν) α ρ β γ).mono fun z hz => hz.2),
    sJ_energy hs (measurable_deriv _) abs_twoVal α ρ β γ]
  rcases r with r | r | r
  · fin_cases k <;> fin_cases l
    · exact absurd rfl hkl
    · simp only [sJ, Matrix.of_apply, Sum.elim_inl]; simp
    · simp only [sJ, Matrix.of_apply, Sum.elim_inl]; simp
    · exact absurd rfl hkl
  all_goals fin_cases k <;> fin_cases l <;> first | exact absurd rfl hkl | simp [sJ]

/-- **Theorem 1**, last sentence: the root mean square criterion is correct for all strengths. -/
theorem abs_rms_correct [Nonempty B'] [Nonempty C] (hα : ∀ r, 0 < α r) (hρ : 0 < ρ) (hβ : ∀ r, β r ≠ 0)
    (hγ : ∀ r, γ r ≠ 0) : Correct (rms (Measure.pi ν) (jac (world (fun t => |t|) α ρ β γ))) := by
  have hJ := (abs_jac (ν := ν) α ρ β γ).mono fun z hz => hz.2
  refine (rms_correct_iff (abs_assumptions hs hα hρ hβ hγ).2.2.1 (abs_diagonal hs)).2.2 ?_
  have hE2 := sJ_energy hs (measurable_deriv _) abs_twoVal α ρ β γ
  intro k l h
  obtain ⟨r⟩ := ‹Nonempty B'›
  have h1 := h (Sum.inr (Sum.inl r))
  rw [energy_congr hJ, hE2, hE2] at h1
  have h2 := mul_self_pos.2 (hβ r)
  fin_cases k <;> fin_cases l
  · rfl
  · simp [sJ] at h1; linarith
  · simp [sJ] at h1; linarith
  · rfl

end Abs

/-! ## Proposition 5 -/

section Relu

theorem relu_deriv {t : ℝ} (ht : t ≠ 0) :
    HasDerivAt (fun t : ℝ => max t 0) (if 0 < t then 1 else 0) t := by
  rcases lt_or_gt_of_ne ht with h | h
  · rw [if_neg h.not_gt]
    refine (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq ?_
    filter_upwards [Iio_mem_nhds h] with x hx
    exact max_eq_right (le_of_lt hx)
  · rw [if_pos h]
    refine (hasDerivAt_id t).congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds h] with x hx
    exact max_eq_left (le_of_lt hx)

theorem relu_twoVal : TwoVal (deriv fun t : ℝ => max t 0) 1 0 := by
  intro t ht
  rw [(relu_deriv ht).deriv, (relu_deriv (neg_ne_zero.2 ht)).deriv]
  rcases lt_or_gt_of_ne ht with h | h
  · exact Or.inr ⟨if_neg h.not_gt, if_pos (neg_pos.2 h)⟩
  · exact Or.inl ⟨if_pos h, if_neg (not_lt.2 (neg_nonpos.2 h.le))⟩

variable {B C : Type*} [Fintype B] [Fintype C]
  {ν : Fin 2 → Measure ℝ} [∀ i, IsProbabilityMeasure (ν i)] [∀ i, NullSingletonClass (ν i)]

theorem relu_jac (n : ℕ) (β : B → ℝ) (γ : C → ℝ) :
    ∀ᵐ z ∂(Measure.pi ν), DifferentiableAt ℝ (world (fun t => max t 0) (fun _ : Fin n => 1) 1 β γ) z ∧
      jac (world (fun t => max t 0) (fun _ : Fin n => 1) 1 β γ) z
        = sJ (fun _ : Fin n => 1) 1 β γ (deriv (fun t : ℝ => max t 0) (z 0)) (deriv (fun t : ℝ => max t 0) (z 1)) := by
  filter_upwards [ae_ne (ν := ν)] with z hz
  exact world_jac _ _ 1 β γ fun i => (relu_deriv (hz i)).differentiableAt

variable (hs : ∀ i, (ν i).map (fun t => -t) = ν i) (n : ℕ) {β : B → ℝ} {γ : C → ℝ}
include hs

/-- In the family of Proposition 5 `x` determines `z`, and (A1) and (A2) hold. -/
theorem relu_assumptions [Nonempty B] [Nonempty C] (hβ : ∀ r, β r ≠ 0) (hγ : ∀ r, γ r ≠ 0) :
    Function.Injective (world (fun t => max t 0) (fun _ : Fin n => 1) 1 β γ) ∧
      SqInt (Measure.pi ν) (jac (world (fun t => max t 0) (fun _ : Fin n => 1) 1 β γ)) ∧
      A1 (Measure.pi ν) (jac (world (fun t => max t 0) (fun _ : Fin n => 1) 1 β γ)) ∧
      A2 (Measure.pi ν) (jac (world (fun t => max t 0) (fun _ : Fin n => 1) 1 β γ)) := by
  have hJ := (relu_jac (ν := ν) n β γ).mono fun z hz => hz.2
  have h := sJ_assumptions hs (measurable_deriv _) relu_twoVal (fun _ : Fin n => 1) 1 β γ (by norm_num)
    (fun _ => one_ne_zero) one_ne_zero hβ hγ
  exact ⟨world_injective _ _ 1 hβ hγ, sqInt_congr hJ (sJ_sqInt hs (measurable_deriv _) relu_twoVal _ 1 β γ),
    A1_congr hJ h.1, A2_congr hJ h.2⟩

theorem relu_l1_correct [Nonempty B] [Nonempty C] (hβ : ∀ r, β r ≠ 0) :
    Correct (l1 (Measure.pi ν) (jac (world (fun t => max t 0) (fun _ : Fin n => 1) 1 β γ))) := by
  have hB : 0 < ∑ r, |β r| + ∑ r, |γ r| := strengths_pos hβ
  refine planar_correct (f := fun c s => n * (c + s / 2) + (∑ r, |β r| + ∑ r, |γ r|) * (c + s)) ?_ ?_
  · intro U hU c s h
    rw [l1_congr ((relu_jac n β γ).mono fun z hz => hz.2), l1_value hs (measurable_deriv _) relu_twoVal _ 1 β γ hU]
    have e1 := abs_pair (U 0 0) (U 1 0)
    simp only [one_mul, zero_mul, mul_zero, add_zero, zero_add, sub_zero, zero_sub, abs_neg, abs_zero, mul_one, abs_one,
      sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    obtain ⟨hs0, hsc, hcs, hor⟩ := h
    have e2 : |U 0 0 + U 1 0| + |U 0 0 - U 1 0| = 2 * c := by
      rw [e1]
      rcases hor with ⟨a0, a1⟩ | ⟨a0, a1⟩ <;> rw [a0, a1]
      · rw [max_eq_left hsc]
      · rw [max_eq_right hsc]
    have e3 : |U 0 0| + |U 1 0| = c + s := by
      rcases hor with ⟨a0, a1⟩ | ⟨a0, a1⟩ <;> rw [a0, a1]
      ring
    linear_combination (n : ℝ) / 4 * e2 + ((n : ℝ) / 2 + (∑ r, |β r| + ∑ r, |γ r|)) * e3
  · intro c s h0 h1 h2
    have hc : 0 < c := by linarith
    have h3 : 1 < c + s := by nlinarith [mul_pos hc h0]
    have h4 : 1 ≤ c + s / 2 := by nlinarith [mul_pos hc h0, mul_le_mul_of_nonneg_right h1 h0.le]
    have h5 := mul_lt_mul_of_pos_left h3 hB
    have h6 := mul_le_mul_of_nonneg_left h4 (Nat.cast_nonneg (α := ℝ) n)
    simp only [zero_div, add_zero, mul_one] at *
    linarith

/-- The root mean square criterion in the family of Proposition 5. -/
noncomputable def f2 (n B c s : ℝ) : ℝ := n * (√(1 / 2 + c * s / 2) + √(1 / 2 - c * s / 2)) + B * (c + s)

theorem relu_rms_value {U : Matrix (Fin 2) (Fin 2) ℝ} (hU : U ∈ orthogonalGroup (Fin 2) ℝ) {c s : ℝ}
    (h : Shape U c s) : rms (Measure.pi ν) (jac (world (fun t => max t 0) (fun _ : Fin n => 1) 1 β γ)) U
      = f2 n (∑ r, |β r| + ∑ r, |γ r|) c s := by
  have hent : ∀ r i, ∫ z : Fin 2 → ℝ, ((sJ (fun _ : Fin n => 1) 1 β γ (deriv (fun t : ℝ => max t 0) (z 0))
      (deriv (fun t : ℝ => max t 0) (z 1)) * U) r i) ^ 2 ∂(Measure.pi ν)
      = (((sJ (fun _ : Fin n => 1) 1 β γ 1 1 * U) r i) ^ 2 + ((sJ (fun _ : Fin n => 1) 1 β γ 1 0 * U) r i) ^ 2
        + ((sJ (fun _ : Fin n => 1) 1 β γ 0 1 * U) r i) ^ 2 + ((sJ (fun _ : Fin n => 1) 1 β γ 0 0 * U) r i) ^ 2) / 4 :=
    fun r i => (coin_int hs (measurable_deriv _) relu_twoVal
      (fun x y => ((sJ (fun _ : Fin n => 1) 1 β γ x y * U) r i) ^ 2) (by
        have := continuous_sJ (fun _ : Fin n => 1) 1 β γ r
        simp only [Matrix.mul_apply]
        fun_prop)).2
  rw [rms_congr ((relu_jac n β γ).mono fun z hz => hz.2)]
  unfold rms
  simp_rw [hent]
  obtain ⟨h1, δ, hδ, h01, h11⟩ := planar hU
  have hd2 : δ ^ 2 = 1 := by rcases hδ with h | h <;> rw [h] <;> norm_num
  have hd : |δ| = 1 := by rcases hδ with h | h <;> rw [h] <;> simp
  rw [Fintype.sum_sum_type, Fintype.sum_sum_type]
  simp only [Fin.sum_univ_two, Matrix.mul_apply, sJ, Matrix.of_apply, Sum.elim_inl, Sum.elim_inr, cons_val_zero,
    cons_val_one, one_mul, mul_one, zero_mul, mul_zero, add_zero, zero_add]
  have q0 : ((U 0 0 + U 1 0) ^ 2 + U 0 0 ^ 2 + U 1 0 ^ 2 + 0 ^ 2) / 4 = 1 / 2 + U 0 0 * U 1 0 / 2 := by
    linear_combination h1 / 2
  have q1 : ((U 0 1 + U 1 1) ^ 2 + U 0 1 ^ 2 + U 1 1 ^ 2 + 0 ^ 2) / 4 = 1 / 2 - U 0 0 * U 1 0 / 2 := by
    rw [h01, h11]; linear_combination h1 / 2 + (U 0 0 ^ 2 + U 1 0 ^ 2 - U 0 0 * U 1 0) / 2 * hd2
  have q2 : ∀ x y : ℝ, √(((x * y) ^ 2 + (x * y) ^ 2 + (x * y) ^ 2 + (x * y) ^ 2) / 4) = |x| * |y| := fun x y => by
    rw [← abs_mul, ← Real.sqrt_sq_eq_abs]; congr 1; ring
  simp only [q0, q1, q2]
  rw [h01, h11, abs_neg, abs_mul, abs_mul, hd, one_mul, one_mul]
  obtain ⟨hs0, hsc, hcs, hor⟩ := h
  have hc0 : 0 ≤ c := hs0.trans hsc
  have e1 : √(1 / 2 + U 0 0 * U 1 0 / 2) + √(1 / 2 - U 0 0 * U 1 0 / 2)
      = √(1 / 2 + c * s / 2) + √(1 / 2 - c * s / 2) := by
    have h5 : |U 0 0 * U 1 0| = c * s := by
      rw [abs_mul]; rcases hor with ⟨a0, a1⟩ | ⟨a0, a1⟩ <;> rw [a0, a1]
      ring
    rcases abs_cases (U 0 0 * U 1 0) with ⟨h6, _⟩ | ⟨h6, _⟩
    · rw [← h5, h6]
    · rw [← h5, h6, add_comm]
      congr 2 <;> ring
  have e3 : |U 0 0| + |U 1 0| = c + s := by
    rcases hor with ⟨a0, a1⟩ | ⟨a0, a1⟩ <;> rw [a0, a1]
    ring
  rw [e1, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, f2, ← e3]
  simp only [← mul_add, ← sum_mul]
  ring

omit [∀ i, IsProbabilityMeasure (ν i)] [∀ i, NullSingletonClass (ν i)] [Fintype B] [Fintype C] hs in
theorem sqrt_chord {P Q v : ℝ} (hP : 0 ≤ P) (hQ : 0 ≤ Q) (h0 : 0 ≤ v) (h1 : v ≤ 1) :
    (1 - v) * √P + v * √Q ≤ √((1 - v) * P + v * Q) := by
  have h := Real.strictConcaveOn_sqrt.concaveOn.2 (x := P) (y := Q) hP hQ (sub_nonneg.2 h1) h0 (by ring)
  simpa only [smul_eq_mul] using h

omit [∀ i, IsProbabilityMeasure (ν i)] [∀ i, NullSingletonClass (ν i)] [Fintype B] [Fintype C] hs in
/-- `f2` lies above the chord between its values at 0 and at 45 degrees, in the variable `v = 2 c s`. -/
theorem f2_chord {N B c s : ℝ} (hN : 0 ≤ N) (hB : 0 ≤ B) (hs : 0 ≤ s) (hsc : s ≤ c) (hcs : c ^ 2 + s ^ 2 = 1) :
    (1 - 2 * c * s) * (N * (2 * √(1 / 2)) + B) + 2 * c * s * (N * (√(3 / 4) + √(1 / 4)) + B * √2) ≤ f2 N B c s := by
  have hc : 0 ≤ c := hs.trans hsc
  have h0 : 0 ≤ 2 * c * s := by positivity
  have h1 : 2 * c * s ≤ 1 := by nlinarith [sq_nonneg (c - s)]
  have k1 := sqrt_chord (P := 1 / 2) (Q := 3 / 4) (by norm_num) (by norm_num) h0 h1
  have k2 := sqrt_chord (P := 1 / 2) (Q := 1 / 4) (by norm_num) (by norm_num) h0 h1
  have k3 := sqrt_chord (P := 1) (Q := 2) (by norm_num) (by norm_num) h0 h1
  rw [show (1 - 2 * c * s) * (1 / 2) + 2 * c * s * (3 / 4) = 1 / 2 + c * s / 2 by ring] at k1
  rw [show (1 - 2 * c * s) * (1 / 2) + 2 * c * s * (1 / 4) = 1 / 2 - c * s / 2 by ring] at k2
  rw [show (1 - 2 * c * s) * 1 + 2 * c * s * 2 = (c + s) ^ 2 by linear_combination -hcs, Real.sqrt_one,
    Real.sqrt_sq (by positivity)] at k3
  have m1 := mul_le_mul_of_nonneg_left (add_le_add k1 k2) hN
  have m2 := mul_le_mul_of_nonneg_left k3 hB
  rw [f2]
  linarith

/-- The constant of Proposition 5. -/
noncomputable def reluConst : ℝ := (√2 - 1) / (√2 - (√1.5 + √0.5) / √2)

omit [∀ i, IsProbabilityMeasure (ν i)] [∀ i, NullSingletonClass (ν i)] [Fintype B] [Fintype C] hs in
theorem sqrt_facts : √2 - (√1.5 + √0.5) / √2 = 2 * √(1 / 2) - (√(3 / 4) + √(1 / 4)) ∧ √(1 / 4 : ℝ) = 1 / 2 ∧
    √(3 / 4 : ℝ) = √3 / 2 ∧ 2 * √(1 / 2 : ℝ) = √2 := by
  have h2 : (0 : ℝ) < √2 := by positivity
  have h2' : √2 ^ 2 = (2 : ℝ) := Real.sq_sqrt (by norm_num)
  have a4 : √(1 / 4 : ℝ) = 1 / 2 := by
    rw [show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have a2 : √4 = (2 : ℝ) := by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have a3 : √(3 / 4 : ℝ) = √3 / 2 := by rw [Real.sqrt_div (by norm_num), a2]
  have b1 : √(1.5 : ℝ) = √(3 / 4) * √2 := by rw [← Real.sqrt_mul (by norm_num)]; norm_num
  have b2 : √(0.5 : ℝ) = √(1 / 4) * √2 := by rw [← Real.sqrt_mul (by norm_num)]; norm_num
  have b3 : 2 * √(1 / 2 : ℝ) = √2 := by
    have : √(1 / 2 : ℝ) = √(1 / 4) * √2 := by rw [← Real.sqrt_mul (by norm_num)]; norm_num
    rw [this, a4]; ring
  refine ⟨?_, a4, a3, b3⟩
  rw [b1, b2, ← add_mul, mul_div_assoc, div_self h2.ne', mul_one, b3]

omit [∀ i, IsProbabilityMeasure (ν i)] [∀ i, NullSingletonClass (ν i)] [Fintype B] [Fintype C] hs in
theorem sqrt_bounds : (1.41421356 : ℝ) < √2 ∧ √2 < (1.41421357 : ℝ) ∧ (1.7320508 : ℝ) < √3 ∧ √3 < (1.73205081 : ℝ) :=
  ⟨(Real.lt_sqrt (by norm_num)).2 (by norm_num), (Real.sqrt_lt' (by norm_num)).2 (by norm_num),
    (Real.lt_sqrt (by norm_num)).2 (by norm_num), (Real.sqrt_lt' (by norm_num)).2 (by norm_num)⟩

omit [∀ i, IsProbabilityMeasure (ν i)] [∀ i, NullSingletonClass (ν i)] [Fintype B] [Fintype C] hs in
/-- The constant of Proposition 5 is `8.5957...`. -/
theorem reluConst_bounds : 8.5957 < reluConst ∧ reluConst < 8.5958 := by
  obtain ⟨h1, h4, h3, h2⟩ := sqrt_facts
  obtain ⟨b1, b2, b3, b4⟩ := sqrt_bounds
  have hE : 0 < √2 - (√3 / 2 + 1 / 2) := by linarith
  rw [reluConst, h1, h2, h3, h4, lt_div_iff₀ hE, div_lt_iff₀ hE]
  constructor <;> linarith

theorem relu_rms_iff [Nonempty B] [Nonempty C] (hβ : ∀ r, β r ≠ 0) :
    (AllMinimizersSigned (rms (Measure.pi ν) (jac (world (fun t => max t 0) (fun _ : Fin n => 1) 1 β γ))) ↔
        n < reluConst * (∑ r, |β r| + ∑ r, |γ r|)) ∧
      (Correct (rms (Measure.pi ν) (jac (world (fun t => max t 0) (fun _ : Fin n => 1) 1 β γ))) ↔
        n < reluConst * (∑ r, |β r| + ∑ r, |γ r|)) := by
  have hB : 0 < ∑ r, |β r| + ∑ r, |γ r| := strengths_pos hβ
  have hval : ∀ U ∈ orthogonalGroup (Fin 2) ℝ, ∀ c s, Shape U c s →
      rms (Measure.pi ν) (jac (world (fun t => max t 0) (fun _ : Fin n => 1) 1 β γ)) U
        = f2 n (∑ r, |β r| + ∑ r, |γ r|) c s := fun U hU c s h => relu_rms_value hs n hU h
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg _
  set T := ∑ r, |β r| + ∑ r, |γ r|
  obtain ⟨h1, h4, h3, h2⟩ := sqrt_facts
  obtain ⟨b1, b2, b3, b4⟩ := sqrt_bounds
  have hE : 0 < 2 * √(1 / 2) - (√(3 / 4) + √(1 / 4)) := by rw [h2, h3, h4]; linarith
  have hcond : (n : ℝ) < reluConst * T ↔ n * (2 * √(1 / 2)) + T < n * (√(3 / 4) + √(1 / 4)) + T * √2 := by
    rw [reluConst, h1, div_mul_eq_mul_div, lt_div_iff₀ hE]
    constructor <;> intro h <;> linarith
  have f0 : f2 n T 1 0 = n * (2 * √(1 / 2)) + T := by rw [f2, mul_zero, zero_div, add_zero, sub_zero]; ring
  have hcor : (n : ℝ) < reluConst * T →
      Correct (rms (Measure.pi ν) (jac (world (fun t => max t 0) (fun _ : Fin n => 1) 1 β γ))) := by
    intro h
    rw [hcond] at h
    refine planar_correct hval fun c s h0 hsc hcs => ?_
    have hc : 0 < c := by linarith
    have k := f2_chord hn hB.le h0.le hsc hcs
    have hv : 0 < 2 * c * s := by positivity
    have := mul_lt_mul_of_pos_left h hv
    rw [f0]
    linarith
  have hall : AllMinimizersSigned (rms (Measure.pi ν) (jac (world (fun t => max t 0) (fun _ : Fin n => 1) 1 β γ))) →
      (n : ℝ) < reluConst * T := by
    intro hall
    rw [hcond]
    by_contra hlt
    push Not at hlt
    have hq : √(1 / 2 : ℝ) ^ 2 = 1 / 2 := Real.sq_sqrt (by norm_num)
    have hq0 : (0 : ℝ) < √(1 / 2) := by positivity
    have hp : √(1 / 2 : ℝ) ^ 2 + √(1 / 2) ^ 2 = 1 := by rw [hq]; norm_num
    have hsh := rot_shape hp hq0.le le_rfl
    have hm : IsMinimizer (rms (Measure.pi ν) (jac (world (fun t => max t 0) (fun _ : Fin n => 1) 1 β γ)))
        (rot √(1 / 2) √(1 / 2)) := by
      refine ⟨rot_orth hp, fun V hV => ?_⟩
      obtain ⟨c, s, h⟩ := exists_shape hV
      rw [hval _ (rot_orth hp) _ _ hsh, hval V hV c s h]
      have k := f2_chord hn hB.le h.1 h.2.1 h.2.2.1
      have h1' : 2 * c * s ≤ 1 := by nlinarith [sq_nonneg (c - s), h.2.2.1]
      have e : f2 n T √(1 / 2) √(1 / 2) = n * (√(3 / 4) + √(1 / 4)) + T * √2 := by
        rw [f2, Real.mul_self_sqrt (by norm_num), show √(1 / 2 : ℝ) + √(1 / 2) = √2 by rw [← h2]; ring,
          show (1 / 2 : ℝ) + 1 / 2 / 2 = 3 / 4 by norm_num, show (1 / 2 : ℝ) - 1 / 2 / 2 = 1 / 4 by norm_num]
      rw [e]
      have := mul_le_mul_of_nonneg_left hlt (sub_nonneg.2 h1')
      linarith
    exact hq0.ne' ((signed_iff (rot_orth hp) hsh).1 (hall _ hm))
  exact ⟨⟨hall, fun h U hU => (hcor h U).1 hU⟩, ⟨fun h => hall fun U hU => (h U).1 hU, hcor⟩⟩

end Relu

/-- The standard normal law on the line is symmetric. -/
theorem gauss_symm : (gaussianReal 0 1).map (fun t => -t) = gaussianReal 0 1 := by
  rw [gaussianReal_map_neg, neg_zero]

instance gauss_null : NullSingletonClass (gaussianReal 0 1) := nullSingletonClass_gaussianReal one_ne_zero

/-- **Proposition 5**: let `z` be standard normal in the plane, with `n` variables `max(z₁, 0) + max(z₂, 0)` and variables
`β_r z₁`, `γ_r z₂`, and let `B = Σ |β_r| + Σ |γ_r|`. Then `ℓ1` is correct, and the root mean square is correct if and only if
`n < c B` with `c = (√2 - 1)/(√2 - (√1.5 + √0.5)/√2)`. -/
theorem relu_world {B C : Type*} [Fintype B] [Fintype C] [Nonempty B] [Nonempty C] (n : ℕ) {β : B → ℝ} {γ : C → ℝ}
    (hβ : ∀ r, β r ≠ 0) :
    Correct (l1 (Measure.pi fun _ : Fin 2 => gaussianReal 0 1)
        (jac (world (fun t => max t 0) (fun _ : Fin n => 1) 1 β γ))) ∧
      (AllMinimizersSigned (rms (Measure.pi fun _ : Fin 2 => gaussianReal 0 1)
          (jac (world (fun t => max t 0) (fun _ : Fin n => 1) 1 β γ))) ↔
        n < reluConst * (∑ r, |β r| + ∑ r, |γ r|)) ∧
      (Correct (rms (Measure.pi fun _ : Fin 2 => gaussianReal 0 1)
          (jac (world (fun t => max t 0) (fun _ : Fin n => 1) 1 β γ))) ↔
        n < reluConst * (∑ r, |β r| + ∑ r, |γ r|)) :=
  ⟨relu_l1_correct (fun _ => gauss_symm) n hβ, relu_rms_iff (fun _ => gauss_symm) n hβ⟩

end LatentRotation
