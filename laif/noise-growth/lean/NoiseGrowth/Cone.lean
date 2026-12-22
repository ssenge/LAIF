import NoiseGrowth.Defs

/-!
# The state stays inside the cone

The one-step identity for the reproductive value and a uniform lower bound for the entry shares.
-/

namespace NoiseGrowth
variable {n : Type*} [Fintype n] [DecidableEq n]

private lemma row_pos {B : Matrix n n ℝ} (hB : IsPrim B) (i : n) : ∃ j, 0 < B i j := by
  obtain ⟨k, hk, hp⟩ := hB.pow_pos
  by_contra h
  push Not at h
  have h0 : ∀ j, B i j = 0 := fun j => le_antisymm (h j) (hB.nonneg i j)
  have := hp i i
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  rw [pow_succ', Matrix.mul_apply] at this
  simp [h0] at this

theorem pop_pos {B : Matrix n n ℝ} (hB : IsPrim B) (s : ℝ) (z : ℕ → n × n → ℝ) (t : ℕ) (i : n) :
    0 < pop B s z t i := by
  induction t generalizing i with
  | zero => simp [pop]
  | succ t ih =>
    obtain ⟨j, hj⟩ := row_pos hB i
    simp only [pop, Matrix.mulVec, dotProduct, noisy, Matrix.of_apply]
    refine Finset.sum_pos' (fun l _ => ?_) ⟨j, Finset.mem_univ j, ?_⟩
    · exact mul_nonneg (mul_nonneg (hB.nonneg i l) (Real.exp_pos _).le) (ih l).le
    · exact mul_pos (mul_pos hj (Real.exp_pos _)) (ih j)

omit [DecidableEq n] in
private lemma mass_pos [Nonempty n] {v x : n → ℝ} (hv : ∀ i, 0 < v i) (hx : ∀ i, 0 < x i) :
    0 < mass v x :=
  Finset.sum_pos (fun i _ => mul_pos (hv i) (hx i)) Finset.univ_nonempty

theorem weight_nonneg {B : Matrix n n ℝ} (hB : ∀ i j, 0 ≤ B i j) {lam : ℝ} (hlam : 0 < lam) {v x : n → ℝ}
    (hv : ∀ i, 0 < v i) (hx : ∀ i, 0 < x i) (e : n × n) : 0 ≤ weight B lam v x e := by
  have hm : 0 ≤ mass v x := Finset.sum_nonneg fun i _ => (mul_pos (hv i) (hx i)).le
  exact div_nonneg (mul_nonneg (mul_nonneg (hv _).le (hB _ _)) (hx _).le) (mul_nonneg hlam.le hm)

theorem weight_sum {B : Matrix n n ℝ} [Nonempty n] {lam : ℝ} (hlam : 0 < lam) {v x : n → ℝ}
    (hv : ∀ i, 0 < v i) (hvB : Matrix.vecMul v B = lam • v) (hx : ∀ i, 0 < x i) :
    ∑ e, weight B lam v x e = 1 := by
  have hm := mass_pos hv hx
  have key : ∑ e : n × n, v e.1 * B e.1 e.2 * x e.2 = lam * mass v x := by
    rw [Fintype.sum_prod_type, Finset.sum_comm, mass, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    have h : ∑ i, v i * B i j = lam * v j := by
      have := congrFun hvB j
      simpa [Matrix.vecMul, dotProduct] using this
    dsimp only
    rw [← Finset.sum_mul, h, mul_assoc]
  unfold weight
  rw [← Finset.sum_div, key, div_self (mul_pos hlam hm).ne']

theorem weight_eq_zero {B : Matrix n n ℝ} (lam : ℝ) (v x : n → ℝ) {e : n × n} (he : B e.1 e.2 = 0) :
    weight B lam v x e = 0 := by
  simp [weight, he]

theorem mass_succ {B : Matrix n n ℝ} [Nonempty n] (hB : IsPrim B) {lam : ℝ} (hlam : 0 < lam) {v : n → ℝ}
    (hv : ∀ i, 0 < v i) (s : ℝ) (z : ℕ → n × n → ℝ) (t : ℕ) :
    mass v (pop B s z (t + 1)) = lam * mass v (pop B s z t) *
      ∑ e, weight B lam v (pop B s z t) e * Real.exp (s * z t e) := by
  have hm := mass_pos hv (pop_pos hB s z t)
  have hne := (mul_pos hlam hm).ne'
  rw [Finset.mul_sum, Fintype.sum_prod_type]
  conv_lhs => unfold mass
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [pop, Matrix.mulVec, dotProduct, noisy, Matrix.of_apply]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  unfold weight
  dsimp only
  rw [← mul_assoc (lam * _), mul_div_cancel₀ _ hne]
  ring

private lemma vecMul_pow {B : Matrix n n ℝ} {lam : ℝ} {v : n → ℝ} (hvB : Matrix.vecMul v B = lam • v)
    (m : ℕ) : Matrix.vecMul v (B ^ m) = lam ^ m • v := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ, ← Matrix.vecMul_vecMul, ih, Matrix.smul_vecMul, hvB, smul_smul, ← pow_succ]

private lemma pop_compare {B : Matrix n n ℝ} (hB : IsPrim B) (s : ℝ) (z : ℕ → n × n → ℝ) {M : ℝ}
    (hz : ∀ t e, |z t e| ≤ M) (t m : ℕ) (i : n) :
    Real.exp (-(|s| * M)) ^ m * (B ^ m).mulVec (pop B s z t) i ≤ pop B s z (t + m) i ∧
      pop B s z (t + m) i ≤ Real.exp (|s| * M) ^ m * (B ^ m).mulVec (pop B s z t) i := by
  induction m generalizing i with
  | zero => simp
  | succ m ih =>
    have hb : ∀ e, |s * z (t + m) e| ≤ |s| * M := fun e => by
      rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hz _ _) (abs_nonneg s)
    have hexp : ∀ c : ℝ, Real.exp c ^ (m + 1) * (B ^ (m + 1)).mulVec (pop B s z t) i =
        ∑ j, (B i j * Real.exp c) * (Real.exp c ^ m * (B ^ m).mulVec (pop B s z t) j) := by
      intro c
      rw [pow_succ' B, ← Matrix.mulVec_mulVec]
      conv_lhs => arg 2; unfold Matrix.mulVec dotProduct
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [pow_succ]; unfold Matrix.mulVec dotProduct; ring
    have hstep : pop B s z (t + (m + 1)) i =
        ∑ j, (B i j * Real.exp (s * z (t + m) (i, j))) * pop B s z (t + m) j := rfl
    rw [hexp, hexp, hstep]
    constructor
    · refine Finset.sum_le_sum fun j _ => mul_le_mul ?_ (ih j).1 ?_ ?_
      · exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (abs_le.1 (hb _)).1) (hB.nonneg _ _)
      · refine mul_nonneg (pow_nonneg (Real.exp_pos _).le _) (Finset.sum_nonneg fun l _ => ?_)
        exact mul_nonneg (Matrix.pow_apply_nonneg hB.nonneg _ _ _) (pop_pos hB _ _ _ _).le
      · exact mul_nonneg (hB.nonneg _ _) (Real.exp_pos _).le
    · refine Finset.sum_le_sum fun j _ => mul_le_mul ?_ (ih j).2 (pop_pos hB _ _ _ _).le ?_
      · exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (abs_le.1 (hb _)).2) (hB.nonneg _ _)
      · exact mul_nonneg (hB.nonneg _ _) (Real.exp_pos _).le

theorem weight_lower {B : Matrix n n ℝ} [Nonempty n] (hB : IsPrim B) {lam : ℝ} (hlam : 0 < lam) {v : n → ℝ}
    (hv : ∀ i, 0 < v i) (hvB : Matrix.vecMul v B = lam • v) (s M : ℝ) :
    ∃ (k : ℕ) (c : ℝ), 0 < c ∧ ∀ z : ℕ → n × n → ℝ, (∀ t e, |z t e| ≤ M) → ∀ t, k ≤ t →
      ∀ e : n × n, 0 < B e.1 e.2 → c ≤ weight B lam v (pop B s z t) e := by
  obtain ⟨k, _, hp⟩ := hB.pow_pos
  obtain ⟨p, hpmin⟩ := Finite.exists_min fun e : n × n => (B ^ k) e.1 e.2
  set ε := (B ^ k) p.1 p.2 with hε
  have hε0 : 0 < ε := hp _ _
  set α := Real.exp (-(|s| * M)) with hα
  set β := Real.exp (|s| * M) with hβ
  have hα0 : 0 < α := Real.exp_pos _
  have hβ0 : 0 < β := Real.exp_pos _
  set V := ∑ i, v i with hV
  have hV0 : 0 < V := Finset.sum_pos (fun i _ => hv i) Finset.univ_nonempty
  set f : n × n → ℝ := fun e =>
    v e.1 * B e.1 e.2 * (α ^ k * ε / V) / (lam * (β ^ k * lam ^ k)) with hf
  set S := Finset.univ.filter fun e : n × n => 0 < B e.1 e.2 with hS
  have hSne : S.Nonempty := by
    obtain ⟨i⟩ := ‹Nonempty n›
    obtain ⟨j, hj⟩ := row_pos hB i
    exact ⟨(i, j), by simp [hS, hj]⟩
  refine ⟨k, S.inf' hSne f, ?_, ?_⟩
  · rw [Finset.lt_inf'_iff]
    intro e he
    have he' : 0 < B e.1 e.2 := (Finset.mem_filter.1 he).2
    have := hv e.1
    positivity
  intro z hz t ht e he
  refine (Finset.inf'_le f (Finset.mem_filter.2 ⟨Finset.mem_univ e, he⟩)).trans ?_
  obtain ⟨t0, rfl⟩ : ∃ t0, t = t0 + k := ⟨t - k, by omega⟩
  set x0 := pop B s z t0 with hx0
  have hx0pos : ∀ i, 0 < x0 i := pop_pos hB s z t0
  have ha0 := mass_pos hv hx0pos
  have ha := mass_pos hv (pop_pos hB s z (t0 + k))
  have hup : mass v (pop B s z (t0 + k)) ≤ β ^ k * lam ^ k * mass v x0 := by
    have h1 : mass v (pop B s z (t0 + k)) ≤ β ^ k * dotProduct v ((B ^ k).mulVec x0) := by
      unfold mass dotProduct
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ => ?_
      rw [mul_left_comm]
      exact mul_le_mul_of_nonneg_left (pop_compare hB s z hz t0 k i).2 (hv i).le
    rw [Matrix.dotProduct_mulVec, vecMul_pow hvB, smul_dotProduct, smul_eq_mul, ← mul_assoc] at h1
    exact h1
  have hlow : α ^ k * ε / V * mass v x0 ≤ pop B s z (t0 + k) e.2 := by
    have h1 : mass v x0 ≤ V * ∑ j, x0 j := by
      unfold mass
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_right ?_ (hx0pos j).le
      exact Finset.single_le_sum (fun i _ => (hv i).le) (Finset.mem_univ j)
    have h2 : ε * ∑ j, x0 j ≤ (B ^ k).mulVec x0 e.2 := by
      unfold Matrix.mulVec dotProduct
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun j _ =>
        mul_le_mul_of_nonneg_right (hpmin (e.2, j)) (hx0pos j).le
    calc α ^ k * ε / V * mass v x0 ≤ α ^ k * ε / V * (V * ∑ j, x0 j) :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = α ^ k * (ε * ∑ j, x0 j) := by field_simp
      _ ≤ α ^ k * (B ^ k).mulVec x0 e.2 := mul_le_mul_of_nonneg_left h2 (by positivity)
      _ ≤ _ := (pop_compare hB s z hz t0 k e.2).1
  have hvB0 : 0 ≤ v e.1 * B e.1 e.2 := (mul_pos (hv _) he).le
  unfold weight
  simp only [hf]
  rw [div_le_div_iff₀ (by positivity) (mul_pos hlam ha)]
  calc v e.1 * B e.1 e.2 * (α ^ k * ε / V) * (lam * mass v (pop B s z (t0 + k)))
      ≤ v e.1 * B e.1 e.2 * (α ^ k * ε / V) * (lam * (β ^ k * lam ^ k * mass v x0)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hup hlam.le)
          (mul_nonneg hvB0 (by positivity))
    _ = v e.1 * B e.1 e.2 * (α ^ k * ε / V * mass v x0) * (lam * (β ^ k * lam ^ k)) := by ring
    _ ≤ v e.1 * B e.1 e.2 * pop B s z (t0 + k) e.2 * (lam * (β ^ k * lam ^ k)) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hlow hvB0) (by positivity)

/-- Non-vacuity: a primitive matrix with a zero entry, with a positive left eigenvector. -/
theorem isPrim_example :
    IsPrim !![(1 : ℝ), 1; 1, 0] ∧ !![(1 : ℝ), 1; 1, 0] 1 1 = 0 ∧
      (∀ i, 0 < ![Real.goldenRatio, 1] i) ∧ 0 < Real.goldenRatio ∧
      Matrix.vecMul ![Real.goldenRatio, 1] !![(1 : ℝ), 1; 1, 0] =
        Real.goldenRatio • ![Real.goldenRatio, 1] := by
  refine ⟨⟨?_, 2, by norm_num, ?_⟩, rfl, ?_, Real.goldenRatio_pos, ?_⟩
  · intro i j; fin_cases i <;> fin_cases j <;> simp
  · intro i j; fin_cases i <;> fin_cases j <;> simp [pow_two, Matrix.mul_apply, Fin.sum_univ_two]
  · intro i; fin_cases i
    · exact Real.goldenRatio_pos
    · exact one_pos
  · ext j
    fin_cases j
    · have := Real.goldenRatio_sq
      simp [Matrix.vecMul, dotProduct, Fin.sum_univ_two]
      nlinarith
    · simp [Matrix.vecMul, dotProduct, Fin.sum_univ_two]

end NoiseGrowth
