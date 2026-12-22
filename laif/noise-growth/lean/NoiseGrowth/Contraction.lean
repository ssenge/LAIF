import NoiseGrowth.Defs

/-!
# Contraction of the normalized state towards the stationary weights

For a primitive matrix `B` with positive left and right eigenvectors, the one-step weights of the noisy
dynamics stay within `C * (|s| + r ^ t)` of the stationary weights, with `r < 1`, uniformly over bounded noise.
The proof works in the weighted `l¹` norm, in which `B ^ k / λ ^ k` contracts vectors of total mass zero.
-/

namespace NoiseGrowth

open Finset Matrix

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Weighted `l¹` norm. -/
private noncomputable def wnorm (v d : n → ℝ) : ℝ := ∑ i, v i * |d i|

private lemma wnorm_nonneg {v : n → ℝ} (hv : ∀ i, 0 ≤ v i) (d : n → ℝ) : 0 ≤ wnorm v d :=
  sum_nonneg fun i _ => mul_nonneg (hv i) (abs_nonneg _)

private lemma wnorm_add_le {v : n → ℝ} (hv : ∀ i, 0 ≤ v i) (a b : n → ℝ) :
    wnorm v (a + b) ≤ wnorm v a + wnorm v b := by
  unfold wnorm
  rw [← sum_add_distrib]
  refine sum_le_sum fun i _ => ?_
  rw [← mul_add]
  exact mul_le_mul_of_nonneg_left (abs_add_le _ _) (hv i)

private lemma wnorm_of_nonneg (v : n → ℝ) {d : n → ℝ} (hd : ∀ i, 0 ≤ d i) : wnorm v d = mass v d :=
  sum_congr rfl fun i _ => by rw [abs_of_nonneg (hd i)]

private lemma mass_mulVec (v : n → ℝ) (C : Matrix n n ℝ) (x : n → ℝ) :
    mass v (C *ᵥ x) = mass (v ᵥ* C) x := by
  change v ⬝ᵥ (C *ᵥ x) = (v ᵥ* C) ⬝ᵥ x
  exact dotProduct_mulVec _ _ _

private lemma wnorm_mulVec_le {v : n → ℝ} (hv : ∀ i, 0 ≤ v i) {C : Matrix n n ℝ}
    (hC : ∀ i j, 0 ≤ C i j) (d : n → ℝ) : wnorm v (C *ᵥ d) ≤ mass (v ᵥ* C) (fun j => |d j|) := by
  rw [← mass_mulVec]
  refine sum_le_sum fun i _ => mul_le_mul_of_nonneg_left ?_ (hv i)
  refine (abs_sum_le_sum_abs _ _).trans_eq (sum_congr rfl fun j _ => ?_)
  rw [abs_mul, abs_of_nonneg (hC i j)]

private lemma vecMul_pow_eigen {B : Matrix n n ℝ} {lam : ℝ} {v : n → ℝ} (h : v ᵥ* B = lam • v) (m : ℕ) :
    v ᵥ* (B ^ m) = lam ^ m • v := by
  induction m with
  | zero => simp
  | succ m ih => rw [pow_succ, ← vecMul_vecMul, ih, smul_vecMul, h, smul_smul, pow_succ]

private lemma pow_mulVec_eigen {B : Matrix n n ℝ} {lam : ℝ} {u : n → ℝ} (h : B *ᵥ u = lam • u) (m : ℕ) :
    (B ^ m) *ᵥ u = lam ^ m • u := by
  induction m with
  | zero => simp
  | succ m ih => rw [pow_succ, ← mulVec_mulVec, h, mulVec_smul, ih, smul_smul, pow_succ']

private lemma abs_exp_sub_one_le' (x : ℝ) : |Real.exp x - 1| ≤ |x| * Real.exp |x| := by
  rcases le_total 0 x with hx | hx
  · rw [abs_of_nonneg hx, abs_of_nonneg (by linarith [Real.one_le_exp hx])]
    have h1 := Real.add_one_le_exp (-x)
    have h2 : Real.exp (-x) * Real.exp x = 1 := by rw [← Real.exp_add]; simp
    nlinarith [mul_le_mul_of_nonneg_right h1 (Real.exp_pos x).le]
  · rw [abs_of_nonpos hx, abs_of_nonpos (by linarith [Real.exp_le_one_iff.mpr hx])]
    have h1 := Real.add_one_le_exp x
    have h2 := Real.one_le_exp (neg_nonneg.mpr hx)
    nlinarith [mul_le_mul_of_nonneg_left h2 (neg_nonneg.mpr hx)]

private lemma noisy_pos_mulVec {B : Matrix n n ℝ} (hB : ∀ i j, 0 ≤ B i j)
    (hrow : ∀ i, ∃ j, 0 < B i j) (s : ℝ) (z : n × n → ℝ) {x : n → ℝ} (hx : ∀ i, 0 < x i) (i : n) :
    0 < (noisy B s z *ᵥ x) i := by
  obtain ⟨j, hj⟩ := hrow i
  refine sum_pos' (fun l _ => ?_) ⟨j, mem_univ _, ?_⟩
  · exact mul_nonneg (mul_nonneg (hB i l) (Real.exp_pos _).le) (hx l).le
  · exact mul_pos (mul_pos hj (Real.exp_pos _)) (hx j)

private lemma pop_pos {B : Matrix n n ℝ} (hB : ∀ i j, 0 ≤ B i j)
    (hrow : ∀ i, ∃ j, 0 < B i j) (s : ℝ) (z : ℕ → n × n → ℝ) (t : ℕ) : ∀ i, 0 < pop B s z t i := by
  induction t with
  | zero => intro i; simp [pop]
  | succ t ih => exact noisy_pos_mulVec hB hrow s (z t) ih

/-- One step of the normalized state differs from the mean step by at most `2 M e^M |s|`. -/
private lemma step_error [Nonempty n] {B : Matrix n n ℝ} (hB : ∀ i j, 0 ≤ B i j)
    (hrow : ∀ i, ∃ j, 0 < B i j) {lam : ℝ} (hlam : 0 < lam) {v : n → ℝ} (hv : ∀ i, 0 < v i)
    (hvB : v ᵥ* B = lam • v) {M s : ℝ} (hs : |s| ≤ 1) {z : n × n → ℝ} (hz : ∀ e, |z e| ≤ M)
    {y : n → ℝ} (hy : ∀ i, 0 < y i) (hy1 : mass v y = 1) :
    wnorm v ((mass v (noisy B s z *ᵥ y))⁻¹ • (noisy B s z *ᵥ y) - lam⁻¹ • (B *ᵥ y))
      ≤ 2 * (M * Real.exp M) * |s| := by
  set r := noisy B s z *ᵥ y with hr
  set b := B *ᵥ y with hb
  set a := mass v r with ha
  set δ := M * Real.exp M * |s| with hδ
  have hM : 0 ≤ M := by
    obtain ⟨i⟩ := ‹Nonempty n›
    exact (abs_nonneg _).trans (hz (i, i))
  have hrpos : ∀ i, 0 < r i := noisy_pos_mulVec hB hrow s z hy
  have hapos : 0 < a :=
    sum_pos (fun i _ => mul_pos (hv i) (hrpos i)) univ_nonempty
  have hrb : ∀ i, |r i - b i| ≤ δ * b i := by
    intro i
    have hbi : b i = ∑ j, B i j * y j := rfl
    have hri : r i = ∑ j, B i j * Real.exp (s * z (i, j)) * y j := rfl
    rw [hbi, hri, ← sum_sub_distrib, mul_sum]
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j _ => ?_)
    have h1 : |s * z (i, j)| ≤ |s| * M := by
      rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hz _) (abs_nonneg _)
    have h2 : |s| * M ≤ M := mul_le_of_le_one_left hM hs
    have h3 : |Real.exp (s * z (i, j)) - 1| ≤ δ := by
      refine (abs_exp_sub_one_le' _).trans ?_
      have := mul_le_mul h1 (Real.exp_le_exp.mpr (h1.trans h2)) (Real.exp_pos _).le
        (mul_nonneg (abs_nonneg s) hM)
      refine this.trans_eq ?_
      rw [hδ]; ring
    have hBy : 0 ≤ B i j * y j := mul_nonneg (hB i j) (hy j).le
    have : B i j * Real.exp (s * z (i, j)) * y j - B i j * y j
        = (Real.exp (s * z (i, j)) - 1) * (B i j * y j) := by ring
    rw [this, abs_mul, abs_of_nonneg hBy]
    exact mul_le_mul_of_nonneg_right h3 hBy
  have hmb : mass v b = lam := by
    rw [hb, mass_mulVec, hvB]
    simp only [mass, Pi.smul_apply, smul_eq_mul, mul_assoc]
    rw [← mul_sum]
    change lam * mass v y = lam
    rw [hy1, mul_one]
  have hnrb : wnorm v (r - b) ≤ δ * lam := by
    rw [← hmb, mass, mul_sum]
    refine sum_le_sum fun i _ => ?_
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left (hrb i) (hv i).le
  have hal : |a - lam| ≤ δ * lam := by
    refine le_trans ?_ hnrb
    rw [← hmb, ha]
    unfold mass wnorm
    rw [← sum_sub_distrib]
    refine (abs_sum_le_sum_abs _ _).trans_eq (sum_congr rfl fun i _ => ?_)
    rw [← mul_sub, abs_mul, abs_of_pos (hv i), Pi.sub_apply]
  have hsplit : a⁻¹ • r - lam⁻¹ • b = lam⁻¹ • (r - b) + ((lam - a) / lam) • (a⁻¹ • r) := by
    funext i
    simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    field_simp
    ring
  have hsm : ∀ (c : ℝ) (d : n → ℝ), wnorm v (c • d) = |c| * wnorm v d := by
    intro c d
    unfold wnorm
    rw [mul_sum]
    exact sum_congr rfl fun i _ => by rw [Pi.smul_apply, smul_eq_mul, abs_mul]; ring
  have h1 : wnorm v (a⁻¹ • r) = 1 := by
    rw [hsm, abs_of_pos (inv_pos.mpr hapos), wnorm_of_nonneg v fun i => (hrpos i).le, ← ha,
      inv_mul_cancel₀ hapos.ne']
  rw [hsplit]
  refine (wnorm_add_le (fun i => (hv i).le) _ _).trans ?_
  rw [hsm, hsm, h1, mul_one, abs_of_pos (inv_pos.mpr hlam), abs_div, abs_of_pos hlam, abs_sub_comm]
  have e1 : lam⁻¹ * wnorm v (r - b) ≤ δ := by
    rw [inv_mul_le_iff₀ hlam, mul_comm lam]; exact hnrb
  have e2 : |a - lam| / lam ≤ δ := by
    rw [div_le_iff₀ hlam]; exact hal
  have : 2 * (M * Real.exp M) * |s| = δ + δ := by rw [hδ]; ring
  rw [this]
  exact add_le_add e1 e2

/-- A sequence that grows by at most `c` per step and contracts by `q` over `k` steps up to `k * c` is bounded
by a geometric term plus a multiple of `c`. -/
private lemma geometric_bound {D : ℕ → ℝ} {c η : ℝ} {k : ℕ} (hk : 0 < k) (hc : 0 ≤ c) (hη : 0 < η)
    (hη1 : η < 1) (h0 : D 0 ≤ 2) (h1 : ∀ t, D (t + 1) ≤ D t + c)
    (hkstep : ∀ t, D (t + k) ≤ (1 - η) * D t + k * c) :
    ∃ r : ℝ, 0 ≤ r ∧ r < 1 ∧ (1 - η) = r ^ k ∧
      ∀ t, D t ≤ 2 / (1 - η) * r ^ t + (k / η + k) * c := by
  have hq : 0 < 1 - η := by linarith
  set r := (1 - η) ^ ((k : ℝ)⁻¹) with hr
  have hr0 : 0 ≤ r := Real.rpow_nonneg hq.le _
  have hr1 : r < 1 := Real.rpow_lt_one hq.le (by linarith) (by positivity)
  have hrk : r ^ k = 1 - η := Real.rpow_inv_natCast_pow hq.le hk.ne'
  refine ⟨r, hr0, hr1, hrk.symm, fun t => ?_⟩
  have hblock : ∀ m, D (k * m) ≤ 2 * (1 - η) ^ m + k * c / η := by
    intro m
    induction m with
    | zero =>
      have : 0 ≤ k * c / η := by positivity
      simp only [mul_zero, pow_zero, mul_one]; linarith
    | succ m ih =>
      rw [Nat.mul_succ]
      refine (hkstep _).trans ?_
      have := mul_le_mul_of_nonneg_left ih hq.le
      have e : (1 - η) * (2 * (1 - η) ^ m + k * c / η) + k * c
          = 2 * (1 - η) ^ (m + 1) + k * c / η := by
        field_simp
        ring
      linarith
  have hsteps : ∀ a j : ℕ, D (a + j) ≤ D a + j * c := by
    intro a j
    induction j with
    | zero => simp
    | succ j ih =>
      rw [← Nat.add_assoc]
      refine (h1 _).trans ?_
      push_cast
      linarith
  set m := t / k
  set j := t % k
  have ht : k * m + j = t := Nat.div_add_mod t k
  have hj : j ≤ k := (Nat.mod_lt t hk).le
  have hrt : (1 - η) ^ (m + 1) ≤ r ^ t := by
    rw [← hrk, ← pow_mul]
    exact pow_le_pow_of_le_one hr0 hr1.le (by rw [Nat.mul_succ]; omega)
  have hm : 2 * (1 - η) ^ m ≤ 2 / (1 - η) * r ^ t := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hq, mul_assoc, ← pow_succ]
    linarith
  have hjc : (j : ℝ) * c ≤ k * c := mul_le_mul_of_nonneg_right (by exact_mod_cast hj) hc
  have := hsteps (k * m) j
  rw [ht] at this
  have e : (k / η + k) * c = k * c / η + k * c := by ring
  linarith [hblock m]

theorem weight_contraction {B : Matrix n n ℝ} [Nonempty n] (hB : IsPrim B) {lam : ℝ} (hlam : 0 < lam)
    {v u : n → ℝ} (hv : ∀ i, 0 < v i) (hvB : Matrix.vecMul v B = lam • v) (hu : ∀ i, 0 < u i)
    (hBu : B.mulVec u = lam • u) (hvu : mass v u = 1) (M : ℝ) :
    ∃ C r : ℝ, 0 ≤ C ∧ 0 ≤ r ∧ r < 1 ∧ ∀ s : ℝ, |s| ≤ 1 → ∀ z : ℕ → n × n → ℝ, (∀ t e, |z t e| ≤ M) →
      ∀ (t : ℕ) (e : n × n),
        |weight B lam v (pop B s z t) e - weight B lam v u e| ≤ C * (|s| + r ^ t) := by
  obtain ⟨k, hk, hBk⟩ := hB.pow_pos
  have hv' : ∀ i, 0 ≤ v i := fun i => (hv i).le
  have hrow : ∀ i, ∃ j, 0 < B i j := by
    intro i
    by_contra h
    push Not at h
    have h0 : (B *ᵥ u) i = 0 :=
      sum_eq_zero fun j _ => by
        show B i j * u j = 0
        rw [le_antisymm (h j) (hB.nonneg i j), zero_mul]
    rw [hBu] at h0
    exact (mul_pos hlam (hu i)).ne' h0
  have hlk : 0 < lam ^ k := pow_pos hlam k
  -- the minorization constant
  obtain ⟨p, -, hp⟩ := exists_min_image (univ : Finset (n × n))
    (fun p => (B ^ k) p.1 p.2 / (lam ^ k * (u p.1 * v p.2))) univ_nonempty
  set η := min (1 / 2 : ℝ) ((B ^ k) p.1 p.2 / (lam ^ k * (u p.1 * v p.2))) with hηdef
  have hη : 0 < η :=
    lt_min (by norm_num) (div_pos (hBk _ _) (mul_pos hlk (mul_pos (hu _) (hv _))))
  have hη1 : η < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  have hminor : ∀ i j, η * (u i * v j) ≤ (lam ^ k)⁻¹ * (B ^ k) i j := by
    intro i j
    have h1 : η ≤ (B ^ k) i j / (lam ^ k * (u i * v j)) :=
      (min_le_right _ _).trans (hp (i, j) (mem_univ _))
    rw [le_div_iff₀ (mul_pos hlk (mul_pos (hu _) (hv _)))] at h1
    rw [le_inv_mul_iff₀ hlk]
    linarith
  set A : Matrix n n ℝ := lam⁻¹ • B with hA
  have hAnn : ∀ i j, 0 ≤ A i j := fun i j => mul_nonneg (inv_nonneg.mpr hlam.le) (hB.nonneg i j)
  have hvA : v ᵥ* A = v := by
    rw [hA, vecMul_smul, hvB, inv_smul_smul₀ hlam.ne']
  have hAu : A *ᵥ u = u := by
    rw [hA, smul_mulVec, hBu, inv_smul_smul₀ hlam.ne']
  have hApow : ∀ m, A ^ m = (lam ^ m)⁻¹ • B ^ m := by
    intro m; rw [hA, smul_pow, inv_pow]
  have hvAm : ∀ m, v ᵥ* (A ^ m) = v := by
    intro m
    rw [hApow, vecMul_smul, vecMul_pow_eigen hvB, inv_smul_smul₀ (pow_pos hlam m).ne']
  have hAmu : ∀ m, (A ^ m) *ᵥ u = u := by
    intro m
    rw [hApow, smul_mulVec, pow_mulVec_eigen hBu, inv_smul_smul₀ (pow_pos hlam m).ne']
  have hAmnn : ∀ m i j, 0 ≤ (A ^ m) i j := by
    intro m
    induction m with
    | zero => intro i j; rw [pow_zero, Matrix.one_apply]; split_ifs <;> norm_num
    | succ m ih =>
      intro i j
      rw [pow_succ, Matrix.mul_apply]
      exact sum_nonneg fun l _ => mul_nonneg (ih i l) (hAnn l j)
  have hnonexp : ∀ m d, wnorm v ((A ^ m) *ᵥ d) ≤ wnorm v d := by
    intro m d
    refine (wnorm_mulVec_le hv' (hAmnn m) d).trans_eq ?_
    rw [hvAm]; rfl
  have hcontr : ∀ d, mass v d = 0 → wnorm v ((A ^ k) *ᵥ d) ≤ (1 - η) * wnorm v d := by
    intro d hd
    set C : Matrix n n ℝ := A ^ k - η • vecMulVec u v with hC
    have hCnn : ∀ i j, 0 ≤ C i j := by
      intro i j
      have := hminor i j
      simp only [hC, hApow, Matrix.sub_apply, Matrix.smul_apply, vecMulVec_apply, smul_eq_mul]
      linarith
    have hCd : (A ^ k) *ᵥ d = C *ᵥ d := by
      rw [hC, sub_mulVec, smul_mulVec]
      have : vecMulVec u v *ᵥ d = 0 := by
        funext i
        change ∑ j, u i * v j * d j = 0
        simp only [mul_assoc]
        rw [← mul_sum]
        change u i * mass v d = 0
        rw [hd, mul_zero]
      rw [this, smul_zero, sub_zero]
    have hvC : v ᵥ* C = (1 - η) • v := by
      rw [hC, vecMul_sub, vecMul_smul, hvAm]
      have : v ᵥ* vecMulVec u v = v := by
        funext j
        change ∑ i, v i * (u i * v j) = v j
        simp only [← mul_assoc]
        rw [← sum_mul]
        change mass v u * v j = v j
        rw [hvu, one_mul]
      rw [this, sub_smul, one_smul]
    rw [hCd]
    refine (wnorm_mulVec_le hv' hCnn d).trans_eq ?_
    rw [hvC]
    simp only [mass, wnorm, Pi.smul_apply, smul_eq_mul, mul_sum, mul_assoc]
  -- assembly
  set K := ∑ p : n × n, v p.1 * B p.1 p.2 / (lam * v p.2) with hK
  have hKterm : ∀ p : n × n, 0 ≤ v p.1 * B p.1 p.2 / (lam * v p.2) := fun p =>
    div_nonneg (mul_nonneg (hv' _) (hB.nonneg _ _)) (mul_pos hlam (hv _)).le
  have hK0 : 0 ≤ K := sum_nonneg fun p _ => hKterm p
  set M' := |M|
  set c1 := 2 * (M' * Real.exp M') with hc1
  have hc10 : 0 ≤ c1 := by positivity
  have hq : 0 < 1 - η := by linarith
  set r := (1 - η) ^ ((k : ℝ)⁻¹) with hr
  have hr0 : 0 ≤ r := Real.rpow_nonneg hq.le _
  have hr1 : r < 1 := Real.rpow_lt_one hq.le (by linarith) (by positivity)
  set C₁ := 2 / (1 - η) with hC₁
  set C₂ := (k / η + k) * c1 with hC₂
  have hC₁0 : 0 ≤ C₁ := div_nonneg (by norm_num) hq.le
  have hC₂0 : 0 ≤ C₂ := by positivity
  refine ⟨K * (C₁ + C₂), r, mul_nonneg hK0 (add_nonneg hC₁0 hC₂0), hr0, hr1, ?_⟩
  intro s hs z hz t e
  have hz' : ∀ t e, |z t e| ≤ M' := fun t e => (hz t e).trans (le_abs_self M)
  set x := pop B s z with hx
  have hxpos : ∀ t i, 0 < x t i := fun t => pop_pos hB.nonneg hrow s z t
  have hapos : ∀ t, 0 < mass v (x t) := fun t =>
    sum_pos (fun i _ => mul_pos (hv i) (hxpos t i)) univ_nonempty
  set y : ℕ → n → ℝ := fun t => (mass v (x t))⁻¹ • x t with hy
  have hypos : ∀ t i, 0 < y t i := fun t i => mul_pos (inv_pos.mpr (hapos t)) (hxpos t i)
  have hmsm : ∀ (c : ℝ) (d : n → ℝ), mass v (c • d) = c * mass v d := by
    intro c d
    unfold mass
    rw [mul_sum]
    exact sum_congr rfl fun i _ => by rw [Pi.smul_apply, smul_eq_mul]; ring
  have hy1 : ∀ t, mass v (y t) = 1 := fun t => by
    rw [hy]; simp only [hmsm]; exact inv_mul_cancel₀ (hapos t).ne'
  have hyrec : ∀ t, y (t + 1)
      = (mass v (noisy B s (z t) *ᵥ y t))⁻¹ • (noisy B s (z t) *ᵥ y t) := by
    intro t
    have h1 : x (t + 1) = noisy B s (z t) *ᵥ x t := rfl
    simp only [hy, mulVec_smul, hmsm, ← h1]
    rw [smul_smul, mul_inv, inv_inv, mul_right_comm, mul_inv_cancel₀ (hapos t).ne', one_mul]
  have herr : ∀ t, wnorm v (y (t + 1) - A *ᵥ y t) ≤ c1 * |s| := by
    intro t
    rw [hyrec, hA, smul_mulVec]
    exact step_error hB.nonneg hrow hlam hv hvB hs (hz' t) (hypos t) (hy1 t)
  have hiter : ∀ m t, wnorm v (y (t + m) - (A ^ m) *ᵥ y t) ≤ m * (c1 * |s|) := by
    intro m t
    induction m with
    | zero => simp [wnorm]
    | succ m ih =>
      have e : y (t + (m + 1)) - (A ^ (m + 1)) *ᵥ y t
          = (y (t + m + 1) - A *ᵥ y (t + m)) + A *ᵥ (y (t + m) - (A ^ m) *ᵥ y t) := by
        rw [mulVec_sub, mulVec_mulVec, ← pow_succ']
        abel_nf
      rw [e]
      refine (wnorm_add_le hv' _ _).trans ?_
      have h2 := hnonexp 1 (y (t + m) - (A ^ m) *ᵥ y t)
      rw [pow_one] at h2
      push_cast
      linarith [herr (t + m)]
  set D : ℕ → ℝ := fun t => wnorm v (y t - u) with hD
  have hDsplit : ∀ m t, D (t + m) ≤ m * (c1 * |s|) + wnorm v ((A ^ m) *ᵥ (y t - u)) := by
    intro m t
    have e : y (t + m) - u = (y (t + m) - (A ^ m) *ᵥ y t) + (A ^ m) *ᵥ (y t - u) := by
      rw [mulVec_sub, hAmu]; abel
    simp only [hD]
    rw [e]
    exact (wnorm_add_le hv' _ _).trans (add_le_add (hiter m t) le_rfl)
  have hD0 : D 0 ≤ 2 := by
    have h1 : D 0 ≤ wnorm v (y 0) + wnorm v (-u) := by
      simp only [hD, sub_eq_add_neg]; exact wnorm_add_le hv' _ _
    have h2 : wnorm v (-u) = wnorm v u := by simp [wnorm]
    rw [h2, wnorm_of_nonneg v fun i => (hypos 0 i).le, wnorm_of_nonneg v fun i => (hu i).le,
      hy1, hvu] at h1
    linarith
  have hD1 : ∀ t, D (t + 1) ≤ D t + c1 * |s| := by
    intro t
    have h1 := hDsplit 1 t
    have h2 := hnonexp 1 (y t - u)
    simp only [Nat.cast_one, one_mul] at h1
    simp only [hD] at h1 ⊢
    linarith
  have hDk : ∀ t, D (t + k) ≤ (1 - η) * D t + k * (c1 * |s|) := by
    intro t
    have h1 := hDsplit k t
    have h2 := hcontr (y t - u) (by
      have : mass v (y t - u) = mass v (y t) - mass v u := by
        simp [mass, mul_sub, sum_sub_distrib]
      rw [this, hy1, hvu, sub_self])
    simp only [hD] at h1 ⊢
    linarith
  obtain ⟨r', hr'0, -, hr'k, hbound⟩ :=
    geometric_bound (D := D) hk (mul_nonneg hc10 (abs_nonneg s)) hη hη1 hD0 hD1 hDk
  have hrr : r' = r := by
    rw [hr, hr'k, Real.pow_rpow_inv_natCast hr'0 hk.ne']
  have hDt : D t ≤ (C₁ + C₂) * (|s| + r ^ t) := by
    refine (hbound t).trans ?_
    rw [hrr, ← hC₁]
    have e : (k / η + k) * (c1 * |s|) = C₂ * |s| := by rw [hC₂]; ring
    rw [e]
    nlinarith [mul_nonneg hC₁0 (abs_nonneg s), mul_nonneg hC₂0 (pow_nonneg hr0 t)]
  -- conclusion
  obtain ⟨i, j⟩ := e
  have hw : weight B lam v (x t) (i, j) - weight B lam v u (i, j)
      = v i * B i j / (lam * v j) * (v j * (y t j - u j)) := by
    have h1 := (hapos t).ne'
    have h2 := (hv j).ne'
    have h3 := hlam.ne'
    simp only [weight, hvu, hy, Pi.smul_apply, smul_eq_mul]
    field_simp
  have hcoord : v j * |y t j - u j| ≤ D t :=
    single_le_sum (f := fun l => v l * |(y t - u) l|)
      (fun l _ => mul_nonneg (hv' l) (abs_nonneg _)) (mem_univ j)
  rw [hw, abs_mul, abs_of_nonneg (hKterm (i, j)), abs_mul, abs_of_pos (hv j), mul_assoc K]
  exact mul_le_mul (single_le_sum (f := fun p : n × n => v p.1 * B p.1 p.2 / (lam * v p.2))
    (fun p _ => hKterm p) (mem_univ (i, j))) (hcoord.trans hDt)
    (mul_nonneg (hv' _) (abs_nonneg _)) hK0

/-- Non-vacuity of `weight_contraction`: a primitive `2 × 2` matrix with a zero entry, with eigenvalue `2` and
positive eigenvectors normalized to `v · u = 1`. -/
theorem weight_contraction_nonvacuous :
    ∃ (B : Matrix (Fin 2) (Fin 2) ℝ) (v u : Fin 2 → ℝ) (lam : ℝ), IsPrim B ∧ B 1 1 = 0 ∧ 0 < lam ∧
      (∀ i, 0 < v i) ∧ Matrix.vecMul v B = lam • v ∧ (∀ i, 0 < u i) ∧ B.mulVec u = lam • u ∧ mass v u = 1 := by
  refine ⟨!![1, 2; 1, 0], ![1, 1], ![2/3, 1/3], 2, ⟨?_, 2, by norm_num, ?_⟩, by simp, by norm_num,
    ?_, ?_, ?_, ?_, ?_⟩
  · intro i j; fin_cases i <;> fin_cases j <;> norm_num
  · intro i j; fin_cases i <;> fin_cases j <;> norm_num [pow_two, Matrix.mul_apply, Fin.sum_univ_two]
  · intro i; fin_cases i <;> norm_num
  · funext i; fin_cases i <;> norm_num [vecMul, dotProduct, Fin.sum_univ_two]
  · intro i; fin_cases i <;> norm_num
  · funext i; fin_cases i <;> norm_num [mulVec, dotProduct, Fin.sum_univ_two]
  · norm_num [mass, Fin.sum_univ_two]

end NoiseGrowth
