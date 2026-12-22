import PermBarrier.Pair

/-!
# Upper and lower bounds for the loss along the segment
-/

open MeasureTheory

namespace PermBarrier

variable {d m M : ℕ}

lemma cs_weighted {ι : Type*} (s : Finset ι) (D μ Z : ι → ℝ) (hμ : ∀ i, 0 ≤ μ i) (hD : ∀ i, 0 ≤ D i)
    (hZ : ∀ i, 0 ≤ Z i) (h : ∀ i, D i ≤ μ i * √(Z i)) :
    (∑ i ∈ s, D i) ^ 2 ≤ (∑ i ∈ s, μ i) * ∑ i ∈ s, μ i * Z i := by
  have h1 : ∑ i ∈ s, D i ≤ ∑ i ∈ s, μ i * √(Z i) := Finset.sum_le_sum (fun i _ => h i)
  have h0 : 0 ≤ ∑ i ∈ s, D i := Finset.sum_nonneg (fun i _ => hD i)
  have h2 := Finset.sum_mul_sq_le_sq_mul_sq s (fun i => √(μ i)) (fun i => √(μ i) * √(Z i))
  have e1 : ∀ i, √(μ i) * (√(μ i) * √(Z i)) = μ i * √(Z i) := by
    intro i; rw [← mul_assoc, Real.mul_self_sqrt (hμ i)]
  have e2 : ∀ i, (√(μ i)) ^ 2 = μ i := fun i => Real.sq_sqrt (hμ i)
  have e3 : ∀ i, (√(μ i) * √(Z i)) ^ 2 = μ i * Z i := by
    intro i; rw [mul_pow, Real.sq_sqrt (hμ i), Real.sq_sqrt (hZ i)]
  simp only [e1, e2, e3] at h2
  calc (∑ i ∈ s, D i) ^ 2 ≤ (∑ i ∈ s, μ i * √(Z i)) ^ 2 := pow_le_pow_left₀ h0 h1 2
    _ ≤ _ := h2

lemma min_mul_le {c e : ℝ} (hc : 0 ≤ c) (he : 0 ≤ e) (u v : ℝ) :
    min (c * |u|) (e * |v|) ≤ min c e * √(u ^ 2 + v ^ 2) := by
  have hu : |u| ≤ √(u ^ 2 + v ^ 2) := Real.abs_le_sqrt (by nlinarith [sq_nonneg v])
  have hv : |v| ≤ √(u ^ 2 + v ^ 2) := Real.abs_le_sqrt (by nlinarith [sq_nonneg u])
  rcases le_total c e with hce | hce
  · rw [min_eq_left hce]
    exact le_trans (min_le_left _ _) (mul_le_mul_of_nonneg_left hu hc)
  · rw [min_eq_right hce]
    exact le_trans (min_le_right _ _) (mul_le_mul_of_nonneg_left hv he)

/-- The summand of the path formula. -/
noncomputable def Dfun (h : M ≤ d) (A B : Student m M) (σ : Equiv.Perm (Fin m)) (t : ℝ) (i : Fin m)
    (x : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1) : ℝ :=
  gg (t * (A.r i * co (Fin.castLE h (A.ty i)) x)) ((1 - t) * (B.r (σ i) * co (Fin.castLE h (B.ty (σ i))) x))

lemma Dfun_continuous (h : M ≤ d) (A B : Student m M) (σ : Equiv.Perm (Fin m)) (t : ℝ) (i : Fin m) :
    Continuous (Dfun h A B σ t i) := by
  unfold Dfun
  have := gg_continuous
  have h1 := co_continuous (Fin.castLE h (A.ty i))
  have h2 := co_continuous (Fin.castLE h (B.ty (σ i)))
  exact this.comp ((by fun_prop : Continuous fun x : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 =>
    t * (A.r i * co (Fin.castLE h (A.ty i)) x)).prodMk
    (by fun_prop : Continuous fun x : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 =>
    (1 - t) * (B.r (σ i) * co (Fin.castLE h (B.ty (σ i))) x)))

lemma loss_eq_sum' (h : M ≤ d) (A B : Student m M) (σ : Equiv.Perm (Fin m)) {t : ℝ}
    (ht : t ∈ Set.Icc (0:ℝ) 1) :
    loss h (pathW h A B σ t) = (1 / 2) * ∫ x, (∑ i, Dfun h A B σ t i x) ^ 2 ∂(sphereLaw d) :=
  loss_eq_sum h A B σ ht

lemma Dfun_nonneg (h : M ≤ d) (A B : Student m M) (σ : Equiv.Perm (Fin m)) (t : ℝ) (i : Fin m)
    (x : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1) : 0 ≤ Dfun h A B σ t i x := gg_nonneg _ _

lemma Dfun_same (h : M ≤ d) (A B : Student m M) (σ : Equiv.Perm (Fin m)) {t : ℝ}
    (ht : t ∈ Set.Icc (0:ℝ) 1) (i : Fin m) (hi : A.ty i = B.ty (σ i))
    (x : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1) : Dfun h A B σ t i x = 0 := by
  unfold Dfun
  rw [← hi, ← mul_assoc, ← mul_assoc]
  exact gg_same _ _ _ (mul_nonneg ht.1 (A.nonneg i)) (mul_nonneg (by linarith [ht.2]) (B.nonneg _))

/-- The weight of a pair along the segment. -/
noncomputable def mu (A B : Student m M) (σ : Equiv.Perm (Fin m)) (t : ℝ) (i : Fin m) : ℝ :=
  if A.ty i = B.ty (σ i) then 0 else min (t * A.r i) ((1 - t) * B.r (σ i))

lemma mu_nonneg (A B : Student m M) (σ : Equiv.Perm (Fin m)) {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1)
    (i : Fin m) : 0 ≤ mu A B σ t i := by
  unfold mu; split_ifs
  · exact le_rfl
  · exact le_min (mul_nonneg ht.1 (A.nonneg i)) (mul_nonneg (by linarith [ht.2]) (B.nonneg _))

lemma mu_le (A B : Student m M) (σ : Equiv.Perm (Fin m)) {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1)
    (i : Fin m) : mu A B σ t i ≤ if A.ty i = B.ty (σ i) then 0 else min (A.r i) (B.r (σ i)) := by
  unfold mu; split_ifs
  · exact le_rfl
  · apply min_le_min
    · calc t * A.r i ≤ 1 * A.r i := mul_le_mul_of_nonneg_right ht.2 (A.nonneg i)
        _ = A.r i := one_mul _
    · calc (1 - t) * B.r (σ i) ≤ 1 * B.r (σ i) :=
            mul_le_mul_of_nonneg_right (by linarith [ht.1]) (B.nonneg _)
        _ = B.r (σ i) := one_mul _

lemma Dfun_le (h : M ≤ d) (A B : Student m M) (σ : Equiv.Perm (Fin m)) {t : ℝ}
    (ht : t ∈ Set.Icc (0:ℝ) 1) (i : Fin m) (x : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1) :
    Dfun h A B σ t i x ≤ mu A B σ t i *
      √((co (Fin.castLE h (A.ty i)) x) ^ 2 + (co (Fin.castLE h (B.ty (σ i))) x) ^ 2) := by
  unfold mu
  split_ifs with hi
  · rw [Dfun_same h A B σ ht i hi x]; simp
  · refine le_trans (gg_le_min _ _) ?_
    have hc : 0 ≤ t * A.r i := mul_nonneg ht.1 (A.nonneg i)
    have he : 0 ≤ (1 - t) * B.r (σ i) := mul_nonneg (by linarith [ht.2]) (B.nonneg _)
    have := min_mul_le hc he (co (Fin.castLE h (A.ty i)) x) (co (Fin.castLE h (B.ty (σ i))) x)
    have e1 : |t * (A.r i * co (Fin.castLE h (A.ty i)) x)| = (t * A.r i) * |co (Fin.castLE h (A.ty i)) x| := by
      rw [← mul_assoc, abs_mul, abs_of_nonneg hc]
    have e2 : |(1 - t) * (B.r (σ i) * co (Fin.castLE h (B.ty (σ i))) x)| =
        ((1 - t) * B.r (σ i)) * |co (Fin.castLE h (B.ty (σ i))) x| := by
      rw [← mul_assoc, abs_mul, abs_of_nonneg he]
    rw [e1, e2]
    exact this

lemma loss_path_le [NeZero d] (h : M ≤ d) (A B : Student m M) (σ : Equiv.Perm (Fin m)) {t : ℝ}
    (ht : t ∈ Set.Icc (0:ℝ) 1) : loss h (pathW h A B σ t) ≤ cost A B σ ^ 2 / d := by
  have hd : (0:ℝ) < d := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne d)
  rw [loss_eq_sum' h A B σ ht]
  set S := ∑ i, mu A B σ t i with hS
  have hS0 : 0 ≤ S := Finset.sum_nonneg (fun i _ => mu_nonneg A B σ ht i)
  have hSc : S ≤ cost A B σ := by
    unfold cost; rw [hS]
    exact Finset.sum_le_sum (fun i _ => mu_le A B σ ht i)
  set Z : Fin m → Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 → ℝ := fun i x =>
    (co (Fin.castLE h (A.ty i)) x) ^ 2 + (co (Fin.castLE h (B.ty (σ i))) x) ^ 2 with hZ
  have hZc : ∀ i, Continuous (Z i) := by
    intro i
    have h1 := co_continuous (Fin.castLE h (A.ty i))
    have h2 := co_continuous (Fin.castLE h (B.ty (σ i)))
    simp only [hZ]; fun_prop
  have hpt : ∀ x, (∑ i, Dfun h A B σ t i x) ^ 2 ≤ S * ∑ i, mu A B σ t i * Z i x := by
    intro x
    exact cs_weighted Finset.univ (fun i => Dfun h A B σ t i x) (mu A B σ t) (fun i => Z i x)
      (mu_nonneg A B σ ht) (Dfun_nonneg h A B σ t · x) (fun i => by simp only [hZ]; positivity)
      (fun i => Dfun_le h A B σ ht i x)
  have hint : ∫ x, (∑ i, Dfun h A B σ t i x) ^ 2 ∂(sphereLaw d) ≤
      ∫ x, S * ∑ i, mu A B σ t i * Z i x ∂(sphereLaw d) := by
    apply integral_mono
    · exact integrable_of_continuous ((continuous_finsetSum _ (fun i _ => Dfun_continuous h A B σ t i)).pow 2)
    · exact integrable_of_continuous (continuous_const.mul (continuous_finsetSum _
        (fun i _ => continuous_const.mul (hZc i))))
    · exact hpt
  have hZi : ∀ i, ∫ x, Z i x ∂(sphereLaw d) = 2 / d := by
    intro i
    simp only [hZ]
    have i1 : Integrable (fun x : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 =>
        (co (Fin.castLE h (A.ty i)) x) ^ 2) (sphereLaw d) :=
      integrable_of_continuous ((co_continuous _).pow 2)
    have i2 : Integrable (fun x : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 =>
        (co (Fin.castLE h (B.ty (σ i))) x) ^ 2) (sphereLaw d) :=
      integrable_of_continuous ((co_continuous _).pow 2)
    rw [integral_add i1 i2, integral_co_sq, integral_co_sq]
    ring
  have hrhs : ∫ x, S * ∑ i, mu A B σ t i * Z i x ∂(sphereLaw d) = S * (S * (2 / d)) := by
    rw [integral_const_mul, integral_sum' Finset.univ (fun i x => mu A B σ t i * Z i x)
      (fun i => continuous_const.mul (hZc i))]
    congr 2
    simp_rw [integral_const_mul, hZi]
    rw [← Finset.sum_mul]
  rw [hrhs] at hint
  have : S * (S * (2 / d)) ≤ cost A B σ ^ 2 * (2 / d) := by
    have h2d : 0 ≤ 2 / (d:ℝ) := by positivity
    nlinarith [mul_nonneg hS0 h2d, mul_nonneg (sub_nonneg.mpr hSc) h2d, mul_nonneg hS0 (sub_nonneg.mpr hSc)]
  calc (1 / 2) * ∫ x, (∑ i, Dfun h A B σ t i x) ^ 2 ∂(sphereLaw d)
      ≤ (1 / 2) * (cost A B σ ^ 2 * (2 / d)) := by gcongr; linarith
    _ = cost A B σ ^ 2 / d := by ring


lemma sq_integral_le [NeZero d] {F : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 → ℝ}
    (hF : Continuous F) : (∫ x, F x ∂(sphereLaw d)) ^ 2 ≤ ∫ x, (F x) ^ 2 ∂(sphereLaw d) := by
  set c := ∫ x, F x ∂(sphereLaw d) with hc
  have h0 : 0 ≤ ∫ x, (F x - c) ^ 2 ∂(sphereLaw d) := integral_nonneg (fun x => sq_nonneg _)
  have e : ∀ x, (F x - c) ^ 2 = (F x) ^ 2 - 2 * c * F x + c ^ 2 := fun x => by ring
  simp_rw [e] at h0
  have i1 : Integrable (fun x => (F x) ^ 2) (sphereLaw d) := integrable_of_continuous (hF.pow 2)
  have i2 : Integrable (fun x => 2 * c * F x) (sphereLaw d) :=
    integrable_of_continuous (continuous_const.mul hF)
  have i3 : Integrable (fun _ : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 => c ^ 2) (sphereLaw d) :=
    integrable_const _
  have e2 : ∫ x, ((F x) ^ 2 - 2 * c * F x + c ^ 2) ∂(sphereLaw d)
      = (∫ x, (F x) ^ 2 ∂(sphereLaw d)) - 2 * c * c + c ^ 2 := by
    rw [integral_add (f := fun x => (F x) ^ 2 - 2 * c * F x) (g := fun _ => c ^ 2) (i1.sub i2) i3,
      integral_sub i1 i2, integral_const_mul, ← hc]
    simp
  rw [e2] at h0
  nlinarith

lemma sqrt2_lt : √2 < 1.42 := by
  rw [Real.sqrt_lt' (by norm_num)]; norm_num

lemma integral_Dfun_ge [NeZero d] (h : M ≤ d) (A B : Student m M) (σ : Equiv.Perm (Fin m)) (i : Fin m) :
    (if A.ty i = B.ty (σ i) then 0 else min (A.r i) (B.r (σ i))) * (1 / (20 * √(d:ℝ)))
      ≤ ∫ x, Dfun h A B σ (1 / 2) i x ∂(sphereLaw d) := by
  have hd : (0:ℝ) < d := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne d)
  have hsd : 0 < √(d:ℝ) := Real.sqrt_pos.mpr hd
  have hI : ∫ x, 0 ∂(sphereLaw d) ≤ ∫ x, Dfun h A B σ (1 / 2) i x ∂(sphereLaw d) :=
    integral_mono (integrable_const _) (integrable_of_continuous (Dfun_continuous h A B σ _ i))
      (fun x => Dfun_nonneg h A B σ _ i x)
  simp only [integral_zero] at hI
  by_cases hi : A.ty i = B.ty (σ i)
  · rw [if_pos hi]; simpa using hI
  · rw [if_neg hi]
    set a := Fin.castLE h (A.ty i) with ha
    set b := Fin.castLE h (B.ty (σ i)) with hb
    have hab : a ≠ b := fun e => hi (Fin.castLE_injective h e)
    have hr := A.nonneg i
    have hs := B.nonneg (σ i)
    have hpt : ∀ x, (1 / 2 * min (A.r i) (B.r (σ i))) * gg (co a x) (co b x) ≤ Dfun h A B σ (1 / 2) i x := by
      intro x
      have := gg_scale (c := 1 / 2 * A.r i) (e := 1 / 2 * B.r (σ i)) (by positivity) (by positivity)
        (co a x) (co b x)
      have hm : min (1 / 2 * A.r i) (1 / 2 * B.r (σ i)) = 1 / 2 * min (A.r i) (B.r (σ i)) := by
        rw [← mul_min_of_nonneg _ _ (by norm_num : (0:ℝ) ≤ 1 / 2)]
      rw [hm] at this
      unfold Dfun
      rw [show (1 - 1 / 2 : ℝ) = 1 / 2 by norm_num]
      simpa [mul_assoc] using this
    have h1 : ∫ x, (1 / 2 * min (A.r i) (B.r (σ i))) * gg (co a x) (co b x) ∂(sphereLaw d)
        ≤ ∫ x, Dfun h A B σ (1 / 2) i x ∂(sphereLaw d) :=
      integral_mono (integrable_of_continuous (continuous_const.mul (continuous_gg_co a b)))
        (integrable_of_continuous (Dfun_continuous h A B σ _ i)) hpt
    rw [integral_const_mul, integral_gg_co hab] at h1
    refine le_trans ?_ h1
    have hK := integral_abs_ge (d := d) a
    have h2 := sqrt2_lt
    have hmin : 0 ≤ min (A.r i) (B.r (σ i)) := le_min hr hs
    have hq : 0 ≤ 2 - √2 := by linarith
    calc min (A.r i) (B.r (σ i)) * (1 / (20 * √(d:ℝ)))
        ≤ min (A.r i) (B.r (σ i)) * (((2 - √2) / 4) * (5 / (9 * √(d:ℝ)))) := by
          apply mul_le_mul_of_nonneg_left _ hmin
          rw [div_mul_div_comm, div_le_div_iff₀ (by positivity) (by positivity)]
          nlinarith [hsd]
      _ ≤ min (A.r i) (B.r (σ i)) * (((2 - √2) / 4) * ∫ x, |co a x| ∂(sphereLaw d)) := by
          apply mul_le_mul_of_nonneg_left _ hmin
          exact mul_le_mul_of_nonneg_left hK (by positivity)
      _ = 1 / 2 * min (A.r i) (B.r (σ i)) * ((2 - √2) / 2 * ∫ x, |co a x| ∂(sphereLaw d)) := by ring

lemma loss_half_ge [NeZero d] (h : M ≤ d) (A B : Student m M) (σ : Equiv.Perm (Fin m)) :
    cost A B σ ^ 2 / (1000 * d) ≤ loss h (pathW h A B σ (1 / 2)) := by
  have hd : (0:ℝ) < d := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne d)
  have hsd : 0 < √(d:ℝ) := Real.sqrt_pos.mpr hd
  have ht : (1 / 2 : ℝ) ∈ Set.Icc (0:ℝ) 1 := ⟨by norm_num, by norm_num⟩
  rw [loss_eq_sum' h A B σ ht]
  set F : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 → ℝ := fun x => ∑ i, Dfun h A B σ (1 / 2) i x with hF
  have hFc : Continuous F := continuous_finsetSum _ (fun i _ => Dfun_continuous h A B σ _ i)
  have hint : cost A B σ * (1 / (20 * √(d:ℝ))) ≤ ∫ x, F x ∂(sphereLaw d) := by
    simp only [hF]
    rw [integral_sum' Finset.univ (fun i x => Dfun h A B σ (1 / 2) i x)
      (fun i => Dfun_continuous h A B σ _ i)]
    unfold cost
    rw [Finset.sum_mul]
    exact Finset.sum_le_sum (fun i _ => integral_Dfun_ge h A B σ i)
  have hc0 : 0 ≤ cost A B σ := by
    unfold cost
    exact Finset.sum_nonneg (fun i _ => by split_ifs; exact le_rfl; exact le_min (A.nonneg i) (B.nonneg _))
  have hp : 0 ≤ cost A B σ * (1 / (20 * √(d:ℝ))) := by positivity
  have h2 := sq_integral_le hFc
  have h3 : (cost A B σ * (1 / (20 * √(d:ℝ)))) ^ 2 ≤ (∫ x, F x ∂(sphereLaw d)) ^ 2 :=
    pow_le_pow_left₀ hp hint 2
  have h4 : (cost A B σ * (1 / (20 * √(d:ℝ)))) ^ 2 = cost A B σ ^ 2 / (400 * d) := by
    rw [mul_pow, div_pow, one_pow, mul_pow, Real.sq_sqrt hd.le]
    field_simp; norm_num
  have h5 : cost A B σ ^ 2 / (1000 * d) ≤ cost A B σ ^ 2 / (400 * d) := by
    apply div_le_div_of_nonneg_left (sq_nonneg _) (by positivity)
    nlinarith
  have h6 : 0 ≤ cost A B σ ^ 2 / (400 * d) := by positivity
  show cost A B σ ^ 2 / (1000 * d) ≤ 1 / 2 * ∫ x, (F x) ^ 2 ∂(sphereLaw d)
  have : cost A B σ ^ 2 / (400 * d) / 2 = cost A B σ ^ 2 / (800 * d) := by field_simp; ring
  have h7 : cost A B σ ^ 2 / (1000 * d) ≤ cost A B σ ^ 2 / (800 * d) := by
    apply div_le_div_of_nonneg_left (sq_nonneg _) (by positivity)
    nlinarith
  nlinarith

end PermBarrier
