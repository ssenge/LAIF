import Mathlib
import U12A5_Ideal

/-!
# The three ranges of ideals and the sum

Scale identities, the bound on each term of the expected Gaussian mass in the three ranges of the
norm of the ideal, and the summation over the divisors of `q` using the bijection `a ↦ q a⁻¹`.
-/

open CycA U12A1 U12L13 NumberField RingOfIntegers Ideal MeasureTheory

namespace U12A5

section Scale

variable {d m k : ℕ}

lemma scale_a {ν ω q lam0 : ℝ} (hω : 0 < ω) (hq : 0 < q) (hk : k = d + m) (hk0 : 0 < k)
    (hlam : lam0 = ν * (ω ^ ((d : ℝ) / k) * q ^ ((m : ℝ) / k))) :
    (lam0 / ω) ^ d * lam0 ^ m = ν ^ k * q ^ m := by
  have hk' : (k : ℝ) ≠ 0 := by exact_mod_cast hk0.ne'
  have h1 : (ω ^ ((d : ℝ) / k)) ^ k = ω ^ d := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hω.le]
    have : (d : ℝ) / k * k = d := by field_simp
    rw [this, Real.rpow_natCast]
  have h2 : (q ^ ((m : ℝ) / k)) ^ k = q ^ m := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hq.le]
    have : (m : ℝ) / k * k = m := by field_simp
    rw [this, Real.rpow_natCast]
  have hlk : lam0 ^ k = ν ^ k * ω ^ d * q ^ m := by
    rw [hlam, mul_pow, mul_pow, h1, h2]; ring
  have hωd : ω ^ d ≠ 0 := by positivity
  calc (lam0 / ω) ^ d * lam0 ^ m = lam0 ^ (d + m) / ω ^ d := by rw [div_pow, pow_add]; ring
    _ = ν ^ k * q ^ m := by rw [← hk, hlk]; field_simp

lemma scale_b {ν ω q lam0 : ℝ} (hν : 0 < ν) (hω : 0 < ω) (hq : 0 < q) (hk : k = d + m)
    (hk0 : 0 < k) (hlam : lam0 = ν * (ω ^ ((d : ℝ) / k) * q ^ ((m : ℝ) / k))) :
    (lam0 / (ν * q)) ^ m = ((q / ω) ^ ((d : ℝ) * m / k))⁻¹ := by
  have hk' : (k : ℝ) ≠ 0 := by exact_mod_cast hk0.ne'
  have hqq : q ^ ((m : ℝ) / k) * q ^ ((d : ℝ) / k) = q := by
    rw [← Real.rpow_add hq]
    have : (m : ℝ) / k + d / k = 1 := by
      rw [← add_div]
      have : (m : ℝ) + d = k := by exact_mod_cast (by omega : m + d = k)
      rw [this]; field_simp
    rw [this, Real.rpow_one]
  have hqd : 0 < q ^ ((d : ℝ) / k) := by positivity
  have hr : lam0 / (ν * q) = (ω / q) ^ ((d : ℝ) / k) := by
    rw [hlam, Real.div_rpow hω.le hq.le, div_eq_div_iff (by positivity) hqd.ne']
    linear_combination (ν * ω ^ ((d : ℝ) / k)) * hqq
  rw [hr, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity), ← Real.inv_rpow (by positivity),
    inv_div]
  congr 1
  ring

end Scale

lemma mul_pow_le_of_le {W x1 x2 : ℝ} {u1 u2 : ENNReal} (d m : ℕ) (hW : 0 ≤ W) (hx1 : 0 ≤ x1)
    (hx2 : 0 ≤ x2) (h1 : u1 ≤ ENNReal.ofReal x1) (h2 : u2 ≤ ENNReal.ofReal x2) :
    ENNReal.ofReal W * u1 ^ d * u2 ^ m ≤ ENNReal.ofReal (W * x1 ^ d * x2 ^ m) := by
  rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul hW, ENNReal.ofReal_pow hx1,
    ENNReal.ofReal_pow hx2]
  gcongr

private lemma I1 (n d m : ℕ) (x1 x2 na : ℝ) :
    ((x1 / na) ^ n) ^ d * ((x2 / na) ^ n) ^ m = (x1 ^ d * x2 ^ m) ^ n / (na ^ n) ^ (d + m) := by
  simp only [div_pow]
  rw [div_mul_div_comm, ← pow_add]; congr 1; ring

private lemma I2 (n d m : ℕ) (ν q A : ℝ) (hν : ν ≠ 0) (hq : q ≠ 0) (hA : A ≠ 0) :
    (A / q ^ n) ^ m * ((ν ^ (d + m) * q ^ m) ^ n / (ν ^ n * A) ^ (d + m)) = (A⁻¹) ^ d := by
  have e1 : (ν ^ (d + m) * q ^ m) ^ n = (ν ^ n) ^ (d + m) * (q ^ n) ^ m := by ring
  rw [e1, mul_pow, div_pow, inv_pow, pow_add A d m]
  have hX : (ν ^ n) ^ (d + m) ≠ 0 := pow_ne_zero _ (pow_ne_zero _ hν)
  have hY : (q ^ n) ^ m ≠ 0 := pow_ne_zero _ (pow_ne_zero _ hq)
  have hB : A ^ d ≠ 0 := pow_ne_zero _ hA
  have hC : A ^ m ≠ 0 := pow_ne_zero _ hA
  generalize (ν ^ n) ^ (d + m) = X at *
  generalize (q ^ n) ^ m = Y at *
  generalize A ^ d = B at *
  generalize A ^ m = C at *
  field_simp

private lemma I3 (n m : ℕ) (x ν q : ℝ) :
    ((x / (ν * q)) ^ m) ^ n = (x ^ n) ^ m / ((ν ^ n) ^ m * (q ^ n) ^ m) := by
  simp only [div_pow, mul_pow, ← pow_mul]
  ring

private lemma I4 (n d m : ℕ) (t0 x ν q A na : ℝ) (hν : ν ≠ 0) (hq : q ≠ 0) (hA : A ≠ 0)
    (ht : t0 ≠ 0) (hx : x ≠ 0) (hna : na ^ n = ν ^ n * A) :
    (A / q ^ n) ^ m * (t0 ^ n) ^ d * ((t0 * x / na) ^ n) ^ m =
      (t0 ^ (d + m)) ^ n * (((x / (ν * q)) ^ m) ^ n) := by
  have e2 : ((t0 * x / na) ^ n) ^ m = (t0 ^ n) ^ m * (x ^ n) ^ m / ((ν ^ n) ^ m * A ^ m) := by
    rw [div_pow, mul_pow, hna, div_pow, mul_pow, mul_pow]
  rw [I3, e2, div_pow A]
  have e1 : (t0 ^ (d + m)) ^ n = (t0 ^ n) ^ d * (t0 ^ n) ^ m := by ring
  rw [e1]
  have h1 : (t0 ^ n) ^ d ≠ 0 := pow_ne_zero _ (pow_ne_zero _ ht)
  have h2 : (t0 ^ n) ^ m ≠ 0 := pow_ne_zero _ (pow_ne_zero _ ht)
  have h3 : (x ^ n) ^ m ≠ 0 := pow_ne_zero _ (pow_ne_zero _ hx)
  have h4 : (ν ^ n) ^ m ≠ 0 := pow_ne_zero _ (pow_ne_zero _ hν)
  have h5 : A ^ m ≠ 0 := pow_ne_zero _ hA
  have h6 : (q ^ n) ^ m ≠ 0 := pow_ne_zero _ (pow_ne_zero _ hq)
  generalize (t0 ^ n) ^ d = a1 at *
  generalize (t0 ^ n) ^ m = a2 at *
  generalize (x ^ n) ^ m = a3 at *
  generalize (ν ^ n) ^ m = a4 at *
  generalize A ^ m = a5 at *
  generalize (q ^ n) ^ m = a6 at *
  field_simp


/-- The bound for one ideal in the three ranges of its normalized determinant. -/
theorem term_le {n d m k : ℕ} (hn : 0 < n) (hk : k = d + m) (hk0 : 0 < k)
    {ν ω q t0 lam0 A na Θ : ℝ} (hν : 0 < ν) (hω : 1 ≤ ω) (hq : 0 < q) (ht0 : 0 < t0)
    (hΘ : 0 < Θ) (hlam : lam0 = ν * (ω ^ ((d : ℝ) / k) * q ^ ((m : ℝ) / k)))
    (hA : 1 ≤ A) (hna : 0 < na) (hnapow : na ^ n = ν ^ n * A)
    (hlarge : Θ * t0 ^ k ≤ (q / ω) ^ ((d : ℝ) * m / k))
    {u1 u2 : ENNReal}
    (h1a : u1 ≤ ENNReal.ofReal (3 / 2 * max 1 (t0 * (lam0 / ω) / na) ^ n))
    (h1b : u1 ≤ ENNReal.ofReal (3 / 2 * max ((lam0 / ω) / na) t0 ^ n))
    (h2a : u2 ≤ ENNReal.ofReal (3 / 2 * max 1 (t0 * lam0 / na) ^ n))
    (h2b : u2 ≤ ENNReal.ofReal (3 / 2 * max (lam0 / na) t0 ^ n)) :
    ENNReal.ofReal ((A / q ^ n) ^ m) * u1 ^ d * u2 ^ m ≤
      ENNReal.ofReal ((3 / 2) ^ k * ((A⁻¹) ^ d + (A / q ^ n) ^ m + (Θ ^ n)⁻¹)) := by
  have hna' : na ≠ 0 := hna.ne'
  have hω0 : 0 < ω := by linarith
  have hω' : ω ≠ 0 := hω0.ne'
  have hlam0 : 0 < lam0 := by rw [hlam]; positivity
  have hA0 : 0 < A := by linarith
  have hqn : 0 < q ^ n := by positivity
  have hW : 0 ≤ (A / q ^ n) ^ m := by positivity
  have hs1 : 0 < lam0 / ω := by positivity
  have hs12 : lam0 / ω ≤ lam0 := by
    rw [div_le_iff₀ hω0]; nlinarith
  have hK1 : (lam0 / ω) ^ d * lam0 ^ m = ν ^ k * q ^ m := scale_a hω0 hq hk hk0 hlam
  have hK2 : (lam0 / (ν * q)) ^ m = ((q / ω) ^ ((d : ℝ) * m / k))⁻¹ := scale_b hν hω0 hq hk hk0 hlam
  subst hk
  set P : ℝ := (q / ω) ^ ((d : ℝ) * m / ((d + m : ℕ) : ℝ)) with hP
  have hPpos : 0 < P := by positivity
  have hnn : (0 : ℝ) ≤ 3 / 2 := by norm_num
  have hR1 : 0 ≤ (A⁻¹) ^ d := by positivity
  have hR2 : 0 ≤ (A / q ^ n) ^ m := hW
  have hR3 : 0 ≤ (Θ ^ n)⁻¹ := by positivity
  have c32 : (3 / 2 : ℝ) ^ (d + m) = (3 / 2) ^ d * (3 / 2) ^ m := pow_add _ _ _
  by_cases hc1 : na ≤ (lam0 / ω) / t0
  · -- small ideals
    have e1 : t0 ≤ (lam0 / ω) / na := by
      rw [le_div_iff₀ hna]; rw [le_div_iff₀ ht0] at hc1; linarith
    have e2 : (lam0 / ω) / na ≤ lam0 / na := by gcongr
    have m1 : max ((lam0 / ω) / na) t0 = (lam0 / ω) / na := max_eq_left e1
    have m2 : max (lam0 / na) t0 = lam0 / na := max_eq_left (e1.trans e2)
    rw [m1] at h1b; rw [m2] at h2b
    refine (mul_pow_le_of_le d m hW (by positivity) (by positivity) h1b h2b).trans ?_
    refine ENNReal.ofReal_le_ofReal ?_
    have key : (A / q ^ n) ^ m * (((lam0 / ω) / na) ^ n) ^ d * ((lam0 / na) ^ n) ^ m = (A⁻¹) ^ d := by
      have h5 : ((lam0 / ω) ^ d * lam0 ^ m) ^ n = (ν ^ (d + m) * q ^ m) ^ n := by rw [hK1]
      rw [mul_assoc, I1 n d m (lam0 / ω) lam0 na, h5, hnapow]
      exact I2 n d m ν q A hν.ne' hq.ne' hA0.ne'
    calc (A / q ^ n) ^ m * ((3 / 2 * ((lam0 / ω) / na) ^ n) ^ d) * (3 / 2 * (lam0 / na) ^ n) ^ m
        = (3 / 2) ^ (d + m) * ((A / q ^ n) ^ m * (((lam0 / ω) / na) ^ n) ^ d * ((lam0 / na) ^ n) ^ m) := by
          rw [mul_pow, mul_pow, c32]; ring
      _ = (3 / 2) ^ (d + m) * (A⁻¹) ^ d := by rw [key]
      _ ≤ _ := by
          gcongr
          linarith
  · push_neg at hc1
    by_cases hc2 : t0 * lam0 ≤ na
    · -- large ideals
      have e1 : t0 * lam0 / na ≤ 1 := by rw [div_le_one hna]; exact hc2
      have e2 : t0 * (lam0 / ω) / na ≤ 1 := by
        refine le_trans ?_ e1
        gcongr
      have m1 : max 1 (t0 * (lam0 / ω) / na) = 1 := max_eq_left e2
      have m2 : max 1 (t0 * lam0 / na) = 1 := max_eq_left e1
      rw [m1] at h1a; rw [m2] at h2a
      refine (mul_pow_le_of_le d m hW (by positivity) (by positivity) h1a h2a).trans ?_
      refine ENNReal.ofReal_le_ofReal ?_
      calc (A / q ^ n) ^ m * (3 / 2 * 1 ^ n) ^ d * (3 / 2 * 1 ^ n) ^ m
          = (3 / 2) ^ (d + m) * (A / q ^ n) ^ m := by rw [one_pow, mul_one, c32]; ring
        _ ≤ _ := by
          gcongr
          linarith
    · -- middle ideals
      push_neg at hc2
      have e1 : (lam0 / ω) / na < t0 := by
        rw [div_lt_iff₀ hna]; rw [div_lt_iff₀ ht0] at hc1; linarith
      have e2 : 1 < t0 * lam0 / na := by rw [lt_div_iff₀ hna]; linarith
      have m1 : max ((lam0 / ω) / na) t0 = t0 := max_eq_right e1.le
      have m2 : max 1 (t0 * lam0 / na) = t0 * lam0 / na := max_eq_right e2.le
      rw [m1] at h1b; rw [m2] at h2a
      refine (mul_pow_le_of_le d m hW (by positivity) (by positivity) h1b h2a).trans ?_
      refine ENNReal.ofReal_le_ofReal ?_
      have key : (A / q ^ n) ^ m * ((t0 ^ n) ^ d) * ((t0 * lam0 / na) ^ n) ^ m =
          (t0 ^ (d + m)) ^ n * (P⁻¹) ^ n := by
        rw [← hK2]
        exact I4 n d m t0 lam0 ν q A na hν.ne' hq.ne' hA0.ne' ht0.ne' hlam0.ne' hnapow
      have hPn : (t0 ^ (d + m)) ^ n * (P⁻¹) ^ n ≤ (Θ ^ n)⁻¹ := by
        rw [inv_pow, ← div_eq_mul_inv, div_le_iff₀ (by positivity), inv_mul_eq_div,
          le_div_iff₀ (by positivity)]
        have := pow_le_pow_left₀ (by positivity) hlarge n
        calc (t0 ^ (d + m)) ^ n * Θ ^ n = (Θ * t0 ^ (d + m)) ^ n := by ring
          _ ≤ P ^ n := this
      calc (A / q ^ n) ^ m * (3 / 2 * t0 ^ n) ^ d * (3 / 2 * (t0 * lam0 / na) ^ n) ^ m
          = (3 / 2) ^ (d + m) * ((A / q ^ n) ^ m * ((t0 ^ n) ^ d) * ((t0 * lam0 / na) ^ n) ^ m) := by
            rw [mul_pow, mul_pow, pow_add]; ring
        _ ≤ (3 / 2) ^ (d + m) * (Θ ^ n)⁻¹ := by
            rw [key]; gcongr
        _ ≤ _ := by
            gcongr
            linarith

section Sum

variable (c : ℕ) [NeZero c] (K : Type*) [Field K] [NumberField K]
  [hK : IsCyclotomicExtension {c} ℚ K]

include hK in
/-- The absolute norm of `q R` is `q^n`, `n = φ(c)`. -/
lemma absNorm_qI (q : ℕ) : Ideal.absNorm (qI K q) = q ^ c.totient := by
  rw [qI, Ideal.absNorm_span_singleton]
  have : (q : 𝓞 K) = algebraMap ℤ (𝓞 K) (q : ℤ) := by simp
  rw [this, Algebra.norm_algebraMap, (pbZ c K).finrank, pbZ_dim]
  simp

/-- Every divisor of `q R` has a complementary divisor. -/
lemma exists_flip (q : ℕ) (hq : q ≠ 0) :
    ∃ σ : Ideal (𝓞 K) → Ideal (𝓞 K), ∀ a ∈ divs (qI K q),
      σ a ∈ divs (qI K q) ∧ a * σ a = qI K q := by
  have hI := qI_ne_bot K hq
  have h : ∀ a : Ideal (𝓞 K), ∃ b : Ideal (𝓞 K), a ∈ divs (qI K q) →
      b ∈ divs (qI K q) ∧ a * b = qI K q := by
    intro a
    by_cases ha : a ∈ divs (qI K q)
    · obtain ⟨b, hb⟩ := (mem_divs_iff hI).1 ha
      refine ⟨b, fun _ => ⟨(mem_divs_iff hI).2 ⟨a, by rw [hb, mul_comm]⟩, hb.symm⟩⟩
    · exact ⟨⊥, fun h => absurd h ha⟩
  exact ⟨fun a => (h a).choose, fun a ha => (h a).choose_spec ha⟩

lemma Nm_pos {q : ℕ} (hq : q ≠ 0) {a : Ideal (𝓞 K)} (ha : a ∈ divs (qI K q)) : 1 ≤ Nm a := by
  have hI := qI_ne_bot K hq
  have hne : a ≠ ⊥ := by
    intro h
    obtain ⟨b, hb⟩ := (mem_divs_iff hI).1 ha
    exact hI (by rw [hb, h]; simp)
  have : Ideal.absNorm a ≠ 0 := fun h => hne (Ideal.absNorm_eq_zero_iff.1 h)
  unfold Nm
  exact_mod_cast Nat.one_le_iff_ne_zero.2 this

include hK in
/-- The sum over the divisors of `q` of `(Nm a / q^n)^m` is at most `∑ Nm(a)⁻¹`, for `m ≥ 1`. -/
theorem sum_flip_le {q : ℕ} (hq : q ≠ 0) {m : ℕ} (hm : 1 ≤ m) :
    ∑ a ∈ divs (qI K q), (Nm a / (q : ℝ) ^ c.totient) ^ m ≤
      ∑ a ∈ divs (qI K q), (Nm a)⁻¹ := by
  have hI := qI_ne_bot K hq
  obtain ⟨σ, hσ⟩ := exists_flip K q hq
  have hQ : (0 : ℝ) < (q : ℝ) ^ c.totient := by positivity
  have hprod : ∀ a ∈ divs (qI K q), Nm a * Nm (σ a) = (q : ℝ) ^ c.totient := by
    intro a ha
    unfold Nm
    rw [← Nat.cast_mul, ← map_mul, (hσ a ha).2, absNorm_qI c K q]
    push_cast; rfl
  have hinj : ∀ a ∈ divs (qI K q), ∀ b ∈ divs (qI K q), σ a = σ b → a = b := by
    intro a ha b hb h
    have hne : σ a ≠ ⊥ := by
      intro h0
      have := (hσ a ha).2
      rw [h0] at this; simp at this; exact hI this.symm
    have h1 := (hσ a ha).2
    have h2 := (hσ b hb).2
    rw [← h] at h2
    exact mul_right_cancel₀ hne (h1.trans h2.symm)
  calc ∑ a ∈ divs (qI K q), (Nm a / (q : ℝ) ^ c.totient) ^ m
      = ∑ a ∈ divs (qI K q), ((Nm (σ a))⁻¹) ^ m := by
        refine Finset.sum_congr rfl fun a ha => ?_
        have h1 := Nm_pos K hq (hσ a ha).1
        have h0 := Nm_pos K hq ha
        have : Nm a / (q : ℝ) ^ c.totient = (Nm (σ a))⁻¹ := by
          rw [← hprod a ha]; field_simp
        rw [this]
    _ ≤ ∑ a ∈ divs (qI K q), (Nm (σ a))⁻¹ := by
        refine Finset.sum_le_sum fun a ha => ?_
        have h1 := Nm_pos K hq (hσ a ha).1
        exact pow_le_of_le_one (by positivity) (inv_le_one_of_one_le₀ h1) (by omega)
    _ = ∑ a ∈ divs (qI K q), (Nm a)⁻¹ := by
        refine Finset.sum_bij (fun a _ => σ a) (fun a ha => (hσ a ha).1) hinj ?_ (fun _ _ => rfl)
        intro b hb
        refine ⟨σ b, (hσ b hb).1, ?_⟩
        have h1 := (hσ b hb).2
        have h2 := (hσ (σ b) (hσ b hb).1).2
        have hne : σ b ≠ ⊥ := by
          intro h0
          rw [h0] at h1; simp at h1; exact hI h1.symm
        exact mul_left_cancel₀ hne (h2.trans (h1.symm.trans (mul_comm _ _)))

end Sum

end U12A5
