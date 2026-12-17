import Units.T18Real

/-!
# Exponent comparison for a split `(a, b, c)` of `p`

With `k = b + 2c`, `L = 4a + 3b + 2c` and `p = a + b + c`, the quantity
`F = 4^L (4p)^(4p) a^a b^b c^c / (k^k L^L p^p 4^b 6^c)` is compared with `A^a B^b C^c`, where
`A = α r^4`, `B = β r^3 / (4κ)`, `C = γ r^2 / (6κ^2)` and `r = 4 / (1 - κ)`, for reference shares
`α + β + γ = 1` and a reference value `κ ∈ (0,1)`.
-/

open Real

namespace T18

/-- The three base factors. -/
noncomputable def cA (α κ : ℝ) : ℝ := α * (4 / (1 - κ)) ^ 4
noncomputable def cB (β κ : ℝ) : ℝ := β * (4 / (1 - κ)) ^ 3 / (4 * κ)
noncomputable def cC (γ κ : ℝ) : ℝ := γ * (4 / (1 - κ)) ^ 2 / (6 * κ ^ 2)

lemma abc_id (a b c : ℕ) (α β γ κ : ℝ) (hκ0 : 0 < κ) (hκ1 : κ < 1) :
    cA α κ ^ a * cB β κ ^ b * cC γ κ ^ c *
      (κ ^ (b + 2 * c) * (1 - κ) ^ (4 * a + 3 * b + 2 * c) * 4 ^ b * 6 ^ c)
      = 4 ^ (4 * a + 3 * b + 2 * c) * (α ^ a * β ^ b * γ ^ c) := by
  have h1 : (1 - κ) ≠ 0 := by linarith
  have h2 : κ ≠ 0 := hκ0.ne'
  unfold cA cB cC
  simp only [mul_pow, div_pow, pow_add, pow_mul]
  field_simp


/-- Upper comparison. -/
theorem upper_core (a b c p k L : ℕ) (hp : p = a + b + c) (hk : k = b + 2 * c)
    (hL : L = 4 * a + 3 * b + 2 * c) (hp0 : 0 < p) (α β γ κ : ℝ) (hα : 0 < α) (hβ : 0 < β)
    (hγ : 0 < γ) (hκ0 : 0 < κ) (hκ1 : κ < 1) :
    (4 : ℝ) ^ L * ((4 * p : ℕ) : ℝ) ^ (4 * p) * ((a : ℝ) ^ a * (b : ℝ) ^ b * (c : ℝ) ^ c)
      ≤ exp (a * (a / (p * α) - 1) + b * (b / (p * β) - 1) + c * (c / (p * γ) - 1)) *
        (cA α κ ^ a * cB β κ ^ b * cC γ κ ^ c) *
        ((k : ℝ) ^ k * (L : ℝ) ^ L * (p : ℝ) ^ p * 4 ^ b * 6 ^ c) := by
  have hP : (0 : ℝ) < p := by exact_mod_cast hp0
  have hPe : (p : ℝ) = a + b + c := by rw [hp]; push_cast; ring
  have hkL : k + L = 4 * p := by omega
  -- the three tangent bounds
  have ha := nat_pow_le a (p * α) (by positivity)
  have hb := nat_pow_le b (p * β) (by positivity)
  have hc := nat_pow_le c (p * γ) (by positivity)
  have habc : (a : ℝ) ^ a * (b : ℝ) ^ b * (c : ℝ) ^ c ≤
      ((p : ℝ) ^ p * (α ^ a * β ^ b * γ ^ c)) *
        exp (a * (a / (p * α) - 1) + b * (b / (p * β) - 1) + c * (c / (p * γ) - 1)) := by
    have := mul_le_mul (mul_le_mul ha hb (by positivity) (by positivity)) hc (by positivity)
      (by positivity)
    calc (a : ℝ) ^ a * (b : ℝ) ^ b * (c : ℝ) ^ c
        ≤ (p * α) ^ a * exp (a * (a / (p * α) - 1)) * ((p * β) ^ b * exp (b * (b / (p * β) - 1)))
          * ((p * γ) ^ c * exp (c * (c / (p * γ) - 1))) := this
      _ = ((p : ℝ) ^ p * (α ^ a * β ^ b * γ ^ c)) *
        exp (a * (a / (p * α) - 1) + b * (b / (p * β) - 1) + c * (c / (p * γ) - 1)) := by
        rw [Real.exp_add, Real.exp_add, hp, mul_pow, mul_pow, mul_pow]
        push_cast
        rw [pow_add, pow_add]
        ring
  -- the reference point for k and L
  have hk0 := le_nat_pow k (4 * p * κ) (by positivity)
  have hL0 := le_nat_pow L (4 * p * (1 - κ)) (by
    have : 0 < 1 - κ := by linarith
    positivity)
  have hkL' : (4 * p * κ) ^ k * (4 * p * (1 - κ)) ^ L ≤ (k : ℝ) ^ k * (L : ℝ) ^ L := by
    have e : exp ((k : ℝ) - 4 * p * κ) * exp ((L : ℝ) - 4 * p * (1 - κ)) = 1 := by
      rw [← Real.exp_add]
      have : ((k : ℝ) + L) = 4 * p := by exact_mod_cast hkL
      rw [show (k : ℝ) - 4 * p * κ + (L - 4 * p * (1 - κ)) = 0 by linarith]
      simp
    calc (4 * p * κ) ^ k * (4 * p * (1 - κ)) ^ L
        = (exp ((k : ℝ) - 4 * p * κ) * (4 * p * κ) ^ k) *
          (exp ((L : ℝ) - 4 * p * (1 - κ)) * (4 * p * (1 - κ)) ^ L) := by
          have := e
          calc _ = (exp ((k : ℝ) - 4 * p * κ) * exp ((L : ℝ) - 4 * p * (1 - κ))) *
              ((4 * p * κ) ^ k * (4 * p * (1 - κ)) ^ L) := by rw [e]; ring
            _ = _ := by ring
      _ ≤ (k : ℝ) ^ k * (L : ℝ) ^ L :=
          mul_le_mul hk0 hL0 (by positivity) (by positivity)
  have h4p : ((4 * p : ℕ) : ℝ) ^ (4 * p) * (κ ^ k * (1 - κ) ^ L) =
      (4 * p * κ) ^ k * (4 * p * (1 - κ)) ^ L := by
    have : ((4 * p : ℕ) : ℝ) ^ (4 * p) = ((4 * p : ℕ) : ℝ) ^ k * ((4 * p : ℕ) : ℝ) ^ L := by
      rw [← pow_add, hkL]
    rw [this]; push_cast; simp only [mul_pow]; ring
  have hid := abc_id a b c α β γ κ hκ0 hκ1
  rw [← hk, ← hL] at hid
  set E := exp (a * (a / (p * α) - 1) + b * (b / (p * β) - 1) + c * (c / (p * γ) - 1)) with hE
  have hEpos : 0 < E := exp_pos _
  have h4 : (0 : ℝ) ≤ (4 : ℝ) ^ L * ((4 * p : ℕ) : ℝ) ^ (4 * p) := by positivity
  have hABC : 0 ≤ cA α κ ^ a * cB β κ ^ b * cC γ κ ^ c := by
    have : 0 < 1 - κ := by linarith
    unfold cA cB cC; positivity
  calc (4 : ℝ) ^ L * ((4 * p : ℕ) : ℝ) ^ (4 * p) * ((a : ℝ) ^ a * (b : ℝ) ^ b * (c : ℝ) ^ c)
      ≤ (4 : ℝ) ^ L * ((4 * p : ℕ) : ℝ) ^ (4 * p) *
        (((p : ℝ) ^ p * (α ^ a * β ^ b * γ ^ c)) * E) := mul_le_mul_of_nonneg_left habc h4
    _ = E * ((4 : ℝ) ^ L * (α ^ a * β ^ b * γ ^ c)) * (((4 * p : ℕ) : ℝ) ^ (4 * p) * (p : ℝ) ^ p) := by
        ring
    _ = E * (cA α κ ^ a * cB β κ ^ b * cC γ κ ^ c *
          (κ ^ k * (1 - κ) ^ L * 4 ^ b * 6 ^ c)) * (((4 * p : ℕ) : ℝ) ^ (4 * p) * (p : ℝ) ^ p) := by
        rw [hid]
    _ = E * (cA α κ ^ a * cB β κ ^ b * cC γ κ ^ c) *
          ((((4 * p : ℕ) : ℝ) ^ (4 * p) * (κ ^ k * (1 - κ) ^ L)) * (p : ℝ) ^ p * 4 ^ b * 6 ^ c) := by
        ring
    _ = E * (cA α κ ^ a * cB β κ ^ b * cC γ κ ^ c) *
          (((4 * p * κ) ^ k * (4 * p * (1 - κ)) ^ L) * (p : ℝ) ^ p * 4 ^ b * 6 ^ c) := by
        rw [h4p]
    _ ≤ E * (cA α κ ^ a * cB β κ ^ b * cC γ κ ^ c) *
          (((k : ℝ) ^ k * (L : ℝ) ^ L) * (p : ℝ) ^ p * 4 ^ b * 6 ^ c) := by
        apply mul_le_mul_of_nonneg_left _ (mul_nonneg hEpos.le hABC)
        have : (0 : ℝ) ≤ (p : ℝ) ^ p * 4 ^ b * 6 ^ c := by positivity
        calc _ = ((4 * p * κ) ^ k * (4 * p * (1 - κ)) ^ L) * ((p : ℝ) ^ p * 4 ^ b * 6 ^ c) := by ring
          _ ≤ ((k : ℝ) ^ k * (L : ℝ) ^ L) * ((p : ℝ) ^ p * 4 ^ b * 6 ^ c) :=
            mul_le_mul_of_nonneg_right hkL' this
          _ = _ := by ring
    _ = _ := by ring

/-- Lower comparison. -/
theorem lower_core (a b c p k L : ℕ) (hp : p = a + b + c) (hk : k = b + 2 * c)
    (hL : L = 4 * a + 3 * b + 2 * c) (hp0 : 0 < p) (α β γ κ : ℝ) (hα : 0 < α) (hβ : 0 < β)
    (hγ : 0 < γ) (hκ0 : 0 < κ) (hκ1 : κ < 1) (hs : α + β + γ = 1) :
    (cA α κ ^ a * cB β κ ^ b * cC γ κ ^ c) *
        ((k : ℝ) ^ k * (L : ℝ) ^ L * (p : ℝ) ^ p * 4 ^ b * 6 ^ c)
      ≤ exp (k * (k / (4 * p * κ) - 1) + L * (L / (4 * p * (1 - κ)) - 1)) *
        ((4 : ℝ) ^ L * ((4 * p : ℕ) : ℝ) ^ (4 * p) * ((a : ℝ) ^ a * (b : ℝ) ^ b * (c : ℝ) ^ c)) := by
  have hP : (0 : ℝ) < p := by exact_mod_cast hp0
  have hPe : (p : ℝ) = a + b + c := by rw [hp]; push_cast; ring
  have hkL : k + L = 4 * p := by omega
  have h1κ : 0 < 1 - κ := by linarith
  have ha := le_nat_pow a (p * α) (by positivity)
  have hb := le_nat_pow b (p * β) (by positivity)
  have hc := le_nat_pow c (p * γ) (by positivity)
  have habc : ((p : ℝ) ^ p * (α ^ a * β ^ b * γ ^ c)) ≤
      (a : ℝ) ^ a * (b : ℝ) ^ b * (c : ℝ) ^ c := by
    have := mul_le_mul (mul_le_mul ha hb (by positivity) (by positivity)) hc (by positivity)
      (by positivity)
    have e : exp ((a : ℝ) - p * α) * exp ((b : ℝ) - p * β) * exp ((c : ℝ) - p * γ) = 1 := by
      rw [← Real.exp_add, ← Real.exp_add]
      rw [show (a : ℝ) - p * α + (b - p * β) + (c - p * γ) = 0 by
        have : (a : ℝ) + b + c = p := hPe.symm
        nlinarith]
      simp
    calc ((p : ℝ) ^ p * (α ^ a * β ^ b * γ ^ c))
        = (exp ((a : ℝ) - p * α) * exp ((b : ℝ) - p * β) * exp ((c : ℝ) - p * γ)) *
          ((p : ℝ) ^ p * (α ^ a * β ^ b * γ ^ c)) := by rw [e]; ring
      _ = exp ((a : ℝ) - p * α) * (p * α) ^ a * (exp ((b : ℝ) - p * β) * (p * β) ^ b) *
          (exp ((c : ℝ) - p * γ) * (p * γ) ^ c) := by
        rw [hp, mul_pow, mul_pow, mul_pow]
        push_cast
        rw [pow_add, pow_add]
        ring
      _ ≤ _ := this
  have hk0 := nat_pow_le k (4 * p * κ) (by positivity)
  have hL0 := nat_pow_le L (4 * p * (1 - κ)) (by positivity)
  have hkL' : (k : ℝ) ^ k * (L : ℝ) ^ L ≤ ((4 * p * κ) ^ k * (4 * p * (1 - κ)) ^ L) *
      exp (k * (k / (4 * p * κ) - 1) + L * (L / (4 * p * (1 - κ)) - 1)) := by
    rw [Real.exp_add]
    calc (k : ℝ) ^ k * (L : ℝ) ^ L ≤ ((4 * p * κ) ^ k * exp (k * (k / (4 * p * κ) - 1))) *
          ((4 * p * (1 - κ)) ^ L * exp (L * (L / (4 * p * (1 - κ)) - 1))) :=
          mul_le_mul hk0 hL0 (by positivity) (by positivity)
      _ = _ := by ring
  have h4p : ((4 * p : ℕ) : ℝ) ^ (4 * p) * (κ ^ k * (1 - κ) ^ L) =
      (4 * p * κ) ^ k * (4 * p * (1 - κ)) ^ L := by
    have : ((4 * p : ℕ) : ℝ) ^ (4 * p) = ((4 * p : ℕ) : ℝ) ^ k * ((4 * p : ℕ) : ℝ) ^ L := by
      rw [← pow_add, hkL]
    rw [this]; push_cast; simp only [mul_pow]; ring
  have hid := abc_id a b c α β γ κ hκ0 hκ1
  rw [← hk, ← hL] at hid
  set E := exp (k * (k / (4 * p * κ) - 1) + L * (L / (4 * p * (1 - κ)) - 1)) with hE
  have hEpos : 0 < E := exp_pos _
  have hABC : 0 ≤ cA α κ ^ a * cB β κ ^ b * cC γ κ ^ c := by
    unfold cA cB cC; positivity
  have h4 : (0 : ℝ) ≤ (4 : ℝ) ^ L * ((4 * p : ℕ) : ℝ) ^ (4 * p) := by positivity
  calc (cA α κ ^ a * cB β κ ^ b * cC γ κ ^ c) *
        ((k : ℝ) ^ k * (L : ℝ) ^ L * (p : ℝ) ^ p * 4 ^ b * 6 ^ c)
      = (cA α κ ^ a * cB β κ ^ b * cC γ κ ^ c) *
        (((k : ℝ) ^ k * (L : ℝ) ^ L) * ((p : ℝ) ^ p * 4 ^ b * 6 ^ c)) := by ring
    _ ≤ (cA α κ ^ a * cB β κ ^ b * cC γ κ ^ c) *
        ((((4 * p * κ) ^ k * (4 * p * (1 - κ)) ^ L) * E) * ((p : ℝ) ^ p * 4 ^ b * 6 ^ c)) := by
        apply mul_le_mul_of_nonneg_left _ hABC
        exact mul_le_mul_of_nonneg_right hkL' (by positivity)
    _ = E * (((4 : ℝ) ^ L * (α ^ a * β ^ b * γ ^ c)) *
          (((4 * p : ℕ) : ℝ) ^ (4 * p) * (p : ℝ) ^ p)) := by
        rw [← h4p, ← hid]; ring
    _ = E * ((4 : ℝ) ^ L * ((4 * p : ℕ) : ℝ) ^ (4 * p) * ((p : ℝ) ^ p * (α ^ a * β ^ b * γ ^ c))) := by
        ring
    _ ≤ E * ((4 : ℝ) ^ L * ((4 * p : ℕ) : ℝ) ^ (4 * p) *
          ((a : ℝ) ^ a * (b : ℝ) ^ b * (c : ℝ) ^ c)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left habc h4) hEpos.le

end T18
