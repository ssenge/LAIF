import Mathlib

/-!
# Kernels of power maps in finite abelian groups

For a commutative group `G`, `Kg G m` is the number of `g ∈ G` with `g ^ m = 1`. It is multiplicative
on coprime exponents, `Kg G 1 = 1`, bounded by the order of `G`, and equal to `1` on prime powers
`p ^ j` with `p` larger than the order of `G`.
-/

namespace U04M2

variable {G : Type*} [CommGroup G]

/-- `Kg G m = |{g ∈ G : g ^ m = 1}|`. -/
noncomputable def Kg (G : Type*) [CommGroup G] (m : ℕ) : ℕ := Nat.card {g : G // g ^ m = 1}

theorem Kg_one : Kg G 1 = 1 := by
  unfold Kg
  rw [Nat.card_eq_one_iff_unique]
  refine ⟨⟨fun a b => Subtype.ext ?_⟩, ⟨⟨1, by simp⟩⟩⟩
  have ha := a.2
  have hb := b.2
  rw [pow_one] at ha hb
  rw [ha, hb]

/-- The product map `ker (· ^ a) × ker (· ^ b) → ker (· ^ (a b))`. -/
def mulMap (a b : ℕ) :
    {g : G // g ^ a = 1} × {g : G // g ^ b = 1} → {g : G // g ^ (a * b) = 1} :=
  fun p => ⟨p.1.1 * p.2.1, by
    have h1 : p.1.1 ^ (a * b) = 1 := by rw [pow_mul, p.1.2, one_pow]
    have h2 : p.2.1 ^ (a * b) = 1 := by rw [pow_mul', p.2.2, one_pow]
    rw [mul_pow, h1, h2, one_mul]⟩

theorem mulMap_injective {a b : ℕ} (h : Nat.Coprime a b) :
    Function.Injective (mulMap (G := G) a b) := by
  rintro ⟨⟨x, hx⟩, ⟨y, hy⟩⟩ ⟨⟨x', hx'⟩, ⟨y', hy'⟩⟩ hxy
  have hxy' : x * y = x' * y' := congrArg Subtype.val hxy
  have hy'eq : y' = x'⁻¹ * (x * y) := by rw [hxy', inv_mul_cancel_left]
  have hz1 : (x'⁻¹ * x) ^ a = 1 := by
    rw [mul_pow, inv_pow, hx', hx, inv_one, one_mul]
  have hzeq : x'⁻¹ * x = y' * y⁻¹ := by
    rw [hy'eq]
    group
  have hz2 : (x'⁻¹ * x) ^ b = 1 := by
    rw [hzeq, mul_pow, inv_pow, hy', hy, inv_one, mul_one]
  have hz : x'⁻¹ * x = 1 := by
    have h3 : (x'⁻¹ * x) ^ (Nat.gcd a b) = 1 := pow_gcd_eq_one.mpr ⟨hz1, hz2⟩
    rwa [Nat.Coprime.gcd_eq_one h, pow_one] at h3
  have hxx : x' = x := inv_mul_eq_one.mp hz
  have hyy : y' = y := by rw [hy'eq, ← mul_assoc, hz, one_mul]
  subst hxx
  subst hyy
  rfl

theorem mulMap_surjective {a b : ℕ} (h : Nat.Coprime a b) :
    Function.Surjective (mulMap (G := G) a b) := by
  rintro ⟨g, hg⟩
  obtain ⟨u, v, huv⟩ : ∃ u v : ℤ, (a : ℤ) * u + (b : ℤ) * v = 1 := by
    refine ⟨Nat.gcdA a b, Nat.gcdB a b, ?_⟩
    have h1 := Nat.gcd_eq_gcd_ab a b
    rw [Nat.Coprime.gcd_eq_one h, Nat.cast_one] at h1
    exact h1.symm
  have hx : (g ^ ((b : ℤ) * v)) ^ a = 1 := by
    rw [← zpow_natCast, ← zpow_mul]
    have e : ((b : ℤ) * v) * (a : ℤ) = ((a * b : ℕ) : ℤ) * v := by push_cast; ring
    rw [e, zpow_mul, zpow_natCast, hg, one_zpow]
  have hy : (g ^ ((a : ℤ) * u)) ^ b = 1 := by
    rw [← zpow_natCast, ← zpow_mul]
    have e : ((a : ℤ) * u) * (b : ℤ) = ((a * b : ℕ) : ℤ) * u := by push_cast; ring
    rw [e, zpow_mul, zpow_natCast, hg, one_zpow]
  refine ⟨(⟨g ^ ((b : ℤ) * v), hx⟩, ⟨g ^ ((a : ℤ) * u), hy⟩), Subtype.ext ?_⟩
  show g ^ ((b : ℤ) * v) * g ^ ((a : ℤ) * u) = g
  rw [← zpow_add, add_comm, huv, zpow_one]

/-- `Kg` is multiplicative on coprime exponents. -/
theorem Kg_mul {a b : ℕ} (h : Nat.Coprime a b) : Kg G (a * b) = Kg G a * Kg G b := by
  unfold Kg
  rw [← Nat.card_prod]
  exact (Nat.card_congr
    (Equiv.ofBijective (mulMap (G := G) a b) ⟨mulMap_injective h, mulMap_surjective h⟩)).symm

/-- `Kg G m` is at most the order of `G`. -/
theorem Kg_le [Finite G] (m : ℕ) : Kg G m ≤ Nat.card G := by
  unfold Kg
  exact Nat.card_le_card_of_injective Subtype.val Subtype.val_injective

/-- If `p` is a prime larger than `|G|`, the only element with `g ^ (p ^ j) = 1` is `1`. -/
theorem Kg_prime_pow_eq_one [Finite G] {p : ℕ} (hp : p.Prime) (hpG : Nat.card G < p) (j : ℕ) :
    Kg G (p ^ j) = 1 := by
  unfold Kg
  rw [Nat.card_eq_one_iff_unique]
  have key : ∀ g : {g : G // g ^ (p ^ j) = 1}, g.1 = 1 := by
    intro g
    have h1 : orderOf g.1 ∣ p ^ j := orderOf_dvd_of_pow_eq_one g.2
    obtain ⟨k, _, hk'⟩ := (Nat.dvd_prime_pow hp).1 h1
    have h2 : orderOf g.1 ∣ Nat.card G := orderOf_dvd_natCard g.1
    rcases Nat.eq_zero_or_pos k with rfl | hkpos
    · rw [pow_zero] at hk'
      exact orderOf_eq_one_iff.1 hk'
    · exfalso
      have h3 : p ^ k ∣ Nat.card G := by rw [← hk']; exact h2
      have h4 : p ∣ Nat.card G := (dvd_pow_self p hkpos.ne').trans h3
      exact absurd (Nat.le_of_dvd Nat.card_pos h4) (not_le.2 hpG)
  exact ⟨⟨fun a b => Subtype.ext ((key a).trans (key b).symm)⟩, ⟨⟨1, by simp⟩⟩⟩

end U04M2
