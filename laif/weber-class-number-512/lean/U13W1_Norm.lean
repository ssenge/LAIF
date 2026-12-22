import U13M1_Pow2
import U13W1_Core
import U13W1_Gal

open Polynomial

namespace U13W1

open Weber512.Pow2

variable {j : ℕ} {L : Type*} [Field L] [NumberField L]
  [IsCyclotomicExtension {2 ^ (j + 2 + 1)} ℚ L] {ζ : L}

lemma zeta_pow_half (hζ : IsPrimitiveRoot ζ (2 ^ (j + 2 + 1))) : ζ ^ (2 ^ (j + 2)) = -1 := by
  have h := hζ.pow_of_dvd (p := 2 ^ (j + 2)) (pow_ne_zero _ two_ne_zero)
    (pow_dvd_pow 2 (by omega))
  have e : 2 ^ (j + 2 + 1) / 2 ^ (j + 2) = 2 := by
    rw [pow_succ]; exact Nat.mul_div_cancel_left 2 (by positivity)
  rw [e] at h
  exact h.eq_neg_one_of_two_right

lemma isGalois_realSub (hζ : IsPrimitiveRoot ζ (2 ^ (j + 2 + 1))) : IsGalois ℚ (realSub ζ) := by
  haveI : IsAbelianGalois ℚ L := IsCyclotomicExtension.isAbelianGalois {2 ^ (j + 2 + 1)} ℚ L
  haveI : IsGalois ℚ (realSub ζ) := (inferInstance : IsAbelianGalois ℚ (realSub ζ)).toIsGalois
  exact this


lemma zeta_pow_full (hζ : IsPrimitiveRoot ζ (2 ^ (j + 2 + 1))) : ζ ^ (2 ^ (j + 2 + 1)) = 1 :=
  hζ.pow_eq_one

lemma exists_tau (hζ : IsPrimitiveRoot ζ (2 ^ (j + 2 + 1))) :
    ∃ τ : L ≃ₐ[ℚ] L, τ ζ = ζ ^ 3 := by
  have hirr : Irreducible (cyclotomic (2 ^ (j + 2 + 1)) ℚ) :=
    cyclotomic.irreducible_rat (by positivity)
  have hcop : Nat.Coprime 3 (2 ^ (j + 2 + 1)) := Nat.Coprime.pow_right _ (by norm_num)
  let u : (ZMod (2 ^ (j + 2 + 1)))ˣ := ZMod.unitOfCoprime 3 hcop
  refine ⟨(IsCyclotomicExtension.autEquivPow L hirr).symm u, ?_⟩
  rw [IsCyclotomicExtension.autEquivPow_apply_of_pow_eq_one L hirr _ hζ.pow_eq_one]
  simp only [MulEquiv.apply_symm_apply]
  have h3 : ((u : ZMod (2 ^ (j + 2 + 1))) ).val = 3 := by
    show ((3 : ℕ) : ZMod (2 ^ (j + 2 + 1))).val = 3
    rw [ZMod.val_natCast_of_lt]
    calc 3 < 2 ^ 3 := by norm_num
      _ ≤ 2 ^ (j + 2 + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
  rw [h3]

lemma tau_pow_raw (τ : L ≃ₐ[ℚ] L) (hτ : τ ζ = ζ ^ 3) (k : ℕ) : (τ ^ k) ζ = ζ ^ (3 ^ k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, AlgEquiv.mul_apply, hτ, map_pow, ih, ← pow_mul, pow_succ]

lemma tau_pow (hζ : IsPrimitiveRoot ζ (2 ^ (j + 2 + 1))) (τ : L ≃ₐ[ℚ] L) (hτ : τ ζ = ζ ^ 3)
    (k : ℕ) : (τ ^ k) ζ = ζ ^ (3 ^ k % 2 ^ (j + 2 + 1)) := by
  rw [tau_pow_raw τ hτ k]
  conv_lhs => rw [← Nat.mod_add_div (3 ^ k) (2 ^ (j + 2 + 1)), pow_add, pow_mul,
      zeta_pow_full hζ, one_pow, mul_one]


lemma theta_ne_zero (hζ : IsPrimitiveRoot ζ (2 ^ (j + 2 + 1))) : ζ + ζ⁻¹ ≠ 0 := by
  intro h
  have h0 : ζ ≠ 0 := hζ.ne_zero (by positivity)
  have h2 : ζ ^ 2 = -1 := by
    field_simp at h
    linear_combination h
  have h4 : ζ ^ 4 = 1 := by
    have : ζ ^ 4 = (ζ ^ 2) ^ 2 := by ring
    rw [this, h2]; norm_num
  have := (hζ.pow_eq_one_iff_dvd 4).mp h4
  have h5 : 2 ^ (j + 2 + 1) ≤ 4 := Nat.le_of_dvd (by norm_num) this
  have : 2 ^ 3 ≤ 2 ^ (j + 2 + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
  omega

lemma chain_eval (hζ : IsPrimitiveRoot ζ (2 ^ (j + 2 + 1))) (τ : L ≃ₐ[ℚ] L) (hτ : τ ζ = ζ ^ 3)
    [Normal ℚ (realSub ζ)] :
    ∀ (s : ℕ) (y : realSub ζ) (q : List ℤ), ev ζ q = (y : L) →
      ((chain (AlgEquiv.restrictNormalHom (realSub ζ) τ) s y : realSub ζ) : L) =
        ev ζ (liter (2 ^ (j + 2)) 3 s q) := by
  intro s
  induction s with
  | zero => intro y q h; simpa [chain, liter] using h.symm
  | succ s ih =>
    intro y q h
    have hz := zeta_pow_half hζ
    rw [chain, liter]
    apply ih
    set g := AlgEquiv.restrictNormalHom (realSub ζ) τ with hg
    have hgk : (((g ^ (2 ^ s)) y : realSub ζ) : L) = (τ ^ (2 ^ s)) (y : L) := by
      rw [hg, ← map_pow]; exact AlgEquiv.restrictNormalHom_apply _ _ _
    have hσ : ((τ ^ (2 ^ s) : L ≃ₐ[ℚ] L) : L →+* L) ζ =
        ζ ^ (3 ^ (2 ^ s) % (2 * 2 ^ (j + 2))) := by
      have e : 2 * 2 ^ (j + 2) = 2 ^ (j + 2 + 1) := by ring
      rw [e]; exact tau_pow hζ τ hτ _
    have := ev_step hz (3 ^ (2 ^ s) % (2 * 2 ^ (j + 2))) ((τ ^ (2 ^ s) : L ≃ₐ[ℚ] L) : L →+* L) hσ q
    rw [this, h]
    push_cast
    rw [hgk]
    rfl


/-- The norm of an element of the real subfield as a product of its doubling chain. -/
theorem norm_eq_liter (hζ : IsPrimitiveRoot ζ (2 ^ (j + 2 + 1)))
    (hexp : 3 ^ (2 ^ j) % 2 ^ (j + 2 + 1) = 2 ^ (j + 2) + 1)
    (x : realSub ζ) (p : List ℤ) (hp : ev ζ p = (x : L)) :
    (algebraMap ℚ L (Algebra.norm ℚ x)) = ev ζ (liter (2 ^ (j + 2)) 3 (j + 1) p) := by
  haveI := isGalois_realSub hζ
  obtain ⟨τ, hτ⟩ := exists_tau hζ
  have hz := zeta_pow_half hζ
  set g : realSub ζ ≃ₐ[ℚ] realSub ζ := AlgEquiv.restrictNormalHom (realSub ζ) τ with hg
  have hcard : Fintype.card (realSub ζ ≃ₐ[ℚ] realSub ζ) = 2 ^ (j + 1) := by
    rw [← Nat.card_eq_fintype_card, IsGalois.card_aut_eq_finrank]; exact finrank_real hζ
  have hne : g ^ (2 ^ j) ≠ 1 := by
    intro h1
    have hy := congrArg (fun f : realSub ζ ≃ₐ[ℚ] realSub ζ => ((f (theta ζ) : realSub ζ) : L)) h1
    simp only [AlgEquiv.one_apply] at hy
    have hgk : (((g ^ (2 ^ j)) (theta ζ) : realSub ζ) : L) = (τ ^ (2 ^ j)) (ζ + ζ⁻¹) := by
      rw [hg, ← map_pow]; exact AlgEquiv.restrictNormalHom_apply _ _ (theta ζ)
    rw [hgk] at hy
    have h3 : (τ ^ (2 ^ j)) ζ = -ζ := by
      rw [tau_pow hζ τ hτ, hexp, pow_succ, hz]; ring
    have h4 : (τ ^ (2 ^ j)) (ζ + ζ⁻¹) = -(ζ + ζ⁻¹) := by
      rw [map_add, map_inv₀, h3]; ring
    rw [h4] at hy
    have hy' : ((theta ζ : realSub ζ) : L) = ζ + ζ⁻¹ := rfl
    rw [hy'] at hy
    exact theta_ne_zero hζ (by linear_combination (-1/2 : L) * hy)
  have hord : orderOf g = Fintype.card (realSub ζ ≃ₐ[ℚ] realSub ζ) := by
    have hd : orderOf g ∣ 2 ^ (j + 1) := by
      rw [← hcard, ← Nat.card_eq_fintype_card]; exact orderOf_dvd_natCard g
    obtain ⟨k, hk, hk2⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hd
    rw [hcard, hk2]
    by_contra hcon
    have hk' : k ≤ j := by
      by_contra h; exact hcon (by rw [show k = j + 1 by omega])
    apply hne
    rw [← orderOf_dvd_iff_pow_eq_one, hk2]
    exact pow_dvd_pow 2 hk'
  have hnorm := Algebra.norm_eq_prod_automorphisms ℚ x
  have hprod := prod_aut_eq_of_orderOf g hord x
  rw [hcard] at hprod
  have hchain := prod_pow_two g (j + 1) x
  have key := chain_eval hζ τ hτ (j + 1) x p hp
  have e1 : algebraMap ℚ (realSub ζ) (Algebra.norm ℚ x) = chain g (j + 1) x := by
    rw [hnorm, hprod, hchain]
  have e2 := congrArg (fun y : realSub ζ => (y : L)) e1
  rw [← key, ← e2]
  rfl

end U13W1
