import Mathlib
import PolyFactorMain

/-!
# Algebraic lemmas for polynomial factoring over finite fields

* `frob_diff_dvd_iff`, `irred_dvd_gcd_frob_diff`: an irreducible polynomial divides
  `X ^ (q ^ s) - X ^ (q ^ s')` exactly when its degree divides `s - s'`; hence the gcd of a squarefree
  polynomial with this difference collects the irreducible factors whose degree divides `s - s'`.
* `eval_derivative_prod_X_sub_C`: derivative of a product of linear factors at one of its roots.
* `ddf_check_sound`, `ddf_check_complete`: a list of pairs `(w_j, e_j)` passes the three tests exactly when every
  irreducible factor of `w_j` has degree `e_j`.
* `split_gcd_coprime`, `split_invariant_upper`: invariants of the gcd splitting step.
-/

namespace U05C2
open Polynomial

variable {K : Type*} [Field K] [Fintype K] [DecidableEq K]

/-! ## Frobenius differences -/

/-- `X ^ (q ^ (s' + e)) - X ^ (q ^ s') = (X ^ (q ^ e) - X) ^ (q ^ s')`. -/
theorem frob_diff_eq_pow (s' e : ℕ) :
    (X ^ (Fintype.card K ^ (s' + e)) - X ^ (Fintype.card K ^ s') : K[X]) =
      (X ^ (Fintype.card K ^ e) - X) ^ (Fintype.card K ^ s') := by
  obtain ⟨p, hp⟩ := CharP.exists K
  have : Fact p.Prime := ⟨CharP.char_is_prime K p⟩
  obtain ⟨n, hn, hq⟩ := FiniteField.card K p
  have hpow : ∀ m : ℕ, (Fintype.card K ^ m) = p ^ (n * m) := by
    intro m; rw [hq, ← pow_mul]
  have h1 : (X ^ (Fintype.card K ^ e) - X : K[X]) ^ (p ^ (n * s')) =
      (X ^ (Fintype.card K ^ e)) ^ (p ^ (n * s')) - X ^ (p ^ (n * s')) :=
    sub_pow_char_pow (R := K[X]) (p := p) _ _ _
  rw [← hpow s'] at h1
  rw [h1, ← pow_mul, ← pow_add, add_comm]

/-- An irreducible polynomial divides `X ^ (q ^ s) - X ^ (q ^ s')` exactly when its degree divides `s - s'`. -/
theorem frob_diff_dvd_iff {π : K[X]} (hπ : Irreducible π) (s s' : ℕ) :
    π ∣ (X ^ (Fintype.card K ^ s) - X ^ (Fintype.card K ^ s') : K[X]) ↔
      (π.natDegree : ℤ) ∣ (s : ℤ) - (s' : ℤ) := by
  have key : ∀ u v : ℕ, u ≤ v →
      (π ∣ (X ^ (Fintype.card K ^ v) - X ^ (Fintype.card K ^ u) : K[X]) ↔
        (π.natDegree : ℤ) ∣ (v : ℤ) - (u : ℤ)) := by
    intro u v huv
    obtain ⟨e, rfl⟩ := Nat.exists_eq_add_of_le huv
    rw [frob_diff_eq_pow, Nat.cast_add, add_sub_cancel_left]
    have hprime : Prime π := hπ.prime
    rw [show (π.natDegree : ℤ) ∣ (e : ℤ) ↔ π.natDegree ∣ e from Int.natCast_dvd_natCast,
      hπ.natDegree_dvd_iff_dvd_X_pow_card_pow_sub_X, Nat.card_eq_fintype_card]
    constructor
    · intro h; exact hprime.dvd_of_dvd_pow h
    · intro h; exact h.trans (dvd_pow_self _ (pow_ne_zero _ (by
        have := Fintype.one_lt_card (α := K); omega)))
  rcases le_total s' s with h | h
  · exact key s' s h
  · rw [dvd_sub_comm, dvd_sub_comm (a := (π.natDegree : ℤ))]
    exact key s s' h

/-- For a polynomial `h`, an irreducible `π` divides `gcd h (X ^ (q ^ s) - X ^ (q ^ s'))` exactly when it
divides `h` and its degree divides `s - s'`. -/
theorem irred_dvd_gcd_frob_diff {π : K[X]} (hπ : Irreducible π) (h : K[X]) (s s' : ℕ) :
    π ∣ gcd h (X ^ (Fintype.card K ^ s) - X ^ (Fintype.card K ^ s') : K[X]) ↔
      π ∣ h ∧ (π.natDegree : ℤ) ∣ (s : ℤ) - (s' : ℤ) := by
  rw [dvd_gcd_iff, frob_diff_dvd_iff hπ]

/-! ## Derivative of a product of linear factors -/

/-- Over a commutative ring, the derivative of `∏_{i ∈ s} (X - C (r i))` at `r j` is the product over the other
indices of `r j - r i`. No distinctness of the `r i` is needed. -/
theorem eval_derivative_prod_X_sub_C {R ι : Type*} [CommRing R] [DecidableEq ι] (s : Finset ι) (r : ι → R)
    {j : ι} (hj : j ∈ s) :
    ((derivative (∏ i ∈ s, (X - C (r i)))).eval (r j)) = ∏ i ∈ s.erase j, (r j - r i) := by
  rw [← Finset.mul_prod_erase s _ hj, derivative_mul, derivative_X_sub_C, one_mul, eval_add,
    eval_mul, eval_sub, eval_X, eval_C, sub_self, zero_mul, add_zero, eval_prod]
  simp

/-- The value of the product at a point is the product of the values. -/
theorem eval_prod_X_sub_C {R ι : Type*} [CommRing R] (s : Finset ι) (r : ι → R) (z : R) :
    (∏ i ∈ s, (X - C (r i))).eval z = ∏ i ∈ s, (z - r i) := by
  simp [eval_prod]

/-! ## Splitting by a gcd -/

/-- If `h = a * b` is squarefree then `a` and `b` are coprime. -/
theorem coprime_of_squarefree_mul {a b : K[X]} (h : Squarefree (a * b)) : IsCoprime a b :=
  ((squarefree_mul_iff.1 h).1).isCoprime

/-- Splitting a squarefree `h` as `h = hL * hU` with `hL = gcd h P`: the two parts are coprime, and
`hU` is coprime to `P`. -/
theorem split_gcd_coprime_right {h P hU : K[X]} (hsq : Squarefree h) (hh : h = gcd h P * hU) :
    IsCoprime (gcd h P) hU ∧ IsCoprime hU P := by
  have hcop : IsCoprime (gcd h P) hU := coprime_of_squarefree_mul (hh ▸ hsq)
  refine ⟨hcop, ?_⟩
  have hrel : IsRelPrime hU P := by
    intro d hd1 hd2
    have h1 : d ∣ h := hd1.trans (Dvd.intro_left (gcd h P) hh.symm)
    have h2 : d ∣ gcd h P := dvd_gcd h1 hd2
    exact hcop.isRelPrime h2 hd1
  exact hrel.isCoprime

/-- Invariant of the splitting step: if `h` is squarefree, `h ∣ P₁ * P₂` and `hL = gcd h P₁`, then
the cofactor `hU` divides `P₂`. -/
theorem split_invariant_upper {h P₁ P₂ hU : K[X]} (hsq : Squarefree h) (hh : h = gcd h P₁ * hU)
    (hdiv : h ∣ P₁ * P₂) : hU ∣ P₂ := by
  obtain ⟨-, hc⟩ := split_gcd_coprime_right hsq hh
  have : hU ∣ P₁ * P₂ := (Dvd.intro_left (gcd h P₁) hh.symm).trans hdiv
  exact hc.dvd_of_dvd_mul_left this

/-- Invariant of the splitting step, lower part: `gcd h P₁` divides `P₁`. -/
theorem split_invariant_lower (h P₁ : K[X]) : gcd h P₁ ∣ P₁ := gcd_dvd_right _ _

/-! ## Squarefree divisibility and distinct-degree checks -/

/-- A squarefree monic `w` divides `G` as soon as every irreducible factor of `w` does. -/
theorem sqfree_dvd_of_irred_dvd {w G : K[X]} (hw : w.Monic) (hsq : Squarefree w)
    (h : ∀ π : K[X], Irreducible π → π ∣ w → π ∣ G) : w ∣ G := by
  have hw0 : w ≠ 0 := hw.ne_zero
  have hnd := (UniqueFactorizationMonoid.squarefree_iff_nodup_normalizedFactors hw0).1 hsq
  have hprod : (UniqueFactorizationMonoid.normalizedFactors w).prod = w := by
    rw [UniqueFactorizationMonoid.prod_normalizedFactors_eq hw0, normalize_eq_self_iff_monic hw0 |>.mpr hw]
  have hfin : (UniqueFactorizationMonoid.normalizedFactors w).toFinset.prod id = w := by
    conv_rhs => rw [← hprod]
    simp only [Finset.prod, Multiset.toFinset_val, Multiset.dedup_eq_self.2 hnd]
    simp
  rw [← hfin]
  refine Finset.prod_dvd_of_coprime ?_ ?_
  · intro g1 h1 g2 h2 hne
    simp only [Finset.mem_coe, Multiset.mem_toFinset] at h1 h2
    have i1 := UniqueFactorizationMonoid.irreducible_of_normalized_factor g1 h1
    have i2 := UniqueFactorizationMonoid.irreducible_of_normalized_factor g2 h2
    show IsCoprime (id g1) (id g2)
    refine (Irreducible.coprime_iff_not_dvd i1).2 fun hd => hne ?_
    have := i1.associated_of_dvd i2 hd
    have e := normalize_eq_normalize_iff.2 ⟨this.dvd, this.symm.dvd⟩
    rwa [UniqueFactorizationMonoid.normalize_normalized_factor g1 h1,
      UniqueFactorizationMonoid.normalize_normalized_factor g2 h2] at e
  · intro g hg
    simp only [Multiset.mem_toFinset] at hg
    exact h g (UniqueFactorizationMonoid.irreducible_of_normalized_factor g hg)
      (UniqueFactorizationMonoid.dvd_of_mem_normalizedFactors hg)

/-- The two tests of a pair `(w, e)`: `w ∣ X ^ (q ^ e) - X`, and `w` is coprime to `X ^ (q ^ (e / p)) - X`
for every prime `p` dividing `e`. -/
def DdfPairTests (w : K[X]) (e : ℕ) : Prop :=
  w ∣ (X ^ (Fintype.card K ^ e) - X : K[X]) ∧
    ∀ p : ℕ, p.Prime → p ∣ e → IsCoprime w (X ^ (Fintype.card K ^ (e / p)) - X : K[X])

/-- Soundness of the tests: if a pair passes then every irreducible factor of `w` has degree exactly `e`. -/
theorem ddf_check_sound {w : K[X]} {e : ℕ} (he : 1 ≤ e) (ht : DdfPairTests w e)
    {π : K[X]} (hπ : Irreducible π) (hπw : π ∣ w) : π.natDegree = e := by
  have h1 : π.natDegree ∣ e := by
    have := hπ.natDegree_dvd_iff_dvd_X_pow_card_pow_sub_X.2
      (by rw [Nat.card_eq_fintype_card]; exact hπw.trans ht.1)
    exact this
  by_contra hne
  obtain ⟨m, hm⟩ := h1
  have hm1 : m ≠ 1 := by rintro rfl; apply hne; simpa using hm.symm
  have hm0 : m ≠ 0 := by rintro rfl; omega
  obtain ⟨p, hp, hpm⟩ := Nat.exists_prime_and_dvd hm1
  have hpe : p ∣ e := by rw [hm]; exact Dvd.dvd.mul_left hpm _
  have hdiv : π.natDegree ∣ e / p := by
    obtain ⟨c, hc⟩ := hpm
    have hp0 := hp.pos
    have h3 : e = (π.natDegree * c) * p := by rw [hm, hc]; ring
    rw [Nat.div_eq_of_eq_mul_left hp0 h3]
    exact dvd_mul_right _ _
  have hπd : π ∣ (X ^ (Fintype.card K ^ (e / p)) - X : K[X]) :=
    by simpa [Nat.card_eq_fintype_card] using hπ.natDegree_dvd_iff_dvd_X_pow_card_pow_sub_X.1 hdiv
  exact hπ.not_isUnit (ht.2 p hp hpe |>.isUnit_of_dvd' hπw hπd)

/-- Completeness of the tests: a squarefree monic `w` all of whose irreducible factors have degree `e`
passes. -/
theorem ddf_check_complete {w : K[X]} {e : ℕ} (he : 1 ≤ e) (hw : w.Monic) (hsq : Squarefree w)
    (hdeg : ∀ π : K[X], Irreducible π → π ∣ w → π.natDegree = e) : DdfPairTests w e := by
  refine ⟨sqfree_dvd_of_irred_dvd hw hsq fun π hπ hπw => ?_, fun p hp hpe => ?_⟩
  · have := (hπ.natDegree_dvd_iff_dvd_X_pow_card_pow_sub_X (n := e)).1 (by rw [hdeg π hπ hπw])
    simpa [Nat.card_eq_fintype_card] using this
  · have hp0 := hp.pos
    have hlt : e / p < e := Nat.div_lt_self (by omega) hp.one_lt
    have hpos : 0 < e / p := Nat.div_pos (Nat.le_of_dvd (by omega) hpe) hp0
    refine IsRelPrime.isCoprime ?_
    intro d hd1 hd2
    by_contra hnu
    obtain ⟨π, hπ, hπd⟩ := WfDvdMonoid.exists_irreducible_factor hnu (by
      rintro rfl; exact hw.ne_zero (zero_dvd_iff.1 hd1))
    have h1 := hdeg π hπ (hπd.trans hd1)
    have h2 : π.natDegree ∣ e / p := by
      refine hπ.natDegree_dvd_iff_dvd_X_pow_card_pow_sub_X.2 ?_
      rw [Nat.card_eq_fintype_card]; exact hπd.trans hd2
    rw [h1] at h2
    exact absurd (Nat.le_of_dvd hpos h2) (by omega)

end U05C2
