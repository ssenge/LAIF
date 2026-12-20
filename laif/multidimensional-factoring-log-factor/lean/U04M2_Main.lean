import Mathlib
import MultiFactorSBHyp
import U04M2_Kernel

/-!
# The cited lemma on `M_*` and `K(M_* h)`, proved

`lemma34_proved : MultiFactor.Lemma34`. With `K(m) = |{g ∈ (ℤ/Nℤ)^× : g^m = 1}|`, `m_p` the largest
`m ≤ 10 N` with `p^{d m / 10} ≤ K(p^m)` and `M_* = ∏_{p ≤ N} p^{m_p}`, for `N ≤ e^{d^2}` one has
`M_* ≤ e^{10 d}` and `K(M_* h) ≤ K(M_*) h^{d/10}` for all `h ≥ 1`.
-/

namespace U04M2

open MultiFactor
open scoped Classical

set_option linter.unusedSectionVars false

/-! ### Kernel counts in `(ZMod N)ˣ` -/

theorem kf_one (N : ℕ) : Kfun N 1 = 1 := Kg_one (G := (ZMod N)ˣ)

theorem kf_mul (N : ℕ) {a b : ℕ} (h : Nat.Coprime a b) :
    Kfun N (a * b) = Kfun N a * Kfun N b := Kg_mul (G := (ZMod N)ˣ) h

theorem natCard_units_le (N : ℕ) [NeZero N] : Nat.card (ZMod N)ˣ ≤ N := by
  rw [Nat.card_eq_fintype_card, ZMod.card_units_eq_totient]
  exact Nat.totient_le N

theorem kf_le (N m : ℕ) [NeZero N] : Kfun N m ≤ N :=
  (Kg_le (G := (ZMod N)ˣ) m).trans (natCard_units_le N)

theorem kf_prime_pow (N p : ℕ) [NeZero N] (hp : p.Prime) (hN : N < p) (j : ℕ) :
    Kfun N (p ^ j) = 1 :=
  Kg_prime_pow_eq_one (G := (ZMod N)ˣ) hp (lt_of_le_of_lt (natCard_units_le N) hN) j

/-! ### Real-power helpers -/

theorem prod_rpow' {ι : Type*} (s : Finset ι) (f : ι → ℝ) (hf : ∀ i ∈ s, 0 ≤ f i) (r : ℝ) :
    (∏ i ∈ s, f i) ^ r = ∏ i ∈ s, (f i) ^ r := by
  induction s using Finset.induction with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.prod_insert hi,
      Real.mul_rpow (hf i (Finset.mem_insert_self _ _))
        (Finset.prod_nonneg fun j hj => hf j (Finset.mem_insert_of_mem hj)),
      ih (fun j hj => hf j (Finset.mem_insert_of_mem hj))]

theorem rpow_pow_eq' (x : ℝ) (hx : 0 ≤ x) (k d : ℕ) :
    (x ^ k) ^ ((d : ℝ) / 10) = x ^ ((d : ℝ) * k / 10) := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hx]
  congr 1
  ring

/-! ### The exponents `m_p` -/

/-- `m_p` is the largest `m ≤ 10 N` with `p^{d m/10} ≤ K(p^m)`; the defining inequality holds at
`m_p` and fails at every larger `m ≤ 10 N`. -/
theorem mp_props (N d p : ℕ) :
    (p : ℝ) ^ ((d : ℝ) * (mp N d p : ℕ) / 10) ≤ (Kfun N (p ^ mp N d p) : ℝ) ∧
    ∀ m : ℕ, mp N d p < m → m ≤ 10 * N →
      ¬ ((p : ℝ) ^ ((d : ℝ) * m / 10) ≤ (Kfun N (p ^ m) : ℝ)) := by
  have hP0 : (p : ℝ) ^ ((d : ℝ) * ((0 : ℕ) : ℝ) / 10) ≤ (Kfun N (p ^ 0) : ℝ) := by
    simp [kf_one]
  constructor
  · have h := Nat.findGreatest_spec
      (P := fun m : ℕ => (p : ℝ) ^ ((d : ℝ) * m / 10) ≤ (Kfun N (p ^ m) : ℝ))
      (Nat.zero_le (10 * N)) hP0
    first
      | exact h
      | convert h
  · intro m h1 h2
    have h := Nat.findGreatest_is_greatest
      (P := fun m : ℕ => (p : ℝ) ^ ((d : ℝ) * m / 10) ≤ (Kfun N (p ^ m) : ℝ)) (n := 10 * N)
      (k := m) h1 h2
    first
      | exact h
      | convert h

/-- Beyond `10 N` the defining inequality always fails. -/
theorem kf_lt_big (N d p m : ℕ) [NeZero N] (hd : 1 ≤ d) (hp : 2 ≤ p) (hm : 10 * N < m) :
    (Kfun N (p ^ m) : ℝ) < (p : ℝ) ^ ((d : ℝ) * m / 10) := by
  have h1 : (Kfun N (p ^ m) : ℝ) ≤ N := by exact_mod_cast kf_le N _
  have h2N : N < 2 ^ N := by
    first
      | exact Nat.lt_two_pow_self
      | exact Nat.lt_pow_self (by norm_num)
  have h2 : (N : ℝ) < 2 ^ N := by exact_mod_cast h2N
  have hmR : (10 : ℝ) * N ≤ m := by exact_mod_cast hm.le
  have hdR : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hpR : (2 : ℝ) ≤ p := by exact_mod_cast hp
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have h3 : (2 : ℝ) ^ N ≤ (p : ℝ) ^ ((d : ℝ) * m / 10) := by
    calc (2 : ℝ) ^ N = (2 : ℝ) ^ (N : ℝ) := (Real.rpow_natCast 2 N).symm
      _ ≤ (2 : ℝ) ^ ((d : ℝ) * m / 10) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num)
            (by nlinarith [mul_nonneg (sub_nonneg.2 hdR) hm0])
      _ ≤ (p : ℝ) ^ ((d : ℝ) * m / 10) :=
          Real.rpow_le_rpow (by norm_num) hpR (by positivity)
  linarith

/-- For every `m > m_p` the defining inequality fails. -/
theorem kf_lt_of_gt (N d p m : ℕ) [NeZero N] (hd : 1 ≤ d) (hp : 2 ≤ p) (hm : mp N d p < m) :
    (Kfun N (p ^ m) : ℝ) < (p : ℝ) ^ ((d : ℝ) * m / 10) := by
  by_cases hle : m ≤ 10 * N
  · exact not_le.1 ((mp_props N d p).2 m hm hle)
  · exact kf_lt_big N d p m hd hp (not_le.1 hle)

/-- For a prime `p > N`, `m_p = 0`. -/
theorem mp_eq_zero_of_lt (N d p : ℕ) [NeZero N] (hd : 1 ≤ d) (hp : p.Prime) (hN : N < p) :
    mp N d p = 0 := by
  by_contra h
  have hspec := (mp_props N d p).1
  rw [kf_prime_pow N p hp hN, Nat.cast_one] at hspec
  have hmR : (0 : ℝ) < (mp N d p : ℕ) := by exact_mod_cast Nat.pos_of_ne_zero h
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd
  have hp1 : (1 : ℝ) < p := by exact_mod_cast hp.one_lt
  have := Real.one_lt_rpow hp1
    (show (0 : ℝ) < (d : ℝ) * (mp N d p : ℕ) / 10 from div_pos (mul_pos hdR hmR) (by norm_num))
  linarith

/-- If `K(p^j) ≤ p` for all `j` and `d ≥ 11`, then `m_p = 0`. -/
theorem mp_eq_zero_of_le (N d p : ℕ) (hd : 11 ≤ d) (hp : 2 ≤ p)
    (hK : ∀ j, Kfun N (p ^ j) ≤ p) : mp N d p = 0 := by
  by_contra h
  have hspec := (mp_props N d p).1
  have h1 : (Kfun N (p ^ mp N d p) : ℝ) ≤ p := by exact_mod_cast hK _
  have hmR : (1 : ℝ) ≤ (mp N d p : ℕ) := by exact_mod_cast Nat.one_le_iff_ne_zero.2 h
  have hdR : (11 : ℝ) ≤ d := by exact_mod_cast hd
  have hp1 : (1 : ℝ) < p := by exact_mod_cast (show 1 < p by omega)
  have h2 : (p : ℝ) ^ (1 : ℝ) < (p : ℝ) ^ ((d : ℝ) * (mp N d p : ℕ) / 10) :=
    Real.rpow_lt_rpow_of_exponent_lt hp1 (by nlinarith)
  rw [Real.rpow_one] at h2
  linarith

/-- The growth bound at a single prime: `K(p^{m_p + j}) ≤ K(p^{m_p}) p^{d j / 10}`. -/
theorem local_bound (N d p j : ℕ) [NeZero N] (hd : 1 ≤ d) (hp : p.Prime) :
    (Kfun N (p ^ (mp N d p + j)) : ℝ) ≤
      (Kfun N (p ^ mp N d p) : ℝ) * (p : ℝ) ^ ((d : ℝ) * j / 10) := by
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · simp
  · have hlt := kf_lt_of_gt N d p (mp N d p + j) hd hp.two_le (by omega)
    have hspec := (mp_props N d p).1
    have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.pos
    have he : (d : ℝ) * ((mp N d p + j : ℕ) : ℝ) / 10 =
        (d : ℝ) * (mp N d p : ℕ) / 10 + (d : ℝ) * j / 10 := by push_cast; ring
    rw [he, Real.rpow_add hp0] at hlt
    have hpj : 0 ≤ (p : ℝ) ^ ((d : ℝ) * j / 10) := (Real.rpow_pos_of_pos hp0 _).le
    exact hlt.le.trans (mul_le_mul_of_nonneg_right hspec hpj)

/-! ### The prime factorization of `M_*` -/

theorem factorization_Mstar (N d p : ℕ) [NeZero N] (hd : 1 ≤ d) (hp : p.Prime) :
    (Mstar N d).factorization p = mp N d p := by
  unfold Mstar
  rw [Nat.factorization_prod]
  · first
      | rw [Finset.sum_apply']
      | simp only [Finsupp.coe_finset_sum, Finset.sum_apply]
    rw [Finset.sum_eq_single p]
    · exact Nat.factorization_pow_self hp
    · intro q hq hqp
      rw [Nat.Prime.factorization_pow (Finset.mem_filter.1 hq).2, Finsupp.single_apply,
        if_neg hqp]
    · intro hpS
      have hNp : N < p := by
        by_contra hle
        exact hpS (Finset.mem_filter.2
          ⟨Finset.mem_range.2 (Nat.lt_succ_of_le (not_lt.1 hle)), hp⟩)
      simp [mp_eq_zero_of_lt N d p hd hp hNp]
  · intro q hq
    exact (pow_pos (Nat.Prime.pos (Finset.mem_filter.1 hq).2) _).ne'

/-! ### Product formulas over the support -/

theorem cast_eq_prod {n : ℕ} (hn : n ≠ 0) {T : Finset ℕ} (hT : n.factorization.support ⊆ T) :
    (n : ℝ) = ∏ p ∈ T, (p : ℝ) ^ (n.factorization p) := by
  have h := Finsupp.prod_of_support_subset n.factorization hT (fun p k => p ^ k)
    (fun p _ => pow_zero p)
  have h2 := Nat.prod_factorization_pow_eq_self hn
  have h3 : n = ∏ p ∈ T, p ^ (n.factorization p) := h2.symm.trans h
  exact_mod_cast h3

theorem kf_eq_prod (N : ℕ) {n : ℕ} (hn : n ≠ 0) {T : Finset ℕ}
    (hT : n.factorization.support ⊆ T) :
    Kfun N n = ∏ p ∈ T, Kfun N (p ^ n.factorization p) := by
  have key := Nat.multiplicative_factorization (Kfun N) (fun x y h => kf_mul N h) (kf_one N) hn
  rw [key]
  exact Finsupp.prod_of_support_subset _ hT _ (fun p _ => by simp [kf_one])

theorem prime_of_mem_supp {n p : ℕ} (hp : p ∈ n.factorization.support) : p.Prime := by
  rw [Nat.support_factorization] at hp
  exact Nat.prime_of_mem_primeFactors hp

/-! ### Part 1: `M_* ≤ e^{10 d}` -/

theorem Mstar_ne_zero (N d : ℕ) : Mstar N d ≠ 0 := by
  have := Mstar_pos N d
  omega

theorem Mstar_rpow_le (N d : ℕ) [NeZero N] (hd : 1 ≤ d) :
    ((Mstar N d : ℕ) : ℝ) ^ ((d : ℝ) / 10) ≤ (Kfun N (Mstar N d) : ℝ) := by
  have hM0 := Mstar_ne_zero N d
  have hsub : (Mstar N d).factorization.support ⊆ (Mstar N d).factorization.support :=
    Finset.Subset.refl _
  have hK : (Kfun N (Mstar N d) : ℝ) =
      ∏ p ∈ (Mstar N d).factorization.support,
        (Kfun N (p ^ (Mstar N d).factorization p) : ℝ) := by
    exact_mod_cast kf_eq_prod N hM0 hsub
  have hR := cast_eq_prod hM0 hsub
  calc ((Mstar N d : ℕ) : ℝ) ^ ((d : ℝ) / 10)
      = (∏ p ∈ (Mstar N d).factorization.support,
          (p : ℝ) ^ (Mstar N d).factorization p) ^ ((d : ℝ) / 10) := by rw [← hR]
    _ = ∏ p ∈ (Mstar N d).factorization.support,
          ((p : ℝ) ^ (Mstar N d).factorization p) ^ ((d : ℝ) / 10) :=
        prod_rpow' _ _ (fun p _ => by positivity) _
    _ ≤ ∏ p ∈ (Mstar N d).factorization.support,
          (Kfun N (p ^ (Mstar N d).factorization p) : ℝ) := by
        refine Finset.prod_le_prod₀ (fun p _ => by positivity) ?_
        intro p hp
        have hpp := prime_of_mem_supp hp
        rw [factorization_Mstar N d p hd hpp,
          rpow_pow_eq' (p : ℝ) (Nat.cast_nonneg p) (mp N d p) d]
        exact (mp_props N d p).1
    _ = (Kfun N (Mstar N d) : ℝ) := hK.symm

theorem part1 (N d : ℕ) [NeZero N] (hd : 1 ≤ d) (hN : (N : ℝ) ≤ Real.exp ((d : ℝ) ^ 2)) :
    ((Mstar N d : ℕ) : ℝ) ≤ Real.exp (10 * (d : ℝ)) := by
  have h1 := Mstar_rpow_le N d hd
  have h2 : (Kfun N (Mstar N d) : ℝ) ≤ N := by exact_mod_cast kf_le N _
  have hdpos : (0 : ℝ) < d := by exact_mod_cast hd
  have hd0 : (d : ℝ) ≠ 0 := hdpos.ne'
  have hM : (0 : ℝ) ≤ ((Mstar N d : ℕ) : ℝ) := Nat.cast_nonneg _
  have h3 : ((Mstar N d : ℕ) : ℝ) ^ ((d : ℝ) / 10) ≤ Real.exp ((d : ℝ) ^ 2) :=
    h1.trans (h2.trans hN)
  have e1 : (d : ℝ) / 10 * (10 / (d : ℝ)) = 1 := by
    first
      | (field_simp; done)
      | (field_simp; ring)
  have e2 : (d : ℝ) ^ 2 * (10 / (d : ℝ)) = 10 * d := by
    first
      | (field_simp; done)
      | (field_simp; ring)
  calc ((Mstar N d : ℕ) : ℝ)
      = (((Mstar N d : ℕ) : ℝ) ^ ((d : ℝ) / 10)) ^ (10 / (d : ℝ)) := by
        rw [← Real.rpow_mul hM, e1, Real.rpow_one]
    _ ≤ (Real.exp ((d : ℝ) ^ 2)) ^ (10 / (d : ℝ)) :=
        Real.rpow_le_rpow (Real.rpow_nonneg hM _) h3 (by positivity)
    _ = Real.exp (10 * (d : ℝ)) := by rw [← Real.exp_mul, e2]

/-! ### Part 2: `K(M_* h) ≤ K(M_*) h^{d/10}` -/

theorem part2 (N d : ℕ) [NeZero N] (hd : 1 ≤ d) (h : ℕ) (hh : 1 ≤ h) :
    (Kfun N (Mstar N d * h) : ℝ) ≤ (Kfun N (Mstar N d) : ℝ) * (h : ℝ) ^ ((d : ℝ) / 10) := by
  have hM0 := Mstar_ne_zero N d
  have hh0 : h ≠ 0 := by omega
  have hMh0 : Mstar N d * h ≠ 0 := mul_ne_zero hM0 hh0
  obtain ⟨S, hS⟩ : ∃ S : Finset ℕ, S = (Mstar N d * h).factorization.support := ⟨_, rfl⟩
  have hSMh : (Mstar N d * h).factorization.support ⊆ S := by
    intro x hx
    rw [hS]
    exact hx
  have hSM : (Mstar N d).factorization.support ⊆ S := by
    rw [hS, Nat.support_factorization, Nat.support_factorization]
    exact Nat.primeFactors_mono (dvd_mul_right _ _) hMh0
  have hSh : h.factorization.support ⊆ S := by
    rw [hS, Nat.support_factorization, Nat.support_factorization]
    exact Nat.primeFactors_mono (dvd_mul_left _ _) hMh0
  have hv : ∀ p, (Mstar N d * h).factorization p =
      (Mstar N d).factorization p + h.factorization p := by
    intro p
    rw [Nat.factorization_mul hM0 hh0, Finsupp.add_apply]
  have hK1 : (Kfun N (Mstar N d) : ℝ) =
      ∏ p ∈ S, (Kfun N (p ^ (Mstar N d).factorization p) : ℝ) := by
    exact_mod_cast kf_eq_prod N hM0 hSM
  have hH : (h : ℝ) ^ ((d : ℝ) / 10) =
      ∏ p ∈ S, (p : ℝ) ^ ((d : ℝ) * (h.factorization p : ℕ) / 10) := by
    have hR := cast_eq_prod hh0 hSh
    calc (h : ℝ) ^ ((d : ℝ) / 10)
        = (∏ p ∈ S, (p : ℝ) ^ (h.factorization p)) ^ ((d : ℝ) / 10) := by rw [← hR]
      _ = ∏ p ∈ S, ((p : ℝ) ^ (h.factorization p)) ^ ((d : ℝ) / 10) :=
          prod_rpow' _ _ (fun p _ => by positivity) _
      _ = _ := Finset.prod_congr rfl
          (fun p _ => rpow_pow_eq' (p : ℝ) (Nat.cast_nonneg p) _ d)
  calc (Kfun N (Mstar N d * h) : ℝ)
      = ∏ p ∈ S, (Kfun N (p ^ (Mstar N d * h).factorization p) : ℝ) := by
        exact_mod_cast kf_eq_prod N hMh0 hSMh
    _ ≤ ∏ p ∈ S, ((Kfun N (p ^ (Mstar N d).factorization p) : ℝ) *
          (p : ℝ) ^ ((d : ℝ) * (h.factorization p : ℕ) / 10)) := by
        refine Finset.prod_le_prod₀ (fun p _ => Nat.cast_nonneg _) ?_
        intro p hp
        have hpp : p.Prime := prime_of_mem_supp (n := Mstar N d * h) (by rw [hS] at hp; exact hp)
        rw [hv p, factorization_Mstar N d p hd hpp]
        exact local_bound N d p (h.factorization p) hd hpp
    _ = (∏ p ∈ S, (Kfun N (p ^ (Mstar N d).factorization p) : ℝ)) *
          ∏ p ∈ S, (p : ℝ) ^ ((d : ℝ) * (h.factorization p : ℕ) / 10) :=
        Finset.prod_mul_distrib
    _ = (Kfun N (Mstar N d) : ℝ) * (h : ℝ) ^ ((d : ℝ) / 10) := by rw [← hK1, ← hH]

/-! ### The lemma -/

/-- [1, Lemma 3.4] in the generalized form with `N ≤ e^{d²}`: `M_* ≤ e^{10 d}` and
`K(M_* h) ≤ K(M_*) h^{d/10}` for every `h ≥ 1`. -/
theorem lemma34_proved : MultiFactor.Lemma34 := by
  intro N hN0 d hd hN
  exact ⟨part1 N d hd hN, fun h hh => part2 N d hd h hh⟩

end U04M2
