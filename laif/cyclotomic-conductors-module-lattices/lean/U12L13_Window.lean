import Mathlib
import U12L13_ProbB
import U12L13_Mat
/-!
# Lemma 13(d): windows of coefficients in an ideal containing `q R`
-/

open NumberField RingOfIntegers Polynomial Ideal
namespace U12L13
variable (c : ℕ) [NeZero c] (K : Type*) [Field K] [NumberField K] [hK : IsCyclotomicExtension {c} ℚ K]

/-- The integral power basis of `𝓞 K`. -/
noncomputable def pbZ : PowerBasis ℤ (𝓞 K) :=
  PowerBasis.ofAdjoinEqTop' (x := (IsCyclotomicExtension.zeta_spec c ℚ K).toInteger)
    (Algebra.IsIntegral.isIntegral _)
    (IsCyclotomicExtension.Rat.adjoin_singleton_eq_top (IsCyclotomicExtension.zeta_spec c ℚ K))

theorem pbZ_gen : (pbZ c K).gen = (IsCyclotomicExtension.zeta_spec c ℚ K).toInteger := by
  simp [pbZ]

theorem pbZ_dim : (pbZ c K).dim = c.totient := by
  have hζ := IsCyclotomicExtension.zeta_spec c ℚ K
  simp only [pbZ, PowerBasis.ofAdjoinEqTop'_dim]
  rw [← RingOfIntegers.minpoly_coe]
  have h2 : ((IsCyclotomicExtension.zeta_spec c ℚ K).toInteger : K) = IsCyclotomicExtension.zeta c ℚ K :=
    (IsCyclotomicExtension.zeta_spec c ℚ K).coe_toInteger
  rw [h2]
  rw [← cyclotomic_eq_minpoly hζ (NeZero.pos c)]
  exact natDegree_cyclotomic c ℤ

variable (q : ℕ)

/-- The coefficients of `x ∈ 𝓞 K` in the power basis `1, ζ, …, ζ^{n-1}`, reduced modulo `q`. -/
noncomputable def cf : 𝓞 K →+ (Fin (pbZ c K).dim → ZMod q) where
  toFun x j := (((pbZ c K).basis.repr x j : ℤ) : ZMod q)
  map_zero' := by ext j; simp
  map_add' x y := by ext j; simp

lemma cf_apply (x : 𝓞 K) (j : Fin (pbZ c K).dim) :
    cf c K q x j = (((pbZ c K).basis.repr x j : ℤ) : ZMod q) := rfl

lemma cf_basis (i j : Fin (pbZ c K).dim) :
    cf c K q ((pbZ c K).basis i) j = if j = i then 1 else 0 := by
  rw [cf_apply, Module.Basis.repr_self, Finsupp.single_apply]
  by_cases h : i = j
  · subst h; simp
  · simp [h, Ne.symm h]

lemma basis_eq_pow (i : Fin (pbZ c K).dim) : (pbZ c K).basis i = (pbZ c K).gen ^ (i : ℕ) := by
  simp

lemma cf_pow_gen (r : ℕ) (hr : r < (pbZ c K).dim) (j : Fin (pbZ c K).dim) :
    cf c K q ((pbZ c K).gen ^ r) j = if (j : ℕ) = r then 1 else 0 := by
  have := cf_basis c K q ⟨r, hr⟩ j
  rw [basis_eq_pow] at this
  simp only at this
  rw [this]
  simp [Fin.ext_iff]

lemma cf_eq_zero_iff (x : 𝓞 K) : cf c K q x = 0 ↔ (q : 𝓞 K) ∣ x := by
  constructor
  · intro h
    have hj : ∀ j, (q : ℤ) ∣ (pbZ c K).basis.repr x j := fun j => by
      have := congr_fun h j
      rw [cf_apply] at this
      exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 this
    choose m hm using hj
    refine ⟨∑ j, m j • (pbZ c K).basis j, ?_⟩
    conv_lhs => rw [← (pbZ c K).basis.sum_repr x]
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [hm j]
    simp [mul_smul, ← Nat.cast_smul_eq_nsmul ℤ]
  · rintro ⟨w, rfl⟩
    ext j
    rw [cf_apply]
    have : (q : 𝓞 K) * w = (q : ℤ) • w := by simp
    rw [this, map_smul]
    simp

/-- The integer combination `∑_{i<m} a_i ζ^i`. -/
noncomputable def Pm (m : ℕ) (a : ℕ → ℤ) : 𝓞 K :=
  ∑ i ∈ Finset.range m, a i • (pbZ c K).gen ^ i

lemma cf_Pm (m : ℕ) (hm : m ≤ (pbZ c K).dim) (a : ℕ → ℤ) (j : Fin (pbZ c K).dim) :
    cf c K q (Pm c K m a) j = if (j : ℕ) < m then (a j : ZMod q) else 0 := by
  unfold Pm
  rw [map_sum, Finset.sum_apply]
  have : ∀ i ∈ Finset.range m, cf c K q (a i • (pbZ c K).gen ^ i) j =
      if (j : ℕ) = i then (a i : ZMod q) else 0 := by
    intro i hi
    have hi' : i < (pbZ c K).dim := lt_of_lt_of_le (Finset.mem_range.1 hi) hm
    rw [map_zsmul, Pi.smul_apply, cf_pow_gen c K q i hi' j]
    split_ifs <;> simp
  rw [Finset.sum_congr rfl this]
  by_cases hj : (j : ℕ) < m
  · rw [if_pos hj, Finset.sum_eq_single (j : ℕ)]
    · simp
    · intro b _ hb; simp [Ne.symm hb]
    · intro h; exact absurd (Finset.mem_range.2 hj) h
  · rw [if_neg hj]
    apply Finset.sum_eq_zero
    intro i hi
    have : (j : ℕ) ≠ i := by
      have := Finset.mem_range.1 hi; omega
    simp [this]

lemma exists_rep [NeZero q] (m : ℕ) (hm : m ≤ (pbZ c K).dim) (x : 𝓞 K)
    (hx : ∀ j : Fin (pbZ c K).dim, m ≤ (j : ℕ) → cf c K q x j = 0) :
    ∃ (a : ℕ → ℤ) (w : 𝓞 K), x = Pm c K m a + (q : 𝓞 K) * w ∧
      ∀ j : Fin (pbZ c K).dim, (j : ℕ) < m → (a j : ZMod q) = cf c K q x j := by
  classical
  let a : ℕ → ℤ := fun i => if h : i < (pbZ c K).dim then ((cf c K q x ⟨i, h⟩).val : ℤ) else 0
  have ha : ∀ j : Fin (pbZ c K).dim, (a j : ZMod q) = cf c K q x j := by
    intro j
    simp only [a, dif_pos j.2]
    rw [Int.cast_natCast, ZMod.natCast_zmod_val]
  have hdiff : cf c K q (x - Pm c K m a) = 0 := by
    ext j
    rw [map_sub, Pi.sub_apply, cf_Pm c K q m hm a j]
    by_cases hj : (j : ℕ) < m
    · rw [if_pos hj, ha]; simp
    · rw [if_neg hj, hx j (by omega)]; simp
  obtain ⟨w, hw⟩ := (cf_eq_zero_iff c K q _).1 hdiff
  exact ⟨a, w, by rw [← hw]; ring, fun j _ => ha j⟩

lemma cf_Pm_mul (s t : ℕ) (hst : s + t < (pbZ c K).dim) (a b : ℕ → ℤ) (k : Fin (pbZ c K).dim) :
    cf c K q (Pm c K (s + 1) a * Pm c K (t + 1) b) k =
      ∑ i ∈ Finset.range (s + 1), ∑ j ∈ Finset.range (t + 1),
        if (k : ℕ) = i + j then ((a i : ZMod q) * (b j : ZMod q)) else 0 := by
  unfold Pm
  rw [Finset.sum_mul_sum, map_sum, Finset.sum_apply]
  apply Finset.sum_congr rfl
  intro i hi
  rw [map_sum, Finset.sum_apply]
  apply Finset.sum_congr rfl
  intro j hj
  have hi' := Finset.mem_range.1 hi
  have hj' := Finset.mem_range.1 hj
  have h1 : (a i • (pbZ c K).gen ^ i) * (b j • (pbZ c K).gen ^ j) =
      (a i * b j) • (pbZ c K).gen ^ (i + j) := by
    rw [smul_mul_smul_comm, ← pow_add]
  rw [h1, map_zsmul, Pi.smul_apply, cf_pow_gen c K q (i + j) (by omega) k]
  split_ifs <;> simp

lemma cf_mul_lead [NeZero q] (x y : 𝓞 K) (s t : ℕ) (hst : s + t < (pbZ c K).dim)
    (hx : ∀ j : Fin (pbZ c K).dim, s < (j : ℕ) → cf c K q x j = 0)
    (hy : ∀ j : Fin (pbZ c K).dim, t < (j : ℕ) → cf c K q y j = 0) :
    (∀ j : Fin (pbZ c K).dim, s + t < (j : ℕ) → cf c K q (x * y) j = 0) ∧
      cf c K q (x * y) ⟨s + t, hst⟩ =
        cf c K q x ⟨s, by omega⟩ * cf c K q y ⟨t, by omega⟩ := by
  obtain ⟨a, w, hxa, ha⟩ := exists_rep c K q (s + 1) (by omega) x (fun j hj => hx j (by omega))
  obtain ⟨b, w', hyb, hb⟩ := exists_rep c K q (t + 1) (by omega) y (fun j hj => hy j (by omega))
  have hprod : cf c K q (x * y) = cf c K q (Pm c K (s + 1) a * Pm c K (t + 1) b) := by
    have : x * y = Pm c K (s + 1) a * Pm c K (t + 1) b +
        (q : 𝓞 K) * (Pm c K (s + 1) a * w' + w * Pm c K (t + 1) b + (q : 𝓞 K) * w * w') := by
      rw [hxa, hyb]; ring
    rw [this, map_add]
    have h0 : cf c K q ((q : 𝓞 K) * (Pm c K (s + 1) a * w' + w * Pm c K (t + 1) b + (q : 𝓞 K) * w * w')) = 0 :=
      (cf_eq_zero_iff c K q _).2 (dvd_mul_right _ _)
    rw [h0, add_zero]
  constructor
  · intro j hj
    rw [hprod, cf_Pm_mul c K q s t hst a b j]
    apply Finset.sum_eq_zero; intro i hi
    apply Finset.sum_eq_zero; intro i' hi'
    have := Finset.mem_range.1 hi; have := Finset.mem_range.1 hi'
    rw [if_neg (by omega)]
  · rw [hprod, cf_Pm_mul c K q s t hst a b ⟨s + t, hst⟩]
    rw [Finset.sum_eq_single s]
    · rw [Finset.sum_eq_single t]
      · simp only [if_true]
        rw [← ha ⟨s, by omega⟩ (by simp), ← hb ⟨t, by omega⟩ (by simp)]
      · intro j hj hjt
        have := Finset.mem_range.1 hj
        rw [if_neg (by simp; omega)]
      · intro h; exact absurd (Finset.mem_range.2 (by omega)) h
    · intro i hi his
      apply Finset.sum_eq_zero; intro j hj
      have := Finset.mem_range.1 hi; have := Finset.mem_range.1 hj
      rw [if_neg (by simp; omega)]
    · intro h; exact absurd (Finset.mem_range.2 (by omega)) h

section Count

variable [hq : Fact q.Prime]

lemma card_R_mod_q : Nat.card (𝓞 K ⧸ qI K q) = q ^ (pbZ c K).dim := by
  rw [card_quot_eq_absNorm, qI, Ideal.absNorm_span_singleton]
  have : (q : 𝓞 K) = algebraMap ℤ (𝓞 K) (q : ℤ) := by simp
  rw [this, Algebra.norm_algebraMap, (pbZ c K).finrank]
  simp

/-- The image of an ideal `a ⊇ q R` in `R / q R`, that is `a / q R`. -/
noncomputable abbrev Ma (a : Ideal (𝓞 K)) : Ideal (𝓞 K ⧸ qI K q) :=
  a.map (Ideal.Quotient.mk (qI K q))

lemma card_Ma_mul (a : Ideal (𝓞 K)) (hqa : qI K q ≤ a) :
    Nat.card (Ma K q a) * Ideal.absNorm a = q ^ (pbZ c K).dim := by
  haveI : Finite (𝓞 K ⧸ qI K q) := Ideal.finiteQuotientOfFreeOfNeBot _ (qI_ne_bot K hq.out.ne_zero)
  have h1 : Nat.card (𝓞 K ⧸ qI K q) = Nat.card ((𝓞 K ⧸ qI K q) ⧸ Ma K q a) * Nat.card (Ma K q a) :=
    AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup (Ma K q a).toAddSubgroup
  have h2 : Nat.card ((𝓞 K ⧸ qI K q) ⧸ Ma K q a) = Ideal.absNorm a := by
    rw [← card_quot_eq_absNorm]
    exact Nat.card_congr (DoubleQuot.quotQuotEquivQuotOfLE hqa).toEquiv
  rw [card_R_mod_q c K q, h2] at h1
  rw [h1]; ring

lemma absNorm_eq_pow (a : Ideal (𝓞 K)) (hqa : qI K q ≤ a) :
    ∃ e, e ≤ (pbZ c K).dim ∧ Ideal.absNorm a = q ^ e := by
  have h : Ideal.absNorm a * 1 ∣ q ^ (pbZ c K).dim := by
    rw [← card_Ma_mul c K q a hqa]
    exact ⟨Nat.card (Ma K q a), by ring⟩
  rw [mul_one] at h
  obtain ⟨e, he, heq⟩ := (Nat.dvd_prime_pow hq.out).1 h
  exact ⟨e, he, heq⟩

lemma card_Ma_eq (a : Ideal (𝓞 K)) (hqa : qI K q ≤ a) (e : ℕ) (he : Ideal.absNorm a = q ^ e) :
    Nat.card (Ma K q a) = q ^ ((pbZ c K).dim - e) := by
  have h := card_Ma_mul c K q a hqa
  rw [he] at h
  obtain ⟨e', he', he''⟩ := absNorm_eq_pow c K q a hqa
  have : e = e' := by
    rw [he] at he''; exact Nat.pow_right_injective hq.out.two_le he''
  subst this
  have hq0 : 0 < q ^ e := pow_pos hq.out.pos _
  have : q ^ (pbZ c K).dim = q ^ ((pbZ c K).dim - e) * q ^ e := by
    rw [← pow_add]; congr 1; omega
  rw [this] at h
  exact Nat.eq_of_mul_eq_mul_right hq0 h

end Count

section Claims

lemma cf_congr_mk (x y : 𝓞 K) (h : Ideal.Quotient.mk (qI K q) x = Ideal.Quotient.mk (qI K q) y) :
    cf c K q x = cf c K q y := by
  rw [Ideal.Quotient.eq] at h
  rw [qI, Ideal.mem_span_singleton] at h
  have := (cf_eq_zero_iff c K q _).2 h
  rw [map_sub] at this
  exact sub_eq_zero.1 this

/-- The coefficients modulo `q` of a class in `R / q R`. -/
noncomputable def cfS : (𝓞 K ⧸ qI K q) →+ (Fin (pbZ c K).dim → ZMod q) where
  toFun s := cf c K q (Function.surjInv Ideal.Quotient.mk_surjective s)
  map_zero' := by
    have := cf_congr_mk c K q (Function.surjInv Ideal.Quotient.mk_surjective (0 : 𝓞 K ⧸ qI K q)) 0
      (by rw [Function.surjInv_eq Ideal.Quotient.mk_surjective, map_zero])
    simpa using this
  map_add' s t := by
    have := cf_congr_mk c K q (Function.surjInv Ideal.Quotient.mk_surjective (s + t))
      (Function.surjInv Ideal.Quotient.mk_surjective s + Function.surjInv Ideal.Quotient.mk_surjective t)
      (by rw [Function.surjInv_eq Ideal.Quotient.mk_surjective, map_add,
        Function.surjInv_eq Ideal.Quotient.mk_surjective, Function.surjInv_eq Ideal.Quotient.mk_surjective])
    rw [map_add] at this
    exact this

lemma cfS_mk (x : 𝓞 K) : cfS c K q (Ideal.Quotient.mk (qI K q) x) = cf c K q x := by
  apply cf_congr_mk
  exact Function.surjInv_eq Ideal.Quotient.mk_surjective _

lemma mk_mem_Ma (a : Ideal (𝓞 K)) (hqa : qI K q ≤ a) (x : 𝓞 K) :
    Ideal.Quotient.mk (qI K q) x ∈ Ma K q a ↔ x ∈ a :=
  Ideal.mem_quotient_iff_mem hqa


lemma card_fun_zmod [NeZero q] (m : ℕ) : Nat.card (Fin m → ZMod q) = q ^ m := by
  rw [Nat.card_eq_fintype_card, Fintype.card_fun, ZMod.card, Fintype.card_fin]

/-- Integer lift of a vector in `F_q^m`. -/
noncomputable def liftV {m : ℕ} (p : Fin m → ZMod q) : ℕ → ℤ :=
  fun i => if h : i < m then ((p ⟨i, h⟩).val : ℤ) else 0

lemma cf_Pm_lift [NeZero q] {m : ℕ} (hm : m ≤ (pbZ c K).dim) (p p' : Fin m → ZMod q)
    (j : Fin (pbZ c K).dim) :
    cf c K q (Pm c K m (liftV q p) - Pm c K m (liftV q p')) j =
      if h : (j : ℕ) < m then p ⟨j, h⟩ - p' ⟨j, h⟩ else 0 := by
  rw [map_sub, Pi.sub_apply, cf_Pm c K q m hm, cf_Pm c K q m hm]
  by_cases h : (j : ℕ) < m
  · simp only [h, if_true, dif_pos, liftV]
    rw [Int.cast_natCast, Int.cast_natCast, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
  · simp [h]

lemma claimA [hq : Fact q.Prime] (a : Ideal (𝓞 K)) (hqa : qI K q ≤ a) (e : ℕ)
    (he : Ideal.absNorm a = q ^ e) (y : 𝓞 K) (hya : y ∈ a)
    (hy : ∀ j : Fin (pbZ c K).dim, e ≤ (j : ℕ) → cf c K q y j = 0) : (q : 𝓞 K) ∣ y := by
  classical
  by_contra hdiv
  haveI : NeZero q := ⟨hq.out.ne_zero⟩
  haveI : Finite (𝓞 K ⧸ qI K q) := Ideal.finiteQuotientOfFreeOfNeBot _ (qI_ne_bot K hq.out.ne_zero)
  have hne : cf c K q y ≠ 0 := fun h => hdiv ((cf_eq_zero_iff c K q y).1 h)
  set n := (pbZ c K).dim with hn
  let T : Finset (Fin n) := Finset.univ.filter (fun j => cf c K q y j ≠ 0)
  have hT : T.Nonempty := by
    by_contra h
    apply hne; ext j
    by_contra hj
    exact h ⟨j, by simpa [T] using hj⟩
  let t := T.max' hT
  have ht : cf c K q y t ≠ 0 := by
    have := T.max'_mem hT
    simpa [T] using this
  have hgt : ∀ j : Fin n, (t : ℕ) < j → cf c K q y j = 0 := by
    intro j hj
    by_contra h
    have : j ∈ T := by simp [T, h]
    have := T.le_max' j this
    omega
  have htlt : (t : ℕ) < e := by
    by_contra h
    exact ht (hy t (by omega))
  obtain ⟨e', he'n, he'⟩ := absNorm_eq_pow c K q a hqa
  have hee : e = e' := by rw [he] at he'; exact Nat.pow_right_injective hq.out.two_le he'
  subst hee
  have hcardMa := card_Ma_eq c K q a hqa e he
  set m := n - t with hm
  have hmn : m ≤ n := Nat.sub_le _ _
  -- the injection
  let ι : (Fin m → ZMod q) → Ma K q a := fun p =>
    ⟨Ideal.Quotient.mk (qI K q) (Pm c K m (liftV q p) * y),
      (mk_mem_Ma K q a hqa _).2 (Ideal.mul_mem_left _ _ hya)⟩
  have hinj : Function.Injective ι := by
    intro p p' hpp
    by_contra hne'
    have hD : (Finset.univ.filter (fun j => p j ≠ p' j)).Nonempty := by
      by_contra h
      apply hne'; funext j
      by_contra hj
      exact h ⟨j, by simp [hj]⟩
    set D := Finset.univ.filter (fun j => p j ≠ p' j)
    let s := D.max' hD
    have hs : p s ≠ p' s := by
      have := D.max'_mem hD
      simpa [D] using this
    have hgs : ∀ j : Fin m, s < j → p j = p' j := by
      intro j hj
      by_contra h
      have : j ∈ D := by simp [D, h]
      have := D.le_max' j this
      omega
    set z := Pm c K m (liftV q p) - Pm c K m (liftV q p') with hz
    have hmk : Ideal.Quotient.mk (qI K q) (Pm c K m (liftV q p) * y) =
        Ideal.Quotient.mk (qI K q) (Pm c K m (liftV q p') * y) := congrArg Subtype.val hpp
    have hzy : cf c K q (z * y) = 0 := by
      have := cf_congr_mk c K q _ _ hmk
      rw [hz, sub_mul, map_sub, this, sub_self]
    have hst : (s : ℕ) + t < n := by
      have := s.2; omega
    have hx : ∀ j : Fin n, (s : ℕ) < j → cf c K q z j = 0 := by
      intro j hj
      rw [hz, cf_Pm_lift c K q hmn p p' j]
      split_ifs with h
      · rw [hgs ⟨j, h⟩ (by simp [Fin.lt_def]; omega)]; simp
      · rfl
    obtain ⟨_, hlead⟩ := cf_mul_lead c K q z y s t hst hx hgt
    rw [hzy] at hlead
    have hzs : cf c K q z ⟨s, by omega⟩ ≠ 0 := by
      rw [hz, cf_Pm_lift c K q hmn p p']
      simp only [dif_pos s.2]
      exact sub_ne_zero.2 hs
    have : cf c K q z ⟨s, by omega⟩ * cf c K q y ⟨t, by omega⟩ ≠ 0 :=
      mul_ne_zero hzs ht
    exact this hlead.symm
  have hle : Nat.card (Fin m → ZMod q) ≤ Nat.card (Ma K q a) :=
    Nat.card_le_card_of_injective ι hinj
  rw [card_fun_zmod, hcardMa] at hle
  have := (Nat.pow_le_pow_iff_right hq.out.one_lt).1 hle
  omega


lemma cf_gen_pow_mul_Pm (κ m : ℕ) (hκm : κ + m ≤ (pbZ c K).dim) (b : ℕ → ℤ)
    (j : Fin (pbZ c K).dim) :
    cf c K q ((pbZ c K).gen ^ κ * Pm c K m b) j =
      if κ ≤ (j : ℕ) ∧ (j : ℕ) < κ + m then (b ((j : ℕ) - κ) : ZMod q) else 0 := by
  unfold Pm
  rw [Finset.mul_sum, map_sum, Finset.sum_apply]
  have : ∀ i ∈ Finset.range m, cf c K q ((pbZ c K).gen ^ κ * (b i • (pbZ c K).gen ^ i)) j =
      if (j : ℕ) = κ + i then (b i : ZMod q) else 0 := by
    intro i hi
    have hi' := Finset.mem_range.1 hi
    rw [mul_smul_comm, ← pow_add, map_zsmul, Pi.smul_apply, cf_pow_gen c K q (κ + i) (by omega) j]
    split_ifs <;> simp
  rw [Finset.sum_congr rfl this]
  by_cases h : κ ≤ (j : ℕ) ∧ (j : ℕ) < κ + m
  · rw [if_pos h, Finset.sum_eq_single ((j : ℕ) - κ)]
    · rw [if_pos (by omega)]
    · intro i hi hne
      rw [if_neg (by omega)]
    · intro hn; exact absurd (Finset.mem_range.2 (by omega)) hn
  · rw [if_neg h]
    apply Finset.sum_eq_zero; intro i hi
    have := Finset.mem_range.1 hi
    rw [if_neg (by omega)]

lemma exists_rep_shift [NeZero q] (κ : ℕ) (hκ : κ ≤ (pbZ c K).dim) (x : 𝓞 K)
    (hx : ∀ j : Fin (pbZ c K).dim, (j : ℕ) < κ → cf c K q x j = 0) :
    ∃ (b : ℕ → ℤ) (w : 𝓞 K), x = (pbZ c K).gen ^ κ * Pm c K ((pbZ c K).dim - κ) b + (q : 𝓞 K) * w := by
  let b : ℕ → ℤ := fun i => if h : i + κ < (pbZ c K).dim then ((cf c K q x ⟨i + κ, h⟩).val : ℤ) else 0
  have hdiff : cf c K q (x - (pbZ c K).gen ^ κ * Pm c K ((pbZ c K).dim - κ) b) = 0 := by
    ext j
    rw [map_sub, Pi.sub_apply, cf_gen_pow_mul_Pm c K q κ _ (by omega) b j]
    by_cases h : κ ≤ (j : ℕ) ∧ (j : ℕ) < κ + ((pbZ c K).dim - κ)
    · rw [if_pos h]
      have hj : (j : ℕ) - κ + κ < (pbZ c K).dim := by omega
      simp only [b, dif_pos hj]
      rw [Int.cast_natCast, ZMod.natCast_zmod_val]
      have : (⟨(j : ℕ) - κ + κ, hj⟩ : Fin (pbZ c K).dim) = j := by ext; simp; omega
      rw [this]; simp
    · rw [if_neg h]
      have : (j : ℕ) < κ := by have := j.2; omega
      rw [hx j this]; simp
  obtain ⟨w, hw⟩ := (cf_eq_zero_iff c K q _).1 hdiff
  exact ⟨b, w, by rw [← hw]; ring⟩

lemma claimB [hq : Fact q.Prime] (a : Ideal (𝓞 K)) (hqa : qI K q ≤ a) (e : ℕ) (hen : e ≤ (pbZ c K).dim)
    (he : Ideal.absNorm a = q ^ e) (x : 𝓞 K) (hxa : x ∈ a)
    (hx : ∀ j : Fin (pbZ c K).dim, (j : ℕ) < (pbZ c K).dim - e → cf c K q x j = 0) :
    (q : 𝓞 K) ∣ x := by
  haveI : NeZero q := ⟨hq.out.ne_zero⟩
  set n := (pbZ c K).dim with hn
  obtain ⟨b, w, hxb⟩ := exists_rep_shift c K q (n - e) (Nat.sub_le _ _) x hx
  have hne : n - (n - e) = e := by omega
  rw [hne] at hxb
  set P := Pm c K e b with hP
  set ζ := (pbZ c K).gen with hζ
  have hζc : ζ ^ c = 1 := by
    rw [hζ, pbZ_gen]
    exact (IsCyclotomicExtension.zeta_spec c ℚ K).toInteger_isPrimitiveRoot.pow_eq_one
  have hinv : ζ ^ (n - e) * (ζ ^ (c - 1)) ^ (n - e) = 1 := by
    rw [← mul_pow, ← pow_succ' ζ (c - 1)]
    have hc : 0 < c := Nat.pos_of_ne_zero (NeZero.ne c)
    rw [show c - 1 + 1 = c by omega, hζc, one_pow]
  have hPa : P ∈ a := by
    have h1 : P = (ζ ^ (c - 1)) ^ (n - e) * (x - (q : 𝓞 K) * w) := by
      have : x - (q : 𝓞 K) * w = ζ ^ (n - e) * P := by rw [hxb]; ring
      rw [this, ← mul_assoc, mul_comm _ (ζ ^ (n - e)), hinv, one_mul]
    rw [h1]
    apply Ideal.mul_mem_left
    refine Ideal.sub_mem _ hxa (hqa ?_)
    rw [qI]; exact Ideal.mem_span_singleton'.2 ⟨w, mul_comm _ _⟩
  have hPcf : ∀ j : Fin n, e ≤ (j : ℕ) → cf c K q P j = 0 := by
    intro j hj
    rw [hP, cf_Pm c K q e hen b j, if_neg (by omega)]
  obtain ⟨y, hy⟩ := claimA c K q a hqa e he P hPa hPcf
  exact ⟨ζ ^ (n - e) * y + w, by rw [hxb, hy]; ring⟩

end Claims

section Final

variable [hq : Fact q.Prime] (a : Ideal (𝓞 K))

/-- The coefficients modulo `q`, in the positions of `W`, of an element of `a / q R`. -/
noncomputable def piW (W : Finset (Fin (pbZ c K).dim)) : Ma K q a →+ (W → ZMod q) where
  toFun x w := cfS c K q x.1 w.1
  map_zero' := by ext w; simp
  map_add' x y := by ext w; simp

lemma piW_mk (W : Finset (Fin (pbZ c K).dim)) (y : 𝓞 K)
    (h : Ideal.Quotient.mk (qI K q) y ∈ Ma K q a) (w : W) :
    piW c K q a W ⟨Ideal.Quotient.mk (qI K q) y, h⟩ w = cf c K q y w.1 := by
  show cfS c K q (Ideal.Quotient.mk (qI K q) y) w.1 = _
  rw [cfS_mk]

lemma piW_surj_of_sub (W Wb : Finset (Fin (pbZ c K).dim)) (hsub : W ⊆ Wb)
    (hs : Function.Surjective (piW c K q a Wb)) : Function.Surjective (piW c K q a W) := by
  classical
  intro t
  obtain ⟨x, hx⟩ := hs (fun w => if h : w.1 ∈ W then t ⟨w.1, h⟩ else 0)
  refine ⟨x, ?_⟩
  ext w
  have := congr_fun hx ⟨w.1, hsub w.2⟩
  simp only [dif_pos w.2] at this
  exact this

lemma pow_le_of_sq (e n : ℕ) (hq2 : 2 ≤ q) (h : (q ^ e) ^ 2 ≤ q ^ n) : 2 * e ≤ n := by
  rw [← pow_mul, mul_comm] at h
  exact (Nat.pow_le_pow_iff_right hq2).1 h

lemma card_filter_ge (n e : ℕ) (he : e ≤ n) :
    (Finset.univ.filter (fun j : Fin n => e ≤ (j : ℕ))).card = n - e := by
  have h1 : (Finset.univ.filter (fun j : Fin n => e ≤ (j : ℕ))) =
      Finset.univ.filter (fun j : Fin n => ¬ (j : ℕ) < e) := by
    ext j; simp
  rw [h1, Finset.filter_not, Finset.card_sdiff_of_subset (Finset.filter_subset _ _),
    Finset.card_univ, Fintype.card_fin, Fin.card_filter_val_lt]
  simp [Nat.min_eq_right he]

lemma card_filter_lt (n m : ℕ) (hm : m ≤ n) :
    (Finset.univ.filter (fun j : Fin n => (j : ℕ) < m)).card = m := by
  rw [Fin.card_filter_val_lt]; exact Nat.min_eq_right hm


lemma card_fun_win [NeZero q] (W : Finset (Fin (pbZ c K).dim)) :
    Nat.card (W → ZMod q) = q ^ W.card := by
  rw [Nat.card_eq_fintype_card, Fintype.card_fun, ZMod.card, Fintype.card_coe]

lemma piW_inj_of_zero (hqa : qI K q ≤ a) (W : Finset (Fin (pbZ c K).dim))
    (h : ∀ y ∈ a, (∀ j ∈ W, cf c K q y j = 0) → (q : 𝓞 K) ∣ y) :
    Function.Injective (piW c K q a W) := by
  rw [injective_iff_map_eq_zero]
  rintro ⟨s, hs⟩ h0
  obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective s
  have hya : y ∈ a := (mk_mem_Ma K q a hqa y).1 hs
  have : (q : 𝓞 K) ∣ y := by
    apply h y hya
    intro j hj
    have := congr_fun h0 ⟨j, hj⟩
    rw [piW_mk c K q a W y hs ⟨j, hj⟩] at this
    exact this
  apply Subtype.ext
  show Ideal.Quotient.mk (qI K q) y = 0
  rw [Ideal.Quotient.eq_zero_iff_mem, qI, Ideal.mem_span_singleton]
  exact this


/-- Surjectivity of the coefficient map onto any set of positions lying in the first half, or any
set of positions lying in the second half. -/
theorem piW_surj (hqa : qI K q ≤ a) (hN : Ideal.absNorm a ^ 2 ≤ q ^ (pbZ c K).dim)
    (W : Finset (Fin (pbZ c K).dim))
    (hW : (∀ j ∈ W, 2 * (j : ℕ) < (pbZ c K).dim) ∨ (∀ j ∈ W, (pbZ c K).dim ≤ 2 * (j : ℕ))) :
    Function.Surjective (piW c K q a W) := by
  classical
  haveI : NeZero q := ⟨hq.out.ne_zero⟩
  haveI : Finite (𝓞 K ⧸ qI K q) := Ideal.finiteQuotientOfFreeOfNeBot _ (qI_ne_bot K hq.out.ne_zero)
  haveI : Finite (Ma K q a) := inferInstance
  obtain ⟨e, hen, he⟩ := absNorm_eq_pow c K q a hqa
  rw [he] at hN
  have h2e := pow_le_of_sq q e (pbZ c K).dim hq.out.two_le hN
  have hcard := card_Ma_eq c K q a hqa e he
  rcases hW with hlo | hhi
  · -- bottom window
    let Wb : Finset (Fin (pbZ c K).dim) := Finset.univ.filter (fun j => (j : ℕ) < (pbZ c K).dim - e)
    have hinj : Function.Injective (piW c K q a Wb) := by
      apply piW_inj_of_zero c K q a hqa
      intro y hya hy
      exact claimB c K q a hqa e hen he y hya (fun j hj => hy j (by simp [Wb, hj]))
    have hcW : Wb.card = (pbZ c K).dim - e := card_filter_lt (pbZ c K).dim ((pbZ c K).dim - e) (Nat.sub_le _ _)
    have hbij : Function.Bijective (piW c K q a Wb) := by
      apply Function.Injective.bijective_of_nat_card_le hinj
      rw [card_fun_win, hcW, hcard]
    refine piW_surj_of_sub c K q a W Wb ?_ hbij.2
    intro j hj
    have := hlo j hj
    simp only [Wb, Finset.mem_filter, Finset.mem_univ, true_and]
    omega
  · -- top window
    let Wt : Finset (Fin (pbZ c K).dim) := Finset.univ.filter (fun j => e ≤ (j : ℕ))
    have hinj : Function.Injective (piW c K q a Wt) := by
      apply piW_inj_of_zero c K q a hqa
      intro y hya hy
      exact claimA c K q a hqa e he y hya (fun j hj => hy j (by simp [Wt, hj]))
    have hcW : Wt.card = (pbZ c K).dim - e := card_filter_ge (pbZ c K).dim e hen
    have hbij : Function.Bijective (piW c K q a Wt) := by
      apply Function.Injective.bijective_of_nat_card_le hinj
      rw [card_fun_win, hcW, hcard]
    refine piW_surj_of_sub c K q a W Wt ?_ hbij.2
    intro j hj
    have := hhi j hj
    simp only [Wt, Finset.mem_filter, Finset.mem_univ, true_and]
    omega


/-- Uniformity of the coefficients: every value `t` of the coefficients at the positions `W` is
taken by the same number `|a / q R| / q^{|W|}` of classes of `a / q R`. -/
theorem piW_fibres (hqa : qI K q ≤ a) (hN : Ideal.absNorm a ^ 2 ≤ q ^ (pbZ c K).dim)
    (W : Finset (Fin (pbZ c K).dim))
    (hW : (∀ j ∈ W, 2 * (j : ℕ) < (pbZ c K).dim) ∨ (∀ j ∈ W, (pbZ c K).dim ≤ 2 * (j : ℕ)))
    (t : W → ZMod q) :
    Nat.card {x : Ma K q a // piW c K q a W x = t} * q ^ W.card = Nat.card (Ma K q a) := by
  haveI : NeZero q := ⟨hq.out.ne_zero⟩
  haveI : Finite (𝓞 K ⧸ qI K q) := Ideal.finiteQuotientOfFreeOfNeBot _ (qI_ne_bot K hq.out.ne_zero)
  haveI : Finite (Ma K q a) := inferInstance
  have := card_preimage_surj (piW c K q a W) (piW_surj c K q a hqa hN W hW) {t}
  rw [card_fun_win] at this
  have h1 : Nat.card ↑(⇑(piW c K q a W) ⁻¹' {t}) = Nat.card {x : Ma K q a // piW c K q a W x = t} := rfl
  have h2 : Nat.card ↑({t} : Set (W → ZMod q)) = 1 := by simp
  rw [h1, h2, one_mul] at this
  exact this

end Final

end U12L13
